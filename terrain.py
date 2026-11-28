"""Mode terrain de Mich4Track : fichier de données chiffré pour le téléphone + import des chargements saisis hors ligne.

Principe
--------
* L'application (Streamlit) fabrique un fichier « .m4terrain » : un instantané de la base (abattage, billonnage, inventaire,
  production) compressé (gzip) puis chiffré (AES-256-GCM, clé dérivée du code d'accès par PBKDF2-SHA256, 200 000 itérations).
  Il est valable 5 jours : la date limite est DANS le fichier chiffré, la page du téléphone refuse les données périmées.
* La page terrain (PWA, hébergée sur GitHub Pages) lit ce fichier sans réseau : scan, traçabilité, chargements.
* Les chargements composés sur le terrain reviennent dans un fichier « .m4chargements » (JSON clair, sans données sensibles
  autres que les billes chargées) que l'application contrôle puis enregistre dans l'historique des exports.

Aucune écriture dans les tables métier : seule la table mobile_exports est alimentée (par mobile_app.py).
"""
from __future__ import annotations

import gzip
import hashlib
import json
import os
import re
from datetime import date, datetime, timedelta

MAGIE = b"M4T1"
ITERATIONS = 200_000
VALIDITE_JOURS = 5
FORMAT_CHARGEMENTS = "m4chargements"
MAX_BILLES = 15
EXTENSION_DONNEES = "m4terrain"
EXTENSION_CHARGEMENTS = "m4chargements"

COL_ABATTAGE = ["df10", "essence", "titre", "volume", "date", "code_barre_tige", "code_barre_abattage", "sequence",
                "dgb", "dpb", "longueur", "utmx", "utmy"]
COL_BILLONNAGE = ["df10", "sequence", "code_barre", "longueur", "dgb", "dpb", "volume", "essence", "titre", "statut",
                  "situation", "numero_lv", "code_barre_lv", "date_evacuation", "camion", "chauffeur", "site"]
COL_INVENTAIRE = ["code_barre", "sequence", "essence", "diametre", "bloc", "qualite", "utmx", "utmy", "zone", "titre"]
COL_PRODUCTION = ["code_barre", "lot", "date_usinage", "volume"]


def _val(v):
    """Valeur JSON compacte : Decimal -> nombre arrondi, dates -> AAAA-MM-JJ, texte nettoyé, vide -> None."""
    if v is None:
        return None
    if isinstance(v, (datetime, date)):
        return v.strftime("%Y-%m-%d")
    if isinstance(v, bool):
        return v
    if isinstance(v, (int, float)) or v.__class__.__name__ == "Decimal":
        f = float(v)
        return int(f) if f == int(f) and abs(f) < 1e12 else round(f, 4)
    s = str(v).strip()
    return s or None


def _colonnes_presentes(q, table: str) -> set[str]:
    try:
        return {r["column_name"] for r in q("SELECT column_name FROM information_schema.columns "
                                            "WHERE table_schema = 'public' AND table_name = %s", [table])}
    except Exception:
        return set()


def _table(q, table: str, souhaitees: list[str], extra_where: str = "", alias: str = "t") -> dict:
    """Lit les colonnes souhaitées qui existent ; les absentes restent présentes dans le fichier (valeur vide)."""
    presentes = _colonnes_presentes(q, table)
    sel = ", ".join(f"{alias}.{c}" if c in presentes else f"NULL AS {c}" for c in souhaitees)
    lignes = q(f"SELECT {sel} FROM public.{table} {alias} {extra_where}")
    return {"c": souhaitees, "r": [[_val(r[c]) for c in souhaitees] for r in lignes]}


def construire_donnees(q, *, genere_par: str = "", camions=(), chauffeurs=(), maintenant: datetime | None = None,
                       validite_jours: int = VALIDITE_JOURS, destinations=(), app_url: str = "", sites=()) -> dict:
    """Instantané complet (dictionnaire JSON). `q(sql, params)` : requête en lecture seule renvoyant des dict."""
    maintenant = maintenant or datetime.now()
    d = {"v": 1, "gen": maintenant.strftime("%Y-%m-%dT%H:%M:%S"),
         "expire": (maintenant + timedelta(days=validite_jours)).strftime("%Y-%m-%dT%H:%M:%S"),
         "jours": validite_jours, "par": genere_par, "app_url": (app_url or "").strip(),
         "camions": sorted({str(c).strip() for c in camions if str(c).strip()}),
         "chauffeurs": sorted({str(c).strip() for c in chauffeurs if str(c).strip()}),
         "destinations": sorted({str(c).strip() for c in destinations if str(c).strip()}),
         "sites": sorted({str(c).strip() for c in sites if str(c).strip()})}
    d["ab"] = _table(q, "abattage", COL_ABATTAGE, "WHERE TRIM(COALESCE(t.df10,'')) <> ''")
    d["bi"] = _table(q, "billonnage", COL_BILLONNAGE, "WHERE TRIM(COALESCE(t.df10,'')) <> ''")
    inv_cols = _colonnes_presentes(q, "inventaire")
    if inv_cols:
        # seulement les tiges dont on a besoin : celles qui ont été abattues (clé = code barre de la tige, à défaut séquence + titre)
        d["inv"] = _table(q, "inventaire", COL_INVENTAIRE,
                          "WHERE EXISTS (SELECT 1 FROM public.abattage a WHERE "
                          "(TRIM(COALESCE(a.code_barre_tige,'')) <> '' AND UPPER(TRIM(a.code_barre_tige)) = UPPER(TRIM(t.code_barre))) "
                          "OR (TRIM(a.sequence) = TRIM(t.sequence) AND TRIM(a.titre) = TRIM(t.titre)))")
    else:
        d["inv"] = {"c": COL_INVENTAIRE, "r": []}
    try:
        d["pr"] = _table(q, "production", COL_PRODUCTION)
    except Exception:
        d["pr"] = {"c": COL_PRODUCTION, "r": []}
    return d


# ---------------------------------------------------------------------------
# Chiffrement : MAGIE (4) | sel (16) | iv (12) | AES-GCM(gzip(JSON))
# ---------------------------------------------------------------------------
def code_acces_valide(code: str) -> str | None:
    """None si le code d'accès convient, sinon le message à afficher."""
    code = code or ""
    if len(code) < 6:
        return "Le code d'accès doit comporter au moins 6 caractères."
    if len(set(code)) < 3:
        return "Code trop simple : mélangez des chiffres et des lettres."
    return None


def fabriquer_fichier(donnees: dict, code: str) -> bytes:
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    brut = gzip.compress(json.dumps(donnees, ensure_ascii=False, separators=(",", ":")).encode("utf-8"), 6)
    sel, iv = os.urandom(16), os.urandom(12)
    cle = hashlib.pbkdf2_hmac("sha256", code.encode("utf-8"), sel, ITERATIONS, 32)
    return MAGIE + sel + iv + AESGCM(cle).encrypt(iv, brut, MAGIE)


def lire_fichier(octets: bytes, code: str) -> dict:
    """Inverse de fabriquer_fichier (utilisé par les tests)."""
    from cryptography.exceptions import InvalidTag
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    if octets[:4] != MAGIE:
        raise ValueError("Fichier de données terrain non reconnu.")
    sel, iv, corps = octets[4:20], octets[20:32], octets[32:]
    cle = hashlib.pbkdf2_hmac("sha256", code.encode("utf-8"), sel, ITERATIONS, 32)
    try:
        return json.loads(gzip.decompress(AESGCM(cle).decrypt(iv, corps, MAGIE)).decode("utf-8"))
    except InvalidTag:
        raise ValueError("Code d'accès incorrect.")


def nom_fichier(maintenant: datetime | None = None) -> str:
    return f"mich4track_{(maintenant or datetime.now()):%Y%m%d_%H%M}.{EXTENSION_DONNEES}"


# ---------------------------------------------------------------------------
# Chargements revenus du terrain
# ---------------------------------------------------------------------------
def _txt(v, n=120) -> str:
    return " ".join(str(v if v is not None else "").split())[:n]


RE_REF_NEGOCE = re.compile(r"EV-\d{8}-\d{4}-[0-9A-F]{3}")
RE_REF_POINTAGE = re.compile(r"PT-\d{8}-\d{4}-[0-9A-F]{3}")
LV_INTERDITS = set('\\/:*?"<>|')


def _nombre(b, k):
    try:
        return float(b.get(k))
    except (TypeError, ValueError):
        return None


def _billes_propres(liste) -> list[dict]:
    billes, codes = [], set()
    for b in liste or []:
        df10 = _txt(b.get("df10"), 40)
        if not df10 or df10.upper() in codes:
            continue
        codes.add(df10.upper())
        billes.append({"df10": df10, "sequence": _txt(b.get("sequence"), 40) or None, "code_barre": _txt(b.get("code_barre"), 40) or None,
                       "essence": _txt(b.get("essence"), 40).upper(), "dgb": _nombre(b, "dgb"), "dpb": _nombre(b, "dpb"),
                       "longueur": _nombre(b, "longueur"), "volume": _nombre(b, "volume") or 0.0, "titre": _txt(b.get("titre"), 40)})
    return billes


def lire_chargements(octets: bytes) -> tuple[list[dict], list[str]]:
    """Valide un fichier de chargements envoyé par le téléphone. Retourne (éléments propres, avertissements).

    Chaque élément porte un « genre » : "camion" (Négoce, EV-…), "foret" (Forêt→Rupture, référence = N° LV) ou "pointage" (PT-…).
    Chargements : {"reference","genre","en_tete":{...},"billes":[...],"volume","nb","cree_le"} ; billes normalisées.
    Pointages : {"reference","genre":"pointage","en_tete","bilan":{trouvees,manquantes,hors,inconnues},"attendues","nb"}.
    Les contrôles de cohérence avec la base sont faits par l'appelant."""
    try:
        brut = json.loads(octets.decode("utf-8-sig"))
    except Exception:
        raise ValueError("Ce fichier n'est pas un fichier de chargements Mich4Track.")
    if not isinstance(brut, dict) or brut.get("format") != FORMAT_CHARGEMENTS:
        raise ValueError("Ce fichier n'est pas un fichier de chargements Mich4Track.")
    avert, res, vus = [], [], set()
    for ch in brut.get("chargements") or []:
        ref = _txt(ch.get("reference"), 60)
        genre = _txt(ch.get("genre"), 12).lower() or "camion"
        if genre not in ("camion", "foret", "pointage"):
            avert.append(f"Élément ignoré : genre inconnu « {genre} ».")
            continue
        if genre == "camion" and not RE_REF_NEGOCE.fullmatch(ref):
            avert.append(f"Chargement ignoré : référence invalide « {ref or '—'} ».")
            continue
        if genre == "pointage" and not RE_REF_POINTAGE.fullmatch(ref):
            avert.append(f"Pointage ignoré : référence invalide « {ref or '—'} ».")
            continue
        if genre == "foret" and (not ref or any(c in LV_INTERDITS for c in ref)):
            avert.append(f"Chargement forêt ignoré : N° LV invalide « {ref or '—'} ».")
            continue
        if ref.upper() in vus:
            continue
        vus.add(ref.upper())
        e = ch.get("en_tete") or {}
        if genre == "pointage":
            b = ch.get("bilan") or {}
            liste = lambda k: [_txt(x, 40) for x in (b.get(k) or []) if _txt(x, 40)]
            hors = [{"df10": _txt(x.get("df10") if isinstance(x, dict) else x, 40), "situation": _txt(x.get("situation") if isinstance(x, dict) else "", 40)}
                    for x in (b.get("hors") or [])]
            bilan = {"trouvees": liste("trouvees"), "manquantes": liste("manquantes"), "hors": hors, "inconnues": liste("inconnues")}
            en_tete = {"reference": ref, "date": _txt(e.get("date"), 10), "date_texte": _txt(e.get("date_texte"), 40),
                       "etabli_par": _txt(e.get("etabli_par"), 80), "perimetre": _txt(e.get("perimetre"), 10),
                       "perimetre_texte": _txt(e.get("perimetre_texte"), 80), "titre": _txt(e.get("titre"), 40)}
            try:
                att = int(ch.get("attendues") or 0)
            except (TypeError, ValueError):
                att = 0
            res.append({"reference": ref, "genre": "pointage", "en_tete": en_tete, "bilan": bilan, "attendues": att, "billes": [],
                        "nb": len(bilan["trouvees"]), "volume": 0.0, "cree_le": _txt(ch.get("cree_le"), 30), "origine": "terrain"})
            continue
        billes = _billes_propres(ch.get("billes"))
        if not billes:
            avert.append(f"{ref} : aucune bille, ignoré.")
            continue
        if genre == "camion" and len(billes) > MAX_BILLES:
            avert.append(f"{ref} : {len(billes)} billes (limite {MAX_BILLES}) — importé quand même, à vérifier.")
        en_tete = {"reference": ref, "date": _txt(e.get("date"), 10), "date_texte": _txt(e.get("date_texte"), 40),
                   "chauffeur": _txt(e.get("chauffeur"), 80), "telephone": _txt(e.get("telephone"), 30),
                   "camion": _txt(e.get("camion"), 30).upper(), "remorque": _txt(e.get("remorque"), 30).upper(),
                   "destination": _txt(e.get("destination"), 80), "etabli_par": _txt(e.get("etabli_par"), 80),
                   "observation": _txt(e.get("observation"), 120)}
        if not (en_tete["chauffeur"] and en_tete["camion"] and en_tete["destination"]):
            avert.append(f"{ref} : chauffeur, camion ou destination manquant — importé quand même.")
        res.append({"reference": ref, "genre": genre, "en_tete": en_tete, "billes": billes, "nb": len(billes),
                    "volume": round(sum(b["volume"] for b in billes), 3), "cree_le": _txt(ch.get("cree_le"), 30),
                    "origine": "terrain"})
    if not res and not avert:
        raise ValueError("Le fichier ne contient aucun chargement.")
    return res, avert
