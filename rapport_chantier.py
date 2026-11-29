# -*- coding: utf-8 -*-
"""
rapport_chantier.py — Rapport annuel d'exploitation (un titre / une UFA-AAC) au format Word,
construit en REMPLISSANT le modèle officiel « RAP-EXP-UFA.docx » (couverture, styles, en-tête, pied de page conservés).

Le module ne lit pas la base : il reçoit un dictionnaire (voir `exemple()`), il est donc testable seul.
Le fichier modèle RAP-EXP-UFA.docx doit se trouver à côté de ce module.

Champs AUTOMATIQUES (venant de la base) : carnets DF10, abattage, préparation, exploitation, évacuations par site, stock initial.
Champs À SAISIR (facultatifs ; sinon une mention jaune « À compléter » reste dans le document) :
  ufa, pao_numero, pao_date, emetteur, redige_le, contributeurs, potentiel, structure, route_km, route_carte,
  parcs, conclusion, observations.
"""
from __future__ import annotations

import copy
import io
import os
import re
from datetime import date

from docx import Document
from docx.oxml import OxmlElement
from docx.oxml.ns import qn
from docx.shared import Cm
from docx.table import _Cell
from docx.text.paragraph import Paragraph

ICI = os.path.dirname(os.path.abspath(__file__))
MODELE = os.path.join(ICI, "RAP-EXP-UFA.docx")
LOGO_M4 = os.path.join(ICI, "logo_mich4track.png")
MOIS = ["janvier", "février", "mars", "avril", "mai", "juin", "juillet", "août", "septembre", "octobre", "novembre", "décembre"]
NBSP = " "
A_COMPLETER = "[À compléter]"


# ---------------------------------------------------------------------------------------------
# Formats
# ---------------------------------------------------------------------------------------------
def vol(v) -> str:
    """12345.6 -> « 12345,600 » (virgule décimale, sans séparateur de milliers, comme dans les rapports existants)."""
    return f"{float(v or 0):.3f}".replace(".", ",")


def entier(v) -> str:
    return str(int(round(float(v or 0))))


def pct(v) -> str:
    return f"{float(v):.1f}".replace(".", ",") + " %"


def date_longue(d: date) -> str:
    return f"{d.day:02d} {MOIS[d.month - 1].capitalize()} {d.year}"


def mois_annee(d: date) -> str:
    return f"{MOIS[d.month - 1].capitalize()} {d.year}"


def serie(n: int) -> str:
    return f"{n:06d}"


def plages_carnets(numeros: list[int]) -> list[tuple[int, int, int]]:
    """[47960, 47961, 47963] -> [(47960, 47961, 2), (47963, 47963, 1)] : plages consécutives et nombre de feuillets."""
    out: list[list[int]] = []
    for n in sorted(set(numeros)):
        if out and n == out[-1][1] + 1:
            out[-1][1] = n
            out[-1][2] += 1
        else:
            out.append([n, n, 1])
    return [tuple(x) for x in out]


# ---------------------------------------------------------------------------------------------
# Outils Word (travail sur le modèle)
# ---------------------------------------------------------------------------------------------
def _sans_style(rpr):
    """Retire le style « Accentuation légère » (vert italique des champs à remplir)."""
    if rpr is not None:
        for e in rpr.findall(qn("w:rStyle")):
            rpr.remove(e)
    return rpr


def _rpr_modele(p_el):
    """Mise en forme à reprendre : celle du premier run ; à défaut celle de la marque de paragraphe."""
    r = p_el.find(qn("w:r"))
    if r is not None and r.find(qn("w:rPr")) is not None:
        return copy.deepcopy(r.find(qn("w:rPr")))
    ppr = p_el.find(qn("w:pPr"))
    if ppr is not None and ppr.find(qn("w:rPr")) is not None:
        return copy.deepcopy(ppr.find(qn("w:rPr")))
    return None


def _ecrire(p_el, texte, rpr=None, jaune=False, centre=None):
    """Remplace tout le contenu d'un paragraphe par un seul run (texte brut), en gardant la mise en forme."""
    rpr = copy.deepcopy(rpr) if rpr is not None else _rpr_modele(p_el)
    _sans_style(rpr)
    for e in list(p_el):
        if e.tag != qn("w:pPr"):
            p_el.remove(e)
    r = OxmlElement("w:r")
    if rpr is not None:
        r.append(rpr)
    if jaune:
        rp = r.find(qn("w:rPr"))
        if rp is None:
            rp = OxmlElement("w:rPr")
            r.insert(0, rp)
        h = OxmlElement("w:highlight")
        h.set(qn("w:val"), "yellow")
        rp.append(h)
    t = OxmlElement("w:t")
    t.set(qn("xml:space"), "preserve")
    t.text = texte
    r.append(t)
    p_el.append(r)
    if centre is not None:
        ppr = p_el.get_or_add_pPr()
        for e in ppr.findall(qn("w:jc")):
            ppr.remove(e)
        jc = OxmlElement("w:jc")
        jc.set(qn("w:val"), centre)
        # w:jc doit précéder w:rPr dans pPr
        rp = ppr.find(qn("w:rPr"))
        if rp is not None:
            rp.addprevious(jc)
        else:
            ppr.append(jc)


def _cellule(tc, lignes, centre=None, gras=None):
    """Écrit une ou plusieurs lignes dans une cellule (un paragraphe par ligne), mise en forme du modèle conservée."""
    if isinstance(lignes, (str, int, float)):
        lignes = [str(lignes)]
    pr = tc.get_or_add_tcPr()
    va = pr.find(qn("w:vAlign"))
    if va is None:
        va = OxmlElement("w:vAlign")
        pr.append(va)
    va.set(qn("w:val"), "center")
    ps = tc.findall(qn("w:p"))
    base = ps[0]
    rpr = _rpr_modele(base)
    for p in ps[1:]:
        tc.remove(p)
    for i, ligne in enumerate(lignes):
        if i == 0:
            p = base
        else:
            p = copy.deepcopy(base)
            tc.append(p)
        _ecrire(p, ligne, rpr, centre=centre)
        if gras is not None:
            rp = p.find(qn("w:r")).find(qn("w:rPr"))
            if rp is not None:
                for e in rp.findall(qn("w:b")) + rp.findall(qn("w:bCs")):
                    rp.remove(e)
                if gras:
                    rp.insert(0, OxmlElement("w:bCs"))
                    rp.insert(0, OxmlElement("w:b"))


def _remplir_tableau(tbl, lignes, total=None, entete=1, centres=(), prototype=None):
    """
    Remplit un tableau du modèle : lignes de données clonées sur une ligne-type (la 2ᵉ ligne de données),
    ligne TOTAL (dernière ligne du modèle) renseignée si `total` est fourni.
    """
    trs = tbl._tbl.tr_lst
    fin = trs[-1]
    proto = copy.deepcopy(trs[entete + 1] if len(trs) > entete + 2 else trs[entete])
    for tr in trs[entete:-1]:
        tbl._tbl.remove(tr)
    for ligne in lignes:
        tr = copy.deepcopy(proto)
        for i, tc in enumerate(tr.tc_lst):
            txt = ligne[i] if i < len(ligne) else ""
            _cellule(tc, txt if txt != "" else NBSP, centre="center" if i in centres else None)
        fin.addprevious(tr)
    if total is not None:
        for i, tc in enumerate(fin.tc_lst):
            if i < len(total) and total[i] is not None:
                _cellule(tc, total[i], centre="center" if i in centres else None)


def _legende(p_el, suite):
    """Ajoute un intitulé après « Tableau n. » en conservant la mise en forme."""
    p = Paragraph(p_el, None)
    texte = "".join(t.text or "" for t in p_el.iter(qn("w:t")))
    _ecrire(p_el, f"{texte.rstrip()} {suite}")


def _paragraphes_corps(doc):
    return [Paragraph(p, doc._body) for p in doc.element.body.iterchildren(qn("w:p"))]


def _trouver(doc, debut):
    for p in _paragraphes_corps(doc):
        if p.text.strip().startswith(debut):
            return p
    raise KeyError(debut)


def _apres(p_el, nouveau):
    p_el.addnext(nouveau)
    return nouveau


def _nouveau_para_comme(p_el, texte, jaune=False):
    n = copy.deepcopy(p_el)
    _ecrire(n, texte, jaune=jaune)
    return n


# ---------------------------------------------------------------------------------------------
# Graphique : structure diamétrique (diagramme bâton)
# ---------------------------------------------------------------------------------------------
def _graphique_structure(structure: dict) -> bytes | None:
    """structure = {essence: {classe: effectif}} ; classe = libellé « 60-70 » ou borne inférieure en cm."""
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
    except Exception:
        return None
    essences = [e for e in structure if structure[e]]
    if not essences:
        return None
    classes = sorted({c for e in essences for c in structure[e]}, key=lambda c: float(re.findall(r"[\d.]+", str(c))[0]) if re.findall(r"[\d.]+", str(c)) else 0)
    teintes = ["#2D6A4F", "#9AC31C", "#52B788", "#B5651D", "#6C8EAD", "#D4A017", "#8E6C8A", "#4A4A4A"]
    larg = 0.8 / len(essences)
    fig, ax = plt.subplots(figsize=(6.4, 3.0), dpi=200)
    for i, e in enumerate(essences):
        xs = [k + (i - (len(essences) - 1) / 2) * larg for k in range(len(classes))]
        ax.bar(xs, [float(structure[e].get(c, 0)) for c in classes], width=larg * 0.92, label=str(e).capitalize(),
               color=teintes[i % len(teintes)])
    ax.set_xticks(range(len(classes)))
    ax.set_xticklabels([str(c) for c in classes], fontsize=7)
    ax.set_xlabel("Classe de diamètre (cm)", fontsize=8)
    ax.set_ylabel("Effectif (tiges)", fontsize=8)
    ax.tick_params(axis="y", labelsize=7)
    ax.grid(axis="y", color="#E3E8E0", linewidth=0.6)
    ax.set_axisbelow(True)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    ax.legend(fontsize=7, frameon=False, ncol=min(len(essences), 4))
    fig.tight_layout()
    buf = io.BytesIO()
    fig.savefig(buf, format="png")
    plt.close(fig)
    return buf.getvalue()


def _image_dans(p_el, doc, octets_ou_chemin, largeur_cm=15.5):
    """Remplace le contenu d'un paragraphe par une image centrée."""
    for e in list(p_el):
        if e.tag != qn("w:pPr"):
            p_el.remove(e)
    p = Paragraph(p_el, doc._body)
    p.alignment = 1
    flux = io.BytesIO(octets_ou_chemin) if isinstance(octets_ou_chemin, (bytes, bytearray)) else octets_ou_chemin
    p.add_run().add_picture(flux, width=Cm(largeur_cm))


# ---------------------------------------------------------------------------------------------
# Tableau d'évacuation par site (nombre de sites variable)
# ---------------------------------------------------------------------------------------------
def _tableau_sites(tbl, sites, ordre_ess, nom):
    """sites = [(nom_site, {essence: (n, v)})]. Reconstruit les colonnes à partir des cellules du modèle."""
    trs = tbl._tbl.tr_lst
    n = len(sites)
    largeur = 8953
    w0 = 1708
    reste = largeur - w0
    wc = reste // (2 * (n + 1))
    grille = tbl._tbl.tblGrid
    for g in list(grille):
        grille.remove(g)
    for w in [w0] + [wc] * (2 * (n + 1)):
        g = OxmlElement("w:gridCol")
        g.set(qn("w:w"), str(w))
        grille.append(g)

    def fixe_largeur(tc, w, span=1):
        pr = tc.get_or_add_tcPr()
        tw = pr.find(qn("w:tcW"))
        tw.set(qn("w:w"), str(w))
        gs = pr.find(qn("w:gridSpan"))
        if span > 1:
            if gs is None:
                gs = OxmlElement("w:gridSpan")
                tw.addnext(gs)
            gs.set(qn("w:val"), str(span))
        elif gs is not None:
            pr.remove(gs)

    modeles = [[copy.deepcopy(tc) for tc in tr.tc_lst] for tr in trs]
    for tr in trs:
        for tc in list(tr.tc_lst):
            tr.remove(tc)
    lignes_ess = [e for e in ordre_ess]
    # --- ligne 0 : SITES
    r0 = trs[0]
    c = copy.deepcopy(modeles[0][0]); fixe_largeur(c, w0); _cellule(c, NBSP); r0.append(c)
    c = copy.deepcopy(modeles[0][1]); fixe_largeur(c, wc * 2 * (n + 1), 2 * (n + 1)); _cellule(c, "SITES", centre="center"); r0.append(c)
    # --- ligne 1 : noms de sites + TOTAUX
    r1 = trs[1]
    c = copy.deepcopy(modeles[1][0]); fixe_largeur(c, w0); _cellule(c, NBSP); r1.append(c)
    for i, (s, _) in enumerate(sites):
        c = copy.deepcopy(modeles[1][1]); fixe_largeur(c, wc * 2, 2); _cellule(c, s.upper(), centre="center"); r1.append(c)
    c = copy.deepcopy(modeles[1][3]); fixe_largeur(c, wc * 2, 2); _cellule(c, "TOTAUX", centre="center"); r1.append(c)
    # --- ligne 2 : sous-titres
    r2 = trs[2]
    c = copy.deepcopy(modeles[2][0]); fixe_largeur(c, w0); _cellule(c, "ESSENCE", centre="center"); r2.append(c)
    for i in range(n + 1):
        a, b = (modeles[2][1], modeles[2][2]) if i < n else (modeles[2][5], modeles[2][6])
        for m, t in ((a, "NB Billes"), (b, "Volume")):
            c = copy.deepcopy(m); fixe_largeur(c, wc); _cellule(c, t, centre="center"); r2.append(c)
    # --- données : on clone la ligne 5 du modèle (ligne-type), puis TOTAL (ligne 9)
    proto_ligne = modeles[5]
    for tr in trs[3:]:
        tbl._tbl.remove(tr)
    fin_modele = modeles[9]
    tot_site = [[0, 0.0] for _ in range(n + 1)]
    for e in lignes_ess:
        tr = OxmlElement("w:tr")
        trpr = trs[3].find(qn("w:trPr"))
        if trpr is not None:
            tr.append(copy.deepcopy(trpr))
        cells = [(proto_ligne[0], w0, nom(e), None)]
        tn, tv = 0, 0.0
        for i, (_, m) in enumerate(sites):
            nb, v = m.get(e, (0, 0.0))
            tn += nb; tv += v
            tot_site[i][0] += nb; tot_site[i][1] += v
            cells += [(proto_ligne[1], wc, entier(nb) if nb else "-", "center"), (proto_ligne[2], wc, vol(v) if v else "-", "center")]
        tot_site[n][0] += tn; tot_site[n][1] += tv
        cells += [(proto_ligne[5], wc, entier(tn), "center"), (proto_ligne[6], wc, vol(tv), "center")]
        for m, w, t, al in cells:
            c = copy.deepcopy(m); fixe_largeur(c, w); _cellule(c, t, centre=al); tr.append(c)
        tbl._tbl.append(tr)
    tr = OxmlElement("w:tr")
    trpr = trs[-1].find(qn("w:trPr")) if False else None
    cells = [(fin_modele[0], w0, "TOTAL")]
    for i in range(n + 1):
        cells += [(fin_modele[1], wc, entier(tot_site[i][0])), (fin_modele[2], wc, vol(tot_site[i][1]))]
    for m, w, t in cells:
        c = copy.deepcopy(m); fixe_largeur(c, w); _cellule(c, t, centre="center"); tr.append(c)
    tbl._tbl.append(tr)


# ---------------------------------------------------------------------------------------------
# Tableaux de synthèse (insérés à la place de « Insérer un tableau »)
# ---------------------------------------------------------------------------------------------
def _tableau_synthese(doc, p_el, modele_tbl, entetes, lignes, total, largeurs_cm):
    """Insère après p_el un tableau copié sur le style du tableau 3/4 du modèle."""
    tbl = copy.deepcopy(modele_tbl._tbl)
    nb = len(entetes)
    trs = tbl.tr_lst
    grille = tbl.tblGrid
    # grille
    for g in list(grille):
        grille.remove(g)
    tw = [int(w * 567) for w in largeurs_cm]
    for w in tw:
        g = OxmlElement("w:gridCol"); g.set(qn("w:w"), str(w)); grille.append(g)
    tbl.tblPr.find(qn("w:tblW")).set(qn("w:w"), str(sum(tw)))

    def adapter(tr, textes, gras=None, al="center"):
        base = list(tr.tc_lst)
        for tc in base[nb:]:
            tr.remove(tc)
        base = list(tr.tc_lst)
        while len(base) < nb:
            c = copy.deepcopy(base[-2 if len(base) > 1 else -1]); tr.append(c); base = list(tr.tc_lst)
        for i, tc in enumerate(base):
            tcw = tc.get_or_add_tcPr().find(qn("w:tcW")); tcw.set(qn("w:w"), str(tw[i]))
            _cellule(tc, textes[i], centre="left" if i == 0 and al != "head" else "center")

    proto = copy.deepcopy(trs[2])
    fin = trs[-1]
    adapter(trs[0], entetes, al="head")
    for tr in trs[1:-1]:
        tbl.remove(tr)
    for l in lignes:
        tr = copy.deepcopy(proto); adapter(tr, l); fin.addprevious(tr)
    adapter(fin, total)
    p_el.addnext(tbl)
    return tbl


# ---------------------------------------------------------------------------------------------
# Rapport
# ---------------------------------------------------------------------------------------------
def construire(d: dict) -> bytes:
    """
    d = {
      # --- venant de la base (automatique) ---
      "titre": "1476 1-3", "societe": "S.T.B.K", "exercice": "2025",
      "debut": date, "arret": date,
      "carnets": [(numero:int, volume:float), ...],                  # un DF10 (feuillet) = un numéro
      "abattage": {essence: (pieds, volume)},
      "preparation": {essence: (rondins, volume)},                   # préparé = billonné, abandon compris
      "exploitation": {essence: (rondins, volume)},                  # exploité = billonné hors abandon
      "evacuations": [(libelle, {essence: (rondins, volume)}), ...], # par destination (ancien format)
      "evacuations_sites": [(site, {essence: (rondins, volume)}), ...],   # par SITE (si absent : déduit de « evacuations »)
      "stock_initial": {essence: volume},
      # --- à saisir (facultatif) ---
      "ufa": "UFA 10 005, AAC 6-1", "pao_numero": "…", "pao_date": date|str,
      "emetteur": "compte utilisateur", "redige_le": date, "contributeurs": "… (Mich4Track est ajouté d'office)", "ref_numero": 1,
      "potentiel": {essence: {"code": "1301", "dme": 60, "effectif": 1200, "volume": 25000.0, "obs": ""}},
      "structure": {essence: {"60-70": 120, "70-80": 90, …}},       # → diagramme bâton
      "route_km": 12.4, "route_carte": chemin/octets image,
      "parcs": [("PF1", "712345", "456789", "obs"), …],
      "conclusion": "texte libre",
    }
    """
    if not os.path.exists(MODELE):
        raise FileNotFoundError(f"Modèle introuvable : {MODELE} (placer RAP-EXP-UFA.docx à côté de rapport_chantier.py)")
    doc = Document(MODELE)
    corps = doc.element.body
    debut, arret = d["debut"], d["arret"]
    ordre = lambda m: sorted(m, key=lambda e: -float(m[e][1]))
    nom = lambda e: (e or "Non renseignée").strip().capitalize()
    ufa = d.get("ufa") or f"titre {d['titre']}"
    pot = d.get("potentiel") or {}
    ab, pr = d["abattage"], d["preparation"]
    ex = d.get("exploitation", d["preparation"])
    a_remplir: list[str] = []

    # ---- couverture / pied de page (zones de texte) ----
    for t in corps.iter(qn("w:t")):
        if t.text == "titre":
            t.text = d.get("titre_couverture") or f"Titre {d['titre']}"
        elif t.text == "Mois Année":
            t.text = mois_annee(arret)
        elif t.text == "-26":
            t.text = f"-{arret.year % 100:02d}"
        elif t.text == "-01" and d.get("ref_numero"):
            t.text = f"-{int(d['ref_numero']):02d}"
        elif t.text == NBSP + ": ":
            t.text = NBSP + ": " + ", ".join(["Mich4Track"] + ([d["contributeurs"]] if d.get("contributeurs") else []))
    for sec in doc.sections:
        for f in (sec.footer, sec.even_page_footer, sec.first_page_footer):
            for t in f._element.iter(qn("w:t")):
                if t.text == "-26":
                    t.text = f"-{arret.year % 100:02d}"
                elif t.text == "-01" and d.get("ref_numero"):
                    t.text = f"-{int(d['ref_numero']):02d}"

    # ---- logo Mich4Track : image flottante dans le bandeau bas de la couverture, sous « Contributeurs » ----
    if os.path.exists(LOGO_M4):
        p0 = next(corps.iter(qn("w:p")))
        run = Paragraph(p0, doc._body).add_run()
        run.add_picture(LOGO_M4, width=Cm(4.6))
        inline = run._r.find(".//" + qn("wp:inline"))
        ancre = OxmlElement("wp:anchor")
        for k, v in (("distT", "0"), ("distB", "0"), ("distL", "0"), ("distR", "0"), ("simplePos", "0"), ("relativeHeight", "251700000"),
                     ("behindDoc", "0"), ("locked", "0"), ("layoutInCell", "1"), ("allowOverlap", "1")):
            ancre.set(k, v)
        sp = OxmlElement("wp:simplePos"); sp.set("x", "0"); sp.set("y", "0"); ancre.append(sp)
        for tag, off in (("wp:positionH", int(14.5 * 360000)), ("wp:positionV", int(26.1 * 360000))):
            pos = OxmlElement(tag); pos.set("relativeFrom", "page")
            o = OxmlElement("wp:posOffset"); o.text = str(off); pos.append(o); ancre.append(pos)
        for e in list(inline):
            if e.tag in (qn("wp:extent"), qn("wp:docPr"), qn("wp:cNvGraphicFramePr"), qn("a:graphic")):
                ancre.append(e)
                if e.tag == qn("wp:extent"):
                    ancre.append(OxmlElement("wp:wrapNone"))
        inline.getparent().replace(inline, ancre)

    # ---- émetteur / date de rédaction ----
    t0 = doc.tables[0]
    em = d.get("emetteur") or ""
    _cellule(t0.rows[0].cells[1]._tc, em or A_COMPLETER)
    if not em:
        a_remplir.append("émetteur")
    redige = d.get("redige_le") or date.today()
    _cellule(t0.rows[1].cells[1]._tc, date_longue(redige) if isinstance(redige, date) else str(redige))

    # ---- introduction ----
    p = _trouver(doc, "Les activités d’exploitation")
    _ecrire(p._p, f"Les activités d’exploitation dans l’{ufa}, ont démarré le {date_longue(debut)} et se sont déroulées conformément "
                  "aux exigences de l’EFIR et de l’aménagement forestier. Ce document, qui constitue le rapport annuel de l’exploitation, "
                  f"rend compte des différentes activités menées, quantitativement et qualitativement, du {date_longue(debut)} au "
                  f"{date_longue(arret)}, ainsi que des observations et perspectives.")

    # ---- Potentiel PAO ----
    p = _trouver(doc, "Voici le potentiel disponible")
    pn, pd = d.get("pao_numero"), d.get("pao_date")
    if pn:
        if isinstance(pd, str) and re.fullmatch(r"\d{4}-\d{2}-\d{2}", pd.strip()):      # AAAA-MM-JJ (base) -> 12 Janvier 2026
            pd = date.fromisoformat(pd.strip())
        pd_txt = date_longue(pd) if isinstance(pd, date) else (pd or "")
        _ecrire(p._p, f"Voici le potentiel disponible sur le PAO N°{NBSP}{pn}" + (f" du {pd_txt}" if pd_txt else "") + f"{NBSP}:")
    else:
        _ecrire(p._p, "Voici le potentiel disponible sur le PAO N° " + A_COMPLETER + f"{NBSP}:", jaune=True)
        a_remplir.append("n° et date du PAO")
    essences = sorted(set(ab) | set(pr) | set(pot) | set(ex), key=lambda e: -float((ab.get(e) or pr.get(e) or (0, 0.0))[1]))
    lignes_pot, te, tv = [], 0.0, 0.0
    for e in sorted(pot, key=lambda e: -float(pot[e].get("volume", 0))) if pot else essences:
        x = pot.get(e, {})
        te += float(x.get("effectif") or 0); tv += float(x.get("volume") or 0)
        lignes_pot.append([nom(e), str(x.get("code", "")), str(x.get("dme", "")),
                           entier(x["effectif"]) if x.get("effectif") is not None else "",
                           vol(x["volume"]) if x.get("volume") is not None else "", x.get("obs", "")])
    _remplir_tableau(doc.tables[1], lignes_pot, ["TOTAL", "", "", entier(te) if pot else "", vol(tv) if pot else "", ""], centres=(1, 2, 3, 4))
    if not pot:
        a_remplir.append("potentiel PAO (code, DME/DMA, effectifs, volume)")
    _legende(_trouver(doc, "Tableau 1.")._p, "Potentiel disponible par essence.")

    # ---- structure diamétrique ----
    p = _trouver(doc, "<Insérer la structure")
    png = _graphique_structure(d["structure"]) if d.get("structure") else None
    if png:
        _image_dans(p._p, doc, png)
    else:
        _ecrire(p._p, "[À compléter : diagramme bâton de la structure diamétrique]", jaune=True)
        a_remplir.append("structure diamétrique")

    # ---- projet routes ----
    p = _trouver(doc, "Le réseau routier")
    km = d.get("route_km")
    if km:
        _ecrire(p._p, f"Le réseau routier mis en place est d’une longueur totale de {str(km).replace('.', ',')} km. "
                      "La carte suivante présente les différentes composantes de ce projet route.")
    else:
        _ecrire(p._p, "Le réseau routier mis en place est d’une longueur totale de " + A_COMPLETER + " km. "
                      "La carte suivante présente les différentes composantes de ce projet route.", jaune=True)
        a_remplir.append("longueur du réseau routier")
    p = _trouver(doc, "<Insérer la carte")
    if d.get("route_carte"):
        _image_dans(p._p, doc, d["route_carte"])
    else:
        _ecrire(p._p, "[À compléter : carte du réseau routier]", jaune=True)
        a_remplir.append("carte du réseau routier")
    _legende(_trouver(doc, "Figure 1.")._p, "Réseau routier.")

    # ---- parcs forêts ----
    parcs = d.get("parcs") or []
    _remplir_tableau(doc.tables[2], [list(x) + [""] * (4 - len(x)) for x in parcs] or [["", "", "", ""]], None, centres=(0, 1, 2))
    if not parcs:
        a_remplir.append("parcs forêts (UTM)")
    _legende(_trouver(doc, "Tableau 2.")._p, "Parcs forêts.")

    # ---- documents sécurisés ----
    vol_carnet: dict[int, float] = {}
    for n, v in d["carnets"]:
        vol_carnet[int(n)] = vol_carnet.get(int(n), 0.0) + float(v or 0)
    plages = plages_carnets(list(vol_carnet))
    t3 = doc.tables[3]
    proto_c = copy.deepcopy(t3._tbl.tr_lst[1])
    fin_c = t3._tbl.tr_lst[-1]
    t3._tbl.remove(t3._tbl.tr_lst[1])
    tot_f, tot_v = 0, 0.0
    for a, b, nb in plages or [(None, None, 0)]:
        v = sum(x for k, x in vol_carnet.items() if a is not None and a <= k <= b)
        tr = copy.deepcopy(proto_c)
        h = tr.find(qn("w:trPr"))
        if h is not None:
            for e in h.findall(qn("w:trHeight")):
                h.remove(e)
        c = tr.tc_lst
        _cellule(c[0], "Carnet de chantier (DF10)", centre="center")
        _cellule(c[1], (f"{serie(a)} à {serie(b)}" if a != b else serie(a)) if a is not None else "-", centre="center")
        _cellule(c[2], f"{nb:02d}", centre="center")
        _cellule(c[3], vol(v), centre="center")
        fin_c.addprevious(tr)
        tot_f += nb; tot_v += v
    ct = fin_c.tc_lst
    _cellule(ct[2], f"{tot_f:02d}", centre="center")
    _cellule(ct[3], vol(tot_v), centre="center")

    # ---- abattage (taux de prélèvement = volume abattu / volume du potentiel PAO) ----
    taux = lambda e, v: pct(100 * float(v) / float(pot[e]["volume"])) if e in pot and float(pot[e].get("volume") or 0) > 0 else "-"
    tp_pot = sum(float(x.get("volume") or 0) for x in pot.values())
    taux_tot = lambda v: pct(100 * float(v) / tp_pot) if tp_pot > 0 else "-"
    _remplir_tableau(doc.tables[4], [[nom(e), entier(ab[e][0]), vol(ab[e][1]), taux(e, ab[e][1])] for e in ordre(ab)],
                     ["TOTAL", entier(sum(x[0] for x in ab.values())), vol(sum(x[1] for x in ab.values())),
                      taux_tot(sum(x[1] for x in ab.values()))], centres=(1, 2, 3))
    _legende(_trouver(doc, "Tableau 3")._p, "Abattage par essence.")

    # ---- préparation ----
    _remplir_tableau(doc.tables[5], [[nom(e), entier(pr[e][0]), vol(pr[e][1]), taux(e, pr[e][1])] for e in ordre(pr)],
                     ["TOTAL", entier(sum(x[0] for x in pr.values())), vol(sum(x[1] for x in pr.values())),
                      taux_tot(sum(x[1] for x in pr.values()))], centres=(1, 2, 3))
    _legende(_trouver(doc, "Tableau 4.")._p, "Billons obtenus par essence.")

    # ---- évacuation par site ----
    sites = d.get("evacuations_sites") or d.get("evacuations") or []
    recap: dict[str, list[float]] = {}
    for _, m in sites:
        for e, (n, v) in m.items():
            r = recap.setdefault(e, [0.0, 0.0]); r[0] += float(n); r[1] += float(v)
    if sites:
        _tableau_sites(doc.tables[6], sites, sorted(recap, key=lambda e: -recap[e][1]), nom)
    _legende(_trouver(doc, "Tableau 5.")._p, "Évacuation par site.")
    if not sites:
        _ecrire(_trouver(doc, "Tableau 5.")._p, "Tableau 5. Aucune évacuation enregistrée sur la période.")

    # ---- synthèses : potentiel résiduel ----
    p_tab = [p for p in _paragraphes_corps(doc) if p.text.strip() == "Insérer un tableau"]
    ess_all = sorted(set(ab) | set(pot), key=lambda e: -float((pot.get(e) or {}).get("volume", 0) or (ab.get(e) or (0, 0))[1]))
    L, T = [], [0.0, 0.0, 0.0]
    for e in ess_all:
        vp = float((pot.get(e) or {}).get("volume") or 0)
        va = float(ab.get(e, (0, 0.0))[1])
        L.append([nom(e), vol(vp) if pot else "-", vol(va), vol(vp - va) if pot else "-", taux(e, va)])
        T[0] += vp; T[1] += va
    _tableau_synthese(doc, p_tab[0]._p, doc.tables[4], ["Essence", "Potentiel PAO (m³)", "Abattu (m³)", "Potentiel résiduel (m³)", "Taux de prélèvement (%)"],
                      L, ["TOTAL", vol(T[0]) if pot else "-", vol(T[1]), vol(T[0] - T[1]) if pot else "-", taux_tot(T[1])],
                      [3.4, 3.1, 3.1, 3.2, 3.0])
    p_tab[0]._p.getparent().remove(p_tab[0]._p)

    # ---- synthèses : utilisation des billes (stock = initial + exploité − évacué) ----
    st0 = d.get("stock_initial", {})
    ess_b = sorted(set(pr) | set(ex) | set(recap) | set(st0), key=lambda e: -float((pr.get(e) or (0, 0))[1]))
    L, T = [], [0.0] * 5
    for e in ess_b:
        vpr, vx, ve = float(pr.get(e, (0, 0.0))[1]), float(ex.get(e, (0, 0.0))[1]), float(recap.get(e, (0, 0.0))[1])
        s0 = float(st0.get(e, 0.0))
        vals = [vpr, vpr - vx, vx, ve, s0 + vx - ve]
        if all(abs(x) < 0.0005 for x in vals):
            continue
        L.append([nom(e)] + [vol(x) for x in vals])
        for i, x in enumerate(vals): T[i] += x
    _tableau_synthese(doc, p_tab[1]._p, doc.tables[4], ["Essence", "Préparé (m³)", "Abandon (m³)", "Exploité (m³)", "Évacué (m³)", "Stock au parc (m³)"],
                      L, ["TOTAL"] + [vol(x) for x in T], [2.9, 2.6, 2.6, 2.6, 2.6, 2.7])
    p_tab[1]._p.getparent().remove(p_tab[1]._p)

    # ---- conclusion ----
    conc = d.get("conclusion")
    if not conc:
        ta = sum(x[1] for x in ab.values()); tpp = sum(x[1] for x in pr.values())
        txs = sum(x[1] for x in ex.values()); tev = sum(x[1] for x in recap.values())
        conc = (f"Au {date_longue(arret)}, {entier(sum(x[0] for x in ab.values()))} tiges ont été abattues pour un volume de {vol(ta)} m³"
                + (f", soit un taux de prélèvement de {taux_tot(ta)} du potentiel du PAO" if tp_pot > 0 else "")
                + f". La préparation a donné {entier(sum(x[0] for x in pr.values()))} billons ({vol(tpp)} m³), dont {vol(txs)} m³ exploités. "
                  f"{vol(tev)} m³ ont été évacués" + (f" vers {len(sites)} site(s)" if sites else "")
                + f", ce qui laisse un stock au parc de {vol(sum(st0.values()) + txs - tev)} m³.")
    obs = d.get("observations")
    pc = _trouver(doc, "Conclusion")
    n1 = _nouveau_para_comme(_trouver(doc, "Pour effectuer les opérations")._p, conc)
    _apres(pc._p, n1)
    if obs:
        _apres(n1, _nouveau_para_comme(n1, obs))

    for p in _paragraphes_corps(doc):
        t = p.text.strip()
        if (p.style is not None and p.style.name.startswith("Heading")) or re.match(r"^(Tableau|Figure) \d+\.", t):
            p.paragraph_format.keep_with_next = True

    buf = io.BytesIO()
    doc.save(buf)
    return buf.getvalue()


def exemple() -> dict:
    return {
        "titre": "5678", "societe": "S.T.B.K", "exercice": "2026", "debut": date(2026, 2, 3), "arret": date(2026, 10, 31),
        "ufa": "UFA 10 005, AAC 6-1", "pao_numero": "012/PAO/2026", "pao_date": date(2026, 1, 15),
        "emetteur": "NOM Prénom", "contributeurs": "Service SIG",
        "potentiel": {"AYOUS": {"code": "1101", "dme": 80, "effectif": 5200, "volume": 82000.0},
                      "SAPELLI": {"code": "1301", "dme": 80, "effectif": 4100, "volume": 61000.0},
                      "TALI": {"code": "1708", "dme": 60, "effectif": 1500, "volume": 9800.0},
                      "IROKO": {"code": "1204", "dme": 100, "effectif": 160, "volume": 2400.0}},
        "structure": {"AYOUS": {"80-90": 900, "90-100": 700, "100-110": 420, "110+": 415},
                      "SAPELLI": {"80-90": 820, "90-100": 640, "100-110": 480, "110+": 368}},
        "route_km": 14.2,
        "parcs": [("PF1", "712345", "456789", ""), ("PF2", "713010", "457120", "")],
        "carnets": [(47960 + i, 430.0) for i in range(25)] + [(49349 + i, 431.0) for i in range(10)] + [(50617, 409.3)],
        "abattage": {"AYOUS": (2435, 38673.811), "SAPELLI": (2308, 35301.384), "TALI": (838, 5418.686), "IROKO": (84, 1244.327)},
        "preparation": {"AYOUS": (4621, 38865.244), "SAPELLI": (4457, 32910.218), "TALI": (982, 5019.804), "IROKO": (164, 1134.032)},
        "exploitation": {"AYOUS": (4600, 38700.0), "SAPELLI": (4440, 32800.0), "TALI": (975, 4990.0), "IROKO": (164, 1134.032)},
        "evacuations_sites": [("Batouri", {"AYOUS": (4082, 36498.072), "SAPELLI": (628, 4713.016), "TALI": (889, 4675.447), "IROKO": (157, 1114.519)}),
                              ("Sengbot", {"AYOUS": (321, 1602.909), "SAPELLI": (3632, 27346.311)})],
        "stock_initial": {},
    }


if __name__ == "__main__":
    import sys
    sortie = sys.argv[1] if len(sys.argv) > 1 else "exemple_rapport_chantier.docx"
    open(sortie, "wb").write(construire(exemple()))
    print("OK", sortie)
