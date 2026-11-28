"""Publication automatique des données du mode terrain Mich4Track.

Lancé par la tâche GitHub Actions (.github/workflows/terrain.yml), jamais à la main :
  1. lit la base Neon en LECTURE SEULE ;
  2. fabrique le fichier chiffré « donnees.m4terrain » (même format M4T1 que l'application, lu par la page terrain) ;
  3. écrit « terrain_version.json » (dates en clair, sans donnée forestière) : la page le consulte d'abord, et ne télécharge
     le fichier que s'il est plus récent que sa copie.

Variables d'environnement (secrets GitHub) :
  DATABASE_URL    adresse de connexion Neon d'un compte en lecture seule (postgresql://…)
  TERRAIN_CODE    code d'accès du terrain (celui que les utilisateurs saisissent sur le téléphone) — 10 caractères au moins
  APP_URL         (facultatif) adresse de l'application Mich4Track, pour l'interrupteur « En ligne »
  VALIDITE_JOURS  (facultatif) durée de validité du fichier, 10 jours par défaut

Usage : python publier_terrain.py <dossier_de_sortie>
"""
from __future__ import annotations

import json
import os
import sys
from datetime import datetime
from pathlib import Path
from zoneinfo import ZoneInfo

import psycopg2
import psycopg2.extras

import terrain

FUSEAU = ZoneInfo("Africa/Douala")          # les dates du fichier sont lues en heure locale par la page : même fuseau que le terrain


def _lecteur(url: str):
    conn = psycopg2.connect(url, connect_timeout=60)
    conn.set_session(readonly=True, autocommit=True)      # aucune écriture possible, aucune transaction à bloquer

    def q(sql: str, params=None) -> list[dict]:
        with conn.cursor(cursor_factory=psycopg2.extras.RealDictCursor) as cur:
            cur.execute(sql, params)
            return [dict(r) for r in cur.fetchall()]
    return conn, q


def _distincts(q, table: str, colonne: str, nettoyer=lambda v: v) -> list[str]:
    """Valeurs distinctes non vides d'une colonne ; liste vide si la table ou la colonne n'existe pas."""
    try:
        if not q("SELECT 1 FROM information_schema.columns WHERE table_schema = 'public' AND table_name = %s AND column_name = %s",
                 [table, colonne]):
            return []
        return [nettoyer(" ".join(str(r["v"]).split())) for r in
                q(f"SELECT DISTINCT TRIM({colonne}) AS v FROM public.{table} WHERE TRIM(COALESCE({colonne},'')) <> ''")]
    except Exception:
        return []


def main() -> int:
    sortie = Path(sys.argv[1] if len(sys.argv) > 1 else "_donnees")
    sortie.mkdir(parents=True, exist_ok=True)
    code = os.environ.get("TERRAIN_CODE", "")
    if len(code) < 10 or len(set(code)) < 5:
        print("TERRAIN_CODE trop court : le fichier est public (chiffré), utilisez 10 caractères au moins, mélangés.", file=sys.stderr)
        return 2
    url = os.environ.get("DATABASE_URL", "")
    if not url:
        print("DATABASE_URL absent.", file=sys.stderr)
        return 2
    validite = int(os.environ.get("VALIDITE_JOURS") or 10)
    app_url = (os.environ.get("APP_URL") or "").strip()

    conn, q = _lecteur(url)
    try:
        camions = _distincts(q, "billonnage", "camion") + _distincts(q, "mobile_exports", "camion")
        chauffeurs = _distincts(q, "billonnage", "chauffeur") + _distincts(q, "mobile_exports", "chauffeur")
        destinations = _distincts(q, "mobile_exports", "destination")
        sites = _distincts(q, "billonnage", "site", str.upper)
        maintenant = datetime.now(FUSEAU).replace(tzinfo=None, microsecond=0)
        donnees = terrain.construire_donnees(q, genere_par="Mise à jour automatique", camions=camions, chauffeurs=chauffeurs,
                                             destinations=destinations, sites=sites, maintenant=maintenant,
                                             validite_jours=validite, app_url=app_url)
    finally:
        conn.close()

    octets = terrain.fabriquer_fichier(donnees, code)
    (sortie / "donnees.m4terrain").write_bytes(octets)
    version = {"v": 1, "gen": donnees["gen"], "expire": donnees["expire"], "jours": donnees["jours"], "par": donnees["par"],
               "app": donnees["app_url"], "nb": len(donnees["bi"]["r"]), "taille": len(octets)}
    (sortie / "terrain_version.json").write_text(json.dumps(version, ensure_ascii=False), encoding="utf-8")
    print(f"Données terrain publiées : {version['nb']} billes · {len(octets) / 1024:.0f} Ko · valable jusqu'au {version['expire']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
