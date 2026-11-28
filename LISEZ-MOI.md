# Mode terrain : mise à jour automatique des données

## Ce qui change
- Un fichier unique, toujours au même nom : `donnees.m4terrain` (+ `terrain_version.json`), publié à côté de la page terrain.
- GitHub le refait tout seul toutes les 4 heures (et à chaque modification de la page, ou sur demande).
- Le téléphone le récupère tout seul dès qu'il a du réseau (à l'ouverture, au retour du réseau, toutes les 30 min). Il ne télécharge que si le fichier est plus récent. Hors réseau, il garde la dernière copie.
- L'utilisateur saisit seulement le code d'accès (comme avant).

## Mise en route (une seule fois)
1. Dans le dépôt GitHub « Terrain » : ajouter à la racine `terrain.py`, `publier_terrain.py`, `index.html`, `sw.js` (remplace l'ancien) et `.github/workflows/terrain.yml`.
2. Settings > Pages > Source : **GitHub Actions**.
3. Settings > Secrets and variables > Actions > New repository secret :
   - `DATABASE_URL` : adresse Neon d'un compte **en lecture seule** (à créer dans Neon : un rôle avec le droit SELECT uniquement).
   - `TERRAIN_CODE` : code d'accès du terrain, **10 caractères ou plus** (le fichier est public, chiffré : c'est le code qui le protège).
   - `APP_URL` (facultatif) : adresse de l'application Mich4Track.
4. Onglet Actions > « Terrain — page et données » > Run workflow : vérifier que le run est vert.
5. Application Mich4Track, Secrets Streamlit : `[terrain] url` = adresse de la page terrain (déjà présent) et, pour le bouton « Actualiser maintenant » :
   `[github] repo = "neagpoutmich-code/Terrain"`, `token = "…"` (jeton à droit « Actions : lecture et écriture » sur ce seul dépôt), `branch = "main"`.

## À savoir
- Validité : 10 jours depuis la publication (réglable : variable `VALIDITE_JOURS` du workflow). Tant que le téléphone a du réseau de temps en temps, il n'expire jamais.
- GitHub arrête les tâches planifiées d'un dépôt public sans aucune activité pendant 60 jours : un simple changement dans le dépôt, ou un « Run workflow », les relance.
- Le fichier manuel reste disponible en secours dans Chargement > Terrain (code `[terrain] code`, qui doit être le même que `TERRAIN_CODE`).
