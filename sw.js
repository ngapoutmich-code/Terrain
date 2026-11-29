/* Mich4Track Terrain — cache hors ligne de la page.
   La page et ses images se lisent d'abord dans le cache (rapide, sans réseau) et se mettent à jour en arrière-plan.
   Les DONNÉES (donnees.m4terrain, terrain_version.json) ne passent jamais par ce cache : la page les gère elle-même
   (IndexedDB) et doit toujours voir la version la plus récente du serveur. */
const CACHE = "m4terrain-v5";
const COEUR = ["./", "./index.html", "./manifest.webmanifest", "./icon-192.png"];
const DONNEES = /(donnees\.m4terrain|terrain_version\.json)/;

self.addEventListener("install", (e) => {
  e.waitUntil(caches.open(CACHE).then((c) => Promise.all(COEUR.map((u) => c.add(u).catch(() => null)))).then(() => self.skipWaiting()));
});
self.addEventListener("activate", (e) => {
  e.waitUntil(caches.keys().then((ks) => Promise.all(ks.filter((k) => k !== CACHE).map((k) => caches.delete(k)))).then(() => self.clients.claim()));
});
self.addEventListener("fetch", (e) => {
  const req = e.request;
  if (req.method !== "GET") return;
  const url = new URL(req.url);
  if (url.origin !== location.origin || DONNEES.test(url.pathname)) return;        // données : réseau direct, jamais en cache
  e.respondWith(caches.open(CACHE).then(async (cache) => {
    const copie = await cache.match(req, { ignoreSearch: true });
    const reseau = fetch(req).then((r) => { if (r && r.ok) cache.put(req, r.clone()); return r; }).catch(() => null);
    return copie || (await reseau) || (req.mode === "navigate" ? cache.match("./index.html") : Response.error());
  }));
});
