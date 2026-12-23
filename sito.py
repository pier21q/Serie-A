"""Sito di Serie A Live su GitHub Pages: la versione tascabile.

GitHub Pages fa solo da vetrina, i dati li prende e li calcola l'app. Il sito sta nel ramo "sito" del
repository e lo aggiorna GitHub Actions ogni 15 minuti, anche con il Mac spento (vedi server.py --cloud e
.github/workflows/aggiorna.yml). Il commit è sempre uno solo, sovrascritto ogni volta, così il repository
non cresce. Lo stesso vale per il ramo "dati", da cui riparte ogni aggiornamento. Il ramo "storico" invece
tiene tutte le versioni dello storico dei pronostici: una copia a ogni pronostico al calcio d'inizio o
risultato nuovo (dal 03/12/2026; prima una al giorno).

    python sito.py codice   carica nel ramo main il codice dell'app (da rifare dopo ogni modifica)
    python sito.py dati     carica nel ramo "dati" i dati del Mac, al posto di quelli su GitHub
    python sito.py sito <cartella>   (solo nel workflow di GitHub) manda il ramo "sito" una volta a fine giro
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ICON = ROOT / "Icona Serie A.png"
# le leghe dell'app (le chiavi di server.LEGHE): icone e stemmi di ognuna vanno su GitHub con il codice
LEGHE_KEY = ("serie-a", "premier", "liga", "bundesliga", "ligue1", "eredivisie", "portugal", "superlig", "champions",
             "serie-b", "liga2", "championship", "europa", "conference")
# quello che serve a GitHub Actions per aggiornare il sito: va nel ramo main
CODICE = ["server.py", "espn.py", "model.py", "combo.py", "storico.py", "chicche.py", "fonti.py", "statistiche.py", "letture.py", "europa.py", "controlli.py", "verifica.py", "autotaratura.py", "sito.py", "tascabile.html", "Icona Serie A.png",
          "requirements.txt", "caratteri/archivo.woff2", "caratteri/OFL.txt"] + [f"icone/{k}-{n}.png" for k in LEGHE_KEY
                            for n in (180, 192, 512)] + [f"stemmi/{k}.png" for k in LEGHE_KEY] \
    + [f"stemmi/sito/{k}.png" for k in LEGHE_KEY] \
    + [p.relative_to(ROOT).as_posix() for p in sorted((ROOT / "tests").glob("*.py"))
       + sorted(q for q in (ROOT / "tests" / "dati_prova").rglob("*") if q.is_file() and q.suffix in (".json", ".py"))]   # il workflow li lancia prima di ogni giro, con i dati di prova
# colore della barra del browser e della schermata Home per lega (il resto dei colori sta in tascabile.html)
THEME = {"serie-a": "#0B3D91", "premier": "#37003C", "liga": "#C8231B", "bundesliga": "#B0040F", "ligue1": "#091C3E",
         "eredivisie": "#E65100", "portugal": "#00553A", "superlig": "#16161C", "champions": "#0A1A4A",
         "serie-b": "#0A3B2A", "liga2": "#063B3F", "championship": "#0A1A4A", "europa": "#2B1606", "conference": "#06331A"}
CLOUD_FILES = {"cloud/aggiorna.yml": ".github/workflows/aggiorna.yml", "cloud/README.md": "README.md"}
# i dati da cui riparte ogni aggiornamento su GitHub: vanno nel ramo "dati". Le rose del fanta no: il fanta sta solo
# sul Mac (scelta dell'utente del 30/09/2026) e il repository è pubblico
DATI = ["history.json", "cache/data.json", "cache/squads.json", "cache/prior.json", "cache/matches.json",
        "cache/taratura.json", "cache/taratura-copia.json", "cache/coaches.json", "cache/espn.json", "cache/fonti.json", "cache/giocatori.json", "cache/marcatori.json",
        "cache/opta.json", "cache/fantacalcio-statistiche.json", "cache/understat-*.json",
        # Champions: forza delle squadre europee e partite dei campionati (europa.py)
        "cache/forza.json", "cache/uefa.json", "cache/mondo/*.json", "cache/img/*.png"]
# le cartelle delle leghe nel ramo "dati" (la Serie A in cima, come in server.LEGHE): «sito.py dati» le carica tutte,
# se no il push forzato cancellerebbe da GitHub le 8 che mancano (revisione dell'08/11/2026)
LEGHE_DIR = ["", "premier", "liga", "bundesliga", "ligue1", "eredivisie", "portugal", "superlig", "champions",
             "serie-b", "liga2", "championship", "europa", "conference"]
DATI_IGNORA = "cache/img/\n*.tmp\nfotografia.json\nfanta.json\n"

# preload di pagina.json (03/12/2026): il browser lo scarica insieme alla pagina invece che dopo; tascabile.html lo legge
# con una fetch nello stesso modo (cors, senza opzioni di cache) per riusare proprio quella lettura.
# HEAD resta aperto: prepara ci mette dentro titolo, caratteri e stile di tascabile.html (tutto quello che sta prima di
# </style>) e solo dopo chiude l'intestazione e apre <body> (03/12/2026: prima finivano nel <body>, HTML non valido)
HEAD = """<!doctype html>
<html lang="it"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<link rel="preload" href="pagina.json" as="fetch" crossorigin>
<link rel="preload" href="archivo.woff2" as="font" type="font/woff2" crossorigin>
<meta name="robots" content="noindex,nofollow">
<meta name="theme-color" content="#0F1B2D">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-title" content="Serie A">
<link rel="apple-touch-icon" href="icona-180.png">
<link rel="icon" type="image/png" href="stemma.png">
<link rel="manifest" href="manifest.webmanifest">
<style>:root{padding-top:env(safe-area-inset-top,0px);padding-bottom:env(safe-area-inset-bottom,0px)}body{margin:0}img{max-width:100%}[hidden]{display:none!important}</style>
"""
BODY = "\n</head><body>\n"
TAIL = "\n</body></html>\n"
MANIFEST = {"name": "Serie A Tascabile", "short_name": "Serie A", "start_url": "./", "scope": "./", "display": "standalone",
            "background_color": "#050A14", "theme_color": "#0F1B2D",
            "icons": [{"src": "icona-192.png", "sizes": "192x192", "type": "image/png"},
                      {"src": "icona-512.png", "sizes": "512x512", "type": "image/png"}]}


def firma(snap):
    """Impronta dei dati (senza gli orari di generazione) e della pagina: cambia solo se c'è qualcosa di nuovo."""
    s = {k: v for k, v in snap.items() if k not in ("generatedAt", "statsAt")}
    h = hashlib.sha1(json.dumps(s, sort_keys=True, ensure_ascii=False).encode())
    h.update((ROOT / "tascabile.html").read_bytes())
    return h.hexdigest()


def riduci(src, dst, size, square=False):
    """Immagine ridotta con sips (Mac). Su GitHub sips non c'è: si copia l'originale (serve solo per una squadra nuova)."""
    if shutil.which("sips"):
        size_args = ["-z", str(size), str(size)] if square else ["-s", "format", "png", "-Z", str(size)]
        subprocess.run(["sips", *size_args, str(src), "--out", str(dst)], capture_output=True)
    else:
        shutil.copyfile(src, dst)


def loghi(site, snap, img_dir):
    """Loghi delle squadre (da quelli già scaricati dall'app), ridotti a 96 pixel: restituisce le squadre che ce l'hanno."""
    out_dir = site / "loghi"
    out_dir.mkdir(parents=True, exist_ok=True)
    have = []
    for tid in snap.get("teams") or {}:
        src = next((img_dir / f"team-{tid}.{ext}" for ext in ("png", "webp", "jpg") if (img_dir / f"team-{tid}.{ext}").exists()), None)
        dst = out_dir / f"{tid}.png"
        if src and (not dst.exists() or dst.stat().st_mtime < src.stat().st_mtime):
            riduci(src, dst, 96)
        if dst.exists():
            have.append(str(tid))
    return have


def sintesi(snap, giorni=4):
    """Riassunto di una lega per la schermata con tutte le leghe (pagina del Mac e sito): prime tre con la forma,
    partite in corso al momento della fotografia e partite dei prossimi giorni con il pronostico. Si ricava dalla
    fotografia, senza altri calcoli."""
    T, lg = snap.get("teams") or {}, snap.get("league") or {}
    tm = lambda tid: {"id": str(tid), "n": (T.get(str(tid)) or {}).get("name"), "c": (T.get(str(tid)) or {}).get("color")}
    st = sorted(snap.get("standings") or [], key=lambda r: r.get("pos") or 99)
    fx = sorted(snap.get("fixtures") or [], key=lambda f: f["start"])
    n = len(st)
    return {"key": lg.get("key"), "name": lg.get("name"), "dir": lg.get("dir"), "espn": lg.get("espn"), "cup": bool(lg.get("cup")),
            "at": snap.get("generatedAt"), "round": fx[0].get("round") if fx else None,
            "roundName": (snap.get("roundNames") or {}).get(str(fx[0].get("round"))) if fx else None,
            "played": len(snap.get("played") or []), "total": n * (lg.get("cupRounds") or 8) // 2 if lg.get("cup") else n * (n - 1),
            "top": [dict(tm(r["team"]), pts=r["pts"], p=r["p"], f=(T.get(str(r["team"])) or {}).get("form") or []) for r in st[:3]],
            "next": [{"id": f["id"], "espn": f.get("espn"), "start": f["start"], "round": f.get("round"), "h": tm(f["home"]),
                      "a": tm(f["away"]), "p1": f["p1"], "px": f["px"], "p2": f["p2"],
                      "score": [((f.get("pick") or {}).get("score") or {}).get(k) for k in ("i", "j")],
                      "xg": round(f["lh"] + f["la"], 2), "btts": f.get("btts"), "o25": f.get("over25")}
                     for f in fx if f["start"] - fx[0]["start"] < giorni * 86400][:14],
            "live": [dict(e, h=tm(e["home"]), a=tm(e["away"])) for e in snap.get("live") or []]}


def prepara(site, snap, img_dir=None, league="Serie A"):
    """Scrive nella cartella del sito la pagina, i dati, l'icona e il manifest (per la schermata Home). Ogni lega ha
    la sua cartella (la Serie A in cima al sito, la Premier League in /premier/)."""
    site.mkdir(parents=True, exist_ok=True)
    if img_dir:
        snap = dict(snap, logos=loghi(site, snap, img_dir))
    short = league if len(league) <= 12 else league.split()[0]   # nome sotto l'icona della schermata Home
    page = (ROOT / "tascabile.html").read_text(encoding="utf-8").replace("__DATI__", "null")
    page = page.replace("<title>Serie A Tascabile</title>", f"<title>{league} Tascabile</title>")
    page = re.sub(r'\s*<div class="icona">.*?</div>', "", page, count=1, flags=re.S)   # sul sito l'icona c'è già
    key = (snap.get("league") or {}).get("key") or "serie-a"
    head = HEAD.replace('content="Serie A">', f'content="{short}">').replace('<html lang="it">', f'<html lang="it" data-lega="{key}">')
    head = head.replace('<meta name="theme-color" content="#0F1B2D">', f'<meta name="theme-color" content="{THEME.get(key, "#0F1B2D")}">')
    cut = page.index("</style>") + len("</style>")   # titolo, caratteri e stile della pagina vanno nell'intestazione
    (site / "index.html").write_text(head + page[:cut] + BODY + page[cut:].lstrip("\n") + TAIL, encoding="utf-8")
    (site / "dati.json").write_text(json.dumps(snap, ensure_ascii=False, separators=SEP), encoding="utf-8")   # tutto: lo legge l'app iPhone
    leggera(site, snap)
    # riassunto leggero della lega: lo legge la schermata con tutte le leghe, da qualsiasi lega
    (site / "sintesi.json").write_text(json.dumps(sintesi(snap), ensure_ascii=False, separators=SEP), encoding="utf-8")
    manifest = dict(MANIFEST, name=f"{league} Tascabile", short_name=short, theme_color=THEME.get(key, "#0F1B2D"))
    (site / "manifest.webmanifest").write_text(json.dumps(manifest, ensure_ascii=False, indent=1), encoding="utf-8")
    (site / ".nojekyll").write_text("", encoding="utf-8")
    (site / "robots.txt").write_text("User-agent: *\nDisallow: /\n", encoding="utf-8")
    # carattere servito dal sito (06/12/2026): Archivo ridotto una volta sul Mac con fonttools (larghezze 66-100,
    # pesi 300-900, latino con le lettere di tutte le leghe), 77 KB invece del CSS di Google Fonts che bloccava il
    # disegno. Licenza OFL in caratteri/OFL.txt.
    font = ROOT / "caratteri" / "archivo.woff2"
    if font.exists() and (not (site / "archivo.woff2").exists() or (site / "archivo.woff2").read_bytes() != font.read_bytes()):
        shutil.copyfile(font, site / "archivo.woff2")
    # lo stemma ufficiale nell'intestazione: sul sito la copia ridotta di stemmi/sito/ (06/12/2026: 108 pixel e 256
    # colori, rifatta una volta sul Mac; da 141 KB a 37 KB per le 14 leghe), se no l'originale
    stemma = next((p for p in (ROOT / "stemmi" / "sito" / f"{key}.png", ROOT / "stemmi" / f"{key}.png") if p.exists()), None)
    if stemma and (not (site / "stemma.png").exists() or (site / "stemma.png").read_bytes() != stemma.read_bytes()):
        shutil.copyfile(stemma, site / "stemma.png")
    for size in (180, 192, 512):   # l'icona della lega (emblemi.py), se no quella dell'app
        out, src = site / f"icona-{size}.png", ROOT / "icone" / f"{key}-{size}.png"
        if src.exists():
            if not out.exists() or out.read_bytes() != src.read_bytes():
                shutil.copyfile(src, out)
        elif not out.exists() and ICON.exists():
            riduci(ICON, out, size, square=True)


# pagina.json (03/12/2026, peso del sito): dati.json senza i dettagli delle partite, che la pagina legge solo quando apre
# una partita o la scheda di un giocatore (partite/<id>.json). Nella lista restano 1X2, pronostico, giocate consigliate e
# i nomi dei giocatori in formazione (per la ricerca). Serie A: 1,48 MB -> circa la metà alla prima apertura.
# dati.json resta intero per l'app iPhone.
SEP = (",", ":")   # JSON compatto (06/12/2026): circa il 13% di byte in meno, stessi dati
P_LISTA = ("home", "away", "start", "round", "p1", "px", "p2", "lh", "la", "pick", "tie", "cup", "neutral", "eventId",
           "btts", "over15", "over25", "over35", "cards", "csH", "csA", "market", "mkStrength", "baseH", "baseA", "referee")


def leggera(site, snap):
    cartella = site / "partite"
    cartella.mkdir(exist_ok=True)
    fixtures, scritti = [], set()
    for f in snap.get("fixtures") or []:
        P = f.get("P")
        if not isinstance(P, dict) or f.get("id") is None:
            fixtures.append(f)
            continue
        nome = f"{f['id']}.json"
        (cartella / nome).write_text(json.dumps(P, ensure_ascii=False, separators=SEP), encoding="utf-8")
        scritti.add(nome)
        corto = {k: P[k] for k in P_LISTA if k in P}
        # probabilità del risultato indicato (07/12/2026): la scheda della giornata la scrive sotto il punteggio previsto,
        # che da solo sembrava un risultato certo
        sc = (P.get("pick") or {}).get("score") or {}
        v = next((x for x in P.get("scores") or [] if x.get("i") == sc.get("i") and x.get("j") == sc.get("j")), None)
        if v and v.get("v") is not None:
            corto["scoreP"] = v["v"]
        bets = P.get("bets") or {}
        corto["bets"] = {k: bets[k] for k in ("picks", "lo", "hi", "n") if k in bets}
        corto["players"] = {lato: [{"id": x.get("id"), "name": x.get("name")} for x in (P.get("players") or {}).get(lato) or []]
                            for lato in ("home", "away")}
        corto["_lite"] = 1
        fixtures.append(dict(f, P=corto))
    for vecchio in cartella.glob("*.json"):   # partite uscite dalla fotografia
        if vecchio.name not in scritti:
            vecchio.unlink()
    # storico (06/12/2026): le partite (circa 140 KB in Serie A) vanno in storico-partite.json (nome diverso dallo storico.json del ramo «storico»), che la pagina legge dopo la prima
    # vista; in pagina.json resta il riassunto, con _lite
    hist = snap.get("history")
    if isinstance(hist, dict) and isinstance(hist.get("items"), list):
        (site / "storico-partite.json").write_text(json.dumps(hist["items"], ensure_ascii=False, separators=SEP), encoding="utf-8")
        hist = dict({k: v for k, v in hist.items() if k != "items"}, _lite=1)
    lista = dict(snap, fixtures=fixtures)
    if hist is not None:
        lista["history"] = hist
    (site / "pagina.json").write_text(json.dumps(lista, ensure_ascii=False, separators=SEP), encoding="utf-8")


def git(site, *args, timeout=90):
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0")   # senza credenziali salvate fallisce invece di restare in attesa
    r = subprocess.run(["git", "-C", str(site), *args], capture_output=True, text=True, timeout=timeout, env=env)
    return r.returncode, (r.stdout + r.stderr).strip()


def collega(site, remote):
    """Crea il repository locale (una volta) e lo collega a quello su GitHub."""
    site.mkdir(parents=True, exist_ok=True)
    if not (site / ".git").exists():
        git(site, "init", "-q", "-b", "main")
        git(site, "config", "user.name", "Serie A Live")
        git(site, "config", "user.email", "serie-a-live@users.noreply.github.com")
    code, url = git(site, "remote", "get-url", "origin")
    if code != 0:
        git(site, "remote", "add", "origin", remote)
    elif url != remote:
        git(site, "remote", "set-url", "origin", remote)


def salva(site):
    """Un solo commit con lo stato attuale del sito."""
    git(site, "add", "-A")
    if git(site, "rev-parse", "--verify", "-q", "HEAD")[0] == 0:
        return git(site, "commit", "-q", "--amend", "--no-edit", "--allow-empty")
    return git(site, "commit", "-q", "-m", "Serie A Live")


def pubblica(site, branches=("main",), lease=False):
    """Manda il commit ai rami indicati. Con lease non sovrascrive un ramo cambiato da altri nel frattempo.
    Su GitHub (SERIEA_SITO_PUSH=fine, nel workflow) il ramo "sito" non si manda qui: ogni lega fa solo il suo commit
    e il workflow lo manda una volta a fine giro (pubblica_sito_finale). Prima erano 14 push per giro, contro il
    limite di 10 pubblicazioni l'ora di GitHub Pages (rimedio 14 di AFFIDABILITA.md, 03/12/2026)."""
    salva(site)
    if os.environ.get("SERIEA_SITO_PUSH") == "fine" and list(branches) == ["sito"]:
        return True, "Sito pronto: lo pubblica il workflow a fine giro"
    code, out = git(site, "push", "-q", "--force-with-lease" if lease else "-f", "origin", *[f"HEAD:{b}" for b in branches])
    return code == 0, out


def pubblica_sito_finale(site, branch="sito", tentativi=3, attesa=20):
    """A fine giro su GitHub: un solo push del sito con le pagine di tutte le leghe, con 3 tentativi a 20 secondi.
    -> (riuscito, messaggio). Se non riesce il workflow esce con errore (giro rosso)."""
    out = ""
    for n in range(1, tentativi + 1):
        code, out = git(site, "push", "-q", "-f", "origin", f"HEAD:{branch}", timeout=180)
        if code == 0:
            return True, "Sito pubblicato" + (f" al tentativo {n}" if n > 1 else "")
        print(f"Sito non pubblicato (tentativo {n} di {tentativi}): {out[-300:]}", flush=True)
        if n < tentativi:
            time.sleep(attesa)
    return False, f"Sito non pubblicato dopo {tentativi} tentativi: {out[-300:]}"


# ---------- protezione dello storico dei pronostici (rimedio 2 di AFFIDABILITA.md, 03/12/2026) ----------
# Lo storico non si può ricreare. Le partite non si tolgono mai (storico.update_history e merge_history aggiungono
# soltanto): uno storico nuovo che non si legge, o a cui manca una partita della versione precedente, è un guasto e
# non va su GitHub.
GUARDIA = "Storico rifiutato"


def partite_storico(testo):
    """Id delle partite di uno storico (bytes o testo JSON), o None se non si legge."""
    try:
        h = json.loads(testo)
        m = h.get("matches") if isinstance(h, dict) else None
        return set(m) if isinstance(m, dict) else None
    except (ValueError, TypeError, AttributeError):
        return None


def confronta_storico(nuovo, vecchio):
    """nuovo, vecchio: contenuti (bytes) dello storico; vecchio None se non c'era. -> (va bene, messaggio)."""
    n = partite_storico(nuovo) if nuovo is not None else None
    if n is None:
        return False, f"{GUARDIA}: il file nuovo non si legge"
    v = partite_storico(vecchio) if vecchio is not None else None
    if v is None:
        return True, f"Storico di {len(n)} partite (nessuna versione precedente leggibile da confrontare)"
    manca = v - n
    if manca:
        return False, (f"{GUARDIA}: {len(n)} partite contro {len(v)} della versione precedente, ne mancano {len(manca)} "
                       f"(per esempio {', '.join(sorted(manca)[:3])})")
    return True, f"Storico di {len(n)} partite ({len(n) - len(v)} nuove)"


def guardia_storico(repo, path):
    """Prima del push del ramo "dati": lo storico in `path` contro quello dell'ultimo commit del repository `repo`
    (cioè com'era all'inizio del giro). Se non va bene rimette quello del commit e restituisce False: il resto dei
    dati si salva lo stesso, lo storico resta quello buono."""
    path = Path(path)
    rel = os.path.relpath(path, repo)
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
    r = subprocess.run(["git", "-C", str(repo), "show", f"HEAD:./{rel}"], capture_output=True, timeout=60, env=env)
    vecchio = r.stdout if r.returncode == 0 else None
    nuovo = path.read_bytes() if path.exists() else None
    if nuovo is None and vecchio is None:
        return True, "Nessuno storico"
    ok, msg = confronta_storico(nuovo, vecchio)
    if not ok and vecchio is not None:
        path.write_bytes(vecchio)
        msg += ": rimesso quello di prima"
    return ok, msg


def pubblica_file(remote, branch, files, msg):
    """Carica dei file in un ramo a parte del repository, con un solo commit sovrascritto ogni volta. Serve per i dati
    Opta: da GitHub Opta Analyst non risponde (403), dal Mac sì, quindi li carica il Mac. files: {nome: percorso}."""
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp) / "file"
        dest.mkdir()
        for name, src in files.items():
            shutil.copyfile(src, dest / name)
        git(dest, "init", "-q", "-b", branch)
        git(dest, "config", "user.name", "Serie A Live")
        git(dest, "config", "user.email", "serie-a-live@users.noreply.github.com")
        git(dest, "remote", "add", "origin", remote)
        git(dest, "add", "-A")
        git(dest, "commit", "-q", "-m", msg)
        code, out = git(dest, "push", "-q", "-f", "origin", f"HEAD:{branch}")
        return code == 0, out


def copia_storico(repo, src, msg, branch="storico", name="storico.json"):
    """Aggiunge una versione di src al ramo `branch`, che al contrario di "dati" tiene tutte le versioni.
    Usa il repository già scaricato in `repo` (e le sue credenziali), senza toccarne i file. Non aggiunge uno storico
    che non si legge o a cui manca una partita dell'ultima copia (confronta_storico): il messaggio comincia con GUARDIA."""
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
    run = lambda *a, inp=None: subprocess.run(["git", "-C", str(repo), *a], input=inp, capture_output=True, text=True,
                                             timeout=90, env=env)
    parent = run("rev-parse", "FETCH_HEAD").stdout.strip() if run("fetch", "-q", "--depth=1", "origin", branch).returncode == 0 else None
    blob = run("hash-object", "-w", str(src)).stdout.strip()
    if parent and run("rev-parse", f"{parent}:{name}").stdout.strip() == blob:
        return True, "Storico già salvato"
    prima = run("show", f"{parent}:{name}") if parent else None
    ok, perche = confronta_storico(Path(src).read_bytes(), prima.stdout if prima and prima.returncode == 0 else None)
    if not ok:
        return False, perche + f" (ramo {branch})"
    tree = run("mktree", inp=f"100644 blob {blob}\t{name}\n").stdout.strip()
    commit = run("commit-tree", tree, *(["-p", parent] if parent else []), "-m", msg).stdout.strip()
    if not commit:
        return False, "Copia dello storico non creata"
    r = run("push", "-q", "origin", f"{commit}:refs/heads/{branch}")
    return r.returncode == 0, "Copia dello storico salvata" if r.returncode == 0 else (r.stdout + r.stderr).strip()


def pubblica_codice(remote):
    """Copia il codice dell'app nel ramo main del repository, da dove lo prende GitHub Actions."""
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp) / "codice"
        env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
        r = subprocess.run(["git", "clone", "-q", "--depth", "1", "-b", "main", remote, str(dest)],
                           capture_output=True, text=True, env=env)
        if r.returncode != 0:
            return False, (r.stdout + r.stderr).strip()
        git(dest, "config", "user.name", "Serie A Live")
        git(dest, "config", "user.email", "serie-a-live@users.noreply.github.com")
        git(dest, "rm", "-rq", "--ignore-unmatch", ".")   # nel ramo main ci va solo il codice
        for name in CODICE:
            (dest / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, dest / name)
        for src, name in CLOUD_FILES.items():
            (dest / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / src, dest / name)
        git(dest, "add", "-A")
        if git(dest, "diff", "--cached", "--quiet")[0] == 0:
            return True, "Il codice su GitHub è già aggiornato"
        git(dest, "commit", "-q", "-m", "Aggiorna il codice di Serie A Live")
        code, out = git(dest, "push", "-q", "origin", "HEAD:main")
        return code == 0, "Codice caricato su GitHub" if code == 0 else out


def pubblica_dati(data_dir, remote):
    """Carica nel ramo "dati" i dati del Mac, sovrascrivendo quelli su GitHub (per partire o ripartire da capo)."""
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp) / "dati"
        dest.mkdir()
        manca = [d or "serie-a" for d in LEGHE_DIR
                 if not ((data_dir / d / "history.json").exists() and (data_dir / d / "cache" / "data.json").exists())]
        if manca:   # meglio fermarsi che cancellare da GitHub una lega che sul Mac non c'è
            return False, "Sul Mac mancano i dati di: " + ", ".join(manca) + ". Niente caricato."
        for lega in LEGHE_DIR:
            base = data_dir / lega
            for pattern in DATI:
                for src in sorted(base.glob(pattern)):
                    out = dest / src.relative_to(data_dir)
                    out.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(src, out)
            extra = dest / lega / "cache" / "fonti.json"
            if extra.exists():   # al primo giro su GitHub si riscarica e si ripubblica tutto: si vede subito se qualcosa non va
                e = json.loads(extra.read_text(encoding="utf-8"))
                # "salute" e "storicoSig": la memoria delle fonti e della copia dello storico è di GitHub, non del Mac
                for k in ("usAt", "wikiAt", "rosterAt", "siteAt", "siteSig", "salute", "storicoSig"):
                    e.pop(k, None)
                extra.write_text(json.dumps(e, ensure_ascii=False), encoding="utf-8")
        (dest / ".gitignore").write_text(DATI_IGNORA, encoding="utf-8")
        git(dest, "init", "-q", "-b", "dati")
        git(dest, "config", "user.name", "Serie A Live")
        git(dest, "config", "user.email", "serie-a-live@users.noreply.github.com")
        git(dest, "remote", "add", "origin", remote)
        salva(dest)
        code, out = git(dest, "push", "-q", "-f", "origin", "HEAD:dati")
        return code == 0, "Dati caricati su GitHub" if code == 0 else out


if __name__ == "__main__":
    if sys.argv[1:2] == ["sito"] and len(sys.argv) == 3:   # nel workflow: non serve sito.json
        ok, msg = pubblica_sito_finale(Path(sys.argv[2]))
        print(msg if ok else "::error::" + msg.replace("\n", " "), flush=True)
        sys.exit(0 if ok else 1)
    data_dir = Path(os.environ.get("SERIEA_DATA_DIR") or Path.home() / "Library" / "Application Support" / "Serie A Live")
    remote = json.loads((data_dir / "sito.json").read_text(encoding="utf-8"))["remote"]
    if sys.argv[1:] == ["codice"]:
        ok, msg = pubblica_codice(remote)
    elif sys.argv[1:] == ["dati"]:
        ok, msg = pubblica_dati(data_dir, remote)
    else:
        ok, msg = False, __doc__
    print(msg)
    sys.exit(0 if ok else 1)
