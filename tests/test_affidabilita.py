"""Test dei rimedi di affidabilità operativa (03/12/2026, AFFIDABILITA.md rimedi 2, 3, 4, 5 e 14).
`$PY -m unittest discover tests` dalla cartella del progetto; girano anche su GitHub prima di ogni giro.
Tutto in cartelle temporanee, con repository git locali al posto di GitHub e la rete spenta: nessuna scrittura sui dati
veri, nessuna richiesta esterna."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import textwrap
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import sito  # noqa: E402
import controlli  # noqa: E402
import model  # noqa: E402  (storico.py è un suo pezzo: model.merge_history)


def git(cwd, *args):
    r = subprocess.run(["git", "-C", str(cwd), *args], capture_output=True, text=True,
                       env=dict(os.environ, GIT_TERMINAL_PROMPT="0"))
    if r.returncode:
        raise RuntimeError(f"git {' '.join(args)}: {r.stdout}{r.stderr}")
    return r.stdout.strip()


def storico(n, start=1):
    """Storico finto con n partite (id start..start+n-1), tutte con il pronostico al calcio d'inizio."""
    return {"matches": {str(i): {"id": i, "start": 1_700_000_000 + i, "home": {"id": 1}, "away": {"id": 2},
                                 "final": {"p1": .4, "px": .3, "p2": .3, "lineups": "probabile"}}
                        for i in range(start, start + n)}}


def scrivi(path, obj):
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(obj), encoding="utf-8")


def remoto(tmp, branch, files):
    """Repository «GitHub» finto (bare) con un ramo che contiene files {nome: oggetto JSON}; -> percorso."""
    bare, work = Path(tmp) / "remoto.git", Path(tmp) / "semina"
    if not bare.exists():
        git(tmp, "init", "-q", "--bare", str(bare))
    work.mkdir()
    git(work, "init", "-q", "-b", branch)
    git(work, "config", "user.name", "Prova")
    git(work, "config", "user.email", "prova@example.invalid")
    for name, obj in files.items():
        scrivi(work / name, obj) if not isinstance(obj, str) else (work / name).write_text(obj, encoding="utf-8")
    git(work, "add", "-A")
    git(work, "commit", "-q", "-m", "inizio")
    git(work, "push", "-q", str(bare), f"HEAD:{branch}")
    shutil.rmtree(work)
    return bare


def clona(bare, branch, dest):
    subprocess.run(["git", "clone", "-q", "--depth", "1", "-b", branch, f"file://{bare}", str(dest)], check=True,
                   capture_output=True)
    git(dest, "config", "user.name", "Prova")
    git(dest, "config", "user.email", "prova@example.invalid")
    return Path(dest)


def partite_nel_ramo(bare, branch, name):
    return len(json.loads(git(bare, "show", f"{branch}:{name}"))["matches"])


class GuardiaStorico(unittest.TestCase):
    """Rimedio 2: uno storico che non si legge o più piccolo non parte."""

    def test_confronto(self):
        a, b = json.dumps(storico(3)).encode(), json.dumps(storico(2)).encode()
        self.assertTrue(sito.confronta_storico(a, b)[0])
        self.assertTrue(sito.confronta_storico(a, None)[0])
        ok, msg = sito.confronta_storico(b, a)
        self.assertFalse(ok)
        self.assertTrue(msg.startswith(sito.GUARDIA))
        self.assertFalse(sito.confronta_storico(b"{rotto", a)[0])
        self.assertFalse(sito.confronta_storico(None, a)[0])
        # stesso numero di partite ma una diversa: manca comunque una partita di prima
        self.assertFalse(sito.confronta_storico(json.dumps(storico(3, start=2)).encode(), a)[0])

    def test_copia_nel_ramo_storico(self):
        with tempfile.TemporaryDirectory() as tmp:
            bare = remoto(tmp, "storico", {"storico.json": storico(3)})
            repo = Path(tmp) / "dati"
            repo.mkdir()
            git(repo, "init", "-q", "-b", "dati")
            git(repo, "config", "user.name", "Prova")
            git(repo, "config", "user.email", "prova@example.invalid")
            git(repo, "remote", "add", "origin", f"file://{bare}")
            h = repo / "history.json"
            scrivi(h, storico(2))   # più piccolo: rifiutato, il ramo resta com'era
            ok, msg = sito.copia_storico(repo, h, "prova")
            self.assertFalse(ok)
            self.assertTrue(msg.startswith(sito.GUARDIA), msg)
            self.assertEqual(partite_nel_ramo(bare, "storico", "storico.json"), 3)
            h.write_text("{rotto", encoding="utf-8")   # illeggibile: rifiutato
            self.assertFalse(sito.copia_storico(repo, h, "prova")[0])
            scrivi(h, storico(5))   # più grande: va
            ok, msg = sito.copia_storico(repo, h, "prova")
            self.assertTrue(ok, msg)
            self.assertEqual(partite_nel_ramo(bare, "storico", "storico.json"), 5)
            self.assertEqual(git(bare, "rev-list", "--count", "storico"), "2")   # le versioni restano tutte

    def test_guardia_del_ramo_dati(self):
        with tempfile.TemporaryDirectory() as tmp:
            bare = remoto(tmp, "dati", {"history.json": storico(4), "premier/history.json": storico(3)})
            repo = clona(bare, "dati", Path(tmp) / "dati")
            for rel, n in (("history.json", 4), ("premier/history.json", 3)):
                h = repo / rel
                scrivi(h, storico(n - 1))
                ok, msg = sito.guardia_storico(h.parent, h)
                self.assertFalse(ok, msg)
                self.assertEqual(len(json.loads(h.read_text())["matches"]), n)   # rimesso quello di prima
                scrivi(h, storico(n + 2))
                self.assertTrue(sito.guardia_storico(h.parent, h)[0])
            nuova = repo / "europa" / "history.json"   # lega senza storico nel commit: va bene se si legge
            scrivi(nuova, storico(1))
            self.assertTrue(sito.guardia_storico(nuova.parent, nuova)[0])


class PushDelSito(unittest.TestCase):
    """Rimedio 14: un solo push del sito, 3 tentativi, e se non va l'errore (giro rosso)."""

    def test_push_rifiutato_e_riuscito(self):
        with tempfile.TemporaryDirectory() as tmp:
            bare = remoto(tmp, "sito", {"index.html": "<p>vecchio</p>"})
            site = clona(bare, "sito", Path(tmp) / "sito")
            (site / "index.html").write_text("<p>nuovo</p>", encoding="utf-8")
            prima = os.environ.get("SERIEA_SITO_PUSH")
            os.environ["SERIEA_SITO_PUSH"] = "fine"
            try:   # come nel workflow: la lega fa solo il commit, il ramo non cambia
                self.assertTrue(sito.pubblica(site, ["sito"])[0])
            finally:
                if prima is None:
                    os.environ.pop("SERIEA_SITO_PUSH")
                else:
                    os.environ["SERIEA_SITO_PUSH"] = prima
            self.assertIn("vecchio", git(bare, "show", "sito:index.html"))
            hook = bare / "hooks" / "pre-receive"
            hook.write_text("#!/bin/sh\necho rifiutato apposta >&2\nexit 1\n", encoding="utf-8")
            hook.chmod(0o755)
            ok, msg = sito.pubblica_sito_finale(site, attesa=0)
            self.assertFalse(ok)
            self.assertIn("3 tentativi", msg)
            hook.unlink()
            ok, msg = sito.pubblica_sito_finale(site, attesa=0)
            self.assertTrue(ok, msg)
            self.assertIn("nuovo", git(bare, "show", "sito:index.html"))


class StoricoDelMac(unittest.TestCase):
    """Rimedio 4: merge_history aggiunge le partite che mancano senza toccare quelle con la formazione ufficiale."""

    def test_merge(self):
        mac = storico(3)
        mac["matches"]["1"]["final"]["lineups"] = "ufficiale"
        mac["matches"]["1"]["final"]["p1"] = .9
        gh = storico(6)
        for it in gh["matches"].values():
            it["final"]["lineups"] = "ufficiale"
        gh["matches"]["3"]["result"] = {"hs": 1, "as": 0}
        n = model.merge_history(mac, gh)
        self.assertEqual(set(mac["matches"]), set(gh["matches"]))   # 0 partite mancanti
        self.assertEqual(mac["matches"]["1"]["final"]["p1"], .9)     # quella con l'ufficiale del Mac resta
        self.assertEqual(mac["matches"]["2"]["final"]["lineups"], "ufficiale")   # probabile -> ufficiale
        self.assertTrue(mac["matches"]["5"].get("fromCloud"))
        self.assertEqual(n, 5)   # 3 aggiunte e 2 prese con l'ufficiale
        self.assertEqual(model.merge_history(mac, gh), 0)   # la seconda volta non cambia niente

    def test_campi_aggiunti(self):
        P = {"baseH": 1.23456, "baseA": .98765, "adj": [
            {"team": 5, "what": "Quote delle partite già giocate: forza stimata dal mercato", "pct": 3.14159},
            {"team": 6, "what": "Inter senza Lautaro in attacco", "pct": -8.0}]}
        out = model.history_base(P, "abc123")
        self.assertEqual(out.pop("tar", None), model.TARATURA)   # correzioni in uso (19/12/2026), se ci sono
        self.assertEqual(out, {"baseH": 1.235, "baseA": .988, "v": "abc123",
                               "adj": [[5, 3.1, "mercato"], [6, -8.0, "Inter senza Lautaro in attacco"]]})


class SaluteDelGiro(unittest.TestCase):
    """Rimedi 3 e 5: il passo «Salute» del workflow (controlli.salute_giro)."""

    def test_salute(self):
        now = time.time()
        with tempfile.TemporaryDirectory() as tmp:
            dati, site = Path(tmp) / "dati", Path(tmp) / "sito"
            scrivi(dati / "esecuzione.json", {"at": now, "guasti": {}, "fonti": {
                "ESPN": {"ok": True, "okAt": now, "errSince": None, "msg": ""},
                "statistiche": {"ok": False, "okAt": None, "errSince": now - 31 * 86400, "msg": "manutenzione"},
                "Wikipedia": {"ok": False, "okAt": now - 3600, "errSince": now - 3600, "msg": "HTTP 500"}}})
            scrivi(site / "dati.json", {"generatedAt": now})
            scrivi(dati / "premier" / "esecuzione.json", {"at": now, "guasti": {"fotografia": "Fotografia non fatta"}})
            scrivi(site / "premier" / "dati.json", {"generatedAt": now - 1800})
            r = controlli.salute_giro(str(dati), str(site), ["", "premier", "liga"], now - 60, now=now)
            self.assertEqual(len(r["fermi"]), 1)   # solo Understat da 31 giorni; Wikipedia da un'ora no
            self.assertIn("31 giorni", r["fermi"][0])
            self.assertIn("premier: Fotografia non fatta", r["guasti"])
            self.assertIn("premier: pagina del sito non rifatta in questo giro", r["guasti"])
            self.assertIn("liga: dati non salvati in questo giro", r["guasti"])
            self.assertFalse(any(g.startswith("serie-a") for g in r["guasti"]))
            r = controlli.salute_giro(str(dati), str(site), ["liga"], now - 60, now=now)
            self.assertEqual(r["guasti"], ["nessuna lega aggiornata in questo giro"])


# un giro --cloud vero (server.cloud_main) su dati finti, con la rete spenta e un repository locale al posto di GitHub
GIRO = textwrap.dedent('''
    import asyncio, sys, time
    sys.argv.append("--cloud")
    import aiohttp
    class Rete:   # nessuna richiesta esterna: ogni fonte risponde con un errore
        def __init__(self, *a, **k): pass
        def get(self, *a, **k): raise RuntimeError("rete spenta nella prova")
        post = request = get
        async def close(self): pass
    aiohttp.ClientSession = Rete
    import server, model
    guasto = sys.argv[1]
    async def nulla(*a, **k): return None
    def boom(*a, **k): raise ValueError("guasto finto")
    server.site_step = nulla
    server.analysis = lambda: {"A": {"T": {}}}
    server.stats_signature = lambda d: 0
    server.reg_seed = server.repair_registry = server.refresh_squads = server.venue_standings = lambda d: None
    server.snapshot = boom if guasto == "fotografia" else (lambda: {"generatedAt": time.time(), "errors": server.source_errors()})
    def storico_piccolo(H, *a, **k):
        H["matches"].pop(sorted(H["matches"])[0])
        return True
    model.update_history = {"storico": boom, "piccolo": storico_piccolo}.get(guasto, lambda *a, **k: False)
    sys.exit(asyncio.run(server.cloud_main()))
''')


class GiroRosso(unittest.TestCase):
    """Rimedio 3: un'eccezione in snapshot() o in update_history() rende il giro rosso; le fonti esterne no."""

    def giro(self, tmp, guasto):
        env = dict(os.environ, SERIEA_DATA_DIR=str(Path(tmp) / "dati"), SERIEA_SITE_DIR=str(Path(tmp) / "sito"),
                   SERIEA_LEGA="serie-a", GIT_TERMINAL_PROMPT="0")
        env.pop("SERIEA_SITO_PUSH", None)
        r = subprocess.run([sys.executable, "-c", GIRO, guasto], cwd=str(ROOT), env=env, capture_output=True, text=True,
                           timeout=300)
        return r.returncode, r.stdout + r.stderr

    def prepara(self, tmp):
        dati = {"next": [], "played": [], "live": [], "standings": {"total": []}, "players": []}
        bare = remoto(tmp, "dati", {"history.json": storico(3), "cache/data.json": dati, ".gitignore": sito.DATI_IGNORA})
        return bare, clona(bare, "dati", Path(tmp) / "dati")

    def test_giro_normale_con_le_fonti_spente(self):
        with tempfile.TemporaryDirectory() as tmp:
            bare, repo = self.prepara(tmp)
            code, out = self.giro(tmp, "nessuno")
            self.assertEqual(code, 0, out[-2000:])
            self.assertNotIn("::error::", out)
            ese = json.loads(git(bare, "show", "dati:esecuzione.json"))
            self.assertFalse(ese["fonti"]["ESPN"]["ok"])   # ESPN «giù» ma il giro resta verde
            first = ese["fonti"]["ESPN"]["errSince"]
            self.assertTrue(first)
            self.assertEqual(partite_nel_ramo(bare, "storico", "storico.json"), 3)   # prima copia dello storico
            git(repo, "fetch", "-q", "origin", "dati")
            git(repo, "reset", "-q", "--hard", "origin/dati")
            code, out = self.giro(tmp, "nessuno")   # secondo giro: l'errore si ricorda da quando c'è
            self.assertEqual(code, 0, out[-2000:])
            ese = json.loads(git(bare, "show", "dati:esecuzione.json"))
            self.assertEqual(ese["fonti"]["ESPN"]["errSince"], first)
            righe = git(bare, "show", "dati:salute.jsonl").splitlines()
            self.assertEqual(len(righe), 2)
            self.assertIn("ESPN", json.loads(righe[-1])["err"])

    def test_tre_guasti_finti(self):
        for guasto, testo in (("fotografia", "Fotografia per il sito non fatta"),
                              ("storico", "Storico pronostici non aggiornato"),
                              ("piccolo", sito.GUARDIA)):
            with self.subTest(guasto=guasto), tempfile.TemporaryDirectory() as tmp:
                bare, _ = self.prepara(tmp)
                code, out = self.giro(tmp, guasto)
                self.assertEqual(code, 1, out[-2000:])
                self.assertIn("::error::", out)
                self.assertIn(testo, out)
                # i dati si salvano comunque, lo storico sul ramo resta intero
                ese = json.loads(git(bare, "show", "dati:esecuzione.json"))
                self.assertTrue(ese["guasti"])
                self.assertEqual(partite_nel_ramo(bare, "dati", "history.json"), 3)


if __name__ == "__main__":
    unittest.main()


class SitoLeggero(unittest.TestCase):
    """pagina.json (sito.leggera, 03/12/2026): la lista senza i dettagli, ogni partita intera in partite/<id>.json,
    dati.json intero per l'app iPhone; le partite uscite dalla fotografia si cancellano."""

    def test_leggera(self):
        P = {"home": "1", "away": "2", "p1": .5, "px": .3, "p2": .2, "pick": {"k": "1"}, "style": {"x": 1},
             "bets": {"picks": [{"k": "1"}], "items": [{"k": "1"}, {"k": "X"}], "lo": 1.35, "hi": 1.8},
             "players": {"home": [{"id": 7, "name": "Uno", "pGoal": .3}], "away": []}}
        snap = {"generatedAt": 1, "fixtures": [{"id": "e1", "p1": .5, "P": P}, {"id": "e2"}]}
        with tempfile.TemporaryDirectory() as tmp:
            site = Path(tmp)
            (site / "partite").mkdir()
            (site / "partite" / "vecchia.json").write_text("{}")
            sito.leggera(site, snap)
            lista = json.loads((site / "pagina.json").read_text())
            corto = lista["fixtures"][0]["P"]
            self.assertEqual(corto["_lite"], 1)
            self.assertNotIn("style", corto)
            self.assertEqual(corto["bets"], {"picks": [{"k": "1"}], "lo": 1.35, "hi": 1.8})
            self.assertEqual(corto["players"]["home"], [{"id": 7, "name": "Uno"}])
            self.assertEqual(lista["fixtures"][1], {"id": "e2"})
            self.assertEqual(json.loads((site / "partite" / "e1.json").read_text()), P)
            self.assertFalse((site / "partite" / "vecchia.json").exists())
            self.assertIn("style", snap["fixtures"][0]["P"])   # la fotografia (e dati.json) resta intera

    def test_storico_a_parte(self):
        """06/12/2026: le partite dello storico vanno in storico-partite.json; in pagina.json resta il riassunto."""
        snap = {"generatedAt": 1, "fixtures": [], "history": {"summary": {"n": 2}, "items": [{"id": "a"}, {"id": "b"}]}}
        with tempfile.TemporaryDirectory() as tmp:
            site = Path(tmp)
            sito.leggera(site, snap)
            lista = json.loads((site / "pagina.json").read_text())
            self.assertEqual(lista["history"], {"summary": {"n": 2}, "_lite": 1})
            self.assertEqual(json.loads((site / "storico-partite.json").read_text()), [{"id": "a"}, {"id": "b"}])
            self.assertEqual(len(snap["history"]["items"]), 2)   # la fotografia resta intera
            sito.leggera(site, {"generatedAt": 1, "fixtures": []})   # senza storico: niente chiave history
            self.assertNotIn("history", json.loads((site / "pagina.json").read_text()))
