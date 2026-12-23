"""Salute delle fonti dall'età dell'ultimo dato buono (secondo giro del 03/12/2026): server.source_health,
server.fonte_riuscita, controlli.salute_giro. Dati finti in una cartella temporanea, nessuna scrittura sui dati veri,
nessuna rete. Il caso vero (Understat ferma dal 01/11 in Premier) è nel diario del rimedio."""
import copy
import json
import sys
import tempfile
import time
import unittest
from unittest import mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ambiente  # noqa: E402,F401  (prima di server)
import server  # noqa: E402
import controlli  # noqa: E402

ORA = 1_796_300_000.0   # 03/12/2026
GIORNO = 86400


def partita(i, start, casa="1", fuori="2"):
    return {"id": i, "start": start, "status": "finished", "hs": 1, "as": 0, "home": {"id": casa}, "away": {"id": fuori}}


def understat(risultati, futuri=()):
    """File di Understat con le partite già elaborate (risultati) e quelle del calendario non ancora (futuri)."""
    f = lambda t: time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime(t))
    return {"teams": {}, "dates": [{"id": str(i), "isResult": True, "datetime": f(t), "h": {"title": "Uno"},
                                    "a": {"title": "Due"}} for i, t in enumerate(risultati)]
            + [{"id": f"f{i}", "isResult": False, "datetime": f(t), "h": {"title": "Uno"}, "a": {"title": "Due"}}
               for i, t in enumerate(futuri)]}


class SaluteFonti(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.us = Path(self.tmp.name) / "understat.json"
        self.salva = {k: getattr(server, k) for k in ("save_json", "fonti_attese", "us_file", "LEGA", "ESPN_XG", "CUP",
                                                    "MATCHES", "team_by_name", "opta_at")}
        self.extra, self.status, self.buono = copy.deepcopy(server.EXTRA), dict(server.STATUS), dict(server.BUONO)
        self.stato = server.STATE.get("data")
        server.save_json = lambda *a, **k: None
        server.fonti_attese = lambda: ["ESPN", "Wikipedia", "statistiche", "letture"]
        server.us_file = lambda y: self.us
        server.LEGA = dict(server.LEGA, understat="EPL", opta=None)
        server.ESPN_XG, server.CUP = False, False
        server.team_by_name = lambda d, name: {"Uno": "1", "Due": "2"}.get(name)
        server.opta_at = lambda: None
        server.EXTRA.clear()
        server.BUONO.clear()
        for k in [k for k in server.STATUS if k.startswith("err_")]:
            server.STATUS.pop(k)
        server.STATUS.update(espnAt=ORA - 600, espnError=None)

    def tearDown(self):
        for k, v in self.salva.items():
            setattr(server, k, v)
        server.EXTRA.clear()
        server.EXTRA.update(self.extra)
        server.STATUS.clear()
        server.STATUS.update(self.status)
        server.BUONO.clear()
        server.BUONO.update(self.buono)
        server.STATE["data"] = self.stato
        self.tmp.cleanup()

    def dati(self, n_giocate, us_fino_a):
        """n_giocate partite finite, una ogni 3 giorni fino a 2 giorni fa; Understat le ha fino alla us_fino_a-esima."""
        starts = [ORA - 2 * GIORNO - 3 * GIORNO * (n_giocate - 1 - i) for i in range(n_giocate)]
        d = {"season": {"year": "26/27"}, "played": [partita(i, t) for i, t in enumerate(starts)]}
        self.us.write_text(json.dumps(understat(starts[:us_fino_a])), encoding="utf-8")
        server.MATCHES = {str(i): {"us": {"h": []}} for i in range(us_fino_a)}
        server.STATE["data"] = d
        return d, starts

    def test_understat_ferma(self):
        d, starts = self.dati(10, 4)   # Understat ferma alla 4ª: la 5ª è finita 14 giorni fa
        server.STATUS["err_statistiche"] = "Understat non dà dati (pagina di manutenzione)"
        h = server.salute_pagina(ORA)
        st = h["fonti"]["statistiche"]
        self.assertTrue(st["stale"])
        self.assertAlmostEqual(st["ageH"], (ORA - starts[4] - 2.25 * 3600) / 3600, delta=.1)
        self.assertIn("6 finite mancano", st["msg"])
        self.assertTrue(h["fonti"]["letture"]["stale"])   # i tiri delle partite vengono dalla stessa fonte
        self.assertEqual(h["stale"], ["letture", "statistiche"])
        self.assertFalse(h["fonti"]["ESPN"]["stale"])   # una fonte buona resta buona
        self.assertLess(h["fonti"]["ESPN"]["ageH"], 1)

    def test_understat_al_passo(self):
        d, _ = self.dati(10, 10)
        server.fonte_riuscita("statistiche", ORA, True)
        h = server.salute_pagina(ORA)
        self.assertEqual(h["stale"], [])
        self.assertTrue(h["fonti"]["statistiche"]["ok"])
        self.assertIsNone(h["fonti"]["statistiche"]["errSince"])

    def test_errore_resta_nei_giri_in_cui_non_tocca(self):
        """Tre giri con «non è l'ora»: errSince resta quello del primo errore, anche in un processo nuovo (GitHub)."""
        self.dati(10, 10)
        server.STATUS["err_statistiche"] = "Understat HTTP 503"
        primo = server.source_health(ORA)["statistiche"]["errSince"]
        self.assertEqual(primo, ORA)
        for g in range(1, 4):
            server.fonte_riuscita("statistiche", ORA + g * 900, False)   # sources_step: non era l'ora
            h = server.source_health(ORA + g * 900)["statistiche"]
            self.assertEqual(h["errSince"], primo)
            self.assertFalse(h["ok"])
        server.STATUS.pop("err_statistiche")   # giro nuovo su GitHub: STATUS riparte vuoto, fonti.json resta
        server.BUONO.clear()
        h = server.source_health(ORA + 4 * 900)["statistiche"]
        self.assertEqual(h["errSince"], primo)
        self.assertFalse(h["ok"])
        self.assertTrue(server.source_health(ORA + 25 * 3600)["statistiche"]["stale"])   # errore da più di 24 ore
        server.fonte_riuscita("statistiche", ORA + 26 * 3600, True)   # scarica davvero: torna buona
        h = server.source_health(ORA + 26 * 3600)["statistiche"]
        self.assertIsNone(h["errSince"])
        self.assertTrue(h["ok"])
        self.assertFalse(h["stale"])

    def test_sosta_non_e_una_fonte_ferma(self):
        """Senza partite nei prossimi 6 giorni le probabili formazioni non si leggono: l'errore di prima non conta.
        Con una partita vicina sì."""
        for giorni, ferma in ((11, False), (3, True)):
            d, _ = self.dati(4, 4)
            d["next"] = [dict(partita(99, ORA + giorni * GIORNO), status="notstarted")]
            server.EXTRA["salute"] = {"fantacalcio.it": {"errSince": ORA - 48 * 3600, "goodAt": ORA - 48 * 3600}}
            server.STATUS["err_fantacalcio.it"] = "HTTP 403"
            self.assertEqual("fantacalcio.it" in server.salute_pagina(ORA)["stale"], ferma, giorni)

    def test_passi_con_la_marca(self):
        """Un passo che finisce senza errore ma non ha scaricato (la sua ora in fonti.json non è quella del giro)
        non toglie l'errore; quando scarica sì."""
        self.dati(4, 4)
        server.STATUS["err_Wikipedia"] = "HTTP 500"
        server.source_health(ORA)
        server.EXTRA["wikiAt"] = ORA - 600   # non era l'ora
        self.assertFalse(server.fonte_riuscita("Wikipedia", ORA))
        self.assertIn("err_Wikipedia", server.STATUS)
        self.assertEqual(server.source_health(ORA)["Wikipedia"]["errSince"], ORA)
        server.EXTRA["wikiAt"] = ORA + 900   # scaricato nel giro dopo
        self.assertTrue(server.fonte_riuscita("Wikipedia", ORA + 900))
        h = server.source_health(ORA + 900)["Wikipedia"]
        self.assertTrue(h["ok"])
        self.assertEqual(h["okAt"], server.BUONO["Wikipedia"])

    def test_espn_ferma(self):
        self.dati(4, 4)
        server.STATUS["espnAt"] = ORA - 7 * 3600
        h = server.salute_pagina(ORA)
        self.assertEqual(h["stale"], ["ESPN"])
        self.assertAlmostEqual(h["fonti"]["ESPN"]["ageH"], 7, delta=.1)

    def test_coppa_dal_calendario(self):
        """In coppa (base dei giocatori dai campionati) conta il calendario di Understat: partite finite e non
        elaborate dopo l'ultima elaborata; una sola può essere un rinvio."""
        self.dati(4, 4)
        server.CUP = True
        cache = Path(self.tmp.name)
        vecchia = server.CACHE
        server.CACHE = cache
        try:
            for lg in sorted(set(server.US_LEAGUES.values())):
                (cache / f"understat-{lg}-2026.json").write_text(json.dumps(understat([ORA - 40 * GIORNO], [ORA - 3 * GIORNO])))
            self.assertFalse(server.source_health(ORA)["statistiche"]["stale"])   # un rinvio solo
            (cache / "understat-EPL-2026.json").write_text(json.dumps(understat([ORA - 40 * GIORNO], [ORA - 30 * GIORNO, ORA - 3 * GIORNO])))
            # 19/12/2026: se i campionati dell'app sono aggiornati la base non è ferma anche con Understat fermo
            with mock.patch.object(server, "campionati_al_posto", lambda now: "dai campionati"):
                self.assertFalse(server.source_health(ORA)["statistiche"]["stale"])
            with mock.patch.object(server, "campionati_al_posto", lambda now: None):
                st = server.source_health(ORA)["statistiche"]
            self.assertTrue(st["stale"])
            self.assertIn("Understat EPL", st["msg"])
            self.assertAlmostEqual(st["ageH"], 30 * 24 - 2.25, delta=.1)
        finally:
            server.CACHE = vecchia


class SaluteDelGiroFerme(unittest.TestCase):
    """controlli.salute_giro: la issue «fonte ferma» parte per le fonti stale da più di 48 ore."""

    def test_fonte_ferma_senza_errore(self):
        now = time.time()
        with tempfile.TemporaryDirectory() as tmp:
            dati, site = Path(tmp) / "dati", Path(tmp) / "sito"
            (dati / "premier").mkdir(parents=True)
            (site / "premier").mkdir(parents=True)
            fonti = {"ESPN": {"ok": True, "errSince": None, "ageH": 0.5, "stale": False, "msg": ""},
                     # Understat in manutenzione da un mese, in un giro in cui non toccava a lei: nessun errore
                     "statistiche": {"ok": True, "errSince": None, "ageH": 735.0, "stale": True,
                                     "msg": "Understat: ultima partita del 01/11, 40 finite mancano"},
                     # ferma da poco: sulla pagina sì, nella issue no
                     "letture": {"ok": True, "errSince": None, "ageH": 30.0, "stale": True, "msg": ""}}
            (dati / "premier" / "esecuzione.json").write_text(json.dumps({"at": now, "guasti": {}, "fonti": fonti}))
            (site / "premier" / "dati.json").write_text(json.dumps({"generatedAt": now}))
            r = controlli.salute_giro(str(dati), str(site), ["premier"], now - 60, now=now)
            self.assertEqual(r["guasti"], [])
            self.assertEqual(len(r["fermi"]), 1)
            self.assertIn("premier: statistiche ferma da 31 giorni", r["fermi"][0])
            self.assertIn("01/11", r["fermi"][0])


if __name__ == "__main__":
    unittest.main()
