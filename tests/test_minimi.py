"""Test minimi (13/11/2026): `$PY -m unittest discover tests` dalla cartella del progetto.
Leggono i dati salvati della Serie A (cache/data.json); dove non ci sono (su GitHub) i dati di prova veri della Premier
in tests/dati_prova (tests/ambiente.py, dal 03/12/2026: prima i test sui dati lì venivano saltati). Nessuna scrittura
sui dati, nessuna rete."""
import json
import math
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ambiente  # noqa: E402,F401  (prima di server: senza i dati del Mac, i dati di prova)
import server  # noqa: E402
import model  # noqa: E402
import chat  # noqa: E402  (dopo server: è un suo pezzo)

server.save_json = lambda *a, **k: None


def _numeri(o, path=""):
    """Cerca NaN e infiniti dentro un oggetto JSON-izzabile."""
    if isinstance(o, float) and (math.isnan(o) or math.isinf(o)):
        yield path
    elif isinstance(o, dict):
        for k, v in o.items():
            yield from _numeri(v, f"{path}/{k}")
    elif isinstance(o, (list, tuple)):
        for i, v in enumerate(o):
            yield from _numeri(v, f"{path}[{i}]")


class Dati(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        d = server.load_json(server.DATA_FILE, None)
        if not d:
            raise unittest.SkipTest("nessun dato salvato")
        server.STATE["data"] = d
        server.reg_seed(d)
        server.refresh_squads(d)
        cls.A = server.analysis()["A"]
        cls.ids = list(cls.A["T"])

    def test_probabilita_sommano_1(self):
        for h, a in ((self.ids[0], self.ids[1]), (self.ids[1], self.ids[0])):
            p = model.predict(self.A, h, a)
            self.assertAlmostEqual(p["p1"] + p["px"] + p["p2"], 1, places=3)

    def test_niente_nan(self):
        p = model.predict(self.A, self.ids[0], self.ids[1])
        self.assertEqual(list(_numeri(p)), [])

    def test_stessa_squadra_in_casa_e_fuori(self):
        """Tra due squadre scambiate i gol attesi seguono la squadra, non solo il campo: nessuna delle due va a zero."""
        h, a = self.ids[0], self.ids[1]
        p, q = model.predict(self.A, h, a), model.predict(self.A, a, h)
        for x in (p["lh"], p["la"], q["lh"], q["la"]):
            self.assertGreater(x, 0.1)

    def test_snapshot_senza_fanta(self):
        """Il sito non ha le leghe del fanta dell'utente (h_fanta). Le classifiche pubbliche di Fantacalcio.it
        (fantamedia) invece ci sono: vedi DA_RISOLVERE.md punto 5."""
        snap = server.snapshot()
        for k in ("fanta", "fantaLeagues", "fantaTeams"):
            self.assertNotIn(k, snap)


class QuotePassate(unittest.TestCase):
    """Forza dalle quote delle partite già giocate (model.MK_HL, 14/11/2026)."""

    def test_inversione(self):
        lh, la = model.market_lambdas(.52, .25, .23)
        m = model.score_matrix(lh, la)
        p1 = sum(v for i, r in enumerate(m) for j, v in enumerate(r) if i > j)
        px = sum(m[i][i] for i in range(len(m)))
        self.assertAlmostEqual(p1, .52, places=3)
        self.assertAlmostEqual(px, .25, places=3)

    def test_forza_e_peso(self):
        now = 1_800_000_000
        played = [{"id": i, "start": now - 86400 * (7 * i + 1), "home": {"id": "A" if i % 2 else "B"}, "away": {"id": "B" if i % 2 else "A"}}
                  for i in range(8)]
        matches = {str(e["id"]): {"odds": {"p1": .6 if e["home"]["id"] == "A" else .25, "px": .22,
                                           "p2": .18 if e["home"]["id"] == "A" else .53}} for e in played}
        mk = model.market_strength(played, matches, now)
        self.assertGreater(mk["att"]["A"] - mk["de"]["A"], mk["att"]["B"] - mk["de"]["B"])   # il mercato stima A più forte
        lh, la, w = model.market_blend({"mk": mk}, "A", "B", 1.3, 1.3)
        self.assertTrue(0 < w < 1)
        self.assertGreater(lh, 1.3)
        self.assertLess(la, 1.3)
        self.assertEqual(model.market_blend({"mk": mk, "cup": True}, "A", "B", 1.3, 1.3), (1.3, 1.3, 0.0))   # non in coppa
        self.assertEqual(model.market_blend({"mk": mk}, "A", "Z", 1.3, 1.3)[2], 0.0)   # squadra senza quote: solo modello

    def test_la_partita_di_oggi_non_entra(self):
        now = 1_800_000_000
        played = [{"id": 1, "start": now + 3600, "home": {"id": "A"}, "away": {"id": "B"}}]
        self.assertIsNone(model.market_strength(played, {"1": {"odds": {"p1": .6, "px": .22, "p2": .18}}}, now))


class Chat(unittest.TestCase):
    def setUp(self):
        self.old = chat.CHAT_STATE
        self.tmp = tempfile.TemporaryDirectory()
        chat.CHAT_STATE = Path(self.tmp.name) / "chat-stato.json"

    def tearDown(self):
        chat.CHAT_STATE = self.old
        self.tmp.cleanup()

    def test_limite_condiviso_e_rimborso(self):
        import time
        now = time.time()
        for i in range(server.CHAT_MAX_HOUR):
            self.assertTrue(server.chat_prenota(now + i * 1e-3))
        self.assertFalse(server.chat_prenota(now + 1))
        server.chat_rimborsa(now)
        self.assertTrue(server.chat_prenota(now + 2))

    def test_sessioni_solo_emesse(self):
        self.assertFalse(server.chat_sessione("abcdefgh-1234"))
        server.chat_registra("abcdefgh-1234")
        self.assertTrue(server.chat_sessione("abcdefgh-1234"))


if __name__ == "__main__":
    unittest.main()
