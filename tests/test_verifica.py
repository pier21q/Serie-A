"""Test della verifica automatica delle anomalie e dell'auto-taratura (19/12/2026). Rete spenta e nessuna scrittura:
partite e storici finti."""
import asyncio
import random
import sys
import time
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "tests"))
import ambiente  # noqa: E402,F401  (prima di server)
import autotaratura  # noqa: E402
import controlli  # noqa: E402
import letture  # noqa: E402
import model  # noqa: E402
import server  # noqa: E402
import statistiche  # noqa: E402
import storico  # noqa: E402,F401
import verifica  # noqa: E402


def partita(i, casa, fuori, giorno, giornata=None, hs=1, as_=0):
    return {"id": i, "start": 1_790_000_000 + giorno * 86400, "round": giornata, "hs": hs, "as": as_,
            "home": {"id": casa, "name": f"C{casa}"}, "away": {"id": fuori, "name": f"F{fuori}"}}


class Cronaca(unittest.TestCase):
    """Uno 0-0 con la cronaca completa deve tenere i suoi tiri (fino al 19/12/2026 li buttava via)."""
    def riepilogo(self, testi):
        return {"header": {"competitions": [{"competitors": [{"homeAway": "home", "team": {"id": "1"}}, {"homeAway": "away", "team": {"id": "2"}}]}]},
                "rosters": [{"homeAway": "home", "roster": [{"athlete": {"displayName": "Mario Rossi"}}]},
                            {"homeAway": "away", "roster": [{"athlete": {"displayName": "Luca Bianchi"}}]}],
                "commentary": [{"text": t, "time": {"displayValue": "10'"}} for t in testi],
                "keyEvents": [{"type": {"text": "Substitution"}, "team": {"id": "1"}, "clock": {"displayValue": "60'"}, "period": {"number": 2},
                               "participants": [{"athlete": {"displayName": "Mario Rossi"}}, {"athlete": {"displayName": "Altro"}}]}]}

    def test_zero_a_zero(self):
        r = letture.parse_espn(self.riepilogo(["Attempt missed. Mario Rossi (Casa) right footed shot from outside the box is too high."]))
        self.assertNotIn("kr", r)
        self.assertEqual([e["k"] for e in r["ev"]], ["shot"])

    def test_senza_cronaca_resta_ridotta(self):
        self.assertEqual(letture.parse_espn(self.riepilogo([])).get("kr"), 1)


class Nomi(unittest.TestCase):
    def test_pari_merito(self):
        """«Paris FC» non è il PSG, e «Real Oviedo» (che non c'è) non è il Real Madrid."""
        t = lambda i, n, f: {"id": i, "name": n, "fullName": f, "shortName": n}
        fr = [t(160, "PSG", "Paris Saint-Germain"), t(6851, "Paris FC", "Paris FC")]
        es = [t(86, "Real Madrid", "Real Madrid"), t(244, "Betis", "Real Betis")]
        for sq in (fr, fr[::-1]):
            self.assertEqual([server.squadra_per_nome(sq, n) for n in ("Paris FC", "Paris Saint Germain")], ["6851", "160"])
        self.assertEqual([server.squadra_per_nome(es, n) for n in ("Real Oviedo", "Real Betis", "Elche")], [None, "244", None])


    def test_squadre_confuse(self):
        d = {"standings": {"total": [{"team": {"id": i, "name": n, "fullName": f}} for i, n, f in ((1, "PSG", "Paris Saint-Germain"), (2, "Lens", "RC Lens"))]}}
        self.assertEqual(server.squadre_confuse(d, ["Lens", "Paris Saint Germain"]), [])
        self.assertEqual(len(server.squadre_confuse(d, ["Lens", "RC Lens", "Brest"])), 2)


class Verifica(unittest.TestCase):
    def test_giornata_sbagliata(self):
        pl = [partita(1, 1, 2, 0, 1), partita(2, 3, 4, 0, 1), partita(3, 5, 6, 0, 1),
              partita(4, 1, 3, 7, 2), partita(5, 2, 5, 7, 2), partita(6, 4, 6, 7, 1)]
        d = {"played": pl, "next": [], "live": [], "teams": {str(i): {} for i in range(1, 7)}}
        with mock.patch.dict(verifica.HISTORY, {"matches": {"6": {"round": 1, "final": {"p1": .5}}}}, clear=True):
            self.assertEqual([(e["id"], a, b) for e, a, b in verifica.rinumera(d)], [(6, 1, 2)])
            self.assertEqual(verifica.HISTORY["matches"]["6"], {"round": 2, "final": {"p1": .5}})
            self.assertEqual(verifica.rinumera(d), [])

    def test_collegamento(self):
        """Minuti uguali nelle partite in comune: spiegato. Minuti diversi: l'anomalia resta aperta."""
        pl = [partita(i, 1, 2, i) for i in range(1, 6)]
        # con i totali completati da ESPN (fill) le partite che Understat non ha non sono una scusa
        for us, fill, buono in ((90, 0, True), (20, 0, False), (90, 46, False)):
            M = {str(e["id"]): {"usr": {"home": [["u9", us]], "away": []}} if e["id"] < 4 else {} for e in pl}
            v = controlli.Voce("prova")
            v.c, v.x = "collegamento", {"src": "Understat", "id": "7"}
            with mock.patch.dict(server.STATUS, {"usFill": fill}), mock.patch.object(verifica, "giocate", lambda d: pl), mock.patch.object(verifica, "dati", lambda: {}), \
                    mock.patch.object(verifica, "tabellino", lambda e: {"e7": {"min": 90}}), mock.patch.object(verifica, "MATCHES", M), \
                    mock.patch.object(verifica, "REG", {"us": {"u9": "7"}, "espn": {"e7": "7"}}):
                self.assertEqual(bool(verifica.esame_collegamento(v)), buono)

    def test_ogni_anomalia_si_esamina_senza_errori(self):
        for c in ("classifica", "collegamento", "conflitto", "fonte", "doppio", "fuori scala", "mai vista"):
            v = controlli.Voce("prova")
            v.c, v.x = c, {}
            verifica.esamina(v)   # un riferimento che manca non deve fermare la fotografia


class Doppioni(unittest.TestCase):
    """Understat conta una partita due volte (Villarreal-Deportivo del 05/09/2026)."""
    def test_partita_e_stagione(self):
        tiro = [10, "Mario Rossi", .4, "Goal", "OpenPlay", "Head", "Cross", "Luca Verdi", .9, .5]
        us = {"home": [tiro, list(tiro), [50, "Luca Verdi", .1, "MissedShots", "OpenPlay", "Head", None, None, .8, .4]], "away": []}
        usr = {"home": [["1", 90, 1, 0, 1, 0], ["1", 90, 1, 0, 1, 0], ["2", 60, 0, 1, 0, 0]], "away": []}
        tiri, rose, ecc = statistiche.us_doppioni(us, usr)
        self.assertEqual((len(tiri["home"]), len(rose["home"])), (2, 2))
        self.assertIsNone(statistiche.us_doppioni(tiri, rose)[2])   # una partita a posto non si tocca

        def stagione(xg):
            riga = lambda a, b: {"xG": a, "xGA": b, "npxG": a, "npxGA": b, "deep": 8, "ppda": {"att": 400, "def": 20}}
            return {"players": [{"id": "1", "player_name": "Mario Rossi", "games": "3", "time": "270", "goals": "2", "shots": "5", "xG": "1.0",
                                 "npxG": "1.0", "npg": "2", "yellow_cards": "2", "xGChain": "1.2"}]}, {"home": riga(xg, 0), "away": riga(0, xg)}
        u, righe = stagione(.9)
        self.assertTrue(statistiche.us_togli_doppioni(u, righe, ecc, tiri))
        self.assertEqual((righe["home"]["xG"], righe["away"]["npxGA"], righe["home"]["deep"], righe["home"]["ppda"]["att"]), (.5, .5, 4, 200))
        p = u["players"][0]
        self.assertEqual((p["games"], p["time"], p["goals"], p["shots"], p["xG"], p["npg"], p["yellow_cards"]), (2, 180, 1, 4, .6, 1, 1))
        self.assertFalse(statistiche.us_togli_doppioni(u, righe, ecc, tiri))   # una volta sola
        self.assertFalse(statistiche.us_togli_doppioni(*stagione(.5), ecc, tiri))   # Understat si è corretto


def storico_finto(n, vero, seme=1, usato=(-0.85, 0.50)):
    """n partite con le probabilità di giallo date dal modello con `usato` e i gialli veri estratti con `vero`."""
    R, m = random.Random(seme), {}
    for i in range(n):
        rose, real = {"home": [], "away": []}, {}
        for k in range(20):
            z = R.gauss(-1.9, .55)
            rose["home" if k < 10 else "away"].append([k, "x", 80, 1.0, .4, 1, round(autotaratura.sigma(usato[0] + usato[1] * z), 3), .1, 1])
            real[str(k)] = ["home", 80, 1, 0, 1, int(R.random() < autotaratura.sigma(vero[0] + vero[1] * z)), int(R.random() < .1), 0, 1]
        m[str(i)] = {"start": 1_797_000_000 + i * 3600, "result": {"hs": R.choice([0, 1, 2]), "as": R.choice([0, 1])}, "real": {"players": real},
                     "final": {"v": "x", "lh": 1.5, "la": 1.1, "pl": rose, "tar": {"y": list(usato), "g": [0.0, 1.0], "s": 1.05, "t": 1.0}}}
    return {"serie-a": {"matches": m}}


class AutoTaratura(unittest.TestCase):
    def setUp(self):
        self.prima = model.Y_CAL, model.G_CAL, model.SPREAD, model.TOT, model.TARATURA

    def tearDown(self):
        model.Y_CAL, model.G_CAL, model.SPREAD, model.TOT, model.TARATURA = self.prima

    def prova_di(self, stato, nome):
        return next(p for p in stato["prove"] if p["par"] == nome)

    def test_errore_vero_si_corregge(self):
        s, fatto = autotaratura.giro(None, storico_finto(500, (-0.35, 0.50)))
        self.assertTrue(fatto and self.prova_di(s, "gialli")["adotta"])
        a, _ = s["par"]["gialli"]
        self.assertGreater(a, -0.80)
        self.assertLessEqual(a, -0.35 + 1e-9)   # mai più di PASSO alla volta
        self.assertTrue(autotaratura.valido(s))
        self.assertEqual(s["registro"][-1]["da"], [-0.85, 0.50])

    def test_modello_giusto_non_si_tocca(self):
        s, _ = autotaratura.giro(None, storico_finto(500, (-0.85, 0.50)))
        for k in ("gialli", "gol"):   # i risultati finti non seguono i gol attesi: favorite e totale qui non contano
            self.assertEqual(s["par"][k], autotaratura.BASE[k])

    def test_poche_partite_e_riprova(self):
        s, _ = autotaratura.giro(None, storico_finto(150, (0.2, 0.5)))
        self.assertEqual(s["par"]["gialli"], autotaratura.BASE["gialli"])
        self.assertFalse(autotaratura.giro(s, storico_finto(200, (0.2, 0.5)))[1])   # solo 50 nuove

    def test_torna_indietro(self):
        h = storico_finto(300, (-0.85, 0.50))
        s = {"v": 1, "par": dict(autotaratura.BASE, gialli=[-0.35, 0.5]), "partite": 0,
             "registro": [{"at": 1_796_000_000, "par": "gialli", "gruppo": None, "da": [-0.85, 0.5], "a": [-0.35, 0.5]}]}
        s, _ = autotaratura.giro(s, h)
        self.assertEqual(s["par"]["gialli"], [-0.85, 0.5])
        self.assertTrue(next(x for x in s["registro"] if x["par"] == "gialli")["ritorno"])

    def test_file_rovinato(self):
        for s in (None, {}, {"par": {}}, {"par": dict(autotaratura.BASE, gialli=[9, 9])}, {"par": dict(autotaratura.BASE, gol=[0, float("nan")])}):
            self.assertFalse(autotaratura.valido(s or {}))
            autotaratura.applica(s, "premier")
            self.assertEqual((model.Y_CAL, model.G_CAL, model.SPREAD, model.TOT), ((-0.85, 0.50), (0.0, 1.0), 1.05, 1.0))

    def test_il_mac_non_calcola(self):
        with mock.patch.object(server, "CLOUD", False), mock.patch.object(autotaratura, "giro", side_effect=AssertionError), \
                mock.patch.dict(server.TAR, {"at": time.time()}):
            asyncio.run(server.taratura_step(time.time()))


if __name__ == "__main__":
    unittest.main()
