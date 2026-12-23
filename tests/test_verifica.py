"""Test della verifica automatica delle anomalie e dell'auto-taratura (19/12/2026). Rete spenta e nessuna scrittura:
partite e storici finti."""
import asyncio
import random
import sys
import tempfile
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

    def test_un_esame_che_cade_lascia_aperta(self):
        for c in list(verifica.ESAMI) + ["mai vista"]:   # un riferimento che manca non deve fermare la fotografia
            self.assertIsNone(verifica.esamina(voce(c)))


def voce(c, **x):
    return controlli.Voce(f"prova {c}", c, **x)


def squadra(lato, minuti=90, da=0, gol=0):
    """Undici giocatori di una squadra, con gli id da `da`."""
    return {str(da + k): {"side": lato, "min": minuti, "goals": gol if k == 0 else 0, "yc": 0, "rc": 0} for k in range(11)}


class Esami(unittest.TestCase):
    """Un'anomalia vera non deve passare per falso allarme (revisione del 22/12/2026)."""
    def mondo(self, giocate=(), box=None, usr=None, players=(), info=None, us=None):
        M = {str(e["id"]): {"box": {"players": box or {}}, **({"usr": usr} if usr else {})} for e in giocate}
        d = {"played": list(giocate), "players": list(players)}
        canon = {str(k): str(k) for k in range(60)}
        for q in (mock.patch.object(verifica, "MATCHES", M), mock.patch.object(verifica, "dati", lambda: d),
                  mock.patch.object(verifica, "REG", {"us": us or canon, "espn": canon, "info": info or {}}),
                  mock.patch.object(verifica, "PRIOR", {}), mock.patch.dict(server.STATUS, {"usFill": 0})):
            q.start()
            self.addCleanup(q.stop)
        return d, M

    def test_doppio(self):
        """Due id ESPN con la stessa maglia possono essere la stessa persona (Barbero): resta aperta. In campo insieme: no."""
        info = {"1": {"espnId": "101", "num": "9"}, "2": {"espnId": "102", "num": "9"}}
        self.mondo([partita(1, 1, 2, 1)], {"1": {"side": "home", "min": 90}, "2": {"side": "home", "min": 0}}, info=info)
        self.assertIsNone(verifica.esamina(voce("doppio", pids=["1", "2"])))
        verifica.MATCHES["1"]["box"]["players"]["2"]["min"] = 20
        self.assertIn("in campo insieme", verifica.esamina(voce("doppio", pids=["1", "2"])))

    def test_quota_falli(self):
        """Il 62% dei falli della squadra perché ai compagni mancano i dati non è «il suo ritmo»."""
        gioc = lambda f: [{"id": 1, "teamId": 5, "minutesPlayed": 900, "fouls": 30}] + \
            [{"id": k, "teamId": 5, "minutesPlayed": 900, "fouls": f} for k in range(2, 13)]
        v = voce("fuori scala", id="x", pid=1, num={"quota": 3.0})
        d, _ = self.mondo(players=gioc(0))
        self.assertIsNone(verifica.esamina(v))
        d["players"] = gioc(10)
        self.assertIn("ritmo vero", verifica.esamina(v))
        self.assertIsNone(verifica.esamina(voce("fuori scala", id="x", pid=2, num={"falli": 4.5})))   # il suo ritmo è 1

    def test_understat_indietro(self):
        """«È solo indietro» vale se tornano anche i cartellini, non solo i minuti; e una partita sola non basta."""
        pl = [partita(i, 1, 2, i) for i in range(1, 6)]
        riga = lambda k, y: [str(k), 90, 0, 0, y, 0]
        for gialli, n, buono in ((0, 3, True), (1, 3, False), (0, 1, False)):
            d, M = self.mondo(pl, squadra("home"), {"home": [riga(k, gialli) for k in range(11)], "away": []})
            for e in pl[n:]:
                del M[str(e["id"])]["usr"]
            d["compare"] = {"sources": [{"src": "Understat", "diff": [{"id": k} for k in range(11)]}]}
            self.assertEqual(bool(verifica.esamina(voce("fonte", id="Understat"))), buono)
            self.assertEqual(bool(verifica.esamina(voce("collegamento", id="3", src="Understat", a=450, b=90 * n))), n == 3)

    def test_opta_indietro(self):
        """Opta senza l'ultima partita: deve mancare anche ai compagni."""
        pl = [partita(i, 1, 2, i) for i in range(1, 6)]
        for compagni, buono in ((360, True), (450, False)):
            self.mondo(pl, squadra("home"), players=[{"id": k, "teamId": 1, "minutesEspn": 450, "srcOpta": [360 if k == 3 else compagni]} for k in range(11)])
            self.assertEqual(bool(verifica.esamina(voce("collegamento", id="3", src="Opta", a=450, b=360))), buono)

    def test_classifica(self):
        now = time.time()
        e = dict(partita(1, 1, 2, 0), start=now - 7200, hs=2)
        self.mondo([e])
        mio = [10, 6, 2, 2, 15, 8]   # partite, vinte, pari, perse, gol fatti, subiti
        self.assertIn("non conta ancora", verifica.esamina(voce("classifica", id="1", mio=mio, tab=[9, 5, 2, 2, 13, 8])))
        self.assertIsNone(verifica.esamina(voce("classifica", id="1", mio=mio, tab=[9, 5, 2, 2, 12, 8])))


class Riparazioni(unittest.TestCase):
    def setUp(self):
        self.e = dict(partita(1, 1, 2, 1, hs=1, as_=0), espn="77", status="finished")
        ev = [{"k": "goal", "s": "home"}] + [{"k": "shot"}] * 24
        self.buona = {"box": {"players": dict(squadra("home", gol=1), **squadra("away", da=20))}, "ev": {"ev": ev}, "cards": {"a": 1}}
        for q in (mock.patch.object(verifica, "MATCHES", {"1": self.buona}), mock.patch.object(verifica, "HISTORY", {"matches": {"1": {"real": 1}}}),
                  mock.patch.object(verifica, "EXTRA", {}), mock.patch.object(server, "save_json", lambda *a, **k: None)):
            q.start()
            self.addCleanup(q.stop)

    def rilettura(self, box, ev):
        async def finta(e):
            verifica.MATCHES["1"].update(box={"players": box}, ev={"ev": ev}, cards={})
        with mock.patch.object(server, "espn_summary", finta):
            return asyncio.run(verifica.rileggi(self.e))

    def test_rilettura_povera_si_butta(self):
        r = self.rilettura(dict(squadra("home", 0), **squadra("away", 0, 20)), [{"k": "shot"}] * 3)
        self.assertEqual((sum(p["min"] for p in r["box"]["players"].values()), len(r["ev"]["ev"]), r["cards"]), (1980, 25, {"a": 1}))
        self.assertIn("real", verifica.HISTORY["matches"]["1"])

    def test_cronaca_povera_si_butta(self):
        r = self.rilettura(self.buona["box"]["players"], [{"k": "goal"}] + [{"k": "shot"}] * 3)
        self.assertEqual(len(r["ev"]["ev"]), 25)

    def test_rilettura_migliore_si_tiene(self):
        self.buona["box"]["players"]["0"]["goals"] = 0   # il gol mancava
        r = self.rilettura(dict(squadra("home", gol=1), **squadra("away", da=20)), self.buona["ev"]["ev"])
        self.assertEqual(r["box"]["players"]["0"]["goals"], 1)
        self.assertNotIn("real", verifica.HISTORY["matches"]["1"])   # i numeri veri dello storico si rifanno

    def test_classifica_non_riletta(self):
        """Se ESPN non risponde, la seconda squadra non deve risultare riletta."""
        async def cade(*a):
            raise RuntimeError("ESPN HTTP 503")
        with mock.patch.object(server, "espn_schedule", cade):
            asyncio.run(verifica.ripara({}, 1000.0, [voce("classifica", id="1"), voce("classifica", id="2")]))
        self.assertEqual({m["esito"] for m in verifica.EXTRA["verifiche"].values()}, {"da verificare"})

    def test_corrette_solo_se_corrette(self):
        """Tra le corrette ci va solo un'anomalia sparita grazie a una riparazione di questo giro."""
        verifica.EXTRA["verifiche"] = {"a": {"t": "A", "n": 1, "nota": "riletta", "esito": "confermata", "fatto": 50.0},
                                       "b": {"t": "B", "n": 1, "nota": "ha giocato troppo poco", "esito": "confermata", "fatto": 0},
                                       "c": {"t": "C", "n": 1, "nota": "riletta", "esito": "confermata", "fatto": 10.0}}
        ck = {}
        verifica.chiudi(50.0, [], ck)
        self.assertEqual([x["t"] for x in ck["corrette"]], ["A"])
        self.assertEqual(verifica.EXTRA["verifiche"], {})

    def test_conti_falliti_si_riprovano(self):
        """Il ciclo segna i conti come fatti solo se la verifica li ha rifatti davvero."""
        async def niente(*a, **k):
            return []
        for cambia, atteso in ((False, False), (True, True)):
            server.STATE["rifatti"] = False

            async def ripara(*a):
                return cambia
            with mock.patch.multiple(verifica, ripara=ripara, cronache=niente, cronache_scorsa=niente, doppie_scorsa=niente), \
                    mock.patch.multiple(server, rebuild_stats=lambda d: None, apply_ref_stats=lambda d: None, update_history=lambda: None, snapshot=lambda: {}):
                asyncio.run(verifica.verifica_step({}, 1.0, {}))
            self.assertEqual(server.STATE["rifatti"], atteso)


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
        self.assertFalse(autotaratura.giro(s, storico_finto(165, (0.2, 0.5)))[1])   # solo 15 nuove

    def test_torna_indietro(self):
        h = storico_finto(300, (-0.85, 0.50))
        s = {"v": 1, "par": dict(autotaratura.BASE, gialli=[-0.35, 0.5]), "partite": 0,
             "registro": [{"at": 1_796_000_000, "par": "gialli", "gruppo": None, "da": [-0.85, 0.5], "a": [-0.35, 0.5]}]}
        s, _ = autotaratura.giro(s, h)
        self.assertEqual(s["par"]["gialli"], [-0.85, 0.5])
        self.assertTrue(next(x for x in s["registro"] if x["par"] == "gialli")["ritorno"])

    def prove_finte(self, n_gruppo, stato, esito=True, dopo_z=1.0):
        """Un giro con la prova sostituita: conta quante volte si prova «favorite» delle maggiori e che cosa si decide."""
        h, chiamate = storico_finto(n_gruppo, (-0.85, 0.50)), []

        def prova(R, adatta, costo, ora, guardie=()):
            n = len({r["id"] for r in R})
            si = guardie and isinstance(ora, float) and ora >= 1.0 and R and R[0].get("g") == "maggiori" and len(guardie) == 1 and n >= 250
            chiamate.append(n)
            return {"n": n, "ora": ora, "nuovo": round(ora + .05, 2) if si and esito else ora, "adotta": bool(si and esito), "guadagno": .01, "es": .003, "perche": "x"}
        with mock.patch.object(autotaratura, "prova", prova), mock.patch.object(autotaratura, "dopo", lambda R, c, at, a, b: (len({r["id"] for r in R if r["t"] > at}), dopo_z if b != a else 0)):
            ultimo = max(it["start"] for it in h["serie-a"]["matches"].values())
            return autotaratura.giro(stato, h, now=ultimo + 1)[0], chiamate

    def test_niente_scalini_sugli_stessi_dati(self):
        """Dopo un cambio la stessa correzione non si riprova finché il suo gruppo non ha OGNI partite nuove."""
        s, _ = self.prove_finte(260, None)
        self.assertEqual(s["par"]["favorite"]["maggiori"], 1.10)
        for n in (290, 330, 359):
            s, _ = self.prove_finte(n, s)
            self.assertEqual(s["par"]["favorite"]["maggiori"], 1.10, n)
        s2, _ = self.prove_finte(380, s)
        self.assertEqual(s2["par"]["favorite"]["maggiori"], 1.15)
        s3, _ = self.prove_finte(380, s, dopo_z=-.5)   # le partite nuove non danno ragione al passo in più
        self.assertEqual(s3["par"]["favorite"]["maggiori"], 1.10)

    def test_ritorno_al_valore_di_partenza(self):
        """Dopo due scalini, se il valore di partenza va meglio si torna fin lì e non solo all'ultimo."""
        h = storico_finto(300, (-0.85, 0.50))
        s = {"v": 1, "par": dict(autotaratura.BASE, gialli=[-0.35, 0.5]), "partite": 0, "provate": {},
             "registro": [{"at": 1_796_000_001, "par": "gialli", "gruppo": None, "da": [-0.36, 0.5], "a": [-0.35, 0.5]},
                          {"at": 1_796_000_000, "par": "gialli", "gruppo": None, "da": [-0.85, 0.5], "a": [-0.36, 0.5]}]}
        with mock.patch.object(autotaratura, "dopo", lambda R, c, at, a, b: (300, 3.0 if b == [-0.85, 0.5] else 0.0)):
            s, _ = autotaratura.giro(s, h)
        self.assertEqual(s["par"]["gialli"], [-0.85, 0.5])

    def test_una_lega_che_peggiora_blocca(self):
        """Il miglioramento di tutte insieme non basta se una lega peggiora nettamente."""
        R = [{"id": f"{'premier' if i % 4 else 'liga'}/{i}", "t": i, "y": 0} for i in range(600)]
        costo = lambda r, v: 0.0 if v == 0 else (.5 if r["id"].startswith("liga") else -1.0) + .1 * (r["t"] % 3)
        r = autotaratura.prova(R, lambda S, ora: 1, costo, 0)
        self.assertFalse(r["adotta"])
        self.assertIn("peggiora in liga", r["perche"])
        self.assertTrue(autotaratura.prova([x for x in R if "premier" in x["id"]], lambda S, ora: 1, costo, 0)["adotta"])

    def test_soglia(self):
        """Sotto 2,5 errori standard non si cambia; le favorite si spostano al massimo di 0,05 per volta."""
        self.assertEqual((autotaratura.SOGLIA, autotaratura.PASSO["favorite"], autotaratura.OGNI), (2.5, .05, 100))
        self.assertEqual((min(autotaratura.griglia("favorite", 1.0)), max(autotaratura.griglia("favorite", 1.0))), (.95, 1.05))
        R = [{"id": f"liga/{i}", "t": i} for i in range(500)]
        rumore = random.Random(3)
        x = {i: rumore.gauss(-.05, 1) for i in range(500)}
        r = autotaratura.prova(R, lambda S, ora: 1, lambda q, v: x[q["t"]] if v else 0.0, 0)
        self.assertTrue(0 < r["z"] < 2.5 and not r["adotta"], r)

    def test_correzioni_tolte_dai_pronostici_salvati(self):
        """Il valore grezzo è quello prima di SPREAD e TOT: si ricava con il «tar» salvato."""
        f = {"lh": 2.0, "la": 1.0, "tar": {"y": [0, 1], "g": [0, 1], "s": 1.25, "t": 1.1}}
        P, _, _ = autotaratura.righe({"liga": {"matches": {"1": {"start": 1_797_000_000, "final": f, "result": {"hs": 1, "as": 0}}}}})
        self.assertAlmostEqual(P[0]["tot"], 3 / 1.1)
        self.assertAlmostEqual(P[0]["q"], 2 ** .8)

    def test_giro_da_un_file_rovinato(self):
        for s in ({"par": dict(autotaratura.BASE, favorite=dict(autotaratura.BASE["favorite"], maggiori=9))}, {"par": dict(autotaratura.BASE, gialli=None)}, {}):
            self.assertTrue(autotaratura.valido(autotaratura.giro(s, storico_finto(60, (-0.85, 0.50)))[0]))

    def test_copia_buona(self):
        with tempfile.TemporaryDirectory() as t:
            f, c = Path(t) / "taratura.json", Path(t) / "taratura-copia.json"
            with mock.patch.multiple(server, TARATURA_FILE=f, TARATURA_COPIA=c):
                self.assertIsNone(server.taratura_leggi())
                buono = {"par": autotaratura.BASE}
                server.taratura_scrivi(buono)
                f.write_text("{rotto")
                self.assertEqual(server.taratura_leggi(), buono)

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
