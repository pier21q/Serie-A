"""Controlli automatici dei dati di una lega, a ogni aggiornamento (sul Mac e su GitHub): cercano incoerenze tra le
parti (classifica e risultati, giocatori e squadre, letture e punteggi, pronostici, storico, allenatori) e valori scala nei pronostici dei giocatori. Non correggono niente: dicono cosa guardare. Dal 19/12/2026 ogni anomalia (Voce) la
verifica da sola verifica.py, a ogni aggiornamento: sul sito restano da guardare solo quelle che la verifica conferma.

Nati dal controllo generale del 14/10/2026: gli errori trovati quel giorno erano silenziosi (nessun crash, numeri
sbagliati), visibili solo confrontando le parti tra loro. ricerca/controllo.py li lancia sui dati salvati del Mac."""
import collections
import time


class Voce(str):
    """Un'anomalia: il testo, più `c` (tipo) e `x` (riferimenti: squadra, partita, giocatore) per verifica.py. È una
    stringa, quindi chi legge solo i testi (ricerca/controllo.py, le pagine) non cambia."""
    def __new__(cls, testo, c="", **x):
        v = super().__new__(cls, testo)
        v.c, v.x = c, x
        return v

    @property
    def chiave(self):
        """Uguale da un giro all'altro anche se i numeri del testo cambiano."""
        return ":".join([self.c] + [str(self.x[k]) for k in ("id", "src") if self.x.get(k) is not None])


def check_data(data, snap, hist, M):
    """-> elenco di anomalie (Voce). data: cache/data.json; snap: la fotografia; hist: lo storico; M: le partite."""
    out = []
    bad = lambda c, x, *a: out.append(Voce(" ".join(str(v) for v in a), c, **x))
    cup = (snap.get("league") or {}).get("cup")
    played = [e for e in data.get("played") or [] if e.get("hs") is not None and e.get("status") == "finished"]
    rows = (data.get("standings") or {}).get("total") or []
    name = {str(r["team"]["id"]): r["team"]["name"] for r in rows}
    # le partite finite da poche ore la classifica ESPN può non contarle ancora (Celta-Levante dell'08/11/2026): va
    # bene sia con loro sia senza, se no era un falso allarme
    now = time.time()   # una partita «finita» con la data nel futuro è un errore (sospesa): non è recente
    recent = {str(e["id"]) for e in played if now - 8 * 3600 < e["start"] <= now}
    rec_n = collections.Counter(str(e[s]["id"]) for e in played if str(e["id"]) in recent for s in ("home", "away"))
    # 1. classifica rifatta dai risultati (in coppa solo la fase campionato)
    tab = collections.defaultdict(lambda: [0, 0, 0, 0, 0, 0])   # p w d l gf ga
    tab_old = collections.defaultdict(lambda: [0, 0, 0, 0, 0, 0])   # senza le partite delle ultime ore
    for e in played:
        if cup and e.get("stage") not in (None, "league-phase"):
            continue
        h, a = str(e["home"]["id"]), str(e["away"]["id"])
        for t, gf, ga in ((h, e["hs"], e["as"]), (a, e["as"], e["hs"])):
            for tb in (tab, tab_old) if str(e["id"]) not in recent else (tab,):
                r = tb[t]
                r[0] += 1
                r[4] += gf
                r[5] += ga
                r[1 if gf > ga else 2 if gf == ga else 3] += 1
    for r in rows:
        t = str(r["team"]["id"])
        mine = tab.get(t, [0] * 6)
        if [r["p"], r["w"], r["d"], r["l"], r["gf"], r["ga"]] not in (mine, tab_old.get(t, [0] * 6)):
            bad("classifica", {"id": t, "tab": [r["p"], r["w"], r["d"], r["l"], r["gf"], r["ga"]], "mio": list(mine)}, "classifica di", name[t], "diversa dai risultati:", [r["p"], r["w"], r["d"], r["l"], r["gf"], r["ga"]], "invece di", mine)
        # le penalizzazioni lette da ESPN (`ded`, 03/12/2026) non sono anomalie: Juve Stabia 12 punti = 3·4 + 4 − 4
        if r["pts"] != 3 * r["w"] + r["d"] - (r.get("ded") or 0):
            bad("punti", {"id": t}, "punti di", name[t], r["pts"], "invece di", 3 * r["w"] + r["d"] - (r.get("ded") or 0), "(penalizzazione?)")
    # 2. partite doppie e giornate con una squadra due volte
    ids = collections.Counter(str(e["id"]) for lst in ("played", "next", "live") for e in data.get(lst) or [])
    for k, n in ids.items():
        if n > 1:
            bad("ripetuta", {"id": k}, "partita ripetuta", k, n, "volte")
    rnd = collections.defaultdict(collections.Counter)
    for e in (data.get("played") or []) + (data.get("next") or []):
        if not cup or e.get("stage") in (None, "league-phase"):
            for s in ("home", "away"):
                rnd[e.get("round")][str(e[s]["id"])] += 1
    for r_, c in rnd.items():
        if r_ is None:   # i recuperi senza giornata (server.number_rounds_auto)
            continue
        twice = [name.get(t, t) for t, n in c.items() if n > 1]
        if twice:
            bad("giornata", {"id": r_}, "giornata", r_, "con squadre due volte:", ", ".join(twice))
    # 3. giocatori contro squadre (i gol di chi ha cambiato squadra in stagione contano anche quelli con l'altra)
    # gli autogol degli avversari sono gol della squadra che nessun suo giocatore ha segnato; se il tabellino ha già
    # dato quel gol a un giocatore (Estrela-Sporting 2-2 dell'8/8/2026: autogol di Rui Silva nella cronaca, gol di
    # Bénito nel tabellino) non si conta
    moved, og_for = collections.defaultdict(set), collections.Counter()
    for e in played:
        m = M.get(str(e["id"])) or {}
        box_g = collections.Counter()
        for x in ((m.get("box") or {}).get("players") or {}).values():
            if x.get("side") in ("home", "away"):
                moved[x.get("name")].add(str(e[x["side"]]["id"]))
                box_g[x["side"]] += x.get("goals") or 0
        ev = m.get("ev") or {}
        og = collections.Counter()
        for x in (ev.get("ev") or []) if isinstance(ev, dict) else ev:
            if x.get("k") == "og" and x.get("s") in ("home", "away"):
                og["away" if x["s"] == "home" else "home"] += 1
        for s_, n_ in og.items():
            og_for[str(e[s_]["id"])] += max(0, min(n_, e["hs" if s_ == "home" else "as"] - box_g[s_]))
    by_team = collections.defaultdict(list)
    for p in data.get("players") or []:
        by_team[str(p.get("teamId"))].append(p)
    tm = {str(r["team"]["id"]): r["p"] for r in rows}
    # gol della squadra dai risultati, non dalla classifica ESPN, che le partite delle ultime ore può non contarle ancora
    gf = {str(r["team"]["id"]): tab[str(r["team"]["id"])][4] for r in rows}
    for t, ps in by_team.items():
        if t not in tm:
            if sum(p.get("minutesPlayed") or 0 for p in ps) > 0:
                bad("fantasma", {"id": t}, "giocatori di una squadra che non c'è:", t, len(ps))
            continue
        if not cup:
            mins = sum(p.get("minutesPlayed") or 0 for p in ps)
            exp = tm[t] * 990
            if exp and not any(.93 <= mins / ((tm[t] + j) * 990) <= 1.07
                               for j in range(-rec_n[t], rec_n[t] + 1) if tm[t] + j > 0):
                bad("minuti", {"id": t}, "minuti dei giocatori di", name[t], round(mins), "attesi circa", exp)
            g = sum(p.get("goals") or 0 for p in ps)
            g_stay = sum(p.get("goals") or 0 for p in ps if len(moved.get(p["name"]) or ()) <= 1)
            if g_stay > gf[t] - og_for[t] or gf[t] - og_for[t] - g > max(2, .12 * gf[t]):
                bad("gol", {"id": t}, "gol dei giocatori di", name[t], g, "contro i gol della squadra", gf[t], f"(di cui {og_for[t]} autogol)" if og_for[t] else "")
        for p in ps:
            if (p.get("minutesPlayed") or 0) > (tm[t] + rec_n[t] if not cup else 20) * 90 + 60:
                bad("impossibili", {"id": p["id"], "team": t}, "minuti impossibili:", p["name"], p.get("minutesPlayed"), "in", tm.get(t), "partite")
        for n_, c in collections.Counter(p["name"] for p in ps).items():
            nums = [p.get("num") for p in ps if p["name"] == n_]
            # stesso nome e numeri di maglia diversi: due persone (allo Shakhtar due «Pedrinho», il 10 e il 13)
            if c > 1 and (None in nums or len(set(nums)) < len(nums)):
                bad("doppio", {"id": f"{t}/{n_}", "pids": [p["id"] for p in ps if p["name"] == n_]}, "giocatore doppio in", name.get(t, t) + ":", n_)
    # 4. pronostici
    for f in snap.get("fixtures") or []:
        s = f["p1"] + f["px"] + f["p2"]
        if abs(s - 1) > .01 or not (0.1 < f["lh"] < 5 and 0.1 < f["la"] < 5):
            bad("pronostico", {"id": f["id"]}, "pronostico strano", f["id"], round(s, 3), f["lh"], f["la"])
    # 5. letture contro risultati
    for k, r in (snap.get("reads") or {}).items():
        if len(r.get("goals") or []) != r["hs"] + r["as"]:
            bad("lettura", {"id": k}, "lettura", k, f"{r['hs']}-{r['as']}", "con", len(r.get("goals") or []), "gol")
        if min(r["xg"]) < 0 or max(r["xg"]) > 8:
            bad("xg", {"id": k}, "xG strani nella lettura", k, r["xg"])
    # 6. storico: esito giusto
    for k, it in ((hist or {}).get("matches") or {}).items():
        res, ev = it.get("result"), it.get("eval") or {}
        if res and ev.get("outcome"):
            o = "1" if res["hs"] > res["as"] else "X" if res["hs"] == res["as"] else "2"
            if ev["outcome"] != o:
                bad("storico", {"id": k}, "storico: esito sbagliato", k)
    # 7. allenatori
    no = [t["name"] for t in (snap.get("teams") or {}).values() if not t.get("coach") and not t.get("vacant")]
    if no:
        bad("allenatori", {"id": "lega"}, "squadre senza allenatore:", ", ".join(no))
    return out


def check_predictions(snap):
    """Valori fuori scala nei pronostici dei giocatori (caso Muriqi del 14/10/2026: 6,7 falli e 73% di giallo per
    una base senza falli): più di 4 falli, giallo oltre il 45%, gol oltre il 75%, più di 6 tiri, un giocatore con più
    del 40% dei falli della squadra. -> elenco di testi.
    Gol: la soglia era il 65% e segnalava solo Harry Kane in casa contro le ultime (68-70%). L'11/11/2026, con
    taratura.py rifatto sui soli dati di prima (5 leghe, 11.000 titolari), sopra il 50% le probabilità di segnare
    risultano basse, non alte: previsto 55% → vero 68% (22 casi), previsto 64% → vero 80% (5). Kane è nel caso."""
    out = []
    teams = snap.get("teams") or {}
    nm = lambda t: (teams.get(str(t)) or {}).get("name") or t
    for f in snap.get("fixtures") or []:
        P = f.get("P") or {}
        for side in ("home", "away"):
            ps = (P.get("players") or {}).get(side) or []
            tf = sum(p.get("fouls") or 0 for p in ps) or 1
            for p in ps:
                why, num = [], {}
                if (p.get("fouls") or 0) > 4.0:
                    why.append(f"{p['fouls']:.1f} falli")
                    num["falli"] = p["fouls"]
                if (p.get("pYellow") or 0) > .45:
                    why.append(f"giallo al {p['pYellow']:.0%}")
                    num["giallo"] = p["pYellow"]
                if (p.get("pGoal") or 0) > .75:
                    why.append(f"gol al {p['pGoal']:.0%}")
                    num["gol"] = p["pGoal"]
                if (p.get("shots") or 0) > 6:
                    why.append(f"{p['shots']:.1f} tiri")
                    num["tiri"] = p["shots"]
                if tf > 3 and (p.get("fouls") or 0) / tf > .4:
                    why.append(f"{(p.get('fouls') or 0) / tf:.0%} dei falli della squadra")
                    num["quota"] = p.get("fouls") or 0
                if why:
                    out.append(Voce(f"{nm(f['home'])}-{nm(f['away'])}: {p.get('name')} con " + ", ".join(why), "fuori scala",
                                    id=f"{f['id']}/{p.get('id')}", pid=p.get("id"), num=num))
    return out


def check_links(data, links=None):
    """Collegamenti tra le fonti che sembrano sbagliati: minuti molto diversi tra ESPN e Understat o Opta (oltre 150 e
    oltre il 40%: il 14/10/2026 il collegamento con i minuti, partito con troppe poche partite, aveva preso Jannik
    Schuster per Kevin Schade), e i casi in cui nome e minuti indicano due giocatori diversi."""
    out = []
    for s in (data.get("compare") or {}).get("sources") or []:
        if s.get("src") not in ("Understat", "Opta"):
            continue
        for x in s.get("diff") or []:
            for k, a, b in x["d"]:
                if k == "minuti" and a is not None and b is not None and abs(a - b) > max(150, .4 * max(a, b)):
                    out.append(Voce(f"{x['name']}: {a:.0f} minuti per ESPN e {b:.0f} per {s['src']} (collegamento sbagliato?)",
                                    "collegamento", id=x["id"], src=s["src"], a=a, b=b))
    out += [Voce(t, "squadre", id=t) for t in (links or {}).get("squadre") or []]
    ids = (links or {}).get("ids") or []
    out += [Voce(f"nome e minuti non tornano: {c}", "conflitto", id=ids[i][0] if i < len(ids) else c, ids=ids[i] if i < len(ids) else None)
            for i, c in enumerate((links or {}).get("conflicts") or [])]
    return out


def summary(data, snap, hist, M, links=None, esamina=None, memoria=None, corrette=None, voci=None):
    """Tutti i controlli, per la fotografia: {"ok", "n", "data", "pred", "compare", "links"}.
    Dal 19/12/2026 ogni anomalia passa da `esamina` (verifica.esamina, sui dati già in casa): -> spiegazione se è un falso
    allarme, None se resta aperta. «n», «data» e «pred» contano solo quelle aperte; «aperte» dice da quando, quante volte è
    stata ricontrollata alla fonte e com'è andata (`memoria`, di verifica.ripara); «verificate» le spiegate, «corrette» le
    ultime sistemate da sole. Se `voci` è una lista ci finiscono le Voce aperte, per la riparazione."""
    d, pr, spiegate = [], [], []
    for lista, tutte in ((d, check_data(data, snap, hist, M) + check_links(data, links)), (pr, check_predictions(snap))):
        for v in tutte:
            perche = None
            if esamina:
                try:
                    perche = esamina(v)
                except Exception as ex:   # una verifica che si rompe non nasconde l'anomalia
                    perche = None
                    v.x["errore"] = f"{type(ex).__name__}: {ex}"[:120]
            if perche:
                spiegate.append({"t": str(v), "nota": perche, "k": v.chiave})
            else:
                lista.append(v)
    if voci is not None:
        voci[:] = d + pr
    mem = memoria or {}
    aperte = [dict({"t": str(v)}, **{k: (mem.get(v.chiave) or {}).get(k) for k in ("dal", "ultima", "n", "nota", "esito")}) for v in d + pr]
    cmp_ = data.get("compare") or {}
    # fonti esterne non allineate (revisione del 03/12/2026: il sito diceva «tutto torna» anche con centinaia di giocatori
    # diversi dalla UEFA): più di un quarto dei giocatori confrontati con numeri diversi. Opta resta fuori: arriva con
    # giorni di ritardo, sarebbe sempre accesa. Non entra in "ok" (i controlli interni), le pagine la dicono a parte
    warn = [{k: s.get(k) for k in ("src", "n", "nDiff")} for s in cmp_.get("sources") or []
            if s.get("src") != "Opta" and (s.get("n") or 0) >= 10 and (s.get("nDiff") or 0) > .25 * s["n"]]
    for w in list(warn):   # la fonte diversa per tanti giocatori è solo indietro? (verifica.py, sulle partite in comune)
        v = Voce(f"{w['src']} diversa per {w['nDiff']} giocatori su {w['n']}", "fonte", id=w["src"])
        try:
            perche = esamina(v) if esamina else None
        except Exception:
            perche = None
        if perche:
            warn.remove(w)
            spiegate.append({"t": str(v), "nota": perche})
    return {"ok": not d and not pr, "n": len(d) + len(pr), "data": d[:30], "pred": pr[:30], "cmpWarn": warn,
            "aperte": aperte[:30], "verificate": spiegate[:30], "nVerificate": len(spiegate), "corrette": list(corrette or [])[:12],
            "compare": [{k: s.get(k) for k in ("src", "n", "same", "nDiff", "diff")} for s in cmp_.get("sources") or []],
            "links": links if (links or {}).get("players") is not None else None}


# ---------- salute del giro su GitHub (rimedi 3 e 5 di AFFIDABILITA.md, 03/12/2026) ----------
# Il passo «Salute» del workflow la lancia dopo le 14 leghe: python app/controlli.py salute <dati> <sito> <inizio>.

FERMA_ORE = 48   # una fonte ferma da più di 48 ore apre la issue «fonte ferma» (una sola, aggiornata a ogni giro)


def _leggi(path):
    import json
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def salute_giro(dati, sito_dir, leghe, inizio, now=None, ore=FERMA_ORE):
    """Com'è andato il giro, dai file delle leghe. dati, sito_dir: cartelle dei rami «dati» e «sito»; leghe: le
    sottocartelle (sito.LEGHE_DIR, "" per la Serie A); inizio: ora d'inizio del giro.
    -> {"guasti": [...], "fermi": [...]}: guasti = leghe non salvate o non ripubblicate in questo giro e guasti
    segnati da server.guasto (giro rosso); fermi = fonti ferme da più di `ore` ore (solo avviso, una issue): con
    l'ultimo dato buono più vecchio di così e segnate «stale» da server.source_health (Understat ferma dal 01/11
    risultava buona: secondo giro del 03/12/2026), oppure in errore da più di così."""
    import os
    now = now or time.time()
    guasti, fermi, salvate = [], [], 0
    for lega in leghe:
        nome = lega or "serie-a"
        ese = _leggi(os.path.join(dati, lega, "esecuzione.json")) or {}
        if (ese.get("at") or 0) < inizio:
            guasti.append(f"{nome}: dati non salvati in questo giro")
        else:
            salvate += 1
            guasti += [f"{nome}: {v}" for v in (ese.get("guasti") or {}).values()]
        snap = _leggi(os.path.join(sito_dir, lega, "dati.json")) or {}
        if (snap.get("generatedAt") or 0) < inizio:
            guasti.append(f"{nome}: pagina del sito non rifatta in questo giro")
        for fonte, h in sorted((ese.get("fonti") or {}).items()):
            h = h or {}
            since = h.get("errSince")
            dur = max((h["ageH"] * 3600 if h.get("stale") and h.get("ageH") is not None else 0),
                      (now - since if since and not h.get("ok") else 0))
            if dur > ore * 3600:
                quanto = f"{dur / 86400:.0f} giorni" if dur >= 2 * 86400 else f"{dur / 3600:.0f} ore"
                fermi.append(f"{nome}: {fonte} ferma da {quanto} ({(h.get('msg') or '')[:120]})")
    if not salvate:   # nessuna lega è arrivata in fondo (per esempio la prova del codice è fallita): una riga sola
        guasti = ["nessuna lega aggiornata in questo giro"]
    return {"guasti": guasti, "fermi": fermi}


if __name__ == "__main__":
    import json
    import os
    import sys
    if sys.argv[1:2] == ["salute"] and len(sys.argv) == 5:
        import sito
        r = salute_giro(sys.argv[2], sys.argv[3], sito.LEGHE_DIR, float(sys.argv[4]))
        nota = lambda t: str(t).replace("%", "%25").replace("\r", " ").replace("\n", " ")
        for g in r["guasti"]:
            print(f"::error::{nota(g)}", flush=True)
        for f in r["fermi"]:
            print(f"::warning::Fonte ferma: {nota(f)}", flush=True)
        print(f"Salute del giro: {len(r['guasti'])} guasti, {len(r['fermi'])} fonti ferme da più di {FERMA_ORE} ore")
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
                f.write(f"guasti={json.dumps(r['guasti'])}\nfermi={json.dumps(r['fermi'])}\n")
        sys.exit(1 if r["guasti"] else 0)
    print("uso: python controlli.py salute <cartella dati> <cartella sito> <inizio del giro>")
    sys.exit(2)
