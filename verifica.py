"""Verifica automatica delle anomalie trovate da controlli.py, a ogni aggiornamento (19/12/2026, richiesta dell'utente: «i
dati da verificare vengano veramente verificati»). Prima l'app diceva solo «N cose da verificare» e toccava a chi legge.

Ogni anomalia (controlli.Voce) ha tre esiti possibili:
- **spiegata** (`esamina`, senza rete, a ogni fotografia): un secondo conto sui dati di partenza dice che non è un errore.
  Esempio del 19/12: «Koleosho 884 minuti per ESPN e 526 per Understat». Understat è fermo al 1° novembre: sulle partite
  che hanno tutte e due le fonti i minuti coincidono, quindi il collegamento è giusto. Non si conta più tra gli avvisi;
- **corretta** (`ripara`): si torna alla fonte (tabellino, classifica, calendario di ESPN, allenatori di Wikipedia) o si
  rimette a posto il dato dell'app (giornata sbagliata, partita doppia), si rifanno i conti e l'anomalia sparisce;
- **aperta**: resta sul sito, ma con scritto da quando, quante volte è stata ricontrollata e che cosa dice la fonte.

`cronache`: rilegge le partite con la cronaca ridotta (niente tiri, quindi niente xG). Il 19/12/2026 erano 54 in 11 leghe,
tutte finite 0-0: la cronaca completa c'era, la buttava via letture.parse_espn (corretto quel giorno). Serve anche quando
ESPN dà la cronaca completa solo ore dopo la partita.

Regole: nessuna anomalia si nasconde senza una prova nei dati; il pronostico non si tocca mai da qui; una rilettura che dà
meno di quello che c'era si butta via. Pezzo di server.py come espn.py: i nomi restano raggiungibili come server.<nome>."""
import collections
import copy

import server
from server import (CUP, EXTRA, HISTORY, LEGA, MATCHES, PRIOR, REG, data_breve, errtxt, log, math, model, time)

# quante volte si torna alla fonte: a ogni aggiornamento le prime VOLTE, poi ogni RIPROVA secondi (l'esame senza rete si
# rifà comunque a ogni aggiornamento)
VOLTE, RIPROVA = 4, 3 * 3600
TIENI_CORRETTE = 14 * 86400   # le correzioni restano nell'elenco due settimane
NON_CORRETTE = ("errore dell'app da correggere", "tornata a posto da sola", "ha giocato troppo poco", "il numero va preso con cautela")
CRONACHE_PER_GIRO = 12        # cronache complete da rileggere in un giro (poi si continua al giro dopo)


def dati():
    return server.STATE["data"] or {}


def giocate(d):
    return [e for e in d.get("played") or [] if e.get("hs") is not None]


def nome_partita(e):
    return f"{e['home']['name']}-{e['away']['name']} del {data_breve(e['start'])}"


def tabellino(e):
    return ((MATCHES.get(str(e["id"])) or {}).get("box") or {}).get("players") or {}


# ---------- esame: l'anomalia è un falso allarme? ----------

def minuti_in_comune(d, cid, uids=None):
    """Minuti di un giocatore secondo ESPN e Understat, partita per partita, solo sulle partite che hanno tutte e due le
    fonti. -> {"n": partite in comune, "espn", "us": minuti, "storti": partite con più di 10 minuti di differenza,
    "senza": partite giocate che Understat non ha, "altri": differenze di gol e cartellini nelle partite in comune}."""
    cid = str(cid)
    uids = {str(u) for u in uids} if uids else {str(u) for u, c in REG["us"].items() if str(c) == cid}
    eids = {str(x) for x, c in REG["espn"].items() if str(c) == cid}
    r = {"n": 0, "espn": 0, "us": 0, "storti": 0, "senza": 0, "altri": 0}
    for e in giocate(d):
        box = tabellino(e)
        mio = [p for k, p in box.items() if str(k) in eids]
        em = sum(p.get("min") or 0 for p in mio)
        usr = (MATCHES.get(str(e["id"])) or {}).get("usr") or {}
        if not box:
            continue
        if not usr:
            r["senza"] += em > 0
            continue
        suo = [x for s in ("home", "away") for x in usr.get(s) or [] if str(x[0]) in uids]
        um = sum(x[1] for x in suo)
        if em or um:
            r["n"] += 1
            r["espn"] += em
            r["us"] += um
            r["storti"] += abs(em - um) > 10
            for k, i in (("goals", 2), ("yc", 4), ("rc", 5)):
                r["altri"] += abs(sum(p.get(k) or 0 for p in mio) - sum(x[i] for x in suo if len(x) > i))
    return r


def combacia(r):
    """I minuti delle partite in comune dicono che è la stessa persona (una partita storta su cinque al massimo). Almeno tre
    partite, come server.us_links_by_minutes: con una sola da 90 minuti combaciano in tanti."""
    return r["n"] >= 3 and r["us"] > 0 and r["storti"] <= r["n"] // 5 and abs(r["espn"] - r["us"]) <= max(20, .08 * r["espn"])


def esame_collegamento(v):
    d = dati()
    if v.x.get("src") == "Understat":
        r = minuti_in_comune(d, v.x["id"])
        # con Understat fermo l'app completa i totali con ESPN (server.us_season): le partite che mancano dovrebbero già
        # esserci, quindi «Understat non le ha» non spiega niente. Il 19/12/2026 così si scusavano due giocatori del Paris
        # FC, e l'errore era vero: per l'app il Paris FC di Understat era il PSG
        if r["senza"] and combacia(r) and not server.STATUS.get("usFill"):
            # numeri arrotondati: i minuti di recupero non sono uguali nelle due fonti
            return (f"collegamento giusto: sulle {r['n']} partite che hanno tutte e due le fonti i minuti coincidono "
                    f"({round(r['espn'])} e {round(r['us'])}). Understat non ha le altre {r['senza']}")
        return None
    # Opta: indietro di qualche partita? Senza le ultime k partite della squadra i minuti ESPN devono fare il totale di Opta,
    # per lui e per i compagni che erano in campo. Fino al 22/12/2026 si guardava solo lui, e fino al 4% dei collegamenti
    # sbagliati tra compagni passava per giusto
    pl = {str(p["id"]): p for p in d.get("players") or []}
    lui = pl.get(str(v.x["id"])) or {}
    t = str(lui.get("teamId"))
    mie = sorted((e for e in giocate(d) if t in (str(e["home"]["id"]), str(e["away"]["id"])) and tabellino(e)), key=lambda e: -e["start"])
    canon = lambda k: str(REG["espn"].get(str(k)))
    for k in range(1, 5):
        via = collections.Counter()
        for e in mie[:k]:
            for x, p in tabellino(e).items():
                via[canon(x)] += p.get("min") or 0
        torna = lambda p, om: abs((p.get("minutesEspn") or 0) - via[str(p["id"])] - om) <= 20
        if not lui or not via[str(lui["id"])] or not torna(lui, v.x["b"]):
            continue
        altri = [torna(p, p["srcOpta"][0]) for c, m in via.items() if m >= 30 and c != str(lui["id"])
                 for p in [pl.get(c)] if p and p.get("srcOpta") and p["srcOpta"][0] is not None]
        if len(altri) >= 5 and sum(altri) >= .7 * len(altri):
            return (f"collegamento giusto: Opta non ha ancora {'l’ultima partita' if k == 1 else f'le ultime {k} partite'} della squadra "
                    f"(torna anche per {sum(altri)} compagni su {len(altri)})")
    return None


def esame_conflitto(v):
    """Il nome dice un giocatore e i minuti un altro: valgono i minuti delle partite in comune con quello del nome."""
    uid, per_nome = (v.x.get("ids") or [None, None, None])[:2]
    if uid is None or per_nome is None:
        return None
    r = minuti_in_comune(dati(), per_nome, [uid])
    return f"collegamento giusto: nome uguale e minuti uguali nelle {r['n']} partite in comune" if r["n"] >= 3 and combacia(r) else None


def esame_fonte(v):
    """Understat diverso per tanti giocatori: se sulle partite in comune tornano minuti, gol e cartellini, è solo indietro."""
    if v.x["id"] != "Understat" or server.STATUS.get("usFill"):   # come in esame_collegamento
        return None
    d = dati()
    diff = next((s.get("diff") or [] for s in (d.get("compare") or {}).get("sources") or [] if s.get("src") == "Understat"), [])
    rr = [minuti_in_comune(d, x["id"]) for x in diff]
    rr = [r for r in rr if r["n"]]
    buoni = sum(1 for r in rr if r["senza"] and combacia(r) and not r["altri"])
    if len(rr) >= 5 and buoni >= .9 * len(rr):
        return f"Understat è solo indietro: sulle partite che ha, minuti, gol e cartellini tornano per {buoni} giocatori su {len(rr)} ricontrollati"
    return None


def esame_classifica(v):
    """La classifica di ESPN non conta ancora l'ultima partita (o le ultime due): togliendola i conti tornano."""
    now, t = time.time(), v.x["id"]
    mie = sorted((e for e in giocate(dati()) if t in (str(e["home"]["id"]), str(e["away"]["id"]))
                  and (not CUP or e.get("stage") in (None, "league-phase"))), key=lambda e: -e["start"])[:2]
    fresche = [e for e in mie if 0 <= now - e["start"] < 3 * 86400]
    for togli in [[e] for e in fresche] + ([fresche] if len(fresche) == 2 else []):
        r = list(v.x["mio"])
        for e in togli:
            gf, ga = (e["hs"], e["as"]) if str(e["home"]["id"]) == t else (e["as"], e["hs"])
            r = [r[0] - 1, r[1] - (gf > ga), r[2] - (gf == ga), r[3] - (gf < ga), r[4] - gf, r[5] - ga]
        if r == list(v.x["tab"]):
            return "la classifica di ESPN non conta ancora " + " e ".join(nome_partita(e) for e in togli)
    return None


def esame_doppio(v):
    """Stesso nome, due persone: solo se hanno giocato nella stessa partita, o se hanno due id ESPN e due numeri di maglia
    diversi. Due id da soli non bastano: ESPN a volte ne dà due alla stessa persona (Barbero, espn.ESPN_SAME)."""
    pids = {str(p) for p in v.x["pids"]}
    for e in giocate(dati()):
        qui = {str(REG["espn"].get(str(k))) for k, p in tabellino(e).items() if p.get("min")} & pids
        if len(qui) > 1:
            return f"due giocatori diversi con lo stesso nome: in campo insieme in {nome_partita(e)}"
    ids = {p: str((REG["info"].get(p) or {}).get("espnId") or "") for p in pids}
    num = {p: str((REG["info"].get(p) or {}).get("num") or "") for p in pids}
    if all(ids.values()) and all(num.values()) and len(set(ids.values())) == len(set(num.values())) == len(pids):
        return "due giocatori diversi con lo stesso nome: ESPN dà a ognuno il suo id e il suo numero di maglia"
    return None


def ritmo(pid):
    """Numeri veri per 90' di un giocatore (stagione in corso più la base), con almeno 450 minuti; se no None."""
    s = collections.Counter()
    for p in [p for p in dati().get("players") or [] if str(p.get("id")) == str(pid)] \
            + [p for p in PRIOR.get("players") or [] if str(p.get("id")) == str(pid)]:
        for k in ("minutesPlayed", "fouls", "yellowCards", "goals", "expectedGoals", "totalShots"):
            s[k] += p.get(k) or 0
    if s["minutesPlayed"] < 450:
        return None
    q = {k: v / s["minutesPlayed"] * 90 for k, v in s.items()}
    q["min"] = s["minutesPlayed"]
    return q


def falli_noti(pid):
    """I compagni con abbastanza minuti hanno i loro falli? Se mancano, la quota di un giocatore è alta solo per quello."""
    ps = dati().get("players") or []
    t = next((str(p.get("teamId")) for p in ps if str(p.get("id")) == str(pid)), None)
    c = [p for p in ps if t and str(p.get("teamId")) == t and str(p.get("id")) != str(pid) and (p.get("minutesPlayed") or 0) >= 270]
    return len(c) >= 6 and sum(1 for p in c if (p.get("fouls") or 0) > 0) >= .7 * len(c)


def esame_fuori_scala(v):
    """Un numero alto nel pronostico di un giocatore è giusto se è il suo ritmo vero: almeno il 70% del valore previsto
    nei suoi 90' (60% per gialli e gol, dove contano anche avversario e arbitro)."""
    q = ritmo(v.x["pid"])
    if not q:
        return None
    num, veri = v.x["num"], []
    if "quota" in num and not falli_noti(v.x["pid"]):
        return None
    lam = lambda p: -math.log(max(1e-6, 1 - min(p, .999999)))
    prove = {"falli": lambda x: (q["fouls"], .7 * x, "falli"), "quota": lambda x: (q["fouls"], .7 * x, "falli"),
             "tiri": lambda x: (q["totalShots"], .7 * x, "tiri"), "giallo": lambda x: (q["yellowCards"], .6 * lam(x), "gialli"),
             "gol": lambda x: (max(q["goals"], q["expectedGoals"]), .6 * lam(x), "gol o gol attesi")}
    for k, x in num.items():
        vero, serve, cosa = prove[k](x)
        if vero < serve:
            return None
        veri.append(f"{vero:.2f} {cosa}".replace(".", ","))
    return f"è il suo ritmo vero: {', '.join(dict.fromkeys(veri))} ogni 90 minuti in {round(q['min'])} minuti" if veri else None


ESAMI = {"collegamento": esame_collegamento, "conflitto": esame_conflitto, "fonte": esame_fonte, "classifica": esame_classifica,
         "doppio": esame_doppio, "fuori scala": esame_fuori_scala}


def esamina(v):
    """-> perché l'anomalia è un falso allarme, None se resta aperta."""
    f = ESAMI.get(v.c)
    try:
        return f(v) if f else None
    except Exception as e:   # l'esame non deve mai fermare la fotografia: l'anomalia resta aperta
        log(f"Anomalia non esaminata ({v}): {type(e).__name__}: {errtxt(e)}")
        return None


# ---------- riparazione: si torna alla fonte o si sistema il dato dell'app ----------

def cala(prima, dopo, tolleranza=0.0):
    return dopo < prima * (1 - tolleranza)


async def rileggi(e):
    """Tabellino e cronaca di una partita riletti da ESPN. Se la rilettura vale meno di quello che c'era si rimette tutto
    com'era: il tabellino se ha più difetti, o gli stessi con meno giocatori, minuti o gol; la cronaca se perde eventi o
    diventa ridotta senza avvicinarsi al risultato. Prima del 22/12/2026 si contavano solo i giocatori, e un tabellino con
    undici giocatori a zero minuti sostituiva quello buono."""
    k = str(e["id"])
    prima = copy.deepcopy(MATCHES[k]) if MATCHES.get(k) else None
    await server.espn_summary(e)
    if prima:
        dopo = MATCHES[k]
        ps = lambda m: list((((m.get("box") or {}).get("players")) or {}).values())
        som = lambda m, c: sum(p.get(c) or 0 for p in ps(m))
        q0, q1 = len(difetti(e, prima)), len(difetti(e, dopo))
        meno = len(ps(dopo)) < len(ps(prima)) or cala(som(prima, "min"), som(dopo, "min"), .01) or som(dopo, "goals") < som(prima, "goals")
        if ps(prima) and (q1 > q0 or (q1 == q0 and meno)):
            MATCHES[k] = prima
        else:
            ev = lambda m: (m.get("ev") or {}).get("ev") or []
            manca = lambda m: abs(sum(1 for g in ev(m) if g.get("k") in ("goal", "og")) - (e["hs"] + e["as"]))
            ridotta = lambda m: bool((m.get("ev") or {}).get("kr"))
            if ev(prima) and manca(dopo) >= manca(prima) and (cala(len(ev(prima)), len(ev(dopo)), .1) or (ridotta(dopo) and not ridotta(prima))):
                dopo["ev"] = prima["ev"]
        it = (HISTORY.get("matches") or {}).get(k)
        if it and "real" in it and ps(MATCHES[k]) and MATCHES[k].get("box") != prima.get("box"):
            it.pop("real")   # i numeri veri dello storico si rifanno dal tabellino nuovo (storico.update_history): servono all'auto-taratura
    server.VERSION["matches"] += 1
    return MATCHES[k]


def difetti(e, m=None):
    """Che cosa non torna nel tabellino di una partita (m: la sua voce, se non è quella di MATCHES): -> {lato: testo}."""
    m = m if m is not None else MATCHES.get(str(e["id"])) or {}
    box, out, ev = (m.get("box") or {}).get("players") or {}, {}, m.get("ev") or {}
    for s, opp in (("home", "away"), ("away", "home")):
        mine = [p for p in box.values() if p.get("side") == s]
        if not mine:
            out[s] = "manca il tabellino"
            continue
        mins = sum(p.get("min") or 0 for p in mine)
        if abs(mins - 990) > 45 and not any(p.get("rc") for p in mine):
            out[s] = f"{round(mins)} minuti invece di 990"
        gol, fatti = sum(p.get("goals") or 0 for p in mine), e["hs" if s == "home" else "as"]
        og = sum(1 for x in ev.get("ev") or [] if x.get("k") == "og" and x.get("s") == opp)
        if not gol <= fatti <= gol + og:
            out[s] = f"{round(gol)} gol dei giocatori{f' e {og} autogol' if og else ''} su {fatti}"
    return out


def storte(d, t):
    """Le partite della squadra t con un tabellino che non torna: [(partita, difetto)]."""
    out = []
    for e in giocate(d):
        s = "home" if str(e["home"]["id"]) == t else "away" if str(e["away"]["id"]) == t else None
        if s and difetti(e).get(s):
            out.append((e, difetti(e)[s]))
    return out


async def ripara_tabellini(d, t):
    prima = storte(d, t)
    if not prima:
        return False, "i tabellini di ogni partita, presi uno a uno, tornano: la differenza è nel totale"
    # sei per volta, partendo da quelle rilette meno di recente: se le prime restano storte tocca comunque anche alle altre
    for e, _ in sorted(prima, key=lambda x: (MATCHES.get(str(x[0]["id"])) or {}).get("espnAt") or 0)[:6]:
        await rileggi(e)
    ancora = storte(d, t)
    if len(ancora) < len(prima):
        return True, "tabellini riletti da ESPN: " + ", ".join(nome_partita(e) for e, _ in prima if e not in [x for x, _ in ancora])
    return True, "ESPN dà ancora " + "; ".join(f"{q} in {nome_partita(e)}" for e, q in ancora[:3])


async def ripara_lettura(d, mid):
    e = next((e for e in giocate(d) if str(e["id"]) == mid), None)
    if not e:
        return False, "la partita non è più tra quelle giocate"
    await rileggi(e)
    evs = ((MATCHES.get(mid) or {}).get("ev") or {}).get("ev") or []
    return True, f"cronaca riletta da ESPN: {sum(1 for g in evs if g.get('k') in ('goal', 'og'))} gol su {e['hs'] + e['as']}"


async def ripara_classifica(d, fatte):
    """Classifica e calendario riletti da ESPN (una volta per giro, anche con più squadre in anomalia)."""
    if "classifica" not in fatte:
        lt = time.localtime()
        k = lt.tm_year * 12 + lt.tm_mon - 1
        await server.espn_schedule(d, [f"{m // 12}{m % 12 + 1:02d}" for m in (k - 1, k)])
        await server.espn_standings(d)
        fatte.add("classifica")   # solo adesso: se ESPN non risponde, anche le altre squadre restano da rileggere
    return True, "classifica e calendario riletti da ESPN"


def togli_doppie(d):
    """La stessa partita in più elenchi: resta dov'è più avanti (giocata, poi in corso, poi in programma)."""
    viste, n = set(), 0
    for lst in ("played", "live", "next"):
        tieni = []
        for e in d.get(lst) or []:
            if str(e["id"]) in viste:
                n += 1
                continue
            viste.add(str(e["id"]))
            tieni.append(e)
        d[lst] = tieni
    return n


def rinumera(d):
    """Giornate con una squadra due volte (Liga del Mac, 19/12/2026: Real Sociedad-Sevilla ed Espanyol-Getafe della 17ª
    erano rimaste nella 16ª): la partita fuori posto va nella giornata delle partite di quei giorni, se lì le sue due
    squadre non ci sono ancora. Se una giornata così non c'è resta dov'è, e l'anomalia resta aperta.
    -> [(partita, da, a)]"""
    per = max(1, len(d.get("teams") or {}) // 2)
    evs = [e for lst in ("played", "live", "next") for e in d.get(lst) or [] if not e.get("stage") or e["stage"] == "league-phase"]
    squadre, spostate = collections.defaultdict(collections.Counter), []
    for e in evs:
        if e.get("round"):
            squadre[e["round"]].update((str(e["home"]["id"]), str(e["away"]["id"])))
    for e in sorted((e for e in evs if e.get("round")), key=lambda e: -e["start"]):
        r, ha = e["round"], (str(e["home"]["id"]), str(e["away"]["id"]))
        if max(squadre[r][t] for t in ha) < 2:
            continue
        vicine = collections.Counter(x["round"] for x in evs if x is not e and x.get("round") and abs(x["start"] - e["start"]) <= 3 * 86400)
        for q, n in vicine.most_common():
            if q != r and n >= 2 and not any(squadre[q][t] for t in ha) and sum(squadre[q].values()) // 2 < per:
                squadre[r].subtract(ha)
                squadre[q].update(ha)
                e["round"] = q
                spostate.append((e, r, q))
                break
    for e, _, q in spostate:   # nello storico cambia solo il numero della giornata, il pronostico resta quello
        it = (HISTORY.get("matches") or {}).get(str(e["id"]))
        if it:
            it["round"] = q
    return spostate


async def ripara_una(d, v, fatte):
    """-> (dati cambiati, che cosa si è fatto o che cosa dice la fonte)."""
    c, x = v.c, v.x
    if c in ("classifica", "punti"):
        return await ripara_classifica(d, fatte)
    if c in ("minuti", "gol"):
        return await ripara_tabellini(d, x["id"])
    if c == "impossibili":
        return await ripara_tabellini(d, x["team"])
    if c in ("lettura", "xg"):
        return await ripara_lettura(d, x["id"])
    if c == "ripetuta":
        n = togli_doppie(d)
        return n > 0, f"tolte {n} copie della stessa partita" if n else "nessuna copia da togliere"
    if c == "giornata":
        sp = rinumera(d)
        return bool(sp), "; ".join(f"{nome_partita(e)} spostata dalla {a}ª alla {b}ª giornata" for e, a, b in sp) \
            or "nessuna giornata vicina dove spostare la partita"
    if c == "storico":
        it = (HISTORY.get("matches") or {}).get(x["id"]) or {}
        if it.get("final") and it.get("result"):   # solo la valutazione, rifatta dal risultato: il pronostico non si tocca
            it["eval"] = model.evaluate(it["final"], it["result"]["hs"], it["result"]["as"])
            return True, "valutazione rifatta dal risultato"
        return False, "manca il pronostico al calcio d'inizio"
    if c == "allenatori":
        k = "coachAt" if CUP else "wikiAt"
        EXTRA[k] = 0
        await (server.cup_coaches if CUP else server.wiki_coaches)(d, time.time())
        return (True, "allenatori riletti da Wikipedia") if EXTRA[k] else (False, "nessuna fonte ha dato l'allenatore")
    if c == "collegamento" and x.get("src") == "Understat":
        r = minuti_in_comune(d, x["id"])
        if r["senza"] and combacia(r):
            return False, (f"giocatore giusto (minuti uguali nelle {r['n']} partite in comune), ma nei suoi totali mancano partite "
                           "completate con ESPN: errore dell'app da correggere")
        return False, (f"nelle {r['n']} partite in comune i minuti non coincidono ({round(r['espn'])} per ESPN, {round(r['us'])} per Understat)"
                       if r["n"] else "nessuna partita in comune tra ESPN e Understat per controllare")
    if c == "fuori scala":
        q = ritmo(x["pid"])
        return False, "il suo ritmo vero è più basso: il numero va preso con cautela" if q else "ha giocato troppo poco (meno di 450 minuti) per dire se è il suo ritmo"
    return False, "nessuna seconda fonte con cui controllarlo"


def e_ora(m, now):
    return (m.get("n") or 0) < VOLTE or now - (m.get("ultima") or 0) >= RIPROVA


async def ripara(d, now, voci):
    """Torna alla fonte per ogni anomalia aperta. -> True se i dati sono cambiati (il giro rifà conti e fotografia)."""
    mem, cambiato, fatte = EXTRA.setdefault("verifiche", {}), False, set()
    for v in voci:
        m = mem.setdefault(v.chiave, {"t": str(v), "dal": now, "n": 0})
        m["t"] = str(v)
        if not e_ora(m, now):
            continue
        m["n"] = (m.get("n") or 0) + 1
        m["ultima"] = now
        try:
            fatto, nota = await ripara_una(d, v, fatte)
            m["nota"], m["esito"], m["fatto"] = nota, "confermata", now if fatto else 0
            cambiato = cambiato or fatto
        except Exception as ex:
            m["fatto"] = 0
            m["nota"], m["esito"] = f"la fonte non ha risposto ({errtxt(ex)[:80]}): si riprova", "da verificare"
    return cambiato


async def cronache(d, now, quante=CRONACHE_PER_GIRO):
    """Rilegge le cronache ridotte finché ESPN non dà quella completa: subito, poi ogni ora, poi due volte al giorno, poi
    ogni tre giorni, per quattro mesi. Nelle leghe dove ESPN non ha mai la cronaca (Turchia, Serie B, Liga 2) niente.
    -> le partite recuperate."""
    tutte = giocate(d)
    ridotta = lambda e: bool(((MATCHES.get(str(e["id"])) or {}).get("ev") or {}).get("kr"))
    rid = [e for e in tutte if e.get("espn") and ridotta(e)]
    if not rid or len(rid) > .5 * len(tutte):
        return []
    prese = []
    for e in sorted(rid, key=lambda e: -e["start"]):
        x = MATCHES[str(e["id"])]
        n = x.get("cronN") or 0
        attesa = 0 if n == 0 else 3600 if n <= 3 else 12 * 3600 if n <= 10 else 3 * 86400
        if now - e["start"] > 120 * 86400 or now - (x.get("cronAt") or 0) < attesa:
            continue
        if quante <= 0:
            break
        quante -= 1
        x["cronN"], x["cronAt"] = n + 1, now
        try:
            await rileggi(e)
        except Exception as ex:
            x["cronN"], x["cronAt"] = n, 0   # ESPN non ha risposto: si riprova al prossimo aggiornamento
            log(f"Cronaca di {nome_partita(e)} non riletta: {errtxt(ex)}")
            break   # le altre avrebbero la stessa risposta: con ESPN appesa sarebbero 12 attese da 25 secondi
        if not ridotta(e):
            prese.append(e)
    return prese


async def cronache_scorsa(d, quante=40):
    """Campionati con gli xG dalla cronaca: i 0-0 della stagione scorsa rimasti senza tiri (Championship 2025/26: 36), una
    volta sola, poi la base della stagione scorsa si rifà. -> partite recuperate."""
    if not server.ESPN_XG or PRIOR.get("cronV") == 1:
        return 0
    rc = PRIOR.get("refCards") or {}
    con = [x for x in PRIOR.get("results") or [] if x.get("hs") is not None and "shots" in rc.get(str(x.get("espn")), {})]
    vuota = lambda x: not any((rc[str(x["espn"])].get("shots") or {}).get(s) for s in ("home", "away"))
    vuote = [x for x in con if vuota(x)]
    if not con or len(vuote) > .5 * len(con):   # la lega non ha la cronaca (o la stagione scorsa non è ancora scaricata)
        return 0
    n = 0
    for x in vuote[:quante]:
        j = await server.espn_get(server.ESPN_SITE + "/summary", event=x["espn"])
        sh = {s: [y[:8] for y in v] for s, v in server.letture.us_like(server.letture.parse_espn(j)["ev"]).items()}
        if sh["home"] or sh["away"]:
            rc[str(x["espn"])]["shots"] = sh
            n += 1
    if len(vuote) <= quante:
        PRIOR["cronV"] = 1
    if n:   # la base si rifà con rebuild_stats
        server.us_file(server.season_year(d) - 1).unlink(missing_ok=True)
        PRIOR["statsV"] = 1
    server.save_json(server.PRIOR_FILE, PRIOR)
    return n


PASSAGGI_MAX = 900   # concessi dalle due squadre (ppda): tra 2024 e 2026 il massimo vero è 891, le partite doppie 994 e 1218


async def doppie_scorsa(d):
    """Partite che Understat conta due volte nella stagione scorsa, la base della forza (Oviedo-Villarreal del 23/04/2026):
    si riconoscono dai passaggi, si rilegge la partita e si correggono i totali del file. Una volta sola. -> partite."""
    f = server.us_file(server.season_year(d) - 1)
    if CUP or server.ESPN_XG or not LEGA["understat"] or PRIOR.get("doppiV") == 1 or not f.exists() \
            or time.time() - EXTRA.get("doppiAt", 0) < 6 * 3600:
        return []
    EXTRA["doppiAt"] = round(time.time())   # se Understat è fermo si riprova tra 6 ore
    u, fatte = server.load_json(f, {}) or {}, []
    storia = {t.get("title"): t.get("history") or [] for t in (u.get("teams") or {}).values()}
    for x in u.get("dates") or []:
        nomi = {"home": (x.get("h") or {}).get("title"), "away": (x.get("a") or {}).get("title")}
        righe = {s: next((h for h in storia.get(t) or [] if h.get("date") == x.get("datetime")), None) for s, t in nomi.items()}
        if not all(righe.values()) or sum(((righe["home"].get(k) or {}).get("att") or 0) for k in ("ppda", "ppda_allowed")) <= PASSAGGI_MAX:
            continue
        headers = {"X-Requested-With": "XMLHttpRequest", "Referer": f"https://understat.com/match/{x['id']}"}
        async with server.HTTP["web"].get(server.US_MATCH.format(id=x["id"]), headers=headers,
                                            timeout=server.aiohttp.ClientTimeout(total=30)) as r:
            if r.status != 200:
                raise RuntimeError(f"Understat (partita della stagione scorsa) HTTP {r.status}")
            j = server.us_json(await r.text())
        tiri, _, ecc = server.statistiche.us_doppioni(server.letture.parse_understat(j), server.us_rosters(j))
        if ecc and server.statistiche.us_togli_doppioni(u, righe, ecc, tiri):
            fatte.append(f"{nomi['home']}-{nomi['away']} del {data_breve(server.us_time(x['datetime']))}")
    PRIOR["doppiV"] = 1
    if fatte:   # la base si rifà con rebuild_stats
        server.save_json(f, u)
        PRIOR["statsV"] = 1
    server.save_json(server.PRIOR_FILE, PRIOR)
    return fatte


def registra(testo, nota, now):
    righe = [r for r in EXTRA.get("corrette") or [] if now - (r.get("at") or 0) < TIENI_CORRETTE]
    EXTRA["corrette"] = [{"t": testo, "nota": nota, "at": round(now)}] + righe[:39]
    log(f"Verifica: {testo} → {nota}")


def chiudi(now, voci, checks):
    """Dopo la fotografia: le anomalie sparite grazie a una riparazione di questo giro passano tra le corrette; quelle sparite
    per altri motivi (partita cominciata, dati arrivati da soli) si tolgono e basta. Le aperte prendono la nota."""
    mem = EXTRA.setdefault("verifiche", {})
    aperte, spiegate = {v.chiave for v in voci}, {x.get("k") for x in checks.get("verificate") or []}
    for k in [k for k in mem if k not in aperte]:
        m = mem.pop(k)
        if k not in spiegate and m.get("fatto") == now:
            registra(m.get("t"), m.get("nota"), now)
        elif k not in spiegate:
            log(f"Verifica: non c'è più «{m.get('t')}»")
    # voci scritte prima del 22/12/2026 per anomalie sparite da sole, che l'app non aveva corretto
    EXTRA["corrette"] = [x for x in EXTRA.get("corrette") or [] if not any(t in (x.get("nota") or "") for t in NON_CORRETTE)]
    for v, x in zip(voci, checks.get("aperte") or []):
        x.update({k: (mem.get(v.chiave) or {}).get(k) for k in ("dal", "ultima", "n", "nota", "esito")})
    checks["corrette"] = list(EXTRA.get("corrette") or [])[:12]


async def verifica_step(d, now, snap):
    """Il passo del giro, dopo la fotografia: ripara le anomalie aperte e rilegge le cronache ridotte; se qualcosa è
    cambiato rifà statistiche, pronostici e fotografia. -> la fotografia da salvare."""
    voci = server.STATE.setdefault("voci", [])
    cambiato = await ripara(d, now, list(voci))
    prese = await cronache(d, now)
    if prese:
        registra(f"{len(prese)} {'partita' if len(prese) == 1 else 'partite'} senza tiri né xG",
                 "cronaca completa arrivata da ESPN: " + ", ".join(nome_partita(e) for e in prese[:6]) + ("…" if len(prese) > 6 else ""), now)
    try:
        scorsa = await cronache_scorsa(d)
    except Exception as e:   # come sotto: un errore qui non deve fermare i conti sulle correzioni già fatte
        scorsa = 0
        log(f"Cronache della stagione scorsa non rilette: {errtxt(e)}")
    if scorsa:
        registra(f"{scorsa} partite della stagione scorsa senza tiri né xG", "cronaca completa riletta da ESPN: base rifatta", now)
    try:
        doppie = await doppie_scorsa(d)
    except Exception as e:   # Understat fermo: si riprova al prossimo aggiornamento
        doppie = []
        log(f"Stagione scorsa di Understat non ricontrollata: {errtxt(e)}")
    if doppie:
        registra(f"Stagione scorsa, contate due volte da Understat: {', '.join(doppie)}", "righe doppie tolte: base rifatta", now)
    if cambiato or prese or scorsa or doppie:
        server.save_json(server.MATCH_FILE, MATCHES)
        server.rebuild_stats(d)
        server.STATE["rifatti"] = True   # il ciclo non deve rifarli al giro dopo (server.refresher)
        server.apply_ref_stats(d)
        server.VERSION["matches"] += 1
        server.save_json(server.HISTORY_FILE, HISTORY)
        server.update_history()
        snap = server.snapshot()
    if snap.get("checks"):
        chiudi(now, server.STATE["voci"], snap["checks"])
        (server.STATE.get("checks") or {}).update({k: snap["checks"].get(k) for k in ("aperte", "corrette")})
    server.save_json(server.EXTRA_FILE, EXTRA)
    return snap
