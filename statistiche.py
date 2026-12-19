"""Statistiche di squadre e giocatori da fonti che rispondono senza blocchi.

- ESPN, cioè i dati ufficiali delle partite: per squadra tiri, possesso, passaggi, cross, lanci, contrasti,
  intercetti, respinte, falli, cartellini, angoli, parate; per giocatore gol, assist, tiri, tiri in porta,
  falli fatti e subiti, cartellini, parate.
- Understat: xG, xA, xG concessi, pressing (PPDA), palloni giocati vicino all'area (deep), passaggi chiave, minuti.
- Fantacalcio.it: media voto e fantamedia.

Qui ci sono solo le funzioni che leggono i dati e li sommano: le richieste le fa server.py.
"""
import html
import json
import math
import re
from datetime import datetime, timezone

import letture

UNDERSTAT = "https://understat.com/getLeagueData/Serie_A/{year}"
UNDERSTAT_REF = "https://understat.com/league/Serie_A/{year}"
FC_STATS = "https://www.fantacalcio.it/statistiche-serie-a"

BOX_TEAM = {"foulsCommitted": "fouls", "yellowCards": "yellowCards", "redCards": "redCards", "offsides": "offsides",
            "wonCorners": "corners", "saves": "saves", "possessionPct": "possession", "totalShots": "shots",
            "shotsOnTarget": "shotsOnTarget", "penaltyKickGoals": "penaltyGoals", "penaltyKickShots": "penalties",
            "accuratePasses": "accuratePasses", "totalPasses": "totalPasses", "accurateCrosses": "accurateCrosses",
            "totalCrosses": "totalCrosses", "totalLongBalls": "totalLongBalls", "accurateLongBalls": "accurateLongBalls",
            "blockedShots": "blockedShots", "effectiveTackles": "tacklesWon", "totalTackles": "tackles",
            "interceptions": "interceptions", "effectiveClearance": "clearances"}
BOX_PLAYER = {"totalGoals": "goals", "goalAssists": "assists", "totalShots": "shots", "shotsOnTarget": "sot",
              "foulsCommitted": "fouls", "foulsSuffered": "fouled", "yellowCards": "yc", "redCards": "rc",
              "offsides": "off", "saves": "saves", "goalsConceded": "gc", "ownGoals": "og", "appearances": "app",
              "subIns": "sub"}


def num(v):
    try:
        return float(str(v).replace(",", "."))
    except (TypeError, ValueError):
        return None


def _minute(k, full=90.0):
    v = (k.get("clock") or {}).get("value")
    return min(full, float(v) / 60) if v is not None else None


def _full_time(j):
    """Durata della partita: 120 minuti se ci sono stati i supplementari (eventi del 3° o 4° tempo, o finale «AET» o ai
    rigori), se no 90. Prima era sempre 90: nei supplementari di Champions i titolari risultavano con 90 minuti e chi
    entrava nei supplementari con 1 (revisione dell'08/11/2026)."""
    st = ((((j.get("header") or {}).get("competitions") or [{}])[0].get("status") or {}).get("type") or {}).get("name") or ""
    et = any(((k.get("period") or {}).get("number") or 0) >= 3 for k in j.get("keyEvents") or [])
    return 120.0 if et or "AET" in st or "PEN" in st else 90.0


# ---------- ESPN: una partita ----------

def box_from_summary(j):
    """Riepilogo ESPN di una partita finita -> statistiche compatte delle due squadre e dei giocatori."""
    ros = {r.get("homeAway"): r for r in j.get("rosters") or []}
    side_of = {str((r.get("team") or {}).get("id")): s for s, r in ros.items()}
    out = {"home": {}, "away": {}, "players": {}}
    for t in (j.get("boxscore") or {}).get("teams") or []:
        s = side_of.get(str((t.get("team") or {}).get("id"))) or t.get("homeAway")
        if s not in ("home", "away"):
            continue
        out[s] = {BOX_TEAM[x["name"]]: num(x.get("displayValue")) for x in t.get("statistics") or [] if x.get("name") in BOX_TEAM}
    if not out["home"] or not out["away"]:
        return None
    for s in ("home", "away"):
        out[s]["headedGoals"] = 0
    # minuti giocati: dall'ingresso all'uscita (sostituzione o espulsione)
    enter, leave = {}, {}
    full = _full_time(j)
    for k in j.get("keyEvents") or []:
        typ = ((k.get("type") or {}).get("text") or "").lower()
        ps = [str((p.get("athlete") or {}).get("id")) for p in k.get("participants") or []]
        s = side_of.get(str((k.get("team") or {}).get("id")))
        if k.get("scoringPlay") and s and "header" in typ and "own" not in typ:
            out[s]["headedGoals"] += 1
        if typ == "substitution" and len(ps) >= 2:
            enter[ps[0]], leave[ps[1]] = _minute(k, full), _minute(k, full)
        elif "red card" in typ and ps:
            leave[ps[0]] = _minute(k, full)
    for s, r in ros.items():
        for a in r.get("roster") or []:
            pid = str((a.get("athlete") or {}).get("id"))
            st = {BOX_PLAYER[x["name"]]: x.get("value") for x in a.get("stats") or [] if x.get("name") in BOX_PLAYER}
            if not st.get("app"):
                continue
            start = 0.0 if a.get("starter") else enter.get(pid)
            end = leave.get(pid, full)
            st.update(side=s, start=bool(a.get("starter")), num=a.get("jersey"),
                      pos=((a.get("position") or {}).get("abbreviation") or "").upper(),
                      min=max(1.0, round((end if end is not None else full) - (start if start is not None else 75.0))),
                      name=(a.get("athlete") or {}).get("displayName"))
            out["players"][pid] = {k: v for k, v in st.items() if v not in (None, 0, 0.0) or k in ("side", "start", "min")}
    return out


# ---------- Understat ----------

def understat_parse(j):
    """Dati della stagione di Understat -> squadre (partita per partita) e giocatori (totali della stagione)."""
    teams = {}
    for t in (j.get("teams") or {}).values():
        teams[t["title"]] = t.get("history") or []
    players = []
    for p in j.get("players") or []:
        q = {"usId": str(p["id"]), "name": html.unescape(p.get("player_name") or ""), "team": html.unescape(p.get("team_title") or ""),
             "usPos": p.get("position")}
        for src, dst in (("games", "appearances"), ("time", "minutesPlayed"), ("goals", "goals"), ("assists", "assists"),
                         ("xG", "expectedGoals"), ("xA", "expectedAssists"), ("shots", "totalShots"), ("key_passes", "keyPasses"),
                         ("yellow_cards", "yellowCards"), ("red_cards", "redCards"), ("npg", "npg"), ("npxG", "npxG"),
                         ("xGChain", "xGChain"), ("xGBuildup", "xGBuildup")):
            q[dst] = num(p.get(src))
        players.append(q)
    return {"teams": teams, "players": players}


# ---------- partite che Understat conta due volte (19/12/2026) ----------
# Villarreal-Deportivo del 05/09/2026: quasi ogni giocatore e ogni tiro due volte, anche nei totali della stagione (xG 3,64
# invece di 1,90; tolti i doppioni i tiri sono 17 e 8, come per ESPN). Nella stagione scorsa Oviedo-Villarreal del 23/04.

def us_doppioni(us, usr):
    """Toglie da una partita di Understat le righe doppie. Due tiri con minuto, giocatore, xG e coordinate uguali sono lo
    stesso tiro; un giocatore sta una volta sola in una formazione. -> (tiri, formazioni, eccesso), eccesso None se era a
    posto: {"xg": [doppio, vero] per lato, "npxg", "p": {id o nome: quanto togliere dai totali}}."""
    tiri, rose, ecc = {}, {}, {}
    piu = lambda k, **v: [ecc.setdefault(k, {}).__setitem__(a, ecc.get(k, {}).get(a, 0) + b) for a, b in v.items()]
    for s in ("home", "away"):
        visti, tiri[s], rose[s] = set(), [], []
        for x in (us or {}).get(s) or []:
            if tuple(x) not in visti:
                visti.add(tuple(x))
                tiri[s].append(x)
                continue
            xg, gol, pen = x[2] or 0, x[3] == "Goal", x[4] == "Penalty"
            if x[3] != "OwnGoal":
                piu("n:" + html.unescape(x[1] or ""), shots=1, xG=xg, **({} if pen else {"npxG": xg, "npg": int(gol)}))
            if x[7]:
                piu("n:" + html.unescape(x[7]), key_passes=1, xA=xg)
        ids = set()
        for r in (usr or {}).get(s) or []:
            if str(r[0]) not in ids:
                ids.add(str(r[0]))
                rose[s].append(r)
                continue
            piu("i:" + str(r[0]), games=1, time=r[1], goals=r[2], assists=r[3], yellow_cards=r[4], red_cards=r[5])
    if not ecc:
        return us, usr, None
    tot = lambda R, pen: {s: round(sum(x[2] or 0 for x in (R or {}).get(s) or [] if pen or x[4] != "Penalty"), 3) for s in ("home", "away")}
    return tiri, rose, {"xg": [tot(us, True), tot(tiri, True)], "npxg": [tot(us, False), tot(tiri, False)], "p": ecc}


def us_togli_doppioni(u, righe, ecc, tiri):
    """Toglie una partita contata due volte dai totali della stagione di Understat. righe: {lato: riga della squadra nella
    storia}. Solo se la riga ha ancora gli xG doppi: se Understat si corregge non si toglie più niente. Cambia `u` e le
    righe sul posto. -> corretta sì/no."""
    doppio, vero = ecc["xg"]
    if any(not righe.get(s) or abs((num(righe[s].get("xG")) or 0) - doppio[s]) > .05 for s in ("home", "away")):
        return False
    p1, px, p2 = letture.xg_outcome([x[2] for x in tiri["home"]], [x[2] for x in tiri["away"]])
    for s, o, xp in (("home", "away", 3 * p1 + px), ("away", "home", 3 * p2 + px)):
        r = righe[s]
        r.update(xG=vero[s], xGA=vero[o], npxG=ecc["npxg"][1][s], npxGA=ecc["npxg"][1][o], xpts=round(xp, 4), doppia=True)
        for k in ("deep", "deep_allowed"):   # passaggi vicino all'area e pressing: non si sa quali righe, si dimezzano
            if r.get(k):
                r[k] = round(r[k] / 2)
        for k in ("ppda", "ppda_allowed"):
            if r.get(k):
                r[k] = {a: round(b / 2) for a, b in r[k].items()}
    for p in u.get("players") or []:
        via = dict(ecc["p"].get("i:" + str(p.get("id"))) or {}, **(ecc["p"].get("n:" + html.unescape(p.get("player_name") or "")) or {}))
        if not via:
            continue
        t0 = num(p.get("time")) or 0
        for k, v in via.items():
            p[k] = max(0, round((num(p.get(k)) or 0) - v, 4))
        for k in ("xGChain", "xGBuildup") if t0 and via.get("time") else ():   # non si ricavano dai tiri: in proporzione ai minuti
            if num(p.get(k)) is not None:
                p[k] = num(p[k]) * p["time"] / t0
    return True


def understat_from_espn(results, shots, boxes, names):
    """Una stagione nel formato di Understat (getLeagueData: squadre partita per partita e totali dei giocatori), fatta
    con le partite ESPN, per i campionati che Understat non copre (Eredivisie, Portogallo, Turchia). Gli xG di ogni
    tiro vengono dalla sua posizione nella cronaca (letture.xg_shot, tarato sugli xG di Understat); gol, assist, tiri,
    minuti e cartellini dai tabellini ESPN; i punti attesi dagli xG dei tiri. ESPN non ha i passaggi vicino all'area
    («deep») né il pressing (PPDA): restano fuori.
    results: partite finite {id, start, home/away {id}, hs, as}; shots: {id partita: letture.us_like(...)};
    boxes: {id partita: box}; names: {id squadra: nome}."""
    teams, players, dates = {}, {}, []
    for e in sorted(results, key=lambda e: e["start"]):
        mid = str(e["id"])
        sh, b = shots.get(mid), boxes.get(mid)
        if e.get("hs") is None:
            continue
        # partita senza tiri nella cronaca: niente xG (né riga della squadra, né punti attesi), ma minuti, gol, assist,
        # tiri e cartellini dei giocatori dal tabellino sì (rimedio 10 del 03/12/2026: prima si saltava tutta, e chi ci
        # aveva giocato restava con minuti e cartellini in meno)
        if not sh or not (sh.get("home") or sh.get("away")):
            sh = None
        else:
            _team_rows(e, sh, names, teams, dates)
        # giocatori: dal tabellino (minuti, gol, assist, tiri, cartellini) e dai tiri della cronaca (xG, xA, passaggi chiave)
        roster = {s: {pid: st for pid, st in ((b or {}).get("players") or {}).items() if st.get("side") == s} for s in ("home", "away")}

        def who(name, s):
            r = roster[s]
            return next((pid for pid, st in r.items() if st.get("name") == name), None) or \
                next((pid for pid, st in r.items() if letture.same_name(st.get("name"), name)), None)
        for s in ("home", "away"):
            tid = str(e[s]["id"])
            for pid, st in roster[s].items():
                if not st.get("min"):
                    continue
                q = players.setdefault(pid, {"id": pid, "player_name": st.get("name"), "games": 0, "time": 0, "goals": 0, "assists": 0,
                                             "shots": 0, "key_passes": 0, "yellow_cards": 0, "red_cards": 0, "xG": 0.0, "xA": 0.0,
                                             "npg": 0, "npxG": 0.0, "position": "GK" if st.get("pos") == "G" else st.get("pos") or "",
                                             "team_title": ""})
                q["games"] += 1
                q["time"] += st.get("min") or 0
                q["goals"] += st.get("goals") or 0
                q["assists"] += st.get("assists") or 0
                q["shots"] += st.get("shots") or 0
                q["yellow_cards"] += st.get("yc") or 0
                q["red_cards"] += st.get("rc") or 0
                q["team_title"] = names.get(tid) or tid
                if st.get("pos") and st["pos"] != "SUB":
                    q["position"] = "GK" if st["pos"] == "G" else st["pos"]   # come Understat: i portieri sono «GK»
            for x in (sh or {}).get(s) or []:
                pid = who(x[1], s)
                if pid in players:
                    players[pid]["xG"] += x[2]
                    if x[4] != "Penalty":
                        players[pid]["npxG"] += x[2]
                        players[pid]["npg"] += x[3] == "Goal"
                aid = who(x[7], s) if x[7] else None
                if aid in players:
                    players[aid]["xA"] += x[2]
                    players[aid]["key_passes"] += 1
    for q in players.values():
        for k in ("xG", "xA", "npxG"):
            q[k] = round(q[k], 4)
    return {"teams": teams, "players": list(players.values()), "dates": dates, "source": "espn"}


def _team_rows(e, sh, names, teams, dates):
    """understat_from_espn: righe delle due squadre (xG, punti attesi) e della partita, dai tiri della cronaca."""
    mid = str(e["id"])
    day = datetime.fromtimestamp(e["start"], timezone.utc).strftime("%Y-%m-%d %H:%M:%S")
    xg = {s: sum(x[2] for x in sh.get(s) or []) for s in ("home", "away")}
    npx = {s: sum(x[2] for x in sh.get(s) or [] if x[4] != "Penalty") for s in ("home", "away")}
    p1, px, p2 = letture.xg_outcome([x[2] for x in sh.get("home") or []], [x[2] for x in sh.get("away") or []])
    gh, ga = e["hs"], e["as"]
    for s, o, gf, gc, xp in (("home", "away", gh, ga, 3 * p1 + px), ("away", "home", ga, gh, 3 * p2 + px)):
        tid = str(e[s]["id"])
        res = "w" if gf > gc else "d" if gf == gc else "l"
        t = teams.setdefault(tid, {"id": tid, "title": names.get(tid) or tid, "history": []})
        t["history"].append({"h_a": s[0], "xG": round(xg[s], 4), "xGA": round(xg[o], 4), "npxG": round(npx[s], 4),
                             "npxGA": round(npx[o], 4), "scored": gf, "missed": gc, "xpts": round(xp, 4), "result": res,
                             "date": day, "wins": int(res == "w"), "draws": int(res == "d"), "loses": int(res == "l"),
                             "pts": 3 if res == "w" else 1 if res == "d" else 0})
    dates.append({"id": mid, "isResult": True, "datetime": day, "h": {"id": str(e["home"]["id"]), "title": names.get(str(e["home"]["id"]))},
                  "a": {"id": str(e["away"]["id"]), "title": names.get(str(e["away"]["id"]))},
                  "goals": {"h": gh, "a": ga}, "xG": {"h": round(xg["home"], 4), "a": round(xg["away"], 4)}})


# ---------- Fantacalcio.it ----------

def parse_fc_stats(page):
    """Pagina delle statistiche di Fantacalcio.it -> media voto, fantamedia, partite a voto, ruolo per giocatore."""
    out = []
    for row in re.findall(r'<tr class="player-row"(.*?)</tr>', page, re.S):
        link = re.search(r'href="https://www\.fantacalcio\.it/serie-a/squadre/([^/]+)/[^/]+/(\d+)"', row)
        name = re.search(r'class="player-name player-link"[^>]*>\s*<span>(.*?)</span>', row, re.S)
        role = re.search(r'data-filter-role-classic="(\w)"', row)
        if not (link and name):
            continue
        cell = lambda key: (re.search(r'data-col-key="%s"[^>]*>(.*?)</td>' % key, row, re.S) or [None, None])[1]
        val = lambda key: num(re.sub(r"<[^>]+>|\s", "", cell(key) or "")) if cell(key) is not None else None
        out.append({"fcId": link.group(2), "teamSlug": link.group(1), "name": html.unescape(name.group(1).strip()),
                    "role": role.group(1) if role else None, "pv": val("pg"), "mv": val("mv"), "fm": val("mfv"),
                    "gol": val("gol"), "ass": val("ass"), "amm": val("amm"), "esp": val("esp")})
    return out


# ---------- stagione: somme per squadra e per giocatore ----------

SUM_KEYS = ["fouls", "yellowCards", "redCards", "offsides", "corners", "saves", "shots", "shotsOnTarget", "penaltyGoals",
            "penalties", "accuratePasses", "totalPasses", "accurateCrosses", "totalCrosses", "totalLongBalls",
            "accurateLongBalls", "blockedShots", "tacklesWon", "tackles", "interceptions", "clearances", "headedGoals"]
AGAINST = {"shots": "shotsAgainst", "shotsOnTarget": "shotsOnTargetAgainst", "corners": "cornersAgainst",
           "accurateCrosses": "crossesSuccessfulAgainst", "fouls": "freeKicks", "headedGoals": "headedGoalsAgainst",
           "accuratePasses": "accuratePassesAgainst"}


def team_season(results, boxes, us_teams, team_of_title, us_players=None):
    """Statistiche di ogni squadra: somme delle partite (ESPN) e dei dati Understat.
    results: partite finite con id, home/away (id squadra), hs, as. boxes: {id partita: box}.
    team_of_title: nome Understat -> id squadra."""
    T = {}

    def get(tid):
        return T.setdefault(tid, {"matches": 0, "goalsScored": 0, "goalsConceded": 0, "cleanSheets": 0, "_poss": 0.0})

    for e in results:
        b = boxes.get(str(e["id"]))
        if e.get("hs") is None or not b:
            continue
        for s, o, gf, ga in (("home", "away", e["hs"], e["as"]), ("away", "home", e["as"], e["hs"])):
            t = get(str(e[s]["id"]))
            t["matches"] += 1
            t["goalsScored"] += gf
            t["goalsConceded"] += ga
            t["cleanSheets"] += ga == 0
            t["_poss"] += b[s].get("possession") or 50
            for k in SUM_KEYS:
                t[k] = t.get(k, 0) + (b[s].get(k) or 0)
            for k, dst in AGAINST.items():
                t[dst] = t.get(dst, 0) + (b[o].get(k) or 0)
    for title, hist in (us_teams or {}).items():
        tid = team_of_title(title)
        if not tid or tid not in T:
            continue
        t = T[tid]
        for h in hist:
            for src, dst in (("xG", "expectedGoals"), ("xGA", "expectedGoalsAgainst"), ("npxG", "npxG"), ("npxGA", "npxGA"),
                             ("deep", "deep"), ("deep_allowed", "deepAllowed"), ("xpts", "xpts")):
                if h.get(src) is not None:   # «deep» e il PPDA mancano negli xG fatti dalla cronaca (understat_from_espn)
                    t[dst] = t.get(dst, 0) + (num(h.get(src)) or 0)
            if h.get("ppda"):
                t["_ppdaAtt"] = t.get("_ppdaAtt", 0) + (num(h["ppda"].get("att")) or 0)
                t["_ppdaDef"] = t.get("_ppdaDef", 0) + (num(h["ppda"].get("def")) or 0)
            t["usMatches"] = t.get("usMatches", 0) + 1
            t["_deepN"] = t.get("_deepN", 0) + (h.get("deep") is not None)
    # passaggi chiave: somma dei giocatori Understat (chi ha giocato in due squadre non si può dividere)
    for p in us_players or []:
        tid = team_of_title(p["team"]) if "," not in (p.get("team") or "") else None
        if tid in T and p.get("keyPasses") is not None:
            T[tid]["keyPasses"] = T[tid].get("keyPasses", 0) + p["keyPasses"]
    for t in T.values():
        n = t["matches"] or 1
        t["averageBallPossession"] = t.pop("_poss") / n
        t["accuratePassesPercentage"] = 100 * t["accuratePasses"] / t["totalPasses"] if t.get("totalPasses") else None
        if t.get("_ppdaDef"):
            t["ppda"] = t["_ppdaAtt"] / t["_ppdaDef"]
        t.pop("_ppdaAtt", None)
        t.pop("_ppdaDef", None)
        # partite completate con la cronaca ESPN (Understat fermo): «deep» c'è solo nelle altre, si riporta a tutte
        dn, um = t.pop("_deepN", 0), t.get("usMatches")
        if dn and um and dn != um:
            for k in ("deep", "deepAllowed"):
                if t.get(k) is not None:
                    t[k] = t[k] / dn * um
        # i dati Understat possono essere indietro di qualche partita: si riportano allo stesso numero di partite
        um = t.get("usMatches")
        if um and um != t["matches"]:
            for k in ("expectedGoals", "expectedGoalsAgainst", "npxG", "npxGA", "deep", "deepAllowed", "xpts"):
                if t.get(k) is not None:
                    t[k] = t[k] / um * t["matches"]
    return T


def player_season(results, boxes):
    """Totali di ogni giocatore dalle partite ESPN: {id ESPN: totali, con squadra e ruolo dell'ultima partita}."""
    P = {}
    for e in sorted(results, key=lambda e: e["start"]):
        b = boxes.get(str(e["id"]))
        if not b:
            continue
        for pid, st in (b.get("players") or {}).items():
            p = P.setdefault(pid, {"espnId": pid, "appearances": 0, "matchesStarted": 0, "minutesEspn": 0})
            p["appearances"] += 1
            p["matchesStarted"] += bool(st.get("start"))
            p["minutesEspn"] += st.get("min") or 0
            p["teamId"] = str(e[st["side"]]["id"])
            p["name"] = st.get("name") or p.get("name")
            if st.get("pos") and st["pos"] != "SUB":
                p["espnPos"] = st["pos"]
            if st.get("num"):
                p["num"] = st["num"]
            for src, dst in (("goals", "goalsEspn"), ("assists", "assistsEspn"), ("shots", "shotsEspn"), ("sot", "shotsOnTarget"),
                             ("fouls", "fouls"), ("fouled", "wasFouled"), ("yc", "yellowCardsEspn"), ("rc", "redCardsEspn"),
                             ("off", "offsides"), ("saves", "saves"), ("gc", "goalsConceded"), ("og", "ownGoals")):
                p[dst] = p.get(dst, 0) + (st.get(src) or 0)
            if st.get("start") and st.get("side"):
                gc = e["as"] if st["side"] == "home" else e["hs"]
                if (st.get("pos") == "G") and gc == 0 and (st.get("min") or 0) >= 60:
                    p["cleanSheet"] = p.get("cleanSheet", 0) + 1
    return P


# ---------- ultime 10 partite e serie dei giocatori (sezioni «Ultime 10 partite» e «Trend dei giocatori», 02/12/2026) ----------
# Sono conti di quello che è successo, dai tabellini di ESPN: non entrano nel pronostico.
U10_KEYS = ("shots", "shotsOnTarget", "blockedShots", "corners", "totalCrosses", "accurateCrosses", "totalPasses", "accuratePasses",
            "fouls", "yellowCards", "redCards", "tackles", "interceptions", "offsides", "saves")


def ball10(results, boxes, n=10):
    """Somme delle ultime n partite di ogni squadra: {id squadra: {"n": partite, "nb": partite con il tabellino, "gf",
    "ga", le voci di U10_KEYS (somma sulle partite con il tabellino; assente se nessun tabellino ha quella voce) e
    "poss" (possesso medio)}}."""
    by = {}
    for e in sorted((e for e in results if e.get("hs") is not None), key=lambda e: e["start"]):
        for side, other in (("home", "away"), ("away", "home")):
            by.setdefault(str(e[side]["id"]), []).append((e, side, other))
    out = {}
    for tid, rows in by.items():
        rows = rows[-n:]
        o = {"n": len(rows), "nb": 0, "gf": 0, "ga": 0}
        poss = []
        for e, side, other in rows:
            o["gf"] += e["hs"] if side == "home" else e["as"]
            o["ga"] += e["as"] if side == "home" else e["hs"]
            b = (boxes.get(str(e["id"])) or {}).get(side)
            if not b:
                continue
            o["nb"] += 1
            for k in U10_KEYS:
                if b.get(k) is not None:
                    o[k] = o.get(k, 0) + b[k]
            if b.get("possession") is not None:
                poss.append(b["possession"])
        if poss:
            o["poss"] = round(sum(poss) / len(poss), 1)
        out[tid] = {k: (int(v) if isinstance(v, float) and v == int(v) else v) for k, v in o.items()}
    return out


def player_apps(results, boxes, canon):
    """Presenze di ogni giocatore dai tabellini ESPN, in ordine di data: {id dell'anagrafica: [(inizio, id della
    squadra, statistiche)]}. canon: id ESPN del giocatore -> id dell'anagrafica."""
    out = {}
    for e in sorted((e for e in results if e.get("hs") is not None), key=lambda e: e["start"]):
        for eid, st in (((boxes.get(str(e["id"])) or {}).get("players")) or {}).items():
            cid = canon.get(str(eid))
            if cid and (st.get("min") or 0) > 0 and st.get("side") in ("home", "away"):
                out.setdefault(str(cid), []).append((e["start"], str(e[st["side"]]["id"]), st))
    return out


# statistica, campo del tabellino, soglie dalla più alta: per ogni giocatore vale la più alta centrata abbastanza spesso
TREND = (("tiri", "shots", (3, 2)), ("tiri in porta", "sot", (2, 1)), ("falli fatti", "fouls", (2, 1)),
         ("falli subiti", "fouled", (2, 1)), ("parate", "saves", (4, 3, 2)), ("gol o assist", "ga", (1,)), ("ammonito", "yc", (1,)))
TREND_N, TREND_MIN, TREND_OK = 10, 5, .7   # ultime presenze guardate, minimo per contare, quota di volte centrata


def _trend_label(f, k):
    if f == "ga":
        return "Gol o assist"
    if f == "yc":
        return "Ammonito"
    if f == "saves":
        return f"Almeno {k} parate"
    uno = k == 1
    return {"shots": f"Almeno {k} tir{'o' if uno else 'i'}", "sot": f"Almeno {k} tir{'o' if uno else 'i'} in porta",
            "fouls": f"Almeno {k} fall{'o' if uno else 'i'} fatt{'o' if uno else 'i'}",
            "fouled": f"Almeno {k} fall{'o' if uno else 'i'} subit{'o' if uno else 'i'}"}[f]


def _tail(l, k):
    """P(X >= k) con X di Poisson(l): l'ipotesi che il modello usa già per «almeno 1 tiro in porta»."""
    p, c = math.exp(-l), 0.0
    for i in range(k):
        c += p
        p *= l / (i + 1)
    return max(0.0, 1 - c)


def player_trends(q, apps, tid):
    """Serie di un giocatore previsto in campo (q: voce di model.predict()["players"]) nelle ultime TREND_N presenze
    con la sua squadra: per ogni statistica la soglia più alta centrata almeno TREND_OK delle volte. "pm" è la
    probabilità del modello per la stessa cosa in questa partita (None se il modello non la stima)."""
    rows = [st for _, t, st in apps.get(str(q.get("id")), ()) if t == str(tid)][-TREND_N:]
    n = len(rows)
    if n < TREND_MIN:
        return []
    out = []
    for key, f, lines in TREND:
        vals = [(st.get("goals") or 0) + (st.get("assists") or 0) if f == "ga" else (st.get(f) or 0) for st in rows]
        for k in lines:
            hit = sum(1 for v in vals if v >= k)
            if hit / n < TREND_OK:
                continue
            if f == "ga":
                pm = 1 - (1 - (q.get("pGoal") or 0)) * (1 - (q.get("pAssist") or 0))
            elif f == "yc":
                pm = q.get("pYellow")
            else:
                pm = _tail(q[f], k) if q.get(f) is not None else None
            out.append({"id": q.get("id"), "name": q.get("name"), "team": str(tid), "m": key, "t": _trend_label(f, k), "hit": hit,
                        "n": n, "pm": None if pm is None else round(pm, 3), "s": [int(v >= k) for v in vals]})
            break
    return out


def match_trends(P, apps, limit=8):
    """Le serie più solide di una partita (P: model.predict), dai titolari previsti delle due squadre: al massimo 2 per
    statistica e 1 per giocatore, dalla più frequente."""
    rows = []
    for side in ("home", "away"):
        for q in (P.get("players") or {}).get(side) or []:
            rows += player_trends(q, apps, P[side])
    rows.sort(key=lambda v: (-v["hit"] / v["n"], -v["n"], -(v["pm"] or 0)))
    out, per_m, seen = [], {}, set()
    for v in rows:
        if len(out) >= limit:
            break
        if per_m.get(v["m"], 0) >= 2 or v["id"] in seen:
            continue
        out.append(v)
        per_m[v["m"]] = per_m.get(v["m"], 0) + 1
        seen.add(v["id"])
    return out
