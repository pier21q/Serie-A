"""Auto-taratura: il modello si corregge da solo con i risultati veri (19/12/2026, richiesta dell'utente: «voglio che si
automigliori»). Prima le correzioni si provavano e si scrivevano a mano in model.py.

Legge i pronostici salvati al calcio d'inizio di tutte le leghe (history.json: fatti prima della partita, quindi senza
modo di barare), li confronta con com'è finita e prova quattro correzioni in uscita dal modello:
- gialli: logistica sulla probabilità di ammonizione di ogni giocatore (model.Y_CAL), tutte le leghe insieme;
- gol: la stessa cosa per «segna» (model.G_CAL);
- favorite: quanto sono nette le favorite (model.SPREAD), per gruppo di leghe;
- totale: quanti gol in tutto (model.TOT), per gruppo di leghe.

È la regola del progetto («il pronostico si cambia solo dopo una prova all'indietro») fatta dal programma:
1. le partite, in ordine di data, si dividono in BLOCCHI pezzi; la correzione si sceglie sui pezzi passati e si giudica
   sul pezzo dopo, mai visto, poi si va avanti di uno. Conta solo il guadagno sui pezzi mai visti;
2. si adotta se il guadagno supera SOGLIA errori standard (2,5: più dei 2 delle prove a mano, perché qui si riprova
   ogni settimana e prima o poi il caso dà ragione), se vale nel pezzo più recente e in almeno tre pezzi su quattro, e se
   non peggiora le altre misure (1X2, over 2,5, gol/gol) oltre l'errore;
3. a ogni cambio i valori si spostano al massimo di PASSO e restano dentro LIMITI;
4. ogni cambio resta sotto osservazione: se sulle partite giocate dopo il valore di prima va meglio di 2 errori
   standard, si torna indietro da soli.
Si riprova ogni OGNI partite nuove con il risultato. Le quote della partita da prevedere non entrano mai.

I pronostici salvati con una correzione già dentro si riportano al valore grezzo con quella usata allora («tar» in
ogni pronostico, storico.history_base; prima del 19/12/2026 si ricava dalla data, vedi tar_di).

Il conto lo fa GitHub, una volta per tutte le leghe (il processo della Serie A), e lo scrive in cache/taratura.json; il Mac
prende quel file, così sito e Mac usano gli stessi numeri. Per guardare la prova senza scrivere niente:

    ~/Library/Application\\ Support/Serie\\ A\\ Live/venv/bin/python autotaratura.py [cartella dei dati]"""
import json
import math
import sys
import time
from pathlib import Path

import model

LEGHE = {"serie-a": "", "premier": "premier", "liga": "liga", "bundesliga": "bundesliga", "ligue1": "ligue1",
         "eredivisie": "eredivisie", "portugal": "portugal", "superlig": "superlig", "champions": "champions",
         "serie-b": "serie-b", "liga2": "liga2", "championship": "championship", "europa": "europa",
         "conference": "conference"}
GRUPPI = {"maggiori": ("serie-a", "premier", "liga", "bundesliga", "ligue1"), "altri": ("eredivisie", "portugal", "superlig"),
          "seconde": ("serie-b", "liga2", "championship"), "coppe": ("champions", "europa", "conference")}
GRUPPO = {k: g for g, ks in GRUPPI.items() for k in ks}
# i valori di partenza, scelti con le prove a mano (commenti in model.py)
BASE = {"gialli": [-0.85, 0.50], "gol": [0.0, 1.0],
        "favorite": {"maggiori": 1.05, "altri": 1.0, "seconde": 1.0, "coppe": 1.0},
        "totale": {g: 1.0 for g in GRUPPI}}
LIMITI = {"gialli": ((-1.6, .5), (.3, 1.2)), "gol": ((-.6, .6), (.7, 1.3)), "favorite": (.9, 1.25), "totale": (.9, 1.1)}
PASSO = {"gialli": (.5, .2), "gol": (.3, .15), "favorite": .05, "totale": .04}
BLOCCHI, SOGLIA, MIN_PARTITE, OGNI = 5, 2.5, 250, 100
RITORNO_SE, RITORNO_PARTITE = 2.0, 100
# il modello di oggi: forza dalle quote passate dal 14/11/2026 (per favorite e totale valgono i pronostici da lì),
# correzione dei gialli e favorite 1,05 dal 03/12/2026 (da lì ogni pronostico salvato ha anche «v»)
DAL_MERCATO = 1794610800   # 14/11/2026 00:00, ora di Roma


def logit(p):
    return math.log(p / (1 - p))


def sigma(z):
    return 1 / (1 + math.exp(-max(-35.0, min(35.0, z))))


def ll(p, y):
    p = min(max(p, 1e-6), 1 - 1e-6)
    return -math.log(p if y else 1 - p)


def tar_di(f, lega):
    """Le correzioni già dentro un pronostico salvato."""
    t = f.get("tar")
    if t:
        return t
    if f.get("v"):   # dal 03/12/2026 al 19/12/2026
        return {"y": [-0.85, 0.50], "g": [0.0, 1.0], "s": 1.05 if GRUPPO.get(lega) == "maggiori" else 1.0, "t": 1.0}
    return {"y": [0.0, 1.0], "g": [0.0, 1.0], "s": 1.0, "t": 1.0}


def righe(storici):
    """Storici {lega: history} -> (partite, giocatori dei gialli, giocatori dei gol), in ordine di data, con i valori
    riportati a prima delle correzioni."""
    P, Y, G = [], [], []
    for lega, h in storici.items():
        for k, it in (h.get("matches") or {}).items():
            f, res = it.get("final") or {}, it.get("result") or {}
            if not f or res.get("hs") is None or not it.get("start"):
                continue
            t, mid, real = tar_di(f, lega), f"{lega}/{k}", (it.get("real") or {}).get("players") or {}
            if f.get("lh") and f.get("la") and it["start"] >= DAL_MERCATO:
                tot, q = (f["lh"] + f["la"]) / t["t"], (f["lh"] / f["la"]) ** (1 / t["s"])
                P.append({"t": it["start"], "id": mid, "g": GRUPPO.get(lega), "tot": tot, "q": q, "hs": res["hs"], "as": res["as"],
                          "rho": model.RHO_CUP if GRUPPO.get(lega) == "coppe" else model.RHO})
            for s in ("home", "away"):
                for x in (f.get("pl") or {}).get(s) or []:
                    r = real.get(str(x[0]))
                    if not r or not r[8] or not (x[3] or x[4] or (x[7] or 0) > 0):   # solo titolari, niente portieri
                        continue
                    for nome, i, vero, out in (("y", 6, r[5], Y), ("g", 7, r[6], G)):
                        if x[i] and .002 < x[i] < .995:
                            out.append({"t": it["start"], "id": mid, "z": (logit(x[i]) - t[nome][0]) / t[nome][1], "y": 1 if vero else 0})
    for R in (P, Y, G):
        R.sort(key=lambda r: (r["t"], r["id"]))
    return P, Y, G


# ---------- le due famiglie di correzioni: logistica e valore su una griglia ----------

def adatta_logistica(R, ora, nome):
    """(a, b) che spiegano meglio i risultati (Newton), entro limiti e passo rispetto al valore di ora."""
    a, b = ora
    for _ in range(40):
        g0 = g1 = 0.0
        h00 = h11 = 1e-9
        h01 = 0.0
        for r in R:
            p = sigma(a + b * r["z"])
            e, w = r["y"] - p, p * (1 - p)
            g0 += e
            g1 += e * r["z"]
            h00 += w
            h01 += w * r["z"]
            h11 += w * r["z"] ** 2
        d = h00 * h11 - h01 ** 2
        if d <= 1e-12:
            return list(ora)
        da, db = (h11 * g0 - h01 * g1) / d, (h00 * g1 - h01 * g0) / d
        a, b = a + max(-1, min(1, da)), b + max(-.5, min(.5, db))
        if abs(da) + abs(db) < 1e-7:
            break
    return [round(max(o - pa, min(o + pa, max(lo, min(hi, v)))), 3)
            for v, o, (lo, hi), pa in zip((a, b), ora, LIMITI[nome], PASSO[nome])]


def costo_logistica(r, v):
    return ll(sigma(v[0] + v[1] * r["z"]), r["y"])


def misure(r, s, t):
    """Log loss di una partita con favorite s e totale t: (1X2, over 2,5, gol/gol)."""
    k = (round(s, 4), round(t, 4))
    c = r.setdefault("_m", {})
    if k not in c:
        tot, q = r["tot"] * t, r["q"] ** s
        o = model.outcome_probs(model.score_matrix(tot * q / (1 + q), tot / (1 + q), r["rho"]))
        o = o[0] if isinstance(o, tuple) else o
        es = "p1" if r["hs"] > r["as"] else "px" if r["hs"] == r["as"] else "p2"
        c[k] = (-math.log(max(o[es], 1e-6)), ll(o["over25"], r["hs"] + r["as"] > 2), ll(o["btts"], r["hs"] > 0 and r["as"] > 0))
    return c[k]


def griglia(nome, ora):
    (lo, hi), pa, passo = LIMITI[nome], PASSO[nome], .01
    n = int(round(pa / passo))
    return [round(ora + i * passo, 3) for i in range(-n, n + 1) if lo - 1e-9 <= ora + i * passo <= hi + 1e-9]


# ---------- la prova ----------

def media_es(d):
    """Media ed errore standard di una lista di differenze per partita."""
    n = len(d)
    if n < 2:
        return 0.0, float("inf")
    mu = sum(d) / n
    return mu, math.sqrt(sum((x - mu) ** 2 for x in d) / (n - 1) / n)


def pezzi(R):
    """Le partite (gruppi di righe con lo stesso id) in BLOCCHI pezzi di pari numero, in ordine di data."""
    per = {}
    for r in R:
        per.setdefault(r["id"], []).append(r)
    ps = list(per.values())
    n = len(ps)
    return [ps[n * i // BLOCCHI:n * (i + 1) // BLOCCHI] for i in range(BLOCCHI)], n


def prova(R, adatta, costo, ora, guardie=()):
    """Prova in avanti: si sceglie sui pezzi passati, si giudica su quello dopo. costo(riga, valore) -> log loss;
    guardie: altri costi che non devono peggiorare. -> esito della prova, con il valore proposto su tutte le partite."""
    B, n = pezzi(R)
    out = {"n": n, "ora": ora, "nuovo": ora, "adotta": False}
    if n < MIN_PARTITE:
        return dict(out, perche=f"servono almeno {MIN_PARTITE} partite, ce ne sono {n}")
    tutti, per_pezzo, gu = [], [], [[] for _ in guardie]
    for i in range(1, BLOCCHI):
        v = adatta([r for b in B[:i] for p in b for r in p], ora)
        d = [sum(costo(r, v) - costo(r, ora) for r in p) for p in B[i]]
        per_pezzo.append(sum(d))
        tutti += d
        for g, f in zip(gu, guardie):
            g += [sum(f(r, v) - f(r, ora) for r in p) for p in B[i]]
    mu, es = media_es(tutti)
    z = mu / es if es and math.isfinite(es) else 0.0
    out.update(nuovo=adatta([r for b in B for p in b for r in p], ora), guadagno=round(-mu, 5), es=round(es, 5), z=round(-z, 2),
               pezzi=sum(1 for x in per_pezzo if x < 0))
    peggio = [k for k, g in enumerate(gu) if (lambda m, e: e and m > e)(*media_es(g))]
    if out["nuovo"] == ora or mu >= 0:
        out["perche"] = "il valore di oggi resta il migliore"
    elif -z < SOGLIA:
        out["perche"] = f"migliora, ma potrebbe ancora essere un caso (segnale {-z:.1f}, ne serve {SOGLIA})".replace(".", ",")
    elif per_pezzo[-1] >= 0 or out["pezzi"] < BLOCCHI - 2:
        out["perche"] = "il miglioramento non vale in tutti i periodi"
    elif peggio:
        out["perche"] = "migliora questa misura ma ne peggiora un'altra"
    else:
        out.update(adotta=True, perche="migliora anche sulle partite mai viste")
    return out


def torna(R, costo, voce):
    """Dopo un cambio: sulle partite giocate da allora il valore di prima va meglio? -> (n partite, sì/no)."""
    per = {}
    for r in R:
        if r["t"] > voce["at"]:
            per[r["id"]] = per.get(r["id"], 0.0) + costo(r, voce["da"]) - costo(r, voce["a"])
    mu, es = media_es(list(per.values()))
    return len(per), len(per) >= RITORNO_PARTITE and mu < 0 and es > 0 and -mu / es >= RITORNO_SE


def voci(storici):
    """Le correzioni da provare: (nome, gruppo, righe, adatta, costo, guardie)."""
    P, Y, G = righe(storici)
    out = [(nome, None, R, (lambda S, ora, nome=nome: adatta_logistica(S, ora, nome)), costo_logistica, ())
           for nome, R in (("gialli", Y), ("gol", G))]
    return out, P


def leggi(par, nome, gruppo):
    v = par[nome]
    return v[gruppo] if gruppo else v


def giro(stato, storici, now=None, forza=False):
    """Un giro di prove. stato: il contenuto di taratura.json (o None). -> (stato nuovo, cambiato sì/no). Se non ci sono
    ancora OGNI partite nuove non fa niente."""
    now = now or time.time()
    stato = json.loads(json.dumps(stato)) if stato and isinstance(stato.get("par"), dict) else {"v": 1, "par": json.loads(json.dumps(BASE)), "registro": []}
    par = stato["par"]
    for k, v in BASE.items():
        par.setdefault(k, json.loads(json.dumps(v)))
    n = sum(1 for h in storici.values() for it in (h.get("matches") or {}).values() if it.get("final") and it.get("result"))
    if not forza and n - (stato.get("partite") or 0) < OGNI:
        return stato, False
    logistiche, P = voci(storici)
    lavori = logistiche
    for g in GRUPPI:
        Pg = [r for r in P if r["g"] == g]
        s0, t0 = par["favorite"][g], par["totale"][g]
        meglio = lambda S, ora, nome, f: min(griglia(nome, ora), key=lambda v: (sum(f(r, v) for r in S), abs(v - ora)))
        fs = lambda r, v, t0=t0: misure(r, v, t0)[0]
        ft = lambda r, v, s0=s0: misure(r, s0, v)[1] + misure(r, s0, v)[2]
        lavori.append(("favorite", g, Pg, (lambda S, ora, f=fs: meglio(S, ora, "favorite", f)), fs,
                       (lambda r, v, t0=t0: misure(r, v, t0)[1] + misure(r, v, t0)[2],)))
        lavori.append(("totale", g, Pg, (lambda S, ora, f=ft: meglio(S, ora, "totale", f)), ft,
                       (lambda r, v, s0=s0: misure(r, s0, v)[0],)))
    prove = []
    for nome, g, R, adatta, costo, guardie in lavori:
        ora = leggi(par, nome, g)
        ultima = next((x for x in stato["registro"] if x["par"] == nome and x.get("gruppo") == g), None)
        if ultima and not ultima.get("ritorno"):
            k, indietro = torna(R, costo, ultima)
            ultima["dopo"] = k
            if indietro:
                cambia(par, nome, g, ultima["da"])
                stato["registro"].insert(0, {"at": round(now), "par": nome, "gruppo": g, "da": ora, "a": ultima["da"], "n": k, "ritorno": True,
                                             "perche": f"sulle {k} partite dopo il cambio il valore di prima andava meglio"})
                prove.append({"par": nome, "gruppo": g, "n": k, "ora": ora, "nuovo": ultima["da"], "adotta": True, "perche": "tornato al valore di prima"})
                continue
        r = prova(R, adatta, costo, ora, guardie)
        prove.append(dict({"par": nome, "gruppo": g}, **r))
        if r["adotta"]:
            cambia(par, nome, g, r["nuovo"])
            stato["registro"].insert(0, {"at": round(now), "par": nome, "gruppo": g, "da": ora, "a": r["nuovo"], "n": r["n"],
                                         "guadagno": r["guadagno"], "es": r["es"], "perche": r["perche"]})
    stato.update(at=round(now), partite=n, prove=prove, registro=stato["registro"][:60])
    return stato, True


def cambia(par, nome, gruppo, v):
    if gruppo:
        par[nome][gruppo] = v
    else:
        par[nome] = v


def valido(stato):
    """I numeri di taratura.json sono usabili? (file rovinato o fuori dai limiti: restano i valori di model.py)"""
    try:
        par = stato["par"]
        dentro = lambda v, lim: isinstance(v, (int, float)) and math.isfinite(v) and lim[0] - 1e-6 <= v <= lim[1] + 1e-6
        return all(len(par[k]) == 2 and all(dentro(v, lim) for v, lim in zip(par[k], LIMITI[k])) for k in ("gialli", "gol")) \
            and all(dentro(par[k][g], LIMITI[k]) for k in ("favorite", "totale") for g in GRUPPI)
    except (KeyError, TypeError):
        return False


def applica(stato, lega):
    """Mette nel modello i valori tarati per la lega. -> quelli usati (salvati con ogni pronostico, «tar»)."""
    par = stato["par"] if stato and valido(stato) else BASE
    g = GRUPPO[lega]
    model.Y_CAL, model.G_CAL = tuple(par["gialli"]), tuple(par["gol"])
    model.SPREAD, model.TOT = par["favorite"][g], par["totale"][g]
    model.TARATURA = {"y": list(model.Y_CAL), "g": list(model.G_CAL), "s": model.SPREAD, "t": model.TOT}
    return model.TARATURA


def storici_di(base):
    out = {}
    for k, d in LEGHE.items():
        try:
            out[k] = json.loads((Path(base) / d / "history.json").read_text(encoding="utf-8"))
        except (OSError, ValueError):
            pass
    return out


if __name__ == "__main__":
    base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path.home() / "Library" / "Application Support" / "Serie A Live"
    try:
        prima = json.loads((base / "cache" / "taratura.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        prima = None
    dopo, _ = giro(prima, storici_di(base), forza=True)
    print(f"{dopo['partite']} partite con il risultato")
    for p in dopo["prove"]:
        print(f"{p['par']:9}{p.get('gruppo') or 'tutte':9} n {p['n']:4}  ora {p['ora']}  proposto {p['nuovo']}  guadagno {p.get('guadagno')} ± {p.get('es')} "
              f"({p.get('z')} ES, {p.get('pezzi')}/{BLOCCHI - 1} pezzi)  {'ADOTTA' if p['adotta'] else 'resta'}: {p['perche']}")
