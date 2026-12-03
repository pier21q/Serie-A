"""Dati di prova dei test (03/12/2026): un ritaglio dei dati veri della Premier League, perché i test della classe Dati
(tests/test_minimi.py) provino il modello anche su GitHub, dove la cartella dei dati è vuota (tests/ambiente.py).
Si tiene solo quello che serve ad analysis(), snapshot() e predict(), in JSON compatto (circa 1,7 MB):
- data.json intero; prior.json senza i cartellini per arbitro della stagione scorsa (refCards) e i dati vecchi;
- matches.json con quote, arbitro, cartellini e precedenti (senza cronache, tabellini e formazioni);
- Understat della stagione in corso e, della scorsa, solo le squadre; giocatori.json, coaches.json, espn.json,
  marcatori.json; le ultime 10 partite dello storico dei pronostici.
Niente fanta né dati del fantacalcio (la Premier non li ha), niente Opta, niente tiri di Bzzoiro (la licenza vieta di
ridistribuirli), niente fonti.json, chiavi o token: il repository è pubblico.
Per rifarli (solo lettura dei dati del Mac): $PY tests/dati_prova/ritaglia.py [cartella dei dati]"""
import json
import os
import sys
from pathlib import Path

SRC = Path(sys.argv[1] if len(sys.argv) > 1 else Path.home() / "Library" / "Application Support" / "Serie A Live") / "premier"
OUT = Path(__file__).resolve().parent / "premier"
MATCH_KEEP = ("odds", "referee", "cards", "start", "round", "homeId", "awayId", "final", "h2h", "espnAt")


def leggi(p):
    with open(SRC / p, encoding="utf-8") as f:
        return json.load(f)


def scrivi(p, o):
    (OUT / p).parent.mkdir(parents=True, exist_ok=True)
    with open(OUT / p, "w", encoding="utf-8") as f:
        json.dump(o, f, ensure_ascii=False, separators=(",", ":"))


def main():
    d = leggi("cache/data.json")
    scrivi("cache/data.json", d)
    pr = leggi("cache/prior.json")
    for k in ("refCards", "teamsSofascore", "playersSofascore"):
        pr.pop(k, None)
    scrivi("cache/prior.json", pr)
    M = leggi("cache/matches.json")
    scrivi("cache/matches.json", {k: {kk: v[kk] for kk in MATCH_KEEP if kk in v} for k, v in M.items()})
    y = 2000 + int(str((d.get("season") or {}).get("year") or "26/27")[:2])
    for yy, keys in ((y, ("teams", "players", "dates")), (y - 1, ("teams",))):
        u = leggi(f"cache/understat-{yy}.json")
        scrivi(f"cache/understat-{yy}.json", {k: u[k] for k in keys if k in u})
    for f in ("giocatori.json", "coaches.json", "espn.json", "marcatori.json"):
        if (SRC / "cache" / f).exists():
            scrivi("cache/" + f, leggi("cache/" + f))
    H = leggi("history.json")
    ks = sorted(H["matches"], key=lambda k: H["matches"][k].get("start") or 0)[-10:]
    scrivi("history.json", dict(H, matches={k: H["matches"][k] for k in ks}))
    tot = sum(p.stat().st_size for p in OUT.rglob("*") if p.is_file())
    print(f"Dati di prova in {OUT}: {tot / 1e6:.2f} MB")


if __name__ == "__main__":
    main()
