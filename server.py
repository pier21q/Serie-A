"""Serie A Live - server locale.

Serve la pagina web (index.html) su http://127.0.0.1:8765. Il calcolo statistico sta in model.py.

Fonti dei dati (tutte rispondono senza blocchi):
  - ESPN, cioè i dati ufficiali delle partite: risultati live, calendario, classifica, formazioni ufficiali
    con le posizioni in campo, arbitro, statistiche di ogni partita (squadre e giocatori), rose, precedenti,
    stagione scorsa.
      * live ogni minuto durante le partite, altrimenti ogni 30 minuti
      * classifica ogni 5 minuti durante le partite, altrimenti ogni 2 ore
      * formazioni ufficiali ogni 10 minuti nell'ultima ora e mezza prima del calcio d'inizio
      * statistiche di ogni partita appena finisce
  - Understat: xG, xA, xG concessi, pressing (PPDA), passaggi chiave, minuti (ogni 6 ore e dopo le partite).
  - Fantacalcio.it: media voto e fantamedia; probabili formazioni e indisponibili nella settimana prima.
  - Wikipedia: allenatori, con le giornate in panchina.
Sofascore non si usa più: bloccava la rete dopo poche richieste.

Avvio:  python server.py            (apre la pagina nel browser)
        python server.py --no-open  (non apre il browser)
        python server.py --offline  (usa solo i dati salvati, nessuna richiesta esterna)
        python server.py --cloud    (su GitHub Actions, ogni 15 minuti: nessuna pagina web; riscarica tutte le
                                     fonti, ripubblica il sito nel ramo "sito" anche senza novità e salva i
                                     dati nel ramo "dati", poi esce)
"""
import asyncio
import bisect
import collections
import difflib
import html
import json
import math
import os
import random
import re
import signal
import subprocess
import sys
import time
import unicodedata
import zlib
import webbrowser
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlencode, urlsplit

import aiohttp
from aiohttp import web

import autotaratura
import europa
import fonti
import controlli
import letture
import model
import sito
import statistiche

# server.py gira come programma (__main__) e come modulo (taratura.py, controlli, test): con questo nome espn.py e
# verifica.py, che fanno «import server», trovano sempre questo stesso modulo e non una seconda copia
sys.modules.setdefault("server", sys.modules[__name__])

ROOT = Path(__file__).resolve().parent
# leghe: una per processo, scelta con SERIEA_LEGA (di base la Serie A). Fuori dalla Serie A non c'è Fantacalcio.it:
# niente fanta, voti e designazioni anticipate; le probabili formazioni vengono da OneFootball. Ogni lega ha i suoi dati
# in una sottocartella e sul sito sta in una sottocartella (la Premier League in /premier/).
# Taratura (09/10/2026), con un controllo su 50 partite per lega che toglie ogni volta la partita dalle statistiche
# dei giocatori, confrontato con le quote reali dei ruoli su 430 partite (questa stagione e la scorsa). Si corregge
# solo dove le due misure vanno nella stessa direzione: gol dei difensori sovrastimati in entrambe le leghe, gialli
# degli attaccanti della Premier sottostimati. La vecchia correzione fissa degli attaccanti (model.F_CALIB) era nata
# da un controllo che includeva la partita stessa: tolta.
NO_F_CALIB = {"shots": 1.0, "sot": 1.0, "fouls": 1.0, "fouled": 1.0, "lamG": 1.0, "lamA": 1.0}
LEGHE = {
    "serie-a": {"name": "Serie A", "espn": "ita.1", "understat": "Serie_A", "wiki_en": "Serie A", "dir": "",
                "fantacalcio": True, "onefootball": None, "of_comp": "serie-a-13", "opta": "serie-a", "port": 8765,
                "calib": NO_F_CALIB, "roles": {"lamG": {"D": .90}}},
    "premier": {"name": "Premier League", "espn": "eng.1", "understat": "EPL", "wiki_en": "Premier League", "dir": "premier",
                "fantacalcio": False, "onefootball": "premier-league-9", "of_comp": "premier-league-9", "opta": "premier-league", "port": 8766,
                "calib": NO_F_CALIB, "roles": {"lamG": {"D": .80}, "lamY": {"F": 1.15}}},
    # dal 13/10/2026; correzioni per ruolo da fissare con taratura.py quando ci sono abbastanza partite con formazione ESPN
    "liga": {"name": "La Liga", "espn": "esp.1", "understat": "La_liga", "wiki_en": "La Liga", "dir": "liga",
             "fantacalcio": False, "onefootball": "laliga-10", "of_comp": "laliga-10", "opta": "la-liga", "port": 8767,
             "calib": NO_F_CALIB, "roles": {}},
    # dal 14/10/2026, allo stesso modo della Liga
    "bundesliga": {"name": "Bundesliga", "espn": "ger.1", "understat": "Bundesliga", "wiki_en": "Bundesliga", "dir": "bundesliga",
                   "fantacalcio": False, "onefootball": "bundesliga-1", "of_comp": "bundesliga-1", "opta": "bundesliga", "port": 8769,
                   "calib": NO_F_CALIB, "roles": {}},
    "ligue1": {"name": "Ligue 1", "espn": "fra.1", "understat": "Ligue_1", "wiki_en": "Ligue 1", "dir": "ligue1",
               "fantacalcio": False, "onefootball": "ligue-1-23", "of_comp": "ligue-1-23", "opta": "ligue-1", "port": 8770,
               "calib": NO_F_CALIB, "roles": {}},
    # dal 13/10/2026. Coppa: squadre di campionati diversi, quindi la forza viene da europa.py (campionati e coppe
    # europee insieme), non dalle partite della Champions; niente Understat né Wikipedia della competizione
    # dal 14/10/2026. Understat e Opta Analyst non li coprono: gli xG di squadre e giocatori vengono dalla posizione dei
    # tiri nella cronaca ESPN (statistiche.understat_from_espn, ESPN_XG); niente statistiche Opta dei giocatori
    "eredivisie": {"name": "Eredivisie", "espn": "ned.1", "understat": None, "wiki_en": "Eredivisie", "dir": "eredivisie",
                   "fantacalcio": False, "onefootball": "eredivisie-36", "of_comp": "eredivisie-36", "opta": None, "port": 8771,
                   "calib": NO_F_CALIB, "roles": {}, "minor": True, "no_picks": ("angoli",)},
    "portugal": {"name": "Liga Portugal", "espn": "por.1", "understat": None, "wiki_en": "Primeira Liga", "dir": "portugal",
                 "fantacalcio": False, "onefootball": "liga-portugal-35", "of_comp": "liga-portugal-35", "opta": None, "port": 8772,
                 "calib": NO_F_CALIB, "roles": {}, "minor": True},
    "superlig": {"name": "Süper Lig", "espn": "tur.1", "understat": None, "wiki_en": "Süper Lig", "dir": "superlig",
                 "fantacalcio": False, "onefootball": "sueper-lig-8", "of_comp": "sueper-lig-8", "opta": None, "port": 8773,
                 "calib": NO_F_CALIB, "roles": {}, "minor": True, "bzz_tiri": True},
    "champions": {"name": "Champions League", "espn": "uefa.champions", "understat": None, "wiki_en": None, "dir": "champions",
                  "fantacalcio": False, "onefootball": "uefa-champions-league-5", "of_comp": "uefa-champions-league-5",
                  "opta": "uefa-champions-league", "port": 8768, "calib": NO_F_CALIB, "roles": {}, "cup": True},
    # dal 02/12/2026: le seconde divisioni di Italia, Spagna e Inghilterra ("div": 2) e le altre due coppe europee.
    # Seconde divisioni: né Understat né Opta, come Eredivisie e Portogallo. ESPN ha la cronaca tiro per tiro solo per
    # la Championship (xG dalla posizione dei tiri); in Serie B e in Liga 2 no, come in Turchia: niente xG né letture
    # (sul Mac gli xG misurati di Bzzoiro, vedi bzz_step). Le coppe ("cup") usano il codice della Champions: "uefa" è
    # la competizione sul sito della UEFA, "rounds" le giornate della fase campionato (8, in Conference 6), "short" il
    # nome nei testi. Le coppe leggono arbitri, stile, allenatori e giocatori solo dai campionati di prima divisione.
    # "bzz_tiri" (anche in Süper Lig, dal 03/12/2026): sul Mac i tiri della partita vengono da Bzzoiro (bz_us), per le letture; "bzz_xg" (spento) farebbe
    # con quei tiri anche gli xG di stagione, e quindi la forza con la formula degli altri campionati: vedi STORIA.md
    # "top": la prima divisione della stessa nazione, per riconoscere le retrocesse (relegated_step)
    "serie-b": {"name": "Serie B", "espn": "ita.2", "understat": None, "wiki_en": "Serie B", "dir": "serie-b",
                "fantacalcio": False, "onefootball": "serie-bkt-30", "of_comp": "serie-bkt-30", "opta": None, "port": 8774,
                "calib": NO_F_CALIB, "roles": {}, "minor": True, "div": 2, "top": "ita.1", "bzz_tiri": True},
    "liga2": {"name": "La Liga 2", "espn": "esp.2", "understat": None, "wiki_en": "Segunda División", "dir": "liga2",
              "fantacalcio": False, "onefootball": "la-liga-2-28", "of_comp": "la-liga-2-28", "opta": None, "port": 8775,
              "calib": NO_F_CALIB, "roles": {}, "minor": True, "div": 2, "top": "esp.1", "bzz_tiri": True},
    "championship": {"name": "Championship", "espn": "eng.2", "understat": None, "wiki_en": "EFL Championship",
                     "dir": "championship", "fantacalcio": False, "onefootball": "efl-championship-27",
                     "of_comp": "efl-championship-27", "opta": None, "port": 8776, "calib": NO_F_CALIB, "roles": {},
                     "minor": True, "div": 2, "top": "eng.1"},
    "europa": {"name": "Europa League", "espn": "uefa.europa", "understat": None, "wiki_en": None, "dir": "europa",
               "fantacalcio": False, "onefootball": "uefa-europa-league-7", "of_comp": "uefa-europa-league-7", "opta": None,
               "port": 8777, "calib": NO_F_CALIB, "roles": {}, "cup": True, "uefa": 14, "short": "Europa League",
               "wiki_cup": "UEFA Europa League"},
    "conference": {"name": "Conference League", "espn": "uefa.europa.conf", "understat": None, "wiki_en": None,
                   "dir": "conference", "fantacalcio": False, "onefootball": None, "of_comp": None, "opta": None,
                   "port": 8778, "calib": NO_F_CALIB, "roles": {}, "cup": True, "uefa": 2019, "rounds": 6,
                   "short": "Conference League", "wiki_cup": "UEFA Conference League"},
}
# zone della classifica per posizione: solo i posti sicuri per la stagione dopo (Champions, Europa, Conference), più
# la retrocessione. Le note di ESPN non vanno bene: segnavano la vincitrice della coppa della stagione scorsa (Athletic
# decimo in Europa League) e il quinto posto Champions solo per alcune leghe. La coppa nazionale (Europa League; in
# Inghilterra la coppa di Lega va in Conference) e il quinto posto Champions alle due nazioni con i migliori risultati
# europei della stagione si sanno in primavera e possono far scalare le posizioni: lo spiega la nota sotto la classifica.
ZONE_RULES = {"serie-a": [(1, 4, "Champions League"), (5, 5, "Europa League"), (6, 6, "Conference League")],
              "premier": [(1, 4, "Champions League"), (5, 5, "Europa League")],
              "liga": [(1, 4, "Champions League"), (5, 5, "Europa League"), (6, 6, "Conference League")],
              "bundesliga": [(1, 4, "Champions League"), (5, 5, "Europa League"), (6, 6, "Conference League")],
              # Francia quinta nel ranking UEFA: tre posti diretti in Champions, il quarto ai preliminari
              "ligue1": [(1, 3, "Champions League"), (4, 4, "Champions League Qualification"), (5, 5, "Europa League"),
                         (6, 6, "Conference League")],
              # Olanda sesta nel ranking UEFA, Portogallo e Turchia più giù: le posizioni come le note di ESPN
              "eredivisie": [(1, 2, "Champions League"), (3, 3, "Champions League Qualification"),
                             (4, 4, "Europa League Qualification"), (5, 5, "Conference League Qualification")],
              "portugal": [(1, 1, "Champions League"), (2, 2, "Champions League Qualification"),
                           (3, 3, "Europa League Qualification"), (4, 4, "Conference League Qualification")],
              "superlig": [(1, 1, "Champions League"), (2, 2, "Champions League Qualification"),
                           (3, 3, "Europa League Qualification"), (4, 4, "Conference League Qualification")],
              # Champions: le prime 8 agli ottavi, dalla 9ª alla 24ª agli spareggi, le altre fuori
              "champions": [(1, 8, "Round of 16"), (9, 24, "Playoffs"), (25, 36, "Eliminated")],
              "europa": [(1, 8, "Round of 16"), (9, 24, "Playoffs"), (25, 36, "Eliminated")],
              "conference": [(1, 8, "Round of 16"), (9, 24, "Playoffs"), (25, 36, "Eliminated")],
              # seconde divisioni: le prime due salgono, poi gli spareggi (in Serie B dalla 3ª all'8ª, altrove dalla
              # 3ª alla 6ª); in fondo vedi espn.RELEGATION
              "serie-b": [(1, 2, "Promotion"), (3, 8, "Promotion Playoff")],
              "liga2": [(1, 2, "Promotion"), (3, 6, "Promotion Playoff")],
              "championship": [(1, 2, "Promotion"), (3, 6, "Promotion Playoff")]}
LEGA_KEY = os.environ.get("SERIEA_LEGA") or "serie-a"
LEGA = LEGHE[LEGA_KEY]
model.LEAGUE = LEGA["name"]
model.F_CALIB = dict(model.F_CALIB, **(LEGA.get("calib") or {}))
model.ROLE_CALIB = LEGA.get("roles") or {}
model.PICK_ESCLUSE = set(LEGA.get("no_picks") or ())
model.SPREAD = 1.05 if LEGA_KEY in ("serie-a", "premier", "liga", "bundesliga", "ligue1") else 1.0   # vedi model.SPREAD
model.PICK_MK_MAX = .03 if LEGA_KEY in ("serie-a", "premier", "liga", "bundesliga", "ligue1") else None   # vedi model.PICK_MK_MAX
CUP = bool(LEGA.get("cup"))
CUP_ROUNDS = LEGA.get("rounds") or 8   # giornate della fase campionato delle coppe
model.CUP_SHORT = LEGA.get("short") or "Champions"
ESPN_XG = not LEGA["understat"] and not CUP   # campionato senza Understat: i suoi dati nello stesso formato, fatti con ESPN
# anche in coppa gli xG di squadre e giocatori vengono dai tiri della cronaca ESPN (stagione in corso: la base dei
# giocatori restano i loro campionati, vedi cup_prior_players)
SHOT_XG = ESPN_XG or CUP
if LEGA["understat"]:
    statistiche.UNDERSTAT = statistiche.UNDERSTAT.replace("Serie_A", LEGA["understat"])
    statistiche.UNDERSTAT_REF = statistiche.UNDERSTAT_REF.replace("Serie_A", LEGA["understat"])
if LEGA["wiki_en"]:
    fonti.WIKI_EN_TITLE = "{a}–{b:02d} " + LEGA["wiki_en"]
# dati salvati e immagini stanno fuori dalla cartella dell'app, che puo' essere sincronizzata con iCloud
DATA_BASE = Path(os.environ.get("SERIEA_DATA_DIR") or Path.home() / "Library" / "Application Support" / "Serie A Live")
DATA_DIR = DATA_BASE / LEGA["dir"] if LEGA["dir"] else DATA_BASE
CACHE = DATA_DIR / "cache"
IMGDIR = CACHE / "img"
IMGDIR.mkdir(parents=True, exist_ok=True)
DATA_FILE = CACHE / "data.json"
SQUAD_FILE = CACHE / "squads.json"
PRIOR_FILE = CACHE / "prior.json"
MATCH_FILE = CACHE / "matches.json"
COACH_FILE = CACHE / "coaches.json"
ESPN_FILE = CACHE / "espn.json"
EXTRA_FILE = CACHE / "fonti.json"   # fonti di riserva: fantacalcio.it, Wikipedia
REG_FILE = CACHE / "giocatori.json"   # anagrafica: stesso giocatore su ESPN, Understat e Fantacalcio.it
FC_STATS_FILE = CACHE / "fantacalcio-statistiche.json"
OPTA_FILE = CACHE / "opta.json"   # statistiche Opta della stagione (da Opta Analyst)
# tiri con gli xG misurati di Bzzoiro, solo sul Mac: la licenza vieta di ridistribuire i dati grezzi, quindi stanno in
# un file a parte che non è tra i dati caricati su GitHub (sito.DATI) e non entrano in matches.json
BZZ_FILE = CACHE / "bzzoiro.json"
BZZ_LEGHE = {"serie-a": 4, "premier": 1, "liga": 3, "bundesliga": 5, "ligue1": 6, "eredivisie": 10, "portugal": 2,
             "superlig": 11, "champions": 7, "serie-b": 100, "liga2": 38, "championship": 12, "europa": 8,
             "conference": 83}   # la lega su sports.bzzoiro.com
# Scala: Bzzoiro conta meno xG di Understat e degli xG che l'app ricava dalla posizione dei tiri (che su Understat sono
# tarati): tra 1,04 e 1,18 volte meno secondo lega e stagione (2024/25-2026/27, ricerca/prova_bzzoiro.py S). Mescolare
# le due scale tra la stagione in corso e la scorsa spostava il totale dei gol attesi (−1,8% in Eredivisie, −3,6% in
# Portogallo): gli xG di Bzzoiro si moltiplicano per il rapporto misurato nella lega sulle partite della stagione che
# hanno tutte e due le fonti (bzz_scale), e finché sono poche per questo valore medio
BZZ_K = 1.10
HISTORY_FILE = DATA_DIR / "history.json"   # storico dei pronostici: non sta in cache perche' non si puo' ricreare
FANTA_FILE = DATA_DIR / "fanta.json"       # rose del fantacalcio
SNAPSHOT_FILE = DATA_DIR / "fotografia.json"   # dati compatti per la versione tascabile (artefatto)
SITE_ROOT = Path(os.environ.get("SERIEA_SITE_DIR") or DATA_BASE / "sito")   # sito su GitHub Pages (repository git locale)
SITE_DIR = SITE_ROOT / LEGA["dir"] if LEGA["dir"] else SITE_ROOT          # pagina di questa lega dentro il sito
SITE_CONF = DATA_DIR / "sito.json"            # {"remote": "https://github.com/<utente>/<repository>.git"}
CLOUD_FILE = DATA_DIR / "esecuzione.json"     # su GitHub Actions: com'è andato l'ultimo aggiornamento

PORT = int(os.environ.get("SERIEA_PORT") or LEGA["port"])
ESPN_SITE = os.environ.get("SERIEA_ESPN", f"https://site.api.espn.com/apis/site/v2/sports/soccer/{LEGA['espn']}")
ESPN_STAND = os.environ.get("SERIEA_ESPN_STAND", f"https://site.api.espn.com/apis/v2/sports/soccer/{LEGA['espn']}/standings")
UA = "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/140.0.0.0 Safari/537.36"
WIKI_UA = "SerieALive/1.0 (https://github.com/pier21q/Serie-A)"   # come chiede Wikipedia ai programmi
DATA_VERSION = 4   # 4: statistiche da ESPN, Understat e Fantacalcio.it (non più Sofascore)

# ogni fonte si riscarica a ogni aggiornamento, cioè ogni 30 minuti (25, per non saltarne uno per pochi secondi)
NEWS_EVERY = 25 * 60
# ESPN
LIVE_EVERY, IDLE_EVERY = 60, 1800
STAND_LIVE, STAND_IDLE = 300, NEWS_EVERY
MONTHS_EVERY = NEWS_EVERY
FC_NEAR, FC_FAR = NEWS_EVERY, NEWS_EVERY   # probabili formazioni e indisponibili, nella settimana prima
WIKI_EVERY = NEWS_EVERY            # allenatori da Wikipedia, per vedere presto esoneri e dimissioni
PRE_EVERY = NEWS_EVERY             # precedenti e arbitro designato (ESPN), nei 3 giorni prima
US_EVERY = NEWS_EVERY              # Understat e Fantacalcio.it
OPTA_EVERY = 6 * 3600             # Opta: Opta Analyst aggiorna i dati una volta al giorno
BZZ_EVERY = NEWS_EVERY             # Bzzoiro: una richiesta per partita finita (7.500 al giorno per tutte le leghe)
ROSTER_EVERY = 7 * 86400           # rose da ESPN: una volta a settimana (cambiano solo col mercato)
CLOUD = "--cloud" in sys.argv
SITE_EVERY = 15 * 60               # sito dal Mac: al massimo ogni 15 minuti (su GitHub a ogni aggiornamento)
LINEUP_EVERY = 600
MATCH_LENGTH = 150 * 60        # durata massima stimata di una partita dal calcio d'inizio

STATE = {"data": None}
STATUS = {"mode": "avvio", "espnAt": None, "espnError": None, "statsAt": None, "usAt": None, "fcStatsAt": None,
          "nextCheck": None}
IMG_MISSING = set()
HTTP = {"espn": None, "web": None}   # ESPN vuole l'identificazione standard di aiohttp; "web" per gli altri siti


def errtxt(e):
    """Testo di un errore: alcune eccezioni (es. una richiesta scaduta) non hanno messaggio, allora il loro tipo."""
    return str(e) or type(e).__name__


def log(msg):
    # sul Mac le leghe scrivono nella stessa finestra: le altre si riconoscono dal nome
    print(f"[{time.strftime('%d/%m %H:%M:%S')}] " + (f"[{LEGA['name']}] " if LEGA["dir"] else "") + str(msg), flush=True)


def load_json(path, default):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return default


def save_json(path, obj):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj, ensure_ascii=False), encoding="utf-8")
    tmp.replace(path)


PRIOR = load_json(PRIOR_FILE, {})
MATCHES = load_json(MATCH_FILE, {})
BZZ = load_json(BZZ_FILE, {})   # {"m": {id partita: {"bz": id di Bzzoiro, "sh": tiri, "xg", "est", "at"}}, "teams", "sid"}
def load_history():
    """Lo storico dei pronostici non si può ricreare: se il file c'è ma non si legge, il programma si ferma (con una
    copia del file) invece di partire con uno storico vuoto che al primo salvataggio lo sovrascriverebbe. Revisione
    dell'08/11/2026."""
    if not HISTORY_FILE.exists():
        return {"matches": {}}
    try:
        h = json.loads(HISTORY_FILE.read_text(encoding="utf-8"))
        if not isinstance(h, dict) or not isinstance(h.get("matches", {}), dict):
            raise ValueError("struttura inattesa")
        return h
    except Exception as ex:
        bad = HISTORY_FILE.with_name(f"{HISTORY_FILE.stem}-illeggibile-{time.strftime('%Y%m%d-%H%M%S')}.json")
        try:
            bad.write_bytes(HISTORY_FILE.read_bytes())
        except Exception:
            pass
        raise SystemExit(f"{HISTORY_FILE} non si legge ({errtxt(ex)}): copia in {bad.name}. Lo storico non si può "
                         f"ricreare: va sistemato a mano (o ripreso da un ramo «storico» di GitHub, che tiene le copie buone: il "
                         f"ramo «dati» si riscrive a ogni giro) prima di ripartire.")


HISTORY = load_history()
SQUADS = load_json(SQUAD_FILE, {})
FANTA = load_json(FANTA_FILE, {"teams": []})
COACHES = load_json(COACH_FILE, {})
ESPNMAP = load_json(ESPN_FILE, {"teams": {}, "events": {}, "priorTeams": {}})
EXTRA = load_json(EXTRA_FILE, {})
REG = load_json(REG_FILE, {"info": {}, "espn": {}, "us": {}, "fc": {}})
REG.setdefault("opta", {})
VERSION = {"matches": 0, "squads": 0, "coaches": 0, "forza": 0}
# versione del codice: cambia a ogni modifica di server.py o model.py
CODE_VERSION = str(int(max((ROOT / f).stat().st_mtime for f in ("server.py", "model.py", "fonti.py", "statistiche.py", "sito.py"))))


def match_entry(e):
    x = MATCHES.setdefault(str(e["id"]), {})
    x.update(homeId=e["home"]["id"], awayId=e["away"]["id"], start=e["start"], round=e.get("round"))
    return x



# ---------- analisi (model.py) ----------

def coach_changes(d):
    """Cambi di allenatore durante la stagione in corso (non quelli d'estate), da Wikipedia in inglese:
    {id squadra: {"at": data del cambio, "pre": cambiato anche d'estate}}. Dopo un cambio le partite di prima pesano meno nella forza della squadra."""
    starts = [e["start"] for e in d.get("played") or [] if e.get("start")]
    if not starts:
        return {}
    first, out, pre = min(starts), {}, set()
    for c in EXTRA.get("wikiEn") or []:
        t = c.get("since") or c.get("left")
        tid = team_by_name(d, c.get("team"))
        if not tid or not t:
            continue
        if c.get("pre") or t <= first + 86400:
            pre.add(tid)   # cambiato anche d'estate: la stagione scorsa pesava già meno
        else:
            out[tid] = max(out.get(tid, 0), t)
    return {tid: {"at": t, "pre": tid in pre} for tid, t in out.items()}


def us_pulisci():
    """Partite di Understat con le righe doppie (statistiche.us_doppioni): tiri e formazioni giusti in MATCHES, e in
    «usDup» quanto togliere dai totali della stagione. -> partite pulite adesso."""
    out = []
    for eid, x in MATCHES.items():
        if x.get("us") and "usDup" not in x:
            us, usr, ecc = statistiche.us_doppioni(x["us"], x.get("usr"))
            if ecc:
                x.update(us=us, usr=usr, usDup=ecc)
                for v in (x.get("ppda") or {}).values():
                    if v.get("deep"):
                        v["deep"] = round(v["deep"] / 2)
                out.append(eid)
    if out:
        VERSION["matches"] += 1
        save_json(MATCH_FILE, MATCHES)
    return out


def us_senza_doppi(d, u, by_tid):
    """I totali della stagione di Understat senza le partite contate due volte (usDup), prima di ogni altro conto."""
    for e in d.get("played") or []:
        x = MATCHES.get(str(e["id"])) or {}
        if x.get("usDup"):
            righe = {s: next((h for h in (by_tid.get(str(e[s]["id"])) or {}).get("history") or []
                              if abs((us_time(h.get("date")) or 0) - e["start"]) <= 36 * 3600), None) for s in ("home", "away")}
            statistiche.us_togli_doppioni(u, righe, x["usDup"], x["us"])


US_FILL_KEYS = ("games", "time", "goals", "assists", "shots", "key_passes", "yellow_cards", "red_cards", "xG", "xA", "npg", "npxG")


def us_season(d):
    """Stagione in corso di Understat, completata con la seconda fonte (dal 10/11/2026). Le partite finite che
    Understat non ha (è in manutenzione dal 02/11/2026; di solito le elabora entro un'ora) prendono gli xG dalla
    posizione dei tiri nella cronaca Opta di ESPN (statistiche.understat_from_espn, lo stesso calcolo di Eredivisie e
    Portogallo): righe segnate con «espn» nella storia delle squadre, e i totali dei giocatori già collegati crescono
    degli stessi tiri. Quando Understat torna e ha la partita, la riga di ESPN non si aggiunge più.
    Misurato il 10/11/2026 sulle 438 partite 2026/27 che hanno tutte e due le fonti (5 leghe): correlazione per partita
    0,89-0,91 (Opta contro Understat: 0,90), per squadra 0,91-0,98, totale degli xG tra −0,3% e +3,3%. Prova
    all'indietro su 285 partite (forza 80% xG senza rigori + 20% gol, solo partite dei giorni prima): log loss 1X2
    0,9999 con la cronaca contro 0,9986 con Understat (+0,0013 ± 0,0041: uguali); con Understat fermo da 9 giorni e la
    cronaca al suo posto −0,0008 ± 0,0017. «fill» è il numero di partite completate così."""
    u = load_json(us_file(season_year(d)), {}) or {}
    if SHOT_XG or not u.get("teams"):
        return u
    by_tid = {}
    for t in u["teams"].values():
        tid = team_by_name(d, t.get("title"))
        if tid:
            by_tid[tid] = t
    us_senza_doppi(d, u, by_tid)
    times = {tid: [us_time(h.get("date")) or 0 for h in t.get("history") or []] for tid, t in by_tid.items()}
    has = lambda tid, e: any(abs(x - e["start"]) <= 36 * 3600 for x in times[tid])
    miss = [e for e in d.get("played") or [] if e.get("hs") is not None and str(e["home"]["id"]) in by_tid
            and str(e["away"]["id"]) in by_tid and not has(str(e["home"]["id"]), e) and not has(str(e["away"]["id"]), e)]
    if not miss:
        return u
    shots = {str(e["id"]): letture.us_like(((MATCHES.get(str(e["id"])) or {}).get("ev") or {}).get("ev"), bz_of(e["id"])) for e in miss}
    boxes = {str(e["id"]): (MATCHES.get(str(e["id"])) or {}).get("box") for e in miss}
    fill = statistiche.understat_from_espn(miss, shots, boxes, {tid: t.get("title") for tid, t in by_tid.items()})
    if not fill["teams"]:
        return u
    out = dict(u)
    out["teams"] = {}
    for key, t in u["teams"].items():
        tid = next((k for k, v in by_tid.items() if v is t), None)
        rows = [dict(h, espn=True) for h in (fill["teams"].get(tid) or {}).get("history") or []]
        out["teams"][key] = dict(t, history=sorted(list(t.get("history") or []) + rows, key=lambda h: h.get("date") or "")) if rows else t
    uid_of = {str(c): uid for uid, c in REG["us"].items()}
    add = {}
    for q in fill["players"]:
        cid = REG["espn"].get(str(q["id"]))
        if cid is not None and uid_of.get(str(cid)):
            add[str(uid_of[str(cid)])] = q
    players = []
    for p in u.get("players") or []:
        q = add.get(str(p.get("id")))
        if q:
            p, t0 = dict(p), statistiche.num(p.get("time")) or 0
            for k in US_FILL_KEYS:
                p[k] = (statistiche.num(p.get(k)) or 0) + (q.get(k) or 0)
            if t0 > 0:   # catena e costruzione non si ricavano dalla cronaca: restano al ritmo che avevano, sui minuti nuovi
                for k in ("xGChain", "xGBuildup"):
                    if statistiche.num(p.get(k)) is not None:
                        p[k] = statistiche.num(p[k]) * p["time"] / t0
        players.append(p)
    out["players"] = players
    out["fill"] = len(fill["dates"])
    out["fillBz"] = sum(1 for x in fill["dates"] if bz_of(x["id"]))   # di queste, con gli xG misurati di Bzzoiro
    out["fillFrom"] = min(e["start"] for e in miss if any(x["id"] == str(e["id"]) for x in fill["dates"]))
    return out


def us_history(d):
    """Partite della stagione di ogni squadra da Understat (data, gol, xG senza rigori), per pesarle una a una."""
    u = us_season(d)
    out = {}
    for t in (u.get("teams") or {}).values():
        tid = team_by_name(d, t.get("title"))
        rows = [{"t": us_time(h.get("date")), "gf": model.num(h.get("scored")) or 0, "ga": model.num(h.get("missed")) or 0,
                 "npxg": model.num(h.get("npxG")) or 0, "npxga": model.num(h.get("npxGA")) or 0} for h in t.get("history") or []]
        if tid:
            out[tid] = [r for r in rows if r["t"]]
    return out


def us_prior2(d):
    """Due stagioni fa da Understat, per un quarto della base della forza (model.PRIOR2_W): gol e xG senza rigori a
    partita di ogni squadra e le medie del campionato. Una squadra si collega solo se lo stesso nome Understat c'è anche
    nella stagione scorsa e porta alla stessa squadra, e a ogni squadra un solo nome."""
    if CUP or ESPN_XG:
        return None
    y = season_year(d)
    u2, u1 = load_json(us_file(y - 2), {}) or {}, load_json(us_file(y - 1), {}) or {}
    t2 = list((u2.get("teams") or {}).values())
    titles1 = {t.get("title") for t in (u1.get("teams") or {}).values()}
    if len(t2) < 10 or not titles1:
        return None
    tot, n_all, out, seen = {"G": 0.0, "npxG": 0.0}, 0, {}, {}
    for t in t2:
        h = t.get("history") or []
        if not h:
            continue
        row = {"G": sum(model.num(x.get("scored")) or 0 for x in h), "GA": sum(model.num(x.get("missed")) or 0 for x in h),
               "npxG": sum(model.num(x.get("npxG")) or 0 for x in h), "npxGA": sum(model.num(x.get("npxGA")) or 0 for x in h)}
        tot["G"] += row["G"]
        tot["npxG"] += row["npxG"]
        n_all += len(h)
        tid = team_by_name(d, t.get("title")) if t.get("title") in titles1 else None
        if tid:
            seen.setdefault(tid, []).append(t.get("title"))
            out[tid] = {k: v / len(h) for k, v in row.items()}
    for tid, ts in seen.items():
        if len(ts) > 1:
            out.pop(tid, None)
    if not n_all:
        return None
    out["_lg"] = {"G": tot["G"] / n_all, "npxG": tot["npxG"] / n_all}
    return out


ANALYSIS = {"key": None}


def analysis():
    d = STATE["data"]
    key = (d.get("updatedAt"), VERSION["matches"], VERSION["squads"], VERSION["coaches"], VERSION["forza"], PRIOR.get("sid"),
           len(PRIOR.get("results") or []), len(FANTA.get("teams", [])),
           sum(1 for v in (PRIOR.get("refCards") or {}).values() if "roles" in v) // 20, us_file(season_year(d) - 2).exists(),
           tuple(PRIOR.get("relegated") or ()), json.dumps(model.TARATURA))
    if ANALYSIS["key"] != key:
        # forza dalle quote delle partite già giocate (model.MK_HL): i gol attesi «del mercato» di ogni partita si
        # calcolano una volta (18 ms l'una) e restano accanto alle quote in matches.json. Se cambia model.RHO vanno rifatti
        if not CUP and model.MK_K is not None:
            for e in d.get("played") or []:
                od = (MATCHES.get(str(e["id"])) or {}).get("odds")
                if od and od.get("p1") is not None and not od.get("lam"):
                    try:
                        od["lam"] = [round(v, 4) for v in model.market_lambdas(od["p1"], od["px"], od["p2"])]
                    except (KeyError, TypeError, ValueError, ZeroDivisionError):
                        pass
        A = model.build(d, PRIOR, MATCHES, coaches=COACHES, role_rows=role_rows(d), changes=coach_changes(d), us_hist=us_history(d),
                        prior2=us_prior2(d),
                        ext=cup_ext(d))
        nxt = sorted((e for e in d.get("next") or [] if e.get("status") == "notstarted"
                      and str(e["home"]["id"]) in A["T"] and str(e["away"]["id"]) in A["T"]), key=lambda e: e["start"])
        # giocatori in evidenza: le partite della prossima giornata (o dei 4 giorni dopo la prima, se manca la giornata)
        same = ((lambda e: e.get("round") == nxt[0].get("round")) if nxt and nxt[0].get("round") is not None
                else (lambda e: e["start"] - nxt[0]["start"] < 4 * 86400))
        fixtures, items, every = {}, [], []
        for e in nxt:
            P = model.predict(A, e["home"]["id"], e["away"]["id"], e, MATCHES.get(str(e["id"])))
            fixtures[str(e["id"])] = model.summary(P)
            every.append((e, P))
            if same(e):
                items.append((e, P))
        # partite più gustose dei prossimi giorni: divario, squadra top contro squadra flop, giocate con valore
        pos = {str(r["team"]["id"]): r.get("pos") for r in (d.get("standings") or {}).get("total") or []}
        # conti dai tabellini (02/12/2026): serie dei giocatori della prossima giornata, ultime 10 partite, arbitri
        done = [e for e in d.get("played") or [] if e.get("hs") is not None]
        boxes = {str(e["id"]): (MATCHES.get(str(e["id"])) or {}).get("box") for e in done}
        apps = statistiche.player_apps(done, boxes, REG.get("espn") or {})
        ANALYSIS.update(apps=apps, trend={str(e["id"]): statistiche.match_trends(P, apps) for e, P in items},
                        ball10=statistiche.ball10(done, boxes), arbitri=referees_table(d))
        ANALYSIS.update(key=key, A=A, pub=model.public_analysis(A), fixtures=fixtures, evidenza=model.evidenza(items, A=A),
                        preds=items, proj=cup_projection(d, A) if CUP and A.get("cup") else None,
                        race=None if CUP else season_projection(d, A),
                        gustose=model.gustose(every, A, pos=None if CUP else pos))
    return ANALYSIS


CLOUD_HISTORY = ("https://raw.githubusercontent.com/pier21q/Serie-A/dati/" + (f"{LEGA['dir']}/" if LEGA["dir"] else "")
                 + "history.json")   # lo storico di GitHub (ramo "dati", repository pubblico: si legge senza token)
CLOUD_HISTORY_EVERY = 1800


CLOUD_HIST = {"full": False}   # il giro completo sullo storico di GitHub: una volta a ogni avvio del processo


async def history_cloud_step(now):
    """Sul Mac: prende dallo storico di GitHub (model.merge_history) il pronostico con la formazione ufficiale delle
    partite per cui il Mac ha solo quello con la probabile (il Mac era in stop nell'ora prima, 27/10/2026) e le
    partite che sul Mac mancano del tutto (Mac spento per giorni). A ogni avvio del processo un giro su tutto lo
    storico (rimedio 4 del 03/12/2026: prima una volta sola per sempre, con cloudHistDone salvato); poi ogni
    CLOUD_HISTORY_EVERY secondi al massimo, solo se qualche partita degli ultimi 3 giorni non ha l'ufficiale."""
    if CLOUD:
        return
    full = not CLOUD_HIST["full"]
    if not full:
        need = [it for it in HISTORY.get("matches", {}).values() if now >= it.get("start", 0)
                and (it.get("final") or it.get("latest")) and (it.get("final") or {}).get("lineups") != "ufficiale"
                and now - it["start"] < 3 * 86400]
        if not need or now - EXTRA.get("cloudHistAt", 0) < CLOUD_HISTORY_EVERY:
            return
    EXTRA["cloudHistAt"] = now
    other = json.loads(await web_text(CLOUD_HISTORY))
    if not isinstance(other, dict) or not isinstance(other.get("matches"), dict):
        raise RuntimeError("storico di GitHub con una struttura inattesa")
    before = len(HISTORY.get("matches", {}))
    n = model.merge_history(HISTORY, other)
    CLOUD_HIST["full"] = True
    if n:
        update_history()   # valutazioni e combo con il pronostico preso
        save_json(HISTORY_FILE, HISTORY)
        added = len(HISTORY.get("matches", {})) - before
        log(f"Storico: prese da GitHub {n} partite ({added} che sul Mac mancavano, le altre con la formazione ufficiale)")


# ---------- auto-taratura (19/12/2026, autotaratura.py) ----------
TARATURA_FILE = DATA_BASE / "cache" / "taratura.json"   # uno per tutte le leghe, accanto ai dati della Serie A
TARATURA_CLOUD = "https://raw.githubusercontent.com/pier21q/Serie-A/dati/cache/taratura.json"
TARATURA_COPIA = DATA_BASE / "cache" / "taratura-copia.json"   # l'ultima buona, se l'altra si rovina
TARATURA_EVERY = 6 * 3600
TAR = {"mtime": None, "stato": None, "at": 0}


def taratura_usa():
    """Mette nel modello le correzioni di taratura.json (senza file, o con un file non valido, quelle di partenza)."""
    m = TARATURA_FILE.stat().st_mtime if TARATURA_FILE.exists() else 0
    if TAR["mtime"] != m:
        stato = taratura_leggi()
        TAR.update(mtime=m, stato=stato)
        prima, ora = model.TARATURA, autotaratura.applica(stato, LEGA_KEY)
        if prima and prima != ora:
            log(f"Auto-taratura: correzioni cambiate da {prima} a {ora}")


def taratura_leggi():
    """taratura.json, o l'ultima copia buona se è rovinato (con un avviso). None se non c'è ancora."""
    buono = lambda f: (lambda s: s if s and autotaratura.valido(s) else None)(load_json(f, None) if f.exists() else None)
    stato = buono(TARATURA_FILE)
    if stato is None and (TARATURA_FILE.exists() or TARATURA_COPIA.exists()):
        stato = buono(TARATURA_COPIA)
        msg = "Auto-taratura: taratura.json non valido, " + ("si usa l'ultima copia buona" if stato else "si riparte dai valori di base")
        log(msg)
        gh_note(msg, "warning")
    return stato


def taratura_scrivi(stato):
    for f in (TARATURA_FILE, TARATURA_COPIA):
        tmp = f.with_suffix(f".{os.getpid()}.tmp")   # sul Mac 14 processi possono scriverlo insieme
        tmp.write_text(json.dumps(stato, ensure_ascii=False), encoding="utf-8")
        tmp.replace(f)


async def taratura_step(now):
    """GitHub (processo della Serie A): prova le correzioni quando ci sono abbastanza partite nuove. Mac: prende il
    risultato di GitHub, così sito e Mac usano gli stessi numeri; non fa il conto per conto suo."""
    if CLOUD:
        if LEGA_KEY == "serie-a":
            stato, fatto = autotaratura.giro(taratura_leggi(), dict(autotaratura.storici_di(DATA_BASE), **{LEGA_KEY: HISTORY}), now)
            if fatto:
                taratura_scrivi(stato)
                si = [p for p in stato["prove"] if p["adotta"]]
                log(f"Auto-taratura su {stato['partite']} partite: " + ("; ".join(
                    f"{p['par']} {p.get('gruppo') or ''} da {p['ora']} a {p['nuovo']} ({p['perche']})" for p in si) or "nessun cambio"))
    elif now - TAR["at"] > TARATURA_EVERY:
        TAR["at"] = now - TARATURA_EVERY + 900   # se GitHub non risponde si riprova tra un quarto d'ora
        stato = json.loads(await web_text(TARATURA_CLOUD))
        TAR["at"] = now
        if autotaratura.valido(stato):
            taratura_scrivi(stato)
    taratura_usa()


def taratura_pub():
    """Quello che le pagine mostrano dell'auto-taratura: valori in uso, ultime prove e registro dei cambi."""
    s, g = TAR["stato"] or {}, autotaratura.GRUPPO[LEGA_KEY]
    mia = lambda x: x.get("gruppo") in (None, g)
    return {"uso": model.TARATURA, "at": s.get("at"), "partite": s.get("partite"), "ogni": autotaratura.OGNI, "soglia": autotaratura.SOGLIA,
            "minimo": autotaratura.MIN_PARTITE, "prove": [p for p in s.get("prove") or [] if mia(p)],
            "registro": [x for x in s.get("registro") or [] if mia(x)][:10]}


# versione del modello salvata con ogni pronostico dello storico (rimedio 4 del 03/12/2026): impronta dei file che
# fanno il pronostico, uguale sul Mac e su GitHub. CODE_VERSION non va bene: è l'ora dei file, che su GitHub cambia a
# ogni giro (il checkout riscrive i file)
MODEL_VERSION = format(zlib.crc32(b"".join((ROOT / f).read_bytes() for f in ("model.py", "combo.py", "storico.py", "europa.py"))), "08x")
# guasti del giro che lasciano la lega non pubblicata o lo storico indietro: su GitHub rendono il giro rosso
# (rimedio 3 del 03/12/2026). Le fonti esterne che non rispondono no: quelle restano avvisi
GUASTI = {}


def guasto(nome, msg=None):
    """Segna (msg) o toglie (msg None) un guasto del giro: nel log, nelle note di GitHub come errore, in esecuzione.json."""
    if msg is None:
        GUASTI.pop(nome, None)
        return
    GUASTI[nome] = str(msg)[:300]
    log(msg)
    gh_note(f"{LEGA['name']}: {msg}"[:900], "error")


def update_history():
    try:
        if model.update_history(HISTORY, analysis()["A"], STATE["data"], MATCHES, ids=REG["espn"], version=MODEL_VERSION):
            save_json(HISTORY_FILE, HISTORY)
        guasto("storico")
    except Exception as e:
        guasto("storico", f"Storico pronostici non aggiornato: {errtxt(e)}")


# ---------- fonti di riserva (fantacalcio.it, Wikipedia, ESPN) ----------

async def web_text(url, headers=None):
    async with HTTP["web"].get(url, headers=headers, timeout=aiohttp.ClientTimeout(total=30)) as r:
        if r.status != 200:
            raise RuntimeError(f"{urlsplit(url).netloc} HTTP {r.status}")
        return await r.text()


def nome_piatto(x):
    return re.sub(r"[^a-z0-9]+", " ", unicodedata.normalize("NFKD", x or "").encode("ascii", "ignore").decode().lower()).strip()


def squadra_per_nome(squadre, name):
    """Squadra con quel nome: quella con più parole in comune. A pari merito quella scritta uguale, se no
    nessuna: meglio un dato in meno che il dato di un'altra. Fino al 19/12/2026 vinceva la prima in classifica, e «Paris FC»
    era il PSG (in comune hanno «Paris»): la forza del PSG veniva dalle partite del Paris FC, che restava senza xG."""
    tk, best, bs = tokens(name), [], 1
    for t in squadre:
        sc = len(tk & tokens(t.get("name"), t.get("fullName"), t.get("shortName")))
        if sc > bs:
            best, bs = [t], sc
        elif sc == bs:
            best.append(t)
    if len(best) > 1:
        best = [t for t in best if nome_piatto(name) in {nome_piatto(t.get(k)) for k in ("name", "fullName", "shortName")}]
    return str(best[0]["id"]) if len(best) == 1 else None


def team_by_name(d, name):
    return squadra_per_nome([r["team"] for r in d["standings"]["total"]], name)


def squadre_confuse(d, titoli):
    """Ogni squadra di Understat deve essere una e una sola squadra del campionato (19/12/2026, dopo il Paris FC preso per il
    PSG). -> elenco di quello che non torna."""
    chi = collections.defaultdict(list)
    for t in titoli:
        chi[team_by_name(d, t)].append(t)
    return [f"Understat: {' e '.join(sorted(ts))} " + ("risultano la stessa squadra" if tid else "senza una squadra del campionato")
            for tid, ts in chi.items() if tid is None or len(ts) > 1]


def roster_cands(tid):
    cands = [p for p in STATE["data"]["players"] if str(p.get("teamId")) == str(tid)]
    have = {p["id"] for p in cands}
    cands += [{"id": int(pid), "name": x.get("name"), "pos": x.get("pos"), "minutesPlayed": 0}
              for pid, x in (SQUADS.get("players") or {}).items() if str(x.get("teamId")) == str(tid) and int(pid) not in have]
    return cands


def roster_fuzzy(name, cands):
    """Secondo tentativo per i nomi delle formazioni probabili scritti in un altro modo (15/10/2026: OneFootball scrive
    «Matvey Safonov», ESPN «Matvei Safonov», e il portiere titolare del PSG risultava assente contro il Man City;
    in Liga i nomi completi «Pablo Barrios Rivas», «Bryan Zaragoza Martinez»). Nella squadra, l'unico giocatore il cui
    nome più corto ha tutte le parole nell'altro, anche con piccole differenze («Matvey»/«Matvei», «Sam»/«Samuel»);
    se non c'è, l'unico che ha in comune una parola di almeno 4 lettere («Bote Baku» = Ridle Baku). Mai se i
    candidati sono più di uno."""
    clean = re.sub(r"\s+(?:[A-Z]\.){2,}$", "", name or "").replace("'", "")
    a = [t for t in model.norm_tokens(clean) if len(t) > 1]
    if not a:
        return None

    def fit(t, toks):   # parola uguale, quasi uguale o iniziale di almeno 3 lettere
        return any(t == u or (min(len(t), len(u)) >= 3 and (u.startswith(t) or t.startswith(u)))
                   or difflib.SequenceMatcher(None, t, u).ratio() >= .8 for u in toks)
    named = [(c, [t for t in model.norm_tokens(c.get("name")) if len(t) > 1]) for c in cands]
    hits = [c for c, b in named if b and all(fit(t, b if len(a) <= len(b) else a) for t in (a if len(a) <= len(b) else b))]
    if len(hits) == 1:
        return hits[0]
    if hits:
        return None
    share = [c for c, b in named if any(len(t) >= 4 and t in b for t in a)]
    return share[0] if len(share) == 1 else None


def fc_player(name, cands):
    """Nome di fantacalcio.it (es. "Martinez L.") o di OneFootball -> id dell'anagrafica; se non trovato, un id
    negativo stabile."""
    p = model.match_roster_player({"name": name}, cands) or roster_fuzzy(name, cands)
    return (p["id"], p.get("name") or name) if p else (-(zlib.crc32(name.encode()) % 10 ** 8), name)


def fc_side(tid, s):
    cands = roster_cands(tid)
    pos, _ = fonti.lines_positions(s["formation"], s["starters"])
    role = {"p": "G", "d": "D", "c": "M", "a": "F"}
    out = {"formation": s["formation"], "starters": [], "subs": [], "missing": [], "cautioned": []}
    for p, ps in zip(s["starters"], pos):
        pid, nm = fc_player(p["name"], cands)
        out["starters"].append({"id": pid, "name": nm, "pos": ps, "pct": p["pct"]})
    for p in s["bench"]:
        pid, nm = fc_player(p["name"], cands)
        out["subs"].append({"id": pid, "name": nm, "pos": role.get(p["role"]), "pct": p["pct"]})
    for key, typ, reason, label in (("suspended", "missing", 3, "Squalificato"), ("injured", "missing", 1, "Infortunato"),
                                    ("doubtful", "doubtful", None, "In dubbio")):
        for m in s.get(key) or []:
            pid, nm = fc_player(m["name"], cands)
            out["missing"].append({"id": pid, "name": nm, "type": typ, "reason": reason, "desc": m.get("desc") or label})
    out["cautioned"] = [fc_player(m["name"], cands)[1] for m in s.get("cautioned") or []]
    return out


def of_side(tid, s):
    """Formazione probabile di OneFootball nel formato dell'app (senza percentuali e indisponibili)."""
    cands = roster_cands(tid)
    pos, _ = fonti.lines_positions(s["formation"], s["starters"])
    out = {"formation": s["formation"], "starters": [], "subs": [], "missing": [], "cautioned": []}
    for p, ps in zip(s["starters"], pos):
        pid, nm = fc_player(p["name"], cands)
        out["starters"].append({"id": pid, "name": nm, "pos": ps})
    return out


PHOTO_EVERY = 86400   # rose di OneFootball per le foto: una volta al giorno (20 pagine)


def of_team(d, slug):
    """Squadra della lega da un indirizzo di OneFootball («manchester-city-209»), solo se il nome corrisponde bene
    (le pagine citano anche squadre di altre competizioni: «west-ham-united» non è il Manchester United)."""
    words = tokens(" ".join(w for w in slug.split("-") if not w.isdigit()))
    tid = team_by_name(d, " ".join(words))
    if not tid or not words:
        return None
    t = next((r["team"] for r in d["standings"]["total"] if str(r["team"]["id"]) == tid), {})
    have = tokens(t.get("name"), t.get("fullName"), t.get("shortName"))
    return tid if len(words & have) / len(words) >= .5 else None


async def of_photos_step(d, now):
    """Foto dei giocatori (solo per la pagina del Mac): dalle rose di OneFootball, una volta al giorno. A ogni
    giocatore dell'anagrafica va l'id OneFootball di chi ha lo stesso cognome nella stessa squadra."""
    if CLOUD or not LEGA.get("of_comp") or now - EXTRA.get("photoAt", 0) < PHOTO_EVERY:
        return
    EXTRA["photoAt"] = now - PHOTO_EVERY + 6 * 3600   # se va male, si riprova tra 6 ore
    save_json(EXTRA_FILE, EXTRA)
    teams = {}
    for slug in fonti.parse_of_teams(await web_text(fonti.OF_TABLE.format(lega=LEGA["of_comp"]))):
        tid = of_team(d, slug)
        if tid and tid not in teams:
            teams[tid] = slug
    n = 0
    for tid, slug in teams.items():
        squad = fonti.parse_of_squad(await web_text(fonti.OF_SQUAD.format(team=slug)))
        mine = [(cid, x) for cid, x in REG["info"].items() if str(x.get("teamId")) == tid]
        for name, ofid in squad:
            best = max(((reg_score(name, x), cid) for cid, x in mine), default=(0, None))
            if best[0] >= 4 and REG["info"][best[1]].get("ofId") != ofid:
                REG["info"][best[1]]["ofId"] = ofid
                IMG_MISSING.discard(f"player-{best[1]}")
                n += 1
    save_json(REG_FILE, REG)
    EXTRA["photoAt"] = now
    save_json(EXTRA_FILE, EXTRA)
    log(f"Foto dei giocatori (OneFootball): {len(teams)} squadre, {n} giocatori collegati")


async def onefootball_step(d, now):
    """Probabili formazioni da OneFootball, per le leghe senza Fantacalcio.it, nella settimana prima delle partite.
    Le ufficiali arrivano poi da ESPN circa un'ora prima, e prendono il loro posto."""
    nxt = [e for e in d.get("next") or [] if e.get("status") == "notstarted" and 0 < e["start"] - now <= 6 * 86400]
    if not LEGA.get("onefootball") or not nxt or now - EXTRA.get("ofAt", 0) < FC_NEAR:
        return
    EXTRA["ofAt"] = now - FC_NEAR + 900   # se va male, si riprova tra un quarto d'ora
    save_json(EXTRA_FILE, EXTRA)
    ids = fonti.parse_of_fixtures(await web_text(fonti.OF_FIXTURES.format(lega=LEGA["onefootball"])))
    n = 0
    for mid in ids[:len(nxt) + 4]:
        try:
            m = fonti.parse_of_match(await web_text(fonti.OF_MATCH.format(id=mid)))
        except RuntimeError:
            continue
        if not m:
            continue
        hid, aid = team_by_name(d, m["home"]), team_by_name(d, m["away"])
        e = next((e for e in nxt if str(e["home"]["id"]) == hid and str(e["away"]["id"]) == aid), None)
        x = match_entry(e) if e else None
        if not x or (x.get("lineups") or {}).get("confirmed"):
            continue
        x["lineups"] = {"confirmed": False, "source": "onefootball", "updated": now,
                        "home": of_side(hid, m["lineups"]["home"]), "away": of_side(aid, m["lineups"]["away"])}
        n += 1
    if n:
        VERSION["matches"] += 1
        save_json(MATCH_FILE, MATCHES)
        log(f"Probabili formazioni (OneFootball): {n} partite")
    EXTRA["ofAt"] = now
    save_json(EXTRA_FILE, EXTRA)


async def fantacalcio_step(d, now):
    """Probabili formazioni e indisponibili da fantacalcio.it, nella settimana prima delle partite."""
    nxt = [e for e in d.get("next") or [] if e.get("status") == "notstarted"]
    if not nxt:
        return
    h = min((e["start"] - now) / 3600 for e in nxt)
    if h > 6 * 24 or now - EXTRA.get("fcAt", 0) < (FC_NEAR if h <= 48 else FC_FAR):
        return
    EXTRA["fcAt"] = now - (FC_NEAR if h <= 48 else FC_FAR) + 900   # se va male, si riprova tra un quarto d'ora
    save_json(EXTRA_FILE, EXTRA)
    found = fonti.parse_probabili(await web_text(fonti.FC_PROBABILI))
    n = 0
    for m in found:
        hid, aid = team_by_name(d, m["home"]["team"]), team_by_name(d, m["away"]["team"])
        e = next((e for e in nxt if str(e["home"]["id"]) == hid and str(e["away"]["id"]) == aid), None)
        if not e:
            continue
        x = match_entry(e)
        if (x.get("lineups") or {}).get("confirmed"):
            continue
        x["lineups"] = {"confirmed": False, "source": "fantacalcio", "updated": m.get("updated"),
                        "home": fc_side(hid, m["home"]), "away": fc_side(aid, m["away"])}
        n += 1
    if n:
        VERSION["matches"] += 1
        save_json(MATCH_FILE, MATCHES)
        log(f"Probabili formazioni e indisponibili (fantacalcio.it): {n} partite")
    EXTRA["fcAt"] = STATUS["fcAt"] = now
    save_json(EXTRA_FILE, EXTRA)


def ref_full_name(surname):
    """Cognome dell'arbitro (fantacalcio.it) -> nome completo con cui compare nelle partite ESPN, per collegarlo ai
    suoi cartellini. Se nessuno o più arbitri hanno quel cognome resta il cognome."""
    tk = tokens(surname)
    names = [(x.get("referee") or {}).get("name") for x in MATCHES.values()]
    names += [v.get("ref") for v in (PRIOR.get("refCards") or {}).values()]
    hits = {frozenset(tokens(n)): n for n in names if n and tk and tk < tokens(n)}
    return next(iter(hits.values())) if len(hits) == 1 else surname


async def fc_prior_referees(d, now):
    """Una volta sola, 10 giornate a ogni giro: l'arbitro di ogni partita della scorsa stagione da fantacalcio.it.
    ESPN lo riporta solo in poche partite (30 su 380 nel 2025/26) ma ha tutti i cartellini: insieme danno la
    severità di ogni arbitro su una stagione intera, invece che sulle 1-4 partite di quest'anno."""
    rc = PRIOR.get("refCards") or {}
    y = re.fullmatch(r"(\d\d)/(\d\d)", PRIOR.get("year") or "")
    done = PRIOR.setdefault("refFc", {}).setdefault("rounds", [])
    if not y or not rc or len(done) >= 38 or in_window(d, now):
        return
    season = f"20{y.group(1)}-{y.group(2)}"
    same = lambda a, b: bool(tokens(a) & tokens(b))

    async def page(rnd, mid):
        try:
            return fonti.parse_partita_fc(await web_text(fonti.FC_PARTITA.format(giornata=rnd, stagione=season, id=mid)))
        except RuntimeError:
            return None

    n = 0
    for rnd in [r for r in range(1, 39) if r not in done][:10]:
        first = fonti.parse_id_partita_fc(await web_text(fonti.FC_CALENDARIO.format(giornata=f"{rnd}/{season}")), rnd, season)
        found = []
        if first:   # gli id delle 10 partite della giornata sono consecutivi: si va avanti e indietro finché ci sono
            for step in (1, -1):
                mid = first if step == 1 else first - 1
                while len(found) < 10 and (p := await page(rnd, mid)):
                    found.append(p)
                    mid += step
        for home, away, ref in found:
            x = next((x for x in PRIOR.get("results") or [] if same(home, x["home"]["name"]) and same(away, x["away"]["name"])), None)
            e = rc.get(str((x or {}).get("espn")))
            if ref and e is not None and not e.get("ref"):
                e["ref"] = ref
                n += 1
        if found:   # se la pagina è cambiata e non si trova niente, si riprova al giro dopo
            done.append(rnd)
    save_json(PRIOR_FILE, PRIOR)
    if n:
        log(f"Arbitri della scorsa stagione (fantacalcio.it): {n} partite, giornate fatte {len(done)}/38")


async def fc_referees(d, now):
    """Arbitri designati da fantacalcio.it (pagina di ogni partita): escono 2-3 giorni prima, mentre ESPN li mette
    solo il giorno della partita. Si cercano per le partite dei prossimi 4 giorni che non hanno ancora l'arbitro."""
    todo = [e for e in d.get("next") or [] if e.get("status") == "notstarted" and 0 < e["start"] - now <= 4 * 86400
            and not ((MATCHES.get(str(e["id"])) or {}).get("referee") or {}).get("name") and e.get("round")]
    if not todo or now - EXTRA.get("refAt", 0) < NEWS_EVERY:
        return
    EXTRA["refAt"] = now
    save_json(EXTRA_FILE, EXTRA)
    n = 0
    for rnd in sorted({e["round"] for e in todo}):
        links = fonti.parse_calendario_fc(await web_text(fonti.FC_CALENDARIO.format(giornata=rnd)))
        for e in (e for e in todo if e["round"] == rnd):
            hid, aid = str(e["home"]["id"]), str(e["away"]["id"])
            url = next((u for sl, u in links for i in range(1, sl.count("-") + 1)
                        if team_by_name(d, " ".join(sl.split("-")[:i])) == hid
                        and team_by_name(d, " ".join(sl.split("-")[i:])) == aid), None)
            if not url:
                continue
            ref = fonti.parse_arbitro_fc(await web_text(url))
            if not ref:   # le designazioni escono tutte insieme: se manca in una partita, manca in tutte
                break
            name = ref_full_name(ref)
            match_entry(e)["referee"] = {"name": name}
            n += 1
            log(f"Arbitro designato (fantacalcio.it): {name} per {e['home']['name']} - {e['away']['name']}")
    if n:
        apply_ref_stats(d)
        VERSION["matches"] += 1
        save_json(MATCH_FILE, MATCHES)


async def wiki_en_changes(year):
    """Cambi di allenatore della stagione da Wikipedia in inglese (sezione «Managerial changes»)."""
    base = {"action": "parse", "page": fonti.WIKI_EN_TITLE.format(a=year, b=(year + 1) % 100), "format": "json",
            "formatversion": "2"}
    get = lambda **p: web_text(fonti.WIKI_EN + "?" + urlencode(dict(base, **p)), headers={"User-Agent": WIKI_UA})
    secs = json.loads(await get(prop="sections")).get("parse", {}).get("sections") or []
    sec = next((s["index"] for s in secs if "managerial" in s["line"].lower()), None)
    if not sec:
        return []
    return fonti.parse_cambi_en(json.loads(await get(prop="text", section=sec))["parse"]["text"])


async def wiki_table(year):
    # Wikipedia respinge i finti browser che arrivano dai computer di GitHub: vuole un programma che dica chi è
    if LEGA["dir"]:   # fuori dalla Serie A: la tabella «Personnel and kits» della Wikipedia in inglese
        base = {"action": "parse", "page": fonti.WIKI_EN_TITLE.format(a=year, b=(year + 1) % 100), "format": "json",
                "formatversion": "2"}
        get = lambda **p: web_text(fonti.WIKI_EN + "?" + urlencode(dict(base, **p)), headers={"User-Agent": WIKI_UA})
        secs = json.loads(await get(prop="sections")).get("parse", {}).get("sections") or []
        sec = next((s["index"] for s in secs if "personnel" in s["line"].lower()), None)
        return fonti.parse_personale_en(json.loads(await get(prop="text", section=sec))["parse"]["text"]) if sec else {}
    return fonti.parse_allenatori(await web_text(fonti.WIKI.format(a=year, b=year + 1), headers={"User-Agent": WIKI_UA}))


SCORERS_FILE = CACHE / "marcatori.json"   # classifica marcatori di Wikipedia in inglese, seconda fonte per i gol
SCORERS_EVERY = 6 * 3600


async def wiki_scorers_step(d, now):
    """Classifica marcatori della stagione da Wikipedia in inglese («Top goalscorers»): una seconda fonte per i gol,
    anche dove non ci sono né Understat né Opta (Eredivisie, Portogallo, Turchia, Champions). Ogni 6 ore."""
    if now - EXTRA.get("scorersAt", 0) < SCORERS_EVERY:
        return
    EXTRA["scorersAt"] = now - SCORERS_EVERY + 1800   # se va male, si riprova tra mezz'ora
    save_json(EXTRA_FILE, EXTRA)
    y = season_year(d)
    title = (f"{y}–{(y + 1) % 100:02d} {LEGA.get('wiki_cup') or 'UEFA Champions League'}" if CUP
             else fonti.WIKI_EN_TITLE.format(a=y, b=(y + 1) % 100))
    base = {"action": "parse", "page": title, "format": "json", "formatversion": "2"}
    get = lambda **p: web_text(fonti.WIKI_EN + "?" + urlencode(dict(base, **p)), headers={"User-Agent": WIKI_UA})
    secs = json.loads(await get(prop="sections")).get("parse", {}).get("sections") or []
    sec = next((x["index"] for x in secs if "scorer" in x["line"].lower()), None)
    page = json.loads(await get(prop="text", section=sec))["parse"]["text"] if sec else ""
    rows, upto = fonti.parse_marcatori_en(page), fonti.marcatori_upto(page)
    # la data può stare nella sezione madre («Season statistics»: «As of matches played 22 November 2026» in Serie B),
    # prima della tabella: senza, il confronto usava i gol fino a oggi e segnava «fonti non allineate» a torto
    # (rimedio 11 del 03/12/2026)
    me = next((x for x in secs if x["index"] == sec), None)
    if rows and not upto and me and int(me.get("toclevel") or 1) > 1:
        up = [x for x in secs[:secs.index(me)] if int(x.get("toclevel") or 1) < int(me["toclevel"]) and x.get("index")]
        if up:
            top = json.loads(await get(prop="text", section=up[-1]["index"]))["parse"]["text"]
            upto = fonti.marcatori_upto(top.split("<table", 1)[0])
    save_json(SCORERS_FILE, {"at": now, "page": title, "rows": rows, "upto": list(upto) if upto else None})
    EXTRA["scorersAt"] = now
    save_json(EXTRA_FILE, EXTRA)


SRC_NAMES = {"srcUs": "Understat", "srcOpta": "Opta", "srcFc": "Fantacalcio.it", "srcUefa": "UEFA"}
SRC_KEYS = (("minuti", 45), ("gol", 0), ("assist", 1), ("gialli", 0), ("rossi", 0))   # nome e tolleranza


def sources_compare(d):
    """Seconda fonte per i numeri base dei giocatori: minuti, gol, assist e cartellini dei tabellini ESPN contro
    Understat, Opta, Fantacalcio.it (Serie A), la UEFA (Champions) e la classifica marcatori di Wikipedia. Gol e
    cartellini devono essere uguali, gli assist entro 1 (le fonti li contano in modo diverso), i minuti entro 45.
    Chi ha giocato nelle ultime 36 ore non si confronta: Opta e Wikipedia si aggiornano dopo.
    -> {"at", "sources": [{"src", "n" (giocatori confrontati), "same", "nDiff", "diff": [...]}]}"""
    now = time.time()
    recent = set()
    for e in d.get("played") or []:
        if now - e["start"] < 36 * 3600:
            for pid in (((MATCHES.get(str(e["id"])) or {}).get("box") or {}).get("players") or {}):
                if REG["espn"].get(str(pid)) is not None:
                    recent.add(str(REG["espn"][str(pid)]))
    uefa = uefa_players(d) if CUP else {}
    players = [p for p in d.get("players") or [] if p.get("minutesEspn") is not None and str(p["id"]) not in recent]
    out = []
    for key, name in SRC_NAMES.items():
        if key == "srcUs" and SHOT_XG:   # lì i dati «Understat» li fa l'app con ESPN: non sono un'altra fonte
            continue
        n = same = 0
        diff = []
        for p in players:
            u = uefa.get(str(p["id"])) if key == "srcUefa" else None
            other = [u.get("min"), u.get("g"), u.get("a"), None, None] if u else p.get(key)
            if not other:
                continue
            espn = [p.get("minutesEspn"), p.get("goalsEspn"), p.get("assistsEspn"), p.get("yellowCardsEspn"), p.get("redCardsEspn")]
            bad = [[lab, espn[i], other[i]] for i, (lab, tol) in enumerate(SRC_KEYS)
                   if espn[i] is not None and other[i] is not None and abs(espn[i] - other[i]) > tol]
            n += 1
            if bad:
                diff.append({"id": p["id"], "name": p.get("name"), "team": str(p.get("teamId")), "d": bad})
            else:
                same += 1
        if n:
            out.append({"src": name, "n": n, "same": same, "nDiff": len(diff), "diff": diff[:40]})
    # classifica marcatori di Wikipedia: solo i gol, solo chi c'è in classifica. Se Wikipedia dice fino a che giorno è
    # aggiornata, i gol di ESPN si contano fino a quel giorno, dai tabellini delle partite
    wk = load_json(SCORERS_FILE, {}) or {}
    byid = {str(p["id"]): p for p in players}
    upto = wk.get("upto")
    g_upto = None
    if upto:
        end = datetime(*upto, tzinfo=timezone.utc).timestamp() + 86400 + 6 * 3600   # tutto quel giorno, in Europa
        g_upto = collections.Counter()
        for e in d.get("played") or []:
            if e["start"] < end:
                for pid, x in (((MATCHES.get(str(e["id"])) or {}).get("box") or {}).get("players") or {}).items():
                    if x.get("goals") and REG["espn"].get(str(pid)) is not None:
                        g_upto[str(REG["espn"][str(pid)])] += x["goals"]
    n = same = 0
    diff = []
    for name, club, goals in wk.get("rows") or []:
        tid = team_by_name(d, club)
        cid = reg_find(name, [tid]) if tid else None
        p = byid.get(str(cid)) if cid else None
        if not p:
            continue
        n += 1
        mine = g_upto.get(str(p["id"]), 0) if g_upto is not None else (p.get("goalsEspn") or 0)
        if mine != goals:
            diff.append({"id": p["id"], "name": p.get("name"), "team": str(p.get("teamId")), "d": [["gol", mine, goals]]})
        else:
            same += 1
    if n:
        out.append({"src": "Wikipedia (marcatori)", "n": n, "same": same, "nDiff": len(diff), "diff": diff[:40]})
    return {"at": now, "sources": out, "recent": len(recent)}


async def wiki_coaches(d, now):
    """Allenatori da Wikipedia, con le giornate in panchina (anche quelli della scorsa stagione)."""
    if now - EXTRA.get("wikiAt", 0) < WIKI_EVERY and EXTRA.get("wikiCur"):
        return
    EXTRA["wikiAt"] = now - WIKI_EVERY + 900   # se va male, si riprova tra un quarto d'ora
    save_json(EXTRA_FILE, EXTRA)
    y = 2000 + int(str((d.get("season") or {}).get("year") or "26/27")[:2])
    cur = await wiki_table(y)
    prev = EXTRA.get("wikiPrev")
    if not prev or not all(isinstance(v, list) for v in prev.values()):
        prev = EXTRA["wikiPrev"] = await wiki_table(y - 1)
    try:
        EXTRA["wikiEn"] = await wiki_en_changes(y)
        STATUS.pop("err_Wikipedia inglese", None)
    except Exception as e:
        STATUS["err_Wikipedia inglese"] = errtxt(e)[:200]
        log(f"Errore Wikipedia inglese: {errtxt(e)}")
    en = EXTRA.get("wikiEn") or []
    n = 0
    now_of = {}
    for team, ten in cur.items():
        tid = team_by_name(d, team)
        if not tid or not ten:
            continue
        # vince la Wikipedia che sa del cambio più recente; se è andato via e non c'è ancora il successore,
        # la panchina resta "da nominare"
        now_of[team] = (tid,) + tuple(fonti.allenatore_attuale(ten, [c for c in en if team_by_name(d, c["team"]) == tid]))
    # lo stesso allenatore in due squadre (Süper Lig, 03/12/2026: Emre Belözoğlu al Fenerbahçe e al Kasımpaşa nella
    # tabella di Wikipedia): resta solo nella squadra in cui la tabella dei cambi lo dà come ultimo arrivato; nelle
    # altre (o in tutte, se i cambi non lo dicono) la panchina è da nominare, invece di un nome sbagliato
    orig = dict(now_of)
    for team, (tid, coach, left) in orig.items():
        same = [t for t, v in orig.items() if v[1] and coach and tokens(v[1]) == tokens(coach)]
        if len(same) < 2:
            continue
        last = {t: next((c for c in reversed(en) if team_by_name(d, c["team"]) == orig[t][0]), None) for t in same}
        keep = [t for t in same if last[t] and last[t].get("in") and fonti.stesso(last[t]["in"], coach)]
        if team not in keep[:1] or len(keep) > 1:
            log(f"{team}: {coach} risulta allenatore anche di {', '.join(t for t in same if t != team)}: da nominare")
            now_of[team] = (tid, None, None)
    for team, (tid, coach, left) in now_of.items():
        before = next((v[-1]["name"] for k, v in sorted(prev.items(), key=lambda x: x[0] != team) if v and tokens(k) & tokens(team)), None)
        c = COACHES.setdefault(tid, {})
        old = (c.get("wiki") or {}).get("name")
        if left and old:
            log(f"{team}: {left['name']} ha lasciato la panchina, nuovo allenatore non ancora annunciato")
        elif coach and old and tokens(old) != tokens(coach):
            log(f"Cambio di allenatore ({team}): {coach} al posto di {old}")
        c["wiki"] = {"name": coach, "new": (tokens(before) != tokens(coach)) if before and coach else None, "left": left}
        c["manager"] = {"id": None, "name": coach} if coach else None
        n += 1
    if n:
        EXTRA["wikiCur"] = cur
        save_json(COACH_FILE, COACHES)
        VERSION["coaches"] += 1
        EXTRA["wikiAt"] = now
        save_json(EXTRA_FILE, EXTRA)


def same_ref(a, b):
    """Stesso arbitro: il nome più corto sta nell'altro, con le parole di seguito e nello stesso ordine (fantacalcio.it
    dà solo il cognome, ESPN nome e cognome). Con le sole parole in comune «Di Marco» risultava uguale a «Marco Di
    Bello» (corretto il 23/10/2026)."""
    sa, sb = tok_seq(a), tok_seq(b)
    if not sa or not sb:
        return False
    short, long_ = sorted((sa, sb), key=len)
    return any(long_[i:i + len(short)] == short for i in range(len(long_) - len(short) + 1))


REF_OTHER = {"at": 0, "rows": []}


def other_ref_rows():
    """In coppa: arbitro e cartellini delle partite dei campionati che l'app segue (questa stagione e la scorsa), con la
    media di gialli di quel campionato in quella stagione. Gli arbitri della Champions dirigono soprattutto lì: con le
    sole partite di coppa ne avrebbero una o due. Si rilegge ogni 6 ore (anche su GitHub ci sono i dati di tutte le
    leghe: la Champions si aggiorna per ultima)."""
    if time.time() - REF_OTHER["at"] < 6 * 3600:
        return REF_OTHER["rows"]
    rows = []
    for k, L in LEGHE.items():
        if k == LEGA_KEY or L.get("cup") or L.get("div") == 2:
            continue
        base = (DATA_BASE / L["dir"] if L["dir"] else DATA_BASE) / "cache"
        cur = [((x.get("referee") or {}).get("name"), x.get("cards")) for x in (load_json(base / "matches.json", {}) or {}).values()]
        prev = [(v.get("ref"), v.get("cards")) for v in ((load_json(base / "prior.json", {}) or {}).get("refCards") or {}).values()]
        for season, items in (("cur", cur), ("prev", prev)):
            items = [(n, c) for n, c in items if n and c]
            if items:
                avg = sum(c["y"] for _, c in items) / len(items)
                rows += [(n, c, season, avg, L["name"]) for n, c in items]
    REF_OTHER.update(at=time.time(), rows=rows)
    return rows


def ref_stats(name, teams=None):
    """Statistiche di un arbitro dalle partite di questa stagione e della scorsa: cartellini da ESPN, arbitro da ESPN
    o, per la scorsa stagione, da fantacalcio.it. In coppa anche le sue partite nei campionati che l'app segue
    (other_ref_rows): il termine di paragone (base) è allora la media di gialli dei campionati di ogni sua partita,
    così un arbitro della Liga non sembra severo solo perché in Liga i gialli sono di più. Con i risultati delle sue
    partite (ref_results; teams: le due squadre della partita che arbitra)."""
    g = y = r = 0
    rows = [((x.get("referee") or {}).get("name"), x.get("cards"), "cur") for x in MATCHES.values()]
    rows += [(v.get("ref"), v.get("cards"), "prev") for v in (PRIOR.get("refCards") or {}).values()]
    # termine di paragone: i gialli a partita di tutte le partite da cui vengono i dati degli arbitri (scorsa stagione e
    # questa). Con la media di quest'anno sembravano tutti severi: la stagione scorsa ne aveva di più (3,59 contro 3,22)
    cards = [c["y"] for _, c, _ in rows if c]
    own = sum(cards) / len(cards) if cards else None
    rows = [(rn, c, season, own, None) for rn, c, season in rows]
    if CUP:
        rows += other_ref_rows()
    split = {"prev": [0, 0], "cur": [0, 0]}   # [partite, gialli] della scorsa stagione e di questa
    bsum, dom = 0.0, collections.Counter()
    for rn, c, season, avg, lg in rows:
        if rn and c and same_ref(rn, name) and avg:
            g, y, r = g + 1, y + c["y"], r + c["r"]
            bsum += avg
            split[season][0] += 1
            split[season][1] += c["y"]
            if lg:
                dom[lg] += 1
    base = round(bsum / g, 3) if g else None
    res = ref_results(name, teams)
    return {"name": name, "yellow": y, "red": r, "yellowRed": 0, "games": g, "source": "espn", "base": base,
            "seasons": split, **({"dom": dict(dom)} if dom else {}), **res} if g else dict({"name": name}, **res)


def ref_results(name, teams=None):
    """Risultati delle partite dell'arbitro in questa competizione, stagione in corso e scorsa (per le chicche):
    {"res": {"n", "h", "d", "a", "base": quote di vittorie in casa, pareggi e vittorie fuori di tutte le partite con
    l'arbitro noto}, "tm": {squadra: [vittorie, pareggi, sconfitte]} delle squadre teams}."""
    played = {str(e["id"]): e for e in (STATE.get("data") or {}).get("played") or [] if e.get("hs") is not None}
    prior = {str(e.get("espn")): e for e in PRIOR.get("results") or [] if e.get("hs") is not None and e.get("espn")}
    rows = [((x.get("referee") or {}).get("name"), played.get(eid)) for eid, x in MATCHES.items()]
    rows += [(v.get("ref"), prior.get(str(k))) for k, v in (PRIOR.get("refCards") or {}).items()]
    rows = [(rn, e) for rn, e in rows if rn and e]
    if not rows:
        return {}
    out = lambda e: "h" if e["hs"] > e["as"] else "a" if e["as"] > e["hs"] else "d"
    pool = collections.Counter(out(e) for _, e in rows)
    mine = [e for rn, e in rows if same_ref(rn, name)]
    c = collections.Counter(out(e) for e in mine)
    tm = {}
    for e in mine:
        for side, k in (("home", "h"), ("away", "a")):
            tid = str(e[side]["id"])
            if teams is None or tid in teams:
                r = tm.setdefault(tid, [0, 0, 0])
                r[0 if out(e) == k else 1 if out(e) == "d" else 2] += 1
    return {"res": {"n": len(mine), "h": c["h"], "d": c["d"], "a": c["a"],
                    "base": [round(pool[k] / len(rows), 3) for k in ("h", "d", "a")]}, "tm": tm} if mine else {}


# sezione «Arbitri»: sotto queste partite (stagione in corso e scorsa insieme) la severità di un arbitro non si mostra
# (rimedio 11 del 03/12/2026). I gialli di una partita variano di circa 2 da una partita all'altra: con 10 partite l'errore
# della media è circa 0,65 gialli, quanto la differenza tipica tra un arbitro e l'altro (0,63 in Serie A, arbitri con almeno
# 10 partite). Con meno partite il numero direbbe più il caso che l'arbitro
REF_MIN = 10


def referees_table(d):
    """Sezione «Arbitri» (02/12/2026): ogni arbitro con le sue partite in questa competizione, stagione in corso e
    scorsa, le ultime partite con il loro arbitro e le designazioni note per le prossime. Cartellini, falli e rigori
    dai tabellini ESPN; arbitro da ESPN o, per la scorsa stagione, da fantacalcio.it (same_ref unisce cognome e nome
    completo; un cognome che può essere di due arbitri resta per conto suo). None se non c'è nessuna partita."""
    played = {str(e["id"]): e for e in d.get("played") or [] if e.get("hs") is not None}
    prior = {str(e.get("espn")): e for e in PRIOR.get("results") or [] if e.get("hs") is not None and e.get("espn")}
    rows = []   # (arbitro, cartellini, partita, tabellino, stagione)
    for eid, x in MATCHES.items():
        e, name = played.get(str(eid)), (x.get("referee") or {}).get("name")
        if e and name and x.get("cards"):
            rows.append((name, x["cards"], e, x.get("box") or {}, "cur"))
    for k, v in (PRIOR.get("refCards") or {}).items():
        e = prior.get(str(k))
        if e and v.get("ref") and v.get("cards"):
            rows.append((v["ref"], v["cards"], e, v.get("box") or {}, "prev"))
    if not rows:
        return None
    groups = []   # [nome (il più lungo), righe]

    def group_of(name):
        seq = tok_seq(name)
        same = [g for g in groups if tok_seq(g[0]) == seq]
        hits = same or [g for g in groups if same_ref(g[0], name)]
        return hits[0] if len(hits) == 1 else None
    for row in sorted(rows, key=lambda r: -len(tok_seq(r[0]))):
        g = group_of(row[0])
        if g:
            g[1].append(row)
        else:
            groups.append([row[0], [row]])

    def both(b, k):
        h, a = (b.get("home") or {}).get(k), (b.get("away") or {}).get(k)
        return None if h is None or a is None else h + a
    refs = []
    for name, rs in groups:
        fouls = [v for v in (both(b, "fouls") for _, _, _, b, _ in rs) if v is not None]
        pens = [v for v in (both(b, "penalties") for _, _, _, b, _ in rs) if v is not None]
        res = collections.Counter("h" if e["hs"] > e["as"] else "a" if e["as"] > e["hs"] else "d" for _, _, e, _, _ in rs)
        refs.append({"name": name, "g": len(rs), "cur": sum(1 for r in rs if r[4] == "cur"), "y": sum(c["y"] for _, c, _, _, _ in rs),
                     "r": sum(c["r"] for _, c, _, _, _ in rs), "gol": sum(e["hs"] + e["as"] for _, _, e, _, _ in rs),
                     "h": res["h"], "d": res["d"], "a": res["a"],
                     "fouls": round(sum(fouls) / len(fouls), 2) if fouls else None,
                     "pens": round(sum(pens) / len(pens), 3) if pens else None})
    refs.sort(key=lambda r: (-r["g"], r["name"]))
    n = len(rows)
    fouls = [v for v in (both(b, "fouls") for _, _, _, b, _ in rows) if v is not None]
    pens = [v for v in (both(b, "penalties") for _, _, _, b, _ in rows) if v is not None]
    name_of = lambda nm: (group_of(nm) or [nm])[0] if nm else None
    recent = sorted((r for r in rows if r[4] == "cur"), key=lambda r: -r[2]["start"])[:12]
    soon = sorted((e for e in d.get("next") or [] if e.get("status") == "notstarted"), key=lambda e: e["start"])
    soon = [e for e in soon if e["start"] - soon[0]["start"] < 8 * 86400][:12]
    # «noti» partite giocate di quest'anno con l'arbitro (e i cartellini) su «tot»: ESPN lo dà solo in una parte delle
    # partite (Premier 50 su 129): la pagina dice «N partite su M». «min»: REF_MIN
    return {"n": n, "cur": sum(1 for r in rows if r[4] == "cur"), "prevYear": PRIOR.get("year"),
            "noti": sum(1 for r in rows if r[4] == "cur"), "tot": len(played), "min": REF_MIN,
            "avg": {"y": round(sum(r[1]["y"] for r in rows) / n, 3), "r": round(sum(r[1]["r"] for r in rows) / n, 3),
                    "gol": round(sum(r[2]["hs"] + r[2]["as"] for r in rows) / n, 3),
                    "fouls": round(sum(fouls) / len(fouls), 2) if fouls else None,
                    "pens": round(sum(pens) / len(pens), 3) if pens else None},
            "refs": refs,
            "recent": [{"id": e["id"], "start": e["start"], "home": str(e["home"]["id"]), "away": str(e["away"]["id"]), "hs": e["hs"],
                        "as": e["as"], "ref": name_of(nm), "y": c["y"], "r": c["r"]} for nm, c, e, _, _ in recent],
            "next": [{"id": e["id"], "start": e["start"], "home": str(e["home"]["id"]), "away": str(e["away"]["id"]),
                      "ref": name_of(((MATCHES.get(str(e["id"])) or {}).get("referee") or {}).get("name"))} for e in soon]}


def apply_ref_stats(d):
    for e in (d.get("next") or []) + (d.get("live") or []):
        x = MATCHES.get(str(e["id"])) or {}
        ref = x.get("referee") or {}
        if ref.get("name") and (not ref.get("games") or ref.get("source") == "espn"):
            new = ref_stats(ref["name"], (str(e["home"]["id"]), str(e["away"]["id"])))
            if new != ref:
                x["referee"] = new
                VERSION["matches"] += 1


async def espn_prematch(d, now, limit):
    """Nei 3 giorni prima: precedenti tra le squadre e arbitro designato, dal riepilogo ESPN."""
    done = 0
    for e in d.get("next") or []:
        if done >= limit:
            break
        x = MATCHES.get(str(e["id"])) or {}
        h = (e["start"] - now) / 3600
        odds_old = now - ((x.get("odds") or {}).get("at") or 0) > 3 * 3600
        if (e.get("status") != "notstarted" or not e.get("espn") or not 1.5 < h <= 72
                or now - x.get("preAt", 0) < PRE_EVERY
                or (x.get("h2h") and (x.get("referee") or {}).get("name") and not odds_old)):
            continue
        j = await espn_get(ESPN_SITE + "/summary", event=e["espn"])
        x = match_entry(e)
        x["preAt"] = now
        keep_odds(x, e, j)
        done += 1
        games = fonti.espn_h2h(j)
        if games and not x.get("h2h"):
            ids = ESPNMAP.get("teams") or {}
            home, away = str(e["home"]["id"]), str(e["away"]["id"])
            w = {"home": 0, "draws": 0, "away": 0}
            for eh, ea, gh, ga in games:
                win = eh if gh > ga else ea if ga > gh else None
                w["draws" if win is None else "home" if str(ids.get(win)) == home else "away"] += 1
            x["h2h"] = {"team": w, "manager": None, "games": len(games), "source": "espn"}
        ref = fonti.espn_referee(j)
        if ref and tokens((x.get("referee") or {}).get("name")) != tokens(ref):
            x["referee"] = {"name": ref}
            log(f"Arbitro designato (ESPN): {ref} per {e['home']['name']} - {e['away']['name']}")
    return done


async def prior_ref_step(limit, skip=None):
    """Arbitro e cartellini delle partite della scorsa stagione (una volta sola, poco alla volta). Una partita che non
    risponde si salta (skip) e si riprova più tardi: un solo riepilogo lento non deve fermare tutto. -> scaricate."""
    rc = PRIOR.setdefault("refCards", {})
    skip = skip if skip is not None else set()
    todo = [x["espn"] for x in PRIOR.get("results") or []
            if x.get("espn") and "box" not in rc.get(str(x["espn"]), {}) and str(x["espn"]) not in skip][:limit]
    n = 0
    for eid in todo:
        try:
            j = await espn_get(ESPN_SITE + "/summary", event=eid)
        except Exception as e:
            skip.add(str(eid))
            log(f"Riepilogo ESPN {eid} della stagione scorsa non scaricato ({errtxt(e)}): si riprova più tardi")
            continue
        rc[str(eid)] = {"ref": fonti.espn_referee(j), "cards": fonti.espn_cards(j), "roles": match_roles(j) or {},
                        "box": statistiche.box_from_summary(j) or {}}
        if ESPN_XG:   # tiri della cronaca (con gli xG dalla posizione), per gli xG della stagione scorsa
            rc[str(eid)]["shots"] = {s: [x[:8] for x in v] for s, v in letture.us_like(letture.parse_espn(j)["ev"]).items()}
        n += 1
    if n:
        save_json(PRIOR_FILE, PRIOR)
    return n


def prior_ref_pending():
    rc = PRIOR.get("refCards") or {}
    return PRIOR.get("resultsDone") and any(x.get("espn") and "box" not in rc.get(str(x["espn"]), {})
                                            for x in PRIOR.get("results") or [])


def role_rows(d):
    """Gol e assist per ruolo di ogni squadra in ogni partita, con l'allenatore che era in panchina
    (giornate da Wikipedia): servono a capire quali ruoli valorizza ogni allenatore."""
    rows = []
    cur, prev = EXTRA.get("wikiCur") or {}, EXTRA.get("wikiPrev") or {}
    ten_of = lambda table, name: next((v for k, v in table.items() if isinstance(v, list) and tokens(k) & tokens(name)), None)
    names = {str(r["team"]["id"]): r["team"]["name"] for r in d["standings"]["total"]}
    for e in d.get("played") or []:
        ro = (MATCHES.get(str(e["id"])) or {}).get("roles")
        for side in ("home", "away"):
            if ro and ro.get(side):
                tid = str(e[side]["id"])
                coach = fonti.coach_at(ten_of(cur, names.get(tid, "")), e.get("round"))
                gf, ga = (e.get("hs"), e.get("as")) if side == "home" else (e.get("as"), e.get("hs"))
                rows.append(dict(ro[side], coach=coach, team=names.get(tid), season="cur", gf=gf, ga=ga, start=e["start"]))
    pnames = {str(r["team"]["id"]): r["team"]["name"] for r in (PRIOR.get("standings") or {}).get("total") or []}
    rc, count = PRIOR.get("refCards") or {}, {}
    for x in sorted(PRIOR.get("results") or [], key=lambda x: x["start"]):
        ro = (rc.get(str(x.get("espn"))) or {}).get("roles")
        for side in ("home", "away"):
            tid = str(x[side]["id"])
            count[tid] = count.get(tid, 0) + 1   # la n-esima partita della squadra: la giornata (quasi sempre)
            if ro and ro.get(side):
                name = pnames.get(tid) or x[side].get("name", "")
                gf, ga = (x.get("hs"), x.get("as")) if side == "home" else (x.get("as"), x.get("hs"))
                rows.append(dict(ro[side], coach=fonti.coach_at(ten_of(prev, name), count[tid]), team=name, season="prior",
                                 gf=gf, ga=ga, start=x["start"]))
    return rows


# ---------- statistiche di squadre e giocatori (ESPN, Understat, Fantacalcio.it) ----------

def season_year(d):
    return 2000 + int(str((d.get("season") or {}).get("year") or "26/27")[:2])


def us_file(year):
    return CACHE / f"understat-{year}.json"


def us_json(body):
    """Risposta di Understat -> dati. Quando è in manutenzione (dal 02/11/2026) risponde 200 con una pagina HTML
    («We will come back soon»): va detto chiaro, non «Expecting value»."""
    body = (body or "").lstrip()
    if not body.startswith(("{", "[")):
        raise RuntimeError("Understat non dà dati (pagina di manutenzione)" if "<html" in body[:300].lower() else
                           "Understat non dà dati (risposta vuota)" if not body else "Understat: risposta non valida")
    return json.loads(body)


async def us_get(year):
    headers = {"X-Requested-With": "XMLHttpRequest", "Referer": statistiche.UNDERSTAT_REF.format(year=year)}
    async with HTTP["web"].get(statistiche.UNDERSTAT.format(year=year), headers=headers,
                               timeout=aiohttp.ClientTimeout(total=40)) as r:
        if r.status != 200:
            raise RuntimeError(f"Understat HTTP {r.status}")
        return us_json(await r.text())


US_MATCH = "https://understat.com/getMatchData/{id}"


def us_time(x):
    try:
        return datetime.strptime(x, "%Y-%m-%d %H:%M:%S").replace(tzinfo=timezone.utc).timestamp()
    except (TypeError, ValueError):
        return None


def us_match_id(d, e, dates):
    """Partita di Understat che corrisponde a una partita giocata: stesse squadre, stesso giorno (orari in UTC)."""
    h, a = str(e["home"]["id"]), str(e["away"]["id"])
    for x in dates:
        t = us_time(x.get("datetime"))
        if not x.get("isResult") or t is None or abs(t - e["start"]) > 36 * 3600:
            continue
        if team_by_name(d, (x.get("h") or {}).get("title")) == h and team_by_name(d, (x.get("a") or {}).get("title")) == a:
            return x["id"]
    return None


def us_ppda(d, u, e):
    """Pressing (PPDA: passaggi concessi per ogni intervento difensivo) e passaggi vicino all'area (deep) delle due
    squadre in quella partita, da Understat."""
    out = {}
    for t in (u.get("teams") or {}).values():
        tid = team_by_name(d, t.get("title"))
        side = "home" if tid == str(e["home"]["id"]) else "away" if tid == str(e["away"]["id"]) else None
        for x in (t.get("history") or []) if side else []:
            ts = us_time(x.get("date"))
            if ts is not None and abs(ts - e["start"]) <= 36 * 3600 and x.get("h_a") == side[0]:
                pp = x.get("ppda") or {}
                out[side] = {"ppda": round(pp.get("att", 0) / max(1, pp.get("def") or 1), 2), "deep": x.get("deep")}
    return out


def us_rosters(j):
    """Formazioni di una partita su Understat: {"home"/"away": [[id Understat, minuti, gol, assist, gialli, rossi]]}."""
    num = lambda v: int(float(v or 0))
    return {side: [[str(r.get("player_id")), num(r.get("time")), num(r.get("goals")), num(r.get("assists")),
                    num(r.get("yellow_card")), num(r.get("red_card"))]
                   for r in ((j.get("rosters") or {}).get(k) or {}).values() if num(r.get("time")) > 0]
            for k, side in (("h", "home"), ("a", "away"))}


def us_links_by_minutes(d):
    """Understat -> anagrafica senza guardare i nomi: per ogni giocatore di Understat, il giocatore ESPN della stessa
    squadra con gli stessi minuti partita per partita (le due fonti differiscono di 1-3 minuti di recupero), e quando
    i minuti non bastano (due difensori sempre in campo 90') con gol e cartellini; il nome solo come spareggio. Un
    giocatore che gioca quando l'altro non c'è non è lui. -> {id Understat: id dell'anagrafica}, solo i casi sicuri."""
    apps, team_games, espn = {}, {}, {}
    for e in d.get("played") or []:
        x = MATCHES.get(str(e["id"])) or {}
        usr, box = x.get("usr"), (x.get("box") or {}).get("players") or {}
        if not usr or not box:
            continue
        for side in ("home", "away"):
            key = (str(e["id"]), side)
            team_games.setdefault(str(e[side]["id"]), []).append(key)
            espn[key] = {str(pid): p for pid, p in box.items() if p.get("side") == side and (p.get("min") or 0) > 0}
            for r in usr.get(side) or []:
                apps.setdefault(r[0], []).append((key, str(e[side]["id"]), r))
    names = {str(u.get("usId")): u.get("name") for u in (statistiche.understat_parse(load_json(us_file(season_year(d)), {})) or {}).get("players") or []}
    out = {}
    for uid, rows in apps.items():
        teams = {t for _, t, _ in rows}
        mine = {k for k, _, _ in rows}
        if len(rows) < 3:   # con una o due partite basta una coincidenza di minuti (14/10: Schuster preso per Schade)
            continue
        score, agree = {}, {}
        for pid in {pid for key, _, _ in rows for pid in espn[key]}:
            sc, ag = 0.0, 0
            for key, _, r in rows:
                p = espn[key].get(pid)
                if not p:   # non ha giocato quando il giocatore di Understat c'era
                    sc -= 2.0
                    continue
                dm = abs((p.get("min") or 0) - r[1])
                same = (p.get("goals") or 0) == r[2] and (p.get("yc") or 0) == r[4] and (p.get("rc") or 0) == r[5]
                if dm <= 4:
                    ag += 1
                sc += (1.25 if same else .25) if dm <= 4 else -2.0 if dm > 10 else 0.0
            for t in teams:   # ha giocato quando il giocatore di Understat non c'era
                sc -= 2.0 * sum(1 for key in team_games.get(t, []) if key not in mine and pid in espn.get(key, {}))
            score[pid], agree[pid] = sc, ag
        ranked = sorted(score.items(), key=lambda kv: -kv[1])
        if not ranked or ranked[0][1] < 3.0 or agree[ranked[0][0]] < 3:
            continue
        top = [pid for pid, sc in ranked if sc > ranked[0][1] - 2.0]
        if len(top) > 1:   # stesse partite e stessi minuti: decide il nome
            fit = sorted(((reg_score(names.get(uid) or "", REG["info"].get(REG["espn"].get(pid) or "", {})), pid) for pid in top), reverse=True)
            if fit[0][0] < 4.0 or fit[0][0] == fit[1][0]:
                continue
            best = fit[0][1]
        else:
            best = top[0]
        cid = REG["espn"].get(best)
        if cid is not None:
            out[uid] = cid
    return out


async def us_matches_step(d, now):
    """Tiri di ogni partita finita da Understat (xG, situazione, ultima azione prima del tiro) e pressing della partita:
    servono alle letture. Una volta per partita, quando Understat l'ha già elaborata."""
    if not LEGA["understat"]:   # coppa o campionato che Understat non copre: le letture usano i tiri della cronaca
        return
    u = load_json(us_file(season_year(d)), {}) or {}
    dates = u.get("dates") or []
    # anche le partite scaricate con una versione vecchia (senza le coordinate dei tiri)
    # (e quelle senza le formazioni di Understat, che servono a collegare i giocatori con i minuti: us_links_by_minutes)
    todo = sorted((e for e in d.get("played") or [] if e.get("status") == "finished" and e.get("hs") is not None
                   and ((MATCHES.get(str(e["id"])) or {}).get("usv") != letture.US_VERSION
                        or "usr" not in (MATCHES.get(str(e["id"])) or {}))), key=lambda e: -e["start"])
    n, left = 0, 0
    for e in todo:
        uid = us_match_id(d, e, dates)
        if not uid:
            continue
        if n >= (3 if in_window(d, now) else 12):
            left += 1
            continue
        headers = {"X-Requested-With": "XMLHttpRequest", "Referer": f"https://understat.com/match/{uid}"}
        async with HTTP["web"].get(US_MATCH.format(id=uid), headers=headers, timeout=aiohttp.ClientTimeout(total=30)) as r:
            if r.status != 200:
                raise RuntimeError(f"Understat (partita) HTTP {r.status}")
            j = us_json(await r.text())
        x = match_entry(e)
        x.pop("usDup", None)
        x.update(us=letture.parse_understat(j), usId=uid, ppda=us_ppda(d, u, e), usv=letture.US_VERSION, usr=us_rosters(j))
        n += 1
    STATUS["_usPending"] = left   # altre partite pronte su Understat: il prossimo giro arriva presto
    if n:
        VERSION["matches"] += 1
        save_json(MATCH_FILE, MATCHES)
        log(f"Tiri di Understat scaricati per {n} partite" + (f", ne mancano {left}" if left else ""))


def opta_at():
    """Quando sono stati scaricati i dati Opta della lega (epoch), o None se la lega non ha Opta o il file non c'è."""
    if not LEGA.get("opta"):
        return None
    return (load_json(OPTA_FILE, {}) or {}).get("at")


async def opta_step(d, now):
    """Statistiche Opta della stagione da Opta Analyst (il sito di Opta): xG, xA, chance create, contrasti, intercetti,
    palloni recuperati, duelli, conduzioni progressive, gol evitati dai portieri. Ogni 6 ore.
    Opta fermo in Serie A dal 06/11 e in Premier dal 03/11/2026 (rimedio 5 del 03/12/2026): Opta Analyst (dietro
    Cloudflare) rispondeva «HTTP 403» a una parte delle richieste del Mac (Champions alle 08:15 del 03/12, nello stesso
    secondo in cui la Premier riceveva 200), e l'errore spariva dagli avvisi al giro dopo. Le 14 leghe partono insieme e
    i loro giri vanno quasi in parallelo: le 6 leghe con Opta chiedevano nello stesso momento, e chi falliva riprovava
    dopo esattamente 30 minuti insieme alle altre fallite, sempre di nuovo appaiate. Ora: meno richieste (il codice
    della stagione si tiene e la pagina si rilegge solo se non serve più), un ritardo diverso per ogni lega prima della
    richiesta, nuovo tentativo tra 30 e 50 minuti a caso, prossimo giro tra 5 ore e mezza e 6, e l'errore resta negli
    avvisi finché i dati Opta hanno più di due giorni (optaErr in fonti.json)."""
    # da GitHub Opta Analyst risponde 403 (blocca i computer dei centri dati): lì si usano i dati Opta del Mac, se ci sono
    if CLOUD or not LEGA.get("opta"):
        return
    if now - EXTRA.get("optaAt", 0) < OPTA_EVERY:
        err, at = EXTRA.get("optaErr"), opta_at()
        if err and (not at or now - at > 2 * 86400):   # dati fermi: l'ultimo errore resta visibile
            raise RuntimeError(f"{err['msg']} (ultimo tentativo alle {time.strftime('%H:%M', time.localtime(err['at']))}; "
                               + (f"dati Opta del {time.strftime('%d/%m', time.localtime(at))})" if at else "nessun dato Opta)"))
        return
    EXTRA["optaAt"] = now - OPTA_EVERY + 1800 + random.uniform(0, 1200)   # se va male, si riprova tra 30-50 minuti
    save_json(EXTRA_FILE, EXTRA)
    opta_keys = sorted(k for k, v in LEGHE.items() if v.get("opta"))
    await asyncio.sleep(12 * opta_keys.index(LEGA_KEY) if LEGA_KEY in opta_keys else 0)   # le leghe non chiedono insieme
    try:
        players, tmcl = None, EXTRA.get("optaTmcl")
        if tmcl:   # codice della stagione già noto: una richiesta sola
            try:
                players = fonti.parse_opta_players(json.loads(await web_text(fonti.OPTA_STATS.format(tmcl=tmcl))))
            except RuntimeError as e:
                if "HTTP 403" in str(e):
                    raise
                players = None
            if players is not None and len(players) < 200:
                players = None   # stagione nuova o codice cambiato: si rilegge la pagina
        if players is None:
            tmcl = fonti.parse_opta_tmcl(await web_text(fonti.OPTA_PAGE.format(lega=LEGA["opta"])))
            if not tmcl:
                raise RuntimeError("codice Opta della stagione non trovato")
            players = fonti.parse_opta_players(json.loads(await web_text(fonti.OPTA_STATS.format(tmcl=tmcl))))
        if len(players) < 200:
            raise RuntimeError(f"solo {len(players)} giocatori")
    except Exception as e:
        EXTRA["optaErr"] = {"at": now, "msg": "Opta Analyst: " + errtxt(e)[:150]}
        save_json(EXTRA_FILE, EXTRA)
        raise
    save_json(OPTA_FILE, {"at": time.time(), "tmcl": tmcl, "players": players})
    EXTRA.update(optaAt=now - random.uniform(0, 1800), optaTmcl=tmcl)   # prossimo giro tra 5 ore e mezza e 6
    EXTRA.pop("optaErr", None)
    save_json(EXTRA_FILE, EXTRA)
    log(f"Statistiche Opta (Opta Analyst): {len(players)} giocatori")
    # il sito si aggiorna su GitHub, dove Opta Analyst non risponde: i dati li porta il Mac, in un ramo a parte
    remote = (load_json(DATA_BASE / "sito.json", {}) or {}).get("remote")
    if remote:
        branch = "opta" + (f"-{LEGA['dir']}" if LEGA["dir"] else "")
        for attempt in range(3):   # GitHub a volte rifiuta un push senza motivo («failed»): si riprova
            ok, out = await asyncio.to_thread(sito.pubblica_file, remote, branch, {"opta.json": OPTA_FILE},
                                              f"Statistiche Opta della {LEGA['name']}")
            if ok:
                break
            await asyncio.sleep(20)
        log(f"Dati Opta caricati su GitHub (ramo {branch})" if ok else f"Dati Opta non caricati su GitHub: {out[-200:]}")


def bz_of(mid):
    """Tiri di Bzzoiro della partita (fonti.bzz_tiri) con gli xG riportati alla scala della lega (BZZ_K), o None: ci
    sono solo sul Mac (bzz_step). Nel file restano i valori di Bzzoiro così come sono."""
    sh = ((BZZ.get("m") or {}).get(str(mid)) or {}).get("sh")
    if not sh:
        return None
    k = BZZ.get("k") or BZZ_K
    return [x[:3] + [min(.99, x[3] * k)] + x[4:] for x in sh]


def bz_has(x):
    """La partita ha i tiri di Bzzoiro? Con gli xG misurati ("sh") o, dove Bzzoiro non li misura e la lega li usa come
    elenco dei tiri ("bzz_tiri"), con la sola posizione ("pos")."""
    return bool((x or {}).get("sh") or (LEGA.get("bzz_tiri") and (x or {}).get("pos")))


def bz_us(mid):
    """Serie B, La Liga 2 e Süper Lig ("bzz_tiri"), solo sul Mac: ESPN lì non ha la cronaca dei tiri, quindi l'elenco dei tiri
    della partita è quello di Bzzoiro, nel formato di Understat (letture.bz_like). -> (fonte, tiri) o None. Fonte
    "bzzoiro-tiri": xG misurati, riportati alla scala dell'app (BZZ_K); "bzzoiro-pos": Bzzoiro non misura gli xG della
    lega (La Liga 2), si calcolano dalla posizione dei tiri con la formula dell'app. I nomi dei giocatori diventano
    quelli del tabellino ESPN."""
    if not LEGA.get("bzz_tiri"):
        return None
    x = (BZZ.get("m") or {}).get(str(mid)) or {}
    sh = x.get("sh") or x.get("pos")
    if not sh:
        return None
    P = ((MATCHES.get(str(mid)) or {}).get("box") or {}).get("players") or {}
    roster = {s: [q.get("name") for q in P.values() if q.get("side") == s and q.get("name")] for s in ("home", "away")}
    return ("bzzoiro-tiri" if x.get("sh") else "bzzoiro-pos"), letture.bz_like(sh, BZZ.get("k") or BZZ_K, x.get("nomi"), roster)


def bzz_scale(d):
    """Rapporto tra gli xG senza rigori della fonte principale della lega (Understat, o la posizione dei tiri della
    cronaca dove Understat non c'è) e quelli di Bzzoiro, sulle partite della stagione che hanno tutte e due; BZZ_K
    finché Bzzoiro non arriva a 50 xG (una ventina di partite). Tra 0,9 e 1,3."""
    ref = bz = 0.0
    for e in d.get("played") or []:
        m, x = MATCHES.get(str(e["id"])) or {}, ((BZZ.get("m") or {}).get(str(e["id"])) or {}).get("sh")
        us = m.get("us") if LEGA["understat"] and not CUP else letture.us_like((m.get("ev") or {}).get("ev"))
        mine = [s for side in ("home", "away") for s in (us or {}).get(side) or [] if s[4] != "Penalty" and s[3] != "OwnGoal"]
        if not x or not mine:
            continue
        ref += sum(s[2] for s in mine)
        bz += sum(s[3] for s in x if s[5] != "penalty")
    return round(min(1.3, max(.9, ref / bz)), 4) if bz >= 50 else BZZ_K


def bzz_key():
    """Chiave di Bzzoiro dal Portachiavi del Mac (account «bzzoiro», servizio «Serie A Live Bzzoiro»), letta una volta
    per avvio; "" se non c'è, e allora la fonte resta spenta. Non va scritta in nessun file."""
    if "key" not in BZZ_RUN:
        try:
            r = subprocess.run(["security", "find-generic-password", "-a", "bzzoiro", "-s", "Serie A Live Bzzoiro", "-w"],
                               capture_output=True, text=True, timeout=10)
            BZZ_RUN["key"] = r.stdout.strip() if r.returncode == 0 else ""
        except Exception:
            BZZ_RUN["key"] = ""
    return BZZ_RUN["key"]


BZZ_RUN = {}


def bzz_due(x, e, now):
    """La partita va chiesta (o richiesta) a Bzzoiro? Una volta dopo la fine; se i tiri non c'erano ancora si riprova
    ogni 6 ore per una settimana; chi è stato letto nel primo giorno si rilegge una volta dopo due (correzioni)."""
    if not x:
        return True
    if LEGA.get("bzz_tiri") and x.get("bz") and "nomi" not in x:
        return True   # letta prima del 02/12/2026 sera, senza i nomi dei giocatori e i tiri con la sola posizione
    if not bz_has(x):
        return now - x.get("at", 0) > 6 * 3600 and now - e["start"] < 7 * 86400
    return x.get("at", 0) - e["start"] < 86400 and now - e["start"] > 2 * 86400 and not x.get("again")


async def bzz_get(url):
    async with HTTP["web"].get(url, headers={"Authorization": "Token " + bzz_key()}, timeout=aiohttp.ClientTimeout(total=40)) as r:
        m = re.search(r"r=(\d+)", r.headers.get("ratelimit") or "")
        if m:
            BZZ_RUN["left"] = int(m.group(1))
        if r.status == 429:   # richieste del giorno finite (l'intestazione «ratelimit» non lo dice): fino a mezzanotte UTC basta
            BZZ_RUN["fermo"] = time.gmtime().tm_yday
            raise RuntimeError("Bzzoiro: richieste del giorno finite, riprende dopo la mezzanotte UTC")
        if r.status != 200:
            raise RuntimeError(f"Bzzoiro HTTP {r.status}")
        return json.loads(await r.text())


async def bzz_step(d, now):
    """Tiri con gli xG misurati di ogni partita finita, da Bzzoiro (sports.bzzoiro.com, API gratuita con chiave: 7.500
    richieste al giorno). Solo sul Mac, dal 02/12/2026: la chiave sta nel Portachiavi e la licenza vieta di
    ridistribuire i dati grezzi, quindi su GitHub e sul sito restano gli xG dalla posizione dei tiri.
    Dove non c'è Understat (Eredivisie, Portogallo, Champions, e le partite dei cinque campionati che Understat non ha)
    gli xG di ogni tiro della cronaca ESPN diventano quelli misurati (letture.bz_apply): sbagliano meno di quelli
    calcolati dalla posizione, vedi STORIA.md. In Turchia ESPN non ha i tiri: lì non cambia niente.
    Una richiesta per partita, una volta; l'elenco delle partite non conta nel limite. Le partite già scaricate per la
    prova all'indietro (ricerca/scarica_bzzoiro.py) si prendono da lì."""
    lid = BZZ_LEGHE.get(LEGA_KEY)
    if CLOUD or not lid or now - EXTRA.get("bzzAt", 0) < BZZ_EVERY or BZZ_RUN.get("fermo") == time.gmtime(now).tm_yday:
        return
    M = BZZ.setdefault("m", {})
    todo = sorted((e for e in d.get("played") or [] if e.get("status") == "finished" and e.get("hs") is not None
                   and now - e["start"] > 3 * 3600 and bzz_due(M.get(str(e["id"])), e, now)), key=lambda e: -e["start"])
    if not todo or not bzz_key() or BZZ_RUN.get("left", 9999) < 300:
        return
    EXTRA["bzzAt"] = now
    save_json(EXTRA_FILE, EXTRA)
    y = season_year(d)
    if (BZZ.get("sid") or [None])[0] != y:
        st = await bzz_get(fonti.BZZ_STAGIONI.format(lega=lid))
        sid = next((x["id"] for x in st.get("seasons") or [] if x.get("year") == y), None)
        if sid is None:
            raise RuntimeError(f"stagione {y} non trovata su Bzzoiro")
        BZZ["sid"] = [y, sid]
    evs, da = [], 0
    while True:
        page = await bzz_get(fonti.BZZ_PARTITE.format(lega=lid, stagione=BZZ["sid"][1], da=da))
        evs += page.get("results") or []
        if not page.get("next"):
            break
        da += 200
    # la partita di ESPN e quella di Bzzoiro: stesso giorno, stesso risultato, stesse squadre (i nomi cambiano tra le
    # fonti: una squadra abbinata una volta resta in BZZ["teams"])
    known = BZZ.setdefault("teams", {})
    tid_of = lambda v, s: known.get(str(v.get(s + "_team_id"))) or team_by_name(d, v.get(s + "_team"))
    when = lambda v: datetime.fromisoformat(v["event_date"]).timestamp()
    ready = load_json(DATA_BASE / "ricerca" / "bzzoiro" / f"{LEGA['espn']}-{y}.json", {}) or {}
    n, left, before = 0, 0, json.dumps(M, sort_keys=True)
    for e in todo:
        cand = [v for v in evs if v.get("event_date") and abs(when(v) - e["start"]) <= 6 * 3600
                and v.get("home_score") == e["hs"] and v.get("away_score") == e["as"]]
        sc = [(tid_of(v, "home") == str(e["home"]["id"])) + (tid_of(v, "away") == str(e["away"]["id"])) for v in cand]
        best = [v for v, k in zip(cand, sc) if k == max(sc)] if cand else []
        old = M.get(str(e["id"]))
        if len(best) != 1 or (max(sc) == 0 and len(cand) > 1):
            # non c'è ancora, oppure non si distingue da un'altra partita: si riprova più tardi (bzz_due)
            M[str(e["id"])] = dict(old or {}, sh=(old or {}).get("sh") or [], at=now)
            continue
        v = best[0]
        known[str(v["home_team_id"])], known[str(v["away_team_id"])] = str(e["home"]["id"]), str(e["away"]["id"])
        nomi = bool(LEGA.get("bzz_tiri") and old and "nomi" not in old)   # da rileggere per i nomi: se c'è, dal file della ricerca
        got = None if old and not nomi else ready.get(str(v["id"]))
        if nomi and "nomi" not in (got or {}):
            got = None   # il file della ricerca è di prima dei nomi: si richiede a Bzzoiro
        if not got:
            if n >= (3 if in_window(d, now) else 12) or BZZ_RUN.get("left", 9999) < 300:
                left += 1
                continue
            got = fonti.bzz_tiri(await bzz_get(fonti.BZZ_STAT.format(id=v["id"])))
            n += 1
        M[str(e["id"])] = {"bz": v["id"], "sh": got.get("sh") or [], "xg": got.get("xg"), "est": bool(got.get("est")),
                           "at": now, "again": bool(old) and not nomi}
        if LEGA.get("bzz_tiri"):
            M[str(e["id"])].update(pos=got.get("pos") or [], nomi=got.get("nomi") or {})
    BZZ["n"] = sum(1 for x in M.values() if bz_has(x))
    BZZ["k"] = bzz_scale(d)
    save_json(BZZ_FILE, BZZ)
    if left:
        EXTRA["bzzAt"] = 0   # altre partite da leggere: al prossimo giro
    if json.dumps(M, sort_keys=True) != before and any(bz_has(x) for x in M.values()):
        VERSION["matches"] += 1
        log(f"Tiri di Bzzoiro: {BZZ['n']} partite con gli xG misurati (scala {BZZ['k']})" + (f", {n} lette ora" if n else "") + (f", ne mancano {left}" if left else ""))


OPTA_POS = {"Goalkeeper": "G", "Defender": "D", "Midfielder": "M", "Forward": "F"}


def canon_opta(pid, o, team_of, words=None, mins=None):
    """Giocatore di Opta -> id dell'anagrafica (stessa squadra e stesso cognome). Omonimi nella stessa squadra (più
    giocatori con lo stesso punteggio del nome): prima vinceva il primo dell'anagrafica (Champions, Shakhtar: il gol e i
    95' del centrocampista «Pedrinho» n. 10 sul difensore omonimo n. 13, che Opta chiama «Pedro Henrique»; Liga: «Alfon
    González» del Siviglia sul portiere Fran González), ora vale chi ha il ruolo di Opta e poi i minuti ESPN più vicini,
    anche per un collegamento salvato prima. words: (squadra, parola del nome) -> id dell'anagrafica (un punteggio da
    collegamento, almeno 4, vuole una parola in comune); mins: id -> minuti ESPN della stagione."""
    cid = REG["opta"].get(pid)
    tid = team_of(o.get("team"))
    near = {c for t in tokens(o["name"]) for c in (words or {}).get((str(tid), t), ())} if tid else set()
    if len(near) > 1:
        near -= {c for k, c in REG["opta"].items() if k != pid}   # un id Opta è una persona sola
        sc = {c: reg_score(o["name"], REG["info"][c]) for c in near}
        twins = [c for c in sc if sc[c] >= 4.0 and sc[c] == max(sc.values())]
        if len(twins) > 1 and (cid is None or cid in twins):
            role, om = OPTA_POS.get(o.get("pos")), o.get("mins_played") or 0
            best = min(twins, key=lambda c: (REG["info"][c].get("pos") != role,
                                             abs((mins or {})[c] - om) if (mins or {}).get(c) is not None else math.inf))
            if cid is not None and best != cid:
                log(f"Anagrafica: Opta «{o['name']}» collegato a {REG['info'][best].get('name')} ({REG['info'][best].get('pos')}) "
                    f"e non all'omonimo ({REG['info'][cid].get('pos')})")
            cid = REG["opta"][pid] = best
    if cid is None:   # un id Opta è una persona sola: salta chi è già collegato a un altro
        owned = {c for k, c in REG["opta"].items() if k != pid}
        cid = reg_find(o["name"], [tid] if tid else None, skip=owned) or reg_find(o["name"], None, need=8.0, skip=owned)
        if cid is None:
            return None
        REG["opta"][pid] = cid
    return cid


# ---------- Champions League: forza europea, giocatori dai campionati, allenatori, proiezione della classifica ----------

ESPN_SOCCER = "https://site.api.espn.com/apis/site/v2/sports/soccer"
MONDO_DIR = CACHE / "mondo"          # calendari mensili di ESPN di campionati e coppe europee
FORZA_FILE = CACHE / "forza.json"    # attacco e difesa di tutte le squadre (europa.fit)
MONDO_EVERY = 6 * 3600
US_LEAGUES = {"eng.1": "EPL", "esp.1": "La_liga", "ita.1": "Serie_A", "ger.1": "Bundesliga", "fra.1": "Ligue_1"}
# Wikipedia in inglese: la pagina della stagione dei campionati da cui prendere gli allenatori (tabella del personale)
WIKI_LEAGUES = {"ger.1": "Bundesliga", "fra.1": "Ligue 1", "por.1": "Primeira Liga", "ned.1": "Eredivisie", "tur.1": "Süper Lig",
                "bel.1": "Belgian Pro League", "aut.1": "Austrian Football Bundesliga", "gre.1": "Super League Greece",
                "sco.1": "Scottish Premiership", "sui.1": "Swiss Super League", "den.1": "Danish Superliga",
                "nor.1": "Eliteserien", "swe.1": "Allsvenskan", "cyp.1": "Cypriot First Division", "rou.1": "Liga I",
                "rus.1": "Russian Premier League"}
CALENDAR_YEAR = {"nor.1", "swe.1"}   # stagione dentro l'anno solare: la pagina è «2026 Eliteserien»


def mondo_months(now, n=40):
    k = time.gmtime(now).tm_year * 12 + time.gmtime(now).tm_mon - 1
    return [f"{m // 12}{m % 12 + 1:02d}" for m in range(k - n + 1, k + 1)]


async def mondo_step(d, now):
    """Forza europea (solo per la Champions): calendari mensili di ESPN dei campionati delle squadre e delle coppe
    europee degli ultimi 40 mesi (i due mesi più recenti si riscaricano ogni 6 ore), poi europa.fit."""
    if not CUP or now - EXTRA.get("mondoAt", 0) < MONDO_EVERY:
        return
    EXTRA["mondoAt"] = now - MONDO_EVERY + 1800   # se va male, si riprova tra mezz'ora
    save_json(EXTRA_FILE, EXTRA)
    MONDO_DIR.mkdir(parents=True, exist_ok=True)
    months = mondo_months(now)
    todo = [(c, m) for c in europa.COMPS for m in months if m in months[-2:] or not (MONDO_DIR / f"{c}-{m}.json").exists()]
    sem = asyncio.Semaphore(6)

    async def one(c, m):
        async with sem:
            j = await espn_get(f"{ESPN_SOCCER}/{c}/scoreboard", dates=m, limit=500)
            save_json(MONDO_DIR / f"{c}-{m}.json", europa.compact(j, c))
    res = await asyncio.gather(*(one(c, m) for c, m in todo), return_exceptions=True)
    bad = [r for r in res if isinstance(r, Exception)]
    if len(bad) > len(todo) / 4:
        raise RuntimeError(f"ESPN: {len(bad)} calendari su {len(todo)} non scaricati ({errtxt(bad[0])})")
    for f in MONDO_DIR.glob("*.json"):
        if f.stem.rsplit("-", 1)[-1] not in months:
            f.unlink()
    allm = {}
    for f in MONDO_DIR.glob("*.json"):
        for m in load_json(f, []) or []:
            allm[m["id"]] = m
    done, group = europa.prepare(allm.values())
    prev = load_json(FORZA_FILE, None)
    P = await asyncio.to_thread(europa.fit, done, group, time.time(), prev, 15 if prev else 60)
    if not P:
        raise RuntimeError("forza europea: nessuna partita")
    P["at"] = time.time()
    P["matches"] = len(done)
    save_json(FORZA_FILE, P)
    VERSION["forza"] += 1
    EXTRA["mondoAt"] = now
    save_json(EXTRA_FILE, EXTRA)
    log(f"Forza europea ricalcolata: {len(done)} partite, {len(P['A'])} squadre" + (f" ({len(bad)} calendari non scaricati)" if bad else ""))


def cup_domestic_styles(d, group):
    """Stile di gioco delle squadre di Champions nel loro campionato, quando è uno di quelli dell'app (fotografia delle
    altre leghe, sola lettura): {id: {"dims", "arch", "n", "league"}}. In Champions si giocano poche partite (una o due
    a ottobre, al massimo otto nella fase campionato): lo stile misurato solo lì sarebbe quello di una o due partite."""
    out = {}
    for key, cfg in LEGHE.items():
        mine = [tid for tid in d.get("teams") or {} if group.get(tid) == cfg["espn"]]
        if cfg.get("cup") or not mine:
            continue
        base = DATA_BASE / cfg["dir"] if cfg["dir"] else DATA_BASE
        snap = load_json(base / "fotografia.json", {}) or {}
        # la Serie A ha i suoi id: la mappa ESPN -> Serie A è in cache/espn.json (come per gli allenatori)
        emap = ((load_json(base / "cache" / "espn.json", {}) or {}).get("teams") or {}) if cfg["dir"] == "" else {}
        played = {str(r["team"]): r.get("p") or 0 for r in snap.get("standings") or []}
        for tid in mine:
            lid = str(emap.get(tid, tid))
            t = (snap.get("teams") or {}).get(lid) or {}
            if t.get("dims") and played.get(lid):
                out[tid] = {"dims": t["dims"], "arch": t.get("arch"), "n": played[lid], "league": cfg["name"]}
    return out


def cup_ext(d):
    """Forza delle squadre di Champions dal modello europeo: {"mu", "he", "teams": {id: {A, D, league, n, dom}}}
    (dom: lo stile nel campionato, vedi cup_domestic_styles)."""
    P = load_json(FORZA_FILE, None)
    if not CUP or not P:
        return None
    dom = cup_domestic_styles(d, P.get("group") or {})
    teams = {tid: {"A": europa.effect(P, tid, "A"), "D": europa.effect(P, tid, "D"),
                   "league": (P.get("group") or {}).get(tid, "altro"), "n": (P.get("n") or {}).get(tid, 0),
                   "dom": dom.get(tid)}
             for tid in (d.get("teams") or {})}
    return {"mu": P["mu"], "he": P["he"], "teams": teams, "at": P.get("at")}


async def us_league_get(lg, year):
    headers = {"X-Requested-With": "XMLHttpRequest", "Referer": f"https://understat.com/league/{lg}/{year}"}
    async with HTTP["web"].get(f"https://understat.com/getLeagueData/{lg}/{year}", headers=headers,
                               timeout=aiohttp.ClientTimeout(total=40)) as r:
        if r.status != 200:
            raise RuntimeError(f"Understat {lg} HTTP {r.status}")
        return us_json(await r.text())   # in manutenzione: messaggio chiaro, non «Expecting value» (03/12/2026)


# base dei giocatori di Champions: i cinque campionati di Understat e quelli con gli xG fatti dalla cronaca ESPN
# (Eredivisie e Portogallo: PSV, Feyenoord, Sporting, Porto...). In Turchia gli xG non ci sono.
CUP_SOURCES = dict(US_LEAGUES, **{"ned.1": "espn:eredivisie", "por.1": "espn:portugal"})


def cup_league_file(lg, y):
    """File della stagione y di un campionato, nel formato di Understat."""
    if lg.startswith("espn:"):
        return DATA_BASE / lg[5:] / "cache" / f"understat-{y}.json"
    return CACHE / f"understat-{lg}-{y}.json"


def cup_us_teams(d):
    """Squadra di Champions -> (campionato Understat, nome della squadra su Understat), scegliendo solo tra le squadre del
    suo campionato (così «Real Sociedad» non diventa «Real Madrid»)."""
    P = load_json(FORZA_FILE, None) or {}
    y = season_year(d)
    out = {}
    for tid, o in (d.get("teams") or {}).items():
        lg = CUP_SOURCES.get((P.get("group") or {}).get(tid))
        if not lg:
            continue
        titles = [t["title"] for t in ((load_json(cup_league_file(lg, y), {}) or {}).get("teams") or {}).values()]
        t = o["team"]
        names = [t.get("name"), t.get("fullName"), t.get("shortName")]
        sc = lambda title: max(difflib.SequenceMatcher(None, " ".join(tok_seq(title)), " ".join(tok_seq(n))).ratio()
                               for n in names if n) + .3 * len(tokens(title) & tokens(*names))
        best = max(titles, key=sc, default=None)
        if best and sc(best) >= .75:
            out[tid] = (lg, best)
    return out


CUP_BASE_KEYS = ["totalShots", "shotsOnTarget", "fouls", "wasFouled", "yellowCards", "redCards", "expectedGoals",
                 "expectedAssists", "goals", "assists", "saves", "keyPasses", "npg", "npxG", "xGChain", "xGBuildup"]


def cup_domestic_players():
    """Numeri dei giocatori nei campionati dell'app (stagione in corso e scorsa, sola lettura): {id ESPN: numeri}.
    Oltre agli xG hanno quello che viene dai tabellini ESPN: tiri in porta, falli fatti e subiti, cartellini, parate.
    Understat da solo non ha i falli: senza questa base Muriqi (Fenerbahçe, una partita di Champions con 3 falli in
    71') si prendeva quasi tutti i falli previsti della squadra e il 73% di probabilità di giallo. Una statistica che
    manca in una parte delle partite (gli xG in Turchia) si riporta a tutti i minuti con il ritmo delle altre. Con il
    ruolo, questi giocatori fanno anche le medie per ruolo della coppa (model.posavg): senza, chi aveva una sola partita
    di Champions e nessun campionato dell'app (Shakhtar, Bodø/Glimt...) aveva come falli per 90' quelli di quella
    partita, 0 o 11."""
    acc = {}
    for key, cfg in LEGHE.items():
        if cfg.get("cup") or cfg.get("div") == 2:
            continue
        base = DATA_BASE / cfg["dir"] if cfg["dir"] else DATA_BASE
        info = ((load_json(base / "cache" / "giocatori.json", {}) or {}).get("info")) or {}
        recs = ((load_json(base / "cache" / "data.json", {}) or {}).get("players") or []) \
            + ((load_json(base / "cache" / "prior.json", {}) or {}).get("players") or [])
        for r in recs:
            eid = (info.get(str(r.get("id"))) or {}).get("espnId")
            m = r.get("minutesPlayed") or 0
            if not eid or m <= 0:
                continue
            a = acc.setdefault(str(eid), {"minutesPlayed": 0.0, "_min": {}})
            if r.get("pos") and not a.get("pos"):   # serve alle medie di ruolo (prima la stagione in corso)
                a["pos"] = r["pos"]
            a["minutesPlayed"] += m
            for k in CUP_BASE_KEYS:
                if r.get(k) is not None:
                    a[k] = a.get(k, 0) + r[k]
                    a["_min"][k] = a["_min"].get(k, 0) + m
    for a in acc.values():
        mins = a.pop("_min")
        for k, km in mins.items():
            if km and km < a["minutesPlayed"]:
                a[k] = a[k] * a["minutesPlayed"] / km
    return acc


def cup_prior_players(d):
    """Base dei giocatori di Champions: le loro statistiche nel loro campionato (stagione in corso e scorsa): i cinque
    di Understat, più Eredivisie e Portogallo con gli xG fatti dalla cronaca ESPN (CUP_SOURCES). In Champions si giocano
    al massimo 8 partite: senza questa base i numeri per 90' sarebbero solo medie di ruolo."""
    y = season_year(d)
    teams = cup_us_teams(d)
    by_title = {(lg, title): tid for tid, (lg, title) in teams.items()}
    usmap = REG.setdefault("usd", {})
    # collegamenti già fatti dalle altre leghe dell'app (Understat -> giocatore -> id ESPN): gli id ESPN sono gli stessi
    # in campionato e in Champions, quindi il collegamento è esatto (niente nomi da confrontare)
    dom = {}
    for key, cfg in LEGHE.items():
        if not cfg.get("cup") and cfg.get("understat"):
            reg = load_json((DATA_BASE / cfg["dir"] if cfg["dir"] else DATA_BASE) / "cache" / "giocatori.json", {}) or {}
            for us_id, c in (reg.get("us") or {}).items():
                eid = ((reg.get("info") or {}).get(str(c)) or {}).get("espnId")
                if eid:
                    dom[str(us_id)] = str(eid)
    out = {}
    for yy in (y, y - 1):
        for lg in sorted(set(CUP_SOURCES.values())):
            f = cup_league_file(lg, yy)
            for u in ((statistiche.understat_parse(load_json(f, {})) or {}).get("players") or []) if f.exists() else []:
                if lg.startswith("espn:"):   # id di ESPN, da non confondere con quelli di Understat
                    u["usId"] = "e" + u["usId"]
                # id ESPN (Eredivisie, Portogallo) o Understat già collegato da una lega dell'app: collegamento esatto,
                # e se quel giocatore non è in Champions non si cerca un omonimo (Pablo García del Racing non è Fran
                # García del Betis)
                eid = u["usId"][1:] if u["usId"].startswith("e") else dom.get(u["usId"])
                if eid:
                    cid = REG["espn"].get(eid)
                    if cid is None:
                        usmap.pop(u["usId"], None)
                    elif usmap.get(u["usId"]) != cid:
                        usmap[u["usId"]] = cid
                cid = usmap.get(u["usId"])
                if cid is not None and role_clash(cid, u.get("usPos")):
                    usmap.pop(u["usId"], None)
                    cid = None
                if cid is None and not eid and yy == y:   # il collegamento si fa con la stagione in corso, per squadra
                    tids = [by_title.get((lg, t.strip())) for t in (u.get("team") or "").split(",")]
                    tids = [t for t in tids if t]
                    fam = u["usId"].startswith("e")   # un id per persona in ogni fonte (Understat, ESPN)
                    owned = {c for k, c in usmap.items() if k != u["usId"] and k.startswith("e") == fam}
                    cid = reg_find(u["name"], tids, skip=owned) if tids else None
                    if cid and role_clash(cid, u.get("usPos")):
                        cid = None
                    if cid:
                        usmap[u["usId"]] = cid
                if cid is None:
                    continue
                p = out.setdefault(cid, {"id": int(cid), "minutesPlayed": 0.0})
                for k in US_FIELDS:
                    if u.get(k) is not None:
                        p[k] = p.get(k, 0) + u[k]
    # chi gioca in un campionato dell'app ha come base i suoi numeri completi lì (anche falli e cartellini)
    for eid, a in cup_domestic_players().items():
        cid = REG["espn"].get(eid)
        if cid is not None:
            out[cid] = dict(a, id=int(cid))
    return list(out.values())


def uefa_coaches(d):
    """Allenatori ufficiali della UEFA: chi era in panchina nell'ultima partita di Champions di ogni squadra."""
    out = {}
    for e in sorted(d.get("played") or [], key=lambda e: e["start"]):
        coach = (((MATCHES.get(str(e["id"])) or {}).get("uefa") or {}).get("coach") or {})
        for side in ("home", "away"):
            if coach.get(side):
                out[str(e[side]["id"])] = coach[side]
    return out


async def cup_coaches(d, now):
    """Allenatori delle squadre di Champions: quello ufficiale della UEFA (formazioni dell'ultima partita); per chi non
    ha ancora giocato, dalle altre leghe dell'app (Serie A, Premier, Liga) e, per gli altri campionati, dalla tabella
    del personale della loro pagina su Wikipedia in inglese (una volta al giorno)."""
    if not CUP:
        return
    official = uefa_coaches(d)
    if official and any((COACHES.get(t, {}).get("manager") or {}).get("name") != n for t, n in official.items()):
        for tid, name in official.items():
            COACHES.setdefault(tid, {})["manager"] = {"id": None, "name": name}
            COACHES[tid]["wiki"] = {"name": name, "new": None, "left": None}
            COACHES[tid]["src"] = "UEFA"
        save_json(COACH_FILE, COACHES)
        VERSION["coaches"] += 1
        log(f"Allenatori ufficiali UEFA: {len(official)} squadre")
    if now - EXTRA.get("coachAt", 0) < 86400 or len(official) >= len(d.get("teams") or {}):
        return
    EXTRA["coachAt"] = now - 86400 + 3600
    P = load_json(FORZA_FILE, None) or {}
    group = P.get("group") or {}
    found = {}
    # le altre leghe dell'app: Premier e Liga hanno gli id ESPN; la Serie A li traduce con la sua mappa
    for key, cfg in LEGHE.items():
        if cfg.get("cup"):
            continue
        base = DATA_BASE / cfg["dir"] if cfg["dir"] else DATA_BASE
        co = load_json(base / "cache" / "coaches.json", {}) or {}
        emap = (load_json(base / "cache" / "espn.json", {}) or {}).get("teams") or {}
        for tid in d.get("teams") or {}:
            c = co.get(emap.get(tid, tid)) if cfg["dir"] == "" else co.get(tid)
            name = ((c or {}).get("manager") or {}).get("name")
            if name:
                found[tid] = name
    y = season_year(d)
    for comp, title in WIKI_LEAGUES.items():
        mine = [tid for tid in d.get("teams") or {} if group.get(tid) == comp and tid not in found]
        if not mine:
            continue
        page = f"{time.gmtime(now).tm_year} {title}" if comp in CALENDAR_YEAR else f"{y}–{(y + 1) % 100:02d} {title}"
        try:
            base = {"action": "parse", "page": page, "format": "json", "formatversion": "2"}
            get = lambda **p: web_text(fonti.WIKI_EN + "?" + urlencode(dict(base, **p)), headers={"User-Agent": WIKI_UA})
            secs = json.loads(await get(prop="sections")).get("parse", {}).get("sections") or []
            sec = next((x["index"] for x in secs if "personnel" in x["line"].lower()), None)
            table = fonti.parse_personale_en(json.loads(await get(prop="text", section=sec))["parse"]["text"]) if sec else {}
            # senza tabella del personale (es. Belgio 2026/27): per ogni squadra l'ultimo allenatore arrivato nei cambi
            # della stagione (la tabella è in ordine di data, quindi l'ultimo vince); chi non ha cambiato resta senza
            chg = next((x["index"] for x in secs if "managerial" in x["line"].lower()), None)
            if not table and chg:
                for c in fonti.parse_cambi_en(json.loads(await get(prop="text", section=chg))["parse"]["text"]):
                    if c.get("in") and c.get("team"):
                        table[c["team"]] = [{"name": c["in"]}]
        except Exception as e:
            log(f"Allenatori ({page}) non letti: {errtxt(e)}")
            continue
        for tid in mine:
            t = d["teams"][tid]["team"]
            tk = tokens(t.get("name"), t.get("fullName"), t.get("shortName"))
            best = max(table, key=lambda k: len(tokens(k) & tk), default=None)
            if best and len(tokens(best) & tk) >= max(1, min(2, len(tokens(best)))) and table[best]:
                found[tid] = table[best][-1]["name"]
    n = 0
    for tid, name in found.items():
        if tid in official:   # la UEFA vale più delle altre fonti
            continue
        c = COACHES.setdefault(tid, {})
        if ((c.get("manager") or {}).get("name")) != name:
            n += 1
        c["manager"] = {"id": None, "name": name}
        c["wiki"] = {"name": name, "new": None, "left": None}
    if n:
        save_json(COACH_FILE, COACHES)
        VERSION["coaches"] += 1
    EXTRA["coachAt"] = now
    save_json(EXTRA_FILE, EXTRA)
    log(f"Allenatori della coppa: {len(official)} dalla UEFA, {len([t for t in found if t not in official])} da altre fonti, "
        f"su {len(d.get('teams') or {})} squadre")


# Champions: i dati ufficiali della UEFA (gli stessi di uefa.com): statistiche di squadra con quelle del tracciamento
# (km percorsi, sprint, velocità massima), statistiche di ogni giocatore, formazioni con gli allenatori e il migliore in
# campo. Nessuna chiave: sono le richieste pubbliche del sito della UEFA.
UEFA_MATCHES = "https://match.uefa.com/v5/matches"
UEFA_STATS = "https://matchstats.uefa.com/v2"
UEFA_FILE = CACHE / "uefa.json"   # partite UEFA della stagione e collegamento con quelle di ESPN
UEFA_VERSION = 1
# statistica UEFA -> chiave corta (squadra)
UEFA_TEAM = {"ball_possession": "poss", "attempts": "sh", "attempts_on_target": "sot", "passes_attempted": "pa",
             "passes_completed": "pc", "passes_long_attempted": "pl", "cross_attempted": "cr", "corners": "cor",
             "recovered_ball": "rec", "recovered_balls_opposite": "reco", "tackles": "tk", "tackles_won": "tkw",
             "distance_covered": "km", "distance_covered_in_possession": "kmp", "distance_covered_not_in_possession": "kmn",
             "sprints": "spr", "top_speed": "vmax", "distance_covered_in_high_intensity_running": "hi",
             "ball_touches_by_player_penalty_area": "box", "delivery_into_penalty_area": "dlv", "dribbling": "drb",
             "dribbling_successful": "drbw", "fouls_committed": "fc", "saves": "sv", "offsides": "off"}
# statistica UEFA -> chiave corta (giocatore)
UEFA_PLAYER = {"minutes_played_official": "min", "distance_covered": "km", "top_speed": "vmax", "sprints": "spr",
               "distance_covered_in_high_intensity_running": "hi", "recovered_ball": "rec", "recovered_balls_opposite": "reco",
               "tackles_won": "tkw", "passes_attempted": "pa", "passes_completed": "pc", "key_passes": "kp",
               "total_ball_touches": "tch", "dribbling_successful": "drbw", "attempts": "sh", "attempts_on_target": "sot",
               "goals": "g", "assists": "a", "fouls_committed": "fc", "fouls_suffered": "fs", "saves": "sv"}


async def uefa_get(url, **params):
    async with HTTP["web"].get(url, params=params or None, timeout=aiohttp.ClientTimeout(total=60)) as r:
        if r.status != 200:
            raise RuntimeError(f"UEFA HTTP {r.status}")
        return await r.json(content_type=None)


def _uefa_name(x):
    return ((x.get("translations") or {}).get("name") or {}).get("EN") or x.get("internationalName") or x.get("name")


def _uefa_stats(rows, keys):
    out = {}
    for x in rows or []:
        k = keys.get(x.get("name"))
        if k:
            try:
                out[k] = round(float(x.get("value")), 3)
            except (TypeError, ValueError):
                pass
    return out


def uefa_link(d, U):
    """Partita ESPN -> partita UEFA: stessa ora (entro 3 ore) e nomi delle squadre più simili."""
    def sc(espn_team, name):
        a, b = " ".join(tok_seq(espn_team.get("fullName") or espn_team["name"])), " ".join(tok_seq(name))
        c = " ".join(tok_seq(espn_team["name"]))
        return max(difflib.SequenceMatcher(None, a, b).ratio(), difflib.SequenceMatcher(None, c, b).ratio()) + \
            .3 * len(tokens(espn_team["name"], espn_team.get("fullName")) & tokens(name))
    link = {}
    for e in (x for lst in ("played", "live", "next") for x in d.get(lst) or []):
        best, bs = None, 0.0
        for uid, m in (U.get("matches") or {}).items():
            if abs((m.get("t") or 0) - e["start"]) > 3 * 3600:
                continue
            v = sc(e["home"], m["h"][1]) + sc(e["away"], m["a"][1])
            if v > bs:
                best, bs = uid, v
        if best and bs >= 1.0:
            link[str(e["id"])] = best
    return link


async def uefa_step(d, now):
    """Dati ufficiali della UEFA delle partite giocate (al massimo 12 per giro: ogni partita sono tre richieste)."""
    if not CUP:
        return
    U = load_json(UEFA_FILE, {}) or {}
    year = season_year(d) + 1   # per la UEFA la stagione 2026/27 è il 2027
    played = [e for e in d.get("played") or [] if e.get("hs") is not None and e.get("status") == "finished"]
    todo = [e for e in played if ((MATCHES.get(str(e["id"])) or {}).get("uefa") or {}).get("v") != UEFA_VERSION]
    unlinked = [e for e in todo if str(e["id"]) not in (U.get("link") or {})]
    no_ref = not any("ref" in m for m in (U.get("matches") or {}).values())   # elenco salvato prima degli arbitri
    if U.get("year") != year or now - U.get("at", 0) > 6 * 3600 or (unlinked and now - U.get("at", 0) > 1800) or no_ref:
        ms = []
        for off in range(0, 500, 100):
            j = await uefa_get(UEFA_MATCHES, competitionId=LEGA.get("uefa") or 1, seasonYear=year, limit=100, offset=off, order="ASC")
            ms += j or []
            if len(j or []) < 100:
                break
        mm = {}
        for m in ms:
            try:
                t = espn_time((m.get("kickOffTime") or {}).get("dateTime"))
            except (TypeError, ValueError, AttributeError):
                continue
            potm = ((m.get("playerOfTheMatch") or {}).get("player") or {})
            refs = [r for r in m.get("referees") or [] if r.get("role") == "REFEREE"]
            mm[str(m["id"])] = {"t": t, "h": [str(m["homeTeam"]["id"]), _uefa_name(m["homeTeam"])],
                                "a": [str(m["awayTeam"]["id"]), _uefa_name(m["awayTeam"])], "st": m.get("status"),
                                "potm": [str(potm["id"]), _uefa_name(potm)] if potm.get("id") else None,
                                "ref": _uefa_name(refs[0].get("person") or {}) if refs else None}
        U = {"year": year, "at": now, "matches": mm}
        U["link"] = uefa_link(d, U)
        save_json(UEFA_FILE, U)
    # arbitro designato dalla UEFA: in Champions ESPN non lo dà prima della partita (e dopo solo per metà delle
    # partite), la UEFA lo pubblica due o tre giorni prima. Nelle partite giocate vale quello di ESPN se c'è
    finished = {str(e["id"]) for e in played}
    refs = 0
    for eid, uid in (U.get("link") or {}).items():
        ref = ((U.get("matches") or {}).get(uid) or {}).get("ref")
        cur = ((MATCHES.get(eid) or {}).get("referee") or {}).get("name")
        if not ref or (cur and (same_ref(cur, ref) or eid in finished)):
            continue
        MATCHES.setdefault(eid, {})["referee"] = {"name": ref, "src": "UEFA"}
        refs += 1
    if refs:
        save_json(MATCH_FILE, MATCHES)
        VERSION["matches"] += 1
        log(f"Arbitri dalla UEFA: {refs} partite")
    n = 0
    for e in todo:
        uid = (U.get("link") or {}).get(str(e["id"]))
        m = (U.get("matches") or {}).get(uid or "")
        if not m or m.get("st") != "FINISHED" or n >= 12:
            continue
        ts = await uefa_get(f"{UEFA_STATS}/team-statistics/{uid}")
        ps = await uefa_get(f"{UEFA_STATS}/player-statistics/{uid}")
        lu = await uefa_get(f"{UEFA_MATCHES}/{uid}/lineups")
        side_of = {m["h"][0]: "home", m["a"][0]: "away"}
        t = {side_of[str(x.get("teamId"))]: _uefa_stats(x.get("statistics"), UEFA_TEAM) for x in ts or [] if str(x.get("teamId")) in side_of}
        people, coach = {}, {}
        for side, key in (("home", "homeTeam"), ("away", "awayTeam")):
            T_ = (lu or {}).get(key) or {}
            for x in (T_.get("field") or []) + (T_.get("bench") or []):
                pl = x.get("player") or {}
                if pl.get("id"):
                    people[str(pl["id"])] = (side, _uefa_name(pl), x.get("jerseyNumber"), pl.get("fieldPosition"))
            c = ((T_.get("coaches") or [{}])[0] or {}).get("person") or {}
            if _uefa_name(c):
                coach[side] = _uefa_name(c)
        pls = {"home": [], "away": []}
        for x in ps or []:
            pid = str(x.get("playerId"))
            st = _uefa_stats(x.get("statistics"), UEFA_PLAYER)
            side, name, no, pos = people.get(pid) or (side_of.get(str(x.get("teamId"))), None, None, None)
            if side and name and st.get("min"):
                pls[side].append(dict(st, id=pid, n=name, no=no, pos=pos))
        if not t.get("home") or not t.get("away"):
            continue   # la UEFA non ha ancora le statistiche: si riprova al prossimo giro
        x = MATCHES.setdefault(str(e["id"]), {})
        x["uefa"] = {"v": UEFA_VERSION, "id": uid, "t": t, "p": pls, "coach": coach, "potm": m.get("potm")}
        n += 1
    if n:
        save_json(MATCH_FILE, MATCHES)
        VERSION["matches"] += 1
        log(f"Dati UEFA: {n} partite")


def uefa_teams(d):
    """Medie a partita delle statistiche UEFA di ogni squadra in questa Champions e posizione tra le squadre
    (1 = il valore più alto). -> {id: {"n": partite, "avg": {chiave: media}, "rk": {chiave: posizione}, "N": squadre}}."""
    sums = {}
    for e in d.get("played") or []:
        u = (MATCHES.get(str(e["id"])) or {}).get("uefa") or {}
        for side in ("home", "away"):
            st = (u.get("t") or {}).get(side)
            if not st:
                continue
            o = sums.setdefault(str(e[side]["id"]), {"n": 0, "s": {}, "against": {}})
            o["n"] += 1
            for k, v in st.items():
                o["s"][k] = o["s"].get(k, 0.0) + v
            for k, v in ((u.get("t") or {}).get("away" if side == "home" else "home") or {}).items():
                o["against"][k] = o["against"].get(k, 0.0) + v
    out = {}
    for tid, o in sums.items():
        avg = {k: v / o["n"] for k, v in o["s"].items()}
        a = o["s"]
        if a.get("pa"):
            avg["pacc"] = 100 * a.get("pc", 0) / a["pa"]           # precisione dei passaggi
            avg["plong"] = 100 * a.get("pl", 0) / a["pa"]          # quota di lanci lunghi
        if a.get("rec"):
            avg["recohi"] = 100 * a.get("reco", 0) / a["rec"]      # palloni recuperati nella metà campo avversaria, in %
        if a.get("km"):
            avg["kmnp"] = 100 * a.get("kmn", 0) / a["km"]          # quota di corsa senza palla
        avg["shc"] = o["against"].get("sh", 0) / o["n"]            # tiri concessi
        out[tid] = {"n": o["n"], "avg": {k: round(v, 2) for k, v in avg.items()}}
    keys = {k for o in out.values() for k in o["avg"]}
    for k in keys:
        vals = sorted((o["avg"][k] for o in out.values() if k in o["avg"]), reverse=True)
        for o in out.values():
            if k in o["avg"]:
                o.setdefault("rk", {})[k] = vals.index(o["avg"][k]) + 1
    for o in out.values():
        o["N"] = len(out)
    return out


def uefa_players(d):
    """Statistiche UEFA dei giocatori in questa Champions, sommate e collegate all'anagrafica (squadra, nome, numero).
    -> {id del giocatore: {"n": partite, "min", "km", "vmax" (la più alta), "spr", "hi", "rec", "reco", "tkw", "pa", "pc",
    "kp", "tch", "drbw"}}."""
    out = {}
    for e in d.get("played") or []:
        u = (MATCHES.get(str(e["id"])) or {}).get("uefa") or {}
        for side in ("home", "away"):
            tid = str(e[side]["id"])
            for x in (u.get("p") or {}).get(side) or []:
                cid = UEFA_PLAYER_IDS.get(x["id"])
                if cid is None:
                    cid = reg_find(x["n"], [tid], x.get("no"))
                    UEFA_PLAYER_IDS[x["id"]] = cid
                if not cid:
                    continue
                o = out.setdefault(cid, {"n": 0})
                o["n"] += 1
                for k, v in x.items():
                    if k in ("id", "n", "no", "pos"):
                        continue
                    o[k] = max(o.get(k, 0), v) if k == "vmax" else round(o.get(k, 0) + v, 3)
    return out
UEFA_PLAYER_IDS = {}   # id UEFA -> id dell'anagrafica (si ricalcola a ogni avvio)


def uefa_out(d):
    """Dati UEFA per le pagine: {"uefaTeams": uefa_teams, "uefaPlayers": {id: totali}} (vuoti se non ci sono)."""
    try:
        return {"uefaTeams": _r(uefa_teams(d), 2), "uefaPlayers": _r(uefa_players(d), 2)}
    except Exception as ex:
        log(f"Dati UEFA per le pagine non preparati: {errtxt(ex)}")
        return {}


def season_projection(d, A, sims=5000):
    """Campionati (03/12/2026): corsa al titolo, alle coppe (in seconda divisione alla promozione) e alla salvezza. Le
    partite che mancano si simulano `sims` volte con i gol attesi di base del modello (model.base_lambdas, la forza
    di oggi) e si conta dove finisce ogni squadra.
    - Il calendario salvato arriva solo a qualche giornata: in un girone all'italiana andata e ritorno le partite
      che mancano sono tutte le coppie (casa, trasferta) non ancora giocate, senza bisogno delle date.
    - Si parte dalla classifica vera, con le penalizzazioni (i punti di ESPN quando le partite giocate tornano).
    - A pari punti: differenza reti, gol fatti, poi a sorte. È un'approssimazione: Serie A e Liga guardano prima gli
      scontri diretti. Gli spareggi (promozione, salvezza) non si simulano: si dà la probabilità di arrivarci.
    - La forza resta quella di oggi per tutto il resto della stagione: mercato, infortuni e cambi di allenatore
      non ci sono, quindi le percentuali estreme vanno prese con prudenza.
    -> {id: {"pts": punti finali medi, "pos": posizione media, "lo"/"hi": posizioni tra cui finisce 9 volte su 10,
    "win": probabilità di arrivare prima, "z": {zona: probabilità}}, "_left": partite che mancano, "_zones": zone in
    ordine di classifica}; None in coppa, a campionato finito o se la classifica non torna con le squadre."""
    table = (d.get("standings") or {}).get("total") or []
    teams = [str(r["team"]["id"]) for r in table]
    n = len(teams)
    if CUP or n < 10 or set(teams) != set(A["T"]):
        return None
    base, played, done = {t: [0, 0, 0] for t in teams}, {t: 0 for t in teams}, set()   # punti, differenza reti, gol fatti
    for e in sorted(d.get("played") or [], key=lambda e: e["start"]):
        h, a = str(e["home"]["id"]), str(e["away"]["id"])
        if e.get("status") != "finished" or e.get("hs") is None or h not in base or a not in base or (h, a) in done:
            continue
        done.add((h, a))
        gh, ga = e["hs"], e["as"]
        for t, gf, gc in ((h, gh, ga), (a, ga, gh)):
            base[t][0] += 3 if gf > gc else 1 if gf == gc else 0
            base[t][1] += gf - gc
            base[t][2] += gf
            played[t] += 1
    for r in table:   # penalizzazioni: valgono i punti della classifica vera, se le partite contate sono le stesse
        t = str(r["team"]["id"])
        if r.get("p") == played[t] and r.get("pts") is not None:
            base[t][0] = r["pts"]
    rest = [(h, a) for h in teams for a in teams if h != a and (h, a) not in done]
    if not rest:
        return None
    zone_of = [zone_at(i + 1, n) for i in range(n)]
    zones = [z for i, z in enumerate(zone_of) if z and z not in zone_of[:i]]
    # per ogni partita la distribuzione di (punti casa, punti ospiti, differenza reti, gol): un numero a caso a partita
    dist = []
    for h, a in rest:
        lh, la = model.base_lambdas(A, h, a)
        ph = [math.exp(-lh) * lh ** k / math.factorial(k) for k in range(9)]
        pa = [math.exp(-la) * la ** k / math.factorial(k) for k in range(9)]
        cum, out, c = [], [], 0.0
        for i in range(9):
            for j in range(9):
                c += ph[i] * pa[j]
                cum.append(c)
                out.append((i, j))
        dist.append((h, a, [x / c for x in cum], out))
    rng = random.Random(7)
    acc = {t: {"pts": 0, "pos": 0, "win": 0, "hist": [0] * n, "z": {z: 0 for z in zones}} for t in teams}
    for _ in range(sims):
        st = {t: list(v) for t, v in base.items()}
        for h, a, cum, out in dist:
            gh, ga = out[min(bisect.bisect_left(cum, rng.random()), 80)]
            sh, sa = st[h], st[a]
            sh[1] += gh - ga; sa[1] += ga - gh; sh[2] += gh; sa[2] += ga
            if gh > ga:
                sh[0] += 3
            elif ga > gh:
                sa[0] += 3
            else:
                sh[0] += 1; sa[0] += 1
        order = sorted(teams, key=lambda t: (-st[t][0], -st[t][1], -st[t][2], rng.random()))
        for i, t in enumerate(order):
            q = acc[t]
            q["pts"] += st[t][0]
            q["pos"] += i + 1
            q["hist"][i] += 1
            if i == 0:
                q["win"] += 1
            if zone_of[i]:
                q["z"][zone_of[i]] += 1
    out = {"_left": len(rest), "_zones": zones, "_sims": sims}
    for t, q in acc.items():
        c, lo, hi = 0, None, None
        for i, k in enumerate(q["hist"]):
            c += k
            if lo is None and c >= .05 * sims:
                lo = i + 1
            if hi is None and c >= .95 * sims:
                hi = i + 1
        out[t] = {"pts": round(q["pts"] / sims, 1), "pos": round(q["pos"] / sims, 1), "lo": lo, "hi": hi, "win": round(q["win"] / sims, 4),
                  "z": {z: round(k / sims, 4) for z, k in q["z"].items()}}
    return out


def cup_projection(d, A, sims=5000):
    """Champions simulata `sims` volte con i gol attesi del modello: fase campionato (le partite che mancano; criteri:
    punti, differenza reti, gol fatti, gol fatti in trasferta, vittorie, vittorie in trasferta, poi a sorte) e poi
    l'eliminazione diretta del formato dal 2024/25. Spareggi: 9ª/10ª contro 23ª/24ª, 11ª/12ª contro 21ª/22ª, 13ª/14ª
    contro 19ª/20ª, 15ª/16ª contro 17ª/18ª. Ottavi: le vincenti degli spareggi delle coppie 15/16, 13/14, 11/12 e 9/10
    contro 1ª/2ª, 3ª/4ª, 5ª/6ª e 7ª/8ª. Tabellone: in ogni metà un quarto tra le vie di 1ª/2ª e 7ª/8ª e uno tra 3ª/4ª e
    5ª/6ª, poi la semifinale tra i due; 1ª e 2ª (come 3ª e 4ª...) stanno in metà diverse. Chi è più in alto in classifica
    gioca il ritorno in casa negli spareggi e negli ottavi; nei quarti e in semifinale lo decide il sorteggio. Andata e
    ritorno, poi supplementari (un terzo dei gol attesi) e rigori a sorte; finale in campo neutro. I turni già
    sorteggiati o giocati (partite di ESPN) si usano come sono, con i risultati veri; quello che il sorteggio non ha
    ancora deciso si sorteggia a ogni simulazione.
    -> {id: {"top8", "po", "out", "pts", "r16", "qf", "sf", "final", "win"}, "_left": partite della fase campionato
    che mancano, "_n": squadre, "_ko": turno a cui è arrivata l'eliminazione diretta}."""
    evs = {str(e["id"]): e for lst in ("played", "live", "next") for e in d.get(lst) or []}.values()
    league = [e for e in evs if e.get("stage") in (None, "league-phase")]
    teams = list(A["T"])
    # serve il calendario intero della fase campionato (8 partite per squadra): con partite mancanti sarebbe sbagliata
    if len(league) < len(teams) * CUP_ROUNDS // 2 or len(teams) < 36:
        return None
    done_ = lambda e: e.get("status") == "finished" and e.get("hs") is not None
    rest = [e for e in league if not done_(e)]
    base = {tid: [0, 0, 0, 0, 0, 0] for tid in teams}   # punti, differenza, gol, gol fuori, vittorie, vittorie fuori

    def add(st, h, a, gh, ga):
        sh, sa = st[h], st[a]
        sh[1] += gh - ga; sa[1] += ga - gh; sh[2] += gh; sa[2] += ga; sa[3] += ga
        if gh > ga:
            sh[0] += 3; sh[4] += 1
        elif ga > gh:
            sa[0] += 3; sa[4] += 1; sa[5] += 1
        else:
            sh[0] += 1; sa[0] += 1
    for e in league:
        h, a = str(e["home"]["id"]), str(e["away"]["id"])
        if done_(e) and h in base and a in base:
            add(base, h, a, e["hs"], e["as"])
    lam_cache = {}

    def lam(h, a, neutral=False):
        k = (h, a, neutral)
        if k not in lam_cache:
            lam_cache[k] = model.base_lambdas(A, h, a, neutral)
        return lam_cache[k]
    rest_l = [(str(e["home"]["id"]), str(e["away"]["id"])) for e in rest if str(e["home"]["id"]) in base and str(e["away"]["id"]) in base]
    # classifica vera a fase campionato finita (ESPN ha anche gli ultimi criteri, come i punti delle avversarie)
    table = (d.get("standings") or {}).get("total") or []
    real_order = [str(r["team"]["id"]) for r in sorted(table, key=lambda r: r["pos"] or 99)] if not rest else None
    if real_order and set(real_order) != set(teams):
        real_order = None
    # eliminazione diretta già sorteggiata: {fase: {coppia: [andata, ritorno]}}
    ko = {}
    for e in evs:
        if e.get("stage") in KO_STAGES:
            pair = frozenset((str(e["home"]["id"]), str(e["away"]["id"])))
            ko.setdefault(e["stage"], {}).setdefault(pair, []).append(e)
    ko_need = {"knockout-round-playoffs": 8, "round-of-16": 8, "quarterfinals": 4, "semifinals": 2, "final": 1}
    ko = {st: v for st, v in ko.items() if len(v) == ko_need[st]}   # un turno conta solo se è sorteggiato tutto
    rng = random.Random(7)

    def pois(l):
        k, p, lim = 0, 1.0, math.exp(-l)
        while True:
            p *= rng.random()
            if p <= lim:
                return k
            k += 1

    def tie(a, b, real=None, final=False):
        """Vincente tra a e b; a gioca l'andata in casa, b il ritorno. real: partite vere di ESPN della coppia."""
        real = sorted(real or [], key=lambda e: e["start"])
        if final:
            e = real[0] if real else None
            if e and done_(e) and e.get("adv"):
                return str(e[e["adv"]]["id"])
            lh, la = lam(a, b, True)
            ga, gb = pois(lh), pois(la)
            if ga == gb:
                ga += pois(lh / 3); gb += pois(la / 3)
            return a if ga > gb else b if gb > ga else rng.choice((a, b))
        if real:
            a = str(real[0]["home"]["id"])
            b = str(real[0]["away"]["id"])
            if len(real) > 1 and done_(real[1]) and real[1].get("adv"):
                return str(real[1][real[1]["adv"]]["id"])
        tot = {a: 0, b: 0}
        for leg, (h, w) in enumerate(((a, b), (b, a))):
            e = real[leg] if real and leg < len(real) else None
            if e and done_(e):
                tot[str(e["home"]["id"])] += e["hs"]; tot[str(e["away"]["id"])] += e["as"]
            else:
                lh, la = lam(h, w)
                tot[h] += pois(lh); tot[w] += pois(la)
        if tot[a] == tot[b]:   # supplementari nel ritorno (in casa di b), poi rigori
            lh, la = lam(b, a)
            tot[b] += pois(lh / 3); tot[a] += pois(la / 3)
        return a if tot[a] > tot[b] else b if tot[b] > tot[a] else rng.choice((a, b))

    def two_leg(seeded, other, stage):
        """Coppia degli spareggi o degli ottavi: ritorno in casa della testa di serie, o le partite vere."""
        real = ko.get(stage, {}).get(frozenset((seeded, other)))
        return tie(other, seeded, real)

    keys = ("top8", "po", "out", "r16", "qf", "sf", "final", "win")
    count = {t: dict.fromkeys(keys, 0) for t in teams}
    pts = dict.fromkeys(teams, 0.0)
    for _ in range(sims):
        if real_order:
            order = real_order
            for t in teams:
                pts[t] += base[t][0]
        else:
            st = {t: list(v) for t, v in base.items()}
            for h, a in rest_l:
                lh, la = lam(h, a)
                add(st, h, a, pois(lh), pois(la))
            order = sorted(st, key=lambda t: (st[t][0], st[t][1], st[t][2], st[t][3], st[t][4], st[t][5], rng.random()), reverse=True)
            for t in teams:
                pts[t] += st[t][0]
        rank = {t: i + 1 for i, t in enumerate(order)}
        for i, t in enumerate(order):
            count[t]["top8" if i < 8 else "po" if i < 24 else "out"] += 1
        # spareggi: per ogni coppia di teste di serie (9/10, 11/12, 13/14, 15/16) le due avversarie (23/24, 21/22...)
        po_win = {}   # indice della coppia (0: 9/10 ... 3: 15/16) -> [vincenti]
        if "knockout-round-playoffs" in ko:
            for pair, legs in ko["knockout-round-playoffs"].items():
                x, y = sorted(pair, key=lambda t: rank[t])
                w = tie(y, x, legs)
                po_win.setdefault(min(3, max(0, (rank[x] - 9) // 2)), []).append(w)
        else:
            for k in range(4):
                seeds, others = order[8 + 2 * k:10 + 2 * k], order[22 - 2 * k:24 - 2 * k]
                if rng.random() < .5:
                    others = others[::-1]
                po_win[k] = [two_leg(s_, o_, "knockout-round-playoffs") for s_, o_ in zip(seeds, others)]
        # ottavi: ogni squadra prende il «seme» della testa di serie del suo ottavo (1-8)
        r16_win = {}   # seme -> vincente
        if "round-of-16" in ko:
            for pair, legs in ko["round-of-16"].items():
                x, y = sorted(pair, key=lambda t: rank[t])
                r16_win[min(rank[x], 8)] = tie(y, x, legs)
                for t in pair:
                    count[t]["r16"] += 1
        else:
            for k, (s1, s2) in enumerate(((7, 8), (5, 6), (3, 4), (1, 2))):
                ws = list(po_win.get(k, []))
                rng.shuffle(ws)
                for seed, w in zip((s1, s2), ws):
                    top = order[seed - 1]
                    count[top]["r16"] += 1
                    count[w]["r16"] += 1
                    r16_win[seed] = two_leg(top, w, "round-of-16")
        # metà del tabellone: per ogni coppia di semi (1/2, 3/4, 5/6, 7/8) uno per metà, a sorte
        half = {}
        for s1, s2 in ((1, 2), (3, 4), (5, 6), (7, 8)):
            hs_ = (0, 1) if rng.random() < .5 else (1, 0)
            half[s1], half[s2] = hs_
        seed_of = {w: sd for sd, w in r16_win.items()}
        for w in r16_win.values():
            count[w]["qf"] += 1
        if "quarterfinals" in ko:
            qf = [(pair, legs) for pair, legs in ko["quarterfinals"].items()]
            qf_w = []
            for pair, legs in qf:
                x, y = sorted(pair)
                qf_w.append((tie(x, y, legs), min(seed_of.get(t, 9) for t in pair)))
        else:
            qf_w = []
            for h_ in (0, 1):
                for g1, g2 in (((1, 2), (7, 8)), ((3, 4), (5, 6))):
                    a_ = next(r16_win[sd] for sd in g1 if half[sd] == h_)
                    b_ = next(r16_win[sd] for sd in g2 if half[sd] == h_)
                    if rng.random() < .5:
                        a_, b_ = b_, a_
                    qf_w.append((tie(a_, b_), min(seed_of[a_], seed_of[b_])))
        for w, _ in qf_w:
            count[w]["sf"] += 1
        if "semifinals" in ko:
            sf_w = [tie(*sorted(pair), legs) for pair, legs in ko["semifinals"].items()]
        else:
            # in ogni semifinale un quarto della via 1/2-7/8 e uno della via 3/4-5/6
            g12 = [w for w, sd in qf_w if sd in (1, 2, 7, 8)]
            g34 = [w for w, sd in qf_w if sd not in (1, 2, 7, 8)]
            if len(g12) != 2 or len(g34) != 2:   # quarti veri che non seguono lo schema: semifinali a sorte
                ws = [w for w, _ in qf_w]
                rng.shuffle(ws)
                g12, g34 = ws[:2], ws[2:]
            elif "quarterfinals" not in ko:
                g34 = [next(w for w, sd in qf_w if sd not in (1, 2, 7, 8) and half[sd] == half[seed_of[x]]) for x in g12]
            else:
                rng.shuffle(g34)
            sf_w = []
            for a_, b_ in zip(g12, g34):
                if rng.random() < .5:
                    a_, b_ = b_, a_
                sf_w.append(tie(a_, b_))
        for w in sf_w:
            count[w]["final"] += 1
        fin = ko.get("final")
        a_, b_ = sf_w
        count[tie(a_, b_, next(iter(fin.values())) if fin else None, final=True)]["win"] += 1
    stage = next((st for st in reversed(KO_STAGES) if st in ko), None)
    return {t: {k: round(c[k] / sims, 3) for k in keys} | {"pts": round(pts[t] / sims, 1)} for t, c in count.items()} | {
        "_left": len(rest_l), "_n": len(teams), "_ko": stage}


async def sources_step(d, now):
    """Understat (xG, xA, pressing, minuti) e Fantacalcio.it (media voto): ogni 6 ore e dopo le partite."""
    if ESPN_XG:   # i dati «Understat» li fa rebuild_stats con le partite ESPN
        return False
    last_end = max((e["start"] + 2.25 * 3600 for e in d.get("played") or []), default=0)
    at = EXTRA.get("usAt", 0)
    if now - at < US_EVERY and not (at < last_end + 3600 <= now):
        return False
    EXTRA["usAt"] = now - US_EVERY + 1800   # se va male, si riprova tra mezz'ora
    save_json(EXTRA_FILE, EXTRA)
    y = season_year(d)
    fermo = None   # Understat che non risponde non deve fermare Fantacalcio.it, che sta nello stesso passo
    try:
        if CUP:   # Understat non ha la Champions: i campionati dei giocatori, per la loro base
            for lg in sorted(set(US_LEAGUES.values())):
                save_json(CACHE / f"understat-{lg}-{y}.json", await us_league_get(lg, y))
                if not (CACHE / f"understat-{lg}-{y - 1}.json").exists():
                    save_json(CACHE / f"understat-{lg}-{y - 1}.json", await us_league_get(lg, y - 1))
        else:
            save_json(us_file(y), await us_get(y))
            for yy in (y - 1, y - 2):   # due stagioni fa: per la base della forza (us_prior2)
                if not us_file(yy).exists():
                    save_json(us_file(yy), await us_get(yy))
        STATUS["usAt"] = time.time()
    except Exception as e:
        fermo = e
    if LEGA["fantacalcio"]:
        try:
            rows = statistiche.parse_fc_stats(await web_text(statistiche.FC_STATS))
            if rows:
                save_json(FC_STATS_FILE, {"at": time.time(), "players": rows})
                STATUS["fcStatsAt"] = time.time()
        except Exception as e:
            log(f"Errore Fantacalcio.it (statistiche): {errtxt(e)}")
    if fermo:
        raise fermo
    EXTRA["usAt"] = now
    save_json(EXTRA_FILE, EXTRA)
    log("Statistiche aggiornate da Understat" + (" e Fantacalcio.it" if LEGA["fantacalcio"] else ""))
    return True


async def espn_rosters(d, now):
    """Rose delle squadre da ESPN, una volta a settimana: servono per riconoscere i giocatori nuovi."""
    if now - EXTRA.get("rosterAt", 0) < ROSTER_EVERY:
        return
    EXTRA["rosterAt"] = now
    rev = {str(v): k for k, v in (ESPNMAP.get("teams") or {}).items()}
    n = 0
    for tid in (d.get("teams") or {}):
        if tid not in rev:
            continue
        j = await espn_get(ESPN_SITE + f"/teams/{rev[tid]}/roster")
        for a in j.get("athletes") or []:
            canon_espn(a.get("id"), a.get("displayName"), tid, a.get("jersey"),
                       ((a.get("position") or {}).get("abbreviation") or "").upper())
            n += 1
    save_json(REG_FILE, REG)
    save_json(EXTRA_FILE, EXTRA)
    refresh_squads(d)
    log(f"Rose aggiornate da ESPN: {n} giocatori")


def refresh_squads(d):
    """Rose correnti dall'anagrafica (servono a riconoscere i giocatori delle formazioni e del fantacalcio)."""
    global SQUADS
    teams = set(d.get("teams") or {})
    SQUADS = {"players": {cid: {"name": x.get("name"), "teamId": int(x["teamId"]), "pos": x.get("pos"), "num": x.get("num")}
                          for cid, x in REG["info"].items() if x.get("teamId") in teams}}
    VERSION["squads"] += 1


def reg_seed(d):
    """Primo avvio: i giocatori già noti (con i loro id) diventano la base dell'anagrafica."""
    if REG["info"]:
        return
    for p in d.get("players") or []:
        REG["info"][str(p["id"])] = {"name": p.get("name"), "teamId": str(p.get("teamId")), "pos": p.get("pos"),
                                     "num": p.get("shirtNumber") or p.get("num")}
    for pid, x in (SQUADS.get("players") or {}).items():
        REG["info"].setdefault(str(pid), {"name": x.get("name"), "teamId": str(x.get("teamId")), "pos": x.get("pos"),
                                          "num": x.get("num")})
    save_json(REG_FILE, REG)


def repair_registry(d):
    """Separa i giocatori che l'anagrafica aveva unito per errore quando bastava il nome di battesimo (es. Lewis Hall
    e Lewis Miley, Gabriel Magalhães e Gabriel Jesus): un id ESPN per persona. Poi riscarica le formazioni delle
    partite con quei giocatori e ricalcola le statistiche. Non fa niente se non trova errori."""
    names = {}
    boxes = [x.get("box") for x in MATCHES.values()] + [v.get("box") for v in (PRIOR.get("refCards") or {}).values()]
    for b in boxes:
        for eid, p in ((b or {}).get("players") or {}).items():
            if p.get("name"):
                names.setdefault(str(eid), p["name"])
    groups = {}
    for eid, cid in REG["espn"].items():
        if eid in names:
            groups.setdefault(str(cid), []).append(eid)
    fixed = set()
    for cid, eids in groups.items():   # due id ESPN nella stessa persona: per ESPN sono sempre due persone
        if len(eids) < 2:
            continue
        info = (REG["info"].get(cid) or {}).get("name")
        keep = max(eids, key=lambda e: (tokens(names[e]) == tokens(info), same_person(names[e], info)))
        for e in eids:
            if e != keep:
                new = str(-int(e))
                REG["espn"][e] = new
                REG["info"][new] = {"name": names[e], "teamId": None, "espnId": e}
                fixed.add(cid)
                log(f"Anagrafica: {names[e]} separato da {names[keep]} (erano uniti per errore)")
    # Understat: i collegamenti fatti con la regola vecchia si rifanno (canon_us li ricalcola alla prossima statistica)
    us_names = {}
    for y in (season_year(d), season_year(d) - 1):
        for p in ((statistiche.understat_parse(load_json(us_file(y), {})) or {}).get("players") or []) if us_file(y).exists() else []:
            us_names[str(p.get("usId"))] = p.get("name")
    for uid, cid in list(REG["us"].items()):
        if uid in us_names and (str(cid) in fixed or not same_person(us_names[uid], (REG["info"].get(str(cid)) or {}).get("name"))):
            del REG["us"][uid]
            fixed.add(str(cid))
    # un id Understat è una persona sola, e viceversa. Fino al 14/10/2026 due compagni con lo stesso cognome potevano
    # finire sullo stesso giocatore (Víctor e Iker Muñoz dell'Osasuna, Alex e Jacob Murphy del Newcastle): resta il nome
    # più vicino (a parità, quello della squadra del giocatore), gli altri si ricollegano con canon_us. Nei campionati
    # senza Understat l'id è quello di ESPN: deve essere lo stesso del giocatore
    us_fixed = 0
    if SHOT_XG:
        for uid, cid in list(REG["us"].items()):
            if str((REG["info"].get(str(cid)) or {}).get("espnId")) != str(uid):
                del REG["us"][uid]
                us_fixed += 1
    else:
        us_full = {}
        for y in (season_year(d), season_year(d) - 1):
            for p in ((statistiche.understat_parse(load_json(us_file(y), {})) or {}).get("players") or []) if us_file(y).exists() else []:
                us_full.setdefault(str(p.get("usId")), p)
        owners = {}
        for uid, cid in REG["us"].items():
            owners.setdefault(str(cid), []).append(uid)
        for cid, uids in owners.items():
            if len(uids) < 2:
                continue
            x = REG["info"].get(cid) or {}

            def fit(uid):
                u = us_full.get(uid)
                if not u:
                    return -1.0
                team = team_by_name(d, (u.get("team") or "").split(",")[-1])
                return reg_score(u.get("name"), x) + (1.0 if team and str(team) == str(x.get("teamId")) else 0.0)
            keep = max(uids, key=fit)
            for uid in uids:
                if uid != keep:
                    log(f"Anagrafica: Understat «{(us_full.get(uid) or {}).get('name')}» staccato da {x.get('name')} "
                        f"(collegato a «{(us_full.get(keep) or {}).get('name')}»)")
                    del REG["us"][uid]
                    us_fixed += 1
    # Opta, stessa regola (Liga: «Pablo García» del Racing era finito su Fran García del Betis, «José Ángel»
    # dell'Espanyol su José Ángel Carmona)
    opta = (load_json(OPTA_FILE, {}) or {}).get("players") or {}
    owners = {}
    for pid, cid in REG.get("opta", {}).items():
        owners.setdefault(str(cid), []).append(pid)
    for cid, pids in owners.items():
        if len(pids) < 2:
            continue
        x = REG["info"].get(cid) or {}

        def fit_o(pid):
            o = opta.get(pid)
            if not o:
                return -1.0
            team = team_by_name(d, o.get("team") or "")
            return reg_score(o.get("name"), x) + (1.0 if team and str(team) == str(x.get("teamId")) else 0.0)
        keep = max(pids, key=fit_o)
        for pid in pids:
            if pid != keep:
                log(f"Anagrafica: Opta «{(opta.get(pid) or {}).get('name')}» staccato da {x.get('name')}")
                del REG["opta"][pid]
                us_fixed += 1
    if us_fixed and not fixed:   # basta rifare le statistiche (anche della stagione scorsa), le formazioni sono giuste
        PRIOR["statsV"] = 1
        d["v"] = None
        save_json(REG_FILE, REG)
        save_json(PRIOR_FILE, PRIOR)
        return
    if not fixed:
        return
    # formazioni salvate con l'id sbagliato: si riscaricano da ESPN; statistiche di questa stagione e della scorsa da rifare
    for x in MATCHES.values():
        lu = x.get("lineups") or {}
        ids = {str(p.get("id")) for s in ("home", "away") for k in ("starters", "subs") for p in ((lu.get(s) or {}).get(k) or [])}
        if ids & fixed:
            x.pop("final", None)
            x["espnAt"] = 0
    PRIOR["statsV"] = 1
    d["v"] = None
    save_json(REG_FILE, REG)
    save_json(MATCH_FILE, MATCHES)
    save_json(PRIOR_FILE, PRIOR)
    VERSION["matches"] += 1


def role_clash(cid, us_pos):
    """Ruoli che non possono essere della stessa persona: portiere nell'anagrafica e difensore, centrocampista o
    attaccante su Understat, o il contrario («S», solo subentrato, non dice il ruolo). Esempio: l'«Álvaro Fernández»
    di Understat è il terzino Álvaro Carreras del Real Madrid, non il portiere omonimo di un'altra squadra."""
    parts = set((us_pos or "").split())
    gk, out = "GK" in parts, bool(parts & {"D", "M", "F"})
    reg_gk = (REG["info"].get(str(cid)) or {}).get("pos") == "G"
    return (reg_gk and out and not gk) or (not reg_gk and gk and not out)


def canon_us(u, team_of_title):
    """Giocatore Understat -> id dell'anagrafica: mai una persona con un ruolo incompatibile, né una già collegata a un
    altro id Understat (un id è una persona sola: «Víctor Muñoz» non può diventare il compagno «Iker Muñoz»). Nei
    campionati senza Understat (e in coppa) l'id è quello di ESPN, quindi il collegamento è esatto."""
    if SHOT_XG:
        cid = REG["espn"].get(str(u["usId"]))
        if cid is not None:
            REG["us"][u["usId"]] = cid
        return cid
    cid = REG["us"].get(u["usId"])
    if cid is not None and role_clash(cid, u.get("usPos")):   # collegamento sbagliato salvato prima del controllo
        REG["us"].pop(u["usId"], None)
        cid = None
    if cid is None:
        owned = {c for k, c in REG["us"].items() if k != u["usId"]}
        teams = [team_of_title(t) for t in (u.get("team") or "").split(",")]
        cid = reg_find(u["name"], teams, skip=owned)
        if cid is None or role_clash(cid, u.get("usPos")):
            cid = reg_find(u["name"], None, need=8.0, skip=owned)
        if cid is None or role_clash(cid, u.get("usPos")):
            return None
        REG["us"][u["usId"]] = cid
    return cid


def fc_fits(f, cid, alt=None):
    """Il giocatore di Fantacalcio.it f può essere cid? Portiere solo con portiere (Pietro Terracciano non è il
    difensore Filippo) e, se c'è, l'iniziale del nome giusta («Oyono J.» non è Anthony Oyono)."""
    x = REG["info"].get(str(cid)) or {}
    if x.get("pos") and (f.get("role") == "p") != (x["pos"] == "G"):
        return False
    m = re.search(r"\s([A-Z])\.$", f.get("name") or "")
    full = [t for t in (model.norm_tokens(n) for n in [x.get("name")] + list((alt or {}).get(str(cid)) or ())) if len(t) >= 2]
    return not m or not full or any(t[0].startswith(m.group(1).lower()) for t in full)


def canon_fc(f, tid, alt=None):
    """Giocatore di Fantacalcio.it (es. "Martinez L.") -> id dell'anagrafica: della sua squadra, non già collegato a un
    altro giocatore di Fantacalcio.it, e che torna con fc_fits. alt: altri nomi dello stesso giocatore (Understat:
    «Alhassane» è Abdel Rahim, «Zambo Anguissa» è Frank Anguissa)."""
    cid = REG["fc"].get(f["fcId"])
    if cid is not None and not fc_fits(f, cid, alt):   # collegamento sbagliato salvato prima del controllo
        REG["fc"].pop(f["fcId"], None)
        cid = None
    if cid is None:
        owned = {c for k, c in REG["fc"].items() if k != f["fcId"]}
        cands = [{"id": c, "name": n, "minutesPlayed": 0} for c, x in REG["info"].items()
                 if str(x.get("teamId")) == str(tid) and c not in owned and fc_fits(f, c, alt)
                 for n in [x.get("name")] + list((alt or {}).get(c) or ())
                 + ([" ".join([x.get("name") or ""] + list(alt[c]))] if (alt or {}).get(c) else [])]
        # «N'Dicka» = Ndicka, «Ederson D.S.» = Ederson
        for name in dict.fromkeys((f["name"], f["name"].replace("'", ""), re.sub(r"\s+(?:[A-Z]\.){2,}$", "", f["name"]))):
            p = model.match_roster_player({"name": name}, cands)
            if p:
                cid = REG["fc"][f["fcId"]] = p["id"]
                break
    return cid


US_FIELDS = ["minutesPlayed", "goals", "assists", "expectedGoals", "expectedAssists", "totalShots", "keyPasses",
             "yellowCards", "redCards", "npg", "npxG", "xGChain", "xGBuildup"]


def build_players(results, boxes, us, team_of_title, current):
    """Giocatori della stagione: partite ESPN + totali Understat (+ voti di Fantacalcio.it per quella in corso)."""
    out = {}
    for eid, s in statistiche.player_season(results, boxes).items():
        cid = canon_espn(eid, s.get("name"), s.get("teamId"), s.get("num"), s.get("espnPos"), move=current)
        x = REG["info"].get(cid) or {}
        p = out.setdefault(cid, {"id": int(cid), "name": x.get("name") or s.get("name")})
        p["teamId"] = int(s["teamId"])
        p["pos"] = x.get("pos") or pos_from_code(s.get("espnPos"))
        if current and x.get("num"):
            p["num"] = x["num"]
        for k, v in s.items():
            if isinstance(v, (int, float)) and not isinstance(v, bool):
                p[k] = p.get(k, 0) + v
        p["appearancesEspn"] = p.get("appearances", 0)
    def merge(cid, u):
        x = REG["info"].get(cid) or {}
        p = out.setdefault(cid, {"id": int(cid), "name": x.get("name") or u["name"], "pos": x.get("pos"),
                                 "teamId": int(team_of_title(u["team"].split(",")[-1]) or x.get("teamId") or 0)})
        p.update({k: u[k] for k in US_FIELDS if u.get(k) is not None})
        p["appearances"] = max(p.get("appearances") or 0, int(u.get("appearances") or 0))
        # i conti di Understat come li dà Understat (sources_compare li confronta con ESPN e le altre fonti)
        p["srcUs"] = [u.get("minutesPlayed"), u.get("goals"), u.get("assists"), u.get("yellowCards"), u.get("redCards")]
        linked.add(cid)

    linked, pending = set(), []
    for u in (us or {}).get("players") or []:
        cid = canon_us(u, team_of_title)
        if cid is None:
            pending.append(u)
        else:
            merge(cid, u)
    # Understat con un nome diverso da ESPN («Valde» e Víctor Valdepeñas, «Franck Zambo» e Frank Anguissa, «Djené
    # Dakonam» e Djené, «Álvaro Fernández» e Álvaro Carreras): nella stessa squadra, l'unico giocatore ESPN ancora senza
    # Understat con quasi gli stessi minuti (le due fonti differiscono di pochi minuti di recupero: 18 al massimo nei
    # collegamenti per nome) e un ruolo compatibile; a parità, quello del reparto indicato da Understat
    for u in pending:
        t, team = int(u.get("minutesPlayed") or 0), team_of_title((u.get("team") or "").split(",")[-1])
        if t < 30 or not team or "," in (u.get("team") or ""):
            continue
        owned = {c for k, c in REG["us"].items() if k != u["usId"]}
        near = [cid for cid, p in out.items() if cid not in linked and cid not in owned and str(p.get("teamId")) == str(team)
                and p.get("minutesEspn") is not None and abs(p["minutesEspn"] - t) <= max(20, .08 * t)
                and not role_clash(cid, u.get("usPos"))]
        same = [cid for cid in near if (out[cid].get("pos") or "") in (u.get("usPos") or "").split()]
        pick = near if len(near) == 1 else same if len(same) == 1 else []
        if pick:
            REG["us"][u["usId"]] = pick[0]
            merge(pick[0], u)
    if current:   # Opta: xG e xA diventano la media di Understat e Opta (due modelli indipendenti), più le statistiche nuove
        words = {}   # per gli omonimi di canon_opta, senza passare tutta l'anagrafica per ogni giocatore
        for c, x in REG["info"].items():
            for t in tokens(x.get("name")):
                words.setdefault((str(x.get("teamId")), t), set()).add(c)
        mins = {c: p.get("minutesEspn") for c, p in out.items()}
        tids = {}   # squadra di Opta -> id, cercata una volta sola
        opta_team = lambda t: tids[t] if t in tids else tids.setdefault(t, team_of_title(t))

        def add_opta(p, o):
            # Opta si aggiorna una volta al giorno, Understat e la cronaca ESPN entro un'ora: dopo una giornata Opta
            # può avere una partita in meno (Champions, 14/10/2026: Lautaro 0,32 xG su 90' per Opta, 2,92 su 180'
            # dalla cronaca). La media dei due xG si fa solo sugli stessi minuti; i numeri solo di Opta (contrasti,
            # duelli...) si dividono per i minuti di Opta (minutesOpta)
            om = o.get("mins_played")
            p["minutesOpta"] = om
            p["srcOpta"] = [om, o.get("goals"), o.get("assists"), o.get("yellows"), o.get("reds")]
            same = om is not None and abs(om - (p.get("minutesPlayed") or 0)) <= 45
            for k, ok in (("expectedGoals", "xg"), ("expectedAssists", "xa")):
                if o.get(ok) is not None:
                    p[k + "Opta"] = o[ok]
                    if p.get(k) is None:
                        p[k] = o[ok]
                    elif same:
                        p[k] = (p[k] + o[ok]) / 2
            for k, ok in (("chancesCreated", "chances_created"), ("tackles", "tackles"), ("interceptions", "interceptions"),
                          ("recoveries", "recoveries"), ("blocks", "blocks"), ("clearances", "clearances"),
                          ("aerialDuels", "aerial_duels"), ("aerialWon", "aerial_duels_won"), ("groundDuels", "ground_duels"),
                          ("groundWon", "ground_duels_won"), ("progCarries", "progressive_carries"),
                          ("goalsPrevented", "goals_prevented"), ("xgotConceded", "xgot_conceded"), ("foulsOpta", "fouls_commited")):
                if o.get(ok) is not None:
                    p[k] = o[ok]
        waiting = []
        for pid, o in ((load_json(OPTA_FILE, {}) or {}).get("players") or {}).items():
            cid = canon_opta(pid, o, opta_team, words, mins)
            if cid is None:
                waiting.append((pid, o))
            elif out.get(cid):
                add_opta(out[cid], o)
        # Opta con un nome diverso da ESPN (Shakhtar: «Pedro Henrique» e «Vinícius Tobias» sono i difensori che ESPN
        # chiama «Pedrinho» e «Vinicius Augusto»; Fiorentina: «Pote» è Pedro Gonçalves): come per Understat, nella stessa
        # squadra l'unico giocatore ESPN ancora senza Opta con quasi gli stessi minuti, le stesse presenze (contro le
        # coincidenze di minuti) e un ruolo compatibile (portiere con portiere); tra più candidati vale il ruolo di Opta,
        # poi gol e gialli uguali (i due difensori dello Shakhtar hanno giocato tutti i 270', uno solo ha segnato)
        taken = set(REG["opta"].values())
        for pid, o in waiting:
            t, team, role = int(o.get("mins_played") or 0), opta_team(o.get("team")), OPTA_POS.get(o.get("pos"))
            if t < 30 or not team:
                continue
            near = [cid for cid, p in out.items() if cid not in taken and str(p.get("teamId")) == str(team)
                    and p.get("minutesEspn") is not None and abs(p["minutesEspn"] - t) <= max(20, .08 * t)
                    and p.get("appearancesEspn") == o.get("apps") and (role is None or (p.get("pos") == "G") == (role == "G"))]
            fit = lambda c: (out[c].get("pos") != role, (out[c].get("goalsEspn") or 0) != (o.get("goals") or 0),
                             (out[c].get("yellowCardsEspn") or 0) != (o.get("yellows") or 0))
            low = min(map(fit, near), default=None)
            best = [c for c in near if fit(c) == low]
            if len(best) == 1:
                REG["opta"][pid] = best[0]
                taken.add(best[0])
                log(f"Anagrafica: Opta «{o['name']}» collegato a {out[best[0]].get('name')} con i minuti")
                add_opta(out[best[0]], o)
    # Conti dei giocatori dai tabellini ESPN (che tornano con la classifica e con gli eventi delle partite). Se ci sono
    # i tabellini di tutte le partite, minuti, presenze, gol, assist, tiri e cartellini vengono SEMPRE da ESPN; a
    # Understat e alla cronaca restano xG, xA e passaggi chiave (rimedio 10 del 03/12/2026: prima ESPN valeva solo con
    # più di 45 minuti o gol diversi, e chi aveva una partita breve in meno in Understat restava con minuti, tiri e
    # gialli incompleti: 217 giocatori su 4.977 sul sito, David Neres 123' e 0 gialli invece di 161' e 1).
    # Understat che conta una partita due volte (Liga 2026/27, Villarreal-Deportivo del 5/9: 9 presenze e 810 minuti in
    # 8 partite, un gol in più a Pépé, Aubameyang e Luismi Cruz): con minuti (oltre 45) o gol diversi gli xG di
    # Understat si riportano anche agli stessi minuti di ESPN. Con meno minuti in Understat gli xG restano quelli misurati.
    all_boxes = all(boxes.get(str(e["id"])) for e in results if e.get("hs") is not None)
    for p in out.values():
        em, um = p.get("minutesEspn"), p.get("minutesPlayed")
        if not all_boxes or em is None or um is None:   # senza Understat i conti ESPN li mette il giro qui sotto
            continue
        if abs(um - em) > 45 or (p.get("goals") or 0) != (p.get("goalsEspn") or 0):
            k = min(1.0, em / um) if um else 1.0
            for f in ("expectedGoals", "expectedAssists", "npxG", "keyPasses", "xGChain", "xGBuildup"):
                if p.get(f) is not None:
                    p[f] = p[f] * k
            # sugli stessi minuti di Opta la media dei due xG, saltata sopra perché i minuti di Understat non tornavano
            om = p.get("minutesOpta")
            if om is not None and abs(om - um) > 45 and abs(om - em) <= 45:
                for f in ("expectedGoals", "expectedAssists"):
                    if p.get(f) is not None and p.get(f + "Opta") is not None:
                        p[f] = (p[f] + p[f + "Opta"]) / 2
        if p.get("npg") is not None:
            p["npg"] = max(0, p["npg"] - ((p.get("goals") or 0) - (p.get("goalsEspn") or 0)))
        p.update(minutesPlayed=em, goals=p.get("goalsEspn", 0), assists=p.get("assistsEspn", 0), totalShots=p.get("shotsEspn", 0),
                 yellowCards=p.get("yellowCardsEspn", 0), redCards=p.get("redCardsEspn", 0),
                 appearances=p.get("appearancesEspn", p.get("appearances")))
    for p in out.values():
        # dove Understat non c'è, valgono i conti delle partite ESPN
        for k, src in (("minutesPlayed", "minutesEspn"), ("goals", "goalsEspn"), ("assists", "assistsEspn"),
                       ("totalShots", "shotsEspn"), ("yellowCards", "yellowCardsEspn"), ("redCards", "redCardsEspn")):
            if p.get(k) is None:
                p[k] = p.get(src, 0)
        p.setdefault("pos", "M")
        p["pos"] = p["pos"] or "M"
    return out


def espn_understat(d, y):
    """Campionato senza Understat: la stagione y (in corso o scorsa) nel formato di Understat, fatta con le partite ESPN
    (statistiche.understat_from_espn). La scorsa solo quando ci sono i tiri di quasi tutte le partite."""
    if y == season_year(d):
        results = [e for e in d.get("played") or [] if e.get("hs") is not None]
        shots = {str(e["id"]): letture.us_like(((MATCHES.get(str(e["id"])) or {}).get("ev") or {}).get("ev"), bz_of(e["id"])) for e in results}
        if LEGA.get("bzz_xg"):   # spento: gli xG di stagione dai tiri di Bzzoiro dove ESPN non ha la cronaca (vedi LEGHE)
            for mid, sh in shots.items():
                if not (sh["home"] or sh["away"]) and bz_us(mid):
                    shots[mid] = bz_us(mid)[1]
        boxes = {str(e["id"]): (MATCHES.get(str(e["id"])) or {}).get("box") for e in results}
        names = {str(r["team"]["id"]): r["team"]["name"] for r in (d.get("standings") or {}).get("total") or []}
    else:
        rc = PRIOR.get("refCards") or {}
        results = [x for x in PRIOR.get("results") or [] if x.get("hs") is not None]
        if not results or sum(1 for x in results if "shots" in rc.get(str(x.get("espn")), {})) < .95 * len(results):
            return None
        shots = {str(x["id"]): rc.get(str(x.get("espn")), {}).get("shots") for x in results}
        boxes = {str(x["id"]): rc.get(str(x.get("espn")), {}).get("box") for x in results}
        names = {str(r["team"]["id"]): r["team"]["name"] for r in (PRIOR.get("standings") or {}).get("total") or []}
    out = statistiche.understat_from_espn(results, {k: v for k, v in shots.items() if v}, boxes, names)
    return out if out["teams"] else None   # senza cronaca tiro per tiro (Turchia) niente xG: meglio nessun dato che zeri


async def relegated_step(d, now):
    """Seconde divisioni: le squadre retrocesse dalla prima divisione alla fine della stagione scorsa, dalla classifica
    finale di ESPN (una richiesta a stagione). Il modello dà loro una base diversa da quella delle neopromosse
    (model.REL_TOP): le une vengono dalla serie superiore, le altre da quella inferiore."""
    y = season_year(d)
    if LEGA.get("div") != 2 or not LEGA.get("top") or PRIOR.get("relegatedY") == y or not PRIOR.get("standings"):
        return
    j = await espn_get(f"{ESPN_SOCCER}/{LEGA['top']}/standings".replace("/site/v2/", "/v2/"), season=str(y - 1))
    ch = j.get("children") or []
    was_top = {str(e["team"]["id"]) for e in ((ch[0].get("standings") if ch else j.get("standings")) or {}).get("entries") or []
               if e.get("team")}
    if len(was_top) < 16:
        raise RuntimeError(f"classifica {LEGA['top']} {y - 1}: {len(was_top)} squadre")
    PRIOR["relegated"] = sorted(t for t in (d.get("teams") or {}) if t in was_top)
    PRIOR["relegatedY"] = y
    save_json(PRIOR_FILE, PRIOR)
    names = [d["teams"][t]["team"]["name"] for t in PRIOR["relegated"]]
    log(f"Retrocesse dalla prima divisione: {', '.join(names) or 'nessuna'}")


def league_more():
    """Voci della lega per le pagine, solo dove servono (le leghe di prima non cambiano): seconda divisione, giornate
    della fase campionato e nome breve della coppa."""
    return {k: LEGA[src] for k, src in (("div", "div"), ("cupRounds", "rounds"), ("short", "short")) if LEGA.get(src)}


def no_xg():
    """Campionato senza xG: né Understat né la cronaca tiro per tiro di ESPN (in Turchia ESPN ha solo gol, cartellini
    e cambi). I pronostici usano gol e tiri in porta, e le letture delle partite non ci sono."""
    return ESPN_XG and not us_file(season_year(STATE["data"] or {})).exists()


def team_extra_stats(d):
    """Statistiche di squadra che non sono nei tabellini: duelli aerei e a terra e palloni recuperati di Opta (i giocatori
    sommati per squadra) e, in Champions, i recuperi nella metà campo avversaria e i tocchi nell'area avversaria dei dati
    ufficiali UEFA. Servono allo stile di gioco (fisicità, pressing, baricentro)."""
    agg = {}
    for p in d.get("players") or []:
        a = agg.setdefault(str(p.get("teamId")), {})
        for k in ("aerialDuels", "aerialWon", "groundDuels", "groundWon", "recoveries"):
            if p.get(k) is not None:
                a[k] = a.get(k, 0) + p[k]
        if p.get("minutesOpta"):   # partite contate da Opta (che può averne una in meno): 990 minuti a partita
            a["optaN"] = a.get("optaN", 0) + p["minutesOpta"] / 990
    if CUP:
        for e in d.get("played") or []:
            t = ((MATCHES.get(str(e["id"])) or {}).get("uefa") or {}).get("t") or {}
            if not t.get("home") or not t.get("away"):
                continue
            for side, opp in (("home", "away"), ("away", "home")):
                a = agg.setdefault(str(e[side]["id"]), {})
                a["uefaN"] = a.get("uefaN", 0) + 1
                a["uefaReco"] = a.get("uefaReco", 0) + (t[side].get("reco") or 0)
                a["uefaBox"] = a.get("uefaBox", 0) + (t[side].get("box") or 0)
                a["uefaBoxA"] = a.get("uefaBoxA", 0) + (t[opp].get("box") or 0)
    for tid, o in (d.get("teams") or {}).items():
        st = o.setdefault("stats", {"matches": 0})
        for k in ("aerialDuels", "aerialWon", "groundDuels", "groundWon", "recoveries", "optaN", "uefaN", "uefaReco", "uefaBox", "uefaBoxA"):
            st.pop(k, None)
        st.update(agg.get(tid) or {})


def rebuild_stats(d):
    """Ricalcola le statistiche della stagione in corso (e della scorsa, quando ci sono tutte le partite)."""
    y = season_year(d)
    for eid in us_pulisci():
        e = next((e for e in d.get("played") or [] if str(e["id"]) == eid), None)
        if e:
            registra(f"{nome_partita(e)}: giocatori e tiri doppi su Understat", "righe doppie tolte dalla partita e dai totali della stagione", time.time())
    if SHOT_XG:
        cur = espn_understat(d, y)
        if cur:
            save_json(us_file(y), cur)
        else:
            us_file(y).unlink(missing_ok=True)
        if ESPN_XG and not us_file(y - 1).exists():
            prev = espn_understat(d, y - 1)
            if prev:
                save_json(us_file(y - 1), prev)
    us_raw = us_season(d) if us_file(y).exists() else None
    us = statistiche.understat_parse(us_raw) if us_raw is not None else None
    legami = dict(REG["us"])   # quelli usati da us_season per completare i totali
    STATUS["usSquadre"] = squadre_confuse(d, (us or {}).get("teams") or {}) if LEGA["understat"] and not CUP else []
    STATUS["usFill"] = (us_raw or {}).get("fill") or 0
    fc = (load_json(FC_STATS_FILE, {}) or {}).get("players") or []
    results = [e for e in d.get("played") or [] if e.get("hs") is not None]
    venue_standings(d)
    boxes = {str(e["id"]): (MATCHES.get(str(e["id"])) or {}).get("box") for e in results}
    boxes = {k: v for k, v in boxes.items() if v}
    team_of = lambda title: team_by_name(d, title)
    if LEGA["understat"]:   # collegamenti Understat confermati (o corretti) dai minuti di ogni partita
        exact = us_links_by_minutes(d)
        us_names = {u["usId"]: u.get("name") for u in (us or {}).get("players") or []}
        conflicts, conf_ids = [], []   # conf_ids: [id Understat, giocatore per nome, per minuti], per verifica.py
        for uid, cid in exact.items():
            old = REG["us"].get(uid)
            if old is not None and old != cid and reg_score(us_names.get(uid) or "", REG["info"].get(str(old)) or {}) >= 8:
                # nome identico nella stessa anagrafica: i minuti non lo scavalcano, si segnala
                conflicts.append(f"{us_names.get(uid)}: per nome è {(REG['info'].get(str(old)) or {}).get('name')}, "
                                 f"per minuti {(REG['info'].get(cid) or {}).get('name')}")
                conf_ids.append([uid, old, cid])
                continue
            if old != cid:
                rivals = [k for k, c in REG["us"].items() if c == cid and k != uid and k not in exact]
                strong = [k for k in rivals if reg_score(us_names.get(k) or "", REG["info"].get(cid) or {}) >= 8]
                if strong:   # il giocatore ha già un Understat con il suo stesso nome: si segnala, non si stacca
                    conflicts.append(f"{us_names.get(uid)}: per minuti è {(REG['info'].get(cid) or {}).get('name')}, "
                                     f"che per nome è già {us_names.get(strong[0])}")
                    conf_ids.append([strong[0], cid, None])
                    continue
                for k in rivals:
                    del REG["us"][k]   # un altro id Understat sullo stesso giocatore: i minuti dicono di no
                log(f"Anagrafica: Understat {uid} collegato a {(REG['info'].get(cid) or {}).get('name')} con i minuti "
                    f"(prima {(REG['info'].get(str(REG['us'].get(uid))) or {}).get('name')})")
                REG["us"][uid] = cid
        played_us = sum(1 for u in (us or {}).get("players") or [] if (u.get("minutesPlayed") or 0) > 0)
        STATUS["usLinks"] = {"minutes": len(exact) - len(conflicts), "players": played_us, "conflicts": conflicts[:10], "ids": conf_ids[:10]}
    ts = statistiche.team_season(results, boxes, (us or {}).get("teams"), team_of, (us or {}).get("players"))
    for tid, o in (d.get("teams") or {}).items():
        o["stats"] = ts.get(tid) or {"matches": 0}
    players = build_players(results, boxes, us, team_of, True)
    if STATUS["usFill"] and REG["us"] != legami:
        # collegamenti nuovi o corretti in questo giro: i totali completati con ESPN si rifanno subito, se no al giocatore
        # mancano quelle partite fino al giro dopo (19/12/2026: Altimira, «Adrià Alti» per Understat, 387 minuti invece di 837)
        us = statistiche.understat_parse(us_season(d))
        ts = statistiche.team_season(results, boxes, us.get("teams"), team_of, us.get("players"))
        for tid, o in (d.get("teams") or {}).items():
            o["stats"] = ts.get(tid) or {"matches": 0}
        players = build_players(results, boxes, us, team_of, True)
    alt = {}   # nomi di Understat dei giocatori, per riconoscere quelli di Fantacalcio.it
    for u in (us or {}).get("players") or []:
        c = REG["us"].get(u["usId"])
        if c is not None and u.get("name") and u["name"] != (REG["info"].get(str(c)) or {}).get("name"):
            alt.setdefault(str(c), []).append(u["name"])
    for f in fc:
        tid = team_by_name(d, f["teamSlug"].replace("-", " "))
        cid = canon_fc(f, tid, alt) if tid else None
        if cid in players:
            voted = bool(f.get("pv"))   # senza partite a voto Fantacalcio.it scrive 0: non è un voto
            players[cid].update(rating=f.get("mv") if voted else None, ratingPV=f.get("pv"),
                                fantamedia=f.get("fm") if voted else None, fcRole=f.get("role"),
                                srcFc=[None, f.get("gol"), f.get("ass"), f.get("amm"), f.get("esp")])
    d["players"] = sorted(players.values(), key=lambda p: -(p.get("minutesPlayed") or 0))
    team_extra_stats(d)
    try:
        d["compare"] = sources_compare(d)
    except Exception as ex:
        log(f"Confronto tra le fonti non fatto: {errtxt(ex)}")
    if CUP:   # la base dei giocatori sono i loro campionati (al posto della stagione scorsa della competizione)
        PRIOR["players"] = cup_prior_players(d)
        PRIOR["statsV"] = 2
        save_json(PRIOR_FILE, PRIOR)
    d["v"] = DATA_VERSION
    d["fullAt"] = d["updatedAt"] = time.time()
    d["sources"] = {"matches": len(boxes), "played": len(results), "understat": bool(us), "fantacalcio": len(fc)}
    STATUS["statsAt"] = d["fullAt"]
    # stagione scorsa, con le stesse fonti (una volta sola, quando ci sono tutte le partite)
    rc = PRIOR.get("refCards") or {}
    pres = [x for x in PRIOR.get("results") or [] if x.get("hs") is not None]
    pbox = {str(x["id"]): (rc.get(str(x.get("espn"))) or {}).get("box") for x in pres}
    pbox = {k: v for k, v in pbox.items() if v}
    # campionati senza cronaca dei tiri (Turchia, Serie B, Liga 2): il file della stagione scorsa nel formato di
    # Understat non nasce mai (espn_understat), ma la stagione scorsa si rifà lo stesso dai tabellini, senza xG. Prima
    # del 02/12/2026 in una lega nuova di questo tipo non si rifaceva, e il modello restava senza base
    no_shots = (ESPN_XG and not us_file(y - 1).exists() and bool(pres)
                and sum(1 for x in pres if any(((rc.get(str(x.get("espn"))) or {}).get("shots") or {}).get(sd)
                                               for sd in ("home", "away"))) < .05 * len(pres))
    if LEGA_KEY == "ligue1" and not PRIOR.get("parigiV"):   # anche nella stagione scorsa gli xG del Paris FC andavano al PSG
        PRIOR.update(statsV=1, parigiV=1)
    if PRIOR.get("statsV") != 2 and pres and len(pbox) >= .95 * len(pres) and (us_file(y - 1).exists() or no_shots):
        pus = statistiche.understat_parse(load_json(us_file(y - 1), {})) if us_file(y - 1).exists() else None
        pteams = {str(r["team"]["id"]): r["team"] for r in (PRIOR.get("standings") or {}).get("total") or []}

        def pteam_of(title):
            return squadra_per_nome(pteams.values(), title)
        PRIOR["teamsSofascore"] = PRIOR.get("teamsSofascore") or PRIOR.get("teams")
        PRIOR["playersSofascore"] = PRIOR.get("playersSofascore") or PRIOR.get("players")
        PRIOR["teams"] = statistiche.team_season(pres, pbox, (pus or {}).get("teams"), pteam_of, (pus or {}).get("players"))
        PRIOR["players"] = list(build_players(pres, pbox, pus, pteam_of, False).values())
        PRIOR["statsV"] = 2
        save_json(PRIOR_FILE, PRIOR)
        log(f"Stagione {PRIOR.get('year')} ricalcolata con ESPN{' e Understat' if pus else ''}: {len(PRIOR['players'])} giocatori")
    save_json(REG_FILE, REG)
    save_json(DATA_FILE, d)


def site_conf():
    """Dove pubblicare il sito. Su GitHub Actions: nel ramo "sito", già scaricato nella cartella del sito.
    Sul Mac: da sito.json, {"remote": ..., "branches": [...]}; con "cloud": true lo pubblica solo GitHub Actions."""
    if CLOUD:
        return {"branches": ["sito"]} if (SITE_ROOT / ".git").exists() else {}
    c = load_json(SITE_CONF, {}) or {}
    return c if c.get("remote") and not c.get("cloud") else {}


async def site_step():
    """Carica su GitHub la versione tascabile. Su GitHub Actions a ogni aggiornamento (ogni 15 minuti), anche
    senza novità; dal Mac solo quando c'è qualcosa di nuovo, al massimo ogni 15 minuti."""
    conf = site_conf()
    now = time.time()
    if not conf or (not CLOUD and now - EXTRA.get("siteAt", 0) < SITE_EVERY):
        return
    EXTRA["siteAt"] = now
    save_json(EXTRA_FILE, EXTRA)
    snap = load_json(SNAPSHOT_FILE, None)
    if not snap:
        return
    sig = sito.firma(snap)
    if sig == EXTRA.get("siteSig") and not CLOUD:
        return

    # loghi che mancano ancora: da ESPN. Su GitHub non c'è lo strumento che li riduce (sito.riduci copia l'originale da
    # 500 pixel, fino a 130 KB l'uno: revisione del 03/12/2026), quindi lì si chiedono a ESPN già a 96 pixel, e quelli
    # oltre LOGO_PX già pubblicati si riscaricano piccoli una volta.
    # 06/12/2026: anche quelli a 96 pixel ma pesanti (oltre LOGO_KB, rifatti con sips, circa 9 KB l'uno) si riscaricano
    # una volta da ESPN, che li dà compressi meglio (3-6 KB): «logoLeggeri» ricorda quelli già provati
    leggeri = set(EXTRA.get("logoLeggeri") or [])
    for tid in snap.get("teams") or {}:
        dst, src = SITE_DIR / "loghi" / f"{tid}.png", IMGDIR / f"team-{tid}.png"
        manca = not dst.exists() and not any((IMGDIR / f"team-{tid}.{ext}").exists() for ext in IMG_TYPES)
        grande = CLOUD and max(png_side(dst), png_side(src)) > LOGO_PX
        pesante = CLOUD and not grande and dst.exists() and dst.stat().st_size > LOGO_KB * 1024 and str(tid) not in leggeri
        if (manca or grande or pesante) and img_url("team", tid):
            try:
                async with HTTP["espn"].get(img_url("team", tid, small=CLOUD), timeout=aiohttp.ClientTimeout(total=15)) as r:
                    body = await r.read() if r.status == 200 else b""
                if pesante:
                    leggeri.add(str(tid))
                    if body[:8] == b"\x89PNG\r\n\x1a\n" and png_side(body) <= LOGO_PX and len(body) < dst.stat().st_size:
                        src.write_bytes(body)
                        dst.unlink()   # sito.loghi lo ricopia da quello leggero
                elif body[:8] == b"\x89PNG\r\n\x1a\n" and (manca or png_side(body) <= LOGO_PX):
                    src.write_bytes(body)
                    if grande and dst.exists():
                        dst.unlink()   # sito.loghi lo ricopia da quello piccolo
            except (aiohttp.ClientError, asyncio.TimeoutError):
                pass
    if leggeri:
        EXTRA["logoLeggeri"] = sorted(leggeri)

    def work():
        if conf.get("remote"):
            sito.collega(SITE_ROOT, conf["remote"])
        sito.prepara(SITE_DIR, snap, IMGDIR, LEGA["name"])
        return sito.pubblica(SITE_ROOT, conf.get("branches") or ["main"])
    ok, out = await asyncio.to_thread(work)
    if ok:
        EXTRA["siteSig"] = sig
        STATUS["siteAt"] = now
        STATUS.pop("err_sito", None)
        log("Sito aggiornato su GitHub")
    else:
        STATUS["err_sito"] = out[-300:]
        EXTRA["siteAt"] = now - SITE_EVERY + 180   # dopo un errore (es. token appena rinnovato) si riprova tra 3 minuti
        log(f"Sito non aggiornato: {out[-200:]}")
        gh_note(f"Sito non aggiornato: {out[-200:]}", "warning")
    save_json(EXTRA_FILE, EXTRA)


def stats_signature(d):
    rc = PRIOR.get("refCards") or {}
    return (sum(1 for e in d.get("played") or [] if (MATCHES.get(str(e["id"])) or {}).get("box")),
            sum(1 for e in d.get("played") or [] if (MATCHES.get(str(e["id"])) or {}).get("ev")),   # cronache: seconda fonte degli xG
            BZZ.get("n"), BZZ.get("k"),   # xG misurati di Bzzoiro (solo sul Mac)
            EXTRA.get("usAt"), (load_json(FC_STATS_FILE, {}) or {}).get("at"), (load_json(OPTA_FILE, {}) or {}).get("at"), sum(1 for v in rc.values() if "box" in v) // 40,
            d.get("v"))


# ---------- ciclo di aggiornamento ----------

async def refresher():
    due = {"months": 0, "today": 0, "stand": 0}
    sig = None
    while True:
        now = time.time()
        d = STATE["data"]
        # 1. ESPN: calendario, live, classifica, formazioni (se ci sono gia' i dati di base)
        if d:
            try:
                window = in_window(d, now)
                ended = []
                if now >= due["months"]:
                    lt = time.localtime(now)
                    nm = (lt.tm_year + (lt.tm_mon == 12), lt.tm_mon % 12 + 1)
                    months = [f"{lt.tm_year}{lt.tm_mon:02d}", f"{nm[0]}{nm[1]:02d}"]
                    if CUP:   # in coppa tutti i mesi fino a giugno: il calendario intero della fase campionato e dei turni
                        k = lt.tm_year * 12 + lt.tm_mon - 1
                        end = (lt.tm_year + (lt.tm_mon >= 7)) * 12 + 5
                        months = [f"{m // 12}{m % 12 + 1:02d}" for m in range(k, end + 1)]
                    # anche i mesi delle partite sospese o rinviate (per 4 mesi al massimo) e di quelle salvate come
                    # finite con lo stato «Suspended» di prima della correzione dell'08/11/2026
                    sosp = EXTRA.setdefault("sospese", {})
                    for e in d.get("played") or []:
                        if e.get("espn") and e.get("statusText") == "Suspended":
                            sosp.setdefault(e["espn"], e["start"])
                    for k_, t in list(sosp.items()):
                        if now - t > 120 * 86400:
                            sosp.pop(k_)
                    months += sorted({time.strftime("%Y%m", time.gmtime(t)) for t in sosp.values()} - set(months))
                    # mesi rimasti indietro (02/12/2026): se l'aggiornamento è stato fermo a cavallo di un mese (il Mac
                    # spento dal 16/11 al 02/12), le partite giocate nel frattempo non stanno né nel mese in corso né
                    # tra quelle in programma (merge_events toglie le non giocate più vecchie di 3 giorni) e non
                    # tornavano più: mancavano circa 20 partite per lega. Si riscaricano i mesi dall'ultimo calendario
                    # riuscito a oggi (4 al massimo); la prima volta anche il mese scorso
                    back = time.localtime(EXTRA.get("calAt") or now - 31 * 86400)
                    k1 = lt.tm_year * 12 + lt.tm_mon - 1
                    for k_ in range(max(back.tm_year * 12 + back.tm_mon - 1, k1 - 4), k1):
                        if f"{k_ // 12}{k_ % 12 + 1:02d}" not in months:
                            months.append(f"{k_ // 12}{k_ % 12 + 1:02d}")
                    ended += await espn_schedule(d, months)
                    EXTRA["calAt"] = now
                    save_json(EXTRA_FILE, EXTRA)
                    due["months"] = now + MONTHS_EVERY
                    due["today"] = now + (LIVE_EVERY if window else IDLE_EVERY)
                elif now >= due["today"]:
                    ended += await espn_schedule(d, [time.strftime("%Y%m%d", time.gmtime(now))])
                    due["today"] = now + (LIVE_EVERY if in_window(d, now) else IDLE_EVERY)
                if ended:
                    due["stand"] = 0
                    log("Partite terminate: " + ", ".join(f"{e['home']['name']} {e['hs']}-{e['as']} {e['away']['name']}" for e in ended))
                if now >= due["stand"]:
                    await espn_standings(d)
                    due["stand"] = now + (STAND_LIVE if in_window(d, now) else STAND_IDLE)
                # partite giocate prima dei mesi che si scaricano di solito (inizio stagione): una volta sola
                old = sorted({time.strftime("%Y%m", time.gmtime(e["start"])) for e in d.get("played") or []
                              if not e.get("espn")} - set(EXTRA.get("monthsDone") or []))
                if old and not window:
                    await espn_schedule(d, old[:1])
                    EXTRA.setdefault("monthsDone", []).append(old[0])
                    save_json(EXTRA_FILE, EXTRA)
                for e in summaries_due(d, now)[:(3 if window else 25 if CLOUD else 10)]:
                    if await espn_summary(e) and e.get("status") != "finished":
                        log(f"Formazioni ufficiali (ESPN): {e['home']['name']} - {e['away']['name']}")
                    VERSION["matches"] += 1
                for _ in range(3):
                    if PRIOR.get("complete") and not PRIOR.get("resultsDone"):
                        await espn_prior_results()
                await espn_prematch(d, now, 2 if window else 5)
                if prior_ref_pending():
                    await prior_ref_step(3 if window else 10)
                apply_ref_stats(d)
                await espn_rosters(d, now)
                save_json(MATCH_FILE, MATCHES)
                save_json(ESPN_FILE, ESPNMAP)
                STATUS.update(espnAt=time.time(), espnError=None)
                ESPN_PAUSA["n"] = 0
                score = " | ".join(f"{e['home']['name']} {e['hs']}-{e['as']} {e['away']['name']}" for e in d["live"])
                if score != STATUS.get("_score"):
                    STATUS["_score"] = score
                    if score or STATUS.get("_hadLive"):
                        log(f"Live: {score or 'nessuna partita in corso'}")
                    STATUS["_hadLive"] = bool(score)
            except Exception as e:
                STATUS.update(espnError=errtxt(e)[:200])
                log(f"Errore ESPN: {errtxt(e)}")
                due["today"] = min(due["today"], now + 300)
        # 2. fonti di riserva: probabili formazioni, indisponibili e arbitri designati (fantacalcio.it), allenatori (Wikipedia)
        if d:
            steps = ((("fantacalcio.it", fantacalcio_step), ("designazioni", fc_referees), ("arbitri", fc_prior_referees))
                     if LEGA["fantacalcio"] else (("OneFootball", onefootball_step),))
            steps += ((("forza europea", mondo_step), ("UEFA", uefa_step), ("allenatori", cup_coaches)) if CUP
                      else (("Wikipedia", wiki_coaches),))
            for name, step in steps + (("retrocesse", relegated_step), ("foto", of_photos_step), ("Opta", opta_step), ("Bzzoiro", bzz_step), ("marcatori (Wikipedia)", wiki_scorers_step)):
                try:
                    await step(d, now)
                    fonte_riuscita(name, now)   # se non era l'ora del passo, l'errore di prima resta
                except Exception as e:
                    STATUS[f"err_{name}"] = errtxt(e)[:200]
                    log(f"Errore {name}: {errtxt(e)}")
        # 3. statistiche: Understat e Fantacalcio.it, poi il ricalcolo con le partite ESPN
        if d:
            try:
                # l'errore di Understat si toglie solo quando scarica davvero (True), non nei giri in cui non è l'ora;
                # nei campionati senza Understat le statistiche le fa rebuild_stats con ESPN
                fonte_riuscita("statistiche", now, await sources_step(d, now) or ESPN_XG)
            except Exception as e:
                STATUS["err_statistiche"] = errtxt(e)[:200]
                log(f"Errore statistiche (Understat): {errtxt(e)}")
            try:
                await us_matches_step(d, now)
                STATUS.pop("err_letture", None)
            except Exception as e:
                STATUS["err_letture"] = errtxt(e)[:200]
                log(f"Errore tiri delle partite (Understat): {errtxt(e)}")
            if stats_signature(d) != sig:
                try:
                    rebuild_stats(d)
                    sig = stats_signature(d)
                    STATUS.pop("err_calcolo delle statistiche", None)
                except Exception as e:
                    # a parte da Understat (03/12/2026): un errore del calcolo non deve sembrare Understat fermo, né
                    # togliersi quando Understat torna
                    STATUS["err_calcolo delle statistiche"] = errtxt(e)[:200]
                    log(f"Errore nel calcolo delle statistiche: {errtxt(e)}")
        if d:
            STATE["data"] = d
            save_json(DATA_FILE, d)
            update_history()
            try:
                await history_cloud_step(now)
            except Exception as e:
                log(f"Storico di GitHub non letto: {errtxt(e)}")
            try:
                await taratura_step(now)
                STATUS.pop("err_autotaratura", None)
            except Exception as e:   # finché il file non c'è su GitHub, o non si legge, restano i valori di prima
                if CLOUD:
                    STATUS["err_autotaratura"] = errtxt(e)[:200]
                log(f"Auto-taratura non aggiornata: {errtxt(e)}")
            try:
                snap = snapshot()
                try:   # anomalie aperte e cronache ridotte: si torna alla fonte e, se qualcosa cambia, si rifanno i conti
                    if in_window(d, now) and not CLOUD and now - STATE.get("verAt", 0) < 900:
                        raise StopIteration   # sul Mac con le partite in corso il giro è ogni minuto: lì ogni 15 minuti
                    STATE["verAt"] = now
                    STATE["rifatti"] = False
                    snap = await verifica_step(d, now, snap)
                    if STATE["rifatti"]:   # solo se i conti si sono rifatti: se prima erano falliti si devono riprovare
                        sig = stats_signature(d)
                    STATUS.pop("err_verifica", None)
                except StopIteration:
                    pass
                except Exception as e:
                    STATUS["err_verifica"] = errtxt(e)[:200]
                    log(f"Verifica dei dati non finita: {errtxt(e)}")
                # salute delle fonti (rimedio 5 e secondo giro del 03/12/2026): età dell'ultimo dato buono di ognuna,
                # fonti ferme in health.stale. snapshot() la mette già; qui si rifà a fine giro, dopo tutti i passi
                health = snap.get("health") if isinstance(snap.get("health"), dict) else {}
                snap["health"] = dict(health, **salute_pagina())
                save_json(SNAPSHOT_FILE, snap)
                guasto("fotografia")
                ck = snap.get("checks") or {}
                if CLOUD and ck and not ck.get("ok"):   # nelle note dell'esecuzione di GitHub, leggibili senza accesso
                    gh_note(f"{LEGA['name']}: {ck.get('n')} controlli da guardare: " + "; ".join((ck.get("data") or []) + (ck.get("pred") or []))[:900], "warning")
            except Exception as e:
                # senza fotografia la lega non si pubblica (su GitHub fotografia.json non è nel ramo «dati»): guasto,
                # giro rosso (rimedio 3 del 03/12/2026; prima solo una riga di log e il giro restava verde)
                guasto("fotografia", f"Fotografia per il sito non fatta, la lega non si pubblica: {type(e).__name__}: {errtxt(e)}")
            try:
                await site_step()
                guasto("sito")
            except Exception as e:
                STATUS["err_sito"] = errtxt(e)[:200]
                guasto("sito", f"Errore sito: {errtxt(e)}")
        if CLOUD:
            return   # su GitHub un giro solo: il prossimo lo fa l'esecuzione programmata tra 15 minuti (10 prima delle partite)
        # 4. quando ricontrollare
        now = time.time()
        live = bool(d) and in_window(d, now)
        STATUS["mode"] = "live" if live else "attesa"
        targets = [due["today"], due["stand"], due["months"]]
        if d:
            k = next_kickoff(d, now)
            if k:
                targets.append(k)
            pend = summaries_due(d, now + LINEUP_EVERY)
            if pend:
                # formazioni delle partite giocate da recuperare: con ESPN si può andare più veloci
                targets.append(now + (120 if any(e.get("status") == "finished" for e in pend) else LINEUP_EVERY))
            if (PRIOR.get("complete") and not PRIOR.get("resultsDone")) or prior_ref_pending() or STATUS.get("_usPending"):
                targets.append(now + 120)
            if site_conf() and not CLOUD:
                targets.append(EXTRA.get("siteAt", 0) + SITE_EVERY)
            last_end = max((e["start"] + 2.25 * 3600 for e in d.get("played") or []), default=0)
            at = EXTRA.get("usAt", 0)
            targets.append(at + US_EVERY if not (at < last_end + 3600) else max(now, last_end + 3600))
        else:
            targets.append(now + 60)
        # se ESPN ha rifiutato si aspetta la fine della pausa: i passi in ritardo, se no, rifarebbero il giro ogni 20 secondi
        sleep = max(20, min(targets) - now, ESPN_PAUSA["fino"] - now)
        STATUS["nextCheck"] = now + sleep
        # si aspetta a passi di 30 secondi guardando l'ora vera: mentre il Mac è in stop il tempo di asyncio si ferma,
        # e al risveglio l'app aspetterebbe ancora tutto quello che mancava (il 02/10 è rimasta ferma dalle 4:55 alle 9:20)
        wake = now + sleep
        while time.time() < wake:
            await asyncio.sleep(min(30, wake - time.time()))


# ---------- aggiornamento su GitHub Actions (--cloud) ----------

CLOUD_START = time.time()


def source_errors():
    """Fonti che nell'ultimo giro hanno dato errore: {fonte: messaggio}."""
    errors = {k[4:]: v for k, v in STATUS.items() if k.startswith("err_")}
    if STATUS.get("espnError"):
        errors["ESPN"] = STATUS["espnError"]
    return errors


def fonti_attese():
    """Le fonti che questa lega interroga in questo modo di funzionamento, con i nomi di source_errors (gli stessi passi
    del ciclo in refresher: se se ne aggiunge uno, va aggiunto anche qui). Quelle solo del Mac su GitHub non ci sono,
    tranne Opta: i suoi dati li porta il Mac e vanno sul sito, quindi su GitHub conta la loro età (03/12/2026)."""
    names = ["ESPN"]
    names += ["fantacalcio.it", "designazioni", "arbitri"] if LEGA["fantacalcio"] else ["OneFootball"] if LEGA.get("onefootball") else []
    names += ["forza europea", "UEFA", "allenatori"] if CUP else ["Wikipedia"]
    names += ["marcatori (Wikipedia)", "statistiche", "letture"]
    names += ["Opta"] if LEGA.get("opta") else []
    if not CLOUD:
        names += (["Bzzoiro"] if BZZ_LEGHE.get(LEGA_KEY) else []) + (["foto"] if LEGA.get("of_comp") else [])
    if site_conf():
        names.append("sito")
    if CLOUD:
        names.append("storico")
    return names


# ---------- salute delle fonti dall'età dell'ultimo dato buono (secondo giro del 03/12/2026) ----------
# Prima la salute veniva dall'esito del passo: nei giri in cui non era l'ora di riprovare il passo finiva senza errore,
# l'errore si cancellava ed errSince ripartiva, e Understat in manutenzione dal 02/11 risultava buona («✓ dati
# controllati» in Premier, nessuna issue). Ora ogni fonte ha l'ora del suo ultimo dato buono e una soglia oltre la
# quale è ferma; l'errore si toglie solo quando la fonte scarica davvero.

# il passo della fonte, quando scarica davvero, mette in fonti.json l'ora del giro sotto questa chiave (quando non
# riesce ci mette l'ora del prossimo tentativo, quando non è l'ora non la tocca): così si distingue un giro riuscito
# da uno in cui il passo non aveva niente da fare
MARCA = {"fantacalcio.it": "fcAt", "designazioni": "refAt", "OneFootball": "ofAt", "Wikipedia": "wikiAt",
         "marcatori (Wikipedia)": "scorersAt", "forza europea": "mondoAt", "foto": "photoAt", "Bzzoiro": "bzzAt"}
BUONO = {}   # fonte -> ultima volta, in questo processo, in cui il suo passo ha davvero preso dati nuovi

# ore oltre le quali una fonte è ferma, secondo quanto spesso dovrebbe aggiornarsi:
SOGLIE = {
    "ESPN": 6,            # si legge a ogni giro (30 minuti su GitHub, pochi minuti sul Mac): 6 ore sono 12 giri persi
    "statistiche": 24,    # Understat elabora una partita entro un'ora: dopo un giorno manca davvero
    "letture": 24,        # i tiri delle partite di Understat: stessi tempi
    "Opta": 72 if CLOUD else 48,   # Opta Analyst aggiorna una volta al giorno e il Mac riprova ogni 6 ore; su GitHub
                                   # i dati arrivano solo dal Mac acceso, quindi un giorno in più
}
SOGLIA_ERRORE = 24   # le altre fonti: ferme quando il loro errore dura da più di un giorno (riprovano ogni 15-30 minuti)
ETA_DAI_DATI = ("ESPN", "statistiche", "letture", "Opta")   # quelle la cui età conta anche senza errore: le altre si
# aggiornano solo quando serve (probabili formazioni nella settimana della partita, allenatori, marcatori...), quindi
# un dato vecchio non vuol dire una fonte ferma


def fonte_riuscita(name, now, fatto=None):
    """Il passo della fonte è finito senza errore. Se ha davvero scaricato (fatto=True, oppure la sua chiave di MARCA
    vale l'ora del giro; le fonti senza chiave contano sempre come riuscite) l'errore si toglie; se non era l'ora,
    l'errore di prima resta, con il suo errSince."""
    if fatto is None:
        fatto = name not in MARCA or EXTRA.get(MARCA[name]) == now
    if fatto:
        STATUS.pop(f"err_{name}", None)
        BUONO[name] = time.time()
    return bool(fatto)


def fonti_tracciate():
    """Fonti di cui si sa quando hanno davvero scaricato: le altre contano come buone in ogni giro senza errore."""
    return set(MARCA) | ({"statistiche"} if not ESPN_XG else set())


def data_breve(t):
    return time.strftime("%d/%m", time.localtime(t))


def us_fermo(d, now):
    """Understat: -> (ora da cui i suoi dati sono indietro, testo) o (None, None) se ha tutte le partite finite.
    Campionati: le partite finite di ESPN dopo l'ultima di Understat che Understat non ha. Coppe (base dei giocatori
    dai cinque campionati): le partite del calendario di Understat già finite ma non elaborate dopo l'ultima elaborata,
    almeno due (una sola può essere un rinvio)."""
    if ESPN_XG:
        return None, None
    y, fine = season_year(d), 2.25 * 3600
    if CUP:
        files = [(lg, CACHE / f"understat-{lg}-{y}.json") for lg in sorted(set(US_LEAGUES.values()))]
    elif LEGA.get("understat"):
        files = [(LEGA["understat"], us_file(y))]
    else:
        return None, None
    since, testo = None, None
    for lg, f in files:
        dates = (load_json(f, {}) or {}).get("dates") or []
        res = [x for x in dates if x.get("isResult")]
        last = max((t for t in (us_time(x.get("datetime")) for x in res) if t), default=None)
        if CUP:
            miss = sorted(t for t in (us_time(x.get("datetime")) for x in dates if not x.get("isResult"))
                          if t and t > (last or 0) and t + fine < now)
            miss = miss if len(miss) >= 2 else []
        else:
            miss = sorted(e["start"] for e in d.get("played") or []
                          if e.get("status") == "finished" and e.get("hs") is not None and e["start"] + fine < now
                          and e["start"] > (last or 0) - 36 * 3600 and not us_match_id(d, e, res))
        if miss and (since is None or miss[0] + fine < since):
            since = miss[0] + fine
            testo = (f"Understat{' ' + lg if CUP else ''}: ultima partita del {data_breve(last)}" if last
                     else f"Understat{' ' + lg if CUP else ''}: nessuna partita") + f", {len(miss)} finite mancano"
    return since, testo


def letture_ferme(d, now):
    """Tiri delle partite da Understat (letture): -> (ora da cui mancano, testo) o (None, None)."""
    if not LEGA.get("understat") or ESPN_XG or CUP:
        return None, None
    fine = 2.25 * 3600
    done = [e for e in d.get("played") or [] if e.get("status") == "finished" and e.get("hs") is not None
            and e["start"] + fine < now]
    with_us = [e["start"] for e in done if (MATCHES.get(str(e["id"])) or {}).get("us")]
    last = max(with_us, default=0)
    miss = sorted(e["start"] for e in done if e["start"] > last)
    if not miss:
        return None, None
    return miss[0] + fine, (f"tiri di Understat fino al {data_breve(last)}" if last else "nessun tiro di Understat") \
        + f", {len(miss)} partite senza"


CAMPIONATI = {"sig": None, "out": None}


def campionati_al_posto(now):
    """Coppe con Understat fermo (19/12/2026): la base dei giocatori dei cinque campionati viene dai dati dei campionati
    dell'app (cup_domestic_players: partite, minuti, tiri, falli e xG completati con la cronaca), non dal file di Understat.
    Il controllo guardava solo quel file e segnava le tre coppe ferme dal 1° novembre. -> testo se le fotografie di tutti
    e cinque hanno meno di un giorno e la loro fonte «statistiche» non è ferma, se no None."""
    files = [(DATA_BASE / c["dir"] if c["dir"] else DATA_BASE) / "fotografia.json" for c in LEGHE.values()
             if c.get("understat") and not c.get("cup")]
    sig = tuple(f.stat().st_mtime if f.exists() else 0 for f in files)
    if CAMPIONATI["sig"] != sig:
        out = []
        for f in files:
            snap = load_json(f, None) or {}
            h = snap.get("health") or {}
            out.append((snap.get("generatedAt") or 0, bool(h.get("fonti")) and "statistiche" not in (h.get("stale") or [])))
        CAMPIONATI.update(sig=sig, out=out)
    out = CAMPIONATI["out"]
    if not out or not all(ok and now - at < 86400 for at, ok in out):
        return None
    return f"Understat fermo: base dei giocatori dai campionati dell'app, aggiornati al {data_breve(min(at for at, _ in out))}"


CRONACA_GIORNI, CRONACA_MAX_BUCHI = 7, .25   # seconda fonte: ultima settimana, al massimo un quarto delle partite senza tiri


def cronaca_al_posto(d, now):
    """Seconda fonte degli xG (06/12/2026). Con Understat fermo (manutenzione dal 02/11/2026) le partite finite prendono
    tiri e xG dalla posizione dei tiri nella cronaca di ESPN (us_season, letture.shot_source), provati uguali a
    Understat nella prova all'indietro. Prima il controllo di salute guardava solo Understat e segnava «statistiche» e
    «letture» ferme da settimane nelle cinque leghe maggiori (niente «dati controllati», issue aperta), anche con le
    letture e la forza delle squadre aggiornate dalla cronaca.
    -> testo se le partite finite dell'ultima settimana senza Understat hanno quasi tutte i tiri della cronaca (al più
    un quarto senza: alcune cronache ESPN non hanno i tiri), se no None. Nelle coppe vale campionati_al_posto."""
    if CUP:
        return campionati_al_posto(now)
    if not LEGA.get("understat") or ESPN_XG:
        return None
    fine = 2.25 * 3600
    done = [e for e in d.get("played") or [] if e.get("status") == "finished" and e.get("hs") is not None
            and e["start"] + fine < now]
    last = max((e["start"] for e in done if (MATCHES.get(str(e["id"])) or {}).get("us")), default=0)
    miss = [e for e in done if e["start"] > last]
    if not miss:
        return None   # Understat ha tutto: non serve la seconda fonte
    recenti = [e for e in miss if e["start"] > now - CRONACA_GIORNI * 86400] or miss[-3:]
    def tiri(e):
        src, sh = letture.shot_source(MATCHES.get(str(e["id"])) or {})
        return src != "cronaca" and any(sh.get(k) for k in ("home", "away"))
    buchi = sum(1 for e in recenti if not tiri(e))
    if buchi > CRONACA_MAX_BUCHI * len(recenti):
        return None
    tutte = sum(1 for e in miss if tiri(e))
    return (f"Understat ferma dal {data_breve(last)}: xG dalla cronaca di ESPN ({tutte} partite su {len(miss)})"
            if last else f"xG dalla cronaca di ESPN ({tutte} partite su {len(miss)})")


def eta_dai_dati(name, d, now):
    """Ora dell'ultimo dato buono che si legge dai dati stessi -> (ora o None, testo o None, misurata: bool)."""
    if name == "statistiche":
        t, testo = us_fermo(d, now)
        return t, testo, t is not None
    if name == "letture":
        t, testo = letture_ferme(d, now)
        return t, testo, t is not None
    if name == "Opta":
        t = opta_at()
        return t, (f"dati Opta del {data_breve(t)}" if t else "nessun dato Opta"), True
    return None, None, False


def fonte_a_riposo(name, d, now):
    """Le probabili formazioni si scaricano solo nei 6 giorni prima di una partita: nelle soste non c'è niente da leggere, e
    l'errore dell'ultimo tentativo non dice che la fonte è ferma (22/12/2026: due avvisi accesi per tutta la sosta di Natale)."""
    return name in ("fantacalcio.it", "OneFootball") and bool(d.get("next")) and not any(
        e.get("status") == "notstarted" and 0 < e["start"] - now <= 6 * 86400 for e in d["next"])


def source_health(now=None, d=None):
    """Salute delle fonti per il sito, per la pagina del Mac e per esecuzione.json: {fonte: {"ok", "okAt", "errSince",
    "msg", "ageH", "stale"}} (rimedio 5 e secondo giro del 03/12/2026).
    - okAt: ultimo dato buono. Dai dati stessi dove si può (Understat: fin dove arrivano le sue partite rispetto a
      quelle giocate; letture: tiri di Understat delle partite; Opta: data del file), se no l'ultimo giro in cui il
      passo ha davvero scaricato (ESPN: espnAt; le fonti di MARCA e Understat: BUONO). Le fonti senza un segno di
      quando scaricano davvero (UEFA, arbitri, retrocesse, sito, storico...) contano come buone in ogni giro senza
      errore.
    - errSince: primo giro dell'errore in corso; resta fermo nei giri in cui alla fonte non tocca, e si toglie solo
      quando torna davvero buona.
    - ageH: ore dall'ultimo dato buono (null se non si sa); stale: ferma (oltre SOGLIE per le fonti di ETA_DAI_DATI,
      o in errore da più della sua soglia).
    Tutto si ricorda tra un giro e l'altro in fonti.json (EXTRA["salute"])."""
    now = now or time.time()
    d = d if d is not None else STATE.get("data") or {}
    errs = source_errors()
    trac = fonti_tracciate()
    mem = EXTRA.setdefault("salute", {})
    out = {}
    for name in dict.fromkeys(fonti_attese() + list(errs)):
        m = mem.setdefault(name, {})
        m.pop("okAt", None)   # memoria di prima del 03/12: okAt era «giro senza errore», anche quando non era l'ora
        if fonte_a_riposo(name, d, now):
            m["errSince"] = None
            STATUS.pop(f"err_{name}", None)
            errs.pop(name, None)
        buono = STATUS.get("espnAt") if name == "ESPN" else BUONO.get(name) if name in trac else None if name in errs else now
        if name in errs:
            m["errSince"] = m.get("errSince") or now
        elif buono:
            m["errSince"] = None
        # nei giri in cui il passo non ha scaricato (non era l'ora) errSince e goodAt restano quelli di prima
        if buono:
            m["goodAt"] = max(m.get("goodAt") or 0, buono)
        t, testo, misurata = eta_dai_dati(name, d, now)
        good = t if misurata else m.get("goodAt")
        age = round((now - good) / 3600, 1) if good else None
        soglia = SOGLIE.get(name, SOGLIA_ERRORE)
        since = m.get("errSince")
        stale = bool((name in ETA_DAI_DATI and age is not None and age > soglia)
                     or (since and now - since > soglia * 3600))
        seconda = cronaca_al_posto(d, now) if name in ("statistiche", "letture") else None
        if seconda:   # Understat fermo ma i dati arrivano dalla cronaca: non è un dato vecchio (06/12/2026)
            stale = False
        out[name] = {"ok": name not in errs and not since, "okAt": good, "errSince": since,
                     "msg": "; ".join(str(x) for x in (errs.get(name), testo if stale else None) if x)[:200], "ageH": age, "stale": stale}
        if seconda:
            out[name]["seconda"] = seconda
    for name, m in mem.items():   # fonti uscite (errore di un passo che ora va): l'errore non resta in memoria
        if name not in out and isinstance(m, dict):
            m["errSince"] = None
    return out


def salute_pagina(now=None):
    """Il campo «health» delle pagine: {"opta": epoch dei dati Opta o null, "fonti": source_health, "stale": [fonti
    ferme]}. Le pagine mostrano «dati controllati» solo se «stale» è vuota."""
    fonti = source_health(now)
    return {"opta": opta_at(), "fonti": fonti, "stale": sorted(k for k, v in fonti.items() if v.get("stale"))}


def health_mac():
    """Salute delle fonti per la pagina del Mac (/api/data): sul Mac non c'è il giro di GitHub che chiama
    source_health, quindi la si aggiorna qui al massimo ogni 5 minuti (03/12/2026)."""
    now = time.time()
    if now - EXTRA.get("saluteAt", 0) >= 300:
        EXTRA["saluteAt"] = now
        HEALTH_MAC.update(salute_pagina(now))   # opta.json e i file di Understat si rileggono solo qui
    return {"fonti": HEALTH_MAC.get("fonti") or {}, "opta": HEALTH_MAC.get("opta"), "stale": HEALTH_MAC.get("stale") or []}


HEALTH_MAC = {}


SALUTE_FILE = DATA_DIR / "salute.jsonl"   # su GitHub: una riga per giro, ultimi 30 giorni (ramo «dati»)
SALUTE_DAYS = 30


def salute_append(health, now):
    """Aggiunge la riga del giro a salute.jsonl e toglie quelle più vecchie di 30 giorni."""
    row = {"at": round(now), "dur": round(now - CLOUD_START), "ok": [k for k, v in health.items() if v["ok"]],
           "err": {k: v["msg"][:100] for k, v in health.items() if not v["ok"]}, "guasti": sorted(GUASTI),
           "fermi": {k: v.get("ageH") for k, v in health.items() if v.get("stale")}}
    keep = []
    try:
        for line in SALUTE_FILE.read_text(encoding="utf-8").splitlines():
            try:
                if json.loads(line).get("at", 0) >= now - SALUTE_DAYS * 86400:
                    keep.append(line)
            except ValueError:
                pass
    except OSError:
        pass
    keep.append(json.dumps(row, ensure_ascii=False))
    tmp = SALUTE_FILE.with_suffix(".tmp")
    tmp.write_text("\n".join(keep) + "\n", encoding="utf-8")
    tmp.replace(SALUTE_FILE)


def gh_note(msg, level="error"):
    """Su GitHub Actions il messaggio finisce anche nelle note del run, che si leggono senza accedere a GitHub
    (i log completi invece solo con l'accesso)."""
    if CLOUD:
        msg = str(msg).replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
        print(f"::{level}::{msg}", flush=True)


def cloud_state_push():
    """Salva i dati nel ramo "dati" del repository: da lì riparte l'esecuzione successiva. Se nel frattempo
    qualcuno li ha cambiati non li sovrascrive (la prossima esecuzione riparte da quelli). Se GitHub non risponde
    riprova due volte. Prima scrive com'è andato il giro: esecuzione.json (ultimo giro, con la salute delle fonti e i
    guasti, letta dal passo «Salute» del workflow) e salute.jsonl (la serie dei giri)."""
    now = time.time()
    health = source_health(now)
    save_json(EXTRA_FILE, EXTRA)   # la memoria delle fonti (okAt, errSince) riparte da qui al giro dopo
    save_json(CLOUD_FILE, {"at": now, "start": CLOUD_START, "sito": EXTRA.get("siteSig"),
                           "errori": source_errors(), "codice": CODE_VERSION, "modello": MODEL_VERSION,
                           "lega": LEGA_KEY, "fonti": health, "guasti": dict(GUASTI),
                           "storico": len(HISTORY.get("matches", {}))})
    try:
        salute_append(health, now)
    except OSError as e:
        log(f"salute.jsonl non scritto: {errtxt(e)}")
    for attempt in (1, 2, 3):
        ok, out = sito.pubblica(DATA_DIR, ["dati"], lease=True)
        if ok or "stale info" in out or attempt == 3:
            break
        log(f"Dati non salvati su GitHub, riprovo tra 20 secondi: {out[-300:]}")
        time.sleep(20)
    if ok:
        log("Dati salvati su GitHub")
    else:
        log(f"Dati non salvati su GitHub: {out[-300:]}")
        gh_note(f"Dati non salvati su GitHub: {out[-300:]}")
    return ok


def history_sig():
    """Impronta delle parti dello storico che non si ricreano: pronostico e quote al calcio d'inizio, risultato,
    statistiche vere. Cambia solo quando arriva una di queste, non a ogni pronostico «latest»."""
    key = {k: [it.get("final"), it.get("market"), it.get("result"), it.get("real")]
           for k, it in HISTORY.get("matches", {}).items() if it.get("final")}
    return format(zlib.crc32(json.dumps(key, sort_keys=True, ensure_ascii=False).encode()), "08x")


def history_backup():
    """Copia dello storico dei pronostici nel ramo "storico" (uno per lega), che tiene tutte le versioni: a ogni
    pronostico al calcio d'inizio o risultato nuovo (rimedio 2 del 03/12/2026; prima una al giorno, quindi fino a 24
    ore perdibili). È l'unico dato che non si può ricreare, e nel ramo "dati" viene sovrascritto a ogni giro.
    sito.copia_storico rifiuta uno storico che non si legge o a cui manca una partita dell'ultima copia: guasto."""
    if not HISTORY_FILE.exists():
        return
    sig = history_sig()
    if EXTRA.get("storicoSig") == sig:
        return
    branch = "storico" + (f"-{LEGA['dir']}" if LEGA["dir"] else "")   # un ramo per lega
    ok, out = sito.copia_storico(DATA_DIR, HISTORY_FILE, f"Storico dei pronostici del {time.strftime('%d/%m/%Y %H:%M')}", branch=branch)
    if ok:
        EXTRA["storicoSig"] = sig
        save_json(EXTRA_FILE, EXTRA)
        STATUS.pop("err_storico", None)
        log(out)
    elif out.startswith(sito.GUARDIA):
        guasto("copia storico", out)
    else:
        STATUS["err_storico"] = out[-200:]
        log(f"Copia dello storico non salvata: {out[-200:]}")
        gh_note(f"Copia dello storico non salvata: {out[-200:]}", "warning")


async def cloud_main():
    """Un aggiornamento su GitHub Actions, senza pagina web: tutte le fonti, sito ripubblicato, salvataggio.
    -> 1 (giro rosso) se i dati non si salvano o se c'è un guasto (GUASTI: fotografia, storico, sito); le fonti
    esterne che non rispondono restano avvisi."""
    HTTP["espn"] = aiohttp.ClientSession()
    HTTP["web"] = aiohttp.ClientSession(headers={"User-Agent": UA, "Accept-Language": "it-IT,it;q=0.9"})
    try:
        STATE["data"] = load_json(DATA_FILE, None)
        if not STATE["data"] and LEGA["dir"]:   # lega nuova: si parte da ESPN
            STATE["data"] = await espn_bootstrap()
        if not STATE["data"]:
            log("Mancano i dati salvati (ramo \"dati\" del repository): niente da aggiornare")
            gh_note("Mancano i dati salvati (ramo \"dati\" del repository): niente da aggiornare")
            return 1
        reg_seed(STATE["data"])
        repair_registry(STATE["data"])
        refresh_squads(STATE["data"])
        venue_standings(STATE["data"])
        try:
            await refresher()
        except Exception as e:   # si salva comunque quello che c'è (lo storico passa dalla guardia qui sotto)
            guasto("giro", f"Aggiornamento interrotto da un errore: {type(e).__name__}: {errtxt(e)}")
    finally:
        await HTTP["espn"].close()
        await HTTP["web"].close()
    # guardia dello storico (rimedio 2): se non si legge o ha perso partite rispetto all'inizio del giro, torna quello
    # di prima e non si copia nel ramo «storico»
    hist_ok, hist_msg = await asyncio.to_thread(sito.guardia_storico, DATA_DIR, HISTORY_FILE)
    if hist_ok:
        await asyncio.to_thread(history_backup)
    else:
        guasto("guardia storico", hist_msg)
    FANTA_FILE.unlink(missing_ok=True)   # le rose del fanta stanno solo sul Mac: via dal repository pubblico
    pushed = await asyncio.to_thread(cloud_state_push)
    if GUASTI:
        log("Giro rosso per: " + "; ".join(GUASTI.values()))
    return 0 if pushed and not GUASTI else 1


# ---------- letture delle partite giocate ----------

READS = {"key": None}
# nomi brevi di ESPN che nel racconto suonano male
PRETTY = {"Man City": "Manchester City", "Man United": "Manchester United", "Spurs": "Tottenham", "C Palace": "Crystal Palace",
          "Nottm Forest": "Nottingham Forest", "Wolves": "Wolverhampton",
          # Liga: i nomi che in italiano si dicono così
          "Barcelona": "Barcellona", "Sevilla": "Siviglia", "Atlético": "Atlético Madrid", "Mallorca": "Maiorca",
          # Bundesliga e Ligue 1
          "Bayern": "Bayern Monaco", "Cologne": "Colonia", "Stuttgart": "Stoccarda", "Freiburg": "Friburgo",
          "Hamburg": "Amburgo", "Bremen": "Werder Brema", "Frankfurt": "Eintracht Francoforte", "RB Leipzig": "Lipsia",
          "Gladbach": "Borussia Mönchengladbach", "Dortmund": "Borussia Dortmund", "Leverkusen": "Bayer Leverkusen",
          "Marseille": "Marsiglia", "Lyon": "Lione", "Nice": "Nizza", "Strasbourg": "Strasburgo", "Toulouse": "Tolosa",
          "Le Havre AC": "Le Havre",
          # Eredivisie, Liga Portugal e Süper Lig
          "FC Twente": "Twente", "FC Groningen": "Groningen", "FC Utrecht": "Utrecht", "Fortuna": "Fortuna Sittard",
          "Sparta": "Sparta Rotterdam", "NEC": "NEC Nijmegen", "FC Porto": "Porto", "Vitória ": "Vitória Guimarães",
          "Vitória": "Vitória Guimarães", "Maritimo": "Marítimo", "FC Famalicao": "Famalicão", "Estrela": "Estrela Amadora",
          "Besiktas": "Beşiktaş", "Fenerbahce": "Fenerbahçe", "Caykur Rizespor": "Rizespor", "Istanbul BB": "Başakşehir",
          "Genclerbirli": "Gençlerbirliği", "Goztepe": "Göztepe", "Kasimpasa": "Kasımpaşa", "Eyupspor": "Eyüpspor",
          "Erzurum": "Erzurumspor"}


def team_names(d):
    return {str(r["team"]["id"]): PRETTY.get(r["team"]["name"], r["team"]["name"]) for r in d["standings"]["total"]}


def hist_boxes():
    """Tabellini delle partite dello storico (angoli, gialli, tiri), per il consuntivo delle giocate consigliate."""
    return {k: MATCHES[k]["box"] for k in HISTORY.get("matches", {}) if (MATCHES.get(k) or {}).get("box")}


def readings():
    """Letture di tutte le partite giocate (come sono nati i gol, come hanno giocato, perché il pronostico è andato
    così), profili di stagione delle squadre (come segnano e come subiscono) e riepilogo di ogni giornata.
    Si ricalcola solo quando cambiano partite, cronache, tiri o storico."""
    d = STATE["data"] or {}
    played = [e for e in d.get("played") or [] if e.get("hs") is not None]
    key = (len(played), VERSION["matches"], sum(1 for it in HISTORY.get("matches", {}).values() if it.get("result")))
    if READS.get("key") == key:
        return READS
    names = team_names(d) if d.get("standings") else {}
    mins = {p["id"]: int(p.get("minutesPlayed") or 0) for p in d.get("players") or []}
    base = []
    for e in played:
        x = MATCHES.get(str(e["id"])) or {}
        if not x.get("ev"):
            continue
        # senza i tiri (né Understat né la cronaca tiro per tiro: in Turchia ESPN ha solo gol, cartellini e cambi) la
        # lettura direbbe cose sbagliate («0 tiri», «partita combattuta»): meglio non farla
        bzus = bz_us(e["id"])   # Serie B, Liga 2 e Süper Lig sul Mac: i tiri di Bzzoiro
        if not x.get("us") and not bzus and not any(v.get("k") in ("shot", "goal", "wood", "pens") and not v.get("kr")
                                                    for v in x["ev"].get("ev") or []):   # «kr»: cronaca ridotta (letture._key_events)
            continue
        h, a = str(e["home"]["id"]), str(e["away"]["id"])
        it = HISTORY.get("matches", {}).get(str(e["id"])) or {}
        base.append((e, {"names": {"home": names.get(h, e["home"]["name"]), "away": names.get(a, e["away"]["name"])},
                         "hs": e["hs"], "as": e["as"], "box": x.get("box"), "ev": x.get("ev"), "us": x.get("us"), "bz": bz_of(e["id"]), "bzus": bzus,
                         "ppda": x.get("ppda"), "f": it.get("final") if it.get("result") else None, "ids": {"home": h, "away": a},
                         "ref": x.get("referee"), "lu": lineups_minutes(x.get("lineups"), mins), "uefa": x.get("uefa")}))
    prof = letture.profiles([{"ids": m["ids"], "goals": letture.goals_of(m), "us": m["us"], "ev": m["ev"], "bz": m["bz"], "bzus": m["bzus"]} for _, m in base])
    reads, by = {}, {}
    for e, m in base:
        try:
            r = letture.read_match(m, prof)
        except Exception as ex:
            log(f"Lettura di {e['home']['name']} - {e['away']['name']} non riuscita: {errtxt(ex)}")
            continue
        r.update({"id": e["id"], "round": e.get("round"), "start": e["start"], "home": m["ids"]["home"], "away": m["ids"]["away"],
                  "hs": e["hs"], "as": e["as"]})
        reads[str(e["id"])] = r
        by.setdefault(e.get("round"), []).append(r)
    played_in = {}
    for e in d.get("played") or []:
        played_in[e.get("round")] = played_in.get(e.get("round"), 0) + 1
    rounds = {}
    for rnd, lst in by.items():
        rs = letture.round_summary(lst, rnd)
        if rs:
            rs["of"] = played_in.get(rnd, len(lst)) + sum(1 for e in (d.get("live") or []) + (d.get("next") or []) if e.get("round") == rnd)
            rounds[rnd] = rs
    ranks = {k: letture.league_ranks(prof, k, "piazzati")[0] for k in ("xgf", "xga")}
    zr = letture.zone_ranks(prof)
    texts = {t: dict(letture.profile_text(p, zr.get(t), len(prof)), rk={"spf": ranks["xgf"].get(t), "spa": ranks["xga"].get(t)},
                     zone=zr.get(t)) for t, p in prof.items()}
    READS.update(key=key, reads=reads, prof=prof, texts=texts, rounds=rounds, names=names)
    return READS


def lineups_minutes(lu, mins):
    """Formazioni della partita con i minuti in stagione di ogni assente (per dire quali assenze pesavano)."""
    if not lu:
        return lu
    out = dict(lu)
    for s in ("home", "away"):
        if isinstance(lu.get(s), dict):
            out[s] = dict(lu[s], missing=[dict(x, min=mins.get(x.get("id"), 0)) for x in lu[s].get("missing") or []])
    return out


def keys_of(R, e):
    """Chiavi della partita dalle partite giocate (palle inattive, ripartenze, errori, gioco aereo, finali)."""
    try:
        return letture.keys_for(R["prof"], e["home"]["id"], e["away"]["id"], R["names"])
    except Exception as ex:
        log(f"Chiavi della partita non calcolate: {errtxt(ex)}")
        return []


def profiles_out(R):
    """Profili per le pagine delle squadre: numeri per categoria e frasi."""
    return {t: _r({"n": p["n"], "gf": p["gf"], "ga": p["ga"], "err": p["err"], "late": p["late"], "early": p["early"],
                   "xgf": {k: v / max(1, p.get("nus") or 1) for k, v in p["xgf"].items()},
                   "xga": {k: v / max(1, p.get("nus") or 1) for k, v in p["xga"].items()},
                   "fb": p["fb"], **R["texts"].get(t, {})}, 3) for t, p in R["prof"].items()}


def recent_rounds(R, k=2):
    return sorted((r for r in R["rounds"] if r is not None), reverse=True)[:k]


def recent_read(r, rr):
    """Una lettura da mandare alle pagine: delle ultime giornate, o un recupero (senza giornata) delle ultime due
    settimane. Prima i recuperi giocati non arrivavano mai (revisione dell'08/11/2026)."""
    return r.get("round") in rr or (r.get("round") is None and time.time() - (r.get("start") or 0) < 14 * 86400)


# ---------- fotografia per la versione tascabile ----------

def _r(x, nd=4):
    """Arrotonda i numeri per tenere leggera la fotografia."""
    if isinstance(x, float):
        return round(x, nd)
    if isinstance(x, dict):
        return {k: _r(v, nd) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [_r(v, nd) for v in x]
    return x


def clean_texts(v):
    """Testi puliti per il sito, come arrivano male dalle fonti: entità HTML (N&#039;Diaye, Bahad&#305;R, con la maiuscola
    messa dopo la lettera codificata) e spazi doppi o in fondo («Vitória »)."""
    if isinstance(v, str):
        if "&" in v:
            v = re.sub(r"ı([A-ZÇĞİÖŞÜ])", lambda m: "ı" + m.group(1).lower(), html.unescape(v))
        return re.sub(r" {2,}", " ", v).strip() if "  " in v or v != v.strip() else v
    if isinstance(v, list):
        return [clean_texts(x) for x in v]
    if isinstance(v, dict):
        return {k: clean_texts(x) for k, x in v.items()}
    return v


def senza_fanta(ev):
    """Le classifiche in evidenza senza la fantamedia: sul sito niente fantacalcio (decisione dell'utente del 13/11/2026)."""
    se = (ev or {}).get("season")
    if not se:
        return ev
    return dict(ev, season=dict(se, cats=[c for c in se["cats"] if c["k"] != "fantamedia"]))


def snapshot():
    """Dati per il sito: classifica, pronostici completi, analisi delle squadre, storico. Il fanta no: sta solo sul Mac."""
    d, an = STATE["data"], analysis()
    A = an["A"]
    pub = model.public_analysis(A)
    teams = {tid: {"name": t["team"]["name"], "code": t["team"].get("code"), "color": t["team"].get("color"),
                   "arch": t["arch"]["name"], "second": (t["arch"].get("second") or {}).get("name"),
                   "coach": (t.get("coach") or {}).get("name"), "vacant": t.get("vacant"), "summary": t.get("summary"),
                   "dims": {k: None if v is None else round(v, 2) for k, v in model.dims_out(t).items()},
                   "form": [f["r"] for f in t["ctx"]["form"][:5]],
                   "roles": (t.get("coachRoles") or {}).get("text"),
                   "scorer": (t["rel"].get("scorer") or {}).get("name"), "assister": (t["rel"].get("assister") or {}).get("name"),
                   "fullName": t["team"].get("fullName") or t["team"]["name"],
                   "full": _r({k: pub["teams"][tid].get(k) for k in ("n", "m", "rank", "pct", "z", "style", "rel", "formations", "rating",
                                                                     "dims", "dimsPrev", "arch", "changes", "coach", "coachRoles",
                                                                     "vacant")}
                              | {"formDet": [{"r": f["r"], "gf": f["gf"], "ga": f["ga"], "home": f["home"], "opp": f["opp"]["name"],
                                              "start": f["start"]} for f in t["ctx"]["form"][:5]],
                                 "s": {k: t["s"].get(k) for k in ("shots", "shotsAgainst", "corners", "cornersAgainst")}})}
             for tid, t in A["T"].items()}
    squads = {}
    for p in sorted(d.get("players") or [], key=lambda p: -(p.get("minutesPlayed") or 0)):
        lst = squads.setdefault(str(p.get("teamId")), [])
        if len(lst) < 16:
            lst.append(_r({"id": p["id"], "name": p.get("name"), "pos": p.get("pos"), "min": p.get("minutesPlayed"),
                           "g": p.get("goals"), "a": p.get("assists"), "xg": p.get("expectedGoals"), "xa": p.get("expectedAssists"),
                           "mv": p.get("rating")}, 2))   # la fantamedia no: il fanta sta solo sul Mac (13/11/2026)
    R = readings()
    fixtures = []
    for e in sorted(d.get("next") or [], key=lambda e: e["start"])[:20]:
        if e.get("status") != "notstarted" or str(e["home"]["id"]) not in A["T"] or str(e["away"]["id"]) not in A["T"]:
            continue
        P = model.predict(A, e["home"]["id"], e["away"]["id"], e, MATCHES.get(str(e["id"])), combos=True)
        fixtures.append({"id": e["id"], "round": e.get("round"), "start": e["start"], "home": str(e["home"]["id"]),
                         "away": str(e["away"]["id"]), "p1": round(P["p1"], 3), "px": round(P["px"], 3), "p2": round(P["p2"], 3),
                         "lh": round(P["lh"], 2), "la": round(P["la"], 2), "over25": round(P["over25"], 3), "btts": round(P["btts"], 3),
                         "pick": P["pick"], "mk": P.get("market"), "espn": e.get("espn"),
                         "trend": statistiche.match_trends(P, an.get("apps") or {}),
                         "clash": [{"title": i["title"], "text": i["text"]} for i in P["style"]["items"] if i["kind"] == "rule"][:3],
                         "lineups": P["lineups"]["home"]["source"], "referee": (P.get("referee") or {}).get("name"),
                         "scorers": [{"name": p["name"], "team": str(t), "p": round(p["pGoal"], 2)}
                                     for t, key in ((e["home"]["id"], "home"), (e["away"]["id"], "away"))
                                     for p in sorted(P["players"][key], key=lambda p: -p["pGoal"])[:2]],
                         "keys": keys_of(R, e), "P": _r(P)})
    hist = sorted(HISTORY.get("matches", {}).values(), key=lambda it: -it["start"])[:30]
    rr = recent_rounds(R)
    hist_ids = {str(it["id"]) for it in hist}
    reads = {k: _r(v, 3) for k, v in R["reads"].items() if recent_read(v, rr) or k in hist_ids}
    # tutti i giocatori con le statistiche della stagione: scheda del giocatore e ricerca
    players = [_r({"id": p["id"], "n": p.get("name"), "t": str(p.get("teamId")), "pos": p.get("pos"), "ap": p.get("appearances"),
                   "st": p.get("matchesStarted"), "min": p.get("minutesPlayed"), "g": p.get("goals"), "a": p.get("assists"),
                   "xg": p.get("expectedGoals"), "xa": p.get("expectedAssists"), "kp": p.get("keyPasses"), "sh": p.get("totalShots"),
                   "sot": p.get("shotsOnTarget"), "fo": p.get("fouls"), "fd": p.get("wasFouled"), "yc": p.get("yellowCards"),
                   "rc": p.get("redCards"), "sv": p.get("saves"), "mv": p.get("rating"),
                   "pv": p.get("ratingPV"),
                   # Opta (Opta Analyst): contrasti, intercetti, recuperi, duelli, conduzioni progressive, gol evitati
                   "tk": p.get("tackles"), "itc": p.get("interceptions"), "rec": p.get("recoveries"), "gw": p.get("groundWon"),
                   "gd": p.get("groundDuels"), "aw": p.get("aerialWon"), "ad": p.get("aerialDuels"), "pcar": p.get("progCarries"),
                   "gp": p.get("goalsPrevented"), "xgot": p.get("xgotConceded"), "mo": p.get("minutesOpta"),
                   # portieri: gol subiti e porte inviolate (tabellini ESPN); numero di maglia
                   **({"gc": p.get("goalsConceded"), "cs": p.get("cleanSheet") or 0} if p.get("pos") == "G" else {}),
                   "num": p.get("num")}, 2)
               for p in d.get("players") or [] if (p.get("minutesPlayed") or 0) > 0]
    players = [{k: v for k, v in p.items() if v is not None} for p in players]   # più leggero: niente campi vuoti
    snap = {
        "generatedAt": time.time(), "statsAt": d.get("fullAt"), "season": d.get("season"), "errors": source_errors(),
        "standings": [{"team": str(r["team"]["id"]), "pos": r["pos"], "p": r["p"], "w": r["w"], "d": r["d"], "l": r["l"],
                       "gf": r["gf"], "ga": r["ga"], "pts": r["pts"], "zone": r.get("zone"),
                       **({"ded": r["ded"]} if r.get("ded") else {})} for r in d["standings"]["total"]],   # punti di penalizzazione
        "teams": teams, "fixtures": fixtures, "squads": squads, "evidenza": senza_fanta(an["evidenza"]), "gustose": _r(an.get("gustose") or []),
        "metrics": pub["metrics"], "styleLabels": pub["styleLabels"], "N": len(A["T"]), "priorYear": A.get("priorYear"),
        "played": [{"id": e["id"], "home": str(e["home"]["id"]), "away": str(e["away"]["id"]), "hs": e["hs"], "as": e["as"],
                    "start": e["start"], "round": e.get("round"), "espn": e.get("espn")} for e in (d.get("played") or []) if e.get("hs") is not None],
        "live": [{"home": str(e["home"]["id"]), "away": str(e["away"]["id"]), "hs": e.get("hs"), "as": e.get("as"),
                  "clock": e.get("clock") or e.get("statusText"), "id": e["id"], "espn": e.get("espn"), "start": e.get("start")}
                 for e in d.get("live") or []],
        # conti dai tabellini (02/12/2026): ultime 10 partite di ogni squadra e sezione degli arbitri
        "ball10": an.get("ball10") or {}, "arbitri": an.get("arbitri"),
        "results": [{"home": str(e["home"]["id"]), "away": str(e["away"]["id"]), "hs": e["hs"], "as": e["as"],
                     "start": e["start"], "round": e.get("round")} for e in (d.get("played") or [])[:10]],
        "history": {"summary": model.history_summary(HISTORY, model.freq_1x2(PRIOR.get("results")), hist_boxes()),
                    "items": [{"id": it["id"], "round": it.get("round"), "home": str(it["home"]["id"]), "away": str(it["away"]["id"]),
                               "start": it["start"], "pick": (it.get("final") or it.get("latest") or {}).get("pick"),
                               "result": it.get("result"), "ok": (it.get("eval") or {}).get("pick"), "eval": it.get("eval"),
                               # com'è andata: il pronostico al calcio d'inizio e le statistiche vere
                               "f": it.get("final") if it.get("result") else None, "real": it.get("real")} for it in hist]},
        "players": players, "xpts": xpts_table(d),
        # salute delle fonti (rimedio 5 e secondo giro del 03/12/2026): età dei dati Opta della lega (epoch, null senza
        # Opta), salute di ogni fonte con l'età del suo ultimo dato buono, fonti ferme («stale»: le pagine mostrano
        # «dati controllati» solo se è vuota)
        "health": salute_pagina(), "taratura": taratura_pub(),
        # letture delle partite: come sono nati i gol, come hanno giocato, perché il pronostico è andato così
        "reads": reads, "rounds": {str(k): R["rounds"][k] for k in rr}, "profiles": profiles_out(R),
        "league": {"yellowGame": _r(A["L"].get("yellowGame"), 2), "key": LEGA_KEY, "name": LEGA["name"], "dir": LEGA["dir"], "espn": LEGA["espn"],
                   "fantacalcio": LEGA["fantacalcio"], "cup": CUP, "noXg": no_xg(), "xgEspn": ESPN_XG and not no_xg(), "xgFill": xg_fill(d), **xg_bz(), **league_more()},
        # coppa: nomi dei turni («Ottavi – andata»), proiezione della fase campionato, campionato di ogni squadra
        "roundNames": round_names(d), "proj": an.get("proj"), "race": an.get("race"),
        # coppa: dati ufficiali della UEFA (medie delle squadre e statistiche dei giocatori in Champions)
        **(uefa_out(d) if CUP else {}),
        # "minor": nel selettore stanno nel menu «Altri campionati» (richiesta dell'utente del 14/10)
        "leagues": [{"key": k, "name": v["name"], "dir": v["dir"], "minor": bool(v.get("minor"))} for k, v in LEGHE.items()],
    }
    # controlli automatici (controlli.py): incoerenze tra le parti, valori fuori scala, fonti a confronto
    try:
        # dal 19/12/2026 ogni anomalia si verifica (verifica.py): qui l'esame senza rete, in refresher la riparazione
        snap["checks"] = STATE["checks"] = _r(dict(controlli.summary(
            d, snap, HISTORY, MATCHES, dict(STATUS.get("usLinks") or {}, squadre=STATUS.get("usSquadre")), esamina=esamina, memoria=EXTRA.get("verifiche"),
            corrette=EXTRA.get("corrette"), voci=STATE.setdefault("voci", [])), at=time.time()), 3)
    except Exception as ex:
        log(f"Controlli automatici non fatti: {errtxt(ex)}")
    return clean_texts(snap)


def xg_fill(d):
    """Partite con gli xG dalla seconda fonte (la cronaca ESPN) perché Understat non le ha: {"n", "from"} per le
    pagine, None se Understat è in pari."""
    if SHOT_XG or not LEGA["understat"]:
        return None
    u = us_season(d)
    return dict({"n": u["fill"], "from": u["fillFrom"]}, **({"bz": u["fillBz"]} if u.get("fillBz") else {})) if u.get("fill") else None


def xg_bz():
    """{"xgBz": True} per le pagine quando gli xG dei tiri della cronaca sono quelli misurati di Bzzoiro (solo sul Mac,
    e non in Turchia dove la cronaca non ha i tiri); se no niente, così i dati del sito restano quelli di prima."""
    return {"xgBz": True} if SHOT_XG and BZZ.get("n") and not no_xg() else {}


def xpts_table(d):
    """Punti attesi (xPts) di ogni squadra da Understat: quanti punti avrebbe fatto, in media, con le occasioni create e
    concesse in ogni partita. {squadra: {partite, punti, xPts, xG, xGA}}."""
    u = us_season(d)
    out = {}
    # «giocate»: partite giocate dalla squadra, accanto a «n» (quelle con gli xG): la pagina può dire «su N partite delle
    # M giocate» (Championship, 03/12/2026: 18 squadre su 24 con 16-17 partite su 18, le altre senza tiri nella cronaca)
    played = collections.Counter(str(e[s]["id"]) for e in d.get("played") or [] if e.get("hs") is not None for s in ("home", "away"))
    for t in (u.get("teams") or {}).values():
        tid = team_by_name(d, t.get("title"))
        hs = t.get("history") or []
        if tid and hs:
            out[tid] = _r({"n": len(hs), "pts": sum(h.get("pts") or 0 for h in hs), "xpts": sum(model.num(h.get("xpts")) or 0 for h in hs),
                           "xg": sum(model.num(h.get("xG")) or 0 for h in hs), "xga": sum(model.num(h.get("xGA")) or 0 for h in hs)}, 2)
            out[tid]["giocate"] = played.get(str(tid), 0)
    return out


# ---------- server web ----------

def status_public():
    return {k: v for k, v in STATUS.items() if not k.startswith("_")}


def not_ready():
    return web.json_response({"loading": True, "status": status_public()}, status=503)


async def h_data(_):
    if not STATE["data"]:
        return not_ready()
    an = analysis()
    extras = {eid: {"confirmed": bool((x.get("lineups") or {}).get("confirmed")), "lineups": bool(x.get("lineups")),
                    "referee": (x.get("referee") or {}).get("name")}
              for eid, x in MATCHES.items() if not x.get("final")}
    R = readings()
    rr = recent_rounds(R, 3)
    return web.json_response({**STATE["data"], "analysis": an["pub"], "fixtures": an["fixtures"], "extras": extras,
                              "checks": STATE.get("checks"), "taratura": taratura_pub(),
                              "reads": {k: v for k, v in R["reads"].items() if recent_read(v, rr)},
                              "rounds": {str(k): R["rounds"][k] for k in rr}, "profiles": profiles_out(R),
                              "evidenza": an["evidenza"], "gustose": an.get("gustose") or [],
                              "trend": an.get("trend") or {}, "ball10": an.get("ball10") or {}, "arbitri": an.get("arbitri"),
                              "league": {"key": LEGA_KEY, "name": LEGA["name"], "espn": LEGA["espn"], "fantacalcio": LEGA["fantacalcio"], "cup": CUP,
                                         "noXg": no_xg(), "xgEspn": ESPN_XG and not no_xg(), "xgFill": xg_fill(STATE["data"]), **xg_bz(), **league_more()},
                              "roundNames": round_names(STATE["data"]), "proj": an.get("proj"), "race": an.get("race"),
                              "health": health_mac(),
                              **(uefa_out(STATE["data"]) if CUP else {}),
                              "leagues": [{"key": k, "name": v["name"], "port": v["port"], "minor": bool(v.get("minor"))}
                                          for k, v in LEGHE.items()],
                              "fantaTeams": len(FANTA.get("teams", [])), "status": status_public(), "now": time.time()})


LEGHE_OUT = {"sig": None, "out": None}


def leghe_out():
    """Riassunto di tutte le leghe dalle fotografie salvate sul disco (sito.sintesi): si rilegge solo se cambiano."""
    files = [(k, L, (DATA_BASE / L["dir"] if L["dir"] else DATA_BASE) / "fotografia.json") for k, L in LEGHE.items()]
    sig = tuple(f.stat().st_mtime if f.exists() else 0 for _, _, f in files)
    if LEGHE_OUT["sig"] != sig:
        out = []
        for k, L, f in files:
            snap = load_json(f, None) if f.exists() else None
            out.append(dict(sito.sintesi(snap) if snap else {}, key=k, name=L["name"], port=L["port"], espn=L["espn"],
                            minor=bool(L.get("minor"))))
        LEGHE_OUT.update(sig=sig, out=out)
    return LEGHE_OUT["out"]


async def h_leghe(_):
    """Schermata con tutte le leghe (pagina del Mac): una voce per lega, anche se il suo server è spento."""
    return web.json_response({"leghe": await asyncio.to_thread(leghe_out), "now": time.time()})


def find_event(eid):
    d = STATE["data"]
    for lst in (d.get("live") or [], d.get("next") or [], d.get("played") or []):
        for e in lst:
            if str(e["id"]) == str(eid):
                return e
    return None


async def h_match(req):
    if not STATE["data"]:
        return not_ready()
    e = find_event(req.match_info["id"])
    A = analysis()["A"]
    if not e or str(e["home"]["id"]) not in A["T"] or str(e["away"]["id"]) not in A["T"]:
        raise web.HTTPNotFound()
    P = model.predict(A, e["home"]["id"], e["away"]["id"], e, MATCHES.get(str(e["id"])), combos=True)
    P["keys"] = keys_of(readings(), e)
    P["trend"] = statistiche.match_trends(P, analysis().get("apps") or {})
    return web.json_response(P)


async def h_predict(req):
    if not STATE["data"]:
        return not_ready()
    h, a = req.query.get("h", ""), req.query.get("a", "")
    A = analysis()["A"]
    if h not in A["T"] or a not in A["T"] or h == a:
        raise web.HTTPBadRequest()
    P = model.predict(A, h, a)
    P["trend"] = statistiche.match_trends(P, analysis().get("apps") or {})
    return web.json_response(P)


async def h_history(_):
    items = sorted(HISTORY.get("matches", {}).values(), key=lambda it: -it["start"])
    R = readings()
    items = [dict(it, read=R["reads"].get(str(it["id"]))) for it in items]
    return web.json_response({"items": items, "summary": model.history_summary(HISTORY, model.freq_1x2(PRIOR.get("results")), hist_boxes())})


async def h_fanta(_):
    if not STATE["data"]:
        return not_ready()
    return web.json_response(model.fanta(analysis()["A"], FANTA, STATE["data"], MATCHES, SQUADS.get("players", {})))


async def h_snapshot(_):
    if not STATE["data"]:
        return not_ready()
    return web.json_response(snapshot())


IMG_TYPES = {"webp": "image/webp", "png": "image/png", "jpg": "image/jpeg"}


async def h_img(req):
    kind, iid = req.match_info["kind"], req.match_info["id"]
    if kind not in ("team", "player", "manager") or not iid.lstrip("-").isdigit() or f"{kind}-{iid}" in IMG_MISSING:
        raise web.HTTPNotFound()
    headers = {"Cache-Control": "max-age=604800"}
    for ext, ct in IMG_TYPES.items():
        f = IMGDIR / f"{kind}-{iid}.{ext}"
        if f.exists():
            return web.Response(body=f.read_bytes(), content_type=ct, headers=headers)
    if STATUS.get("mode") == "offline":   # nessuna richiesta esterna: solo le immagini già salvate
        raise web.HTTPNotFound()
    async with req.app["img_sem"]:
        try:
            url = img_url(kind, iid)
            if not url:
                IMG_MISSING.add(f"{kind}-{iid}")
                raise web.HTTPNotFound()
            async with HTTP["espn"].get(url, timeout=aiohttp.ClientTimeout(total=15)) as r:
                if r.status in (403, 404):
                    IMG_MISSING.add(f"{kind}-{iid}")
                    raise web.HTTPNotFound()
                if r.status != 200:
                    raise web.HTTPServiceUnavailable()
                ct = r.headers.get("Content-Type", "image/png").split(";")[0]
                body = await r.read()
        except (aiohttp.ClientError, asyncio.TimeoutError):
            raise web.HTTPNotFound()
    ext = {v: k for k, v in IMG_TYPES.items()}.get(ct, "png")
    (IMGDIR / f"{kind}-{iid}.{ext}").write_bytes(body)
    return web.Response(body=body, content_type=IMG_TYPES[ext], headers=headers)


LOGO_PX = 128   # pixel: i loghi delle squadre sul sito non vanno oltre (ESPN li dà a 500 o, ridotti, a 96)
LOGO_KB = 7     # KB: un logo del sito più pesante si riscarica una volta da ESPN, già compresso (06/12/2026)


def png_side(data):
    """Lato più lungo di un'immagine PNG (byte o percorso), dall'intestazione; 0 se non è un PNG o non c'è. Prima la
    soglia era in byte (40 KB): 94 loghi su 324 restavano a 500 pixel perché pesavano meno (rimedio 13 del 03/12/2026)."""
    try:
        if not isinstance(data, (bytes, bytearray)):
            with open(data, "rb") as f:
                data = f.read(24)
    except OSError:
        return 0
    if data[:8] != b"\x89PNG\r\n\x1a\n" or len(data) < 24:
        return 0
    return max(int.from_bytes(data[16:20], "big"), int.from_bytes(data[20:24], "big"))


def img_url(kind, iid, small=False):
    """Loghi e foto da ESPN (per gli allenatori ESPN non ha foto). small: il logo già ridotto a 96 pixel da ESPN."""
    if kind == "team":
        rev = {str(v): k for k, v in (ESPNMAP.get("teams") or {}).items()}
        if iid not in rev:
            return None
        if small:
            return f"https://a.espncdn.com/combiner/i?img=/i/teamlogos/soccer/500/{rev[iid]}.png&w=96&h=96"
        return f"https://a.espncdn.com/i/teamlogos/soccer/500/{rev[iid]}.png"
    if kind == "player":   # prima la foto di OneFootball (ESPN non ha quella di molti giocatori, in Premier quasi nessuna)
        x = REG["info"].get(iid) or {}
        if x.get("ofId"):
            return fonti.OF_PHOTO.format(id=x["ofId"])
        return f"https://a.espncdn.com/i/headshots/soccer/players/full/{x['espnId']}.png" if x.get("espnId") else None
    return None


async def prefetch_logos():
    """Scarica in anticipo i loghi mancanti, uno alla volta."""
    d = STATE["data"]
    for tid in (d or {}).get("teams", {}):
        if not any((IMGDIR / f"team-{tid}.{ext}").exists() for ext in IMG_TYPES) and img_url("team", tid):
            try:
                async with HTTP["espn"].get(img_url("team", tid), timeout=aiohttp.ClientTimeout(total=15)) as r:
                    if r.status == 200:
                        ct = r.headers.get("Content-Type", "image/png").split(";")[0]
                        ext = {v: k for k, v in IMG_TYPES.items()}.get(ct, "png")
                        (IMGDIR / f"team-{tid}.{ext}").write_bytes(await r.read())
            except (aiohttp.ClientError, asyncio.TimeoutError):
                pass
            await asyncio.sleep(0.3)


async def h_version(_):
    return web.json_response({"app": "serie-a-live", "version": CODE_VERSION})


async def running_version():
    """Versione del server gia' in ascolto sulla porta, None se la porta e' usata da altro."""
    base = f"http://127.0.0.1:{PORT}"
    try:
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=5)) as s:
            async with s.get(base + "/api/version") as r:
                if r.status == 200:
                    return (await r.json()).get("version")
            async with s.get(base + "/api/data") as r:   # versioni precedenti, senza /api/version
                if r.status in (200, 503) and "status" in await r.json():
                    return "precedente"
    except Exception:
        pass
    return None


async def replace_old_server():
    """Chiude un Serie A Live di versione precedente. True se la porta si e' liberata."""
    pids = subprocess.run(["lsof", "-ti", f"tcp:{PORT}", "-sTCP:LISTEN"], capture_output=True, text=True).stdout.split()
    for pid in pids:
        try:
            os.kill(int(pid), signal.SIGTERM)
        except (ProcessLookupError, ValueError):
            pass
    for _ in range(40):
        await asyncio.sleep(.25)
        if not subprocess.run(["lsof", "-ti", f"tcp:{PORT}", "-sTCP:LISTEN"], capture_output=True, text=True).stdout.strip():
            return True
    return False


# logo ufficiale della lega, solo per la pagina del Mac (non va sul sito: è un marchio e il sito è pubblico). Icone di
# OneFootball, aggiornate (ESPN ha ancora il vecchio logo «Serie A TIM»).
LEAGUE_LOGO = {"serie-a": 13, "premier": 9, "liga": 10, "bundesliga": 1, "ligue1": 23, "eredivisie": 36, "portugal": 35,
               "superlig": 8, "champions": 5, "serie-b": 30, "liga2": 28, "championship": 27, "europa": 7}


def png_alpha_bbox(data):
    """Riquadro della parte visibile di un PNG (non trasparente): (x0, y0, x1, y1), o None se il formato non è uno di
    quelli delle icone (8 bit, con tavolozza o RGBA, non interlacciato)."""
    import struct
    if data[:8] != b"\x89PNG\r\n\x1a\n":
        return None
    i, idat, trns, ihdr = 8, b"", b"", None
    while i < len(data):
        n = struct.unpack(">I", data[i:i + 4])[0]
        t, c = data[i + 4:i + 8], data[i + 8:i + 8 + n]
        i += 12 + n
        if t == b"IHDR":
            ihdr = struct.unpack(">IIBBBBB", c)
        elif t == b"IDAT":
            idat += c
        elif t == b"tRNS":
            trns = c
    if not ihdr or ihdr[2] != 8 or ihdr[3] not in (3, 6) or ihdr[6]:
        return None
    w, h, bpp = ihdr[0], ihdr[1], 1 if ihdr[3] == 3 else 4
    raw, stride, prev, p, pts = zlib.decompress(idat), w * bpp, bytearray(w * bpp), 0, []
    for y in range(h):
        f, line = raw[p], bytearray(raw[p + 1:p + 1 + stride])
        p += 1 + stride
        for x in range(stride):
            a, b, c = (line[x - bpp] if x >= bpp else 0), prev[x], (prev[x - bpp] if x >= bpp else 0)
            if f == 1:
                line[x] = (line[x] + a) & 255
            elif f == 2:
                line[x] = (line[x] + b) & 255
            elif f == 3:
                line[x] = (line[x] + (a + b) // 2) & 255
            elif f == 4:
                pa, pb, pc = abs(b - c), abs(a - c), abs(a + b - 2 * c)
                line[x] = (line[x] + (a if pa <= pb and pa <= pc else b if pb <= pc else c)) & 255
        prev = line
        for x in range(w):
            al = (trns[line[x]] if line[x] < len(trns) else 255) if bpp == 1 else line[x * 4 + 3]
            if al > 24:
                pts.append((x, y))
    if not pts:
        return None
    xs, ys = [q[0] for q in pts], [q[1] for q in pts]
    return min(xs), min(ys), max(xs), max(ys)


async def h_league_logo(req):
    """Logo ufficiale della lega senza i margini vuoti (le icone di OneFootball ne hanno molti: quella della Serie A
    occupa metà dell'immagine), così nella pagina del Mac si vede grande. Prima quello pulito di stemmi/, senza sfondo.
    Con ?k=<lega> lo stemma di un'altra lega (menu delle leghe e schermata con tutte le leghe)."""
    k = req.query.get("k")
    if k and k != LEGA_KEY:
        altro = ROOT / "stemmi" / f"{k}.png"
        if k not in LEGHE or not altro.exists():
            raise web.HTTPNotFound()
        return web.Response(body=altro.read_bytes(), content_type="image/png", headers={"Cache-Control": "max-age=86400"})
    pulito = ROOT / "stemmi" / f"{LEGA_KEY}.png"
    if pulito.exists():
        return web.Response(body=pulito.read_bytes(), content_type="image/png", headers={"Cache-Control": "max-age=86400"})
    f = CACHE / "lega-logo-ritagliato.png"
    if not f.exists() and LEAGUE_LOGO.get(LEGA_KEY) and STATUS.get("mode") != "offline":
        try:
            url = f"https://images.onefootball.com/icons/leagueColoredCompetition/128/{LEAGUE_LOGO[LEGA_KEY]}.png"
            async with HTTP["web"].get(url, timeout=aiohttp.ClientTimeout(total=15)) as r:
                if r.status == 200 and r.headers.get("Content-Type", "").startswith("image/"):
                    data = await r.read()
                    src = CACHE / "lega-logo.png"
                    src.write_bytes(data)
                    bb = png_alpha_bbox(data)
                    if bb:   # quadrato intorno alla parte visibile, con un margine di 2 pixel
                        side = max(bb[2] - bb[0], bb[3] - bb[1]) + 5
                        cx, cy = (bb[0] + bb[2]) // 2, (bb[1] + bb[3]) // 2
                        subprocess.run(["sips", "-c", str(side), str(side), "--cropOffset", str(max(0, cy - side // 2)),
                                        str(max(0, cx - side // 2)), str(src), "--out", str(f)], capture_output=True)
                    if not f.exists():
                        f.write_bytes(data)
        except (aiohttp.ClientError, asyncio.TimeoutError):
            pass
    if not f.exists():
        raise web.HTTPNotFound()
    return web.Response(body=f.read_bytes(), content_type="image/png", headers={"Cache-Control": "max-age=86400"})


async def h_favicon(_):
    """Icona della scheda del browser: lo stemma della lega (stemmi/), o l'emblema (emblemi.py), o il pallone dell'app ritagliato perché si
    veda anche piccolo."""
    emb = ROOT / "stemmi" / f"{LEGA_KEY}.png"
    if not emb.exists():
        emb = ROOT / "icone" / f"{LEGA_KEY}-192.png"
    if emb.exists():
        fav = CACHE / f"favicon-{LEGA_KEY}-64.png"
        if not fav.exists() or fav.stat().st_mtime < emb.stat().st_mtime:
            subprocess.run(["sips", "-z", "64", "64", str(emb), "--out", str(fav)], capture_output=True)
        if fav.exists():
            return web.Response(body=fav.read_bytes(), content_type="image/png", headers={"Cache-Control": "max-age=3600"})
    fav = CACHE / "favicon-64.png"
    src = ROOT / "Icona Serie A.png"
    if not fav.exists() and src.exists():
        tmp = CACHE / "favicon-crop.png"
        subprocess.run(["sips", "-c", "640", "640", str(src), "--out", str(tmp)], capture_output=True)
        subprocess.run(["sips", "-Z", "64", str(tmp), "--out", str(fav)], capture_output=True)
        tmp.unlink(missing_ok=True)
    if not fav.exists():
        raise web.HTTPNotFound()
    return web.Response(body=fav.read_bytes(), content_type="image/png", headers={"Cache-Control": "max-age=86400"})


async def h_index(_):
    return web.FileResponse(ROOT / "index.html", headers={"Cache-Control": "no-cache"})


@web.middleware
async def solo_dal_mac(req, handler):
    """Risponde solo alle pagine di questo Mac (revisione dell'08/11/2026). Il server ascolta già solo su 127.0.0.1,
    ma senza questi controlli un sito qualsiasi aperto nel browser poteva mandargli richieste e, con il DNS rebinding,
    leggere anche il fanta."""
    hosts = {f"127.0.0.1:{PORT}", f"localhost:{PORT}"}
    if req.host not in hosts:
        raise web.HTTPForbidden(text="Serie A Live risponde solo su 127.0.0.1")
    if req.method not in ("GET", "HEAD", "OPTIONS"):
        origin = req.headers.get("Origin", "")
        if origin not in {"http://" + h for h in hosts} or req.content_type != "application/json":
            raise web.HTTPForbidden(text="Richiesta non accettata")
    return await handler(req)


async def main():
    offline = "--offline" in sys.argv
    url = f"http://127.0.0.1:{PORT}/"
    HTTP["espn"] = aiohttp.ClientSession()
    HTTP["web"] = aiohttp.ClientSession(headers={"User-Agent": UA, "Accept-Language": "it-IT,it;q=0.9"})
    app = web.Application(middlewares=[solo_dal_mac])
    app.router.add_get("/", h_index)
    app.router.add_get("/favicon.png", h_favicon)
    app.router.add_get("/lega.png", h_league_logo)
    app.router.add_get("/favicon.ico", h_favicon)
    app.router.add_get("/api/data", h_data)
    app.router.add_get("/api/match/{id}", h_match)
    app.router.add_get("/api/leghe", h_leghe)
    app.router.add_get("/api/predict", h_predict)
    app.router.add_get("/api/history", h_history)
    app.router.add_get("/api/fanta", h_fanta)
    app.router.add_get("/api/snapshot", h_snapshot)
    app.router.add_get("/api/version", h_version)
    app.router.add_get("/img/{kind}/{id}", h_img)
    app["img_sem"] = asyncio.Semaphore(3)
    runner = web.AppRunner(app)
    await runner.setup()
    try:
        await web.TCPSite(runner, "127.0.0.1", PORT).start()
    except OSError:
        other = await running_version()
        if other and other != CODE_VERSION and await replace_old_server():
            print("Chiusa la versione precedente di Serie A Live: avvio quella aggiornata.", flush=True)
            await web.TCPSite(runner, "127.0.0.1", PORT).start()
        else:
            print(f"Serie A Live e' gia' in esecuzione su {url}" if other else
                  f"La porta {PORT} e' usata da un altro programma: chiudilo e riprova.", flush=True)
            if other and "--no-open" not in sys.argv:
                webbrowser.open(url)
            await HTTP["espn"].close()
            await HTTP["web"].close()
            return
    if not DATA_FILE.exists() and LEGA["dir"] and not offline:   # lega nuova: si parte da ESPN
        try:
            await espn_bootstrap()
        except Exception as e:
            log(f"Primo avvio non riuscito: {errtxt(e)}")
    if DATA_FILE.exists():
        STATE["data"] = load_json(DATA_FILE, None)
        if STATE["data"]:
            reg_seed(STATE["data"])
            repair_registry(STATE["data"])
            refresh_squads(STATE["data"])
            venue_standings(STATE["data"])
            STATUS["statsAt"] = STATE["data"].get("fullAt")
            log("Caricati gli ultimi dati salvati")
    if offline:
        STATUS.update(mode="offline")
    print(f"{LEGA['name']} pronta su {url}  (chiudi questa finestra o premi Ctrl+C per fermarla)", flush=True)
    if not offline:   # --offline: nessuna richiesta esterna, nemmeno per i loghi (revisione del 09/11/2026)
        asyncio.ensure_future(prefetch_logos())
    if "--no-open" not in sys.argv:
        webbrowser.open(url)
    if offline:
        log("Modalita' offline: nessuna richiesta esterna")
        await asyncio.Event().wait()
    else:
        await refresher()


# ---------- pezzi del server in altri file (divisione del 13/11/2026) ----------
# espn.py (ESPN e anagrafica) e verifica.py (verifica delle anomalie). Si importano qui in fondo, quando tutto è definito, e i
# loro nomi restano raggiungibili come server.<nome>: il resto del codice non cambia.
def _porta(nome):
    import importlib
    for k, v in vars(importlib.import_module(nome)).items():
        if not k.startswith("__"):
            globals().setdefault(k, v)


_porta("espn")
taratura_usa()   # subito, anche senza rete: pronostici con le stesse correzioni del giro prima
_porta("verifica")   # verifica delle anomalie a ogni aggiornamento (19/12/2026)


if __name__ == "__main__":
    try:
        if CLOUD:
            try:
                code = asyncio.run(cloud_main())
            except Exception as e:
                gh_note(f"Aggiornamento interrotto da un errore: {type(e).__name__}: {e}"[:500])
                raise
            sys.exit(code)
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
