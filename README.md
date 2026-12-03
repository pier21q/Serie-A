# Serie A Live

Sito: https://pier21q.github.io/Serie-A/

Il sito si aggiorna da solo sui computer di GitHub (GitHub Actions), anche con il Mac spento. Ogni 30 minuti
l'app riscarica i dati da ESPN, Understat, Fantacalcio.it e Wikipedia, ricalcola statistiche e pronostici
e ripubblica il sito, anche se non è cambiato niente.

Leghe: Serie A (in cima al sito), Premier League (`/premier/`), Liga (`/liga/`), Bundesliga (`/bundesliga/`), Ligue 1
(`/ligue1/`), Eredivisie (`/eredivisie/`), Liga Portugal (`/portugal/`), Süper Lig (`/superlig/`), Champions League
(`/champions/`), Serie B (`/serie-b/`), Liga 2 (`/liga2/`), Championship (`/championship/`), Europa League (`/europa/`)
e Conference League (`/conference/`).
Ognuna ha i suoi dati in una cartella del ramo `dati` e i suoi rami `storico-…` e `opta-…` (la Serie A senza suffisso).

Rami del repository:

- `main`: il codice dell'app e la programmazione (`.github/workflows/aggiorna.yml`)
- `dati`: i dati da cui riparte ogni aggiornamento (un solo commit, sovrascritto ogni volta)
- `dati-ieri`: lo stato di `dati` di una volta al giorno (alle 4), per tornare indietro se un giro rovina i dati
- `sito`: il sito pubblicato da GitHub Pages (un solo commit, sovrascritto ogni volta, mandato una volta a fine giro)
- `storico…`: tutte le versioni dello storico dei pronostici, una copia a ogni pronostico al calcio d'inizio o
  risultato nuovo (serve a recuperarlo se si rovina)

Per aggiornare subito: Actions → Aggiorna Serie A Live → Run workflow.
Com'è andato l'ultimo aggiornamento: `esecuzione.json` nel ramo `dati` (con la salute di ogni fonte); la serie degli
ultimi 30 giorni, una riga per giro, sta in `salute.jsonl` di ogni lega.

## Come si accorge di un guasto (dal 03/12/2026)

- **Giro rosso** quando qualcosa va storto davvero: il codice nuovo non passa la prova (`py_compile` e test, prima
  di toccare i dati), una lega non riesce a fare la pagina o a salvare lo storico, il sito o i dati non si salvano su
  GitHub. Una fonte esterna che non risponde (ESPN, Understat, Wikipedia…) non rende il giro rosso: resta un avviso.
- **Issue** (una sola per tipo, aggiornata a ogni giro senza nuove email, chiusa da sola quando passa):
  «Sito: giro automatico fallito» e «Sito: fonte ferma da oltre 48 ore».
- **Controllo esterno** (facoltativo): a ogni giro vero un segnale al servizio indicato nel segreto `HEALTHCHECK_URL`;
  se i segnali smettono di arrivare (sveglia ferma, GitHub fermo) il servizio manda un'email.
- **Storico protetto:** uno storico che non si legge o a cui manca una partita della versione precedente non va né nel
  ramo `dati` né nei rami `storico…` (giro rosso, resta quello di prima).

## Da fare una volta sola (il proprietario del repository)

1. **Controllo esterno con healthchecks.io** (gratuito): creare un account, poi un controllo («Add Check») con
   periodo 30 minuti e tolleranza («grace») 45 minuti, e un'email come canale di avviso. Copiare l'indirizzo del
   controllo (`https://hc-ping.com/…`) e metterlo nel repository in Settings → Secrets and variables → Actions →
   New repository secret, nome `HEALTHCHECK_URL`. Dal giro dopo arriva un segnale ogni 30 minuti circa; se per 75
   minuti non ne arriva nessuno, o arriva un «fail», healthchecks.io manda l'email. Senza il segreto il passo non fa
   nulla.
2. **Sveglia esterna (cron-job.org):** nelle impostazioni del lavoro che avvia il workflow accendere l'avviso per email
   quando la chiamata non riesce (o si disattiva da sola dopo troppi errori). Annotare la data di scadenza del token
   di GitHub usato da cron-job.org («Sveglia Serie A», token a grana fine), con un promemoria 14 giorni prima;
   rinnovarlo con la durata massima consentita e aggiornarlo su cron-job.org.
3. **Regola contro push forzati e cancellazioni dei rami `storico…`:** Settings → Rules → Rulesets → New ruleset →
   New branch ruleset; nome «Storico protetto», Enforcement status «Active», nessun bypass; Target branches → Add
   target → Include by pattern → `storico*`; spuntare «Restrict deletions» e «Block force pushes» (nient'altro: i
   giri devono poter aggiungere commit). Prova: `git push -f` su un ramo `storico` deve essere rifiutato.
4. **Email delle issue:** in alto nella pagina del repository, Watch → All Activity (o Custom → Issues), e nelle
   impostazioni di GitHub (Notifications) l'email accesa per «Watching».
