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
- `sito`: il sito pubblicato da GitHub Pages (un solo commit, sovrascritto ogni volta)
- `storico`: una copia al giorno dello storico dei pronostici, con tutte le versioni (serve a recuperarlo se si rovina)

Per aggiornare subito: Actions → Aggiorna Serie A Live → Run workflow.
Com'è andato l'ultimo aggiornamento: `esecuzione.json` nel ramo `dati`.
