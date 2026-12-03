"""Dati per i test (03/12/2026). Sul Mac i test leggono i dati veri (della Serie A, o della lega di SERIEA_LEGA).
Dove non ci sono, come su GitHub prima di ogni giro (cartella dei dati vuota), si usa una copia temporanea dei dati di
prova veri ritagliati della Premier League (tests/dati_prova, rifatti con tests/dati_prova/ritaglia.py): così la classe
Dati di test_minimi prova il modello invece di saltare. Va importato prima di server (che legge la cartella dei dati
quando si importa); i dati di prova non si toccano: si lavora su una copia, cancellata alla fine."""
import atexit
import os
import shutil
import sys
import tempfile
from pathlib import Path

PROVA = Path(__file__).resolve().parent / "dati_prova"
LEGA_PROVA = "premier"


def dati_veri():
    """C'è data.json nella cartella dei dati che server leggerebbe? (stessa regola di server.DATA_BASE e DATA_DIR)"""
    base = Path(os.environ.get("SERIEA_DATA_DIR") or Path.home() / "Library" / "Application Support" / "Serie A Live")
    lega = os.environ.get("SERIEA_LEGA") or "serie-a"
    return (base / ("" if lega == "serie-a" else lega) / "cache" / "data.json").exists()


def prepara():
    """-> True se i test useranno i dati di prova."""
    if "server" in sys.modules or dati_veri() or not (PROVA / LEGA_PROVA / "cache" / "data.json").exists():
        return False
    tmp = tempfile.mkdtemp(prefix="serie-a-live-prova-")
    atexit.register(shutil.rmtree, tmp, True)
    shutil.copytree(PROVA / LEGA_PROVA, Path(tmp) / LEGA_PROVA)
    os.environ["SERIEA_DATA_DIR"] = tmp
    os.environ["SERIEA_LEGA"] = LEGA_PROVA
    os.environ.setdefault("SERIEA_SITE_DIR", str(Path(tmp) / "sito"))
    return True


DATI_DI_PROVA = prepara()
