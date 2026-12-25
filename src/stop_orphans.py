"""Stop multiprocessing workers of this project's verifier whose parent process is gone (cwd must be this src directory)."""
import psutil, os
here = os.path.dirname(os.path.abspath(__file__)).lower()
for p in psutil.process_iter(['pid', 'ppid', 'name', 'cmdline']):
    try:
        if 'python' in (p.info['name'] or '').lower() and 'multiprocessing.spawn' in ' '.join(p.info['cmdline'] or []):
            c = p.cwd().lower(); par = psutil.pid_exists(p.info['ppid']); print(p.pid, c, 'parent alive' if par else 'orphan')
            if c.rstrip('\\') == here and not par: p.terminate(); print('  stopped')
    except psutil.Error as e: print(p.pid, e)
