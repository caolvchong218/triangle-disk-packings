"""Offline exact checks for the full set of exported disk packings."""
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal
from pathlib import Path
import sys, subprocess, json

ROOT = Path(__file__).resolve().parent


def check(row):
    n = row['n']
    name = f"certificates/{n}.json"
    data = json.loads((ROOT/name).read_text(encoding='utf8'))
    if data['case']['n'] != n or data['certificate']['side'] != row['radius']:
        raise ValueError(f'{name}: index does not match the certificate')
    if 'previous' in row:
        difference = Decimal(row['previous']) - Decimal(row['radius'])
        if not difference == Decimal(row['improvement']) > 0:
            raise ValueError(f'{name}: inconsistent comparison')
    return subprocess.check_output(
        [sys.executable, "-IB", "verify.py", name], cwd=ROOT, text=True
    ).strip()


if __name__ == '__main__':
    rows = []
    for table in ('index.json', 'extended.json'):
        rows.extend(json.loads((ROOT/table).read_text(encoding="utf8")))
    files = {int(p.stem) for p in (ROOT/'certificates').glob("*.json")}
    if files != {r['n'] for r in rows} or len(files) != len(rows):
        raise ValueError('Inconsistent lists of certificates')
    with ProcessPoolExecutor(max_workers=4) as pool:
        for line in pool.map(check, rows):
            print(line, flush=True)
    print(f"Passed: {len(rows)} files, {sum(n*(n-1)//2 for n in files)} pairs.")
    subprocess.run([sys.executable, "-IB", "lattice.py", "--check-full"], cwd=ROOT, check=True)
