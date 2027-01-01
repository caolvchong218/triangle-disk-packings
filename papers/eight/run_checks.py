"""Reproduce the arithmetic parts of the eight-triangle argument.

From any directory run python -ISB path/to/run_checks.py with Python 3.10+.
Uses the bundled scripts and the standard library. No network access.
"""
import runpy
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root))
sys.dont_write_bytecode = True
for name in ('explicit_check', 'extra_bounds', 'ringspan', 'gap_groups',
             'explicit_chain_check'):
    print(f'[{name}.py]', flush=True)
    runpy.run_path(str(root / (name + '.py')), run_name='__main__')
print('All arithmetic checks passed. See README.md for the geometric argument.')
