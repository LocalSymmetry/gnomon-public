"""Replay selected Lean proofs and the separate finite computation in isolation."""
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

base = Path(__file__).resolve().parent

def run(cmd, cwd):
    result = subprocess.run(cmd, check=True, cwd=cwd, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding='utf-8')
    print(result.stdout, flush=True)
    return result.stdout

def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit('Use Python 3.10 or later with assertions enabled')
    version = run(['lean', '--version'], base)
    assert 'version 4.33.0,' in version
    for name, count in [('Graph.lean', 8), ('Structural.lean', 14)]:
        out = run(['lean', '-j1', name], base)
        rows = re.findall(r'depends on axioms: \[([^\]]+)\]', out)
        assert len(rows) == count and 'warning:' not in out and 'error:' not in out
        assert all(set(row.split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}
                   for row in rows)
    print('Partial Lean checks passed. The full theorem remains unverified.', flush=True)
    if '--lean-only' in sys.argv:
        return
    with TemporaryDirectory() as tmp:
        for script in ['exact.py', 'trees.py', 'burnside.py']:
            run([sys.executable, str(base / script)], tmp)
        result = json.loads((Path(tmp) / 'exact.json').read_text())
        assert result == json.loads((base / 'exact.json').read_text())
        assert not result['unresolved']
        print('Finite computation reproduced and matched the archived data.')

if __name__ == '__main__':
    main()
