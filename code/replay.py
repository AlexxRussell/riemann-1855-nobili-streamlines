"""Recheck the algebra, two numerical representations and embedded data.

Run from the extracted copy. Only temporary files are written. Numerical
reports can differ in the last digits on other machines. Use --exact
to require the saved numbers to be bitwise reproducible as text.
"""
import argparse
import json
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

CODE = Path(__file__).resolve().parent
ROOT = CODE.parent


def require(ok, description):
    if not ok:
        raise ValueError(description)


def numbers(left, right, tol):
    if type(left) != type(right):
        return False
    if isinstance(left, list):
        return len(left) == len(right) and all(numbers(u, v, tol) for u, v in zip(left, right))
    if isinstance(left, dict):
        return left.keys() == right.keys() and all(numbers(left[k], right[k], tol) for k in left)
    if isinstance(left, float):
        return math.isfinite(left) and math.isclose(left, right, rel_tol=tol, abs_tol=tol)
    return left == right


def embedded():
    data = json.loads((CODE / 'explorer.json').read_text())
    data['derivatives'] = json.loads((CODE / 'tangents.json').read_text())
    panels = json.loads((CODE / 'panels.json').read_text())
    require(panels['panels'] == data['panels'][:2] and panels['levels'] == data['levels']
            and data['steps'] == panels['steps'] == 144, 'different panels')
    require(len(data['panels']) == len(data['derivatives']) == 12, 'incomplete illustration')
    require(len(data['levels']) == 10, 'missing level')
    payload = json.dumps(data, allow_nan=False, separators=(',', ':'))
    html = (ROOT / 'streams.html').read_text()
    require(html.count(payload) == 1 and '__DATA__' not in html, 'embedded data')
    print('PASS. The figure data and all twelve offline views match the saved arrays.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exact', action='store_true')
    args = parser.parse_args()
    embedded()
    with tempfile.TemporaryDirectory(prefix='meridian-') as td:
        tmp = Path(td)
        for filename in ('check_exact', 'check_identities', 'check_cylinder', 'check_wall', 'check_exits', 'curves', 'tangents'):
            shutil.copyfile(CODE / (filename + '.py'), tmp / (filename + '.py'))

        def run(label, *extra, record=None):
            startup = ("import runpy,sys\n"
                       "sys.path.insert(0, sys.argv.pop(1))\n"
                       "sys.argv.pop(0)\n"
                       "runpy.run_path(sys.argv[0], run_name='__main__')\n")
            proc = subprocess.run([sys.executable, '-I', '-B', '-c', startup, tmp,
                                   tmp / (label + '.py'), *extra], check=True, cwd=tmp,
                                  capture_output=True, timeout=450)
            if record is not None:
                expected = (ROOT / 'replay' / (record + '.txt')).read_bytes()
                if args.exact or label in ('check_exact', 'check_identities'):
                    require(proc.stdout == expected, record + ' report')
            print(proc.stdout.decode().strip(), flush=True)

        for label in ('identities', 'exact', 'cylinder', 'wall', 'exits'):
            run('check_' + label, record=label)
        run('curves')
        run('curves', '--extended')
        run('tangents', record='tangents')
        for name, tol in [('panels.json', 1.1e-10), ('explorer.json', 1.1e-10),
                          ('tangents.json', 1.1e-7)]:
            raw = (tmp / name).read_bytes()
            saved = (CODE / name).read_bytes()
            require(raw == saved or (not args.exact and numbers(json.loads(raw), json.loads(saved), tol)),
                    name + ' changed')
            print('PASS.', name, 'exact match' if raw == saved else 'within tolerance', flush=True)


if __name__ == '__main__':
    main()
