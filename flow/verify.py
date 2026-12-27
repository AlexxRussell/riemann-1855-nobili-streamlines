"""Rebuild the physical and trajectory proofs, test six public statements,
and check the complete dependency closure with the stock kernel.

Uses the same two command-line options as ../lean/verify.py. No download,
change to a dependency, or prior build of these proofs is required.
"""
import argparse
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'lean'
PDE = HERE.parent / 'potential'
SLAB = HERE.parent / 'slab'
OPEN = 'e7af888089e50b773be2335fa5af81a21f73aeaef07bd8171d70f8af99cb7fa4'
CORE = runpy.run_path(str(BASE / 'verify.py'))
require = CORE['require']
sha = CORE['sha']
FROZEN = {
    'levels': '4831d0e117009da6e0dc4854cc6a3b1136282c071f8c36f21138b3b54f6fc557',
    'unique': 'f95dbb4a889c64c55acfd0fb4e69bcf264294298cdf1f816391c2c037ee9f037',
}
ADD = ['Lines.' + x for x in
       'Unique Slices Axis Far Chord Plate Levels Continuity Smooth'.split()] + ['Lines']
MODEL = '3906515c3f58a31478c26c48ffa25c49aec62ba4592877fee004af28cea90273'
PHYSICAL = 'c42efb8318c042c04c6a2ed016dddd732695d6b3cafcc180bb76754019fcbce7'
FIELD = ['Field.' + x for x in
         'Data Calculus Derivatives Reflection Pole Source Regular Assemble'.split()] + ['Field']
IMAGES = ['Slab.' + x for x in
          'Series Sum Charges Delta Component Far Reflection Axis Solution'.split()] + ['Slab']
LAYERS = [(BASE, CORE['MODULES']), (HERE, ADD), (PDE, FIELD), (SLAB, IMAGES)]
THEOREMS = [
    'Nobili.open_slab', 'Nobili.Images.green', 'Nobili.Images.exists_slab', 'Referee.slab',
    'Nobili.GreenPotential.construct', 'Nobili.GreenPotential.positive_curvature',
    'Nobili.green_lines', 'Referee.physical',
    'Nobili.stream_unique', 'Nobili.StokesStream.increasing',
    'Nobili.StokesStream.plate_decay', 'Nobili.StokesStream.plate_strict',
    'Nobili.StokesStream.unique_exit', 'Nobili.Level.cont', 'Nobili.Level.bend',
    'Nobili.all_levels', 'Referee.levels', 'Referee.unique',
]


def checked_sources():
    CORE['freeze']()
    require(sha(SLAB / 'frozen-open.txt') == OPEN, 'slab statement')
    for key, expected in FROZEN.items():
        require(sha(HERE / ('frozen-' + key + '.txt')) == expected, key)
    model = PDE / 'frozen-model.txt'
    require(sha(model) == MODEL, 'model digest')
    require(sha(PDE / 'frozen-physical.txt') == PHYSICAL, 'physical digest')
    text = (PDE / 'src/Field/Data.lean').read_text()
    start = text.index('structure GreenPotential')
    end = text.index('namespace GreenPotential', start)
    require(text[start:end].strip() == model.read_text().strip(), 'model definition')
    before = {}
    for folder, order in LAYERS:
        src = folder / 'src'
        files = {'.'.join(f.relative_to(src).with_suffix('').parts): f
                 for f in src.rglob('*.lean')}
        require(set(files) == set(order), 'source inventory in ' + folder.name)
        for name in order:
            for ref in re.findall(r'(?m)^import (\S+)', files[name].read_text()):
                if ref.partition('.')[0] in ('Nobili', 'Lines', 'Field', 'Slab'):
                    require(ref in before, f'{name} imports {ref} out of order')
            before[name] = sha(files[name])
    return before


def referee():
    lines = ['import Slab', 'import Field', CORE['referee'](), 'open scoped ContDiff', 'namespace Referee']
    for key, thm in [('levels', 'all_levels'), ('unique', 'stream_unique')]:
        statement = (HERE / ('frozen-' + key + '.txt')).read_text().strip()
        lines.append(f'theorem {key} : {statement} := Nobili.{thm}')
    statement = (PDE / 'frozen-physical.txt').read_text().strip()
    lines.append(f'theorem physical : {statement} := Nobili.green_lines')
    opened = (SLAB / 'frozen-open.txt').read_text().strip()
    lines.append(f'theorem slab : {opened} := Nobili.open_slab')
    lines.append('end Referee')
    return '\n'.join(lines) + '\n' + ''.join('#print axioms ' + t + '\n' for t in THEOREMS)


def axioms(out):
    CORE['check_axioms'](out)
    for name in THEOREMS:
        hits = re.findall(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", out)
        require(len(hits) == 1 or f"'{name}' does not depend on any axioms" in out, name)
        for hit in hits:
            used = {s.strip() for s in hit.split(',') if s.strip()}
            require(used <= CORE['ALLOWED'], f'Unexpected axioms for {name}')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bin', type=Path, help='Lean 4.33.1 bin directory')
    p.add_argument('--packages', type=Path, default=BASE / '.lake/packages')
    args = p.parse_args()
    before = checked_sources()
    pkg = args.packages.resolve()
    paths = CORE['dependency_paths'](pkg)
    print('Mathlib', CORE['MATHLIB'], flush=True)
    for dep in paths:
        for item in ('Lines', 'Lines.olean', 'Field', 'Field.olean', 'Slab', 'Slab.olean', 'RefereeFlow.olean'):
            require(not (dep / item).exists(), 'Project import collision in ' + str(dep))
    bindir = args.bin
    if bindir is None:
        lean = shutil.which('lean')
        require(lean, 'Select the Lean release with --bin.')
        prefix = subprocess.check_output([lean, '--print-prefix'], cwd=BASE, text=True)
        bindir = Path(prefix.strip()) / 'bin'
    bindir = bindir.resolve()

    with tempfile.TemporaryDirectory(prefix='nobili-flow-') as td:
        root = Path(td).resolve()
        env = os.environ.copy()
        env.pop('LEAN_SYSROOT', None)
        env.update(LEAN_PATH=os.pathsep.join(map(str, [root, *paths])),
                   LEAN_NUM_THREADS='1', PATH=str(bindir) + os.pathsep + env.get('PATH', ''))

        def run(tool, *params):
            proc = subprocess.run([bindir / tool, *params], cwd=root, env=env, timeout=7200,
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if proc.stdout:
                print(proc.stdout, end='', flush=True)
            proc.check_returncode()
            return proc.stdout

        version = run('lean', '--version')
        require('version 4.33.1,' in version and 'Release' in version and CORE['COMMIT'] in version,
                'Expected the stock Lean release')
        folders = [(folder / 'src', modules) for folder, modules in LAYERS]
        for folder, modules in folders + [(root, ['RefereeFlow'])]:
            for module in modules:
                path = Path(*module.split('.'))
                dest = (root / path).with_suffix('.olean')
                dest.parent.mkdir(exist_ok=True, parents=True)
                src = (folder / path).with_suffix('.lean')
                if folder == root:
                    src.write_text(referee())
                else:
                    require(sha(src) == before[module], module)
                print('Checking', module, sha(src), flush=True)
                out = run('lean', '-j2', '-DwarningAsError=true', '-R', folder, '-o', dest, src)
                if folder == root:
                    axioms(out)
        out = run('leanchecker', '-v', 'Nobili', 'Lines', 'Field', 'Slab', 'RefereeFlow')
        seen = re.findall(r'(?m)^replaying ([\w.]+)$', out)
        require(sorted(seen) == sorted(list(before) + ['RefereeFlow']), 'kernel replay inventory')
        for module in ('Slab', 'RefereeFlow'):
            print('Starting fresh replay of', module, flush=True)
            out = run('leanchecker', '-v', '--fresh', module)
            require(f'replaying {module} with --fresh' in out, module)
    require(checked_sources() == before, 'source changes')
    require(CORE['dependency_paths'](pkg) == paths, 'dependencies')
    print('PASS. Six literal statements, all modules and two independent fresh kernel replays.')


if __name__ == '__main__':
    main()
