#!/usr/bin/env python3
"""Fresh Lean build, exact checks, or a stored-record audit. See VERIFY.md."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
    raise RuntimeError('enable Python assertions and unset PYTHONOPTIMIZE')

root = Path(__file__).resolve().parent
os.chdir(root)
src = root/'lean'
tests = root/'tests'
rev = '0df444a360eaa60ab8c11dca51a86af692955474'
toolchain = 'leanprover/lean4:v4.33.1'
os.environ.update(PYTHON=sys.executable, PYTHONDONTWRITEBYTECODE='1', OMP_NUM_THREADS='1',
                  OPENBLAS_NUM_THREADS='1', VECLIB_MAXIMUM_THREADS='1', MKL_NUM_THREADS='1')


def run(command, cwd=root, env=None):
    proc = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        print(proc.stdout, flush=True)
        raise RuntimeError(f'{command} returned {proc.returncode}')
    return proc.stdout


def manifest():
    files = (src/'modules.txt').read_text().split()
    assert len(files) == len(set(files))
    assert set(files) == {p.name for p in src.glob('*.lean')}
    assert (src/'lean-toolchain').read_text().strip() == toolchain
    assert rev in (src/'lakefile.toml').read_text()
    graph, names = {}, []
    for name in files:
        text = (src/name).read_text()
        assert not re.search(r'\b(axiom|sorry|admit|native_decide)\b', text)
        imports = re.findall(r'^import (\w+)', text, re.M)
        dependencies = {t+'.lean' for t in imports if t != 'Mathlib'}
        assert dependencies <= graph.keys(), (name, dependencies-graph.keys())
        graph[name] = dependencies
        names.extend(re.findall(r'^#print axioms (\S+)', text, re.M))
    assert 'Three.Bellman.paper' in names and 'Three.Orbit.denominator' in names
    return graph, names


def audit(text):
    graph, names = manifest()
    info = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",text)
    assert [t[0] for t in info] == names
    allowed = {'propext','Classical.choice','Quot.sound'}
    for name, raw in info:
        if raw:
            assert set(t.strip() for t in raw.split(',')) <= allowed, (name,raw)
    assert 'sorryAx' not in text and 'error:' not in text
    assert rev in text and 'version 4.33.1' in text
    print('axiom audit passed',len(graph),'modules',len(info),'reports',flush=True)


def build(output, workers):
    graph,_ = manifest()
    deps = Path(os.environ.get('MATHLIB_PACKAGES',src/'.lake/packages')).resolve()
    assert (deps/'mathlib/.lake/build/lib/lean/Mathlib').is_dir(), 'See VERIFY.md for Mathlib setup'
    assert run(['git','rev-parse','HEAD'],deps/'mathlib').strip() == rev
    version = run(['lean','+'+toolchain,'--version'],src)
    assert 'version 4.33.1' in version
    print(version.strip(),rev,flush=True)
    with tempfile.TemporaryDirectory(prefix='incentives-') as tmp:
        paths = [tmp]+[str(p) for p in sorted(deps.glob('*/.lake/build/lib/lean'))]
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(paths))
        env.setdefault('LEAN_NUM_THREADS','2')

        def compile_file(name):
            target = Path(tmp)/(name.removesuffix('.lean')+'.olean')
            return run(['lean','+'+toolchain,'-DwarningAsError=true','-o',str(target),name],src,env)

        logs = {}
        remaining = dict(graph)
        pending = {}
        with ThreadPoolExecutor(max_workers=workers) as pool:
            while pending or remaining:
                for name, req in list(remaining.items()):
                    if len(pending) >= workers:
                        break
                    if req <= logs.keys():
                        pending[pool.submit(compile_file,name)] = name
                        del remaining[name]
                assert pending
                for future in wait(pending,return_when=FIRST_COMPLETED).done:
                    name = pending.pop(future)
                    logs[name] = future.result()
                    print('compiled',name,flush=True)
        report = version+'Mathlib '+rev+'\n'+''.join('\nChecking '+k+'\n'+logs[k] for k in graph)
        audit(report)
        (output/'lean.log').write_text(report)


def checks(output):
    import numpy, scipy, sympy
    versions = 'Python '+sys.version.split()[0]+' NumPy '+numpy.__version__+' SciPy '+scipy.__version__+' SymPy '+sympy.__version__
    print(versions,flush=True)
    (output/'versions.log').write_text(versions+'\n')
    for group in ['exact','tickets','supporting','replay']:
        report = run(['sh','tests/check.sh',group])
        (output/(group+'.log')).write_text(report)
        print('passed',group,flush=True)
    for name in ['tubes','second','cover','finite','finite_direct','reject']:
        report = run([sys.executable,'-B',str(tests/(name+'.py'))])
        (output/(name+'.log')).write_text(report)
        print(report.strip().splitlines()[-1],flush=True)
    comparison = run([sys.executable,'-B','tests/compare.py',str(output)])
    print(comparison,end='')
    (output/'comparison.log').write_text(comparison)


def records():
    for line in Path('SHA256SUMS').read_text().splitlines():
        digest,name = line.split('  ',1)
        assert sha256(Path(name).read_bytes()).hexdigest()==digest,name
    audit(Path('records/lean.log').read_text())
    for key, phrase in [('cover','69900 corner keys'),('finite_direct','593774 profiles'),
                        ('second','138 Taylor leaves 197'),('reject','seven negative tests passed'),
                        ('tubes','9 intervals 18 pieces passed')]:
        assert phrase in Path('records',key+'.log').read_text()
    print('Stored records and SHA256SUMS passed. No proofs or calculations rerun.')


def example():
    sys.path.insert(0,str(tests))
    import finite
    import json
    d = json.loads(finite.path.read_text())
    finite.verify(8,d['8'])
    print('eight-voter optimum',d['8']['primal'][-1])
    key = (4,0,1,0,0,3)
    print('second binding profile',key,'integer coefficients',finite.row(8,key))


if __name__ == '__main__':
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('mode',choices=['example','records','all','checks','lean'])
    args.add_argument('--workers',type=int,default=1)
    args.add_argument('--out',type=Path,default=Path('rerun'))
    opts = args.parse_args()
    if opts.mode == 'records':
        records()
    elif opts.mode == 'example':
        example()
    else:
        assert opts.workers >= 1 and opts.out.resolve() != (root/'records').resolve()
        opts.out.mkdir(exist_ok=True,parents=True)
        if opts.mode in ('all','checks'):
            checks(opts.out)
        if opts.mode in ('all','lean'):
            build(opts.out, opts.workers)
