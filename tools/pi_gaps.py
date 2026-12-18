#!/usr/bin/env python3
"""Second pass: one Pi worker per unit whose coverage file reports unformalized paragraphs."""
import concurrent.futures as cf, glob, json, os, subprocess, sys, time
sys.path.insert(0, os.path.dirname(__file__))
import pi_run as P

OUT = f'{P.HOME}/unit-tarballs-gap'

def gaps(u):
    p = f'{P.REPO}/coverage/{u["id"]}.json'
    if not os.path.exists(p): return []
    return [l for l in json.load(open(p))['labels']
            if int(l.get('formalized') or 0) < int(l.get('paragraphs') or 0)]

def run(u):
    uid, m = u['id'], u['module']; mp = u['module_path']; d = f'{P.WORK}/gap-{uid}'; log = f'{P.WORK}/gap-{uid}.log'
    if os.path.exists(f'{OUT}/{uid}.tar.gz'): return uid, 'cached'
    g = gaps(u)
    subprocess.run(['rm', '-rf', d]); subprocess.run(['cp', '-r', P.BASE, d], check=True)
    fs = [f'CppStd/{mp}.lean', f'coverage/{uid}.json'] + (['CppStd/' + mp] if os.path.isdir(f'{P.REPO}/CppStd/{mp}') else [])
    subprocess.run(f'tar cf - {" ".join(fs)} | tar xf - -C {d}', shell=True, cwd=P.REPO, check=True)
    open(f'{d}/CppStd/Units.lean', 'w').write(f'import CppStd.{m}\n')
    open(f'{d}/TASK.md', 'w').write(P.TASK.format(**dict(u, labels=', '.join(u['labels']), draft=P.DRAFT)))
    items = '\n'.join(f"- [{l['label']}] {l.get('formalized', 0)}/{l.get('paragraphs', 0)}: {l.get('gaps', '')}" for l in g)
    msg = (f'TASK.md describes a formalization unit that an earlier worker already wrote (CppStd/{mp}.lean and '
           f'CppStd/{mp}/). Its coverage file coverage/{uid}.json reports these paragraphs as not formalized:\n{items}\n\n'
           f'Close these gaps. For each one, read the paragraph in the draft range and the existing Lean, then add real '
           f'Lean content for it (a new helper file under CppStd/{mp}/ imported from CppStd/{mp}.lean is the safest; '
           f'do not delete or weaken existing declarations). Introductory and scope paragraphs can be formalized as the '
           f'data they state (what the subclause covers, which components/headers it describes, which requirements '
           f'apply), notes and examples as theorems or checks over the existing model. Then update the label entries in '
           f'coverage/{uid}.json (formalized count, decls, gaps). Leave a paragraph as a gap only if it has no content a '
           f'definition, predicate, data table or theorem could state, and say why. All hard rules of TASK.md apply; '
           f'`lake build CppStd.{m}` must pass. Never run a Lean command without a `timeout 180` prefix.')
    before = sum(int(l.get('formalized') or 0) for l in json.load(open(f'{d}/coverage/{uid}.json'))['labels'])
    cont = False
    for r in range(4):
        P.pi(d, msg, log, cont); cont = True
        errs, _ = P.check(u, d)
        open(log, 'a').write(f'\n===== CHECK round {r}: errs={errs}\n')
        if not errs: break
        msg = 'The automatic check failed. Fix every item without removing formalized content:\n- ' + '\n- '.join(errs)
    errs, _ = P.check(u, d)
    if errs: return uid, 'failed: ' + '; '.join(e[:150] for e in errs)
    after = sum(int(l.get('formalized') or 0) for l in json.load(open(f'{d}/coverage/{uid}.json'))['labels'])
    subprocess.run(['tar', 'czf', f'{OUT}/{uid}.tar.gz'] + P.files(u, d) + [f'coverage/{uid}.json'], cwd=d, check=True)
    return uid, f'ok {before}->{after}'

if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True)
    todo = [u for u in P.UNITS if gaps(u)]
    print(len(todo), 'units with gaps', flush=True)
    with cf.ThreadPoolExecutor(int(sys.argv[1])) as ex:
        futs = [ex.submit(run, u) for u in todo]
        for f in cf.as_completed(futs):
            print(time.strftime('%H:%M:%S'), *f.result(), flush=True)
