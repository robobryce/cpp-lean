#!/usr/bin/env python3
"""Run one Pi worker per remaining unit; verify, retry with feedback, emit tarballs."""
import concurrent.futures as cf, json, os, re, shutil, subprocess, sys, time

HOME = os.path.expanduser('~')
REPO = f'{HOME}/repos/cpp-lean'
BASE = f'{HOME}/work/_base'
WORK = f'{HOME}/work'
OUT = os.environ.get('OUT', f'{HOME}/unit-tarballs')
DRAFT = f'{HOME}/repos/cppdraft/source'
ENV = dict(os.environ, PATH=f"{HOME}/.local/bin:{HOME}/.elan/bin:" + os.environ['PATH'])
UNITS = json.load(open(f'{REPO}/units.json'))
FORBIDDEN = re.compile(r'\b(sorry|axiom|native_decide|unsafe|opaque|partial)\b')
ROUNDS = int(os.environ.get('ROUNDS', 8))
TIMEOUT = int(os.environ.get('PI_TIMEOUT', 5400))

TASK = open(f'{REPO}/tools/pi_task.md').read()

def strip_comments(s):
    s = re.sub(r'/-.*?-/', '', s, flags=re.S)
    return re.sub(r'--.*', '', s)

def files(u, d):
    m = u['module']; mp = u['module_path']; r = []
    if os.path.exists(f'{d}/CppStd/{mp}.lean'): r.append(f'CppStd/{mp}.lean')
    for root, _, fs in os.walk(f'{d}/CppStd/{mp}'):
        r += [os.path.relpath(os.path.join(root, f), d) for f in fs if f.endswith('.lean')]
    return r

def check(u, d):
    """Return (errors, nudge). errors must be fixed; nudge asks for more depth."""
    m, uid = u['module'], u['id']; mp = u['module_path']; errs = []
    fs = files(u, d)
    if f'CppStd/{mp}.lean' not in fs: return [f'CppStd/{mp}.lean does not exist'], None
    for f in fs:
        src = open(f'{d}/{f}').read(); code = strip_comments(src)
        for h in sorted(set(FORBIDDEN.findall(code))): errs.append(f'{f}: uses forbidden `{h}`')
        for imp in re.findall(r'^import\s+(\S+)', src, re.M):
            if imp.startswith('CppStd.') and imp.split('.')[1] not in ('Core','Grammar','Lex') and not (imp + '.').startswith(f'CppStd.{m}.'):
                errs.append(f'{f}: imports {imp}')
            if imp.startswith('Mathlib'): errs.append(f'{f}: imports Mathlib')
        ns = re.findall(r'^namespace\s+(\S+)', code, re.M)
        if ns and not (ns[0] + '.').startswith(f'CppStd.{m}.'):
            errs.append(f'{f}: first namespace must be CppStd.{m}, found {ns[0]}')
        if len(re.findall(r':\s*Prop\s*:=\s*True\b', code)) > 0:
            errs.append(f'{f}: contains vacuous `: Prop := True` placeholders')
    b = subprocess.run(['lake', 'build', f'CppStd.{m}'], cwd=d, env=ENV, capture_output=True, text=True)
    if b.returncode:
        lines = [l for l in (b.stdout + b.stderr).splitlines() if not l.startswith(('✔', 'ℹ'))]
        errs.append('`lake build CppStd.%s` fails:\n%s' % (m, '\n'.join(lines)[:6000]))
    nudge = None
    try:
        cov = json.load(open(f'{d}/coverage/{uid}.json'))
        by = {l['label']: l for l in cov['labels']}
        missing = [l for l in u['labels'] if l not in by]
        if missing: errs.append(f'coverage/{uid}.json lacks entries for labels: {missing}')
        src = open(f'{DRAFT}/{u["file"]}').read().splitlines()[u['first_line'] - 1:u['last_line']]
        total = sum(1 for l in src if l.startswith('\\pnum'))
        done = sum(min(int(l.get('paragraphs', 0) or 0), int(l.get('formalized', 0) or 0)) for l in cov['labels'])
        loc = sum(len(open(f'{d}/{f}').read().splitlines()) for f in fs)
        if total and (done < 0.9 * total or loc < 1.2 * total * 4):
            todo = [f"{l['label']} ({l.get('formalized', 0)}/{l.get('paragraphs', 0)})" for l in cov['labels']
                    if int(l.get('formalized', 0) or 0) < int(l.get('paragraphs', 0) or 0)]
            nudge = (f'The range has {total} \\pnum paragraphs; coverage reports {done} formalized in {loc} lines '
                     f'of Lean. Continue: formalize the remaining paragraphs with real content, subclause by '
                     f'subclause, then update coverage/{uid}.json. Incomplete labels: {", ".join(todo[:60])}')
    except Exception as e:
        errs.append(f'coverage/{uid}.json: {e}')
    return errs, nudge

def pi(d, msg, log, cont):
    cmd = ['timeout', str(TIMEOUT), 'pi', '-p', '--thinking', 'high', '--no-context-files']
    if cont: cmd.append('-c')
    with open(log, 'a') as lf:
        lf.write(f'\n===== {time.ctime()} PROMPT: {msg[:3000]}\n'); lf.flush()
        return subprocess.run(cmd + [msg], cwd=d, env=ENV, stdout=lf, stderr=subprocess.STDOUT,
                              stdin=subprocess.DEVNULL).returncode

def run(u):
    uid, m = u['id'], u['module']; mp = u['module_path']; d = f'{WORK}/{uid}'; log = f'{WORK}/{uid}.log'
    if os.path.exists(f'{OUT}/{uid}.tar.gz'): return uid, 'cached'
    if not os.path.exists(d):
        subprocess.run(['cp', '-r', BASE, d], check=True)
        open(f'{d}/CppStd/Units.lean', 'w').write(f'import CppStd.{m}\n')
        open(f'{d}/TASK.md', 'w').write(TASK.format(**dict(u, labels=', '.join(u['labels']), draft=DRAFT)))
    msg, cont, nudges = 'Read TASK.md in the current directory and carry it out completely.', False, 0
    status = 'failed'
    for r in range(ROUNDS):
        pi(d, msg, log, cont); cont = True
        errs, nudge = check(u, d)
        open(log, 'a').write(f'\n===== CHECK round {r}: errs={errs} nudge={nudge}\n')
        if errs:
            msg = ('The automatic check of your work failed. Fix every item, re-run `lake build CppStd.%s` '
                   'until it passes, and do not remove formalized content to get there:\n- ' % m) + '\n- '.join(errs)
        elif nudge and nudges < 3:
            nudges += 1; msg = nudge
        else:
            status = 'ok'; break
    errs, _ = check(u, d)
    if not errs:
        fs = files(u, d) + [f'coverage/{uid}.json']
        subprocess.run(['tar', 'czf', f'{OUT}/{uid}.tar.gz'] + fs, cwd=d, check=True)
        status = 'ok'
    else:
        status = 'failed: ' + '; '.join(e[:200] for e in errs)
    return uid, status

if __name__ == '__main__':
    want = sys.argv[2:]
    todo = [u for u in UNITS if not os.path.exists(f'{REPO}/coverage/{u["id"]}.json')
            and (not want or u['id'] in want)]
    todo.sort(key=lambda u: u['lines'], reverse=bool(os.environ.get('REVERSE')))
    with cf.ThreadPoolExecutor(int(sys.argv[1])) as ex:
        for uid, st in ex.map(run, todo):
            print(time.strftime('%H:%M:%S'), uid, st, flush=True)
