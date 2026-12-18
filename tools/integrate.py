#!/usr/bin/env python3
"""Integrate unit tarballs: `integrate.py <tarball>...`.
Rejects tarballs that write outside the unit's own paths or contain forbidden
constructs; regenerates CppStd/Units.lean and COVERAGE.md."""
import json, os, re, sys, tarfile
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
UNITS = {u['id']: u for u in json.load(open(os.path.join(ROOT, 'units.json')))}
FORBIDDEN = re.compile(r'\b(sorry|axiom|native_decide|unsafe|opaque|partial)\b')

def strip_comments(s):
    out, depth, i = [], 0, 0
    while i < len(s):
        if s.startswith('/-', i): depth += 1; i += 2
        elif depth and s.startswith('-/', i): depth -= 1; i += 2
        elif depth: i += 1
        elif s.startswith('--', i):
            while i < len(s) and s[i] != '\n': i += 1
        elif s[i] == '"':
            j = i + 1
            while j < len(s) and s[j] != '"': j += 2 if s[j] == '\\' else 1
            i = j + 1
        else: out.append(s[i]); i += 1
    return ''.join(out)

def integrate(path):
    uid = os.path.basename(path).split('.')[0]
    u = UNITS.get(uid)
    if not u: return uid, ['unknown unit']
    m = u['module']; mp = u['module_path']; errs = []
    with tarfile.open(path) as t:
        ok = lambda n: n in (f'CppStd/{mp}.lean', f'coverage/{uid}.json', f'CppStd/{mp}') or \
            n.startswith(f'CppStd/{mp}/')
        members = [x for x in t.getmembers()]
        for x in members:
            n = os.path.normpath(x.name)
            if not ok(n) or not (x.isfile() or x.isdir()): errs.append(f'bad member {x.name}')
        if errs: return uid, errs
        t.extractall(ROOT, filter='data')
    for x in members:
        if x.name.endswith('.lean'):
            src = open(os.path.join(ROOT, x.name)).read()
            code = strip_comments(src)
            for h in sorted(set(FORBIDDEN.findall(code))): errs.append(f'{x.name}: {h}')
            for imp in re.findall(r'^import\s+(\S+)', src, re.M):
                if imp.startswith('CppStd.') and imp.split('.')[1] not in ('Core','Grammar','Lex') and not (imp + '.').startswith(f'CppStd.{m}.'):
                    errs.append(f'{x.name}: imports {imp}')
            ns = re.findall(r'^namespace\s+(\S+)', code, re.M)
            if ns and not any((n + '.').startswith(p) for n in ns[:1]
                              for p in (f'CppStd.{m}.',)):
                errs.append(f'{x.name}: wrong namespace {ns[0]}')
    try:
        cov = json.load(open(os.path.join(ROOT, 'coverage', uid + '.json')))
        got = [l['label'] for l in cov['labels']]
        missing = [l for l in u['labels'] if l not in got]
        if missing: errs.append(f'coverage missing labels: {missing[:5]}')
    except Exception as e:
        errs.append(f'coverage: {e}')
    return uid, errs

def regenerate():
    mods = sorted(u['module'] for u in UNITS.values() if os.path.exists(os.path.join(ROOT, 'CppStd', u['module_path'] + '.lean')))
    open(os.path.join(ROOT, 'CppStd/Units.lean'), 'w').write(''.join(f'import CppStd.{m}\n' for m in mods))
    rows, tp, tf, full, part, none_, missing, heading = [], 0, 0, 0, 0, 0, [], 0
    for uid, u in UNITS.items():
        p = os.path.join(ROOT, 'coverage', uid + '.json')
        if not os.path.exists(p): missing.append(uid); none_ += u['n_labels']; continue
        by = {l['label']: l for l in json.load(open(p))['labels']}
        for lab in u['labels']:
            l = by.get(lab, {}); n = int(l.get('paragraphs', 0) or 0); f = min(n, int(l.get('formalized', 0) or 0))
            tp += n; tf += f
            st = 'full' if (f == n and (n or l.get('decls'))) else 'partial' if (f or l.get('decls')) else 'none' if n else 'heading'
            full += st == 'full'; part += st == 'partial'; none_ += st == 'none'; heading += st == 'heading'
            rows.append(f"| {lab} | {uid} | {f}/{n} | {st} | {str(l.get('gaps', 'no coverage entry')).replace('|', '/').replace(chr(10), ' ')} |")
    total = sum(u['n_labels'] for u in UNITS.values())
    with open(os.path.join(ROOT, 'COVERAGE.md'), 'w') as o:
        o.write(f"# Coverage\n\nSelf-reported by each unit's author; see `coverage/*.json`.\n\n"
                f"- Units integrated: {len(UNITS) - len(missing)}/{len(UNITS)}\n"
                f"- Subclauses: {full} full, {part} partial, {none_} none, {heading} headings with no paragraphs or declarations of their own (of {total})\n"
                f"- Numbered paragraphs captured: {tf}/{tp}\n"
                f"- Units not integrated: {', '.join(missing) or 'none'}\n\n"
                "| Subclause | Unit | Paragraphs | Status | Gaps |\n|---|---|---|---|---|\n" + '\n'.join(rows) + '\n')
    print(f'units {len(UNITS) - len(missing)}/{len(UNITS)}; labels full={full} partial={part} none={none_}; paragraphs {tf}/{tp}')

if __name__ == '__main__':
    for p in sys.argv[1:]:
        uid, errs = integrate(p)
        print(uid, 'OK' if not errs else 'REJECT ' + '; '.join(errs))
    regenerate()
