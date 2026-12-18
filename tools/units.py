#!/usr/bin/env python3
"""Split the draft into formalization units: runs of top-level subclauses
(\\rSec1) of one source file, at most LIMIT lines each. Deterministic."""
import re, sys, os, json
FILES = """intro lex basic expressions statements declarations modules classes overloading
templates exceptions preprocessor lib-intro support concepts diagnostics memory meta utilities
containers iterators ranges algorithms strings text numerics time iostreams threads exec
limits compatibility future uax31 ub ifndr""".split()
LIMIT = 2600

def units(src):
    out = []
    for f in FILES:
        lines = open(os.path.join(src, f + '.tex')).read().split('\n')
        # cut points: every \rSec0 / \rSec1 / annex heading
        def at(level):
            return [i for i, l in enumerate(lines)
                    if re.match(r'\\(rSec[0-%d]|infannex|normannex)\b' % level, l)]
        cuts = at(1) or [0]
        cuts[0] = 0
        segs = [(a, b) for a, b in zip(cuts, cuts[1:] + [len(lines)])]
        # split oversized subclauses at deeper heading levels
        for level in (2, 3, 4):
            deeper = at(level); nxt = []
            for a, b in segs:
                if b - a > LIMIT:
                    cs = [a] + [c for c in deeper if a < c < b]
                    nxt += list(zip(cs, cs[1:] + [b]))
                else:
                    nxt.append((a, b))
            segs = nxt
        cur = None; k = 0
        def flush():
            nonlocal cur, k
            if cur:
                a, b = cur; k += 1
                labels = re.findall(r'\\(?:rSec\d|infannex|normannex)\[([^\]]*)\]|\\(?:infannex|normannex)\{([^}]*)\}', '\n'.join(lines[a:b]))
                labels = [x or y for x, y in labels]
                out.append({'id': '%s-%02d' % (f, k), 'file': f + '.tex', 'first_line': a + 1,
                            'last_line': b, 'lines': b - a, 'first_label': labels[0] if labels else '',
                            'last_label': labels[-1] if labels else '', 'n_labels': len(labels), 'labels': labels,
                            'module': ''.join(w.capitalize() for w in f.split('-')) + '.Part%02d' % k})
            cur = None
        for a, b in segs:
            if cur and (b - cur[0]) > LIMIT: flush()
            cur = (cur[0], b) if cur else (a, b)
        flush()
    return out

if __name__ == '__main__':
    u = units(sys.argv[1])
    for x in u: x['module_path'] = x['module'].replace('.', '/')
    json.dump(u, sys.stdout, indent=1)
