#!/usr/bin/env python3
"""Extract every `bnf` block of the C++ working draft into a Lean grammar.

Usage: extract_grammar.py <draft>/source > CppStd/Grammar/Rules.lean
"""
import re, sys, os, json

ORDER = """lex basic expressions statements declarations modules classes overloading
templates exceptions preprocessor""".split()

TEXCHAR = {'textbackslash': '\\', 'caret': '^', 'quad': ' ', 'unicode': None,
           '{': '{', '}': '}', '#': '#', '%': '%', '&': '&', '_': '_', '$': '$',
           'textasciitilde': '~', '~': '~', ' ': ' ', ',': '', '-': '', 'bnfindent': ' ',
           'nocorr': '', 'itcorr': '', 'brk': '', 'shl': '<<', 'shr': '>>'}

class P:
    def __init__(s, src): s.s, s.i = src, 0
    def group(s):
        """Read a {...} group, return raw contents."""
        while s.s[s.i].isspace(): s.i += 1
        assert s.s[s.i] == '{', s.s[s.i:s.i+30]
        d, j = 0, s.i
        while True:
            c = s.s[j]
            if c == '\\': j += 2; continue
            if c == '{': d += 1
            elif c == '}':
                d -= 1
                if d == 0: break
            j += 1
        r = s.s[s.i+1:j]; s.i = j+1
        return r

def plain(raw):
    """Render the contents of \\terminal{...} as literal text."""
    out, p = [], P(raw)
    while p.i < len(raw):
        c = raw[p.i]
        if c == '\\':
            m = re.match(r'\\([a-zA-Z]+|.)', raw[p.i:], re.S)
            name = m.group(1); p.i += len(m.group(0))
            if name in ('unicode',):
                a = p.group(); b = p.group(); out.append('U+' + a + ' ' + b)
            elif name in ('rlap', 'textnormal', 'textit', 'texttt', 'tcode', 'xname', 'mname', 'keyword', 'terminal', 'descr', 'grammarterm', 'exposid'):
                g = p.group(); t = plain(g)
                if name == 'xname': t = '__' + t
                if name == 'mname': t = '__' + t + '__'
                out.append(t)
            elif name == 'microtypesetup': p.group()
            elif name in ('tref', 'ref', 'iref'): out.append('[' + p.group() + ']')
            elif name in TEXCHAR: out.append(TEXCHAR[name]); 
            else: raise SystemExit('unknown macro in terminal: ' + name + ' in ' + raw)
            if name.isalpha() and p.i < len(raw) and raw[p.i] == ' ' and name not in ('rlap','textnormal'): pass
        elif c in '{}': p.i += 1
        else: out.append(c); p.i += 1
    return ''.join(out)

def symbols(alt, oneof):
    """Parse one alternative into a list of symbols."""
    syms, p = [], P(alt)
    def one():
        while p.i < len(alt) and alt[p.i].isspace(): p.i += 1
        if p.i >= len(alt): return None
        c = alt[p.i]
        if c == '\\':
            m = re.match(r'\\([a-zA-Z]+|.)', alt[p.i:], re.S)
            name = m.group(1); p.i += len(m.group(0))
            if name in ('terminal', 'keyword'):
                txt = plain(p.group())
                parts = txt.split() if (oneof or name == 'terminal') else [txt]
                return [('t', x) for x in parts]
            if name == 'opt':
                inner = symbols(p.group(), False)
                assert len(inner) == 1, alt
                return [('opt', inner[0])]
            if name in ('textnormal', 'descr'):
                return [('prose', plain(p.group()).strip())]
            if name == 'grammarterm': return [('nt', p.group())]
            if name in ('bnfindent', 'quad'): return []
            if name == 'microtypesetup': p.group(); return []
            if name == 'unicode':
                a = p.group(); b = p.group(); return [('prose', 'U+' + a + ' ' + b)]
            if name in TEXCHAR: return [('t', TEXCHAR[name])]
            raise SystemExit('unknown macro: ' + name + ' in ' + alt)
        m = re.match(r'[A-Za-z][A-Za-z0-9_-]*', alt[p.i:])
        if m:
            p.i += len(m.group(0)); return [('nt', m.group(0))]
        m = re.match(r'[^\s\\A-Za-z{}]+', alt[p.i:])
        if m:  # bare punctuation outside \terminal (rare in the draft)
            p.i += len(m.group(0)); return [('t', m.group(0))]
        raise SystemExit('unexpected %r in %r' % (alt[p.i:p.i+20], alt))
    while True:
        r = one()
        if r is None: break
        for x in r:
            if x[0] == 'prose' and syms and syms[-1][0] == 'prose':
                syms[-1] = ('prose', syms[-1][1] + ' ' + x[1])
            else: syms.append(x)
    return syms

def strip_comments(t):
    return re.sub(r'(?<!\\)%.*', '', t)

def extract(path):
    src = open(path).read()
    rules = []
    # track current section label for provenance
    pos_labels = [(m.start(), m.group(1)) for m in re.finditer(r'\\rSec\d\[([^\]]*)\]', src)]
    for m in re.finditer(r'\\begin\{bnf\}(.*?)\\end\{bnf\}', src, re.S):
        body = strip_comments(m.group(1))
        label = ''
        for pos, l in pos_labels:
            if pos < m.start(): label = l
        mm = re.search(r'\\nontermdef\{([^}]*)\}', body)
        name = mm.group(1); rest = body[mm.end():]
        oneof = False
        m1 = re.match(r'\s*\\textnormal\{one of\}', rest)
        if m1: oneof = True; rest = rest[m1.end():]
        chunks = [c for c in rest.split('\\br')]
        # continuation lines start with \bnfindent
        alts = []
        for c in chunks:
            if not c.strip(): continue
            if c.strip().startswith('\\bnfindent') and alts: alts[-1] += ' ' + c
            else: alts.append(c)
        prods = []
        for a in alts:
            s = symbols(a, oneof)
            if oneof: prods += [[x] for x in s]
            else: prods.append(s)
        rules.append((name, label, prods))
    return rules

def lstr(s): return json.dumps(s, ensure_ascii=False)
def lsym(s):
    k, v = s
    if k == 'opt': return '.opt (%s)' % lsym(v)
    return '.%s %s' % (k, lstr(v))

def main():
    d = sys.argv[1]
    print('/- GENERATED by tools/extract_grammar.py from the `bnf` blocks of the C++ working draft. Do not edit. -/')
    print('import CppStd.Grammar.Basic\n\nnamespace CppStd.Grammar\n')
    names = []
    for f in ORDER:
        rules = extract(os.path.join(d, f + '.tex'))
        print('/-! ## %s.tex -/\n' % f)
        for i, (name, label, prods) in enumerate(rules):
            ident = 'rule_%s_%d' % (f, i)
            names.append(ident)
            print('/-- `%s` [%s] -/' % (name, label))
            print('def %s : Rule := ⟨%s, %s, [' % (ident, lstr(name), lstr(label)))
            print(',\n'.join('  [' + ', '.join(lsym(s) for s in p) + ']' for p in prods) + ']⟩\n')
    print('/-- Every grammar rule of the working draft, in document order. -/')
    print('def rules : Grammar := [\n  ' + ',\n  '.join(names) + ']\n')
    print('end CppStd.Grammar')

main()
