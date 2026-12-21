"""A read-only finite lookup. Only the regime and observations enter decide()."""
from pathlib import Path
import sys,csv
def build():
    lookup={}
    with Path(__file__).with_name('Decision.csv').open() as h:
        for r in csv.DictReader(h):
            k=(r['convention'],int(r['N5']),int(r['N7']),int(r['N11']))
            p,v=int(r['request']),int(r['extra_count'])
            g,outs=lookup.setdefault(k,(p,{}))
            if p!=g or v in outs: raise ValueError('nonunique decision')
            outs[v]=r['result']
    return lookup
rules=build()
def decide(mode,p5,p7,p11,answer=None):
    k=mode,p5,p7,p11
    if k not in rules:return 'out of scope'
    p,outs=rules[k]
    if not p:return outs[0] if answer is None else 'unexpected answer'
    if answer is None:return 'query '+str(p)
    return outs.get(answer,'out of scope')
def test():
    n=0
    with Path(__file__).with_name('Traces.csv').open() as h:
        for t in csv.DictReader(h):
            k=[t['convention']]+[int(t[v]) for v in ('N5','N7','N11')]
            r=decide(*k)
            if t['action']=='query':
                if r!='query '+t['query']: raise ValueError(t)
                r=decide(*k,int(t['answer']))
            if r!=t['result']:raise ValueError(t)
            n+=1
    if n!=230 or any(decide(*x)!='out of scope' for x in [('good',8,8,12,99),('other',8,8,12),('raw',0,0,0)]):raise ValueError('scope')
    print(n,'valid inputs and 3 unsupported requests checked')
if __name__=='__main__':
    if len(sys.argv)==1:test()
    elif len(sys.argv) in (5,6):print(decide(sys.argv[1],*map(int,sys.argv[2:])))
    else:raise SystemExit('python3 decide.py [good|raw N5 N7 N11 [answer]]')
