"""Exact calibrated controller for the 28-site problem. No network. One-based positions.
The empty output in the error declaration is (29,0).
"""
from pathlib import Path
from functools import lru_cache
import re, sys, json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from optimize import states, axis, execute
B=(*range(1,8),27,28)
A=(*range(1,9),28)
EXCEPTION=frozenset({(8,8),(8,9),(8,10),(9,9)})
def layout(F):
    if len(F)>4 or not all((1<=x<=y<=28) or (x,y)==(29,0) for x,y in F):
        raise ValueError('Use at most four distinct outputs on 28 sites.')
    return A if F==EXCEPTION else B
@lru_cache(24)
def compile28(F):
    P=layout(F)
    yes,no=states(28,P)
    pos=axis(sorted(set(yes)|F),8);neg=axis(no,8)
    if pos is False or neg is False:raise RuntimeError('catalogue violation')
    return 28,('pool',P,pos,neg)
def trace(active,F=frozenset(),inject=False):
    S=set(active)
    if not S.issubset(range(1,29)):raise ValueError('use positions 1 to 28')
    target=(min(S),max(S)) if S else (29,0)
    F=frozenset(F)
    if inject and target not in F:raise ValueError('injection outside declared set')
    log=[]
    def read(k):
        bit=bool(S.intersection(k)) or (not log and inject)
        log.append([list(k),int(bit)])
        return bit
    report=execute(compile28(F),read)
    assert report==(list(target) if S else []) and len(log)<=9
    return dict(active=sorted(S),output=report,reads=len(log),trace=log)
def snow():
    s=Path(__file__).with_name('snow.txt').read_text()
    for block in s.strip().split('\n\n'):
        station=block.split()[0]
        rows=re.findall(r'^2024-05-(\d+) \| (\d+) \| ([\d.]+)$',block,re.M)
        assert [int(x) for x,y,z in rows]==list(range(1,29))
        yield station,[int(y) for x,y,z in rows],[float(z) for x,y,z in rows]
def main():
    results=[]
    for station,depth,swe in snow():
        # Day one is a reference reading. A rise compares today's archived daily SWE with yesterday's.
        incident=trace(i+1 for i in range(1,28) if swe[i]>swe[i-1])
        cases=[trace(i+1 for i,x in enumerate(depth) if x>=q) for q in range(1,61)]
        results.append(dict(station=station,rise=incident,thresholds=len(cases),
            max_reads=max(r['reads'] for r in cases),sum_reads=sum(r['reads'] for r in cases)))
    assert len(results)==2
    for F in (EXCEPTION, frozenset({(29,0),(9,9),(8,10),(10,12)})):
        for x,y in F:
            trace([x,y] if y else [],F,True)
    for P in (A,B):
        yes,no=states(28,P)
        assert (axis(sorted(set(yes)|EXCEPTION),8) is False)==(P==B)
    print(json.dumps(dict(historical=results,synthetic_spurious=trace([9],EXCEPTION,True),
                          tests='120 snow depth thresholds, two rise masks, eight injections'),indent=1))
if __name__=='__main__':main()
