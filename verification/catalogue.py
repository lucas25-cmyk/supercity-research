"""Rebuild the calibrated two-layout result. C++17 and Python 3.
Run python -IB catalogue.py in this directory. Uses up to three worker processes.
"""
from pathlib import Path
import subprocess as sp, re, json, sys, tempfile, math, itertools, os
from concurrent.futures import ThreadPoolExecutor
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
from adversary import depth
from audit import screen
def run(binary,i,P):
    out=sp.check_output([binary,'4',*map(str,P)],text=True)
    rows=[tuple(map(int,m)) for m in re.findall(r'k (\d+) combinations (\d+) failures (\d+)',out)]
    pts=[tuple(map(int,m)) for m in re.findall(r'\((\d+),(\d+)\)',out)]
    H={(a,b) for a in range(1,29) for b in range(a,29) if any(a<=p<=b for p in P)}
    M={(a,b) for a in range(1,29) for b in range(a,29) if a not in P and b not in P}|{(29,0)}
    assert [u[0] for u in rows]==list(range(1,len(rows)+1))
    assert all(c==math.comb(407-len(H),k) for k,c,f in rows)
    assert len(pts)==len(rows) and len(H|set(pts))==len(H)+len(pts)
    assert rows[-1][2]>0 and all(f==0 for _,_,f in rows[:-1])
    # An independent coordinate-compressed rectangle minimax solver verifies every
    # infeasible witness, the miss tree bound, and each one-point deletion.
    assert depth(M)<=8 and depth(H|set(pts))==9
    for p in pts: assert depth(H|(set(pts)-{p}))<=8
    return dict(index=i,layout=P,hit=len(H),checks=rows,first=pts)
def main():
    if not __debug__:raise RuntimeError('enable assertions')
    masks=screen(28,9,8)['masks']
    assert len(masks)==24
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/'extend'
        sp.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',root/'extend.cpp','-o',binary],check=True)
        with ThreadPoolExecutor(3) as pool:
            result=list(pool.map(lambda q:run(binary,*q),enumerate(masks)))
    quads=[v for v in result if len(v['checks'])==4]
    assert [q['index'] for q in quads]==[1,2,6,8,19,21]
    assert [q['checks'][-1][2] for q in quads]==[2850460,1,3657939,3657939,1,2850460]
    assert all(len(q['checks']) in [1,4] for q in result)
    A,B=result[1],result[2]
    assert B['first']==[(8,8),(8,9),(8,10),(9,9)] and B['checks'][-1][2]==1
    assert len(set(A['layout'])|set(B['layout']))==10
    residual=[(a,b) for a,b in B['first'] if not any(a<=p<=b for p in A['layout'])]
    assert residual==[(9,9)] and A['checks'][0][2]==0
    print(json.dumps(dict(minimum_layouts=2,minimum_union=10,one_layout_radius=3,
        default=B['layout'],exception=B['first'],alternate=A['layout'],
        cases4=sum(v['checks'][-1][1] for v in quads),results=result),indent=1))
if __name__=='__main__':main()
