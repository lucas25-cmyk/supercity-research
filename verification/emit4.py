"""Convert 1-based JSON edge lists and reply trees to Lean certificates."""
from pathlib import Path
import sys,json
src=Path(__file__).resolve().parent
graphs=json.loads((src/'four.json').read_text())
ns="Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice"
if sys.argv[1]=='rows':
    print('import AuditLeaves\nimport Triangle\nnamespace',ns)
    print('abbrev Edges := List (ℕ × ℕ)')
    print('def keeps4 (E : Edges) (x y : ℕ) : Bool :=\n  (x == 112 && y == 112) || (x + y < 112 && !E.contains (x,111-y))')
    for i,E in enumerate(graphs):
        print(f'def edges{i} : Edges :=',[(j-1,k-1) for j,k in E])
    print('end',ns)
    sys.exit()
w=json.loads((src/'fourTrees.json').read_text())
i=int(sys.argv[1])
print('import FourRows\nnamespace',ns)
print('open Reply\nset_option maxHeartbeats 36000000\nset_option maxRecDepth 16384')
num=0
def emit(node,pts,depth):
    global num
    if node==0:
        assert len(pts)==1
        x,y=pts[0]
        return f'(stop {x} {y})'
    dim,k,l,r=w['pool'][node-1]
    assert depth<13 and 1<=k<=112
    left=emit(l,[p for p in pts if p[dim]<k],depth+1)
    right=emit(r,[p for p in pts if p[dim]>=k],depth+1)
    expr=f'({"xy"[dim]} {k} {left} {right})'
    if depth%4==0:
        num+=1
        name=f'word{i}Part{num}'
        print('private def',name,': Reply :=',expr)
        return name
    return expr
E=set(map(tuple,graphs[i]))
pts=[(a-1,112-b) for a in range(1,113) for b in range(a,113) if (a,b) not in E]+[(112,112)]
root=emit(w['roots'][str(i)],pts,0)
print(f'theorem word{i}Tree : Axis 13 (checkedRegion (keeps4 edges{i}) 0 113 0 113) := by')
print(f'  apply replySound (s:={root})\n  decide +kernel\n#print axioms word{i}Tree')
print('end',ns)
