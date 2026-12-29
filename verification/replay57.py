"""Offline hardware-model replay. Measured series are real. Readings/costs are simulated."""
from pathlib import Path
from datetime import date,timedelta
from decimal import Decimal
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from switch import ROWS,configure,templates,run

if not __debug__:raise RuntimeError('Enable assertions')

def observations():
    raw=Path(__file__).with_name('snow57.txt').read_text()
    data={}
    for line in raw.splitlines():
        if ':CO:SNTL |' in line:
            site=line.split(' |')[0]
            series=data.setdefault(site,{})
        elif line.startswith('2025-'):
            t,depth,swe=line.split(' | ')
            assert t not in series
            series[t]=Decimal(swe)
    assert sorted(data)==['322:CO:SNTL','415:CO:SNTL']
    for station,series in data.items():
        assert len(series)==116
        yield station,[series[(date(2025,1,1)+timedelta(days=i)).isoformat()] for i in range(116)]

def scan(n,read):
    # Two balanced lower-bound searches. Each coordinate ranges from 0 through n.
    work=0;xy=[]
    for axis in (0,1):
        lo=0;hi=n
        while lo<hi:
            cut=(lo+hi)//2+1
            if read(range(n-cut+1,n+1) if axis else range(1,cut+1)):hi=cut-1
            else:lo=cut
            work+=1
        xy.append(lo)
    return (() if xy[0]==n else (xy[0]+1,n-xy[1])),work

def edge_scan(n,read):
    # Exponential probes from each end followed by binary refinement.
    # Useful for active sites close to the ends. Has no fixed 11/13 budget.
    xy=[];work=0
    for axis in (0,1):
        lo=0;hi=n;step=1
        def probe(r):
            return read(range(n-r+1,n+1) if axis else range(1,r+1))
        while step<=n:
            work+=1
            if probe(step):
                hi=step-1;break
            lo=step;step*=2
        if axis==0 and lo==n:return (),work
        while lo<hi:
            mid=(lo+hi)//2+1;work+=1
            if probe(mid):hi=mid-1
            else:lo=mid
        xy.append(lo)
    return (() if xy[0]==n else (xy[0]+1,n-xy[1])),work

def main():
    obs=list(observations())
    records=[]
    for n,(p,q,k,b) in ROWS.items():
        for site,history in obs:
            for start in range(len(history)-n+1):
                window=history[start:start+n]
                active={i+1 for i in range(1,n) if window[i]>window[i-1]}
                expected=(min(active),max(active)) if active else ()
                def read(g):return not active.isdisjoint(g)
                pair,base=scan(n,read)
                edge_pair,edge=edge_scan(n,read)
                assert pair==edge_pair==expected
                for faults in range(b+1):
                    off=set(range(1,(faults+1)//2+1))|set(range(n+1-faults//2,n+1))
                    plan=configure(n,off)
                    assert len(plan[1])==k and off.isdisjoint(plan[1])
                    endpoints,calls=run(plan,read)
                    assert endpoints==expected and calls<=(11 if n<100 else 13)
                    records.append((site,n,start+1,faults,len(active),*(expected or (None,None)),calls,base,edge))
    summary=[]
    for n in ROWS:
        rows=[r for r in records if r[1]==n]
        summary.append(dict(n=n,windows=len([r for r in rows if r[3]==0]),runs=len(rows),
                            peak=max(r[-3] for r in rows),reads=sum(r[-3] for r in rows),
                            bisection_reads=sum(r[-2] for r in rows),
                            fewer=sum(r[-3]<r[-2] for r in rows),
                            more=sum(r[-3]>r[-2] for r in rows),edge_reads=sum(r[-1] for r in rows),
                            edge_over_budget=sum(r[-1]>(11 if n<100 else 13) for r in rows)))
    return dict(observations=232,summary=summary,
                columns=['site','n','start_day','unavailable','active_count','first','last','reads','bisection_reads','edge_reads'],
                records=records)
if __name__=='__main__':print(json.dumps(main(),indent=None))
