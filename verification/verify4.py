"""Replay only the dependencies of ExactFour. Use lake env python3 -IB verify4.py."""
from pathlib import Path
import os, re, sys, tempfile, subprocess as sp, shutil
here=Path(__file__).resolve().parent
def replay():
    order=[]
    def add(name):
        if name in order:return
        src=(here/(name+'.lean')).read_text()
        for dep in re.findall(r'^import ([\w.]+)',src,re.M):
            if dep.startswith('Mathlib.'):continue
            add(dep)
        order.append(name)
    add("ExactFour")
    for arg,name in [('rows','FourRows')]+[(str(i),'Word'+str(i)) for i in range(4)]:
        content=sp.check_output([sys.executable,'-IB',str(here/'emit4.py'),arg],text=True)
        if content!=(here/(name+'.lean')).read_text():raise ValueError('certificate mismatch '+name)
    print('Matched generated graph and tree modules',flush=True)
    if '--data-only' in sys.argv:return
    version=sp.check_output(['lean','--version'],text=True)
    if 'version 4.26.0,' not in version:raise ValueError('Lean 4.26.0 required')
    print(version.strip(),flush=True)
    names=set()
    with tempfile.TemporaryDirectory() as work:
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([work]+[str(Path(p).resolve()) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]))
        for m in order:
            f=m+'.lean'
            code=(here/f).read_text()
            if re.search(r'\b(axiom|admit|sorry|native_decide|unsafe|implemented_by|sorryAx)\b',code):raise ValueError('proof shortcut '+m)
            shutil.copyfile(here/f,Path(work)/f)
            r=sp.run(['lean','--trust=0','-s','524288','-j','2','-DwarningAsError=true','-o',m+'.olean',f],cwd=work,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
            print(m,r.stdout.strip(),flush=True)
            if r.returncode or 'sorryAx' in r.stdout or 'warning:' in r.stdout:raise ValueError(m)
            proofs=re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]",r.stdout)
            clean=re.findall(r"'([\w.]+)' does not depend on any axioms",r.stdout)
            if len(proofs)+len(clean)!=code.count('#print axioms'):raise ValueError('incomplete audit '+m)
            for nm,uses in proofs:
                if set(re.split(r',\s*',uses))-{'propext','Classical.choice','Quot.sound'}:raise ValueError(nm)
            names.update(n for n,_ in proofs)
            names.update(clean)
        if '--kernel' in sys.argv:
            sp.run(['lean','-j','2','-s','524288','--trust=0','-DwarningAsError=true','--run',str(here/'Recheck.lean')],cwd=work,env=env,check=True)
    prefix='Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice.'
    for n in 'fewReports fullSpectrum exactRightPlus rightSpectrum switchSpectrum exactBits4 unionSeven word0Tree word1Tree word2Tree word3Tree selectOK encoderWorks'.split():
        if prefix+n not in names:raise ValueError(n)
    print('PASS',len(order),'modules,',len(names),'named audits for ExactFour.')
if __name__=='__main__':replay()
