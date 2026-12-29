"""Run with pinned Lean 4.26.0 and Mathlib visible, for example lake env python3 -IB check.py."""
from pathlib import Path
import os,subprocess as sp,shutil,sys,re,tempfile
here=Path(__file__).resolve().parent
sequence=['Endpoint', 'Wiring', 'Savings', 'Bridge', 'Join', 'Diagonal', 'Engine', 'Programs', 'Recursion', 'Optimizer', 'Runtime', 'Controller', 'Nine', 'RAM', 'Scatter', 'Indexed', 'Machine', 'Schedule', 'Cycles', 'Tape', 'Decoder', 'Uniform', 'Extension', 'Exchange', 'BridgeFlags', 'SmallRAM', 'SmallBase', 'SmallLayer', 'SmallOptimal', 'SmallMachine', 'SmallCycles', 'SmallDecoder', 'SmallCPU', 'Obstruction', 'Reserve', 'Advice', 'Sharing', 'GapMass', 'ClipEmbed', 'Switching', 'TreeCheck', 'BaseTrees', 'Achieve', 'Coded', 'Reports', 'Forbidden', 'AuditLeaves', 'FourteenTrees', 'Five', 'Concentration', 'Shared', 'Projection', 'ThinTrees', 'Thin', 'Triangle', 'PatchTrees', 'Patch', 'Patch25Trees', 'Patch25', 'WindowPrice', 'BankFloor', 'OmitTrees', 'Omit', 'Exact31', 'SlotCap', 'Release', 'Anchor', 'CoreLoad', 'Pivot', 'CostGate', 'FourRows', 'Pack4', 'Encoder4', 'Word0', 'Word1', 'Word2', 'Word3', 'ExactFour']
must=set('sameAnswers summary realize separate fixedCriterion memList countList permitted firstOnly budgetGap monotoneDepth narrowBand wideBand compress threshold twenty nineteen upperWires lowerWires nine hitImage missImage physical leftSummary rightSummary independent splitCost afterMax beforeMin lowImage highImage oneContact baseExact nextExact exactBuild noiseless thinning rawSound rawComplete optimal impossible snapshot buildWork polynomial scoreBound outputBound endToEnd boundedScore sharpNine firstNineFail oneAddr fillScan target denseExact fastSound fastNone sameOptimum seedExec moveExec buildExec machineEq exactCycles machineOptimal machineNone timeBound decoderOK uniformTime cpuBound cpuOptimal cpuNone cpuReads extRule spare'.split())
seen=set()
new=set(['leftBridge', 'rightBridge', 'oneAddr', 'fillScan', 'baseSmall', 'mergeSafe', 'denseExact', 'fastSound', 'fastNone', 'sameOptimum', 'seedExec', 'moveExec', 'buildExec', 'machineEq', 'codeTime', 'timeBound', 'decoderOK', 'uniformTime', 'cpuBound', 'cpuOptimal', 'cpuNone', 'cpuReads','pivotCriterion','dominant','forcedCore','inventoryBound','exactCatalogue','catalogueSize','inventoryWitness','reserveCore'])
direct=set()
all_names=set()

ver=sp.check_output(['lean','--version'],text=True)
if 'version 4.26.0,' not in ver:raise SystemExit('Lean 4.26.0 required')
print(ver.strip())
with tempfile.TemporaryDirectory(dir=here) as work:
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([work]+[str(Path(x).resolve()) for x in os.environ['LEAN_PATH'].split(os.pathsep) if x]))
    for m in sequence:
        file=m+'.lean'
        src=(here/file).read_text()
        if re.search(r'\b(axiom|admit|sorry|native_decide|unsafe|implemented_by|sorryAx)\b',src):
            raise SystemExit('Review forbidden proof shortcuts in '+m)
        shutil.copyfile(here/file,Path(work)/file)
        stack=['-s','524288','-j',('2' if m=='Patch25Trees' else '3')] if m.startswith('Patch') or m in ('OmitTrees','Omit','Exact31','BankFloor','WindowPrice','CoreLoad','Pivot','CostGate','FourRows','Pack4','Encoder4','Word0','Word1','Word2','Word3','ExactFour') else []
        r=sp.run(['lean',*stack,'--trust=0','-DwarningAsError=true','-o',m+'.olean',file],text=True,env=env,cwd=work,stdout=sp.PIPE,stderr=sp.STDOUT)
        print((m+" "+r.stdout.strip()).rstrip(),flush=True)
        if r.returncode or 'sorryAx' in r.stdout or 'warning:' in r.stdout:raise SystemExit('Failure in '+m)
        results=re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]",r.stdout)
        clean=re.findall(r"'([\w.]+)' does not depend on any axioms",r.stdout)
        if len(results)+len(clean)!=src.count('#print axioms'):raise SystemExit('Incomplete audit in '+m)
        for name,values in results:
            if set(re.split(r',\s*',values))-{'propext','Classical.choice','Quot.sound'}:raise SystemExit(name)
        symbols=clean+[n for n,_ in results]
        direct.update(n.split('.')[-1] for n in symbols if '.Fast.Compact.' in n)
        all_names.update(symbols)
        seen.update(x.split('.')[-1] for x in clean+[n for n,_ in results])
if new-direct:raise SystemExit('Missing compact audits '+str(new-direct))
for lemma in "clip80 unionBound countWords linearBits massGap classBound allWords blind gapMass clipEmbed switchClass switching blindSwitch checked refineTree hitBase missBase bitmap blindUpper coded entropy fewReports sizeFour forbiddenCriterion replySound shortTree alphaTree betaTree fiveWords concentration unionNineteen directedCount payPrivate commonCharge unionTwenty allAvoid mixedRemainder projectEncoder bankTransfer twentyTight thinATree thinBTree thinSize thinSub thinFive fourFamilies localEquiv triangleCriterion tableNoThree triangleFromTable cliqueToTable triangleFromCliques nonClique4 patch0Tree patch1Tree patch2Tree patch3Tree patch4Tree size26 coverage26 treeRegion26 patchFive patch25_0Tree patch25_1Tree patch25_2Tree patch25_3Tree patch25_4Tree size25 coverage25 treeRegion25 report25 graphInside windowFloor omitATree omitBTree omitSize omitSub omitReport omitFive omitExact padReports omitSpectrum releaseLocal releaseVertex releaseSupport forcedRole bankAnchor endsLegal unionSeven selectOK image4 encoderWorks word0Tree word1Tree word2Tree word3Tree fourTrees exactRightPlus rightSpectrum fullSpectrum exactBits4 switchSpectrum".split():
    if "Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice."+lemma not in all_names:
        raise SystemExit("Missing advice audit "+lemma)
for name in "supply mixedPrice universalPrivate windowMinimum saturated tight21 tailContradiction earlyEdge sharpSupply middleSize largeRoom shortPartner largeBank slotBound capacityPolynomial twentyTwoPolynomial fourShared tenSplit splitPartnerCap normalCap split_count total_load twoRoles fourteenRoles caps21 caps22 surplus21 charge21 firstPivot nextPivot shares omission recover cheapPair Gate.sound Gate.conflict Gate.joinPass Gate.clip".split():
    if "Audit.WindowPrice."+name not in all_names:raise SystemExit("Missing window theorem "+name)
if must-seen:raise SystemExit('Missing audits '+str(must-seen))
print('PASS',len(sequence),'modules,',len(all_names),'named audits. Essential statements present.')
