# Wiring and diagnostic information in adaptive endpoint search

Run the commands in this file from the verification directory. The [manuscript](../paper/Endpoint.pdf) and [source](../paper/Endpoint.tex) are in the paper directory. See [Exact.md](Exact.md) for the shortest route to Theorem 11.

## Revision 63 · Four messages are optimal

Open **TwoBits.html** for the optimal 14-reading protocol. See **Exact.md** for the short proof, implementation, tests and Lean replay. The 41-contact bank needs 23, 2 and 0 diagnostic bits at 13, 14 and 15 readings respectively. The new middle value and its extension to 512 inventories have unconditional Lean proofs. The theorem statements are in ExactFour.lean. The 13-reading packing calculation and negative tables on smaller installations are separate computational results.

The witness for complement 12255472 resolves the minimum. See [Search63.md](Search63.md) for a separate, incomplete census of the 140,924 representatives.

## Earlier inventory results

The window bound rules out every 20-site triangle. Both remaining triangle sizes require 83. At 21 sites, each member has at least eleven sites. At 22 the same holds if every member uses at least nine sites in 81–104. An unrestricted four-message protocol requires at least 31 installed right contacts. If exactly 31 are present they must include 83. The bank with the other 31 right contacts has minimum five, including after any subset of the left contacts is added. See Window.md for the proof boundary and replay guide.

**New 31-site case.** Run python3 -IB bank31.py for the trace and python3 -IB test31.py for the failure and reader checks. The encoded logic is local and requires no connection to a laptop. Theorem 15 now counts 1,541,760,683 distinct subinventories on which five messages are both sufficient and necessary.

**Theorem 17.** Open Bank25.html directly. It runs the five-report controller on 25 contacts. Bank25.md gives the tests and command-line interface. Lemma 16 supplies the general coverage test. Proposition 6 proves a matching lower bound with two primary right ten-sets and three secondary reports carrying private singleton lists on the left. The minimum number of contacts with fully unrestricted reports remains open.

An alternate design uses 26 contacts. Run python -IB test26.py. Its two disjoint right blocks use independent report groups 0, 1, 3 and 2, 4. The test file test26.txt gives the separate union minima four and three. This example is included to simplify independent verification.

**Theorem 15.** Open Bank29.md for the working 29-contact controller, its exact five-message guarantee and the distinction between the 29-contact and 41-contact questions. Run python -IB bank29.py for a trace.

See Reader-guide.md for the failure model, worked example and a cost comparison between the three time budgets.

Read Revision61.md for Theorem 14 and Proposition 5. Every genuinely mixed case has been excluded. The window calculation in revision 62 leaves only unions of size 21 and 22. The scripts reproduce61.sh and reproduce62.sh check successive finite calculations.

Theorem 12 gives the exact cost of replacing cross edges by exclusions within the right bank. Corollary 6 reduces the remaining triangle search to an isolated right clique, two right-only graphs and their maximal compatible fourth graph. Theorem 12 is a finite computation. The proof status and reproduction commands are in Four-words.md.

For the earlier group-restricted comparison open **Advice.html**. Its middle column uses three bits. The unrestricted two-bit implementation is **TwoBits.html**. There are no network requests and no installation. Try **Hidden endpoints**, then **Interior hit**. The endpoints stay the same, yet the first OR flips. In the first case the sensors at both extremes have unavailable first connections. The later scans can still read them. The three columns use 13, 14 and 15 total readings as their worst-case budgets.

There are 41 contacts and up to six failures. The physical gate takes the OR over every surviving contact. The diagnostic encoder knows only the failed contacts. The reader gets one message, the initial bit and a callback for exact end scans. The 13-read and 15-read message lengths are optimal for this bank. At 14 readings four messages are optimal. The five-message alternative is optimal if a message identifies a guaranteed live contact, and also under the group promise restriction in Corollary 5. The concrete construction passes the four-graph test in Proposition 4. Local reconfiguration with other inventories is covered by a separate asymptotic lower bound. No claim of a physical timing or energy improvement is made.

### Verify the earlier controllers and packing bound

    python -IB advice.py
    python -IB advice.py --disabled 1 2 3 4 110 111 --active 1 8 77 110
    python -IB test_advice.py --all-words
    python -IB build_advice.py
    node test-advice.js
    g++ -std=c++17 -O3 -Wall -Wextra -Werror packing.cpp -o packing
    ./packing

The last command on Windows is .\packing.exe after compilation with an appropriate C++17 toolchain. Compare the test logs to advice-tests.txt, advice-ui.txt and packing.txt. The optional --all-words loop checks every rank and inverse rank in the 4,496,388-word code. It does not enumerate all possible alarm registers. Each protocol is checked on 39,772 representative answer paths and 10,000 additional seeded simulations. The 109-site file is checked on every possible label. Regenerate it with make109.py, which writes JSON to standard output.

For the new finite calculation, see Four-words.md for the exact conditions, computational limits and commands. Regenerate groups.json with python -IB make_groups.py. The retained trees are valid independently of how they were found. Run python -IB challenge.py to check every allowed six-failure case and all paths of each of the three miss trees.

As a second calculation, compile packing_check.cpp with the same C++17 flags and compare its output to packing_check.txt. It uses a bottom-up table on the full ordered dimensions without shape normalization, early stopping or reflection. It prints depth, size and number of separable nonempty labels.

The integer recurrence in packing.cpp maximizes the number of nonempty outputs that can remain distinguishable after labels are deleted. Depth 12 needs two deletions at size 78. A common word for two patterns differing by one exchange leaves just one deletion. The other five cases are listed in packing.txt. The calculator cross-checks against a direct recursion on small absolute rectangles. No compiler or runtime is inside the Lean proof.

The original Section 9 replay concerns an inventory whose controller has access to the full failure pattern. Section 10 is a different information model. The tables from the earlier version were retained and reproduced separately.

## Inventory experiment from revision 57

Open **Reserve.html** in a browser. It works offline. Choose 112 sites. Select **Maximum guaranteed loss** and examine the list of readings. Select **One more failure** for a specific obstruction. Select **Restore contacts**, then **SNOTEL 322**. Clear the active field for the empty case. A denied first contact remains visible to later physical scans.

The commands here use relative paths. For commands that regenerate the tables, work in a spare copy of this directory.

### Reproduce the exact tables

Run Python 3.10+ with assertions enabled from this folder. The first three commands need no C++ compiler, solver, Lean installation, package downloads or network.

    python -IB check_proof.py
    python -IB test_band.py
    python -IB test_switch.py
    python -IB switch.py 112 --disabled 1 2 3 4 110 111 --alarms 1 77 110
    python -IB dispatch.py 57 --disabled 1 --alarms 1 19 56
    python -IB replay57.py
    python -IB build_switch.py
    node test-reserve.js

Compare the first three outputs to proofs.txt, tests57.txt and switch.txt. The switch example returns endpoints 1 and 110 including both disabled first contacts. The named alarm set is used only to simulate answers. The controller itself accepts an OR callback. The first trace entry lists the selected contacts, the rest give inclusive physical ranges. A result of false from the fixed-inventory planner applies only to that inventory. The switch tool is valid for the seven sizes in Theorem 8. The dispatch tool searches every feasible layout at 57 and 116 sites and handles arbitrary nonnegative integer prices and unavailable contacts. It returns infeasibility only if no layout works at that boundary. Neither tool assumes false readings.

The independent verifier consumes proofs.json and reserve.json. It reconstructs the sets, proves the two miss capacities by positive and negative trees, checks every required core and validates the exceptional layouts. It uses no solver imports. The files have a combined 52,016 stored nodes. Positive nodes have four integers giving axis, cutoff, yes and no indices. Negative nodes give a pivot and two negative indices for each of the two axes. Index zero is a leaf with a cardinality check. Input files should be the supplied local evidence, not arbitrary untrusted JSON. Regenerate using the following commands in a fresh extracted copy. If using Windows PowerShell 5.1, use cmd /c around the quoted command with redirection to preserve the JSON encoding.

    python -IB make_proof.py > new-proofs.json
    python -IB make_reserve.py > new-reserve.json

The new files should agree as JSON with the originals. The pruned search is a separate practical implementation. It has no claimed polynomial running time. Use the following to inspect the 57-site minimum cardinality census or a general guarded instance. The empty output in an n-site guard is n+1,0. The larger high-slack cases can be costly. Use the certificates and switch tool for those sizes.

    python -IB band.py 57 11 --count
    python -IB band.py 28 9 --guard 10,11 --count

The 57-site comparison should yield 30,800 survivors of the leaf test and 40 feasible minimum-size layouts. There are two additional larger layouts. The small cross-check tests all physical cutoffs on all subsets for 236 price and declaration instances, compares 394 screened families to enumeration and rejects four corrupt certificate roots. The dispatch test exercises 84,374 answer classes across all 44 boundary layouts. test_switch.py exercises every answer class for 25 selected configurations across seven bank sizes. This sampling does not enumerate millions of masks. The coverage argument is in Lemma 7. The finite tables are checked separately from Lean.

### Reproduce the historical comparison

The replay57.py output should match replay57.json. Inputs in snow57.txt cover 116 consecutive days at each of two USDA NRCS stations, with the source URLs and timestamps. The 272 overlapping windows are reused at different levels of contact unavailability. All 754 simulated runs recovered the exact endpoints. The two templates used 8,383 replies. Separate bisections used 9,344. An exponential scan from the edges used 5,286 and exceeded the deadline in 32 runs. Probe count excludes wiring cost and data acquisition. This tests the read protocol on stored snapshots. There is no forecasting score, energy measurement or statistically independent holdout. The JavaScript test uses Node and prints the result saved in reserve-ui.txt.

## Calibration experiment

Open **Calibrate.html** for the selectable two-layout experiment. Tick the box forcing B to see the obstruction. Clear it to recover the correct output with A. The controller recomputes both continuation trees for user-specified declarations. Positions run from 1 through 28. The declaration 29,0 denotes emptiness. Use **None** and the two SNOTEL presets for real historical examples. The downloadable supplement contains Tools.md and Priority.md. The installed gate contacts alone are priced.

To reproduce the full numerical evidence in a clean extracted directory, compare standard output to the named files. The current evidence includes the 24-layout census, 18 singleton failures, the six remaining layouts and 322,364,070 quadruple-layout cases. Counting uses a bitset extension rule. Python separately checks an obstruction and all its immediate deletions for every layout. The full enumeration takes several minutes and requires a C++17 compiler such as g++ with support for __builtin_popcountll. Specify its executable with CXX if needed.

    python -IB catalogue.py     # catalogue.json
    python -IB monitor.py       # monitor.json
    node test-calibrate.js      # calibration-test.txt

The monitor.py module also exports trace(active, F, inject). It accepts an iterable of active positions and up to four endpoint pairs in F. The Boolean inject requests a false first hit for a declared output. Day 1 in the snow example is a reference. snow.txt contains the source and retrieval time. No network access is needed for replay.

## Price experiment

Open **Wiring.html** in a browser. Change any of the 28 contact prices, then select active alarms. Press **Ask question** to follow the tree, or **Show result**. The controller receives only the OR of the highlighted positions. No data are sent anywhere. Prices are illustrative nonnegative integers. They apply to the initial connections alone.

The example assigns cost 1000 to site 1 and one to every other site. The unrestricted optimum is 9. Requiring a prefix joined to a suffix costs at least 1008, and that value is attainable. The prices are simulated. No hardware savings were measured. The calculator evaluates the 24 successful minimum-size designs and their trees offline. The deletion theorem makes that list sufficient for any nonnegative price vector at size 28 and depth 9. An end-union design can be trimmed from its inner edges down to nine while staying an end union.

Select **Allow a false first hit** to model one susceptible output at endpoints 10 and 11. This sets the matching snapshot and uses the six surviving nine-contact designs. With the default prices the optimum increases to 1008. The alarm bank can still give an honest first reading. The next readings are exact. The browser test covers 10,056 ordinary paths and 2,448 paths in the guarded mode.

**Sensor.html** is the original scalable example. It demonstrates Theorem 3, with the original two-ended first test and its matching lower bound. It has no cost optimizer.

## Test the implementation

Use Python 3.10+ and optional Node 18+ in the extracted folder.

```
python -IB optimize.py
python -IB optimize.py 7 --weights 1 1 1 1 1 1 1 1 1 1 1 1 1 1 --alarms 4 6 10
python -IB audit.py
python -IB adversary.py
python -IB ambiguity.py
python -IB first53.py
python -IB depth53.py
node test-wiring.js
node test-demo.js
```

The first command shows the 28-position example. Specify a deadline and one cost per position to solve another design. The optional --json flag emits the selected mask and both decision trees. Each prefix or suffix node contains its one-based cutoff, yes branch and no branch. The Python function execute((n,tree),contact) takes a callback receiving an iterable of one-based site numbers and returning one bit from a fixed snapshot. Only the demonstration code sees the active set.

optimize.py implements the general recurrence, with optional early exits. It checks cheap candidate witnesses against the absolute cost floor, tries a bounded gap search and otherwise uses dynamic programming. The parameter fast=False turns off both shortcuts. The Python code uses a more direct representation than the optimized table bound in the paper. Runtime and memory are large on some instances. An early prototype without the shortcuts was stopped after more than six minutes on a 28-position case. Large runs may also reach the Python recursion limit.

audit.py compares optimization with a separate exhaustive bit-mask solver. It runs with both settings of fast and checks fixed-size as well as unrestricted costs. Expected output is audit.json. The full census first prunes gap vectors by a proven leaf bound. For the 28-position case this leaves 550 of 6,906,900 nine-contact choices, of which 24 pass. A solution to each possible positive interval can be witnessed with two endpoints plus one contacted site. Two endpoints suffice on a miss. That is why testing all supports of size at most three covers all observable states after the initial test. The direct controller check also exercises callbacks and complete execution traces.

build_demo.py produces Wiring.html from audit.json, optimize.py and the styling in Sensor.html. Run it in a working copy since it writes the HTML. test-wiring.js checks all 10,056 reachable combinations of wiring, endpoints and first answer across the 24 designs. first53.py checks all 16,384 supports at 14 positions and several larger alphabets. depth53.py uses an older, independently found multi-pool tree in addition to searching both end-test families at 10 and 14. suite51.py is a mathematical simulator.

adversary.py recomputes the minimax depths on absolute rectangles independently of the other solvers. It tests the lower bound even after removing emptiness and rejects a cardinality-only generalization. ambiguity.py reads the recorded ordinary census, checks both branches, tests all singleton error locations and all 1,143,135 effective triples for one specified wiring. It can take several minutes. To regenerate the census run audit.py and compare its output to audit.json. Those finite runs use Python assertions, so keep optimization off. The original optimize.py solves the noiseless problem. The newer band.py includes declared false hits. The Lean program accepts the general error field.

## Verify the proof files

The Lean toolchain and Mathlib are pinned to v4.26.0. With Lean, Lake and Python available, use a fresh copy of the folder.

```
lake update
lake exe cache get
lake env python -IB check.py
lake build Endpoint
```

The checker compiles the 78 proof modules in a fresh temporary folder with warnings treated as errors. It verifies the reported dependencies against propext, Classical.choice and Quot.sound and rejects proof placeholders. The staged logs are in check.txt. The tables used by the lower bounds are external to Lean. The main namespace is Audit.PathPeriod.Profile.Windows.Threshold.Depth.

| Statement | Source and entry points |
|---|---|
| End-test model, classical coordinate obstruction, exact depths and fixed tests | Endpoint.lean, especially summary, equivalent, fourteen, budgetGap, firstOnly, fixedCriterion, countList |
| Arbitrary first set and miss compression | Wiring.lean, misses, hits, wired, eraseMiss, compress |
| Exact deletion threshold and the 28r bounds | Savings.lean, threshold, nineteen, twenty, upperWires, lowerWires, nine |
| Support witnesses, overlapping images, physical query conversion | Bridge.lean, hitImage, missImage, physical |
| How two partial designs are combined | Join.lean, crossL, crossR, beforeMin, afterMax, independent, splitCost |
| The 28-site witness, global lower bound and the consecutive counterexample | Nine.lean, sharpNine and firstNineFail |
| Diagonal ownership, one-way transfer and the base case | Diagonal.lean, lowImage, highImage, oneContact |
| Executable minimum scan, tabulation and lookup | Engine.lean, scanSound, scanBest, fetchTab, scanWork, tabWork, fetchWork |
| Correct trees, depth-zero search and grid charges | Programs.lean, correctAxis, branch, examined, start_work, baseExact |
| Joint optimization induction | Recursion.lean, stepSound, stepComplete, exactBuild |
| Optimal mask, both trees, failure, arbitrary first-hit background | Optimizer.lean, optimal, impossible, thinning, snapshot, noiseless |
| Lookup, initialization, full charged runtime and output size | Runtime.lean, polynomial, scoreBound, outputBound |
| Physical callback, number of sensor reads and score width | Controller.lean, endToEnd, boundedScore |
| Mixed-radix addressing, words, scatter and minimum | RAM.lean, Scatter.lean, Indexed.lean, oneAddr, fillScan, target, denseExact, fastSound, fastNone, sameOptimum |
| Instruction set, schedule, exact expanded count | Machine.lean, Schedule.lean, Cycles.lean, machineEq, exactCycles, timeBound |
| Program counter, uniform decoder, two-phase machine | Tape.lean, Decoder.lean, Uniform.lean, decoderOK, uniformTime, cpuBound, cpuOptimal, cpuNone, cpuReads |
| Adding one extra point | Extension.lean, extRule and spare |
| Compact change of boundary roles | Exchange.lean, BridgeFlags.lean, leftBridge and rightBridge |
| Addressing, subproblems, optimization | SmallRAM, SmallBase, SmallLayer, SmallOptimal, baseSmall, mergeSafe, denseExact, sameOptimum |
| Compact schedules and uniform machine | SmallMachine, SmallCycles, SmallDecoder, SmallCPU, machineEq, codeTime, decoderOK, uniformTime, cpuBound, cpuOptimal, cpuNone, cpuReads |
| Negative certificate and gap lemmas | Obstruction.lean, pivotCriterion, dominant, forcedCore |
| Installed contacts, forced selections and denied-contact cores | Reserve.lean, inventoryBound, exactCatalogue, catalogueSize, inventoryWitness, reserveCore |
| Clipped triangle and fixed-inventory diagnostic lower bound | Advice.lean, clip80, unionBound, countWords, linearBits |
| Gap arithmetic, conditional bounds on class sizes and word counts, blind miss lower bound | Sharing.lean, massGap, classBound, allWords, blind |
| Gap partition, geometry of the joint hit region, clipped embedding | GapMass.lean, ClipEmbed.lean |
| Arbitrary failure-dependent first mask and actual encoder | Switching.lean, switchClass, switching and blindSwitch |
| Verified cut interpreter and dyadic lifting | TreeCheck.lean, BaseTrees.lean |
| Attainability including 25r-bit bound via padded ranks | Achieve.lean, Coded.lean, bitmap, blindUpper, coded, entropy |
| More than 3r messages at the intermediate deadline | Reports.lean, fewReports |
| Four-report equivalence from the geometric table | Triangle.lean, fourFamilies, triangleFromCliques, nonClique4 |
| Construction on 25 contacts | Patch25Trees.lean, Patch25.lean, coverage25, report25 |
| Construction on 26 contacts | PatchTrees.lean, Patch.lean, coverage26, patchFive |
| Bad sets of size at most two, equivalence with a common reader | Forbidden.lean, forbiddenCriterion, sizeFour |
| Truth of a complete cut tree on any retained-label predicate | AuditLeaves.lean, replySound |
| The three 13-cut certificates for the 14-reading upper bound | FourteenTrees.lean, shortTree, alphaTree, betaTree |
| Exact four reports and the two-bit minimum | FourRows.lean, Pack4.lean, Encoder4.lean, Word0–3, ExactFour.lean |
| Load arithmetic and monotone pruning | CoreLoad.lean, Pivot.lean, CostGate.lean |
| Five report sufficiency, for every fault set of size at most six | Five.lean, fiveWords |
| Counting steps conditional on geometric bounds | Concentration.lean, concentration, unionNineteen |

The namespace from Advice.lean onward is Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice. For the fixed inventory linearBits uses a cover of the six-times-scale failed subsets of the right-hand block, encoded by distances from the right end. The common miss-tree hypothesis is necessary for any correct reader. The general switching result uses failure sets anywhere on the bank, an arbitrary function P of the failure set, and one common Axis predicate per answer and word. See Switching.lean for the complete class reduction and counting argument. An Axis predicate is existence of a bounded-depth separating tree on output coordinates. Bridge.lean supplies the physical answer images. The encoder does not observe the alarm set. The base cases for the upper bound are checked in Lean by kernel reduction of the decision tree interpreter, with independent Python replays. Run python -IB make_lean_trees.py and compare standard output to BaseTrees.lean to check the translation. To check the second translation, compare the output of python -IB make_fourteen.py with FourteenTrees.lean. The circuit tables, the full geometric nonexistence test and the reported program experiments remain outside Lean.

Use zero-based contacts in Lean and one-based contacts in the manuscript and Python. Coordinates in Lean count the vacant positions from either end. Empty maps to (n,n). Join.lean is an older proof in direct interval coordinates. In the Diagonal namespace optimize F n w d returns a Run containing the result and work. The value d counts the remaining responses after the first bit. F is a Boolean matrix of true outputs on which a spurious first hit is permitted. dark recovers the original problem. A true Reader flag selects a prefix, a false flag a suffix. The controller suppresses trivial comparisons.

**Runtime contract.** In the Diagonal.Fast.Compact namespace use solveCPU F n h w k. Here h excludes the first reading. The outer none means timeout. A completed run yielding some none means infeasibility. A completed run yielding some (some z) gives the minimum-cost design via design z. The k parameter counts steps of the specified wide-word RAM, with two steps per instruction. All input-dependent queries are explicit. A closed decoder generates the instruction at each counter without storing the full list. The theorem is for this abstract machine with word arithmetic, indexed arrays, contact masks and reference constructors. The proof does not measure native Lean, Python, silicon cycles or compilation. Bit simulation is a written argument. The association-list implementation and its older separate charge model remain in Runtime.lean.

At n=28 and h=8 the compact table has 87,480,000,000 slots and its program has 193,448,169,000,000,340 instructions. The older Fast version has 19,683,000,000,000 slots and 1,280,756,584,647,000,297,010 instructions. The ratios of 225 and about 6,621 concern these two abstract schedules. They are not measured execution speedups. The test decoded the last instruction directly at that size without running the whole schedule. Use the separate pruned solver for numerical work. The finite counts, 14-site exclusions, block lift, JavaScript, Python and C++ programs are outside the kernel proof.

Use the larger stack for the Patch and Omit modules. On Linux run (ulimit -s 524288 && lake env python3 -IB check.py). The checker sets the Lean stack option internally. Allow considerable time and memory for the full tree reductions. The combined verification log reports 67 proof modules and 219 named dependency audits. The following four executable checks are separate. After lake build Endpoint on Linux run each from this directory. SmokeCPU may take several minutes under the interpreter. A subshell confines the larger stack to one process.

    (ulimit -s 524288 && lake env lean -s 524288 --run Smoke.lean)
    (ulimit -s 524288 && lake env lean -s 524288 --run SmokeFast.lean)
    (ulimit -s 524288 && lake env lean -s 524288 --run SmokeCPU.lean)
    (ulimit -s 524288 && lake env lean -s 524288 --run SmokeCompact.lean)

Expected output is in smoke.txt, smokeFast.txt, smokeCPU.txt and smokeCompact.txt. The machine tests check a feasible and infeasible one-site instance, timeout one step early and both build modes including a split layer at size zero. SmokeCompact also checks exact expanded instruction counts at four sizes. SmokeCPU also fetches the final instruction of the 28-site program.
