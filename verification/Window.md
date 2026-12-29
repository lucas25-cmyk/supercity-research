# Window bound and 31-contact controller

## Read the result

The model has 112 positions, at most six unavailable contacts on the initial OR, and accurate prefix or suffix ORs thereafter. The diagnostic unit sees the unavailable contacts. It sends one symbol before the reader finishes the search. The reader must recover both extremes of any nonempty active set, including sets with gaps, or report emptiness. The budget is 14 readings including the initial OR.

The window is 81–104 inclusive. Contact 105 is **outside** this window. The earlier 25-position calculation includes 105. Mask bit zero is physical contact 81. Site 83 has suffix index 2 and absolute index 82 in Lean.

* The 20-site union of the three intersecting supports is impossible. The isolated graph adds at least ten right sites.
* A 21-site union must use 83 and each member has at least eleven sites, including nine or more in the window.
* At 22 sites the isolated support has ten sites. If one triangle support uses at most eight window sites, at least one partner has an edge from 83 to 81 or 82. The triangle union contains 83. Without a short core all three members have at least eleven sites.
* With exactly 31 installed right contacts, four reports require contact 83. In particular, the bank with every right contact except 83 needs five reports. Adding any subset of the nine left contacts preserves this result by the earlier projection argument.

## Run the design

Use Python 3.10 or later with assertions enabled. In this directory run

    python3 -IB bank31.py
    python3 -IB test31.py

The first command prints a trace. The second checks the encoder on 942,649 failure sets and the reader on 45,981 combinations of report, gate outcome and relevant endpoint output, with maximum depth fourteen. For example, the active sets {14,106} and {14,92,106} share endpoints but give different initial bits on the recorded failure set. Both decode to (14,106) in 13 readings. These are tests of a discrete model, without hardware timing assumptions. No ASUS service is needed.

The two large groups can each tolerate one failure. If both fail their promises, at most two failures remain for the three disjoint triples. The triples are {94,98,105}, {106,107,108} and {109,110,111}. Contact 112 is connected without belonging to any promise. The file omit83.json holds the two large-group tree certificates. The encoder and reader are separate functions. The reader receives a code, an initial bit and a callback for further queries.

## Trace the calculations

The older prerequisites are in Four-words.md and Revision61.md. Starting beside this file, use a recent GNU C++17 toolchain on a little-endian x86-64 host with BMI2 and vector extension support, Bash, Python and coreutils. The machines used for these computations have AVX-512. Keep assertions enabled and allow several gigabytes of memory and scratch space. The large runs are CPU-intensive. Each shell driver prints its temporary directory and leaves it for inspection.

    bash reproduce61.sh
    bash reproduce62.sh

The quantitative results were obtained in stages. The 21-site ten-member filter was divided into 22 chunks totaling 129,930,042 input records. The replay checks that case as one batch. The 22-site tree tests were also batched at different boundaries during development. Grouping changes neither the eligibility of an edge nor the outcome of a test on one record. The new driver assembles those stages for a fresh replay. It rebuilds the circuit, supports and prices. SHA-256 checks guard against substituting different key inputs. A digest does not establish the mathematics. The broadest tree tests process 512 assignments per vector batch. Sorting ties can change intermediate record counts. The empty output of the final exclusion is what matters.

### Twenty sites

A support profile specifies three private counts and three pair-shared counts inside the window, the three actual tail subsets, and the set of colors avoiding site 83. The six parts exhaust the union because triple membership is forbidden. The permutation sorting of tails is harmless even with ties since all counts and omission bits are enumerated. Whole-color costs add only over disjoint edge sets. Equation (2) in the paper bounds a mixture of ordinary and doubled costs.

| Window sites | Candidate complements after initial tests where used | Records before trees | After all three tree tests | After partner restrictions |
|---:|---:|---:|---:|---:|
| 14 | Anchor enumeration | 2,748 | 0 | 0 |
| 15 | 61,380 | 0 | 0 | 0 |
| 16 | 59,623 | 161,329 | 0 | 0 |
| 17 | 9,754 | 7,010,900 | 8 | 0 |
| 18 | 2,537 | 14,863,957 | 0 | 0 |
| 19 | 96 | 0 | 0 | 0 |

The eight 17-window records illustrate the cost of relaxing the model. Three independently feasible trees can call for pairs another color must delete. window_last.cpp bans those pairs and repeats the price test. window_direct.cpp evaluates the original gate list again on the surviving records, without the 41-edge pruning or circuit compression. At least one color is infeasible in each record. The file residual17.txt gives three decimal masks, then three restricted costs and the budget. The sentinel 10000 is infinity.

The 18-window screening was repeated after correcting a preliminary size-table lookup. The old screening kept 42 additional records. The manuscript uses the corrected run. A separate pass guarded each universal-tail exclusion by a core-intersection test. It returned the same profile lists. An alternative weighted diagram had a different internal ordering. A simultaneous traversal checked equivalence on every assignment of size at most 14. The final hashes and reproduction code refer to the regenerated diagrams.

### Twenty-one and twenty-two sites

At 21, the budget with a short core would be fully occupied. The resulting tail incidence requirement contradicts the weighted price. This justifies assuming at least nine sites per core before generating the profiles. For an omitted 83, the 14-window calculation leaves no profiles. With 15 window sites, check every one of the 215,190 eligible eleven-site complements containing 83 and having two tails. The exact support join leaves no record. See window_absent.cpp.

At 22, the same omission forces all three cores to have at least nine sites by the two-edge prohibition. That prohibition was checked simultaneously on all 9,579 ten-sets. Eight ten-sets have restricted price 36, and none is cheaper. The 14-window case has 157 possible complements and leaves no record after two tree tests. The 15-window case has 8,960 possible complements, all containing 83, 104 and 105. All 8,960 were tested. These complements give 465,554,382 candidates before the tree tests and none passes all three. The last forty omit contacts 100 through 105 from the triangle. The program checks this ordering condition explicitly. The unresolved cases at 21 and 22 both require site 83 in the triangle.

An additional test addresses a ten-site member of the triangle even if the triangle uses 83. At union size 22 with three cores of size at least nine, the two partners of a ten-site member must share its eight nonprivate sites four and four. For each pair of supports, window_tencase.cpp uses the split and the price bounds. The 10,993,602 records that reach window_screenten.cpp are tested with the smaller allowable partner budget first. No pair of partners survives. This calculation requires three cores of at least nine sites.

At 21 sites, the one-tail release argument reduces a ten-site member to the 22-site exclusion whenever c = 14. The release table can be checked by running window_release.py in the computation directory. At c = 15, window_ten21.cpp and window_screen21.cpp give 129,930,042 candidates and no surviving partner pair.

The 22-site calculations cap individual prices using total, single-color and two-color capacities. Each is a valid upper limit after subtracting the minimum costs of the other colors in the same subset. The first tree screen rounds the smallest such limit up to a threshold. When a diagram gives only a lower estimate of a price, subtracting the estimate can only increase the resulting limit. See Evidence62.txt for a calculation record.

## The earlier index and its resolution

Theorem 11 now has an unconditional four-word solution. See Exact.md. A classification of every row of this older index is a different problem. See Search63.md.

The file remaining-masks.tsv contains indices for the remaining search. Each row gives triangle size, window size, and the decimal mask of the full complement. The isolated graph can be replaced by the clique on this entire complement. The first line is a header. Regenerate the file with window_remaining.py beside s10 and s11. The hash in remaining62.txt covers the data lines, without the header.

At size 21 we may restrict attention to complements with no feasible ten-site subset. If there is one, the fresh-site argument moves the remaining vertex onto a triangle edge and gives a size 22 example. Of 17,800 possible one-tail eleven-sets, 3,844 reduce in this way. Of 127,304 two-tail eleven-sets, 798 reduce. At size 22 there are 462 ten-set complements avoiding 83. Thus the index contains 140,924 choices in total. This is an exhaustive reduction of the existence question. A line in the file gives no guarantee that it can be realized by a compatible family. Many triples of supports and edge choices can correspond to one line.

## What Lean proves

Use Lean 4.26.0 and the Mathlib tag pinned in lakefile.toml. After obtaining the pinned dependencies in a separate checkout or with Lake, run

    (ulimit -s 524288 && lake env python3 -IB check.py)

The log combines the earlier 59 modules with eight additional checked modules. The 67 modules have 219 distinct named axiom audits. No new axiom or proof placeholder is used. The new files were checked against compiled dependencies using the pinned Lean executable, zero trust and warnings treated as errors. The record is a staged build.

| Module | Verified claim |
|---|---|
| WindowPrice.lean | Capacities, sharpness before geometry, forced privacy, saturation and size arithmetic. |
| SlotCap.lean | Individual budgets, the overlap polynomial, necessary four-site intersections, the forced split of a ten-set and the cutoffs 65 and 50. |
| Release.lean | Adding a fresh endpoint to one color after shrinking an isolated graph preserves the local constraints, the tree and the triangle structure. |
| BankFloor.lean | The four-report reduction preserves membership in the smaller bank. The contact bound follows for right-only banks from CliqueTable4 and WindowTable. |
| OmitTrees.lean | Each large-group reply tree is checked on the complete required region. |
| Omit.lean | All five promises, size, containment and existence of a 14-reading protocol on the bank omitting 83. |
| Anchor.lean | Given the earlier two table inputs and the 22-site omission result as Anchor22, every right-only solution uses 83 in a triangle edge and avoids it in the isolated graph. |
| Exact31.lean | Under the two stated table inputs, a protocol with alphabet size m exists exactly when m is at least five. |

The exact 31-site result needs only CliqueTable4 and WindowTable. The further role of 83 at size 22 uses the additional Anchor22 input. The formal statements do not certify these inputs. The numeric clique table, the C++ window enumeration, the mixed-case computation for left contacts and the inventory counts are external. The five-message upper construction needs neither table.

## Census

window_banks.cpp marks the unions of each eligible pair on the 32-dimensional Boolean cube. It computes upward closure, selecting the smallest feasible total per inventory. window_crosscheck.cpp independently buckets supports by their first 15 bits, enumerates compatible buckets by submasks, then propagates the remaining placements on a sparse 24-site core with a bitset of 256 tails. Both runs give the three counts in census62.txt and second-census.txt. The union of these disjoint classes comprises 1,541,760,683 distinct inventories. It is a proved family, without a claim of exhaustiveness. It counts installations, not measured devices, users or real-world trials.
