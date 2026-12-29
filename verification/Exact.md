# The four-message protocol

**Result.** The 112-site bank in Theorem 11 needs exactly four diagnostic messages at 14 binary readings. Two bits suffice, and three messages are impossible. The same minimum holds for each inventory containing all contacts 81–112 and any subset of 1–9. Even permitting an arbitrary first mask chosen after failures cannot reduce the minimum. This last statement concerns the best protocol with a selectable mask. It does not say every mask works.

**Boundary.** The failure set is fixed, with at most six unavailable connections to the first OR. The encoder sees the failures and sends its word without knowing which sites are active. The reader gets the word and the first result. It has at most 13 accurate prefix or suffix ORs on the same snapshot. A failed site is still visible to these scans. The active sites need not be consecutive. The answer is empty or both extremes, including coincident endpoints.

## Try it

Open TwoBits.html locally. Select Hidden endpoints and then Interior hit. The first result changes while the word and the endpoints stay fixed. Seven failures deliberately violates the premise. The portable Python alternative uses only the standard library.

    python3 -IB two_bits.py --failed 81 82 83 89 91 104 --active 81 83 104
    python3 -IB test4.py
    python3 -IB extensions4.py
    python3 -IB verify4.py --data-only

Python 3.10 or later is required. On Windows the same arguments work with the Python executable. An empty list after --active means no alarms. The reader function takes a word, one initial bit and a callback for closed physical intervals. It has no failure list or snapshot input. Its local setup reconstructs a decoding table from the certificate. It is a simulator of query complexity. It measures neither hardware latency nor reliability.

## Short proof

For the lower bound, consider any one report. Its common miss tree cannot handle every nonempty pair because of the one-ended lower bound on the 112-site triangle. The manuscript proves this obstruction in Theorem 3 and Lean checks it in the theorem fourteen in Endpoint.lean in the depth namespace. Choose a missing pair for each of at most three reports. Disable the union of the endpoints, intersected with the inventory if appropriate. This uses at most six failures. Whatever report the encoder sends, activating just its chosen endpoints realizes the omitted pair on a miss. The same argument works when the first pool can be selected freely among unfailed sites. This uses the fact that a message cannot depend on the active set.

For the upper bound, a word is blocked if its list contains a pair of failed sites. Send the first unblocked word. Each of the 25, 30, 45 and 45 edges in the four lists is an ordered-by-site representation of an unordered pair. The lists are explicitly given on pages 17–18 of [Endpoint.pdf](../paper/Endpoint.pdf) and in four.json. In a choice of one edge per list, the first three edges use at least five contacts. No two are equal and no one touches both of the other two. The last edge needs two new contacts. Six failures cannot block them all. A seven-contact example that blocks these lists is {81, 82, 83, 85, 86, 89, 91}. This is a sharp obstruction for this code only.

A miss removes every listed pair as a possible answer. A hit implies an installed contact between the two endpoints inclusive. Every remaining required label is separated by the supplied trees. These two implications suffice, even though the priority rule may further reduce the possible labels. The argument is valid if any subset of the left contacts is removed. Four messages therefore attain the lower bound. The solution lies in row (22,14) of the reduced search. Its isolated mask is 12255472, with bit zero representing site 81.

## What the kernel checks

The 24-module dependency closure is rooted at ExactFour.lean. The formal theorem concerns the deterministic Axis decision-tree model on joint answer regions. Word selection is explicit. Physical positions in the paper and the controller start at one. Lean numbers them from zero. The point for an answer (i,j) is (i−1,112−j). Empty is (112,112). Axis cuts outside a physical range are constant on the current region and can be contracted. The emitted reader trees use only lengths 1–112.

| Proof component | Where to inspect |
|---|---|
| Any three reports can be blocked at the intermediate deadline | Reports.fewReports and the earlier triangular obstruction |
| Each reported graph and each kept label | FourRows.lean |
| All edge selections cost at least seven | Pack4.unionSeven via Triangle.localEquiv |
| Actual deterministic first-available encoder, and membership of miss labels in the checked region | Encoder4.selectOK, image4, encoderWorks |
| Complete 13-scan miss trees | Word0.lean through Word3.lean and AuditLeaves.replySound |
| Common hit region | Forbidden.fullHit13, from the depth-12 hit construction |
| Exact cardinality and bit minima | ExactFour.lean, fullSpectrum, exactRightPlus, rightSpectrum, switchSpectrum and exactBits4 |

The file names in the table identify source modules. Within the advice model the declarations use the namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice. No price, clique, support, search-completeness, or external enumeration premise enters these final statements. The supplied JSON hit tree can differ from the stronger one used by Lean. The Python and JavaScript readers are tested implementations. They are outside the kernel.

## Replay

Use Lean 4.26.0 with Mathlib 4.26.0. In a fresh checkout with the pinned dependencies available, run the following from the source directory. A large stack is useful for the generated trees.

    lake update
    lake exe cache get
    (ulimit -s 524288 && lake env python3 -IB verify4.py)

The data-only command regenerates the five Lean modules that directly encode JSON data and compares them byte for byte. The full command additionally builds each dependency in a temporary directory with trust zero, warnings treated as errors and explicit axiom audits. The reported dependencies are limited to propext, Classical.choice and Quot.sound. See exact-audit.txt for the relevant staged compiler outputs and check.txt for the wider research archive. Standalone certificate generation and tree comparison can be repeated with the following commands.

    python3 -IB make4.py > regenerated.json
    cmp regenerated.json fourTrees.json
    python3 -IB check_four.py four.json
    node test4.js

The proof is independent of the enumeration leading to these edge lists. Eleven distinct complementary masks have positive certificates in alternatives.jsonl, checked using a different rectangle solver. Only the first is needed and mechanized here. See Search63.md for the limits of the per-mask classification. The earlier inventory results and the 13-reading packing table have their own distinct verification boundaries.

## Additional kernel replay

Recheck.lean imports the proof and independently reconstructs its project declarations in a fresh Lean environment starting with the nine Mathlib imports. It applies Lean.Environment.replay to the safe, nonpartial declarations and checks the five final theorem names were absent initially and present at the end. The run here completed on 12,699 declarations from all 24 modules. See kernel-replay.txt. This is a second kernel pass using the same Lean implementation. Run the full command above with --kernel appended to verify4.py to include that pass. Compiler checks of individual modules were staged. The separate replay was run on the resulting artifacts.
