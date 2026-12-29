> Historical proof stage. The open cases, counts and formal verification record are superseded by [Window.md](Window.md).

# The four-word test

Read pages 21–23 of [Endpoint.pdf](../paper/Endpoint.pdf) alongside Proposition 4. Contacts here are one-based. Mask bit zero represents contact 81. The proofs use zero-based site numbers.

See Bank25.md for Theorem 17 and Bank29.md for Theorem 15. Transfer.md describes the restricted wiring lower bound in Proposition 6.

**The new conclusion.** If any four-word solution exists, the encoder can ignore the nine left-side failure flags and the hardware can omit those contacts. Keeping any subset of them changes no four-word existence answer. A four-word protocol could transmit two fixed-length bits. The working five-word protocol still needs three. No four-word protocol is supplied.

## What remains

One may assume every graph uses only the 32 right sites. Complete the isolated support to the entire complement of the other three supports. Its size is then 10, 11 or 12. Each edge family must allow the 13-cut miss tree on the full grid after removal of its own edge labels. Pairwise intersections of the three other supports are nonempty. No triple intersection, repeated edge or edge joining the two other supports is allowed.

| Triangle union | Additional necessary conditions |
|---|---|
| 20 | Contact 83 belongs to the union. At least one support has 10 or 11 vertices. At most one has 10. |
| 21 or 22 | At most one support has 10 vertices. |

The converse still requires actual compatible graphs and trees. The sizes alone do not certify feasibility. Use check_four.py on any candidate.

## Reproducing the evidence

First reproduce the older prerequisites in Four-words.md, including tens.cpp and single.cpp. The additional checks can be run with the following command in the extracted author or review folder.

    bash reproduce61.sh

The driver creates a fresh temporary directory and prints its path. It leaves all work files there for inspection. It compiles the C++17 files, generates the geometry circuit, evaluates the diagrams and checks the numerical tables and rejection counts. Use a 64-bit little-endian Linux system and a recent GNU C++ compiler supporting vector extensions. Assertions must be enabled. The tests were developed on x86-64 with AVX-512. Allow several gigabytes of disk and memory. Execution time depends on hardware and can be substantial. No solver, network connection or Supercity laptop installation is needed.

The new experiments were run in stages. The proof checker rebuilt the first 55 modules through Triangle.lean in a clean directory. PatchTrees.lean, Patch.lean, Patch25Trees.lean and Patch25.lean were then checked in separate invocations using the pinned Lean and previously built dependencies. The larger tree proofs use an increased stack size. The logs are combined in check.txt. check.py runs all 59 modules in a fresh directory. The 183 audited declarations report only standard Lean foundations. Four executable smoke modules are separate. This verification does not import the C++ computations as theorems.

## How to audit the calculations

* shapes.cpp creates the recurrence shared with the earlier search. The mixed_raw program changes its representation. The script confirms the final index and the hashes of the circuit and decision diagrams. The mixed_cost and diagram14 programs compare exact node keys. Hash collisions never establish equality.
* The first two table columns in the paper count triples. The executable also reports numbers of distinct supports and overlap masks. A repeated request for the same third support and overlap is tested with the largest budget. The price computation tries every possible external neighborhood up to that budget.
* For the first side in the mixed search the total edge caps are 45, 55 and 48 for support sizes 10, 11 and 12. The last cap follows from the two cliques and the allowed cross edges. For an overlap of two sites in the 12 versus 12 case the cheaper side has at most one neighbor. For three through five sites the caps are at most 45, 38 and 31. The second side uses the analogous cap calculated from the requests. When the second support exceeds fourteen sites the intermediate clique filter is skipped. The exact price test still runs.
* Price per contact and price per edge are different. A set of h common sites with at most d outside neighbors has at most h(h−1)/2 + hd edges charged to it across both colors. The internal edges are counted only once. Shared.lean proves the bound from edge containment and disjointness. The finite prices in mixedRemainder are explicit inputs. In its last two rows the common budget is at most three.
* For right-only pairs the implementation extracts mandatory edges by testing removal from a single minimum trace. Trace simplification uses only the fact that a false alternative under a clique cannot become true when edges are removed. Equal ten-site supports cannot occur, since two graphs would need at least 50 distinct edges among 45. right_isolate.cpp visits accepting paths with skipped sites absent. Any feasible isolated clique contains such a path. Shrinking that clique can only help the other graphs.
* Third-support clique costs above the diagram cap are used only through lower bounds. For sizes above the precomputed range the lower estimate is 24. The first right-side relaxation has 19,090 triples and a maximum remaining third-edge budget of 45. The next step excludes forced edges and forbidden joins. For its 359 survivors we enumerate all eligible third supports. The two original supports always have at most 45 edges apiece. right_price.cpp therefore uses a cap of 45 for all three exact minimum computations.
* For the last equality case the complement of the triangle union can be padded to twelve. Splitting the symmetric difference of X and Z in right_twenty.cpp considers every admissible Y. The final mask ordering removes only the symmetry between X and Y.

## Limits of the evidence

The figures in Evidence61.txt are stage logs and reproducibility checks. Triangle.lean proves the equivalence of protocol existence and the four-graph condition from CliqueTable4, the explicit geometric bound on right supports of sizes through twelve. The numerical proof of that input, the subsequent enumerations, and the contact classification are external to Lean. The outer algorithm is separate from the fully formalized optimization algorithm described earlier in the manuscript. A failed search for witnesses outside the certified cases is never counted as an impossibility proof.
