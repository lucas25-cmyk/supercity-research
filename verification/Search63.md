# Per-complement audit

The exact minimum follows from the positive certificate and the general lower bound. No rejection in this file is needed for that proof. The stronger task of labeling every individual row of the earlier reduced index is unfinished. The itemized file is disposition63.tsv. A positive row means that this particular isolated support works. Exclusions use the earlier structural results, external numerical tables and the new C++ screens. These are computational conclusions, without an end-to-end Lean proof.

| Triangle size | Window size | Isolated tail | Input | Excluded by screens | Positive | Unclassified |
|---:|---:|---|---:|---:|---:|---:|
|21|14|105|13,956|13,956|0|0|
|21|15|105, 106|108,962|59,034|0|49,928|
|21|15|106, 107|7,130|7,130|0|0|
|21|15|107, 108|10,414|3,099|0|7,315|
|22|14|none|348|0|11|337|
|22|15|105|114|0|0|114|
| **Total** ||| **140,924** | **83,219** | **11** | **57,694** |

The ten additional examples use distinct isolated masks. Each was tested by recomputing all four label trees, checking every cut down to singleton leaves and checking the union condition. The first example is the one formalized in Lean. Extra still-incomplete search branches do not enter these counts. No extrapolation from samples was used.

## How a witness was found

For each row write W for the triangle sites in 81–104 and T for the sites available to the triangle in 105–112. Bit zero of a complement is contact 81. Before assigning tail sites, record each color's core size k and its private core count p. No vertex has three colors, so the three numbers k+p sum to twice the size of W. For a 22-site union with a 14-site window and all three k at least nine, they are 9, 9, 10. The two possibilities are core sizes 9, 9, 10 with no private core contacts and core sizes 9, 9, 9 with one private core contact. The solution uses the latter shape. Each of the first two cores divides into shares of four and five. A four-site intersection, including 83, gives the two distinct early edges.

For fixed supports form all allowed edges except those between the two shared groups in a color. In each graph choose a least-cost accepting tree of the rectangle circuit. If two witnesses demand the same edge, branch by forbidding it in either one. Any valid solution belongs to at least one branch. If no edge is repeated, the witnesses themselves suffice, with the clique on the isolated complement. The graph supports may shrink when only witness edges are taken. Check the resulting candidate afresh. The first successful support triple in decimal was 50628367, 205551631, 4031053568. Read with bit zero at 81. Its union has complement 12255472.

The archive includes the 240 intermediate triples from the first two four-million-record batches of this shape. With raw from reproduce63.sh, build search/multi.cpp with the same options as the other search programs. Run

    ./multi 61 4294967295 < "$src/search/trial240" > recovered.jsonl
    cmp recovered.jsonl "$src/alternatives.jsonl"

The search for positive examples need not be complete. The output is verified separately and the formal proof reads no circuit data.

## Negative screens at union size 21

The window bound supplies s ≥ 11 for every full support and k ≥ 9 in the window. Let q(s) = s(s−1)/2, let e be the number of required edges of a witness, and denote the three excesses s−11 by i,j,k′. With u the size of the union, the total slot budget is

    B = sum q(s) − q(sum s − u)
      = 99 − i − j − k′ − ij − ik′ − jk′        for u = 21.

Thus the three adjusted charges e + s − 11 sum to at most 99. The older bounds used here are at least 24 per graph, 25 at core size nine and 30 without either early edge. The support of size 11 at price 24 lies wholly in the window. See the window calculation in the manuscript for these external inputs.

At window size 14 the loads are 9,9,10. The two load-nine colors have no private core site. If either has size 11 its available slots are at most 55−4·5 = 35. If both cost more than 35 then both sizes are at least 12. The joint bound is then at most 96, forcing both prices to equal 36 and the third to equal 24, with sizes exactly 12,12,11. The third support has core size at most 10, contradicting the price-24 condition. A pivot with cost at most 35 therefore exists. The two shapes and the possible tail allocations leave 15,273 and 69,330 support triples. The second graph fails the original 19,955,399-node circuit on all 84,603 records. The pruned check agrees.

At window size 15, first use lower bounds for entire cliques. Minimize over tail subsets and downward over possible cores. In increasing order of adjusted lower bounds x,y,z, feasibility needs x ≤ 33 and x+2y ≤ 99. The third core avoids the intersection of the first two. This excludes 20,085 rows.

For the next stage the loads sum to 30. If all loads equal 10, a load-ten pivot has charge at most 33. Otherwise there is a load-nine color and another color of load at most 10. If the former has charge at most 40 use it. Otherwise its charge is at least 41, leaving at most 34 for the other after charging at least 24 for the third. This also works on the lower scores themselves. A load-nine pivot divides its core into shares 3+6 or 4+5. A load-ten pivot has one private site with shares 3+5 or 4+4, or no private site with shares 4+6 or 5+5. These follow from the two partner sizes being at least nine. Given the shares and core X, put D = W minus X. The other cores consist of their respective shares plus D with the opposite partner's private sites deleted. Enumerating the disjoint private subsets of D covers both partners. This excludes another 47,628 rows.

The quaternary diagrams give each window site one of four states, absent, private, shared with the first partner, or shared with the second. Between the last two states the same-color edge is prohibited. Tail sites are relaxed to absent or available. The min/sum circuit computes a lower bound on cost. Values over a cap are replaced by cap plus one when used as lower bounds. In the pivot enumeration a discarded branch is used only when the pivot threshold is no larger than the cap. Individual, two-color and total slot bounds are then checked on actual tail assignments. In the 106,107 block 1,550 masks reach this stage. All 187,527 resulting triples fail. A second order of graph checks without memoization leaves 33,313, then 10,536, then zero. No corresponding exhaustive claim is made for the two other nonempty window-15 blocks.

CoreLoad.lean, Pivot.lean and CostGate.lean check counting, charge arithmetic, core recovery, and pruning implications for abstract monotone witnesses. They do not check the conversion of a rectangle into a circuit, the numerical tables or the executable enumerators.

## Reproduction

Use bash reproduce63.sh --saved for a short run. This recomputes all 11 positive checks with GNU C++20 and Python, hashes the saved stages, and regenerates the full status table. It does not rerun the negative screens. For a longer run use bash reproduce63.sh on 64-bit x86 Linux with BMI2 and vector extensions, Python 3.10+ and GNU C++20. The script regenerates the diagrams and the negative filters. The recorded results are from staged runs with intermediate hashes, followed by a separate run of the saved-stage driver. The full script is an assembly of those stages. The earlier computational premises have separate drivers reproduce61.sh and reproduce62.sh.

The speed and down programs are optional exploration tools. The large unfinished searches do not enter the manuscript proof. The 22-site generator speed14 only covers the case where each window core has size at least nine. It cannot be used to infer absence of a witness with a shorter core.
