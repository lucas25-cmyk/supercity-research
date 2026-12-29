> Historical proof stage. The open cases, counts and formal verification record are superseded by [Window.md](Window.md).

# Where the fourth word can hide

**Revision 61 update.** The calculations below are the earlier stages. Theorem 14 eliminates all mixed cases. Proposition 5 leaves only right-hand triangles of union size 20 to 22. For smaller designs, Theorem 15 also establishes an exact five-message bound on a family of 322,653,458 inventories. See Revision61.md for the full reduction, assumptions, and reproduction driver.

The reader has no access to the failed-contact list, the live mask, a timer that can encode side information, or any data other than the specified responses and word. Contact failures only affect the mandatory initial gate. All figures below use 112 sites, installed contacts 1 through 9 and 81 through 112, and at most six failures. The physical gate uses every surviving contact.

## Results and scope

| Maximum total readings | Diagnostic alphabet | Fixed-length bits |
|---|---|---|
| 13 | 4,496,388 exactly | 23 |
| 14, unrestricted | 4 or 5 | 2 or 3 |
| 14, at least one word identifies a particular live contact | 5 exactly | 3 |
| 14, each word certifies zero or at most one failure on a named set, reader works from this promise alone | 5 exactly | 3 |
| 15 | 1 exactly | 0 |

A larger hitting set of failed contacts makes a word harder to use. A diagnostic word can be represented by the single contacts that cannot fail, and the pairs that cannot fail together even though each can fail on its own. Any failure set avoiding those forbidden sets can be included in the class without creating a new miss output. The hit tree already works on the whole inventory. This closure uses arbitrary gapped supports and accurate later tests.

The minimum number of sites in a choice of one forbidden set per word must exceed six. At four words the resulting compatibility restriction is particularly severe. The remaining open question has the following finite test, proved in Proposition 4.

1. Choose four simple graphs on the 41 installed contacts. The edge sets are nonempty and disjoint, and no site occurs in three graphs.
2. One graph's support is disjoint from the other three. The remaining three supports meet pairwise. No edge of one color joins vertices incident to two different other colors.
3. For each graph form the full triangular endpoint grid plus emptiness and discard just the edges of that graph. All four grids must be searchable in 13 prefix or suffix cuts.

Any witness above is directly usable. Send the index of a graph on which the failed contacts are independent. Such an index always exists by step 2 and the disjoint edges in step 1. A miss has no deleted endpoint pair. The full hit decoder still works.

## Why the intersection case matters

The example in challenge.py has four edge lists on eleven abstract vertices. Every choice costs at least seven vertices and the supports form a triangle plus an isolate. It refutes the shortcut that the intersection structure by itself forces three disjoint supports. It fails the search test because even the nonempty triangle requires at least 24 deletions at depth 13, verified by two packing implementations. The example can be embedded in any eleven installed contacts.

I also tried a constructive search. With an isolated ten-site group fixed on the right, I varied the three remaining right-side deletion graphs, minimizing conflicts in a circuit that retained witnesses requiring at most 46 deleted labels apiece. I also attempted a stronger cost-weighted diagram. It reached the working memory limit before producing a certificate. For the constructive search I tried 201 choices including the interval 96–105. The heuristic found no valid solution. It omits left contacts, many isolated sets and larger edge lists. Its failure contributes no lower bound. No heuristic output is used as a proof.

## Reproduce the finite calculation

Run in a working copy on a 64-bit Linux system with Python 3.10 or later and GNU C++17. Use a binary-safe shell for redirection. The circuit is plain integer text and is about 351 MiB. The two large programs can be run sequentially to limit memory use. Allow several GiB of RAM and several minutes. The files below are outputs in the working directory.

    g++ -std=c++17 -O3 -Wall -Wextra -Werror shapes.cpp -o shapes
    g++ -std=c++17 -O3 -Wall -Wextra -Werror support.cpp -o support
    ./shapes > circuit
    ./support < circuit > diagram
    python3 -IB support_check.py < diagram
    python3 -IB challenge.py diagram
    python3 -IB test_advice.py --all-words

Compare with support.txt, challenge.txt and advice-tests.txt. The alphabet proof only uses weights at most twelve, so assignments above twelve in the diagram are unspecified. The first program uses nonnegative half-open rectangles in both coordinates and emits the number of nodes and root followed by one triple per node. IDs zero and one are constants. Other triples encode a variable by its physical endpoints or an AND or OR by its two children. The second program replaces each input by the conjunction of endpoint support bits with all left contacts granted. Its output starts with the root number, followed by rows giving a physical variable and two children. The two terminal rows are ignored. A high edge sets the support bit. The final Python program checks variable order and minimizes the number of selected sites through site 105 under a bound on the number selected in the 32-site block.

The calculation proves that three disjoint right supports cannot each supply a searchable grid, even after separately giving each all nine left sites. Otherwise the smallest right support has at most ten members. All three need at least ten and the largest thus has at most twelve. The possible size triples would need 30, 29, 26 or 28 distinct sites among just 25. Support constraints alone say less about three intersecting graphs, which is why the proof stops at the characterization in Proposition 4.

The positive side is independently testable without the large diagram. Run python3 -IB challenge.py to check all six-failure cases, all three new-protocol miss witnesses and the abstract overlap criterion. The last four checks in challenge.txt require the optional diagram argument. Generate the two group trees with python3 -IB make_groups.py and compare its standard output with groups.json. The full hit decoder remains in reserve.json.

## Trust boundary

Lean checks the switching theorem at every dyadic scale, including the universal more-than-3r word lower bound used here. The finer finite tables are computer-assisted mathematical proofs using the accompanying C++ and Python, outside the Lean kernel. The abstract graph tests cover all 1,657 endpoint identifications of four non-loop edges up to vertex names. Exactly 25 have union size at least seven. The checks also include direct enumeration of all choices in 20,000 seeded systems. This tests the graph criterion independently of the geometric obstruction. It cannot certify nonexistence of a triangle passing the geometric test.


## The exact exchange in Theorem 12

For each message exclude some endpoint pairs. A right edge excludes a pair with both ends among sites 81 through 112. A cross edge excludes a left-right pair. Holding the follow-up budget at 13, the best attainable counts for one graph are as follows.

| Maximum right edges | Minimum cross edges |
|---|---|
| 0 or 1 | 108 |
| 2 through 7 | 68 |
| 8 through 23 | 34 |
| 24 or more | 0 |

All these minima are attained without deleting any left-left pair. The lower bounds permit every left-left deletion. This is an optimization over placements. A poor placement with the same counts can fail. At 17 right contacts, take all pairs from 1, 2, 7, 8 to 81 through 97, plus (95, 96) and (96, 97). Deleting just one right pair cannot work on that support, even when all nine left contacts and all their mutual edges are allowed.

For every accepting proof in the rectangle circuit, conjunctions combine disjoint label sets. This includes the two running states at depth zero. Constant true has an empty proof. The min-plus table in frontier.cpp saturates at 109 because a witness at 108 exists. For the second calculation, crossing.cpp computes the Boolean function of enabled right ends of cross edges. Its equality checks against the 17- and 18-contact thresholds compare canonical nodes, with no cardinality truncation. They cover every one of the 2^32 assignments. test_trade.py reconstructs each of the four positive trees and checks every answer transcript. Restoring one deleted pair collides in that particular tree. The circuit lower bound is what rules out a better tree.

From the directory used above, after generating circuit and diagram, run

    g++ -std=c++17 -O3 -Wall -Wextra -Werror crossing.cpp -o crossing
    g++ -std=c++17 -O3 -Wall -Wextra -Werror frontier.cpp -o frontier
    ./crossing < circuit
    ./frontier < circuit
    python3 -IB test_trade.py
    python3 -IB make_fourteen.py > regenerated.lean
    cmp regenerated.lean FourteenTrees.lean

The expected outputs are crossing.txt, frontier.txt and trade.txt. Both C++ passes use the same geometric recurrence. They check different consequences and do not independently verify the construction of the circuit.

## Residual search after Corollary 6

Write A for the isolated right clique. Choose two feasible edge-disjoint right-only graphs B and C disjoint from A. Their vertex supports must intersect in a nonempty H. Form N by adding every neighbor of H in either graph. The largest admissible last graph uses the nine left contacts and all right sites outside A and N. Remove edges already used and edges joining the two earlier supports. The last graph must pass the same exact miss-tree test.

* If its right edges alone suffice, restrict it to the right. Three triangle supports need a union of at least 19 right sites. Thus the isolated clique can be restricted to 10 through 13 sites.
* Otherwise at least 17 right sites must occur on cross edges. The sum of the sizes of A and N is at most 15. In this case A has 10 through 12 sites and H has at most five. There is no license to impose this extra bound on an entirely right-only solution.

Forbidden.lean gives an exact equivalence for all message counts given a common hit tree. It permits empty obstructions for unused words. Five.lean establishes the five-word protocol at the stated bank. The counting lemmas in Concentration.lean use the geometric implications as hypotheses. None of these formal results decides whether the common-reader predicate holds at four.

## A further rejection in the mixed case

If the isolated clique and one of the two right-only triangle graphs both have ten vertices, the mixed case fails. Run the following after generating the circuit and support diagram.

    g++ -std=c++17 -O3 -Wall -Wextra -Werror tens.cpp -o tens
    ./tens diagram < circuit

Compare with tens.txt. The program iterates 27,648 disjoint ordered pairs, including every possible two ten-site supports. The first neighborhood calculation retains 206,798 triples. An enlarged second support is allowed to contain every right contact outside the isolated and first supports, plus their specified triangle overlap. No triple works even when both graphs are allowed the same internal edges in the overlap. This is a rejection of a relaxed condition. Revision61.md continues from here.

## A second rejection in the mixed case

The two right-only triangle supports cannot meet at a single contact if the last graph requires the left bank. After excluding the two-ten case, a single shared contact forces the support sizes 10, 11 and 12, allowing one harmless extra site when needed. The eleven-site family must include enlargements of ten-site supports to account for skipped variables in the decision diagram. Compile beside tens.cpp and compare with single.txt.

    g++ -std=c++17 -O3 -Wall -Wextra -Werror single.cpp -o single
    ./single diagram < circuit

At this intermediate stage the two checks leave the entirely right-only case and mixed configurations with two through five shared sites subject to the earlier neighborhood bounds. Neither search returns a verdict on these remaining configurations.

## Challenge the conclusion

Run `python -IB check_four.py --test` to exercise two negative controls. To test a positive proposal, give the same command a JSON file in place of `--test`. The file is a list of four edge lists, each edge being two distinct one-based site numbers. At most six failures must be unable to block all four lists. The program checks the local intersection restrictions and independently reconstructs a miss tree per word. The common full hit tree is already verified. The checker accepts arbitrary orderings of the four graphs. It is a verifier for proposed witnesses. No positive input is included.

An exploratory SAT run on a single fixed right-only isolated support (mask 16517296 with low bit at site 81) reached 40,000 conflicts with an unknown result. Timeouts supply no lower bound. Only the reproducible checks described above support the paper's finite claims.
