# The 25-contact result and the 24-contact exclusion

Proposition 6 concerns a specified class of reports. There are two disjoint blocks of ten right contacts each. A primary report for each block has a nonempty list of forbidden pairs inside that block. There are three more reports, each naming a nonempty set of left sites guaranteed live. The three sets are disjoint. Each of those reports can exclude additional failed pairs within either right block. The decoder must work for every fault set allowed by its list. Allowing the encoder to exploit tighter classes than the published lists changes the question.

The 25-contact installation in Theorem 17 attains the bound. For the lower bound the only candidate with 24 contacts uses one, one and two guaranteed left sites. A candidate with three singleton sites can be enlarged by a fourth, preserving the local criterion. The resulting five miss problems have lengths 112, 112, 111, 111, 110. No pair is reusable by two reports. The argument is on page 27. The 24-contact exclusion is independent of whether the full bank admits four reports.

### Reproduction

Run the prerequisites in Four-words.md and Revision61.md. In the working directory printed by reproduce61.sh, use the path to the extracted source folder in this command.

    bash /path/to/extracted/folder/transfer.sh

The script uses a fresh temporary folder and takes raw and edges10 from the earlier run. Use a 64-bit little-endian Linux machine with a recent GNU C++17 compiler and Python 3.10 or later. The solver library used here was python-sat 1.9.dev28. AVX-512 was available. Keep assertions enabled. The computations were run in stages. The shell driver assembles the stages and verifies their intermediate hashes. Timing depends on the processor.

### What to verify

1. Compressed shapes use the same rectangle recurrence after deleting the guaranteed live contacts. All positions participating in secondary pairs are among the final 32 sites, so only those positions are variables. Renumber them 81 to 112 for all circuit lengths. The singleton sites need not form an interval.
2. The primary minima over disjoint ten-sets sum to at least 61. Either length-111 list costs at least eight. The 110-site problem costs at least two, including when emptiness is ignored. By edge disjointness, either length-111 list then uses at most 19 edges. Each primary can use at most 45.
3. The first price calculation has 13,824 support pairs as input. Remove edges forced in either primary, giving free slots for the other reports. Only 5,663 have a surviving length-111 circuit at the stated pruning level. The doubled price leaves 1,871. Avoiding each edge in one minimum witness in at least one copy leaves 1,082. All tests are necessary. Pruning by inside and outside cost never cuts a trace meeting the cap, although expensive combinations of surviving branches can remain.
4. The batch program evaluates presence masks in blocks of 512. It resolves constant gates, merges identical nodes by full keys and records a separate root index. Use a new assignment of edge variables for each copy. A true AND gate implies both children. A true OR gate implies at least one. Requiring the root suffices for this monotone circuit. Excluding edge reuse involves all pairs of reports.
5. The Boolean checks use four roots, two primary and two length-111. They grant the length-110 report its cheapest possible price and drop its tree. A contradictory formula rejects that candidate. A separate run used CaDiCaL 1.9.5. The included transfer_sat.py asks Glucose 4 for a contradiction proof and checks its unit propagation steps with MiniSat 2.2. Deletion requests can be ignored for this check. Auditing the solver proof for a formula does not check that the formula models the geometry. The support list, circuit reduction, arithmetic filters and code translation remain separate proof obligations.

These are computer-assisted lower bounds. They are outside the Lean theorems that prove the explicit trees and the encoder existence statements. No runtime or power saving is inferred from the wiring count.

