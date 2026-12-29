# Five reports on 25 contacts

Open **Bank25.html** in a browser. It works offline. Choose **Gate misses** and then **Interior hit**. The two examples have the same failed contacts and the same extreme active sites, 14 and 106. Activating site 92 changes the gate answer. The reader uses 14 readings for the first input and 13 for the second.

## What the design saves

Of the original 41 contacts, only 25 participate in the first reading. The other 16 can be omitted from that gate. All 112 positions must still support accurate prefix and suffix scans. Failures are fixed for one search and affect only the initial gate. The encoder sees which contacts failed, with no access to the active sites. The reader receives a three-bit report, the initial OR and the answers to its own one-ended queries.

For five simple reports, each declaring that a named group has zero or at most one failures, Theorem 15 requires 29 contacts if the decoder works from the promise alone. This design uses four fewer. It makes more detailed statements about which pairs of contacts cannot both have failed. Proposition 6 proves that 25 is optimal among the specified designs with two disjoint right ten-sets and three secondary reports with private left singleton lists. Its 25-contact count is an upper bound for unrestricted wiring. On this particular installation the alphabet minimum is exactly five, using the separate computer-assisted lower bound. The 41-contact and 25-contact installations have different numbers of right contacts. The full bank has an exact four-message solution in Exact.md.

## Run and inspect

With Python 3.10 or newer in the extracted folder, use

    python -IB bank25.py
    python -IB test25.py

The first command prints an example. The second checks all 340,400 ways to select one obstruction per word, all 245,506 fault sets of size up to six and separately 47,834 combinations of word, initial bit and possible output. It checks a superset of the cases the particular encoder can send. The gate answer can depend on interior sites. Once it is fixed, a prefix OR depends only on the left endpoint and a suffix OR only on the right endpoint. Hence there is no need to enumerate every subset of the 112 positions.

* **fixture25.py** names the wiring and five report conditions using one-based sites. Each singleton must work. At least one contact in each listed pair must work.
* **bank25.py** provides encode(faults), controller(word, initial, scan) and simulate(failures, active). The callback scan(i, j) uses a closed interval with i equal to 1 or j equal to 112. Report numbers 0 through 4 map to 000 through 100. The encoder tests reports 3, 4, 0, 1, 2 in that order.
* **patch25.json** stores the five miss trees. The original hit tree is read from reserve.json by switch.py.
* **build25.py** rebuilds Bank25.html. With Node.js available, run node test25.js to check the actual embedded script and example buttons using a minimal DOM.
* **make25.py** regenerates patch25.json on standard output. **emit25.py** emits the full Lean tree source. Redirect these to fresh files for comparison. The Lean modules use zero-based sites.
* **Patch25Trees.lean** and **Patch25.lean** in the proof package cover the five trees and failure coverage. The proof of necessity on this installation uses external finite computations. The code is a simulation and provides no energy, hardware area, timing or physically measured reliability result.

