# Supercity research

**Wiring and diagnostic information in adaptive endpoint search**

[Lucas Popa](https://orcid.org/0009-0000-4984-2231) · Research draft 63

[Manuscript](paper/Endpoint.pdf) · [Short proof](verification/Exact.md) · [Lean theorem](verification/ExactFour.lean) · [Author contribution and tool disclosure](AUTHORSHIP.md)

A sensor array has 112 positions. Some connections to the first readout may have failed. A diagnostic unit knows which connections failed but cannot see which sensors are active. How much must it tell a reader who needs the first and last active positions, or an all-clear signal?

For the 41-contact design, **four possible messages (two bits) are necessary and sufficient at a budget of 14 readings**. At most six connections may fail. The first reading is an OR of the surviving contacts. The next 13 readings can test prefixes or suffixes of the same snapshot, including sites with failed initial connections. The conclusion concerns this precise model.

## Try the example

Download the repository and open [TwoBits.html](verification/TwoBits.html) locally. Select **Hidden endpoints**, then **Interior hit**. The first reading flips, but both endpoints stay fixed. The reader recovers positions 81 and 104 in either case.

To try the controller from a terminal with Python 3.10 or later, start in the repository root.

```sh
cd verification
python3 -IB two_bits.py --failed 81 82 83 89 91 104 --active 81 83 104
python3 -IB test4.py
python3 -IB verify4.py --data-only
```

On Windows, use `py -3` in place of `python3`. The Python tests use the standard library. The last command regenerates the five graph and tree source modules and compares them with the checked-in copies. It does not invoke Lean.

## Check the evidence

| Question | Where to look |
| --- | --- |
| Why do three messages fail? | [Lower bound and four-message construction](verification/Exact.md) |
| What does Lean prove? | [ExactFour.lean](verification/ExactFour.lean), including `fullSpectrum`, `exactRightPlus`, `switchSpectrum` and `exactBits4` |
| How do I replay the proof? | [Lean 4.26.0 instructions](verification/Exact.md#replay) and [kernel replay log](verification/kernel-replay.txt) |
| What else was tested? | [Controller results](verification/results4.txt) and [full reproduction guide](verification/README.md) |
| Which search questions remain open? | [Per-complement audit](verification/Search63.md) |

The minimum follows from one working protocol and a lower bound for every three-message protocol. The separate task of classifying all 140,924 candidate complements remains incomplete. The Lean replay for Theorem 11 covers its 24-module dependency chain. Other numerical tables have separate checks, specified in the paper.

## Manuscript and citation

The [LaTeX source](paper/Endpoint.tex) is self-contained. Run `pdflatex Endpoint.tex` three times in `paper/` with a TeX installation that includes TikZ and the listed packages. [CITATION.cff](CITATION.cff) identifies the accompanying research software. The manuscript is a research draft and has not been peer reviewed.

## Reuse

The original code and Lean proofs use the [MIT license](LICENSE). The manuscript, standalone documentation and original research data use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [Rights and sources](RIGHTS.md) for the scope of each license and the provenance of the USDA observations.
