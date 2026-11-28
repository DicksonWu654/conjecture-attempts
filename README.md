# Conjecture attempts

We attempted open conjectures from OEIS and Erdős Problems with gpt-6.2-sol and gpt-6.2-astra through Codex. Lean checks every proof. Separate review jobs checked the four complete claims against their sources and looked for prior work. The two partial claims received a separate audit of their statements, proof scope, and axioms during packaging.

| Item | Verdict | Result |
| --- | --- | --- |
| [A288260](A288260/) | New proof found in this project | Both substitution lengths satisfy the OEIS recurrence. The literature search found no earlier proof of either identity. |
| [A366561](A366561/) | Routine | Oudra’s signed divisor sum holds on the published domain. The zero biconditional fails at `(4, 2)`. |
| [A291561](A291561/) | Routine | Scheuerle’s closed form follows by coefficient extraction. Sequence Machine reports an equivalent formula from 2022 without a proof. |
| [A074882](A074882/) | Already known | Formalizes the strict inequality from the 2018 USA IMO Team Selection Test. |
| [A004290](A004290/) | Partial | Strict record inequality for every admissible input at `k = 0, 1, 2`, the linear range, and several infinite families. Every prime power in range is excluded as a tie. |
| [Erdős #677](Erdos677/) | Partial | Two disjoint length-five blocks have distinct LCMs when the earlier block contains a prime power. |
| [A071524](searches/) | Null search | Matrix sizes 29–16,384 inclusive. |
| [A067599](searches/) | Null search | Integers 2–100,000,000 by direct sweep and 100,000,001–9,999,999,999,999,999,999 by constrained tuples, inclusive. |
| [A100474](searches/) | Null search | Computed indices 2–1,000 and tested 3–1,000 for primality. |
| [A108301](searches/) | Null search | Fermat indices 28–31 inclusive. Index 27 was used for calibration. |
| [A004290](searches/) | Null search | Exhaustive for `1 ≤ k ≤ 6` and `0 ≤ n ≤ 10^k − 2`. The larger-repunit search covered `2 ≤ q ≤ 10,000`, `7 ≤ t ≤ 72`, and the factors described in the search notes. A separate long-division screen covered every `2 ≤ q ≤ 10,000,000` coprime to 10. |

## Method

The proof jobs read the source statements, developed arguments, and formalized them in Lean. The review jobs checked statement fidelity, inspected proof assumptions, and searched for antecedents. The finite searches used exact arithmetic or compositeness witnesses. Their verdicts apply to the recorded ranges.

Each proof project pins Lean and Mathlib. `Challenge.lean` is Palomar’s statement file. It contains the deliberate theorem placeholders used by Comparator. `Solution.lean` and its supporting modules contain checked proofs. Comparator checks that the Solution proves the Challenge statements using only Lean’s standard axioms.

## Reproduce

Install [elan](https://github.com/leanprover/elan). From a clone, build any project by changing to its directory and running these commands.

```sh
lake exe cache get
lake build
```

On Linux with Bubblewrap and Python 3 installed, run the bundled Comparator and its independent kernels from the repository root.

```sh
./scripts/verify-comparator.sh A288260
```

Set `MATHLIB_CACHE_DIR` to one absolute directory to share the downloaded Mathlib cache across projects. [Search programs and commands](searches/README.md)
