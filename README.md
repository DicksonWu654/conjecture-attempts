# Conjecture attempts

I pointed gpt-6.2-sol and gpt-6.2-astra (run through Codex) at small open conjectures from OEIS and Erdős Problems to see what they could actually settle. Lean checks the formal proofs in this repo. The Erdős #677 README also gives a paper argument using Dusart's prime bound. A separate review job then checked each complete claim against its source and searched for earlier work, and that search changed the verdicts: one "new" proof turned out to be a 2018 olympiad problem.

Short version: one complete result looks genuinely new (A288260), two are true but routine, one was already known, two are partial, and the searches found nothing in the ranges listed.

| Item | Verdict | Result |
| --- | --- | --- |
| [A288260](A288260/) | New proof found in this project | Both substitution lengths satisfy the OEIS recurrence. The literature search found no earlier proof of either identity. |
| [A366561](A366561/) | Routine | Oudra's signed divisor sum holds on the published domain. The zero biconditional fails at `(4, 2)`. |
| [A291561](A291561/) | Routine | Scheuerle's closed form follows by coefficient extraction. Sequence Machine reports an equivalent formula from 2022 without a proof. |
| [A074882](A074882/) | Already known | Formalizes the strict inequality from the 2018 USA IMO Team Selection Test. |
| [A004290](A004290/) | Partial | Strict record inequality for every admissible input at `k = 0, 1, 2`, the linear range, and several infinite families. Every prime power in range is excluded as a tie. |
| [Erdős #677](Erdos677/) | Partial | Lean excludes length-five collisions with a prime power times a cofactor at most eight in either block, and collisions with an earlier prime power or a doubled pair through length 1024. Beyond that, those witnessed collisions would require `396738 ≤ m < 729k`. Dusart's bound closes that range on paper. |
| [A071524](searches/) | Null search | Matrix sizes 29-16,384 inclusive. |
| [A067599](searches/) | Null search | Integers 2-100,000,000 by direct sweep and 100,000,001-9,999,999,999,999,999,999 by constrained tuples, inclusive. |
| [A100474](searches/) | Null search | Computed indices 2-1,000 and tested 3-1,000 for primality. |
| [A108301](searches/) | Null search | Fermat indices 28-31 inclusive. Index 27 was used for calibration. |
| [A004290](searches/) | Null search | Exhaustive for `1 ≤ k ≤ 6` and `0 ≤ n ≤ 10^k − 2`. The larger-repunit search covered `2 ≤ q ≤ 10,000`, `7 ≤ t ≤ 72`, and the factors described in the search notes. A separate long-division screen covered every `2 ≤ q ≤ 10,000,000` coprime to 10. |

A null search only covers its range. It doesn't settle the conjecture either way.

## How it was checked

The proof jobs read the source statements, worked out arguments, and formalized them in Lean. The review jobs checked that each Lean statement says what the source says, looked at the proof assumptions, and searched for prior work. The finite searches used exact arithmetic or compositeness witnesses.

Each proof project pins Lean and Mathlib and follows the Palomar layout. `Challenge.lean` holds the statement, with placeholder proofs that Comparator replaces. `Solution.lean` and its supporting modules hold the checked proofs. Comparator confirms the Solution proves the Challenge statements using only Lean's standard axioms (propext, Classical.choice, Quot.sound).

The review verdicts are agent reviews, not peer review. If you spot a mistake or an earlier proof I missed, please open an issue.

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
