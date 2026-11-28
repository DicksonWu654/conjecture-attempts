# A288260 substitution lengths

Start with `00`. In each round, scan the current word from left to right. Replace each unconsumed `00` and each `1` by the strings in the table. Copy a zero that does not start a pair. For both rules the length after $n$ rounds is $a_n$, where $a_0,a_1,a_2,a_3=2,4,8,16$ and $a_{n+4}=2a_{n+3}+2a_{n+1}-3a_n$ for $n\ge0$. Lean states both equalities together. [A288260](https://oeis.org/A288260) · [A288257](https://oeis.org/A288257) · [A288466](https://oeis.org/A288466)

| Rule | Replace `00` with | Replace `1` with |
| --- | --- | --- |
| First | `0010` | `100` |
| Second | `0101` | `010` |

## Proof

A cut before a one cannot split a `00` token. The scan therefore acts on each block between such cuts separately. For the first rule, start at $S$. Its image starts with $S$, and every other image consists of gap blocks starting with a one.

| Block | Binary code | Block image |
| --- | --- | --- |
| $S$ | `00` | $SA$ |
| $A$ | `10` | $C$ |
| $B$ | `100` | $DA$ |
| $C$ | `1000` | $DB$ |
| $D$ | `10000` | $DCA$ |

For the second rule, a block word consists of a prefix $P$ or $Q$, a list of internal gaps $A,B,C$, and one final block $X,Y,Z$. The first round gives `0101`, coded as $PAX$.

| Block | Binary code | Block image |
| --- | --- | --- |
| $P$ | `0` | $Q$ |
| $Q$ | `00` | $PAA$ |
| $A$ | `10` | $C$ |
| $B$ | `100` | $BAA$ |
| $C$ | `1000` | $BAB$ |
| $X$ | `1` | $Y$ |
| $Y$ | `10` | $Z$ |
| $Z$ | `100` | $BAX$ |

Every scanned non-prefix block starts with a zero. The table moves that zero to the end of the preceding block’s output. The prefix gains a zero, each internal gap trades one leading zero for a trailing zero, and the final block drops its leading zero. Concatenation cancels all these boundary moves. The block images preserve the prefix, internal, and final roles.

For each table let $L_j(b)$ be the decoded length of block $b$ after $j$ block substitutions. Start with the code lengths and compute each next row by summing the entries for the letters in the block images. The resulting rows verify $L_4=2L_3+2L_1-3L_0$ on each block.

| Table and block order | $L_0$ | $L_1$ | $L_2$ | $L_3$ | $L_4$ |
| --- | --- | --- | --- | --- | --- |
| First, $S,A,B,C,D$ | 2, 2, 3, 4, 5 | 4, 4, 7, 8, 11 | 8, 8, 15, 18, 23 | 16, 18, 31, 38, 49 | 34, 38, 67, 80, 105 |
| Second, $P,Q,A,B,C,X,Y,Z$ | 1, 2, 2, 3, 4, 1, 2, 3 | 2, 5, 4, 7, 8, 2, 3, 6 | 5, 10, 8, 15, 18, 3, 6, 13 | 10, 21, 18, 31, 38, 6, 13, 26 | 21, 46, 38, 67, 80, 13, 26, 55 |

Lengths add over letters. Apply the row identity to the block word after any number of rounds to obtain the recurrence. The $S$ column gives the first rule’s initial values. The $P,A,X$ columns give the second rule’s lengths $4,8,16,34$ after rounds 1–4. Its starting length is 2 and $34=2\cdot16+2\cdot4-3\cdot2$. Both sequences now have the asserted initial values and recurrence.

## Prior work

The separate review found no public proof of these exact identities in the OEIS histories, companion entries, or targeted literature searches. Dekking gave an analogous recoding proof for a different rule in A288176. The contribution here is the finite recoding for the two stated rules, including the boundary correction for the second one. Priority beyond the sources searched remains open. [A288260 history](https://oeis.org/history?seq=A288260) · [Dekking’s A288176 proof](https://oeis.org/A288176) · [Dekking and Keane](https://arxiv.org/abs/2202.13548)

## Reproduce

```sh
cd A288260
lake exe cache get
lake build
```
