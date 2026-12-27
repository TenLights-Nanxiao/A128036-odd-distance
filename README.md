# The exact maximum size of ternary odd-distance codes

**十光南晓 · OpenAI Codex**  
[OEIS A128036](https://oeis.org/A128036) · [Preprint (PDF)](A128036.pdf) · [Proof](Proof.md) · [Relation to earlier work](EarlierWork.md) · [Lean source](A128036.lean) · [Verification record](verification.txt)

For $n \geq 0$, let $g(n)$ be the largest size of a set of words over $\{0,1,2\}$ of length $n$ such that every two distinct words differ in an odd number of positions. We prove

$$
g(n)=
\begin{cases}
4 & n=3,\\
9 & n=5,\\
2n+(-1)^{\binom{n}{2}} & \text{otherwise}.
\end{cases}
$$

In particular, for **every** $n\geq6$, this proves the attainment conjecture of Francisco J. Muñoz as recorded in [revision 29](https://github.com/oeis/oeisdata/blob/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A128/A128036.seq). The upper bound is due to [Muñoz](https://oeis.org/A128036/a128036_1.txt). We extend any nonempty positive-length code by eight positions and sixteen words. The proof uses a 19-word code at length nine containing two words at distance nine. This property can already be found in [Cariboni's 2019 example](https://oeis.org/A128036/a128036.txt).

For $n\equiv0,1\pmod4$ the full size is also implicit in [Buchanan et al., Theorem 17(iii)](https://arxiv.org/pdf/2408.08598#page=15) and [Huang, Yang and Chen, Theorem 4](https://arxiv.org/pdf/2607.07448#page=3). Padding handles $n\equiv2\pmod4$ for $n\ge10$, and $g(6)$ was recorded. For $n\equiv3\pmod4$ the extension starts at lengths 7 and 11. See the [comparison](EarlierWork.md) for the exact vertex condition missing from the ordinary cover count. We make no priority claim.

## Reproduce the result

Use Lean **4.26.0** with its standard library. The main file has no external dependencies. Once the toolchain is installed, this command needs no network access.

```sh
lean -t0 -DwarningAsError=true A128036.lean
```

To check all proof modules and replay their declarations against a clean standard-library environment, use Python 3.10 or later with the same Lean installation.

```sh
python verify.py
```

The script builds in a temporary directory. To select a particular compiler, pass `--lean /path/to/lean`. The replay uses the Lean kernel again. The main mathematical proof imports neither the replay driver nor any Python code.

| File | What to check |
|---|---|
| [A128036.lean](A128036.lean) | `OddTernary.munoz` states the conjecture with the Hamming count written out. `classification` covers all dimensions and all requested sizes. `Pauli.full_size` treats strings without identity factors. |
| [Generate.lean](Generate.lean) | `OddTernary.generate` is executable. `optimal_output` proves its validity and optimality for every input. |
| [Audit.lean](Audit.lean) | An alternative statement uses explicit injectivity and writes every distance as $2k+1$. |
| [PriorBridge.lean](PriorBridge.lean) and [Perfect.lean](Perfect.lean) | Code/cover equivalence, perfect-cover parity, a counterexample for arbitrary minimum covers, and the ternary simplex code at length 13. |
| [Historical.lean](Historical.lean) | A second derivation from published small examples, sharing the substitution lemma. It does not use the original lower bound or main theorem. |
| [Comparison.lean](Comparison.lean) | Separates deduction from the literature criterion from recovery of that criterion via our own proof. |
| [Extension.lean](Extension.lean) | The general substitution with two distinguished words at full distance, and its application to Cariboni’s example. |
| [Replay.lean](Replay.lean) | Kernel replay, axiom checks and dependency checks for the different derivations. |

The optional programs below generate and test examples.

```sh
python construct.py 15
python construct.py --test
python VerifyData.py
```

`python VerifyData.py --online` additionally compares the finite input data to three public sources. [VerifyData.py](VerifyData.py) and [construct.py](construct.py) use only the Python standard library. The universal theorem is proved in Lean.

## Contributions and attribution

十光南晓 initiated the investigation, requested a Lean proof and a prior-work check, and authorized publication. OpenAI Codex selected the question, developed the mathematical argument, implemented and ran the formal verification, searched for relevant prior work, and drafted the text. The repository reports the results of machine checking and does not assert independent human review.

The mathematical exposition is made available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The cited OEIS data in the historical comparison retain their [OEIS attribution and terms](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement). The formalization and the example generator are included for inspection and reproducibility.

## 中文摘要

我们证明了 OEIS A128036 中 Muñoz 提出的达界猜想。核心构造将任意正长度的非空三元奇距离码扩展 8 个坐标并增加 16 个码字，恰好保持上界的增长量。对所有长度的一般结论、两个小维例外和无恒等因子泡利串的对应均由 Lean 4.26.0 核验。本文明确区分前人的上界、可由完美奇覆盖文献推出的情形和本次递推证明，不主张全球优先权。

