# The exact maximum size of ternary odd-distance codes

**十光南晓 · OpenAI Codex** · 27 December 2026 · [Contributions and verification](README.md)

## Statement

Let $g(n)$ denote the largest number of words in $\{0,1,2\}^n$ such that every two distinct words differ in an odd number of positions. Write
$$U(n)=2n+(-1)^{\binom n2}.$$

**Theorem.** For every $n\ge0$,
$$
g(n)=
\begin{cases}
4 & n=3,\\
9 & n=5,\\
U(n) & \text{otherwise}.
\end{cases}
$$
Thus $g(n)=2n+1$ when $n\equiv 0,1\pmod 4$ and $g(n)=2n-1$ when $n\equiv 2,3\pmod 4$, subject to the two exceptions. Here $g(0)=1$ is the natural extension by the empty word.

Alon and Lubetzky [1] studied this parameter as the clique number of an XOR power of the triangle. The question of attaining $2n+1$ also appears for full-support Pauli strings [2]. Muñoz [3,4] gave the bound $U(n)$ and conjectured equality for every $n\ge6$. We prove this by a substitution that adds eight coordinates and sixteen words. The short upper-bound argument below follows [3] with pair elimination in place of complex numbers. See [the comparison with earlier work](EarlierWork.md) for the consequences of known perfect odd covers and a second derivation using previously published examples.

## A substitution

Let $D$ be an odd-distance code of odd length $r$ containing two words at distance $r$. Relabel symbols separately in each coordinate to make those words $1^r$ and $2^r$, and delete both, leaving $B$. Every $b\in B$ has an even number of ones and an even number of twos, since its distances from both deleted words were odd. Hence
$$d(b,c^r)\equiv [c\ne 0]\pmod 2\qquad(c=0,1,2).$$

In an odd-distance code $C$ of positive length $n$, distinguish a row and relabel the first coordinate so this row is $0t$. Replace it by all $bt$ for $b\in B$. Replace every other row $cy$ by $c^r y$. Inside the first group, distances come from $B$. Inside the second group, the first coordinate is repeated an odd number of times. Between the groups the displayed identity gives exactly the old distance parity. In particular no rows coincide. This proves
$$g(n+r-1)\ge g(n)+|D|-3.$$

Use $r=9$ with the 19-word code below. Its two distinguished words are 000011212 and 112120000, the latter a left rotation by four. The resulting 17-word block gives
$$g(n+8)\ge g(n)+16.$$
Since $U(n+8)=U(n)+16$, a single interval of eight initial lengths suffices. The Lean proof checks the normalized block directly. Its first word 001112120 begins with zero, so subsequent lifts need no further relabeling.

## Initial codes

In each line take the fixed words and all $k$ simultaneous left rotations of the representatives. Split each representative from the left into consecutive blocks of length $k$. Rotate all complete blocks by the same offset, leaving the incomplete suffix unchanged. For example, at length 13 take the zero word and two full cyclic orbits.

| n | k | fixed | representatives | size |
|---|---|---|---|---|
|6|5|000000|011221, 022112|11|
|7|3|0000000|0000121, 0000212, 0121110, 0212220|13|
|8|7|00000000, 11111110, 22222220|00011121, 00021112|17|
|9|9|000000000|000011212, 001020122|19|
|11|5|00000000000|00011001120, 00012200101, 01122221110, 02122201222|21|
|12|3|000000000000|000000001012, 000001012202, 000012110111, 001012102012, 022022020120, 022120202112, 022121210011, 112012102012|25|
|13|13|0000000000000|0000012202112, 0101121211222|27|

For length 10 append a constant coordinate to the length-9 code. Equivalently lift the length-2 code 00, 10, 20. All finite checks can be performed by comparing each pair of expanded rows. As a short separate check on length 13, the two self-orbit distance lists for offsets 1 through 6 and the cross-orbit list for offsets 0 through 12 are

    7, 9, 9, 11, 9, 9
    9, 7, 9, 11, 7, 9
    9, 9, 11, 9, 9, 9, 9, 11, 11, 9, 11, 5, 7

The weights against the zero word are 7 and 11. Together these checks prove attainment for $6\le n\le13$ and hence for every $n\ge6$.

## Upper bound

Identify the ternary letters with the nonzero points of $\mathbb F_2^2$. On $V=(\mathbb F_2^2)^n$, let $Q(x)$ be the parity of the number of nonzero cells, and let $B$ be the sum of the coordinate determinants over $\mathbb F_2$. The cell identity gives $Q(x+y)=Q(x)+Q(y)+B(x,y)$. On words, $B$ is Hamming distance modulo two and $Q=n\bmod 2$.

Suppose $2k$ rows have all distinct-pair values of $B$ equal to one and common $Q$-value $p$. Pick two of them $u,v$. Replace each remaining $x$ by $x+u+v$. This preserves the remaining pairings, places the new rows in the common perpendicular of $u,v$, and flips their common $Q$-value. The plane spanned by $u,v$ is nonsingular. The old span is the direct orthogonal sum of that plane and the new span, so induction gives $4^k$ vectors and $k\le n$.

Let $W(k,p)$ be the sum of $(-1)^{Q}$ over this span. The four plane elements have $Q$-values $0,p,p,1$. Therefore
$$W(0,p)=1,\qquad W(k+1,p)=2(-1)^p W(k,1-p).$$
If $k=n$, the span is all of $V$. The ambient sum factors as $(1-3)^n=(-2)^n$. The recurrence gives $W(n,n\bmod 2)=(-2)^n(-1)^{\binom n2}$, so equality of these two nonzero signed sums requires $n\equiv0,1\pmod4$. Taking even subsets of the original code excludes $2n+2$ rows in general and $2n$ rows in the other two residues. This yields $U(n)$.

## Small dimensions

The empty word, a one-coordinate ternary line in dimensions 1 and 2, and the nine words $(a,b,a+b,2a+b)$ over $\mathbb F_3$ in dimension 4 attain the bound. The last family has distance three since exactly one of the four linear forms vanishes at every nonzero difference. Appending a zero gives nine words in dimension 5. In dimension 3 take 000, 001, 112, 122.

To verify the two exceptional upper bounds, normalize an arbitrary pair by symbol permutations and a coordinate permutation to $0^n,1^t0^{n-t}$, where $t$ is odd. Take as candidates all ternary words at odd distances from both. They have the following sizes and certified clique bounds.

| n | t | candidates | maximum allowed additional rows |
|---|---|---|---|
|3|1|5|2|
|3|3|7|2|
|5|1|41|7|
|5|3|59|7|
|5|5|61|7|

For a bound $k$ on a list of candidates, accept if the list has at most $k$ entries. Otherwise choose the first candidate $x$. Prove the bound $k$ without $x$ and the bound $k-1$ on the remaining neighbors of $x$. A nonempty list with bound zero fails. The Lean checker proves soundness for arbitrary lists, including its conservative recursion cutoff, and evaluates all five cases by kernel reduction. This finishes the classification.

## Pauli interpretation

Map the three letters to $X,Y,Z$ without identity factors. Swapping two one-qubit factors contributes a minus sign precisely when they differ. Thus the corresponding tensor products anticommute precisely at odd Hamming distance. For positive $n$, the size $2n+1$ is possible exactly for $n=1,4$ and $n\ge8$ with $n\equiv0,1\pmod4$. This answers the final question on page 14 of [2]. This criterion also follows from the earlier perfect odd cover results after the translation proved in [Perfect.lean](Perfect.lean). The Lean development models the action on computational basis vectors with phase in $\mathbb Z/4\mathbb Z$ and proves the swap rule.

## Verification and scope

The file **A128036.lean** imports only Std. The theorem **OddTernary.munoz** uses a literal count of differing coordinates and gives an if-and-only-if bound for any requested size. **OddTernary.classification** covers all lengths. **OddTernary.Pauli.full_size** is the operator corollary. The finite designs and exceptional cases use kernel reduction. Neither the search for the designs nor the supplementary Python generator is a premise of the proof. **Generate.lean** provides the executable function **OddTernary.generate**, and **OddTernary.optimal_output** proves its validity and optimality for every input. **Audit.lean** separately restates the claim with explicit injectivity, a different counting operation, and an existential oddness witness. **Replay.lean** submits logical declarations to the same Lean kernel in a fresh environment. This second check uses the same kernel.

## References

1. N. Alon and E. Lubetzky, [Codes and Xor graph products](https://doi.org/10.1007/s00493-007-0042-5), Combinatorica 27 (2007), 13–33.
2. R. Sarkar and E. van den Berg, [On sets of commuting and anticommuting Paulis](https://arxiv.org/pdf/1909.08123#page=14), arXiv:1909.08123, p. 14.
3. F. J. Muñoz, [Upper bound and extremal examples for A128036](https://oeis.org/A128036/a128036_1.txt), December 16, 2026.
4. OEIS Foundation, [A128036](https://oeis.org/A128036), [archived revision 29](https://github.com/oeis/oeisdata/blob/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A128/A128036.seq), updated December 25, 2026. The sequence and its recorded earlier values are credited there. OEIS content is licensed [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
5. Z. Füredi, A. Imolay and Á. Schweitzer, [Clique Number of XOR-Powers of Kneser Graphs](https://doi.org/10.37236/14969), Electron. J. Combin. 33(2), #P2.47 (2026). The parameter here is the special case $f_n(3,1)$.
