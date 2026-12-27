# Odd distances in the ternary cube
## An eight-coordinate extension and the role of earlier odd-cover results

十光南晓 and OpenAI Codex, 27 December 2026. See the [contribution statement](README.md). No claim of priority is made.

Write $g(n)$ for the maximum size of a set of ternary words of length $n$ whose distinct pairs have odd Hamming distance. This is the triangle XOR-power clique number studied by [Alon and Lubetzky, 2007](https://doi.org/10.1007/s00493-007-0042-5). In [OEIS A128036, revision 29](https://raw.githubusercontent.com/oeis/oeisdata/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A128/A128036.seq), Francisco J. Muñoz conjectured equality in [his upper bound](https://oeis.org/A128036/a128036_1.txt) for all $n\ge6$.

**Theorem.** For every $n\ge6$,
$$
g(n)=U(n)=2n+(-1)^{\binom n2}.
$$

### The extension

Suppose an odd-distance code $D$ of odd length $r$ contains a pair of words at distance $r$. Independently permute the alphabet in each position so the two words become $1^r$ and $2^r$. Remove them and call the remaining code $B$. Every $b\in B$ contains an even number of ones and an even number of twos, by oddness of its distances to the removed words. Consequently
$$
d(b,c^r)\equiv [c\ne0]\pmod2
\quad(c\in\{0,1,2\}).
$$

Take a nonempty code of length $n\ge1$ with the same odd-distance property. Relabel the first position so a distinguished row is $0t$. Replace that row by the rows $bt$ with $b\in B$, and every other row $cy$ by $c^ry$. Within the first group the old suffix is common. Within the second group an odd repetition preserves all distance parities. Between the groups the displayed congruence gives precisely the parity of the original distance to $0t$. All rows remain distinct. The new code has length $n+r-1$ and its size has increased by $|D|-3$.

The [2019 code of Fausto A. C. Cariboni](https://oeis.org/A128036/a128036.txt) has 19 rows at length 9. Its fourth and thirteenth rows, 000001012 and 121210201, differ everywhere. Thus
$$
g(n+8)\ge g(n)+16.
$$
Since $U(n+8)=U(n)+16$, it suffices to cover eight consecutive lengths. For $6\le n\le8$ use the [OEIS examples](https://oeis.org/A128036), with the entries at 7 and 8 credited to Bert Dobbelaere. Use Cariboni's data for 9, pad a constant coordinate for 10, and use [Muñoz's two sets](https://oeis.org/A128036/a128036_1.txt) for 11 and 12. For 13 take the classical [ternary simplex code](https://errorcorrectionzoo.org/c/q-ary_simplex). Evaluate the 27 linear forms on one representative of each projective point in $\mathrm{PG}(2,3)$. A nonzero difference vanishes on exactly four of the thirteen points, hence every distance equals nine. This proves the lower bound at all lengths in the theorem. The upper bound is due to Muñoz.

For comparison, the [inequality derived from (6) by Alon and Lubetzky](https://www.cs.tau.ac.il/~nogaa/PDFS/xor4.pdf#page=12) is $g(m+n+1)\ge g(m)+g(n)-2$. Inserting a length-nine code of size 19 there increases the length by ten and the guaranteed cardinality by seventeen. Their [manuscript, p. 16](https://www.cs.tau.ac.il/~nogaa/PDFS/xor4.pdf#page=16) also reports the existence of a 19-clique at length nine.

### Prior consequences of perfect odd covers

Record each biclique by a column with entries 0 for absent, 1 for the left part, and 2 for the right part. Write $r_i$ for the number of nonzero entries in row $i$, and $b_{ij}$ for the number of columns separating rows $i,j$ into opposite nonzero parts. A one-column check gives
$$
d(i,j)\equiv r_i+r_j+b_{ij}\pmod2.
$$
Normalizing one word to zero and then deleting it, or conversely adjoining a zero word, shows that $m+1$ words at length $n$ are possible exactly when there is an $m$-row, $n$-column table with all $r_i$ odd and all $b_{ij}$ odd for $i\ne j$. In general a column may have an empty side. In the perfect case $m=2n$ both sides of each column must be nonempty.

[Buchanan et al., Theorem 17(iii)](https://arxiv.org/pdf/2408.08598#page=15) prove that perfect odd covers of $K_{2n}$ automatically have odd vertex incidence. [Huang, Yang and Chen, Theorem 4](https://arxiv.org/pdf/2607.07448#page=3) give the exact existence criterion for such covers. Their results therefore imply that, for $n\ge1$, a code of size $2n+1$ exists precisely for $n\equiv0,1\pmod4$ with $n\ne5$. This also settles the attainment question for full-support Pauli strings posed by [Sarkar and van den Berg, preprint p. 14](https://arxiv.org/pdf/1909.08123#page=14), since distinct letters in $\{X,Y,Z\}$ anticommute on one qubit. A constant coordinate gives the required lower bound for $n\equiv2\pmod4$, $n\ge10$. The case $n=6$ was already recorded.

For $n=4k+3$, $k\ge1$, the remaining question is whether $K_{8k+4}$ has an odd cover by $4k+3$ bicliques with odd incidence at every vertex, in the table notation above. The minimum number of bicliques in an ordinary odd cover, given by Huang, Yang and Chen in Theorem 5, does not by itself justify that extra condition. For example, take vertices $v_i,w_i$ with $0\le i<6$. Use six bicliques with left part $\{v_i,w_i\}$ and right part $\{v_j:j>i\}\cup\{w_j:j<i\}$, and a seventh separating all $v$ from all $w$. This specializes the method of [Buchanan et al., Theorems 7 and 11](https://arxiv.org/pdf/2408.08598#page=10) after removing the extra vertex. Every edge is covered oddly, but $v_0$ is in two columns and $v_1$ in three. The extension above establishes the required existence starting just from lengths 7 and 11 and the 2019 length-nine data.

### Verification and scope

The original `OddTernary.munoz` in [A128036.lean](A128036.lean) proves the conjecture with explicit cyclic examples. [Historical.lean](Historical.lean) proves it again from earlier finite data and the same substitution lemma, formalized at $r=9$. [Extension.lean](Extension.lean) proves the general substitution including normalization for arbitrary odd $r$ and specializes it to the 2019 example. [Perfect.lean](Perfect.lean) proves the perfect-cover equivalence directly. [Comparison.lean](Comparison.lean) separates the logical use of the literature criterion as a premise from its independent recovery using our original code theorem. The substantive comparison has no dependence on the recovery proof. See [kernel replay and dependency checks](verification.txt).

We found no earlier explicit proof covering every length in the conjecture in the public sources inspected. This is a bounded literature-search finding. A public date of disclosure, independent discovery, and priority for a Lean formalization are separate questions.
