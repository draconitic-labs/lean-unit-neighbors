# Unit neighbors at every sufficiently large size

There is an $e>0$ such that for every sufficiently large integer $n$ there is a set of exactly $n$ points in the plane where **each point has at least $n^e$ neighbors at distance one**.

In [Erdős problem 92](https://www.erdosproblems.com/92), each center may use its own radius. Using radius one throughout gives $f(n)\ge n^e$ for all sufficiently large $n$. Consequently even an eventual upper bound with exponent tending to zero is impossible. This covers both the little-o formulation and the proposed $c/\log\log n$ exponent.

The main statements are in [Main.lean](Neighbors/Main.lean).

| Declaration in `Erdos92` | Conclusion |
| --- | --- |
| `all_sizes` | Exact cardinality and a uniform lower bound on the number of unit neighbors |
| `polynomial_lower_bound` | A positive power lower bound for $f$ |
| `erdos_92.variants.weak` | Negative answer to the subpolynomial bound |
| `erdos_92.variants.strong` | Negative answer to the logarithmic refinement |

## Controlling the gaps between sizes

The [unit distance theorem](https://arxiv.org/pdf/2605.20695#page=1) supplies a sequence of sets with many unit distances. Applying a minimum-degree argument directly to an arbitrarily spaced sequence would give witnesses at unbounded sizes. To reach **every** large size we go back inside the tower construction and control the spacing.

**Field degrees.** In the infinite pro-3 Galois group from the construction, start with the whole group. Below each open normal subgroup choose a proper open normal subgroup of least absolute index. Such subgroups exist by intersecting with open normal subgroups of arbitrarily large index. In the resulting finite 3-group the image of the original subgroup is nontrivial and normal. It contains a central subgroup of order three. If this central subgroup were proper in the image, its preimage would contradict minimality. The relative index is therefore exactly three.

[Steps.lean](Neighbors/Steps.lean) proves this argument for a general prime. [Fields.lean](Neighbors/Fields.lean) takes fixed fields. The resulting finite Galois layers have degrees $3^j$, with the same control on ramification and completely split primes. Applying the upstream finite-level construction gives constants $1<A<B$ and, for $k=3^j$, a set $P$ of size at most $A^k$ with at least $B^k/2$ unordered unit pairs.

**A dense subset.** For large $n$ pick $k=3^j$ with $A^{2k}\le n<A^{6k}$ and put

$$
e=\frac{\log(B/A)}{12\log A},\qquad x=n^e.
$$

Then $4x\le x^2\le(B/A)^k$ once $x\ge4$. Among the subsets $Q$ of $P$, maximize the number of ordered unit pairs minus $2x|Q|$. This quantity is positive on $P$, so the maximizer is nonempty. A vertex with fewer than $x$ unit neighbors could be removed to improve the objective. [Core.lean](Neighbors/Core.lean) proves the deletion identity and the maximizing argument.

**Exact size.** Write $m=|Q|$. A translated copy can add either $m$ or $m-1$ points. For the second choice align the lexicographically least point of the copy with the greatest point of the current set. Their intersection is exactly that point. Every old and new point keeps its own unit neighbors. For $m>1$, division of $n-m$ by $m-1$ gives $n-m=a(m-1)+b$ with $0\le b<m-1$. Since $n\ge m^2$, $a\ge b$. Use $a-b$ touching copies and $b$ disjoint copies. The singleton case uses disjoint copies. See [Padding.lean](Neighbors/Padding.lean) and [Scale.lean](Neighbors/Scale.lean).

[Transfer.lean](Neighbors/Transfer.lean) carries the result from the complex plane to the real Euclidean plane, excludes the center when counting neighbors and compares radius one with the maximum over all radii.

## Sources and scope

- The arithmetic and geometric inputs come from OpenAI’s counterexample to Erdős 90. Lake uses [plby/Erdos90 at 2062b0e](https://github.com/plby/Erdos90/tree/2062b0e6c9770c81e397bfe41148e90b92ca0567/src/submission) as an external dependency. See also [Alon et al., *Remarks on the disproof of the unit distance conjecture*](https://arxiv.org/abs/2605.20695).
- The plane definitions in [Transfer.lean](Neighbors/Transfer.lean) adapt [Formal Conjectures, problem 92](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/92.lean) under Apache 2.0.
- Earlier formalizations by [c0ldzy17](https://github.com/TheJustinSunPrize/awards/pull/665) and [zifanersuotang](https://github.com/TheJustinSunPrize/awards/pull/814) address the asymptotic negations using unit-distance constructions. The proofs here are separate. The exact layer construction, cardinality interpolation and uniform bound supply a stronger conclusion at each sufficiently large size.

## Checking the proof

Lean 4.30.0 and the dependency revisions are pinned. The first build compiles a large upstream library from source. Use the checked-in manifest.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit prints the dependencies on axioms for the main results and intermediate steps. The license in this repository applies to its local files. The dependencies remain under their respective terms.
