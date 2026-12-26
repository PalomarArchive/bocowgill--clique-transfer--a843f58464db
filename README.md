# Fixation transfer for regular clique networks

Take two finite connected undirected multigraphs on the same group labels.
The multigraph for each type specifies how often it can spread across each
group boundary. We construct two connected simple individual graphs of the
same degree, then prove an explicit bound between Moran fixation on those
graphs and a chain with one type per group. This is a draft Palomar package.

## Model and finite bound

Start with $r$ groups of $m$ individuals. Each edge copy between groups
prescribes an exchange of two within-group edges for two cross-group edges.
The exchange preserves degree $m-1$ at every vertex. The same construction
is applied separately for the mutant graph $A$ and the resident graph $B$.
At equal fitness the individual Moran process chooses a parent uniformly,
then chooses a neighbor uniformly in the parent's graph.

In the group chain, all members of a group have the same type. At each jump,
a group takes over a neighboring group of the opposite type. Each compatible
oriented edge copy has equal weight. The chain uses $A$ for mutant parents and
$B$ for resident parents. Denote its fixation probability by $p$, its expected
number of jumps to absorption by $T$, and its maximum $T$ by $M$.

Let $f_m(S)$ be the fixation probability from an individual mutant set $S$.
Write $x$ for its vector of mutant fractions and $P(x)$ for the mean of $p$
under independent group types with mutant probabilities $x$. If $d$ bounds
the edge multiplicities in both group graphs, the construction reserves
$K=2r^2d$ ports across the groups. Put $C=2K(M+2)$ and
$\varepsilon=C H_m/m$, where $H_m$ is the $m$th harmonic number. When
$\varepsilon\le 1$,

$$
  |f_m(S)-P(x)|\le\varepsilon(M+r),
  \qquad
  |m f_m(\{v\})-p(\{i\})|\le\varepsilon(T(\{i\})+1)
  \quad (v\text{ in group }i).
$$

The second inequality controls the relative scale of fixation from an
individual singleton. With $n=rm$ and $\rho_m$ the fixation probability for
a uniformly placed singleton, summing it yields

$$
  \left|n\rho_m-\sum_i p(\{i\})\right|
  \le \varepsilon\sum_i (T(\{i\})+1).
$$

For fixed group graphs this last error tends to zero with $m$. Strict
advantage over the normalized benchmark $1$ in both group-chain directions
therefore gives mutual invasion advantage on all sufficiently large graphs
in the family. The finite bound applies to the specific degree-preserving
construction. The convergence statement concerns fixation probabilities.

## Worked example

Take unit-weight stars on four labels, with center 0 for mutants and
center 1 for residents. The group chain has 16 configurations. Lean checks
the boundary values and harmonic equation by exact rational arithmetic.
For example, from mutant group 0 there are three gain edges and one
loss edge. The corresponding row of the certificate gives

$$
  p(\{0\})=\tfrac14\bigl[p(\{0,1\})+p(\{0,2\})+p(\{0,3\})+p(\varnothing)\bigr]
  =\tfrac14\frac{16+14+14+0}{28}=\frac{11}{28}.
$$

| Starting mutant group | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| Mutant star centered at 0 | $11/28$ | $4/28$ | $7/28$ | $7/28$ |
| Mutant star centered at 1 | $4/28$ | $11/28$ | $7/28$ | $7/28$ |

The two rows give the limit $n\rho_m\to29/28$ in both directions. The
limiting multiplier is about 3.6% above the neutral benchmark. Here $m=q+9$ with
$q\ge0$, so both individual graphs have $4(q+9)$ vertices and degree $q+8$.

## Proof and verification

- [Results.lean](CliqueTransfer/Results.lean) states the finite bound, the
  limiting transfer, the eventual advantage and the worked example.
- [Proof.md](Proof.md) explains the drift comparison and maps it to the Lean
  modules.
- [Literature.md](Literature.md) compares the theorem with rare-migration
  reductions and the earlier neutral-dispersal result.
- [Challenge.lean](Challenge.lean) gives all benchmark definitions and the
  five statements using Mathlib. The five theorem holes are deliberate.
- [Solution.lean](Solution.lean) imports the proofs and reports their axioms.
  [comparator.json](comparator.json) selects the five declarations.

With Elan installed, the source pins Lean 4.36.0 and Mathlib.

```sh
lake exe cache get
lake --wfail build Solution
lake build Challenge
lake comparator --paranoid --config=comparator.json
```

The selected proofs depend only on `propext`, `Classical.choice` and
`Quot.sound`. The standard Comparator sandbox runs on Linux.
[Draft metadata](formalization.yaml) · [Apache-2.0 license](LICENSE)
