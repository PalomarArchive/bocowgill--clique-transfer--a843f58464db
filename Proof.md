# Proof outline

Let $p$ and $T$ be the group jump-chain fixation probability and expected
number of jumps to absorption. Extinction and fixation are absorbing.
Connectedness allows the resident to erase a mutant at the boundary of
any nonconstant configuration. A finite maximum principle along such
losses gives uniqueness for the harmonic and Poisson equations. The
Dirichlet operator on a finite-dimensional real space is then invertible.
Its solutions agree with the increasing limits of the finite-horizon
fixation probabilities and truncated expected jump counts.

Now let $k_i$ be the number of mutants in clique $i$, and set $x_i=k_i/m$.
Let $P,L$ extend $p,T$ by averaging over independent bits with means $x_i$.
Each coordinate slope of $P$ has absolute value at most $1$, and each
slope of $L$ has absolute value at most $M=\max T$. For $H_0=0$ put

$$
  g(k)=\frac C m\bigl[m H_m-k H_k-(m-k)H_{m-k}\bigr].
$$

The function is zero at the two endpoints and has first differences of
absolute value at most $\varepsilon=C H_m/m$. Consider both potentials

$$
  U_\pm(S)=\pm mP(x)-\varepsilon mL(x)-\sum_i g(k_i).
$$

The drift is a sum over ordered parent-target edges. Its common denominator
in the Moran process is $n(m-1)$, since both individual graphs have degree
$m-1$.

- In the disjoint cliques, the two directions of each mixed pair cancel
  in the two multiaffine terms. The negative $g$ term contributes $C$ to
  the drift in each mixed clique by its discrete second difference.
  A redirected target can cost at most $2(M+2)$ when
  $\varepsilon\le1$. At most $K$ parents have a redirected target.
  Thus the drift is nonnegative if any clique is mixed.
- When every clique is homogeneous, each compatible oriented group edge
  copy contributes two directed replacements. The change in the
  multiaffine terms at each such replacement is
  $\pm[p(s')-p(s)]-\varepsilon[T(s')-T(s)]$, with $s'$ the new group
  corner. The harmonic and Poisson equations give a total contribution
  of $\varepsilon$ per replacement after summing. The $g$ term costs
  at most $\varepsilon$ per replacement.

Both potentials have nonnegative drift and equal $\pm m f_m$ at
extinction and fixation. The finite maximum principle on individual
configurations gives $U_\pm\le\pm m f_m$. At a singleton in group $i$,
$mP(x)=p(\{i\})$ and $mL(x)=T(\{i\})$, with $g(1)\le\varepsilon$.
This gives the sharper singleton inequality. The harmonic number bound
$H_m\le1+\log m$ makes the normalized error vanish.

The main Lean steps are [the group Dirichlet equations](CliqueTransfer/Macro.lean),
[their finite-horizon interpretation](CliqueTransfer/Interpretation.lean),
[the edge exchanges](CliqueTransfer/Geometry.lean),
[the correction](CliqueTransfer/Penalty.lean),
[the mixed case](CliqueTransfer/Mixed.lean),
[the homogeneous case](CliqueTransfer/Pure.lean),
[the comparison](CliqueTransfer/Transfer.lean) and
[the asymptotic bound](CliqueTransfer/Limit.lean).
[StarScore.lean](CliqueTransfer/StarScore.lean) contains the 16-state
rational certificate and checks the group equation in both directions.
