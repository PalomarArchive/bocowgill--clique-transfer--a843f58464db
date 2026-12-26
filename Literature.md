# Relation to rare-migration results

The rare-migration literature gives the mechanism behind the group chain.
The mathematical contribution of this package is a quantitative transfer
for a growing family of simple regular graphs in the type-specific
birth–death Moran process. The bound applies to every initial configuration
and remains informative on the $1/m$ scale of singleton fixation. The
underlying individual model with a separate dispersal graph for each type
comes from Melissourgos and coauthors. [Model description](https://arxiv.org/abs/1710.07365)

| Source | Relation to this theorem |
| --- | --- |
| Marrec, Lamberti and Bitbol (2021), *Toward a universal model for spatially structured populations*, equation (1) and supplement | They work in the rare-migration regime and give a deme replacement chain based on arrival rate times fixation probability in the destination deme. Their migration events are independent of births and deaths. They study arbitrary directional migration rates on demes and their relation to individual replacement graphs. In the neutral, equal-deme case the local fixation factor is common. In our construction the graph for each type contributes its own bridge multiplicities, and all individuals have the same degree. The bound controls the resulting approximation starting from individual-level dynamics. [Article and supplement](https://arxiv.org/html/2012.06913) |
| Hauert and Imhof (2012), *Evolutionary games in deme structured, finite populations*, section 2 | They derive a Markov chain on homogeneous deme configurations for their fixed-size deme model with rare migration and mutation. Their rigorous stationary limit uses a rare-transition rate times a local absorption probability. It draws on the finite-state small-mutation theorem of Fudenberg and Imhof (2006). Here the clique size grows, and the bound concerns fixation in the resulting sequence of absorbing chains. [Hauert and Imhof](https://doi.org/10.1016/j.jtbi.2011.06.010) · [Fudenberg and Imhof](https://doi.org/10.1016/j.jet.2005.04.006) |
| Tkadlec, Kaveh, Chatterjee and Nowak (2023), *Evolutionary dynamics of mutants that modify population structure*, sections 3.5 and 4 | Their model lets the parent's type determine its dispersal graph. Section 3.5 compares a complete bipartite graph and a two-clique graph with a matching across the cliques. Section 4 poses the mutual advantage question. Our construction permits any fixed pair of connected loopless undirected group multigraphs, with a fixed number of bridges per group pair as clique size grows. [Paper](https://doi.org/10.1098/rsif.2023.0355) |
| Choi and Yu (2017), *Fixation probability on clique-based graphs* | They study fixation on specific clique-based graph families, using Monte Carlo for the reported investigations and varying mutant fitness. They provide background for the use of cliques in graph-based fixation. [Preprint](https://arxiv.org/abs/1711.04393) |

A low-migration picture predicts the leading-order rates in the theorem.
Each compatible group edge copy gives two directed bridges, and a neutral
single introduction into a clique has leading fixation factor $1/m$.
These common factors drop out of the jump probabilities. The group rates
need no normalization by the parent's **group** degree because the Moran
model normalizes each parent's choice by its **individual** degree, which
is the same at every vertex. The formal proof uses drift inequalities to
account for the effect of rewiring during mixed-clique excursions.

The earlier [neutral-dispersal package](https://github.com/bocowgill/neutral-dispersal/tree/d08c04ef62dca08ce117be7f9d53752b491e09b1)
proves a finite mutual-invasion bound for a four-clique family and discusses
the $29/28$ limit in its notes. This package proves the general individual
to group fixation estimate and verifies the limit from it in Lean. The
targeted literature search located the antecedents above. Priority for
the exact quantitative transfer remains open.
