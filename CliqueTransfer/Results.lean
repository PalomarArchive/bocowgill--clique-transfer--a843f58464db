module

public import CliqueTransfer.Interpretation
public import CliqueTransfer.Limit
public import CliqueTransfer.StarScore

/-!
# From group chains to regular individual graphs

These statements express the estimates using the finite-horizon group
probability and the truncated expected number of changes. The four-star
calculation is an application of the general transfer limit.
-/

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
open Filter Topology

variable {r d n : ℕ} {R : Type} [Fintype R]

/-- Maximum expected number of changes in the group chain. -/
def maxSteps (A B : Counts r) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (coarseTime A B)

/-- Total correction budget, with d reserved edge copies per group pair. -/
def correctionBudget (A B : Counts r) (d : ℕ) : ℝ :=
  2 * (portsCount r d : ℝ) * (maxSteps A B + 2)

lemma correctionBudget_eq (A B : Counts r) (hb : B.support.Connected) (d : ℕ) :
    correctionBudget A B d = budget A B hb d := by
  simp only [correctionBudget,maxSteps,coarseTime_eq A B hb,budget,timeBound]

/-- Finite clique transfer for two undirected integer-weighted group networks.

Uniform parent choice and uniform selection from a parent's neighbors are
used in the individual process. The group jump chain weights changes by
the number of copies of the corresponding edges. The theorem bounds the
error at every initial configuration, and the error for a singleton after
multiplying by the number of individuals in its group. -/
theorem transfer_bound [Nonempty R] (l : Label r d R n) (A B : Counts r)
    (ha : A.support.Connected) (hb : B.support.Connected)
    (hA : ∀ i j, A.weight i j ≤ d) (hB : ∀ i j, B.weight i j ≤ d)
    (hn : 2 ≤ n) (hε : epsilon (correctionBudget A B d) (width r d R) ≤ 1) :
    let m := width r d R
    let ε := epsilon (correctionBudget A B d) m
    let f := fix (network l A) (network l B)
    (network l A).Connected ∧ (network l B).Connected ∧
    (network l A).IsRegularOfDegree (m-1) ∧ (network l B).IsRegularOfDegree (m-1) ∧
    (∀ S, |f S - extend (coarseFix A B) (frac l S)| ≤ ε * (maxSteps A B + r)) ∧
    (∀ i s, |(m : ℝ) * f {l (i,s)} - coarseFix A B {i}| ≤ ε * (coarseTime A B {i}+1)) := by
  dsimp only
  refine ⟨network_connected l A ha hA, network_connected l B hb hB,
    network_regular l A, network_regular l B, ?_⟩
  simp only [correctionBudget_eq A B hb, coarseFix_eq A B hb, coarseTime_eq A B hb,
    maxSteps] at hε ⊢
  exact clique_transfer l A B ha hb hA hB hn hε

/-- Normalized uniform singleton fixation converges to the sum of the group
singleton fixation probabilities for any fixed pair of group graphs. -/
theorem transfer_limit (A B : Counts r) (ha : A.support.Connected) (hb : B.support.Connected)
    (hA : ∀ i j, A.weight i j ≤ d) (hB : ∀ i j, B.weight i j ≤ d) (hr : 2 ≤ r) :
    Tendsto (fun q : ℕ ↦ multiplier (familyGraph A d q) (familyGraph B d q)) atTop
      (𝓝 (∑ i, coarseFix A B {i})) := by
  rw [coarseFix_eq A B hb]
  exact multiplier_tendsto A B ha hb hA hB hr

/-- A strict mutual advantage in the group chain persists on the individual
graphs once the cliques are sufficiently large. -/
theorem eventual_mutual_advantage (A B : Counts r)
    (ha : A.support.Connected) (hb : B.support.Connected)
    (hA : ∀ i j, A.weight i j ≤ d) (hB : ∀ i j, B.weight i j ≤ d) (hr : 2 ≤ r)
    (hAB : 1 < ∑ i, coarseFix A B {i}) (hBA : 1 < ∑ i, coarseFix B A {i}) :
    ∀ᶠ q : ℕ in atTop,
      1 < multiplier (familyGraph A d q) (familyGraph B d q) ∧
      1 < multiplier (familyGraph B d q) (familyGraph A d q) := by
  filter_upwards [(transfer_limit A B ha hb hA hB hr).eventually_const_lt hAB,
    (transfer_limit B A hb ha hB hA hr).eventually_const_lt hBA] with q h h'
  exact ⟨h,h'⟩

/-- The four possible singleton fixation probabilities for stars centered
at 0 for mutants and 1 for residents. -/
theorem four_group_singletons :
    coarseFix (star 0) (star 1) {0} = 11/28 ∧
    coarseFix (star 0) (star 1) {1} = 4/28 ∧
    coarseFix (star 0) (star 1) {2} = 7/28 ∧
    coarseFix (star 0) (star 1) {3} = 7/28 := by
  rw [coarseFix_eq _ _ (star_connected 1), star_fix_01]
  norm_num [starScore,occupancyBit,Fin.ext_iff]

/-- For the four-clique family with the two different star centers, n times
the uniform singleton fixation probability tends to 29/28 in each direction. -/
theorem four_clique_limit :
    Tendsto (fun q : ℕ ↦ multiplier (familyGraph (star 0) 1 q) (familyGraph (star 1) 1 q))
      atTop (𝓝 (29/28 : ℝ)) ∧
    Tendsto (fun q : ℕ ↦ multiplier (familyGraph (star 1) 1 q) (familyGraph (star 0) 1 q))
      atTop (𝓝 (29/28 : ℝ)) := by
  constructor
  · rw [← star_sum_01]
    exact multiplier_tendsto (star 0) (star 1) (star_connected 0) (star_connected 1)
      (star_bound 0) (star_bound 1) (by decide)
  · rw [← star_sum_10]
    exact multiplier_tendsto (star 1) (star 0) (star_connected 1) (star_connected 0)
      (star_bound 1) (star_bound 0) (by decide)

end CliqueTransfer
end
