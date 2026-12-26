module

public import CliqueTransfer.Transfer

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical ENNReal
open Filter Topology
variable {r d n : ℕ} {R : Type} [Fintype R]

/-- The multiplier of the neutral 1/n benchmark for a uniform singleton. -/
def multiplier (A B : Graph n) : ℝ :=
  (n : ℝ) * (MoranProcess.uniformFixationProbability B A 1).toReal

lemma multiplier_eq_sum (A B : Graph n) (hn : 0 < n) :
    multiplier A B = ∑ v, fix A B {v} := by
  have hf (v : Fin n) (_ : v ∈ Finset.univ) :
      MoranProcess.fixationProbability B A 1 {v} ≠ ∞ :=
    (lt_of_le_of_lt (MoranProcess.fixationProbability_le_one B A 1 {v}) ENNReal.one_lt_top).ne
  rw [multiplier, MoranProcess.uniformFixationProbability, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_sum hf, ENNReal.toReal_natCast]
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [fix]
  rfl

lemma label_card (l : Label r d R n) : n = r * width r d R := by
  have h := Fintype.card_congr l
  simpa only [Point, Fintype.card_prod, Fintype.card_fin, width] using h.symm

/-- Summing the scaled singleton estimates gives the approximation for a
uniformly placed mutant. -/
theorem multiplier_error [Nonempty R] (l : Label r d R n) (A B : Counts r)
    (ha : A.support.Connected) (hb : B.support.Connected)
    (hA : ∀ i j, A.weight i j ≤ d) (hB : ∀ i j, B.weight i j ≤ d)
    (hn : 2 ≤ n) (hε : epsilon (budget A B hb d) (width r d R) ≤ 1) :
    |multiplier (network l A) (network l B) - ∑ i, groupFix A B hb {i}| ≤
      epsilon (budget A B hb d) (width r d R) * ∑ i, (groupTime A B hb {i}+1) := by
  let m := width r d R
  let e := epsilon (budget A B hb d) m
  let p := groupFix A B hb
  let T := groupTime A B hb
  let F := fix (network l A) (network l B)
  have hp : (0:ℝ) < m := by exact_mod_cast width_pos r d R
  have htransfer := (clique_transfer l A B ha hb hA hB hn hε).2
  rw [multiplier_eq_sum _ _ (by omega), ← Equiv.sum_comp l, Fintype.sum_prod_type,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  change |∑ i, ((∑ s : Slot r d R, F {l (i,s)}) - p {i})| ≤ ∑ i, e*(T {i}+1)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have he : ((∑ s : Slot r d R, ((m : ℝ) * F {l (i,s)} - p {i})) / (m : ℝ)) =
      (∑ s : Slot r d R, F {l (i,s)}) - p {i} := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change ((m : ℝ)*(∑ s : Slot r d R, F {l (i,s)}) - (m : ℝ)*p {i}) / m = _
    field_simp
  rw [← he, abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ s : Slot r d R, |(m : ℝ) * F {l (i,s)} - p {i}| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Slot r d R, e*(T {i}+1) := Finset.sum_le_sum fun s _ ↦ htransfer i s
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_comm _ _

/-- Every group has (2rd) reserved vertices and (q+1) ordinary vertices. -/
def familyWidth (r d q : ℕ) : ℕ := r * (d*2) + (q+1)

lemma familyWidth_card (r d q : ℕ) : width r d (Fin (q+1)) = familyWidth r d q := by
  simp [familyWidth,Slot,width]

/-- A labeling for every sufficiently large clique size, indexed by the
number of ordinary vertices minus one. -/
noncomputable def familyLabel (r d q : ℕ) :
    Label r d (Fin (q+1)) (r * familyWidth r d q) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    change r * width r d (Fin (q+1)) = _
    rw [familyWidth_card])

/-- The sequence of simple graphs obtained from the given multigraph. -/
def familyGraph {r : ℕ} (A : Counts r) (d q : ℕ) : Graph (r*familyWidth r d q) :=
  network (familyLabel r d q) A

lemma family_connected (A : Counts r) (ha : A.support.Connected)
    (hA : ∀ i j, A.weight i j ≤ d) (q : ℕ) : (familyGraph A d q).Connected :=
  network_connected _ _ ha hA

lemma family_regular (A : Counts r) (d q : ℕ) :
    (familyGraph A d q).IsRegularOfDegree (familyWidth r d q - 1) := by
  have h := network_regular (familyLabel r d q) A
  change (familyGraph A d q).IsRegularOfDegree (width r d (Fin (q+1)) - 1) at h
  rwa [familyWidth_card] at h

lemma epsilon_tendsto (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (epsilon c) atTop (𝓝 0) := by
  have logdiv : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog := logdiv.comp tendsto_natCast_atTop_atTop
  have hone := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have h := (hone.add hlog).const_mul c
  simp only [Function.comp_def, add_zero, mul_zero] at h
  apply squeeze_zero (fun m ↦ epsilon_nonneg hc m) _ h
  intro m
  unfold epsilon
  rw [← add_div, ← mul_div_assoc, mul_div_assoc c]
  rw [show c / (m : ℝ) * harmonic m = c * ((harmonic m : ℝ) / m) by ring]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (harmonic_le_one_add_log m) (by positivity)) hc

/-- In the increasing-clique limit, the population-size-normalized probability
from a uniform individual converges to the sum of the group singleton
fixation probabilities. The group chain can be asymmetric between types. -/
theorem multiplier_tendsto (A B : Counts r)
    (ha : A.support.Connected) (hb : B.support.Connected)
    (hA : ∀ i j, A.weight i j ≤ d) (hB : ∀ i j, B.weight i j ≤ d) (hr : 2 ≤ r) :
    Tendsto (fun q : ℕ ↦ multiplier (familyGraph A d q) (familyGraph B d q))
      atTop (𝓝 (∑ i, groupFix A B hb {i})) := by
  have hm : Tendsto (familyWidth r d) atTop atTop := by
    have h := tendsto_add_atTop_nat (r*(d*2)+1)
    convert h using 1
    funext q
    unfold familyWidth
    omega
  let c := budget A B hb d
  have he : Tendsto (fun q ↦ epsilon c (familyWidth r d q)) atTop (𝓝 0) :=
    (epsilon_tendsto c (budget_nonneg A B hb d)).comp hm
  have hbnd := he.mul_const (∑ i, (groupTime A B hb {i}+1))
  rw [zero_mul] at hbnd
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hbnd
  filter_upwards [he.eventually_le_const (by norm_num : (0:ℝ) < 1)] with q hq
  have hn : 2 ≤ r * familyWidth r d q := by
    have h₁ : 1 ≤ familyWidth r d q := by unfold familyWidth; omega
    exact hr.trans (Nat.le_mul_of_pos_right r (by omega))
  simpa only [Real.dist_eq, familyGraph, familyWidth_card] using
    multiplier_error (familyLabel r d q) A B ha hb hA hB hn (by rw [familyWidth_card]; exact hq)

end CliqueTransfer
end
