module

public import CliqueTransfer.Pure

/-!
# The finite error estimates

Use the two potentials obtained by adding and subtracting the group fixation
score. Subtract the group Poisson solution with a small multiplier and the
within-clique harmonic corrections. Their nonnegative drift bounds the
microscopic probability from both sides.
-/

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
variable {r d n : ℕ} {R : Type} [Fintype R]

/-- Drift budget for all reserved ports, with the group Poisson solution
bounded by its maximum. -/
def budget (A B : Counts r) (hb : B.support.Connected) (d : ℕ) : ℝ :=
  2 * (portsCount r d : ℝ) * (timeBound A B hb + 2)

lemma budget_nonneg (A B : Counts r) (hb : B.support.Connected) (d : ℕ) :
    0 ≤ budget A B hb d := by
  unfold budget
  have := timeBound_nonneg A B hb
  positivity

lemma extend_lin {I : Type} [DecidableEq I] [Fintype I] (p t : Finset I → ℝ) (x : I → ℝ) (a b : ℝ) :
    extend (fun S ↦ a*p S - b*t S) x = a*extend p x-b*extend t x := by
  simp only [extend, extendOn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ ↦ by ring

private lemma compare_signed [Nonempty R] (l : Label r d R n) (A B : Counts r)
    (ha : A.support.Connected) (hb : B.support.Connected)
    (hA : ∀ i j, A.weight i j ≤ d) (hB : ∀ i j, B.weight i j ≤ d)
    (hn : 2 ≤ n) (hε : epsilon (budget A B hb d) (width r d R) ≤ 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (S : State n) :
    let c := budget A B hb d
    let e := epsilon c (width r d R)
    let F (T : State r) := σ * groupFix A B hb T - e * groupTime A B hb T
    potential F c l S ≤ (width r d R : ℝ) * σ * fix (network l A) (network l B) S := by
  dsimp only
  let c := budget A B hb d
  let e := epsilon c (width r d R)
  let M := timeBound A B hb
  let F (T : State r) := σ * groupFix A B hb T - e * groupTime A B hb T
  change potential F c l S ≤ _
  have hc : 0 ≤ c := budget_nonneg A B hb d
  have he : 0 ≤ e := epsilon_nonneg hc _
  have hM : 0 ≤ M := timeBound_nonneg A B hb
  have hbound (T) : F T ∈ Set.Icc (min σ 0 - e*M) (max σ 0) := by
    have hp := groupFix_bounds A B hb T
    have ht := mul_le_mul_of_nonneg_left (groupTime_le A B hb T) he
    have h0 := mul_nonneg he (groupTime_nonneg A B hb T)
    rcases hσ with rfl | rfl
    · simp only [F, min_eq_right (by norm_num : (0:ℝ) ≤ 1),
        max_eq_left (by norm_num : (0:ℝ) ≤ 1), one_mul, zero_sub]
      exact ⟨by linarith only [hp.1,ht], by linarith only [hp.2,h0]⟩
    · simp only [F, min_eq_left (by norm_num : (-1:ℝ) ≤ 0),
        max_eq_right (by norm_num : (-1:ℝ) ≤ 0), neg_one_mul]
      exact ⟨by linarith only [hp.2,ht], by linarith only [hp.1,h0]⟩
  have hbwidth : 2 * (portsCount r d : ℝ) *
      (max σ 0 - (min σ 0 - e*M) + epsilon c (width r d R)) ≤ c := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hm := mul_le_mul_of_nonneg_right hε hM
    change max σ 0 - (min σ 0 - e*M) + e ≤ M+2
    have he1 : e ≤ 1 := hε
    rcases hσ with rfl | rfl <;> norm_num <;> linarith only [hm,he1]
  have hgroup (T : State r) :
      e * totalRate A B T ≤ groupDrift A B F T := by
    change _ ≤ groupDrift A B (σ • groupFix A B hb - e • groupTime A B hb) T
    simp [map_sub, groupFix_harmonic, groupTime_poisson]
  have hdr (U) : 0 ≤ drift (network l A) (network l B) (potential F c l) U :=
    potential_subharmonic A B F c l U hc hA hB hbound
      ((hbound ∅).1.trans (hbound ∅).2) hbwidth hgroup
  have hbnd (h₀ : F ∅ = 0) := comparison hn (network_connected l A ha hA)
    (network_connected l B hb hB) (network_regular l A) (network_regular l B)
    (potential F c l) hdr (potential_empty F c l h₀) S
  have h := hbnd (by simp [F])
  simpa [F,potential_full] using h

/-- The finite clique-transfer theorem. Every initial configuration is
approximated by the independent-coordinate extension of the group fixation
probability. At a singleton the estimate remains small after multiplying by
the clique size. The two comparison graphs are the simple regular graphs
constructed by the edge exchanges in `network`. -/
theorem clique_transfer [Nonempty R] (l : Label r d R n) (A B : Counts r)
    (ha : A.support.Connected) (hb : B.support.Connected)
    (hA : ∀ i j, A.weight i j ≤ d) (hB : ∀ i j, B.weight i j ≤ d)
    (hn : 2 ≤ n) (hε : epsilon (budget A B hb d) (width r d R) ≤ 1) :
    let m := width r d R
    let e := epsilon (budget A B hb d) m
    let p := groupFix A B hb
    let t := groupTime A B hb
    let v := fix (network l A) (network l B)
    (∀ S, |v S - extend p (frac l S)| ≤ e * (timeBound A B hb + r)) ∧
    (∀ i s, |(m : ℝ) * v {l (i,s)} - p {i}| ≤ e * (t {i}+1)) := by
  dsimp only
  let m := width r d R
  let c := budget A B hb d
  let e := epsilon c m
  let p := groupFix A B hb
  let t := groupTime A B hb
  let v := fix (network l A) (network l B)
  let M := timeBound A B hb
  change (∀ S, |v S-extend p (frac l S)| ≤ e*(M+r)) ∧
    (∀ i s, |(m : ℝ)*v {l (i,s)}-p {i}| ≤ e*(t {i}+1))
  have hc : 0 ≤ c := budget_nonneg A B hb d
  have he : 0 ≤ e := epsilon_nonneg hc m
  have hm : (0:ℝ) < m := by exact_mod_cast width_pos r d R
  have hσ (σ : ℝ) (h : σ = 1 ∨ σ = -1) (S) :
      potential (fun T ↦ σ*p T-e*t T) c l S ≤ (m : ℝ)*σ*v S :=
    compare_signed l A B ha hb hA hB hn hε σ h S
  constructor
  · intro S
    have hpos := hσ 1 (Or.inl rfl) S
    have hneg := hσ (-1) (Or.inr rfl) S
    have hsum : (∑ i, charge c m (count l S i)) ≤ (m : ℝ)*e*r := by
      calc
        _ ≤ ∑ _ : Fin r, (m : ℝ)*e := Finset.sum_le_sum fun i _ ↦ charge_upper hc _ _
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have ht := (extendOn_bounds Finset.univ (frac_range l S)
      (fun T ↦ ⟨groupTime_nonneg A B hb T, groupTime_le A B hb T⟩)).2
    have ht' : (m : ℝ)*e*extend t (frac l S) ≤ (m : ℝ)*e*M :=
      mul_le_mul_of_nonneg_left ht (mul_nonneg hm.le he)
    simp only [potential, extend_lin] at hpos hneg
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ hm
      change (m : ℝ) * (-(e * (M+r))) ≤ (m : ℝ) * (v S-extend p (frac l S))
      nlinarith only [hpos,hsum,ht']
    · apply le_of_mul_le_mul_left _ hm
      change (m : ℝ) * (v S-extend p (frac l S)) ≤ (m : ℝ) * (e * (M+r))
      nlinarith only [hneg,hsum,ht']
  · intro i s
    have hpos := hσ 1 (Or.inl rfl) {l (i,s)}
    have hneg := hσ (-1) (Or.inr rfl) {l (i,s)}
    have h0 (σ : ℝ) : σ*p ∅-e*t ∅ = 0 := by simp [p,t]
    rw [potential_singleton _ _ _ (h0 1)] at hpos
    rw [potential_singleton _ _ _ (h0 (-1))] at hneg
    have hk := (abs_le.mp (charge_diff (m := m) (k := 0) hc (width_pos r d R))).2
    rw [charge_zero,sub_zero] at hk
    rw [abs_le]
    exact ⟨by nlinarith only [hpos,hk], by nlinarith only [hneg,hk]⟩

end CliqueTransfer
end
