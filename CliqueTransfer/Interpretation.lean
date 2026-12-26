module

public import CliqueTransfer.Macro

/-!
# Finite-horizon interpretation of the group equations

The harmonic and Poisson solutions are the limits of finite-time values for
the embedded jump chain. The latter takes one unit of reward for every
transition before absorption.
-/

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
open Filter Topology
variable {r : ℕ} (A B : Counts r)

lemma totalRate_pos (hb : B.support.Connected) {S : State r}
    (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) : 0 < totalRate A B S := by
  obtain ⟨i,hi,j,hj,he⟩ := death_edge hb h₀ h₁
  have hw : 0 < (rate A B S j i : ℝ) := by
    rw [rate, ite_eq_right (Finset.mem_compl.mp hj), ite_eq_left hi]
    exact_mod_cast (show 0 < B.weight j i from he)
  unfold totalRate
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    ⟨j,Finset.mem_univ _,Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨i,Finset.mem_univ _,hw⟩⟩

/-- Expected next value in a transient group configuration. Only changes are
counted. The finite-horizon recursion handles absorbing states separately. -/
def jumpStep (f : State r → ℝ) (S : State r) : ℝ :=
  (∑ i, ∑ j, (rate A B S i j : ℝ) * f (move S i j)) / totalRate A B S

lemma jumpStep_mono {f g : State r → ℝ} (h : ∀ U, f U ≤ g U) (S : State r) :
    jumpStep A B f S ≤ jumpStep A B g S :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (h _) (by positivity)) (totalRate_nonneg A B S)

lemma jumpStep_drift (f : State r → ℝ) (S : State r) (hp : 0 < totalRate A B S) :
    jumpStep A B f S = f S + groupDrift A B f S / totalRate A B S := by
  have h : groupDrift A B f S =
      (∑ i, ∑ j, (rate A B S i j : ℝ) * f (move S i j)) - totalRate A B S * f S := by
    simp only [groupDrift_apply, mul_sub, Finset.sum_sub_distrib, totalRate, Finset.sum_mul]
  rw [jumpStep,h]
  field_simp
  ring

/-- At time zero pay the boundary score. At a transient state with time left,
one transition earns the supplied reward and continues on the jump chain. -/
def horizon (boundary : State r → ℝ) (reward : ℝ) : ℕ → State r → ℝ
  | 0, S => boundary S
  | k+1, S =>
    if S = ∅ ∨ S = Finset.univ then boundary S
    else reward + jumpStep A B (horizon boundary reward k) S

lemma horizon_empty (b : State r → ℝ) (z : ℝ) (k : ℕ) : horizon A B b z k ∅ = b ∅ := by
  cases k <;> simp [horizon]

lemma horizon_full (b : State r → ℝ) (z : ℝ) (k : ℕ) :
    horizon A B b z k Finset.univ = b Finset.univ := by
  cases k <;> simp [horizon]

private lemma horizon_mono (b : State r → ℝ) (z : ℝ)
    (h : ∀ S, b S ≤ horizon A B b z 1 S) (S : State r) :
    Monotone (fun k ↦ horizon A B b z k S) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k generalizing S with
  | zero => exact h S
  | succ k ih =>
    by_cases ht : S = ∅ ∨ S = Finset.univ
    · simp [horizon,ht]
    · simp only [horizon,ite_eq_right ht]
      exact add_le_add_right (jumpStep_mono A B ih S) z

private lemma horizon_le (b : State r → ℝ) (z : ℝ) (u : State r → ℝ)
    (h₀ : u ∅ = b ∅) (h₁ : u Finset.univ = b Finset.univ)
    (hbase : ∀ S, b S ≤ u S)
    (hstep : ∀ S, S ≠ ∅ → S ≠ Finset.univ → z + jumpStep A B u S = u S)
    (k : ℕ) (S : State r) : horizon A B b z k S ≤ u S := by
  induction k generalizing S with
  | zero => exact hbase S
  | succ k ih =>
    rcases eq_or_ne S ∅ with rfl | hf
    · simp [horizon,h₀]
    rcases eq_or_ne S Finset.univ with rfl | hF
    · simp [horizon,h₁]
    rw [horizon, ite_eq_right (not_or.mpr ⟨hf,hF⟩), ← hstep S hf hF]
    exact add_le_add_right (jumpStep_mono A B ih S) z

private lemma horizon_limit (hb : B.support.Connected) (b : State r → ℝ) (z : ℝ) (u : State r → ℝ)
    (h₀ : u ∅ = b ∅) (h₁ : u Finset.univ = b Finset.univ)
    (hbase : ∀ S, b S ≤ u S) (hfirst : ∀ S, b S ≤ horizon A B b z 1 S)
    (hD : ∀ S, S ≠ ∅ → S ≠ Finset.univ → groupDrift A B u S = -z * totalRate A B S)
    (S : State r) : (⨆ k, horizon A B b z k S) = u S ∧
      Tendsto (fun k ↦ horizon A B b z k S) atTop (𝓝 (u S)) := by
  let f (S : State r) := ⨆ k : ℕ, horizon A B b z k S
  have hstep (S : State r) (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) :
      z + jumpStep A B u S = u S := by
    rw [jumpStep_drift A B _ _ (totalRate_pos A B hb h₀ h₁), hD S h₀ h₁]
    field_simp [(totalRate_pos A B hb h₀ h₁).ne']
    ring
  have lim (S) : Tendsto (fun k ↦ horizon A B b z k S) atTop (𝓝 (f S)) :=
    tendsto_atTop_ciSup (horizon_mono A B b z hfirst S)
      ⟨u S, by rintro v ⟨k,rfl⟩; exact horizon_le A B b z u h₀ h₁ hbase hstep k S⟩
  have he : dirichlet A B f = dirichlet A B u := by
    funext S
    rw [dirichlet_apply,dirichlet_apply]
    rcases eq_or_ne S ∅ with rfl | hf
    · simp only [eq_self, true_or, ite_true, h₀]
      exact tendsto_nhds_unique (lim ∅) (by simpa only [horizon_empty] using tendsto_const_nhds)
    rcases eq_or_ne S Finset.univ with rfl | hF
    · simp only [eq_self, or_true, ite_true, h₁]
      exact tendsto_nhds_unique (lim Finset.univ)
        (by simpa only [horizon_full] using tendsto_const_nhds)
    have hh := not_or.mpr ⟨hf,hF⟩
    rw [ite_eq_right hh,ite_eq_right hh,hD S hf hF]
    have hshift := (lim S).comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun k ↦ z + jumpStep A B (horizon A B b z k) S)
        atTop (𝓝 (z + jumpStep A B f S)) := by
      unfold jumpStep
      apply Tendsto.const_add
      apply Tendsto.div_const
      exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        (lim (move S i j)).const_mul (rate A B S i j : ℝ)
    have h := tendsto_nhds_unique
      (show Tendsto (fun k ↦ z + jumpStep A B (horizon A B b z k) S) atTop (𝓝 (f S)) by
        simpa only [Function.comp_def,horizon,ite_eq_right hh] using hshift) hlim
    rw [jumpStep_drift A B f S (totalRate_pos A B hb hf hF)] at h
    field_simp [(totalRate_pos A B hb hf hF).ne'] at h
    linarith
  have hf := congrFun (dirichlet_injective A B hb he) S
  exact ⟨hf, hf ▸ lim S⟩

/-- Eventual group fixation as the supremum of finite jump-horizon probabilities. -/
def coarseFix (S : State r) : ℝ :=
  ⨆ k, horizon A B (fun T ↦ if T = Finset.univ then 1 else 0) 0 k S

/-- Expected number of group changes before absorption, obtained from
the increasing truncated expectations. -/
def coarseTime (S : State r) : ℝ :=
  ⨆ k, horizon A B (fun _ ↦ 0) 1 k S

lemma coarseFix_correct (hb : B.support.Connected) (S : State r) :
    coarseFix A B S = groupFix A B hb S ∧
      Tendsto (fun k ↦ horizon A B (fun T ↦ if T = Finset.univ then 1 else 0) 0 k S)
        atTop (𝓝 (coarseFix A B S)) := by
  have go : coarseFix A B S = groupFix A B hb S ∧
      Tendsto (fun k ↦ horizon A B (fun T ↦ if T = Finset.univ then 1 else 0) 0 k S)
        atTop (𝓝 (groupFix A B hb S)) := by
    unfold coarseFix
    apply horizon_limit A B hb
    let : Nonempty (Fin r) := hb.nonempty
    · simp [Ne.symm Finset.univ_nonempty.ne_empty]
    · simp
    · intro T
      split
      · simp_all
      · exact (groupFix_bounds A B hb T).1
    · intro T
      by_cases h : T = ∅ ∨ T = Finset.univ
      · simp [horizon,h]
      · have hp (i j) : 0 ≤ (rate A B T i j : ℝ) *
            ((if move T i j = Finset.univ then 1 else 0) : ℝ) :=
          mul_nonneg (by positivity) (by split <;> norm_num)
        simp only [horizon,ite_eq_right h,ite_eq_right (not_or.mp h).2,zero_add,jumpStep]
        exact div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hp i j)
          (totalRate_nonneg A B T)
    · intro T _ _
      simp [groupFix_harmonic]

  exact ⟨go.1, go.1.symm ▸ go.2⟩

lemma coarseTime_correct (hb : B.support.Connected) (S : State r) :
    coarseTime A B S = groupTime A B hb S ∧
      Tendsto (fun k ↦ horizon A B (fun _ ↦ 0) 1 k S) atTop (𝓝 (coarseTime A B S)) := by
  have go : coarseTime A B S = groupTime A B hb S ∧
      Tendsto (fun k ↦ horizon A B (fun _ ↦ 0) 1 k S) atTop (𝓝 (groupTime A B hb S)) := by
    unfold coarseTime
    apply horizon_limit A B hb
    · simp
    · simp
    · exact groupTime_nonneg A B hb
    · intro T
      by_cases h : T = ∅ ∨ T = Finset.univ
      · simp [horizon,h]
      · simp [horizon,h,jumpStep]
    · intro T _ _
      simp [groupTime_poisson]
  exact ⟨go.1, go.1.symm ▸ go.2⟩

lemma coarseFix_eq (hb : B.support.Connected) : coarseFix A B = groupFix A B hb :=
  funext fun S ↦ (coarseFix_correct A B hb S).1

lemma coarseTime_eq (hb : B.support.Connected) : coarseTime A B = groupTime A B hb :=
  funext fun S ↦ (coarseTime_correct A B hb S).1

end CliqueTransfer
end
