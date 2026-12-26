module

public import CliqueTransfer.Base

open scoped ENNReal NNReal
open Filter Topology MoranProcess

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
variable {n : ℕ}

private lemma fix_neighbors_nonempty (hn : 2 ≤ n) {A B : Graph n}
    (ha : A.Connected) (hb : B.Connected) (S : State n) (i : Fin n) :
    nbr (if i ∈ S then A else B) i ≠ ∅ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have h : (if i ∈ S then A else B).Connected := by split <;> assumption
  obtain ⟨j, hj⟩ := h.preconnected.exists_adj_of_nontrivial i
  exact (show (nbr (if i ∈ S then A else B) i).Nonempty from
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).ne_empty

private lemma fix_finite_step (hn : 2 ≤ n) {A B : Graph n}
    (ha : A.Connected) (hb : B.Connected) (S : State n)
    (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) (t : ℕ) :
    fixationProbabilityWithin B A 1 (t + 1) S =
      (∑ v : Fin n, (∑ w ∈ nbr (if v ∈ S then A else B) v,
        fixationProbabilityWithin B A 1 t (if v ∈ S then insert w S else S.erase w)) /
          ((nbr (if v ∈ S then A else B) v).card : ℝ≥0∞)) / (n : ℝ≥0∞) := by
  have hh := fix_neighbors_nonempty hn ha hb S
  unfold nbr at hh
  simp only [fixationProbabilityWithin, ite_eq_right h₀, ite_eq_right h₁, ENNReal.coe_one, ite_self,
    one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    nbr, hh, ite_false]

private lemma fix_mono_step (hn : 2 ≤ n) {A B : Graph n}
    (ha : A.Connected) (hb : B.Connected) (S : State n) (t : ℕ) :
    fixationProbabilityWithin B A 1 t S ≤ fixationProbabilityWithin B A 1 (t + 1) S := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  induction t generalizing S with
  | zero =>
    by_cases hs : S = Finset.univ
    · simp [hs]
    · rw [fixationProbabilityWithin, ite_eq_right hs]
      exact zero_le
  | succ t ih =>
    by_cases h₁ : S = Finset.univ
    · simp [h₁]
    by_cases h₀ : S = ∅
    · simp [h₀]
    rw [fix_finite_step hn ha hb S h₀ h₁ (t + 1), fix_finite_step hn ha hb S h₀ h₁ t]
    exact ENNReal.div_le_div_right
      (Finset.sum_le_sum fun _ _ ↦ ENNReal.div_le_div_right
        (Finset.sum_le_sum fun _ _ ↦ ih _) _) _

private lemma fix_ENNReal_step (hn : 2 ≤ n) {A B : Graph n}
    (ha : A.Connected) (hb : B.Connected) (S : State n)
    (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) :
    fixationProbability B A 1 S =
      (∑ v : Fin n, (∑ w ∈ nbr (if v ∈ S then A else B) v,
        fixationProbability B A 1 (if v ∈ S then insert w S else S.erase w)) /
          ((nbr (if v ∈ S then A else B) v).card : ℝ≥0∞)) / (n : ℝ≥0∞) := by
  have hlim (T : State n) :
      Tendsto (fun t ↦ fixationProbabilityWithin B A 1 t T) atTop
        (𝓝 (fixationProbability B A 1 T)) :=
    tendsto_atTop_iSup (monotone_nat_of_le_succ (fix_mono_step hn ha hb T))
  have ht := (hlim S).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, fix_finite_step hn ha hb S h₀ h₁] at ht
  refine tendsto_nhds_unique ht (ENNReal.Tendsto.div_const
    (tendsto_finsetSum _ fun v _ ↦ ENNReal.Tendsto.div_const
      (tendsto_finsetSum _ fun w _ ↦ hlim _) (Or.inr ?_)) (Or.inr ?_))
  · exact_mod_cast Finset.card_ne_zero.mpr
      (Finset.nonempty_iff_ne_empty.mpr (fix_neighbors_nonempty hn ha hb S v))
  · exact_mod_cast (show n ≠ 0 by omega)

theorem fix_real_step (hn : 2 ≤ n) {A B : Graph n}
    (ha : A.Connected) (hb : B.Connected) (S : State n)
    (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) :
    fix A B S =
      (∑ v : Fin n, (∑ w ∈ nbr (if v ∈ S then A else B) v,
        fix A B (if v ∈ S then insert w S else S.erase w)) /
          ((nbr (if v ∈ S then A else B) v).card : ℝ)) / (n : ℝ) := by
  have hfinite (T : State n) : fixationProbability B A 1 T ≠ ∞ :=
    ((fixationProbability_le_one B A 1 T).trans_lt ENNReal.one_lt_top).ne
  unfold fix
  rw [fix_ENNReal_step hn ha hb S h₀ h₁, ENNReal.toReal_div, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun _ _ ↦ hfinite _)]
  · intro v _
    refine ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦ hfinite _) ?_
    exact_mod_cast Finset.card_ne_zero.mpr
      (Finset.nonempty_iff_ne_empty.mpr (fix_neighbors_nonempty hn ha hb S v))

end CliqueTransfer
end
