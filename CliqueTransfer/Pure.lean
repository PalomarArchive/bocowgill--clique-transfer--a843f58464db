module

public import CliqueTransfer.Mixed

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
variable {r d n : ℕ} {R : Type} [Fintype R]
variable {l : Label r d R n} {S : State n} {T : State r}

/-- Every individual belongs to the type specified by its group. -/
def homogeneous (l : Label r d R n) (S : State n) (T : State r) : Prop :=
  ∀ i t, l (i,t) ∈ S ↔ i ∈ T

lemma corner_frac [Nonempty R] (hs : homogeneous l S T) : frac l S = corner T := by
  funext i
  by_cases he : i ∈ T
  · have hf : members l S i = Finset.univ := by
      ext t
      simp [hs i t, he]
    have hk : count l S i = width r d R := by rw [count,hf,Finset.card_univ]
    rw [frac, hk, div_self (by exact_mod_cast (width_pos r d R).ne'), corner, ite_eq_left he]
  · have hf : members l S i = ∅ := by
      ext t
      simp [hs i t, he]
    simp [frac, count, hf, corner, he]

variable (A B : Counts r) (f : State r → ℝ) (c : ℝ)

private lemma pure_adjustment [Nonempty R] (hc : 0 ≤ c) (hs : homogeneous l S T)
    (i j : Fin r) (a : Fin d) (b : Bool) :
    (if a.val < rate A B T i j then
      f (move T i j) - f T - epsilon c (width r d R) else 0)
      ≤ adjustment A B f c l S i j a b := by
  have h₀ : inc f c l S (i,port j a b) (i,port j a (!b)) = 0 := by
    rw [inc_eq]
    simp only [hs _ _]
    split <;> simp_all
  rw [adjustment, h₀, sub_zero, inc_eq]
  simp only [parentGraph, hs _ _]
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
  · simp [rate, hi, hj]
  · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    have hn : l (j,port i a b) ∉ S := fun h ↦ hj ((hs _ _).mp h)
    have h := (rise_interval f c hc l S j (count_lt hn)).1
    rw [corner_frac hs, slope_corner] at h
    have ht : T.erase j = T := Finset.erase_eq_of_notMem hj
    rw [ht] at h
    by_cases ha : a.val < A.weight i j
    · simpa [rate,move,hi,hj,link,hij,ha] using h
    · simp [rate,hi,hj,link,hij,ha]
  · have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
    have h := (fall_interval f c hc l S j (count_pos ((hs j (port i a b)).mpr hj))).1
    rw [corner_frac hs, slope_corner, Finset.insert_eq_of_mem hj] at h
    have he : f (T.erase j) - f T - epsilon c (width r d R) ≤ fall f c l S j := by
      linarith only [h]
    by_cases hb : a.val < B.weight i j
    · simpa [rate,move,hi,hj,link,hij,hb] using he
    · simp [rate,hi,hj,link,hij,hb]
  · simp [rate, hi, hj]

private lemma sum_below (k d : ℕ) (hk : k ≤ d) (x : ℝ) :
    (∑ a : Fin d, if a.val < k then x else 0) = (k : ℝ) * x := by
  by_cases he : k = d
  · subst k
    simp [Finset.sum_const, nsmul_eq_mul, Fin.is_lt]
  have hk' := lt_of_le_of_ne hk he
  let j : Fin d := ⟨k,hk'⟩
  have h : Finset.univ.filter (fun a : Fin d ↦ a.val < k) = Finset.Iio j := by
    ext a
    simp [j, Fin.lt_def]
  rw [← Finset.sum_filter, h, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]

lemma rate_le {A B : Counts r} (hA : ∀ i j, A.weight i j ≤ d)
    (hB : ∀ i j, B.weight i j ≤ d) (T : State r) (i j : Fin r) : rate A B T i j ≤ d := by
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [rate,hi,hj,hA,hB]

lemma pure_drift [Nonempty R] (hc : 0 ≤ c) (ha : ∀ i j, A.weight i j ≤ d)
    (hb : ∀ i j, B.weight i j ≤ d) (hs : homogeneous l S T)
    (hgroup : epsilon c (width r d R) * totalRate A B T ≤ groupDrift A B f T) :
    0 ≤ drift (network l A) (network l B) (potential f c l) S := by
  rw [drift_eq]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ local_nonneg f c hc l S _) ?_
  let e : ℝ := epsilon c (width r d R)
  let gap (i j) := f (move T i j) - f T - e
  have he : (∑ i, ∑ j, ∑ a : Fin d, ∑ _b : Bool,
      (if a.val < rate A B T i j then gap i j else 0)) =
      2 * (groupDrift A B f T - e * totalRate A B T) := by
    have h (i j) := sum_below (rate A B T i j) d (rate_le ha hb T i j) (gap i j)
    simp_rw [Fintype.sum_bool, ← two_mul, ← Finset.mul_sum, h]
    congr 1
    simp only [totalRate, groupDrift_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by unfold gap; ring
  have hle : (∑ i, ∑ j, ∑ a : Fin d, ∑ _b : Bool,
      (if a.val < rate A B T i j then gap i j else 0)) ≤
      ∑ i, ∑ j, ∑ a, ∑ b, adjustment A B f c l S i j a b :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
        pure_adjustment A B f c hc hs i j a b
  rw [he] at hle
  exact (mul_nonneg (by norm_num) (sub_nonneg.mpr hgroup)).trans hle

/-- The corrected extension is subharmonic whenever the pure-state drift
pays the cost of making a group mixed and the budget covers every redirection. -/
theorem potential_subharmonic [Nonempty R] (l : Label r d R n) (S : State n)
    (hc : 0 ≤ c) (ha : ∀ i j, A.weight i j ≤ d) (hb : ∀ i j, B.weight i j ≤ d)
    {lo hi : ℝ} (hf : ∀ T, f T ∈ Set.Icc lo hi) (hlo : lo ≤ hi)
    (hbudget : 2 * (portsCount r d : ℝ) * (hi-lo+epsilon c (width r d R)) ≤ c)
    (hgroup : ∀ T, epsilon c (width r d R) * totalRate A B T ≤ groupDrift A B f T) :
    0 ≤ drift (network l A) (network l B) (potential f c l) S := by
  by_cases h : ∃ i, 0 < count l S i ∧ count l S i < width r d R
  · obtain ⟨i,hp,hk⟩ := h
    exact mixed_drift f c A B hc hf hlo hbudget hp hk
  let T := Finset.univ.filter fun i ↦ count l S i = width r d R
  apply pure_drift A B f c hc ha hb (T := T) ?_ (hgroup T)
  intro i t
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ht
    exact (count_le l S i).eq_or_lt.resolve_right fun hk ↦ h ⟨i,count_pos ht,hk⟩
  · intro he
    by_contra ht
    exact (count_lt ht).ne he

end CliqueTransfer
end
