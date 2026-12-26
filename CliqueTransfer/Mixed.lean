module

public import CliqueTransfer.Drift

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
variable {R : Type} [Fintype R] {r d n : ℕ}
variable (f : State r → ℝ) (c : ℝ)

/-- In a clique with k mutants there are k(m-k) directed edges of each
kind across the cut. -/
lemma local_eq [Nonempty R] (l : Label r d R n) (S : State n) (i : Fin r) :
    localDrift f c l S i = (count l S i : ℝ) * ((width r d R : ℝ) - count l S i) *
      (rise f c l S i + fall f c l S i) := by
  let M := members l S i
  have hc : (Mᶜ.card : ℝ) = (width r d R : ℝ) - count l S i := by
    rw [Finset.card_compl, Nat.cast_sub M.card_le_univ]
    rfl
  have hm (s : Slot r d R) (hs : s ∈ M) : l (i,s) ∈ S :=
    (mem_members _ _ _ _).mp hs
  have hr (s : Slot r d R) (hs : s ∈ Mᶜ) : l (i,s) ∉ S :=
    fun h ↦ Finset.mem_compl.mp hs ((mem_members _ _ _ _).mpr h)
  have hmrow (s : Slot r d R) (hs : s ∈ M) :
      (∑ t : Slot r d R, inc f c l S (i,s) (i,t)) = (Mᶜ.card : ℝ) * rise f c l S i := by
    rw [← Finset.sum_add_sum_compl M]
    have h₁ : ∑ t ∈ M, inc f c l S (i,s) (i,t) = 0 := by
      exact Finset.sum_eq_zero fun t ht ↦ by
        rw [inc_eq, ite_eq_left (hm s hs), ite_eq_left (hm t ht)]
    rw [h₁, zero_add, Finset.sum_congr rfl (g := fun _ ↦ rise f c l S i) (fun t ht ↦ by
      rw [inc_eq, ite_eq_left (hm s hs), ite_eq_right (hr t ht)]), Finset.sum_const,
      nsmul_eq_mul]
  have hrrow (s : Slot r d R) (hs : s ∈ Mᶜ) :
      (∑ t : Slot r d R, inc f c l S (i,s) (i,t)) = (M.card : ℝ) * fall f c l S i := by
    rw [← Finset.sum_add_sum_compl M]
    have h₁ : ∑ t ∈ Mᶜ, inc f c l S (i,s) (i,t) = 0 := by
      exact Finset.sum_eq_zero fun t ht ↦ by
        rw [inc_eq, ite_eq_right (hr s hs), ite_eq_right (hr t ht)]
    rw [h₁, add_zero, Finset.sum_congr rfl (g := fun _ ↦ fall f c l S i) (fun t ht ↦ by
      rw [inc_eq, ite_eq_right (hr s hs), ite_eq_left (hm t ht)]), Finset.sum_const,
      nsmul_eq_mul]
  rw [localDrift, ← Finset.sum_add_sum_compl M, Finset.sum_congr rfl hmrow,
    Finset.sum_congr rfl hrrow, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hc, show M.card = count l S i from rfl]
  ring

/-- Each mixed group contributes the same amount regardless of its composition. -/
lemma mixed_local [Nonempty R] {l : Label r d R n} {S : State n} {i : Fin r} (hp : 0 < count l S i)
    (hk : count l S i < width r d R) : localDrift f c l S i = c := by
  rw [local_eq, rise, fall]
  linarith only [charge_curvature (c := c) hp hk]

lemma local_nonneg [Nonempty R] (hc : 0 ≤ c) (l : Label r d R n) (S : State n) (i : Fin r) : 0 ≤ localDrift f c l S i := by
  rcases (count_le l S i).eq_or_lt with he|hk
  · rw [local_eq, he, sub_self, mul_zero, zero_mul]
  rcases (Nat.zero_le (count l S i)).eq_or_lt with he|hp
  · rw [local_eq, ← he, Nat.cast_zero, zero_mul, zero_mul]
  rw [mixed_local f c hp hk]
  exact hc

/-- If there is a mixed group, its positive drift can cover every redirection. -/
theorem mixed_drift [Nonempty R] (A B : Counts r) (hc : 0 ≤ c) {lo hi : ℝ}
    (hf : ∀ T, f T ∈ Set.Icc lo hi) (hlo : lo ≤ hi)
    (hbudget : 2 * (portsCount r d : ℝ) * (hi-lo+epsilon c (width r d R)) ≤ c)
    {l : Label r d R n} {S : State n} {i : Fin r}
    (hp : 0 < count l S i) (hk : count l S i < width r d R) :
    0 ≤ drift (network l A) (network l B) (potential f c l) S := by
  have h1 : c ≤ ∑ j, localDrift f c l S j := by
    exact (mixed_local f c hp hk).ge.trans
      (Finset.single_le_sum (fun j _ ↦ local_nonneg f c hc l S j) (Finset.mem_univ i))
  let v : ℝ := hi-lo+epsilon c (width r d R)
  have h2 : (∑ _i : Fin r, ∑ _j : Fin r, ∑ _a : Fin d, ∑ _b : Bool, (-2*v)) ≤
      ∑ i, ∑ j, ∑ a, ∑ b, adjustment A B f c l S i j a b :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
        adjustment_lower A B f c hc hf hlo l S i j a b
  have he : (∑ _i : Fin r, ∑ _j : Fin r, ∑ _a : Fin d, ∑ _b : Bool, (-2*v)) =
      -(2 * (portsCount r d : ℝ) * v) := by
    simp [portsCount, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [he] at h2
  rw [drift_eq]
  linarith only [h1,h2,show 2*(portsCount r d : ℝ)*v ≤ c from hbudget]

end CliqueTransfer
end
