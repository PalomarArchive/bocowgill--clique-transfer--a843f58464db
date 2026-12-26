module

public import Mathlib

@[expose] public section

noncomputable section
namespace CliqueTransfer
variable {c : ℝ}

/-- The increment of k ↦ k H_k is 1 + H_k. -/
private lemma weighted_harmonic_succ (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * harmonic (k+1) =
      k * (harmonic k : ℝ) + harmonic k + 1 := by
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, mul_add,
    mul_inv_cancel₀ (by positivity : ((k+1:ℕ):ℝ) ≠ 0), Nat.cast_add, Nat.cast_one]
  ring

private lemma hmono : Monotone fun k : ℕ ↦ (harmonic k : ℝ) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  exact le_add_of_nonneg_right (by positivity)

/-- The harmonic correction used in the finite-population estimate. -/
def charge (c : ℝ) (m k : ℕ) : ℝ :=
  c / m * ((m : ℝ) * harmonic m - k * (harmonic k : ℝ) -
    ((m-k : ℕ) : ℝ) * harmonic (m-k))

@[simp] lemma charge_zero (m : ℕ) : charge c m 0 = 0 := by simp [charge]
@[simp] lemma charge_full (m : ℕ) : charge c m m = 0 := by simp [charge]

lemma charge_succ {m k : ℕ} (hk : k < m) :
    charge c m (k+1) - charge c m k =
    c / m * ((harmonic (m-(k+1)) : ℝ) - harmonic k) := by
  have ht := weighted_harmonic_succ (m - (k+1))
  rw [show m-(k+1)+1=m-k by omega] at ht
  unfold charge
  rw [weighted_harmonic_succ k, ht]
  ring

/-- Bound on the cost of changing the count by one. -/
def epsilon (c : ℝ) (m : ℕ) : ℝ := c / m * (harmonic m : ℝ)

lemma epsilon_nonneg (hc : 0 ≤ c) (m : ℕ) : 0 ≤ epsilon c m := by
  have h : 0 ≤ (harmonic m : ℝ) := by simpa using hmono (Nat.zero_le m)
  exact mul_nonneg (div_nonneg hc (by positivity)) h

lemma charge_diff {m k : ℕ} (hc : 0 ≤ c) (hk : k < m) :
    |charge c m (k+1) - charge c m k| ≤ epsilon c m := by
  rw [charge_succ hk, abs_mul, abs_of_nonneg (div_nonneg hc (by positivity))]
  have pos (s : ℕ) : 0 ≤ (harmonic s : ℝ) := by simpa using hmono (Nat.zero_le s)
  have hb : |(harmonic (m-(k+1)) : ℝ) - harmonic k| ≤ harmonic m :=
    abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (pos k)).trans (hmono (Nat.sub_le _ _)),
        (sub_le_self _ (pos _)).trans (hmono hk.le)⟩
  exact mul_le_mul_of_nonneg_left hb (div_nonneg hc (by positivity))

lemma charge_upper (hc : 0 ≤ c) (m k : ℕ) :
    charge c m k ≤ (m : ℝ) * epsilon c m := by
  have pos (s : ℕ) : 0 ≤ (harmonic s : ℝ) := by simpa using hmono (Nat.zero_le s)
  unfold charge epsilon
  rw [show (m : ℝ) * (c / m * (harmonic m : ℝ)) = c / m * ((m : ℝ) * harmonic m) by ring]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hc (by positivity))
  have h1 := mul_nonneg (Nat.cast_nonneg k) (pos k)
  have h2 := mul_nonneg (Nat.cast_nonneg (m-k)) (pos (m-k))
  linarith only [h1,h2]

/-- The unnormalized within-clique drift of the negative correction is
constant on all mixed counts. -/
lemma charge_curvature {m k : ℕ} (hp : 0 < k) (hk : k < m) :
    (k : ℝ) * ((m : ℝ) - k) *
      ((charge c m k - charge c m (k+1)) + (charge c m k - charge c m (k-1))) = c := by
  have hu := charge_succ (c := c) (show k-1 < m by omega)
  rw [Nat.sub_add_cancel hp] at hu
  have hd := charge_succ (c := c) hk
  have h1 := harmonic_succ (k-1)
  rw [Nat.sub_add_cancel hp] at h1
  have h2 := harmonic_succ (m-(k+1))
  rw [show m-(k+1)+1=m-k by omega] at h2
  rw [h1, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast] at hd
  rw [h2, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_sub hk.le] at hu
  rw [← neg_sub (charge c m (k+1)), hd, hu]
  have hk' : (k : ℝ) < m := by exact_mod_cast hk
  have hm : 0 < m := by omega
  have ht : (0:ℝ) < (m:ℝ) - k := sub_pos.mpr hk'
  field_simp
  ring

end CliqueTransfer
end
