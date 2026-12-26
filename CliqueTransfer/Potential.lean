module

public import CliqueTransfer.Counts
public import CliqueTransfer.Interpolation
public import CliqueTransfer.Penalty

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
variable {R : Type} [Fintype R] {r d n : ℕ}
variable (f : State r → ℝ) (c : ℝ)

/-- The score interpolates among the pure configurations. Subtracting the
clique corrections gives positive local drift in every mixed group. -/
def potential (l : Label r d R n) (S : State n) : ℝ :=
  width r d R * extend f (frac l S) - ∑ i, charge c (width r d R) (count l S i)

@[simp] lemma potential_empty (l : Label r d R n) (hf : f ∅ = 0) : potential f c l ∅ = 0 := by
  simp [potential,hf]

@[simp] lemma potential_full [Nonempty R] (l : Label r d R n) :
    potential f c l Finset.univ = (width r d R : ℝ) * f Finset.univ := by simp [potential]

lemma potential_diff [Nonempty R] (l : Label r d R n) (S T : State n) (i : Fin r)
    (he : ∀ j, j ≠ i → count l T j = count l S j) :
    potential f c l T - potential f c l S =
      ((count l T i : ℝ) - count l S i) * slope f (frac l S) i +
        (charge c (width r d R) (count l S i) - charge c (width r d R) (count l T i)) := by
  have hc : (∑ j, charge c (width r d R) (count l S j)) -
      (∑ j, charge c (width r d R) (count l T j)) =
      charge c (width r d R) (count l S i) - charge c (width r d R) (count l T i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hne
      rw [he j hne, sub_self]
    · simp
  have hf := extend_change f (frac l S) (frac l T) i (by
    intro j hj
    simp only [frac, he j hj])
  have hm : (width r d R : ℝ) ≠ 0 := by exact_mod_cast (width_pos r d R).ne'
  have ht : (width r d R : ℝ) * (extend f (frac l T) - extend f (frac l S)) =
      ((count l T i : ℝ) - count l S i) * slope f (frac l S) i := by
    rw [hf]
    change (width r d R : ℝ) * (((count l T i : ℝ) / width r d R -
      (count l S i : ℝ) / width r d R) * _) = _
    field_simp
  unfold potential
  linarith only [hc, ht]

def rise (l : Label r d R n) (S : State n) (i : Fin r) : ℝ :=
  slope f (frac l S) i +
    (charge c (width r d R) (count l S i) - charge c (width r d R) (count l S i + 1))

def fall (l : Label r d R n) (S : State n) (i : Fin r) : ℝ :=
  -slope f (frac l S) i +
    (charge c (width r d R) (count l S i) - charge c (width r d R) (count l S i - 1))

def inc (l : Label r d R n) (S : State n) (x y : Point r d R) : ℝ :=
  potential f c l (move S (l x) (l y)) - potential f c l S

lemma potential_insert [Nonempty R] {l : Label r d R n} {S : State n} {i : Fin r} {t : Slot r d R}
    (ht : l (i,t) ∉ S) :
    potential f c l (insert (l (i,t)) S) - potential f c l S = rise f c l S i := by
  rw [potential_diff f c l _ _ i (fun _ hj ↦ count_insert_other l S t hj), count_insert ht, rise]
  push_cast
  ring

lemma potential_erase [Nonempty R] {l : Label r d R n} {S : State n} {i : Fin r} {t : Slot r d R}
    (ht : l (i,t) ∈ S) :
    potential f c l (S.erase (l (i,t))) - potential f c l S = fall f c l S i := by
  rw [potential_diff f c l _ _ i (fun _ hj ↦ count_erase_other l S t hj), count_erase ht, fall,
    Nat.cast_sub (count_pos ht), Nat.cast_one]
  ring

lemma inc_eq [Nonempty R] (l : Label r d R n) (S : State n) (x y : Point r d R) :
    inc f c l S x y = if l x ∈ S then
        (if l y ∈ S then 0 else rise f c l S y.1)
      else (if l y ∈ S then fall f c l S y.1 else 0) := by
  rcases y with ⟨i,t⟩
  unfold inc move
  by_cases hx : l x ∈ S <;> by_cases hy : l (i,t) ∈ S
  · simp [hx, hy]
  · simpa only [ite_eq_left hx, ite_eq_right hy] using potential_insert f c hy
  · simpa only [ite_eq_right hx, ite_eq_left hy] using potential_erase f c hy
  · simp [hx, hy]

@[simp] lemma inc_self [Nonempty R] (l : Label r d R n) (S : State n) (x : Point r d R) : inc f c l S x x = 0 := by
  rw [inc_eq]
  split <;> simp_all

lemma rise_interval (hc : 0 ≤ c) (l : Label r d R n) (S : State n)
    (i : Fin r) (hk : count l S i < width r d R) :
    slope f (frac l S) i - epsilon c (width r d R) ≤ rise f c l S i ∧
      rise f c l S i ≤ slope f (frac l S) i + epsilon c (width r d R) := by
  unfold rise
  constructor <;> linarith only [abs_le.mp (charge_diff hc hk)]

lemma fall_interval (hc : 0 ≤ c) (l : Label r d R n) (S : State n)
    (i : Fin r) (hk : 0 < count l S i) :
    -slope f (frac l S) i - epsilon c (width r d R) ≤ fall f c l S i ∧
      fall f c l S i ≤ -slope f (frac l S) i + epsilon c (width r d R) := by
  have he := charge_diff hc (show count l S i - 1 < width r d R from
    (Nat.sub_lt hk Nat.one_pos).trans_le (count_le l S i))
  rw [Nat.sub_add_cancel hk] at he
  unfold fall
  constructor <;> linarith only [abs_le.mp he]

lemma inc_bound [Nonempty R] (hc : 0 ≤ c) {lo hi : ℝ}
    (hf : ∀ T, f T ∈ Set.Icc lo hi) (hlo : lo ≤ hi)
    (l : Label r d R n) (S : State n) (x y : Point r d R) :
    |inc f c l S x y| ≤ hi-lo+epsilon c (width r d R) := by
  rcases y with ⟨i,t⟩
  rw [inc_eq]
  have hd := abs_le.mp (slope_bound (frac_range l S) hf i)
  have he := epsilon_nonneg hc (width r d R)
  by_cases hx : l x ∈ S <;> by_cases hy : l (i,t) ∈ S
  · simp only [ite_eq_left hx, ite_eq_left hy, abs_zero]
    linarith
  · simp only [ite_eq_left hx, ite_eq_right hy]
    exact abs_le.mpr ⟨by linarith only [hd, rise_interval f c hc l S i (count_lt hy)],
      by linarith only [hd, rise_interval f c hc l S i (count_lt hy)]⟩
  · simp only [ite_eq_right hx, ite_eq_left hy]
    exact abs_le.mpr ⟨by linarith only [hd, fall_interval f c hc l S i (count_pos hy)],
      by linarith only [hd, fall_interval f c hc l S i (count_pos hy)]⟩
  · simp only [ite_eq_right hx, ite_eq_right hy, abs_zero]
    linarith

lemma potential_singleton [Nonempty R] (l : Label r d R n) (hf : f ∅ = 0)
    (i : Fin r) (t : Slot r d R) :
    potential f c l {l (i,t)} = f {i} - charge c (width r d R) 1 := by
  have h := potential_insert f c (S := ∅) (l := l) (i := i) (t := t) (Finset.notMem_empty _)
  rw [potential_empty f c l hf, sub_zero] at h
  simpa [rise,slope_zero,hf,sub_eq_add_neg] using h

end CliqueTransfer
end
