module

public import Mathlib

/-!
# Multiaffine interpolation of functions on subsets

A real vector of probabilities defines independent Bernoulli coordinates.
Interpolation takes the average of a function on subsets under this law.
-/

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
variable {I : Type} [DecidableEq I]

/-- The corner belonging to a subset. -/
def corner (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

/-- Mean of a function on subsets of J with independent occupancy. -/
def extendOn (J : Finset I) (f : Finset I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ S ∈ J.powerset, (∏ j ∈ J, if j ∈ S then x j else 1-x j) * f S

lemma extendOn_congr {J : Finset I} {x y : I → ℝ} (h : ∀ j ∈ J, y j = x j)
    (f : Finset I → ℝ) : extendOn J f y = extendOn J f x := by
  unfold extendOn
  refine Finset.sum_congr rfl fun S _ ↦ congrArg (· * f S) ?_
  exact Finset.prod_congr rfl fun j hj ↦ by rw [h j hj]

@[simp] lemma extendOn_empty (f : Finset I → ℝ) (x : I → ℝ) :
    extendOn ∅ f x = f ∅ := by simp [extendOn]

lemma extendOn_insert {i : I} {J : Finset I} (hi : i ∉ J)
    (f : Finset I → ℝ) (x : I → ℝ) :
    extendOn (insert i J) f x = (1-x i) * extendOn J f x +
      x i * extendOn J (fun S ↦ f (insert i S)) x := by
  unfold extendOn
  rw [Finset.sum_powerset_insert hi, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun S hS ↦ ?_)
    (Finset.sum_congr rfl fun S _ ↦ ?_)
  · have h : i ∉ S := fun he ↦ hi (Finset.mem_powerset.mp hS he)
    rw [Finset.prod_insert hi, ite_eq_right h, mul_assoc]
  · rw [Finset.prod_insert hi, ite_eq_left (Finset.mem_insert_self i S), mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j hj ↦ by
      simp [Finset.mem_insert, show j ≠ i from fun e ↦ hi (e ▸ hj)]

/-- Interpolation at a corner amounts to evaluation at the indicated subset. -/
lemma extendOn_corner (J S : Finset I) (f : Finset I → ℝ) :
    extendOn J f (corner S) = f (S ∩ J) := by
  induction J using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i J hi ih =>
    rw [extendOn_insert hi, ih, ih]
    by_cases h : i ∈ S
    · have he : S ∩ insert i J = insert i (S ∩ J) := by
        ext j
        by_cases hj : j = i <;> simp [hj,h]
      simp [corner,h,he]
    · have he : S ∩ insert i J = S ∩ J := by
        ext j
        by_cases hj : j = i <;> simp [hj,h]
      simp [corner,h,he]

lemma extendOn_bounds {lo hi : ℝ} {f : Finset I → ℝ} {x : I → ℝ} (J : Finset I)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ S, f S ∈ Set.Icc lo hi) : extendOn J f x ∈ Set.Icc lo hi := by
  induction J using Finset.induction_on generalizing f with
  | empty => simpa using hf ∅
  | @insert i J hJ ih =>
    rw [extendOn_insert hJ]
    have ha := ih hf
    have hb := ih (f := fun S ↦ f (insert i S)) (fun S ↦ hf (insert i S))
    have hp : 0 ≤ 1-x i := sub_nonneg.mpr (hx i).2
    have hq : 0 ≤ x i := (hx i).1
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left ha.1 hp,
      mul_le_mul_of_nonneg_left hb.1 hq],
      by nlinarith only [mul_le_mul_of_nonneg_left ha.2 hp,
        mul_le_mul_of_nonneg_left hb.2 hq]⟩

variable [Fintype I]

/-- The multiaffine extension on the whole probability cube. -/
def extend (f : Finset I → ℝ) (x : I → ℝ) : ℝ := extendOn Finset.univ f x

/-- The coefficient of coordinate i in the multiaffine extension. -/
def slope (f : Finset I → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  extendOn (Finset.univ.erase i) (fun S ↦ f (insert i S)) x -
    extendOn (Finset.univ.erase i) f x

lemma extend_change (f : Finset I → ℝ) (x y : I → ℝ) (i : I)
    (hy : ∀ j, j ≠ i → y j = x j) :
    extend f y - extend f x = (y i-x i) * slope f x i := by
  unfold extend slope
  conv_lhs =>
    rw [← Finset.insert_erase (Finset.mem_univ i)]
  rw [extendOn_insert (Finset.notMem_erase _ _), extendOn_insert (Finset.notMem_erase _ _)]
  have hr (g : Finset I → ℝ) :
      extendOn (Finset.univ.erase i) g y = extendOn (Finset.univ.erase i) g x :=
    extendOn_congr (fun j hj ↦ hy j (Finset.ne_of_mem_erase hj)) g
  rw [hr, hr]
  ring

@[simp] lemma extend_corner (f : Finset I → ℝ) (S : Finset I) :
    extend f (corner S) = f S := by
  simpa [extend] using extendOn_corner Finset.univ S f

@[simp] lemma extend_zero_corner (f : Finset I → ℝ) :
    extend f (fun _ ↦ 0) = f ∅ :=
  (show (fun _ : I ↦ (0:ℝ)) = corner ∅ from by funext i; simp [corner]) ▸ extend_corner f ∅

@[simp] lemma extend_one_corner (f : Finset I → ℝ) :
    extend f (fun _ ↦ 1) = f Finset.univ :=
  (show (fun _ : I ↦ (1:ℝ)) = corner Finset.univ from by funext i; simp [corner]) ▸
    extend_corner f Finset.univ

lemma slope_bound {lo hi : ℝ} {f : Finset I → ℝ} {x : I → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ S, f S ∈ Set.Icc lo hi) (i : I) :
    |slope f x i| ≤ hi-lo := by
  have ha := extendOn_bounds (Finset.univ.erase i) hx hf
  have hb := extendOn_bounds (Finset.univ.erase i) hx
    (f := fun S ↦ f (insert i S)) (fun S ↦ hf (insert i S))
  rw [slope, abs_le]
  exact ⟨by linarith only [hb.1,ha.2], by linarith only [hb.2,ha.1]⟩

lemma slope_corner (f : Finset I → ℝ) (S : Finset I) (i : I) :
    slope f (corner S) i = f (insert i S) - f (S.erase i) := by
  unfold slope
  rw [extendOn_corner, extendOn_corner]
  have he : S ∩ (Finset.univ.erase i) = S.erase i := by ext j; simp [and_comm]
  have ht : insert i (S.erase i) = insert i S := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [he, ht]

lemma slope_zero (f : Finset I → ℝ) (i : I) : slope f (fun _ ↦ 0) i = f {i} - f ∅ := by
  have he : (fun _ : I ↦ (0:ℝ)) = corner ∅ := by funext j; simp [corner]
  rw [he,slope_corner]
  simp

end CliqueTransfer
end
