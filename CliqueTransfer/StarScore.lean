module

public import CliqueTransfer.Macro

/-!
# Exact four-group calculation

The two graphs on the groups are stars with centers at 0 and 1.
The rational solution of the finite Dirichlet system is verified by
exhaustively checking its sixteen equations in the kernel.
-/

@[expose] public section

@[expose] public section

namespace CliqueTransfer
open scoped BigOperators

/-- The four-vertex star with a specified center, and unit edge multiplicities. -/
def star (h : Fin 4) : Counts 4 where
  weight i j := if i ≠ j ∧ (i = h ∨ j = h) then 1 else 0
  symm i j := by
    by_cases active : i ≠ j ∧ (i = h ∨ j = h)
    · have reverse : j ≠ i ∧ (j = h ∨ i = h) := ⟨Ne.symm active.1, active.2.symm⟩
      exact (ite_eq_left active).trans (ite_eq_left reverse).symm
    · have reverse : ¬ (j ≠ i ∧ (j = h ∨ i = h)) :=
        fun hji ↦ active ⟨Ne.symm hji.1, hji.2.symm⟩
      exact (ite_eq_right active).trans (ite_eq_right reverse).symm
  diag i := by simp

theorem star_connected (h : Fin 4) : (star h).support.Connected := by
  have hh (i : Fin 4) : (star h).support.Reachable h i := by
    by_cases hi : i = h
    · subst i
      exact ⟨SimpleGraph.Walk.nil⟩
    · apply SimpleGraph.Adj.reachable
      change 0 < (if h ≠ i ∧ (h = h ∨ i = h) then 1 else 0)
      simp [Ne.symm hi]
  constructor
  exact fun i j ↦ (hh i).symm.trans (hh j)

theorem star_bound (h i j : Fin 4) : (star h).weight i j ≤ 1 := by
  simp only [star]
  split <;> omega

def occupancyBit (S : State 4) (i : Fin 4) : ℚ := if i ∈ S then 1 else 0

/-- The rational score with full value one, in the order mutant center,
resident center, then the two other groups. -/
def starScore (a b : Fin 4) (S : State 4) : ℚ :=
  let x  := occupancyBit S a
  let y  := occupancyBit S b
  let z  := occupancyBit S 2
  let w  := occupancyBit S 3
  (11*x + 4*y + 7*(z+w) + x*y - 4*x*(z+w) + 3*y*(z+w) -
    2*z*w - x*y*(z+w) + 2*(x+y)*z*w) / 28

private theorem star_equations₀₁ :
    ∀ S : State 4, (∑ i, ∑ j, (rate (star 0) (star 1) S i j : ℚ) *
        (starScore 0 1 (move S i j)-starScore 0 1 S)) = 0 := by
  decide +kernel

private theorem star_equations₁₀ :
    ∀ S : State 4, (∑ i, ∑ j, (rate (star 1) (star 0) S i j : ℚ) *
        (starScore 1 0 (move S i j)-starScore 1 0 S)) = 0 := by
  decide +kernel

private lemma starScore_empty (a b : Fin 4) : starScore a b ∅ = 0 := by
  simp [starScore,occupancyBit]

private lemma starScore_full (a b : Fin 4) : starScore a b Finset.univ = 1 := by
  norm_num [starScore,occupancyBit]

private lemma starScore_is_fix (a b : Fin 4)
    (h : ∀ S, (∑ i, ∑ j, (rate (star a) (star b) S i j : ℚ) *
          (starScore a b (move S i j)-starScore a b S)) = 0) :
    groupFix (star a) (star b) (star_connected b) =
      fun S ↦ (starScore a b S : ℝ) := by
  apply dirichlet_injective (star a) (star b) (star_connected b)
  funext S
  rw [dirichlet_apply,dirichlet_apply]
  rcases eq_or_ne S ∅ with rfl | h₀
  · simp [starScore_empty]
  rcases eq_or_ne S Finset.univ with rfl | h₁
  · simp [starScore_full]
  rw [ite_eq_right (not_or.mpr ⟨h₀,h₁⟩), ite_eq_right (not_or.mpr ⟨h₀,h₁⟩),
    groupFix_harmonic, groupDrift_apply]
  exact_mod_cast (h S).symm

theorem star_fix_01 : groupFix (star 0) (star 1) (star_connected 1) =
    fun S ↦ (starScore 0 1 S : ℝ) :=
  starScore_is_fix 0 1 star_equations₀₁

theorem star_fix_10 : groupFix (star 1) (star 0) (star_connected 0) =
    fun S ↦ (starScore 1 0 S : ℝ) :=
  starScore_is_fix 1 0 star_equations₁₀

theorem star_sum_01 : (∑ i, groupFix (star 0) (star 1) (star_connected 1) {i}) = 29/28 := by
  rw [star_fix_01]
  norm_num [Fin.sum_univ_four,starScore,occupancyBit,Fin.ext_iff]

theorem star_sum_10 : (∑ i, groupFix (star 1) (star 0) (star_connected 0) {i}) = 29/28 := by
  rw [star_fix_10]
  norm_num [Fin.sum_univ_four,starScore,occupancyBit,Fin.ext_iff]

end CliqueTransfer
