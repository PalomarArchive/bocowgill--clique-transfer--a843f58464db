module

public import CliqueTransfer.RealStep

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical ENNReal
variable {n d : ℕ}

lemma card_nbr {G : Graph n} (hd : G.IsRegularOfDegree d) (v : Fin n) :
    (nbr G v).card = d := by
  have h : nbr G v = G.neighborFinset v := by ext w; simp [nbr]
  rw [h]
  exact hd v

private lemma drift_fix (hn : 2 ≤ n) {A B : Graph n} (ha : A.Connected) (hb : B.Connected)
    (hd : A.IsRegularOfDegree d) (he : B.IsRegularOfDegree d) (S : State n) :
    drift A B (fix A B) S = 0 := by
  by_cases h₀ : S = ∅
  · simp [drift, move, h₀]
  by_cases h₁ : S = Finset.univ
  · simp [drift, move, h₁]
  have cn (v : Fin n) : (nbr (if v ∈ S then A else B) v).card = d :=
    by
      by_cases hv : v ∈ S
      · rw [ite_eq_left hv, card_nbr hd]
      · rw [ite_eq_right hv, card_nbr he]
  have h := fix_real_step hn ha hb S h₀ h₁
  simp only [cn, ← Finset.sum_div] at h
  have hpos : (0:ℝ) < d := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨i⟩ := ‹Nontrivial (Fin n)›.to_nonempty
    obtain ⟨j, hj⟩ := ha.preconnected.exists_adj_of_nontrivial i
    rw [← card_nbr hd i]
    exact_mod_cast Finset.card_pos.mpr (show (nbr A i).Nonempty from
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := (eq_div_iff hpos.ne').mp ((eq_div_iff hn'.ne').mp h)
  simp only [drift, move, Finset.sum_sub_distrib, Finset.sum_const, cn,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [ht]

lemma death_edge {B : Graph n} (hb : B.Connected) {S : State n}
    (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) : ∃ i ∈ S, ∃ j ∈ Sᶜ, B.Adj j i := by
  by_contra! h
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h₀
  apply h₁
  refine Finset.eq_univ_of_forall fun j ↦ ?_
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hb.preconnected i j)
  induction hr with
  | refl => exact hi
  | tail _ ha ih =>
    exact Classical.byContradiction fun hj ↦ h _ ih _ (Finset.mem_compl.mpr hj) ha.symm

/-- A subharmonic function on this finite state space takes its maximum on
the absorbing states. Among maximizers, choose one with the fewest mutants. -/
private theorem maximum_principle {A B : Graph n} (hb : B.Connected)
    {U : State n → ℝ} (hd : ∀ S, 0 ≤ drift A B U S)
    (h₀ : U ∅ ≤ 0) (h₁ : U Finset.univ ≤ 0) (T : State n) : U T ≤ 0 := by
  obtain ⟨W, _, hw⟩ := Finset.exists_max_image Finset.univ U Finset.univ_nonempty
  let M := Finset.univ.filter fun R : State n ↦ U R = U W
  have hw' : W ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨S, hs, hmin⟩ := Finset.exists_min_image M Finset.card ⟨W, hw'⟩
  have he : U S = U W := (Finset.mem_filter.mp hs).2
  have hmax (R) : U R ≤ U S := (hw R (Finset.mem_univ _)).trans_eq he.symm
  refine (hmax T).trans ?_
  by_cases hs₀ : S = ∅
  · exact hs₀.symm ▸ h₀
  by_cases hs₁ : S = Finset.univ
  · exact hs₁.symm ▸ h₁
  obtain ⟨i, hi, j, hj, hji⟩ := death_edge hb hs₀ hs₁
  have hstrict : U (S.erase i) < U S := by
    refine lt_of_le_of_ne (hmax _) fun heq ↦ ?_
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans he⟩))
  have hmem : i ∈ nbr (if j ∈ S then A else B) j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [ite_eq_right (Finset.mem_compl.mp hj)]⟩
  refine False.elim ((hd S).not_gt ?_)
  exact Finset.sum_neg' (fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ sub_nonpos.mpr (hmax _))
    ⟨j, Finset.mem_univ _, Finset.sum_neg' (fun _ _ ↦ sub_nonpos.mpr (hmax _))
      ⟨i, hmem, by simpa only [move, ite_eq_right (Finset.mem_compl.mp hj)] using
        sub_neg.mpr hstrict⟩⟩

/-- Compare a potential with the actual finite-horizon supremum. -/
theorem comparison (hn : 2 ≤ n) {A B : Graph n} (ha : A.Connected) (hb : B.Connected)
    (hd : A.IsRegularOfDegree d) (he : B.IsRegularOfDegree d) (U : State n → ℝ)
    (hu : ∀ S, 0 ≤ drift A B U S) (h₀ : U ∅ = 0) (T : State n) :
    U T ≤ U Finset.univ * fix A B T := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  apply sub_nonpos.mp
  refine maximum_principle (A := A) hb (U := fun S ↦ U S - U Finset.univ * fix A B S)
    (fun S ↦ ?_) (by simp [h₀, fix]) (by simp [fix]) T
  have h : drift A B (fun R ↦ U R - U Finset.univ * fix A B R) S =
      drift A B U S - U Finset.univ * drift A B (fix A B) S := by
    simp only [drift, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, drift_fix hn ha hb hd he, mul_zero, sub_zero]
  exact hu S

end CliqueTransfer
end
