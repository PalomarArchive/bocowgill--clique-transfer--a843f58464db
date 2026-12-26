module

public import CliqueTransfer.Compare

/-!
# The finite group chain

There is one oriented replacement for each copy of an edge in the graph used
by the parent. Rates are edge counts. At a mixed configuration the embedded
jump chain chooses uniformly from the copies that change a type.
-/

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
variable {r : ℕ}

/-- A finite loopless undirected multigraph given by edge multiplicities. -/
structure Counts (r : ℕ) where
  weight : Fin r → Fin r → ℕ
  symm : ∀ i j, weight i j = weight j i
  diag : ∀ i, weight i i = 0

/-- The graph that records which edge multiplicities are positive. -/
def Counts.support (A : Counts r) : Graph r where
  Adj i j := 0 < A.weight i j
  symm := ⟨fun i j h ↦ A.symm i j ▸ h⟩
  loopless := ⟨fun i ↦ by simp [A.diag]⟩

/-- Rate of changes from a parent in group i to a target in group j. The first
multigraph is used by mutants and the second by residents. -/
def rate (A B : Counts r) (S : State r) (i j : Fin r) : ℕ :=
  if i ∈ S then (if j ∈ S then 0 else A.weight i j)
  else (if j ∈ S then B.weight i j else 0)

/-- Sum of the rates of actual changes. -/
def totalRate (A B : Counts r) (S : State r) : ℝ :=
  ∑ i, ∑ j, (rate A B S i j : ℝ)

lemma totalRate_nonneg (A B : Counts r) (S : State r) : 0 ≤ totalRate A B S := by
  unfold totalRate
  positivity

/-- The unnormalized generator on the group configurations. -/
def groupDrift (A B : Counts r) : (State r → ℝ) →ₗ[ℝ] (State r → ℝ) where
  toFun f S := ∑ i, ∑ j, (rate A B S i j : ℝ) * (f (move S i j) - f S)
  map_add' f g := by
    funext S
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  map_smul' c f := by
    funext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma groupDrift_apply (A B : Counts r) (f : State r → ℝ) (S : State r) :
    groupDrift A B f S = ∑ i, ∑ j, (rate A B S i j : ℝ) * (f (move S i j) - f S) :=
  rfl

@[simp] lemma groupDrift_const (A B : Counts r) (c : ℝ) : groupDrift A B (fun _ ↦ c) = 0 := by
  funext S
  simp [groupDrift_apply]

@[simp] lemma groupDrift_empty (A B : Counts r) (f : State r → ℝ) :
    groupDrift A B f ∅ = 0 := by simp [groupDrift_apply, rate]

@[simp] lemma groupDrift_full (A B : Counts r) (f : State r → ℝ) :
    groupDrift A B f Finset.univ = 0 := by simp [groupDrift_apply, rate]

@[simp] lemma totalRate_empty (A B : Counts r) : totalRate A B ∅ = 0 := by simp [totalRate, rate]
@[simp] lemma totalRate_full (A B : Counts r) : totalRate A B Finset.univ = 0 := by
  simp [totalRate, rate]

/-- Maximum principle for the finite Dirichlet problem. A maximizing state
with the fewest mutants must be a boundary state, since a death edge exists. -/
lemma group_maximum {A B : Counts r} (hb : B.support.Connected) {f : State r → ℝ}
    (hd : ∀ S, 0 ≤ groupDrift A B f S)
    {c : ℝ} (h₀ : f ∅ ≤ c) (h₁ : f Finset.univ ≤ c) (T : State r) : f T ≤ c := by
  obtain ⟨U, _, hu⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let K := Finset.univ.filter fun R : State r ↦ f R = f U
  have hU : U ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image K Finset.card ⟨U,hU⟩
  have he : f S = f U := (Finset.mem_filter.mp hS).2
  have hmax (R) : f R ≤ f S := (hu R (Finset.mem_univ _)).trans_eq he.symm
  refine (hmax T).trans ?_
  by_cases hs₀ : S = ∅
  · exact hs₀.symm ▸ h₀
  by_cases hs₁ : S = Finset.univ
  · exact hs₁.symm ▸ h₁
  obtain ⟨i, hi, j, hj, hji⟩ := death_edge hb hs₀ hs₁
  have hj' := Finset.mem_compl.mp hj
  have hstrict : f (S.erase i) < f S := by
    refine lt_of_le_of_ne (hmax _) fun heq ↦ ?_
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans he⟩))
  have hpos : 0 < (rate A B S j i : ℝ) := by
    rw [rate, ite_eq_right hj', ite_eq_left hi]
    exact_mod_cast (show 0 < B.weight j i from hji)
  have hterm (u v) : (rate A B S u v : ℝ) * (f (move S u v) - f S) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hmax _))
  refine False.elim ((hd S).not_gt ?_)
  rw [groupDrift_apply]
  refine Finset.sum_neg' (fun u _ ↦ Finset.sum_nonpos fun v _ ↦ hterm u v)
    ⟨j, Finset.mem_univ _, Finset.sum_neg' (fun v _ ↦ hterm j v)
      ⟨i, Finset.mem_univ _, ?_⟩⟩
  rw [move, ite_eq_right hj']
  exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr hstrict)

/-- Give the value at the two absorbing configurations and the drift elsewhere. -/
def dirichlet (A B : Counts r) : (State r → ℝ) →ₗ[ℝ] (State r → ℝ) where
  toFun f S := if S = ∅ ∨ S = Finset.univ then f S else groupDrift A B f S
  map_add' f g := by
    funext S
    split <;> simp_all
  map_smul' c f := by
    funext S
    split <;> simp_all

lemma dirichlet_apply (A B : Counts r) (f : State r → ℝ) (S : State r) :
    dirichlet A B f S = if S = ∅ ∨ S = Finset.univ then f S else groupDrift A B f S :=
  rfl

lemma dirichlet_injective (A B : Counts r) (hb : B.support.Connected) :
    Function.Injective (dirichlet A B) := by
  intro f g he
  have hzero : dirichlet A B (f-g) = 0 := by rw [map_sub, he, sub_self]
  have h1 (S) := congrFun hzero S
  simp only [dirichlet_apply, Pi.zero_apply] at h1
  have hb₀ : (f-g) ∅ = 0 := by simpa using h1 ∅
  have hb₁ : (f-g) Finset.univ = 0 := by simpa using h1 Finset.univ
  have hD (S) : groupDrift A B (f-g) S = 0 := by
    rcases eq_or_ne S ∅ with rfl | h₀
    · simp
    rcases eq_or_ne S Finset.univ with rfl | h₁
    · simp
    simpa [h₀, h₁] using h1 S
  have hf (S) := group_maximum hb (fun S ↦ (hD S).ge) hb₀.le hb₁.le S
  have hg (S) : (-(f-g)) S ≤ 0 := group_maximum hb
    (fun S ↦ by rw [map_neg, Pi.neg_apply, hD, neg_zero])
    (by simp [hb₀]) (by simp [hb₁]) S
  funext S
  have hh := le_antisymm (hf S) (neg_nonpos.mp (hg S))
  exact sub_eq_zero.mp hh

lemma dirichlet_surjective (A B : Counts r) (hb : B.support.Connected) :
    Function.Surjective (dirichlet A B) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp (dirichlet_injective A B hb)

def solve (A B : Counts r) (hb : B.support.Connected) (rhs : State r → ℝ) : State r → ℝ :=
  Classical.choose (dirichlet_surjective A B hb rhs)

theorem solve_spec (A B : Counts r) (hb : B.support.Connected) (rhs : State r → ℝ) :
    dirichlet A B (solve A B hb rhs) = rhs :=
  Classical.choose_spec (dirichlet_surjective A B hb rhs)

/-- Group-chain fixation probability, specified by its finite Dirichlet problem.
The generator divided by the total change rate is the jump chain minus the identity. -/
def groupFix (A B : Counts r) (hb : B.support.Connected) : State r → ℝ :=
  solve A B hb fun S ↦ if S = Finset.univ then 1 else 0

/-- The solution of the Poisson equation for the expected number of changes
until the embedded jump chain first hits extinction or fixation. -/
def groupTime (A B : Counts r) (hb : B.support.Connected) : State r → ℝ :=
  solve A B hb fun S ↦ -totalRate A B S

@[simp] lemma groupFix_empty (A B : Counts r) (hb : B.support.Connected) :
    groupFix A B hb ∅ = 0 := by
  let : Nonempty (Fin r) := hb.nonempty
  simpa [groupFix, dirichlet_apply, Ne.symm Finset.univ_nonempty.ne_empty] using
    congrFun (solve_spec A B hb (fun S ↦ if S = Finset.univ then 1 else 0)) ∅

@[simp] lemma groupFix_full (A B : Counts r) (hb : B.support.Connected) :
    groupFix A B hb Finset.univ = 1 := by
  simpa [groupFix, dirichlet_apply] using
    congrFun (solve_spec A B hb (fun S ↦ if S = Finset.univ then 1 else 0)) Finset.univ

lemma groupFix_harmonic (A B : Counts r) (hb : B.support.Connected) (S : State r) :
    groupDrift A B (groupFix A B hb) S = 0 := by
  by_cases h₀ : S = ∅
  · simp [h₀]
  by_cases h₁ : S = Finset.univ
  · simp [h₁]
  simpa [groupFix, dirichlet_apply, h₀, h₁] using
    congrFun (solve_spec A B hb (fun S ↦ if S = Finset.univ then 1 else 0)) S

@[simp] lemma groupTime_empty (A B : Counts r) (hb : B.support.Connected) :
    groupTime A B hb ∅ = 0 := by
  simpa [groupTime, dirichlet_apply] using
    congrFun (solve_spec A B hb (fun S ↦ -totalRate A B S)) ∅

@[simp] lemma groupTime_full (A B : Counts r) (hb : B.support.Connected) :
    groupTime A B hb Finset.univ = 0 := by
  simpa [groupTime, dirichlet_apply] using
    congrFun (solve_spec A B hb (fun S ↦ -totalRate A B S)) Finset.univ

lemma groupTime_poisson (A B : Counts r) (hb : B.support.Connected) (S : State r) :
    groupDrift A B (groupTime A B hb) S = -totalRate A B S := by
  by_cases h₀ : S = ∅
  · simp [h₀]
  by_cases h₁ : S = Finset.univ
  · simp [h₁]
  simpa [groupTime, dirichlet_apply, h₀, h₁] using
    congrFun (solve_spec A B hb (fun S ↦ -totalRate A B S)) S

lemma groupFix_bounds (A B : Counts r) (hb : B.support.Connected) (S : State r) :
    groupFix A B hb S ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨neg_nonpos.mp (group_maximum hb (f := -(groupFix A B hb))
       (fun T ↦ by rw [map_neg, Pi.neg_apply, groupFix_harmonic, neg_zero])
       (by simp) (by simp) S), ?_⟩
  exact group_maximum hb (fun T ↦ (groupFix_harmonic A B hb T).ge) (by simp) (by simp) S

lemma groupTime_nonneg (A B : Counts r) (hb : B.support.Connected) (S : State r) :
    0 ≤ groupTime A B hb S := by
  apply neg_nonpos.mp
  exact group_maximum hb (f := -(groupTime A B hb))
    (fun T ↦ by rw [map_neg, Pi.neg_apply, groupTime_poisson, neg_neg]
                exact totalRate_nonneg A B T)
    (by simp) (by simp) S

/-- The largest value of the Poisson solution. -/
def timeBound (A B : Counts r) (hb : B.support.Connected) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (groupTime A B hb)

lemma groupTime_le (A B : Counts r) (hb : B.support.Connected) (S : State r) :
    groupTime A B hb S ≤ timeBound A B hb :=
  Finset.le_sup' (groupTime A B hb) (Finset.mem_univ S)

lemma timeBound_nonneg (A B : Counts r) (hb : B.support.Connected) :
    0 ≤ timeBound A B hb := (groupTime_nonneg A B hb ∅).trans (groupTime_le A B hb ∅)

end CliqueTransfer
end
