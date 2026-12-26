/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Clique transfer from type-specific group graphs

Standalone benchmark for the quantitative transfer and the four-clique application.
The individual Moran process is from Formal Conjectures PRs 11455 and 11481.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace MoranProcess

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- Probability that all vertices are mutant within `t` steps, starting from the mutant set `S`.
The first graph is used by residents and the second by mutants. An isolated parent leaves the
configuration unchanged. The fitness of a mutant is `r` (assumed positive in the Moran model). -/
noncomputable def fixationProbabilityWithin (resident mutant : SimpleGraph V) (r : ℝ≥0) :
    ℕ → Finset V → ℝ≥0∞
  | 0, S => if S = Finset.univ then 1 else 0
  | t + 1, S =>
    if S = Finset.univ then 1 else if S = ∅ then 0 else
      let fitness (v : V) : ℝ≥0∞ := if v ∈ S then r else 1
      (∑ v, fitness v *
        (let neighbors := Finset.univ.filter fun w ↦
          (if v ∈ S then mutant else resident).Adj v w
         if neighbors = ∅ then fixationProbabilityWithin resident mutant r t S else
           (∑ w ∈ neighbors, fixationProbabilityWithin resident mutant r t
              (if v ∈ S then insert w S else S.erase w)) / neighbors.card)) /
        (∑ v, fitness v)

/-- Probability of eventual fixation, as the supremum of the finite-time fixation probabilities. -/
noncomputable def fixationProbability (resident mutant : SimpleGraph V) (r : ℝ≥0)
    (S : Finset V) : ℝ≥0∞ :=
  ⨆ t, fixationProbabilityWithin resident mutant r t S

/-- Probability of fixation starting from a single mutant at a uniformly chosen vertex in a
nonempty population. -/
noncomputable def uniformFixationProbability (resident mutant : SimpleGraph V) (r : ℝ≥0) :
    ℝ≥0∞ :=
  (∑ v, fixationProbability resident mutant r {v}) / Fintype.card V

end MoranProcess

open Filter Topology

noncomputable section
namespace CliqueTransfer
open scoped Classical

section
variable {n : ℕ}

abbrev State (n : ℕ) := Finset (Fin n)
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

/-- The auxiliary notation takes the mutant graph first. The original Moran API
takes the resident graph first. -/
def fix (A B : Graph n) (S : State n) : ℝ :=
  (MoranProcess.fixationProbability B A 1 S).toReal

/-- A neutral birth from parent v to target w. -/
def move (S : State n) (v w : Fin n) : State n :=
  if v ∈ S then insert w S else S.erase w

end

section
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

end

section
variable {r d n : ℕ} {R : Type}

abbrev Slot (r d : ℕ) (R : Type) := (Fin r × Fin d × Bool) ⊕ R
abbrev Point (r d : ℕ) (R : Type) := Fin r × Slot r d R
abbrev Label (r d : ℕ) (R : Type) (n : ℕ) := Point r d R ≃ Fin n
abbrev port (j : Fin r) (a : Fin d) (b : Bool) : Slot r d R := Sum.inl (j,a,b)

abbrev link (W : Counts r) (i j : Fin r) (a : Fin d) : Prop :=
  i ≠ j ∧ a.val < W.weight i j

lemma link_symm {W : Counts r} {i j : Fin r} {a : Fin d} (h : link W i j a) :
    link W j i a := ⟨Ne.symm h.1, W.symm i j ▸ h.2⟩

/-- Redirect the slot of the partner only when its edge copy is active. -/
def target (W : Counts r) (x : Point r d R) (t : Slot r d R) : Point r d R :=
  match x.2 with
  | .inr _ => (x.1,t)
  | .inl (j,a,b) =>
    if link W x.1 j a ∧ t = port j a (!b) then (j,port x.1 a b) else (x.1,t)

@[simp] lemma target_ordinary (W : Counts r) (i : Fin r) (z : R) (t : Slot r d R) :
    target W (i,.inr z) t = (i,t) := rfl

lemma target_port (W : Counts r) (i j : Fin r) (a : Fin d) (b : Bool) (t : Slot r d R) :
    target W (i,port j a b) t =
      if link W i j a ∧ t = port j a (!b) then (j,port i a b) else (i,t) := rfl

lemma target_bridge {W : Counts r} {i j : Fin r} {a : Fin d} (h : link W i j a) (b : Bool) :
    target W ((i,port j a b) : Point r d R) (port j a (!b)) = (j,port i a b) := by
  simp [target_port, h]

@[simp] lemma target_self (W : Counts r) (x : Point r d R) : target W x x.2 = x := by
  rcases x with ⟨i, ⟨j,a,b⟩ | z⟩
  · cases b <;> simp [target, port]
  · rfl

lemma target_injective (W : Counts r) (x : Point r d R) : Function.Injective (target W x) := by
  rcases x with ⟨i, ⟨j,a,b⟩ | z⟩
  · intro s t he
    rw [target_port, target_port] at he
    split_ifs at he with hs ht ht
    · exact hs.2.trans ht.2.symm
    · exact False.elim (hs.1.1 (congrArg Prod.fst he.symm))
    · exact False.elim (ht.1.1 (congrArg Prod.fst he))
    · exact congrArg Prod.snd he
  · exact fun _ _ he ↦ congrArg Prod.snd he

lemma target_back (W : Counts r) (i : Fin r) (s t : Slot r d R)
    (he : target W (i,s) t = (i,t)) : target W (i,t) s = (i,s) := by
  rcases t with ⟨j,a,b⟩ | z
  · rw [target_port, ite_eq_right]
    rintro ⟨hij, rfl⟩
    have hb := target_bridge (R := R) hij (!b)
    rw [Bool.not_not] at hb
    exact hij.1 (congrArg Prod.fst (he.symm.trans hb))
  · rfl

/-- Adjacency in coordinates, excluding the parent's own slot. -/
def linked (W : Counts r) (x y : Point r d R) : Prop :=
  ∃ t, t ≠ x.2 ∧ target W x t = y

lemma linked_symm (W : Counts r) {x y : Point r d R} (he : linked W x y) : linked W y x := by
  obtain ⟨t, ht, rfl⟩ := he
  rcases x with ⟨i,s⟩
  by_cases he : target W (i,s) t = (i,t)
  · rw [he]
    exact ⟨s, Ne.symm ht, target_back W i s t he⟩
  rcases s with ⟨j,a,b⟩ | z
  · rw [target_port] at he
    have hh : link W i j a ∧ t = port j a (!b) := by
      by_contra hh
      exact he (ite_eq_right hh)
    obtain ⟨hij, rfl⟩ := hh
    rw [target_bridge hij]
    refine ⟨port i a (!b), ?_, target_bridge (link_symm hij) b⟩
    cases b <;> simp [port]
  · exact False.elim (he rfl)

/-- The simple graph obtained by exchanging the specified within-clique edges. -/
def network (l : Label r d R n) (W : Counts r) : Graph n where
  Adj v w := linked W (l.symm v) (l.symm w)
  symm := ⟨fun _ _ ↦ linked_symm W⟩
  loopless := ⟨fun v he ↦ by
    obtain ⟨t,ht,he⟩ := he
    exact ht (target_injective W _ (he.trans (target_self W _).symm))⟩

/-- Number of vertices in one clique. -/
abbrev width (r d : ℕ) (R : Type) [Fintype R] := Fintype.card (Slot r d R)

end

section
variable {R : Type} [Fintype R] {r d n : ℕ}

def members (l : Label r d R n) (S : State n) (i : Fin r) : Finset (Slot r d R) :=
  Finset.univ.filter fun t ↦ l (i,t) ∈ S

def count (l : Label r d R n) (S : State n) (i : Fin r) : ℕ := (members l S i).card

def frac (l : Label r d R n) (S : State n) (i : Fin r) : ℝ :=
  count l S i / (width r d R : ℝ)

end

section
variable {I : Type} [DecidableEq I] [Fintype I]

/-- Mean of a function on subsets of J with independent occupancy. -/
def extendOn (J : Finset I) (f : Finset I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ S ∈ J.powerset, (∏ j ∈ J, if j ∈ S then x j else 1-x j) * f S

/-- The multiaffine extension on the whole probability cube. -/
def extend (f : Finset I → ℝ) (x : I → ℝ) : ℝ := extendOn Finset.univ f x

end

/-- Bound on the cost of changing the count by one. -/
def epsilon (c : ℝ) (m : ℕ) : ℝ := c / m * (harmonic m : ℝ)

/-- A bound on the number of redirected parents, counting every reserved port. -/
def portsCount (r d : ℕ) : ℕ := 2*r*r*d

section
variable {r : ℕ} (A B : Counts r)

/-- Expected next value in a transient group configuration. Only changes are
counted. The finite-horizon recursion handles absorbing states separately. -/
def jumpStep (f : State r → ℝ) (S : State r) : ℝ :=
  (∑ i, ∑ j, (rate A B S i j : ℝ) * f (move S i j)) / totalRate A B S

/-- At time zero pay the boundary score. At a transient state with time left,
one transition earns the supplied reward and continues on the jump chain. -/
def horizon (boundary : State r → ℝ) (reward : ℝ) : ℕ → State r → ℝ
  | 0, S => boundary S
  | k+1, S =>
    if S = ∅ ∨ S = Finset.univ then boundary S
    else reward + jumpStep A B (horizon boundary reward k) S

/-- Eventual group fixation as the supremum of finite jump-horizon probabilities. -/
def coarseFix (S : State r) : ℝ :=
  ⨆ k, horizon A B (fun T ↦ if T = Finset.univ then 1 else 0) 0 k S

/-- Expected number of group changes before absorption, obtained from
the increasing truncated expectations. -/
def coarseTime (S : State r) : ℝ :=
  ⨆ k, horizon A B (fun _ ↦ 0) 1 k S

end

variable {r d n : ℕ} {R : Type} [Fintype R]

/-- Maximum expected number of changes in the group chain. -/
def maxSteps (A B : Counts r) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (coarseTime A B)

/-- Total correction budget, with d reserved edge copies per group pair. -/
def correctionBudget (A B : Counts r) (d : ℕ) : ℝ :=
  2 * (portsCount r d : ℝ) * (maxSteps A B + 2)

/-- The multiplier of the neutral 1/n benchmark for a uniform singleton. -/
def multiplier (A B : Graph n) : ℝ :=
  (n : ℝ) * (MoranProcess.uniformFixationProbability B A 1).toReal

/-- Every group has (2rd) reserved vertices and (q+1) ordinary vertices. -/
def familyWidth (r d q : ℕ) : ℕ := r * (d*2) + (q+1)

lemma familyWidth_card (r d q : ℕ) : width r d (Fin (q+1)) = familyWidth r d q := by
  simp [familyWidth,Slot,width]

/-- A labeling for every sufficiently large clique size, indexed by the
number of ordinary vertices minus one. -/
noncomputable def familyLabel (r d q : ℕ) :
    Label r d (Fin (q+1)) (r * familyWidth r d q) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    change r * width r d (Fin (q+1)) = _
    rw [familyWidth_card])

/-- The sequence of simple graphs obtained from the given multigraph. -/
def familyGraph {r : ℕ} (A : Counts r) (d q : ℕ) : Graph (r*familyWidth r d q) :=
  network (familyLabel r d q) A

end CliqueTransfer
end

namespace CliqueTransfer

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

end CliqueTransfer

noncomputable section
namespace CliqueTransfer
open scoped Classical
variable {r d n : ℕ} {R : Type} [Fintype R]

/-- Finite clique transfer for two undirected integer-weighted group networks.

Uniform parent choice and uniform selection from a parent's neighbors are
used in the individual process. The group jump chain weights changes by
the number of copies of the corresponding edges. The theorem bounds the
error at every initial configuration, and the error for a singleton after
multiplying by the number of individuals in its group. -/
theorem transfer_bound [Nonempty R] (l : Label r d R n) (A B : Counts r)
    (ha : A.support.Connected) (hb : B.support.Connected)
    (hA : ∀ i j, A.weight i j ≤ d) (hB : ∀ i j, B.weight i j ≤ d)
    (hn : 2 ≤ n) (hε : epsilon (correctionBudget A B d) (width r d R) ≤ 1) :
    let m := width r d R
    let ε := epsilon (correctionBudget A B d) m
    let f := fix (network l A) (network l B)
    (network l A).Connected ∧ (network l B).Connected ∧
    (network l A).IsRegularOfDegree (m-1) ∧ (network l B).IsRegularOfDegree (m-1) ∧
    (∀ S, |f S - extend (coarseFix A B) (frac l S)| ≤ ε * (maxSteps A B + r)) ∧
    (∀ i s, |(m : ℝ) * f {l (i,s)} - coarseFix A B {i}| ≤ ε * (coarseTime A B {i}+1)) := by
  sorry

/-- Normalized uniform singleton fixation converges to the sum of the group
singleton fixation probabilities for any fixed pair of group graphs. -/
theorem transfer_limit (A B : Counts r) (ha : A.support.Connected) (hb : B.support.Connected)
    (hA : ∀ i j, A.weight i j ≤ d) (hB : ∀ i j, B.weight i j ≤ d) (hr : 2 ≤ r) :
    Tendsto (fun q : ℕ ↦ multiplier (familyGraph A d q) (familyGraph B d q)) atTop
      (𝓝 (∑ i, coarseFix A B {i})) := by
  sorry

/-- A strict mutual advantage in the group chain persists on the individual
graphs once the cliques are sufficiently large. -/
theorem eventual_mutual_advantage (A B : Counts r)
    (ha : A.support.Connected) (hb : B.support.Connected)
    (hA : ∀ i j, A.weight i j ≤ d) (hB : ∀ i j, B.weight i j ≤ d) (hr : 2 ≤ r)
    (hAB : 1 < ∑ i, coarseFix A B {i}) (hBA : 1 < ∑ i, coarseFix B A {i}) :
    ∀ᶠ q : ℕ in atTop,
      1 < multiplier (familyGraph A d q) (familyGraph B d q) ∧
      1 < multiplier (familyGraph B d q) (familyGraph A d q) := by
  sorry

/-- The four possible singleton fixation probabilities for stars centered
at 0 for mutants and 1 for residents. -/
theorem four_group_singletons :
    coarseFix (star 0) (star 1) {0} = 11/28 ∧
    coarseFix (star 0) (star 1) {1} = 4/28 ∧
    coarseFix (star 0) (star 1) {2} = 7/28 ∧
    coarseFix (star 0) (star 1) {3} = 7/28 := by
  sorry

/-- For the four-clique family with the two different star centers, n times
the uniform singleton fixation probability tends to 29/28 in each direction. -/
theorem four_clique_limit :
    Tendsto (fun q : ℕ ↦ multiplier (familyGraph (star 0) 1 q) (familyGraph (star 1) 1 q))
      atTop (𝓝 (29/28 : ℝ)) ∧
    Tendsto (fun q : ℕ ↦ multiplier (familyGraph (star 1) 1 q) (familyGraph (star 0) 1 q))
      atTop (𝓝 (29/28 : ℝ)) := by
  sorry

end CliqueTransfer
end
