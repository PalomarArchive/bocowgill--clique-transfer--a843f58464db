module

public import CliqueTransfer.Macro

/-!
# Regular graph realization by edge exchanges

Every possible ordered group pair has a fixed number of reserved pairs of
ports. Present edge copies redirect the two port-to-port replacements to
the other group. An unused pair retains its original within-clique edge.
-/

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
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

@[simp] lemma network_adj (l : Label r d R n) (W : Counts r) (x y : Point r d R) :
    (network l W).Adj (l x) (l y) ↔ linked W x y := by
  change linked W (l.symm (l x)) (l.symm (l y)) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma network_connected [Nonempty R] (l : Label r d R n) (W : Counts r)
    (hs : W.support.Connected) (hd : ∀ i j, W.weight i j ≤ d) :
    (network l W).Connected := by
  obtain ⟨z⟩ := ‹Nonempty R›
  have home (i : Fin r) (s : Slot r d R) :
      (network l W).Reachable (l (i,.inr z)) (l (i,s)) := by
    by_cases hs : s = .inr z
    · rw [hs]
    exact SimpleGraph.Adj.reachable ((network_adj _ _ _ _).mpr ⟨s, hs, rfl⟩)
  have bridges (i j : Fin r) (he : W.support.Adj i j) :
      (network l W).Reachable (l (i,.inr z)) (l (j,.inr z)) := by
    have hw : 0 < W.weight i j := he
    let a : Fin d := ⟨0, hw.trans_le (hd i j)⟩
    have hlink : link W i j a := ⟨he.ne, hw⟩
    have hadj := (network_adj l W (i,port j a true) (j,port i a true)).mpr
      ⟨port j a false, by simp [port], target_bridge hlink true⟩
    exact (home i _).trans (hadj.reachable.trans (home j _).symm)
  have groupReach (i j : Fin r) : (network l W).Reachable (l (i,.inr z)) (l (j,.inr z)) := by
    have h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hs.preconnected i j)
    induction h with
    | refl => rfl
    | tail _ he ih => exact ih.trans (bridges _ _ he)
  have : Nonempty (Fin n) := ⟨l (Classical.choice hs.nonempty,.inr z)⟩
  constructor
  intro u v
  obtain ⟨⟨i,s⟩, rfl⟩ := l.surjective u
  obtain ⟨⟨j,t⟩, rfl⟩ := l.surjective v
  exact (home i s).symm.trans ((groupReach i j).trans (home j t))

private lemma label_target_injective (l : Label r d R n) (W : Counts r) (x : Point r d R) :
    Function.Injective (fun t ↦ l (target W x t)) :=
  l.injective.comp (target_injective W x)

variable [Fintype R]

/-- Number of vertices in one clique. -/
abbrev width (r d : ℕ) (R : Type) [Fintype R] := Fintype.card (Slot r d R)

lemma network_nbr (l : Label r d R n) (W : Counts r) (x : Point r d R) :
    nbr (network l W) (l x) =
    (Finset.univ.erase x.2).image (fun t ↦ l (target W x t)) := by
  ext v
  obtain ⟨y,rfl⟩ := l.surjective v
  simp [nbr, linked]

lemma network_regular (l : Label r d R n) (W : Counts r) :
    (network l W).IsRegularOfDegree (width r d R - 1) := by
  intro u
  obtain ⟨x,rfl⟩ := l.surjective u
  have he : (network l W).neighborFinset (l x) = nbr (network l W) (l x) := by
    ext w
    simp [nbr]
  rw [SimpleGraph.degree, he, network_nbr,
    Finset.card_image_of_injective _ (label_target_injective l W x),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- Self replacement has zero drift, so the slot sum can include it. -/
lemma network_row (l : Label r d R n) (W : Counts r) (x : Point r d R)
    (f : Fin n → ℝ) (hf : f (l x) = 0) :
    ∑ w ∈ nbr (network l W) (l x), f w = ∑ t : Slot r d R, f (l (target W x t)) := by
  rw [network_nbr, Finset.sum_image (label_target_injective l W x).injOn,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), target_self, hf, sub_zero]

end CliqueTransfer
end
