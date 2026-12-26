module

public import CliqueTransfer.Geometry

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
variable {R : Type} [Fintype R] {r d n : ℕ}

lemma width_pos (r d : ℕ) (R : Type) [Fintype R] [Nonempty R] : 0 < width r d R := by
  let : Nonempty (Slot r d R) := ⟨Sum.inr (Classical.choice ‹Nonempty R›)⟩
  exact Fintype.card_pos

def members (l : Label r d R n) (S : State n) (i : Fin r) : Finset (Slot r d R) :=
  Finset.univ.filter fun t ↦ l (i,t) ∈ S

@[simp] lemma mem_members (l : Label r d R n) (S : State n) (i : Fin r) (t : Slot r d R) :
    t ∈ members l S i ↔ l (i,t) ∈ S := by simp [members]

def count (l : Label r d R n) (S : State n) (i : Fin r) : ℕ := (members l S i).card

def frac (l : Label r d R n) (S : State n) (i : Fin r) : ℝ :=
  count l S i / (width r d R : ℝ)

lemma count_le (l : Label r d R n) (S : State n) (i : Fin r) : count l S i ≤ width r d R :=
  (members l S i).card_le_univ

lemma frac_range [Nonempty R] (l : Label r d R n) (S : State n) (i : Fin r) :
    frac l S i ∈ Set.Icc (0:ℝ) 1 := by
  unfold frac
  refine ⟨by positivity, (div_le_one (by exact_mod_cast width_pos r d R)).mpr ?_⟩
  exact_mod_cast count_le l S i

lemma count_pos {l : Label r d R n} {S : State n} {i : Fin r} {t : Slot r d R}
    (h : l (i,t) ∈ S) : 0 < count l S i :=
  Finset.card_pos.mpr ⟨t, (mem_members _ _ _ _).mpr h⟩

lemma count_lt {l : Label r d R n} {S : State n} {i : Fin r} {t : Slot r d R}
    (h : l (i,t) ∉ S) : count l S i < width r d R := by
  refine lt_of_le_of_ne (count_le l S i) fun he ↦ ?_
  have he' : members l S i = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).mp he
  exact h ((mem_members _ _ _ _).mp (he'.symm ▸ Finset.mem_univ t))

@[simp] lemma count_empty (l : Label r d R n) (i : Fin r) : count l ∅ i = 0 := by
  simp [count, members]

@[simp] lemma count_full (l : Label r d R n) (i : Fin r) :
    count l Finset.univ i = width r d R := by simp [count, members, width]

@[simp] lemma frac_empty (l : Label r d R n) : frac l ∅ = fun _ ↦ 0 := by
  funext i
  simp [frac]

@[simp] lemma frac_full [Nonempty R] (l : Label r d R n) : frac l Finset.univ = fun _ ↦ 1 := by
  funext i
  rw [frac, count_full, div_self (by exact_mod_cast (width_pos r d R).ne')]

lemma count_insert {l : Label r d R n} {S : State n} {i : Fin r} {t : Slot r d R}
    (h : l (i,t) ∉ S) : count l (insert (l (i,t)) S) i = count l S i + 1 := by
  have he : members l (insert (l (i,t)) S) i = insert t (members l S i) := by
    ext u
    simp
  rw [count, he, Finset.card_insert_of_notMem (by simpa using h)]
  rfl

lemma count_insert_other (l : Label r d R n) (S : State n) {i j : Fin r}
    (t : Slot r d R) (h : j ≠ i) : count l (insert (l (i,t)) S) j = count l S j := by
  have he : members l (insert (l (i,t)) S) j = members l S j := by
    ext u
    simp [h]
  rw [count, he]
  rfl

lemma count_erase {l : Label r d R n} {S : State n} {i : Fin r} {t : Slot r d R}
    (h : l (i,t) ∈ S) : count l (S.erase (l (i,t))) i = count l S i - 1 := by
  have he := count_insert (l := l) (S := S.erase (l (i,t))) (i := i) (t := t)
    (Finset.notMem_erase _ _)
  rw [Finset.insert_erase h] at he
  omega

lemma count_erase_other (l : Label r d R n) (S : State n) {i j : Fin r}
    (t : Slot r d R) (h : j ≠ i) : count l (S.erase (l (i,t))) j = count l S j := by
  have he : members l (S.erase (l (i,t))) j = members l S j := by
    ext u
    simp [h]
  rw [count, he]
  rfl

end CliqueTransfer
end
