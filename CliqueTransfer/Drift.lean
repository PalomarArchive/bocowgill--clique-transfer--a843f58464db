module

public import CliqueTransfer.Potential

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
variable {r d n : ℕ} {R : Type} [Fintype R]
variable (A B : Counts r) (f : State r → ℝ) (c : ℝ)

def parentGraph (l : Label r d R n) (S : State n) (x : Point r d R) : Counts r :=
  if l x ∈ S then A else B

/-- Contribution from the unmodified clique in one group. -/
def localDrift (l : Label r d R n) (S : State n) (i : Fin r) : ℝ :=
  ∑ s : Slot r d R, ∑ t : Slot r d R, inc f c l S (i,s) (i,t)

/-- Difference between a bridge contribution and the local replacement
which it displaces. Inactive slots contribute zero. -/
def adjustment (l : Label r d R n) (S : State n) (i j : Fin r) (a : Fin d) (b : Bool) : ℝ :=
  if link (parentGraph A B l S (i,port j a b)) i j a then
    inc f c l S (i,port j a b) (j,port i a b) -
      inc f c l S (i,port j a b) (i,port j a (!b))
  else 0

lemma row_eq [Nonempty R] (l : Label r d R n) (S : State n) (x : Point r d R) :
    ∑ w ∈ nbr (if l x ∈ S then network l A else network l B) (l x),
      (potential f c l (move S (l x) w) - potential f c l S) =
    ∑ t : Slot r d R, inc f c l S x (target (parentGraph A B l S x) x t) := by
  have he : (if l x ∈ S then network l A else network l B) =
      network l (parentGraph A B l S x) := by
    unfold parentGraph
    split <;> rfl
  rw [he]
  exact network_row l _ x (fun w ↦ potential f c l (move S (l x) w) - potential f c l S)
    (inc_self f c l S x)

lemma port_row (l : Label r d R n) (S : State n) (i j : Fin r) (a : Fin d) (b : Bool) :
    (∑ t : Slot r d R, inc f c l S (i,port j a b)
        (target (parentGraph A B l S (i,port j a b)) (i,port j a b) t)) =
      (∑ t : Slot r d R, inc f c l S (i,port j a b) (i,t)) + adjustment A B f c l S i j a b := by
  have h (t : Slot r d R) : inc f c l S (i,port j a b)
      (target (parentGraph A B l S (i,port j a b)) (i,port j a b) t) =
      inc f c l S (i,port j a b) (i,t) +
        if t = port j a (!b) then adjustment A B f c l S i j a b else 0 := by
    by_cases he : t = port j a (!b)
    · subst t
      by_cases ha : link (parentGraph A B l S (i,port j a b)) i j a
      · simp only [target_bridge ha, adjustment, ite_eq_left ha, ↓reduceIte]
        ring
      · simp [target_port, ha, adjustment]
    · simp [target_port, he]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- Split the exact Moran drift into local terms and port adjustments. -/
theorem drift_eq [Nonempty R] (l : Label r d R n) (S : State n) :
    drift (network l A) (network l B) (potential f c l) S =
      (∑ i, localDrift f c l S i) + ∑ i, ∑ j, ∑ a, ∑ b, adjustment A B f c l S i j a b := by
  rw [drift, ← Equiv.sum_comp l, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [row_eq, localDrift]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (f := fun s : Slot r d R ↦
    ∑ t : Slot r d R, inc f c l S (i,s) (i,t))]
  simp only [Fintype.sum_prod_type]
  simp only [← show ∀ j a b, (port j a b : Slot r d R) = Sum.inl (j,a,b) from fun _ _ _ ↦ rfl,
    port_row, target_ordinary, Finset.sum_add_distrib]
  ring

lemma adjustment_lower [Nonempty R] (hc : 0 ≤ c) {lo hi : ℝ}
    (hf : ∀ T, f T ∈ Set.Icc lo hi) (hlo : lo ≤ hi)
    (l : Label r d R n) (S : State n) (i j : Fin r) (a : Fin d) (b : Bool) :
    -2*(hi-lo+epsilon c (width r d R)) ≤ adjustment A B f c l S i j a b := by
  unfold adjustment
  split
  · have h1 := abs_le.mp (inc_bound f c hc hf hlo l S (i,port j a b) (j,port i a b))
    have h2 := abs_le.mp (inc_bound f c hc hf hlo l S (i,port j a b) (i,port j a (!b)))
    linarith only [h1,h2]
  · have hε := epsilon_nonneg hc (width r d R)
    linarith

/-- A bound on the number of redirected parents, counting every reserved port. -/
def portsCount (r d : ℕ) : ℕ := 2*r*r*d

end CliqueTransfer
end
