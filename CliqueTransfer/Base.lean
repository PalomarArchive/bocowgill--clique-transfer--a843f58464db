module

public import MoranModel

open scoped ENNReal NNReal

@[expose] public section

noncomputable section
namespace CliqueTransfer
open scoped Classical
variable {n : ℕ}

abbrev State (n : ℕ) := Finset (Fin n)
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

def nbr (G : Graph n) (i : Fin n) : State n :=
  Finset.univ.filter fun j ↦ G.Adj i j

/-- The auxiliary notation takes the mutant graph first. The original Moran API
takes the resident graph first. -/
def fix (A B : Graph n) (S : State n) : ℝ :=
  (MoranProcess.fixationProbability B A 1 S).toReal

/-- A neutral birth from parent v to target w. -/
def move (S : State n) (v w : Fin n) : State n :=
  if v ∈ S then insert w S else S.erase w

/-- Drift summed over ordered reproduction edges. When both graphs have the
same positive degree this scales the expected increment by a fixed factor. -/
def drift (A B : Graph n) (U : State n → ℝ) (S : State n) : ℝ :=
  ∑ v, ∑ w ∈ nbr (if v ∈ S then A else B) v, (U (move S v w) - U S)

end CliqueTransfer
end
