import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proposition 3.1, rational endpoint calculation

The reference manuscript's Proposition 3.1 defines a rational recurrence $u_n$,
a partial sum $T$, and a geometric tail bound $E$. This file verifies the
reported floor pairs, their strict endpoint signs, and the corresponding
rational bracket for the exponent. Kernel reduction checks the floor pairs,
which give the strict signs using the lower and upper bounds for the floor.
-/

namespace DropFormation.Manuscript.S03.Prop01Arithmetic

/-- Left endpoint for the tension ratio in Proposition 3.1. -/
def qLower : Rat := 142557838419 / 100000000000

/-- Right endpoint for the tension ratio in Proposition 3.1. -/
def qUpper : Rat := 142557838420 / 100000000000

/-- The manuscript's conversion from the tension ratio to the exponent. -/
def delta (q : Rat) : Rat := 1 + 1 / (2 * (q - 1))

/-- The ratio $w=c/(1+c)$, with $c=q/(q-1)$. -/
def weight (q : Rat) : Rat :=
  let c := q / (q - 1)
  c / (1 + c)

def ell (q : Rat) : Rat := 9 / 2 - delta q - 4 / 3 * (3 - delta q) * q

/-- The exact recurrence $u_n$ of Proposition 3.1. -/
def term (q : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 =>
      term q n * (weight q * ((n : Rat) + 1 / 2 - delta q) * ((n : Rat) + 3 / 2) /
        (((n : Rat) + 1) * ((n : Rat) + 11 / 2 - delta q)))

def summand (q : Rat) (n : Nat) : Rat := ((n : Rat) + ell q) * term q n

/-- The sum of the first $N$ terms, with indices from zero through $N-1$. -/
def partialSum (q : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => partialSum q n + summand q n

/-- The geometric upper bound for the tail of the 60-term sum. -/
def tailBound (q : Rat) : Rat := summand q 60 / (1 - weight q)

theorem tensionEndpoints : 5 / 4 < qLower ∧ qLower < qUpper := by decide +kernel

theorem lowerEndpointParameters :
    2 < delta qLower ∧ delta qLower < 5 / 2 ∧ 0 < ell qLower ∧
    0 < weight qLower ∧ weight qLower < 1 := by decide +kernel

theorem upperEndpointParameters :
    2 < delta qUpper ∧ delta qUpper < 5 / 2 ∧ 0 < ell qUpper ∧
    0 < weight qUpper ∧ weight qUpper < 1 := by decide +kernel

theorem lowerEndpointFloors :
    (10 ^ 12 * partialSum qLower 60).floor = 3 ∧
    (10 ^ 12 * tailBound qLower).floor = 0 := by decide +kernel

theorem upperEndpointFloors :
    (10 ^ 12 * partialSum qUpper 60).floor = -5 ∧
    (10 ^ 12 * tailBound qUpper).floor = 0 := by decide +kernel

theorem endpointSigns :
    0 < partialSum qLower 60 ∧ partialSum qUpper 60 + tailBound qUpper < 0 := by
  have hl := Rat.floor_le (10 ^ 12 * partialSum qLower 60)
  have hu := Rat.lt_floor_add_one (10 ^ 12 * partialSum qUpper 60)
  have he := Rat.lt_floor_add_one (10 ^ 12 * tailBound qUpper)
  rw [lowerEndpointFloors.1] at hl
  rw [upperEndpointFloors.1] at hu
  rw [upperEndpointFloors.2] at he
  norm_num at hl hu he
  exact ⟨by linarith only [hl], by linarith only [hu, he]⟩

theorem exponentEndpointBounds :
    (21748717006384 : Rat) / 10000000000000 < delta qUpper ∧
    delta qUpper < delta qLower ∧
    delta qLower < (21748717006661 : Rat) / 10000000000000 := by decide +kernel

end DropFormation.Manuscript.S03.Prop01Arithmetic
