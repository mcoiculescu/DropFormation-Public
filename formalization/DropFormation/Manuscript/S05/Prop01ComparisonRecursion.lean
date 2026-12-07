import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-!
# The fixed-force comparison polynomials

The indeterminates are the normalized radius `ρ`, the force ratio `ϑ`, and
the dimensionless jets `a_j`. The radial operations act on the power of `ρ`,
whereas the weight counts only the jet indices. All coefficients are rational.
-/

namespace DropFormation.Manuscript.S05.Prop01ComparisonRecursion

structure Powers where
  radial : ℕ
  force : ℕ
  jets : List ℕ
  deriving DecidableEq

structure Term where
  powers : Powers
  coeff : ℚ
  deriving DecidableEq

abbrev Expansion := List Term

private def insertJet (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | j :: js => if n ≤ j then n :: j :: js else j :: insertJet n js

private def sortJets : List ℕ → List ℕ
  | [] => []
  | j :: js => insertJet j (sortJets js)

private def Powers.mul (p q : Powers) : Powers :=
  ⟨p.radial + q.radial, p.force + q.force, sortJets (p.jets ++ q.jets)⟩

private def Term.mul (p q : Term) : Term := ⟨p.powers.mul q.powers, p.coeff * q.coeff⟩

private def insert (p : Term) : Expansion → Expansion
  | [] => if p.coeff = 0 then [] else [p]
  | q :: qs => if p.powers = q.powers then
      let c := p.coeff + q.coeff
      if c = 0 then qs else ⟨q.powers, c⟩ :: qs
    else q :: insert p qs

/-- Collect equal monomials and delete zero terms. -/
def collect : Expansion → Expansion
  | [] => []
  | p :: ps => insert p (collect ps)

private def add (p q : Expansion) : Expansion := collect (p ++ q)
private def scale (c : ℚ) (p : Expansion) : Expansion :=
  collect (p.map fun t => { t with coeff := c * t.coeff })
private def sub (p q : Expansion) : Expansion := add p (scale (-1) q)
private def mul (p q : Expansion) : Expansion :=
  collect (p.flatMap fun t => q.map t.mul)

private def rat (c : ℚ) : Expansion := [⟨⟨0, 0, []⟩, c⟩]
private def rho (n : ℕ) : Expansion := [⟨⟨n, 0, []⟩, 1⟩]
private def force : Expansion := [⟨⟨0, 1, []⟩, 1⟩]
private def jet (n : ℕ) : Expansion := [⟨⟨0, 0, [n]⟩, 1⟩]

def Powers.eval (p : Powers) (ρ ϑ : ℝ) (a : ℕ → ℝ) : ℝ :=
  ρ ^ p.radial * ϑ ^ p.force * (p.jets.map a).prod

def Term.eval (t : Term) (ρ ϑ : ℝ) (a : ℕ → ℝ) : ℝ :=
  (t.coeff : ℝ) * t.powers.eval ρ ϑ a

/-- Evaluate an expansion on physical normalized radius, force ratio, and jets. -/
def evaluate (ρ ϑ : ℝ) (a : ℕ → ℝ) : Expansion → ℝ
  | [] => 0
  | t :: p => t.eval ρ ϑ a + evaluate ρ ϑ a p

private theorem evaluate_insert (ρ ϑ : ℝ) (a : ℕ → ℝ) (t : Term) (p : Expansion) :
    evaluate ρ ϑ a (insert t p) = t.eval ρ ϑ a + evaluate ρ ϑ a p := by
  induction p with
  | nil =>
    by_cases h : t.coeff = 0 <;> simp [insert, h, evaluate, Term.eval]
  | cons u p ih =>
    by_cases h : t.powers = u.powers
    · have hsum : (⟨u.powers, t.coeff + u.coeff⟩ : Term).eval ρ ϑ a =
          t.eval ρ ϑ a + u.eval ρ ϑ a := by
        simp [Term.eval, h, add_mul]
      by_cases hzero : t.coeff + u.coeff = 0
      · have hsum' : t.eval ρ ϑ a + u.eval ρ ϑ a = 0 := by
          simpa [Term.eval, hzero] using hsum.symm
        simp only [insert, ite_eq_left h, ite_eq_left hzero, evaluate]
        rw [← add_assoc, hsum', zero_add]
      · simp [insert, h, hzero, evaluate, hsum, add_assoc]
    · simp only [insert, ite_eq_right h, evaluate, ih]
      ring

theorem evaluate_collect (ρ ϑ : ℝ) (a : ℕ → ℝ) (p : Expansion) :
    evaluate ρ ϑ a (collect p) = evaluate ρ ϑ a p := by
  induction p with
  | nil => rfl
  | cons t p hp => rw [collect, evaluate_insert, hp, evaluate]

private theorem evaluate_append (ρ ϑ : ℝ) (a : ℕ → ℝ) (p q : Expansion) :
    evaluate ρ ϑ a (p ++ q) = evaluate ρ ϑ a p + evaluate ρ ϑ a q := by
  induction p with
  | nil => simp [evaluate]
  | cons t p hp => simp [evaluate, hp, add_assoc]

private theorem evaluate_scale (ρ ϑ : ℝ) (a : ℕ → ℝ) (c : ℚ) (p : Expansion) :
    evaluate ρ ϑ a (scale c p) = (c : ℝ) * evaluate ρ ϑ a p := by
  unfold scale
  rw [evaluate_collect]
  induction p with
  | nil => simp [evaluate]
  | cons t p hp => simp [evaluate, hp, Term.eval, mul_add, mul_assoc]

private theorem evaluate_sub (ρ ϑ : ℝ) (a : ℕ → ℝ) (p q : Expansion) :
    evaluate ρ ϑ a (sub p q) = evaluate ρ ϑ a p - evaluate ρ ϑ a q := by
  unfold sub add
  rw [evaluate_collect, evaluate_append, evaluate_scale]
  simp [sub_eq_add_neg]

def homogeneous (n : ℕ) (p : Expansion) : Expansion :=
  p.filter fun t => t.powers.jets.sum == n

/-- `2 ∫₀¹ ρ p(ρ) dρ` on each radial monomial. -/
def sectionMean (p : Expansion) : Expansion :=
  collect (p.map fun t =>
    ⟨{ t.powers with radial := 0 }, t.coeff * (2 / (t.powers.radial + 2 : ℚ))⟩)

def removeMean (p : Expansion) : Expansion := sub p (sectionMean p)

/-- `∫₀^ρ p(r) dr` on each radial monomial. -/
def radialPrimitive (p : Expansion) : Expansion :=
  collect (p.map fun t =>
    ⟨{ t.powers with radial := t.powers.radial + 1 }, t.coeff / (t.powers.radial + 1 : ℚ)⟩)

/-- `ρ⁻¹ ∫₀^ρ r p(r) dr`, represented by its regular polynomial at the axis. -/
def radialFluxPrimitive (p : Expansion) : Expansion :=
  collect (p.map fun t =>
    ⟨{ t.powers with radial := t.powers.radial + 1 }, t.coeff / (t.powers.radial + 2 : ℚ)⟩)

def radialDerivative (p : Expansion) : Expansion :=
  collect (p.map fun t =>
    ⟨{ t.powers with radial := t.powers.radial - 1 }, t.coeff * t.powers.radial⟩)

theorem evaluate_radialDerivative (ϑ : ℝ) (a : ℕ → ℝ) (p : Expansion) (ρ : ℝ) :
    HasDerivAt (fun r => evaluate r ϑ a p) (evaluate ρ ϑ a (radialDerivative p)) ρ := by
  unfold radialDerivative
  rw [evaluate_collect]
  induction p with
  | nil => simpa [evaluate] using hasDerivAt_const ρ (0 : ℝ)
  | cons t p hp =>
    have ht : HasDerivAt (fun r => t.eval r ϑ a)
        ((⟨{ t.powers with radial := t.powers.radial - 1 },
          t.coeff * t.powers.radial⟩ : Term).eval ρ ϑ a) ρ := by
      let c := (t.coeff : ℝ) * ϑ ^ t.powers.force * (t.powers.jets.map a).prod
      have heq : (fun r => t.eval r ϑ a) = fun r => c * r ^ t.powers.radial := by
        funext r
        simp only [Term.eval, Powers.eval, c]
        ring
      rw [heq]
      refine ((hasDerivAt_pow t.powers.radial ρ).const_mul c).congr_deriv ?_
      simp only [Term.eval, Powers.eval, Rat.cast_mul, Rat.cast_natCast, c]
      ring
    simpa only [List.map_cons, evaluate, Pi.add_apply] using ht.fun_add hp

private def radialEuler (p : Expansion) : Expansion :=
  collect (p.map fun t => { t with coeff := t.coeff * t.powers.radial })

/-- The scalar radial Laplacian on even polynomials and its vector analogue on odd ones. -/
def radialLaplacian (radialVector : Bool) (p : Expansion) : Expansion :=
  collect ((p.filter fun t => 2 ≤ t.powers.radial).map fun t =>
    ⟨{ t.powers with radial := t.powers.radial - 2 },
      t.coeff * ((t.powers.radial : ℚ)^2 - if radialVector then 1 else 0)⟩)

private def wall (p : Expansion) : Expansion :=
  collect (p.map fun t => { t with powers := { t.powers with radial := 0 } })

private def raiseOneJet : List ℕ → List (List ℕ)
  | [] => []
  | j :: js => sortJets ((j + 1) :: js) :: (raiseOneJet js).map fun ks => insertJet j ks

private def Term.axialJetDerivative (t : Term) : Expansion :=
  let p := t.powers
  let c := t.coeff * (((p.jets.sum : ℚ) - p.jets.length) - p.force)
  ⟨{ p with jets := 1 :: p.jets }, c⟩ ::
    (raiseOneJet p.jets).map fun js => ⟨{ p with jets := js }, t.coeff⟩

/-- The jet derivation `𝒟 a_j = (j − 1) a₁ a_j + a_{j+1}` and `𝒟ϑ = −a₁ϑ`. -/
def axialJetDerivative (p : Expansion) : Expansion := collect (p.flatMap Term.axialJetDerivative)

/-- Axial differentiation at fixed physical radius, with the indicated power of `h`. -/
def axial (d : ℚ) (p : Expansion) : Expansion :=
  add (axialJetDerivative p) (mul (jet 1) (sub (scale d p) (radialEuler p)))

private def a1Sq : Expansion := mul (jet 1) (jet 1)

/-- Taylor jet of `ι = (1 + a₁²)⁻¹ᐟ²` through weight four. -/
def iotaJet : Expansion := add (sub (rat 1) (scale (1 / 2) a1Sq))
  (scale (3 / 8) (mul a1Sq a1Sq))

/-- Taylor jet of `ι³` through weight four. The jets select the corrections.
The physical pressure uses the exact `ι`. -/
def iotaCubedJet : Expansion := add (sub (rat 1) (scale (3 / 2) a1Sq))
  (scale (15 / 8) (mul a1Sq a1Sq))

structure Comparison where
  b : Expansion
  v : Expansion
  pressureCorrection : Expansion

def axialStrain (A : Comparison) : Expansion := add A.b (axial 0 A.v)

def radialVelocity (A : Comparison) : Expansion := scale (-1) (radialFluxPrimitive (axialStrain A))

def pressure (iota : Expansion) (A : Comparison) : Expansion :=
  add (sub (add (scale 2 (sectionMean (axialStrain A))) (scale 2 iota)) force) A.pressureCorrection

/-- The pressure used for the physical comparison keeps the capillary factor exact. -/
noncomputable def physicalPressure (A : Comparison) (ρ ϑ : ℝ) (a : ℕ → ℝ) : ℝ :=
  2 * evaluate ρ ϑ a (sectionMean (axialStrain A)) + 2 / Real.sqrt (1 + (a 1) ^ 2) - ϑ +
    evaluate ρ ϑ a A.pressureCorrection

def radialMomentum (A : Comparison) : Expansion :=
  let L := radialVelocity A
  sub (add (radialLaplacian true L) (axial (-1) (axial 0 L))) (radialDerivative (pressure iotaJet A))

def axialMomentum (A : Comparison) : Expansion :=
  add (radialLaplacian false A.v) (axial (-1) (sub (axialStrain A) (pressure iotaJet A)))

def radialTraction (A : Comparison) : Expansion :=
  let L := radialVelocity A
  let stress := sub (sub (scale 2 (radialDerivative L)) (pressure iotaJet A))
    (mul (jet 1) (add (axial 0 L) (radialDerivative A.v)))
  add (wall stress) (sub iotaJet (mul (jet 2) iotaCubedJet))

/-- The radial primitive followed by its zero section-mean normalization. -/
def pressureUpdate (A : Comparison) (n : ℕ) : Comparison :=
  { A with
    pressureCorrection := add A.pressureCorrection
      (removeMean (radialPrimitive (homogeneous n (radialMomentum A)))) }

/-- Cancel the even-weight radial momentum and radial wall traction, or the
odd-weight axial momentum, in the order used in the manuscript. -/
def cancel (A : Comparison) (n : ℕ) : Comparison :=
  if n % 2 = 0 then
    let B := pressureUpdate A n
    { B with b := add B.b (scale (1 / 3) (homogeneous n (radialTraction B))) }
  else
    let v := removeMean (radialPrimitive (scale (-1) (radialFluxPrimitive
      (homogeneous n (axialMomentum A)))))
    { A with v := add A.v v }

/-- `comparison M` cancels the weights `0,…,M−1`. -/
def comparison : ℕ → Comparison
  | 0 => ⟨[], [], []⟩
  | n + 1 => cancel (comparison n) n

def expectedB₀ : Expansion := scale (1 / 3) (sub force (rat 1))

def expectedV₁ : Expansion := mul (scale (1 / 12) (mul (sub (scale 4 force) (rat 5)) (jet 1)))
  (sub (rho 2) (rat (1 / 2)))

def expectedError₂ : Expansion := scale (1 / 4)
  (add (mul (add (rat 3) force) (jet 2)) (mul (sub (rat 1) (scale 3 force)) a1Sq))

/-- The first three coefficients printed in the comparison construction. -/
theorem lowOrderCoefficients :
    sub (comparison 1).b expectedB₀ = [] ∧
    sub (comparison 2).v expectedV₁ = [] ∧
    sub (scale (-3) (homogeneous 2 (comparison 3).b)) expectedError₂ = [] := by
  decide +kernel

theorem evaluate_lowOrderCoefficients (ρ ϑ : ℝ) (a : ℕ → ℝ) :
    evaluate ρ ϑ a (comparison 1).b = evaluate ρ ϑ a expectedB₀ ∧
    evaluate ρ ϑ a (comparison 2).v = evaluate ρ ϑ a expectedV₁ ∧
    -3 * evaluate ρ ϑ a (homogeneous 2 (comparison 3).b) = evaluate ρ ϑ a expectedError₂ := by
  obtain ⟨hb, hv, he⟩ := lowOrderCoefficients
  have evaluate_eq {p q : Expansion} (h : sub p q = []) :
      evaluate ρ ϑ a p = evaluate ρ ϑ a q := by
    have h' := congrArg (evaluate ρ ϑ a) h
    rw [evaluate_sub] at h'
    exact sub_eq_zero.mp h'
  exact ⟨evaluate_eq hb, evaluate_eq hv, by simpa [evaluate_scale] using evaluate_eq he⟩

def vanishesBelow (M : ℕ) (p : Expansion) : Prop :=
  (p.filter fun t => t.powers.jets.sum < M) = []

instance (M : ℕ) (p : Expansion) : Decidable (vanishesBelow M p) :=
  inferInstanceAs (Decidable (_ = []))

def cancelledBelow (M : ℕ) : Prop :=
  vanishesBelow M (radialMomentum (comparison M)) ∧
  vanishesBelow M (axialMomentum (comparison M)) ∧
  vanishesBelow M (radialTraction (comparison M))

instance (M : ℕ) : Decidable (cancelledBelow M) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem cubicCancellation : cancelledBelow 3 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem quinticCancellation : cancelledBelow 5 := by
  decide +kernel

/-- `E^(M)/h = ϑ − 1 − 3b` follows from the force and mean constraints. -/
def closure (M : ℕ) : Expansion := sub (sub force (rat 1)) (scale 3 (comparison M).b)

theorem cubicClosure : sub (closure 3) expectedError₂ = [] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem quinticClosure : sub (sub (closure 5) expectedError₂) (homogeneous 4 (closure 5)) = [] := by
  decide +kernel

/-- The evaluated quintic closure differs from the quadratic one by its
weight-four component. -/
theorem evaluate_quintic_closure (ρ ϑ : ℝ) (a : ℕ → ℝ) :
    evaluate ρ ϑ a (closure 5) - evaluate ρ ϑ a expectedError₂ =
      evaluate ρ ϑ a (homogeneous 4 (closure 5)) := by
  have h := congrArg (evaluate ρ ϑ a) quinticClosure
  rw [evaluate_sub, evaluate_sub] at h
  exact sub_eq_zero.mp h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The comparison primitives have zero section mean at both truncation orders. -/
theorem zeroSectionMeans :
    sectionMean (comparison 3).v = [] ∧ sectionMean (comparison 3).pressureCorrection = [] ∧
    sectionMean (comparison 5).v = [] ∧ sectionMean (comparison 5).pressureCorrection = [] := by
  decide +kernel

def correctParity (n r : ℕ) (p : Expansion) : Prop :=
  (p.filter fun t => t.powers.jets.sum % 2 ≠ n ∨ t.powers.radial % 2 ≠ r) = []

instance (n r : ℕ) (p : Expansion) : Decidable (correctParity n r p) :=
  inferInstanceAs (Decidable (_ = []))

def parity (M : ℕ) : Prop :=
  correctParity 0 0 (comparison M).b ∧ correctParity 1 0 (comparison M).v ∧
  correctParity 0 0 (comparison M).pressureCorrection ∧
  correctParity 0 0 (axialStrain (comparison M)) ∧
  correctParity 0 1 (radialVelocity (comparison M)) ∧
  correctParity 0 0 (pressure iotaJet (comparison M)) ∧
  correctParity 0 1 (radialMomentum (comparison M)) ∧
  correctParity 1 0 (axialMomentum (comparison M)) ∧
  correctParity 0 0 (radialTraction (comparison M))

instance (M : ℕ) : Decidable (parity M) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The radial and jet parities that make each primitive regular at the axis. -/
theorem comparisonParity : parity 3 ∧ parity 5 := by
  decide +kernel

/-- Weight cutoff, jet indices, and affine force dependence. -/
def coefficientBounds (weight maxJet : ℕ) (p : Expansion) : Prop :=
  (p.filter fun t => weight < t.powers.jets.sum ∨ 1 < t.powers.force ∨
    t.powers.jets.any (fun j => maxJet < j)) = []

instance (weight maxJet : ℕ) (p : Expansion) : Decidable (coefficientBounds weight maxJet p) :=
  inferInstanceAs (Decidable (_ = []))

def truncationBounds (M : ℕ) : Prop :=
  coefficientBounds (M - 1) (M - 1) (comparison M).b ∧
  coefficientBounds (M - 2) (M - 2) (comparison M).v ∧
  coefficientBounds (M - 1) (M - 1) (comparison M).pressureCorrection ∧
  coefficientBounds (M - 1) (M - 1) (axialStrain (comparison M)) ∧
  coefficientBounds (M - 1) (M - 1) (radialVelocity (comparison M))

instance (M : ℕ) : Decidable (truncationBounds M) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem cubicTruncation : truncationBounds 3 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem quinticTruncation : truncationBounds 5 := by
  decide +kernel

end DropFormation.Manuscript.S05.Prop01ComparisonRecursion
