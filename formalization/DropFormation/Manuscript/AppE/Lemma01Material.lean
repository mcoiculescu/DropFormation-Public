import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The material derivative identities preceding Lemma E.1 in Appendix E of the
reference manuscript. The derivations represent the rescaled label derivative
and the material time derivative. Their geometric construction belongs to
the Stokes evolution.
-/

namespace DropFormation.Manuscript.AppE.Lemma01Material

variable {A : Type*} [CommRing A]

private theorem derivationOfNat (D : Derivation ℤ A A) (n : ℕ) [n.AtLeastTwo] :
    D (ofNat(n) : A) = 0 := by
  simpa only [Nat.cast_ofNat] using D.map_natCast (ofNat(n) : ℕ)

attribute [local simp] derivationOfNat

/-- The commutator of the material time derivative with the rescaled
    label derivative, after multiplication by the height. -/
theorem materialCommutator (space time : Derivation ℤ A A) (H G f : A)
    (hTime : time H = G) (hMixed : time (space f) = space (time f)) :
    let D : Derivation ℤ A A := H ^ 3 • space
    H * (time (D f) - D (time f)) = 3 * G * D f := by
  simp [Derivation.smul_apply, smul_eq_mul, hTime, hMixed]
  ring

/-- The derivative of the tension ratio follows from spatially constant
    tension and the first homogeneous jet. -/
theorem tensionRatioDerivative (D : Derivation ℤ A A) (H θ T a₁ : A)
    (hH : IsUnit H) (hT : D T = 0) (hRatio : θ * H = T)
    (hSpace : D H = H * a₁) : D θ = -θ * a₁ := by
  have hProduct := congrArg (fun x : A => D x) hRatio
  simp only [Derivation.leibniz, smul_eq_mul, hSpace, hT] at hProduct
  apply hH.mul_right_inj.mp
  linear_combination hProduct

/-- The first time derivative from the commutator applied to the height. -/
theorem firstMaterialDerivative (D time : Derivation ℤ A A) (H G a₁ : A)
    (hH : IsUnit H) (hTime : time H = G) (hSpace : D H = H * a₁)
    (hComm : H * (time (D H) - D (time H)) = 3 * G * D H) :
    H * time a₁ = 2 * G * a₁ + D G := by
  apply hH.mul_right_inj.mp
  rw [hSpace, time.leibniz, smul_eq_mul, smul_eq_mul, hTime] at hComm
  linear_combination hComm

/-- The recurrence obtained by taking a time derivative of
    the relation between consecutive homogeneous jets. -/
theorem nextMaterialDerivative (D time : Derivation ℤ A A) (H G a₁ a aNext : A)
    (hSpace : D H = H * a₁)
    (hComm : H * (time (D a) - D (time a)) = 3 * G * D a)
    (j : ℕ) (hNext : aNext = D a - ((j : A) - 1) * a₁ * a) :
    H * time aNext =
      3 * G * D a + D (H * time a) - (j : A) * a₁ * (H * time a) -
        ((j : A) - 1) * (H * time a₁) * a := by
  simp only [hNext, map_sub, Derivation.leibniz, smul_eq_mul, hSpace,
    Derivation.map_natCast, Derivation.map_one_eq_zero, sub_self, mul_zero, add_zero]
  linear_combination hComm

/-- One step of the material recurrence for the scalar velocity law. -/
def nextQ (D : Derivation ℤ A A) (G a₁ q₁ : A) (j : ℕ) (a q : A) : A :=
  3 * G * D a + D q - (j : A) * a₁ * q - ((j : A) - 1) * q₁ * a

/-- The polynomial of lower jets in the fourth-jet equation, with no fourth
    jet and with at most one closure factor in each term. -/
def remainder (θ e e₁ e₂ e₃ a₁ a₂ a₃ : A) : A :=
  (24 * θ - 12 * e - 12) * a₁ ^ 4 +
    (-48 * θ + 28 * e + 28) * a₁ ^ 2 * a₂ +
    (20 * θ - 14 * e - 14) * a₁ * a₃ +
    (10 * θ - 8 * e - 8) * a₂ ^ 2 +
    e₁ * (16 * a₁ ^ 3 - 26 * a₁ * a₂ + 11 * a₃) +
    e₂ * (-a₁ ^ 2 + 4 * a₂) - 4 * e₃ * a₁

/-- Expansion of the manuscript's recurrence through the fourth jet.
    Here eᵢ is the i-th rescaled spatial derivative of the closure. -/
theorem fourthMaterialDerivative
    (D : Derivation ℤ A A) (θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ : A)
    (hθ : D θ = -θ * a₁)
    (he : D e = e₁) (he₁ : D e₁ = e₂) (he₂ : D e₂ = e₃) (he₃ : D e₃ = e₄)
    (ha₁ : D a₁ = a₂) (ha₂ : D a₂ = a₁ * a₂ + a₃)
    (ha₃ : D a₃ = 2 * a₁ * a₃ + a₄) :
    let G := 1 - θ + e
    let q₁ := 2 * G * a₁ + D G
    let q₂ := nextQ D G a₁ q₁ 1 a₁ q₁
    let q₃ := nextQ D G a₁ q₁ 2 a₂ q₂
    let q₄ := nextQ D G a₁ q₁ 3 a₃ q₃
    q₄ = (11 - 10 * θ + 11 * e) * a₄ + remainder θ e e₁ e₂ e₃ a₁ a₂ a₃ + e₄ := by
  let G : A := 1 - θ + e
  let q₁ : A := 2 * G * a₁ + D G
  let q₂ := nextQ D G a₁ q₁ 1 a₁ q₁
  let q₃ := nextQ D G a₁ q₁ 2 a₂ q₂
  change nextQ D G a₁ q₁ 3 a₃ q₃ = _
  have hq₁ : q₁ = (2 - θ + 2 * e) * a₁ + e₁ := by
    simp [q₁, G, map_sub, hθ, he]
    ring
  have hq₂ : q₂ = (5 - 4 * θ + 5 * e) * a₂ +
      (2 * θ - 2 * e - 2) * a₁ ^ 2 + e₁ * a₁ + e₂ := by
    simp [q₂, nextQ, G, hq₁, ha₁, map_sub, hθ, he, he₁]
    ring
  have hq₃ : q₃ = (8 - 7 * θ + 8 * e) * a₃ +
      (-6 * θ + 4 * e + 4) * a₁ ^ 3 +
      (10 * θ - 8 * e - 8) * a₁ * a₂ +
      e₁ * (-4 * a₁ ^ 2 + 5 * a₂) - e₂ * a₁ + e₃ := by
    simp [q₃, nextQ, G, hq₁, hq₂, ha₁, ha₂, map_sub, hθ, he, he₁, he₂]
    ring
  simp [nextQ, G, hq₁, hq₃, remainder, map_sub, hθ, he, he₁, he₂, he₃, ha₁, ha₂, ha₃]
  ring

/-- Each remainder monomial has total weight four under the spatial
    rescaling of the homogeneous jets. -/
theorem remainder_weight (scale θ e e₁ e₂ e₃ a₁ a₂ a₃ : A) :
    remainder θ e (scale * e₁) (scale ^ 2 * e₂) (scale ^ 3 * e₃)
        (scale * a₁) (scale ^ 2 * a₂) (scale ^ 3 * a₃) =
      scale ^ 4 * remainder θ e e₁ e₂ e₃ a₁ a₂ a₃ := by
  unfold remainder
  ring

/-- The polynomial depends affinely on the closure and its first three jets. -/
theorem remainder_affine (t θ e e₁ e₂ e₃ e' e₁' e₂' e₃' a₁ a₂ a₃ : A) :
    remainder θ (e + t * e') (e₁ + t * e₁') (e₂ + t * e₂') (e₃ + t * e₃') a₁ a₂ a₃ =
      remainder θ e e₁ e₂ e₃ a₁ a₂ a₃ +
        t * (remainder θ e' e₁' e₂' e₃' a₁ a₂ a₃ - remainder θ 0 0 0 0 a₁ a₂ a₃) := by
  unfold remainder
  ring

end DropFormation.Manuscript.AppE.Lemma01Material
