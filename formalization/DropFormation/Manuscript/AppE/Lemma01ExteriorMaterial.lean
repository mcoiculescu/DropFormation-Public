import DropFormation.Manuscript.AppE.Lemma01Material
import Mathlib.Data.Real.Basic

/-!
# Material equations for the first four jets

The spatial derivation is the rescaled label derivative `D = H ^ 3 • space`.
The time derivation is taken in scalar time at fixed label.
-/

namespace DropFormation.Manuscript.AppE.Lemma01ExteriorMaterial

open Lemma01Material

variable {A : Type*} [CommRing A]

/-- The polynomial for `H * ∂ₜ aⱼ`. The entry `E i` is the natural
derivative of the closure of order `i`, with `E 0` the closure itself. -/
def materialJet (θ : A) (E a : ℕ → A) : ℕ → A
  | 1 => (2 - θ + 2 * E 0) * a 1 + E 1
  | 2 => (5 - 4 * θ + 5 * E 0) * a 2 +
      (2 * θ - 2 * E 0 - 2) * a 1 ^ 2 + E 1 * a 1 + E 2
  | 3 => (8 - 7 * θ + 8 * E 0) * a 3 +
      (-6 * θ + 4 * E 0 + 4) * a 1 ^ 3 +
      (10 * θ - 8 * E 0 - 8) * a 1 * a 2 +
      E 1 * (-4 * a 1 ^ 2 + 5 * a 2) - E 2 * a 1 + E 3
  | 4 => (11 - 10 * θ + 11 * E 0) * a 4 +
      remainder θ (E 0) (E 1) (E 2) (E 3) (a 1) (a 2) (a 3) + E 4
  | _ => 0

private theorem jet_order_cases {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
    j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega

/-- Only the closure entries through four and the height jets from one through
four enter the material equations. -/
theorem materialJet_congr (θ : A) {E E' a a' : ℕ → A} (j : ℕ)
    (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (hE : ∀ i ≤ 4, E i = E' i)
    (ha : ∀ i, 1 ≤ i → i ≤ 4 → a i = a' i) :
    materialJet θ E a j = materialJet θ E' a' j := by
  rcases jet_order_cases hj₁ hj₄ with rfl | rfl | rfl | rfl
  · simp only [materialJet, hE 0 (by decide), hE 1 (by decide), ha 1 (by decide) (by decide)]
  · simp only [materialJet, hE 0 (by decide), hE 1 (by decide), hE 2 (by decide),
      ha 1 (by decide) (by decide), ha 2 (by decide) (by decide)]
  · simp only [materialJet, hE 0 (by decide), hE 1 (by decide), hE 2 (by decide), hE 3 (by decide),
      ha 1 (by decide) (by decide), ha 2 (by decide) (by decide), ha 3 (by decide) (by decide)]
  · simp only [materialJet, hE 0 (by decide), hE 1 (by decide), hE 2 (by decide), hE 3 (by decide),
      hE 4 (by decide), ha 1 (by decide) (by decide), ha 2 (by decide) (by decide),
      ha 3 (by decide) (by decide), ha 4 (by decide) (by decide)]

/-- The order `j` material polynomial has weight `j`. -/
theorem materialJet_weight (s θ : A) (E a : ℕ → A) (j : ℕ)
    (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
    materialJet θ (fun i => s ^ i * E i) (fun i => s ^ i * a i) j =
      s ^ j * materialJet θ E a j := by
  rcases jet_order_cases hj₁ hj₄ with rfl | rfl | rfl | rfl
  · simp [materialJet]
    ring
  · simp [materialJet]
    ring
  · simp [materialJet]
    ring
  · simp only [materialJet, pow_zero, one_mul, pow_one]
    rw [remainder_weight s θ (E 0) (E 1) (E 2) (E 3) (a 1) (a 2) (a 3)]
    ring

/-- Evaluation by a ring homomorphism commutes with the material polynomial. -/
theorem map_materialJet {B : Type*} [CommRing B] (f : A →+* B) (θ : A)
    (E a : ℕ → A) (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
    f (materialJet θ E a j) = materialJet (f θ) (fun i => f (E i)) (fun i => f (a i)) j := by
  rcases jet_order_cases hj₁ hj₄ with rfl | rfl | rfl | rfl
  · simp [materialJet, map_ofNat]
  · simp [materialJet, map_ofNat]
  · simp [materialJet, map_ofNat]
  · simp [materialJet, remainder, map_ofNat]

private theorem derivationOfNat (D : Derivation ℤ A A) (n : ℕ) [n.AtLeastTwo] :
    D (ofNat(n) : A) = 0 := by
  simpa only [Nat.cast_ofNat] using D.map_natCast (ofNat(n) : ℕ)

attribute [local simp] derivationOfNat

/-- The height law and the spatial jet recurrence give the first four material
equations. The mixed spatial and time derivatives commute on the height and
on the first three jets. -/
theorem material_jets_eq (space time : Derivation ℤ A A) (H T θ : A) (E a : ℕ → A)
    (hH : IsUnit H) (hT : space T = 0) (hRatio : θ * H = T)
    (hHeight : time H = 1 - θ + E 0) (hFirst : a 1 = H ^ 2 * space H)
    (hE : ∀ i ≤ 3, (H ^ 3 • space : Derivation ℤ A A) (E i) = E (i + 1))
    (hJets : ∀ i, 1 ≤ i → i ≤ 3 → (H ^ 3 • space : Derivation ℤ A A) (a i) =
      ((i : A) - 1) * a 1 * a i + a (i + 1))
    (hMixedHeight : time (space H) = space (time H))
    (hMixed : ∀ i, 1 ≤ i → i ≤ 3 → time (space (a i)) = space (time (a i)))
    (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
    H * time (a j) = materialJet θ E a j := by
  let D : Derivation ℤ A A := H ^ 3 • space
  let G : A := 1 - θ + E 0
  have hTime : time H = G := hHeight
  have hDHeight : D H = H * a 1 := by
    rw [hFirst]
    simp only [D, Derivation.smul_apply, smul_eq_mul]
    ring
  have hDT : D T = 0 := by simp [D, Derivation.smul_apply, smul_eq_mul, hT]
  have hθ : D θ = -θ * a 1 := tensionRatioDerivative D H θ T (a 1) hH hDT hRatio hDHeight
  have hComm (f : A) (hf : time (space f) = space (time f)) :
      H * (time (D f) - D (time f)) = 3 * G * D f :=
    materialCommutator space time H G f hTime hf
  have hStep (i : ℕ) (hi₁ : 1 ≤ i) (hi₃ : i ≤ 3) :
      H * time (a (i + 1)) = nextQ D G (a 1) (H * time (a 1)) i (a i) (H * time (a i)) := by
    apply nextMaterialDerivative D time H G (a 1) (a i) (a (i + 1)) hDHeight
      (hComm (a i) (hMixed i hi₁ hi₃)) i
    rw [show D (a i) = _ from hJets i hi₁ hi₃]
    ring
  let q₁ := 2 * G * a 1 + D G
  let q₂ := nextQ D G (a 1) q₁ 1 (a 1) q₁
  let q₃ := nextQ D G (a 1) q₁ 2 (a 2) q₂
  have ht₁ : H * time (a 1) = q₁ :=
    firstMaterialDerivative D time H G (a 1) hH hTime hDHeight (hComm H hMixedHeight)
  have ht₂ : H * time (a 2) = q₂ := by
    calc
      _ = _ := hStep 1 (by decide) (by decide)
      _ = q₂ := by rw [ht₁]
  have ht₃ : H * time (a 3) = q₃ := by
    calc
      _ = _ := hStep 2 (by decide) (by decide)
      _ = q₃ := by rw [ht₁, ht₂]
  have ht₄ : H * time (a 4) = nextQ D G (a 1) q₁ 3 (a 3) q₃ := by
    calc
      _ = _ := hStep 3 (by decide) (by decide)
      _ = _ := by rw [ht₁, ht₃]
  have hE₀ : D (E 0) = E 1 := hE 0 (by decide)
  have hE₁ : D (E 1) = E 2 := hE 1 (by decide)
  have hE₂ : D (E 2) = E 3 := hE 2 (by decide)
  have hE₃ : D (E 3) = E 4 := hE 3 (by decide)
  have ha₁ : D (a 1) = a 2 := by
    simpa only [Nat.cast_one, sub_self, zero_mul, zero_add] using hJets 1 (by decide) (by decide)
  have ha₂ : D (a 2) = a 1 * a 2 + a 3 := by
    simpa only [Nat.cast_ofNat, show (2 : A) - 1 = 1 by ring, one_mul] using
      hJets 2 (by decide) (by decide)
  have ha₃ : D (a 3) = 2 * a 1 * a 3 + a 4 := by
    simpa only [Nat.cast_ofNat, show (3 : A) - 1 = 2 by ring] using
      hJets 3 (by decide) (by decide)
  have hq₁ : q₁ = materialJet θ E a 1 := by
    simp [q₁, G, materialJet, map_sub, hθ, hE₀]
    ring
  have hq₂ : q₂ = materialJet θ E a 2 := by
    simp [q₂, nextQ, G, hq₁, materialJet, map_sub, hθ, hE₀, hE₁, ha₁]
    ring
  have hq₃ : q₃ = materialJet θ E a 3 := by
    simp [q₃, nextQ, G, hq₁, hq₂, materialJet, map_sub, hθ, hE₀, hE₁, hE₂, ha₁, ha₂]
    ring
  have hq₄ : nextQ D G (a 1) q₁ 3 (a 3) q₃ = materialJet θ E a 4 :=
    fourthMaterialDerivative D θ (E 0) (E 1) (E 2) (E 3) (E 4) (a 1) (a 2) (a 3) (a 4)
      hθ hE₀ hE₁ hE₂ hE₃ ha₁ ha₂ ha₃
  rcases jet_order_cases hj₁ hj₄ with rfl | rfl | rfl | rfl
  · exact ht₁.trans hq₁
  · exact ht₂.trans hq₂
  · exact ht₃.trans hq₃
  · exact ht₄.trans hq₄

/-- Evaluation at a positive height puts the material equation in the real
form with tension ratio `T / H`. -/
theorem eval_material_jets_eq (f : A →+* ℝ) (space time : Derivation ℤ A A)
    (H T θ : A) (E a : ℕ → A) (hfH : 0 < f H)
    (hH : IsUnit H) (hT : space T = 0) (hRatio : θ * H = T)
    (hHeight : time H = 1 - θ + E 0) (hFirst : a 1 = H ^ 2 * space H)
    (hE : ∀ i ≤ 3, (H ^ 3 • space : Derivation ℤ A A) (E i) = E (i + 1))
    (hJets : ∀ i, 1 ≤ i → i ≤ 3 → (H ^ 3 • space : Derivation ℤ A A) (a i) =
      ((i : A) - 1) * a 1 * a i + a (i + 1))
    (hMixedHeight : time (space H) = space (time H))
    (hMixed : ∀ i, 1 ≤ i → i ≤ 3 → time (space (a i)) = space (time (a i)))
    (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
    f H * f (time (a j)) = materialJet (f T / f H) (fun i => f (E i)) (fun i => f (a i)) j := by
  have hθ : f θ = f T / f H := (eq_div_iff hfH.ne').2 (by
    simpa only [map_mul] using congrArg f hRatio)
  have hMaterial := congrArg f (material_jets_eq space time H T θ E a hH hT hRatio hHeight hFirst
    hE hJets hMixedHeight hMixed j hj₁ hj₄)
  rw [map_mul, map_materialJet f θ E a j hj₁ hj₄, hθ] at hMaterial
  exact hMaterial

end DropFormation.Manuscript.AppE.Lemma01ExteriorMaterial
