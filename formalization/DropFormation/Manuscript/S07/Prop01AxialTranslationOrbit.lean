import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Manuscript.S07.Prop01AxialTranslationContinuity
import DropFormation.Manuscript.S07.Prop01AxialDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiating axial translation of initial data

Translation differentiates an order-(k+1) little Hölder profile as a curve
in the order-k space. Repeating this gives the finite regularity of the orbit
used for higher initial regularity in Proposition 7.1.
-/

namespace DropFormation.Manuscript.S07.Prop01AxialTranslationOrbit

open MeasureTheory Prop01AxialDerivative Prop01AxialTranslation Prop01AxialTranslationContinuity
open scoped ContDiff

noncomputable section

variable {L α : ℝ} {k : ℕ}

private theorem eq_of_liftCircle_eq {f g : LittleHolder L k α}
    (h : liftCircle L f = liftCircle L g) : f = g := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  refine Quotient.inductionOn z fun x => ?_
  exact congrFun h x

private def evalLift (z : ℝ) : LittleHolder L k α →L[ℝ] ℝ where
  toFun f := liftCircle L f z
  map_add' f g := littleHolder_add_apply f g (z : AddCircle L)
  map_smul' a f := littleHolder_smul_apply a f (z : AddCircle L)
  cont :=
    (lipschitzWith_holderProfile_eval (k := k) (α := α) (z : AddCircle L)).continuous.comp
      continuous_subtype_val

/-- The difference of the translated profiles is the little Hölder integral of
their translated spatial derivatives. -/
theorem translateLittleHolder_sub_eq_integral (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L (k + 1) α) (a b : ℝ) :
    translateLittleHolder b (lowerAxialOrder hL hα₀ hα₁ f) -
      translateLittleHolder a (lowerAxialOrder hL hα₀ hα₁ f) =
        ∫ t in a..b, translateLittleHolder t (axialDerivative f) := by
  let g : ℝ → LittleHolder L k α := fun t => translateLittleHolder t (axialDerivative f)
  have hg : Continuous g := continuous_translateLittleHolder hL hα₀ hα₁ _
  have hf : Differentiable ℝ (liftCircle L f) :=
    f.val.property.1.differentiable (by simp)
  apply eq_of_liftCircle_eq
  funext z
  change translateLittleHolder b (lowerAxialOrder hL hα₀ hα₁ f) (z : AddCircle L) -
    translateLittleHolder a (lowerAxialOrder hL hα₀ hα₁ f) (z : AddCircle L) =
      evalLift z (∫ t in a..b, g t)
  simp only [translateLittleHolder_apply, lowerAxialOrder_apply, ← AddCircle.coe_add]
  rw [← (evalLift z).intervalIntegral_comp_comm (hg.intervalIntegrable a b)]
  have hDer (t : ℝ) : HasDerivAt (fun s => liftCircle L f (z + s)) (evalLift z (g t)) t := by
    have hd := ((hf (z + t)).hasDerivAt).comp_const_add z t
    change HasDerivAt (fun s => liftCircle L f (z + s))
      (liftCircle L (axialTranslate t (axialDerivative f)) z) t
    rw [liftCircle_axialTranslate, liftCircle_axialDerivative]
    exact hd
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDer t)
    (((evalLift z).continuous.comp hg).intervalIntegrable a b)).symm

/-- One spatial derivative in little Hölder gives one derivative of the
translate orbit in the lower space. -/
theorem hasDerivAt_translateLittleHolder (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L (k + 1) α) (t : ℝ) :
    HasDerivAt (fun s : ℝ => translateLittleHolder s (lowerAxialOrder hL hα₀ hα₁ f))
      (translateLittleHolder t (axialDerivative f)) t := by
  let g : ℝ → LittleHolder L k α := fun s => translateLittleHolder s (axialDerivative f)
  have hg : Continuous g := continuous_translateLittleHolder hL hα₀ hα₁ _
  have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have heq : ∀ s : ℝ,
      (∫ y in (0 : ℝ)..s, g y) + translateLittleHolder 0 (lowerAxialOrder hL hα₀ hα₁ f) =
        translateLittleHolder s (lowerAxialOrder hL hα₀ hα₁ f) := by
    intro s
    rw [← translateLittleHolder_sub_eq_integral hL hα₀ hα₁ f 0 s, sub_add_cancel]
  apply (hd.add_const _).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun s => (heq s).symm

/-- Regard an order-(k+j) little Hölder profile as an order-k profile. -/
def lowerAxialOrders (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (k : ℕ) :
    (j : ℕ) → LittleHolder L (k + j) α →L[ℝ] LittleHolder L k α
  | 0 => ContinuousLinearMap.id ℝ _
  | j + 1 =>
    (lowerAxialOrders hL hα₀ hα₁ k j).comp (lowerAxialOrder hL hα₀ hα₁)

@[simp] theorem lowerAxialOrders_apply (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (j : ℕ) (f : LittleHolder L (k + j) α) (z : AddCircle L) :
    lowerAxialOrders hL hα₀ hα₁ k j f z = f z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [lowerAxialOrders, ContinuousLinearMap.comp_apply, ih, lowerAxialOrder_apply]

private theorem cast_littleHolder_apply {m : ℕ} (h : k = m)
    (f : LittleHolder L k α) (z : AddCircle L) :
    (h ▸ f : LittleHolder L m α) z = f z := by
  subst m
  rfl

/-- Translation of order-(k+j) data is C^j as a curve in the order-k space. -/
theorem contDiff_translateLittleHolder (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (j : ℕ) (f : LittleHolder L (k + j) α) :
    ContDiff ℝ j (fun t : ℝ => translateLittleHolder t (lowerAxialOrders hL hα₀ hα₁ k j f)) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_translateLittleHolder hL hα₀ hα₁ _
  | succ j ih =>
    let f' : LittleHolder L (k + 1 + j) α :=
      (Nat.add_right_comm k j 1 : k + (j + 1) = k + 1 + j) ▸ f
    let g : LittleHolder L (k + 1) α := lowerAxialOrders hL hα₀ hα₁ (k + 1) j f'
    have hg (z : AddCircle L) : g z = f z := by
      simp only [g, lowerAxialOrders_apply, f', cast_littleHolder_apply]
    have hLower : lowerAxialOrder hL hα₀ hα₁ g =
        lowerAxialOrders hL hα₀ hα₁ k (j + 1) f := by
      apply eq_of_liftCircle_eq
      funext z
      change lowerAxialOrder hL hα₀ hα₁ g (z : AddCircle L) =
        lowerAxialOrders hL hα₀ hα₁ k (j + 1) f (z : AddCircle L)
      simp only [lowerAxialOrder_apply, lowerAxialOrders_apply, hg]
    have hDerivative : axialDerivative g =
        lowerAxialOrders hL hα₀ hα₁ k j (axialDerivative f) := by
      apply eq_of_liftCircle_eq
      have hLift : liftCircle L g = liftCircle L f := funext fun z => hg (z : AddCircle L)
      rw [liftCircle_axialDerivative, hLift, ← liftCircle_axialDerivative (k := k + j) f]
      funext z
      exact (lowerAxialOrders_apply hL hα₀ hα₁ j (axialDerivative f) (z : AddCircle L)).symm
    have hd (t : ℝ) : HasDerivAt
        (fun s : ℝ => translateLittleHolder s (lowerAxialOrders hL hα₀ hα₁ k (j + 1) f))
        (translateLittleHolder t (lowerAxialOrders hL hα₀ hα₁ k j (axialDerivative f))) t := by
      rw [← hLower, ← hDerivative]
      exact hasDerivAt_translateLittleHolder hL hα₀ hα₁ g t
    have hDeriv : deriv (fun s : ℝ =>
        translateLittleHolder s (lowerAxialOrders hL hα₀ hα₁ k (j + 1) f)) =
        (fun t => translateLittleHolder t (lowerAxialOrders hL hα₀ hα₁ k j (axialDerivative f))) :=
      funext fun t => (hd t).deriv
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, hDeriv]
    exact ⟨fun t => (hd t).differentiableAt, by simp, ih (axialDerivative f)⟩

end

end DropFormation.Manuscript.S07.Prop01AxialTranslationOrbit
