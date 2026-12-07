import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Definitions.LittleHolderEstimates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Axial differentiation in the little Hölder spaces of Proposition 7.1

The spatial derivative drops the zeroth jet from the Hölder norm and
preserves the top-order increment seminorm. Both differentiation and the
inclusion into the space of one fewer derivative preserve the smooth closure.
-/

namespace DropFormation.Manuscript.S07.Prop01AxialDerivative

open Set
open scoped ContDiff ENNReal

noncomputable section

variable {L α : ℝ} {k : ℕ}

private def derivativeProfile (f : AddCircle L → ℝ) : AddCircle L → ℝ :=
  profileOfPeriodic (circleJet L 1 f) (circleJet_periodic L 1 f)

private theorem liftCircle_derivativeProfile (f : AddCircle L → ℝ) :
    liftCircle L (derivativeProfile f) = deriv (liftCircle L f) := by
  rw [derivativeProfile, liftCircle_profileOfPeriodic, circleJet, iteratedDeriv_one]

private theorem circleJet_derivativeProfile (j : ℕ) (f : AddCircle L → ℝ) (z : ℝ) :
    circleJet L j (derivativeProfile f) z = circleJet L (j + 1) f z := by
  simp only [circleJet, liftCircle_derivativeProfile, iteratedDeriv_succ']

private theorem derivativeProfile_zero : derivativeProfile (L := L) 0 = 0 := by
  funext z
  refine Quotient.inductionOn z fun x ↦ ?_
  exact circleJet_zero L 1 x

private theorem holderEDist_derivativeProfile_le (f g : AddCircle L → ℝ) :
    holderEDist L k α (derivativeProfile f) (derivativeProfile g) ≤
      holderEDist L (k + 1) α f g := by
  have hjet : holderJetEDist L k (derivativeProfile f) (derivativeProfile g) ≤
      holderJetEDist L (k + 1) f g := by
    unfold holderJetEDist
    simp only [circleJet_derivativeProfile]
    conv_rhs => rw [Finset.sum_range_succ']
    exact le_self_add
  have hinc : holderIncrementEDist L k α (derivativeProfile f) (derivativeProfile g) =
      holderIncrementEDist L (k + 1) α f g := by
    unfold holderIncrementEDist
    congr 1
    funext x
    congr 1
    funext y
    split_ifs
    · rfl
    · congr 1
      change edist (circleJet L k (derivativeProfile f) x - circleJet L k (derivativeProfile f) y)
          (circleJet L k (derivativeProfile g) x - circleJet L k (derivativeProfile g) y) =
        edist (circleJet L (k + 1) f x - circleJet L (k + 1) f y)
          (circleJet L (k + 1) g x - circleJet L (k + 1) g y)
      simp only [circleJet_derivativeProfile]
  exact add_le_add hjet hinc.le

private def derivativeOfHolder (f : HolderProfile L (k + 1) α) : HolderProfile L k α :=
  ⟨derivativeProfile f.val, by
    rw [liftCircle_derivativeProfile]
    have hf : ContDiff ℝ ((k : ℕ∞ω) + 1) (liftCircle L f.val) := by
      simpa only [Nat.cast_add, Nat.cast_one] using f.property.1
    exact hf.deriv', by
    have h := holderEDist_derivativeProfile_le (k := k) (α := α) f.val 0
    rw [derivativeProfile_zero] at h
    exact ne_top_of_le_ne_top f.property.2 h⟩

private def derivativeHolderLinear : HolderProfile L (k + 1) α →ₗ[ℝ] HolderProfile L k α where
  toFun := derivativeOfHolder
  map_add' f g := by
    apply Subtype.ext
    funext z
    refine Quotient.inductionOn z fun x ↦ ?_
    change circleJet L 1 (f.val + g.val) x = circleJet L 1 f.val x + circleJet L 1 g.val x
    exact circleJet_add f.property.1 g.property.1 (by omega) x
  map_smul' c f := by
    apply Subtype.ext
    funext z
    refine Quotient.inductionOn z fun x ↦ ?_
    change circleJet L 1 (c • f.val) x = c • circleJet L 1 f.val x
    exact circleJet_smul c f.property.1 (by omega) x

private theorem norm_derivativeHolderLinear_le (f : HolderProfile L (k + 1) α) :
    ‖derivativeHolderLinear f‖ ≤ ‖f‖ := by
  change (holderEDist L k α (derivativeProfile f.val) 0).toReal ≤
    (holderEDist L (k + 1) α f.val 0).toReal
  have h := holderEDist_derivativeProfile_le (k := k) (α := α) f.val 0
  rw [derivativeProfile_zero] at h
  exact ENNReal.toReal_mono f.property.2 h

private def derivativeHolder : HolderProfile L (k + 1) α →L[ℝ] HolderProfile L k α :=
  derivativeHolderLinear.mkContinuous 1 fun f ↦ by
    simpa only [one_mul] using norm_derivativeHolderLinear_le f

private def lowerHolder (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : HolderProfile L (k + 1) α) : HolderProfile L k α :=
  HolderProfile.ofContDiffSucc hL hα₀ hα₁ f.property.1

private theorem dist_lowerHolder_le (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f g : HolderProfile L (k + 1) α) :
    dist (lowerHolder hL hα₀ hα₁ f) (lowerHolder hL hα₀ hα₁ g) ≤ ((k : ℝ) + 3) * dist f g := by
  rw [holderProfile_dist]
  change (holderEDist L k α f.val g.val).toReal ≤ ((k : ℝ) + 3) * dist f g
  have hbound : holderEDist L k α f.val g.val ≤ ENNReal.ofReal (((k : ℝ) + 3) * dist f g) := by
    apply holderEDist_le_of_jet_bounds hα₀ hα₁ f.property.1 g.property.1 dist_nonneg
    intro j hj z
    simpa only [Real.dist_eq] using dist_circleJet_le_dist_holderProfile hj f g z
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private def lowerHolderLinear (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    HolderProfile L (k + 1) α →ₗ[ℝ] HolderProfile L k α where
  toFun := lowerHolder hL hα₀ hα₁
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def lowerHolderCLM (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    HolderProfile L (k + 1) α →L[ℝ] HolderProfile L k α :=
  (lowerHolderLinear hL hα₀ hα₁).mkContinuous ((k : ℝ) + 3) fun f ↦ by
    change ‖lowerHolder hL hα₀ hα₁ f‖ ≤ ((k : ℝ) + 3) * ‖f‖
    simpa only [show lowerHolder hL hα₀ hα₁ (0 : HolderProfile L (k + 1) α) = 0 from
      Subtype.ext rfl, dist_zero_right] using dist_lowerHolder_le hL hα₀ hα₁ f 0

private def onSmoothClosure (F : HolderProfile L (k + 1) α →L[ℝ] HolderProfile L k α)
    (hF : MapsTo F (smoothHolderProfiles L (k + 1) α) (smoothHolderProfiles L k α)) :
    LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α where
  toFun f := ⟨F f.val, hF.closure F.continuous f.property⟩
  map_add' f g := Subtype.ext (F.map_add f.val g.val)
  map_smul' c f := Subtype.ext (F.map_smul c f.val)
  cont := (F.continuous.comp continuous_subtype_val).subtype_mk _

/-- Axial differentiation is a bounded map losing one spatial derivative. -/
def axialDerivative : LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α :=
  onSmoothClosure derivativeHolder fun f hf ↦ by
    change ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (derivativeProfile f.val))
    rw [liftCircle_derivativeProfile]
    exact (contDiff_infty_iff_deriv.mp hf).2

theorem liftCircle_axialDerivative (f : LittleHolder L (k + 1) α) :
    liftCircle L (axialDerivative f) = deriv (liftCircle L f) :=
  liftCircle_derivativeProfile f.val.val

theorem norm_axialDerivative_apply_le (f : LittleHolder L (k + 1) α) :
    ‖axialDerivative f‖ ≤ ‖f‖ := norm_derivativeHolderLinear_le f.val

theorem norm_axialDerivative_le :
    ‖(axialDerivative : LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α)‖ ≤ 1 :=
  axialDerivative.opNorm_le_bound zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_axialDerivative_apply_le f

/-- The same profile in the little Hölder space with one fewer derivative. -/
def lowerAxialOrder (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    LittleHolder L (k + 1) α →L[ℝ] LittleHolder L k α :=
  onSmoothClosure (lowerHolderCLM hL hα₀ hα₁) fun _ hf ↦ hf

@[simp] theorem lowerAxialOrder_apply (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L (k + 1) α) (z : AddCircle L) :
    lowerAxialOrder hL hα₀ hα₁ f z = f z := rfl

end

end DropFormation.Manuscript.S07.Prop01AxialDerivative
