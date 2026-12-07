import DropFormation.Manuscript.AppC.Lemma03SectionalForce
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The axial force of the capillary disturbance

The compact wall traction changes the sectional momentum balance by the
derivative of the capillary primitive. Adding that primitive leaves a
constant force in the distributional sense. Its square integrability
fixes the constant to zero.
-/

namespace DropFormation.Manuscript.AppC.Lemma03CapillaryForce

open Filter MeasureTheory Set
open Prop01GraphBoundary Lemma03SectionalForce
open scoped ContDiff Topology

noncomputable section

def forceCorrection (e : ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  (2 * Real.pi) * (axialPrimitive 1 e h z - axialPrimitive 1 e (fun _ => 1) z)

/-- The value of the sectional disturbance force is fixed by the wall
load and vanishes on the straight ends. -/
theorem sectionalForce_eq_neg_correction {h F : ℝ → ℝ} {a b : ℝ} (e : ℝ)
    (hh : ContDiff ℝ 2 h) (hPos : ∀ z, 0 < h z) (hFlat : ∀ z ∉ Icc a b, h z = 1)
    (hF : MemLp F 2 volume)
    (hTest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z, deriv φ z * F z) = ∫ z, φ z * ((2 * Real.pi) * axialDensity 1 e h z)) :
    F =ᵐ[volume] -forceCorrection e h := by
  let P := forceCorrection e h
  let S (z : ℝ) := (2 * Real.pi) * axialDensity 1 e h z
  have hs : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  have hBase : axialPrimitive 1 e (fun _ => 1) = fun _ => (1 + (3 * e - 1 / 1) / 2) := by
    funext z
    simp [axialPrimitive, normalFactor]
  have hP (z : ℝ) : HasDerivAt P (S z) z := by
    rw [show P = fun z => (2 * Real.pi) * (axialPrimitive 1 e h z - (1 + (3 * e - 1 / 1) / 2)) by
      funext x
      change (2 * Real.pi) * (axialPrimitive 1 e h x - axialPrimitive 1 e (fun _ => 1) x) =
        (2 * Real.pi) * (axialPrimitive 1 e h x - (1 + (3 * e - 1 / 1) / 2))
      rw [hBase]]
    exact ((hasDerivAt_axialPrimitive (hPos z) ((hh.differentiable (by norm_num) z).hasDerivAt)
      ((hs.differentiable_one z).hasDerivAt)).sub_const _).const_mul _
  have hPZero (z : ℝ) (hz : z ∉ Icc a b) : P z = 0 := by
    have hLocal : h =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hz] with x hx
      exact hFlat x hx
    have hd : deriv h z = 0 := by simpa only [deriv_const] using hLocal.deriv_eq
    simp [P, forceCorrection, axialPrimitive, normalFactor, hFlat z hz, hd]
  have hPK : HasCompactSupport P := HasCompactSupport.of_support_subset_isCompact (K := Icc a b)
    isCompact_Icc fun z hz => not_not.mp (fun h => hz (hPZero z h))
  have hPC : Continuous P := continuous_iff_continuousAt.2 fun z => (hP z).continuousAt
  have hSC : Continuous S := continuous_const.mul (continuous_axialDensity 1 e hh hPos)
  have hP₂ : MemLp P 2 volume := hPC.memLp_of_hasCompactSupport hPK
  have hCorrect := sectionalForce_ae_zero (hF.add hP₂) (fun φ hφ hφK => by
    have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hφ' : Continuous (deriv φ) := hφ₁.continuous_deriv_one
    have hφ'K : HasCompactSupport (deriv φ) := by
      simpa only [fderiv_apply_one_eq_deriv] using hφK.fderiv_apply ℝ (1 : ℝ)
    have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := P) (g := φ) (v := 1)
      (by simp only [fderiv_apply_one_eq_deriv, funext fun z => (hP z).deriv]
          exact (hSC.mul hφ.continuous).integrable_of_hasCompactSupport hφK.mul_left)
      (by
        simp only [fderiv_apply_one_eq_deriv]
        change Integrable (P * deriv φ) volume
        exact (hPC.mul hφ').integrable_of_hasCompactSupport hφ'K.mul_left)
      ((hPC.mul hφ.continuous).integrable_of_hasCompactSupport hφK.mul_left)
      (fun z _ => (hP z).differentiableAt) (fun z _ => hφ₁.differentiable_one z)
    have hIP : Integrable (fun z => deriv φ z * P z) :=
      (hφ'.mul hPC).integrable_of_hasCompactSupport hφ'K.mul_right
    have hIF : Integrable (fun z => deriv φ z * F z) :=
      (hφ'.memLp_of_hasCompactSupport (p := 2) hφ'K).integrable_mul hF
    have hPart : (∫ z, deriv φ z * P z) = -(∫ z, φ z * S z) := by
      simpa only [fderiv_apply_one_eq_deriv, funext fun z => (hP z).deriv, mul_comm] using hIBP
    simp only [Pi.add_apply, mul_add]
    rw [integral_add hIF hIP, hTest φ hφ hφK, hPart, add_neg_cancel])
  exact hCorrect.mono fun z hz => eq_neg_of_add_eq_zero_left hz

end

end DropFormation.Manuscript.AppC.Lemma03CapillaryForce
