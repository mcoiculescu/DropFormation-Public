import DropFormation.Manuscript.AppA.Lemma01DilationGraph
import DropFormation.Manuscript.AppA.Lemma01LpRestriction

/-!
# Normalization of the divergence datum on a measurable domain
-/

namespace DropFormation.Manuscript.AppA.Lemma01DilationGraph

open ContinuousLinearMap Function MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01Dilation
open DropFormation.Manuscript.AppA.Lemma01LpRestriction

noncomputable section

variable (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) {U : Set Cartesian}

theorem measurableSet_normalizedDomain (hU : MeasurableSet U) :
    MeasurableSet (normalizedDomain c ρ hρ.ne' U) :=
  (dilation c ρ hρ.ne').continuous.measurable hU

/-- Change coordinates in the scalar datum on the domain. -/
def normalizeDatum (hU : MeasurableSet U) :
    Lp ℝ 2 (volume.restrict U) →L[ℝ] Lp ℝ 2
      (volume.restrict (normalizedDomain c ρ hρ.ne' U)) :=
  (restrictionLp (normalizedDomain c ρ hρ.ne' U)).comp
    ((lpNormalize c hρ).comp (zeroExtendLp U hU))

variable (hU : MeasurableSet U)

theorem zeroExtendLp_normalizeDatum (q : Lp ℝ 2 (volume.restrict U)) :
    zeroExtendLp (normalizedDomain c ρ hρ.ne' U) (measurableSet_normalizedDomain c hρ hU)
      (normalizeDatum c hρ hU q) = lpNormalize c hρ (zeroExtendLp U hU q) := by
  let V := normalizedDomain c ρ hρ.ne' U
  let f := lpNormalize c hρ (zeroExtendLp U hU q)
  have hV : MeasurableSet V := measurableSet_normalizedDomain c hρ hU
  change zeroExtendLp V hV (restrictionLp V f) = f
  apply zeroExtendLp_restrictionLp_of_ae_eq_zero V hV f
  have hRep : ⇑f =ᵐ[volume] U.indicator (q : Cartesian → ℝ) ∘ dilation c ρ hρ.ne' :=
    (coeFn_lpNormalize c hρ (zeroExtendLp U hU q)).trans
      ((dilation_quasiMeasurePreserving c hρ).ae_eq_comp (zeroExtendLp_coeFn U hU q))
  refine (hRep.restrict (s := Vᶜ)).trans ?_
  filter_upwards [ae_restrict_mem hV.compl] with y hy
  exact indicator_of_notMem (show dilation c ρ hρ.ne' y ∉ U from hy) _

theorem norm_normalizeDatum_sq (q : Lp ℝ 2 (volume.restrict U)) :
    ‖normalizeDatum c hρ hU q‖ ^ 2 = (ρ ^ 3)⁻¹ * ‖q‖ ^ 2 := by
  calc
    _ = ‖zeroExtendLp (normalizedDomain c ρ hρ.ne' U)
        (measurableSet_normalizedDomain c hρ hU) (normalizeDatum c hρ hU q)‖ ^ 2 := by
      rw [norm_zeroExtendLp_apply]
    _ = _ := by
      rw [zeroExtendLp_normalizeDatum, norm_lpNormalize_sq, norm_zeroExtendLp_apply]

private theorem integral_zeroExtend {V : Set Cartesian} (hV : MeasurableSet V)
    (q : Lp ℝ 2 (volume.restrict V)) :
    (∫ y : Cartesian, zeroExtendLp V hV q y) = ∫ y in V, q y := by
  rw [integral_congr_ae (zeroExtendLp_coeFn V hV q), integral_indicator hV]

theorem integral_normalizeDatum (q : Lp ℝ 2 (volume.restrict U)) :
    (∫ y in normalizedDomain c ρ hρ.ne' U, normalizeDatum c hρ hU q y) =
      (ρ ^ 3)⁻¹ * ∫ x in U, q x := by
  calc
    _ = ∫ y : Cartesian, zeroExtendLp (normalizedDomain c ρ hρ.ne' U)
        (measurableSet_normalizedDomain c hρ hU) (normalizeDatum c hρ hU q) y :=
      (integral_zeroExtend _ _).symm
    _ = ∫ y : Cartesian, zeroExtendLp U hU q (dilation c ρ hρ.ne' y) := by
      rw [zeroExtendLp_normalizeDatum]
      exact integral_congr_ae (coeFn_lpNormalize c hρ (zeroExtendLp U hU q))
    _ = _ := by
      rw [integral_comp_dilation c hρ (zeroExtendLp U hU q), integral_zeroExtend, smul_eq_mul]

end

end DropFormation.Manuscript.AppA.Lemma01DilationGraph
