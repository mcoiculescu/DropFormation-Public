import DropFormation.Manuscript.S02.Prop01Balance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sectional-force cancellation on a cutoff ramp in Lemma C.2

The axial stress column may be paired with a separately translated velocity
on each ramp when its disk integral in the axial direction vanishes.
-/

namespace DropFormation.Manuscript.AppC.Lemma02RampCancellation

open Filter MeasureTheory Set
open scoped InnerProductSpace
open DropFormation.Manuscript.S02.Prop01Balance (sectionPoint)

private noncomputable def axialTransverse : Cartesian ≃ᵐ ℝ × Transverse :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem measurePreserving_axialTransverse : MeasurePreserving axialTransverse := by
  have hProd :
      MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact hProd.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

private theorem axialTransverse_symm_eq (z : ℝ) (x : Transverse) :
    axialTransverse.symm (z, x) = sectionPoint x z := by
  ext i
  fin_cases i <;> rfl

theorem ae_axial_ne (s : ℝ) : ∀ᵐ x : Cartesian, x 2 ≠ s := by
  have hp : ∀ᵐ p : ℝ × Transverse, p.1 ≠ s := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae
      (volume.ae_ne s)
  have h := measurePreserving_axialTransverse.quasiMeasurePreserving.ae hp
  filter_upwards [h] with x hx
  have hRep := congrArg (fun p : Cartesian => p 2)
    (axialTransverse_symm_eq (axialTransverse x).1 (axialTransverse x).2)
  simp only [Prod.eta, MeasurableEquiv.symm_apply_apply] at hRep
  change x 2 = (axialTransverse x).1 at hRep
  rw [hRep]
  exact hx

/-- The part of the real graph tube with axial coordinate in `J`. -/
def rampSlab (h : ℝ → ℝ) (J : Set ℝ) : Set Cartesian :=
  {p | p 2 ∈ J ∧ ‖(WithLp.toLp 2 ![p 0, p 1] : Transverse)‖ < h (p 2)}

theorem measurableSet_rampSlab {h : ℝ → ℝ} (hh : Measurable h)
    {J : Set ℝ} (hJ : MeasurableSet J) : MeasurableSet (rampSlab h J) := by
  have hAxial : Measurable (fun p : Cartesian => p 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable
  have hTransverse : Measurable (fun p : Cartesian => (WithLp.toLp 2 ![p 0, p 1] : Transverse)) :=
    (continuous_periodicProjection 0).fst.measurable
  exact (hJ.preimage hAxial).inter (measurableSet_lt hTransverse.norm (hh.comp hAxial))

private theorem sectionPoint_mem_rampSlab_iff {h : ℝ → ℝ} {J : Set ℝ}
    {z : ℝ} {x : Transverse} :
    sectionPoint x z ∈ rampSlab h J ↔ z ∈ J ∧ x ∈ Metric.ball (0 : Transverse) (h z) := by
  have hTransverse : WithLp.toLp 2 ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  change (z ∈ J ∧ ‖WithLp.toLp 2 ![x 0, x 1]‖ < h z) ↔ _
  rw [hTransverse, Metric.mem_ball, dist_zero_right]

/-- Fubini on a truncated tube in the same Cartesian coordinates as the stress. -/
theorem setIntegral_rampSlab_eq_iterated {h : ℝ → ℝ} (hh : Measurable h)
    {J : Set ℝ} (hJ : MeasurableSet J) {f : Cartesian → ℝ}
    (hf : IntegrableOn f (rampSlab h J)) :
    (∫ p in rampSlab h J, f p) =
      ∫ z in J, ∫ x in Metric.ball (0 : Transverse) (h z), f (sectionPoint x z) := by
  let S := rampSlab h J
  have hS : MeasurableSet S := measurableSet_rampSlab hh hJ
  have hInt : Integrable (S.indicator f) := (integrable_indicator_iff hS).2 hf
  have hPres := measurePreserving_axialTransverse.symm axialTransverse
  have hProduct :
      Integrable (fun y : ℝ × Transverse => S.indicator f (axialTransverse.symm y))
        ((volume : Measure ℝ).prod (volume : Measure Transverse)) :=
    hPres.integrable_comp_of_integrable hInt
  calc
    (∫ p in S, f p) = ∫ p, S.indicator f p := (integral_indicator hS).symm
    _ = ∫ y : ℝ × Transverse, S.indicator f (axialTransverse.symm y) :=
      (hPres.integral_comp' (S.indicator f)).symm
    _ = ∫ z : ℝ, ∫ x : Transverse, S.indicator f (axialTransverse.symm (z, x)) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod _ hProduct
    _ = ∫ z in J, ∫ x in Metric.ball (0 : Transverse) (h z), f (sectionPoint x z) := by
      rw [← integral_indicator hJ]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        by_cases hz : z ∈ J
        · rw [indicator_of_mem hz, ← integral_indicator Metric.isOpen_ball.measurableSet]
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            change S.indicator f (axialTransverse.symm (z, x)) = _
            rw [axialTransverse_symm_eq]
            by_cases hx : x ∈ Metric.ball (0 : Transverse) (h z)
            · have hMem : sectionPoint x z ∈ S := sectionPoint_mem_rampSlab_iff.mpr ⟨hz, hx⟩
              rw [indicator_of_mem hMem, indicator_of_mem hx]
            · have hNot : sectionPoint x z ∉ S := fun hm =>
                hx (sectionPoint_mem_rampSlab_iff.mp hm).2
              rw [indicator_of_notMem hNot, indicator_of_notMem hx]
        · rw [indicator_of_notMem hz]
          calc
            _ = ∫ _ : Transverse, (0 : ℝ) := by
              apply integral_congr_ae
              exact Eventually.of_forall fun x => by
                change S.indicator f (axialTransverse.symm (z, x)) = 0
                rw [axialTransverse_symm_eq]
                have hNot : sectionPoint x z ∉ S := fun hm =>
                  hz (sectionPoint_mem_rampSlab_iff.mp hm).1
                rw [indicator_of_notMem hNot]
            _ = 0 := integral_zero Transverse ℝ

/-- Multiplying the sectional axial force by an axial weight keeps its ramp integral zero. -/
theorem setIntegral_weighted_axialStress_eq_zero {h : ℝ → ℝ} (hh : Measurable h)
    {J : Set ℝ} (hJ : MeasurableSet J) {v : Cartesian → Cartesian} {g : ℝ → ℝ}
    (hv : IntegrableOn (fun p => g (p 2) * v p 2) (rampSlab h J))
    (hForce : ∀ᵐ z ∂(volume.restrict J),
      (∫ x in Metric.ball (0 : Transverse) (h z), v (sectionPoint x z) 2) = 0) :
    (∫ p in rampSlab h J, g (p 2) * v p 2) = 0 := by
  rw [setIntegral_rampSlab_eq_iterated hh hJ hv]
  calc
    _ = ∫ _z in J, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [hForce] with z hz
      change (∫ x in Metric.ball (0 : Transverse) (h z), g z * v (sectionPoint x z) 2) = 0
      rw [integral_const_mul, hz, mul_zero]
    _ = 0 := integral_zero ℝ ℝ

/-- An axial translation can be subtracted independently on either cutoff ramp. -/
theorem setIntegral_sub_axialTranslation {h : ℝ → ℝ} (hh : Measurable h)
    {J : Set ℝ} (hJ : MeasurableSet J) {v u : Cartesian → Cartesian} {g : ℝ → ℝ}
    (hv : IntegrableOn (fun p => g (p 2) * v p 2) (rampSlab h J))
    (hu : IntegrableOn (fun p => g (p 2) * ⟪v p, u p⟫_ℝ) (rampSlab h J))
    (hForce : ∀ᵐ z ∂(volume.restrict J),
      (∫ x in Metric.ball (0 : Transverse) (h z), v (sectionPoint x z) 2) = 0) (c : ℝ) :
    (∫ p in rampSlab h J, g (p 2) * ⟪v p, u p - c • EuclideanSpace.single 2 1⟫_ℝ) =
      ∫ p in rampSlab h J, g (p 2) * ⟪v p, u p⟫_ℝ := by
  have hPoint : (fun p => g (p 2) * ⟪v p, u p - c • EuclideanSpace.single 2 1⟫_ℝ) =
      fun p => g (p 2) * ⟪v p, u p⟫_ℝ - c * (g (p 2) * v p 2) := by
    funext p
    have hAxial : ⟪v p, EuclideanSpace.single 2 1⟫_ℝ = v p 2 := by
      simp [EuclideanSpace.inner_single_right]
    rw [inner_sub_right, real_inner_smul_right, hAxial]
    ring
  rw [hPoint, integral_sub hu (hv.const_mul c), integral_const_mul,
    setIntegral_weighted_axialStress_eq_zero hh hJ hv hForce, mul_zero, sub_zero]

end DropFormation.Manuscript.AppC.Lemma02RampCancellation
