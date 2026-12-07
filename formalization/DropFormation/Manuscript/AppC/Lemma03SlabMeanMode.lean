import DropFormation.Manuscript.AppC.Lemma02MeanLiftBounds

/-!
# The end-zero mean mode on a unit slab

The transverse affine field multiplied by the normalized axial bump lifts
one unit of total divergence. Its value and gradient vanish near both ends
of the length-one slab, so the mode can be used in the disjoint slab lifts
of Lemma C.3.
-/

namespace DropFormation.Manuscript.AppC.Lemma03SlabMeanMode

open Filter MeasureTheory Set
open AppA.Lemma01Piola (transverseMeanField transverseMeanField_axialComponent)
open AppA.Lemma02ZeroTrace (divergenceLp divergenceLp_ae)
open AppB.ScreenedPressureSlab
open Lemma02MeanLift Lemma02RampCancellation
open scoped ENNReal Topology

noncomputable section

private def meanBump : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

/-- A fixed unit-integral bump whose support lies strictly between the ends. -/
def meanCutoff : ℝ → ℝ := meanBump.normed volume

private theorem contDiff_meanCutoff : ContDiff ℝ (⊤ : ℕ∞) meanCutoff := meanBump.contDiff_normed

theorem tsupport_meanCutoff_subset : tsupport meanCutoff ⊆ Ioo (-(1 / 4 : ℝ)) (1 / 4) := by
  intro z hz
  change z ∈ tsupport (meanBump.normed volume) at hz
  rw [show tsupport (meanBump.normed volume) = Metric.closedBall (0 : ℝ) (1 / 8) from
    meanBump.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hz
  exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩

theorem integral_meanCutoff_unitInterval : (∫ z in Ioo (-(1 / 2 : ℝ)) (1 / 2), meanCutoff z) = 1 := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans meanBump.integral_normed
  intro z hz
  apply image_eq_zero_of_notMem_tsupport
  intro hSupp
  have hSmall := tsupport_meanCutoff_subset hSupp
  exact hz ⟨by linarith only [hSmall.1], by linarith only [hSmall.2]⟩

/-- The physical axial-bump correction on the slab. -/
def slabMeanMode (h : ℝ → ℝ) : Cartesian → Cartesian := bumpLift h meanCutoff

theorem contDiff_slabMeanMode {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hPos : ∀ z, 0 < h z) :
    ContDiff ℝ 1 (slabMeanMode h) :=
  contDiff_bumpLift hh (contDiff_meanCutoff.of_le (by simp)) hPos

theorem slabMeanMode_endSupport {h : ℝ → ℝ} {x : Cartesian}
    (hx : x 2 ∉ Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    slabMeanMode h x = 0 ∧ fderiv ℝ (slabMeanMode h) x = 0 :=
  bumpLift_endSupport (fun hz => hx (tsupport_meanCutoff_subset hz))

theorem slabMeanMode_axial (h : ℝ → ℝ) (x : Cartesian) : slabMeanMode h x 2 = 0 := by
  change bumpCoefficient h meanCutoff (x 2) * transverseMeanField x 2 = 0
  rw [transverseMeanField_axialComponent, mul_zero]

private theorem unitSlab_eq_rampSlab (h : ℝ → ℝ) (a : ℝ) :
    unitSlab h a = rampSlab h (Ioo (-a) a) := by
  ext x
  exact and_congr abs_lt Iff.rfl

theorem integral_divergence_slabMeanMode {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hPos : ∀ z, 0 < h z) (hUpper : ∀ z ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2), h z ≤ 11 / 10) :
    (∫ x in unitSlab h (1 / 2), divergenceOf (fderiv ℝ (slabMeanMode h) x)) = 1 := by
  let Z : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hC : Continuous (bumpCoefficient h meanCutoff) :=
    contDiff_meanCutoff.continuous.div (continuous_const.mul (hh.continuous.pow 2))
      (fun z => mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ (hPos z).ne'))
  have hBounded : Bornology.IsBounded (unitSlab h (1 / 2)) :=
    isBounded_unitSlab (by norm_num) hUpper
  have hInt : IntegrableOn (fun x : Cartesian => bumpCoefficient h meanCutoff (x 2))
      (unitSlab h (1 / 2)) :=
    ((hC.comp Z.continuous).continuousOn.integrableOn_compact hBounded.isCompact_closure).mono_set
      subset_closure
  rw [unitSlab_eq_rampSlab] at hInt ⊢
  exact integral_divergence_bumpLift hh.differentiable_one hPos
    (contDiff_meanCutoff.differentiable (by simp)) measurableSet_Ioo hInt integral_meanCutoff_unitInterval

/-- The fixed mode has uniformly bounded velocity and derivative in the slab `L²` spaces. -/
theorem exists_uniform_slabMeanMode_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ → ℝ},
    ContDiff ℝ 1 h → (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
    (∀ z, |deriv h z| ≤ 1 / 40) →
    let U := unitSlab h (1 / 2)
    ∃ hV : MemLp (slabMeanMode h) 2 (volume.restrict U),
      ∃ hG : MemLp (fderiv ℝ (slabMeanMode h)) 2 (volume.restrict U),
        ‖hV.toLp (slabMeanMode h)‖ + ‖hG.toLp (fderiv ℝ (slabMeanMode h))‖ ≤ C ∧
          (∫ x in U, divergenceLp U (hG.toLp (fderiv ℝ (slabMeanMode h))) x) = 1 := by
  let Z : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let S := unitSlab (fun _ => 11 / 10) (1 / 2)
  have hS : Bornology.IsBounded S := isBounded_unitSlab (by norm_num) (fun _ _ => le_rfl)
  obtain ⟨R₀, hR₀⟩ := hS.exists_norm_le
  let R := max R₀ 0
  let V := volume S
  have hR : 0 ≤ R := le_max_right _ _
  have hV : V < ∞ := hS.measure_lt_top
  have hCutoffCompact : HasCompactSupport meanCutoff := meanBump.hasCompactSupport_normed
  obtain ⟨B, hB⟩ := hCutoffCompact.exists_bound_of_continuous contDiff_meanCutoff.continuous
  obtain ⟨D, hD⟩ := hCutoffCompact.deriv.exists_bound_of_continuous
    (contDiff_meanCutoff.continuous_deriv (by simp))
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let C₀ := B * (‖transverseMeanField‖ * R)
  let C₁ := B * ‖transverseMeanField‖ + ((D + B) * ‖Z‖) * (‖transverseMeanField‖ * R)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨V.toReal ^ (1 / 2 : ℝ) * (C₀ + C₁), by positivity, ?_⟩
  intro h hh hRadius hSlope
  let U := unitSlab h (1 / 2)
  let μ := volume.restrict U
  have hU : MeasurableSet U := (isOpen_unitSlab (fun _ _ => hh.continuous.continuousAt)).measurableSet
  have hSub : U ⊆ S := fun x hx => ⟨hx.1, hx.2.trans_le (hRadius (x 2)).2⟩
  have hμVol : μ univ ≤ V := by
    rw [show μ = volume.restrict U from rfl, Measure.restrict_apply_univ]
    exact measure_mono hSub
  let _ : IsFiniteMeasure μ := ⟨hμVol.trans_lt hV⟩
  have hPos (z : ℝ) : 0 < h z := by linarith only [(hRadius z).1]
  have hReg := contDiff_slabMeanMode hh hPos
  have hPt (x : Cartesian) (hx : x ∈ U) :
      ‖slabMeanMode h x‖ ≤ C₀ ∧ ‖fderiv ℝ (slabMeanMode h) x‖ ≤ C₁ := by
    have hxR : ‖x - (0 : ℝ) • EuclideanSpace.single 2 1‖ ≤ R := by
      simpa only [zero_smul, sub_zero] using (hR₀ x (hSub hx)).trans (le_max_left R₀ 0)
    exact norm_bumpLift_bounds hh.differentiable_one (contDiff_meanCutoff.differentiable (by simp)) hPos
      (hRadius (x 2)).1 (hSlope (x 2)) (by simpa only [Real.norm_eq_abs] using hB (x 2))
      (by simpa only [Real.norm_eq_abs] using hD (x 2)) hxR
  have hPtAe : ∀ᵐ x ∂μ, ‖slabMeanMode h x‖ ≤ C₀ ∧ ‖fderiv ℝ (slabMeanMode h) x‖ ≤ C₁ :=
    (ae_restrict_mem hU).mono hPt
  have hVelocity : MemLp (slabMeanMode h) 2 μ :=
    MemLp.of_bound hReg.continuous.aestronglyMeasurable C₀ (hPtAe.mono fun _ hx => hx.1)
  have hGradient : MemLp (fderiv ℝ (slabMeanMode h)) 2 μ :=
    MemLp.of_bound (hReg.continuous_fderiv (by simp)).aestronglyMeasurable C₁
      (hPtAe.mono fun _ hx => hx.2)
  refine ⟨hVelocity, hGradient, ?_, ?_⟩
  · rw [mul_add]
    exact add_le_add (norm_toLp_le_of_bound hVelocity hV hμVol hC₀ (hPtAe.mono fun _ hx => hx.1))
      (norm_toLp_le_of_bound hGradient hV hμVol hC₁ (hPtAe.mono fun _ hx => hx.2))
  · have hEq : divergenceLp U (hGradient.toLp (fderiv ℝ (slabMeanMode h))) =ᵐ[μ]
        fun x => divergenceOf (fderiv ℝ (slabMeanMode h) x) := by
      filter_upwards [divergenceLp_ae U (hGradient.toLp _), hGradient.coeFn_toLp] with x hDiv hg
      rw [hDiv, hg]
    exact (integral_congr_ae hEq).trans (integral_divergence_slabMeanMode hh hPos
      (fun z _ => (hRadius z).2))

end

end DropFormation.Manuscript.AppC.Lemma03SlabMeanMode
