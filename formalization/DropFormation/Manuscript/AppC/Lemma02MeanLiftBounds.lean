import DropFormation.Manuscript.AppC.Lemma02LpPressure
import DropFormation.Manuscript.AppC.Lemma02MeanLift
import DropFormation.Manuscript.AppC.Lemma02RadiusBounds
import DropFormation.Manuscript.AppC.Lemma02RadiusSlab
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Uniform bounds for the axial mean correction
-/

open Filter MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.AppC.Lemma02MeanLift

open AppA.Lemma01Piola Lemma02RampCancellation

/-- The prescribed affine correction is C¹ on the physical tube. -/
theorem contDiff_bumpLift {h ζ : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hζ : ContDiff ℝ 1 ζ)
    (hPos : ∀ z, 0 < h z) : ContDiff ℝ 1 (bumpLift h ζ) := by
  let axial : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hc : ContDiff ℝ 1 (bumpCoefficient h ζ) :=
    hζ.div (contDiff_const.mul (hh.pow 2))
      (fun z => mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ (hPos z).ne'))
  exact (hc.comp axial.contDiff).smul transverseMeanField.contDiff

/-- The end-zero property also holds for the entire derivative. -/
theorem bumpLift_endSupport {h ζ : ℝ → ℝ} {x : Cartesian} (hx : x 2 ∉ tsupport ζ) :
    bumpLift h ζ x = 0 ∧ fderiv ℝ (bumpLift h ζ) x = 0 := by
  let axial : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hSupport : tsupport (bumpLift h ζ) ⊆ axial ⁻¹' tsupport ζ :=
    closure_minimal
      (fun y hy => subset_tsupport ζ fun h => hy (bumpLift_eq_zero_of_bump_eq_zero h))
      (isClosed_closure.preimage axial.continuous)
  have hn : x ∉ tsupport (bumpLift h ζ) := fun h => hx (hSupport h)
  exact ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn⟩

/-- The correction derivative is a sum of its axial rank-one part and its transverse part. -/
theorem fderiv_bumpLift {h ζ : ℝ → ℝ} (hh : Differentiable ℝ h) (hPos : ∀ z, 0 < h z)
    (hζ : Differentiable ℝ ζ) (x : Cartesian) :
    fderiv ℝ (bumpLift h ζ) x = bumpCoefficient h ζ (x 2) • transverseMeanField +
      ((deriv (bumpCoefficient h ζ) (x 2)) • (EuclideanSpace.proj (2 : Fin 3))).smulRight
        (transverseMeanField x) := by
  let axial : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let c := bumpCoefficient h ζ
  have hPi : Differentiable ℝ (fun _ : ℝ => Real.pi) := differentiable_const _
  have hC : Differentiable ℝ c := hζ.div (hPi.mul (hh.pow 2))
    fun z => mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ (hPos z).ne')
  have hD : fderiv ℝ (c ∘ axial) x = (deriv c (x 2)) • axial := by
    have hd := ((hC (x 2)).hasDerivAt).comp_hasFDerivAt x axial.hasFDerivAt
    rw [hd.fderiv]
  have hA : DifferentiableAt ℝ (c ∘ axial) x := (hC.comp axial.differentiable).differentiableAt
  change fderiv ℝ (fun y => (c ∘ axial) y • transverseMeanField y) x = _
  rw [fderiv_fun_smul hA transverseMeanField.differentiableAt, transverseMeanField.fderiv, hD]
  rfl

end DropFormation.Manuscript.AppC.Lemma02MeanLift

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology

namespace DropFormation.Manuscript.AppC.Lemma02MeanLift

open AppA.Lemma01Piola Lemma02RampCancellation

/-- Pointwise uniform bounds on the scalar and axial derivative of the mean correction. -/
theorem bumpCoefficient_bounds {h ζ : ℝ → ℝ} {z B D : ℝ}
    (hh : DifferentiableAt ℝ h z) (hζ : DifferentiableAt ℝ ζ z)
    (hhLower : (9 / 10 : ℝ) ≤ h z) (hhSlope : |deriv h z| ≤ 1 / 40)
    (hB : |ζ z| ≤ B) (hD : |deriv ζ z| ≤ D) :
    |bumpCoefficient h ζ z| ≤ B ∧ |deriv (bumpCoefficient h ζ) z| ≤ D + B := by
  have hhPos : 0 < h z := by linarith only [hhLower]
  have hπ : 0 < Real.pi := Real.pi_pos
  have hden : 1 ≤ Real.pi * h z ^ 2 := by
    have bound : (9 / 10 : ℝ) ^ 2 ≤ h z ^ 2 :=
      (sq_le_sq₀ (by norm_num) hhPos.le).mpr hhLower
    calc
      1 ≤ Real.pi * (9 / 10 : ℝ) ^ 2 := by nlinarith only [Real.two_le_pi]
      _ ≤ Real.pi * h z ^ 2 := mul_le_mul_of_nonneg_left bound hπ.le
  have hdenPos : 0 < Real.pi * h z ^ 2 := lt_of_lt_of_le zero_lt_one hden
  have bound_div (s : ℝ) : |s / (Real.pi * h z ^ 2)| ≤ |s| := by
    rw [abs_div, abs_of_pos hdenPos]
    exact div_le_self (abs_nonneg _) hden
  have hVal : |bumpCoefficient h ζ z| ≤ B := (bound_div (ζ z)).trans hB
  have hRule : deriv (bumpCoefficient h ζ) z =
      deriv ζ z / (Real.pi * h z ^ 2) - (2 * deriv h z / h z) * bumpCoefficient h ζ z := by
    have hPower : HasDerivAt (fun y => h y ^ 2) (2 * h z * deriv h z) z := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hh.hasDerivAt.fun_pow 2
    have hDen : HasDerivAt (fun y => Real.pi * h y ^ 2) (Real.pi * (2 * h z * deriv h z)) z :=
      hPower.const_mul Real.pi
    have hQuot := (hζ.hasDerivAt.fun_div hDen hdenPos.ne').deriv
    unfold bumpCoefficient
    rw [hQuot]
    field_simp [hπ.ne', hhPos.ne']
  have hRat : |2 * deriv h z / h z| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hhPos, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    apply (div_le_iff₀ hhPos).mpr
    linarith only [hhSlope, hhLower]
  refine ⟨hVal, ?_⟩
  rw [hRule]
  calc
    _ ≤ |deriv ζ z / (Real.pi * h z ^ 2)| +
        |(2 * deriv h z / h z) * bumpCoefficient h ζ z| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le _ (-((2 * deriv h z / h z) * bumpCoefficient h ζ z))
    _ ≤ D + B := by
      rw [abs_mul]
      exact add_le_add ((bound_div _).trans hD)
        ((mul_le_mul_of_nonneg_right hRat (abs_nonneg _)).trans (by simpa using hVal))

/-- Uniform derivative bound on any translate of the slab, with no dependence on its centre. -/
theorem norm_bumpLift_bounds {h ζ : ℝ → ℝ} {x : Cartesian} {c B D R : ℝ}
    (hh : Differentiable ℝ h) (hζ : Differentiable ℝ ζ) (hPos : ∀ z, 0 < h z)
    (hhLower : (9 / 10 : ℝ) ≤ h (x 2)) (hhSlope : |deriv h (x 2)| ≤ 1 / 40)
    (hB : |ζ (x 2)| ≤ B) (hD : |deriv ζ (x 2)| ≤ D)
    (hx : ‖x - c • EuclideanSpace.single 2 1‖ ≤ R) :
    ‖bumpLift h ζ x‖ ≤ B * (‖transverseMeanField‖ * R) ∧
      ‖fderiv ℝ (bumpLift h ζ) x‖ ≤ B * ‖transverseMeanField‖ +
        ((D + B) * ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2‖) * (‖transverseMeanField‖ * R) := by
  let Z : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hTrans (y : Cartesian) : transverseMeanField (y - c • EuclideanSpace.single 2 1) =
      transverseMeanField y := by
    rw [sub_eq_add_neg, ← neg_smul, transverseMeanField_axialTranslation]
  have hField : ‖transverseMeanField x‖ ≤ ‖transverseMeanField‖ * R := by
    rw [← hTrans x]
    exact (transverseMeanField.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  obtain ⟨hCoeff, hDeriv⟩ := bumpCoefficient_bounds (hh _) (hζ _) hhLower hhSlope hB hD
  have hB₀ := (abs_nonneg _).trans hB
  have hD₀ := (abs_nonneg _).trans hD
  constructor
  · rw [bumpLift, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hCoeff hField (norm_nonneg _) hB₀
  · rw [fderiv_bumpLift hh hPos hζ]
    refine (norm_add_le _ _).trans ?_
    simp only [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
    refine add_le_add (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)) ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hDeriv (norm_nonneg Z)) hField
      (norm_nonneg _) (mul_nonneg (add_nonneg hD₀ hB₀) (norm_nonneg Z))

end DropFormation.Manuscript.AppC.Lemma02MeanLift

open Filter MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.AppC.Lemma02MeanLift

private theorem abs_le_of_continuous_compactSupport {f : ℝ → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |f z| ≤ B := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ tsupport f
  · rw [← Real.norm_eq_abs]
    exact (hB z hz).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]
    exact le_max_right _ _

/-- A translated, normalized smooth axial bump with uniform bounds on its value and derivative. -/
theorem exists_uniform_axialBump : ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧ ∀ c : ℝ,
    ∃ ζ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ tsupport ζ ⊆ Icc (c - 1 / 8) (c + 1 / 8) ∧
      (∫ z, ζ z) = 1 ∧ ∀ z, |ζ z| ≤ M ∧ |deriv ζ z| ≤ N := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let ψ := b.normed volume
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := b.contDiff_normed
  have hψc : HasCompactSupport ψ := b.hasCompactSupport_normed
  obtain ⟨M, hM, hψM⟩ := abs_le_of_continuous_compactSupport hψ.continuous hψc
  obtain ⟨N, hN, hψN⟩ := abs_le_of_continuous_compactSupport
    (hψ.continuous_deriv (by simp)) hψc.deriv
  refine ⟨M, N, hM, hN, fun c => ?_⟩
  let T (z : ℝ) := z - c
  let ζ := ψ ∘ T
  have hT : ContDiff ℝ (⊤ : ℕ∞) T := contDiff_id.sub contDiff_const
  have hζSupport : tsupport ζ ⊆ T ⁻¹' tsupport ψ :=
    closure_minimal (fun _ hx => subset_tsupport ψ hx) (isClosed_closure.preimage hT.continuous)
  refine ⟨ζ, hψ.comp hT, ?_, ?_, fun z => ⟨hψM (T z), ?_⟩⟩
  · intro z hz
    have hz₁ := hζSupport hz
    change z - c ∈ tsupport ψ at hz₁
    rw [show tsupport ψ = Metric.closedBall (0 : ℝ) (1 / 8) from b.tsupport_normed_eq,
      Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hz₁
    exact ⟨by linarith only [hz₁.1], by linarith only [hz₁.2]⟩
  · change (∫ z, ψ (z - c)) = 1
    simpa only [sub_eq_add_neg] using (integral_add_right_eq_self (μ := volume) ψ (-c)).trans
      b.integral_normed
  · have hT₁ : HasDerivAt T 1 z := (hasDerivAt_id z).sub_const c
    have hD := (((hψ.differentiable (by simp)) (T z)).hasDerivAt.comp z hT₁).deriv
    simpa only [ζ, hD, mul_one] using hψN (T z)

end DropFormation.Manuscript.AppC.Lemma02MeanLift

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppC.Lemma02MeanLift

open AppA.Lemma01Piola AppA.Lemma02ZeroTrace AppA.Lemma02WeakKorn
open Lemma02EnergyGeometry Lemma02RadiusSlab Lemma02RampCancellation

theorem norm_toLp_le_of_bound {F : Type*} [NormedAddCommGroup F] {μ : Measure Cartesian}
    {f : Cartesian → F} (hf : MemLp f 2 μ) {V : ℝ≥0∞} (hV : V < ∞) (hμ : μ univ ≤ V)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    ‖hf.toLp f‖ ≤ V.toReal ^ (1 / 2 : ℝ) * B := by
  have hHalf : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
  have h₀ : eLpNorm f 2 μ ≤ V ^ (1 / 2 : ℝ) * ENNReal.ofReal B := by
    refine (eLpNorm_le_of_ae_bound h).trans ?_
    rw [hHalf]
    gcongr
  have h₁ : V ^ (1 / 2 : ℝ) * ENNReal.ofReal B ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hV.ne)
      ENNReal.ofReal_lt_top).ne
  rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono h₁ h₀

/-- One gradient for the mean correction, with a common L² bound and unit total divergence. -/
theorem exists_uniform_meanLift : ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ → ℝ) (c : ℝ),
    ContDiff ℝ 1 h → (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
    (∀ z, |deriv h z| ≤ 1 / 40) → ∃ ζ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ζ ∧ tsupport ζ ⊆ Icc (c - 1 / 8) (c + 1 / 8) ∧
      MemLp (bumpLift h ζ) 2 (volume.restrict (radiusSlab h c)) ∧
      ∃ hG : MemLp (fderiv ℝ (bumpLift h ζ)) 2 (volume.restrict (radiusSlab h c)),
        ‖hG.toLp (fderiv ℝ (bumpLift h ζ))‖ ≤ C ∧
        (∫ x in radiusSlab h c, divergenceLp _ (hG.toLp (fderiv ℝ (bumpLift h ζ))) x) = 1 := by
  obtain ⟨R, hR₀, V, hV, hBound⟩ := exists_uniform_radiusSlab_bounds
  obtain ⟨M, N, hM, hN, hBump⟩ := exists_uniform_axialBump
  let Z : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let M₁ := M * (‖transverseMeanField‖ * R)
  let M₂ := M * ‖transverseMeanField‖ + ((N + M) * ‖Z‖) * (‖transverseMeanField‖ * R)
  have hM₂ : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  refine ⟨V.toReal ^ (1 / 2 : ℝ) * M₂, by positivity, ?_⟩
  intro h c hh hRadius hSlope
  obtain ⟨ζ, hζ, hζSupp, hζInt, hζBound⟩ := hBump c
  let J := Ioo (c - h c) (c + h c)
  let S := radiusSlab h c
  let μ := volume.restrict S
  have hS : MeasurableSet S := measurableSet_rampSlab hh.continuous.measurable measurableSet_Ioo
  have hc : h c ≤ 3 / 2 := (hRadius c).2.trans (by norm_num)
  obtain ⟨hSNorm, hSVol⟩ := hBound h c hc (fun z _ => (hRadius z).2)
  have hμVol : μ univ ≤ V := by simpa only [μ, Measure.restrict_apply_univ] using hSVol
  let _ : IsFiniteMeasure μ := ⟨hμVol.trans_lt hV⟩
  have hPos (z : ℝ) : 0 < h z := by linarith only [(hRadius z).1]
  have hζ₁ : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
  have hReg := contDiff_bumpLift hh hζ₁ hPos
  have hPt (x : Cartesian) (hx : x ∈ S) :
      ‖bumpLift h ζ x‖ ≤ M₁ ∧ ‖fderiv ℝ (bumpLift h ζ) x‖ ≤ M₂ :=
    norm_bumpLift_bounds hh.differentiable_one (hζ.differentiable (by simp)) hPos
      (hRadius (x 2)).1 (hSlope (x 2)) (hζBound (x 2)).1 (hζBound (x 2)).2 (hSNorm x hx)
  have hPtAe : ∀ᵐ x ∂μ, ‖bumpLift h ζ x‖ ≤ M₁ ∧ ‖fderiv ℝ (bumpLift h ζ) x‖ ≤ M₂ :=
    (ae_restrict_mem hS).mono hPt
  have hU : MemLp (bumpLift h ζ) 2 μ :=
    MemLp.of_bound hReg.continuous.aestronglyMeasurable M₁ (hPtAe.mono fun _ hx => hx.1)
  have hG : MemLp (fderiv ℝ (bumpLift h ζ)) 2 μ :=
    MemLp.of_bound (hReg.continuous_fderiv (by simp)).aestronglyMeasurable M₂
      (hPtAe.mono fun _ hx => hx.2)
  refine ⟨ζ, hζ, hζSupp, hU, hG, norm_toLp_le_of_bound hG hV hμVol hM₂ (hPtAe.mono fun _ hx => hx.2), ?_⟩
  have hZ : Continuous (bumpCoefficient h ζ) := hζ.continuous.div
    (continuous_const.mul (hh.continuous.pow 2))
    (fun z => mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ (hPos z).ne'))
  have hQ : MemLp (fun x : Cartesian => bumpCoefficient h ζ (x 2)) 2 μ :=
    MemLp.of_bound (hZ.comp Z.continuous).aestronglyMeasurable M
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact (bumpCoefficient_bounds (hh.differentiable_one _) (hζ₁.differentiable_one _)
          (hRadius (x 2)).1 (hSlope (x 2)) (hζBound (x 2)).1 (hζBound (x 2)).2).1)
  have hJ : (∫ z in J, ζ z) = 1 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hζInt
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hSζ
    have hSmall := hζSupp hSζ
    exact hz ⟨by linarith only [hSmall.1, (hRadius c).1], by linarith only [hSmall.2, (hRadius c).1]⟩
  have hEq : divergenceLp S (hG.toLp (fderiv ℝ (bumpLift h ζ))) =ᵐ[μ]
      fun x => divergenceOf (fderiv ℝ (bumpLift h ζ) x) := by
    filter_upwards [divergenceLp_ae S (hG.toLp _), hG.coeFn_toLp] with x hDiv hg
    rw [hDiv, hg]
  exact (integral_congr_ae hEq).trans (integral_divergence_bumpLift hh.differentiable_one hPos
    hζ₁.differentiable_one measurableSet_Ioo (hQ.integrable (by norm_num)) hJ)

end DropFormation.Manuscript.AppC.Lemma02MeanLift
