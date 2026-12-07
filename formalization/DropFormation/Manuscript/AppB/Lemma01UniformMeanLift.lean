import DropFormation.Manuscript.AppC.Lemma02MeanLiftBounds
import DropFormation.Manuscript.AppB.ScreenedPressureSlab

/-!
# The mean-divergence correction on the unit slab

The translated bump from Lemma C.2 stays fixed at the centre of the slab.
Its transverse affine field has unit total divergence and vanishes near
the axial ends. Its Sobolev bounds use the radius and slope on the slab.
-/

namespace DropFormation.Manuscript.AppB.Lemma01UniformMeanLift

open ContinuousLinearMap Filter MeasureTheory Set
open AppA.Lemma01Piola AppA.Lemma02ZeroTrace AppC.Lemma02MeanLift
  AppC.Lemma02RampCancellation ScreenedPressureSlab
open scoped ENNReal Topology

private theorem coefficient_bounds {h ζ : ℝ → ℝ} {z K B D : ℝ}
    (hh : DifferentiableAt ℝ h z) (hζ : DifferentiableAt ℝ ζ z) (hK : 0 ≤ K)
    (hLower : (9 / 10 : ℝ) ≤ h z) (hSlope : |deriv h z| ≤ K)
    (hB : |ζ z| ≤ B) (hD : |deriv ζ z| ≤ D) :
    |bumpCoefficient h ζ z| ≤ B ∧ |deriv (bumpCoefficient h ζ) z| ≤ D + 3 * K * B := by
  have hPos : 0 < h z := by linarith only [hLower]
  have hDen : 1 ≤ Real.pi * h z ^ 2 := by
    have hSq : (9 / 10 : ℝ) ^ 2 ≤ h z ^ 2 :=
      (sq_le_sq₀ (by norm_num) hPos.le).mpr hLower
    calc
      1 ≤ Real.pi * (9 / 10 : ℝ) ^ 2 := by nlinarith only [Real.two_le_pi]
      _ ≤ _ := mul_le_mul_of_nonneg_left hSq Real.pi_pos.le
  have hDenPos : 0 < Real.pi * h z ^ 2 := zero_lt_one.trans_le hDen
  have hDiv (u : ℝ) : |u / (Real.pi * h z ^ 2)| ≤ |u| := by
    rw [abs_div, abs_of_pos hDenPos]
    exact div_le_self (abs_nonneg _) hDen
  have hVal : |bumpCoefficient h ζ z| ≤ B := (hDiv (ζ z)).trans hB
  have hRule : deriv (bumpCoefficient h ζ) z = deriv ζ z / (Real.pi * h z ^ 2) -
      (2 * deriv h z / h z) * bumpCoefficient h ζ z := by
    have hPower : HasDerivAt (fun y => h y ^ 2) (2 * h z * deriv h z) z := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hh.hasDerivAt.fun_pow 2
    have hDenum : HasDerivAt (fun y => Real.pi * h y ^ 2) (Real.pi * (2 * h z * deriv h z)) z :=
      hPower.const_mul Real.pi
    unfold bumpCoefficient
    rw [(hζ.hasDerivAt.fun_div hDenum hDenPos.ne').deriv]
    field_simp [Real.pi_ne_zero, hPos.ne']
  have hRatio : |2 * deriv h z / h z| ≤ 3 * K := by
    rw [abs_div, abs_mul, abs_of_pos hPos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ hPos).mpr
    have hProduct := mul_le_mul_of_nonneg_left hLower (show 0 ≤ 3 * K by positivity)
    nlinarith only [hSlope, hProduct, hK]
  refine ⟨hVal, ?_⟩
  rw [hRule]
  calc
    _ ≤ |deriv ζ z / (Real.pi * h z ^ 2)| + |(2 * deriv h z / h z) * bumpCoefficient h ζ z| :=
      abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add ((hDiv _).trans hD) (mul_le_mul hRatio hVal (abs_nonneg _) (by positivity))

private theorem norm_bumpLift_bounds_of_slope {h ζ : ℝ → ℝ} {x : Cartesian} {K B D R : ℝ}
    (hh : Differentiable ℝ h) (hζ : Differentiable ℝ ζ) (hPos : ∀ z, 0 < h z)
    (hK : 0 ≤ K) (hD₀ : 0 ≤ D) (hLower : (9 / 10 : ℝ) ≤ h (x 2))
    (hSlope : |deriv h (x 2)| ≤ K) (hB : |ζ (x 2)| ≤ B) (hD : |deriv ζ (x 2)| ≤ D)
    (hx : ‖x‖ ≤ R) :
    ‖bumpLift h ζ x‖ ≤ B * (‖transverseMeanField‖ * R) ∧
      ‖fderiv ℝ (bumpLift h ζ) x‖ ≤ B * ‖transverseMeanField‖ +
        ((D + 3 * K * B) * ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2‖) *
          (‖transverseMeanField‖ * R) := by
  let Z : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans hB
  have hField : ‖transverseMeanField x‖ ≤ ‖transverseMeanField‖ * R :=
    (transverseMeanField.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  obtain ⟨hCoeff, hDeriv⟩ := coefficient_bounds (hh _) (hζ _) hK hLower hSlope hB hD
  constructor
  · rw [bumpLift, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hCoeff hField (norm_nonneg _) hB₀
  · rw [fderiv_bumpLift hh hPos hζ]
    refine (norm_add_le _ _).trans ?_
    simp only [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
    refine add_le_add (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)) ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hDeriv (norm_nonneg Z)) hField
      (norm_nonneg _) (by positivity)

private theorem unitSlab_eq_rampSlab (h : ℝ → ℝ) :
    unitSlab h 1 = rampSlab h (Ioo (-1 : ℝ) 1) := by
  ext x
  change (|x 2| < 1 ∧ ‖transversePart x‖ < h (x 2)) ↔
    x 2 ∈ Ioo (-1 : ℝ) 1 ∧ ‖transversePart x‖ < h (x 2)
  exact and_congr abs_lt Iff.rfl

private theorem norm_le_two_of_lateral_bounds {x : Cartesian}
    (hAxial : |x 2| < 1) (hTransverse : ‖transversePart x‖ ≤ (11 / 10 : ℝ)) : ‖x‖ ≤ 2 := by
  have hSq : ‖x‖ ^ 2 = ‖transversePart x‖ ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, transversePart]
  have hRad := pow_le_pow_left₀ (norm_nonneg _) hTransverse 2
  have hAx := pow_le_pow_left₀ (abs_nonneg _) hAxial.le 2
  rw [sq_abs] at hAx
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
  linarith only [hSq, hRad, hAx]

/-- A fixed compactly supported axial bump supplies the mean divergence correction uniformly in `h`. -/
theorem exists_uniform_unitSlab_meanLift (K : ℝ) (hK : 0 ≤ K) :
    ∃ C U : ℝ, 0 ≤ C ∧ 0 ≤ U ∧ ∀ (h : ℝ → ℝ), ContDiff ℝ 1 h → (∀ z, 0 < h z) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ K) →
      ∃ ζ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ tsupport ζ ⊆ Icc (-(1 / 8 : ℝ)) (1 / 8) ∧
        (∫ z, ζ z) = 1 ∧ ContDiff ℝ 1 (bumpLift h ζ) ∧
        (∀ x : Cartesian, x 2 ∉ Icc (-(1 / 8 : ℝ)) (1 / 8) →
          bumpLift h ζ x = 0 ∧ fderiv ℝ (bumpLift h ζ) x = 0) ∧
        (∀ x : Cartesian, |x 2| < 1 → ‖transversePart x‖ ≤ h (x 2) → ‖bumpLift h ζ x‖ ≤ U) ∧
        ∃ hU : MemLp (bumpLift h ζ) 2 (volume.restrict (unitSlab h 1)),
        ∃ hG : MemLp (fderiv ℝ (bumpLift h ζ)) 2 (volume.restrict (unitSlab h 1)),
          ‖hU.toLp (bumpLift h ζ)‖ + ‖hG.toLp (fderiv ℝ (bumpLift h ζ))‖ ≤ C ∧
          (∫ x in unitSlab h 1, divergenceLp _ (hG.toLp (fderiv ℝ (bumpLift h ζ))) x) = 1 := by
  let R : ℝ := 2
  have hR : 0 ≤ R := by norm_num [R]
  let V := volume (Metric.closedBall (0 : Cartesian) R)
  have hV : V < ∞ := (isCompact_closedBall (0 : Cartesian) R).measure_lt_top
  obtain ⟨B, D, hB, hD, hBump⟩ := exists_uniform_axialBump
  obtain ⟨ζ, hζ, hζSupp, hζInt, hζBound⟩ := hBump 0
  let Z : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let U₀ := B * (‖transverseMeanField‖ * R)
  let U₁ := B * ‖transverseMeanField‖ + ((D + 3 * K * B) * ‖Z‖) * (‖transverseMeanField‖ * R)
  have hU₀ : 0 ≤ U₀ := by dsimp only [U₀]; positivity
  have hU₁ : 0 ≤ U₁ := by dsimp only [U₁]; positivity
  let C := V.toReal ^ (1 / 2 : ℝ) * U₀ + V.toReal ^ (1 / 2 : ℝ) * U₁
  refine ⟨C, U₀, (by dsimp only [C]; positivity), hU₀, ?_⟩
  intro h hh hPos hHeight hSlope
  let S := unitSlab h 1
  let μ := volume.restrict S
  have hS : MeasurableSet S :=
    (isOpen_unitSlab (h := h) (a := 1) fun _ _ => hh.continuous.continuousAt).measurableSet
  have hSNorm (x : Cartesian) (hAxial : |x 2| < 1) (hRadial : ‖transversePart x‖ ≤ h (x 2)) :
      ‖x‖ ≤ R :=
    norm_le_two_of_lateral_bounds hAxial (hRadial.trans (hHeight (x 2) (abs_lt.mp hAxial)).2)
  have hSBall : S ⊆ Metric.closedBall (0 : Cartesian) R := fun x hx => by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hSNorm x hx.1 hx.2.le
  have hμVol : μ univ ≤ V := by
    simpa only [μ, Measure.restrict_apply_univ] using (measure_mono hSBall : volume S ≤ V)
  let _ : IsFiniteMeasure μ := ⟨hμVol.trans_lt hV⟩
  have hζ₁ : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
  have hReg : ContDiff ℝ 1 (bumpLift h ζ) := contDiff_bumpLift hh hζ₁ hPos
  have hSupp : tsupport ζ ⊆ Icc (-(1 / 8 : ℝ)) (1 / 8) := by
    simpa only [zero_sub, zero_add] using hζSupp
  have hPt (x : Cartesian) (hAxial : |x 2| < 1) (hRadial : ‖transversePart x‖ ≤ h (x 2)) :
      ‖bumpLift h ζ x‖ ≤ U₀ ∧ ‖fderiv ℝ (bumpLift h ζ) x‖ ≤ U₁ := by
    have hz : x 2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hAxial
    exact norm_bumpLift_bounds_of_slope hh.differentiable_one hζ₁.differentiable_one hPos hK hD
      (hHeight (x 2) hz).1 (hSlope (x 2) hz) (hζBound (x 2)).1 (hζBound (x 2)).2 (hSNorm x hAxial hRadial)
  have hPtAe : ∀ᵐ x ∂μ, ‖bumpLift h ζ x‖ ≤ U₀ ∧ ‖fderiv ℝ (bumpLift h ζ) x‖ ≤ U₁ :=
    (ae_restrict_mem hS).mono fun x hx => hPt x hx.1 hx.2.le
  have hU : MemLp (bumpLift h ζ) 2 μ :=
    MemLp.of_bound hReg.continuous.aestronglyMeasurable U₀ (hPtAe.mono fun _ hx => hx.1)
  have hG : MemLp (fderiv ℝ (bumpLift h ζ)) 2 μ :=
    MemLp.of_bound (hReg.continuous_fderiv (by simp)).aestronglyMeasurable U₁ (hPtAe.mono fun _ hx => hx.2)
  refine ⟨ζ, hζ, hSupp, hζInt, hReg, fun x hx => bumpLift_endSupport (fun hz => hx (hSupp hz)),
    (fun x hx₁ hx₂ => (hPt x hx₁ hx₂).1), hU, hG,
    add_le_add (norm_toLp_le_of_bound hU hV hμVol hU₀ (hPtAe.mono fun _ hx => hx.1))
      (norm_toLp_le_of_bound hG hV hμVol hU₁ (hPtAe.mono fun _ hx => hx.2)), ?_⟩
  have hZ : Continuous (bumpCoefficient h ζ) := hζ.continuous.div
    (continuous_const.mul (hh.continuous.pow 2))
    (fun z => mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ (hPos z).ne'))
  have hQ : MemLp (fun x : Cartesian => bumpCoefficient h ζ (x 2)) 2 μ :=
    MemLp.of_bound (hZ.comp Z.continuous).aestronglyMeasurable B
      ((ae_restrict_mem hS).mono fun x hx => by
        have hz : x 2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hx.1
        rw [Real.norm_eq_abs]
        exact (coefficient_bounds (hh.differentiable_one _) (hζ₁.differentiable_one _) hK
          (hHeight (x 2) hz).1 (hSlope (x 2) hz) (hζBound (x 2)).1 (hζBound (x 2)).2).1)
  have hJ : (∫ z in Ioo (-1 : ℝ) 1, ζ z) = 1 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hζInt
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hts
    have hzSupp := hSupp hts
    exact hz ⟨by linarith only [hzSupp.1], by linarith only [hzSupp.2]⟩
  have hEq : divergenceLp S (hG.toLp (fderiv ℝ (bumpLift h ζ))) =ᵐ[μ]
      fun x => divergenceOf (fderiv ℝ (bumpLift h ζ) x) := by
    filter_upwards [divergenceLp_ae S (hG.toLp _), hG.coeFn_toLp] with x hDiv hg
    rw [hDiv, hg]
  have hQi : IntegrableOn (fun x : Cartesian => bumpCoefficient h ζ (x 2))
      (rampSlab h (Ioo (-1 : ℝ) 1)) := by
    rw [← unitSlab_eq_rampSlab]
    exact hQ.integrable (by norm_num)
  refine (integral_congr_ae hEq).trans ?_
  change (∫ x in unitSlab h 1, divergenceOf (fderiv ℝ (bumpLift h ζ) x)) = 1
  rw [unitSlab_eq_rampSlab]
  exact integral_divergence_bumpLift hh.differentiable_one hPos hζ₁.differentiable_one
    measurableSet_Ioo hQi hJ

end DropFormation.Manuscript.AppB.Lemma01UniformMeanLift
