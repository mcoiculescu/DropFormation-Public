import DropFormation.Manuscript.AppB.ScreenedWeight
import DropFormation.Manuscript.AppB.ScreenedTiling
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The screened residual integral and the local energy bound
-/

namespace DropFormation.Manuscript.AppB.ScreenedWeight

open MeasureTheory Set Filter
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm (naturalDistance)

noncomputable section

private theorem inverse_radius_integral_ge {h : ℝ → ℝ} {H u v : ℝ} (hh : Continuous h)
    (hpos : ∀ z, 0 < h z) (hUpper : ∀ z, h z ≤ H) (huv : u ≤ v) :
    H⁻¹ * (v - u) ≤ ∫ z in u..v, (h z)⁻¹ := by
  have hInv : Continuous (fun z => (h z)⁻¹) := hh.inv₀ fun z => (hpos z).ne'
  have hLower := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => H⁻¹) huv intervalIntegrable_const
    (hInv.intervalIntegrable u v) (fun z _ => inv_anti₀ (hpos z) (hUpper z))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hLower

/-- A continuous positive radius with an upper bound defines a bijective natural coordinate. -/
theorem naturalCoordinate_bijective {h : ℝ → ℝ} {H : ℝ} (hh : Continuous h)
    (hpos : ∀ z, 0 < h z) (hH : 0 < H) (hUpper : ∀ z, h z ≤ H) (z₀ : ℝ) :
    Function.Bijective (naturalCoordinate h z₀) := by
  have hNat := hasDerivAt_naturalCoordinate hh hpos z₀
  have hMono : StrictMono (naturalCoordinate h z₀) := strictMono_of_deriv_pos fun x => by
    rw [(hNat x).deriv]
    exact inv_pos.mpr (hpos x)
  refine ⟨hMono.injective, fun b => ?_⟩
  have hCont : Continuous (naturalCoordinate h z₀) :=
    continuous_iff_continuousAt.mpr fun x => (hNat x).continuousAt
  have hLow (u v : ℝ) (huv : u ≤ v) : H⁻¹ * (v - u) ≤ ∫ z in u..v, (h z)⁻¹ :=
    inverse_radius_integral_ge hh hpos hUpper huv
  let d := H * (|b| + 1)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hHd : H⁻¹ * d = |b| + 1 := by
    dsimp only [d]
    rw [← mul_assoc, inv_mul_cancel₀ hH.ne', one_mul]
  have hLeft : naturalCoordinate h z₀ (z₀ - d) ≤ b := by
    unfold naturalCoordinate
    rw [intervalIntegral.integral_symm (z₀ - d) z₀]
    have h := hLow (z₀ - d) z₀ (by linarith only [hd])
    rw [show z₀ - (z₀ - d) = d by ring, hHd] at h
    linarith only [h, neg_abs_le b]
  have hRight : b ≤ naturalCoordinate h z₀ (z₀ + d) := by
    unfold naturalCoordinate
    have h := hLow z₀ (z₀ + d) (by linarith only [hd])
    rw [add_sub_cancel_left, hHd] at h
    linarith only [h, le_abs_self b]
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc (show z₀ - d ≤ z₀ + d by linarith only [hd])
    hCont.continuousOn ⟨hLeft, hRight⟩
  exact ⟨z, hz⟩

private theorem exp_neg_mul_abs_integrable_and_integral {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) ∧ (∫ x : ℝ, Real.exp (-a * |x|)) = 2 / a := by
  have hL : EqOn (fun x : ℝ => Real.exp (a * x)) (fun x => Real.exp (-a * |x|)) (Iic 0) := by
    intro x hx
    simp only [abs_of_nonpos (mem_Iic.mp hx), neg_mul_neg]
  have hR : EqOn (fun x : ℝ => Real.exp (-a * x)) (fun x => Real.exp (-a * |x|)) (Ioi 0) := by
    intro x hx
    simp only [abs_of_pos (mem_Ioi.mp hx)]
  have hIntL := (integrableOn_exp_mul_Iic ha 0).congr_fun hL measurableSet_Iic
  have hIntR := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun hR measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · have h := hIntL.union hIntR
    rwa [Iic_union_Ioi, integrableOn_univ] at h
  · rw [← intervalIntegral.integral_Iic_add_Ioi hIntL hIntR,
      setIntegral_congr_fun measurableSet_Iic hL.symm, setIntegral_congr_fun measurableSet_Ioi hR.symm,
      integral_exp_mul_Iic ha, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    ring

/-- Exact change of variables for the decaying weight on the full lift. -/
theorem integrable_screeningWeight_inv_radius {h : ℝ → ℝ} {H a z₀ : ℝ}
    (hh : Continuous h) (hpos : ∀ z, 0 < h z) (hH : 0 < H) (hUpper : ∀ z, h z ≤ H)
    (ha : 0 < a) : Integrable (fun z => screeningWeight h a z₀ z * (h z)⁻¹) ∧
      (∫ z, screeningWeight h a z₀ z * (h z)⁻¹) = 2 / a := by
  let g (x : ℝ) := Real.exp (-a * |x|)
  have hg := exp_neg_mul_abs_integrable_and_integral ha
  obtain ⟨hInj, hSurj⟩ := naturalCoordinate_bijective hh hpos hH hUpper z₀
  have hDeriv : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (naturalCoordinate h z₀) ((h x)⁻¹) univ x :=
    fun x _ => (hasDerivAt_naturalCoordinate hh hpos z₀ x).hasDerivWithinAt
  have hRange : naturalCoordinate h z₀ '' univ = univ := by
    rw [image_univ, range_eq_univ]
    exact hSurj
  have hAbs : (fun x => |(h x)⁻¹| • g (naturalCoordinate h z₀ x)) =
      (fun x => screeningWeight h a z₀ x * (h x)⁻¹) := by
    funext x
    rw [abs_of_pos (inv_pos.mpr (hpos x)), smul_eq_mul, mul_comm]
    rfl
  refine ⟨?_, ?_⟩
  · have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hDeriv hInj.injOn g
    rw [hRange, hAbs, integrableOn_univ, integrableOn_univ] at h
    exact h.mp hg.1
  · have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hDeriv hInj.injOn g
    rw [hRange, hAbs, setIntegral_univ, setIntegral_univ] at h
    exact h.symm.trans hg.2

/-- The residual square integral has the factor of the central radius and inverse decay rate. -/
theorem screening_residual_integral_le {h F : ℝ → ℝ} {H δ μ z₀ A : ℝ}
    (hh : ContDiff ℝ 1 h) (hpos : ∀ z, 0 < h z) (hH : 0 < H) (hUpper : ∀ z, h z ≤ H)
    (hslope : ∀ z, |deriv h z| ≤ δ) (hμ : 0 < μ) (hδμ : 4 * δ ≤ μ)
    (hF : Measurable F) (hF₀ : ∀ z, 0 ≤ F z)
    (hA : ∀ z, screeningWeight h (μ / 4) z₀ z * F z ≤ A) :
    Integrable (fun z => screeningWeight h μ z₀ z * F z ^ 2) ∧
      (∫ z, screeningWeight h μ z₀ z * F z ^ 2) ≤ 8 * h z₀ * A ^ 2 / μ := by
  let a := μ / 2 - δ
  have ha : 0 < a := by dsimp [a]; linarith
  have hw := integrable_screeningWeight_inv_radius hh.continuous hpos hH hUpper (z₀ := z₀) ha
  let M (z : ℝ) := (h z₀ * A ^ 2) * (screeningWeight h a z₀ z * (h z)⁻¹)
  have hMint : Integrable M := hw.1.const_mul _
  have hMeas : Continuous (screeningWeight h μ z₀) := by
    have hC : Continuous (naturalCoordinate h z₀) := continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_naturalCoordinate hh.continuous hpos z₀ z).continuousAt
    exact Real.continuous_exp.comp (hC.abs.const_mul (-μ))
  have hBound (z : ℝ) : screeningWeight h μ z₀ z * F z ^ 2 ≤ M z := by
    let d := naturalDistance h z₀ z
    have hAmp : (screeningWeight h (μ / 4) z₀ z * F z) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (hF₀ z)) (hA z) 2
    have hRad := radiusRatio_le_exp_naturalDistance hh hpos hslope (x := z₀) (y := z)
    have hRad' : 1 ≤ h z₀ * (Real.exp (δ * d) * (h z)⁻¹) := by
      calc
        1 = h z * (h z)⁻¹ := (mul_inv_cancel₀ (hpos z).ne').symm
        _ ≤ (Real.exp (δ * d) * h z₀) * (h z)⁻¹ :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ (hpos z₀)).mp hRad) (inv_nonneg.mpr (hpos z).le)
        _ = _ := by ring
    have hExp : Real.exp (-(μ / 2) * d) * Real.exp (δ * d) = Real.exp (-a * d) := by
      rw [← Real.exp_add]
      congr 1
      simp only [a]
      ring
    calc
      _ = Real.exp (-(μ / 2) * d) * (screeningWeight h (μ / 4) z₀ z * F z) ^ 2 := by
        rw [screeningWeight, screeningWeight, mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
        congr 2
        norm_num
        ring
      _ ≤ Real.exp (-(μ / 2) * d) * A ^ 2 := mul_le_mul_of_nonneg_left hAmp (Real.exp_pos _).le
      _ ≤ Real.exp (-(μ / 2) * d) * A ^ 2 * (h z₀ * (Real.exp (δ * d) * (h z)⁻¹)) := by
        exact le_mul_of_one_le_right (by positivity) hRad'
      _ = M z := by
        change _ = (h z₀ * A ^ 2) * (Real.exp (-a * d) * (h z)⁻¹)
        rw [← hExp]
        ring
  have hInt : Integrable (fun z => screeningWeight h μ z₀ z * F z ^ 2) := by
    apply hMint.mono' (hMeas.measurable.mul (hF.pow_const 2)).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      change ‖screeningWeight h μ z₀ z * F z ^ 2‖ ≤ M z
      have hw₀ : 0 ≤ screeningWeight h μ z₀ z := (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg hw₀ (sq_nonneg (F z)))]
      exact hBound z
  refine ⟨hInt, (integral_mono hInt hMint hBound).trans ?_⟩
  have hμa : μ / 4 ≤ a := by dsimp [a]; linarith
  rw [show (∫ z, M z) = (h z₀ * A ^ 2) * (2 / a) by
    unfold M; rw [integral_const_mul, hw.2]]
  calc
    _ ≤ (h z₀ * A ^ 2) * (2 / (μ / 4)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_two (div_pos hμ (by norm_num)) hμa)
        (mul_nonneg (hpos z₀).le (sq_nonneg A))
    _ = _ := by ring

/-- Recover the unweighted strain energy in the central slab. -/
theorem local_strainEnergy_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {axial : Ω → ℝ} (hAxial : Measurable axial) {strain : Ω → ℝ}
    {h residual : ℝ → ℝ} {H δ μ z₀ A C : ℝ}
    (hh : ContDiff ℝ 1 h) (hpos : ∀ z, 0 < h z) (hH : 0 < H) (hUpper : ∀ z, h z ≤ H)
    (hslope : ∀ z, |deriv h z| ≤ δ) (hμ : 0 < μ) (hμU : μ ≤ 1 / 400) (hδμ : 4 * δ ≤ μ)
    (hR : Measurable residual) (hR₀ : ∀ z, 0 ≤ residual z)
    (hA : ∀ z, screeningWeight h (μ / 4) z₀ z * residual z ≤ A)
    (hC : 0 ≤ C) (hStrain : ∀ z, 0 ≤ strain z)
    (hLocal : IntegrableOn strain (axial ⁻¹' Ioo (z₀ - h z₀) (z₀ + h z₀)) ν)
    (hGlobal : Integrable (fun x => screeningWeight h μ z₀ (axial x) * strain x) ν)
    (hScreen : (∫ x, screeningWeight h μ z₀ (axial x) * strain x ∂ν) ≤
      C * (∫ z, screeningWeight h μ z₀ z * residual z ^ 2)) :
    (h z₀)⁻¹ * (∫ x in axial ⁻¹' Ioo (z₀ - h z₀) (z₀ + h z₀), strain x ∂ν) ≤
      8 * Real.exp 1 * C * A ^ 2 / μ := by
  let S := axial ⁻¹' Ioo (z₀ - h z₀) (z₀ + h z₀)
  let v := ∫ x in S, strain x ∂ν
  let b := Real.exp (-μ / (1 - δ))
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hslope z₀)
  have hδ₁ : δ < 1 := by linarith
  have hOne : μ / (1 - δ) ≤ 1 := (div_le_iff₀ (sub_pos.mpr hδ₁)).mpr (by linarith)
  have hWeight (z : ℝ) (hz : z ∈ Ioo (z₀ - h z₀) (z₀ + h z₀)) : b ≤ screeningWeight h μ z₀ z := by
    exact screeningWeight_ge_on_centralTile hpos hδ₀ hδ₁ hμ.le
      (ScreenedTiling.radius_lipschitz_of_deriv (hh.differentiable one_ne_zero) hslope)
      (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have hLocalBound : b * v ≤ ∫ x, screeningWeight h μ z₀ (axial x) * strain x ∂ν := by
    rw [show b * v = ∫ x in S, b * strain x ∂ν by exact (integral_const_mul b strain).symm]
    calc
      _ ≤ ∫ x in S, screeningWeight h μ z₀ (axial x) * strain x ∂ν :=
        setIntegral_mono_on (hLocal.const_mul b) hGlobal.integrableOn (hAxial measurableSet_Ioo)
          (fun x hx => mul_le_mul_of_nonneg_right (hWeight (axial x) hx) (hStrain x))
      _ ≤ _ := setIntegral_le_integral hGlobal (Eventually.of_forall fun z =>
        mul_nonneg (Real.exp_pos _).le (hStrain z))
  have hResidual := (screening_residual_integral_le hh hpos hH hUpper hslope hμ hδμ hR hR₀ hA).2
  have hMain := hLocalBound.trans (hScreen.trans (mul_le_mul_of_nonneg_left hResidual hC))
  have hMul : (h z₀)⁻¹ * (b⁻¹ * (b * v)) = (h z₀)⁻¹ * v := by
    rw [← mul_assoc b⁻¹ b v, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  have hInvb : b⁻¹ ≤ Real.exp 1 := by
    dsimp [b]
    rw [← Real.exp_neg, neg_div, neg_neg, Real.exp_le_exp]
    exact hOne
  rw [← hMul]
  calc
    _ ≤ (h z₀)⁻¹ * (b⁻¹ * (C * (8 * h z₀ * A ^ 2 / μ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMain (inv_nonneg.mpr (Real.exp_pos _).le))
        (inv_nonneg.mpr (hpos z₀).le)
    _ ≤ (h z₀)⁻¹ * (Real.exp 1 * (C * (8 * h z₀ * A ^ 2 / μ))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInvb
        (mul_nonneg hC (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hpos z₀).le)
          (sq_nonneg A)) hμ.le))) (inv_nonneg.mpr (hpos z₀).le)
    _ = _ := by field_simp [(hpos z₀).ne', hμ.ne']

end

end DropFormation.Manuscript.AppB.ScreenedWeight
