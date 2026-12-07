import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Proposition 2.1, differentiation of section fluxes

A disc section is pulled back to the unit radial interval before its axial
derivative is taken. This file isolates the differentiation and surface
cancellation used in the slab calculation.
-/

namespace DropFormation.Manuscript.S02.Prop01Slab

open MeasureTheory Set Filter
open scoped Topology

/-- Differentiate the radial integral after pulling the section back to the unit interval. -/
theorem hasDerivAt_unitIntegral {F F' : ℝ → ℝ → ℝ} (z : ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF' : Continuous (fun p : ℝ × ℝ => F' p.1 p.2))
    (hd : ∀ x r, HasDerivAt (fun y => F y r) (F' x r) x) :
    HasDerivAt (fun x => ∫ r in 0..1, F x r) (∫ r in 0..1, F' z r) z := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let s := Icc (z - 1) (z + 1)
  have hs : s ∈ 𝓝 z := Icc_mem_nhds (sub_lt_self z zero_lt_one) (lt_add_of_pos_right z zero_lt_one)
  have hCompact : IsCompact (s ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hCompact.bddAbove_image hF'.norm.continuousOn
  have hslices (x : ℝ) : Continuous (F x) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hdSlice : Continuous (F' z) :=
    hF'.comp (continuous_const.prodMk continuous_id)
  have hAE : ∀ᵐ r ∂μ, r ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hBound : ∀ᵐ r ∂μ, ∀ x ∈ s, ‖F' x r‖ ≤ C :=
    hAE.mono fun r hr x hx => hC ⟨(x, r), ⟨hx, Ioc_subset_Icc_self hr⟩, rfl⟩
  have hConst : Integrable (fun _ : ℝ => C) μ :=
    ((continuous_const : Continuous (fun _ : ℝ => C)).intervalIntegrable 0 1).1
  have hInt : Integrable (F z) μ := ((hslices z).intervalIntegrable 0 1).1
  have hMeas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x) μ :=
    Eventually.of_forall fun x => (hslices x).aestronglyMeasurable
  have hDiff : ∀ᵐ r ∂μ, ∀ x ∈ s, HasDerivAt (fun y => F y r) (F' x r) x :=
    Eventually.of_forall fun r x _ => hd x r
  have result :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs hMeas hInt hdSlice.aestronglyMeasurable hBound hConst hDiff).2
  simpa only [μ, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using result

/-- The derivative of the surface radius divided by the graph metric factor. -/
theorem hasDerivAt_capillaryRadius {h h₁ : ℝ → ℝ} {z h₂ : ℝ}
    (hh : 0 < h z) (hd : HasDerivAt h (h₁ z) z) (hd₂ : HasDerivAt h₁ h₂ z) :
    let w := fun x => Real.sqrt (1 + h₁ x ^ 2)
    let curvature := 1 / (h z * w z) - h₂ / w z ^ 3
    let axialNormal := -(h₁ z) / w z
    HasDerivAt (fun x => h x / w x) (-(h z * w z * curvature * axialNormal)) z := by
  dsimp
  let w := fun x => Real.sqrt (1 + h₁ x ^ 2)
  change HasDerivAt (fun x => h x / w x)
    (-(h z * w z * (1 / (h z * w z) - h₂ / w z ^ 3) * (-(h₁ z) / w z))) z
  have hPositive : 0 < 1 + h₁ z ^ 2 := by positivity
  have hw : 0 < w z := Real.sqrt_pos.2 hPositive
  have hwD : HasDerivAt w (h₁ z * h₂ / w z) z := by
    have hInner : HasDerivAt (fun x => 1 + h₁ x ^ 2) (2 * h₁ z * h₂) z := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hd₂.fun_pow 2).const_add 1
    convert hInner.sqrt hPositive.ne' using 1
    field_simp [w, (Real.sqrt_pos.2 hPositive).ne']
    ring
  have hValue :
      (h₁ z * w z - h z * (h₁ z * h₂ / w z)) / w z ^ 2 =
        -(h z * w z * (1 / (h z * w z) - h₂ / w z ^ 3) * (-(h₁ z) / w z)) := by
    field_simp [hh.ne', hw.ne']
  rw [← hValue]
  exact hd.fun_div hwD hw.ne'


/-- Pull a radial integral back from a section of radius a to the unit interval. -/
private theorem weightedRescale (a : ℝ) (f : ℝ → ℝ) :
    (∫ r in 0..a, r * f r) = ∫ r in 0..1, a ^ 2 * r * f (a * r) := by
  calc
    (∫ r in 0..a, r * f r) = a * (∫ r in 0..1, (a * r) * f (a * r)) := by
      symm
      simpa only [smul_eq_mul, mul_zero, mul_one] using
        intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun r => r * f r) a
    _ = ∫ r in 0..1, a ^ 2 * r * f (a * r) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r _
      ring

/-- Differentiating a section with moving radius supplies the lateral-wall term. -/
theorem hasDerivAt_sectionIntegral {h h₁ : ℝ → ℝ}
    {q : ℝ × ℝ → ℝ} {dq : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ} (z : ℝ)
    (hh : ∀ x, HasDerivAt h (h₁ x) x) (hh₁ : Continuous h₁)
    (hq : ∀ p, HasFDerivAt q (dq p) p) (hdq : Continuous dq) :
    HasDerivAt (fun x => ∫ r in 0..h x, r * q (x, r))
      ((∫ r in 0..h z, r * dq (z, r) (1, 0)) + h z * h₁ z * q (z, h z)) z := by
  let F (x r : ℝ) := h x ^ 2 * r * q (x, h x * r)
  let R (x r : ℝ) := 2 * r * q (x, h x * r) + r ^ 2 * h x * dq (x, h x * r) (0, 1)
  let G (x r : ℝ) := h x ^ 2 * r * dq (x, h x * r) (1, 0)
  let FD (x r : ℝ) := h x * h₁ x * R x r + G x r
  have hContinuous : Continuous h :=
    continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt
  have hqContinuous : Continuous q :=
    continuous_iff_continuousAt.mpr fun p => (hq p).continuousAt
  have hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    dsimp [F]
    fun_prop
  have hR : Continuous (fun p : ℝ × ℝ => R p.1 p.2) := by
    dsimp [R]
    fun_prop
  have hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := by
    dsimp [G]
    fun_prop
  have hFD : Continuous (fun p : ℝ × ℝ => FD p.1 p.2) := by
    change Continuous (fun p : ℝ × ℝ => h p.1 * h₁ p.1 * R p.1 p.2 + G p.1 p.2)
    fun_prop
  have hAxial (x r : ℝ) : HasDerivAt (fun y => F y r) (FD x r) x := by
    have qAxial :
        HasDerivAt (fun y => q (y, h y * r)) (dq (x, h x * r) (1, h₁ x * r)) x :=
      (hq (x, h x * r)).comp_hasDerivAt x ((hasDerivAt_id x).prodMk ((hh x).mul_const r))
    have weightAxial : HasDerivAt (fun y => h y ^ 2 * r) (2 * h x * h₁ x * r) x := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using ((hh x).fun_pow 2).mul_const r
    have hLinear :
        dq (x, h x * r) (1, h₁ x * r) =
          dq (x, h x * r) (1, 0) + (h₁ x * r) * dq (x, h x * r) (0, 1) := by
      have hv : ((1, h₁ x * r) : ℝ × ℝ) = (1, 0) + (h₁ x * r) • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp
      rw [hv, map_add, map_smul]
      rfl
    have hValue :
        (2 * h x * h₁ x * r) * q (x, h x * r) +
          h x ^ 2 * r * dq (x, h x * r) (1, h₁ x * r) = FD x r := by
      dsimp [FD, R, G]
      rw [hLinear]
      ring
    rw [← hValue]
    exact weightAxial.fun_mul qAxial
  have hRadial (r : ℝ) : HasDerivAt (fun t => t ^ 2 * q (z, h z * t)) (R z r) r := by
    have hInput : HasDerivAt (fun t => (z, h z * t)) (0, h z) r := by
      simpa only [mul_one, id_eq] using (hasDerivAt_const r z).prodMk ((hasDerivAt_id r).const_mul (h z))
    have qRadial :
        HasDerivAt (fun t => q (z, h z * t)) (h z * dq (z, h z * r) (0, 1)) r := by
      have hv : ((0, h z) : ℝ × ℝ) = (h z) • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp
      have hComp : HasDerivAt (fun t => q (z, h z * t)) (dq (z, h z * r) (0, h z)) r :=
        (hq (z, h z * r)).comp_hasDerivAt r hInput
      rw [hv, map_smul] at hComp
      exact hComp
    have hSquare : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq] using (hasDerivAt_id r).fun_pow 2
    simpa only [R, mul_assoc] using hSquare.fun_mul qRadial
  have hRInt : IntervalIntegrable (R z) volume 0 1 :=
    (hR.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hGInt : IntervalIntegrable (G z) volume 0 1 :=
    (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hRValue : (∫ r in 0..1, R z r) = q (z, h z) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hRadial r) hRInt]
    simp
  have hFDValue : (∫ r in 0..1, FD z r) =
      (∫ r in 0..h z, r * dq (z, r) (1, 0)) + h z * h₁ z * q (z, h z) := by
    change (∫ r in 0..1, h z * h₁ z * R z r + G z r) = _
    have hWallInt : IntervalIntegrable (fun r => h z * h₁ z * R z r) volume 0 1 :=
      (continuous_const.mul (hR.comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hWallInt hGInt, intervalIntegral.integral_const_mul,
      hRValue, weightedRescale (h z) (fun r => dq (z, r) (1, 0))]
    exact add_comm _ _
  have hPullback : (fun x => ∫ r in 0..h x, r * q (x, r)) =
      (fun x => ∫ r in 0..1, F x r) :=
    funext fun x => weightedRescale (h x) (fun r => q (x, r))
  rw [hPullback, ← hFDValue]
  exact hasDerivAt_unitIntegral z hF hFD hAxial


/-- A divergence-free meridional field gives the lateral flux in the section balance. -/
theorem hasDerivAt_sectionIntegral_of_divergence {h h₁ : ℝ → ℝ}
    {q : ℝ × ℝ → ℝ} {dq : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    {radial : ℝ → ℝ} (z : ℝ) (hPositive : 0 ≤ h z)
    (hh : ∀ x, HasDerivAt h (h₁ x) x) (hh₁ : Continuous h₁)
    (hq : ∀ p, HasFDerivAt q (dq p) p) (hdq : Continuous dq)
    (hRadial : ContinuousOn (fun r => r * radial r) (Icc 0 (h z)))
    (hDiv : ∀ r ∈ Ioo 0 (h z),
      HasDerivAt (fun t => t * radial t) (-(r * dq (z, r) (1, 0))) r) :
    HasDerivAt (fun x => ∫ r in 0..h x, r * q (x, r))
      (-(h z * radial (h z)) + h z * h₁ z * q (z, h z)) z := by
  have hIntegrable : IntervalIntegrable (fun r => r * dq (z, r) (1, 0)) volume 0 (h z) :=
    (continuous_id.mul ((hdq.comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const)).intervalIntegrable 0 (h z)
  have hLateral :
      (∫ r in 0..h z, -(r * dq (z, r) (1, 0))) = h z * radial (h z) := by
    simpa only [zero_mul, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hPositive hRadial hDiv hIntegrable.neg
  have hFlux : (∫ r in 0..h z, r * dq (z, r) (1, 0)) = -(h z * radial (h z)) := by
    rw [intervalIntegral.integral_neg] at hLateral
    exact neg_eq_iff_eq_neg.mp hLateral
  rw [← hFlux]
  exact hasDerivAt_sectionIntegral z hh hh₁ hq hdq


/-- The velocity flux derivative after applying the meridional divergence identity and the
kinematic condition. -/
theorem hasDerivAt_volumeFlux {h h₁ : ℝ → ℝ}
    {q : ℝ × ℝ → ℝ} {dq : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    {radial : ℝ → ℝ} {radiusRate : ℝ} (z : ℝ) (hPositive : 0 ≤ h z)
    (hh : ∀ x, HasDerivAt h (h₁ x) x) (hh₁ : Continuous h₁)
    (hq : ∀ p, HasFDerivAt q (dq p) p) (hdq : Continuous dq)
    (hRadial : ContinuousOn (fun r => r * radial r) (Icc 0 (h z)))
    (hDiv : ∀ r ∈ Ioo 0 (h z),
      HasDerivAt (fun t => t * radial t) (-(r * dq (z, r) (1, 0))) r)
    (hKinematic : radiusRate = radial (h z) - h₁ z * q (z, h z)) :
    HasDerivAt (fun x => (2 * Real.pi) * ∫ r in 0..h x, r * q (x, r))
      (-(2 * Real.pi * h z * radiusRate)) z := by
  have hSection := hasDerivAt_sectionIntegral_of_divergence z hPositive hh hh₁ hq hdq hRadial hDiv
  have hValue : (2 * Real.pi) * (-(h z * radial (h z)) + h z * h₁ z * q (z, h z)) =
      -(2 * Real.pi * h z * radiusRate) := by
    rw [hKinematic]
    ring
  rw [← hValue]
  exact hSection.const_mul (2 * Real.pi)

/-- The axial Stokes traction cancels the derivative of the capillary section force. -/
theorem hasDerivAt_totalAxialForce {h h₁ : ℝ → ℝ}
    {q : ℝ × ℝ → ℝ} {dq : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    {radial : ℝ → ℝ} {γ h₂ : ℝ} (z : ℝ) (hPositive : 0 < h z)
    (hh : ∀ x, HasDerivAt h (h₁ x) x) (hh₁ : Continuous h₁)
    (hh₂ : HasDerivAt h₁ h₂ z)
    (hq : ∀ p, HasFDerivAt q (dq p) p) (hdq : Continuous dq)
    (hRadial : ContinuousOn (fun r => r * radial r) (Icc 0 (h z)))
    (hDiv : ∀ r ∈ Ioo 0 (h z),
      HasDerivAt (fun t => t * radial t) (-(r * dq (z, r) (1, 0))) r)
    (hWall :
      let w := Real.sqrt (1 + h₁ z ^ 2)
      let κ := 1 / (h z * w) - h₂ / w ^ 3
      let nz := -(h₁ z) / w
      radial (h z) - h₁ z * q (z, h z) = -(γ * w * κ * nz)) :
    HasDerivAt (fun x => (2 * Real.pi) * (∫ r in 0..h x, r * q (x, r)) +
      (2 * Real.pi * γ) * (h x / Real.sqrt (1 + h₁ x ^ 2))) 0 z := by
  let w := Real.sqrt (1 + h₁ z ^ 2)
  let κ := 1 / (h z * w) - h₂ / w ^ 3
  let nz := -(h₁ z) / w
  change radial (h z) - h₁ z * q (z, h z) = -(γ * w * κ * nz) at hWall
  have hSection := hasDerivAt_sectionIntegral_of_divergence z
    hPositive.le hh hh₁ hq hdq hRadial hDiv
  have hSurface :
      HasDerivAt (fun x => h x / Real.sqrt (1 + h₁ x ^ 2)) (-(h z * w * κ * nz)) z :=
    hasDerivAt_capillaryRadius hPositive (hh z) hh₂
  have hCancel :
      (2 * Real.pi) * (-(h z * radial (h z)) + h z * h₁ z * q (z, h z)) +
        (2 * Real.pi * γ) * (-(h z * w * κ * nz)) = 0 := by
    calc
      _ = -(2 * Real.pi * h z) * (radial (h z) - h₁ z * q (z, h z)) +
          (2 * Real.pi * γ) * (-(h z * w * κ * nz)) := by ring
      _ = 0 := by rw [hWall]; ring
  have hSum := (hSection.const_mul (2 * Real.pi)).fun_add (hSurface.const_mul (2 * Real.pi * γ))
  rw [hCancel] at hSum
  exact hSum


/-- Integration over the transverse disc of a function constant on each radial circle. -/
theorem integral_radialDisc (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ p in Metric.ball (0 : ℂ) a, f ‖p‖) = (2 * Real.pi) * ∫ r in 0..a, r * f r := by
  let B := Metric.ball (0 : ℂ) a
  let J := Iio a ×ˢ (univ : Set ℝ)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hJ : MeasurableSet J := measurableSet_Iio.prod MeasurableSet.univ
  have hTarget : polarCoord.target ∩ J = Ioo 0 a ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [polarCoord_target, J, mem_inter_iff, Set.mem_prod, mem_Ioi, mem_Ioo,
      mem_Iio, mem_univ, and_true]
    tauto
  calc
    _ = ∫ p in polarCoord.target, p.1 * B.indicator (fun x : ℂ => f ‖x‖) (Complex.polarCoord.symm p) := by
      rw [← integral_indicator hB]
      symm
      exact Complex.integral_comp_polarCoord_symm (B.indicator (fun x : ℂ => f ‖x‖))
    _ = ∫ p in polarCoord.target, J.indicator (fun x => x.1 * f x.1) p := by
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
      have hPos : 0 < p.1 := hp.1
      have hNorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hPos]
      have hMem : Complex.polarCoord.symm p ∈ B ↔ p.1 < a := by
        simp only [B, Metric.mem_ball, dist_zero_right, hNorm]
      have hJMem : p ∈ J ↔ p.1 < a := by simp [J, mem_Iio]
      by_cases hpa : p.1 < a
      · rw [indicator_of_mem (hMem.mpr hpa), indicator_of_mem (hJMem.mpr hpa), hNorm]
      · rw [indicator_of_notMem (fun hpB => hpa (hMem.mp hpB)),
          indicator_of_notMem (fun hpJ => hpa (hJMem.mp hpJ)), mul_zero]
    _ = ∫ p in Ioo 0 a ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f p.1 := by
      rw [setIntegral_indicator hJ, hTarget]
    _ = (∫ r in Ioo 0 a, r * f r) * ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
      rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
      simp only [mul_one]
    _ = (2 * Real.pi) * ∫ r in 0..a, r * f r := by
      rw [intervalIntegral.integral_of_le ha, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      simp only [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi), smul_eq_mul,
        mul_one]
      ring


/-- Radial integration on the Euclidean disc of the reference manuscript. -/
theorem integral_radialEuclideanDisc (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) a, f ‖p‖) =
      (2 * Real.pi) * ∫ r in 0..a, r * f r := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) a
  let b := Complex.orthonormalBasisOneI
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  calc
    _ = ∫ p, B.indicator (fun x => f ‖x‖) p := (integral_indicator hB).symm
    _ = ∫ p : ℂ, B.indicator (fun x => f ‖x‖) (b.measurableEquiv p) := by
      symm
      exact b.measurePreserving_measurableEquiv.integral_comp' _
    _ = ∫ p : ℂ, (Metric.ball (0 : ℂ) a).indicator (fun x => f ‖x‖) p := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        change B.indicator (fun x => f ‖x‖) (b.measurableEquiv p) =
          (Metric.ball (0 : ℂ) a).indicator (fun x => f ‖x‖) p
        have hNorm : ‖b.measurableEquiv p‖ = ‖p‖ := b.repr.norm_map p
        have hMem : b.measurableEquiv p ∈ B ↔ p ∈ Metric.ball (0 : ℂ) a := by
          simp only [B, Metric.mem_ball, dist_zero_right, hNorm]
        by_cases hp : p ∈ Metric.ball (0 : ℂ) a
        · rw [indicator_of_mem hp, indicator_of_mem (hMem.mpr hp), hNorm]
        · rw [indicator_of_notMem hp, indicator_of_notMem (fun hBp => hp (hMem.mp hBp))]
    _ = _ := by
      rw [integral_indicator Metric.isOpen_ball.measurableSet]
      exact integral_radialDisc f ha


end DropFormation.Manuscript.S02.Prop01Slab
