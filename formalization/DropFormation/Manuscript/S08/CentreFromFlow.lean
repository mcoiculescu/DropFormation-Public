import DropFormation.Manuscript.S08.CentreScaling
import DropFormation.Manuscript.S08.CentreVelocityIntegral
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The fixed Eulerian center from the volume flow

The closure error vanishes where the local radius vanishes. The normalized
tension has a limit, so the exact fixed-label velocity has an odd limiting
integrand in similarity variables.
-/

namespace DropFormation.Manuscript.S08.CentreFromFlow

open Asymptotics Filter MeasureTheory Set
open scoped Topology

private theorem error_tendsto_zero_of_radius {ι : Type*} {l : Filter ι}
    {H e : ι → ℝ} {C ω : ℝ} (hω : 0 < ω) (hH : Tendsto H l (𝓝 0))
    (he : ∀ᶠ t in l, |e t| ≤ C * (min 1 (H t)) ^ (2 * ω)) :
    Tendsto e l (𝓝 0) := by
  have hMin : Tendsto (fun t => min 1 (H t)) l (𝓝 0) := by
    simpa only [min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min hH
  have hB : Tendsto (fun t => C * (min 1 (H t)) ^ (2 * ω)) l (𝓝 0) := by
    have hExp : 0 < 2 * ω := mul_pos zero_lt_two hω
    have h := (Real.continuousAt_rpow_const 0 (2 * ω) (.inr hExp.le)).tendsto.comp hMin
    simpa only [Function.comp_apply, Real.zero_rpow hExp.ne', mul_zero] using h.const_mul C
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun t => abs_nonneg (e t)) he

/-- The §8 offset estimate in physical time with unit viscosity and surface tension. -/
theorem centre_position_isLittleO_of_stokes_flow {a T S δ c lengthScale sStar zStar C ω q₀ ρ : ℝ}
    {H Ht E Z v : ℝ → ℝ → ℝ} {m ell tension centre p : ℝ → ℝ}
    (ha : a < T) (hS : 0 < S) (hδ : 2 < δ) (hδU : δ < 3) (hc : 0 < c) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hω : 0 < ω)
    (hm : ∀ᶠ t in 𝓝[<] T, 0 < m t) (hell : ∀ᶠ t in 𝓝[<] T, 0 < ell t)
    (hMass : Tendsto (fun t => m t / (T - t)) (𝓝[<] T) (𝓝 c))
    (hLength : Tendsto (fun t => ell t / (T - t) ^ δ) (𝓝[<] T) (𝓝 lengthScale))
    (hLabel : TendstoLocallyUniformly (fun t y => H t (sStar + ell t * y) / m t)
      (Similarity.profile δ hδ) (𝓝[<] T))
    (hLower : ∀ᶠ t in 𝓝[<] T, ∀ y ∈ CentreResponse.centreWindow S (ell t),
      ρ * Real.sqrt (1 + y ^ 2) ^ (1 / δ : ℝ) ≤ H t (sStar + ell t * y) / m t)
    (hData : ∀ᶠ t in 𝓝[<] T, Continuous (H t) ∧ Continuous (Ht t) ∧ Continuous (E t) ∧
      ∀ s, 0 < H t s)
    (hVelocity : ∀ᶠ t in 𝓝[<] T, Function.Periodic (v t) S ∧
      (∀ s, HasDerivAt (v t) (-(2 * ((H t s ^ 3)⁻¹ * Ht t s))) s) ∧
      (∫ s in sStar..sStar + S, v t s) = 0)
    (hLaw : ∀ᶠ t in 𝓝[<] T, ∀ s, Ht t s = (1 / 6 : ℝ) * (1 - (tension t - E t s) / H t s))
    (hError : ∀ᶠ t in 𝓝[<] T, ∀ s,
      |E t s / H t s| ≤ C * (min 1 (H t s)) ^ (2 * ω))
    (hMin : ∀ᶠ t in 𝓝[<] T, H t (centre t) = m t)
    (hTension : ∀ᶠ t in 𝓝[<] T, p t = (tension t - E t (centre t)) / m t - q₀)
    (hModulation : Tendsto p (𝓝[<] T) (𝓝 0))
    (hCentre : Tendsto (fun t => Z t sStar) (𝓝[<] T) (𝓝 zStar))
    (hDerivative : ∀ t ∈ Ioo a T, HasDerivAt (fun u => Z u sStar) (v t sStar) t) :
    (fun t => Z t sStar - zStar) =o[𝓝[<] T] fun t => (T - t) ^ (δ - 2) := by
  let X (t y : ℝ) := H t (sStar + ell t * y) / m t
  let e (t y : ℝ) := E t (sStar + ell t * y) / H t (sStar + ell t * y)
  let q (t : ℝ) := tension t / m t
  let eCentre (t : ℝ) := E t (centre t) / H t (centre t)
  have hLate : ∀ᶠ t in 𝓝[<] T, t < T := self_mem_nhdsWithin
  have hτ : Tendsto (fun t => T - t) (𝓝[<] T) (𝓝 0) := by
    have hId : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub hId
  have hm₀ : Tendsto m (𝓝[<] T) (𝓝 0) := by
    have h := hMass.mul hτ
    rw [mul_zero] at h
    refine h.congr' ?_
    exact hLate.mono fun t ht => div_mul_cancel₀ (m t) (sub_ne_zero.mpr ht.ne')
  have hell₀ : Tendsto ell (𝓝[<] T) (𝓝 0) := by
    have hδ₀ : 0 < δ := zero_lt_two.trans hδ
    have hPow : Tendsto (fun t => (T - t) ^ δ) (𝓝[<] T) (𝓝 0) := by
      have hPowAt : Tendsto (fun x : ℝ => x ^ δ) (𝓝 0) (𝓝 ((0 : ℝ) ^ δ)) :=
        (Real.continuousAt_rpow_const 0 δ (.inr hδ₀.le)).tendsto
      rw [Real.zero_rpow hδ₀.ne'] at hPowAt
      exact hPowAt.comp hτ
    have h := hLength.mul hPow
    rw [mul_zero] at h
    refine h.congr' ?_
    exact hLate.mono fun t ht => div_mul_cancel₀ (ell t) (Real.rpow_pos_of_pos (sub_pos.mpr ht) δ).ne'
  have hXlim (y : ℝ) : Tendsto (fun t => X t y) (𝓝[<] T) (𝓝 (Similarity.profile δ hδ y)) :=
    (hLabel.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ y)
  have heLim (y : ℝ) : Tendsto (fun t => e t y) (𝓝[<] T) (𝓝 0) := by
    have h := (hXlim y).mul hm₀
    rw [mul_zero] at h
    have hHt : Tendsto (fun t => H t (sStar + ell t * y)) (𝓝[<] T) (𝓝 0) := by
      refine h.congr' ?_
      exact hm.mono fun t ht => div_mul_cancel₀ (H t (sStar + ell t * y)) ht.ne'
    exact error_tendsto_zero_of_radius hω hHt (hError.mono fun t ht => ht (sStar + ell t * y))
  have heCentre : Tendsto eCentre (𝓝[<] T) (𝓝 0) :=
    error_tendsto_zero_of_radius hω (hm₀.congr' (hMin.mono fun _ ht => ht.symm))
      (hError.mono fun t ht => ht (centre t))
  have hqLim : Tendsto q (𝓝[<] T) (𝓝 q₀) := by
    have h := ((tendsto_const_nhds (x := q₀)).add hModulation).add heCentre
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hMin, hTension] with t ht hp
    change q₀ + p t + E t (centre t) / H t (centre t) = tension t / m t
    rw [ht, hp, sub_div]
    ring
  have hQB : ∀ᶠ t in 𝓝[<] T, |q t| ≤ |q₀| + 1 :=
    (hqLim.abs.eventually (gt_mem_nhds (lt_add_one |q₀|))).mono fun _ ht => ht.le
  have hEB : ∀ᶠ t in 𝓝[<] T, ∀ y ∈ CentreResponse.centreWindow S (ell t), |e t y| ≤ C := by
    filter_upwards [hError, hData] with t ht hd y _
    have hPow : (min 1 (H t (sStar + ell t * y))) ^ (2 * ω) ≤ 1 :=
      Real.rpow_le_one (le_min zero_le_one (hd.2.2.2 _).le) (min_le_left _ _) (by positivity)
    exact (ht _).trans ((mul_le_mul_of_nonneg_left hPow hC).trans_eq (mul_one C))
  have hMeas : ∀ᶠ t in 𝓝[<] T, Measurable (X t) ∧ Measurable (e t) := by
    filter_upwards [hData] with t ht
    have hAffine : Continuous (fun y : ℝ => sStar + ell t * y) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact ⟨((ht.1.comp hAffine).div_const _).measurable,
      (ht.2.2.1.comp hAffine).measurable.div (ht.1.comp hAffine).measurable⟩
  let I (t : ℝ) := ∫ y : ℝ, CentreResponse.centreIntegrand S (ell t) (q t) (X t) (e t) y
  have hIntegral : Tendsto I (𝓝[<] T) (𝓝 0) :=
    CentreResponse.integral_centreIntegrand_tendsto_zero hS hδ hδU hρ (by positivity) hC
      hell₀ hell hMeas hQB hEB hLower hXlim heLim hqLim
  have hRewrite : ∀ᶠ t in 𝓝[<] T, v t sStar = ell t / m t ^ 3 * I t := by
    filter_upwards [hm, hell, hData, hVelocity, hLaw] with t hmt helt hd hv hlaw
    exact CentreVelocityIntegral.labelVelocity_eq_rescaledCentreIntegral hS helt hmt hd.1 hd.2.1
      hd.2.2.2 hv.1 hv.2.1 hlaw sStar hv.2.2
  exact CentreScaling.centre_position_isLittleO ha hδ hc hm hMass hLength hIntegral hRewrite
    hCentre hDerivative

end DropFormation.Manuscript.S08.CentreFromFlow
