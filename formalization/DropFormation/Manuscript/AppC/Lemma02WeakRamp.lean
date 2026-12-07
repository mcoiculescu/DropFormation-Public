import DropFormation.Manuscript.AppC.Lemma02RampApprox
import DropFormation.Definitions.Geometry
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The linear ramp test as a limit of smooth axial tests
-/

open Filter MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.AppC.Lemma02WeakRamp

open Lemma02Ramp Lemma02RampApprox

private theorem exists_axialCutoff {a b u v : ℝ} (hau : a < u) (hvb : v < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ tsupport ψ ⊆ Ioo a b ∧
      (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧ (∀ z ∈ Icc u v, ψ z = 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖deriv ψ z‖ ≤ C := by
  let a' := (a + u) / 2
  let b' := (b + v) / 2
  have haa' : a < a' := by dsimp [a']; linarith only [hau]
  have ha'u : a' < u := by dsimp [a']; linarith only [hau]
  have hvb' : v < b' := by dsimp [b']; linarith only [hvb]
  have hb'b : b' < b := by dsimp [b']; linarith only [hvb]
  let ψ (z : ℝ) := Real.smoothTransition ((z - a') / (u - a')) *
    Real.smoothTransition ((b' - z) / (b' - v))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hSupp : tsupport ψ ⊆ Icc a' b' := by
    apply closure_minimal _ isClosed_Icc
    intro z hz
    have hL : a' ≤ z := by
      by_contra! hlt
      apply hz
      simp only [ψ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (sub_nonneg.mpr ha'u.le)), zero_mul]
    have hR : z ≤ b' := by
      by_contra! hlt
      apply hz
      simp only [ψ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (sub_nonneg.mpr hvb'.le)), mul_zero]
    exact ⟨hL, hR⟩
  have hDeriv := hψ.continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a') (b := b')).exists_bound_of_continuousOn hDeriv.continuousOn
  refine ⟨ψ, hψ, hSupp.trans (Icc_subset_Ioo haa' hb'b), ?_, ?_, max C 0, le_max_right _ _, ?_⟩
  · intro z
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  · intro z hz
    dsimp only [ψ]
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr ha'u)).2 (by linarith only [hz.1])),
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hvb')).2 (by linarith only [hz.2])), one_mul]
  · intro z
    by_cases hz : z ∈ Icc a' b'
    · exact (hC z hz).trans (le_max_left _ _)
    · have hNot : z ∉ Function.support (deriv ψ) := fun hz' =>
        hz ((tsupport_deriv_subset.trans hSupp) (subset_tsupport _ hz'))
      rw [Function.notMem_support.mp hNot, norm_zero]
      exact le_max_right _ _

/-- If the weak identity holds with smooth axial cutoffs times the velocity,
it holds with the linear ramp and its almost-everywhere derivative. -/
theorem weak_identity_for_linear_ramp {ν : Measure Cartesian} {f G : Cartesian → ℝ}
    {a b u v : ℝ} (hau : a < u) (hvb : v < b) (hGap : u + 2 ≤ v)
    (hNull : ∀ z : ℝ, ∀ᵐ x ∂ν, x 2 ≠ z)
    (hf : Integrable f ν) (hG : Integrable G ν)
    (hSmooth : ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → tsupport χ ⊆ Ioo a b →
      2 * (∫ x, χ (x 2) * f x ∂ν) + (∫ x, deriv χ (x 2) * G x ∂ν) = 0) :
    2 * (∫ x, cutoff u v (x 2) * f x ∂ν) + (∫ x, cutoffSlope u v (x 2) * G x ∂ν) = 0 := by
  obtain ⟨ψ, hψ, hψSupp, hψBound, hψOne, C, hC₀, hC⟩ :=
    exists_axialCutoff hau hvb
  let χ (ε : ℝ) : ℝ → ℝ := ψ * cutoffApprox ε u v
  have hχ {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (χ ε) :=
    hψ.mul (contDiff_cutoffApprox hε u v)
  have hχSupp (ε : ℝ) : tsupport (χ ε) ⊆ Ioo a b :=
    tsupport_mul_subset_left.trans hψSupp
  have hχDeriv {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
      deriv (χ ε) z = deriv ψ z * cutoffApprox ε u v z + ψ z * cutoffApproxSlope ε u v z := by
    change deriv (ψ * cutoffApprox ε u v) z = _
    rw [deriv_mul (hψ.differentiable (by simp) z) (hasDerivAt_cutoffApprox hε u v z).differentiableAt,
      (hasDerivAt_cutoffApprox hε u v z).deriv]
  have hAxial : Continuous (fun x : Cartesian => x 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hεEvent : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  have hValueLim (z : ℝ) : Tendsto (fun ε : ℝ => χ ε z) (𝓝[>] 0) (𝓝 (cutoff u v z)) := by
    have hEq : ψ z * cutoff u v z = cutoff u v z := by
      by_cases hz : z ∈ Icc u v
      · rw [hψOne z hz, one_mul]
      · have hCases : z < u ∨ v < z := by simpa only [mem_Icc, not_and_or, not_le] using hz
        have hZero := hCases.elim (fun hz => cutoff_eq_zero_of_le hz.le) (fun hz => cutoff_eq_zero_of_ge hz.le)
        rw [hZero, mul_zero]
    rw [← hEq]
    exact (tendsto_cutoffApprox hGap z).const_mul (ψ z)
  have hDerivLim (z : ℝ) (hu : z ≠ u) (hu₁ : z ≠ u + 1) (hv₁ : z ≠ v - 1) (hv : z ≠ v) :
      Tendsto (fun ε : ℝ => deriv (χ ε) z) (𝓝[>] 0) (𝓝 (cutoffSlope u v z)) := by
    have hGrad := ((tendsto_cutoffApprox hGap z).const_mul (deriv ψ z)).add
      ((tendsto_cutoffApproxSlope hGap hu hu₁ hv₁ hv).const_mul (ψ z))
    have hEq : deriv ψ z * cutoff u v z + ψ z * cutoffSlope u v z = cutoffSlope u v z := by
      by_cases hz : z ∈ Icc u v
      · have hInner : z ∈ Ioo u v := ⟨lt_of_le_of_ne hz.1 (Ne.symm hu), lt_of_le_of_ne hz.2 hv⟩
        have hNearSet : ∀ᶠ x in 𝓝 z, x ∈ Ioo u v := Ioo_mem_nhds hInner.1 hInner.2
        have hNear : ψ =ᶠ[𝓝 z] fun _ => 1 :=
          hNearSet.mono fun x hx => hψOne x (Ioo_subset_Icc_self hx)
        rw [hNear.deriv_eq, deriv_const, hψOne z hz, zero_mul, one_mul, zero_add]
      · have hCases : z < u ∨ v < z := by simpa only [mem_Icc, not_and_or, not_le] using hz
        have hZero := hCases.elim (fun hz => cutoff_eq_zero_of_le hz.le) (fun hz => cutoff_eq_zero_of_ge hz.le)
        have hSlope : cutoffSlope u v z = 0 := cutoffSlope_eq_zero
          (fun hh => hz ⟨hh.1.le, by linarith only [hh.2, hGap]⟩)
          (fun hh => hz ⟨by linarith only [hh.1, hGap], hh.2.le⟩)
        rw [hZero, hSlope, mul_zero, mul_zero, zero_add]
    rw [← hEq]
    exact hGrad.congr' (hεEvent.mono fun _ hε => (hχDeriv hε.1 z).symm)
  have hVal : Tendsto (fun ε : ℝ => ∫ x, χ ε (x 2) * f x ∂ν) (𝓝[>] 0)
      (𝓝 (∫ x, cutoff u v (x 2) * f x ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 2 * ‖f x‖)
    · filter_upwards [hεEvent] with ε hε
      exact ((hχ hε.1).continuous.comp hAxial).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · filter_upwards [hεEvent] with ε hε
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, show χ ε (x 2) = ψ (x 2) * cutoffApprox ε u v (x 2) from rfl, norm_mul,
        Real.norm_of_nonneg (hψBound _).1, Real.norm_eq_abs (cutoffApprox ε u v (x 2))]
      have hL := mul_le_mul (hψBound (x 2)).2 (abs_cutoffApprox_le_two hε.1.le hε.2 hGap (x 2))
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      exact mul_le_mul_of_nonneg_right (by simpa only [one_mul] using hL) (norm_nonneg _)
    · exact hf.norm.const_mul 2
    · exact Eventually.of_forall fun x => (hValueLim (x 2)).mul_const (f x)
  have hDeriv : Tendsto (fun ε : ℝ => ∫ x, deriv (χ ε) (x 2) * G x ∂ν) (𝓝[>] 0)
      (𝓝 (∫ x, cutoffSlope u v (x 2) * G x ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (2 * C + 2) * ‖G x‖)
    · filter_upwards [hεEvent] with ε hε
      have hCon := (hχ hε.1).continuous_deriv (by norm_num)
      exact (hCon.comp hAxial).aestronglyMeasurable.mul hG.aestronglyMeasurable
    · filter_upwards [hεEvent] with ε hε
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, hχDeriv hε.1]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (hψBound _).1,
        Real.norm_eq_abs (cutoffApprox ε u v (x 2)), Real.norm_eq_abs (cutoffApproxSlope ε u v (x 2))]
      have hL := mul_le_mul (hC (x 2)) (abs_cutoffApprox_le_two hε.1.le hε.2 hGap (x 2))
        (abs_nonneg _) hC₀
      have hR := mul_le_mul (hψBound (x 2)).2 (abs_cutoffApproxSlope_le_two hε.1 u v (x 2))
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      linarith only [hL, hR]
    · exact hG.norm.const_mul (2 * C + 2)
    · filter_upwards [hNull u, hNull (u + 1), hNull (v - 1), hNull v] with x hx₁ hx₂ hx₃ hx₄
      exact (hDerivLim (x 2) hx₁ hx₂ hx₃ hx₄).mul_const (G x)
  have hSum := (hVal.const_mul 2).add hDeriv
  have hZero : (fun ε : ℝ => 2 * (∫ x, χ ε (x 2) * f x ∂ν) +
      (∫ x, deriv (χ ε) (x 2) * G x ∂ν)) =ᶠ[𝓝[>] 0] fun _ => 0 :=
    hεEvent.mono fun ε hε => hSmooth (χ ε) (hχ hε.1) (hχSupp ε)
  exact tendsto_nhds_unique hSum (tendsto_const_nhds.congr' hZero.symm)

end DropFormation.Manuscript.AppC.Lemma02WeakRamp
