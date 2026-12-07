import DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
import DropFormation.Manuscript.AppD.Lemma01FourierScaling
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Bernstein estimates for localized data on the real line

Schwartz convolution with a bounded input is smooth. Positive frequency
dilation rescales its derivative kernels with exactly one power of the
scale per derivative.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04LineBernstein

open MeasureTheory Filter Set
open scoped ContDiff Convolution ENNReal FourierTransform SchwartzMap Topology
open DropFormation.Manuscript.AppD.Lemma01Convolution
open DropFormation.Manuscript.AppD.Lemma01FourierScaling
open DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier

noncomputable section

/-- The ordinary derivatives of a Schwartz kernel, in Schwartz space. -/
def kernelJet (K : 𝓢(ℝ, ℂ)) : ℕ → 𝓢(ℝ, ℂ)
  | 0 => K
  | j + 1 => SchwartzMap.derivCLM ℂ ℂ (kernelJet K j)

theorem kernelJet_coe (K : 𝓢(ℝ, ℂ)) (j : ℕ) :
    (kernelJet K j : ℝ → ℂ) = iteratedDeriv j (K : ℝ → ℂ) := by
  induction j with
  | zero => simp [kernelJet]
  | succ j ih =>
    funext x
    change deriv (kernelJet K j : ℝ → ℂ) x = iteratedDeriv (j + 1) (K : ℝ → ℂ) x
    rw [iteratedDeriv_succ, ← ih]

private theorem derivative_envelope (D : 𝓢(ℝ, ℂ)) (x y z : ℝ)
    (hz : z ∈ Metric.ball x 1) :
    ‖D (z - y)‖ ≤
      (3 * (SchwartzMap.seminorm ℝ 0 0 D + SchwartzMap.seminorm ℝ 2 0 D)) *
        (1 + (x - y) ^ 2)⁻¹ := by
  have hz' : |z - x| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hz
  have hzsq : (z - x) ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg (z - x)) hz'.le 2
    simpa only [sq_abs, one_pow] using h
  have hcompare : 1 + (x - y) ^ 2 ≤ 3 * (1 + (z - y) ^ 2) := by
    nlinarith [sq_nonneg ((z - y) + (z - x)), sq_nonneg (z - y)]
  have hweighted : ‖D (z - y)‖ * (1 + (z - y) ^ 2) ≤
      SchwartzMap.seminorm ℝ 0 0 D + SchwartzMap.seminorm ℝ 2 0 D := by
    have h₂ := SchwartzMap.norm_pow_mul_le_seminorm ℝ D 2 (z - y)
    rw [Real.norm_eq_abs, sq_abs] at h₂
    rw [mul_add, mul_one, mul_comm ‖D (z - y)‖ ((z - y) ^ 2)]
    exact add_le_add (SchwartzMap.norm_le_seminorm ℝ D (z - y)) h₂
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1 + (x - y) ^ 2)).2
  calc
    _ ≤ ‖D (z - y)‖ * (3 * (1 + (z - y) ^ 2)) :=
      mul_le_mul_of_nonneg_left hcompare (norm_nonneg _)
    _ = 3 * (‖D (z - y)‖ * (1 + (z - y) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hweighted (by norm_num)

/-- Differentiation of the Schwartz factor in a convolution with bounded data. -/
theorem hasDerivAt_convolve_schwartz (K : 𝓢(ℝ, ℂ)) (f : LInf) (x : ℝ) :
    HasDerivAt (convolve K f) (convolve (SchwartzMap.derivCLM ℂ ℂ K) f x) x := by
  let D := SchwartzMap.derivCLM ℂ ℂ K
  let F (z y : ℝ) := K (z - y) * f y
  let F' (z y : ℝ) := D (z - y) * f y
  let M : ℝ := 3 * (SchwartzMap.seminorm ℝ 0 0 D + SchwartzMap.seminorm ℝ 2 0 D)
  let B (y : ℝ) : ℝ := (M * lpNorm f ∞ volume) * (1 + (x - y) ^ 2)⁻¹
  have hf := Lp.memLp f
  have hFmeas : ∀ᶠ z : ℝ in 𝓝 x, AEStronglyMeasurable (F z) volume :=
    Eventually.of_forall fun z =>
      (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
  have hF'int : AEStronglyMeasurable (F' x) volume :=
    (D.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hFint : Integrable (F x) volume := by
    have h₀ := (convolution_exists_and_point_bound K.integrable hf x).1
    change Integrable (fun y : ℝ => K y * f (x - y)) volume at h₀
    have hs := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable h₀
    simpa only [Function.comp_def, sub_sub_self, F] using hs
  have hbound : ∀ᵐ y : ℝ, ∀ z ∈ Metric.ball x 1, ‖F' z y‖ ≤ B y := by
    filter_upwards [ae_le_lpNorm_exponent_top hf] with y hy
    intro z hz
    rw [show F' z y = D (z - y) * f y from rfl, norm_mul]
    calc
      _ ≤ (M * (1 + (x - y) ^ 2)⁻¹) * lpNorm f ∞ volume :=
        mul_le_mul (derivative_envelope D x y z hz) hy (norm_nonneg _) (by positivity)
      _ = B y := by dsimp [B]; ring
  have hB : Integrable B volume := by
    have hi := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable
      integrable_inv_one_add_sq
    exact hi.const_mul _
  have hdiff : ∀ᵐ y : ℝ, ∀ z ∈ Metric.ball x 1, HasDerivAt (F · y) (F' z y) z := by
    refine Eventually.of_forall fun y z _ => ?_
    have h := (K.hasDerivAt (z - y)).scomp z ((hasDerivAt_id' z).sub_const y)
    simpa only [F, F', D, SchwartzMap.derivCLM_apply, one_smul, Function.comp_apply]
      using h.mul_const (f y)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x one_pos) hFmeas hFint hF'int hbound hB hdiff).2
  have hK : convolve K f = fun z : ℝ => ∫ y : ℝ, F z y :=
    funext fun z => convolution_mul_swap (x := z)
  have hD : convolve D f x = ∫ y : ℝ, F' x y := convolution_mul_swap (x := x)
  rw [hK, hD]
  exact h

/-- Every spatial derivative is obtained by differentiating the kernel. -/
theorem iteratedDeriv_convolve_schwartz (K : 𝓢(ℝ, ℂ)) (f : LInf) (j : ℕ) :
    iteratedDeriv j (convolve K f) = convolve (kernelJet K j) f := by
  induction j with
  | zero => simp [kernelJet]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_convolve_schwartz (kernelJet K j) f x).deriv

/-- The convolution representative is smooth even for essentially bounded input. -/
theorem contDiff_convolve_schwartz (K : 𝓢(ℝ, ℂ)) (f : LInf) :
    ContDiff ℝ (⊤ : ℕ∞) (convolve K f) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  rw [iteratedDeriv_convolve_schwartz]
  exact fun x => (hasDerivAt_convolve_schwartz (kernelJet K j) f x).differentiableAt

/-- The pointwise derivative bound from the derivative kernel's integral norm. -/
theorem norm_iteratedDeriv_convolve_schwartz_le (K : 𝓢(ℝ, ℂ))
    (f : LInf) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (convolve K f) x‖ ≤ (∫ y : ℝ, ‖kernelJet K j y‖) * ‖f‖ := by
  rw [iteratedDeriv_convolve_schwartz]
  have h := (convolution_exists_and_point_bound (kernelJet K j).integrable (Lp.memLp f) x).2
  rw [← toReal_eLpNorm (Lp.memLp f).aestronglyMeasurable, ← Lp.norm_def f] at h
  exact h

/-- Positive frequency dilation contributes exactly `j` powers of the
scale to the integral norm of the spatial derivative kernel. -/
theorem integral_norm_kernelJet_inverse_of_dilate
    (q qN : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N)
    (hq : ∀ ξ : ℝ, qN ξ = q (ξ / N)) (j : ℕ) :
    (∫ y : ℝ, ‖kernelJet (𝓕⁻ qN) j y‖) =
      N ^ j * ∫ y : ℝ, ‖kernelJet (𝓕⁻ q) j y‖ := by
  let K : 𝓢(ℝ, ℂ) := 𝓕⁻ q
  have hq' : (qN : ℝ → ℂ) = fun ξ : ℝ => q (N⁻¹ * ξ) :=
    funext fun ξ => by rw [hq, div_eq_mul_inv, mul_comm ξ]
  have hscale : ((𝓕⁻ qN : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = fun y : ℝ => N • K (N * y) := by
    funext y
    rw [SchwartzMap.fourierInv_coe, hq', inverseFourier_dilate _ (inv_pos.mpr hN),
      inv_inv, div_inv_eq_mul, ← SchwartzMap.fourierInv_coe, mul_comm y]
  have hjet : (kernelJet (𝓕⁻ qN) j : ℝ → ℂ) =
      fun y : ℝ => N • (N ^ j • kernelJet K j (N * y)) := by
    funext y
    rw [kernelJet_coe, hscale, iteratedDeriv_fun_const_smul_field,
      iteratedDeriv_comp_const_smul (K.smooth j) N, kernelJet_coe]
  simp_rw [hjet, norm_smul, Real.norm_of_nonneg hN.le,
    Real.norm_of_nonneg (pow_nonneg hN.le j)]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_mul_left (fun y : ℝ => ‖kernelJet K j y‖) N,
    abs_of_pos (inv_pos.mpr hN), smul_eq_mul]
  have hcancel : N * (N ^ j * (N⁻¹ * ∫ y : ℝ, ‖kernelJet K j y‖)) =
      N ^ j * ∫ y : ℝ, ‖kernelJet K j y‖ := by
    rw [mul_left_comm N, ← mul_assoc N N⁻¹, mul_inv_cancel₀ hN.ne', one_mul]
  exact hcancel

/-- The smooth representative of the multiplier action on a bounded input. -/
def smoothKernelRep (q : 𝓢(ℝ, ℂ)) (f : LInf) : ℝ → ℂ := convolve (𝓕⁻ q : 𝓢(ℝ, ℂ)) f

/-- Bernstein's inequality for convolution by a dilated cutoff. -/
theorem norm_iteratedDeriv_smoothKernelRep_le_of_dilate
    (q qN : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N)
    (hq : ∀ ξ : ℝ, qN ξ = q (ξ / N)) (f : LInf) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (smoothKernelRep qN f) x‖ ≤
      N ^ j * (∫ y : ℝ, ‖kernelJet (𝓕⁻ q) j y‖) * ‖f‖ := by
  rw [← integral_norm_kernelJet_inverse_of_dilate q qN hN hq j]
  exact norm_iteratedDeriv_convolve_schwartz_le (𝓕⁻ qN) f j x


/-- A bounded function fixed by a Schwartz multiplier agrees almost
everywhere with the smooth convolution representative. -/
theorem ae_eq_smoothKernelRep_of_lineMultiplier_fixed (q : 𝓢(ℝ, ℂ)) (f : LInf)
    (hf : lineMultiplier q (Lp.toTemperedDistribution f) = Lp.toTemperedDistribution f) :
    (f : ℝ → ℂ) =ᵐ[volume] smoothKernelRep q f := by
  have hK : Integrable (𝓕⁻ (q : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ q).integrable
  let g := convolveToLp (𝓕⁻ (q : ℝ → ℂ)) hK f
  have hdist : Lp.toTemperedDistribution g = Lp.toTemperedDistribution f :=
    (lineMultiplier_schwartz_eq_convolution q f).symm.trans hf
  have hgf : g = f := LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := ∞)) hdist
  have hae : (g : ℝ → ℂ) =ᵐ[volume] smoothKernelRep q f := by
    simpa only [smoothKernelRep, SchwartzMap.fourierInv_coe] using
      coeFn_convolveToLp (𝓕⁻ (q : ℝ → ℂ)) hK f
  have hfg : (f : ℝ → ℂ) =ᵐ[volume] (g : ℝ → ℂ) :=
    Filter.Eventually.of_forall fun x => congrArg (fun p : LInf => p x) hgf.symm
  exact hfg.trans hae

/-- The enlarged high cutoff has scale-independent normalized derivative kernels. -/
theorem norm_iteratedDeriv_enlargedHighRep_le (f : LInf) {N : ℝ}
    (hN : 0 < N) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (smoothKernelRep (lineEnlargedHighCutoff N hN) f) x‖ ≤
      N ^ j * (∫ y : ℝ, ‖kernelJet (𝓕⁻ (lineEnlargedHighCutoff 1 one_pos)) j y‖) * ‖f‖ := by
  apply norm_iteratedDeriv_smoothKernelRep_le_of_dilate _ _ hN
  intro ξ
  change (S07.Lemma03DyadicCutoff.enlarged (ξ / N) : ℂ) =
    (S07.Lemma03DyadicCutoff.enlarged ((ξ / N) / 1) : ℂ)
  rw [div_one]

/-- The enlarged low cutoff gives the corresponding fixed-scale estimate. -/
theorem norm_iteratedDeriv_enlargedLowRep_le (f : LInf) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (smoothKernelRep lineEnlargedLowCutoff f) x‖ ≤
      (∫ y : ℝ, ‖kernelJet (𝓕⁻ lineEnlargedLowCutoff) j y‖) * ‖f‖ := by
  exact norm_iteratedDeriv_convolve_schwartz_le (𝓕⁻ lineEnlargedLowCutoff) f j x

end

end DropFormation.Manuscript.AppC.Lemma04LineBernstein
