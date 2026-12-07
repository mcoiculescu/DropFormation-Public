import DropFormation.Manuscript.AppE.Lemma01PairDampedEvolution
import DropFormation.Manuscript.AppE.Lemma01PairKernelTestCutoff
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From compact spatial tests to the cylinder Fourier tests

The adjoint kernel estimate bounds the convolution of a test by the integral
norms of the test and of its second derivative. Spatial cutoff approximations
therefore preserve the distributional identity for the bounded pair limit.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppE.Lemma01PairCompactTestExtension

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology
open AppD.Lemma01Convolution AppD.Lemma01WeakJets
open Lemma01PairDampedEvolution Lemma01PairKernelSymbol Lemma01PairKernelTestCutoff
  Lemma01PairKernelWeakTest

noncomputable section

def spatialPairing (v : ℝ × ℝ → ℂ) (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ x, v (u, x) * g x

def convolutionPairing (v : ℝ × ℝ → ℂ) (r θ : ℝ → ℝ) (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  spatialPairing v (frozenConvolution (θ u) (r u) g) u

/-- The distributional pairing with the kernel acting on the spatial test. -/
def AdjointTestIdentity (v : ℝ × ℝ → ℂ) (r θ c : ℝ → ℝ) (s t : ℝ)
    (g : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo s t →
    (∫ u in Ioo s t, deriv ψ u • spatialPairing v g u) =
      -(∫ u in Ioo s t, ψ u • (c u • spatialPairing v g u + convolutionPairing v r θ g u))

private theorem norm_spatialPairing_le {v : ℝ × ℝ → ℂ} {L : ℝ}
    (hL : ∀ p, ‖v p‖ ≤ L) (g : ℝ → ℂ) (hg : Integrable g) (u : ℝ) :
    ‖spatialPairing v g u‖ ≤ L * ∫ x, ‖g x‖ := by
  rw [spatialPairing, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hg.norm.const_mul L)
  exact Eventually.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hL (u, x)) (norm_nonneg _)

private theorem norm_spatialPairing_sub_le {v : ℝ × ℝ → ℂ} (hv : Continuous v) {L : ℝ}
    (hL : ∀ p, ‖v p‖ ≤ L) {g f : ℝ → ℂ} (hg : Integrable g) (hf : Integrable f) (u : ℝ) :
    ‖spatialPairing v g u - spatialPairing v f u‖ ≤ L * ∫ x, ‖g x - f x‖ := by
  have hvu : AEStronglyMeasurable (fun x => v (u, x)) volume :=
    (hv.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hInt {j : ℝ → ℂ} (hj : Integrable j) : Integrable (fun x => v (u, x) * j x) :=
    hj.bdd_mul hvu (Eventually.of_forall fun x => hL (u, x))
  have hsub : spatialPairing v g u - spatialPairing v f u = spatialPairing v (fun x => g x - f x) u := by
    simp only [spatialPairing, mul_sub, integral_sub (hInt hg) (hInt hf)]
  rw [hsub]
  exact norm_spatialPairing_le hL _ (hg.sub hf) u

private theorem stronglyMeasurable_frozenConvolution {r θ : ℝ → ℝ}
    (hr : Measurable r) (hθ : Measurable θ) (g : 𝓢(ℝ, ℂ)) :
    StronglyMeasurable (fun p : ℝ × ℝ => frozenConvolution (θ p.1) (r p.1) g p.2) := by
  have htime : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1) := measurable_fst.comp measurable_fst
  have hspace : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.2) := measurable_snd.comp measurable_fst
  have hshift : Measurable (fun p : (ℝ × ℝ) × ℝ => r p.1.1 * p.2) :=
    (hr.comp htime).mul measurable_snd
  have hkernel : Measurable (fun p : (ℝ × ℝ) × ℝ => angularKernel (θ p.1.1) p.2) := by
    have heq : (fun p : (ℝ × ℝ) × ℝ => angularKernel (θ p.1.1) p.2) =
        fun p => angularKernel 0 p.2 + θ p.1.1 * (angularKernel 1 p.2 - angularKernel 0 p.2) :=
      funext fun p => angularKernel_affine (θ p.1.1) p.2
    rw [heq]
    exact ((measurable_angularKernel 0).comp measurable_snd).add ((hθ.comp htime).mul
      (((measurable_angularKernel 1).comp measurable_snd).sub ((measurable_angularKernel 0).comp measurable_snd)))
  have hinc : Measurable (fun p : (ℝ × ℝ) × ℝ => symmetricIncrement g (r p.1.1 * p.2) p.1.2) := by
    unfold symmetricIncrement
    exact (((g.continuous.measurable.comp (hspace.add hshift)).add
      (g.continuous.measurable.comp (hspace.sub hshift))).sub
      (measurable_const.mul (g.continuous.measurable.comp hspace))).div_const _
  exact ((Complex.continuous_ofReal.measurable.comp hkernel).mul hinc).stronglyMeasurable.integral_prod_right'
    (ν := volume)

private theorem aestronglyMeasurable_convolutionPairing {μ : Measure ℝ} {v : ℝ × ℝ → ℂ}
    (hv : Continuous v) {r θ : ℝ → ℝ} (hr : AEMeasurable r μ) (hθ : AEMeasurable θ μ)
    (g : 𝓢(ℝ, ℂ)) : AEStronglyMeasurable (convolutionPairing v r θ g) μ := by
  have hm : StronglyMeasurable (convolutionPairing v (hr.mk r) (hθ.mk θ) g) :=
    (hv.stronglyMeasurable.mul
      (stronglyMeasurable_frozenConvolution hr.measurable_mk hθ.measurable_mk g)).integral_prod_right'
      (ν := volume)
  apply hm.aestronglyMeasurable.congr
  filter_upwards [hr.ae_eq_mk, hθ.ae_eq_mk] with u hru hθu
  simp only [convolutionPairing, ← hru, ← hθu]

private theorem integrable_secondDerivative (g : 𝓢(ℝ, ℂ)) :
    Integrable (deriv (deriv (g : ℝ → ℂ))) := by
  let d := SchwartzMap.derivCLM ℝ ℂ
  have heq (f : 𝓢(ℝ, ℂ)) : (d f : ℝ → ℂ) = deriv (f : ℝ → ℂ) := by
    funext x
    rfl
  rw [← heq g, ← heq (d g)]
  exact (d (d g)).integrable

private theorem tendsto_of_norm_sub_le {F : ℕ → ℂ} {f : ℂ} {E : ℕ → ℝ}
    (hE : Tendsto E atTop (𝓝 0)) (h : ∀ n, ‖F n - f‖ ≤ E n) : Tendsto F atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_order.1 hE).2 ε hε] with n hn
  rw [dist_eq_norm]
  exact (h n).trans_lt hn

private theorem tendsto_weightedPairing {μ : Measure ℝ} {w : ℝ → ℝ} (hw : Integrable w μ)
    {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {B : ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hbound : ∀ᶠ n in atTop, ∀ᵐ u ∂μ, ‖F n u‖ ≤ B)
    (hlim : ∀ᵐ u ∂μ, Tendsto (fun n => F n u) atTop (𝓝 (f u))) :
    Tendsto (fun n => ∫ u, w u • F n u ∂μ) atTop (𝓝 (∫ u, w u • f u ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖w u‖ * B)
  · exact Eventually.of_forall fun n => hw.aestronglyMeasurable.smul (hF n)
  · refine hbound.mono fun n hn => hn.mono fun u hu => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  · exact hw.norm.mul_const B
  · exact hlim.mono fun u hu => hu.const_smul (w u)

/-- The compact-support restriction on the spatial test may be removed.
The radius and tension bounds are required only almost everywhere on the
history supporting the time test. -/
theorem adjointTestIdentity_of_compact {v : ℝ × ℝ → ℂ} {r θ c : ℝ → ℝ} {s t R L : ℝ}
    (hv : Continuous v) (hL₀ : 0 ≤ L) (hL : ∀ p, ‖v p‖ ≤ L) (hR : 0 ≤ R)
    (hr : AEMeasurable r (volume.restrict (Ioo s t)))
    (hθ : AEMeasurable θ (volume.restrict (Ioo s t)))
    (hrB : ∀ᵐ u ∂volume.restrict (Ioo s t), |r u| ≤ R)
    (hθB : ∀ᵐ u ∂volume.restrict (Ioo s t), θ u ∈ Icc (0 : ℝ) (3 / 2))
    (hc : Integrable c (volume.restrict (Ioo s t)))
    (hcompact : ∀ g : 𝓢(ℝ, ℂ), HasCompactSupport (g : ℝ → ℂ) → AdjointTestIdentity v r θ c s t g)
    (g : 𝓢(ℝ, ℂ)) : AdjointTestIdentity v r θ c s t g := by
  intro ψ hψ hψc hψs
  let μ : Measure ℝ := volume.restrict (Ioo s t)
  obtain ⟨gₙ, hgₙc, hgₙ, hder⟩ := exists_compactSupport_schwartz_approximation g
  let P (f : 𝓢(ℝ, ℂ)) := spatialPairing v f
  let Q (f : 𝓢(ℝ, ℂ)) := convolutionPairing v r θ f
  let N₀ (f : 𝓢(ℝ, ℂ)) := ∫ x, ‖f x‖
  let N₂ (f : 𝓢(ℝ, ℂ)) := ∫ x, ‖deriv (deriv (f : ℝ → ℂ)) x‖
  have hN₀ : Tendsto (fun n => N₀ (gₙ n - g)) atTop (𝓝 0) := by
    simpa only [N₀, iteratedDeriv_zero] using hder 0
  have h₂ (f : ℝ → ℂ) : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hN₂ : Tendsto (fun n => N₂ (gₙ n - g)) atTop (𝓝 0) := by
    simpa only [N₂, h₂] using hder 2
  obtain ⟨M, _hM, hEst⟩ := frozenConvolution_L1_bound hR
  have hConv (f : 𝓢(ℝ, ℂ)) (u : ℝ) (hθu : θ u ∈ Icc (0 : ℝ) (3 / 2)) (hru : |r u| ≤ R) :=
    hEst (θ u) hθu (r u) hru f (f.smooth 2) f.integrable (integrable_secondDerivative f)
  have hPmeas (f : 𝓢(ℝ, ℂ)) : AEStronglyMeasurable (P f) μ :=
    (continuous_pairTrace hv f.integrable hL).aestronglyMeasurable
  have hQmeas (f : 𝓢(ℝ, ℂ)) : AEStronglyMeasurable (Q f) μ :=
    aestronglyMeasurable_convolutionPairing hv hr hθ f
  have hPbound (f : 𝓢(ℝ, ℂ)) (u : ℝ) : ‖P f u‖ ≤ L * N₀ f :=
    norm_spatialPairing_le hL f f.integrable u
  have hQbound (f : 𝓢(ℝ, ℂ)) (u : ℝ) (hθu : θ u ∈ Icc (0 : ℝ) (3 / 2)) (hru : |r u| ≤ R) :
      ‖Q f u‖ ≤ L * M * (N₀ f + N₂ f) := by
    have h := (norm_spatialPairing_le hL _ (hConv f u hθu hru).1 u).trans
      (mul_le_mul_of_nonneg_left (hConv f u hθu hru).2 hL₀)
    simpa only [Q, convolutionPairing, N₀, N₂, mul_assoc] using h
  have hPdiff (n : ℕ) (u : ℝ) : ‖P (gₙ n) u - P g u‖ ≤ L * N₀ (gₙ n - g) := by
    exact norm_spatialPairing_sub_le hv hL (gₙ n).integrable g.integrable u
  have hQdiff (n : ℕ) (u : ℝ) (hθu : θ u ∈ Icc (0 : ℝ) (3 / 2)) (hru : |r u| ≤ R) :
      ‖Q (gₙ n) u - Q g u‖ ≤ L * M * (N₀ (gₙ n - g) + N₂ (gₙ n - g)) := by
    have hSub := norm_spatialPairing_sub_le hv hL (hConv (gₙ n) u hθu hru).1 (hConv g u hθu hru).1 u
    have hEst' := (hConv (gₙ n - g) u hθu hru).2
    have hlin (x : ℝ) := frozenConvolution_sub_schwartz hθu (r u) x (gₙ n) g
    simp_rw [hlin] at hEst'
    simpa only [Q, convolutionPairing, N₀, N₂, mul_assoc] using
      hSub.trans (mul_le_mul_of_nonneg_left hEst' hL₀)
  have hControlP : Tendsto (fun n => L * N₀ (gₙ n - g)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hN₀.const_mul L
  have hControlQ : Tendsto (fun n => L * M * (N₀ (gₙ n - g) + N₂ (gₙ n - g))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hN₀.add hN₂).const_mul (L * M)
  have hpLimit {w : ℝ → ℝ} (hw : Integrable w μ) :
      Tendsto (fun n => ∫ u, w u • P (gₙ n) u ∂μ) atTop (𝓝 (∫ u, w u • P g u ∂μ)) := by
    apply tendsto_weightedPairing hw (fun n => hPmeas (gₙ n)) (B := 1 + L * N₀ g)
    · filter_upwards [(tendsto_order.1 hControlP).2 1 zero_lt_one] with n hn
      exact Eventually.of_forall fun u => calc
        _ ≤ ‖P (gₙ n) u - P g u‖ + ‖P g u‖ := by simpa using norm_add_le (P (gₙ n) u - P g u) (P g u)
        _ ≤ _ := add_le_add ((hPdiff n u).trans hn.le) (hPbound g u)
    · exact Eventually.of_forall fun u => tendsto_of_norm_sub_le hControlP (fun n => hPdiff n u)
  have hqLimit {w : ℝ → ℝ} (hw : Integrable w μ) :
      Tendsto (fun n => ∫ u, w u • Q (gₙ n) u ∂μ) atTop (𝓝 (∫ u, w u • Q g u ∂μ)) := by
    apply tendsto_weightedPairing hw (fun n => hQmeas (gₙ n)) (B := 1 + L * M * (N₀ g + N₂ g))
    · filter_upwards [(tendsto_order.1 hControlQ).2 1 zero_lt_one] with n hn
      filter_upwards [hθB, hrB] with u hθu hru
      calc
        _ ≤ ‖Q (gₙ n) u - Q g u‖ + ‖Q g u‖ := by simpa using norm_add_le (Q (gₙ n) u - Q g u) (Q g u)
        _ ≤ _ := add_le_add ((hQdiff n u hθu hru).trans hn.le) (hQbound g u hθu hru)
    · filter_upwards [hθB, hrB] with u hθu hru
      have hError := tendsto_frozenConvolution_L1_sub_schwartz (r := r u) hθu hgₙ
      apply tendsto_of_norm_sub_le (by simpa only [mul_zero] using hError.const_mul L)
      intro n
      exact norm_spatialPairing_sub_le hv hL (hConv (gₙ n) u hθu hru).1 (hConv g u hθu hru).1 u
  have hψInt : Integrable ψ μ :=
    (hψ.continuous.integrable_of_hasCompactSupport hψc).mono_measure Measure.restrict_le_self
  have hψdInt : Integrable (deriv ψ) μ :=
    (((contDiff_infty_iff_deriv.mp hψ).2.continuous).integrable_of_hasCompactSupport hψc.deriv).mono_measure
      Measure.restrict_le_self
  obtain ⟨_u₀, hψb⟩ := hψ.continuous.norm.exists_forall_ge_of_hasCompactSupport hψc.norm
  have hψcInt : Integrable (fun u => ψ u * c u) μ :=
    hc.bdd_mul hψ.continuous.aestronglyMeasurable (Eventually.of_forall hψb)
  have hCombine (f : 𝓢(ℝ, ℂ)) :
      (∫ u, ψ u • (c u • P f u + Q f u) ∂μ) =
        (∫ u, (ψ u * c u) • P f u ∂μ) + ∫ u, ψ u • Q f u ∂μ := by
    simp only [smul_add, smul_smul]
    exact integral_add
      (hψcInt.smul_bdd (L * N₀ f) (hPmeas f) (Eventually.of_forall (hPbound f)))
      (hψInt.smul_bdd (L * M * (N₀ f + N₂ f)) (hQmeas f) (by
        filter_upwards [hθB, hrB] with u hθu hru using hQbound f u hθu hru))
  have hEq (n : ℕ) : (∫ u, deriv ψ u • P (gₙ n) u ∂μ) =
      -((∫ u, (ψ u * c u) • P (gₙ n) u ∂μ) + ∫ u, ψ u • Q (gₙ n) u ∂μ) := by
    rw [← hCombine]
    exact hcompact (gₙ n) (hgₙc n) ψ hψ hψc hψs
  have hRight := (((hpLimit hψcInt).add (hqLimit hψInt)).neg).congr'
    (Eventually.of_forall fun n => (hEq n).symm)
  change (∫ u, deriv ψ u • P g u ∂μ) = -(∫ u, ψ u • (c u • P g u + Q g u) ∂μ)
  rw [hCombine]
  exact tendsto_nhds_unique (hpLimit hψdInt) hRight

/-- A bounded continuous representative satisfying the compact adjoint
identity satisfies the damped Fourier tests on the first-label clock. -/
theorem satisfiesDampedCylinderTests_of_compactAdjoint {v : ℝ × ℝ → ℂ} {f : ℝ → LInf}
    {r θ c : ℝ → ℝ} {s t R L : ℝ} (hv : Continuous v) (hL₀ : 0 ≤ L) (hL : ∀ p, ‖v p‖ ≤ L)
    (hrep : ∀ u, (fun x => v (u, x)) =ᵐ[volume] (f u : ℝ → ℂ)) (hR : 0 ≤ R)
    (hr : AEMeasurable r (volume.restrict (Ioo s t)))
    (hθ : AEMeasurable θ (volume.restrict (Ioo s t)))
    (hrB : ∀ᵐ u ∂volume.restrict (Ioo s t), |r u| ≤ R)
    (hθB : ∀ᵐ u ∂volume.restrict (Ioo s t), θ u ∈ Icc (0 : ℝ) (3 / 2))
    (hc : Integrable c (volume.restrict (Ioo s t)))
    (hcompact : ∀ g : 𝓢(ℝ, ℂ), HasCompactSupport (g : ℝ → ℂ) → AdjointTestIdentity v r θ c s t g) :
    SatisfiesDampedCylinderTests (fun _ => 1) r θ c s t f := by
  intro φ hφ hφc
  let Φ := hφc.toSchwartzMap hφ
  let g : 𝓢(ℝ, ℂ) := 𝓕 Φ
  let p (u : ℝ) := ∫ x, f u x * 𝓕 φ x
  let q (u : ℝ) := ∫ x, f u x * 𝓕 (generatorSymbol (fun _ => 1) (fun z => (2 * Real.pi) * r z) θ u * φ) x
  have hg : (g : ℝ → ℂ) = 𝓕 φ := by
    dsimp only [g]
    rw [SchwartzMap.fourier_coe]
    rfl
  have hP : spatialPairing v g = p := by
    funext u
    change (∫ x, v (u, x) * g x) = ∫ x, f u x * 𝓕 φ x
    rw [hg]
    exact integral_congr_ae ((hrep u).mono fun x hx => congrArg (· * 𝓕 φ x) hx)
  have hQ : convolutionPairing v r θ g =ᵐ[volume.restrict (Ioo s t)] fun u => -q u := by
    filter_upwards [hθB] with u hθu
    have hFourier (x : ℝ) : frozenConvolution (θ u) (r u) g x =
        -𝓕 (generatorSymbol (fun _ => 1) (fun z => (2 * Real.pi) * r z) θ u * φ) x := by
      have hGenerator : generatorSymbol (fun _ => 1) (fun z => (2 * Real.pi) * r z) θ u * φ =
          fun ξ => scaledCylinderSymbol ((2 * Real.pi) * r u) (θ u) ξ * Φ ξ := by
        funext ξ
        change ((1 : ℝ) • scaledCylinderSymbol ((2 * Real.pi) * r u) (θ u) ξ) * φ ξ = _
        rw [one_smul]
        rfl
      rw [hg, hGenerator]
      exact (frozenConvolution_fourierTest hθu (r u) x Φ).2
    change (∫ x, v (u, x) * frozenConvolution (θ u) (r u) g x) = -q u
    dsimp only [q]
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hrep u] with x hx
    rw [hFourier, hx, mul_neg]
  change ContinuousOn p (Icc s t) ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo s t →
      (∫ u : ℝ, deriv ψ u • p u) = -(∫ u : ℝ, ψ u • (c u • p u - q u))
  refine ⟨by rw [← hP]; exact (continuous_pairTrace hv g.integrable hL).continuousOn, ?_⟩
  intro ψ hψ hψc hψs
  have identity := adjointTestIdentity_of_compact hv hL₀ hL hR hr hθ hrB hθB hc hcompact g ψ hψ hψc hψs
  have hLeft : (∫ u, deriv ψ u • p u) = ∫ u in Ioo s t, deriv ψ u • p u := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    rw [deriv_of_notMem_tsupport (fun h => hu (hψs h)), zero_smul]
  have hRight : (∫ u, ψ u • (c u • p u - q u)) = ∫ u in Ioo s t, ψ u • (c u • p u - q u) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    rw [image_eq_zero_of_notMem_tsupport (fun h => hu (hψs h)), zero_smul]
  rw [hLeft, hRight, ← hP]
  refine identity.trans (congrArg Neg.neg (integral_congr_ae ?_))
  filter_upwards [hQ] with u hu
  rw [hu, sub_eq_add_neg]

end

end DropFormation.Manuscript.AppE.Lemma01PairCompactTestExtension
