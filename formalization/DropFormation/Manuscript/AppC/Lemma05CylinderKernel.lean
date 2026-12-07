import DropFormation.Manuscript.AppC.Lemma04AnnularH1
import DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
import DropFormation.Manuscript.AppC.Lemma05CylinderAnalytic
import DropFormation.Manuscript.AppC.Lemma05CylinderPropagator
import DropFormation.Manuscript.AppD.Lemma01FourierScaling
import DropFormation.Manuscript.S07.Lemma03Kernel

/-!
# Annular inverse kernels of the moving-window propagator

The compact cutoff converts the rescaled symbol and derivative bound into
an L¹ kernel estimate. The argument \(2\pi\xi\) uses the manuscript's angular
frequency with Mathlib's Fourier convention.
-/

namespace DropFormation.Manuscript.AppC.Lemma05CylinderKernel

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap
open Lemma04HolderSymbol Lemma05CylinderAnalytic Lemma05CylinderPropagator
open Lemma05CylinderSymbol Lemma05TimeMultiplier Lemma05TimeConvolution
open Lemma04DyadicMultiplier S07.Lemma03DyadicCutoff
open AppD.Lemma01Convolution AppD.Lemma01FourierScaling

noncomputable section

/-- The fixed cutoff and its first derivative control the inverse kernel. -/
private theorem cutoff_inverseFourier_L1 {a b : ℝ} (χ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport (χ : ℝ → ℂ))
    (hs : tsupport (χ : ℝ → ℂ) ⊆ {x | a ≤ |x| ∧ |x| ≤ b}) :
    ∃ C > 0, ∀ {f : ℝ → ℂ} {M : ℝ}, 0 ≤ M → ContDiff ℝ ∞ f →
      (∀ x, a ≤ |x| → |x| ≤ b → ‖f x‖ ≤ M ∧ ‖deriv f x‖ ≤ M) →
      let g := fun x => χ x * f x
      Integrable (𝓕⁻ g) ∧ (∫ x : ℝ, ‖𝓕⁻ g x‖) ≤ C * M := by
  let V := volume.real (Icc (-b) b)
  let D := SchwartzMap.seminorm ℝ 0 0 χ + SchwartzMap.seminorm ℝ 0 1 χ
  let C₀ := 2 * Real.sqrt Real.pi * Real.sqrt V * D
  have hV : 0 ≤ V := measureReal_nonneg
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨1 + C₀, by positivity, ?_⟩
  intro f M hM hf hb
  obtain ⟨q, hq, hH1⟩ := cutoff_H1_bound hM χ hc hs f hf hb
  change Integrable (𝓕⁻ (fun x => χ x * f x)) ∧
    (∫ x : ℝ, ‖𝓕⁻ (fun y => χ y * f y) x‖) ≤ (1 + C₀) * M
  rw [← funext hq, ← SchwartzMap.fourierInv_coe]
  refine ⟨(𝓕⁻ q).integrable, ?_⟩
  let E₀ := ‖q.toLp 2‖
  let E₁ := ‖(SchwartzMap.derivCLM ℂ ℂ q).toLp 2‖
  have hE₀ : 0 ≤ E₀ := norm_nonneg _
  have hE₁ : 0 ≤ E₁ := norm_nonneg _
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
  have hE₁div : E₁ / (2 * Real.pi) ≤ E₁ := div_le_self hE₁ hπ
  have hsq : E₀ ^ 2 + (E₁ / (2 * Real.pi)) ^ 2 ≤ (E₀ + E₁) ^ 2 := by
    have hle := pow_le_pow_left₀ (div_nonneg hE₁ (by positivity)) hE₁div 2
    nlinarith only [hle, mul_nonneg hE₀ hE₁]
  rw [← SchwartzMap.norm_toLp_one]
  calc
    _ ≤ Real.sqrt Real.pi * Real.sqrt (E₀ ^ 2 + (E₁ / (2 * Real.pi)) ^ 2) :=
      S07.Lemma03Kernel.inverse_fourier_L1_le_H1 q
    _ ≤ Real.sqrt Real.pi * (E₀ + E₁) :=
      mul_le_mul_of_nonneg_left ((Real.sqrt_le_left (add_nonneg hE₀ hE₁)).mpr hsq)
        (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt Real.pi * (2 * Real.sqrt (V * (D * M) ^ 2)) :=
      mul_le_mul_of_nonneg_left hH1 (Real.sqrt_nonneg _)
    _ = C₀ * M := by
      rw [Real.sqrt_mul hV, Real.sqrt_sq (mul_nonneg hD hM)]
      dsimp only [C₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM

/-- The physical inverse kernel on a high annulus has the C.5 time envelope. -/
theorem cylindricalWindow_annularKernel_L1 {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi)
    (χ : 𝓢(ℝ, ℂ)) (hχc : HasCompactSupport (χ : ℝ → ℂ))
    (hχs : tsupport (χ : ℝ → ℂ) ⊆ {x | 1 / 2 ≤ |x| ∧ |x| ≤ 5}) :
    ∃ C > 0, ∃ c > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      let μ := volume.restrict (Ioc s t)
      AEMeasurable R μ → AEMeasurable e μ → AEMeasurable scale μ →
      (∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ N : ℝ, 0 < N →
        let g := fun ξ : ℝ => χ (ξ / N) * cylindricalWindowPropagator R e scale s t (2 * Real.pi * ξ)
        Integrable (𝓕⁻ g) ∧ (∫ x : ℝ, ‖𝓕⁻ g x‖) ≤ C * annularTimeWeight c N (t - s) := by
  obtain ⟨C₀, hC₀, hKernel⟩ := cutoff_inverseFourier_L1 χ hχc hχs
  obtain ⟨C₁, hC₁, c, hc, hProp⟩ := cylindricalWindowPropagator_annular_bound hK hlo hhi
  let C := C₀ * (2 * Real.pi * C₁)
  let c' := Real.pi * c
  have hC : 0 < C := by dsimp only [C]; positivity
  have hc' : 0 < c' := mul_pos Real.pi_pos hc
  refine ⟨C, hC, c', hc', ?_⟩
  intro R e scale s t hst hLength
  dsimp only
  intro hR he hDilation hParams N hN
  let μ := volume.restrict (Ioc s t)
  let p := cylindricalWindowPropagator R e scale s t
  let Kₙ := 2 * Real.pi * N
  let P := Real.pi * N
  let F (x : ℝ) := p (Kₙ * x)
  have hKₙ : 0 < Kₙ := by dsimp only [Kₙ]; positivity
  have hP : 0 < P := mul_pos Real.pi_pos hN
  have hKₙP : Kₙ = 2 * P := by dsimp only [Kₙ, P]; ring
  have hpEq : p = timeMultiplier μ (fun r => dilatedSymbol (R r) (e r) (scale r)) := by
    funext k
    simp only [p, cylindricalWindowPropagator, timeMultiplier, integratedSymbol, μ,
      intervalIntegral.integral_of_le hst]
  have hp : ContDiff ℝ ∞ p := by
    rw [hpEq]
    exact contDiff_timeMultiplier_dilatedSymbol hlo hR he hDilation
      (hParams.mono fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩) _
  have hF : ContDiff ℝ ∞ F := hp.comp (contDiff_const.mul contDiff_id)
  have hπ : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  let W := annularTimeWeight c' N (t - s)
  have hW : 0 ≤ W := by
    have ht₀ : 0 ≤ t - s := sub_nonneg.mpr hst
    unfold W annularTimeWeight
    positivity
  have hWeight : annularTimeWeight c P (t - s) ≤ Real.pi * W := by
    have hExp : c * P = c' * N := by dsimp only [P, c']; ring
    have hFirst : 1 + P * (t - s) ≤ Real.pi * (1 + N * (t - s)) := by
      dsimp only [P]
      nlinarith only [hπ]
    unfold W annularTimeWeight
    rw [hExp, ← mul_assoc Real.pi (1 + N * (t - s))]
    exact mul_le_mul_of_nonneg_right hFirst (Real.exp_nonneg _)
  have hB (x : ℝ) (hx : 1 / 2 ≤ |x|) :
      ‖F x‖ ≤ (2 * Real.pi * C₁) * W ∧
      ‖deriv F x‖ ≤ (2 * Real.pi * C₁) * W := by
    have hxN : P ≤ |Kₙ * x| := by
      rw [abs_mul, abs_of_pos hKₙ]
      calc
        P = Kₙ * (1 / 2) := by rw [hKₙP]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hx hKₙ.le
    have ha := hProp hst hLength hR he hDilation hParams (Kₙ * x) P hP.le hxN
    have hv : ‖F x‖ ≤ C₁ * (Real.pi * W) :=
      ((le_add_of_nonneg_right (mul_nonneg hP.le (norm_nonneg _))).trans ha).trans
        (mul_le_mul_of_nonneg_left hWeight hC₁.le)
    constructor
    · refine hv.trans ?_
      nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le hC₁.le) hW]
    · have hKin : HasDerivAt (fun y : ℝ => Kₙ * y) Kₙ x := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul Kₙ
      have hD : deriv F x = Kₙ • deriv p (Kₙ * x) :=
        (((hp.differentiable (by simp) (Kₙ * x)).hasDerivAt).scomp x hKin).deriv
      have hd₀ : P * ‖deriv p (Kₙ * x)‖ ≤ C₁ * (Real.pi * W) :=
        ((le_add_of_nonneg_left (norm_nonneg _)).trans ha).trans
          (mul_le_mul_of_nonneg_left hWeight hC₁.le)
      calc
        ‖deriv F x‖ = 2 * (P * ‖deriv p (Kₙ * x)‖) := by
          rw [hD, norm_smul, Real.norm_of_nonneg hKₙ.le, hKₙP]
          ring
        _ ≤ 2 * (C₁ * (Real.pi * W)) := mul_le_mul_of_nonneg_left hd₀ (by norm_num)
        _ = (2 * Real.pi * C₁) * W := by ring
  have hM : 0 ≤ (2 * Real.pi * C₁) * W := by positivity
  obtain ⟨hI, hNorm⟩ := hKernel hM hF (fun x hx _ => hB x hx)
  let g (ξ : ℝ) := χ (ξ / N) * p (2 * Real.pi * ξ)
  have hg : g = fun ξ => (fun x => χ x * F x) (N⁻¹ * ξ) := by
    funext ξ
    have hFreq : Kₙ * (N⁻¹ * ξ) = 2 * Real.pi * ξ := by
      dsimp only [Kₙ]
      field_simp [hN.ne']
    simp only [g, F, hFreq, div_eq_inv_mul]
  change Integrable (𝓕⁻ g) ∧ (∫ x : ℝ, ‖𝓕⁻ g x‖) ≤ C * W
  rw [hg]
  refine ⟨(integrable_inverseFourier_dilate_iff _ (inv_pos.mpr hN)).2 hI, ?_⟩
  calc
    _ = ∫ x : ℝ, ‖𝓕⁻ (fun y => χ y * F y) x‖ :=
      integral_norm_inverseFourier_dilate (fun y => χ y * F y) (inv_pos.mpr hN)
    _ ≤ C * W := hNorm.trans_eq (by dsimp only [C]; ring)

/-- A fixed compact cutoff at low frequency gives a uniformly bounded inverse kernel. -/
theorem cylindricalWindow_lowCutoffKernel_L1 {K lo hi b : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (χ : 𝓢(ℝ, ℂ))
    (hχc : HasCompactSupport (χ : ℝ → ℂ))
    (hχs : tsupport (χ : ℝ → ℂ) ⊆ Icc (-b) b) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      let μ := volume.restrict (Ioc s t)
      AEMeasurable R μ → AEMeasurable e μ → AEMeasurable scale μ →
      (∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      let g := fun ξ : ℝ => χ ξ *
        cylindricalWindowPropagator R e scale s t (2 * Real.pi * ξ)
      Integrable (𝓕⁻ g) ∧ (∫ x : ℝ, ‖𝓕⁻ g x‖) ≤ C := by
  have hχs' : tsupport (χ : ℝ → ℂ) ⊆ {x | 0 ≤ |x| ∧ |x| ≤ b} :=
    fun _ hx => ⟨abs_nonneg _, abs_le.mpr (hχs hx)⟩
  obtain ⟨C₀, hC₀, hKernel⟩ := cutoff_inverseFourier_L1 χ hχc hχs'
  obtain ⟨A, hA, c, hc, D, hD, hBound⟩ := uniform_dilatedSymbol_bounds hK hlo hhi
  let M := Real.exp A * max 1 (2 * Real.pi * D)
  have hM : 0 < M := mul_pos (Real.exp_pos _) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨C₀ * M, mul_pos hC₀ hM, ?_⟩
  intro R e scale s t hst hLength
  dsimp only
  intro hR he hDilation hParams
  let μ := volume.restrict (Ioc s t)
  let a (r k : ℝ) := dilatedSymbol (R r) (e r) (scale r) k
  let a' (r k : ℝ) := dilatedSymbolDerivative (R r) (e r) (scale r) k
  let p := timeMultiplier μ a
  let F (ξ : ℝ) := p (2 * Real.pi * ξ)
  have hLen : μ.real univ = t - s := by
    dsimp only [μ]
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hst]
  have hpEq : cylindricalWindowPropagator R e scale s t = p := by
    funext k
    simp only [p, cylindricalWindowPropagator, timeMultiplier, integratedSymbol, μ, a,
      intervalIntegral.integral_of_le hst]
  have hp : ContDiff ℝ ∞ p := contDiff_timeMultiplier_dilatedSymbol hlo hR he hDilation
    (hParams.mono fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩) _
  have hScale : ContDiff ℝ ∞ (fun ξ : ℝ => 2 * Real.pi * ξ) := by fun_prop
  have hF : ContDiff ℝ ∞ F := hp.comp hScale
  have hb (k : ℝ) : ∃ B, ∀ᵐ r ∂μ, ‖a r k‖ ≤ B :=
    ⟨A * (1 + |k|), hParams.mono fun r hr => (hBound _ hr.1 _ hr.2.1 _ hr.2.2 k).1⟩
  have hd : ∀ᵐ r ∂μ, ∀ k, ‖a' r k‖ ≤ D :=
    hParams.mono fun r hr k => (hBound _ hr.1 _ hr.2.1 _ hr.2.2 k).2.2
  have hPoint (ξ : ℝ) : ‖F ξ‖ ≤ M ∧ ‖deriv F ξ‖ ≤ M := by
    let k := 2 * Real.pi * ξ
    obtain ⟨hInt, hDeriv⟩ := integratedSymbol_hasDerivAt
      (fun k => (aemeasurable_dilatedSymbol hR he hDilation k).aestronglyMeasurable)
      hb (fun k => (aemeasurable_dilatedSymbolDerivative hR he hDilation k).aestronglyMeasurable)
      (Eventually.of_forall fun r k => hasDerivAt_dilatedSymbol (R r) (e r) (scale r) k) hd k
    have hRe : ∀ᵐ r ∂μ, (a r k).re ≤ A - c * |k| :=
      hParams.mono fun r hr => (hBound _ hr.1 _ hr.2.1 _ hr.2.2 k).2.1
    have hP : ‖p k‖ ≤ Real.exp A := by
      simpa only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] using
        norm_timeMultiplier_le hA.le hc.le (abs_nonneg k) (hLen.trans_le hLength) hInt hRe
    have hJ : ‖∫ r, a' r k ∂μ‖ ≤ D :=
      (norm_integral_le_of_norm_le_const (hd.mono fun _ hr => hr k)).trans
        (mul_le_of_le_one_right hD.le (hLen.trans_le hLength))
    have hScale' : HasDerivAt (fun x : ℝ => (2 * Real.pi) * x) (2 * Real.pi) ξ :=
      hasDerivAt_const_mul _
    have hDerv : deriv F ξ = (2 * Real.pi) • (p k * ∫ r, a' r k ∂μ) :=
      (hDeriv.cexp.scomp ξ hScale').deriv
    constructor
    · exact hP.trans (le_mul_of_one_le_right (Real.exp_nonneg _) (le_max_left _ _))
    · rw [hDerv, norm_smul, Real.norm_of_nonneg (by positivity), norm_mul]
      calc
        _ ≤ (2 * Real.pi) * (Real.exp A * D) := mul_le_mul_of_nonneg_left
          (mul_le_mul hP hJ (norm_nonneg _) (Real.exp_nonneg _)) (by positivity)
        _ = Real.exp A * (2 * Real.pi * D) := by ring
        _ ≤ M := mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_nonneg _)
  rw [hpEq]
  exact hKernel hM.le hF fun x _ _ => hPoint x

/-- The enlarged low-frequency kernel of the actual window propagator. -/
def cylindricalWindowLowKernel (R e scale : ℝ → ℝ) (s t : ℝ) : ℝ → ℂ :=
  𝓕⁻ (fun ξ : ℝ => lineEnlargedLowCutoff ξ *
    cylindricalWindowPropagator R e scale s t (2 * Real.pi * ξ))

/-- The physical low-frequency kernel stays uniformly bounded on the backward window. -/
theorem cylindricalWindow_lowKernel_L1 {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      let μ := volume.restrict (Ioc s t)
      AEMeasurable R μ → AEMeasurable e μ → AEMeasurable scale μ →
      (∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      Integrable (cylindricalWindowLowKernel R e scale s t) ∧
        (∫ x : ℝ, ‖cylindricalWindowLowKernel R e scale s t x‖) ≤ C :=
  cylindricalWindow_lowCutoffKernel_L1 hK hlo hhi lineEnlargedLowCutoff
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) lineEnlargedLowCutoff_support)
    lineEnlargedLowCutoff_support

/-- The enlarged kernel on the line for the actual window propagator. -/
def cylindricalWindowHighKernel (R e scale : ℝ → ℝ) (s t N : ℝ) : ℝ → ℂ :=
  𝓕⁻ (fun ξ : ℝ => (enlarged (ξ / N) : ℂ) *
    cylindricalWindowPropagator R e scale s t (2 * Real.pi * ξ))

/-- Lemma C.5's kernel inequality on the manuscript's actual high-frequency cutoff. -/
theorem cylindricalWindowHighKernel_bound {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ C > 0, ∃ c > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      let μ := volume.restrict (Ioc s t)
      AEMeasurable R μ → AEMeasurable e μ → AEMeasurable scale μ →
      (∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ N : ℝ, 0 < N → Integrable (cylindricalWindowHighKernel R e scale s t N) ∧
        (∫ x : ℝ, ‖cylindricalWindowHighKernel R e scale s t N x‖) ≤
          C * annularTimeWeight c N (t - s) := by
  let χ := lineEnlargedHighCutoff 1 one_pos
  have hχs := lineEnlargedHighCutoff_support
  have hχc : HasCompactSupport (χ : ℝ → ℂ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (fun _ hx => abs_le.mp (hχs hx).2)
  obtain ⟨C, hC, c, hc, hKernel⟩ := cylindricalWindow_annularKernel_L1 hK hlo hhi χ hχc hχs
  refine ⟨C, hC, c, hc, ?_⟩
  intro R e scale s t hst hLength
  dsimp only
  intro hR he hDilation hParams N hN
  have hχ (ξ : ℝ) : χ (ξ / N) = (enlarged (ξ / N) : ℂ) := by
    change (enlarged ((ξ / N) / 1) : ℂ) = _
    rw [div_one]
  simpa only [cylindricalWindowHighKernel, hχ] using hKernel hst hLength hR he hDilation hParams N hN

/-- The annular envelope has a uniform bound over all nonnegative time lags. -/
theorem annularTimeWeight_le_uniform {c N u : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (hu : 0 ≤ u) :
    annularTimeWeight c N u ≤ 1 + 1 / c := by
  let z := c * N * u
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg hc.le hN) hu
  have hE : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr hz)
  have hzE : z * Real.exp (-z) ≤ 1 := by
    calc
      _ ≤ Real.exp z * Real.exp (-z) := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp z)) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change (1 + N * u) * Real.exp (-z) ≤ _
  have hEq : N * u = (1 / c) * z := by
    dsimp only [z]
    field_simp [hc.ne']
  rw [hEq, add_mul, one_mul, mul_assoc]
  exact add_le_add hE (mul_le_of_le_one_right (by positivity) hzE)

/-- The multiplier preserves a spatial high-block bound over the full window. -/
theorem cylindricalWindowHighConvolution_le {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      let μ := volume.restrict (Ioc s t)
      AEMeasurable R μ → AEMeasurable e μ → AEMeasurable scale μ →
      (∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {f : ℝ → ℂ}, MemLp f ∞ volume → ∀ N : ℝ, 0 < N → ∀ x : ℝ,
        ‖convolve (cylindricalWindowHighKernel R e scale s t N) f x‖ ≤ C * lpNorm f ∞ volume := by
  obtain ⟨B, hB, c, hc, hKernel⟩ := cylindricalWindowHighKernel_bound hK hlo hhi
  refine ⟨B * (1 + 1 / c), by positivity, ?_⟩
  intro R e scale s t hst hLength
  dsimp only
  intro hR he hDilation hParams f hf N hN x
  obtain ⟨hI, hNorm⟩ := hKernel hst hLength hR he hDilation hParams N hN
  have hWeight := annularTimeWeight_le_uniform hc hN.le (sub_nonneg.mpr hst)
  exact (convolution_exists_and_point_bound hI hf x).2.trans
    (mul_le_mul_of_nonneg_right (hNorm.trans (mul_le_mul_of_nonneg_left hWeight hB.le)) lpNorm_nonneg)

/-- The inverse frequency gain for a forcing already localized to a high block. -/
theorem weighted_cylindricalWindowHighDuhamel_le {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {F : ℝ → ℝ → ℂ} {N σ A : ℝ}, 0 < N → 0 ≤ A →
      (∀ r ∈ Ioc s t, MemLp (F r) ∞ volume ∧ N ^ σ * lpNorm (F r) ∞ volume ≤ A) →
      ∀ x : ℝ, N ^ (σ + 1) *
        ‖∫ r in s..t, convolve (cylindricalWindowHighKernel R e scale r t N) (F r) x‖ ≤ C * A := by
  obtain ⟨B, hB, c, hc, hKernel⟩ := cylindricalWindowHighKernel_bound hK hlo hhi
  have hC : 0 < B * (1 / c + 1 / c ^ 2) := by positivity
  refine ⟨B * (1 / c + 1 / c ^ 2), hC, ?_⟩
  intro R e scale s t hst hLength hR he hDilation hParams F N σ A hN hA hF x
  have hPoint : ∀ r ∈ Ioc s t, N ^ σ *
      ‖convolve (cylindricalWindowHighKernel R e scale r t N) (F r) x‖ ≤
        (B * A) * annularTimeWeight c N (t - r) := by
    intro r hr
    have hWindow : ∀ᵐ q ∂volume.restrict (Ioc r t),
        R q ∈ Icc (1 / 2 : ℝ) 2 ∧ |e q| ≤ K ∧ scale q ∈ Icc lo hi :=
      (ae_restrict_mem measurableSet_Ioc).mono fun q hq =>
        hParams q ⟨hr.1.le.trans hq.1.le, hq.2⟩
    obtain ⟨hI, hNorm⟩ := hKernel hr.2 (by linarith only [hr.1, hLength])
      hR.aemeasurable he.aemeasurable hDilation.aemeasurable hWindow N hN
    obtain ⟨hF_mem, hF_norm⟩ := hF r hr
    have hW : 0 ≤ annularTimeWeight c N (t - r) := by
      have hdt := sub_nonneg.mpr hr.2
      unfold annularTimeWeight
      positivity
    calc
      _ ≤ N ^ σ * ((∫ y, ‖cylindricalWindowHighKernel R e scale r t N y‖) * lpNorm (F r) ∞ volume) :=
        mul_le_mul_of_nonneg_left (convolution_exists_and_point_bound hI hF_mem x).2
          (Real.rpow_nonneg hN.le _)
      _ = (∫ y, ‖cylindricalWindowHighKernel R e scale r t N y‖) * (N ^ σ * lpNorm (F r) ∞ volume) := by ring
      _ ≤ (B * annularTimeWeight c N (t - r)) * A :=
        mul_le_mul hNorm hF_norm (mul_nonneg (Real.rpow_nonneg hN.le _) lpNorm_nonneg)
          (mul_nonneg hB.le hW)
      _ = _ := by ring
  exact (weighted_annularTimeConvolution_le hc hN (mul_nonneg hB.le hA) hst
    (Eventually.of_forall hPoint)).trans_eq (by ring)

end

end DropFormation.Manuscript.AppC.Lemma05CylinderKernel
