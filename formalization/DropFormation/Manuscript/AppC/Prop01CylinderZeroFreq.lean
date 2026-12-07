import DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
import DropFormation.Manuscript.AppC.Lemma04RealMultiplier
import DropFormation.Manuscript.AppD.Lemma01FrequencyTestInjective
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Zero-frequency removal for cylinder multiplier identification

If two real profiles `f ∈ C ∩ L^∞ ∩ L²(ℝ)` and `g ∈ C_c(ℝ)` agree in the
`cylinderAngularSymbol 1 e` Fourier multiplier pairing against all Schwartz tests
compactly supported in `(0, ∞)`, then the identity automatically extends to
negative frequencies (by Hermitian symmetry and conjugation), crosses `0` (by
cutting off a `2δ`-neighborhood of the origin using `f ∈ L²` and Plancherel on
the left-hand side and `g ∈ L¹` plus continuity of the symbol at `0` on the
right-hand side), and holds on all `𝓢(ℝ, ℂ)` by density.
-/

set_option autoImplicit false

open MeasureTheory Set Filter FourierTransform SchwartzMap TemperedDistribution
open scoped BigOperators ComplexConjugate ContDiff ENNReal Real Topology

namespace DropFormation.Manuscript.AppC.Prop01CylinderZeroFreq

open Lemma04AngularKernelBounds (cylinderAngularSymbol cylinderAngularSymbol_temperate)
open Lemma04DyadicMultiplier (lineMultiplier)
open Lemma04HolderInput (realProfileLInf realProfileLInf_ae)
open Lemma04RealMultiplier (cylinderWeighted_unweighted_hermitian hermitian_mul_argument)
open AppD.Lemma01FrequencyTestInjective (dense_compactSupport_schwartz)

noncomputable section

section ReflectionAndPlancherel

private def conjReflectTest (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)) φ).postcompCLM
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp]
private lemma conjReflectTest_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    conjReflectTest φ x = conj (φ (-x)) := rfl

private lemma fourier_conjReflectTest (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕 (conjReflectTest φ : ℝ → ℂ)) x = conj ((𝓕 (φ : ℝ → ℂ)) x) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  conv_rhs => rw [← integral_conj]
  let F : ℝ → ℂ := fun u : ℝ =>
    Complex.exp (↑(-2 * Real.pi * inner ℝ u x) * Complex.I) • conj (φ (-u))
  have hswap : (fun v : ℝ => starRingEnd ℂ
      (Complex.exp (↑(-2 * Real.pi * inner ℝ v x) * Complex.I) • φ v)) =
      fun v : ℝ => F (-v) := by
    ext v
    dsimp only [F]
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_left,
      Complex.conj_ofReal, Complex.conj_I, neg_neg]
    congr 2
    push_cast
    ring
  rw [integral_congr_ae (ae_of_all _ fun v => congrFun hswap v)]
  rw [integral_neg_eq_self F]
  rfl

private lemma conjReflectTest_mul {m : ℝ → ℂ} (hm : m.HasTemperateGrowth)
    (hSymm : ∀ ξ : ℝ, conj (m (-ξ)) = m ξ) (φ : 𝓢(ℝ, ℂ)) :
    conjReflectTest (SchwartzMap.smulLeftCLM ℂ m φ) =
      SchwartzMap.smulLeftCLM ℂ m (conjReflectTest φ) := by
  ext ξ
  simp [conjReflectTest_apply, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, hSymm ξ]

private lemma tsupport_conjReflectTest_subset {a b : ℝ} (φ : 𝓢(ℝ, ℂ))
    (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo (-b) (-a)) :
    tsupport (conjReflectTest φ : ℝ → ℂ) ⊆ Ioo a b := by
  let K : Set ℝ := Neg.neg ⁻¹' tsupport (φ : ℝ → ℂ)
  have hKClosed : IsClosed K := (isClosed_tsupport (φ : ℝ → ℂ)).preimage continuous_neg
  have hSub : Function.support (conjReflectTest φ : ℝ → ℂ) ⊆ K := by
    intro x hx
    simp only [Function.mem_support, ne_eq, conjReflectTest_apply, map_eq_zero] at hx
    exact subset_tsupport (φ : ℝ → ℂ) hx
  refine (closure_minimal hSub hKClosed).trans ?_
  intro x hx
  have hNeg : -x ∈ Ioo (-b) (-a) := hSupp hx
  exact ⟨by linarith [hNeg.2], by linarith [hNeg.1]⟩

private lemma cylinderAngularSymbol_one_temperate (e : ℝ) :
    (cylinderAngularSymbol 1 e).HasTemperateGrowth :=
  cylinderAngularSymbol_temperate (abs_nonneg e) (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 2) le_rfl

private lemma cylinderAngularSymbol_one_hermitian (e : ℝ) :
    ∀ ξ : ℝ, conj (cylinderAngularSymbol 1 e (-ξ)) = cylinderAngularSymbol 1 e ξ :=
  hermitian_mul_argument (cylinderWeighted_unweighted_hermitian one_ne_zero) (2 * Real.pi)

private lemma negFreq_test_eq
    (e : ℝ) {f g : ℝ → ℝ}
    (hPos : ∀ (a b : ℝ), 0 < a → a ≤ b → ∀ φ : SchwartzMap ℝ ℂ,
      tsupport (φ : ℝ → ℂ) ⊆ Ioo a b →
        (∫ z : ℝ, (f z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) =
          ∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (φ : SchwartzMap ℝ ℂ) (hSupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo (-b) (-a)) :
    (∫ z : ℝ, (f z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) =
      ∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z := by
  have hm := cylinderAngularSymbol_one_temperate e
  have hSymm := cylinderAngularSymbol_one_hermitian e
  have hRef := hPos a b ha hab (conjReflectTest φ) (tsupport_conjReflectTest_subset φ hSupp)
  have hMulEq : (fun ξ : ℝ => cylinderAngularSymbol 1 e ξ * (conjReflectTest φ) ξ) =
      (conjReflectTest (SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) φ) : ℝ → ℂ) := by
    rw [conjReflectTest_mul hm hSymm φ]
    ext ξ
    simp [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  rw [hMulEq] at hRef
  have hConj := congrArg (starRingEnd ℂ) hRef
  rw [← integral_conj, ← integral_conj] at hConj
  have hL : (fun z : ℝ => starRingEnd ℂ ((f z : ℂ) * (𝓕 (conjReflectTest φ : ℝ → ℂ)) z)) =
      fun z : ℝ => (f z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z := by
    ext z
    simp [fourier_conjReflectTest, Complex.conj_ofReal]
  have hSymMul : (conjReflectTest (SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) φ) : ℝ → ℂ) =
      fun ξ => conj ((cylinderAngularSymbol 1 e (-ξ)) * φ (-ξ)) := by
    ext ξ
    simp [conjReflectTest_apply, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  have hArgEq : (SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) φ : ℝ → ℂ) =
      fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ := by
    ext ξ
    simp [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  have hR : (fun z : ℝ => starRingEnd ℂ ((g z : ℂ) *
      (𝓕 (conjReflectTest (SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) φ) : ℝ → ℂ)) z)) =
      fun z : ℝ => (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z := by
    ext z
    simp only [map_mul, Complex.conj_ofReal, fourier_conjReflectTest, Complex.conj_conj, hArgEq]
  simpa only [hL, hR] using hConj

private lemma schwartz_plancherel_sq (ψ : SchwartzMap ℝ ℂ) :
    (∫ z : ℝ, ‖(𝓕 (ψ : ℝ → ℂ)) z‖ ^ 2) = ∫ ξ : ℝ, ‖ψ ξ‖ ^ 2 := by
  have hNormSq (q : SchwartzMap ℝ ℂ) : (∫ x : ℝ, ‖q x‖ ^ 2) = ‖q.toLp 2‖ ^ 2 := by
    have h : ‖q.toLp 2‖ = Real.sqrt (∫ x : ℝ, ‖q x‖ ^ 2) := by
      rw [Real.sqrt_eq_rpow]
      simpa [Real.rpow_natCast, one_div] using
        (SchwartzMap.norm_toLp' (f := q) (p := 2) (μ := volume) (by norm_num) (by simp))
    rw [h, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hCoe : (fun z : ℝ => ‖(𝓕 (ψ : ℝ → ℂ)) z‖ ^ 2) = fun z : ℝ => ‖(𝓕 ψ) z‖ ^ 2 := by
    ext z
    rw [SchwartzMap.fourier_coe]
  rw [hCoe, hNormSq (𝓕 ψ), SchwartzMap.norm_fourier_toL2_eq ψ, ← hNormSq ψ]

end ReflectionAndPlancherel

section FrequencySplitting

private def zeroBump (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : ℝ) :=
  ⟨δ, 2 * δ, hδ, by linarith⟩

private lemma zeroBump_one {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : |x| ≤ δ) :
    (zeroBump δ hδ : ℝ → ℝ) x = 1 :=
  (zeroBump δ hδ).one_of_mem_closedBall (by
    simpa [zeroBump, Metric.mem_closedBall, Real.dist_eq, sub_zero] using hx)

private lemma zeroBump_zero {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 2 * δ ≤ |x|) :
    (zeroBump δ hδ : ℝ → ℝ) x = 0 :=
  (zeroBump δ hδ).zero_of_le_dist (by
    simpa [zeroBump, Real.dist_eq, sub_zero] using hx)

private noncomputable def zeroFreqCut (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ) :
    SchwartzMap ℝ ℂ :=
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ => ((zeroBump δ hδ : ℝ → ℝ) ξ : ℂ) * φ ξ) :=
    (Complex.ofRealCLM.contDiff.comp ((zeroBump δ hδ).contDiff (n := ⊤))).mul
      (φ.smooth (⊤ : ℕ∞))
  have hSupp : HasCompactSupport (fun ξ : ℝ => ((zeroBump δ hδ : ℝ → ℝ) ξ : ℂ) * φ ξ) :=
    ((zeroBump δ hδ).hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  hSupp.toSchwartzMap hSmooth

@[simp]
private lemma zeroFreqCut_apply (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    zeroFreqCut φ hδ ξ = ((zeroBump δ hδ : ℝ → ℝ) ξ : ℂ) * φ ξ := rfl

private noncomputable def posFreqCut (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hφSupp : HasCompactSupport (φ : ℝ → ℂ)) : SchwartzMap ℝ ℂ :=
  let g : ℝ → ℂ := fun ξ => if 0 < ξ then (1 - ((zeroBump δ hδ : ℝ → ℝ) ξ : ℂ)) * φ ξ else 0
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    refine contDiff_iff_contDiffAt.2 fun ξ => ?_
    rcases lt_or_ge 0 ξ with hpos | hle
    · have hEq : g =ᶠ[𝓝 ξ] fun t => (1 - ((zeroBump δ hδ : ℝ → ℝ) t : ℂ)) * φ t := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with t ht
        dsimp only [g]
        simp [mem_Ioi.mp ht]
      have hBase : ContDiff ℝ (⊤ : ℕ∞)
          (fun t : ℝ => (1 - ((zeroBump δ hδ : ℝ → ℝ) t : ℂ)) * φ t) :=
        (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp ((zeroBump δ hδ).contDiff (n := ⊤)))).mul
          (φ.smooth (⊤ : ℕ∞))
      exact hBase.contDiffAt.congr_of_eventuallyEq hEq
    · have hlt : ξ < δ := lt_of_le_of_lt hle hδ
      have hEq : g =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
        have ht' : t < δ := mem_Iio.mp ht
        dsimp only [g]
        by_cases htpos : 0 < t
        · have habs : |t| ≤ δ := by
            rw [abs_of_pos htpos]
            exact ht'.le
          simp [htpos, zeroBump_one hδ habs]
        · simp [htpos]
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  have hSupp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hφSupp.isCompact fun ξ hξ => ?_
    rw [Function.mem_support] at hξ
    dsimp only [g] at hξ
    by_cases hpos : 0 < ξ
    · simp only [hpos, ↓reduceIte] at hξ
      exact subset_tsupport (φ : ℝ → ℂ) (right_ne_zero_of_mul hξ)
    · simp only [hpos, ↓reduceIte] at hξ
      exact False.elim (hξ rfl)
  hSupp.toSchwartzMap hSmooth

@[simp]
private lemma posFreqCut_apply (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hφSupp : HasCompactSupport (φ : ℝ → ℂ)) (ξ : ℝ) :
    posFreqCut φ hδ hφSupp ξ =
      if 0 < ξ then (1 - ((zeroBump δ hδ : ℝ → ℝ) ξ : ℂ)) * φ ξ else 0 := rfl

private noncomputable def negFreqCut (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hφSupp : HasCompactSupport (φ : ℝ → ℂ)) : SchwartzMap ℝ ℂ :=
  let g : ℝ → ℂ := fun ξ => if ξ < 0 then (1 - ((zeroBump δ hδ : ℝ → ℝ) ξ : ℂ)) * φ ξ else 0
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    refine contDiff_iff_contDiffAt.2 fun ξ => ?_
    rcases lt_or_ge ξ 0 with hneg | hge
    · have hEq : g =ᶠ[𝓝 ξ] fun t => (1 - ((zeroBump δ hδ : ℝ → ℝ) t : ℂ)) * φ t := by
        filter_upwards [isOpen_Iio.mem_nhds hneg] with t ht
        dsimp only [g]
        simp [mem_Iio.mp ht]
      have hBase : ContDiff ℝ (⊤ : ℕ∞)
          (fun t : ℝ => (1 - ((zeroBump δ hδ : ℝ → ℝ) t : ℂ)) * φ t) :=
        (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp ((zeroBump δ hδ).contDiff (n := ⊤)))).mul
          (φ.smooth (⊤ : ℕ∞))
      exact hBase.contDiffAt.congr_of_eventuallyEq hEq
    · have hgt : -δ < ξ := lt_of_lt_of_le (neg_lt_zero.mpr hδ) hge
      have hEq : g =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
        have ht' : -δ < t := mem_Ioi.mp ht
        dsimp only [g]
        by_cases htneg : t < 0
        · have habs : |t| ≤ δ := by
            rw [abs_of_neg htneg]
            linarith
          simp [htneg, zeroBump_one hδ habs]
        · simp [htneg]
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  have hSupp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hφSupp.isCompact fun ξ hξ => ?_
    rw [Function.mem_support] at hξ
    dsimp only [g] at hξ
    by_cases hneg : ξ < 0
    · simp only [hneg, ↓reduceIte] at hξ
      exact subset_tsupport (φ : ℝ → ℂ) (right_ne_zero_of_mul hξ)
    · simp only [hneg, ↓reduceIte] at hξ
      exact False.elim (hξ rfl)
  hSupp.toSchwartzMap hSmooth

@[simp]
private lemma negFreqCut_apply (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hφSupp : HasCompactSupport (φ : ℝ → ℂ)) (ξ : ℝ) :
    negFreqCut φ hδ hφSupp ξ =
      if ξ < 0 then (1 - ((zeroBump δ hδ : ℝ → ℝ) ξ : ℂ)) * φ ξ else 0 := rfl

private lemma freq_split_add (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hφSupp : HasCompactSupport (φ : ℝ → ℂ)) :
    φ = zeroFreqCut φ hδ + posFreqCut φ hδ hφSupp + negFreqCut φ hδ hφSupp := by
  ext ξ
  simp only [add_apply, zeroFreqCut_apply, posFreqCut_apply, negFreqCut_apply]
  rcases lt_trichotomy ξ 0 with hneg | rfl | hpos
  · simp [not_lt.mpr hneg.le, hneg]
    ring
  · have hb0 : (zeroBump δ hδ : ℝ → ℝ) 0 = 1 := zeroBump_one hδ (by simpa using hδ.le)
    simp [hb0]
  · simp [hpos, not_lt.mpr hpos.le]
    ring

private lemma tsupport_posFreqCut_subset (φ : SchwartzMap ℝ ℂ) {δ M : ℝ}
    (hδ : 0 < δ) (hφSupp : HasCompactSupport (φ : ℝ → ℂ))
    (hφBound : tsupport (φ : ℝ → ℂ) ⊆ Icc (-M) M) :
    tsupport ((posFreqCut φ hδ hφSupp : SchwartzMap ℝ ℂ) : ℝ → ℂ) ⊆ Ioo (δ / 2) (M + 1) := by
  let K : Set ℝ := Ici δ ∩ Icc (-M) M
  have hKClosed : IsClosed K := isClosed_Ici.inter isClosed_Icc
  have hSub : Function.support ((posFreqCut φ hδ hφSupp : SchwartzMap ℝ ℂ) : ℝ → ℂ) ⊆ K := by
    intro ξ hξ
    rw [Function.mem_support] at hξ
    rw [posFreqCut_apply] at hξ
    by_cases hpos : 0 < ξ
    · simp only [hpos, ↓reduceIte] at hξ
      have hNe : (zeroBump δ hδ : ℝ → ℝ) ξ ≠ 1 := by
        intro hb
        apply hξ
        simp [hb]
      have hGe : δ ≤ ξ := by
        by_contra hlt
        push Not at hlt
        exact hNe (zeroBump_one hδ (by rw [abs_of_pos hpos]; exact hlt.le))
      have hMem : ξ ∈ Icc (-M) M := hφBound (subset_tsupport (φ : ℝ → ℂ) (right_ne_zero_of_mul hξ))
      exact ⟨hGe, hMem⟩
    · simp only [hpos, ↓reduceIte] at hξ
      exact False.elim (hξ rfl)
  refine (closure_minimal hSub hKClosed).trans ?_
  intro ξ hξ
  have hGe : δ ≤ ξ := hξ.1
  have hLe : ξ ≤ M := hξ.2.2
  exact ⟨by linarith, by linarith⟩

private lemma tsupport_negFreqCut_subset (φ : SchwartzMap ℝ ℂ) {δ M : ℝ}
    (hδ : 0 < δ) (hφSupp : HasCompactSupport (φ : ℝ → ℂ))
    (hφBound : tsupport (φ : ℝ → ℂ) ⊆ Icc (-M) M) :
    tsupport ((negFreqCut φ hδ hφSupp : SchwartzMap ℝ ℂ) : ℝ → ℂ) ⊆ Ioo (-(M + 1)) (-(δ / 2)) := by
  let K : Set ℝ := Iic (-δ) ∩ Icc (-M) M
  have hKClosed : IsClosed K := isClosed_Iic.inter isClosed_Icc
  have hSub : Function.support ((negFreqCut φ hδ hφSupp : SchwartzMap ℝ ℂ) : ℝ → ℂ) ⊆ K := by
    intro ξ hξ
    rw [Function.mem_support] at hξ
    rw [negFreqCut_apply] at hξ
    by_cases hneg : ξ < 0
    · simp only [hneg, ↓reduceIte] at hξ
      have hNe : (zeroBump δ hδ : ℝ → ℝ) ξ ≠ 1 := by
        intro hb
        apply hξ
        simp [hb]
      have hLe : ξ ≤ -δ := by
        by_contra hgt
        push Not at hgt
        exact hNe (zeroBump_one hδ (by rw [abs_of_neg hneg]; linarith))
      have hMem : ξ ∈ Icc (-M) M := hφBound (subset_tsupport (φ : ℝ → ℂ) (right_ne_zero_of_mul hξ))
      exact ⟨hLe, hMem⟩
    · simp only [hneg, ↓reduceIte] at hξ
      exact False.elim (hξ rfl)
  refine (closure_minimal hSub hKClosed).trans ?_
  intro ξ hξ
  have hLe : ξ ≤ -δ := hξ.1
  have hGe : -M ≤ ξ := hξ.2.1
  exact ⟨by linarith, by linarith⟩

private lemma norm_zeroFreqCut_le (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (Bφ : ℝ) (hBφ : ∀ ξ : ℝ, ‖φ ξ‖ ≤ Bφ) :
    ∀ ξ : ℝ, ‖zeroFreqCut φ hδ ξ‖ ≤ Bφ := by
  intro ξ
  rw [zeroFreqCut_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zeroBump δ hδ).nonneg]
  calc
    (zeroBump δ hδ : ℝ → ℝ) ξ * ‖φ ξ‖ ≤ 1 * Bφ :=
      mul_le_mul (zeroBump δ hδ).le_one (hBφ ξ) (norm_nonneg _) zero_le_one
    _ = Bφ := one_mul Bφ

private lemma zeroFreqCut_eq_zero_of_abs {φ : SchwartzMap ℝ ℂ} {δ : ℝ} (hδ : 0 < δ)
    {ξ : ℝ} (hξ : 2 * δ ≤ |ξ|) :
    zeroFreqCut φ hδ ξ = 0 := by
  rw [zeroFreqCut_apply, zeroBump_zero hδ hξ]
  simp

end FrequencySplitting

section ZeroFrequencyLimit

private lemma memLp_ofReal {f : ℝ → ℝ} (hfL2 : MemLp f 2 volume) :
    MemLp (fun z : ℝ => (f z : ℂ)) 2 volume := by
  have hMeas : AEStronglyMeasurable (fun z : ℝ => (f z : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hfL2.aestronglyMeasurable
  have hNorm : MemLp (fun z : ℝ => ‖(f z : ℂ)‖) 2 volume := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hfL2.norm
  exact (memLp_norm_iff hMeas).mp hNorm

private lemma lhs_integrable {f : ℝ → ℝ} (hfL2 : MemLp f 2 volume) (ψ : SchwartzMap ℝ ℂ) :
    Integrable (fun z : ℝ => (f z : ℂ) * (𝓕 (ψ : ℝ → ℂ)) z) volume := by
  have hF := memLp_ofReal hfL2
  have hPsi : MemLp (fun z : ℝ => (𝓕 (ψ : ℝ → ℂ)) z) 2 volume := by
    simpa only [← SchwartzMap.fourier_coe] using (𝓕 ψ).memLp 2
  exact hF.integrable_mul hPsi

private lemma rhs_integrable (e : ℝ) {g : ℝ → ℝ} (hgCont : Continuous g)
    (hgSupp : HasCompactSupport g) (ψ : SchwartzMap ℝ ℂ) :
    Integrable (fun z : ℝ => (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * ψ ξ)) z)
      volume := by
  have hm := cylinderAngularSymbol_one_temperate e
  have hMψ : (fun ξ : ℝ => cylinderAngularSymbol 1 e ξ * ψ ξ) =
      ⇑(SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) ψ) := by
    ext ξ
    simp [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  rw [hMψ, ← SchwartzMap.fourier_coe]
  let q : SchwartzMap ℝ ℂ := 𝓕 (SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) ψ)
  have hgInt : Integrable (fun z : ℝ => (g z : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hgCont).integrable_of_hasCompactSupport
      (hgSupp.comp_left Complex.ofReal_zero)
  obtain ⟨C, _, hC⟩ := q.decay 0 0
  have hBdd : ∀ z : ℝ, ‖q z‖ ≤ C := fun z => by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, one_mul] using hC z
  simpa only [mul_comm] using hgInt.bdd_mul q.continuous.aestronglyMeasurable (ae_of_all _ hBdd)

private lemma lhs_zeroFreqCut_bound {f : ℝ → ℝ} (hfL2 : MemLp f 2 volume)
    (φ : SchwartzMap ℝ ℂ) {Bφ : ℝ} (hBφ : ∀ ξ : ℝ, ‖φ ξ‖ ≤ Bφ)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖∫ z : ℝ, (f z : ℂ) * (𝓕 (zeroFreqCut φ hδ : ℝ → ℂ)) z‖ ≤
      (∫ z : ℝ, ‖(f z : ℂ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (2 * Bφ * Real.sqrt δ) := by
  have hF2 := memLp_ofReal hfL2
  have hPsi2 : MemLp (fun z : ℝ => (𝓕 (zeroFreqCut φ hδ : ℝ → ℂ)) z) 2 volume := by
    simpa only [← SchwartzMap.fourier_coe] using (𝓕 (zeroFreqCut φ hδ)).memLp 2
  have hF2R : MemLp (fun z : ℝ => ‖(f z : ℂ)‖) (ENNReal.ofReal 2) volume := by
    simpa only [ENNReal.ofReal_ofNat] using hF2.norm
  have hPsi2R : MemLp (fun z : ℝ => ‖(𝓕 (zeroFreqCut φ hδ : ℝ → ℂ)) z‖)
      (ENNReal.ofReal 2) volume := by
    simpa only [ENNReal.ofReal_ofNat] using hPsi2.norm
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) hF2R hPsi2R
  have hBφ_nn : 0 ≤ Bφ := (norm_nonneg (φ 0)).trans (hBφ 0)
  have hL2Cut : (∫ z : ℝ, ‖(𝓕 (zeroFreqCut φ hδ : ℝ → ℂ)) z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      2 * Bφ * Real.sqrt δ := by
    have hPl : (∫ z : ℝ, ‖(𝓕 (zeroFreqCut φ hδ : ℝ → ℂ)) z‖ ^ (2 : ℝ)) =
        ∫ ξ : ℝ, ‖zeroFreqCut φ hδ ξ‖ ^ 2 := by
      simpa only [Real.rpow_two] using schwartz_plancherel_sq (zeroFreqCut φ hδ)
    have hIndInt : Integrable (Set.indicator (Icc (-2 * δ) (2 * δ)) (fun _ : ℝ => Bφ ^ 2)) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hCutInt : Integrable (fun ξ : ℝ => ‖zeroFreqCut φ hδ ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (zeroFreqCut φ hδ).continuous.aestronglyMeasurable).mp
        ((zeroFreqCut φ hδ).memLp 2)
    have hMono : (∫ ξ : ℝ, ‖zeroFreqCut φ hδ ξ‖ ^ 2) ≤
        ∫ ξ : ℝ, Set.indicator (Icc (-2 * δ) (2 * δ)) (fun _ : ℝ => Bφ ^ 2) ξ := by
      refine integral_mono hCutInt hIndInt fun ξ => ?_
      by_cases hξ : ξ ∈ Icc (-2 * δ) (2 * δ)
      · rw [Set.indicator_of_mem hξ]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_zeroFreqCut_le φ hδ Bφ hBφ ξ) 2
      · rw [Set.indicator_of_notMem hξ]
        have habs : 2 * δ ≤ |ξ| := by
          rcases not_and_or.mp hξ with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        rw [zeroFreqCut_eq_zero_of_abs hδ habs]
        simp
    have hVol : (∫ ξ : ℝ, Set.indicator (Icc (-2 * δ) (2 * δ)) (fun _ : ℝ => Bφ ^ 2) ξ) =
        (2 * Bφ) ^ 2 * δ := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
      have hsub : 2 * δ - -2 * δ = 4 * δ := by ring
      rw [hsub, max_eq_left (by positivity : 0 ≤ 4 * δ), smul_eq_mul]
      ring
    rw [hPl, ← Real.sqrt_eq_rpow]
    calc
      Real.sqrt (∫ ξ : ℝ, ‖zeroFreqCut φ hδ ξ‖ ^ 2)
          ≤ Real.sqrt ((2 * Bφ) ^ 2 * δ) := Real.sqrt_le_sqrt (hMono.trans_eq hVol)
      _ = Real.sqrt ((2 * Bφ) ^ 2) * Real.sqrt δ := Real.sqrt_mul (by positivity) δ
      _ = 2 * Bφ * Real.sqrt δ := by rw [Real.sqrt_sq (by positivity)]
  calc
    ‖∫ z : ℝ, (f z : ℂ) * (𝓕 (zeroFreqCut φ hδ : ℝ → ℂ)) z‖
        ≤ ∫ z : ℝ, ‖(f z : ℂ) * (𝓕 (zeroFreqCut φ hδ : ℝ → ℂ)) z‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ z : ℝ, ‖(f z : ℂ)‖ * ‖(𝓕 (zeroFreqCut φ hδ : ℝ → ℂ)) z‖ := by
          simp_rw [norm_mul]
    _ ≤ (∫ z : ℝ, ‖(f z : ℂ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ z : ℝ, ‖(𝓕 (zeroFreqCut φ hδ : ℝ → ℂ)) z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hCS
    _ ≤ (∫ z : ℝ, ‖(f z : ℂ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (2 * Bφ * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_left hL2Cut (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)

private lemma rhs_zeroFreqCut_bound (e : ℝ) {g : ℝ → ℝ} (hgCont : Continuous g)
    (hgSupp : HasCompactSupport g)
    (φ : SchwartzMap ℝ ℂ) {Bφ : ℝ} (hBφ : ∀ ξ : ℝ, ‖φ ξ‖ ≤ Bφ)
    {Bm : ℝ} (hBm : ∀ ξ ∈ Icc (-1 : ℝ) 1, ‖cylinderAngularSymbol 1 e ξ‖ ≤ Bm) (hBm_nn : 0 ≤ Bm)
    {δ : ℝ} (hδ : 0 < δ) (hδHalf : 2 * δ ≤ 1) :
    ‖∫ z : ℝ, (g z : ℂ) *
        (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * zeroFreqCut φ hδ ξ)) z‖ ≤
      (∫ z : ℝ, ‖(g z : ℂ)‖) * (4 * Bm * Bφ * δ) := by
  have hm := cylinderAngularSymbol_one_temperate e
  have hMψ : (fun ξ : ℝ => cylinderAngularSymbol 1 e ξ * zeroFreqCut φ hδ ξ) =
      ⇑(SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) (zeroFreqCut φ hδ)) := by
    ext ξ
    simp [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  let q : SchwartzMap ℝ ℂ := SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) (zeroFreqCut φ hδ)
  have hqApply (ξ : ℝ) : q ξ = cylinderAngularSymbol 1 e ξ * zeroFreqCut φ hδ ξ := by
    simp [q, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  have hqInt : Integrable (fun ξ : ℝ => ‖q ξ‖) volume := q.integrable.norm
  have hIndInt : Integrable (Set.indicator (Icc (-2 * δ) (2 * δ)) (fun _ : ℝ => Bm * Bφ)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hL1Cut : (∫ ξ : ℝ, ‖q ξ‖) ≤ 4 * Bm * Bφ * δ := by
    have hMono : (∫ ξ : ℝ, ‖q ξ‖) ≤
        ∫ ξ : ℝ, Set.indicator (Icc (-2 * δ) (2 * δ)) (fun _ : ℝ => Bm * Bφ) ξ := by
      refine integral_mono hqInt hIndInt fun ξ => ?_
      rw [hqApply]
      by_cases hξ : ξ ∈ Icc (-2 * δ) (2 * δ)
      · rw [Set.indicator_of_mem hξ, norm_mul]
        have hξ1 : ξ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hξ.1, hδHalf], by linarith [hξ.2, hδHalf]⟩
        exact mul_le_mul (hBm ξ hξ1) (norm_zeroFreqCut_le φ hδ Bφ hBφ ξ)
          (norm_nonneg _) hBm_nn
      · rw [Set.indicator_of_notMem hξ]
        have habs : 2 * δ ≤ |ξ| := by
          rcases not_and_or.mp hξ with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        rw [zeroFreqCut_eq_zero_of_abs hδ habs]
        simp
    have hVol : (∫ ξ : ℝ, Set.indicator (Icc (-2 * δ) (2 * δ)) (fun _ : ℝ => Bm * Bφ) ξ) =
        4 * Bm * Bφ * δ := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
      have hsub : 2 * δ - -2 * δ = 4 * δ := by ring
      rw [hsub, max_eq_left (by positivity : 0 ≤ 4 * δ), smul_eq_mul]
      ring
    exact hMono.trans_eq hVol
  have hFouBound (z : ℝ) : ‖(𝓕 (q : ℝ → ℂ)) z‖ ≤ 4 * Bm * Bφ * δ := by
    rw [Real.fourier_eq']
    calc
      ‖∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ ξ z) * Complex.I) • q ξ‖
          ≤ ∫ ξ : ℝ, ‖Complex.exp (↑(-2 * Real.pi * inner ℝ ξ z) * Complex.I) • q ξ‖ :=
            norm_integral_le_integral_norm _
      _ = ∫ ξ : ℝ, ‖q ξ‖ := by
            refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
            dsimp only
            rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      _ ≤ 4 * Bm * Bφ * δ := hL1Cut
  have hgInt : Integrable (fun z : ℝ => ‖(g z : ℂ)‖) volume :=
    ((Complex.continuous_ofReal.comp hgCont).integrable_of_hasCompactSupport
      (hgSupp.comp_left Complex.ofReal_zero)).norm
  have hBddInt : Integrable (fun z : ℝ => ‖(g z : ℂ)‖ * (4 * Bm * Bφ * δ)) volume :=
    hgInt.mul_const _
  have hProdInt : Integrable (fun z : ℝ => ‖(g z : ℂ) * (𝓕 (q : ℝ → ℂ)) z‖) volume := by
    rw [← hMψ]
    exact (rhs_integrable e hgCont hgSupp (zeroFreqCut φ hδ)).norm
  rw [hMψ]
  calc
    ‖∫ z : ℝ, (g z : ℂ) * (𝓕 (q : ℝ → ℂ)) z‖
        ≤ ∫ z : ℝ, ‖(g z : ℂ) * (𝓕 (q : ℝ → ℂ)) z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : ℝ, ‖(g z : ℂ)‖ * (4 * Bm * Bφ * δ) := by
          refine integral_mono hProdInt hBddInt fun z => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hFouBound z) (norm_nonneg _)
    _ = (∫ z : ℝ, ‖(g z : ℂ)‖) * (4 * Bm * Bφ * δ) := integral_mul_const _ _

private lemma eq_of_compact_test
    (e : ℝ)
    {f : ℝ → ℝ} (hfL2 : MemLp f 2 volume)
    {g : ℝ → ℝ} (hgCont : Continuous g) (hgSupp : HasCompactSupport g)
    (hPos : ∀ (a b : ℝ), 0 < a → a ≤ b → ∀ φ : SchwartzMap ℝ ℂ,
      tsupport (φ : ℝ → ℂ) ⊆ Ioo a b →
        (∫ z : ℝ, (f z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) =
          ∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z)
    (φ : SchwartzMap ℝ ℂ) (hφSupp : HasCompactSupport (φ : ℝ → ℂ)) :
    (∫ z : ℝ, (f z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) =
      ∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z := by
  have hm := cylinderAngularSymbol_one_temperate e
  obtain ⟨R, hR⟩ := hφSupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 1 + 1
  have hφBound : tsupport (φ : ℝ → ℂ) ⊆ Icc (-M) M := by
    intro ξ hξ
    have hBall := hR hξ
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hBall
    have hRM : R ≤ M := by
      have : R ≤ max R 1 := le_max_left R 1
      linarith
    exact ⟨by linarith [hBall.1], by linarith [hBall.2]⟩
  obtain ⟨Bφ₀, hBφ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (φ.continuous.continuousOn (s := Icc (-M) M))
  let Bφ : ℝ := max Bφ₀ 0
  have hBφ_nn : 0 ≤ Bφ := le_max_right _ _
  have hBφ : ∀ ξ : ℝ, ‖φ ξ‖ ≤ Bφ := by
    intro ξ
    by_cases hξ : ξ ∈ Icc (-M) M
    · exact (hBφ₀ ξ hξ).trans (le_max_left _ _)
    · have h0 : φ ξ = 0 := by
        by_contra hne
        exact hξ (hφBound (subset_tsupport (φ : ℝ → ℂ) hne))
      simp [h0, hBφ_nn]
  obtain ⟨Bm₀, hBm₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hm.1.continuous.continuousOn (s := Icc (-1 : ℝ) 1))
  let Bm : ℝ := max Bm₀ 0
  have hBm_nn : 0 ≤ Bm := le_max_right _ _
  have hBm : ∀ ξ ∈ Icc (-1 : ℝ) 1, ‖cylinderAngularSymbol 1 e ξ‖ ≤ Bm :=
    fun ξ hξ => (hBm₀ ξ hξ).trans (le_max_left _ _)
  let D : ℂ := (∫ z : ℝ, (f z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) -
    ∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z
  let C₁ : ℝ := (∫ z : ℝ, ‖(f z : ℂ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (2 * Bφ)
  let C₂ : ℝ := (∫ z : ℝ, ‖(g z : ℂ)‖) * (4 * Bm * Bφ)
  have hBound (n : ℕ) : ‖D‖ ≤ C₁ * Real.sqrt (1 / ((n : ℝ) + 4)) + C₂ * (1 / ((n : ℝ) + 4)) := by
    let δ : ℝ := 1 / ((n : ℝ) + 4)
    have hδ : 0 < δ := by positivity
    have hδHalf : 2 * δ ≤ 1 := by
      dsimp only [δ]
      rw [div_eq_mul_inv]
      have hn4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [inv_pos.mpr (by linarith : 0 < (n : ℝ) + 4),
        mul_inv_cancel₀ (by linarith : (n : ℝ) + 4 ≠ 0)]
    have hSplit := freq_split_add φ hδ hφSupp
    let phi0 := zeroFreqCut φ hδ
    let phiPos := posFreqCut φ hδ hφSupp
    let phiNeg := negFreqCut φ hδ hφSupp
    have hL_split : (∫ z : ℝ, (f z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) =
        (∫ z : ℝ, (f z : ℂ) * (𝓕 (phi0 : ℝ → ℂ)) z) +
        (∫ z : ℝ, (f z : ℂ) * (𝓕 (phiPos : ℝ → ℂ)) z) +
        (∫ z : ℝ, (f z : ℂ) * (𝓕 (phiNeg : ℝ → ℂ)) z) := by
      have hF : 𝓕 φ = 𝓕 phi0 + 𝓕 phiPos + 𝓕 phiNeg := by
        rw [hSplit, FourierAdd.fourier_add, FourierAdd.fourier_add]
      have hFou (z : ℝ) : (𝓕 (φ : ℝ → ℂ)) z =
          (𝓕 (phi0 : ℝ → ℂ)) z + (𝓕 (phiPos : ℝ → ℂ)) z + (𝓕 (phiNeg : ℝ → ℂ)) z := by
        rw [← SchwartzMap.fourier_coe, hF, add_apply, add_apply, SchwartzMap.fourier_coe,
          SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
      have hFun : (fun z : ℝ => (f z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) =
          fun z : ℝ => ((f z : ℂ) * (𝓕 (phi0 : ℝ → ℂ)) z +
            (f z : ℂ) * (𝓕 (phiPos : ℝ → ℂ)) z) + (f z : ℂ) * (𝓕 (phiNeg : ℝ → ℂ)) z := by
        ext z
        rw [hFou z]
        ring
      have hInt01 : Integrable (fun z : ℝ => (f z : ℂ) * (𝓕 (phi0 : ℝ → ℂ)) z +
          (f z : ℂ) * (𝓕 (phiPos : ℝ → ℂ)) z) volume :=
        (lhs_integrable hfL2 phi0).add (lhs_integrable hfL2 phiPos)
      rw [integral_congr_ae (ae_of_all _ fun z => congrFun hFun z)]
      calc
        ∫ z : ℝ, ((f z : ℂ) * (𝓕 (phi0 : ℝ → ℂ)) z + (f z : ℂ) * (𝓕 (phiPos : ℝ → ℂ)) z) +
            (f z : ℂ) * (𝓕 (phiNeg : ℝ → ℂ)) z
            = (∫ z : ℝ, (f z : ℂ) * (𝓕 (phi0 : ℝ → ℂ)) z +
                (f z : ℂ) * (𝓕 (phiPos : ℝ → ℂ)) z) +
              ∫ z : ℝ, (f z : ℂ) * (𝓕 (phiNeg : ℝ → ℂ)) z :=
            integral_add hInt01 (lhs_integrable hfL2 phiNeg)
        _ = (∫ z : ℝ, (f z : ℂ) * (𝓕 (phi0 : ℝ → ℂ)) z) +
              (∫ z : ℝ, (f z : ℂ) * (𝓕 (phiPos : ℝ → ℂ)) z) +
              ∫ z : ℝ, (f z : ℂ) * (𝓕 (phiNeg : ℝ → ℂ)) z := by
            rw [integral_add (lhs_integrable hfL2 phi0) (lhs_integrable hfL2 phiPos)]
    have hR_split : (∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z) =
        (∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phi0 ξ)) z) +
        (∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phiPos ξ)) z) +
        (∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phiNeg ξ)) z) := by
      let T : SchwartzMap ℝ ℂ → SchwartzMap ℝ ℂ :=
        fun q => 𝓕 (SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) q)
      have hT (q : SchwartzMap ℝ ℂ) :
          (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * q ξ)) = ⇑(T q) := by
        have hq : (fun ξ => cylinderAngularSymbol 1 e ξ * q ξ) =
            ⇑(SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) q) := by
          ext ξ
          simp [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
        rw [hq, ← SchwartzMap.fourier_coe]
      have hTadd : T φ = T phi0 + T phiPos + T phiNeg := by
        dsimp only [T]
        rw [hSplit, map_add, map_add, FourierAdd.fourier_add, FourierAdd.fourier_add]
      have hFun : (fun z : ℝ => (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z) =
          fun z : ℝ => ((g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phi0 ξ)) z +
            (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phiPos ξ)) z) +
            (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phiNeg ξ)) z := by
        ext z
        rw [hT φ, hT phi0, hT phiPos, hT phiNeg, hTadd, add_apply, add_apply]
        ring
      have hInt01 : Integrable (fun z : ℝ =>
          (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phi0 ξ)) z +
          (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phiPos ξ)) z) volume :=
        (rhs_integrable e hgCont hgSupp phi0).add (rhs_integrable e hgCont hgSupp phiPos)
      rw [integral_congr_ae (ae_of_all _ fun z => congrFun hFun z)]
      calc
        ∫ z : ℝ, ((g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phi0 ξ)) z +
            (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phiPos ξ)) z) +
            (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phiNeg ξ)) z
            = (∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phi0 ξ)) z +
                (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phiPos ξ)) z) +
              ∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phiNeg ξ)) z :=
            integral_add hInt01 (rhs_integrable e hgCont hgSupp phiNeg)
        _ = (∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phi0 ξ)) z) +
              (∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phiPos ξ)) z) +
              ∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phiNeg ξ)) z := by
            rw [integral_add (rhs_integrable e hgCont hgSupp phi0)
              (rhs_integrable e hgCont hgSupp phiPos)]
    have hPosEq := hPos (δ / 2) (M + 1) (by positivity) (by
      have hM1 : 1 ≤ M := by
        have : 1 ≤ max R 1 := le_max_right R 1
        linarith
      linarith) phiPos (tsupport_posFreqCut_subset φ hδ hφSupp hφBound)
    have hNegEq := negFreq_test_eq e hPos (by positivity) (by
      have hM1 : 1 ≤ M := by
        have : 1 ≤ max R 1 := le_max_right R 1
        linarith
      linarith) phiNeg (tsupport_negFreqCut_subset φ hδ hφSupp hφBound)
    have hDEq : D = (∫ z : ℝ, (f z : ℂ) * (𝓕 (phi0 : ℝ → ℂ)) z) -
        ∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phi0 ξ)) z := by
      dsimp only [D]
      rw [hL_split, hR_split, hPosEq, hNegEq]
      ring
    have hL0 := lhs_zeroFreqCut_bound hfL2 φ hBφ hδ
    have hR0 := rhs_zeroFreqCut_bound e hgCont hgSupp φ hBφ hBm hBm_nn hδ hδHalf
    rw [hDEq]
    calc
      ‖(∫ z : ℝ, (f z : ℂ) * (𝓕 (phi0 : ℝ → ℂ)) z) -
          ∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phi0 ξ)) z‖
          ≤ ‖∫ z : ℝ, (f z : ℂ) * (𝓕 (phi0 : ℝ → ℂ)) z‖ +
              ‖∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * phi0 ξ)) z‖ :=
            norm_sub_le _ _
      _ ≤ (∫ z : ℝ, ‖(f z : ℂ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (2 * Bφ * Real.sqrt δ) +
            (∫ z : ℝ, ‖(g z : ℂ)‖) * (4 * Bm * Bφ * δ) := add_le_add hL0 hR0
      _ = C₁ * Real.sqrt δ + C₂ * δ := by
            dsimp only [C₁, C₂]
            ring
  have hTendInv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hTendRhs : Tendsto (fun n : ℕ => C₁ * Real.sqrt (1 / ((n : ℝ) + 4)) + C₂ * (1 / ((n : ℝ) + 4)))
      atTop (𝓝 0) := by
    have hSqrt : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 4))) atTop (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (𝓝 0)
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hTendInv
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.mul hSqrt).add (tendsto_const_nhds.mul hTendInv)
  have hD_le : ‖D‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hTendRhs hBound
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hD_le (norm_nonneg D)))

end ZeroFrequencyLimit

section MainTheorems

/-- If real profiles `f ∈ C ∩ L^∞ ∩ L²(ℝ)` and `g ∈ C_c(ℝ)` agree in the
`cylinderAngularSymbol 1 e` Fourier multiplier pairing against all Schwartz tests
compactly supported in `(0, ∞)`, then their tempered distributions satisfy
`u_f = lineMultiplier (cylinderAngularSymbol 1 e) u_g`. -/
theorem eq_cylinderMultiplier_of_posFreq_tests
    (e : ℝ)
    {f : ℝ → ℝ} {Cf : ℝ} (hfCont : Continuous f) (hfBdd : ∀ z, |f z| ≤ Cf)
    (hfL2 : MemLp f 2 volume)
    {g : ℝ → ℝ} {Cg : ℝ} (hgCont : Continuous g) (hgBdd : ∀ z, |g z| ≤ Cg)
    (hgSupp : HasCompactSupport g)
    (hPos : ∀ (a b : ℝ), 0 < a → a ≤ b → ∀ φ : SchwartzMap ℝ ℂ,
      tsupport (φ : ℝ → ℂ) ⊆ Ioo a b →
        (∫ z : ℝ, (f z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) =
          ∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z) :
    Lp.toTemperedDistribution (realProfileLInf hfCont hfBdd) =
      lineMultiplier (cylinderAngularSymbol 1 e)
        (Lp.toTemperedDistribution (realProfileLInf hgCont hgBdd)) := by
  let hm := cylinderAngularSymbol_one_temperate e
  let uf := Lp.toTemperedDistribution (realProfileLInf hfCont hfBdd)
  let ug := Lp.toTemperedDistribution (realProfileLInf hgCont hgBdd)
  let U : 𝓢'(ℝ, ℂ) := 𝓕 uf
  let W : 𝓢'(ℝ, ℂ) := TemperedDistribution.smulLeftCLM ℂ (cylinderAngularSymbol 1 e) (𝓕 ug)
  have hCompact : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport (φ : ℝ → ℂ) → U φ = W φ := by
    intro φ hφSupp
    have hL : U φ = ∫ z : ℝ, (f z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z := by
      dsimp only [U, uf]
      rw [TemperedDistribution.fourier_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [realProfileLInf_ae hfCont hfBdd] with z hz
      rw [hz, SchwartzMap.fourier_coe, smul_eq_mul, mul_comm]
    have hR : W φ = ∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z := by
      dsimp only [W, ug]
      rw [TemperedDistribution.smulLeftCLM_apply_apply (cylinderAngularSymbol 1 e) (𝓕 _) φ,
        TemperedDistribution.fourier_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [realProfileLInf_ae hgCont hgBdd] with z hz
      rw [hz, smul_eq_mul, mul_comm, SchwartzMap.fourier_coe]
      have hArg : ⇑((SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol 1 e)) φ) =
          fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ := by
        ext ξ
        simp [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
      rw [hArg]
    rw [hL, hR]
    exact eq_of_compact_test e hfL2 hgCont hgSupp hPos φ hφSupp
  have hFunEq : (U : 𝓢(ℝ, ℂ) → ℂ) = (W : 𝓢(ℝ, ℂ) → ℂ) :=
    Continuous.ext_on dense_compactSupport_schwartz U.continuous W.continuous hCompact
  have hDistEq : U = W := DFunLike.coe_injective hFunEq
  have hInv := congrArg (𝓕⁻) hDistEq
  simpa only [U, W, FourierTransform.fourierInv_fourier_eq, lineMultiplier] using hInv

/-- Existential-bound variant of `eq_cylinderMultiplier_of_posFreq_tests`. -/
theorem eq_cylinderMultiplier_of_posFreq_tests_exists
    (e : ℝ)
    {f : ℝ → ℝ} (hfCont : Continuous f) (hfBdd : ∃ C, ∀ z, |f z| ≤ C)
    (hfL2 : MemLp f 2 volume)
    {g : ℝ → ℝ} (hgCont : Continuous g) (hgBdd : ∃ C, ∀ z, |g z| ≤ C)
    (hgSupp : HasCompactSupport g)
    (hPos : ∀ (a b : ℝ), 0 < a → a ≤ b → ∀ φ : SchwartzMap ℝ ℂ,
      tsupport (φ : ℝ → ℂ) ⊆ Ioo a b →
        (∫ z : ℝ, (f z : ℂ) * (𝓕 (φ : ℝ → ℂ)) z) =
          ∫ z : ℝ, (g z : ℂ) * (𝓕 (fun ξ => cylinderAngularSymbol 1 e ξ * φ ξ)) z) :
    Lp.toTemperedDistribution (realProfileLInf hfCont hfBdd.choose_spec) =
      lineMultiplier (cylinderAngularSymbol 1 e)
        (Lp.toTemperedDistribution (realProfileLInf hgCont hgBdd.choose_spec)) :=
  eq_cylinderMultiplier_of_posFreq_tests e hfCont hfBdd.choose_spec hfL2 hgCont
    hgBdd.choose_spec hgSupp hPos

end MainTheorems

end

end DropFormation.Manuscript.AppC.Prop01CylinderZeroFreq
