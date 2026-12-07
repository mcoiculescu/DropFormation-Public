import DropFormation.Manuscript.AppD.Lemma02ScreenedTail
import DropFormation.Manuscript.AppC.Lemma04SeparatedCommutator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Identification of the screened tail with the frozen multiplier

The frozen cylinder generator is six times the angular graph multiplier
minus the constant tension ratio. On a separated test cutoff the latter
term vanishes, and the commutator pairing realizes the ordinary kernel.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppD.Lemma02ScreenedTail

open AppC.Lemma04AngularKernelBounds AppC.Lemma04AngularOffOrigin
open AppC.Lemma04CommutatorExtension AppC.Lemma04DyadicMultiplier
open AppC.Lemma04HolderInput AppC.Lemma04SeparatedConvolution
open AppC.Lemma04SchwartzApproximation
open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology

noncomputable section

private def tailTestBump (N : ℝ) (hN : 0 < N) : ContDiffBump (0 : ℝ) :=
  ⟨3 * N / 16, N / 4, by positivity, by linarith only [hN]⟩

/-- A compact inner test cutoff equal to one through the full observation band. -/
def tailTestCutoff (N : ℝ) (hN : 0 < N) : 𝓢(ℝ, ℝ) :=
  (tailTestBump N hN).hasCompactSupport.toSchwartzMap (tailTestBump N hN).contDiff

theorem tailTestCutoff_eq_one {N : ℝ} (hN : 0 < N) {x : ℝ} (hx : |x| ≤ 3 * N / 16) :
    tailTestCutoff N hN x = 1 := by
  apply (tailTestBump N hN).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact hx

private theorem tailTestCutoff_support {N : ℝ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ tsupport (tailTestCutoff N hN : ℝ → ℝ)) : |x| ≤ N / 4 := by
  change x ∈ tsupport (tailTestBump N hN : ℝ → ℝ) at hx
  rw [(tailTestBump N hN).tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
  exact hx

private theorem tailTestCutoff_gap {N : ℝ} (hN : 0 < N) {f : ℝ → ℝ}
    (hzero : ∀ y, |y| ≤ N / 2 → f y = 0) {x y : ℝ}
    (hx : x ∈ tsupport (tailTestCutoff N hN : ℝ → ℝ)) (hy : |x - y| < N / 4) : f y = 0 := by
  have hx' := tailTestCutoff_support hN hx
  have h := abs_sub x (x - y)
  rw [sub_sub_cancel] at h
  exact hzero y (by linarith only [h, hx', hy])

private theorem smulTailTestProfile_eq_zero {N B : ℝ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : Continuous f) (hB : ∀ y, |f y| ≤ B) (hzero : ∀ y, |y| ≤ N / 2 → f y = 0) :
    TemperedDistribution.smulLeftCLM ℂ (fun z : ℝ => (tailTestCutoff N hN z : ℂ))
      (Lp.toTemperedDistribution (realProfileLInf hf hB)) = 0 := by
  let χ := tailTestCutoff N hN
  let χC := fun z : ℝ => (χ z : ℂ)
  have hχC : χC.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp χ.hasTemperateGrowth
  change TemperedDistribution.smulLeftCLM ℂ χC (Lp.toTemperedDistribution (realProfileLInf hf hB)) = 0
  ext1 η
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.smulLeftCLM_apply_apply hχC, smul_eq_mul, zero_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [realProfileLInf_ae hf hB] with x hx
  rw [hx]
  by_cases hz : χ x = 0
  · simp [χC, hz]
  · have hfx := tailTestCutoff_gap hN hzero (subset_tsupport _ hz)
      (show |x - x| < N / 4 by simpa only [sub_self, abs_zero] using (by positivity : 0 < N / 4))
    simp [hfx]

/-- The tail as a local representative of the physical Fourier multiplier.
The auxiliary bound on each fixed profile is used to embed it into tempered
distributions. Its uniform tail estimate uses `exists_frozenTail_C1`. -/
theorem frozenTail_cutoff_pairing {θ N B : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (hN : 0 < N)
    {f : ℝ → ℝ} (hf : Continuous f) (hB : ∀ y, |f y| ≤ B)
    (hzero : ∀ y, |y| ≤ N / 2 → f y = 0) (φ : 𝓢(ℝ, ℂ)) :
    let χ := tailTestCutoff N hN
    let χC := fun x : ℝ => (χ x : ℂ)
    let U := Lp.toTemperedDistribution (realProfileLInf hf hB)
    let e := (θ - 1) / 3
    ((6 : ℂ) • lineMultiplier (cylinderAngularSymbol 1 e) U - (θ : ℂ) • U)
        (SchwartzMap.smulLeftCLM ℂ χC φ) =
      ∫ x : ℝ, φ x * (χ x : ℂ) *
        ((6 : ℂ) * separatedKernelIntegral (cylinderAngularOffZero 1 e) f x) := by
  intro χ χC U e
  have hR : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := by constructor <;> norm_num
  have he : |e| ≤ (1 : ℝ) := abs_le.mpr ⟨by dsimp [e]; linarith [hθ.1],
    by dsimp [e]; linarith [hθ.2]⟩
  have hd : 0 < N / 4 := by positivity
  have hχ : ∀ x, |χ x| ≤ (1 : ℝ) := by
    intro x
    change |tailTestBump N hN x| ≤ (1 : ℝ)
    rw [abs_of_nonneg (tailTestBump N hN).nonneg]
    exact (tailTestBump N hN).le_one
  have hgap (x : ℝ) (hx : x ∈ tsupport (χ : ℝ → ℝ)) (y : ℝ) (hy : |x - y| < N / 4) : f y = 0 := by
    exact tailTestCutoff_gap hN hzero hx hy
  have hZero : TemperedDistribution.smulLeftCLM ℂ χC U = 0 := smulTailTestProfile_eq_zero hN hf hB hzero
  have hUZero : U (SchwartzMap.smulLeftCLM ℂ χC φ) = 0 := by
    simp only [← TemperedDistribution.smulLeftCLM_apply_apply, hZero, zero_apply]
  have hComm : cylinderAngularCommutator 1 e χ U φ =
      lineMultiplier (cylinderAngularSymbol 1 e) U (SchwartzMap.smulLeftCLM ℂ χC φ) := by
    change (TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier (cylinderAngularSymbol 1 e) U) -
      lineMultiplier (cylinderAngularSymbol 1 e) (TemperedDistribution.smulLeftCLM ℂ χC U)) φ = _
    have hzeroMap : lineMultiplier (cylinderAngularSymbol 1 e) (0 : 𝓢'(ℝ, ℂ)) = 0 := by
      simp [lineMultiplier]
    rw [hZero, hzeroMap, sub_zero, TemperedDistribution.smulLeftCLM_apply_apply]
  have hPair := angularSeparatedCommutator_pairing (by norm_num : (0 : ℝ) ≤ 1)
    hR he hd χ zero_le_one hχ hf hB hgap φ
  have hPoint (x : ℝ) : angularSeparatedProfile 1 e (N / 4) χ f x =
      (χ x : ℂ) * separatedKernelIntegral (cylinderAngularOffZero 1 e) f x := by
    apply angularSeparatedProfile_apply
    intro y hy z hz
    refine hgap y hy _ ?_
    rw [sub_sub_cancel]
    linarith only [hz, hN]
  change (6 : ℂ) * lineMultiplier (cylinderAngularSymbol 1 e) U (SchwartzMap.smulLeftCLM ℂ χC φ) -
    (θ : ℂ) * U (SchwartzMap.smulLeftCLM ℂ χC φ) = _
  rw [hUZero, mul_zero, sub_zero, ← hComm, hPair, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp only; rw [hPoint]; ring

theorem real_frozenTail_representative (θ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ((6 : ℂ) * separatedKernelIntegral (cylinderAngularOffZero 1 ((θ - 1) / 3)) f x).re =
      frozenTail θ f x := by
  simp only [frozenTail, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]

/-- Any continuous real representative of the angular cylinder multiplier
agrees locally with the screened generator on the whole observation band. -/
theorem frozenTail_eventuallyEq_realMultiplier {θ N B V : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2))
    (hN : 0 < N) {f v : ℝ → ℝ} (hf : Continuous f) (hv : Continuous v)
    (hB : ∀ y, |f y| ≤ B) (hV : ∀ y, |v y| ≤ V) (hzero : ∀ y, |y| ≤ N / 2 → f y = 0)
    (hMultiplier : Lp.toTemperedDistribution (realProfileLInf hv hV) =
      lineMultiplier (cylinderAngularSymbol 1 ((θ - 1) / 3))
        (Lp.toTemperedDistribution (realProfileLInf hf hB)))
    {x : ℝ} (hx : |x| ≤ N / 8) :
    (fun z => 6 * v z - θ * f z) =ᶠ[𝓝 x] frozenTail θ f := by
  let χ := tailTestCutoff N hN
  let χC := fun z : ℝ => (χ z : ℂ)
  let e := (θ - 1) / 3
  let P := angularSeparatedProfile 1 e (N / 4) χ f
  have hR : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := by constructor <;> norm_num
  have he : |e| ≤ (1 : ℝ) := abs_le.mpr ⟨by dsimp [e]; linarith [hθ.1],
    by dsimp [e]; linarith [hθ.2]⟩
  have hd : 0 < N / 4 := by positivity
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hGap (z : ℝ) (hz : z ∈ tsupport (χ : ℝ → ℝ)) (y : ℝ) (hy : |z - y| < N / 4) : f y = 0 := by
    exact tailTestCutoff_gap hN hzero hz hy
  let J := 1 + SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℝ χ)
  have hJ : 1 ≤ J := le_add_of_nonneg_right (apply_nonneg _ _)
  have hχ (z : ℝ) : |χ z| ≤ J := by
    change |tailTestBump N hN z| ≤ J
    rw [abs_of_nonneg (tailTestBump N hN).nonneg]
    exact (tailTestBump N hN).le_one.trans hJ
  have hχ' (z : ℝ) : |deriv χ z| ≤ J := by
    have h := SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℝ χ) z
    rw [SchwartzMap.derivCLM_apply, Real.norm_eq_abs] at h
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨_, _, _, _, hSeparated⟩ := cylinderAngularCommutator_separated_holder
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hP : Continuous P := (hSeparated 1 hR e he hd (zero_le_one.trans hJ) hB₀ χ hf hB hχ hχ' hGap).1
  have hχC : χC.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp χ.hasTemperateGrowth
  have hEq : (fun z : ℝ => χC z * (v z : ℂ)) = P := by
    have hχv : Continuous (fun z : ℝ => χC z * (v z : ℂ)) :=
      (Complex.continuous_ofReal.comp χ.continuous).mul (Complex.continuous_ofReal.comp hv)
    apply Measure.eq_of_ae_eq (μ := (volume : Measure ℝ)) ?_ hχv hP
    apply ae_eq_of_integral_contDiff_smul_eq hχv.locallyIntegrable hP.locallyIntegrable
    intro g hg hgSupport
    let φ := complexSchwartz (hgSupport.toSchwartzMap hg)
    have hPair := (hSeparated 1 hR e he hd (zero_le_one.trans hJ) hB₀ χ hf hB hχ hχ' hGap).2.2.2 φ
    have hZero : TemperedDistribution.smulLeftCLM ℂ χC
        (Lp.toTemperedDistribution (realProfileLInf hf hB)) = 0 := smulTailTestProfile_eq_zero hN hf hB hzero
    change (TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier (cylinderAngularSymbol 1 e)
      (Lp.toTemperedDistribution (realProfileLInf hf hB))) -
      lineMultiplier (cylinderAngularSymbol 1 e) (TemperedDistribution.smulLeftCLM ℂ χC
        (Lp.toTemperedDistribution (realProfileLInf hf hB)))) φ = _ at hPair
    have hzeroMap : lineMultiplier (cylinderAngularSymbol 1 e) (0 : 𝓢'(ℝ, ℂ)) = 0 := by
      simp [lineMultiplier]
    have hmEq : lineMultiplier (cylinderAngularSymbol 1 e)
        (Lp.toTemperedDistribution (realProfileLInf hf hB)) =
        Lp.toTemperedDistribution (realProfileLInf hv hV) := hMultiplier.symm
    rw [hmEq, hZero, hzeroMap, sub_zero, TemperedDistribution.smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply] at hPair
    simp only [Complex.real_smul]
    have hPair' : ∫ (x : ℝ), ((SchwartzMap.smulLeftCLM ℂ χC) φ) x •
        (realProfileLInf hv hV : ℝ → ℂ) x = ∫ (x : ℝ), (g x : ℂ) * P x := hPair
    rw [← hPair']
    apply integral_congr_ae
    filter_upwards [realProfileLInf_ae hv hV] with z hz
    rw [hz, SchwartzMap.smulLeftCLM_apply_apply hχC]
    simp only [φ, complexSchwartz_apply, smul_eq_mul]
    change (g z : ℂ) * (χC z * (v z : ℂ)) = (χC z * (g z : ℂ)) * (v z : ℂ)
    ring
  have hPoint (z : ℝ) : P z = χC z *
      separatedKernelIntegral (cylinderAngularOffZero 1 e) f z := by
    apply angularSeparatedProfile_apply
    intro y hy w hw
    apply hGap y hy
    rw [sub_sub_cancel]
    linarith only [hw, hN]
  have hInner : x ∈ {z : ℝ | |z| < 3 * N / 16} := by
    change |x| < 3 * N / 16
    linarith only [hx, hN]
  have hOpen : IsOpen {z : ℝ | |z| < 3 * N / 16} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hOpen.mem_nhds hInner] with z hz
  have hz' : |z| < 3 * N / 16 := hz
  have hone : χ z = 1 := tailTestCutoff_eq_one hN hz'.le
  have hfz : f z = 0 := hzero z (by linarith only [hz', hN])
  have hAt := congrFun hEq z
  rw [hPoint, show χC z = (1 : ℂ) by simp [χC, hone], one_mul, one_mul] at hAt
  have hReal := congrArg Complex.re hAt
  exact (show 6 * v z - θ * f z = 6 * (separatedKernelIntegral
    (cylinderAngularOffZero 1 e) f z).re by rw [hfz, mul_zero, sub_zero]; exact congrArg (6 * ·) hReal)

/-- The exterior cutoff of each periodic jet is bounded on the lift. -/
theorem exists_abs_bound_exteriorFourthJet {L : ℝ} (hL : L ≠ 0) {χ a₄ : ℝ → ℝ}
    (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (ha₄ : Continuous a₄)
    (hper : Function.Periodic a₄ L) :
    ∃ B : ℝ, ∀ y, |(1 - χ y) * a₄ y| ≤ B := by
  obtain ⟨B, hB⟩ := (hper.isBounded_of_continuous hL ha₄).exists_norm_le
  refine ⟨B, fun y => ?_⟩
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ y).2)]
  calc
    _ ≤ 1 * |a₄ y| := mul_le_mul_of_nonneg_right (by linarith only [(hχ y).1]) (abs_nonneg _)
    _ ≤ B := by simpa only [one_mul, Real.norm_eq_abs] using hB (a₄ y) (mem_range_self y)

/-- The actual frozen multiplier of the omitted fourth jet obeys the
eighth-order value and derivative bounds in the observation band. -/
theorem exists_exteriorFourthJet_multiplier_eighthPower : ∃ d > 0, ∃ C > 0,
    ∀ θ ∈ Icc (0 : ℝ) (3 / 2), ∀ {A B V N u omega : ℝ},
      0 ≤ A → 1 ≤ N → u ∈ Icc (0 : ℝ) 1 → omega ∈ Icc (0 : ℝ) 1 →
      Real.exp (-d * N) ≤ u ^ (10 : ℕ) →
      ∀ {χ h a₄ v : ℝ → ℝ}, ∀ (hχ : Continuous χ) (ha₄ : Continuous a₄) (hv : Continuous v),
      (∀ y, χ y ∈ Icc (0 : ℝ) 1) → (∀ y, |y| ≤ N / 2 → χ y = 1) →
      (∀ y, h y ≤ 1 + |y|) → (∀ y, |a₄ y| ≤ A * (u * (max 1 (h y)) ^ omega) ^ (4 : ℕ)) →
      ∀ (hB : ∀ y, |(1 - χ y) * a₄ y| ≤ B) (hV : ∀ y, |v y| ≤ V),
      Lp.toTemperedDistribution (realProfileLInf hv hV) =
        lineMultiplier (cylinderAngularSymbol 1 ((θ - 1) / 3))
          (Lp.toTemperedDistribution (realProfileLInf ((continuous_const.sub hχ).mul ha₄) hB)) →
      let g := fun y => 6 * v y - θ * ((1 - χ y) * a₄ y)
      ContinuousOn (deriv g) {x : ℝ | |x| ≤ N / 8} ∧
        ∀ x : ℝ, |x| ≤ N / 8 → HasDerivAt g (deriv g x) x ∧
          |g x| ≤ C * A * u ^ (8 : ℕ) ∧ |deriv g x| ≤ C * A * u ^ (8 : ℕ) := by
  obtain ⟨d, hd, C, hC, hScreened⟩ := exists_frozenTail_eighthPower
  refine ⟨d, hd, C, hC, ?_⟩
  intro θ hθ A B V N u omega hA hN hu hω hSmall χ h a₄ v hχ ha₄ hv hχRange hχCore
    hHeight hJets hB hV hMultiplier g
  let f := fun y => (1 - χ y) * a₄ y
  have hf : Continuous f := (continuous_const.sub hχ).mul ha₄
  have hzero (y : ℝ) (hy : |y| ≤ N / 2) : f y = 0 := by simp [f, hχCore y hy]
  have hPoly := exteriorFourthJet_quartic hω hu.1 hA hχRange hHeight hJets
  obtain ⟨hCont, hBounds⟩ := hScreened θ hθ hA hN hu hSmall hf hzero hPoly
  have hLocal (x : ℝ) (hx : |x| ≤ N / 8) : g =ᶠ[𝓝 x] frozenTail θ f :=
    frozenTail_eventuallyEq_realMultiplier hθ (zero_lt_one.trans_le hN) hf hv hB hV hzero hMultiplier hx
  have hDeriv (x : ℝ) (hx : |x| ≤ N / 8) : HasDerivAt g (deriv (frozenTail θ f) x) x :=
    ((hBounds x hx).1).congr_of_eventuallyEq (hLocal x hx)
  refine ⟨hCont.congr (fun x hx => (hDeriv x hx).deriv), fun x hx => ?_⟩
  obtain ⟨_, hvBound, hSlope⟩ := hBounds x hx
  have hValueEq := (hLocal x hx).eq_of_nhds
  have hSlopeEq := (hDeriv x hx).deriv
  rw [hValueEq, hSlopeEq]
  exact ⟨hDeriv x hx, hvBound, hSlope⟩

end

end DropFormation.Manuscript.AppD.Lemma02ScreenedTail
