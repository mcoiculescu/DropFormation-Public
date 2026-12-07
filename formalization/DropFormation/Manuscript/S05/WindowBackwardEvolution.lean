import DropFormation.Manuscript.S05.WindowBackwardAdjoint
import DropFormation.Manuscript.S05.WindowBackwardKernel
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Compact-frequency testing of the cutoff window equation

The cutoff state is paired with the actual backward cylinder test.
Its scalar time derivative pairs only the forcing with that test, and
integration yields the endpoint identity in the Fourier convention of
the C.5 propagator.
-/

namespace DropFormation.Manuscript.S05.WindowBackwardEvolution

open Filter MeasureTheory Set
open scoped FourierTransform Interval NNReal SchwartzMap TemperedDistribution Topology
open AppC.Lemma04DyadicMultiplier AppC.Lemma04HolderInput
open AppC.Lemma05CylinderPropagator AppC.Lemma05CylinderSymbol
open WindowBackwardAdjoint WindowBackwardKernel WindowBackwardPairing WindowBackwardTest

private theorem reflected_backwardVelocity (R e scale : ℝ → ℝ) (t r x : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    backwardTestVelocity R e scale t φ r (-x) =
      -𝓕 (fun ξ : ℝ => dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ) *
        (cylindricalWindowPropagator R e scale r t (2 * Real.pi * ξ) * φ ξ)) x := by
  simp only [backwardTestVelocity, Real.fourierInv_eq_fourier_neg, neg_neg, neg_mul]
  rw [Real.fourier_eq', Real.fourier_eq']
  simp_rw [smul_neg, integral_neg, mul_assoc]

/-- The compact-frequency backward identity follows from the localized
equation with the actual dilated cylinder multiplier. The forcing needs
the uniform spatial bound used in C.5 and joint measurability. -/
theorem compactFrequency_identity_of_cutoffEquation {K lo hi s t H V D : ℝ}
    {R e scale : ℝ → ℝ} {z F Az : ℝ → ℝ → ℝ} {L : ℝ≥0}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (hst : s ≤ t) (hLen : t - s ≤ 1)
    (hR : Measurable R) (he : Measurable e) (hScale : Measurable scale)
    (hParams : ∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi)
    (hz : Measurable (Function.uncurry z)) (hF : Measurable (Function.uncurry F))
    (hAz : Measurable (Function.uncurry Az)) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hZCont : ∀ r ∈ Icc s t, Continuous (z r))
    (hZBound : ∀ r ∈ Icc s t, ∀ x, |z r x| ≤ V)
    (hFBound : ∀ r ∈ Icc s t, ∀ x, |F r x| ≤ H)
    (hABound : ∀ r ∈ Icc s t, ∀ x, |Az r x| ≤ D)
    (hSupport : ∀ r x, x ∉ Icc (-2 : ℝ) 2 → z r x = 0)
    (hZLip : ∀ x ∈ Icc (-2 : ℝ) 2, LipschitzOnWith L (fun r => z r x) (Icc s t))
    (hEquation : ∀ᵐ r ∂volume.restrict (Icc s t), ∀ x,
      HasDerivAt (fun q => z q x) (Az r x + F r x) r)
    (hAction : ∀ r (hr : r ∈ Icc s t) (χ : 𝓢(ℝ, ℂ)),
      lineMultiplier (fun ξ => dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ))
          (Lp.toTemperedDistribution (realProfileLInf (hZCont r hr) (hZBound r hr))) χ =
        ∫ x, (Az r x : ℂ) * χ x)
    (φ : 𝓢(ℝ, ℂ)) (hφ : HasCompactSupport (φ : ℝ → ℂ)) :
    (∫ x : ℝ, (z t x : ℂ) * 𝓕 (φ : ℝ → ℂ) x) =
      (∫ x : ℝ, (z s x : ℂ) *
        𝓕 (fun ξ => cylindricalWindowPropagator R e scale s t (2 * Real.pi * ξ) * φ ξ) x) +
      ∫ r in s..t, ∫ x : ℝ, (F r x : ℂ) *
        𝓕 (fun ξ => cylindricalWindowPropagator R e scale r t (2 * Real.pi * ξ) * φ ξ) x := by
  let J := Icc s t
  let zc (r x : ℝ) : ℂ := z r x
  let Fc (r x : ℝ) : ℂ := F r x
  let Ac (r x : ℝ) : ℂ := Az r x
  let χ (r x : ℝ) := backwardTest R e scale t φ r (-x)
  let χ' (r x : ℝ) := backwardTestVelocity R e scale t φ r (-x)
  obtain ⟨b, hb⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (show IsCompact (tsupport (φ : ℝ → ℂ)) from hφ).isBounded
  let Q := max 0 b
  have hφSupport : tsupport (φ : ℝ → ℂ) ⊆ Icc (-Q) Q := by
    intro ξ hξ
    have hd := hb hξ
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hd
    exact abs_le.mp (hd.trans (le_max_right _ _))
  have hφZero (ξ : ℝ) (hξ : Q < |ξ|) : φ ξ = 0 := by
    by_contra hne
    exact hξ.not_ge (abs_le.mpr (hφSupport (subset_tsupport _ hne)))
  obtain ⟨C, hC, hTime⟩ := exists_backwardTest_time_estimates hK hlo hhi (le_max_left 0 b)
  obtain ⟨hχB, _, _, hχLip, _, hχDot⟩ := hTime hst hLen hR he hScale hParams φ hφZero
  obtain ⟨C₁, _, hχL1⟩ := exists_backwardTest_L1_bound hK hlo hhi φ hφ hφSupport
  have hChi (r : ℝ) (hr : r ∈ J) : Integrable (χ r) ∧ (∫ x, ‖χ r x‖) ≤ C₁ :=
    hχL1 hst hLen hR he hScale hParams r hr
  let W : ℝ≥0 := ⟨C * (∫ ξ : ℝ, ‖φ ξ‖), by positivity⟩
  have hZc : Measurable (Function.uncurry zc) := Complex.continuous_ofReal.measurable.comp hz
  have hFc : Measurable (Function.uncurry Fc) := Complex.continuous_ofReal.measurable.comp hF
  have hAc : Measurable (Function.uncurry Ac) := Complex.continuous_ofReal.measurable.comp hAz
  have hChiM0 :=
    (measurable_backwardTest hR he hScale t φ).comp (measurable_fst.prodMk measurable_snd.neg)
  have hChiM_eq : Function.uncurry χ =
      (Function.uncurry (backwardTest R e scale t φ)) ∘ fun p : ℝ × ℝ => (p.1, -p.2) := by
    funext ⟨r, x⟩
    simp only [Function.uncurry_apply_pair, Function.comp_apply, χ]
  have hChiM : Measurable (Function.uncurry χ) := hChiM_eq ▸ hChiM0
  have hChiDotM0 :=
    (measurable_backwardTestVelocity hR he hScale t φ).comp (measurable_fst.prodMk measurable_snd.neg)
  have hChiDotM_eq : Function.uncurry χ' =
      (Function.uncurry (backwardTestVelocity R e scale t φ)) ∘ fun p : ℝ × ℝ => (p.1, -p.2) := by
    funext ⟨r, x⟩
    simp only [Function.uncurry_apply_pair, Function.comp_apply, χ']
  have hChiDotM : Measurable (Function.uncurry χ') := hChiDotM_eq ▸ hChiDotM0
  have hMeas {f : ℝ → ℝ → ℂ} (hf : Measurable (Function.uncurry f)) (r : ℝ) : Measurable (f r) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hBoundInt {f g : ℝ → ℂ} {B : ℝ} (hf : Measurable f) (hg : Integrable g)
      (hB : ∀ x, ‖f x‖ ≤ B) : Integrable (fun x => f x * g x) :=
    hg.bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hB)
  have hzInt (r : ℝ) (hr : r ∈ J) : Integrable (fun x => zc r x * χ r x) :=
    hBoundInt (hMeas hZc r) (hChi r hr).1 (by simpa only [zc, Complex.norm_real, Real.norm_eq_abs] using hZBound r hr)
  have hSupportC (r x : ℝ) (hx : x ∉ Icc (-2 : ℝ) 2) : zc r x = 0 := by simp only [zc, hSupport r x hx, Complex.ofReal_zero]
  let VR : ℝ≥0 := ⟨V, hV⟩
  have hProduct (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) :
      LipschitzOnWith (L * W + W * VR) (fun r => zc r x * χ r x) J := by
    have hLZ : LipschitzOnWith L (fun r => zc r x) J := by
      rw [lipschitzOnWith_iff_norm_sub_le] at ⊢
      simpa only [zc, ← Complex.ofReal_sub, Complex.norm_real] using
        lipschitzOnWith_iff_norm_sub_le.mp (hZLip x hx)
    have hLχ : LipschitzOnWith W (fun r => χ r x) J := by
      rw [lipschitzOnWith_iff_norm_sub_le]
      intro r hr q hq
      change ‖χ r x - χ q x‖ ≤ (C * ∫ ξ : ℝ, ‖φ ξ‖) * |r - q|
      simpa only [χ, Real.norm_eq_abs] using hχLip q hq r hr (-x)
    exact lipschitzOnWith_pairing_product hLZ hLχ
      (fun r hr => by
        change ‖zc r x‖ ≤ V
        simpa only [zc, Complex.norm_real, Real.norm_eq_abs] using hZBound r hr x)
      (fun r hr => by
        change ‖χ r x‖ ≤ C * ∫ ξ : ℝ, ‖φ ξ‖
        exact hχB r hr (-x))
  have hAC := absolutelyContinuous_spatialPairing (z := zc) (χ := χ) (s := s) (t := t)
    (by simpa only [uIcc_of_le hst] using fun r (_ : r ∈ J) => hSupportC r)
    (by simpa only [uIcc_of_le hst] using hzInt)
    (by simpa only [uIcc_of_le hst] using hProduct)
  have hFInt (r : ℝ) (hr : r ∈ J) : Integrable (fun x => Fc r x * χ r x) :=
    hBoundInt (hMeas hFc r) (hChi r hr).1 (by simpa only [Fc, Complex.norm_real, Real.norm_eq_abs] using hFBound r hr)
  have hAInt (r : ℝ) (hr : r ∈ J) : Integrable (fun x => Ac r x * χ r x) :=
    hBoundInt (hMeas hAc r) (hChi r hr).1 (by simpa only [Ac, Complex.norm_real, Real.norm_eq_abs] using hABound r hr)
  have hForce := intervalIntegrable_forcing_pairing hst hH hFc hChiM
    (by simpa only [Fc, Complex.norm_real, Real.norm_eq_abs] using hFBound) hChi
  have hSpatial (r : ℝ) (hr : r ∈ J) : Integrable (fun x => zc r x * (-χ' r x)) ∧
      spatialPairing (Ac r) (χ r) = spatialPairing (zc r) (fun x => -χ' r x) := by
    obtain ⟨q, hq⟩ := exists_propagatedFrequencySchwartz hr.2 hlo hR he hScale
      (fun p hp => ⟨(hParams p ⟨hr.1.trans hp.1, hp.2⟩).1,
        (hParams p ⟨hr.1.trans hp.1, hp.2⟩).2.1, (hParams p ⟨hr.1.trans hp.1, hp.2⟩).2.2.1⟩) φ hφ
    let m (ξ : ℝ) := dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ)
    have hm := dilatedAngularSymbol_temperate hK (hParams r hr).1 (hParams r hr).2.1 (scale r)
    let p := SchwartzMap.smulLeftCLM ℂ m q
    have hp : (p : ℝ → ℂ) = fun ξ => m ξ * q ξ := funext fun ξ => SchwartzMap.smulLeftCLM_apply_apply hm q ξ
    have hT : χ r = (𝓕 (q : ℝ → ℂ)) := by funext x; dsimp only [χ]; rw [backwardTest_apply_neg, hq]
    have hT' : (fun x => -χ' r x) = (𝓕 (p : ℝ → ℂ)) := by
      funext x
      dsimp only [χ']
      rw [reflected_backwardVelocity, neg_neg, hp, hq]
    have hLp : Integrable (𝓕 (p : ℝ → ℂ)) := by rw [← SchwartzMap.fourier_coe]; exact (𝓕 p).integrable
    constructor
    · simp_rw [congrFun hT']
      exact hBoundInt (hMeas hZc r) hLp (by simpa only [zc, Complex.norm_real, Real.norm_eq_abs] using hZBound r hr)
    · rw [hT, hT', hp]
      exact spatialPairing_dilatedCylinder_adjoint hK (hParams r hr).1 (hParams r hr).2.1
        (hZCont r hr) (hZBound r hr) q (hAction r hr)
  have hDeriv : ∀ᵐ r ∂volume.restrict J,
      HasDerivAt (fun q => spatialPairing (zc q) (χ q))
        (∫ x, (Ac r x + Fc r x) * χ r x + zc r x * (-(-χ' r x))) r := by
    have hIntEvent : ∀ᵐ r ∂volume.restrict J, r ∈ Ioo s t := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hEquation, hχDot, hIntEvent] with r hEq hBack hr
    have hzD (x : ℝ) : HasDerivAt (fun q => zc q x) (Ac r x + Fc r x) r := by
      simpa only [zc, Ac, Fc, Complex.ofReal_add] using (hEq x).ofReal_comp
    have hχD : ∀ᵐ x ∂volume, HasDerivAt (fun q => χ q x) (χ' r x) r :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hBack
    simpa only [neg_neg, Pi.add_apply] using hasDerivAt_spatialPairing (z := zc) (χ := χ) (a := 2)
      (Icc_mem_nhds hr.1 hr.2) hSupportC
      (Eventually.of_forall fun q => ((hMeas hZc q).mul (hMeas hChiM q)).aestronglyMeasurable)
      (hzInt r (Ioo_subset_Icc_self hr))
      ((((hMeas hAc r).add (hMeas hFc r)).mul (hMeas hChiM r)).add
        ((hMeas hZc r).mul (hMeas hChiDotM r))).aestronglyMeasurable hProduct hzD hχD
  have hEnd := integral_eq_of_backwardPairing (z := zc) (χ := χ) (F := Fc) (A := Ac)
    (U := fun r x => -χ' r x) hAC hForce
    (by simpa only [uIcc_of_le hst] using hDeriv)
    (by rw [uIcc_of_le hst]; exact (ae_restrict_mem measurableSet_Icc).mono fun r hr =>
      ⟨hAInt r hr, hFInt r hr, (hSpatial r hr).1⟩)
    (by rw [uIcc_of_le hst]; exact (ae_restrict_mem measurableSet_Icc).mono fun r hr => (hSpatial r hr).2)
  have hTerminal (x : ℝ) : χ t x = 𝓕 (φ : ℝ → ℂ) x := by
    simp [χ, backwardTest_apply_neg, cylindricalWindowPropagator]
  simp only [spatialPairing, zc, Fc, hTerminal] at hEnd
  simpa only [χ, backwardTest_apply_neg] using hEnd

end DropFormation.Manuscript.S05.WindowBackwardEvolution
