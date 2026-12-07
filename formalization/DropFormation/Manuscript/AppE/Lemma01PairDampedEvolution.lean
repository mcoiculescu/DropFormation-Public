import DropFormation.Manuscript.AppD.Lemma01
import DropFormation.Manuscript.AppE.Lemma01PairReaction
import DropFormation.Manuscript.AppE.Lemma01PairTerminal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The damped cylinder evolution in Lemma E.1

The spatially constant reaction is removed from each compact Fourier test by
the same integrating factor. The resulting weak traces satisfy Lemma D.1.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairDampedEvolution

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Topology
open AppD.Lemma01 AppD.Lemma01Convolution AppD.Lemma01PropagatorPhase
  AppD.Lemma01TimeDistribution AppD.Lemma01WeakJets AppD.Lemma01WeakPhysical
open Lemma01PairReaction Lemma01PairTerminal

/-- The first-label clock has unit weight in the cylindrical generator. -/
theorem phaseCoefficients_firstLabelClock {μ : Measure ℝ} [IsFiniteMeasure μ] {r θ : ℝ → ℝ} {R : ℝ}
    (hr : AEMeasurable r μ) (hrPos : ∀ᵐ t ∂μ, 0 < r t) (hrBound : ∀ᵐ t ∂μ, r t ≤ R)
    (hR : 0 ≤ R) (hθ : AEMeasurable θ μ) (hθRange : ∀ᵐ t ∂μ, θ t ∈ Icc (0 : ℝ) (3 / 2)) :
    PhaseCoefficients μ (fun _ => 1) r θ R :=
  ⟨integrable_const _, Eventually.of_forall fun _ => zero_le_one, hr, hrPos, hrBound, hR, hθ, hθRange⟩

/-- The propagator constant and history length can be fixed before taking the pair subsequence. -/
theorem exists_contactHistoryLength :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ T₀ : ℝ, Real.log (2 * C) < T₀ ∧
      ∀ (s t : ℝ) (a r θ : ℝ → ℝ) (R : ℝ)
        (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R),
        ‖angularFrequencyPropagator h‖ ≤ C := by
  obtain ⟨B, _, hB⟩ := AppD.Lemma01.result
  let C := max 1 B
  refine ⟨C, le_max_left _ _, Real.log (2 * C) + 1, by linarith, fun s t a r θ R h => ?_⟩
  exact (hB s t a r θ R h).trans (le_max_right _ _)

/-- The continuous pair limit gives jointly measurable `L∞` classes with its pointwise bound. -/
theorem continuousProfile_classes {v : ℝ × ℝ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hv : Continuous v) (hBound : ∀ z, ‖v z‖ ≤ L) (μ : Measure ℝ) :
    ∃ f : ℝ → LInf,
      (∀ u, (fun x => v (u, x)) =ᵐ[volume] (f u : ℝ → ℂ)) ∧
      (∀ u, ‖f u‖ ≤ L) ∧ HasMeasurableSpacetimeRepresentative μ f := by
  have hLp (u : ℝ) : MemLp (fun x => v (u, x)) ∞ volume := memLp_top_of_bound
    (hv.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable L
    (Eventually.of_forall fun x => hBound (u, x))
  let f (u : ℝ) : LInf := (hLp u).toLp (fun x => v (u, x))
  have hEq (u : ℝ) : (fun x => v (u, x)) =ᵐ[volume] (f u : ℝ → ℂ) := (hLp u).coeFn_toLp.symm
  refine ⟨f, hEq, fun u => ?_, ⟨v, hv.aestronglyMeasurable, Eventually.of_forall hEq⟩⟩
  exact norm_toLp_le_of_pointwise_bound (hLp u) hL (fun x => hBound (u, x))

/-- The bounded continuous limit has continuous time traces against integrable spatial tests. -/
theorem continuous_pairTrace {v : ℝ × ℝ → ℂ} {g : ℝ → ℂ} {L : ℝ}
    (hv : Continuous v) (hg : Integrable g volume) (hBound : ∀ z, ‖v z‖ ≤ L) :
    Continuous (fun u : ℝ => ∫ x : ℝ, v (u, x) * g x) := by
  rw [continuous_iff_continuousAt]
  intro u
  apply tendsto_integral_filter_of_dominated_convergence (fun x => L * ‖g x‖)
  · exact Eventually.of_forall fun u =>
      (hv.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact Eventually.of_forall fun u => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hBound (u, x)) (norm_nonneg _)
  · exact hg.norm.const_mul L
  · exact Eventually.of_forall fun x =>
      ((hv.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt.tendsto

def SatisfiesDampedCylinderTests (a r θ c : ℝ → ℝ) (s t : ℝ) (f : ℝ → LInf) : Prop :=
  ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    let p := fun u : ℝ => ∫ x : ℝ, f u x * 𝓕 φ x
    let q := fun u : ℝ =>
      ∫ x : ℝ, f u x * 𝓕 (generatorSymbol a (fun v => (2 * Real.pi) * r v) θ u * φ) x
    ContinuousOn p (Icc s t) ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo s t →
        (∫ u : ℝ, deriv ψ u • p u) = -(∫ u : ℝ, ψ u • (c u • p u - q u))

private theorem integral_pairing_smul (c : ℝ) (f : LInf) (g : ℝ → ℂ) :
    (∫ x : ℝ, (c • f) x * g x) = c • ∫ x : ℝ, f x * g x := by
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with x hx
  change (c • f) x = c • f x at hx
  rw [hx, smul_mul_assoc]

private theorem spacedRepresentative_smul {μ : Measure ℝ} {f : ℝ → LInf} {E : ℝ → ℝ}
    [SFinite μ] (hrep : HasMeasurableSpacetimeRepresentative μ f)
    (hE : AEStronglyMeasurable E μ) :
    HasMeasurableSpacetimeRepresentative μ (fun u => E u • f u) := by
  obtain ⟨F, hF, hF_eq⟩ := hrep
  refine ⟨fun p : ℝ × ℝ => E p.1 • F p, hE.comp_fst.smul hF, ?_⟩
  filter_upwards [hF_eq] with u hu
  exact Filter.EventuallyEq.trans
    (hu.mono fun x hx => congrArg (fun z : ℂ => E u • z) hx)
    (Lp.coeFn_smul (E u) (f u)).symm

/-- The damped weak solution is its initial trace propagated by D.1 and multiplied by the reaction factor. -/
theorem dampedCylinder_terminal {a r θ c : ℝ → ℝ} {s t R : ℝ} {f : ℝ → LInf}
    (hst : s ≤ t) (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (hc : IntervalIntegrable c volume s t)
    (hb : ∃ M : ℝ, ∀ u ∈ Icc s t, ‖f u‖ ≤ M)
    (hrep : HasMeasurableSpacetimeRepresentative (volume.restrict (Ioc s t)) f)
    (hWeak : SatisfiesDampedCylinderTests a r θ c s t f) :
    f t = Real.exp (∫ u in s..t, c u) • angularFrequencyPropagator h (f s) := by
  let E (u : ℝ) := Real.exp (-(∫ v in s..u, c v))
  let F (u : ℝ) := E u • f u
  let r' (u : ℝ) := (2 * Real.pi) * r u
  have hs := h.scale_radius (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
  have hEs : E s = 1 := by simp only [E, intervalIntegral.integral_same, neg_zero, Real.exp_zero]
  have hECont : ContinuousOn E (Icc s t) := by
    have hPrim : AbsolutelyContinuousOnInterval (fun u => ∫ v in s..u, c v) s t :=
      hc.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hPrimCont := hPrim.continuousOn.neg
    exact Real.continuous_exp.comp_continuousOn ((uIcc_of_le hst) ▸ hPrimCont)
  have hRepF : HasMeasurableSpacetimeRepresentative (volume.restrict (Ioc s t)) F :=
    spacedRepresentative_smul hrep ((hECont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  have hBoundF : ∃ M : ℝ, ∀ u ∈ Icc s t, ‖F u‖ ≤ M := by
    obtain ⟨M, hM⟩ := hb
    obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hECont
    have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA s (left_mem_Icc.mpr hst))
    refine ⟨A * M, fun u hu => ?_⟩
    dsimp only [F]
    rw [norm_smul]
    exact mul_le_mul (hA u hu) (hM u hu) (norm_nonneg _) hA₀
  have hFixed : SatisfiesFixedFourierTests a r' θ s t F := by
    intro u hu φ hφ hφsup
    let p (v : ℝ) := ∫ x : ℝ, f v x * 𝓕 φ x
    let q (v : ℝ) := ∫ x : ℝ, f v x * 𝓕 (generatorSymbol a r' θ v * φ) x
    obtain ⟨hp, hTests⟩ := hWeak φ hφ hφsup
    have hq : IntervalIntegrable q volume s t :=
      intervalIntegrable_generator_fourier_pairing_of_weighted_measurable hst hs hb hrep.weightedLInf
        φ (hφ.of_le (by norm_num)) hφsup
    have hcP : IntervalIntegrable (fun v => c v • p v) volume s t :=
      hc.smul_continuousOn ((uIcc_of_le hst).symm ▸ hp)
    have hTrace := trace_of_distributional_derivative hst hp (hcP.sub hq) hTests
    have hFactor := (fixedTrace_integratingFactor hst hc hq.neg
      (by simpa only [Pi.neg_apply, sub_eq_add_neg] using hcP.sub hq) (by
        simpa only [p, Pi.neg_apply, sub_eq_add_neg] using hTrace)).2 u hu
    simp only [F, integral_pairing_smul, hEs, one_smul]
    simpa only [E, p, q, Pi.neg_apply, smul_neg, intervalIntegral.integral_neg, sub_eq_add_neg] using
      hFactor
  have hTerminal : F t = angularFrequencyPropagator h (f s) := by
    have hEq := cylinderPropagator_eq_of_fixedFourierTests hst hs hBoundF hRepF hFixed
    simpa only [F, hEs, one_smul, angularFrequencyPropagator] using hEq
  calc
    f t = (E t)⁻¹ • F t := by
      dsimp only [F]
      rw [← mul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
    _ = _ := by
      rw [hTerminal]
      dsimp only [E]
      rw [Real.exp_neg, inv_inv]

/-- The weak cylinder limit cannot attain the contact level in either history case. -/
theorem no_contact_of_dampedCylinderTests {a r θ c : ℝ → ℝ} {s R C T₀ L : ℝ}
    {f : ℝ → LInf} {vPast vEnd : ℝ → ℂ} {x : ℝ}
    (hst : s ≤ 0) (h : PhaseCoefficients (volume.restrict (Ioc s 0)) a r θ R)
    (hc : IntervalIntegrable c volume s 0) (hcUpper : ∀ᵐ u ∂volume.restrict (Ioc s 0), c u ≤ -1)
    (hOp : ‖angularFrequencyPropagator h‖ ≤ C) (hC : 0 < C) (hT₀ : Real.log (2 * C) < T₀)
    (hb : ∃ M : ℝ, ∀ u ∈ Icc s 0, ‖f u‖ ≤ M)
    (hrep : HasMeasurableSpacetimeRepresentative (volume.restrict (Ioc s 0)) f)
    (hWeak : SatisfiesDampedCylinderTests a r θ c s 0 f)
    (hPast : MemLp vPast ∞ volume) (hEnd : MemLp vEnd ∞ volume)
    (hStartClass : hPast.toLp vPast = f s) (hEndClass : hEnd.toLp vEnd = f 0)
    (hCont : Continuous vEnd) (hStart : ∀ y, ‖vPast y‖ ≤ L)
    (hL : 0 < L) (hContact : ‖vEnd x‖ = L)
    (hHistory : (∀ y, vPast y = 0) ∨ s = -T₀) : False := by
  have hEvolution : hEnd.toLp vEnd = Real.exp (∫ u in s..0, c u) •
      angularFrequencyPropagator h (hPast.toLp vPast) := by
    rw [hStartClass, hEndClass]
    exact dampedCylinder_terminal hst h hc hb hrep hWeak
  have hBound := terminal_norm_le hst h hc hcUpper hOp hC.le hL.le
    hPast hEnd hCont hStart hEvolution x
  apply no_terminalContact hC hT₀ hL (value := ‖vEnd x‖)
    (by simpa only [abs_of_nonneg (norm_nonneg _)] using hContact)
  rcases hHistory with hZero | hLong
  · left
    have hInitZero (y : ℝ) : ‖vPast y‖ ≤ 0 := by rw [hZero y, norm_zero]
    have hDecay := terminal_norm_le hst h hc hcUpper hOp hC.le le_rfl
      hPast hEnd hCont hInitZero hEvolution x
    simpa only [abs_of_nonneg (norm_nonneg _), mul_zero] using hDecay
  · right
    refine ⟨hLong, ?_⟩
    simpa only [abs_of_nonneg (norm_nonneg _), zero_sub, neg_neg] using hBound

end DropFormation.Manuscript.AppE.Lemma01PairDampedEvolution
