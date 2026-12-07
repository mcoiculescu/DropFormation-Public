import DropFormation.Manuscript.AppE.Lemma01PairHistory
import DropFormation.Manuscript.AppE.Lemma01PairDampedEvolution
import DropFormation.Manuscript.AppE.Lemma01PairCompactTestExtension

/-!
# The contradiction for the limiting rescaled history

The continuous limit gives bounded weak traces on the whole limiting
interval. The coefficient in the first-label clock has unit time weight.
Lemma D.1 then excludes both histories that start at the initial time and
histories of the fixed positive length.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairHistoryContradiction

open Filter Set MeasureTheory
open scoped ENNReal SchwartzMap Topology
open AppD.Lemma01 AppD.Lemma01Convolution AppD.Lemma01PropagatorPhase
open Lemma01PairCompactness Lemma01PairDampedEvolution Lemma01PairTerminal
open Lemma01PairCompactTestExtension

noncomputable section

/-- A bounded continuous limit with the damped Fourier test identity
cannot reach the positive contact level in the two history cases. -/
theorem no_contact_of_limitingHistory {v : ℝ × ℝ → ℝ} {c r θ : ℝ → ℝ}
    {s R C T₀ L : ℝ} (hs : s ≤ 0) (hR : 0 ≤ R) (hC : 0 < C)
    (hT₀ : Real.log (2 * C) < T₀) (hL : 0 < L)
    (hr : AEMeasurable r (volume.restrict (Ioc s 0)))
    (hrPos : ∀ᵐ t ∂volume.restrict (Ioc s 0), 0 < r t)
    (hrBound : ∀ᵐ t ∂volume.restrict (Ioc s 0), r t ≤ R)
    (hθ : AEMeasurable θ (volume.restrict (Ioc s 0)))
    (hθRange : ∀ᵐ t ∂volume.restrict (Ioc s 0), θ t ∈ Icc (0 : ℝ) (3 / 2))
    (hc : IntervalIntegrable c volume s 0)
    (hcUpper : ∀ᵐ t ∂volume.restrict (Ioc s 0), c t ≤ -1)
    (hPropagator : ∀ h : PhaseCoefficients (volume.restrict (Ioc s 0)) (fun _ => 1) r θ R,
      ‖angularFrequencyPropagator h‖ ≤ C)
    (hv : Continuous v) (hvBound : ∀ t ∈ Icc s 0, ∀ x, |v (t, x)| ≤ L)
    (hEquation : ∀ f : ℝ → LInf,
      (∀ t, (fun x => (v (historyTime s t, x) : ℂ)) =ᵐ[volume] (f t : ℝ → ℂ)) →
      SatisfiesDampedCylinderTests (fun _ => 1) r θ c s 0 f)
    (hContact : |v (0, 0)| = L)
    (hHistory : (∀ x, v (s, x) = 0) ∨ s = -T₀) : False := by
  let μ := (volume : Measure ℝ).restrict (Ioc s 0)
  let V (p : ℝ × ℝ) := (v (historyTime s p.1, p.2) : ℂ)
  have hClock : Continuous (historyTime s) := (lipschitzWith_historyTime s).continuous
  have hV : Continuous V := Complex.continuous_ofReal.comp
    (hv.comp ((hClock.comp continuous_fst).prodMk continuous_snd))
  have hBound (p : ℝ × ℝ) : ‖V p‖ ≤ L := by
    simpa only [V, Complex.norm_real, Real.norm_eq_abs] using
      hvBound (historyTime s p.1) (historyTime_mem hs) p.2
  obtain ⟨f, hf, hfBound, hRep⟩ := continuousProfile_classes hL.le hV hBound μ
  have hEq := hEquation f hf
  have hLp (t : ℝ) : MemLp (fun x => V (t, x)) ∞ volume :=
    memLp_top_of_bound (hV.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable L
      (Eventually.of_forall fun x => hBound (t, x))
  have hClass (t : ℝ) : (hLp t).toLp (fun x => V (t, x)) = f t := by
    apply Lp.ext
    exact (hLp t).coeFn_toLp.trans (hf t)
  have hEndCont : Continuous (fun x => V (0, x)) := hV.comp (continuous_const.prodMk continuous_id)
  have hsMem : s ∈ Icc s 0 := ⟨le_rfl, hs⟩
  have h0Mem : (0 : ℝ) ∈ Icc s 0 := ⟨hs, le_rfl⟩
  have hTerminal : ‖V (0, 0)‖ = L := by
    simpa only [V, historyTime_eq_on h0Mem, Complex.norm_real, Real.norm_eq_abs] using hContact
  have hPast : (∀ x, V (s, x) = 0) ∨ s = -T₀ := by
    refine hHistory.imp (fun h x => ?_) id
    simp only [V, historyTime_eq_on hsMem, h x, Complex.ofReal_zero]
  let hPhase := phaseCoefficients_firstLabelClock hr hrPos hrBound hR hθ hθRange
  exact no_contact_of_dampedCylinderTests hs hPhase hc hcUpper (hPropagator hPhase) hC hT₀
    ⟨L, fun t _ => hfBound t⟩ hRep hEq (hLp s) (hLp 0) (hClass s) (hClass 0) hEndCont
    (fun x => hBound (s, x)) hL hTerminal hPast

private theorem adjointTestIdentity_of_eqOn_history {v w : ℝ × ℝ → ℂ} {r θ c : ℝ → ℝ}
    {s t : ℝ} {g : 𝓢(ℝ, ℂ)} (h : ∀ u ∈ Ioo s t, ∀ x, v (u, x) = w (u, x))
    (hEq : AdjointTestIdentity v r θ c s t g) : AdjointTestIdentity w r θ c s t g := by
  have hSpatial (f : ℝ → ℂ) (u : ℝ) (hu : u ∈ Ioo s t) :
      spatialPairing v f u = spatialPairing w f u := by
    simp only [spatialPairing, h u hu]
  have hConv (u : ℝ) (hu : u ∈ Ioo s t) :
      convolutionPairing v r θ g u = convolutionPairing w r θ g u :=
    hSpatial _ u hu
  intro ψ hψ hψc hψs
  have hLeft : (∫ u in Ioo s t, deriv ψ u • spatialPairing v g u) =
      ∫ u in Ioo s t, deriv ψ u • spatialPairing w g u := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [hSpatial _ u hu]
  have hRight : (∫ u in Ioo s t, ψ u • (c u • spatialPairing v g u + convolutionPairing v r θ g u)) =
      ∫ u in Ioo s t, ψ u • (c u • spatialPairing w g u + convolutionPairing w r θ g u) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [hSpatial _ u hu, hConv u hu]
  exact hLeft.symm.trans ((hEq ψ hψ hψc hψs).trans (congrArg Neg.neg hRight))

/-- The compact adjoint history tests and Lemma D.1 give the contradiction
at the terminal contact point. -/
theorem no_contact_of_compactAdjointHistory {v : ℝ × ℝ → ℝ} {c r θ : ℝ → ℝ}
    {s R C T₀ L : ℝ} (hs : s ≤ 0) (hR : 0 ≤ R) (hC : 0 < C)
    (hT₀ : Real.log (2 * C) < T₀) (hL : 0 < L)
    (hr : AEMeasurable r (volume.restrict (Ioc s 0)))
    (hrPos : ∀ᵐ t ∂volume.restrict (Ioc s 0), 0 < r t)
    (hrBound : ∀ᵐ t ∂volume.restrict (Ioc s 0), r t ≤ R)
    (hθ : AEMeasurable θ (volume.restrict (Ioc s 0)))
    (hθRange : ∀ᵐ t ∂volume.restrict (Ioc s 0), θ t ∈ Icc (0 : ℝ) (3 / 2))
    (hc : IntervalIntegrable c volume s 0)
    (hcUpper : ∀ᵐ t ∂volume.restrict (Ioc s 0), c t ≤ -1)
    (hPropagator : ∀ h : PhaseCoefficients (volume.restrict (Ioc s 0)) (fun _ => 1) r θ R,
      ‖angularFrequencyPropagator h‖ ≤ C)
    (hv : Continuous v) (hvBound : ∀ t ∈ Icc s 0, ∀ x, |v (t, x)| ≤ L)
    (hCompact : ∀ g : 𝓢(ℝ, ℂ), HasCompactSupport (g : ℝ → ℂ) →
      AdjointTestIdentity (fun p => (v p : ℂ)) r θ c s 0 g)
    (hContact : |v (0, 0)| = L)
    (hHistory : (∀ x, v (s, x) = 0) ∨ s = -T₀) : False := by
  refine no_contact_of_limitingHistory hs hR hC hT₀ hL hr hrPos hrBound hθ hθRange hc hcUpper
    hPropagator hv hvBound ?_ hContact hHistory
  intro f hf
  let V (p : ℝ × ℝ) := (v (historyTime s p.1, p.2) : ℂ)
  have hClock : Continuous (historyTime s) := (lipschitzWith_historyTime s).continuous
  have hV : Continuous V := Complex.continuous_ofReal.comp
    (hv.comp ((hClock.comp continuous_fst).prodMk continuous_snd))
  have hBound (p : ℝ × ℝ) : ‖V p‖ ≤ L := by
    simpa only [V, Complex.norm_real, Real.norm_eq_abs] using
      hvBound (historyTime s p.1) (historyTime_mem hs) p.2
  have hrAbs : ∀ᵐ u ∂volume.restrict (Ioc s 0), |r u| ≤ R := by
    filter_upwards [hrPos, hrBound] with u hp hB
    simpa only [abs_of_pos hp] using hB
  have hrOpen : AEMeasurable r (volume.restrict (Ioo s 0)) := by rwa [restrict_Ioo_eq_restrict_Ioc]
  have hθOpen : AEMeasurable θ (volume.restrict (Ioo s 0)) := by rwa [restrict_Ioo_eq_restrict_Ioc]
  have hrAbsOpen : ∀ᵐ u ∂volume.restrict (Ioo s 0), |r u| ≤ R := by rwa [restrict_Ioo_eq_restrict_Ioc]
  have hθRangeOpen : ∀ᵐ u ∂volume.restrict (Ioo s 0), θ u ∈ Icc (0 : ℝ) (3 / 2) := by
    rwa [restrict_Ioo_eq_restrict_Ioc]
  have hcOpen : Integrable c (volume.restrict (Ioo s 0)) := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact hc.1
  apply satisfiesDampedCylinderTests_of_compactAdjoint hV hL.le hBound hf hR hrOpen hθOpen
    hrAbsOpen hθRangeOpen hcOpen
  intro g hg
  exact adjointTestIdentity_of_eqOn_history
    (fun u hu x => by simp only [V, historyTime_eq_on (Ioo_subset_Icc_self hu)]) (hCompact g hg)

end

end DropFormation.Manuscript.AppE.Lemma01PairHistoryContradiction
