import DropFormation.Manuscript.AppC.Lemma05CylinderSymbol
import DropFormation.Manuscript.AppC.Lemma05TimeMultiplier
import DropFormation.Manuscript.AppD.Lemma01PropagatorAnalytic

/-!
# Smooth frequency dependence of the C.5 multiplier

The phase is a sum of time integrals of the two analytic cylinder symbols.
The bounded time-dependent dilation lets each integral use the same local
analyticity argument as the cylinder propagator of Appendix D.
-/

namespace DropFormation.Manuscript.AppC.Lemma05CylinderAnalytic

open Filter MeasureTheory Set
open scoped ContDiff
open Lemma04Strip Lemma05CylinderSymbol Lemma05TimeMultiplier
open DropFormation.Manuscript.AppD.Lemma01PropagatorAnalytic

noncomputable section

/-- The exponential of the integrated cylinder symbol is analytic at each
real frequency for measurable admissible time coefficients. -/
theorem analyticAt_timeMultiplier_dilatedSymbol {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R e scale : ℝ → ℝ} {K lo : ℝ} (hlo : 0 < lo)
    (hR : AEMeasurable R μ) (he : AEMeasurable e μ) (hDilation : AEMeasurable scale μ)
    (hParams : ∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ lo ≤ scale r)
    (k : ℝ) : AnalyticAt ℝ (timeMultiplier μ (fun r => dilatedSymbol (R r) (e r) (scale r))) k := by
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  let bΩ (r : ℝ) : ℂ := (R r : ℂ)⁻¹
  let bBe (r : ℝ) : ℂ := (e r : ℂ)
  let ρ (r : ℝ) : ℝ := R r / scale r
  let fBe (z : ℂ) := extendedBe z - 1 / 2
  have hbΩ : Integrable bΩ μ := by
    refine (integrable_const (2 : ℝ)).mono'
      (Complex.continuous_ofReal.measurable.comp_aemeasurable hR).inv.aestronglyMeasurable ?_
    filter_upwards [hParams] with r hr
    have hR₀ : 0 < R r := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hr.1.1
    change ‖(R r : ℂ)⁻¹‖ ≤ 2
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀, ← one_div]
    exact (div_le_iff₀ hR₀).mpr (by linarith only [hr.1.1])
  have hbBe : Integrable bBe μ := by
    refine (integrable_const K).mono'
      (Complex.continuous_ofReal.measurable.comp_aemeasurable he).aestronglyMeasurable ?_
    filter_upwards [hParams] with r hr
    simpa only [bBe, Complex.norm_real, Real.norm_eq_abs] using hr.2.1
  have hρ : AEMeasurable ρ μ := hR.div hDilation
  have hρB : ∀ᵐ r ∂μ, ρ r ∈ Icc (0 : ℝ) (2 / lo) := by
    filter_upwards [hParams] with r hr
    have hDilation₀ : 0 < scale r := hlo.trans_le hr.2.2
    have hR₀ : 0 ≤ R r := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hr.1.1
    exact ⟨div_nonneg hR₀ hDilation₀.le, (div_le_div_of_nonneg_right hr.1.2 hDilation₀.le).trans
      (div_le_div_of_nonneg_left zero_le_two hlo hr.2.2)⟩
  have hfBe : AnalyticOnNhd ℂ fBe {z : ℂ | |z.im| < ε} :=
    hBe.sub analyticOnNhd_const
  have hb : 0 ≤ 2 / lo := div_nonneg zero_le_two hlo.le
  have hΩInt (x : ℝ) := scaled_integral_analytic hbΩ hρ hρB hb hε hΩ x
  have hBeInt (x : ℝ) := scaled_integral_analytic hbBe hρ hρB hb hε hfBe x
  let F (z : ℂ) := (∫ r, bΩ r * extendedOmega ((ρ r : ℂ) * z) ∂μ) +
    ∫ r, bBe r * fBe ((ρ r : ℂ) * z) ∂μ
  have hF : AnalyticAt ℂ F (k : ℂ) := (hΩInt k).2.add (hBeInt k).2
  have hEq : (fun x : ℝ => F (x : ℂ)) = integratedSymbol μ (fun r => dilatedSymbol (R r) (e r) (scale r)) := by
    funext x
    unfold F integratedSymbol
    rw [← integral_add (hΩInt x).1 (hBeInt x).1]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by
      have hArg : (ρ r : ℂ) * (x : ℂ) = (R r : ℂ) * ((x / scale r : ℝ) : ℂ) := by
        simp only [ρ, Complex.ofReal_div]
        simp only [div_eq_mul_inv]
        ring
      change bΩ r * extendedOmega ((ρ r : ℂ) * (x : ℂ)) +
        bBe r * fBe ((ρ r : ℂ) * (x : ℂ)) = dilatedSymbol (R r) (e r) (scale r) x
      simp only [hArg, bΩ, bBe, fBe, dilatedSymbol, cylinderMultiplier]
  unfold timeMultiplier
  rw [← hEq]
  exact ((hF.cexp').restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt k)

/-- Frequency cutoffs times the time multiplier are smooth before taking their inverse transforms. -/
theorem contDiff_timeMultiplier_dilatedSymbol {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R e scale : ℝ → ℝ} {K lo : ℝ} (hlo : 0 < lo)
    (hR : AEMeasurable R μ) (he : AEMeasurable e μ) (hDilation : AEMeasurable scale μ)
    (hParams : ∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ lo ≤ scale r)
    (n : ℕ∞ω) : ContDiff ℝ n (timeMultiplier μ (fun r => dilatedSymbol (R r) (e r) (scale r))) :=
  contDiff_iff_contDiffAt.mpr fun k =>
    (analyticAt_timeMultiplier_dilatedSymbol hlo hR he hDilation hParams k).contDiffAt

end

end DropFormation.Manuscript.AppC.Lemma05CylinderAnalytic
