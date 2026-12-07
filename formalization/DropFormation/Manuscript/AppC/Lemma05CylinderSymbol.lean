import DropFormation.Manuscript.AppC.Lemma04Strip
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The dilated time-dependent cylinder symbol in Lemma C.5

The physical frequency is divided by the dilation. The real-frequency
symbol and its derivative are measurable under measurable radius, strain,
and dilation coefficients.
-/

namespace DropFormation.Manuscript.AppC.Lemma05CylinderSymbol

open MeasureTheory Set
open Lemma04Strip

noncomputable section

/-- The frequency symbol after applying the moving-window dilation. -/
def dilatedSymbol (R e scale k : ℝ) : ℂ :=
  cylinderMultiplier R e ((k / scale : ℝ) : ℂ)

/-- The explicit real-frequency derivative of the dilated symbol. -/
def dilatedSymbolDerivative (R e scale k : ℝ) : ℂ :=
  let x := R * (k / scale)
  (((R : ℂ)⁻¹ * (deriv extendedOmega (x : ℂ) * (R : ℂ))) +
    (e : ℂ) * (deriv extendedBe (x : ℂ) * (R : ℂ))) * (scale : ℂ)⁻¹

private theorem continuous_realTrace_of_strip {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : AnalyticOnNhd ℂ f {z : ℂ | |z.im| < ε}) :
    Continuous (fun x : ℝ => f (x : ℂ)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx : (x : ℂ) ∈ {z : ℂ | |z.im| < ε} := by simpa using hε
  exact (hf _ hx).continuousAt.comp Complex.continuous_ofReal.continuousAt

/-- The four real traces used in differentiating the cylinder symbol. -/
private theorem continuous_realTraces :
    Continuous (fun x : ℝ => extendedOmega (x : ℂ)) ∧
    Continuous (fun x : ℝ => extendedBe (x : ℂ)) ∧
    Continuous (fun x : ℝ => deriv extendedOmega (x : ℂ)) ∧
    Continuous (fun x : ℝ => deriv extendedBe (x : ℂ)) := by
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  exact ⟨continuous_realTrace_of_strip hε hΩ, continuous_realTrace_of_strip hε hBe,
    continuous_realTrace_of_strip hε hΩ.deriv, continuous_realTrace_of_strip hε hBe.deriv⟩

/-- Differentiating the cylinder formula at a real frequency uses only the two radial traces. -/
private theorem hasDerivAt_cylinderMultiplier_ofReal (R e x : ℝ) :
    HasDerivAt (cylinderMultiplier R e)
      ((R : ℂ)⁻¹ * (deriv extendedOmega ((R * x : ℝ) : ℂ) * (R : ℂ)) +
        (e : ℂ) * (deriv extendedBe ((R * x : ℝ) : ℂ) * (R : ℂ))) (x : ℂ) := by
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  have hx : ((R * x : ℝ) : ℂ) ∈ {z : ℂ | |z.im| < ε} := by simpa using hε
  have hK : HasDerivAt (fun z : ℂ => (R : ℂ) * z) (R : ℂ) (x : ℂ) :=
    hasDerivAt_const_mul (R : ℂ)
  have hΩ' := (hΩ _ hx).differentiableAt.hasDerivAt
  have hBe' := (hBe _ hx).differentiableAt.hasDerivAt
  rw [Complex.ofReal_mul] at hΩ' hBe'
  have hdΩ := hΩ'.comp (x : ℂ) hK
  have hdBe := hBe'.comp (x : ℂ) hK
  unfold cylinderMultiplier
  rw [Complex.ofReal_mul]
  exact (hdΩ.const_mul (R : ℂ)⁻¹).fun_add ((hdBe.sub_const (1 / 2 : ℂ)).const_mul (e : ℂ))

/-- The real frequency derivative of the dilated cylinder symbol. -/
theorem hasDerivAt_dilatedSymbol (R e scale k : ℝ) :
    HasDerivAt (dilatedSymbol R e scale) (dilatedSymbolDerivative R e scale k) k := by
  have hDiv : HasDerivAt (fun x : ℝ => x / scale) scale⁻¹ k := by
    simpa only [one_div, id_eq] using (hasDerivAt_id k).div_const scale
  have hi : HasDerivAt (fun x : ℝ => (↑(x / scale) : ℂ)) ((scale : ℂ)⁻¹) k := by
    simpa only [Complex.ofReal_inv] using hDiv.ofReal_comp
  exact (hasDerivAt_cylinderMultiplier_ofReal R e (k / scale)).comp k hi

/-- The derivative agrees with the complex cylinder derivative composed with the dilation. -/
theorem dilatedSymbolDerivative_eq (R e scale k : ℝ) :
    dilatedSymbolDerivative R e scale k =
      deriv (cylinderMultiplier R e) ((k / scale : ℝ) : ℂ) * (scale : ℂ)⁻¹ := by
  rw [dilatedSymbolDerivative, (hasDerivAt_cylinderMultiplier_ofReal R e (k / scale)).deriv]

/-- Measurable time coefficients give a measurable symbol on each frequency. -/
theorem aemeasurable_dilatedSymbol {μ : Measure ℝ} {R e scale : ℝ → ℝ}
    (hR : AEMeasurable R μ) (he : AEMeasurable e μ) (hDilation : AEMeasurable scale μ) (k : ℝ) :
    AEMeasurable (fun t => dilatedSymbol (R t) (e t) (scale t) k) μ := by
  have hRc := Complex.continuous_ofReal.measurable.comp_aemeasurable hR
  have hec := Complex.continuous_ofReal.measurable.comp_aemeasurable he
  have hx := hR.mul (aemeasurable_const.div hDilation : AEMeasurable (fun t => k / scale t) μ)
  obtain ⟨hΩ, hBe, _, _⟩ := continuous_realTraces
  unfold dilatedSymbol cylinderMultiplier
  simp only [← Complex.ofReal_mul]
  exact (hRc.inv.mul (hΩ.measurable.comp_aemeasurable hx)).add
    (hec.mul ((hBe.measurable.comp_aemeasurable hx).sub
      (aemeasurable_const (b := (1 / 2 : ℂ)))))

/-- The first frequency derivative is measurable under the same time hypotheses. -/
theorem aemeasurable_dilatedSymbolDerivative {μ : Measure ℝ} {R e scale : ℝ → ℝ}
    (hR : AEMeasurable R μ) (he : AEMeasurable e μ) (hDilation : AEMeasurable scale μ) (k : ℝ) :
    AEMeasurable (fun t => dilatedSymbolDerivative (R t) (e t) (scale t) k) μ := by
  have hRc := Complex.continuous_ofReal.measurable.comp_aemeasurable hR
  have hec := Complex.continuous_ofReal.measurable.comp_aemeasurable he
  have hScaleComplex := Complex.continuous_ofReal.measurable.comp_aemeasurable hDilation
  have hx := hR.mul (aemeasurable_const.div hDilation : AEMeasurable (fun t => k / scale t) μ)
  obtain ⟨_, _, hΩ, hBe⟩ := continuous_realTraces
  exact ((hRc.inv.mul ((hΩ.measurable.comp_aemeasurable hx).mul hRc)).add
    (hec.mul ((hBe.measurable.comp_aemeasurable hx).mul hRc))).mul hScaleComplex.inv

end

end DropFormation.Manuscript.AppC.Lemma05CylinderSymbol
