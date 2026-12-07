import DropFormation.Manuscript.AppC.Prop01GraphChange

/-!
# Square integrability under the ordinary graph pullback

The ordinary pullback uses the inverse volume density `(R/h)^2` in its
square integral. The derivative additionally acquires a factor `DΘ`.
-/

namespace DropFormation.Manuscript.AppC.Prop01GraphL2

open MeasureTheory Set
open AppA.Lemma01Piola (jacobian)
open Prop01GraphChange

noncomputable section

theorem inverseJacobian {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hh : ∀ z, 0 < h z) (y : Cartesian) :
    jacobian (graphChart hR hc.continuous hh).symm y = (R / h (y 2)) ^ 2 := by
  let Θ := graphChart hR hc.continuous hh
  obtain ⟨x, rfl⟩ := Θ.surjective y
  change jacobian Θ.symm (Θ x) = (R / h (x 2)) ^ 2
  rw [jacobian, fderiv_graphChart_symm_image hR hc hh x, inverseDifferential,
    det_radialDifferential, abs_of_nonneg (sq_nonneg _)]

/-- Change of variables for an arbitrary square-integrable ordinary pullback. -/
theorem memLp_graphPullback {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hh : ∀ z, 0 < h z) {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    {u : Cartesian → E} (hu : Measurable u) (hu₂ : MemLp u 2 (volume.restrict Ω))
    {C : ℝ} (hC : ∀ y ∈ Ω, (R / h (y 2)) ^ 2 ≤ C) :
    let Θ := graphChart hR hc.continuous hh
    MemLp (u ∘ Θ) 2 (volume.restrict (Θ ⁻¹' Ω)) ∧
      (∫ x in Θ ⁻¹' Ω, ‖u (Θ x)‖ ^ 2) ≤ C * (∫ y in Ω, ‖u y‖ ^ 2) := by
  dsimp only
  let Θ := graphChart hR hc.continuous hh
  let F := Θ.symm
  let g (x : Cartesian) : ℝ := ‖u (Θ x)‖ ^ 2
  let E₀ (y : Cartesian) : ℝ := jacobian F y * ‖u y‖ ^ 2
  have hF : ContDiff ℝ 1 F := graphChart_symm_contDiff hR hc hh
  have hImage : F '' Ω = Θ ⁻¹' Ω := Θ.toEquiv.image_symm_eq_preimage Ω
  have hMeas : Measurable E₀ :=
    ((ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).abs.measurable).mul
      (hu.norm.pow_const 2)
  have hInt : IntegrableOn (fun y => ‖u y‖ ^ 2) Ω :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu₂
  have hPoint (y : Cartesian) (hy : y ∈ Ω) : E₀ y ≤ C * ‖u y‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_right ((inverseJacobian hR hc hh y).trans_le (hC y hy)) (sq_nonneg _)
  have hDensity : IntegrableOn E₀ Ω := by
    apply (hInt.const_mul C).mono' hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hΩ] with y hy
    rw [Real.norm_eq_abs]
    change |jacobian F y * ‖u y‖ ^ 2| ≤ C * ‖u y‖ ^ 2
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact hPoint y hy
  have hDer (x : Cartesian) (_ : x ∈ Ω) :
      HasFDerivWithinAt F (fderiv ℝ F x) Ω x :=
    (hF.differentiable_one x).hasFDerivAt.hasFDerivWithinAt
  have hCOV (y : Cartesian) : jacobian F y • g (F y) = E₀ y := by
    simp only [g, F, E₀, Homeomorph.apply_symm_apply, smul_eq_mul]
  have hPulled : IntegrableOn g (F '' Ω) := by
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hΩ hDer F.injective.injOn
      g).2
    change IntegrableOn (fun y => jacobian F y • g (F y)) Ω
    simpa only [hCOV] using hDensity
  constructor
  · change MemLp (u ∘ Θ) 2 (volume.restrict (Θ ⁻¹' Ω))
    rw [← hImage]
    exact (memLp_two_iff_integrable_sq_norm (hu.comp Θ.continuous.measurable).aestronglyMeasurable).2 hPulled
  · change (∫ x in Θ ⁻¹' Ω, g x) ≤ _
    rw [← hImage, integral_image_eq_integral_abs_det_fderiv_smul volume hΩ hDer F.injective.injOn,
      ← integral_const_mul]
    change (∫ y in Ω, jacobian F y • g (F y)) ≤ ∫ y in Ω, C * ‖u y‖ ^ 2
    simp_rw [hCOV]
    exact setIntegral_mono_on hDensity (hInt.const_mul C) hΩ hPoint

/-- Square integrability of the chain-rule derivative follows from the
inverse volume bound and a bound on `DΘ` on the reference cut. -/
theorem memLp_graphPullback_gradient {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hh : ∀ z, 0 < h z) {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    {D : Cartesian → Cartesian →L[ℝ] Cartesian} (hD : Measurable D)
    (hD₂ : MemLp D 2 (volume.restrict Ω)) {C B : ℝ}
    (hC : ∀ y ∈ Ω, (R / h (y 2)) ^ 2 ≤ C)
    (hB : ∀ x ∈ (graphChart hR hc.continuous hh) ⁻¹' Ω, ‖differential R h x‖ ≤ B) :
    let Θ := graphChart hR hc.continuous hh
    MemLp (fun x => (D (Θ x)).comp (differential R h x)) 2 (volume.restrict (Θ ⁻¹' Ω)) := by
  dsimp only
  let Θ := graphChart hR hc.continuous hh
  let U := Θ ⁻¹' Ω
  have hU : MeasurableSet U := hΩ.preimage Θ.continuous.measurable
  have hDiffEq : differential R h = fderiv ℝ Θ := funext fun x =>
    (hasFDerivAt_graphChart hR hc.continuous hh (hc.differentiable_one (x 2))).fderiv.symm
  have hDiff : Continuous (differential R h) := by
    rw [hDiffEq]
    exact (graphChart_contDiff hR hc hh).continuous_fderiv one_ne_zero
  let Tens := Cartesian →L[ℝ] Cartesian
  have hPair : Continuous (fun p : Tens × Tens => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  have hMeas : Measurable (fun x => (D (Θ x)).comp (differential R h x)) :=
    hPair.measurable.comp ((hD.comp Θ.continuous.measurable).prodMk hDiff.measurable)
  have hD₀ : MemLp (D ∘ Θ) 2 (volume.restrict U) := (memLp_graphPullback hR hc hh hΩ hD hD₂ hC).1
  apply (hD₀.norm.mul_const B).mono' hMeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hU] with x hx
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _))

end

end DropFormation.Manuscript.AppC.Prop01GraphL2
