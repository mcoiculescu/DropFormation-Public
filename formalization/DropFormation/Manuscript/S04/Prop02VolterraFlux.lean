import DropFormation.Manuscript.S04.Lemma01SignedTail
import DropFormation.Manuscript.S04.Prop02Volterra

/-!
# Proposition 4.2, pairing the Volterra response with the signed flux

The integrable weighted flux allows Fubini on a finite time interval. The
inner spatial integral is exactly the signed kernel multiplied by the
fourth moment.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace DropFormation.Manuscript.S04.Prop02Volterra

open Similarity

/-- The signed spatial flux paired with `B` gives exactly the time convolution
with the kernel of Lemma 4.1, multiplied by the fourth moment. -/
theorem integral_responsePotentialFlux_mul_chartLinearResponse {δ σ : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) (hσ : 0 ≤ σ) {p : ℝ → ℝ} (hp : Continuous p) :
    (∫ y : ℝ, (y * deriv (responsePotential δ hδ) y) * chartLinearResponse δ hδ p σ y) =
      (∫ y : ℝ, momentIntegrand δ hδ 4 y) *
        ∫ r in (0 : ℝ)..σ, signedResponse δ hδ (σ - r) * p r := by
  let γ := responseRate δ
  let b := responseModulation δ hδ
  let E (r : ℝ) := Real.exp (-γ * (σ - r))
  let m := volume.restrict (Ioc (0 : ℝ) σ)
  let φ (y : ℝ) := y * deriv (responsePotential δ hδ) y
  let F (r y : ℝ) := p r * (φ y * b (E r * y))
  let j := ∫ y : ℝ, momentIntegrand δ hδ 4 y
  let a := (3 / δ - 1) / 2
  have hδ₀ : 0 < δ := by linarith
  have hδ₁ : 0 ≤ δ - 1 := by linarith
  have hν : 0 < 3 / δ - 1 := sub_pos.mpr ((lt_div_iff₀ hδ₀).mpr (by linarith))
  have ha : 0 < a := by dsimp [a]; linarith
  have hνa : a < 3 / δ - 1 := by dsimp [a]; linarith
  have ha₂ : a ≤ 2 := by
    have h : 3 / δ < 3 := (div_lt_iff₀ hδ₀).mpr (by linarith)
    dsimp [a]; linarith
  have hΓ : 0 < γ := responseRate_pos hδ
  have hJA : 0 < j := integral_inv_profile_pow_pos δ hδ 4 (by norm_num; linarith)
  have hA : Integrable (fun r => |p r| * (δ - 1)) m :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ).mp ((hp.abs.mul continuous_const).intervalIntegrable 0 σ)
  have hWeight : Integrable (fun y : ℝ => |y| ^ a * |φ y|) :=
    integrable_weighted_responsePotentialFlux hδ ha hνa
  have hMajor := hA.mul_prod hWeight
  have hφMeas : Measurable φ := measurable_id.mul (measurable_deriv _)
  have hCoord : Continuous (fun z : ℝ × ℝ => E z.1 * z.2) := by unfold E; fun_prop
  have hMeas : Measurable (Function.uncurry F) :=
    (hp.measurable.comp measurable_fst).mul ((hφMeas.comp measurable_snd).mul
      ((continuous_responseModulation δ hδ).measurable.comp hCoord.measurable))
  have hRestr : ∀ᵐ z ∂m.prod (volume : Measure ℝ), z.1 ∈ Ioc (0 : ℝ) σ :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).mpr <|
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => Eventually.of_forall (fun _ => hr)
  have hProd : Integrable (Function.uncurry F) (m.prod (volume : Measure ℝ)) := by
    refine hMajor.mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [hRestr] with z hz
    have hE₁ : E z.1 ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hΓ.le) (sub_nonneg.mpr hz.2))
    have hE₀ : 0 ≤ E z.1 := Real.exp_nonneg _
    have hb₀ : 0 ≤ b (E z.1 * z.2) := responseModulation_nonneg δ hδ (E z.1 * z.2)
    have hC := responseModulation_le_abs_rpow δ hδ (E z.1 * z.2) ha ha₂
    rw [abs_mul, abs_of_nonneg hE₀, Real.mul_rpow hE₀ (abs_nonneg _)] at hC
    have hb : b (E z.1 * z.2) ≤ (δ - 1) * |z.2| ^ a := by
      apply hC.trans
      apply mul_le_mul_of_nonneg_left _ hδ₁
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one hE₀ hE₁ ha.le)
        (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (one_mul _)
    change ‖p z.1 * (φ z.2 * b (E z.1 * z.2))‖ ≤ (|p z.1| * (δ - 1)) * (|z.2| ^ a * |φ z.2|)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb₀]
    calc
      _ ≤ |p z.1| * (|φ z.2| * ((δ - 1) * |z.2| ^ a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  have hPair : (∫ y : ℝ, φ y * chartLinearResponse δ hδ p σ y) =
      ∫ y : ℝ, ∫ r in Ioc (0 : ℝ) σ, F r y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change φ y * (∫ r in (0 : ℝ)..σ, p r * b (E r * y)) = ∫ r in Ioc (0 : ℝ) σ, F r y
    rw [intervalIntegral.integral_of_le hσ, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun r => by unfold F; ring)
  have hSwap := integral_integral_swap (f := F) hProd
  change (∫ r in Ioc (0 : ℝ) σ, ∫ y : ℝ, F r y) = ∫ y : ℝ, ∫ r in Ioc (0 : ℝ) σ, F r y at hSwap
  rw [hPair, ← hSwap, intervalIntegral.integral_of_le hσ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  change (∫ y : ℝ, F r y) = j * (signedResponse δ hδ (σ - r) * p r)
  unfold F signedResponse
  rw [integral_const_mul]
  let I := ∫ y : ℝ, signedResponseIntegrand δ hδ (σ - r) y
  change p r * I = j * (j⁻¹ * I * p r)
  calc
    p r * I = I * p r := mul_comm _ _
    _ = _ := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hJA.ne', one_mul]

end DropFormation.Manuscript.S04.Prop02Volterra
