import DropFormation.Manuscript.AppD.Lemma01IntegratedScale
import DropFormation.Manuscript.AppD.Lemma01SymbolDerivativeBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Time integration of the phase in Lemma D.1

The frequency derivative can pass under the time integral because the radius
is bounded and the entire real phase has a bounded first derivative. The
weighted derivative retains the comparison with the integrated scale.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.AppD.Lemma01PropagatorPhase

open DropFormation.Manuscript.AppD.Lemma01FrequencyBounds
open DropFormation.Manuscript.AppD.Lemma01FrequencyScale
open DropFormation.Manuscript.AppD.Lemma01IntegratedScale

noncomputable section

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {a r θ : T → ℝ} {R : ℝ}

/-- The time coefficients on the interval measure, stated up to null sets. -/
structure PhaseCoefficients (μ : Measure T) (a r θ : T → ℝ) (R : ℝ) : Prop where
  weight_integrable : Integrable a μ
  weight_nonneg : 0 ≤ᵐ[μ] a
  radius_measurable : AEMeasurable r μ
  radius_pos : ∀ᵐ t ∂μ, 0 < r t
  radius_le : ∀ᵐ t ∂μ, r t ≤ R
  bound_nonneg : 0 ≤ R
  tension_measurable : AEMeasurable θ μ
  tension_mem : ∀ᵐ t ∂μ, θ t ∈ Icc (0 : ℝ) (3 / 2)

def integratedCylinderPhase (μ : Measure T) (a r θ : T → ℝ) (k : ℝ) : ℝ :=
  ∫ t, a t * extendedCylinderPsi (θ t) (r t * k) ∂μ

def evolutionMultiplier (μ : Measure T) (a r θ : T → ℝ) (k : ℝ) : ℂ :=
  (Real.exp (-integratedCylinderPhase μ a r θ k) : ℂ)

@[simp] theorem integratedCylinderPhase_zero : integratedCylinderPhase μ a r θ 0 = 0 := by
  simp [integratedCylinderPhase, extendedCylinderPsi_zero]

theorem integratedCylinderPhase_neg (k : ℝ) :
    integratedCylinderPhase μ a r θ (-k) = integratedCylinderPhase μ a r θ k := by
  simp [integratedCylinderPhase, mul_neg, extendedCylinderPsi_neg]

theorem integratedCylinderPhase_restrict_Ioc_eq_intervalIntegral (a r θ : ℝ → ℝ) {s t : ℝ}
    (hst : s ≤ t) (k : ℝ) :
    integratedCylinderPhase (volume.restrict (Ioc s t)) a r θ k =
      ∫ u in s..t, a u * extendedCylinderPsi (θ u) (r u * k) := by
  simp only [integratedCylinderPhase, intervalIntegral.integral_of_le hst]

theorem evolutionMultiplier_eq_one_of_mass_zero (ha : Integrable a μ) (ha₀ : 0 ≤ᵐ[μ] a)
    (hmass : (∫ t, a t ∂μ) = 0) :
    evolutionMultiplier μ a r θ = fun _ => 1 := by
  have hzero := (integral_eq_zero_iff_of_nonneg_ae ha₀ ha).mp hmass
  funext k
  have hphase : integratedCylinderPhase μ a r θ k = 0 := by
    unfold integratedCylinderPhase
    have heq : (fun t => a t * extendedCylinderPsi (θ t) (r t * k)) =ᵐ[μ] fun _ => 0 :=
      hzero.mono fun t ht => by simp [ht]
    rw [integral_congr_ae heq, integral_zero]
  simp [evolutionMultiplier, hphase]

private theorem phi_scaled_abs {r k : ℝ} (hr : 0 ≤ r) :
    min ((r * k) ^ 2) |r * k| = phi (r * |k|) := by
  simp [phi, abs_mul, abs_of_nonneg hr, mul_pow]

private theorem integrand_measurable (h : PhaseCoefficients μ a r θ R) (k : ℝ) :
    AEStronglyMeasurable (fun t => a t * extendedCylinderPsi (θ t) (r t * k)) μ :=
  (h.weight_integrable.aemeasurable.mul
    (continuous_extendedCylinderPsi.measurable.comp_aemeasurable
      (h.tension_measurable.prodMk (h.radius_measurable.mul_const k)))).aestronglyMeasurable

private theorem deriv_integrand_measurable (h : PhaseCoefficients μ a r θ R) (k : ℝ) :
    AEStronglyMeasurable (fun t => a t * (r t * deriv (extendedCylinderPsi (θ t)) (r t * k))) μ :=
  (h.weight_integrable.aemeasurable.mul (h.radius_measurable.mul
    (continuous_deriv_extendedCylinderPsi.measurable.comp_aemeasurable
      (h.tension_measurable.prodMk (h.radius_measurable.mul_const k))))).aestronglyMeasurable

theorem cylinderPhaseIntegrand_integrable (h : PhaseCoefficients μ a r θ R) (k : ℝ) :
    Integrable (fun t => a t * extendedCylinderPsi (θ t) (r t * k)) μ := by
  obtain ⟨c, hc, C, hC, hbound⟩ := extendedCylinderPsi_frequency_bounds
  apply (h.weight_integrable.norm.const_mul (C * (R * |k|))).mono' (integrand_measurable h k)
  filter_upwards [h.radius_pos, h.radius_le, h.tension_mem] with t hrt htR hθt
  obtain ⟨hl, hu, _⟩ := hbound (θ t) (r t * k) hθt.1 hθt.2
  have hp : 0 ≤ extendedCylinderPsi (θ t) (r t * k) :=
    (mul_nonneg hc.le (le_min (sq_nonneg _) (abs_nonneg _))).trans hl
  rw [norm_mul, Real.norm_of_nonneg hp]
  calc
    _ ≤ ‖a t‖ * (C * |r t * k|) :=
      mul_le_mul_of_nonneg_left (hu.trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)) (norm_nonneg _)
    _ ≤ ‖a t‖ * (C * (R * |k|)) := by
      rw [abs_mul, abs_of_pos hrt]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right htR (abs_nonneg _)) hC.le) (norm_nonneg _)
    _ = _ := mul_comm _ _

private theorem abs_deriv_le_of_weighted_le {θ₀ x C : ℝ} (hC : 0 ≤ C)
    (hbound : |x * deriv (extendedCylinderPsi θ₀) x| ≤ C * min (x ^ 2) |x|) :
    |deriv (extendedCylinderPsi θ₀) x| ≤ C := by
  by_cases hx : x = 0
  · simpa [hx, deriv_extendedCylinderPsi_zero] using hC
  · have hb := hbound.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
    rw [abs_mul, mul_comm C] at hb
    exact le_of_mul_le_mul_left hb (abs_pos.mpr hx)

theorem integratedCylinderPhase_hasDerivAt (h : PhaseCoefficients μ a r θ R) (k : ℝ) :
    Integrable (fun t => a t * (r t * deriv (extendedCylinderPsi (θ t)) (r t * k))) μ ∧
    HasDerivAt (integratedCylinderPhase μ a r θ)
      (∫ t, a t * (r t * deriv (extendedCylinderPsi (θ t)) (r t * k)) ∂μ) k := by
  obtain ⟨_, _, C, hC, hbound⟩ := extendedCylinderPsi_frequency_bounds
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => a t * extendedCylinderPsi (θ t) (r t * x))
    (F' := fun x t => a t * (r t * deriv (extendedCylinderPsi (θ t)) (r t * x)))
    (s := univ) (bound := fun t => (R * C) * ‖a t‖) univ_mem
      (Eventually.of_forall (integrand_measurable h)) (cylinderPhaseIntegrand_integrable h k)
      (deriv_integrand_measurable h k) ?_ (h.weight_integrable.norm.const_mul (R * C)) ?_
  · filter_upwards [h.radius_pos, h.radius_le, h.tension_mem] with t hrt htR hθt
    intro x _
    have hb := abs_deriv_le_of_weighted_le hC.le (hbound (θ t) (r t * x) hθt.1 hθt.2).2.2
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hrt.le, Real.norm_eq_abs (deriv _ _), mul_comm (R * C)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul htR hb (abs_nonneg _) h.bound_nonneg) (norm_nonneg _)
  · exact Eventually.of_forall fun t x _ => by
      have hψ := (analyticAt_extendedCylinderPsi (θ t) (r t * x)).differentiableAt.hasDerivAt
      have hd := ((hasDerivAt_id x).const_mul (r t))
      apply ((hψ.comp x hd).const_mul (a t)).congr_deriv
      ring

theorem integratedCylinderPhase_bounds (h : PhaseCoefficients μ a r θ R)
    {c C : ℝ} (hbound : ∀ θ₀ x : ℝ, 0 ≤ θ₀ → θ₀ ≤ 3 / 2 →
      c * min (x ^ 2) |x| ≤ extendedCylinderPsi θ₀ x ∧
      extendedCylinderPsi θ₀ x ≤ C * min (x ^ 2) |x| ∧
      |x * deriv (extendedCylinderPsi θ₀) x| ≤ C * min (x ^ 2) |x|) (k : ℝ) :
    c * integratedScale μ a r |k| ≤ integratedCylinderPhase μ a r θ k ∧
    integratedCylinderPhase μ a r θ k ≤ C * integratedScale μ a r |k| ∧
    |k * deriv (integratedCylinderPhase μ a r θ) k| ≤ C * integratedScale μ a r |k| := by
  have hφ := integrable_integratedScale_integrand h.weight_integrable h.radius_measurable
    (h.radius_pos.mono fun _ hr => hr.le) h.radius_le |k|
  have hψ := cylinderPhaseIntegrand_integrable h k
  have hd := integratedCylinderPhase_hasDerivAt h k
  constructor
  · rw [integratedCylinderPhase, integratedScale, ← integral_const_mul]
    apply integral_mono_ae (hφ.const_mul c) hψ
    filter_upwards [h.weight_nonneg, h.radius_pos, h.tension_mem] with t hat hrt hθt
    simpa only [phi_scaled_abs hrt.le, mul_left_comm (a t)] using
      mul_le_mul_of_nonneg_left (hbound (θ t) (r t * k) hθt.1 hθt.2).1 hat
  constructor
  · rw [integratedCylinderPhase, integratedScale, ← integral_const_mul]
    apply integral_mono_ae hψ (hφ.const_mul C)
    filter_upwards [h.weight_nonneg, h.radius_pos, h.tension_mem] with t hat hrt hθt
    simpa only [phi_scaled_abs hrt.le, mul_left_comm (a t)] using
      mul_le_mul_of_nonneg_left (hbound (θ t) (r t * k) hθt.1 hθt.2).2.1 hat
  · rw [hd.2.deriv, ← integral_const_mul, ← Real.norm_eq_abs, integratedScale, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hd.1.const_mul k).norm
      (hφ.const_mul C) ?_)
    filter_upwards [h.weight_nonneg, h.radius_pos, h.tension_mem] with t hat hrt hθt
    have heq : k * (a t * (r t * deriv (extendedCylinderPsi (θ t)) (r t * k))) =
        a t * ((r t * k) * deriv (extendedCylinderPsi (θ t)) (r t * k)) := by ring
    rw [heq, norm_mul, Real.norm_of_nonneg hat, Real.norm_eq_abs]
    simpa only [phi_scaled_abs hrt.le, mul_left_comm (a t)] using
      mul_le_mul_of_nonneg_left (hbound (θ t) (r t * k) hθt.1 hθt.2).2.2 hat

end

end DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
