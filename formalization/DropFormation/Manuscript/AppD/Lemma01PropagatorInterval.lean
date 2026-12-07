import DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The scalar evolution on a time interval

The exact frequency multiplier composes over adjacent intervals and
satisfies the forward and backward Fourier ordinary differential equations
almost everywhere in time.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.AppD.Lemma01PropagatorPhase

open DropFormation.Manuscript.AppD.Lemma01FrequencyBounds

noncomputable section

variable {a r θ : ℝ → ℝ} {s t R : ℝ}

theorem PhaseCoefficients.of_interval (hst : s ≤ t)
    (ha : IntervalIntegrable a volume s t) (hr : Measurable r) (hθ : Measurable θ)
    (ha₀ : ∀ u ∈ Icc s t, 0 ≤ a u)
    (hr₀ : ∀ u ∈ Icc s t, 0 < r u) (hrR : ∀ u ∈ Icc s t, r u ≤ R)
    (hθmem : ∀ u ∈ Icc s t, θ u ∈ Icc (0 : ℝ) (3 / 2)) :
    PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R := by
  have hmem : ∀ᵐ u ∂(volume.restrict (Ioc s t)), u ∈ Icc s t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hu => Ioc_subset_Icc_self hu
  have hs : s ∈ Icc s t := left_mem_Icc.mpr hst
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp ha,
    hmem.mono ha₀, hr.aemeasurable, hmem.mono hr₀, hmem.mono hrR,
    (hr₀ s hs).le.trans (hrR s hs), hθ.aemeasurable, hmem.mono hθmem⟩

theorem PhaseCoefficients.restrict_interval {u v : ℝ}
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (hsu : s ≤ u) (hvt : v ≤ t) : PhaseCoefficients (volume.restrict (Ioc u v)) a r θ R := by
  have hsub : Ioc u v ⊆ Ioc s t := Ioc_subset_Ioc hsu hvt
  have hm : volume.restrict (Ioc u v) ≤ volume.restrict (Ioc s t) := Measure.restrict_mono hsub le_rfl
  exact ⟨h.weight_integrable.mono_measure hm, ae_restrict_of_ae_restrict_of_subset hsub h.weight_nonneg,
    h.radius_measurable.mono_measure hm, ae_restrict_of_ae_restrict_of_subset hsub h.radius_pos,
    ae_restrict_of_ae_restrict_of_subset hsub h.radius_le, h.bound_nonneg,
    h.tension_measurable.mono_measure hm, ae_restrict_of_ae_restrict_of_subset hsub h.tension_mem⟩

def cylinderTimeCoefficient (a r θ : ℝ → ℝ) (k u : ℝ) : ℝ :=
  a u * extendedCylinderPsi (θ u) (r u * k)

theorem intervalIntegrable_cylinderTimeCoefficient (hst : s ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (k : ℝ) :
    IntervalIntegrable (cylinderTimeCoefficient a r θ k) volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (cylinderPhaseIntegrand_integrable h k)

theorem integratedCylinderPhase_adjacent {u : ℝ} (hsu : s ≤ u) (hut : u ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (k : ℝ) :
    integratedCylinderPhase (volume.restrict (Ioc s u)) a r θ k +
      integratedCylinderPhase (volume.restrict (Ioc u t)) a r θ k =
        integratedCylinderPhase (volume.restrict (Ioc s t)) a r θ k := by
  have hst := hsu.trans hut
  have hi := intervalIntegrable_cylinderTimeCoefficient hst h k
  have hleft : uIcc s u ⊆ uIcc s t := by
    rw [uIcc_of_le hsu, uIcc_of_le hst]
    exact Icc_subset_Icc_right hut
  have hright : uIcc u t ⊆ uIcc s t := by
    rw [uIcc_of_le hut, uIcc_of_le hst]
    exact Icc_subset_Icc_left hsu
  rw [integratedCylinderPhase_restrict_Ioc_eq_intervalIntegral a r θ hsu,
    integratedCylinderPhase_restrict_Ioc_eq_intervalIntegral a r θ hut,
    integratedCylinderPhase_restrict_Ioc_eq_intervalIntegral a r θ hst]
  exact intervalIntegral.integral_add_adjacent_intervals (hi.mono_set hleft) (hi.mono_set hright)

theorem evolutionMultiplier_adjacent {u : ℝ} (hsu : s ≤ u) (hut : u ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (k : ℝ) :
    evolutionMultiplier (volume.restrict (Ioc s u)) a r θ k *
      evolutionMultiplier (volume.restrict (Ioc u t)) a r θ k =
        evolutionMultiplier (volume.restrict (Ioc s t)) a r θ k := by
  unfold evolutionMultiplier
  rw [← Complex.ofReal_mul, ← Real.exp_add, ← neg_add, integratedCylinderPhase_adjacent hsu hut h k]

theorem evolutionMultiplier_ae_hasDerivAt_forward (hst : s ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (k : ℝ) :
    ∀ᵐ u ∂(volume.restrict (Ioo s t)),
      HasDerivAt (fun v => evolutionMultiplier (volume.restrict (Ioc s v)) a r θ k)
        (-(cylinderTimeCoefficient a r θ k u : ℂ) *
          evolutionMultiplier (volume.restrict (Ioc s u)) a r θ k) u := by
  have hd := (intervalIntegrable_cylinderTimeCoefficient hst h k).ae_hasDerivAt_integral
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioo] with u hu huI
  have huC : u ∈ uIcc s t := by rw [uIcc_of_le hst]; exact ⟨huI.1.le, huI.2.le⟩
  have hp := hu huC s left_mem_uIcc
  have heq : (fun v => evolutionMultiplier (volume.restrict (Ioc s v)) a r θ k) =ᶠ[𝓝 u]
      fun v => (Real.exp (-∫ w in s..v, cylinderTimeCoefficient a r θ k w) : ℂ) := by
    filter_upwards [Ioi_mem_nhds huI.1] with v hv
    simp only [evolutionMultiplier, cylinderTimeCoefficient,
      integratedCylinderPhase_restrict_Ioc_eq_intervalIntegral a r θ hv.le]
  have hf := hp.neg.exp.ofReal_comp.congr_of_eventuallyEq heq
  apply hf.congr_deriv
  rw [evolutionMultiplier, integratedCylinderPhase_restrict_Ioc_eq_intervalIntegral a r θ huI.1.le]
  simp only [Pi.neg_apply, cylinderTimeCoefficient]
  push_cast
  ring

theorem evolutionMultiplier_ae_hasDerivAt_backward (hst : s ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (k : ℝ) :
    ∀ᵐ u ∂(volume.restrict (Ioo s t)),
      HasDerivAt (fun v => evolutionMultiplier (volume.restrict (Ioc v t)) a r θ k)
        ((cylinderTimeCoefficient a r θ k u : ℂ) *
          evolutionMultiplier (volume.restrict (Ioc u t)) a r θ k) u := by
  have hd := (intervalIntegrable_cylinderTimeCoefficient hst h k).ae_hasDerivAt_integral
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioo] with u hu huI
  have huC : u ∈ uIcc s t := by rw [uIcc_of_le hst]; exact ⟨huI.1.le, huI.2.le⟩
  have hp := hu huC t right_mem_uIcc
  have heq : (fun v => evolutionMultiplier (volume.restrict (Ioc v t)) a r θ k) =ᶠ[𝓝 u]
      fun v => (Real.exp (∫ w in t..v, cylinderTimeCoefficient a r θ k w) : ℂ) := by
    filter_upwards [Iio_mem_nhds huI.2] with v hv
    rw [evolutionMultiplier, integratedCylinderPhase_restrict_Ioc_eq_intervalIntegral a r θ hv.le,
      intervalIntegral.integral_symm t v]
    simp only [neg_neg, cylinderTimeCoefficient]
  have hf := hp.exp.ofReal_comp.congr_of_eventuallyEq heq
  apply hf.congr_deriv
  rw [evolutionMultiplier, integratedCylinderPhase_restrict_Ioc_eq_intervalIntegral a r θ huI.2.le,
    intervalIntegral.integral_symm t u]
  simp only [neg_neg, cylinderTimeCoefficient]
  push_cast
  ring

end

end DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
