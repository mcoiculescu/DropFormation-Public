import DropFormation.Manuscript.AppD.Lemma01AngularFrequency
import DropFormation.Manuscript.AppD.Lemma01FrequencyTestInjective
import DropFormation.Manuscript.AppD.Lemma01PropagatorAnalytic
import DropFormation.Manuscript.AppD.Lemma01PropagatorInterval

/-!
# Time composition of the propagator in Lemma D.1

The phase is additive over adjacent intervals. Compact-frequency tests
transfer this identity to the bounded convolution operators.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff

namespace DropFormation.Manuscript.AppD.Lemma01

open DropFormation.Manuscript.AppD.Lemma01Convolution
open DropFormation.Manuscript.AppD.Lemma01FrequencyTestInjective
open DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
open DropFormation.Manuscript.AppD.Lemma01PropagatorAnalytic

theorem cylinderPropagator_diagonal {s R : ℝ} {a r θ : ℝ → ℝ}
    (h : PhaseCoefficients (volume.restrict (Ioc s s)) a r θ R) :
    cylinderPropagator h = ContinuousLinearMap.id ℂ LInf :=
  cylinderPropagator_of_mass_zero h (by simp)

theorem cylinderPropagator_adjacent_pairing {s u t R : ℝ} {a r θ : ℝ → ℝ}
    (hsu : s ≤ u) (hut : u ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (f : LInf) (φ : 𝓢(ℝ, ℂ)) (hφ : HasCompactSupport (φ : ℝ → ℂ)) :
    let h₁ := h.restrict_interval (u := s) (v := u) le_rfl hut
    let h₂ := h.restrict_interval (u := u) (v := t) hsu le_rfl
    (∫ x : ℝ, (cylinderPropagator h₂ (cylinderPropagator h₁ f)) x * 𝓕 (φ : ℝ → ℂ) x) =
      ∫ x : ℝ, (cylinderPropagator h f) x * 𝓕 (φ : ℝ → ℂ) x := by
  intro h₁ h₂
  let m₂ := evolutionMultiplier (volume.restrict (Ioc u t)) a r θ
  let m₁ := evolutionMultiplier (volume.restrict (Ioc s u)) a r θ
  have hc : HasCompactSupport (fun k : ℝ => m₂ k * φ k) := hφ.mul_left
  have hd : ContDiff ℝ ∞ (fun k : ℝ => m₂ k * φ k) :=
    (contDiff_evolutionMultiplier h₂ ∞).mul (φ.smooth ⊤)
  let ψ : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hd
  let m := evolutionMultiplier (volume.restrict (Ioc s t)) a r θ
  have hprod : (fun k : ℝ => m₁ k * (m₂ k * φ k)) = fun k : ℝ => m k * φ k := by
    funext k
    rw [← mul_assoc]
    congr 1
    exact evolutionMultiplier_adjacent hsu hut h k
  calc
    _ = ∫ x : ℝ, (cylinderPropagator h₁ f) x * 𝓕 (ψ : ℝ → ℂ) x :=
      cylinderPropagator_fourier_pairing h₂ (cylinderPropagator h₁ f) φ
    _ = ∫ x : ℝ, f x * 𝓕 (fun k : ℝ => m₁ k * (m₂ k * φ k)) x :=
      cylinderPropagator_fourier_pairing h₁ f ψ
    _ = ∫ x : ℝ, f x * 𝓕 (fun k : ℝ => m k * φ k) x := by rw [hprod]
    _ = _ := (cylinderPropagator_fourier_pairing h f φ).symm

theorem cylinderPropagator_adjacent_apply {s u t R : ℝ} {a r θ : ℝ → ℝ}
    (hsu : s ≤ u) (hut : u ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (f : LInf) :
    let h₁ := h.restrict_interval (u := s) (v := u) le_rfl hut
    let h₂ := h.restrict_interval (u := u) (v := t) hsu le_rfl
    cylinderPropagator h₂ (cylinderPropagator h₁ f) = cylinderPropagator h f := by
  exact eq_of_compact_frequency_tests fun φ hφ => cylinderPropagator_adjacent_pairing hsu hut h f φ hφ

theorem angularFrequencyPropagator_diagonal {s R : ℝ} {a r θ : ℝ → ℝ}
    (h : PhaseCoefficients (volume.restrict (Ioc s s)) a r θ R) :
    angularFrequencyPropagator h = ContinuousLinearMap.id ℂ LInf :=
  cylinderPropagator_diagonal (h.scale_radius (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos))

theorem angularFrequencyPropagator_adjacent_apply {s u t R : ℝ} {a r θ : ℝ → ℝ}
    (hsu : s ≤ u) (hut : u ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (f : LInf) :
    let h₁ := h.restrict_interval (u := s) (v := u) le_rfl hut
    let h₂ := h.restrict_interval (u := u) (v := t) hsu le_rfl
    angularFrequencyPropagator h₂ (angularFrequencyPropagator h₁ f) =
      angularFrequencyPropagator h f :=
  cylinderPropagator_adjacent_apply hsu hut
    (h.scale_radius (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)) f

end DropFormation.Manuscript.AppD.Lemma01
