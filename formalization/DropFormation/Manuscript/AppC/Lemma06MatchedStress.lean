import DropFormation.Manuscript.AppC.Lemma06Cutoff
import DropFormation.Manuscript.AppC.Lemma02TubeDecay
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import Mathlib.Tactic.Module

/-!
# Cancellation of matched stress on the common graph in Lemma C.6

The capillary terms on the wall and in the axial force agree wherever the
profiles agree locally. The difference pair then has homogeneous traction
and its axial stress flux vanishes.
-/

namespace DropFormation.Manuscript.AppC.Lemma06MatchedStress

open MeasureTheory Set
open scoped InnerProductSpace Topology
open Lemma02RampCancellation Lemma02Stress Lemma02TubeDecay Lemma06Cutoff Prop01GraphBoundary
open Lemma02DecayFromSlabs (stressColumn)
open S02.Prop01Balance (sectionPoint)

theorem strain_sub (A B : Cartesian →L[ℝ] Cartesian) : strain (A - B) = strain A - strain B := by
  simp only [strain, map_sub, smul_add, smul_sub]
  abel

theorem stress_sub (η p q : ℝ) (A B : Cartesian →L[ℝ] Cartesian) :
    stress η (p - q) (A - B) = stress η p A - stress η q B := by
  unfold stress
  rw [strain_sub]
  module

theorem localized_wall_geometry {b : ℝ → ℝ} {M θ z : ℝ} (hM : 0 < M) (hz : |z| < M / 2) :
    wallParam (localizedRadius M b) θ z = wallParam b θ z ∧
      wallNormal (localizedRadius M b) θ z = wallNormal b θ z ∧
      graphCurvature (localizedRadius M b) z = graphCurvature b z := by
  have hHere := localizedRadius_eventuallyEq hM b hz
  simp only [wallParam, wallNormal, graphCurvature, normalFactor, hHere.self_of_nhds,
    hHere.deriv_eq, hHere.deriv.deriv_eq, and_self]

/-- Unit capillary tractions on the same wall subtract to zero. -/
theorem difference_traction_eq_zero {b : ℝ → ℝ} {p pSharp : Cartesian → ℝ}
    {A ASharp : Cartesian → Cartesian →L[ℝ] Cartesian} {M θ z : ℝ}
    (hM : 0 < M) (hz : |z| < M / 2)
    (hTraction : stress 1 (p (wallParam b θ z)) (A (wallParam b θ z)) (wallNormal b θ z) =
      (-graphCurvature b z) • wallNormal b θ z)
    (hTractionSharp : let h := localizedRadius M b; let x := wallParam h θ z
      stress 1 (pSharp x) (ASharp x) (wallNormal h θ z) =
        (-graphCurvature h z) • wallNormal h θ z) :
    let x := wallParam b θ z
    stress 1 (p x - pSharp x) (A x - ASharp x) (wallNormal b θ z) = 0 := by
  have ⟨hPoint, hNormal, hCurvature⟩ := localized_wall_geometry (b := b) (θ := θ) hM hz
  dsimp only at hTractionSharp ⊢
  rw [hPoint, hNormal, hCurvature] at hTractionSharp
  rw [stress_sub, sub_apply, hTraction, hTractionSharp, sub_self]

/-- The axial fluid stress integral on the physical cross section. -/
noncomputable def diskStressFlux (b : ℝ → ℝ) (p : Cartesian → ℝ)
    (A : Cartesian → Cartesian →L[ℝ] Cartesian) (z : ℝ) : ℝ :=
  ∫ y in Metric.ball (0 : Transverse) (b z), stressColumn p A (sectionPoint y z) 2

/-- The real-line total axial force, including the surface-tension term. -/
noncomputable def totalAxialForce (b : ℝ → ℝ) (p : Cartesian → ℝ)
    (A : Cartesian → Cartesian →L[ℝ] Cartesian) (z : ℝ) : ℝ :=
  diskStressFlux b p A z + (2 * Real.pi) * (b z / normalFactor b z)

theorem diskStressFlux_sub {b : ℝ → ℝ} {p pSharp : Cartesian → ℝ}
    {A ASharp : Cartesian → Cartesian →L[ℝ] Cartesian} {z : ℝ}
    (hInt : IntegrableOn (fun y : Transverse => stressColumn p A (sectionPoint y z) 2)
      (Metric.ball 0 (b z)))
    (hIntSharp : IntegrableOn (fun y : Transverse => stressColumn pSharp ASharp (sectionPoint y z) 2)
      (Metric.ball 0 (b z))) :
    diskStressFlux b (fun x => p x - pSharp x) (fun x => A x - ASharp x) z =
      diskStressFlux b p A z - diskStressFlux b pSharp ASharp z := by
  unfold diskStressFlux
  rw [← integral_sub hInt hIntSharp]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [stressColumn, stress_sub, sub_apply, PiLp.sub_apply]

/-- Equal total axial forces give zero axial fluid stress flux for the
difference, since the two capillary force terms agree. -/
theorem difference_diskStressFlux_eq_zero {b : ℝ → ℝ} {p pSharp : Cartesian → ℝ}
    {A ASharp : Cartesian → Cartesian →L[ℝ] Cartesian} {M T z : ℝ}
    (hM : 0 < M) (hz : |z| < M / 2)
    (hInt : IntegrableOn (fun y : Transverse => stressColumn p A (sectionPoint y z) 2)
      (Metric.ball 0 (b z)))
    (hIntSharp : IntegrableOn (fun y : Transverse => stressColumn pSharp ASharp (sectionPoint y z) 2)
      (Metric.ball 0 (b z)))
    (hForce : totalAxialForce b p A z = Real.pi * T)
    (hForceSharp : totalAxialForce (localizedRadius M b) pSharp ASharp z = Real.pi * T) :
    diskStressFlux b (fun x => p x - pSharp x) (fun x => A x - ASharp x) z = 0 := by
  have hHere := localizedRadius_eventuallyEq hM b hz
  have hForceSharp' : totalAxialForce b pSharp ASharp z = Real.pi * T := by
    simpa only [totalAxialForce, diskStressFlux, normalFactor, hHere.self_of_nhds, hHere.deriv_eq]
      using hForceSharp
  rw [diskStressFlux_sub hInt hIntSharp]
  unfold totalAxialForce at hForce hForceSharp'
  linarith only [hForce, hForceSharp']

private theorem frobeniusPairing_stress_sub (p q : ℝ) (A B W : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (stress 1 (p - q) (A - B)) W =
      frobeniusPairing (stress 1 p A) W - frobeniusPairing (stress 1 q B) W := by
  simp only [stress_sub, frobeniusPairing, sub_apply, inner_sub_left,
    Finset.sum_sub_distrib]

/-- Equal weak wall loads on the common tube give the end-supported
homogeneous traction identity used by C.2. -/
theorem difference_endSupportedWeakTraction {Ω : Set Cartesian} {a b : ℝ}
    {p pSharp : Cartesian → ℝ} {A ASharp : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hCommon : ∀ (φ : Cartesian → Cartesian) (B : Cartesian → Cartesian →L[ℝ] Cartesian),
      AppA.Lemma03LocalMollify.WeakDerivative volume Ω φ B →
        MemLp φ 2 (volume.restrict Ω) → MemLp B 2 (volume.restrict Ω) →
        (∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧ ∀ x, x 2 ∉ K → φ x = 0 ∧ B x = 0) →
        IntegrableOn (fun x => frobeniusPairing (stress 1 (p x) (A x)) (B x)) Ω ∧
          IntegrableOn (fun x => frobeniusPairing (stress 1 (pSharp x) (ASharp x)) (B x)) Ω ∧
          (∫ x in Ω, frobeniusPairing (stress 1 (p x) (A x)) (B x)) =
            ∫ x in Ω, frobeniusPairing (stress 1 (pSharp x) (ASharp x)) (B x)) :
    EndSupportedWeakTraction Ω a b (fun x => p x - pSharp x) (fun x => A x - ASharp x) := by
  intro φ B hDeriv hφ hB hSupport
  obtain ⟨hInt, hIntSharp, hEq⟩ := hCommon φ B hDeriv hφ hB hSupport
  simp_rw [frobeniusPairing_stress_sub]
  rw [integral_sub hInt hIntSharp, hEq, sub_self]

end DropFormation.Manuscript.AppC.Lemma06MatchedStress
