import DropFormation.Manuscript.AppB.Lemma01GeneralSlabKorn
import DropFormation.Manuscript.AppC.Lemma02KornGradient
import DropFormation.Manuscript.AppC.Lemma02KornVelocity

/-!
# The local Korn estimate `(el:kornlocal)` on the physical radius slabs

`reference/manuscript/proof-elliptic.tex`, lines 90--105, as used in the proofs
of Lemma C.2 and of the energy inverse before Lemma C.3
(`proof-window.tex`, lines 65 and 82). Each radius slab `|z - c| < h(c)` is
scaled to unit radius. The normalized profiles lie in the compact family of
`AppB.Lemma01GeneralSlabKorn`, whose uniform mean-zero Korn inequality controls
both the mean-subtracted velocity and the full gradient by the strain.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppA.Lemma02RigidOrthogonality AppA.Lemma02SlabSymmetry AppA.Lemma02WeakH1Closed
open AppA.Lemma02ZeroTrace AppA.Lemma03LocalMollify AppA.Lemma03PhysicalH1
open AppB.Lemma01GeneralSlabKorn AppB.ScreenedPressureSlab
open Lemma02EnergyGeometry Lemma02Stress

/-- The uniform mean-zero Korn inequality on every normalized radius slab of a
profile in the class of §C.2: velocity plus gradient is bounded by the strain. -/
theorem exists_normalized_meanZeroKorn : ∃ B > 0, ∀ {h : ℝ → ℝ}, ContDiff ℝ 2 h →
    (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) → (∀ z, |deriv h z| ≤ 1 / 40) →
    (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) → ∀ c : ℝ,
    ∀ {v : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
      (hv : MemLp v 2 (volume.restrict (unitSlab (normalizedHeight h c) 1)))
      (hD : MemLp D 2 (volume.restrict (unitSlab (normalizedHeight h c) 1))),
      WeakDerivative volume (unitSlab (normalizedHeight h c) 1) v D →
      SlabSymmetric (normalizedHeight h c) 1 v →
      (∫ x in unitSlab (normalizedHeight h c) 1, v x 2) = 0 →
      ‖hv.toLp v‖ + ‖hD.toLp D‖ ≤
        B * ‖strainLp (unitSlab (normalizedHeight h c) 1) (hD.toLp D)‖ := by
  obtain ⟨B, hB, hAll⟩ := exists_uniform_meanZeroKorn_for_smoothProfiles (11 / 360) (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro h hh hRadius hSlope hCurve c v D hv hD hWeak hSym hMean
  have hA := normalizedHeight_heightClass hh hRadius hSlope hCurve c
  have hc : 0 < h c := by linarith only [(hRadius c).1]
  have hHC : AppB.Lemma01CompactHeight.HeightClass (11 / 360) (normalizedHeight h c) := by
    refine ⟨hA.1, fun z => div_pos (by linarith only [(hRadius (c + h c * z)).1]) hc,
      fun z hz => ?_⟩
    obtain ⟨hb, hd1, hd2⟩ := hA.2 z ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    exact ⟨hb, hd1.trans (by norm_num), hd2.trans (by norm_num)⟩
  let U := unitSlab (normalizedHeight h c) 1
  let j : VelocityJets U := ⟨(hv.toLp v, hD.toLp D),
    weakDerivative_congr hWeak hv.coeFn_toLp.symm hD.coeFn_toLp.symm⟩
  have hOpen : IsOpen U :=
    isOpen_unitSlab (fun _ _ => (contDiff_normalizedHeight hh c).continuous.continuousAt)
  have hSymJ : SlabSymmetric (normalizedHeight h c) 1 j.val.1 :=
    slabSymmetric_congr hOpen.measurableSet hv.coeFn_toLp.symm hSym
  have hMeanJ : (∫ x in U, j.val.1 x 2) = 0 :=
    (integral_congr_ae (hv.coeFn_toLp.mono fun _ hx => congrArg (fun u : Cartesian => u 2) hx)).trans
      hMean
  exact hAll hHC j hSymJ hMeanJ

/-- `(el:kornlocal)` on the physical radius slabs: after subtracting an axial
translation, the velocity and the full gradient are bounded by the strain, with a
constant uniform over the profiles of §C.2 and the slab centre. -/
theorem exists_uniform_physical_radiusSlab_Korn_bounds : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (h : ℝ → ℝ) (c : ℝ), ContDiff ℝ 2 h →
      (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) → (∀ z, |deriv h z| ≤ 1 / 40) →
      (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) →
      ∀ (w : Cartesian → Cartesian) (A : Cartesian → Cartesian →L[ℝ] Cartesian),
      MemLp w 2 (volume.restrict (radiusSlab h c)) →
      MemLp A 2 (volume.restrict (radiusSlab h c)) →
      WeakDerivative volume (radiusSlab h c) w A →
      (∀ θ : ℝ, ∀ᵐ x ∂volume.restrict (radiusSlab h c),
        w (rotateCartesian θ x) = rotateCartesian θ (w x)) →
      (∀ᵐ x ∂volume.restrict (radiusSlab h c), -x 1 * w x 0 + x 0 * w x 1 = 0) →
      ∃ m : ℝ,
        IntegrableOn (fun x => ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) (radiusSlab h c) ∧
        (∫ x in radiusSlab h c, ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) ≤
          B * (∫ x in radiusSlab h c, strainDensity (A x)) ∧
        IntegrableOn (fun x => gradientDensity (A x)) (radiusSlab h c) ∧
        (∫ x in radiusSlab h c, gradientDensity (A x)) ≤
          B * (∫ x in radiusSlab h c, strainDensity (A x)) := by
  obtain ⟨B, hB, hKorn⟩ := exists_normalized_meanZeroKorn
  refine ⟨81 * B ^ 2 * (11 / 10 : ℝ) ^ 2 + 243 * B ^ 2, by positivity, ?_⟩
  intro h c hh hRadius hSlope hCurve w A hw hA hWeak hRot hNoSwirl
  have hDiff : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hE : 0 ≤ ∫ x in radiusSlab h c, strainDensity (A x) :=
    integral_nonneg fun x => strainDensity_nonneg (A x)
  obtain ⟨m, hInt, hVel⟩ := physicalRadiusSlab_Korn_velocity_of_normalized hh.continuous hRadius
    hSlope hDiff hB.le hw hA hWeak hRot hNoSwirl
    (fun hv hD hW hS hM => (le_add_of_nonneg_right (norm_nonneg _)).trans
      (hKorn hh hRadius hSlope hCurve c hv hD hW hS hM))
  obtain ⟨hGInt, hGrad⟩ := physicalRadiusSlab_Korn_gradient_of_normalized hh.continuous hRadius
    hSlope hDiff hB.le hw hA hWeak hRot hNoSwirl
    (fun hv hD hW hS hM => (le_add_of_nonneg_left (norm_nonneg _)).trans
      (hKorn hh hRadius hSlope hCurve c hv hD hW hS hM))
  refine ⟨m, hInt, hVel.trans ?_, hGInt, hGrad.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hE

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
