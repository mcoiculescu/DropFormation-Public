import DropFormation.Manuscript.AppB.Lemma01GeneralSlabKorn
import DropFormation.Manuscript.AppC.Lemma02DecayFromKorn
import DropFormation.Manuscript.AppC.Lemma02KornVelocity
import DropFormation.Manuscript.AppC.Lemma02Statement

/-!
# Lemma C.2 (`win:lin:decay`)

`reference/manuscript/proof-window.tex`, lines 53--69.

The proof follows the manuscript. The ramp test with the linear cutoff, the
subtraction of an independent axial translation on each ramp (zero sectional
force), the slab pressure estimate `(el:pressure)` and the three-unit iteration
are in `Lemma02DecayFromKorn.exists_decay_of_uniform_radiusSlab_Korn`. The
remaining slab input is the mean-subtracted Korn estimate `(el:kornlocal)` on the
radius slabs, which is obtained here from the uniform Korn inequality on the
compact family of normalized slab profiles (`AppB.Lemma01GeneralSlabKorn`),
after scaling each radius slab to unit radius.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02

open AppA.Lemma02RigidOrthogonality AppA.Lemma02SlabSymmetry AppA.Lemma02WeakH1Closed
open AppA.Lemma02ZeroTrace AppA.Lemma03EndExtension AppA.Lemma03LocalMollify AppA.Lemma03PhysicalH1
open AppB.Lemma01GeneralSlabKorn AppB.ScreenedPressureSlab
open Lemma02RadiusSlab Lemma02TubeDecay

/-- The local Korn estimate `(el:kornlocal)` for the mean-zero symmetric velocity
on every radius slab, scaled to unit radius. The constant is uniform over the
profiles of §C.2. -/
theorem exists_normalized_meanZeroKorn : ∃ B > 0, ∀ {h : ℝ → ℝ}, ContDiff ℝ 2 h →
    (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) → (∀ z, |deriv h z| ≤ 1 / 40) →
    (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) → ∀ c : ℝ,
    ∀ {v : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
      (hv : MemLp v 2 (volume.restrict (unitSlab (normalizedHeight h c) 1)))
      (hD : MemLp D 2 (volume.restrict (unitSlab (normalizedHeight h c) 1))),
      WeakDerivative volume (unitSlab (normalizedHeight h c) 1) v D →
      SlabSymmetric (normalizedHeight h c) 1 v →
      (∫ x in unitSlab (normalizedHeight h c) 1, v x 2) = 0 →
      ‖hv.toLp v‖ ≤ B * ‖strainLp (unitSlab (normalizedHeight h c) 1) (hD.toLp D)‖ := by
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
  have hBound : ‖j.val.1‖ + ‖j.val.2‖ ≤ B * ‖strainProjection U j‖ := hAll hHC j hSymJ hMeanJ
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans hBound

/-- **Lemma C.2.** -/
theorem result : Lemma02Statement.statement := by
  obtain ⟨B, hB, hKorn⟩ := exists_normalized_meanZeroKorn
  obtain ⟨θ, hθ, hDecay⟩ :=
    exists_decay_of_uniform_radiusSlab_Korn (V := 81 * B ^ 2 * (11 / 10 : ℝ) ^ 2) (by positivity)
  refine ⟨θ, hθ.1, hθ.2, ?_⟩
  intro h a b hh hRadius hSlope hCurve w p A hWeak hw hA hp hRot hSwirl hDiv hTraction hForce
    d hd₁ hd₂
  refine hDecay h a b (hh.of_le (by norm_num)) hRadius hSlope w p A hWeak hw hp hA hDiv hForce
    hTraction (fun c hc => ?_) d hd₁ hd₂
  have hμ : volume.restrict (Lemma02EnergyGeometry.radiusSlab h c) ≤
      volume.restrict (Lemma02Statement.tubeSegment h a b) := Measure.restrict_mono hc le_rfl
  exact physicalRadiusSlab_Korn_velocity_of_normalized hh.continuous hRadius hSlope
    (hh.differentiable (by norm_num)) hB.le (hw.mono_measure hμ) (hA.mono_measure hμ)
    (weakDerivative_restrict hc hWeak)
    (fun φ => ae_restrict_of_ae_restrict_of_subset hc (hRot φ))
    (ae_restrict_of_ae_restrict_of_subset hc hSwirl)
    (hKorn hh hRadius hSlope hCurve c)

end DropFormation.Manuscript.AppC.Lemma02
