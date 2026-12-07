import DropFormation.Manuscript.AppD.Lemma02FixedForceClosure
import DropFormation.Manuscript.AppC.Lemma06Kinematics
import DropFormation.Manuscript.AppC.Prop01GraphChange
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Translation of the fixed-force graph velocity

The radial wall trace is unchanged by an added axial constant. The axial
wall trace and section mean gain the same constant, so the reduced velocity
commutes with axial translations of the graph and Stokes field.
-/

namespace DropFormation.Manuscript.AppD.Lemma02TranslationEquivariance

open Filter MeasureTheory Set
open scoped Topology
open AppC.Lemma06Kinematics
open AppC.Prop01RadialTrace (radialMean)
open AppB.Lemma01MeanSubtraction (axialUnit)
open AppC.Prop01GraphChange (graphTube isOpen_graphTube)
open AppC.Prop01RemoteGraphVelocity (WindowPerturbation)
open Lemma02FixedForceClosure

noncomputable section

/-- The translated velocity field may include a different constant axial
normalization. -/
def shiftedVelocity (a c : ℝ) (u : Cartesian → Cartesian) (p : Cartesian) : Cartesian :=
  u (p + a • axialUnit) + c • axialUnit

private theorem meridianPoint_axialShift (r z a : ℝ) :
    meridianPoint r z + a • axialUnit = meridianPoint r (z + a) := by
  ext i
  fin_cases i <;> simp [meridianPoint, axialUnit, PiLp.add_apply, PiLp.smul_apply]

/-- Closed-meridian equality implies equality of the reduced graph trace. -/
theorem reducedGraphVelocity_eq_of_meridian {h : ℝ → ℝ} {u v : Cartesian → Cartesian} {z : ℝ}
    (hMeridian : ∀ r ∈ uIcc 0 (h z), u (meridianPoint r z) = v (meridianPoint r z)) :
    reducedGraphVelocity h u z = reducedGraphVelocity h v z := by
  have hWall := hMeridian (h z) right_mem_uIcc
  have hMean : sectionAxialMean h u z = sectionAxialMean h v z := by
    unfold sectionAxialMean radialMean
    congr 1
    exact intervalIntegral.integral_congr (fun r hr => by dsimp only; rw [hMeridian r hr])
  simp only [reducedGraphVelocity, hWall, hMean]

/-- The almost-everywhere comparison of energy solutions determines the
reduced wall velocity for their continuous representatives. -/
theorem reducedGraphVelocity_congrAE {h : ℝ → ℝ} {u v : Cartesian → Cartesian} {z : ℝ}
    (hh : Continuous h) (hR : 0 < h z)
    (hu : ContinuousOn u (closure (graphTube h))) (hv : ContinuousOn v (closure (graphTube h)))
    (heq : u =ᵐ[volume.restrict (graphTube h)] v) :
    reducedGraphVelocity h u z = reducedGraphVelocity h v z := by
  have hEq := Measure.eqOn_open_of_ae_eq heq (isOpen_graphTube hh)
    (hu.mono subset_closure) (hv.mono subset_closure)
  have hClosed := hEq.of_subset_closure hu hv subset_closure (Subset.rfl :
    closure (graphTube h) ⊆ closure (graphTube h))
  have hMeridian : Continuous (fun r : ℝ => meridianPoint r z) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hMaps : MapsTo (fun r : ℝ => meridianPoint r z) (Ico 0 (h z)) (graphTube h) := by
    intro r hr
    change ‖(periodicProjection 1 (meridianPoint r z)).1‖ < h z
    rw [norm_transverse_meridian, abs_of_nonneg hr.1]
    exact hr.2
  apply reducedGraphVelocity_eq_of_meridian
  intro r hr
  rw [uIcc_of_le hR.le] at hr
  exact hClosed (hMaps.closure hMeridian (by rwa [closure_Ico hR.ne]))

/-- Axial translation changes only the arguments of the reduced graph
velocity, even when the two velocity gauges differ. -/
theorem reducedGraphVelocity_shifted {h : ℝ → ℝ} {u : Cartesian → Cartesian} {z a c : ℝ}
    (hR : h (z + a) ≠ 0)
    (hInt : IntervalIntegrable (fun r => r * u (meridianPoint r (z + a)) 2)
      volume 0 (h (z + a))) :
    reducedGraphVelocity (fun x => h (x + a)) (shiftedVelocity a c u) z =
      reducedGraphVelocity h u (z + a) := by
  have hAx (r : ℝ) : shiftedVelocity a c u (meridianPoint r z) 2 =
      u (meridianPoint r (z + a)) 2 + c := by
    unfold shiftedVelocity
    rw [meridianPoint_axialShift]
    simp [axialUnit, PiLp.add_apply, PiLp.smul_apply]
  have hRad (r : ℝ) : shiftedVelocity a c u (meridianPoint r z) 0 =
      u (meridianPoint r (z + a)) 0 := by
    unfold shiftedVelocity
    rw [meridianPoint_axialShift]
    simp [axialUnit, PiLp.add_apply, PiLp.smul_apply]
  have hMean : sectionAxialMean (fun x => h (x + a)) (shiftedVelocity a c u) z =
      sectionAxialMean h u (z + a) + c := by
    unfold sectionAxialMean radialMean
    simp_rw [hAx]
    rw [show (fun r : ℝ => r * (u (meridianPoint r (z + a)) 2 + c)) =
        (fun r => r * u (meridianPoint r (z + a)) 2 + c * r) by funext r; ring]
    have hC : IntervalIntegrable (fun r : ℝ => c * r) volume 0 (h (z + a)) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hInt hC, intervalIntegral.integral_const_mul, integral_id]
    field_simp [hR]
    ring
  simp only [reducedGraphVelocity, deriv_comp_add_const, hRad, hAx, hMean]
  ring

/-- An additive axial normalization leaves the reduced velocity unchanged. -/
theorem reducedGraphVelocity_addAxialConstant {h : ℝ → ℝ} {u : Cartesian → Cartesian} {z c : ℝ}
    (hR : h z ≠ 0)
    (hInt : IntervalIntegrable (fun r => r * u (meridianPoint r z) 2) volume 0 (h z)) :
    reducedGraphVelocity h (fun p => u p + c • axialUnit) z = reducedGraphVelocity h u z := by
  have hS := reducedGraphVelocity_shifted (h := h) (u := u) (z := z) (a := 0) (c := c)
    (by simpa only [add_zero] using hR) (by simpa only [add_zero] using hInt)
  rw [show shiftedVelocity 0 c u = (fun p => u p + c • axialUnit) from by
      funext p; simp [shiftedVelocity],
    show (fun x => h (x + 0)) = h from by funext x; simp] at hS
  simpa only [add_zero] using hS

/-- Once the translated Stokes graph velocities coincide, the closure
evaluation has the same translation germ. -/
theorem closureShape_translation_germ {α M θ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (V : WindowPerturbation α M → LineHolderProfile 1 α) (w : WindowPerturbation α M)
    (orbit : ℝ → WindowPerturbation α M) (hw : ‖w‖ < 1 / 48)
    (hNear : ∀ᶠ a in 𝓝 (0 : ℝ), ‖orbit a‖ < 1 / 48)
    (hInput : ∀ x, (fun a : ℝ => (orbit a).onReal x) =ᶠ[𝓝 (0 : ℝ)] (fun a => w.onReal (x + a)))
    (hOutput : ∀ x, (fun a : ℝ => (V (orbit a)).onReal x) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => (V w).onReal (x + a))) (x : ℝ) :
    (fun a : ℝ => (closureShape hα₀ hα₁ θ V (orbit a)).onReal x) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => (closureShape hα₀ hα₁ θ V w).onReal (x + a)) := by
  filter_upwards [hNear, hInput x, hOutput x] with a ha hIn hOut
  rw [closureShape_onReal hα₀ hα₁ θ V ha, closureShape_onReal hα₀ hα₁ θ V hw]
  simp only [AppC.Prop01RemoteGraphVelocity.windowGraph, hIn, hOut]

end

end DropFormation.Manuscript.AppD.Lemma02TranslationEquivariance
