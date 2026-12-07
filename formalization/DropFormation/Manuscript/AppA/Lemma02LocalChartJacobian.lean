import DropFormation.Manuscript.AppA.Lemma01Piola
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Function.Jacobian

/-!
Jacobian identities for a local (C^2) chart. The derivative of the inverse
is formed on the open target, and no behavior of either map off its
coordinate domain is used.
-/

open ContinuousLinearMap Filter Function Set
open scoped Topology

namespace DropFormation.Manuscript.AppA.Lemma02LocalChartJacobian

open Lemma01Piola (contDiff_det_cartesian)

/-- The nonnegative Cartesian Jacobian of a map. -/
noncomputable def localJacobian (f : Cartesian → Cartesian) (x : Cartesian) : ℝ :=
  |(fderiv ℝ f x).det|

/-- On the source, the local inverse has reciprocal absolute Jacobian. -/
theorem localJacobian_mul_symm (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 1 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    {x : Cartesian} (hx : x ∈ F.source) :
    localJacobian F x * localJacobian F.symm (F x) = 1 := by
  have hx' : F x ∈ F.target := F.map_source hx
  have hFAt := (hF x hx).contDiffAt (F.open_source.mem_nhds hx)
  have hIAt := (hI (F x) hx').contDiffAt (F.open_target.mem_nhds hx')
  have hForward := (hFAt.differentiableAt one_ne_zero).hasFDerivAt
  have hInverse := (hIAt.differentiableAt one_ne_zero).hasFDerivAt
  have hChain := hInverse.comp x hForward
  have hIdentity : ((F.symm : Cartesian → Cartesian) ∘ F) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (F.open_source.mem_nhds hx) fun _ hy => F.left_inv hy
  have hId := hChain.congr_of_eventuallyEq hIdentity.symm
  have hDet := congrArg (fun D : Cartesian →L[ℝ] Cartesian => D.det)
    (hId.unique (hasFDerivAt_id x))
  change (LinearMap.comp _ _).det = LinearMap.id.det at hDet
  rw [LinearMap.det_comp, LinearMap.det_id] at hDet
  unfold localJacobian
  rw [mul_comm, ← abs_mul, hDet, abs_one]

theorem localJacobian_pos (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 1 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    {x : Cartesian} (hx : x ∈ F.source) : 0 < localJacobian F x := by
  have hProduct := localJacobian_mul_symm F hF hI hx
  have hne : localJacobian F x ≠ 0 := fun h =>
    zero_ne_one (by simpa only [h, zero_mul] using hProduct)
  exact lt_of_le_of_ne (abs_nonneg _) hne.symm

theorem contDiffOn_localJacobian (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target) :
    ContDiffOn ℝ 1 (localJacobian F) F.source := by
  intro x hx
  have hAt : ContDiffAt ℝ 2 F x := (hF x hx).contDiffAt (F.open_source.mem_nhds hx)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ F) x := hAt.fderiv_right (by norm_num)
  have hDet : ContDiffAt ℝ 1 (fun y => (fderiv ℝ F y).det) x :=
    contDiff_det_cartesian.contDiffAt.comp x hD
  have hPositive := localJacobian_pos F (hF.of_le (by norm_num)) hI hx
  have hNonzero : (fderiv ℝ F x).det ≠ 0 := by
    intro he
    exact hPositive.ne' (by simp [localJacobian, he])
  exact (hDet.abs hNonzero).contDiffWithinAt

end DropFormation.Manuscript.AppA.Lemma02LocalChartJacobian
