import DropFormation.Manuscript.AppA.Lemma01JetIdentity
import DropFormation.Manuscript.AppA.Lemma02Korn
import DropFormation.Manuscript.AppC.Lemma03SlabSymmetry
import DropFormation.Manuscript.AppC.Lemma03StrainRange
import DropFormation.Manuscript.AppC.Prop01GraphChange
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Symmetry, gauge, and divergence of the strain space

The central slab fixes the axial translation. Every centered cut imposes
the angular symmetry. The trace of the symmetric tensor is the original
velocity divergence, and twice its Hilbert pairing is the strain form.
-/

namespace DropFormation.Manuscript.AppC.Lemma03PhysicalStrainSpace

open MeasureTheory Set InnerProductSpace
open AppA.Lemma01JetIdentity (gradientTrace gradientTrace_apply)
open AppA.Lemma02Korn (strain_entry)
open AppA.Lemma02ZeroTrace (GradientLp ScalarLp divergenceLp divergenceLp_ae strainLp strainLp_ae)
open AppB.ScreenedPressureSlab (unitSlab isOpen_unitSlab)
open Lemma03Exhaustion Lemma03SlabSymmetry Lemma03StrainHilbert Lemma03StrainRange
open Prop01GraphChange (graphTube)
open scoped InnerProductSpace ENNReal

noncomputable section

theorem centeredCut_graphTube (h : ℝ → ℝ) (n : ℕ) :
    centeredCut (graphTube h) n = unitSlab h ((n : ℝ) + 1) := by
  ext x
  exact and_comm

private theorem measurableSet_slab {h : ℝ → ℝ} (hc : Continuous h) (a : ℝ) :
    MeasurableSet (unitSlab h a) := (isOpen_unitSlab fun _ _ => hc.continuousAt).measurableSet

private def pullConstraint {U W : Set Cartesian} (h : U = W)
    (S : Submodule ℝ (VelocityLp W)) : Submodule ℝ (VelocityLp U) := h.symm ▸ S

private theorem isClosed_pullConstraint {U W : Set Cartesian} (h : U = W)
    (S : Submodule ℝ (VelocityLp W)) (hS : IsClosed (S : Set (VelocityLp W))) :
    IsClosed (pullConstraint h S : Set (VelocityLp U)) := by
  subst U
  exact hS

private theorem centralCut_eq_unitSlab (h : ℝ → ℝ) : centeredCut (graphTube h) 0 = unitSlab h 1 := by
  rw [centeredCut_graphTube, Nat.cast_zero, zero_add]

def tubeConstraints (h : ℝ → ℝ) (hc : Continuous h) (hFinite : volume (unitSlab h 1) < ∞) :
    Constraint (graphTube h)
  | 0 => pullConstraint (centralCut_eq_unitSlab h)
      (normalizedSlabVelocities (measurableSet_slab hc 1) hFinite)
  | n + 1 => pullConstraint (centeredCut_graphTube h (n + 1))
      (orthogonalSlabVelocities (measurableSet_slab hc _))

theorem isClosed_tubeConstraints {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : volume (unitSlab h 1) < ∞) (n : ℕ) :
    IsClosed (tubeConstraints h hc hFinite n : Set (VelocityLp (centeredCut (graphTube h) n))) := by
  cases n with
  | zero =>
    exact isClosed_pullConstraint (centralCut_eq_unitSlab h)
      (normalizedSlabVelocities (measurableSet_slab hc 1) hFinite)
      (isClosed_normalizedSlabVelocities (measurableSet_slab hc 1) hFinite)
  | succ n =>
    exact isClosed_pullConstraint (centeredCut_graphTube h (n + 1))
      (orthogonalSlabVelocities (measurableSet_slab hc ((↑(n + 1) : ℝ) + 1)))
      (isClosed_orthogonalSlabVelocities (measurableSet_slab hc ((↑(n + 1) : ℝ) + 1)))

def strainDivergence (Ω : Set Cartesian) : StrainLp Ω →L[ℝ] ScalarLp Ω :=
  gradientTrace.compLpL 2 (volume.restrict Ω)

/-- The trace of the encoded strain is the physical divergence of the weak velocity. -/
theorem strainDivergence_strainCoordinates (Ω : Set Cartesian) (D : GradientLp Ω) :
    strainDivergence Ω (strainCoordinates Ω D) = divergenceLp Ω D := by
  apply Lp.ext
  have h₁ := gradientTrace.coeFn_compLpL (columns.compLpL 2 (volume.restrict Ω) (strainLp Ω D))
  have h₂ := columns.coeFn_compLpL (strainLp Ω D)
  filter_upwards [h₁, h₂, strainLp_ae Ω D, divergenceLp_ae Ω D] with x hx₁ hx₂ hx₃ hx₄
  change (gradientTrace.compLpL 2 (volume.restrict Ω)
    (columns.compLpL 2 (volume.restrict Ω) (strainLp Ω D))) x = (divergenceLp Ω D) x
  rw [hx₁, hx₂, hx₃, hx₄, gradientTrace_apply, divergenceOf]
  apply Finset.sum_congr rfl
  intro i _
  rw [columns_apply]
  let e : Cartesian := EuclideanSpace.single i 1
  have he : strain (D x) e i = (D x e i + D x e i) / 2 := strain_entry (D x) i i
  change strain (D x) e i = D x e i
  linarith only [he]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def strainForm : V →L[ℝ] V →L[ℝ] ℝ :=
  (2 : ℝ) • (toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap

theorem strainForm_apply (v w : V) : strainForm v w = 2 * ⟪v, w⟫_ℝ := rfl

theorem strainForm_quadratic (v : V) : strainForm v v = 2 * ‖v‖ * ‖v‖ := by
  rw [strainForm_apply, real_inner_self_eq_norm_sq]
  ring

end

end DropFormation.Manuscript.AppC.Lemma03PhysicalStrainSpace
