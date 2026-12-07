import DropFormation.Manuscript.AppA.Lemma02WeakH1Closed
import DropFormation.Manuscript.AppB.Lemma01VectorPairing
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Closed axisymmetric swirl-free slab space

Rotation equivariance is imposed almost everywhere for each fixed rotation.
Both this condition and the zero azimuthal velocity survive strong L²
convergence of the velocity classes.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.AppA.Lemma02SlabSymmetry

open Lemma02WeakH1Closed
open AppB.Lemma01OrthogonalAction AppB.Lemma01VectorPairing AppB.ScreenedPressureSlab

private def azimuthal (x v : Cartesian) : ℝ := -x 1 * v 0 + x 0 * v 1

private theorem azimuthal_continuous (x : Cartesian) : Continuous (azimuthal x) :=
  (continuous_const.mul (EuclideanSpace.proj (0 : Fin 3)).continuous).add
    (continuous_const.mul (EuclideanSpace.proj (1 : Fin 3)).continuous)

private theorem azimuthal_add (x v w : Cartesian) :
    azimuthal x (v + w) = azimuthal x v + azimuthal x w := by
  simp only [azimuthal, PiLp.add_apply]
  ring

private theorem azimuthal_smul (x v : Cartesian) (c : ℝ) :
    azimuthal x (c • v) = c * azimuthal x v := by
  simp only [azimuthal, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The physical symmetries of a weak velocity on a slab. -/
def SlabSymmetric (h : ℝ → ℝ) (a : ℝ) (u : Cartesian → Cartesian) : Prop :=
  (∀ θ : ℝ, ∀ᵐ x ∂volume.restrict (unitSlab h a),
    u (rotateCartesian θ x) = rotateCartesian θ (u x)) ∧
  (∀ᵐ x ∂volume.restrict (unitSlab h a), -x 1 * u x 0 + x 0 * u x 1 = 0)

private theorem rotationOnSlab {h : ℝ → ℝ} {a : ℝ} (hΩ : MeasurableSet (unitSlab h a))
    (θ : ℝ) : MeasurePreserving (rotateCartesian θ) (volume.restrict (unitSlab h a))
      (volume.restrict (unitSlab h a)) :=
  measurePreserving_unitSlab_restrict (rotation (θ : Real.Angle)) hΩ
    (rotation_mem_unitSlab (θ : Real.Angle) h a)

theorem slabSymmetric_congr {h : ℝ → ℝ} {a : ℝ} (hΩ : MeasurableSet (unitSlab h a))
    {u v : Cartesian → Cartesian} (huv : u =ᵐ[volume.restrict (unitSlab h a)] v)
    (hu : SlabSymmetric h a u) : SlabSymmetric h a v := by
  constructor
  · intro θ
    have hR := (rotationOnSlab hΩ θ).quasiMeasurePreserving.ae_eq_comp huv
    filter_upwards [hu.1 θ, huv, hR] with x hx hv hRv
    change u (rotateCartesian θ x) = v (rotateCartesian θ x) at hRv
    rw [← hRv, ← hv, hx]
  · filter_upwards [hu.2, huv] with x hx hEq
    exact hEq ▸ hx

private theorem slabSymmetric_zero (h : ℝ → ℝ) (a : ℝ) : SlabSymmetric h a 0 := by
  constructor
  · intro θ
    exact ae_of_all _ fun _ => (rotation (θ : Real.Angle)).map_zero.symm
  · exact ae_of_all _ fun _ => by simp

private theorem slabSymmetric_add {h : ℝ → ℝ} {a : ℝ} {u v : Cartesian → Cartesian}
    (hu : SlabSymmetric h a u) (hv : SlabSymmetric h a v) : SlabSymmetric h a (u + v) := by
  constructor
  · intro θ
    let R := rotation (θ : Real.Angle)
    filter_upwards [hu.1 θ, hv.1 θ] with x hU hV
    change u (R x) = R (u x) at hU
    change v (R x) = R (v x) at hV
    change u (R x) + v (R x) = R (u x + v x)
    rw [map_add, ← hU, ← hV]
  · filter_upwards [hu.2, hv.2] with x hx hy
    exact (azimuthal_add x (u x) (v x)).trans (show azimuthal x (u x) + azimuthal x (v x) = 0 by
      rw [show azimuthal x (u x) = 0 from hx, show azimuthal x (v x) = 0 from hy, zero_add])

private theorem slabSymmetric_smul {h : ℝ → ℝ} {a : ℝ} {u : Cartesian → Cartesian}
    (hu : SlabSymmetric h a u) (c : ℝ) : SlabSymmetric h a (c • u) := by
  constructor
  · intro θ
    let R := rotation (θ : Real.Angle)
    filter_upwards [hu.1 θ] with x hx
    change u (R x) = R (u x) at hx
    change c • u (R x) = R (c • u x)
    rw [map_smul, ← hx]
  · filter_upwards [hu.2] with x hx
    exact (azimuthal_smul x (u x) c).trans (show c * azimuthal x (u x) = 0 by
      rw [show azimuthal x (u x) = 0 from hx, mul_zero])

/-- The subspace of physical weak jets whose velocity has both symmetries. -/
def symmetricJets (h : ℝ → ℝ) (a : ℝ) (hΩ : MeasurableSet (unitSlab h a)) :
    Submodule ℝ (VelocityJets (unitSlab h a)) where
  carrier := {j | SlabSymmetric h a j.val.1}
  zero_mem' := slabSymmetric_congr hΩ (Lp.coeFn_zero Cartesian 2 _).symm (slabSymmetric_zero h a)
  add_mem' {u v} hu hv := slabSymmetric_congr hΩ (Lp.coeFn_add u.val.1 v.val.1).symm
    (slabSymmetric_add hu hv)
  smul_mem' c u hu := slabSymmetric_congr hΩ (Lp.coeFn_smul c u.val.1).symm (slabSymmetric_smul hu c)

theorem isClosed_symmetricJets {h : ℝ → ℝ} {a : ℝ} (hΩ : MeasurableSet (unitSlab h a)) :
    IsClosed (symmetricJets h a hΩ : Set (VelocityJets (unitSlab h a))) := by
  apply IsSeqClosed.isClosed
  intro w j hw hlim
  let Ω := unitSlab h a
  let μ := volume.restrict Ω
  have hLp : Tendsto (fun n => (w n).val.1) atTop (𝓝 j.val.1) :=
    (velocityProjection Ω).continuous.continuousAt.tendsto.comp hlim
  obtain ⟨s, _, hVal⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  change SlabSymmetric h a j.val.1
  constructor
  · intro θ
    let R := rotation (θ : Real.Angle)
    have hAtR := (rotationOnSlab hΩ θ).quasiMeasurePreserving.ae hVal
    have hEq : ∀ᵐ x ∂μ, ∀ n, (w (s n)).val.1 (R x) = R ((w (s n)).val.1 x) :=
      ae_all_iff.mpr fun n => (show SlabSymmetric h a (w (s n)).val.1 from hw (s n)).1 θ
    filter_upwards [hVal, hAtR, hEq] with x hx hy hRot
    have hLimit := R.continuous.continuousAt.tendsto.comp hx
    exact tendsto_nhds_unique hy (hLimit.congr fun n => (hRot n).symm)
  · have hEq : ∀ᵐ x ∂μ, ∀ n, azimuthal x ((w (s n)).val.1 x) = 0 :=
      ae_all_iff.mpr fun n => (show SlabSymmetric h a (w (s n)).val.1 from hw (s n)).2
    filter_upwards [hVal, hEq] with x hx hSwirl
    have hLimit := (azimuthal_continuous x).continuousAt.tendsto.comp hx
    exact tendsto_nhds_unique hLimit (tendsto_const_nhds.congr fun n => (hSwirl n).symm)

instance completeSpace_symmetricJets {h : ℝ → ℝ} {a : ℝ} (hΩ : MeasurableSet (unitSlab h a)) :
    CompleteSpace (symmetricJets h a hΩ) :=
  (isClosed_symmetricJets hΩ).isComplete.completeSpace_coe

end DropFormation.Manuscript.AppA.Lemma02SlabSymmetry
