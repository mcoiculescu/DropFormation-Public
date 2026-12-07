import DropFormation.Manuscript.AppB.Lemma01MeanSubtraction
import DropFormation.Manuscript.AppB.Lemma01VectorPairing
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Closed symmetry and mean conditions on a slab

The transverse orthogonal action on the slab is a continuous action on
the (L^2) velocity classes. Its fixed subspace is closed and the central
axial mean is a continuous linear functional on that space.
-/

namespace DropFormation.Manuscript.AppC.Lemma03SlabSymmetry

open Filter MeasureTheory Set
open AppB.Lemma01OrthogonalAction AppB.Lemma01VectorPairing
open AppB.Lemma01MeanSubtraction (axialUnit slabAxialMean)
open AppB.ScreenedPressureSlab (unitSlab)
open scoped ENNReal InnerProductSpace Topology

noncomputable section

abbrev slabMeasure (h : ℝ → ℝ) (a : ℝ) : Measure Cartesian := volume.restrict (unitSlab h a)

abbrev SlabVelocity (h : ℝ → ℝ) (a : ℝ) := Lp Cartesian 2 (slabMeasure h a)

/-- Pull back a velocity using the spatial isometry and its inverse on values. -/
def slabVelocityPullback {h : ℝ → ℝ} {a : ℝ} (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hD : MeasurableSet (unitSlab h a)) (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a) :
    SlabVelocity h a →L[ℝ] SlabVelocity h a :=
  (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (slabMeasure h a)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ A (measurePreserving_unitSlab_restrict A hD hA)).toContinuousLinearMap

theorem coeFn_slabVelocityPullback {h : ℝ → ℝ} {a : ℝ} (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hD : MeasurableSet (unitSlab h a)) (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a)
    (u : SlabVelocity h a) :
    slabVelocityPullback A hD hA u =ᵐ[slabMeasure h a] fun x => A.symm (u (A x)) := by
  let hM := measurePreserving_unitSlab_restrict A hD hA
  let U := Lp.compMeasurePreserving A hM u
  let L := A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  change L.compLpL 2 (slabMeasure h a) U =ᵐ[slabMeasure h a] fun x => L (u (A x))
  exact (L.coeFn_compLpL U).trans ((Lp.coeFn_compMeasurePreserving u hM).mono fun _ hx => congrArg L hx)

theorem slabVelocityPullback_eq_self_iff {h : ℝ → ℝ} {a : ℝ} (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hD : MeasurableSet (unitSlab h a)) (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a)
    (u : SlabVelocity h a) :
    slabVelocityPullback A hD hA u = u ↔ ∀ᵐ x ∂slabMeasure h a, u (A x) = A (u x) := by
  constructor
  · intro hFixed
    have hRep := coeFn_slabVelocityPullback A hD hA u
    rw [hFixed] at hRep
    filter_upwards [hRep] with x hx
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (congrArg A hx).symm
  · intro hEq
    apply Lp.ext
    filter_upwards [coeFn_slabVelocityPullback A hD hA u, hEq] with x hx hEquivariant
    rw [hx, hEquivariant, LinearIsometryEquiv.symm_apply_apply]

private def slabVelocityDefect {h : ℝ → ℝ} {a : ℝ} (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hD : MeasurableSet (unitSlab h a)) (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a) :
    SlabVelocity h a →L[ℝ] SlabVelocity h a :=
  slabVelocityPullback A hD hA - ContinuousLinearMap.id ℝ (SlabVelocity h a)

private theorem mem_slabVelocityDefect_ker_iff {h : ℝ → ℝ} {a : ℝ} (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hD : MeasurableSet (unitSlab h a)) (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a)
    (u : SlabVelocity h a) :
    u ∈ (slabVelocityDefect A hD hA).ker ↔ ∀ᵐ x ∂slabMeasure h a, u (A x) = A (u x) := by
  change (slabVelocityPullback A hD hA u - u = 0) ↔ _
  rw [sub_eq_zero, slabVelocityPullback_eq_self_iff]

/-- Fixed velocities under all rotations and the meridian reflection. -/
def orthogonalSlabVelocities {h : ℝ → ℝ} {a : ℝ} (hD : MeasurableSet (unitSlab h a)) :
    Submodule ℝ (SlabVelocity h a) :=
  (⨅ θ : Real.Angle, (slabVelocityDefect (rotation θ) hD (rotation_mem_unitSlab θ h a)).ker) ⊓
    (slabVelocityDefect reflection hD (reflection_mem_unitSlab h a)).ker

theorem mem_orthogonalSlabVelocities_iff {h : ℝ → ℝ} {a : ℝ} (hD : MeasurableSet (unitSlab h a))
    (u : SlabVelocity h a) :
    u ∈ orthogonalSlabVelocities hD ↔
      (∀ θ : Real.Angle, ∀ᵐ x ∂slabMeasure h a, u (rotation θ x) = rotation θ (u x)) ∧
      (∀ᵐ x ∂slabMeasure h a, u (reflection x) = reflection (u x)) := by
  rw [orthogonalSlabVelocities, Submodule.mem_inf, Submodule.mem_iInf]
  simp only [mem_slabVelocityDefect_ker_iff]

private theorem ae_equivariance_iff_of_ae_eq {h : ℝ → ℝ} {a : ℝ} (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hD : MeasurableSet (unitSlab h a)) (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a)
    {u v : Cartesian → Cartesian} (hEq : u =ᵐ[slabMeasure h a] v) :
    (∀ᵐ x ∂slabMeasure h a, u (A x) = A (u x)) ↔
      ∀ᵐ x ∂slabMeasure h a, v (A x) = A (v x) := by
  have hPull : ∀ᵐ x ∂slabMeasure h a, u (A x) = v (A x) :=
    (measurePreserving_unitSlab_restrict A hD hA).quasiMeasurePreserving.ae_eq_comp hEq
  constructor
  · intro hu
    filter_upwards [hEq, hPull, hu] with x hx hAx hEquivariant
    rw [← hx, ← hAx, hEquivariant]
  · intro hv
    filter_upwards [hEq, hPull, hv] with x hx hAx hEquivariant
    rw [hx, hAx, hEquivariant]

/-- The fixed-space equation holds for any almost-everywhere representative. -/
theorem mem_orthogonalSlabVelocities_iff_representative {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) (u : SlabVelocity h a) {v : Cartesian → Cartesian}
    (hRep : (fun x => u x) =ᵐ[slabMeasure h a] v) :
    u ∈ orthogonalSlabVelocities hD ↔
      (∀ θ : Real.Angle, ∀ᵐ x ∂slabMeasure h a, v (rotation θ x) = rotation θ (v x)) ∧
      (∀ᵐ x ∂slabMeasure h a, v (reflection x) = reflection (v x)) := by
  rw [mem_orthogonalSlabVelocities_iff]
  exact and_congr (forall_congr' fun θ =>
    ae_equivariance_iff_of_ae_eq (rotation θ) hD (rotation_mem_unitSlab θ h a) hRep)
    (ae_equivariance_iff_of_ae_eq reflection hD (reflection_mem_unitSlab h a) hRep)

/-- A continuous representative of a fixed class is pointwise equivariant on an open slab. -/
theorem mem_orthogonalSlabVelocities_iff_continuousOn {h : ℝ → ℝ} {a : ℝ}
    (hOpen : IsOpen (unitSlab h a)) (u : SlabVelocity h a) {v : Cartesian → Cartesian}
    (hRep : (fun x => u x) =ᵐ[slabMeasure h a] v) (hv : ContinuousOn v (unitSlab h a)) :
    u ∈ orthogonalSlabVelocities hOpen.measurableSet ↔
      (∀ (θ : Real.Angle) x, x ∈ unitSlab h a → v (rotation θ x) = rotation θ (v x)) ∧
      (∀ x, x ∈ unitSlab h a → v (reflection x) = reflection (v x)) := by
  rw [mem_orthogonalSlabVelocities_iff_representative hOpen.measurableSet u hRep]
  have hPoint (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
      (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a) :
      (∀ᵐ x ∂slabMeasure h a, v (A x) = A (v x)) ↔
        ∀ x ∈ unitSlab h a, v (A x) = A (v x) := by
    constructor
    · intro hAe
      have hLeft : ContinuousOn (fun x => v (A x)) (unitSlab h a) :=
        hv.comp A.continuous.continuousOn (fun x hx => (hA x).2 hx)
      have hRight : ContinuousOn (fun x => A (v x)) (unitSlab h a) := A.continuous.comp_continuousOn hv
      exact fun _ hx => MeasureTheory.Measure.eqOn_open_of_ae_eq hAe hOpen hLeft hRight hx
    · intro hAll
      filter_upwards [ae_restrict_mem hOpen.measurableSet] with x hx
      exact hAll x hx
  exact and_congr (forall_congr' fun θ => hPoint (rotation θ) (rotation_mem_unitSlab θ h a))
    (hPoint reflection (reflection_mem_unitSlab h a))

theorem isClosed_orthogonalSlabVelocities {h : ℝ → ℝ} {a : ℝ} (hD : MeasurableSet (unitSlab h a)) :
    IsClosed (orthogonalSlabVelocities hD : Set (SlabVelocity h a)) := by
  rw [orthogonalSlabVelocities, Submodule.coe_inf, Submodule.coe_iInf]
  exact (isClosed_iInter fun θ =>
    (slabVelocityDefect (rotation θ) hD (rotation_mem_unitSlab θ h a)).isClosed_ker).inter
    (slabVelocityDefect reflection hD (reflection_mem_unitSlab h a)).isClosed_ker

private def axialUnitLp {h : ℝ → ℝ} {a : ℝ} (hFinite : volume (unitSlab h a) < ∞) : SlabVelocity h a := by
  let : IsFiniteMeasure (slabMeasure h a) := isFiniteMeasure_restrict.mpr hFinite.ne
  exact (memLp_const axialUnit).toLp (fun _ => axialUnit)

private theorem coeFn_axialUnitLp {h : ℝ → ℝ} {a : ℝ} (hFinite : volume (unitSlab h a) < ∞) :
    axialUnitLp hFinite =ᵐ[slabMeasure h a] fun _ => axialUnit := by
  let : IsFiniteMeasure (slabMeasure h a) := isFiniteMeasure_restrict.mpr hFinite.ne
  exact (memLp_const axialUnit).coeFn_toLp

/-- Pairing with the constant axial unit vector integrates the axial component. -/
def axialIntegralCLM {h : ℝ → ℝ} {a : ℝ} (hFinite : volume (unitSlab h a) < ∞) :
    SlabVelocity h a →L[ℝ] ℝ := innerSL ℝ (axialUnitLp hFinite)

theorem axialIntegralCLM_apply {h : ℝ → ℝ} {a : ℝ} (hFinite : volume (unitSlab h a) < ∞)
    (u : SlabVelocity h a) : axialIntegralCLM hFinite u = ∫ x in unitSlab h a, u x 2 := by
  rw [axialIntegralCLM, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_axialUnitLp hFinite] with x hx
  simp only [hx, axialUnit, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]

/-- The central mean uses the actual slab volume. -/
def axialMeanCLM {h : ℝ → ℝ} {a : ℝ} (hFinite : volume (unitSlab h a) < ∞) :
    SlabVelocity h a →L[ℝ] ℝ := (volume.real (unitSlab h a))⁻¹ • axialIntegralCLM hFinite

theorem axialMeanCLM_apply {h : ℝ → ℝ} {a : ℝ} (hFinite : volume (unitSlab h a) < ∞)
    (u : SlabVelocity h a) : axialMeanCLM hFinite u = slabAxialMean h a u := by
  change (volume.real (unitSlab h a))⁻¹ * axialIntegralCLM hFinite u = _
  rw [axialIntegralCLM_apply, slabAxialMean, div_eq_mul_inv, mul_comm]

theorem axialMeanCLM_apply_of_ae_eq {h : ℝ → ℝ} {a : ℝ} (hFinite : volume (unitSlab h a) < ∞)
    (u : SlabVelocity h a) {v : Cartesian → Cartesian} (hRep : (fun x => u x) =ᵐ[slabMeasure h a] v) :
    axialMeanCLM hFinite u = slabAxialMean h a v := by
  rw [axialMeanCLM_apply]
  unfold slabAxialMean
  exact congrArg (fun I => I / volume.real (unitSlab h a))
    (integral_congr_ae (hRep.mono fun _ hx => congrArg (fun y : Cartesian => y 2) hx))

/-- Equivariant velocities with zero central axial volume mean. -/
def normalizedSlabVelocities {h : ℝ → ℝ} {a : ℝ} (hD : MeasurableSet (unitSlab h a))
    (hFinite : volume (unitSlab h a) < ∞) : Submodule ℝ (SlabVelocity h a) :=
  orthogonalSlabVelocities hD ⊓ (axialMeanCLM hFinite).ker

theorem mem_normalizedSlabVelocities_iff {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) (hFinite : volume (unitSlab h a) < ∞) (u : SlabVelocity h a) :
    u ∈ normalizedSlabVelocities hD hFinite ↔
      ((∀ θ : Real.Angle, ∀ᵐ x ∂slabMeasure h a, u (rotation θ x) = rotation θ (u x)) ∧
        (∀ᵐ x ∂slabMeasure h a, u (reflection x) = reflection (u x))) ∧ slabAxialMean h a u = 0 := by
  rw [normalizedSlabVelocities, Submodule.mem_inf, mem_orthogonalSlabVelocities_iff]
  change (_ ∧ axialMeanCLM hFinite u = 0) ↔ _
  rw [axialMeanCLM_apply]

theorem isClosed_normalizedSlabVelocities {h : ℝ → ℝ} {a : ℝ} (hD : MeasurableSet (unitSlab h a))
    (hFinite : volume (unitSlab h a) < ∞) :
    IsClosed (normalizedSlabVelocities hD hFinite : Set (SlabVelocity h a)) :=
  (isClosed_orthogonalSlabVelocities hD).inter (axialMeanCLM hFinite).isClosed_ker

theorem completeSpace_normalizedSlabVelocities {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) (hFinite : volume (unitSlab h a) < ∞) :
    CompleteSpace (normalizedSlabVelocities hD hFinite) :=
  (isClosed_normalizedSlabVelocities hD hFinite).completeSpace_coe

theorem mem_orthogonalSlabVelocities_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {h : ℝ → ℝ} {a : ℝ} (hD : MeasurableSet (unitSlab h a))
    {u : ι → SlabVelocity h a} {v : SlabVelocity h a} (hLim : Tendsto u l (𝓝 v))
    (hu : ∀ᶠ i in l, u i ∈ orthogonalSlabVelocities hD) : v ∈ orthogonalSlabVelocities hD :=
  (isClosed_orthogonalSlabVelocities hD).mem_of_tendsto hLim hu

theorem mem_normalizedSlabVelocities_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {h : ℝ → ℝ} {a : ℝ} (hD : MeasurableSet (unitSlab h a)) (hFinite : volume (unitSlab h a) < ∞)
    {u : ι → SlabVelocity h a} {v : SlabVelocity h a} (hLim : Tendsto u l (𝓝 v))
    (hu : ∀ᶠ i in l, u i ∈ normalizedSlabVelocities hD hFinite) : v ∈ normalizedSlabVelocities hD hFinite :=
  (isClosed_normalizedSlabVelocities hD hFinite).mem_of_tendsto hLim hu

end

end DropFormation.Manuscript.AppC.Lemma03SlabSymmetry
