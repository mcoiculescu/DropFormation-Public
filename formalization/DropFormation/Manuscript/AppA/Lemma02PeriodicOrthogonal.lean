import DropFormation.Manuscript.AppA.Lemma02PeriodicFirstKorn
import DropFormation.Manuscript.AppA.Lemma02PeriodicRigid
import DropFormation.Manuscript.AppA.Lemma02Orthogonal
import DropFormation.Manuscript.S07.Lemma02PeriodicH1Complete

/-!
The periodic rigid-orthogonality argument is carried out in the closed
physical periodic Sobolev space. Compactness can be checked on its
measure-preserving physical cut. The rigid tests are the affine fields
whose axial derivative vanishes.
-/

open ContinuousLinearMap Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma02PeriodicOrthogonal

open Lemma01PeriodicGraph Lemma01PeriodicH1Graph Lemma01PeriodicInverse Lemma01ZeroTraceGraph
open Lemma02Orthogonal Lemma02PeriodicFirstKorn Lemma02PeriodicRigid
open Lemma02Korn Lemma02WeakH1Closed Lemma03PhysicalGradient
open DropFormation.Manuscript.S07.Lemma02PeriodicH1Complete

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

/-- A periodic rigid velocity is represented on the cut by an affine
zero-strain field with zero axial derivative. -/
def PeriodicRigidVelocity (hc : Continuous h) :=
  {u : PeriodicLp Cartesian h // ∃ (B : Cartesian →L[ℝ] Cartesian) (b : Cartesian),
    strain B = 0 ∧ B (EuclideanSpace.single 2 1) = 0 ∧
      cutLp hc u =ᵐ[volume.restrict (cutTube h)] fun x => B x + b}

private def rigidPairing (hc : Continuous h) (r : PeriodicRigidVelocity hc) :
    periodicH1Graph hc →L[ℝ] ℝ :=
  (innerSL ℝ r.val).comp (periodicValueProjection hc)

/-- Orthogonality is taken in the physical one-period (L^2) space. -/
def periodicRigidOrthogonal (hc : Continuous h) : Submodule ℝ (periodicH1Graph hc) :=
  ⨅ r : PeriodicRigidVelocity hc, (rigidPairing hc r).ker

theorem mem_periodicRigidOrthogonal_iff (hc : Continuous h) (w : periodicH1Graph hc) :
    w ∈ periodicRigidOrthogonal hc ↔
      ∀ r : PeriodicRigidVelocity hc, ⟪r.val, periodicValueProjection hc w⟫_ℝ = 0 := by
  rw [periodicRigidOrthogonal, Submodule.mem_iInf]
  change (∀ r : PeriodicRigidVelocity hc, innerSL ℝ r.val (periodicValueProjection hc w) = 0) ↔ _
  simp only [innerSL_apply_apply]

instance completeSpace_periodicRigidOrthogonal (hc : Continuous h) :
    CompleteSpace (periodicRigidOrthogonal hc) := by
  have hClosed : IsClosed (periodicRigidOrthogonal hc : Set (periodicH1Graph hc)) := by
    rw [periodicRigidOrthogonal, Submodule.coe_iInf]
    exact isClosed_iInter fun r => (rigidPairing hc r).isClosed_ker
  exact hClosed.isComplete.completeSpace_coe

set_option maxHeartbeats 1400000 in
/-- Compactness on the physical cut implies compactness of the periodic
value projection through its measure-preserving isometry. -/
theorem isCompactOperator_periodicValue_of_cut (hc : Continuous h)
    (hCut : IsCompactOperator (velocityProjection (cutTube h))) :
    IsCompactOperator (periodicValueProjection hc) := by
  let J := (velocityProjection (cutTube h)).comp (periodicCutJets hc)
  have hJ : IsCompactOperator J := hCut.comp_clm (periodicCutJets hc)
  have hK := (isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap zero_lt_one).1 hJ
  let A := (periodicValueProjection hc) '' closedBall (0 : periodicH1Graph hc) 1
  have hImage : cutLp hc '' A = J '' closedBall (0 : periodicH1Graph hc) 1 := by
    change cutLp hc '' ((periodicValueProjection hc) '' closedBall _ _) = _
    exact image_image (cutLp hc) (periodicValueProjection hc) _
  have hTB : TotallyBounded (cutLp hc '' A) := by
    rw [hImage]
    exact hK.totallyBounded.subset subset_closure
  have hA : TotallyBounded A := (totallyBounded_image_iff (cutLp hc).isometry.isUniformInducing).1 hTB
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall
    (periodicValueProjection hc).toLinearMap zero_lt_one).2
    (hA.closure.isCompact_of_isClosed isClosed_closure)

set_option maxHeartbeats 1400000 in
private theorem periodicValue_rigid_of_strain_zero (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (w : periodicH1Graph hc) (hS : periodicStrainProjection hc w = 0) :
    ∃ r : PeriodicRigidVelocity hc, r.val = periodicValueProjection hc w := by
  let u := periodicValueProjection hc w
  let A := periodicGradientProjection hc w
  let D : PeriodicSpace L → Cartesian →L[ℝ] Cartesian := gradientOperator ∘ A
  let ν : Measure (PeriodicSpace L) := volume.restrict (tube h)
  have hP := measurePreserving_periodicProjection_cut hc
  have hu : MemLp (liftField L u) 2 (volume.restrict (fundamentalTube h)) := by
    rw [← restrict_cutTube_eq_fundamentalTube]
    exact (Lp.memLp u).comp_measurePreserving hP
  have hD : MemLp (liftField L D) 2 (volume.restrict (fundamentalTube h)) := by
    rw [← restrict_cutTube_eq_fundamentalTube]
    exact (gradientOperator.comp_memLp' (Lp.memLp A)).comp_measurePreserving hP
  have hS0 : (fun y => strain (D y)) =ᵐ[ν] (0 : PeriodicSpace L → Cartesian →L[ℝ] Cartesian) := by
    have hRep := periodicStrainProjection_ae hc w
    rw [hS] at hRep
    filter_upwards [hRep, Lp.coeFn_zero FrobeniusGradient 2 ν] with y hRy hy0
    apply cartesianFrobenius.injective
    exact hRy.symm.trans (hy0.trans cartesianFrobenius.map_zero.symm)
  have hSfund : ∀ᵐ x ∂volume.restrict (fundamentalTube h), strain (liftField L D x) = 0 := by
    rw [← restrict_cutTube_eq_fundamentalTube]
    exact hP.quasiMeasurePreserving.ae_eq_comp hS0
  obtain ⟨B, b, hB, hAxis, hRigid⟩ := exists_periodic_rigid_of_weak_strain_zero
    Fact.out hc hp (periodicH1Graph_weakDerivative hc w) hu hD hSfund
  exact ⟨⟨u, B, b, hB, hAxis, (cutLp_ae hc u).trans hRigid⟩, rfl⟩

set_option maxHeartbeats 1300000 in
/-- Periodic Korn on the rigid-orthogonal subspace, with compactness
provided by the actual physical cut value projection. -/
theorem exists_periodic_orthogonalKorn_of_cut_compact (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (h₂ : ContDiff ℝ 2 (liftCircle L h)) (hCut : IsCompactOperator (velocityProjection (cutTube h))) :
    ∃ B > 0, ∀ w : periodicH1Graph hc, w ∈ periodicRigidOrthogonal hc →
      ‖w‖ ≤ B * ‖periodicStrainProjection hc w‖ := by
  obtain ⟨C, hC, hFirst⟩ := exists_periodic_firstKorn hc hp h₂
  let J := (periodicValueProjection hc).domRestrict (periodicRigidOrthogonal hc)
  let S := (periodicStrainProjection hc).domRestrict (periodicRigidOrthogonal hc)
  have hJ : IsCompactOperator J :=
    (isCompactOperator_periodicValue_of_cut hc hCut).comp_clm (periodicRigidOrthogonal hc).subtypeL
  have hBound (w : periodicRigidOrthogonal hc) : ‖w‖ ≤ C * (‖S w‖ + ‖J w‖) :=
    (norm_le_periodic_value_add_gradient hc w.val).trans (hFirst w.val)
  have hKernel (w : periodicRigidOrthogonal hc) (hS : S w = 0) : w = 0 := by
    obtain ⟨r, hr⟩ := periodicValue_rigid_of_strain_zero hc hp w.val hS
    have hOrth := (mem_periodicRigidOrthogonal_iff hc w.val).1 w.property r
    have hValue : J w = 0 := by
      rw [hr] at hOrth
      exact (inner_self_eq_zero.mp hOrth)
    have hn := hBound w
    simp only [hS, hValue, norm_zero, add_zero, mul_zero] at hn
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  obtain ⟨B, hB, hCoercive⟩ :=
    @exists_norm_le_strain ↥(periodicRigidOrthogonal hc) _ _ _
      (Submodule.normedSpace (𝕜 := ℝ) _) _ _ _ _ _ S J hJ _ hC hBound hKernel
  exact ⟨B, hB, fun w hw => hCoercive ⟨w, hw⟩⟩

end

end DropFormation.Manuscript.AppA.Lemma02PeriodicOrthogonal
