import DropFormation.Manuscript.AppA.Lemma01CutCylinder
import DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
import DropFormation.Manuscript.AppA.Lemma02WeakRigid
import DropFormation.Manuscript.AppA.Lemma03EndExtension

/-!
Zero strain on the physical periodic graph gives an affine rigid field.
The weak derivative holds across the axial cuts, so periodicity forces
the affine derivative to annihilate the axial direction.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma02PeriodicRigid

open Lemma01CutCylinder Lemma01PeriodicGraph Lemma01Piola
open Lemma02Korn Lemma02WeakRigid Lemma03EndExtension Lemma03LocalMollify
open DropFormation.Manuscript.AppC.Prop01GraphChange

private theorem shift_inv (a : ℝ) (x : Cartesian) :
    axialShift (-a) (axialShift a x) = x := by
  ext i
  by_cases hi : i = 2 <;> simp [axialShift_apply, hi, add_assoc]

private theorem straightExtended_eq (L : ℝ) :
    endExtendedTube (fun _ : AddCircle L => (1 : ℝ)) =
      axialShift (-L) '' cutCylinder (3 * L) 1 := by
  let h : AddCircle L → ℝ := fun _ => 1
  have hNeg (x : Cartesian) : axialShift (-L) x ∈ liftedTube h ↔ x ∈ liftedTube h := by
    simpa only [neg_one_zsmul] using mem_liftedTube_axialShift h (-1) x
  have hPos (x : Cartesian) : axialShift L x ∈ liftedTube h ↔ x ∈ liftedTube h := by
    simpa only [one_zsmul] using mem_liftedTube_axialShift h 1 x
  ext x
  constructor
  · rintro ⟨hx, hz⟩
    have hz' : x 2 ∈ Ioo (-L) (2 * L) := hz
    refine ⟨axialShift L x, ?_, shift_inv L x⟩
    rw [cutCylinder_eq_cutTube_const]
    refine ⟨(hPos x).2 hx, ?_⟩
    change axialShift L x 2 ∈ Ioo 0 (3 * L)
    simp only [axialShift_apply, ↓reduceIte]
    exact ⟨by linarith only [hz'.1], by linarith only [hz'.2]⟩
  · rintro ⟨y, hy, rfl⟩
    rw [cutCylinder_eq_cutTube_const] at hy
    change axialShift (-L) y ∈ liftedTube h ∧ axialShift (-L) y 2 ∈ Ioo (-L) (2 * L)
    refine ⟨(hNeg y).2 hy.1, ?_⟩
    have hy' : y 2 ∈ Ioo 0 (3 * L) := hy.2
    simp only [axialShift_apply, ↓reduceIte]
    exact ⟨by linarith only [hy'.1], by linarith only [hy'.2]⟩

private theorem isConnected_endExtendedTube {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) : IsConnected (endExtendedTube h) := by
  let A := cutTubeChart (R := 1) zero_lt_one hc hp
  have hRadial : A ⁻¹' liftedTube h = liftedTube (fun _ : AddCircle L => (1 : ℝ)) :=
    graphChart_preimage_tube zero_lt_one (hc.comp (AddCircle.continuous_mk' L))
      (fun z => hp (z : AddCircle L))
  have hAxial : A ⁻¹' {x : Cartesian | x 2 ∈ Ioo (-L) (2 * L)} =
      {x : Cartesian | x 2 ∈ Ioo (-L) (2 * L)} := rfl
  have hPre : A ⁻¹' endExtendedTube h = endExtendedTube (fun _ : AddCircle L => (1 : ℝ)) := by
    simp only [endExtendedTube, preimage_inter, hRadial, hAxial]
  have hEq : endExtendedTube h = A '' endExtendedTube (fun _ : AddCircle L => (1 : ℝ)) := by
    rw [← hPre, image_preimage_eq _ A.surjective]
  rw [hEq, straightExtended_eq]
  have hConn := (convex_cutCylinder (3 * L) 1).isConnected
    (nonempty_cutCylinder (by positivity) zero_lt_one)
  exact (hConn.image _ (continuous_id.add continuous_const).continuousOn).image _
    A.continuous.continuousOn

private theorem ae_zero_lift_on_endExtended {L : ℝ} {h : AddCircle L → ℝ}
    {E : Type*} [NormedAddCommGroup E] {f : PeriodicSpace L → E}
    (hf : liftField L f =ᵐ[volume.restrict (fundamentalTube h)] 0) :
    liftField L f =ᵐ[volume.restrict (endExtendedTube h)] 0 := by
  have hMem : MemLp (liftField L f) 2 (volume.restrict (fundamentalTube h)) :=
    MemLp.zero.ae_eq hf.symm
  have hZero : eLpNorm (liftField L f) 2 (volume.restrict (fundamentalTube h)) = 0 := by
    rw [eLpNorm_congr_ae hf, eLpNorm_zero]
  obtain ⟨hExt, hBound⟩ := memLp_endExtendedTube hMem
  have hZeroExt : eLpNorm (liftField L f) 2 (volume.restrict (endExtendedTube h)) = 0 := by
    apply le_antisymm _ zero_le
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2 : ℝ))).1
    simpa only [hZero, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (2 : ℝ)), mul_zero] using hBound
  exact (eLpNorm_eq_zero_iff hExt.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)).1 hZeroExt

private theorem shift_cut_subset_endExtended {L : ℝ} {h : AddCircle L → ℝ} (hL : 0 < L) :
    axialShift L '' cutTube h ⊆ endExtendedTube h := by
  rintro _ ⟨x, hx, rfl⟩
  have hLift : axialShift L x ∈ liftedTube h := by
    simpa only [one_zsmul] using (mem_liftedTube_axialShift h 1 x).2 hx.1
  have hz : x 2 ∈ Ioo 0 L := hx.2
  refine ⟨hLift, ?_⟩
  change axialShift L x 2 ∈ Ioo (-L) (2 * L)
  simp only [axialShift_apply, ↓reduceIte]
  exact ⟨by linarith only [hL, hz.1], by linarith only [hz.2]⟩

set_option maxHeartbeats 1600000 in
/-- A zero-strain physical periodic weak pair restricts to an affine
rigid velocity on the cut, and its affine derivative kills the axial
direction. Rigidity is applied across the two seams before restriction. -/
theorem exists_periodic_rigid_of_weak_strain_zero {L : ℝ} (hL : 0 < L)
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    {u : PeriodicSpace L → Cartesian} {D : PeriodicSpace L → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume (liftedTube h) (liftField L u) (liftField L D))
    (hu : MemLp (liftField L u) 2 (volume.restrict (fundamentalTube h)))
    (hD : MemLp (liftField L D) 2 (volume.restrict (fundamentalTube h)))
    (hZero : ∀ᵐ x ∂volume.restrict (fundamentalTube h), strain (liftField L D x) = 0) :
    ∃ (B : Cartesian →L[ℝ] Cartesian) (b : Cartesian), strain B = 0 ∧
      B (EuclideanSpace.single 2 1) = 0 ∧
      (liftField L u =ᵐ[volume.restrict (cutTube h)] fun x => B x + b) := by
  let Ω := endExtendedTube h
  let U := cutTube h
  let S : Cartesian ≃ₜ Cartesian := Homeomorph.addRight (EuclideanSpace.single 2 L)
  have hZero' : ∀ᵐ x ∂volume.restrict Ω, strain (liftField L D x) = 0 :=
    ae_zero_lift_on_endExtended (f := strain ∘ D) hZero
  obtain ⟨hW, huΩ, hDΩ⟩ := periodicWeakPair_endExtension hWeak hu hD
  obtain ⟨B, b, hB, hAffine, _⟩ := exists_rigid_of_weak_strain_zero
    (isOpen_endExtendedTube hc) (isConnected_endExtendedTube hL hc hp) huΩ hDΩ hW hZero'
  have hUΩ : U ⊆ Ω := (cutTube_subset_fundamentalTube h).trans (fundamentalTube_subset_endExtendedTube hL h)
  have hCut := hAffine.filter_mono (ae_mono (Measure.restrict_mono hUΩ le_rfl))
  have hShiftΩ : S '' U ⊆ Ω := shift_cut_subset_endExtended hL
  have hPresFull : MeasurePreserving S (volume : Measure Cartesian) volume :=
    measurePreserving_add_right volume (EuclideanSpace.single 2 L)
  have hPres : MeasurePreserving S (volume.restrict U) (volume.restrict (S '' U)) :=
    hPresFull.restrict_image_emb S.measurableEmbedding U
  have hShift := hPres.quasiMeasurePreserving.ae_eq_comp
    (hAffine.filter_mono (ae_mono (Measure.restrict_mono hShiftΩ le_rfl)))
  have hNE : U.Nonempty := by
    change (cutTube h).Nonempty
    rw [← cutTubeChart_image_cutCylinder zero_lt_one hc hp]
    exact (nonempty_cutCylinder hL zero_lt_one).image _
  have hVol : 0 < ((volume : Measure Cartesian).restrict U) univ := by
    rw [Measure.restrict_apply_univ]
    exact IsOpen.measure_pos volume (isOpen_cutTube hc) hNE
  have hμ : (volume : Measure Cartesian).restrict U ≠ 0 := by
    intro h
    rw [h] at hVol
    exact absurd hVol (by simp)
  let _ : NeBot (ae ((volume : Measure Cartesian).restrict U)) := ae_neBot.2 hμ
  obtain ⟨x, hx, hxS⟩ := (hCut.and hShift).exists
  have hPeriodic : liftField L u (S x) = liftField L u x := by
    change liftField L u (axialShift L x) = liftField L u x
    simpa only [one_zsmul] using liftField_axialShift u 1 x
  have hRigid : B (x + EuclideanSpace.single 2 L) + b = B x + b :=
    hxS.symm.trans (hPeriodic.trans hx)
  have hAxis : B (EuclideanSpace.single 2 L) = 0 := by
    rw [map_add] at hRigid
    exact add_left_cancel ((add_right_cancel hRigid).trans (add_zero _).symm)
  have hScale : EuclideanSpace.single 2 L = L • (EuclideanSpace.single 2 1 : Cartesian) := by
    ext i
    by_cases hi : i = 2 <;> simp [PiLp.smul_apply, hi]
  rw [hScale, map_smul] at hAxis
  exact ⟨B, b, hB, (smul_eq_zero.mp hAxis).resolve_left hL.ne', hCut⟩

end DropFormation.Manuscript.AppA.Lemma02PeriodicRigid
