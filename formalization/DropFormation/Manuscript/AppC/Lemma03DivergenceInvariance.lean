import DropFormation.Manuscript.AppB.Lemma01AverageL2
import DropFormation.Manuscript.AppB.Lemma01WeakDerivativeAction
import DropFormation.Manuscript.AppC.Lemma03InvariantPressure

/-!
# Invariance of the physical divergence

On a centered cut the weak gradient of an equivariant velocity transforms
by orthogonal conjugation. Its trace therefore belongs to the invariant
scalar space on the whole tube.
-/

namespace DropFormation.Manuscript.AppC.Lemma03DivergenceInvariance

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (divergenceLp divergenceLp_ae)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppB.Lemma01AverageL2 (divergenceOf_tensorConjugation)
open AppB.Lemma01OrthogonalAction
open AppB.Lemma01TensorAverage (Tensor tensorConjugation)
open AppB.Lemma01WeakDerivativeAction (tensorPull_ae_eq_of_ae_equivariant)
open AppB.ScreenedPressureSlab (isOpen_unitSlab unitSlab)
open Lemma03Exhaustion Lemma03InvariantPressure Lemma03PhysicalStrainSpace
open Lemma03SlabSymmetry Lemma03StrainRange Lemma03VariationalInverse
open Prop01GraphChange (graphTube isOpen_graphTube)
open scoped ENNReal

noncomputable section

/-- The trace of the weak gradient on a slab is invariant under any slab isometry
under which the physical velocity is equivariant. -/
theorem divergenceOf_ae_invariant_on_slab {h : ℝ → ℝ} {a : ℝ}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hOpen : IsOpen (unitSlab h a))
    (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a)
    {u : Cartesian → Cartesian} {D : Cartesian → Tensor}
    (hWeak : WeakDerivative volume (unitSlab h a) u D)
    (hD : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hU : ∀ᵐ x ∂volume.restrict (unitSlab h a), u (A x) = A (u x)) :
    ∀ᵐ x ∂volume.restrict (unitSlab h a), divergenceOf (D (A x)) = divergenceOf (D x) := by
  filter_upwards [tensorPull_ae_eq_of_ae_equivariant A hOpen hA hWeak hD hU] with x hx
  calc
    _ = divergenceOf (tensorConjugation A (D (A x))) := (divergenceOf_tensorConjugation A (D (A x))).symm
    _ = _ := congrArg divergenceOf hx

private theorem ae_equivariance_of_transported_constraint {U : Set Cartesian} {h : ℝ → ℝ} {a : ℝ}
    (hU : U = unitSlab h a) (hD : MeasurableSet (unitSlab h a))
    {v : Cartesian → Cartesian} (hv : MemLp v 2 (volume.restrict U))
    (hConstraint : hv.toLp v ∈ (hU.symm ▸ orthogonalSlabVelocities hD : Submodule ℝ (VelocityLp U))) :
    (∀ θ : Real.Angle, ∀ᵐ x ∂volume.restrict U, v (rotation θ x) = rotation θ (v x)) ∧
      (∀ᵐ x ∂volume.restrict U, v (reflection x) = reflection (v x)) := by
  subst U
  exact (mem_orthogonalSlabVelocities_iff_representative hD (hv.toLp v) hv.coeFn_toLp).1 hConstraint

private theorem ae_equivariance_on_centeredCut {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : volume (unitSlab h 1) < ∞) (u : EnergyRep (graphTube h) (tubeConstraints h hc hFinite))
    (n : ℕ) :
    (∀ θ : Real.Angle, ∀ᵐ x ∂volume.restrict (centeredCut (graphTube h) (n + 1)),
      u.velocity (rotation θ x) = rotation θ (u.velocity x)) ∧
      (∀ᵐ x ∂volume.restrict (centeredCut (graphTube h) (n + 1)),
        u.velocity (reflection x) = reflection (u.velocity x)) := by
  let a : ℝ := ((n + 1 : ℕ) : ℝ) + 1
  have hU : centeredCut (graphTube h) (n + 1) = unitSlab h a := centeredCut_graphTube h (n + 1)
  have hD : MeasurableSet (unitSlab h a) :=
    (isOpen_unitSlab fun _ _ => hc.continuousAt).measurableSet
  apply ae_equivariance_of_transported_constraint hU hD (u.memVelocity (n + 1))
  exact u.constraint (n + 1)

private theorem ae_of_ae_centeredCut_succ {Ω : Set Cartesian} {P : Cartesian → Prop}
    (hP : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (centeredCut Ω (n + 1)), P x) :
    ∀ᵐ x ∂volume.restrict Ω, P x := by
  have hCover : (⋃ n : ℕ, centeredCut Ω (n + 1)) = Ω := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.1
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt |x 2|
      have hStep : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      exact mem_iUnion.mpr ⟨n, hx, hn.trans (hStep.trans_lt (lt_add_one _))⟩
  rw [← hCover]
  exact (ae_restrict_iUnion_iff _ _).2 hP

/-- Equivariance of a physical velocity on the whole tube, obtained on the centered cuts. -/
theorem energyVelocity_ae_equivariant {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : volume (unitSlab h 1) < ∞) (u : EnergyRep (graphTube h) (tubeConstraints h hc hFinite)) :
    (∀ θ : Real.Angle, ∀ᵐ x ∂volume.restrict (graphTube h),
      u.velocity (rotation θ x) = rotation θ (u.velocity x)) ∧
      (∀ᵐ x ∂volume.restrict (graphTube h), u.velocity (reflection x) = reflection (u.velocity x)) :=
  ⟨fun θ => ae_of_ae_centeredCut_succ fun n => (ae_equivariance_on_centeredCut hc hFinite u n).1 θ,
    ae_of_ae_centeredCut_succ fun n => (ae_equivariance_on_centeredCut hc hFinite u n).2⟩

private theorem divergenceOf_ae_invariant_on_graphTube {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : volume (unitSlab h 1) < ∞) (u : EnergyRep (graphTube h) (tubeConstraints h hc hFinite))
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hA : ∀ x, A x 2 = x 2)
    (hU : ∀ᵐ x ∂volume.restrict (graphTube h), u.velocity (A x) = A (u.velocity x)) :
    ∀ᵐ x ∂volume.restrict (graphTube h), divergenceOf (u.gradient (A x)) = divergenceOf (u.gradient x) := by
  apply ae_of_ae_centeredCut_succ
  intro n
  have hSub : centeredCut (graphTube h) (n + 1) ⊆ graphTube h := fun _ hx => hx.1
  have hMeasure := Measure.restrict_mono_set volume hSub
  have hD := (Lp.memLp u.gradient).mono_measure hMeasure
  have hWeak := u.weak (n + 1)
  have hEquiv := hU.filter_mono (ae_mono hMeasure)
  rw [centeredCut_graphTube] at hD hWeak hEquiv ⊢
  exact divergenceOf_ae_invariant_on_slab A (isOpen_unitSlab fun _ _ => hc.continuousAt)
    (mem_unitSlab_iff_of_axial_isometry A hA h _) hWeak hD hEquiv

private theorem divergenceLp_ae_invariant_on_graphTube {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : volume (unitSlab h 1) < ∞) (u : EnergyRep (graphTube h) (tubeConstraints h hc hFinite))
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hA : ∀ x, A x 2 = x 2)
    (hU : ∀ᵐ x ∂volume.restrict (graphTube h), u.velocity (A x) = A (u.velocity x)) :
    ∀ᵐ x ∂volume.restrict (graphTube h),
      divergenceLp (graphTube h) u.gradient (A x) = divergenceLp (graphTube h) u.gradient x := by
  have hPres := A.measurePreserving.restrict_preimage (isOpen_graphTube hc).measurableSet
  have hSet : A ⁻¹' graphTube h = graphTube h := Set.ext (mem_graphTube_iff_of_axial_isometry h A hA)
  rw [hSet] at hPres
  have hTrace := divergenceLp_ae (graphTube h) u.gradient
  have hTracePull := hPres.quasiMeasurePreserving.ae_eq_comp hTrace
  have hDiv := divergenceOf_ae_invariant_on_graphTube hc hFinite u A hA hU
  filter_upwards [hTrace, hTracePull, hDiv] with x hx hAx hDx
  exact hAx.trans (hDx.trans hx.symm)

/-- The divergence class of every represented weak physical velocity is invariant. -/
theorem divergenceLp_mem_invariantScalars {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : volume (unitSlab h 1) < ∞) (u : EnergyRep (graphTube h) (tubeConstraints h hc hFinite)) :
    divergenceLp (graphTube h) u.gradient ∈ invariantScalars hc := by
  obtain ⟨hRot, hRef⟩ := energyVelocity_ae_equivariant hc hFinite u
  apply (mem_invariantScalars_iff hc _).2
  exact ⟨fun θ => divergenceLp_ae_invariant_on_graphTube hc hFinite u (rotation θ) (rotation_axial θ) (hRot θ),
    divergenceLp_ae_invariant_on_graphTube hc hFinite u reflection reflection_axial hRef⟩

/-- The Hilbert divergence map lands in the invariant scalar space used in the mixed solve. -/
theorem energyDivergence_mem_invariantScalars {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : volume (unitSlab h 1) < ∞)
    (s : strainSubmodule (graphTube h) (tubeConstraints h hc hFinite)) :
    energyDivergence (graphTube h) (tubeConstraints h hc hFinite) s ∈ invariantScalars hc := by
  have hs := s.property
  change ∃ u : EnergyRep (graphTube h) (tubeConstraints h hc hFinite),
    strainCoordinates (graphTube h) u.gradient = (s : StrainLp (graphTube h)) at hs
  obtain ⟨u, hu⟩ := hs
  have he : energyStrain u = s := Subtype.ext hu
  rw [← he, energyDivergence_energyStrain]
  exact divergenceLp_mem_invariantScalars hc hFinite u

end

end DropFormation.Manuscript.AppC.Lemma03DivergenceInvariance
