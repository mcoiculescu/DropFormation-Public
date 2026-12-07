import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import DropFormation.Manuscript.AppC.Lemma03VariationalInverse

/-!
# The invariant scalar space for the capillary energy inverse

The divergence of an equivariant field and its pressure are invariant
under the transverse orthogonal maps. The scalar constraint space in the
physical mixed solve is their closed subspace of `L²`.
-/

namespace DropFormation.Manuscript.AppC.Lemma03InvariantPressure

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (ScalarLp divergenceLp)
open AppB.Lemma01OrthogonalAction
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma03PhysicalStrainSpace Lemma03StrainRange Lemma03VariationalInverse
open Prop01GraphChange (graphTube isOpen_graphTube)
open S07.Lemma02Variational (CoerciveOnKernel solve solve_spec)
open scoped InnerProductSpace

noncomputable section

theorem mem_graphTube_iff_of_axial_isometry (h : ℝ → ℝ) (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hA : ∀ x, A x 2 = x 2) (x : Cartesian) : A x ∈ graphTube h ↔ x ∈ graphTube h := by
  let a := |x 2| + 1
  have hx : |x 2| < a := lt_add_one _
  have hS := mem_unitSlab_iff_of_axial_isometry A hA h a x
  change (|A x 2| < a ∧ A x ∈ graphTube h) ↔ (|x 2| < a ∧ x ∈ graphTube h) at hS
  rw [hA x] at hS
  exact ⟨fun hr => (hS.1 ⟨hx, hr⟩).2, fun hr => (hS.2 ⟨hx, hr⟩).2⟩

private theorem measurePreserving_graphTube {h : ℝ → ℝ} (hh : Continuous h)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hA : ∀ x, A x 2 = x 2) :
    MeasurePreserving A (volume.restrict (graphTube h)) (volume.restrict (graphTube h)) := by
  have hm := A.measurePreserving.restrict_preimage (isOpen_graphTube hh).measurableSet
  have he : A ⁻¹' graphTube h = graphTube h := Set.ext (mem_graphTube_iff_of_axial_isometry h A hA)
  rw [he] at hm
  exact hm

private def scalarPullback {h : ℝ → ℝ} (hh : Continuous h)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hA : ∀ x, A x 2 = x 2) :
    ScalarLp (graphTube h) →L[ℝ] ScalarLp (graphTube h) :=
  (Lp.compMeasurePreservingₗᵢ ℝ A (measurePreserving_graphTube hh A hA)).toContinuousLinearMap

private theorem scalarPullback_eq_self_iff {h : ℝ → ℝ} (hh : Continuous h)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hA : ∀ x, A x 2 = x 2) (p : ScalarLp (graphTube h)) :
    scalarPullback hh A hA p = p ↔ ∀ᵐ x ∂volume.restrict (graphTube h), p (A x) = p x := by
  have hp : scalarPullback hh A hA p =ᵐ[volume.restrict (graphTube h)] fun x => p (A x) :=
    Lp.coeFn_compMeasurePreserving p (measurePreserving_graphTube hh A hA)
  constructor
  · intro he
    rw [he] at hp
    exact hp.symm
  · intro he
    exact Lp.ext (hp.trans he)

private def scalarDefect {h : ℝ → ℝ} (hh : Continuous h)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hA : ∀ x, A x 2 = x 2) :
    ScalarLp (graphTube h) →L[ℝ] ScalarLp (graphTube h) :=
  scalarPullback hh A hA - ContinuousLinearMap.id ℝ _

def invariantScalars {h : ℝ → ℝ} (hh : Continuous h) : Submodule ℝ (ScalarLp (graphTube h)) :=
  (⨅ θ : Real.Angle, (scalarDefect hh (rotation θ) (rotation_axial θ)).ker) ⊓
    (scalarDefect hh reflection reflection_axial).ker

theorem isClosed_invariantScalars {h : ℝ → ℝ} (hh : Continuous h) :
    IsClosed (invariantScalars hh : Set (ScalarLp (graphTube h))) := by
  rw [invariantScalars, Submodule.coe_inf, Submodule.coe_iInf]
  exact (isClosed_iInter fun θ => (scalarDefect hh (rotation θ) (rotation_axial θ)).isClosed_ker).inter
    (scalarDefect hh reflection reflection_axial).isClosed_ker

theorem mem_invariantScalars_iff {h : ℝ → ℝ} (hh : Continuous h) (q : ScalarLp (graphTube h)) :
    q ∈ invariantScalars hh ↔
      (∀ θ : Real.Angle, ∀ᵐ x ∂volume.restrict (graphTube h), q (rotation θ x) = q x) ∧
      (∀ᵐ x ∂volume.restrict (graphTube h), q (reflection x) = q x) := by
  have hFixed (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hA : ∀ x, A x 2 = x 2) :
      q ∈ (scalarDefect hh A hA).ker ↔ ∀ᵐ x ∂volume.restrict (graphTube h), q (A x) = q x := by
    change scalarPullback hh A hA q - q = 0 ↔ _
    rw [sub_eq_zero, scalarPullback_eq_self_iff]
  rw [invariantScalars, Submodule.mem_inf, Submodule.mem_iInf]
  simp only [hFixed]

variable {h : ℝ → ℝ} (hh : Continuous h) {K : Constraint (graphTube h)}

def invariantDivergence
    (hDiv : ∀ s : strainSubmodule (graphTube h) K, energyDivergence (graphTube h) K s ∈ invariantScalars hh) :
    strainSubmodule (graphTube h) K →L[ℝ] invariantScalars hh :=
  (energyDivergence (graphTube h) K).codRestrict (invariantScalars hh) hDiv

set_option maxHeartbeats 1200000 in
theorem exists_invariant_mixed_solution
    (hClosed : IsClosed (strainSubmodule (graphTube h) K : Set (StrainLp (graphTube h))))
    (hDiv : ∀ s : strainSubmodule (graphTube h) K, energyDivergence (graphTube h) K s ∈ invariantScalars hh)
    (E : invariantScalars hh →L[ℝ] strainSubmodule (graphTube h) K)
    (hE : Function.RightInverse E (invariantDivergence hh hDiv))
    (L : strainSubmodule (graphTube h) K →L[ℝ] ℝ) (d : invariantScalars hh) :
    ∃ u : EnergyRep (graphTube h) K, ∃ p : invariantScalars hh,
      divergenceLp (graphTube h) u.gradient = (d : ScalarLp (graphTube h)) ∧
      ∀ v : EnergyRep (graphTube h) K,
        2 * ⟪strainCoordinates (graphTube h) u.gradient, strainCoordinates (graphTube h) v.gradient⟫_ℝ -
          ⟪(p : ScalarLp (graphTube h)), divergenceLp (graphTube h) v.gradient⟫_ℝ = L (energyStrain v) := by
  let : CompleteSpace (strainSubmodule (graphTube h) K) := hClosed.completeSpace_coe
  let : CompleteSpace (invariantScalars hh) := (isClosed_invariantScalars hh).completeSpace_coe
  let V := strainSubmodule (graphTube h) K
  let a : V →L[ℝ] V →L[ℝ] ℝ := strainForm
  let B := invariantDivergence hh hDiv
  have hCoercive : CoerciveOnKernel a B := ⟨2, by norm_num, fun v _ => (strainForm_quadratic v).ge⟩
  let w := solve a B E hCoercive (L, d)
  obtain ⟨hd, hw⟩ := solve_spec a B E hE hCoercive (L, d)
  have hMem := w.1.property
  change ∃ u : EnergyRep (graphTube h) K, strainCoordinates (graphTube h) u.gradient =
    (w.1 : StrainLp (graphTube h)) at hMem
  obtain ⟨u, hu⟩ := hMem
  have hU : energyStrain u = w.1 := Subtype.ext hu
  refine ⟨u, w.2, ?_, fun v => ?_⟩
  · have hEq := congrArg (fun q : invariantScalars hh => (q : ScalarLp (graphTube h))) hd
    change energyDivergence (graphTube h) K w.1 = (d : ScalarLp (graphTube h)) at hEq
    rw [← hU, energyDivergence_energyStrain] at hEq
    exact hEq
  · have hPair := hw (energyStrain v)
    change a w.1 (energyStrain v) - ⟪(w.2 : ScalarLp (graphTube h)),
      energyDivergence (graphTube h) K (energyStrain v)⟫_ℝ = L (energyStrain v) at hPair
    rw [← hU, energyDivergence_energyStrain] at hPair
    exact hPair

end

end DropFormation.Manuscript.AppC.Lemma03InvariantPressure
