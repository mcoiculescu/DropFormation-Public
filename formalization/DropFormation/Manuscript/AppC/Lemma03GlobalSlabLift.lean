import DropFormation.Manuscript.AppC.Lemma03SlabOperatorGlue
import DropFormation.Manuscript.AppC.Lemma03SlabFullLift

/-!
# Assembly of the whole-tube weak divergence lift

The velocity and gradient operators use the same disjoint slabs. Their
local end-zero integration identities give the weak gradient globally.
The prescribed divergence is preserved on every slab and hence on the tube.
-/

namespace DropFormation.Manuscript.AppC.Lemma03GlobalSlabLift

open MeasureTheory Set
open AppA.Lemma02ZeroTrace (GradientLp ScalarLp divergenceLp divergenceLp_ae)
open AppA.Lemma03PhysicalH1 (weakDerivative_congr)
open AppA.Lemma03LocalMollify (WeakDerivative)
open Lemma03SlabFullLift (SlabJet slabDivergence)
open Lemma03SlabLiftGlue Lemma03SlabOperatorGlue

noncomputable section

private theorem eventuallyEq_of_integerSlabs {E : Type*} {Ω : Set Cartesian}
    (hΩ : MeasurableSet Ω) {f g : Cartesian → E}
    (hEq : ∀ i : ℤ, f =ᵐ[volume.restrict (integerSlab Ω i)] g) :
    f =ᵐ[volume.restrict Ω] g := by
  have hMeasure : volume.restrict Ω = Measure.sum (fun i : ℤ => volume.restrict (integerSlab Ω i)) := by
    conv_lhs => rw [← iUnion_integerSlab Ω]
    exact Measure.restrict_iUnion (integerSlab_disjoint Ω) (measurableSet_integerSlab hΩ)
  change ∀ᵐ x ∂volume.restrict Ω, f x = g x
  rw [hMeasure]
  exact Measure.ae_sum_iff.mpr hEq

set_option maxHeartbeats 1200000 in
theorem exists_globalSlabLift {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (B : ∀ i : ℤ, ScalarLp (integerSlab Ω i) →L[ℝ] SlabJet (integerSlab Ω i))
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ i : ℤ, ‖B i‖ ≤ C)
    (hDiv : ∀ i : ℤ, Function.RightInverse (B i) (slabDivergence (integerSlab Ω i)))
    (hEnd : ∀ (i : ℤ) (d : ScalarLp (integerSlab Ω i)) (e : Cartesian) (φ : Cartesian → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x in integerSlab Ω i, fderiv ℝ φ x e • (B i d).1 x) =
          -(∫ x in integerSlab Ω i, φ x • (B i d).2 x e)) :
    ∃ U : ScalarLp Ω →L[ℝ] Lp Cartesian 2 (volume.restrict Ω),
      ∃ G : ScalarLp Ω →L[ℝ] GradientLp Ω, ‖U‖ ≤ C ∧ ‖G‖ ≤ C ∧
        ∀ d, WeakDerivative volume Ω (U d) (G d) ∧ divergenceLp Ω (G d) = d ∧
          ∀ i : ℤ,
            (U d =ᵐ[volume.restrict (integerSlab Ω i)] (B i (restrictIntegerSlab Ω i d)).1) ∧
            (G d =ᵐ[volume.restrict (integerSlab Ω i)] (B i (restrictIntegerSlab Ω i d)).2) := by
  let Uₛ (i : ℤ) := (ContinuousLinearMap.fst ℝ _ _).comp (B i)
  let Gₛ (i : ℤ) := (ContinuousLinearMap.snd ℝ _ _).comp (B i)
  have hU (i : ℤ) : ‖Uₛ i‖ ≤ C := calc
    _ ≤ ‖ContinuousLinearMap.fst ℝ _ _‖ * ‖B i‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖B i‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg (B i))
    _ ≤ C := by rw [one_mul]; exact hB i
  have hG (i : ℤ) : ‖Gₛ i‖ ≤ C := calc
    _ ≤ ‖ContinuousLinearMap.snd ℝ _ _‖ * ‖B i‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖B i‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg (B i))
    _ ≤ C := by rw [one_mul]; exact hB i
  obtain ⟨U, hUN, hUR⟩ := exists_gluedSlabOperator hΩ Uₛ hC hU
  obtain ⟨G, hGN, hGR⟩ := exists_gluedSlabOperator hΩ Gₛ hC hG
  refine ⟨U, G, hUN, hGN, fun d => ⟨?_, ?_, fun i => ⟨hUR d i, hGR d i⟩⟩⟩
  · let u (i : ℤ) : Cartesian → Cartesian := (B i (restrictIntegerSlab Ω i d)).1
    let D (i : ℤ) : Cartesian → Cartesian →L[ℝ] Cartesian := (B i (restrictIntegerSlab Ω i d)).2
    have hu : glue u =ᵐ[volume.restrict Ω] U d := eventuallyEq_of_integerSlabs hΩ fun i => by
      have hLocal : glue u =ᵐ[volume.restrict (integerSlab Ω i)] u i :=
        (ae_restrict_mem (measurableSet_integerSlab hΩ i)).mono fun x hx => glue_eqOn Ω u i hx
      have hRep : U d =ᵐ[volume.restrict (integerSlab Ω i)] u i := hUR d i
      exact hLocal.trans hRep.symm
    have hD : glue D =ᵐ[volume.restrict Ω] G d := eventuallyEq_of_integerSlabs hΩ fun i => by
      have hLocal : glue D =ᵐ[volume.restrict (integerSlab Ω i)] D i :=
        (ae_restrict_mem (measurableSet_integerSlab hΩ i)).mono fun x hx => glue_eqOn Ω D i hx
      have hRep : G d =ᵐ[volume.restrict (integerSlab Ω i)] D i := hGR d i
      exact hLocal.trans hRep.symm
    refine weakDerivative_congr (weakDerivative_glue hΩ u D (MemLp.ae_eq hu.symm (Lp.memLp (U d)))
      (MemLp.ae_eq hD.symm (Lp.memLp (G d))) ?_) hu hD
    intro i e φ hφ hφK hφΩ
    exact hEnd i (restrictIntegerSlab Ω i d) e φ hφ hφK hφΩ
  · apply Lp.ext
    apply eventuallyEq_of_integerSlabs hΩ
    intro i
    let S := integerSlab Ω i
    let di := restrictIntegerSlab Ω i d
    have hD : divergenceLp S (B i di).2 = di := hDiv i di
    have hS : volume.restrict S ≤ volume.restrict Ω := Measure.restrict_mono_set volume fun _ hx => hx.1
    filter_upwards [(divergenceLp_ae Ω (G d)).filter_mono (ae_mono hS), hGR d i,
      divergenceLp_ae S (B i di).2, restrictIntegerSlab_ae Ω i d] with x hx hGrad hTrace hData
    rw [hx, show G d x = (B i di).2 x from hGrad, ← hTrace, hD]
    exact hData

end

end DropFormation.Manuscript.AppC.Lemma03GlobalSlabLift
