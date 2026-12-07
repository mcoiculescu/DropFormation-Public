import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Summing the end-zero divergence lifts

The integer slabs partition the tube up to the choice of a seam
representative. On each slab the end-zero integration by parts permits a
test through either seam. Summing those identities gives the distributional
gradient of the assembled lift.
-/

namespace DropFormation.Manuscript.AppC.Lemma03SlabLiftGlue

open Function MeasureTheory Set
open AppA.Lemma03LocalMollify (WeakDerivative)
open scoped ENNReal

noncomputable section

def integerSlab (Ω : Set Cartesian) (i : ℤ) : Set Cartesian := {x ∈ Ω | ⌊x 2⌋ = i}

theorem measurableSet_integerSlab {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) (i : ℤ) :
    MeasurableSet (integerSlab Ω i) := by
  have hA : Measurable (fun x : Cartesian => ⌊x 2⌋) :=
    Int.measurable_floor.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.measurable
  exact hΩ.inter (hA (measurableSet_singleton i))

theorem integerSlab_disjoint (Ω : Set Cartesian) : Pairwise (Disjoint on integerSlab Ω) := by
  intro i j hij
  exact Set.disjoint_left.2 fun _ hi hj => hij (hi.2.symm.trans hj.2)

theorem iUnion_integerSlab (Ω : Set Cartesian) : (⋃ i, integerSlab Ω i) = Ω := by
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨_, hi⟩ => hi.1, fun hx => ⟨⌊x 2⌋, hx, rfl⟩⟩

/-- The velocity or gradient is the representative from the unique containing slab. -/
def glue {E : Type*} (w : ℤ → Cartesian → E) (x : Cartesian) : E := w ⌊x 2⌋ x

theorem glue_eqOn {E : Type*} (Ω : Set Cartesian) (w : ℤ → Cartesian → E) (i : ℤ) :
    EqOn (glue w) (w i) (integerSlab Ω i) := fun x hx => by simp only [glue, hx.2]

private theorem glue_ae {E : Type*} {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (w : ℤ → Cartesian → E) (i : ℤ) :
    glue w =ᵐ[volume.restrict (integerSlab Ω i)] w i :=
  (ae_restrict_mem (measurableSet_integerSlab hΩ i)).mono fun _ hx => glue_eqOn Ω w i hx

theorem lintegral_glue {E : Type*} [NormedAddCommGroup E] {Ω : Set Cartesian}
    (hΩ : MeasurableSet Ω) (w : ℤ → Cartesian → E) :
    (∫⁻ x in Ω, ‖glue w x‖ₑ ^ (2 : ℝ)) =
      ∑' i, ∫⁻ x in integerSlab Ω i, ‖w i x‖ₑ ^ (2 : ℝ) := by
  conv_lhs => rw [← iUnion_integerSlab Ω]
  rw [lintegral_iUnion (measurableSet_integerSlab hΩ) (integerSlab_disjoint Ω)]
  exact tsum_congr fun i => lintegral_congr_ae ((glue_ae hΩ w i).mono fun _ hx =>
    congrArg (fun y => ‖y‖ₑ ^ (2 : ℝ)) hx)

/-- Square summability of the pieces is the exact global square integrability condition. -/
theorem memLp_glue {E : Type*} [NormedAddCommGroup E] {Ω : Set Cartesian}
    (hΩ : MeasurableSet Ω) (w : ℤ → Cartesian → E)
    (hMeas : ∀ i, AEStronglyMeasurable (w i) (volume.restrict (integerSlab Ω i)))
    (hSquare : (∑' i, ∫⁻ x in integerSlab Ω i, ‖w i x‖ₑ ^ (2 : ℝ)) < ∞) :
    MemLp (glue w) 2 (volume.restrict Ω) := by
  constructor
  · rw [← iUnion_integerSlab Ω, Measure.restrict_iUnion (integerSlab_disjoint Ω)
      (measurableSet_integerSlab hΩ), aestronglyMeasurable_sum_measure_iff]
    exact fun i => (hMeas i).congr (glue_ae hΩ w i).symm
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp), ENNReal.toReal_ofNat,
      lintegral_glue hΩ]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hSquare.ne

/-- A test may cross a seam because the slab identity includes its zero end traces. -/
theorem weakDerivative_glue {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (u : ℤ → Cartesian → Cartesian) (D : ℤ → Cartesian → Cartesian →L[ℝ] Cartesian)
    (hu : MemLp (glue u) 2 (volume.restrict Ω)) (hD : MemLp (glue D) 2 (volume.restrict Ω))
    (hEnd : ∀ (i : ℤ) (e : Cartesian) (φ : Cartesian → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in integerSlab Ω i, fderiv ℝ φ x e • u i x) =
        -(∫ x in integerSlab Ω i, φ x • D i x e)) :
    WeakDerivative volume Ω (glue u) (glue D) := by
  intro e φ hφ hφc hφΩ
  have hC : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφLp : MemLp φ 2 (volume.restrict Ω) := hC.continuous.memLp_of_hasCompactSupport hφc
  have hdLp : MemLp (fun x => fderiv ℝ φ x e) 2 (volume.restrict Ω) :=
    ((hC.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply ℝ e)
  have hEvLp : MemLp (fun x => glue D x e) 2 (volume.restrict Ω) :=
    (ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' hD
  have hIL : IntegrableOn (fun x => fderiv ℝ φ x e • glue u x) Ω :=
    memLp_one_iff_integrable.mp (hu.smul hdLp)
  have hIR : IntegrableOn (fun x => φ x • glue D x e) Ω :=
    memLp_one_iff_integrable.mp (hEvLp.smul hφLp)
  have hIL' := (iUnion_integerSlab Ω).symm ▸ hIL
  have hIR' := (iUnion_integerSlab Ω).symm ▸ hIR
  rw [← iUnion_integerSlab Ω, integral_iUnion (measurableSet_integerSlab hΩ) (integerSlab_disjoint Ω) hIL',
    integral_iUnion (measurableSet_integerSlab hΩ) (integerSlab_disjoint Ω) hIR', ← tsum_neg]
  apply tsum_congr
  intro i
  have hLu : (∫ x in integerSlab Ω i, fderiv ℝ φ x e • glue u x) =
      ∫ x in integerSlab Ω i, fderiv ℝ φ x e • u i x :=
    integral_congr_ae ((glue_ae hΩ u i).mono fun x hx => congrArg (fun w => fderiv ℝ φ x e • w) hx)
  have hRD : (∫ x in integerSlab Ω i, φ x • glue D x e) =
      ∫ x in integerSlab Ω i, φ x • D i x e :=
    integral_congr_ae ((glue_ae hΩ D i).mono fun x hx =>
      congrArg (fun B : Cartesian →L[ℝ] Cartesian => φ x • B e) hx)
  rw [hLu, hRD]
  exact hEnd i e φ hφ hφc hφΩ

end

end DropFormation.Manuscript.AppC.Lemma03SlabLiftGlue
