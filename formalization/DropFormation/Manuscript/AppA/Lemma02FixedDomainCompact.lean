import DropFormation.Manuscript.AppA.Lemma02CompactEmbedding
import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppA.Lemma03WeakUniqueness

/-!
# Compact embedding on a fixed reference domain in Lemma A.2

A bounded weak `H¹` extension with common compact support factors the local
value projection through the whole-space Rellich operator. Restriction is
taken on the same ambient space with the restricted measure.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma02FixedDomainCompact

open Lemma03LocalMollify (WeakDerivative)
open Lemma03PhysicalH1 (weakH1Jets weakDerivative_congr)

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restriction as a continuous linear map on `L²` classes. -/
noncomputable def restrictL2 (μ : Measure G) (Ω : Set G) :
    Lp F 2 μ →L[ℝ] Lp F 2 (μ.restrict Ω) :=
  LpToLpRestrictCLM G F ℝ μ 2 Ω

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
theorem coeFn_restrictL2 (μ : Measure G) (Ω : Set G) (u : Lp F 2 μ) :
    (restrictL2 μ Ω u : G → F) =ᵐ[μ.restrict Ω] (u : G → F) :=
  LpToLpRestrictCLM_coeFn ℝ Ω u

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
theorem norm_restrictL2_le_one (μ : Measure G) (Ω : Set G) :
    ‖(restrictL2 μ Ω : Lp F 2 μ →L[ℝ] Lp F 2 (μ.restrict Ω))‖ ≤ 1 := by
  refine (restrictL2 μ Ω (F := F)).opNorm_le_bound zero_le_one (fun u ↦ ?_)
  rw [one_mul]
  exact norm_Lp_toLp_restrict_le Ω u

variable [BorelSpace G]

/-- The local `H¹` embedding is the value projection of the weak derivative jet. -/
noncomputable def valueProjection (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (Ω : Set G) :
    weakH1Jets (F := F) μ Ω →L[ℝ] Lp F 2 (μ.restrict Ω) :=
  (ContinuousLinearMap.fst ℝ (Lp F 2 (μ.restrict Ω))
    (Lp (G →L[ℝ] F) 2 (μ.restrict Ω))).domRestrict (weakH1Jets μ Ω)

@[simp] theorem valueProjection_apply (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (Ω : Set G)
    (v : weakH1Jets (F := F) μ Ω) : valueProjection μ Ω v = v.val.1 := rfl

variable [FiniteDimensional ℝ G] [CompleteSpace F]

/-- A weakly differentiable whole-space extension that agrees with the local
value also agrees with the given local derivative on an open domain. -/
theorem weakGradient_extension_agrees {μ : Measure G} [IsLocallyFiniteMeasure μ] {Ω : Set G}
    (hΩ : IsOpen Ω) (v : weakH1Jets (F := F) μ Ω)
    (u : Lp F 2 μ) (D : Lp (G →L[ℝ] F) 2 μ)
    (hWeak : WeakDerivative μ univ u D)
    (hValue : (u : G → F) =ᵐ[μ.restrict Ω] (v.val.1 : G → F)) :
    (D : G → G →L[ℝ] F) =ᵐ[μ.restrict Ω] (v.val.2 : G → G →L[ℝ] F) := by
  have hLocal : WeakDerivative μ Ω u D :=
    Lemma03EndExtension.weakDerivative_restrict (subset_univ Ω) hWeak
  have hLocal' : WeakDerivative μ Ω v.val.1 D :=
    weakDerivative_congr hLocal hValue (Filter.EventuallyEq.rfl)
  exact Lemma03WeakUniqueness.weakDerivative_unique hΩ hLocal' v.prop
    ((Lp.memLp D).restrict Ω) (Lp.memLp v.val.2)

variable [FiniteDimensional ℝ F]

/-- A bounded extension of the value and its weak derivative with common compact
value support gives a compact local embedding by the whole-space Rellich estimate. -/
theorem isCompactOperator_valueProjection_of_extension
    (μ : Measure G) [μ.IsAddHaarMeasure] (Ω : Set G)
    (value : weakH1Jets (F := F) μ Ω →L[ℝ] Lp F 2 μ)
    (gradient : weakH1Jets (F := F) μ Ω →L[ℝ] Lp (G →L[ℝ] F) 2 μ)
    {Q : Set G} (hQ : IsCompact Q)
    (hSupport : ∀ v, (value v : G → F) =ᵐ[μ.restrict Qᶜ] 0)
    (hWeak : ∀ v, WeakDerivative μ univ (value v) (gradient v))
    (hValue : ∀ v, (value v : G → F) =ᵐ[μ.restrict Ω] (v.val.1 : G → F)) :
    IsCompactOperator (valueProjection μ Ω (F := F)) := by
  have hCompact : IsCompactOperator value := by
    refine Lemma02CompactEmbedding.isCompactOperator μ value hQ (norm_nonneg gradient)
      (fun v _ => hSupport v) ?_
    intro v hv
    refine ⟨gradient v, Lp.memLp (gradient v), hWeak v, ?_⟩
    rw [← Lp.enorm_def, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    exact (gradient.le_opNorm v).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (norm_nonneg gradient))
  have hfactor : (restrictL2 μ Ω).comp value = valueProjection μ Ω := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    exact (coeFn_restrictL2 μ Ω (value v)).trans (hValue v)
  rw [← hfactor]
  exact hCompact.clm_comp (restrictL2 μ Ω)

/-- A uniformly bounded family of extensions of the local unit ball also
suffices. The extensions can be constructed field by field. -/
theorem isCompactOperator_valueProjection_of_unitBall_extensions
    (μ : Measure G) [μ.IsAddHaarMeasure] (Ω : Set G) {Q : Set G} (hQ : IsCompact Q)
    {B C : ℝ} (hC : 0 ≤ C)
    (hExt : ∀ v : weakH1Jets (F := F) μ Ω, ‖v‖ ≤ 1 →
      ∃ u : Lp F 2 μ, ∃ D : G → G →L[ℝ] F,
        (u : G → F) =ᵐ[μ.restrict Qᶜ] 0 ∧ ‖u‖ ≤ B ∧
        MemLp D 2 μ ∧ WeakDerivative μ univ u D ∧ eLpNorm D 2 μ ≤ ENNReal.ofReal C ∧
        (u : G → F) =ᵐ[μ.restrict Ω] (v.val.1 : G → F)) :
    IsCompactOperator (valueProjection μ Ω (F := F)) := by
  let A : Set (Lp F 2 μ) := {u | (u : G → F) =ᵐ[μ.restrict Qᶜ] 0 ∧ ‖u‖ ≤ B ∧
    ∃ D : G → G →L[ℝ] F, MemLp D 2 μ ∧ WeakDerivative μ univ u D ∧
      eLpNorm D 2 μ ≤ ENNReal.ofReal C}
  have hA : IsCompact (closure A) :=
    Lemma02CompactEmbedding.isCompact_closure μ (A := A) hQ hC
      (fun _ hu => hu.1) (fun _ hu => hu.2.1) (fun _ hu => hu.2.2)
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (valueProjection μ Ω (F := F)).toLinearMap zero_lt_one).2
  refine ⟨restrictL2 μ Ω '' closure A, hA.image (restrictL2 μ Ω).continuous, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv' : ‖v‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  obtain ⟨u, D, hS, hu, hD, hWeak, hGrad, hValue⟩ := hExt v hv'
  refine ⟨u, subset_closure ⟨hS, hu, D, hD, hWeak, hGrad⟩, ?_⟩
  apply Lp.ext
  exact (coeFn_restrictL2 μ Ω u).trans hValue

end DropFormation.Manuscript.AppA.Lemma02FixedDomainCompact
