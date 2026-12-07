import DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactCutoff

/-!
# Compactness of restrictions with bounded weak extensions

The cutoff argument for the value projection also applies when the target
values come from a given continuous linear map, as in an inward dilation.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationCutoff

open Lemma02FixedDomainCompact (restrictL2 coeFn_restrictL2)
open Lemma03LocalMollify (WeakDerivative)

variable {V G F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]

/-- Uniform weak extensions with a common compact support give a compact map
to the local `L²` space. -/
theorem isCompactOperator_of_unitBall_extensions
    (μ : Measure G) [μ.IsAddHaarMeasure] (Ω : Set G)
    (J : V →L[ℝ] Lp F 2 (μ.restrict Ω)) {Q : Set G} (hQ : IsCompact Q)
    {B C : ℝ} (hC : 0 ≤ C)
    (hExt : ∀ v : V, ‖v‖ ≤ 1 →
      ∃ u : Lp F 2 μ, ∃ D : G → G →L[ℝ] F,
        (u : G → F) =ᵐ[μ.restrict Qᶜ] 0 ∧ ‖u‖ ≤ B ∧
        MemLp D 2 μ ∧ WeakDerivative μ univ u D ∧ eLpNorm D 2 μ ≤ ENNReal.ofReal C ∧
        (u : G → F) =ᵐ[μ.restrict Ω] (J v : G → F)) :
    IsCompactOperator J := by
  let A : Set (Lp F 2 μ) := {u | (u : G → F) =ᵐ[μ.restrict Qᶜ] 0 ∧ ‖u‖ ≤ B ∧
    ∃ D : G → G →L[ℝ] F, MemLp D 2 μ ∧ WeakDerivative μ univ u D ∧
      eLpNorm D 2 μ ≤ ENNReal.ofReal C}
  have hA : IsCompact (closure A) :=
    Lemma02CompactEmbedding.isCompact_closure μ (A := A) hQ hC
      (fun _ hu => hu.1) (fun _ hu => hu.2.1) (fun _ hu => hu.2.2)
  apply (isCompactOperator_iff_image_closedBall_subset_compact J.toLinearMap zero_lt_one).2
  refine ⟨restrictL2 μ Ω '' closure A, hA.image (restrictL2 μ Ω).continuous, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv' : ‖v‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  obtain ⟨u, D, hS, hu, hD, hWeak, hGrad, hValue⟩ := hExt v hv'
  refine ⟨u, subset_closure ⟨hS, hu, D, hD, hWeak, hGrad⟩, ?_⟩
  apply Lp.ext
  exact (coeFn_restrictL2 μ Ω u).trans hValue

/-- Weak extensions to a neighbourhood of the reference closure give a compact
operator into the reference `L²` space. -/
theorem isCompactOperator_of_neighbourhood_extensions
    (μ : Measure G) [μ.IsAddHaarMeasure] {Ω U K : Set G} (hΩ : MeasurableSet Ω)
    (J : V →L[ℝ] Lp F 2 (μ.restrict Ω))
    (hU : IsOpen U) (hK : IsCompact K) (hΩK : Ω ⊆ K) (hKU : K ⊆ U)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hExt : ∀ v : V, ‖v‖ ≤ 1 →
      ∃ (u : G → F) (D : G → G →L[ℝ] F),
        MemLp u 2 (μ.restrict U) ∧ MemLp D 2 (μ.restrict U) ∧ WeakDerivative μ U u D ∧
        eLpNorm u 2 (μ.restrict U) ≤ ENNReal.ofReal B ∧
        eLpNorm D 2 (μ.restrict U) ≤ ENNReal.ofReal C ∧
        u =ᵐ[μ.restrict Ω] (J v : G → F)) :
    IsCompactOperator J := by
  obtain ⟨Q, hQ, B', C', hC', hGlobal⟩ :=
    Lemma02FixedDomainCompactCutoff.exists_uniform_global_extensions (F := F) μ
      hΩ hU hK hΩK hKU hB hC
  refine isCompactOperator_of_unitBall_extensions μ Ω J (Q := Q) hQ (B := B') (C := C') hC' ?_
  intro v hv
  obtain ⟨u, D, hu, hD, hWeak, huNorm, hDNorm, hAgree⟩ := hExt v hv
  obtain ⟨w, E, hSupport, hw, hE, hWeak', hNorm, hPreserve⟩ := hGlobal u D hu hD hWeak huNorm hDNorm
  exact ⟨w, E, hSupport, hw, hE, hWeak', hNorm, hPreserve.trans hAgree⟩

end DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationCutoff
