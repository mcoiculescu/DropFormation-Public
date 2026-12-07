import DropFormation.Manuscript.AppA.Lemma02FixedDomainCompact
import DropFormation.Manuscript.AppA.Lemma03WeakCutoff
import DropFormation.Manuscript.AppA.Lemma03WeakExtension

/-!
# Compactness from weak extensions to a neighbourhood

A common smooth cutoff and extension by zero turn uniformly bounded weak
extensions on a neighbourhood into whole-space extensions with compact support.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactCutoff

open Lemma02FixedDomainCompact (valueProjection isCompactOperator_valueProjection_of_unitBall_extensions)
open Lemma03LocalMollify (WeakDerivative)
open Lemma03PhysicalH1 (weakH1Jets)
open Lemma03WeakCutoff

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem weakDerivative_cutoff_extendByZero (μ : Measure G) [IsLocallyFiniteMeasure μ]
    {U : Set G} (hU : IsOpen U) {χ : G → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχU : tsupport χ ⊆ U) {u : G → F} {D : G → G →L[ℝ] F}
    (hu : MemLp u 2 (μ.restrict U)) (hD : MemLp D 2 (μ.restrict U))
    (hWeak : WeakDerivative μ U u D) :
    WeakDerivative μ univ (U.indicator (χ • u)) (U.indicator (cutoffDerivative χ u D)) := by
  have hCut : WeakDerivative μ U (χ • u) (cutoffDerivative χ u D) :=
    weakDerivative_smul (μ := μ) (Ω := U) (χ := χ) (u := u) (D := D) hχ hWeak hu hD
  have hValueZero (x : G) (_ : x ∈ U) (hx : x ∉ tsupport χ) : (χ • u) x = 0 := by
    change χ x • u x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hGradientZero (x : G) (_ : x ∈ U) (hx : x ∉ tsupport χ) :
      cutoffDerivative χ u D x = 0 := cutoffDerivative_eq_zero_of_notMem_tsupport u D hx
  have hExtend : WeakDerivative μ (U ∪ (tsupport χ)ᶜ)
      (U.indicator (χ • u)) (U.indicator (cutoffDerivative χ u D)) :=
    Lemma03WeakExtension.weakDerivative_indicator_union_compl
      (μ := μ) (Ω := U) (K := tsupport χ) (u := χ • u) (D := cutoffDerivative χ u D)
      hU hU.measurableSet (isClosed_tsupport χ) hCut hValueZero hGradientZero
  have hAll : U ∪ (tsupport χ)ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact Or.inl (hχU hx)
    · exact Or.inr hx
  rwa [hAll] at hExtend

set_option maxHeartbeats 600000 in
private theorem cutoff_indicator_norms (μ : Measure G) {U : Set G} (hU : MeasurableSet U)
    {χ : G → ℝ} (hχ : ContDiff ℝ 1 χ) {u : G → F} {D : G → G →L[ℝ] F}
    (hu : MemLp u 2 (μ.restrict U)) (hD : MemLp D 2 (μ.restrict U))
    {a b B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hχa : eLpNorm χ ∞ (μ.restrict U) ≤ ENNReal.ofReal a)
    (hχb : eLpNorm (fderiv ℝ χ) ∞ (μ.restrict U) ≤ ENNReal.ofReal b)
    (huB : eLpNorm u 2 (μ.restrict U) ≤ ENNReal.ofReal B)
    (hDC : eLpNorm D 2 (μ.restrict U) ≤ ENNReal.ofReal C) :
    eLpNorm (U.indicator (χ • u)) 2 μ ≤ ENNReal.ofReal (a * B) ∧
    eLpNorm (U.indicator (cutoffDerivative χ u D)) 2 μ ≤ ENNReal.ofReal (a * C + b * B) := by
  constructor
  · calc
      _ = eLpNorm (χ • u) 2 (μ.restrict U) :=
        eLpNorm_indicator_eq_eLpNorm_restrict (μ := μ) (p := 2) (f := χ • u) hU
      _ ≤ eLpNorm χ ∞ (μ.restrict U) * eLpNorm u 2 (μ.restrict U) :=
        eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hu.aestronglyMeasurable χ
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal B := mul_le_mul' hχa huB
      _ = _ := (ENNReal.ofReal_mul ha).symm
  · calc
      _ = eLpNorm (cutoffDerivative χ u D) 2 (μ.restrict U) :=
        eLpNorm_indicator_eq_eLpNorm_restrict (μ := μ) (p := 2) (f := cutoffDerivative χ u D) hU
      _ ≤ eLpNorm χ ∞ (μ.restrict U) * eLpNorm D 2 (μ.restrict U) +
          eLpNorm (fderiv ℝ χ) ∞ (μ.restrict U) * eLpNorm u 2 (μ.restrict U) :=
        eLpNorm_cutoffDerivative_le hχ hu.aestronglyMeasurable hD.aestronglyMeasurable
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal C + ENNReal.ofReal b * ENNReal.ofReal B :=
        add_le_add (mul_le_mul' hχa hDC) (mul_le_mul' hχb huB)
      _ = _ := by
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (mul_nonneg ha hC) (mul_nonneg hb hB)]

private theorem exists_cutoff_pair (μ : Measure G) [IsLocallyFiniteMeasure μ]
    {Ω U : Set G} (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hΩU : Ω ⊆ U)
    {χ : G → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) (hχOne : ∀ x ∈ Ω, χ x = 1)
    {a b B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hχa : eLpNorm χ ∞ (μ.restrict U) ≤ ENNReal.ofReal a)
    (hχb : eLpNorm (fderiv ℝ χ) ∞ (μ.restrict U) ≤ ENNReal.ofReal b)
    {u : G → F} {D : G → G →L[ℝ] F}
    (hu : MemLp u 2 (μ.restrict U)) (hD : MemLp D 2 (μ.restrict U))
    (hWeak : WeakDerivative μ U u D)
    (huB : eLpNorm u 2 (μ.restrict U) ≤ ENNReal.ofReal B)
    (hDC : eLpNorm D 2 (μ.restrict U) ≤ ENNReal.ofReal C) :
    ∃ w : Lp F 2 μ, ∃ J : G → G →L[ℝ] F,
      (w : G → F) =ᵐ[μ.restrict (tsupport χ)ᶜ] 0 ∧ ‖w‖ ≤ a * B ∧
      MemLp J 2 μ ∧ WeakDerivative μ univ w J ∧
      eLpNorm J 2 μ ≤ ENNReal.ofReal (a * C + b * B) ∧ (w : G → F) =ᵐ[μ.restrict Ω] u := by
  let U₀ : G → F := U.indicator (χ • u)
  let D₀ : G → G →L[ℝ] F := U.indicator (cutoffDerivative χ u D)
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hCut : MemLp (χ • u) 2 (μ.restrict U) ∧
      MemLp (cutoffDerivative χ u D) 2 (μ.restrict U) :=
    memLp_cutoff_pair (μ := μ.restrict U) (u := u) (D := D) hχ₁ hχc hu hD
  have hU₀ : MemLp U₀ 2 μ :=
    (memLp_indicator_iff_restrict (f := χ • u) hU.measurableSet).mpr hCut.1
  have hD₀ : MemLp D₀ 2 μ :=
    (memLp_indicator_iff_restrict (f := cutoffDerivative χ u D) hU.measurableSet).mpr hCut.2
  have hWeak₀ : WeakDerivative μ univ U₀ D₀ :=
    weakDerivative_cutoff_extendByZero μ hU hχ hχU hu hD hWeak
  obtain ⟨hUNorm, hDNorm⟩ := cutoff_indicator_norms (F := F) μ hU.measurableSet hχ₁ hu hD
    ha hb hB hC hχa hχb huB hDC
  let w : Lp F 2 μ := hU₀.toLp U₀
  have hw : (w : G → F) =ᵐ[μ] U₀ := MemLp.coeFn_toLp hU₀
  have hWeakValue : U₀ =ᵐ[μ.restrict univ] (w : G → F) := hw.symm.restrict
  have hWeakGradient : D₀ =ᵐ[μ.restrict univ] D₀ := Filter.EventuallyEq.rfl
  have hWeak' : WeakDerivative μ univ (w : G → F) D₀ :=
    Lemma03PhysicalH1.weakDerivative_congr (μ := μ) (Ω := univ) (u := U₀) (u' := w)
      (D := D₀) (D' := D₀) hWeak₀ hWeakValue hWeakGradient
  have hSupport₀ : U₀ =ᵐ[μ.restrict (tsupport χ)ᶜ] 0 := by
    apply ae_restrict_of_forall_mem (isClosed_tsupport χ).measurableSet.compl
    intro x hx
    change U₀ x = 0
    by_cases hxU : x ∈ U
    · rw [show U₀ x = χ x • u x from indicator_of_mem hxU (χ • u),
        image_eq_zero_of_notMem_tsupport hx, zero_smul]
    · exact indicator_of_notMem hxU (χ • u)
  have hAgree₀ : U₀ =ᵐ[μ.restrict Ω] u := by
    apply ae_restrict_of_forall_mem hΩ
    intro x hx
    rw [show U₀ x = χ x • u x from indicator_of_mem (hΩU hx) (χ • u), hχOne x hx, one_smul]
  have hwNorm : ‖w‖ ≤ a * B := by
    rw [show ‖w‖ = (eLpNorm U₀ 2 μ).toReal from Lp.norm_toLp U₀ hU₀]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg ha hB) hUNorm
  exact ⟨w, D₀, hw.restrict.trans hSupport₀, hwNorm, hD₀, hWeak', hDNorm,
    hw.restrict.trans hAgree₀⟩

/-- Select one compact support and uniform bounds for extension by zero of
weak pairs defined near a compact set containing the reference domain. -/
theorem exists_uniform_global_extensions (μ : Measure G) [IsLocallyFiniteMeasure μ]
    {Ω U K : Set G} (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hK : IsCompact K)
    (hΩK : Ω ⊆ K) (hKU : K ⊆ U) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ Q : Set G, IsCompact Q ∧ ∃ B' C' : ℝ, 0 ≤ C' ∧
      ∀ (u : G → F) (D : G → G →L[ℝ] F),
        MemLp u 2 (μ.restrict U) → MemLp D 2 (μ.restrict U) → WeakDerivative μ U u D →
        eLpNorm u 2 (μ.restrict U) ≤ ENNReal.ofReal B →
        eLpNorm D 2 (μ.restrict U) ≤ ENNReal.ofReal C →
        ∃ w : Lp F 2 μ, ∃ J : G → G →L[ℝ] F,
          (w : G → F) =ᵐ[μ.restrict Qᶜ] 0 ∧ ‖w‖ ≤ B' ∧ MemLp J 2 μ ∧
          WeakDerivative μ univ w J ∧ eLpNorm J 2 μ ≤ ENNReal.ofReal C' ∧
          (w : G → F) =ᵐ[μ.restrict Ω] u := by
  obtain ⟨χ, hχ, hχc, hχU, hχNear⟩ := Lemma03WeakExtension.exists_cutoff hK hU hKU
  let ν : Measure G := μ.restrict U
  let a : ℝ := (eLpNorm χ ∞ ν).toReal
  let b : ℝ := (eLpNorm (fderiv ℝ χ) ∞ ν).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hχMem : MemLp χ ∞ ν := hχ.continuous.memLp_top_of_hasCompactSupport hχc ν
  have hχDMem : MemLp (fderiv ℝ χ) ∞ ν :=
    (hχ.continuous_fderiv (by simp)).memLp_top_of_hasCompactSupport (hχc.fderiv ℝ) ν
  have hχa : eLpNorm χ ∞ ν ≤ ENNReal.ofReal a :=
    (ENNReal.ofReal_toReal hχMem.eLpNorm_lt_top.ne).symm.le
  have hχb : eLpNorm (fderiv ℝ χ) ∞ ν ≤ ENNReal.ofReal b :=
    (ENNReal.ofReal_toReal hχDMem.eLpNorm_lt_top.ne).symm.le
  have hχOne (x : G) (hx : x ∈ Ω) : χ x = 1 := by
    have hNear : χ =ᶠ[𝓝 x] (fun _ : G => (1 : ℝ)) := hχNear x (hΩK hx)
    exact Filter.EventuallyEq.eq_of_nhds hNear
  refine ⟨tsupport χ, hχc, a * B, a * C + b * B,
    add_nonneg (mul_nonneg ha hC) (mul_nonneg hb hB), ?_⟩
  intro u D hu hD hWeak huB hDC
  exact exists_cutoff_pair μ hΩ hU (hΩK.trans hKU) hχ hχc hχU hχOne
    ha hb hB hC hχa hχb hu hD hWeak huB hDC

variable [CompleteSpace F] [FiniteDimensional ℝ F]

/-- Weak extensions to an open neighbourhood of a compact set containing the
reference domain yield a compact value projection from its `H¹` jet space. -/
theorem isCompactOperator_valueProjection_of_neighbourhood_extensions
    (μ : Measure G) [μ.IsAddHaarMeasure] {Ω U K : Set G} (hΩ : MeasurableSet Ω)
    (hU : IsOpen U) (hK : IsCompact K) (hΩK : Ω ⊆ K) (hKU : K ⊆ U)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hExt : ∀ v : weakH1Jets (F := F) μ Ω, ‖v‖ ≤ 1 →
      ∃ (u : G → F) (D : G → G →L[ℝ] F),
        MemLp u 2 (μ.restrict U) ∧ MemLp D 2 (μ.restrict U) ∧ WeakDerivative μ U u D ∧
        eLpNorm u 2 (μ.restrict U) ≤ ENNReal.ofReal B ∧
        eLpNorm D 2 (μ.restrict U) ≤ ENNReal.ofReal C ∧
        u =ᵐ[μ.restrict Ω] (v.val.1 : G → F)) :
    IsCompactOperator (valueProjection μ Ω (F := F)) := by
  obtain ⟨Q, hQ, B', C', hC', hGlobal⟩ := exists_uniform_global_extensions (F := F) μ
    hΩ hU hK hΩK hKU hB hC
  refine isCompactOperator_valueProjection_of_unitBall_extensions (F := F) μ Ω (Q := Q)
    hQ (B := B') (C := C') hC' ?_
  intro v hv
  obtain ⟨u, D, hu, hD, hWeak, huNorm, hDNorm, hAgree⟩ := hExt v hv
  obtain ⟨w, J, hSupport, hw, hJ, hWeak', hNorm, hPreserve⟩ := hGlobal u D hu hD hWeak huNorm hDNorm
  exact ⟨w, J, hSupport, hw, hJ, hWeak', hNorm, hPreserve.trans hAgree⟩

end DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactCutoff
