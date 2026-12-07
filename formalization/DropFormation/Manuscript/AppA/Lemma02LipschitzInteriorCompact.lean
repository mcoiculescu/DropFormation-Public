import DropFormation.Manuscript.AppA.Lemma02FixedDomainCompact
import DropFormation.Manuscript.AppA.Lemma03WeakCutoff
import DropFormation.Manuscript.AppA.Lemma03WeakExtension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Compactness from interior tightness in Lemma A.2

Uniform control of the `L²` mass outside compact subsets of the open domain
reduces compactness to the whole-space estimate for interior cutoffs.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma02LipschitzInteriorCompact

open Lemma02FixedDomainCompact (coeFn_restrictL2 restrictL2 valueProjection)
open Lemma03LocalMollify (WeakDerivative)
open Lemma03PhysicalH1 (weakH1Jets weakDerivative_congr)
open Lemma03WeakCutoff

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

private theorem exists_unit_cutoff {Ω K : Set G} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ χ : G → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ x ∈ K, χ x = 1) ∧ ∀ x, χ x ∈ Icc 0 1 := by
  obtain ⟨χ₀, hχ₀, hχ₀c, hχ₀Ω, hχ₀One⟩ := Lemma03WeakExtension.exists_cutoff hK hΩ hKΩ
  let χ := Real.smoothTransition ∘ χ₀
  have hSupp : tsupport χ ⊆ tsupport χ₀ := by
    apply closure_minimal ?_ (isClosed_tsupport χ₀)
    intro x hx
    by_contra hx₀
    exact hx (by
      simp only [χ, Function.comp_apply, image_eq_zero_of_notMem_tsupport hx₀,
        Real.smoothTransition.zero])
  refine ⟨χ, Real.smoothTransition.contDiff.comp hχ₀,
    hχ₀c.of_isClosed_subset (isClosed_tsupport χ) hSupp, hSupp.trans hχ₀Ω, ?_, ?_⟩
  · intro x hx
    have hOne : χ₀ =ᶠ[𝓝 x] (fun _ => 1) := hχ₀One x hx
    simp only [χ, Function.comp_apply, hOne.eq_of_nhds, Real.smoothTransition.one]
  · exact fun x => ⟨Real.smoothTransition.nonneg (χ₀ x), Real.smoothTransition.le_one (χ₀ x)⟩

variable [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]

set_option maxHeartbeats 4000000 in
/-- For each compact interior set, a single compact set of cutoff fields
approximates the weak `H¹` unit ball with error bounded by the discarded mass. -/
theorem exists_compact_cutoff_value_approximation
    (μ : Measure G) [μ.IsAddHaarMeasure] {Ω K : Set G} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ A : Set (Lp F 2 (μ.restrict Ω)), IsCompact A ∧
      ∀ v : weakH1Jets (F := F) μ Ω, ‖v‖ ≤ 1 → ∃ w ∈ A,
        dist v.val.1 w ≤ (eLpNorm (v.val.1 : G → F) 2 (μ.restrict (Ω \ K))).toReal := by
  classical
  obtain ⟨χ, hχ, hχc, hχΩ, hχOne, hχRange⟩ := exists_unit_cutoff hΩ hK hKΩ
  let ν : Measure G := μ.restrict Ω
  let b := (eLpNorm (fderiv ℝ χ) ∞ ν).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hbLp : ENNReal.ofReal b = eLpNorm (fderiv ℝ χ) ∞ ν := ENNReal.ofReal_toReal
    ((hχ.continuous_fderiv (by simp)).memLp_top_of_hasCompactSupport (hχc.fderiv ℝ) ν).eLpNorm_lt_top.ne
  have hχBound : eLpNorm χ ∞ ν ≤ 1 := by
    rw [eLpNorm_exponent_top, ← ENNReal.ofReal_one]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all ν fun x =>
      (Real.norm_of_nonneg (hχRange x).1).trans_le (hχRange x).2)
  have hΩall : Ω ∪ (tsupport χ)ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact Or.inl (hχΩ hx)
    · exact Or.inr hx
  let C : Set (Lp F 2 μ) := {w | (w : G → F) =ᵐ[μ.restrict (tsupport χ)ᶜ] 0 ∧ ‖w‖ ≤ 1 ∧
    ∃ D : G → G →L[ℝ] F, MemLp D 2 μ ∧ WeakDerivative μ univ w D ∧
      eLpNorm D 2 μ ≤ ENNReal.ofReal (1 + b)}
  have hC : IsCompact (closure C) :=
    Lemma02CompactEmbedding.isCompact_closure μ (A := C) hχc (add_nonneg zero_le_one hb)
      (fun _ hw => hw.1) (fun _ hw => hw.2.1) (fun _ hw => hw.2.2)
  refine ⟨restrictL2 μ Ω '' closure C, hC.image (restrictL2 μ Ω).continuous, ?_⟩
  intro v hv
  let u := (v.val.1 : G → F)
  let D := (v.val.2 : G → G →L[ℝ] F)
  let uχ : G → F := fun x => χ x • u x
  let Dχ := cutoffDerivative χ u D
  let u' := Ω.indicator uχ
  let D' := Ω.indicator Dχ
  have hu : MemLp u 2 ν := Lp.memLp v.val.1
  have hD : MemLp D 2 ν := Lp.memLp v.val.2
  have huBound : eLpNorm u 2 ν ≤ 1 := by
    change eLpNorm (v.val.1 : G → F) 2 ν ≤ 1
    rw [← Lp.enorm_def, ← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((show ‖v.val.1‖ ≤ ‖v‖ from le_max_left _ _).trans hv)
  have hDBound : eLpNorm D 2 ν ≤ 1 := by
    change eLpNorm (v.val.2 : G → G →L[ℝ] F) 2 ν ≤ 1
    rw [← Lp.enorm_def, ← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((show ‖v.val.2‖ ≤ ‖v‖ from le_max_right _ _).trans hv)
  obtain ⟨huχ, hDχ⟩ := memLp_cutoff_pair (hχ.of_le (by simp)) hχc hu hD
  have hu' : MemLp u' 2 μ :=
    (memLp_indicator_iff_restrict (μ := μ) (p := 2) (f := uχ) hΩ.measurableSet).2 huχ
  have hD' : MemLp D' 2 μ :=
    (memLp_indicator_iff_restrict (μ := μ) (p := 2) (f := Dχ) hΩ.measurableSet).2 hDχ
  have hWeak' : WeakDerivative μ univ u' D' := by
    rw [← hΩall]
    exact Lemma03WeakExtension.weakDerivative_indicator_union_compl hΩ hΩ.measurableSet
      (isClosed_tsupport χ) (weakDerivative_smul hχ v.prop hu hD)
      (fun x _ hx => by simp [uχ, image_eq_zero_of_notMem_tsupport hx])
      (fun x _ hx => cutoffDerivative_eq_zero_of_notMem_tsupport u D hx)
  let U := hu'.toLp u'
  have hU : U ∈ C := by
    refine ⟨?_, ?_, D', hD', ?_, ?_⟩
    · refine ((MemLp.coeFn_toLp hu').restrict (s := (tsupport χ)ᶜ)).trans ?_
      apply ae_restrict_of_forall_mem (isClosed_tsupport χ).measurableSet.compl
      intro x hx
      by_cases hxΩ : x ∈ Ω
      · simp [u', uχ, hxΩ, image_eq_zero_of_notMem_tsupport hx]
      · simp [u', hxΩ]
    · have huNorm : eLpNorm u' 2 μ ≤ 1 := by
        change eLpNorm (Ω.indicator uχ) 2 μ ≤ 1
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet]
        calc
          _ ≤ eLpNorm χ ∞ ν * eLpNorm u 2 ν :=
            eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hu.aestronglyMeasurable χ
          _ ≤ 1 * 1 := mul_le_mul' hχBound huBound
          _ = 1 := mul_one _
      change ‖hu'.toLp u'‖ ≤ 1
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa only [ENNReal.ofReal_one] using huNorm)
    · exact weakDerivative_congr hWeak'
        ((MemLp.coeFn_toLp hu').symm.restrict (s := univ)) Filter.EventuallyEq.rfl
    · change eLpNorm (Ω.indicator Dχ) 2 μ ≤ _
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (μ := μ) (p := 2) (f := Dχ) hΩ.measurableSet,
        ENNReal.ofReal_add zero_le_one hb, ENNReal.ofReal_one, hbLp]
      calc
        _ ≤ eLpNorm χ ∞ ν * eLpNorm D 2 ν + eLpNorm (fderiv ℝ χ) ∞ ν * eLpNorm u 2 ν :=
          eLpNorm_cutoffDerivative_le (hχ.of_le (by simp)) hu.aestronglyMeasurable hD.aestronglyMeasurable
        _ ≤ 1 * 1 + eLpNorm (fderiv ℝ χ) ∞ ν * 1 :=
          add_le_add (mul_le_mul' hχBound hDBound) (mul_le_mul' le_rfl huBound)
        _ = _ := by simp only [mul_one]
  let w := restrictL2 μ Ω U
  refine ⟨w, ⟨U, subset_closure hU, rfl⟩, ?_⟩
  have hw : (w : G → F) =ᵐ[ν] uχ := by
    refine (coeFn_restrictL2 μ Ω U).trans (((MemLp.coeFn_toLp hu').restrict (s := Ω)).trans ?_)
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    simp [u', hx]
  have hDiff : ⇑(v.val.1 - w) =ᵐ[ν] (fun x => u x - χ x • u x) := by
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [hw] with x hx
    change u x - (w : G → F) x = u x - χ x • u x
    rw [hx]
  have hTail : MemLp u 2 (μ.restrict (Ω \ K)) := by
    simpa only [ν, Measure.restrict_restrict_of_subset sdiff_subset] using hu.restrict (Ω \ K)
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hDiff]
  apply ENNReal.toReal_mono hTail.eLpNorm_lt_top.ne
  calc
    _ ≤ eLpNorm ((Ω \ K).indicator u) 2 ν := by
      apply eLpNorm_mono_ae
      apply ae_restrict_of_forall_mem hΩ.measurableSet
      intro x hx
      by_cases hxK : x ∈ K
      · rw [hχOne x hxK, one_smul, sub_self, norm_zero]
        exact norm_nonneg _
      · have hEq : u x - χ x • u x = (1 - χ x) • u x := by rw [sub_smul, one_smul]
        rw [indicator_of_mem (show x ∈ Ω \ K from ⟨hx, hxK⟩), hEq, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr (hχRange x).2)]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 (hχRange x).1)
          (norm_nonneg (u x))
    _ = _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (hΩ.measurableSet.diff hK.isClosed.measurableSet)]
      exact congrArg (fun ρ : Measure G => eLpNorm u 2 ρ)
        (Measure.restrict_restrict_of_subset sdiff_subset)

/-- Uniform tightness of the `L²` mass on the weak `H¹` unit ball implies
compactness of its value projection on the open domain. -/
theorem isCompactOperator_valueProjection_of_tightness
    (μ : Measure G) [μ.IsAddHaarMeasure] {Ω : Set G} (hΩ : IsOpen Ω)
    (hTight : ∀ ε : ℝ, 0 < ε → ∃ K : Set G, IsCompact K ∧ K ⊆ Ω ∧
      ∀ v : weakH1Jets (F := F) μ Ω, ‖v‖ ≤ 1 →
        eLpNorm (v.val.1 : G → F) 2 (μ.restrict (Ω \ K)) ≤ ENNReal.ofReal ε) :
    IsCompactOperator (valueProjection μ Ω (F := F)) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (valueProjection μ Ω (F := F)).toLinearMap zero_lt_one).2
  suffices hTotal : TotallyBounded ((valueProjection μ Ω (F := F)) '' closedBall 0 1) from
    hTotal.closure.isCompact_of_isClosed isClosed_closure
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨K, hK, hKΩ, hTail⟩ := hTight (ε / 2) (half_pos hε)
  obtain ⟨A, hA, hApprox⟩ := exists_compact_cutoff_value_approximation (F := F) μ hΩ hK hKΩ
  obtain ⟨T, hTf, hCover⟩ := Metric.totallyBounded_iff.1 hA.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨T, hTf, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv' : ‖v‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hv
  obtain ⟨w, hw, hDist⟩ := hApprox v hv'
  have hNear : dist v.val.1 w ≤ ε / 2 := hDist.trans
    (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hTail v hv'))
  have hwT : w ∈ ⋃ y ∈ T, ball y (ε / 2) := hCover hw
  simp only [mem_iUnion, mem_ball, Lemma02FixedDomainCompact.valueProjection_apply] at hwT ⊢
  obtain ⟨y, hy, hwy⟩ := hwT
  refine ⟨y, hy, ?_⟩
  calc
    dist v.val.1 y ≤ dist v.val.1 w + dist w y := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hNear hwy
    _ = ε := add_halves ε

end DropFormation.Manuscript.AppA.Lemma02LipschitzInteriorCompact
