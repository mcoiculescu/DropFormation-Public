import DropFormation.Manuscript.AppA.Lemma01LiftExtension
import DropFormation.Manuscript.AppA.Lemma01LpRestriction
import DropFormation.Manuscript.AppA.Lemma01MeanZeroDensity

/-!
# The normalized zero-trace divergence inverse

Once a star-shaped domain is normalized to the unit ball, its mean-zero
$L^2$ space embeds isometrically into the global $L^2$ completion of the
classical sources. Restricting the divergence of the constructed jet
recovers the original source.
-/

namespace DropFormation.Manuscript.AppA.Lemma01MeanZeroInverse

open Bornology Function MeasureTheory Metric Set
open DropFormation.Manuscript.AppA.Lemma01LiftExtension
open DropFormation.Manuscript.AppA.Lemma01LpRestriction
open DropFormation.Manuscript.AppA.Lemma01MeanZeroDensity
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
open scoped ContDiff

noncomputable section

/-- The closed subspace of the restricted scalar $L^2$ space with zero integral. -/
def meanZeroL2 (Ω : Set Cartesian) (hΩb : IsBounded Ω) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)) :=
  letI : IsFiniteMeasure ((volume : Measure Cartesian).restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  (l2IntegralCLM (volume.restrict Ω)).ker

theorem mem_meanZeroL2_iff {Ω : Set Cartesian} (hΩb : IsBounded Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    f ∈ meanZeroL2 Ω hΩb ↔ (∫ x in Ω, f x) = 0 :=
  Iff.rfl

private theorem zeroExtendLp_classicalSource {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (q : classicalMeanZeroSource Ω)
    (hq : MemLp (q : Cartesian → ℝ) 2 (volume.restrict Ω)) :
    zeroExtendLp Ω hΩ.measurableSet (hq.toLp q) = sourceClass Ω q := by
  apply Lp.ext
  refine (zeroExtendLp_coeFn Ω hΩ.measurableSet (hq.toLp q)).trans ?_
  refine ((ae_eq_restrict_iff_indicator_ae_eq hΩ.measurableSet).1 hq.coeFn_toLp).trans ?_
  have hqOutside (x : Cartesian) (hx : x ∉ Ω) : (q : Cartesian → ℝ) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hxSupp ↦ hx (q.property.2.2.1 hxSupp))
  have hIndicator : Ω.indicator (q : Cartesian → ℝ) = q := by
    ext x
    by_cases hx : x ∈ Ω
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hqOutside x hx]
  rw [hIndicator]
  have hGlobal : MemLp (q : Cartesian → ℝ) 2 (volume : Measure Cartesian) :=
    q.property.1.continuous.memLp_of_hasCompactSupport q.property.2.1
  exact hGlobal.coeFn_toLp.symm

private theorem zeroExtendLp_mem_meanZeroSourceClosure {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hΩb : IsBounded Ω) (f : meanZeroL2 Ω hΩb) :
    zeroExtendLp Ω hΩ.measurableSet f ∈ meanZeroSourceClosure Ω := by
  let fLp : Lp ℝ 2 (volume.restrict Ω) := f
  let E := zeroExtendLp Ω hΩ.measurableSet
  change E fLp ∈ closure (LinearMap.range (sourceClass Ω) : Set _)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hf : MemLp (fLp : Cartesian → ℝ) 2 (volume.restrict Ω) := Lp.memLp fLp
  have hf₀ : (∫ x in Ω, fLp x) = 0 := (mem_meanZeroL2_iff hΩb fLp).1 f.property
  obtain ⟨q, hq, hqK, hqΩ, hq₀, hError⟩ :=
    exists_smooth_meanZero_source_lpNorm_sub_lt hΩ hΩb hf hf₀ hε
  have hqGlobal : (∫ x, q x) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hxSupp ↦ hx (hqΩ hxSupp)))]
    exact hq₀
  let qSmooth : classicalMeanZeroSource Ω := ⟨q, hq, hqK, hqΩ, hqGlobal⟩
  have hqLp : MemLp q 2 (volume.restrict Ω) := hq.continuous.memLp_of_hasCompactSupport hqK
  have hDiff : fLp - hqLp.toLp q = (hf.sub hqLp).toLp ((fLp : Cartesian → ℝ) - q) := by
    simpa only [Lp.toLp_coeFn fLp hf] using (MemLp.toLp_sub hf hqLp).symm
  refine ⟨sourceClass Ω qSmooth, LinearMap.mem_range_self _ qSmooth, ?_⟩
  rw [← zeroExtendLp_classicalSource hΩ qSmooth hqLp]
  change dist (E fLp) (E (hqLp.toLp q)) < ε
  rw [dist_eq_norm, ← map_sub, norm_zeroExtendLp_apply, hDiff,
    Lp.norm_toLp, toReal_eLpNorm (hf.sub hqLp).aestronglyMeasurable]
  exact hError

set_option maxHeartbeats 900000 in
/-- On a domain star-shaped about every point of the unit ball, the
reference inverse is bounded by `K D^(5/2)` at gradient level, expressed
as a square root of `K² D^5`. -/
theorem exists_normalized_meanZeroDivergenceLift :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Set Cartesian} (hΩ : IsOpen Ω) (hΩb : IsBounded Ω),
      (∀ z ∈ ball (0 : Cartesian) 1, StarConvex ℝ z Ω) →
      ∀ {D : ℝ}, 1 ≤ D → Ω ⊆ closedBall 0 D →
        ∃ B : meanZeroL2 Ω hΩb →L[ℝ] zeroTraceGraph Ω,
          (∀ q, divergenceClass Ω (B q) = zeroExtendLp Ω hΩ.measurableSet q) ∧
          (∀ q, restrictionLp Ω (divergenceClass Ω (B q)) = (q : Lp ℝ 2 (volume.restrict Ω))) ∧
          ∀ q, ‖gradientComponent Ω (B q)‖ ≤ Real.sqrt (C * D ^ 5) * ‖q‖ := by
  obtain ⟨hBump, hBumpK, hBumpBall, _, hBump₀⟩ := unitBallBump_spec
  obtain ⟨C, hC, hLift⟩ := exists_referenceDivergenceLift hBump hBumpK hBump₀
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hΩb hStar D hD hBall
  obtain ⟨B, hTrace, hBound⟩ :=
    hLift hΩ.measurableSet (fun z hz ↦ hStar z (hBumpBall hz)) hD hBall
  let E : meanZeroL2 Ω hΩb →L[ℝ] meanZeroSourceClosure Ω :=
    ((zeroExtendLp Ω hΩ.measurableSet).comp (meanZeroL2 Ω hΩb).subtypeL).codRestrict
      (meanZeroSourceClosure Ω) (zeroExtendLp_mem_meanZeroSourceClosure hΩ hΩb)
  have hExt (q : meanZeroL2 Ω hΩb) : (E q : Lp ℝ 2 volume) = zeroExtendLp Ω hΩ.measurableSet q :=
    rfl
  refine ⟨B.comp E, ?_, ?_, ?_⟩
  · intro q
    exact (hTrace (E q)).trans (hExt q)
  · intro q
    change restrictionLp Ω (divergenceClass Ω (B (E q))) = _
    rw [hTrace, hExt, restrictionLp_zeroExtendLp]
  · intro q
    change ‖gradientComponent Ω (B (E q))‖ ≤ _
    have hE : ‖E q‖ = ‖q‖ := norm_zeroExtendLp_apply Ω hΩ.measurableSet q
    rw [← hE]
    exact hBound (E q)

set_option maxHeartbeats 600000 in
/-- In normalized coordinates the enclosing radius may be taken to be
the diameter of the star-shaped domain. -/
theorem exists_normalized_meanZeroDivergenceLift_diam :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Set Cartesian} (hΩ : IsOpen Ω) (hΩb : IsBounded Ω),
      Ω.Nonempty → (∀ z ∈ ball (0 : Cartesian) 1, StarConvex ℝ z Ω) →
        ∃ B : meanZeroL2 Ω hΩb →L[ℝ] zeroTraceGraph Ω,
          (∀ q, divergenceClass Ω (B q) = zeroExtendLp Ω hΩ.measurableSet q) ∧
          (∀ q, restrictionLp Ω (divergenceClass Ω (B q)) = (q : Lp ℝ 2 (volume.restrict Ω))) ∧
          ∀ q, ‖gradientComponent Ω (B q)‖ ≤ Real.sqrt (C * diam Ω ^ 5) * ‖q‖ := by
  obtain ⟨C, hC, hLift⟩ := exists_normalized_meanZeroDivergenceLift
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hΩb hNE hStar
  have hUnit : ball (0 : Cartesian) 1 ⊆ Ω := fun x hx ↦ (hStar x hx).mem hNE
  let e : Cartesian := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have heNorm : ‖e‖ = 1 / 2 := by norm_num [e, norm_smul]
  have he : e ∈ Ω :=
    hUnit (mem_ball.mpr (by rw [dist_zero_right, heNorm]; norm_num))
  have heNeg : -e ∈ Ω :=
    hUnit (mem_ball.mpr (by rw [dist_zero_right, norm_neg, heNorm]; norm_num))
  have hD : 1 ≤ diam Ω := by
    calc
      1 = dist e (-e) := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e, norm_smul, heNorm]
        norm_num
      _ ≤ diam Ω := dist_le_diam_of_mem hΩb he heNeg
  have hzero : (0 : Cartesian) ∈ Ω := hUnit (mem_ball_self zero_lt_one)
  have hBall : Ω ⊆ closedBall 0 (diam Ω) :=
    fun x hx ↦ mem_closedBall.mpr (dist_le_diam_of_mem hΩb hx hzero)
  exact hLift hΩ hΩb hStar hD hBall

end

end DropFormation.Manuscript.AppA.Lemma01MeanZeroInverse
