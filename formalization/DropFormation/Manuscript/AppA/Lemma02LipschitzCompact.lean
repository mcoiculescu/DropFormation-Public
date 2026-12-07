import DropFormation.Manuscript.AppA.Lemma02LipschitzBoundaryMass
import DropFormation.Manuscript.AppA.Lemma02LipschitzCharts
import DropFormation.Manuscript.AppA.Lemma02LipschitzInteriorCompact
import DropFormation.Manuscript.AppA.Lemma03EndExtension

/-!
Rellich compactness for a fixed bounded Lipschitz domain. The finite chart
cover converts the normal-fiber estimates to a uniform bound on the mass
near the boundary. Compact interior cutoffs then give (L^2) compactness.
-/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

namespace DropFormation.Manuscript.AppA.Lemma02LipschitzCompact

open Lemma02FixedDomainCompact Lemma02LipschitzBoundaryMass Lemma02LipschitzCharts
open Lemma02LipschitzInteriorCompact Lemma03AffineTransport Lemma03EndExtension
open Lemma03GraphTransport Lemma03LocalMollify Lemma03PhysicalH1 Lemma03WeakGraphTrace

private theorem eLpNorm_restrict_cover_le_sum {G E : Type*} [MeasurableSpace G]
    [NormedAddCommGroup E] {μ : Measure G} {u : G → E} {Q : Set G}
    (hQ : MeasurableSet Q) {n : ℕ} (S : Fin n → Set G)
    (hS : ∀ i, MeasurableSet (S i)) (hCover : Q ⊆ ⋃ i, S i)
    (hMem : ∀ i, MemLp u 2 (μ.restrict (S i))) :
    eLpNorm u 2 (μ.restrict Q) ≤ ∑ i, eLpNorm u 2 (μ.restrict (S i)) := by
  classical
  let f (i : Fin n) : G → ℝ := (S i).indicator (fun x => ‖u x‖)
  have hf0 (i : Fin n) (x : G) : 0 ≤ f i x := by
    by_cases hx : x ∈ S i <;> simp [f, hx]
  have hf (i : Fin n) : MemLp (f i) 2 μ :=
    (memLp_indicator_iff_restrict (f := fun x => ‖u x‖) (hS i)).2 (hMem i).norm
  have hCompare : eLpNorm (Q.indicator u) 2 μ ≤ eLpNorm (∑ i, f i) 2 μ := by
    refine eLpNorm_mono fun x => ?_
    rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hf0 i x)]
    by_cases hx : x ∈ Q
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hCover hx)
      rw [indicator_of_mem hx, show ‖u x‖ = f i x by simp [f, hi]]
      exact Finset.single_le_sum (fun j _ => hf0 j x) (Finset.mem_univ i)
    · rw [indicator_of_notMem hx, norm_zero]
      exact Finset.sum_nonneg fun i _ => hf0 i x
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hQ]
  refine hCompare.trans ((eLpNorm_sum_le (fun i _ => (hf i).aestronglyMeasurable)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_)
  exact Finset.sum_le_sum fun i _ => by
    change eLpNorm ((S i).indicator (fun x => ‖u x‖)) 2 μ ≤ _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (μ := μ) (p := 2) (f := fun x => ‖u x‖) (hS i),
      eLpNorm_norm]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 1700000 in
private theorem chartUnitMass {Ω : Set Cartesian} (hΩ : IsOpen Ω) (C : LocalizedChart Ω)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδR : δ ≤ C.width / 2)
    (j : weakH1Jets (F := F) volume Ω) (hj : ‖j‖ ≤ 1) :
    let S := affineChart C.linear C.offset '' graphColumn C.graph C.base δ
    (eLpNorm (j.val.1 : Cartesian → F) 2 (volume.restrict S)).toReal ^ 2 ≤
      δ * (2 / C.width + 1 + ‖C.linear.toContinuousLinearMap‖ ^ 2) := by
  dsimp only
  let u : Cartesian → F := j.val.1
  let D : Cartesian → Cartesian →L[ℝ] F := j.val.2
  let A := affineChart C.linear C.offset
  let ΩP := graphPatch C.graph C.patch
  let ν : Measure (Transverse × ℝ) := (volume : Measure Transverse).prod volume
  let w := u ∘ A
  let E := affinePullbackDerivative C.linear C.offset D
  let Q (r : ℝ) := boundaryColumn C.graph C.base r
  let S := A '' Q δ
  have hQ (r : ℝ) : graphColumn C.graph C.base r = Q r :=
    graphColumn_eq_preimage_inter_graphCollar _ _ _
  have hQwidth : Q C.width ⊆ ΩP := by rw [← hQ]; exact C.column_subset_graphPatch
  have hδR' : δ ≤ C.width := hδR.trans (by linarith only [C.width_pos])
  have hQδ : Q δ ⊆ ΩP := (boundaryColumn_mono hδR').trans hQwidth
  have hPre : ΩP ⊆ A ⁻¹' Ω := by
    change graphPatch C.graph C.patch ⊆ A ⁻¹' Ω
    rw [C.domain_eq]
    exact inter_subset_right
  have hSΩ : S ⊆ Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact hPre (hQδ hp)
  have hSM : MeasurableSet S := A.toMeasurableEquiv.measurableSet_image.2 (by
    rw [← hQ]
    exact measurableSet_graphColumn C.lipschitz.continuous.measurable C.measurableSet_base δ)
  have hSpre : A ⁻¹' S = Q δ := by
    ext p
    constructor
    · rintro ⟨q, hq, hqp⟩
      exact (A.injective hqp) ▸ hq
    · exact fun hp => ⟨p, hp, rfl⟩
  have hu : MemLp u 2 (volume.restrict Ω) := Lp.memLp j.val.1
  have hD : MemLp D 2 (volume.restrict Ω) := Lp.memLp j.val.2
  have hW : WeakDerivative ν ΩP w E :=
    weakDerivative_restrict hPre (weakDerivative_affinePullback C.linear C.offset
      C.measurePreserving hΩ.measurableSet j.prop)
  have hw : MemLp w 2 (ν.restrict ΩP) :=
    (memLp_affinePullback C.linear C.offset C.measurePreserving hΩ.measurableSet hu).mono_measure
      (Measure.restrict_mono_set _ hPre)
  have hE : MemLp E 2 (ν.restrict ΩP) :=
    (memLp_affinePullbackDerivative C.linear C.offset C.measurePreserving hΩ.measurableSet hD).mono_measure
      (Measure.restrict_mono_set _ hPre)
  have hMass := weak_boundary_mass (volume : Measure Transverse) C.lipschitz.continuous
    C.measurableSet_base C.width_pos hδ hδR C.isOpen_patch C.isBounded_patch
    (by simpa only [hQ] using C.compact_closure_column)
    (by simpa only [hQ] using C.closure_column_subset_patch) hW hw hE
  have hThin : eLpNorm w 2 (ν.restrict (Q δ)) = eLpNorm u 2 (volume.restrict S) := by
    rw [← hSpre]
    exact eLpNorm_affinePullback C.linear C.offset C.measurePreserving hSM
      (hu.mono_measure (Measure.restrict_mono_set _ hSΩ)).aestronglyMeasurable
  have hUnitU : (eLpNorm u 2 (volume.restrict Ω)).toReal ≤ 1 :=
    (le_max_left ‖j.val.1‖ ‖j.val.2‖).trans hj
  have hUnitD : (eLpNorm D 2 (volume.restrict Ω)).toReal ≤ 1 :=
    (le_max_right ‖j.val.1‖ ‖j.val.2‖).trans hj
  have hThickSub : Q C.width ⊆ A ⁻¹' Ω := hQwidth.trans hPre
  have hUth : (eLpNorm w 2 (ν.restrict (Q C.width))).toReal ≤ 1 := by
    refine (ENNReal.toReal_mono hu.eLpNorm_ne_top ?_).trans hUnitU
    calc
      _ ≤ eLpNorm w 2 (ν.restrict (A ⁻¹' Ω)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hThickSub)
      _ = _ := eLpNorm_affinePullback C.linear C.offset C.measurePreserving hΩ.measurableSet
        hu.aestronglyMeasurable
  have hEth : (eLpNorm E 2 (ν.restrict (Q C.width))).toReal ≤ ‖C.linear.toContinuousLinearMap‖ := by
    have hOp : eLpNorm E 2 (ν.restrict (Q C.width)) ≤ ENNReal.ofReal ‖C.linear.toContinuousLinearMap‖ *
        eLpNorm D 2 (volume.restrict Ω) := by
      calc
        _ ≤ eLpNorm E 2 (ν.restrict (A ⁻¹' Ω)) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hThickSub)
        _ ≤ _ := eLpNorm_affinePullbackDerivative_le C.linear C.offset C.measurePreserving
          hΩ.measurableSet hD.aestronglyMeasurable
    have hOp' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD.eLpNorm_ne_top) hOp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at hOp'
    exact hOp'.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hUnitD (norm_nonneg C.linear.toContinuousLinearMap))
  change (eLpNorm w 2 (ν.restrict (Q δ))).toReal ^ 2 ≤
    δ * ((2 / C.width + 1) * (eLpNorm w 2 (ν.restrict (Q C.width))).toReal ^ 2 +
      (eLpNorm E 2 (ν.restrict (Q C.width))).toReal ^ 2) at hMass
  rw [hThin] at hMass
  rw [hQ]
  refine hMass.trans ?_
  have hc : 0 ≤ 2 / C.width + 1 := add_nonneg (div_nonneg zero_le_two C.width_pos.le) zero_le_one
  have huSq : (2 / C.width + 1) * (eLpNorm w 2 (ν.restrict (Q C.width))).toReal ^ 2 ≤
      2 / C.width + 1 := by
    simpa only [one_pow, mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hUth 2) hc
  exact mul_le_mul_of_nonneg_left
    (add_le_add huSq (pow_le_pow_left₀ ENNReal.toReal_nonneg hEth 2)) hδ

variable [FiniteDimensional ℝ F]

set_option maxHeartbeats 1600000 in
/-- The physical weak (H^1) value projection is compact on every fixed
bounded open domain with Lipschitz boundary. -/
theorem isCompactOperator_lipschitz_valueProjection {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hLip : HasLipschitzBoundary Ω) :
    IsCompactOperator (valueProjection (F := F) volume Ω) := by
  apply isCompactOperator_valueProjection_of_tightness (volume : Measure Cartesian) hΩ
  obtain ⟨n, C, η, hη, hWidth, _, hLayer⟩ := exists_finite_localization hΩ hΩb hLip
  intro ε hε
  let a := ε / ((n : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  let c (i : Fin n) : ℝ := 2 / (C i).width + 1 + ‖(C i).linear.toContinuousLinearMap‖ ^ 2
  have hc (i : Fin n) : 0 ≤ c i := by dsimp [c]; have := (C i).width_pos; positivity
  let M := 1 + ∑ i, c i
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => hc i)
  let δ := min (η / 2) (a ^ 2 / M)
  have hδ : 0 < δ := lt_min (half_pos hη) (div_pos (sq_pos_of_pos ha) hM)
  have hδη : δ ≤ η := (min_le_left _ _).trans (by linarith only [hη])
  have hδw (i : Fin n) : δ ≤ (C i).width / 2 :=
    (min_le_left _ _).trans (by linarith only [hWidth i])
  have hδM : δ * M ≤ a ^ 2 := (le_div_iff₀ hM).1 (min_le_right _ _)
  obtain ⟨K, hK, hKΩ, hCover⟩ := hLayer δ hδ hδη
  refine ⟨K, hK, hKΩ, ?_⟩
  intro j hj
  let u : Cartesian → F := j.val.1
  let S (i : Fin n) := affineChart (C i).linear (C i).offset ''
    graphColumn (C i).graph (C i).base δ
  have hS (i : Fin n) : MeasurableSet (S i) :=
    (affineChart (C i).linear (C i).offset).toMeasurableEquiv.measurableSet_image.2
      (measurableSet_graphColumn (C i).lipschitz.continuous.measurable (C i).measurableSet_base δ)
  have hSΩ (i : Fin n) : S i ⊆ Ω := by
    rintro _ ⟨p, hp, rfl⟩
    have hQ : graphColumn (C i).graph (C i).base δ ⊆ graphColumn (C i).graph (C i).base (C i).width := by
      rw [graphColumn_eq_preimage_inter_graphCollar, graphColumn_eq_preimage_inter_graphCollar]
      exact boundaryColumn_mono (hδη.trans (hWidth i))
    have h := (C i).column_subset_graphPatch (hQ hp)
    rw [(C i).domain_eq] at h
    exact h.2
  have hUMem (i : Fin n) : MemLp u 2 (volume.restrict (S i)) :=
    (Lp.memLp j.val.1).mono_measure (Measure.restrict_mono_set _ (hSΩ i))
  have hLocal (i : Fin n) : eLpNorm u 2 (volume.restrict (S i)) ≤ ENNReal.ofReal a := by
    have hiM : c i ≤ M := (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
    have hSq := (chartUnitMass hΩ (C i) hδ.le (hδw i) j hj).trans
      ((mul_le_mul_of_nonneg_left hiM hδ.le).trans hδM)
    have h := (sq_le_sq₀ ENNReal.toReal_nonneg ha.le).1 hSq
    exact (ENNReal.toReal_le_toReal (hUMem i).eLpNorm_ne_top ENNReal.ofReal_ne_top).1
      (by simpa only [ENNReal.toReal_ofReal ha.le] using h)
  calc
    _ ≤ ∑ i, eLpNorm u 2 (volume.restrict (S i)) :=
      eLpNorm_restrict_cover_le_sum (hΩ.measurableSet.diff hK.isClosed.measurableSet) S hS hCover hUMem
    _ ≤ ∑ _ : Fin n, ENNReal.ofReal a := Finset.sum_le_sum fun i _ => hLocal i
    _ = ENNReal.ofReal ((n : ℝ) * a) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
      dsimp [a]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      rw [mul_comm (n : ℝ), mul_add, mul_one]
      exact le_add_of_nonneg_right hε.le)

end DropFormation.Manuscript.AppA.Lemma02LipschitzCompact
