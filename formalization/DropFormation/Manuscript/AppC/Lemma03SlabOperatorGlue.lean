import DropFormation.Manuscript.AppC.Lemma03SlabLiftGlue

/-!
# Bounded assembly of disjoint slab operators

An `L²` datum restricts to the integer slabs. The square integral of the
assembled output is the sum of the square integrals on those slabs, so the
assembled operator retains the common norm bound.
-/

namespace DropFormation.Manuscript.AppC.Lemma03SlabOperatorGlue

open Filter MeasureTheory Set
open Lemma03SlabLiftGlue
open scoped ENNReal

noncomputable section

def restrictIntegerSlab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set Cartesian) (i : ℤ) : Lp E 2 (volume.restrict Ω) →L[ℝ] Lp E 2 (volume.restrict (integerSlab Ω i)) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
    rw [one_smul]
    exact Measure.restrict_mono_set volume fun _ hx => hx.1)

theorem restrictIntegerSlab_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set Cartesian) (i : ℤ) (q : Lp E 2 (volume.restrict Ω)) :
    restrictIntegerSlab Ω i q =ᵐ[volume.restrict (integerSlab Ω i)] q :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ q

private theorem lp_sq_eq_lintegral {E : Type*} [NormedAddCommGroup E] {μ : Measure Cartesian}
    (u : Lp E 2 μ) : ‖u‖ₑ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp),
    ENNReal.toReal_ofNat, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

theorem exists_gluedSlabOperator {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (B : ∀ i : ℤ, Lp X 2 (volume.restrict (integerSlab Ω i)) →L[ℝ] Lp Y 2 (volume.restrict (integerSlab Ω i)))
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ i : ℤ, ‖B i‖ ≤ C) :
    ∃ T : Lp X 2 (volume.restrict Ω) →L[ℝ] Lp Y 2 (volume.restrict Ω), ‖T‖ ≤ C ∧
      ∀ q i, T q =ᵐ[volume.restrict (integerSlab Ω i)] B i (restrictIntegerSlab Ω i q) := by
  let μ := volume.restrict Ω
  let ν (i : ℤ) := volume.restrict (integerSlab Ω i)
  let piece (i : ℤ) := (B i).comp (restrictIntegerSlab Ω i)
  let f (q : Lp X 2 μ) (i : ℤ) : Cartesian → Y := piece i q
  have hMeasure : μ = Measure.sum ν := by
    change volume.restrict Ω = _
    rw [← iUnion_integerSlab Ω, Measure.restrict_iUnion (integerSlab_disjoint Ω)
      (measurableSet_integerSlab hΩ)]
  have hAE : ae μ = ae (Measure.sum ν) := congrArg ae hMeasure
  have hBound (q : Lp X 2 μ) (i : ℤ) : (∫⁻ x, ‖f q i x‖ₑ ^ (2 : ℝ) ∂ν i) ≤
      ENNReal.ofReal C ^ 2 * ∫⁻ x, ‖q x‖ₑ ^ (2 : ℝ) ∂ν i := by
    let qi := restrictIntegerSlab Ω i q
    have hq : (∫⁻ x, ‖qi x‖ₑ ^ (2 : ℝ) ∂ν i) = ∫⁻ x, ‖q x‖ₑ ^ (2 : ℝ) ∂ν i :=
      lintegral_congr_ae ((restrictIntegerSlab_ae Ω i q).mono fun _ hx =>
        congrArg (fun v : X => ‖v‖ₑ ^ (2 : ℝ)) hx)
    have hNorm : ‖B i qi‖ ≤ C * ‖qi‖ :=
      ((B i).le_opNorm qi).trans (mul_le_mul_of_nonneg_right (hB i) (norm_nonneg qi))
    have hEnorm : ‖B i qi‖ₑ ≤ ENNReal.ofReal C * ‖qi‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal hNorm
    change (∫⁻ x, ‖B i qi x‖ₑ ^ (2 : ℝ) ∂ν i) ≤ _
    rw [← hq, ← lp_sq_eq_lintegral, ← lp_sq_eq_lintegral, ← mul_pow]
    exact pow_le_pow_left' hEnorm 2
  have hSum (q : Lp X 2 μ) : (∑' i, ∫⁻ x, ‖f q i x‖ₑ ^ (2 : ℝ) ∂ν i) ≤
      ENNReal.ofReal C ^ 2 * ‖q‖ₑ ^ 2 := by
    calc
      _ ≤ ∑' i, ENNReal.ofReal C ^ 2 * (∫⁻ x, ‖q x‖ₑ ^ (2 : ℝ) ∂ν i) :=
        ENNReal.tsum_le_tsum (hBound q)
      _ = _ := by
        have hIntegral := congrArg (fun m => ∫⁻ x, ‖q x‖ₑ ^ (2 : ℝ) ∂m) hMeasure
        rw [ENNReal.tsum_mul_left, lp_sq_eq_lintegral, hIntegral, lintegral_sum_measure]
  have hMem (q : Lp X 2 μ) : MemLp (glue (f q)) 2 μ := by
    apply memLp_glue hΩ (f q) (fun i => Lp.aestronglyMeasurable (piece i q))
    have hqFin : ‖q‖ₑ < ∞ := by rw [Lp.enorm_def]; exact lt_top_iff_ne_top.mpr (Lp.eLpNorm_ne_top q)
    exact (hSum q).trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.pow_lt_top hqFin))
  let T (q : Lp X 2 μ) := (hMem q).toLp (glue (f q))
  have hRep (q : Lp X 2 μ) (i : ℤ) : T q =ᵐ[ν i] piece i q := by
    have hs : ν i ≤ μ := Measure.restrict_mono_set volume fun _ hx => hx.1
    refine ((hMem q).coeFn_toLp.filter_mono (ae_mono hs)).trans ?_
    exact (ae_restrict_mem (measurableSet_integerSlab hΩ i)).mono fun x hx => glue_eqOn Ω (f q) i hx
  have hNorm (q : Lp X 2 μ) : ‖T q‖ ≤ C * ‖q‖ := by
    have hSq : ‖T q‖ₑ ^ 2 ≤ (ENNReal.ofReal C * ‖q‖ₑ) ^ 2 := by
      rw [lp_sq_eq_lintegral, mul_pow]
      have he : (∫⁻ x, ‖T q x‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ x, ‖glue (f q) x‖ₑ ^ (2 : ℝ) ∂μ :=
        lintegral_congr_ae ((hMem q).coeFn_toLp.mono fun _ hx =>
          congrArg (fun v : Y => ‖v‖ₑ ^ (2 : ℝ)) hx)
      rw [he, lintegral_glue hΩ]
      exact hSum q
    have he : ‖T q‖ₑ ≤ ENNReal.ofReal C * ‖q‖ₑ :=
      (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).1 (by simpa only [ENNReal.rpow_two] using hSq)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC] at he
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (norm_nonneg q))).1 he
  let L : Lp X 2 μ →ₗ[ℝ] Lp Y 2 μ := {
    toFun := T
    map_add' := by
      intro q r
      apply Lp.ext
      rw [hAE]
      apply Measure.ae_sum_iff.mpr
      intro i
      have hs : ν i ≤ μ := Measure.restrict_mono_set volume fun _ hx => hx.1
      have hAdd : T q + T r =ᵐ[ν i] fun x => T q x + T r x :=
        (Lp.coeFn_add (T q) (T r)).filter_mono (ae_mono hs)
      filter_upwards [hRep (q + r) i, hRep q i, hRep r i, hAdd, Lp.coeFn_add (piece i q) (piece i r)] with
        x hqr hq hr hT hBqr
      change T (q + r) x = (T q + T r) x
      rw [hqr, hT, hq, hr, map_add (piece i)]
      exact hBqr
    map_smul' := by
      intro a q
      apply Lp.ext
      rw [hAE]
      apply Measure.ae_sum_iff.mpr
      intro i
      have hs : ν i ≤ μ := Measure.restrict_mono_set volume fun _ hx => hx.1
      have hSmul : a • T q =ᵐ[ν i] fun x => a • T q x :=
        (Lp.coeFn_smul a (T q)).filter_mono (ae_mono hs)
      filter_upwards [hRep (a • q) i, hRep q i, hSmul, Lp.coeFn_smul a (piece i q)] with x haq hq hT hBaq
      change T (a • q) x = (a • T q) x
      rw [haq, hT, hq, map_smul (piece i)]
      exact hBaq }
  exact ⟨L.mkContinuous C hNorm, LinearMap.mkContinuous_norm_le _ hC hNorm, hRep⟩

end

end DropFormation.Manuscript.AppC.Lemma03SlabOperatorGlue
