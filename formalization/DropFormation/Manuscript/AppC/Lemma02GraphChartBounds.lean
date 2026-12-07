import DropFormation.Manuscript.AppB.ScreenedPressureSlab
import DropFormation.Manuscript.AppC.Lemma02RadiusNormalization
import DropFormation.Manuscript.AppC.Prop01GraphChange
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open ContinuousLinearMap Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppB.ScreenedPressureSlab Prop01GraphChange

private abbrev CartOperator := Cartesian →L[ℝ] Cartesian

private noncomputable def axialCoordinate : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj 2

private noncomputable def axialProjection : CartOperator :=
  axialCoordinate.smulRight (EuclideanSpace.single 2 1)

private noncomputable def transverseProjection : CartOperator :=
  ContinuousLinearMap.id ℝ Cartesian - axialProjection

private noncomputable def axialRankOne : Cartesian →L[ℝ] CartOperator :=
  ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian axialCoordinate

private theorem radialDifferential_eq_split (a b : ℝ) (x : Cartesian) :
    radialDifferential a b x =
      a • transverseProjection + axialProjection + axialRankOne (b • transverseProjection x) := by
  ext v i
  fin_cases i <;>
    simp [axialRankOne, axialProjection, transverseProjection, axialCoordinate, smulRightL_apply_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring

/-- Scalar profile bounds give uniform forward and inverse chart derivative bounds once applied
    to the profile and its reciprocal. -/
theorem exists_uniform_radialMap_derivative_bounds {A B C R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R) : ∃ Q : ℝ, 0 ≤ Q ∧
      ∀ (a : ℝ → ℝ), Differentiable ℝ a → Differentiable ℝ (deriv a) →
        ∀ x : Cartesian, ‖x‖ ≤ R → |a (x 2)| ≤ A → |deriv a (x 2)| ≤ B →
          |deriv (deriv a) (x 2)| ≤ C →
          ‖fderiv ℝ (radialMap a) x‖ ≤ Q ∧ ‖fderiv ℝ (fderiv ℝ (radialMap a)) x‖ ≤ Q := by
  let T := transverseProjection
  let Z := axialCoordinate
  let L := axialRankOne
  let R₁ := A * ‖T‖ + ‖axialProjection‖ + ‖L‖ * (B * (‖T‖ * R))
  let R₂ := (B * ‖Z‖) * ‖T‖ + ‖L‖ * (B * ‖T‖ + (C * ‖Z‖) * (‖T‖ * R))
  have hR₁ : 0 ≤ R₁ := by dsimp only [R₁]; positivity
  refine ⟨max R₁ R₂, hR₁.trans (le_max_left _ _), ?_⟩
  intro a ha hd x hx hax hbx hcx
  have hVal : ‖T x‖ ≤ ‖T‖ * R :=
    (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hF : fderiv ℝ (radialMap a) = fun y =>
      a (y 2) • T + axialProjection + L (deriv a (y 2) • T y) := by
    funext y
    rw [(hasFDerivAt_radialMap (x := y) (ha (y 2)).hasDerivAt).fderiv, radialDifferential_eq_split]
  constructor
  · rw [hF]
    apply le_trans _ (le_max_left _ _)
    calc
      _ ≤ ‖a (x 2) • T‖ + ‖axialProjection‖ + ‖L (deriv a (x 2) • T x)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ R₁ := by
        refine add_le_add (add_le_add ?_ le_rfl) ((L.le_opNorm _).trans ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hax (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hbx hVal (norm_nonneg _) hB) (norm_nonneg _)
  · have hα : HasFDerivAt (fun y : Cartesian => a (y 2)) (deriv a (x 2) • Z) x :=
      ((ha (x 2)).hasDerivAt).comp_hasFDerivAt x Z.hasFDerivAt
    have hAxial : HasFDerivAt (fun y : Cartesian => y 2) Z x := Z.hasFDerivAt
    have hDerivA : HasDerivAt (deriv a) (deriv (deriv a) (x 2)) (x 2) := (hd (x 2)).hasDerivAt
    have hβ : HasFDerivAt (fun y : Cartesian => deriv a (y 2)) (deriv (deriv a) (x 2) • Z) x := by
      change HasFDerivAt (deriv a ∘ (fun y : Cartesian => y 2)) (deriv (deriv a) (x 2) • Z) x
      exact HasDerivAt.comp_hasFDerivAt (h₂ := deriv a) (f := fun y : Cartesian => y 2) x hDerivA hAxial
    have hG₁ := (hα.smul_const T).add_const axialProjection
    have hG₂ := L.hasFDerivAt.comp x (hβ.smul T.hasFDerivAt)
    have hG : HasFDerivAt (fun y => a (y 2) • T + axialProjection + L (deriv a (y 2) • T y))
        ((deriv a (x 2) • Z).smulRight T +
          L.comp (deriv a (x 2) • T + (deriv (deriv a) (x 2) • Z).smulRight (T x))) x := hG₁.add hG₂
    rw [hF, hG.fderiv]
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ ‖(deriv a (x 2) • Z).smulRight T‖ +
          ‖L.comp (deriv a (x 2) • T + (deriv (deriv a) (x 2) • Z).smulRight (T x))‖ :=
        norm_add_le ((deriv a (x 2) • Z).smulRight T)
          (L.comp (deriv a (x 2) • T + (deriv (deriv a) (x 2) • Z).smulRight (T x)))
      _ ≤ R₂ := by
        refine add_le_add ?_ ((L.opNorm_comp_le _).trans ?_)
        · rw [norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbx (norm_nonneg _)) (norm_nonneg _)
        · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          refine (norm_add_le _ _).trans ?_
          simp only [norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_right hbx (norm_nonneg _))
            (mul_le_mul (mul_le_mul_of_nonneg_right hcx (norm_nonneg _)) hVal (norm_nonneg _)
              (mul_nonneg hC (norm_nonneg _)))

/-- The radial graph chart preserves the axial interval of a slab. -/
theorem graphChart_preimage_unitSlab {R a : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hh : Continuous h) (hPos : ∀ z, 0 < h z) :
    graphChart hR hh hPos ⁻¹' unitSlab h a = unitSlab (fun _ => R) a := by
  let F := graphChart hR hh hPos
  have hGraph : F ⁻¹' graphTube h = graphTube (fun _ => R) :=
    graphChart_preimage_tube hR hh hPos
  ext x
  have hBody : F x ∈ graphTube h ↔ x ∈ graphTube (fun _ => R) := by
    change x ∈ F ⁻¹' graphTube h ↔ _
    rw [hGraph]
  exact and_congr (by rfl) hBody

/-- The graph chart maps the fixed unit slab onto the physical profile slab. -/
theorem image_unitSlab_graphChart {h : ℝ → ℝ} (hh : Continuous h) (hPos : ∀ z, 0 < h z) :
    let F := graphChart (show 0 < (1 : ℝ) by norm_num) hh hPos
    F '' unitSlab (fun _ => 1) 1 = unitSlab h 1 := by
  intro F
  have hPre : F ⁻¹' unitSlab h 1 = unitSlab (fun _ => 1) 1 :=
    graphChart_preimage_unitSlab (by norm_num) hh hPos
  rw [← hPre]
  exact Set.image_preimage_eq _ F.surjective

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

/-- Positive scalar profiles with two bounded derivatives have reciprocal profiles with common
    bounds of the same order. -/
theorem reciprocal_bounds {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    (hd : Differentiable ℝ (deriv a)) {m A B C : ℝ} (hm : 0 < m)
    (hMin : ∀ z, m ≤ a z) (hMax : ∀ z, a z ≤ A)
    (hB : ∀ z, |deriv a z| ≤ B) (hC : ∀ z, |deriv (deriv a) z| ≤ C) (z : ℝ) :
    |(a z)⁻¹| ≤ m⁻¹ ∧ |deriv (fun y => (a y)⁻¹) z| ≤ B / m ^ 2 ∧
      |deriv (deriv (fun y => (a y)⁻¹)) z| ≤ (C * A ^ 2 + 2 * A * B ^ 2) / m ^ 4 := by
  have hPos (y : ℝ) : 0 < a y := hm.trans_le (hMin y)
  have hA₀ : 0 ≤ A := (hPos z).le.trans (hMax z)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB z)
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC z)
  have hSq : m ^ 2 ≤ a z ^ 2 := (sq_le_sq₀ hm.le (hPos z).le).mpr (hMin z)
  have hInvDeriv : deriv (fun y => (a y)⁻¹) = fun y => -deriv a y / a y ^ 2 := funext fun y =>
    deriv_fun_inv'' (ha y) (hPos y).ne'
  have hInvDeriv₂ : deriv (deriv (fun y => (a y)⁻¹)) z =
      (-deriv (deriv a) z * a z ^ 2 - (-deriv a z) * (2 * a z * deriv a z)) / (a z ^ 2) ^ 2 := by
    rw [hInvDeriv]
    have hNum : HasDerivAt (fun y => -deriv a y) (-deriv (deriv a) z) z :=
      (hd z).hasDerivAt.neg
    have hDen : HasDerivAt (fun y => a y ^ 2) (2 * a z * deriv a z) z := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (ha z).hasDerivAt.fun_pow 2
    exact (hNum.fun_div hDen (pow_ne_zero _ (hPos z).ne')).deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.mpr (hPos z))]
    exact inv_le_inv₀ (hPos z) hm |>.2 (hMin z)
  · rw [hInvDeriv, abs_div, abs_neg, abs_of_pos (pow_pos (hPos z) _)]
    exact div_le_div₀ hB₀ (hB z) (pow_pos hm _) hSq
  · rw [hInvDeriv₂, abs_div, abs_of_pos (pow_pos (pow_pos (hPos z) 2) 2)]
    apply div_le_div₀ (by positivity) _ (pow_pos hm _) _
    · have hSqMax : a z ^ 2 ≤ A ^ 2 := (sq_le_sq₀ (hPos z).le hA₀).mpr (hMax z)
      have hTerm₁ := mul_le_mul (hC z) hSqMax (sq_nonneg _) hC₀
      have hTerm₂ : |deriv a z| * (2 * a z * |deriv a z|) ≤ 2 * A * B ^ 2 := by
        calc
          _ ≤ B * (2 * A * B) := mul_le_mul (hB z)
            (mul_le_mul (mul_le_mul_of_nonneg_left (hMax z) (by norm_num)) (hB z)
              (abs_nonneg _) (by positivity))
            (mul_nonneg (mul_nonneg (by norm_num) (hPos z).le) (abs_nonneg _)) hB₀
          _ = _ := by ring
      calc
        _ ≤ |-deriv (deriv a) z * a z ^ 2| + |(-deriv a z) * (2 * a z * deriv a z)| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le _ (-((-deriv a z) * (2 * a z * deriv a z)))
        _ ≤ _ := by
          simp only [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (a z)),
            abs_of_pos (hPos z), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact add_le_add hTerm₁ hTerm₂
    · rw [show m ^ 4 = (m ^ 2) ^ 2 by ring]
      exact (sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mpr hSq

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppB.ScreenedPressureSlab Prop01GraphChange

/-- The normalized graph slabs have one C² chart bound in both directions. -/
theorem exists_uniform_normalized_graphChart_derivatives : ∃ Q : ℝ, 0 ≤ Q ∧
    ∀ (h : ℝ → ℝ) (c : ℝ), ContDiff ℝ 2 h →
      (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) → (∀ z, |deriv h z| ≤ 1 / 40) →
      (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) →
      ∃ F : Cartesian ≃ₜ Cartesian, ContDiff ℝ 2 F ∧ ContDiff ℝ 2 F.symm ∧
        F '' unitSlab (fun _ => 1) 1 = unitSlab (normalizedHeight h c) 1 ∧
        (∀ x ∈ unitSlab (fun _ => 1) 1, ‖fderiv ℝ F x‖ ≤ Q ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ Q) ∧
        (∀ y ∈ F '' unitSlab (fun _ => 1) 1,
          ‖fderiv ℝ F.symm y‖ ≤ Q ∧ ‖fderiv ℝ (fderiv ℝ F.symm) y‖ ≤ Q) := by
  let U := unitSlab (fun _ => 1) 1
  let W := unitSlab (fun _ => 11 / 10) 1
  have hW : Bornology.IsBounded W := isBounded_unitSlab (by norm_num) (fun _ _ => le_rfl)
  obtain ⟨R, hR⟩ := hW.exists_norm_le
  obtain ⟨Q, hQ, hNorm⟩ := exists_uniform_radialMap_derivative_bounds
    (A := 4) (B := 4) (C := 4) (R := max R 0) (by norm_num) (by norm_num) (by norm_num) (le_max_right _ _)
  refine ⟨Q, hQ, ?_⟩
  intro h c hh hHeight hSlope hCurve
  let H := normalizedHeight h c
  have hC : h c ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9 / 10) (hHeight c).1)
  have hD : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hAll (z : ℝ) := normalizedHeight_bounds hD hh.differentiable_deriv_two hHeight hSlope hCurve c z
  have hMin (z : ℝ) : (9 / 11 : ℝ) ≤ H z := (hAll z).1
  have hPos (z : ℝ) : 0 < H z := (by norm_num : (0 : ℝ) < 9 / 11).trans_le (hMin z)
  have hH : ContDiff ℝ 2 H := contDiff_normalizedHeight hh c
  have hHInv : ContDiff ℝ 2 (fun z => (H z)⁻¹) := hH.inv (fun z => (hPos z).ne')
  let F := graphChart (show 0 < (1 : ℝ) by norm_num) hH.continuous hPos
  have hF : (F : Cartesian → Cartesian) = radialMap H := by
    change radialMap (fun z => H z / 1) = radialMap H
    simp only [div_one]
  have hInv : (F.symm : Cartesian → Cartesian) = radialMap (fun z => (H z)⁻¹) := by
    change radialMap (fun z => (H z / 1)⁻¹) = radialMap (fun z => (H z)⁻¹)
    simp only [div_one]
  have hImage : F '' U = unitSlab H 1 := image_unitSlab_graphChart hH.continuous hPos
  have hUsub : U ⊆ W := fun _ hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hImSub : F '' U ⊆ W := by
    rw [hImage]
    intro y hy
    have hP := (normalizedHeight_bounds_on_unitSlab hC hD hSlope hy.1.le).2
    exact ⟨hy.1, hy.2.trans_le (hP.trans (by norm_num))⟩
  refine ⟨F, ?_, ?_, hImage, ?_, ?_⟩
  · rw [hF]
    exact contDiff_radialMap hH
  · rw [hInv]
    exact contDiff_radialMap hHInv
  · intro x hx
    rw [hF]
    have hA₁ : |H (x 2)| ≤ 4 := by
      rw [abs_of_pos (hPos _)]
      exact (hAll (x 2)).2.1.trans (by norm_num)
    exact hNorm H (hH.differentiable (by norm_num)) hH.differentiable_deriv_two x
      ((hR x (hUsub hx)).trans (le_max_left _ _)) hA₁
      ((hAll (x 2)).2.2.1.trans (by norm_num)) ((hAll (x 2)).2.2.2.trans (by norm_num))
  · intro y hy
    rw [hInv]
    obtain ⟨hA₁, hB₁, hC₁⟩ := reciprocal_bounds (hH.differentiable (by norm_num))
      hH.differentiable_deriv_two (by norm_num : (0 : ℝ) < 9 / 11) hMin
      (fun z => (hAll z).2.1) (fun z => (hAll z).2.2.1) (fun z => (hAll z).2.2.2) (y 2)
    exact hNorm (fun z => (H z)⁻¹) (hHInv.differentiable (by norm_num)) hHInv.differentiable_deriv_two y
      ((hR y (hImSub hy)).trans (le_max_left _ _)) (hA₁.trans (by norm_num))
      (hB₁.trans (by norm_num)) (hC₁.trans (by norm_num))

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
