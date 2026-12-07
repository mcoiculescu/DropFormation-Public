import DropFormation.Manuscript.AppC.Lemma02GraphChartBounds

/-!
# Uniform slab charts for Lemma B.1

The forward radius profile and its reciprocal give uniform first and second
derivative bounds for the same chart. Only the axial unit interval enters
the numerical estimates.
-/

namespace DropFormation.Manuscript.AppB.Lemma01UniformSlabChart

open Set
open ScreenedPressureSlab AppC.Lemma02RadiusSlab AppC.Prop01GraphChange

private theorem reciprocal_bounds_at {h : ℝ → ℝ} {m A K z : ℝ}
    (hh : ContDiff ℝ 2 h) (hPos : ∀ x, 0 < h x) (hm : 0 < m) (hK : 0 ≤ K)
    (hMin : m ≤ h z) (hMax : h z ≤ A)
    (hSlope : |deriv h z| ≤ K) (hCurvature : |deriv (deriv h) z| ≤ K) :
    |(h z)⁻¹| ≤ m⁻¹ ∧ |deriv (fun x => (h x)⁻¹) z| ≤ K / m ^ 2 ∧
      |deriv (deriv (fun x => (h x)⁻¹)) z| ≤ (2 * K ^ 2 + A * K) / m ^ 3 := by
  have hD : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hD₂ : Differentiable ℝ (deriv h) := hh.differentiable_deriv_two
  have hDiffInv : deriv (fun x => (h x)⁻¹) = fun x => -deriv h x / h x ^ 2 :=
    funext fun x => deriv_fun_inv'' (hD x) (hPos x).ne'
  have hDiffInv₂ : deriv (deriv (fun x => (h x)⁻¹)) z =
      (2 * deriv h z ^ 2 - h z * deriv (deriv h) z) / h z ^ 3 := by
    rw [hDiffInv]
    have hNum : HasDerivAt (fun x => -deriv h x) (-deriv (deriv h) z) z :=
      (hD₂ z).hasDerivAt.neg
    have hDen : HasDerivAt (fun x => h x ^ 2) (2 * h z * deriv h z) z := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hD z).hasDerivAt.fun_pow 2
    rw [(hNum.fun_div hDen (pow_ne_zero _ (hPos z).ne')).deriv]
    field_simp [(hPos z).ne']
    ring
  have hA : 0 ≤ A := (hPos z).le.trans hMax
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.mpr (hPos z))]
    exact inv_anti₀ hm hMin
  · rw [hDiffInv, abs_div, abs_neg, abs_of_pos (pow_pos (hPos z) 2)]
    exact div_le_div₀ hK hSlope (pow_pos hm _) (pow_le_pow_left₀ hm.le hMin 2)
  · rw [hDiffInv₂, abs_div, abs_of_pos (pow_pos (hPos z) 3)]
    apply div_le_div₀ (by positivity) _ (pow_pos hm _) (pow_le_pow_left₀ hm.le hMin 3)
    calc
      _ ≤ |2 * deriv h z ^ 2| + |h z * deriv (deriv h) z| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg (deriv h z))),
          abs_mul, abs_of_pos (hPos z), ← sq_abs (deriv h z)]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hSlope 2) (by norm_num))
          (mul_le_mul hMax hCurvature (abs_nonneg _) hA)

/-- The two derivative bounds depend only on the axial (C^2) bound. -/
theorem exists_uniform_slab_graphChart_derivatives (K : ℝ) (hK : 0 ≤ K) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (h : ℝ → ℝ), ContDiff ℝ 2 h → (∀ z, 0 < h z) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ K) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv (deriv h) z| ≤ K) →
      ∃ F : Cartesian ≃ₜ Cartesian, ContDiff ℝ 2 F ∧ ContDiff ℝ 2 F.symm ∧
        F '' unitSlab (fun _ => 1) 1 = unitSlab h 1 ∧
        (∀ x ∈ unitSlab (fun _ => 1) 1,
          ‖fderiv ℝ F x‖ ≤ Q ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ Q) ∧
        (∀ y ∈ F '' unitSlab (fun _ => 1) 1,
          ‖fderiv ℝ F.symm y‖ ≤ Q ∧ ‖fderiv ℝ (fderiv ℝ F.symm) y‖ ≤ Q) := by
  let m : ℝ := 9 / 10
  let A : ℝ := 11 / 10
  let U := unitSlab (fun _ => (1 : ℝ)) 1
  let W := unitSlab (fun _ => A) 1
  have hm : 0 < m := by norm_num [m]
  have hA : 0 ≤ A := by norm_num [A]
  have hW : Bornology.IsBounded W := isBounded_unitSlab (by norm_num) (fun _ _ => le_rfl)
  obtain ⟨R, hR⟩ := hW.exists_norm_le
  obtain ⟨Q, hQ, hNorm⟩ := exists_uniform_radialMap_derivative_bounds
    (A := max A m⁻¹) (B := max K (K / m ^ 2)) (C := max K ((2 * K ^ 2 + A * K) / m ^ 3))
    (R := max R 0) (hA.trans (le_max_left _ _)) (hK.trans (le_max_left _ _))
    (hK.trans (le_max_left _ _)) (le_max_right _ _)
  refine ⟨Q, hQ, ?_⟩
  intro h hh hPos hHeight hSlope hCurvature
  let F := graphChart (show 0 < (1 : ℝ) by norm_num) hh.continuous hPos
  have hInv : ContDiff ℝ 2 (fun z => (h z)⁻¹) := hh.inv (fun z => (hPos z).ne')
  have hF : (F : Cartesian → Cartesian) = radialMap h := by
    change radialMap (fun z => h z / 1) = radialMap h
    simp only [div_one]
  have hFInv : (F.symm : Cartesian → Cartesian) = radialMap (fun z => (h z)⁻¹) := by
    change radialMap (fun z => (h z / 1)⁻¹) = radialMap (fun z => (h z)⁻¹)
    simp only [div_one]
  have hImage : F '' U = unitSlab h 1 := image_unitSlab_graphChart hh.continuous hPos
  have hUsub : U ⊆ W := fun _ hx => ⟨hx.1, hx.2.trans (by norm_num [A])⟩
  have hVsub : unitSlab h 1 ⊆ W := fun y hy =>
    ⟨hy.1, hy.2.trans_le (hHeight (y 2) (abs_lt.mp hy.1)).2⟩
  refine ⟨F, ?_, ?_, hImage, ?_, ?_⟩
  · rw [hF]
    exact contDiff_radialMap hh
  · rw [hFInv]
    exact contDiff_radialMap hInv
  · intro x hx
    have hxI : x 2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hx.1
    have hxHeight : |h (x 2)| ≤ A := by
      simpa only [abs_of_pos (hPos (x 2))] using (hHeight (x 2) hxI).2
    rw [hF]
    exact hNorm h (hh.differentiable (by norm_num)) hh.differentiable_deriv_two x
      ((hR x (hUsub hx)).trans (le_max_left _ _))
      (hxHeight.trans (le_max_left _ _))
      ((hSlope (x 2) hxI).trans (le_max_left _ _)) ((hCurvature (x 2) hxI).trans (le_max_left _ _))
  · intro y hy
    have hyV : y ∈ unitSlab h 1 := hImage ▸ hy
    have hyI : y 2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hyV.1
    obtain ⟨hY₀, hY₁, hY₂⟩ := reciprocal_bounds_at hh hPos hm hK
      (hHeight (y 2) hyI).1 (hHeight (y 2) hyI).2 (hSlope (y 2) hyI) (hCurvature (y 2) hyI)
    rw [hFInv]
    exact hNorm (fun z => (h z)⁻¹) (hInv.differentiable (by norm_num)) hInv.differentiable_deriv_two y
      ((hR y (hVsub hyV)).trans (le_max_left _ _)) (hY₀.trans (le_max_right _ _))
      (hY₁.trans (le_max_right _ _)) (hY₂.trans (le_max_right _ _))

end DropFormation.Manuscript.AppB.Lemma01UniformSlabChart
