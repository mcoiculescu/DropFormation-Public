import DropFormation.Manuscript.AppD.Lemma02FrameOperator
import DropFormation.Manuscript.S06.Prop01ClosureJets

/-!
# The derivative of the lower terms in D.2

The fourth derivative with one block is separated before differentiating.
The remaining terms carry five powers after the product rule.
-/

namespace DropFormation.Manuscript.AppD.Lemma02LowerFrameTerms

open Filter Set
open scoped Topology
open Lemma02FrameOperator

noncomputable section

private theorem coefficient_bounds_separate {a d C u : ℝ} {k : ℕ}
    (hu : 0 < u) (h : |a| + u⁻¹ * |d| ≤ C * u ^ k) :
    |a| ≤ C * u ^ k ∧ |d| ≤ C * u ^ (k + 1) := by
  have hd := (le_add_of_nonneg_left (abs_nonneg a)).trans h
  have hEq : u * (u⁻¹ * |d|) = |d| := by rw [← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
  refine ⟨(le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hu.le) (abs_nonneg d))).trans h, ?_⟩
  calc
    _ = u * (u⁻¹ * |d|) := hEq.symm
    _ ≤ u * (C * u ^ k) := mul_le_mul_of_nonneg_left hd hu.le
    _ = _ := by rw [pow_succ]; ring

private theorem abs_graded_mul_le {a b A B u : ℝ} {i j : ℕ}
    (hA : 0 ≤ A) (hu : 0 ≤ u) (ha : |a| ≤ A * u ^ i) (hb : |b| ≤ B * u ^ j) :
    |a * b| ≤ (A * B) * u ^ (i + j) := by
  rw [abs_mul, pow_add]
  exact (mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hA (pow_nonneg hu _))).trans_eq (by ring)

/-- The C.1 partition bounds through order four and the differentiated
multiblock bound give the spatial derivative of the lower frame terms. -/
theorem hasDerivAt_lowerFrameTerms {K : Set ℝ} {h g top : ℝ → ℝ} {x u U P r₅ : ℝ}
    (hK : IsOpen K) (hx : x ∈ K) (hh : ContDiff ℝ 4 h)
    (hHeight : ∀ z ∈ K, h z ≠ 0) (hBand : |h x| ≤ 2)
    (hg : ∀ z ∈ K, ContDiffAt ℝ 5 g z)
    (hu : 0 < u) (hU : 0 ≤ U)
    (hHJet : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j h x| ≤ U * u ^ j)
    (hJet : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j g x| ≤ P * u ^ j)
    (hTop : HasDerivAt top (iteratedDeriv 5 g x - r₅) x)
    (hR₄ : |iteratedDeriv 4 g x - top x| ≤ P * u ^ (4 : ℕ))
    (hR₅ : |r₅| ≤ P * u ^ (5 : ℕ)) :
    let C := 8 * U ^ (3 : ℕ) + 58 * U ^ (2 : ℕ) + 48 * U
    ∃ d : ℝ, HasDerivAt (fun z => frameOperator h g z - h z ^ (3 : ℕ) * top z) d x ∧
      |d| ≤ (12 * U + 8 + 6 * C) * P * u ^ (5 : ℕ) := by
  intro C
  let r₄ (z : ℝ) := iteratedDeriv 4 g z - top z
  have hReg := hg x hx
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hH₀ := (hh.differentiable (by norm_num) x).hasDerivAt
  have hCube : HasDerivAt (fun z => h z ^ (3 : ℕ))
      (3 * h x ^ (2 : ℕ) * iteratedDeriv 1 h x) x := by
    simpa only [iteratedDeriv_one, Nat.cast_ofNat, Nat.reduceSub] using hH₀.fun_pow 3
  have hr₄ : HasDerivAt r₄ r₅ x :=
    ((S06.Prop01ClosureJets.hasDerivAt_jet hReg (j := 4) (by decide)).sub hTop).congr_deriv (by ring)
  have hC₁ := hasDerivAt_coefficientOne hh x
  have hC₂ := hasDerivAt_coefficientTwo hh x
  have hC₃ := hasDerivAt_coefficientThree hh x
  have hg₁ := S06.Prop01ClosureJets.hasDerivAt_jet hReg (j := 1) (by decide)
  have hg₂ := S06.Prop01ClosureJets.hasDerivAt_jet hReg (j := 2) (by decide)
  have hg₃ := S06.Prop01ClosureJets.hasDerivAt_jet hReg (j := 3) (by decide)
  have hC₁' : HasDerivAt (coefficientOne h) (deriv (coefficientOne h) x) x := hC₁.differentiableAt.hasDerivAt
  have hC₂' : HasDerivAt (coefficientTwo h) (deriv (coefficientTwo h) x) x := hC₂.differentiableAt.hasDerivAt
  have hC₃' : HasDerivAt (coefficientThree h) (deriv (coefficientThree h) x) x := hC₃.differentiableAt.hasDerivAt
  have hEq : (fun z => h z ^ (3 : ℕ) * r₄ z +
      coefficientOne h z * iteratedDeriv 1 g z + coefficientTwo h z * iteratedDeriv 2 g z +
      coefficientThree h z * iteratedDeriv 3 g z) =ᶠ[𝓝 x]
      (fun z => frameOperator h g z - h z ^ (3 : ℕ) * top z) := by
    filter_upwards [hK.mem_nhds hx] with z hz
    rw [frameOperator_eq_at hh.contDiffAt ((hg z hz).of_le (by norm_num)) (hHeight z hz)]
    unfold r₄
    ring
  have hFull := (((hCube.fun_mul hr₄).fun_add (hC₁'.fun_mul hg₁)).fun_add
    (hC₂'.fun_mul hg₂)).fun_add (hC₃'.fun_mul hg₃)
  refine ⟨_, hFull.congr_of_eventuallyEq hEq.symm, ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := coefficientBounds hh hu hU hBand hHJet
  obtain ⟨h₁a, h₁d⟩ := coefficient_bounds_separate hu h₁
  obtain ⟨h₂a, h₂d⟩ := coefficient_bounds_separate hu h₂
  have h₃' : |coefficientThree h x| + u⁻¹ * |deriv (coefficientThree h) x| ≤ C * u ^ (1 : ℕ) := by
    simpa only [pow_one] using h₃
  obtain ⟨h₃a, h₃d⟩ := coefficient_bounds_separate hu h₃'
  have hCubeBound : |h x ^ (3 : ℕ)| ≤ 8 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hBand 3).trans_eq (by norm_num)
  have hCubeDerivative : |3 * h x ^ (2 : ℕ) * iteratedDeriv 1 h x| ≤
      (12 * U) * u ^ (1 : ℕ) := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)]
    calc
      _ ≤ 3 * 2 ^ (2 : ℕ) * (U * u ^ (1 : ℕ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hBand 2)
          (by norm_num)) (hHJet 1 (by decide) (by decide)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hR := abs_graded_mul_le (mul_nonneg (by norm_num) hU) hu.le hCubeDerivative hR₄
  have h₀' : |h x ^ (3 : ℕ)| ≤ 8 * u ^ (0 : ℕ) := by simpa only [pow_zero, mul_one] using hCubeBound
  have hTop' := abs_graded_mul_le (by norm_num : (0 : ℝ) ≤ 8) hu.le h₀' hR₅
  have t₁ := abs_graded_mul_le hC hu.le h₁d (hJet 1 (by decide) (by decide))
  have t₂ := abs_graded_mul_le hC hu.le h₁a (hJet 2 (by decide) (by decide))
  have t₃ := abs_graded_mul_le hC hu.le h₂d (hJet 2 (by decide) (by decide))
  have t₄ := abs_graded_mul_le hC hu.le h₂a (hJet 3 (by decide) (by decide))
  have t₅ := abs_graded_mul_le hC hu.le h₃d (hJet 3 (by decide) (by decide))
  have t₆ := abs_graded_mul_le hC hu.le h₃a (hJet 4 (by decide) (by decide))
  have hTerm (a b C₁ C₂ : ℝ) (ha : |a| ≤ C₁) (hb : |b| ≤ C₂) : |a + b| ≤ C₁ + C₂ :=
    (abs_add_le _ _).trans (add_le_add ha hb)
  have hResult := hTerm _ _ _ _
    (hTerm _ _ _ _ (hTerm _ _ _ _ (hTerm _ _ _ _ hR hTop') (hTerm _ _ _ _ t₁ t₂))
      (hTerm _ _ _ _ t₃ t₄)) (hTerm _ _ _ _ t₅ t₆)
  refine hResult.trans_eq ?_
  norm_num only [Nat.reduceAdd]
  ring

end

end DropFormation.Manuscript.AppD.Lemma02LowerFrameTerms
