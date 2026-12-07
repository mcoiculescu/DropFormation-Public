import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fourth-order frame operator in Lemma D.2

In the Eulerian frame the homogeneous derivative is `h ∂ₓ`. Dividing its
fourth iterate by the height gives the operator used on the closure term.
-/

namespace DropFormation.Manuscript.AppD.Lemma02FrameOperator

open Filter
open scoped ContDiff Topology

noncomputable section

def frameDerivative (h f : ℝ → ℝ) (x : ℝ) : ℝ := h x * deriv f x

def frameOperator (h f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((frameDerivative h)^[4]) f x / h x

/-- The factor in front of the homogeneous derivative in the fixed-height frame. -/
theorem frameOperator_eq_heightRatio {h f : ℝ → ℝ} {x H H₁ : ℝ}
    (hRatio : h x = H / H₁) :
    frameOperator h f x = H₁ / H * ((frameDerivative h)^[4]) f x := by
  rw [frameOperator, hRatio, div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm]

def coefficientOne (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 1 h x ^ 3 + 4 * (h x * iteratedDeriv 1 h x * iteratedDeriv 2 h x) +
    h x ^ 2 * iteratedDeriv 3 h x

def coefficientTwo (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  7 * (h x * iteratedDeriv 1 h x ^ 2) + 4 * (h x ^ 2 * iteratedDeriv 2 h x)

def coefficientThree (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  6 * (h x ^ 2 * iteratedDeriv 1 h x)

private theorem hasDerivAt_jet {f : ℝ → ℝ} {j : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hj : j < 4) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
  have hd : ContDiffAt ℝ 1 (iteratedDeriv j f) x := by
    let e := ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℝ).symm).toContinuousLinearEquiv
    have hOrder : (1 : ℕ∞ω) + (j : ℕ∞ω) ≤ 4 := by
      exact_mod_cast (show 1 + j ≤ 4 by omega)
    rw [iteratedDeriv_eq_equiv_comp]
    change ContDiffAt ℝ 1 (e ∘ iteratedFDeriv ℝ j f) x
    exact e.toContinuousLinearMap.contDiff.contDiffAt.comp x (hf.iteratedFDeriv_right hOrder)
  rw [iteratedDeriv_succ]
  exact hd.differentiableAt_one.hasDerivAt

private theorem hasDerivAt_firstJet {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 4 f x) :
    HasDerivAt f (iteratedDeriv 1 f x) x := by
  simpa only [iteratedDeriv_zero] using hasDerivAt_jet hf (j := 0) (by decide)

/-- The ordinary-derivative expansion is valid with local regularity. -/
theorem frameOperator_eq_at {h f : ℝ → ℝ} {x : ℝ}
    (hh : ContDiffAt ℝ 4 h x) (hf : ContDiffAt ℝ 4 f x) (hx : h x ≠ 0) :
    frameOperator h f x = h x ^ 3 * iteratedDeriv 4 f x +
      coefficientOne h x * iteratedDeriv 1 f x +
      coefficientTwo h x * iteratedDeriv 2 f x +
      coefficientThree h x * iteratedDeriv 3 f x := by
  have hD₁ : frameDerivative h f = h * iteratedDeriv 1 f := by
    rw [iteratedDeriv_one]
    rfl
  let D₂ := h * iteratedDeriv 1 h * iteratedDeriv 1 f + h ^ 2 * iteratedDeriv 2 f
  have hD₂ {y : ℝ} (hyh : ContDiffAt ℝ 4 h y) (hyf : ContDiffAt ℝ 4 f y) :
      frameDerivative h (frameDerivative h f) y = D₂ y := by
    rw [frameDerivative, hD₁,
      ((hasDerivAt_firstJet hyh).mul (hasDerivAt_jet hyf (j := 1) (by decide))).deriv]
    dsimp only [D₂]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  let D₃ := (h * iteratedDeriv 1 h ^ 2 + h ^ 2 * iteratedDeriv 2 h) * iteratedDeriv 1 f +
    (fun y => 3 * (h ^ 2 * iteratedDeriv 1 h * iteratedDeriv 2 f) y) + h ^ 3 * iteratedDeriv 3 f
  have hD₃ {y : ℝ} (hyh : ContDiffAt ℝ 4 h y) (hyf : ContDiffAt ℝ 4 f y) :
      frameDerivative h (frameDerivative h (frameDerivative h f)) y = D₃ y := by
    have hNear : frameDerivative h (frameDerivative h f) =ᶠ[𝓝 y] D₂ :=
      ((hyh.eventually (by norm_num)).and (hyf.eventually (by norm_num))).mono
        fun _ hy => hD₂ hy.1 hy.2
    have hh₀ := hasDerivAt_firstJet hyh
    have hh₁ := hasDerivAt_jet hyh (j := 1) (by decide)
    have hf₁ := hasDerivAt_jet hyf (j := 1) (by decide)
    have hf₂ := hasDerivAt_jet hyf (j := 2) (by decide)
    have h₂ := ((hh₀.mul hh₁).mul hf₁).add ((hh₀.pow 2).mul hf₂)
    rw [frameDerivative, hNear.deriv_eq, h₂.deriv]
    dsimp only [D₃]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  have hNear : frameDerivative h (frameDerivative h (frameDerivative h f)) =ᶠ[𝓝 x] D₃ :=
    ((hh.eventually (by norm_num)).and (hf.eventually (by norm_num))).mono fun _ hy => hD₃ hy.1 hy.2
  have hh₀ := hasDerivAt_firstJet hh
  have hh₁ := hasDerivAt_jet hh (j := 1) (by decide)
  have hh₂ := hasDerivAt_jet hh (j := 2) (by decide)
  have hf₁ := hasDerivAt_jet hf (j := 1) (by decide)
  have hf₂ := hasDerivAt_jet hf (j := 2) (by decide)
  have hf₃ := hasDerivAt_jet hf (j := 3) (by decide)
  have hFirst :=
    ((hh₀.mul (hh₁.pow 2)).add ((hh₀.pow 2).mul hh₂)).mul hf₁
  have hSecond := (((hh₀.pow 2).mul hh₁).mul hf₂).const_mul 3
  have hThird := (hh₀.pow 3).mul hf₃
  have h₃ := (hFirst.add hSecond).add hThird
  have hFour : ((frameDerivative h)^[4]) f =
      frameDerivative h (frameDerivative h (frameDerivative h (frameDerivative h f))) := rfl
  rw [frameOperator, hFour, frameDerivative, hNear.deriv_eq, h₃.deriv, mul_div_cancel_left₀ _ hx]
  simp only [coefficientOne, coefficientTwo, coefficientThree, Pi.add_apply, Pi.mul_apply,
    Pi.pow_apply]
  ring

theorem frameOperator_eq {h f : ℝ → ℝ} (hh : ContDiff ℝ 4 h) (hf : ContDiff ℝ 4 f)
    {x : ℝ} (hx : h x ≠ 0) :
    frameOperator h f x = h x ^ 3 * iteratedDeriv 4 f x +
      coefficientOne h x * iteratedDeriv 1 f x +
      coefficientTwo h x * iteratedDeriv 2 f x +
      coefficientThree h x * iteratedDeriv 3 f x :=
  frameOperator_eq_at hh.contDiffAt hf.contDiffAt hx

theorem hasDerivAt_coefficientOne {h : ℝ → ℝ} (hh : ContDiff ℝ 4 h) (x : ℝ) :
    HasDerivAt (coefficientOne h)
      (7 * (iteratedDeriv 1 h x ^ 2 * iteratedDeriv 2 h x) +
        4 * (h x * iteratedDeriv 2 h x ^ 2) +
        6 * (h x * iteratedDeriv 1 h x * iteratedDeriv 3 h x) +
        h x ^ 2 * iteratedDeriv 4 h x) x := by
  have h₀ := hasDerivAt_firstJet (x := x) hh.contDiffAt
  have h₁ := hasDerivAt_jet (x := x) hh.contDiffAt (j := 1) (by decide)
  have h₂ := hasDerivAt_jet (x := x) hh.contDiffAt (j := 2) (by decide)
  have h₃ := hasDerivAt_jet (x := x) hh.contDiffAt (j := 3) (by decide)
  have hD := ((h₁.pow 3).add (((h₀.mul h₁).mul h₂).const_mul 4)).add ((h₀.pow 2).mul h₃)
  exact hD.congr_deriv (by simp only [Pi.mul_apply, Pi.pow_apply]; ring)

theorem hasDerivAt_coefficientTwo {h : ℝ → ℝ} (hh : ContDiff ℝ 4 h) (x : ℝ) :
    HasDerivAt (coefficientTwo h)
      (7 * iteratedDeriv 1 h x ^ 3 +
        22 * (h x * iteratedDeriv 1 h x * iteratedDeriv 2 h x) +
        4 * (h x ^ 2 * iteratedDeriv 3 h x)) x := by
  have h₀ := hasDerivAt_firstJet (x := x) hh.contDiffAt
  have h₁ := hasDerivAt_jet (x := x) hh.contDiffAt (j := 1) (by decide)
  have h₂ := hasDerivAt_jet (x := x) hh.contDiffAt (j := 2) (by decide)
  have hD := ((h₀.mul (h₁.pow 2)).const_mul 7).add (((h₀.pow 2).mul h₂).const_mul 4)
  exact hD.congr_deriv (by simp only [Pi.pow_apply]; ring)

theorem hasDerivAt_coefficientThree {h : ℝ → ℝ} (hh : ContDiff ℝ 4 h) (x : ℝ) :
    HasDerivAt (coefficientThree h)
      (12 * (h x * iteratedDeriv 1 h x ^ 2) + 6 * (h x ^ 2 * iteratedDeriv 2 h x)) x := by
  have h₀ := hasDerivAt_firstJet (x := x) hh.contDiffAt
  have h₁ := hasDerivAt_jet (x := x) hh.contDiffAt (j := 1) (by decide)
  have hD := ((h₀.pow 2).mul h₁).const_mul 6
  exact hD.congr_deriv (by simp only [Pi.pow_apply]; ring)

/-- The lower-order coefficients have weights three, two, and one. Their
derivatives gain one power of the frame smallness parameter. -/
theorem coefficientBounds {h : ℝ → ℝ} (hh : ContDiff ℝ 4 h) {x u U : ℝ}
    (hu : 0 < u) (hU : 0 ≤ U) (hHeight : |h x| ≤ 2)
    (hJets : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j h x| ≤ U * u ^ j) :
    let C := 8 * U ^ 3 + 58 * U ^ 2 + 48 * U
    |coefficientOne h x| + u⁻¹ * |deriv (coefficientOne h) x| ≤ C * u ^ 3 ∧
    |coefficientTwo h x| + u⁻¹ * |deriv (coefficientTwo h) x| ≤ C * u ^ 2 ∧
    |coefficientThree h x| + u⁻¹ * |deriv (coefficientThree h) x| ≤ C * u := by
  intro C
  have hj₁ := hJets 1 (by decide) (by decide)
  have hj₂ := hJets 2 (by decide) (by decide)
  have hj₃ := hJets 3 (by decide) (by decide)
  have hj₄ := hJets 4 (by decide) (by decide)
  have h₁ : |coefficientOne h x| ≤ (U ^ 3 + 8 * U ^ 2 + 4 * U) * u ^ 3 := by
    unfold coefficientOne
    calc
      _ ≤ |iteratedDeriv 1 h x ^ 3| + |4 * (h x * iteratedDeriv 1 h x * iteratedDeriv 2 h x)| +
          |h x ^ 2 * iteratedDeriv 3 h x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (U * u ^ 1) ^ 3 + 4 * (2 * (U * u ^ 1) * (U * u ^ 2)) +
          2 ^ 2 * (U * u ^ 3) := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)]
        gcongr
      _ = _ := by ring
  have h₂ : |coefficientTwo h x| ≤ (14 * U ^ 2 + 16 * U) * u ^ 2 := by
    unfold coefficientTwo
    calc
      _ ≤ |7 * (h x * iteratedDeriv 1 h x ^ 2)| + |4 * (h x ^ 2 * iteratedDeriv 2 h x)| :=
        abs_add_le _ _
      _ ≤ 7 * (2 * (U * u ^ 1) ^ 2) + 4 * (2 ^ 2 * (U * u ^ 2)) := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 7 by norm_num),
          abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)]
        gcongr
      _ = _ := by ring
  have h₃ : |coefficientThree h x| ≤ (24 * U) * u := by
    unfold coefficientThree
    calc
      _ = 6 * (|h x| ^ 2 * |iteratedDeriv 1 h x|) := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num)]
      _ ≤ 6 * (2 ^ 2 * (U * u ^ 1)) := by gcongr
      _ = _ := by ring
  have hd₁ : |deriv (coefficientOne h) x| ≤ (7 * U ^ 3 + 20 * U ^ 2 + 4 * U) * u ^ 4 := by
    rw [(hasDerivAt_coefficientOne hh x).deriv]
    calc
      _ ≤ |7 * (iteratedDeriv 1 h x ^ 2 * iteratedDeriv 2 h x)| +
          |4 * (h x * iteratedDeriv 2 h x ^ 2)| +
          |6 * (h x * iteratedDeriv 1 h x * iteratedDeriv 3 h x)| +
          |h x ^ 2 * iteratedDeriv 4 h x| :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ 7 * ((U * u ^ 1) ^ 2 * (U * u ^ 2)) + 4 * (2 * (U * u ^ 2) ^ 2) +
          6 * (2 * (U * u ^ 1) * (U * u ^ 3)) + 2 ^ 2 * (U * u ^ 4) := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 7 by norm_num),
          abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num),
          abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num)]
        gcongr
      _ = _ := by ring
  have hd₂ : |deriv (coefficientTwo h) x| ≤ (7 * U ^ 3 + 44 * U ^ 2 + 16 * U) * u ^ 3 := by
    rw [(hasDerivAt_coefficientTwo hh x).deriv]
    calc
      _ ≤ |7 * iteratedDeriv 1 h x ^ 3| +
          |22 * (h x * iteratedDeriv 1 h x * iteratedDeriv 2 h x)| +
          |4 * (h x ^ 2 * iteratedDeriv 3 h x)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 7 * (U * u ^ 1) ^ 3 + 22 * (2 * (U * u ^ 1) * (U * u ^ 2)) +
          4 * (2 ^ 2 * (U * u ^ 3)) := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 7 by norm_num),
          abs_of_nonneg (show (0 : ℝ) ≤ 22 by norm_num),
          abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)]
        gcongr
      _ = _ := by ring
  have hd₃ : |deriv (coefficientThree h) x| ≤ (24 * U ^ 2 + 24 * U) * u ^ 2 := by
    rw [(hasDerivAt_coefficientThree hh x).deriv]
    calc
      _ ≤ |12 * (h x * iteratedDeriv 1 h x ^ 2)| + |6 * (h x ^ 2 * iteratedDeriv 2 h x)| :=
        abs_add_le _ _
      _ ≤ 12 * (2 * (U * u ^ 1) ^ 2) + 6 * (2 ^ 2 * (U * u ^ 2)) := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 12 by norm_num),
          abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num)]
        gcongr
      _ = _ := by ring
  have hWeight (j : ℕ) (A : ℝ) : u⁻¹ * (A * u ^ (j + 1)) = A * u ^ j := by
    calc
      _ = A * u ^ j * (u * u⁻¹) := by rw [pow_succ]; ring
      _ = _ := by rw [mul_inv_cancel₀ hu.ne', mul_one]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ (U ^ 3 + 8 * U ^ 2 + 4 * U) * u ^ 3 +
          u⁻¹ * ((7 * U ^ 3 + 20 * U ^ 2 + 4 * U) * u ^ 4) :=
        add_le_add h₁ (mul_le_mul_of_nonneg_left hd₁ (inv_nonneg.mpr hu.le))
      _ = (8 * U ^ 3 + 28 * U ^ 2 + 8 * U) * u ^ 3 := by
        rw [hWeight 3]
        ring
      _ ≤ C * u ^ 3 := mul_le_mul_of_nonneg_right
        (by dsimp [C]; nlinarith [pow_nonneg hU 2]) (by positivity)
  · calc
      _ ≤ (14 * U ^ 2 + 16 * U) * u ^ 2 +
          u⁻¹ * ((7 * U ^ 3 + 44 * U ^ 2 + 16 * U) * u ^ 3) :=
        add_le_add h₂ (mul_le_mul_of_nonneg_left hd₂ (inv_nonneg.mpr hu.le))
      _ = (7 * U ^ 3 + 58 * U ^ 2 + 32 * U) * u ^ 2 := by
        rw [hWeight 2]
        ring
      _ ≤ C * u ^ 2 := mul_le_mul_of_nonneg_right
        (by dsimp [C]; nlinarith [pow_nonneg hU 3]) (by positivity)
  · calc
      _ ≤ (24 * U) * u + u⁻¹ * ((24 * U ^ 2 + 24 * U) * u ^ 2) :=
        add_le_add h₃ (mul_le_mul_of_nonneg_left hd₃ (inv_nonneg.mpr hu.le))
      _ = (24 * U ^ 2 + 48 * U) * u := by
        rw [hWeight 1]
        ring
      _ ≤ C * u := mul_le_mul_of_nonneg_right
        (by dsimp [C]; nlinarith [pow_nonneg hU 2, pow_nonneg hU 3]) hu.le

end

end DropFormation.Manuscript.AppD.Lemma02FrameOperator
