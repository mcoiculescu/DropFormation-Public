import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DropFormation.Manuscript.AppF.Lemma02ShapeComp

open Set Filter
open scoped Topology ContDiff

private theorem ordinaryJet_contDiffAt {F : ℝ → ℝ} {y : ℝ}
    (hF : ContDiffAt ℝ 4 F y) :
    ∀ (j m : ℕ), m+j ≤ 4 → ContDiffAt ℝ m (iteratedDeriv j F) y := by
  intro j
  induction j with
  | zero =>
    intro m hm
    simpa only [iteratedDeriv_zero] using hF.of_le (by exact_mod_cast (show m ≤ 4 by omega))
  | succ j ih =>
    intro m hm
    have h := ih (m+1) (by omega)
    rw [iteratedDeriv_succ]
    exact h.derivWithin (by exact_mod_cast (le_refl (m+1)))

private theorem hasDerivAt_ordinaryJet {F : ℝ → ℝ} {y : ℝ}
    (hF : ContDiffAt ℝ 4 F y) (j : ℕ) (hj : j < 4) :
    HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j+1) F y) y := by
  rw [iteratedDeriv_succ]
  exact ((ordinaryJet_contDiffAt hF j 1 (by omega)).differentiableAt (by norm_num)).hasDerivAt

/-- The fourth scalar composition rule, obtained by differentiating the
third-order rule in a neighborhood of the point. -/
theorem iteratedDeriv_comp_four {Y S : ℝ → ℝ} {y : ℝ}
    (hY : ContDiffAt ℝ 4 Y (S y)) (hS : ContDiffAt ℝ 4 S y) :
    iteratedDeriv 4 (Y ∘ S) y =
      iteratedDeriv 4 Y (S y) * (iteratedDeriv 1 S y)^4 +
      6 * iteratedDeriv 3 Y (S y) * (iteratedDeriv 1 S y)^2 * iteratedDeriv 2 S y +
      iteratedDeriv 2 Y (S y) *
        (3 * (iteratedDeriv 2 S y)^2 + 4 * iteratedDeriv 1 S y * iteratedDeriv 3 S y) +
      iteratedDeriv 1 Y (S y) * iteratedDeriv 4 S y := by
  let A₁ := fun x => iteratedDeriv 1 S x
  let A₂ := fun x => iteratedDeriv 2 S x
  let A₃ := fun x => iteratedDeriv 3 S x
  let A₄ := fun x => iteratedDeriv 4 S x
  let B₁ := fun x => iteratedDeriv 1 Y (S x)
  let B₂ := fun x => iteratedDeriv 2 Y (S x)
  let B₃ := fun x => iteratedDeriv 3 Y (S x)
  let B₄ := fun x => iteratedDeriv 4 Y (S x)
  have hS' : HasDerivAt S (A₁ y) y := by
    simpa only [A₁, iteratedDeriv_one] using (hS.differentiableAt (by norm_num)).hasDerivAt
  have hAn (i : ℕ) (hi : i < 4) := hasDerivAt_ordinaryJet hS i hi
  have hA₁ : HasDerivAt A₁ (A₂ y) y := hAn 1 (by norm_num)
  have hA₂ : HasDerivAt A₂ (A₃ y) y := hAn 2 (by norm_num)
  have hA₃ : HasDerivAt A₃ (A₄ y) y := hAn 3 (by norm_num)
  have hBn (i : ℕ) (hi : i < 4) :
      HasDerivAt (fun x => iteratedDeriv i Y (S x))
        (iteratedDeriv (i+1) Y (S y) * A₁ y) y :=
    HasDerivAt.comp (h := S) y (hasDerivAt_ordinaryJet hY i hi) hS'
  have hB₁ : HasDerivAt B₁ (B₂ y * A₁ y) y := hBn 1 (by norm_num)
  have hB₂ : HasDerivAt B₂ (B₃ y * A₁ y) y := hBn 2 (by norm_num)
  have hB₃ : HasDerivAt B₃ (B₄ y * A₁ y) y := hBn 3 (by norm_num)
  have hEvt : ∀ᶠ x in 𝓝 y, ContDiffAt ℝ 4 Y (S x) ∧ ContDiffAt ℝ 4 S x :=
    ((show Tendsto S (𝓝 y) (𝓝 (S y)) from hS.continuousAt).eventually
      (hY.eventually (by simp))).and (hS.eventually (by simp))
  have hEq : iteratedDeriv 3 (Y ∘ S) =ᶠ[𝓝 y] fun x =>
      B₃ x * A₁ x ^ 3 + 3 * B₂ x * A₁ x * A₂ x + B₁ x * A₃ x := by
    filter_upwards [hEvt] with x hx
    have h := iteratedDeriv_comp_three
      (hx.1.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
      (hx.2.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
    simpa only [A₁, A₂, A₃, B₁, B₂, B₃, iteratedDeriv_one, mul_assoc,
      mul_left_comm, mul_comm] using h
  have H₁ := hB₃.mul (hA₁.pow 3)
  have H₂ := ((hB₂.mul hA₁).mul hA₂).const_mul 3
  have H₃ := hB₁.mul hA₃
  have H := (H₁.add H₂).add H₃
  have hfEq : (fun x => B₃ x * A₁ x ^ 3 + 3 * B₂ x * A₁ x * A₂ x + B₁ x * A₃ x) =
      B₃ * A₁ ^ 3 + (fun x => 3 * (B₂ * A₁ * A₂) x) + B₁ * A₃ := by
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, mul_assoc]
  have hd := hEq.deriv_eq
  rw [hfEq, H.deriv] at hd
  rw [iteratedDeriv_succ, hd]
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  dsimp [A₁, A₂, A₃, A₄, B₁, B₂, B₃, B₄]
  ring

private theorem solve_leading_term {d b P r C D R : ℝ}
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hCoeff : 1 ≤ C*P)
    (hEq : d = b*P+r) (hd : |d| ≤ D) (hr : |r| ≤ R) :
    |b| ≤ C*(D+R) := by
  have hAbs : |b| * P = |d-r| := by
    rw [hEq, add_sub_cancel_right, abs_mul, abs_of_nonneg hP]
  calc
    |b| = |b| * 1 := (mul_one _).symm
    _ ≤ |b| * (C*P) := mul_le_mul_of_nonneg_left hCoeff (abs_nonneg _)
    _ = C * |d-r| := by rw [← hAbs]; ring
    _ ≤ C * (|d|+|r|) := mul_le_mul_of_nonneg_left (by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le d (-r)) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hd hr) hC

/-- Inverting the four triangular composition polynomials costs a constant
depending only on the normalized jet bounds and the slope lower bound. -/
theorem bounded_composition_inverse (D R : ℝ) (hD : 0 ≤ D) (hR : 0 ≤ R) :
    ∃ C ≥ (1 : ℝ), ∀ (d r b : Fin 4 → ℝ),
      (∀ j, |d j| ≤ D) → (∀ j, |r j| ≤ R) → (1/4 : ℝ) ≤ r 0 →
      d 0 = b 0 * r 0 →
      d 1 = b 1 * (r 0)^2 + b 0 * r 1 →
      d 2 = b 2 * (r 0)^3 + (3 * b 1 * r 0 * r 1 + b 0 * r 2) →
      d 3 = b 3 * (r 0)^4 +
        (6 * b 2 * (r 0)^2 * r 1 + b 1 * (3 * (r 1)^2 + 4 * r 0 * r 2) + b 0 * r 3) →
      ∀ j, |b j| ≤ C := by
  let C₁ := 4*D
  let C₂ := 16*(D+C₁*R)
  let C₃ := 64*(D+(3*C₂*R^2+C₁*R))
  let C₄ := 256*(D+(6*C₃*R^3 + C₂*(3*R^2+4*R^2) + C₁*R))
  let C := max 1 (max (max C₁ C₂) (max C₃ C₄))
  have hC : 1 ≤ C := le_max_left _ _
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have hC₃ : 0 ≤ C₃ := by unfold C₃; positivity
  refine ⟨C, hC, ?_⟩
  intro d r b hd hr hSlope h₁ h₂ h₃ h₄ j
  have hr₀ : 0 ≤ r 0 := by linarith
  have hCoeff (k : ℕ) : 1 ≤ (4 : ℝ)^k * (r 0)^k := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  have hb₁ : |b 0| ≤ C₁ := by
    have heq : d 0 = b 0 * r 0 + 0 := by simpa using h₁
    have hCoeff' : 1 ≤ (4 : ℝ) * r 0 := by simpa using hCoeff 1
    simpa only [C₁, add_zero] using
      solve_leading_term hr₀ (by norm_num : (0 : ℝ) ≤ 4) hCoeff' heq (hd 0)
        (show |(0 : ℝ)| ≤ 0 by norm_num)
  have hb₂ : |b 1| ≤ C₂ := by
    have hRest : |b 0 * r 1| ≤ C₁ * R := by
      rw [abs_mul]
      exact mul_le_mul hb₁ (hr 1) (abs_nonneg _) hC₁
    have hCoeff' : 1 ≤ (16 : ℝ) * (r 0)^2 := by
      exact (hCoeff 2).trans_eq (by norm_num)
    exact solve_leading_term (pow_nonneg hr₀ _) (by norm_num) hCoeff' h₂ (hd 1) hRest
  have hb₃ : |b 2| ≤ C₃ := by
    have hRest₁ : |3 * b 1 * r 0 * r 1| ≤ 3*C₂*R^2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), pow_two, ← mul_assoc]
      gcongr <;> first | exact hb₂ | exact hr _
    have hRest₂ : |b 0 * r 2| ≤ C₁ * R := by
      rw [abs_mul]
      exact mul_le_mul hb₁ (hr 2) (abs_nonneg _) hC₁
    have hRest := (abs_add_le (3 * b 1 * r 0 * r 1) (b 0 * r 2)).trans (add_le_add hRest₁ hRest₂)
    have hCoeff' : 1 ≤ (64 : ℝ) * (r 0)^3 := by
      exact (hCoeff 3).trans_eq (by norm_num)
    exact solve_leading_term (pow_nonneg hr₀ _) (by norm_num) hCoeff' h₃ (hd 2) hRest
  have hb₄ : |b 3| ≤ C₄ := by
    have hRest₁ : |6 * b 2 * (r 0)^2 * r 1| ≤ 6*C₃*R^3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6),
        pow_succ R 2, ← mul_assoc]
      gcongr <;> first | exact hb₃ | exact hr _
    have hInner₁ : |3 * (r 1)^2| ≤ 3*R^2 := by
      rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hr 1) 2) (by norm_num)
    have hInner₂ : |4 * r 0 * r 2| ≤ 4*R^2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), pow_two, ← mul_assoc]
      gcongr <;> first | exact hr _
    have hInner := (abs_add_le (3 * (r 1)^2) (4 * r 0 * r 2)).trans (add_le_add hInner₁ hInner₂)
    have hRest₂ : |b 1 * (3 * (r 1)^2 + 4 * r 0 * r 2)| ≤ C₂*(3*R^2+4*R^2) := by
      rw [abs_mul]
      gcongr
    have hRest₃ : |b 0 * r 3| ≤ C₁ * R := by
      rw [abs_mul]
      exact mul_le_mul hb₁ (hr 3) (abs_nonneg _) hC₁
    have hRest := (abs_add_le _ (b 0 * r 3)).trans
      (add_le_add ((abs_add_le (6 * b 2 * (r 0)^2 * r 1) _).trans (add_le_add hRest₁ hRest₂)) hRest₃)
    have hCoeff' : 1 ≤ (256 : ℝ) * (r 0)^4 := by
      exact (hCoeff 4).trans_eq (by norm_num)
    exact solve_leading_term (pow_nonneg hr₀ _) (by norm_num) hCoeff' h₄ (hd 3) hRest
  have hC₁' : C₁ ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC₂' : C₂ ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC₃' : C₃ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₄' : C₄ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  fin_cases j
  · exact hb₁.trans hC₁'
  · exact hb₂.trans hC₂'
  · exact hb₃.trans hC₃'
  · exact hb₄.trans hC₄'


/-- The weighted inverse-composition estimate behind the outer shape bounds.
The weights of the two sets of jets are chosen so that all products in
the composition rule have the same derivative order. -/
theorem weighted_shape_at_point (D R : ℝ) (hD : 0 ≤ D) (hR : 0 ≤ R) :
    ∃ C ≥ (1 : ℝ), ∀ {Y S : ℝ → ℝ} {y W : ℝ},
      ContDiffAt ℝ 4 Y (S y) → ContDiffAt ℝ 4 S y → 0 < W → 0 < Y (S y) →
      (1/4 : ℝ) ≤ deriv S y →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        |iteratedDeriv j (Y ∘ S) y| ≤ D * Y (S y) / W^j) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        |iteratedDeriv j S y| ≤ R / W^(j-1)) →
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        |iteratedDeriv j Y (S y)| ≤ C * Y (S y) / W^j := by
  obtain ⟨C, hC, hTri⟩ := bounded_composition_inverse D R hD hR
  refine ⟨C, hC, ?_⟩
  intro Y S y W hY hS hW hPos hSlope hF hSbound j hj hj₄
  let d := fun i : Fin 4 => W^(i.val+1) * iteratedDeriv (i.val+1) (Y ∘ S) y / Y (S y)
  let r := fun i : Fin 4 => W^i.val * iteratedDeriv (i.val+1) S y
  let b := fun i : Fin 4 => W^(i.val+1) * iteratedDeriv (i.val+1) Y (S y) / Y (S y)
  have hd (i : Fin 4) : |d i| ≤ D := by
    have hh := hF (i.val+1) (by omega) (by have := i.isLt; omega)
    unfold d
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hW.le _), abs_of_pos hPos]
    apply (div_le_iff₀ hPos).2
    exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hW.le _)).trans_eq (by
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hW.ne')])
  have hr (i : Fin 4) : |r i| ≤ R := by
    have hh := hSbound (i.val+1) (by omega) (by have := i.isLt; omega)
    rw [Nat.add_sub_cancel] at hh
    unfold r
    rw [abs_mul, abs_of_nonneg (pow_nonneg hW.le _)]
    exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hW.le _)).trans_eq (by
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hW.ne')])
  have h1 : iteratedDeriv 1 (Y ∘ S) y = iteratedDeriv 1 Y (S y) * iteratedDeriv 1 S y := by
    simpa only [iteratedDeriv_one] using deriv_comp y
      (hY.differentiableAt (by norm_num)) (hS.differentiableAt (by norm_num))
  have h2 : iteratedDeriv 2 (Y ∘ S) y =
      iteratedDeriv 2 Y (S y) * (iteratedDeriv 1 S y)^2 + iteratedDeriv 1 Y (S y) * iteratedDeriv 2 S y := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_comp_two
      (hY.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)) (hS.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4))
  have h3 : iteratedDeriv 3 (Y ∘ S) y =
      iteratedDeriv 3 Y (S y) * (iteratedDeriv 1 S y)^3 +
        (3 * iteratedDeriv 2 Y (S y) * iteratedDeriv 1 S y * iteratedDeriv 2 S y +
          iteratedDeriv 1 Y (S y) * iteratedDeriv 3 S y) := by
    simpa only [iteratedDeriv_one, mul_assoc, mul_left_comm, mul_comm, add_assoc] using
      iteratedDeriv_comp_three (hY.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
        (hS.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
  have h4 : iteratedDeriv 4 (Y ∘ S) y =
      iteratedDeriv 4 Y (S y) * (iteratedDeriv 1 S y)^4 +
        (6 * iteratedDeriv 3 Y (S y) * (iteratedDeriv 1 S y)^2 * iteratedDeriv 2 S y +
          iteratedDeriv 2 Y (S y) *
            (3 * (iteratedDeriv 2 S y)^2 + 4 * iteratedDeriv 1 S y * iteratedDeriv 3 S y) +
          iteratedDeriv 1 Y (S y) * iteratedDeriv 4 S y) := by
    simpa only [add_assoc] using iteratedDeriv_comp_four hY hS
  have h_r₀ : (1/4 : ℝ) ≤ r 0 := by simpa [r, iteratedDeriv_one] using hSlope
  have hd₁ : d 0 = b 0 * r 0 := by simp [d, b, r, h1]; ring
  have hd₂ : d 1 = b 1 * (r 0)^2 + b 0 * r 1 := by simp [d, b, r, h2]; ring
  have hd₃ : d 2 = b 2 * (r 0)^3 + (3 * b 1 * r 0 * r 1 + b 0 * r 2) := by
    simp [d, b, r, h3]
    ring
  have hd₄ : d 3 = b 3 * (r 0)^4 +
      (6 * b 2 * (r 0)^2 * r 1 + b 1 * (3 * (r 1)^2 + 4 * r 0 * r 2) + b 0 * r 3) := by
    simp [d, b, r, h4]
    ring
  let i : Fin 4 := ⟨j-1, by omega⟩
  have h := hTri d r b hd hr h_r₀ hd₁ hd₂ hd₃ hd₄ i
  change |W^((j-1)+1) * iteratedDeriv ((j-1)+1) Y (S y) / Y (S y)| ≤ C at h
  rw [Nat.sub_add_cancel hj, abs_div, abs_mul, abs_of_pos hPos,
    abs_of_nonneg (pow_nonneg hW.le _)] at h
  apply (le_div_iff₀ (pow_pos hW j)).2
  simpa only [mul_comm] using (div_le_iff₀ hPos).1 h


end DropFormation.Manuscript.AppF.Lemma02ShapeComp
