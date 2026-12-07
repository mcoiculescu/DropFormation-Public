import DropFormation.Manuscript.AppF.Lemma02
import DropFormation.Manuscript.AppF.Lemma02LabelExpansion
import DropFormation.Manuscript.S06.Prop01
import DropFormation.Manuscript.S08.Prop01Bootstrap

/-!
# Conversion from label jets to local position-chart hypotheses (`far:conversion`)

On the closed core `K = C.S σ '' [-1/4, 1/4] ⊆ [-1, 1]`:
1. The label-jet identity (`AppF.Lemma02LabelExpansion`) and triangular form of
   `jetPolynomial` recover `C^{4, 1/2}(K)` bounds on `normalizedPositionProfile C σ`
   from the graded label-jet and fourth-jet pair-modulus bounds.
2. The remainder estimate `RemainderClosure` (`boot:r`) supplies `residual_derivative`
   and `residual_pointwise` for `coreResidual C σ 4`.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.Prop01Conversion

open Set
open scoped ContDiff
open AppF.Lemma02LabelExpansion
open AppF.Lemma02LabelJets
open AppF.Lemma02NeckAlgebra
open S03.Prop01 (deltaZero two_lt_deltaZero)
open DropFormation.Manuscript.S04
open S06.Prop01
open S06.Prop01Local
open S06.Prop01HolderCalculus
open Prop01Bootstrap

private def shapeLower4 (x v₀ v₁ v₂ : ℝ) : ℝ :=
  14 * x ^ 10 * v₀ * v₂ + 8 * x ^ 10 * v₁ ^ 2 +
    58 * x ^ 9 * v₀ ^ 2 * v₁ + 24 * x ^ 8 * v₀ ^ 4

private theorem jetPolynomial_four_eq (x : ℝ) (v : Fin 4 → ℝ) :
    jetPolynomial 4 x v = x ^ 11 * v 3 + shapeLower4 x (v 0) (v 1) (v 2) := by
  simp only [jetPolynomial, shapeLower4]
  ring

private theorem abs_div_pow_le {a x B : ℝ} {k : ℕ} (hx : 1 ≤ x) (ha : |a| ≤ B) :
    |a / x ^ k| ≤ B := by
  have hPow : 1 ≤ x ^ k := one_le_pow₀ hx
  rw [abs_div, abs_of_pos (zero_lt_one.trans_le hPow)]
  exact (div_le_one (zero_lt_one.trans_le hPow)).mpr (le_rfl) |> fun h =>
    (div_le_self (abs_nonneg a) hPow).trans ha

/-- Explicit uniform pointwise derivative bound for `shape_pointwise_of_jetPolynomial`. -/
def shapePointwiseBound (M_X C_a : ℝ) : ℝ :=
  let B₁ := C_a
  let B₂ := C_a ^ 2 + 2 * M_X ^ 4 * B₁ ^ 2
  let B₃ := C_a ^ 3 + 8 * M_X ^ 7 * B₁ * B₂ + 6 * M_X ^ 6 * B₁ ^ 3
  let B₄ := C_a ^ 4 + 14 * M_X ^ 10 * B₁ * B₃ + 8 * M_X ^ 10 * B₂ ^ 2 +
    58 * M_X ^ 9 * B₁ ^ 2 * B₂ + 24 * M_X ^ 8 * B₁ ^ 4
  max 1 (max M_X (max B₁ (max B₂ (max B₃ B₄))))

/-- Pointwise bounds `|X^(j)| ≤ shapePointwiseBound M_X C_a` (`0 ≤ j ≤ 4`) on `K`
from the graded jet polynomial estimates `|P_j(X, …, X^(j))| ≤ C_a ^ j` (`1 ≤ j ≤ 4`)
and `1 ≤ X ≤ M_X` on `K`. -/
theorem uniform_shape_pointwise_of_jetPolynomial {M_X C_a : ℝ} (hM : 1 ≤ M_X) (hC : 0 ≤ C_a) :
    1 ≤ shapePointwiseBound M_X C_a ∧ ∀ {K : Set ℝ} {X : ℝ → ℝ},
      (∀ ζ ∈ K, 1 ≤ X ζ ∧ X ζ ≤ M_X) →
      (∀ j ∈ Icc (1 : ℕ) 4, ∀ ζ ∈ K,
        |jetPolynomial j (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ)| ≤ C_a ^ j) →
      ∀ j ≤ 4, ∀ ζ ∈ K, |iteratedDeriv j X ζ| ≤ shapePointwiseBound M_X C_a := by
  let B₁ := C_a
  let B₂ := C_a ^ 2 + 2 * M_X ^ 4 * B₁ ^ 2
  let B₃ := C_a ^ 3 + 8 * M_X ^ 7 * B₁ * B₂ + 6 * M_X ^ 6 * B₁ ^ 3
  let B₄ := C_a ^ 4 + 14 * M_X ^ 10 * B₁ * B₃ + 8 * M_X ^ 10 * B₂ ^ 2 +
    58 * M_X ^ 9 * B₁ ^ 2 * B₂ + 24 * M_X ^ 8 * B₁ ^ 4
  let B_X := max 1 (max M_X (max B₁ (max B₂ (max B₃ B₄))))
  have hB_eq : B_X = shapePointwiseBound M_X C_a := rfl
  refine ⟨le_max_left _ _, fun {K X} hX hPoly => ?_⟩
  rw [← hB_eq]
  have hB₁_nonneg : 0 ≤ B₁ := hC
  have hB₂_nonneg : 0 ≤ B₂ := by positivity
  have hB₃_nonneg : 0 ≤ B₃ := by positivity
  have hB₁ : ∀ ζ ∈ K, |iteratedDeriv 1 X ζ| ≤ B₁ := by
    intro ζ hζ
    have h1 := hX ζ hζ
    have hp := hPoly 1 (by norm_num) ζ hζ
    simp only [jetPolynomial, Fin.val_zero, zero_add, pow_one] at hp
    have hEq : iteratedDeriv 1 X ζ =
        jetPolynomial 1 (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ) / X ζ ^ 2 := by
      simp only [jetPolynomial, Fin.val_zero, zero_add]
      have hx0 : X ζ ≠ 0 := (zero_lt_one.trans_le h1.1).ne'
      field_simp [hx0]
    rw [hEq]
    exact abs_div_pow_le h1.1 (by simpa [B₁, jetPolynomial] using hp)
  have hB₂ : ∀ ζ ∈ K, |iteratedDeriv 2 X ζ| ≤ B₂ := by
    intro ζ hζ
    have h1 := hX ζ hζ
    have hx0 : X ζ ≠ 0 := (zero_lt_one.trans_le h1.1).ne'
    have hEq : iteratedDeriv 2 X ζ =
        (jetPolynomial 2 (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ) -
          2 * X ζ ^ 4 * iteratedDeriv 1 X ζ ^ 2) / X ζ ^ 5 := by
      simp only [jetPolynomial, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd]
      field_simp [hx0]
      ring
    rw [hEq]
    refine abs_div_pow_le h1.1 ?_
    refine (_root_.abs_sub _ _).trans (add_le_add (hPoly 2 (by norm_num) ζ hζ) ?_)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_pow,
      abs_of_nonneg (zero_le_one.trans h1.1)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1.1) h1.2 4)
      (by norm_num)) (pow_le_pow_left₀ (abs_nonneg _) (hB₁ ζ hζ) 2) (by positivity) (by positivity)
  have hB₃ : ∀ ζ ∈ K, |iteratedDeriv 3 X ζ| ≤ B₃ := by
    intro ζ hζ
    have h1 := hX ζ hζ
    have hx0 : X ζ ≠ 0 := (zero_lt_one.trans_le h1.1).ne'
    have hEq : iteratedDeriv 3 X ζ =
        (jetPolynomial 3 (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ) -
          (8 * X ζ ^ 7 * iteratedDeriv 1 X ζ * iteratedDeriv 2 X ζ +
            6 * X ζ ^ 6 * iteratedDeriv 1 X ζ ^ 3)) / X ζ ^ 8 := by
      simp only [jetPolynomial, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.reduceAdd]
      field_simp [hx0]
      ring
    rw [hEq]
    refine abs_div_pow_le h1.1 ?_
    refine (_root_.abs_sub _ _).trans ?_
    dsimp only [B₃]
    rw [add_assoc]
    refine add_le_add (hPoly 3 (by norm_num) ζ hζ) ?_
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow,
        abs_of_nonneg (zero_le_one.trans h1.1)]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1.1) h1.2 7)
          (by norm_num)) (hB₁ ζ hζ) (abs_nonneg _) (by positivity))
        (hB₂ ζ hζ) (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow, abs_pow,
        abs_of_nonneg (zero_le_one.trans h1.1)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1.1) h1.2 6) (by norm_num))
        (pow_le_pow_left₀ (abs_nonneg _) (hB₁ ζ hζ) 3) (by positivity) (by positivity)
  have hB₄ : ∀ ζ ∈ K, |iteratedDeriv 4 X ζ| ≤ B₄ := by
    intro ζ hζ
    have h1 := hX ζ hζ
    have hx0 : X ζ ≠ 0 := (zero_lt_one.trans_le h1.1).ne'
    have hEq : iteratedDeriv 4 X ζ =
        (jetPolynomial 4 (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ) -
          shapeLower4 (X ζ) (iteratedDeriv 1 X ζ) (iteratedDeriv 2 X ζ) (iteratedDeriv 3 X ζ)) /
          X ζ ^ 11 := by
      have h4 := jetPolynomial_four_eq (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ)
      change jetPolynomial 4 (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ) =
        X ζ ^ 11 * iteratedDeriv 4 X ζ +
          shapeLower4 (X ζ) (iteratedDeriv 1 X ζ) (iteratedDeriv 2 X ζ) (iteratedDeriv 3 X ζ) at h4
      rw [h4]
      field_simp [hx0]
      ring
    rw [hEq]
    refine abs_div_pow_le h1.1 ?_
    refine (_root_.abs_sub _ _).trans ?_
    rw [show B₄ = C_a ^ 4 + (((14 * M_X ^ 10 * B₁ * B₃ + 8 * M_X ^ 10 * B₂ ^ 2) +
        58 * M_X ^ 9 * B₁ ^ 2 * B₂) + 24 * M_X ^ 8 * B₁ ^ 4) by dsimp only [B₄]; ring]
    refine add_le_add (hPoly 4 (by norm_num) ζ hζ) ?_
    dsimp only [shapeLower4]
    refine (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 14), abs_pow,
        abs_of_nonneg (zero_le_one.trans h1.1)]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1.1) h1.2 10)
          (by norm_num)) (hB₁ ζ hζ) (abs_nonneg _) (by positivity))
        (hB₃ ζ hζ) (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow, abs_pow,
        abs_of_nonneg (zero_le_one.trans h1.1)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1.1) h1.2 10) (by norm_num))
        (pow_le_pow_left₀ (abs_nonneg _) (hB₂ ζ hζ) 2) (by positivity) (by positivity)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 58), abs_pow, abs_pow,
        abs_of_nonneg (zero_le_one.trans h1.1)]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1.1) h1.2 9)
          (by norm_num)) (pow_le_pow_left₀ (abs_nonneg _) (hB₁ ζ hζ) 2) (by positivity)
          (by positivity))
        (hB₂ ζ hζ) (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_pow, abs_pow,
        abs_of_nonneg (zero_le_one.trans h1.1)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1.1) h1.2 8) (by norm_num))
        (pow_le_pow_left₀ (abs_nonneg _) (hB₁ ζ hζ) 4) (by positivity) (by positivity)
  intro j hj ζ hζ
  interval_cases j
  · rw [iteratedDeriv_zero, abs_of_nonneg (zero_le_one.trans (hX ζ hζ).1)]
    exact (hX ζ hζ).2.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (hB₁ ζ hζ).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact (hB₂ ζ hζ).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))
  · exact (hB₃ ζ hζ).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  · exact (hB₄ ζ hζ).trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

/-- Pointwise bounds `|X^(j)| ≤ B_X` (`0 ≤ j ≤ 4`) on `K`
from the graded jet polynomial estimates `|P_j(X, …, X^(j))| ≤ C_a ^ j` (`1 ≤ j ≤ 4`)
and `1 ≤ X ≤ M_X` on `K`. -/
theorem shape_pointwise_of_jetPolynomial {K : Set ℝ} {X : ℝ → ℝ} {M_X C_a : ℝ}
    (hM : 1 ≤ M_X) (hC : 0 ≤ C_a)
    (hX : ∀ ζ ∈ K, 1 ≤ X ζ ∧ X ζ ≤ M_X)
    (hPoly : ∀ j ∈ Icc (1 : ℕ) 4, ∀ ζ ∈ K,
      |jetPolynomial j (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ)| ≤ C_a ^ j) :
    ∃ B_X : ℝ, 1 ≤ B_X ∧ ∀ j ≤ 4, ∀ ζ ∈ K, |iteratedDeriv j X ζ| ≤ B_X := by
  obtain ⟨hBX, hPt⟩ := uniform_shape_pointwise_of_jetPolynomial hM hC
  exact ⟨shapePointwiseBound M_X C_a, hBX, hPt hX hPoly⟩

private def powPair (M H : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 =>
    let p := powPair M H n
    (M * p.1, M * p.2 + p.1 * H)

private theorem holderBound_pow {D : Set ℝ} {α M H : ℝ} {f : ℝ → ℝ}
    (hf : HolderBound D α M H f) : ∀ n : ℕ,
      HolderBound D α (powPair M H n).1 (powPair M H n).2 (fun x => f x ^ n)
  | 0 => by simpa only [powPair, pow_zero, abs_one] using HolderBound.constant 1
  | n + 1 => by
    have hn := holderBound_pow hf n
    simpa only [powPair, pow_succ'] using hf.mul hn

private def shapeLower4Pair (M H : ℝ) : ℝ × ℝ :=
  let p10 := powPair M H 10
  let p9 := powPair M H 9
  let p8 := powPair M H 8
  let p1_2 := powPair M H 2
  let p1_4 := powPair M H 4
  let p2_2 := powPair M H 2
  let t1 := (|14| * p10.1 * M * M, (|14| * p10.1 * M) * H + M * (|14| * p10.1 * H + M * (|14| * p10.2)))
  let t2 := (|8| * p10.1 * p2_2.1, (|8| * p10.1) * p2_2.2 + p2_2.1 * (|8| * p10.2))
  let t3 := (|58| * p9.1 * p1_2.1 * M, (|58| * p9.1 * p1_2.1) * H + M * (|58| * p9.1 * p1_2.2 + p1_2.1 * (|58| * p9.2)))
  let t4 := (|24| * p8.1 * p1_4.1, (|24| * p8.1) * p1_4.2 + p1_4.1 * (|24| * p8.2))
  (t1.1 + t2.1 + t3.1 + t4.1, t1.2 + t2.2 + t3.2 + t4.2)

private theorem holderBound_shapeLower4 {D : Set ℝ} {α M H : ℝ} {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h₀ : HolderBound D α M H f₀) (h₁ : HolderBound D α M H f₁)
    (h₂ : HolderBound D α M H f₂) (h₃ : HolderBound D α M H f₃) :
    HolderBound D α (shapeLower4Pair M H).1 (shapeLower4Pair M H).2
      (fun x => shapeLower4 (f₀ x) (f₁ x) (f₂ x) (f₃ x)) := by
  have h10 := holderBound_pow h₀ 10
  have h9 := holderBound_pow h₀ 9
  have h8 := holderBound_pow h₀ 8
  have h1_2 := holderBound_pow h₁ 2
  have h1_4 := holderBound_pow h₁ 4
  have h2_2 := holderBound_pow h₂ 2
  have t1 := ((h10.scale 14).mul h₁).mul h₃
  have t2 := (h10.scale 8).mul h2_2
  have t3 := ((h9.scale 58).mul h1_2).mul h₂
  have t4 := (h8.scale 24).mul h1_4
  exact (((t1.add t2).add t3).add t4).congr fun _ _ => by simp only [shapeLower4]

/-- Uniform version of `fourth_holder_of_jetPolynomial` whose Hölder constant `B_H` is independent
of `K` and `X`. -/
theorem uniform_fourth_holder_of_jetPolynomial {B_X C_a C_pair : ℝ}
    (hBX : 1 ≤ B_X) (hCa : 0 ≤ C_a) (hCp : 0 ≤ C_pair) :
    ∃ B_H ≥ (0 : ℝ), ∀ {K : Set ℝ} {X : ℝ → ℝ},
      Convex ℝ K → K ⊆ Icc (-1 : ℝ) 1 → ContDiff ℝ 4 X →
      (∀ ζ ∈ K, 1 ≤ X ζ) → (∀ j ≤ 4, ∀ ζ ∈ K, |iteratedDeriv j X ζ| ≤ B_X) →
      (∀ ζ ∈ K, |jetPolynomial 4 (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ)| ≤ C_a ^ 4) →
      (∀ x ∈ K, ∀ y ∈ K,
        |jetPolynomial 4 (X y) (fun i => iteratedDeriv (i.val + 1) X y) -
          jetPolynomial 4 (X x) (fun i => iteratedDeriv (i.val + 1) X x)| ≤ C_pair * |y - x| ^ (1 / 2 : ℝ)) →
      ∀ x ∈ K, ∀ y ∈ K,
        |iteratedDeriv 4 X y - iteratedDeriv 4 X x| ≤ B_H * |y - x| ^ (1 / 2 : ℝ) := by
  let H_lip := B_X * (2 : ℝ) ^ (1 - (1 / 2 : ℝ))
  let pLower := shapeLower4Pair B_X H_lip
  let p11 := powPair B_X H_lip 11
  let B_H := (1 : ℝ)⁻¹ * (C_pair + pLower.2) + (C_a ^ 4 + pLower.1) * (p11.2 / (1 : ℝ) ^ 2)
  have hBH_nn : 0 ≤ B_H := by
    have h0 : HolderBound (∅ : Set ℝ) (1 / 2 : ℝ) B_X H_lip (fun _ => 0) :=
      ⟨zero_le_one.trans hBX, mul_nonneg (zero_le_one.trans hBX) (by positivity),
        fun _ hx => hx.elim, fun _ hx => hx.elim⟩
    have hL := holderBound_shapeLower4 h0 h0 h0 h0
    have hP := holderBound_pow h0 11
    have hPosM : 0 ≤ C_a ^ 4 + pLower.1 := add_nonneg (pow_nonneg hCa 4) hL.1
    have hPosH : 0 ≤ C_pair + pLower.2 := add_nonneg hCp hL.increment_nonneg
    have hP2 : 0 ≤ p11.2 := hP.increment_nonneg
    dsimp only [B_H, pLower, p11]
    positivity
  refine ⟨B_H, hBH_nn, ?_⟩
  intro K X hK_conv hK_sub hX_smooth hX_low hX_pt hPoly_pt hPoly_inc x hx y hy
  have hDiam : ∀ a ∈ K, ∀ b ∈ K, |b - a| ≤ (2 : ℝ) := fun a ha b hb => by
    have h1 := hK_sub ha
    have h2 := hK_sub hb
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hLip (j : ℕ) (hj : j ≤ 3) :
      HolderBound K (1 / 2 : ℝ) B_X H_lip (iteratedDeriv j X) := by
    refine HolderBound.of_lipschitz (by norm_num) (by norm_num) (by norm_num)
      (zero_le_one.trans hBX) (zero_le_one.trans hBX) (hX_pt j (by omega)) ?_ hDiam
    refine abs_sub_le_of_derivative_bound hK_conv (fun z _ => ?_) (hX_pt (j + 1) (by omega))
    rw [iteratedDeriv_succ]
    exact (hX_smooth.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < 4)) z).hasDerivAt.hasDerivWithinAt
  have hb0 : HolderBound K (1 / 2 : ℝ) B_X H_lip X :=
    (hLip 0 (by omega)).congr fun z _ => by rw [iteratedDeriv_zero]
  have hb1 := hLip 1 (by omega)
  have hb2 := hLip 2 (by omega)
  have hb3 := hLip 3 (by omega)
  have hLower := holderBound_shapeLower4 hb0 hb1 hb2 hb3
  have hPow11 := holderBound_pow hb0 11
  have hInv11 : HolderBound K (1 / 2 : ℝ) (1 : ℝ)⁻¹ (p11.2 / (1 : ℝ) ^ 2)
      (fun z => (X z ^ 11)⁻¹) :=
    hPow11.inv_pos zero_lt_one (fun z hz => one_le_pow₀ (hX_low z hz))
  have hPoly : HolderBound K (1 / 2 : ℝ) (C_a ^ 4) C_pair
      (fun ζ => jetPolynomial 4 (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ)) :=
    ⟨by positivity, hCp, hPoly_pt, hPoly_inc⟩
  have hNum := hPoly.add hLower.neg
  have hProd := hInv11.mul hNum
  have hEq : EqOn (fun ζ => (X ζ ^ 11)⁻¹ *
      (jetPolynomial 4 (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ) +
        -shapeLower4 (X ζ) (iteratedDeriv 1 X ζ) (iteratedDeriv 2 X ζ) (iteratedDeriv 3 X ζ)))
      (iteratedDeriv 4 X) K := by
    intro ζ hζ
    have hx0 : X ζ ≠ 0 := (zero_lt_one.trans_le (hX_low ζ hζ)).ne'
    have h4 := jetPolynomial_four_eq (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.reduceAdd] at h4 ⊢
    rw [h4]
    change (X ζ ^ 11)⁻¹ * (X ζ ^ 11 * iteratedDeriv 4 X ζ +
        shapeLower4 (X ζ) (iteratedDeriv 1 X ζ) (iteratedDeriv 2 X ζ) (iteratedDeriv 3 X ζ) +
        -shapeLower4 (X ζ) (iteratedDeriv 1 X ζ) (iteratedDeriv 2 X ζ) (iteratedDeriv 3 X ζ)) =
      iteratedDeriv 4 X ζ
    field_simp [hx0]
    ring
  exact (hProd.congr hEq).abs_sub_le x hx y hy

/-- `C^{4, 1/2}(K)` increment estimate from pointwise derivative bounds and
the `jetPolynomial 4` increment estimate on a convex interval `K ⊆ [-1, 1]`. -/
theorem fourth_holder_of_jetPolynomial {K : Set ℝ} {X : ℝ → ℝ} {B_X C_a C_pair : ℝ}
    (hK_conv : Convex ℝ K) (hK_sub : K ⊆ Icc (-1 : ℝ) 1)
    (hX_smooth : ContDiff ℝ 4 X) (hBX : 1 ≤ B_X) (hCa : 0 ≤ C_a) (hCp : 0 ≤ C_pair)
    (hX_low : ∀ ζ ∈ K, 1 ≤ X ζ)
    (hX_pt : ∀ j ≤ 4, ∀ ζ ∈ K, |iteratedDeriv j X ζ| ≤ B_X)
    (hPoly_pt : ∀ ζ ∈ K, |jetPolynomial 4 (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ)| ≤ C_a ^ 4)
    (hPoly_inc : ∀ x ∈ K, ∀ y ∈ K,
      |jetPolynomial 4 (X y) (fun i => iteratedDeriv (i.val + 1) X y) -
        jetPolynomial 4 (X x) (fun i => iteratedDeriv (i.val + 1) X x)| ≤ C_pair * |y - x| ^ (1 / 2 : ℝ)) :
    ∃ B_H ≥ (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K,
      |iteratedDeriv 4 X y - iteratedDeriv 4 X x| ≤ B_H * |y - x| ^ (1 / 2 : ℝ) := by
  obtain ⟨B_H, hBH_nn, hBH⟩ := uniform_fourth_holder_of_jetPolynomial hBX hCa hCp
  exact ⟨B_H, hBH_nn, hBH hK_conv hK_sub hX_smooth hX_low hX_pt hPoly_pt hPoly_inc⟩

/-- Algebraic equivalence between the label-derivative second-order closure
and the axial-derivative second-order remainder formula when `H = g ∘ Z` and
`Z' = H ^ (-2)`. -/
theorem labelClosure_eq_axialClosure {g Z H : ℝ → ℝ} {s T : ℝ}
    (hg : ContDiff ℝ 2 g) (hH2 : ContDiff ℝ 2 H) (hPos : ∀ x, 0 < H x)
    (hGraph : ∀ x, H x = g (Z x))
    (hDeriv : ∀ x, HasDerivAt Z ((H x ^ 2)⁻¹) x) :
    secondOrderClosure (H s) (deriv H s) (iteratedDeriv 2 H s) T =
      ((3 * g (Z s) + T) * g (Z s) * iteratedDeriv 2 g (Z s) +
        (g (Z s) - 3 * T) * deriv g (Z s) ^ 2) / 4 := by
  have hDiffg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hDiffg1 : Differentiable ℝ (deriv g) := fun x => by
    rw [← iteratedDeriv_one]
    exact hg.differentiable_iteratedDeriv 1 (by norm_num) x
  have hDiffH : Differentiable ℝ H := hH2.differentiable (by norm_num)
  have hDiffH1 : Differentiable ℝ (deriv H) := fun x => by
    rw [← iteratedDeriv_one]
    exact hH2.differentiable_iteratedDeriv 1 (by norm_num) x
  have hDeriv1 (x : ℝ) : deriv H x = deriv g (Z x) * (H x ^ 2)⁻¹ := by
    have hComp : HasDerivAt (g ∘ Z) (deriv g (Z x) * (H x ^ 2)⁻¹) x :=
      ((hDiffg (Z x)).hasDerivAt).comp x (hDeriv x)
    have hH' : HasDerivAt H (deriv g (Z x) * (H x ^ 2)⁻¹) x :=
      hComp.congr_of_eventuallyEq (Filter.Eventually.of_forall hGraph)
    exact hH'.deriv
  have hEqFun : (fun x => deriv g (Z x)) = fun x => H x ^ 2 * deriv H x := by
    funext x
    have hx0 : H x ≠ 0 := (hPos x).ne'
    rw [hDeriv1 x]
    field_simp [hx0]
  have hDeriv2 : deriv (fun x => deriv g (Z x)) s =
      iteratedDeriv 2 g (Z s) * (H s ^ 2)⁻¹ := by
    change deriv (deriv g ∘ Z) s = _
    rw [((hDiffg1 (Z s)).hasDerivAt.comp s (hDeriv s)).deriv, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hProd : deriv (fun x => H x ^ 2 * deriv H x) s =
      2 * H s * deriv H s * deriv H s + H s ^ 2 * iteratedDeriv 2 H s := by
    have hd := (((hDiffH s).hasDerivAt.pow 2).mul (hDiffH1 s).hasDerivAt).deriv
    change deriv (fun x => H x ^ 2 * deriv H x) s = _ at hd
    rw [hd, iteratedDeriv_succ, iteratedDeriv_one]
    norm_num
  have hGs : H s = g (Z s) := hGraph s
  have hPos0 : H s ≠ 0 := (hPos s).ne'
  have hG1 : deriv g (Z s) = H s ^ 2 * deriv H s := congrFun hEqFun s
  have hG2 : iteratedDeriv 2 g (Z s) =
      H s ^ 4 * iteratedDeriv 2 H s + 2 * H s ^ 3 * deriv H s ^ 2 := by
    have hEqD : iteratedDeriv 2 g (Z s) * (H s ^ 2)⁻¹ =
        2 * H s * deriv H s * deriv H s + H s ^ 2 * iteratedDeriv 2 H s := by
      rw [← hDeriv2, hEqFun, hProd]
    field_simp [hPos0] at hEqD
    linarith [hEqD]
  rw [← hGs, hG1, hG2]
  unfold secondOrderClosure
  ring

private theorem rpow_pairScale_collapse {δ m l : ℝ} (hm : 0 < m) (hl : 0 < l) :
    (m ^ δ / l) ^ (4 + 1 / 2 : ℝ) * m ^ (4 * (3 - δ) - δ / 2) * l ^ (1 / 2 : ℝ) =
      (m ^ 3 / l) ^ (4 : ℕ) := by
  have hm_pow : 0 < m ^ δ := Real.rpow_pos_of_pos hm δ
  rw [Real.div_rpow hm_pow.le hl.le, ← Real.rpow_mul hm.le]
  calc
    (m ^ (δ * (4 + 1 / 2)) / l ^ (4 + 1 / 2 : ℝ)) * m ^ (4 * (3 - δ) - δ / 2) * l ^ (1 / 2 : ℝ)
      = (m ^ (δ * (4 + 1 / 2)) * m ^ (4 * (3 - δ) - δ / 2)) *
          (l ^ (1 / 2 : ℝ) / l ^ (4 + 1 / 2 : ℝ)) := by ring
    _ = m ^ (δ * (4 + 1 / 2) + (4 * (3 - δ) - δ / 2)) *
          l ^ ((1 / 2 : ℝ) - (4 + 1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hm, ← Real.rpow_sub hl]
    _ = m ^ (12 : ℝ) * l ^ (-4 : ℝ) := by
        congr 1 <;> [congr 1; congr 1] <;> ring
    _ = (m ^ (3 : ℕ)) ^ (4 : ℕ) / l ^ (4 : ℕ) := by
        rw [Real.rpow_neg hl.le]
        norm_cast
        rw [div_eq_mul_inv, ← pow_mul]
    _ = (m ^ 3 / l) ^ (4 : ℕ) := by rw [div_pow]

/-- Converting `GradedJets` and `naturalPairQuotient` to `jetPolynomial` bounds on
`K = positionCore C σ 4` via `AppF.Lemma02LabelJets.labelJet_eq`. -/
theorem jetPolynomial_bounds_of_labelData {S : ℝ} {K : Set ℝ} {g Z H X : ℝ → ℝ}
    {a : ℕ → ℝ → ℝ} {C₅ Cσ ε m l c cLowEff M_X K_pair : ℝ}
    (hX_smooth : ContDiff ℝ 4 X) (hg_smooth : ContDiff ℝ 4 g)
    (hm : 0 < m) (hl : 0 < l) (hε : 0 < ε) (hcLow : 0 < cLowEff) (hMX : 1 ≤ M_X)
    (hC₅ : 0 ≤ C₅) (hCσ : 0 ≤ Cσ) (hK_pair : 0 ≤ K_pair)
    (hXp : ∀ ζ, 0 < X ζ)
    (hH_pos : ∀ s, 0 < H s)
    (hX_core : ∀ ζ ∈ K, 1 ≤ X ζ ∧ X ζ ≤ M_X)
    (hH_Z : ∀ s, H s = g (Z s))
    (hZ_deriv : ∀ s, HasDerivAt Z ((H s ^ 2)⁻¹) s)
    (hX_def : ∀ ζ, H (c + l * ζ) = m * X ζ)
    (ha_def : ∀ j ∈ Icc (1 : ℕ) 4, ∀ s, a j s = AppF.Lemma03.jet g j (Z s))
    (hScale_decay : cLowEff * ε ≤ m ^ deltaZero / l)
    (hEnv_neck : ∀ ζ ∈ K, localScale Cσ ε (H (c + l * ζ)) ≤
      (Cσ / cLowEff) * ((m ^ 3 / l) * X ζ ^ omega))
    (hGraded : GradedJets C₅ Cσ ε H a)
    (hPair : ∀ x y : ℝ, |a 4 x - a 4 y| ≤ 2 * K_pair *
      AppE.Lemma01PairQuotient.pairScale ε kappa pairExponent alphaStar (H x) (H y)
        (dist (x : AddCircle S) (y : AddCircle S))) :
    let C_a := C₅ * (Cσ / cLowEff) * M_X ^ omega
    let C_pair := 2 * K_pair * (cLowEff⁻¹) ^ (4 + 1 / 2 : ℝ) * M_X ^ pairExponent
    (∀ j ∈ Icc (1 : ℕ) 4, ∀ ζ ∈ K,
      |jetPolynomial j (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ)| ≤ C_a ^ j) ∧
    (∀ x ∈ K, ∀ y ∈ K,
      |jetPolynomial 4 (X y) (fun i => iteratedDeriv (i.val + 1) X y) -
        jetPolynomial 4 (X x) (fun i => iteratedDeriv (i.val + 1) X x)| ≤ C_pair * |y - x| ^ (1 / 2 : ℝ)) := by
  let C_a := C₅ * (Cσ / cLowEff) * M_X ^ omega
  let C_pair := 2 * K_pair * (cLowEff⁻¹) ^ (4 + 1 / 2 : ℝ) * M_X ^ pairExponent
  have hω_pos : 0 < omega := by
    have h := S03.Prop01.deltaZero_bounds
    dsimp only [omega]
    linarith [h.2]
  have hv_pos : 0 < m ^ 3 / l := div_pos (pow_pos hm 3) hl
  let z := fun ζ => Z (c + l * ζ)
  have hz_deriv (ζ : ℝ) : HasDerivAt z (l / (m * X ζ) ^ 2) ζ := by
    have hLin : HasDerivAt (fun x : ℝ => c + l * x) l ζ := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id ζ).const_mul l).const_add c
    have hz1 := (hZ_deriv (c + l * ζ)).comp ζ hLin
    change HasDerivAt z ((H (c + l * ζ) ^ 2)⁻¹ * l) ζ at hz1
    rw [hX_def ζ] at hz1
    simpa only [div_eq_inv_mul, mul_comm] using hz1
  have hPull (j : ℕ) (hj : 1 ≤ j) (hj₄ : j ≤ 4) (ζ : ℝ) :
      a j (c + l * ζ) = (m ^ 3 / l) ^ j *
        jetPolynomial j (X ζ) (fun i => iteratedDeriv (i.val + 1) X ζ) := by
    rw [ha_def j ⟨hj, hj₄⟩ (c + l * ζ)]
    have hLj := labelJet_eq isOpen_univ hg_smooth hm hl (fun ζ _ => hXp ζ)
      (fun ζ _ => (hH_Z (c + l * ζ)).symm.trans (hX_def ζ))
      (fun ζ _ => hz_deriv ζ) hj hj₄ (mem_univ ζ)
    rw [neckOperator_eq_jetPolynomial hX_smooth j hj hj₄ ζ] at hLj
    exact hLj
  constructor
  · intro j hj ζ hζ
    have hLj := hPull j hj.1 hj.2 ζ
    have hGrad := hGraded (c + l * ζ) j ⟨hj.1, hj.2.trans (by decide)⟩
    have hmin : min (j : ℝ) kappa = (j : ℝ) := by
      apply min_eq_left
      have : (j : ℝ) ≤ 4 := by exact_mod_cast hj.2
      dsimp only [kappa, alphaStar]
      linarith
    rw [hmin] at hGrad
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast lt_of_lt_of_le zero_lt_one hj.1
    have hPow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hGrad hj_pos.le
    rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hj_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hPow
    have hEnv : localScale Cσ ε (H (c + l * ζ)) ≤
        (Cσ / cLowEff) * M_X ^ omega * (m ^ 3 / l) := by
      have hXle := Real.rpow_le_rpow (zero_le_one.trans (hX_core ζ hζ).1) (hX_core ζ hζ).2 hω_pos.le
      calc localScale Cσ ε (H (c + l * ζ))
          ≤ (Cσ / cLowEff) * ((m ^ 3 / l) * X ζ ^ omega) := hEnv_neck ζ hζ
        _ ≤ (Cσ / cLowEff) * ((m ^ 3 / l) * M_X ^ omega) := by
            apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul_of_nonneg_left hXle hv_pos.le
            · positivity
        _ = (Cσ / cLowEff) * M_X ^ omega * (m ^ 3 / l) := by ring
    have ha_le : |a j (c + l * ζ)| ≤ (C_a * (m ^ 3 / l)) ^ j := by
      have hw_nn : 0 ≤ localScale Cσ ε (H (c + l * ζ)) := by
        dsimp only [localScale, AppF.Lemma03.envelope]
        exact mul_nonneg (mul_nonneg hCσ hε.le)
          (Real.rpow_nonneg (le_min zero_le_one (hH_pos _).le) _)
      refine hPow.trans (pow_le_pow_left₀ (mul_nonneg hC₅ hw_nn) ?_ j)
      calc C₅ * localScale Cσ ε (H (c + l * ζ))
          ≤ C₅ * ((Cσ / cLowEff) * M_X ^ omega * (m ^ 3 / l)) :=
            mul_le_mul_of_nonneg_left hEnv hC₅
        _ = C_a * (m ^ 3 / l) := by dsimp only [C_a]; ring
    rw [hLj, abs_mul, abs_of_pos (pow_pos hv_pos j), mul_pow, mul_comm (C_a ^ j)] at ha_le
    exact le_of_mul_le_mul_left ha_le (pow_pos hv_pos j)
  · intro x hx y hy
    have hLx := hPull 4 (by decide) (by decide) x
    have hLy := hPull 4 (by decide) (by decide) y
    have hPair_xy := hPair (c + l * y) (c + l * x)
    have hDist : dist ((c + l * y : ℝ) : AddCircle S) ((c + l * x : ℝ) : AddCircle S) ≤
        l * |y - x| := by
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      refine QuotientAddGroup.norm_mk_le_norm.trans ?_
      rw [Real.norm_eq_abs, show c + l * y - (c + l * x) = l * (y - x) by ring, abs_mul,
        abs_of_pos hl]
    have hMid : (H (c + l * y) + H (c + l * x)) / 2 ≤ m * M_X := by
      rw [hX_def y, hX_def x]
      nlinarith [(hX_core y hy).2, (hX_core x hx).2]
    have hMid_pos : 0 < (H (c + l * y) + H (c + l * x)) / 2 :=
      half_pos (add_pos (hH_pos _) (hH_pos _))
    have hq_nonneg : 0 ≤ pairExponent := by
      have h := S03.Prop01.deltaZero_bounds
      dsimp only [pairExponent, omega, alphaStar]
      linarith [h.1, h.2]
    have hEps : ε ≤ cLowEff⁻¹ * (m ^ deltaZero / l) := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hcLow).mpr (by simpa only [mul_comm] using hScale_decay)
    have hEps_pow : ε ^ kappa ≤ (cLowEff⁻¹) ^ (4 + 1 / 2 : ℝ) * (m ^ deltaZero / l) ^ (4 + 1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow hε.le hEps (by norm_num : (0 : ℝ) ≤ 4 + 1 / 2)
      rwa [Real.mul_rpow (inv_nonneg.mpr hcLow.le)
        (div_nonneg (Real.rpow_nonneg hm.le _) hl.le)] at h1
    have hMid_pow : ((H (c + l * y) + H (c + l * x)) / 2) ^ pairExponent ≤
        m ^ pairExponent * M_X ^ pairExponent := by
      have h1 := Real.rpow_le_rpow hMid_pos.le hMid hq_nonneg
      rwa [Real.mul_rpow hm.le (zero_le_one.trans hMX)] at h1
    have hDist_pow : dist ((c + l * y : ℝ) : AddCircle S) ((c + l * x : ℝ) : AddCircle S) ^ alphaStar ≤
        l ^ (1 / 2 : ℝ) * |y - x| ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow dist_nonneg hDist (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [Real.mul_rpow hl.le (abs_nonneg _)] at h1
    have hScale_le : AppE.Lemma01PairQuotient.pairScale ε kappa pairExponent alphaStar
        (H (c + l * y)) (H (c + l * x))
        (dist ((c + l * y : ℝ) : AddCircle S) ((c + l * x : ℝ) : AddCircle S)) ≤
        (cLowEff⁻¹) ^ (4 + 1 / 2 : ℝ) * M_X ^ pairExponent * (m ^ 3 / l) ^ (4 : ℕ) *
          |y - x| ^ (1 / 2 : ℝ) := by
      unfold AppE.Lemma01PairQuotient.pairScale
      calc ε ^ kappa * ((H (c + l * y) + H (c + l * x)) / 2) ^ pairExponent *
            dist ((c + l * y : ℝ) : AddCircle S) ((c + l * x : ℝ) : AddCircle S) ^ alphaStar
          ≤ ((cLowEff⁻¹) ^ (4 + 1 / 2 : ℝ) * (m ^ deltaZero / l) ^ (4 + 1 / 2 : ℝ)) *
              (m ^ pairExponent * M_X ^ pairExponent) *
              (l ^ (1 / 2 : ℝ) * |y - x| ^ (1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul hEps_pow hMid_pow (by positivity) (by positivity))
              hDist_pow (by positivity) (by positivity)
        _ = (cLowEff⁻¹) ^ (4 + 1 / 2 : ℝ) * M_X ^ pairExponent *
              ((m ^ deltaZero / l) ^ (4 + 1 / 2 : ℝ) * m ^ pairExponent * l ^ (1 / 2 : ℝ)) *
              |y - x| ^ (1 / 2 : ℝ) := by ring
        _ = (cLowEff⁻¹) ^ (4 + 1 / 2 : ℝ) * M_X ^ pairExponent * (m ^ 3 / l) ^ (4 : ℕ) *
              |y - x| ^ (1 / 2 : ℝ) := by
            have hq_eq : pairExponent = 4 * (3 - deltaZero) - deltaZero / 2 := by
              dsimp only [pairExponent, omega, alphaStar]; ring
            rw [hq_eq, rpow_pairScale_collapse hm hl]
    have hFinal : (m ^ 3 / l) ^ (4 : ℕ) *
        |jetPolynomial 4 (X y) (fun i => iteratedDeriv (i.val + 1) X y) -
          jetPolynomial 4 (X x) (fun i => iteratedDeriv (i.val + 1) X x)| ≤
        (m ^ 3 / l) ^ (4 : ℕ) * (C_pair * |y - x| ^ (1 / 2 : ℝ)) := by
      calc (m ^ 3 / l) ^ (4 : ℕ) *
            |jetPolynomial 4 (X y) (fun i => iteratedDeriv (i.val + 1) X y) -
              jetPolynomial 4 (X x) (fun i => iteratedDeriv (i.val + 1) X x)|
          = |a 4 (c + l * y) - a 4 (c + l * x)| := by
            rw [hLy, hLx, ← mul_sub, abs_mul, abs_of_pos (pow_pos hv_pos 4)]
        _ ≤ 2 * K_pair * AppE.Lemma01PairQuotient.pairScale ε kappa pairExponent alphaStar
              (H (c + l * y)) (H (c + l * x))
              (dist ((c + l * y : ℝ) : AddCircle S) ((c + l * x : ℝ) : AddCircle S)) := hPair_xy
        _ ≤ 2 * K_pair * ((cLowEff⁻¹) ^ (4 + 1 / 2 : ℝ) * M_X ^ pairExponent *
              (m ^ 3 / l) ^ (4 : ℕ) * |y - x| ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hScale_le (by positivity)
        _ = (m ^ 3 / l) ^ (4 : ℕ) * (C_pair * |y - x| ^ (1 / 2 : ℝ)) := by
            dsimp only [C_pair]; ring
    exact le_of_mul_le_mul_left hFinal (pow_pos hv_pos 4)

/-- Converting `RemainderClosure` (`boot:r`) into the `residual_derivative` and
`residual_pointwise` hypotheses of `S06.Prop01.Hypotheses` on `K = positionCore C σ 4`. -/
theorem residual_bounds_of_remainderClosure {C : Prop02.Chart} {σ : ℝ}
    {g Z E R : ℝ → ℝ} {ΨR Cσ ε cLowEff M_X : ℝ}
    (hK : UniqueDiffOn ℝ (positionCore C σ 4))
    (hMass : 0 < C.m σ) (hScale : 0 < C.l σ)
    (hNeckLe : neckParameter C σ ≤ 1) (hε : 0 ≤ ε)
    (hcLow : 0 < cLowEff) (hCσ : 0 ≤ Cσ) (hΨR : 0 ≤ ΨR) (_hMX : 1 ≤ M_X)
    (hg : ContDiff ℝ 2 g) (hH_cont : ContDiff ℝ 4 (C.H σ)) (hR_cont : ContDiff ℝ 4 R)
    (hH_pos : ∀ s, 0 < C.H σ s)
    (hGraph : ∀ s, C.H σ s = g (Z s))
    (hZ_deriv : ∀ s, HasDerivAt Z ((C.H σ s ^ 2)⁻¹) s)
    (hE_eq : ∀ s, C.E σ s = E s)
    (hR_def : ∀ s, R s = E s - ((3 * g (Z s) + C.T σ) * g (Z s) * iteratedDeriv 2 g (Z s) +
      (g (Z s) - 3 * C.T σ) * deriv g (Z s) ^ 2) / 4)
    (hX_core : ∀ ζ ∈ positionCore C σ 4,
      1 ≤ normalizedPositionProfile C σ ζ ∧ normalizedPositionProfile C σ ζ ≤ M_X)
    (hEnv_neck : ∀ ζ ∈ positionCore C σ 4,
      localScale Cσ ε (C.H σ (position C σ ζ)) ≤
        (Cσ / cLowEff) * (neckParameter C σ * normalizedPositionProfile C σ ζ ^ omega))
    (hRem : RemainderClosure ΨR Cσ ε (C.H σ) R) :
    let K := positionCore C σ 4
    let B_rem := ΨR * max 1 ((Cσ / cLowEff) * M_X ^ omega) ^ (4 + 1 / 2 : ℝ)
    0 ≤ B_rem ∧
    (∀ j : ℕ, j ≤ 2 → ∀ x ∈ K,
      HasDerivWithinAt (iteratedDerivWithin j (coreResidual C σ 4) K)
        (iteratedDerivWithin (j + 1) (coreResidual C σ 4) K x) K x) ∧
    (∀ j : ℕ, j ≤ 3 → ∀ x ∈ K,
      |iteratedDerivWithin j (coreResidual C σ 4) K x| ≤ B_rem *
        min 1 (neckParameter C σ) ^ min 4 (4 + (1 / 2 : ℝ) - (j : ℝ))) := by
  let K := positionCore C σ 4
  let X := normalizedPositionProfile C σ
  let r_lbl : ℝ → ℝ := fun s => R s / C.H σ s
  let r_pos : ℝ → ℝ := fun ζ => r_lbl (position C σ ζ)
  let M_scale := max 1 ((Cσ / cLowEff) * M_X ^ omega)
  let B_rem := ΨR * M_scale ^ (4 + 1 / 2 : ℝ)
  have hω_pos : 0 < omega := by
    have h := S03.Prop01.deltaZero_bounds
    dsimp only [omega]
    linarith [h.2]
  have hv_pos : 0 < neckParameter C σ := div_pos (pow_pos hMass 3) hScale
  have hM_one : 1 ≤ M_scale := le_max_left _ _
  have hr_smooth : ContDiff ℝ 4 r_lbl :=
    hR_cont.div hH_cont (fun s => (hH_pos s).ne')
  have hr_pos_smooth : ContDiff ℝ 4 r_pos := by
    change ContDiff ℝ 4 (fun ζ => r_lbl (C.centre σ + C.l σ * ζ))
    exact hr_smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hX_smooth : ContDiff ℝ 4 X := by
    change ContDiff ℝ 4 (fun ζ => C.H σ (C.centre σ + C.l σ * ζ) / C.m σ)
    exact (hH_cont.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const (C.m σ)
  have hCore_eq : EqOn (coreResidual C σ 4) r_pos K := by
    intro ζ hζ
    rw [coreResidual_eq_ambient hK hζ (hX_smooth.contDiffAt.of_le (by norm_num))]
    change (C.E σ (position C σ ζ) - positionSecondOrderClosure C σ ζ) / C.H σ (position C σ ζ) =
      R (position C σ ζ) / C.H σ (position C σ ζ)
    rw [positionSecondOrderClosure_eq_physical hMass.ne' hScale.ne',
      labelClosure_eq_axialClosure hg (hH_cont.of_le (by norm_num)) hH_pos hGraph hZ_deriv,
      hE_eq, hR_def]
  have hIter_eq (j : ℕ) (hj : j ≤ 4) (ζ : ℝ) (hζ : ζ ∈ K) :
      iteratedDerivWithin j (coreResidual C σ 4) K ζ = iteratedDeriv j r_pos ζ := by
    rw [iteratedDerivWithin_congr hCore_eq hζ]
    exact iteratedDerivWithin_eq_iteratedDeriv hK (hr_pos_smooth.contDiffAt.of_le (by exact_mod_cast hj)) hζ
  refine ⟨mul_nonneg hΨR (Real.rpow_nonneg (zero_le_one.trans hM_one) _), ?_, ?_⟩
  · intro j hj x hx
    have hEq : EqOn (iteratedDerivWithin j (coreResidual C σ 4) K) (iteratedDeriv j r_pos) K :=
      fun ζ hζ => hIter_eq j (by omega) ζ hζ
    have hd : HasDerivWithinAt (iteratedDeriv j r_pos) (iteratedDeriv (j + 1) r_pos x) K x := by
      rw [iteratedDeriv_succ]
      exact (hr_pos_smooth.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < 4)) x).hasDerivAt.hasDerivWithinAt
    rw [hIter_eq (j + 1) (by omega) x hx]
    exact hd.congr hEq (hEq hx)
  · intro j hj ζ hζ
    rw [hIter_eq j (by omega) ζ hζ]
    have hr_pos_deriv : iteratedDeriv j r_pos ζ =
        C.l σ ^ j * iteratedDeriv j r_lbl (position C σ ζ) := by
      have hShift' : r_pos = fun x => (fun y => r_lbl (C.centre σ + y)) (C.l σ * x) := rfl
      rw [hShift']
      have hc : ContDiff ℝ j (fun y => r_lbl (C.centre σ + y)) :=
        (hr_smooth.of_le (by exact_mod_cast (by omega : j ≤ 4))).comp
          (contDiff_const.add contDiff_id)
      rw [congrFun (iteratedDeriv_comp_const_mul hc (C.l σ)) ζ]
      have hAdd := congrFun (iteratedDeriv_comp_const_add j r_lbl (C.centre σ)) (C.l σ * ζ)
      simpa only [Function.comp_def, position] using congrArg (C.l σ ^ j * ·) hAdd
    have hH_s : C.H σ (position C σ ζ) = C.m σ * X ζ := by
      change C.H σ (position C σ ζ) = C.m σ * (C.H σ (position C σ ζ) / C.m σ)
      rw [mul_comm, div_mul_cancel₀ _ hMass.ne']
    have hH_pos_s : 0 < C.H σ (position C σ ζ) := hH_pos _
    have hRem_j := hRem (position C σ ζ) j ⟨Nat.zero_le j, by omega⟩
    have hLab : |labelOperator j (C.H σ) r_lbl (position C σ ζ)| ≤
        ΨR * localScale Cσ ε (C.H σ (position C σ ζ)) ^ min (4 + (j : ℝ)) kappa :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans hRem_j
    have hMin_eq : min (4 + (j : ℝ)) kappa = min 4 (4 + (1 / 2 : ℝ) - (j : ℝ)) + (j : ℝ) := by
      have hj_le : j ≤ 3 := hj
      interval_cases j <;> simp [kappa, alphaStar] <;> norm_num
    have hMin_le : min (4 + (j : ℝ)) kappa ≤ (4 + 1 / 2 : ℝ) := by
      dsimp only [kappa, alphaStar]
      exact min_le_right _ _
    have hMin_nonneg : 0 ≤ min (4 + (j : ℝ)) kappa := by
      rw [hMin_eq]
      have hj_le : j ≤ 3 := hj
      interval_cases j <;> norm_num
    have hw_le : localScale Cσ ε (C.H σ (position C σ ζ)) ≤
        M_scale * neckParameter C σ := by
      have hX_le := Real.rpow_le_rpow (zero_le_one.trans (hX_core ζ hζ).1) (hX_core ζ hζ).2 hω_pos.le
      calc localScale Cσ ε (C.H σ (position C σ ζ))
          ≤ (Cσ / cLowEff) * (neckParameter C σ * X ζ ^ omega) := hEnv_neck ζ hζ
        _ ≤ (Cσ / cLowEff) * (neckParameter C σ * M_X ^ omega) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX_le hv_pos.le) (by positivity)
        _ = ((Cσ / cLowEff) * M_X ^ omega) * neckParameter C σ := by ring
        _ ≤ M_scale * neckParameter C σ := mul_le_mul_of_nonneg_right (le_max_right _ _) hv_pos.le
    have hw_nonneg : 0 ≤ localScale Cσ ε (C.H σ (position C σ ζ)) := by
      dsimp only [localScale, AppF.Lemma03.envelope]
      have hMinPos : 0 ≤ min (1 : ℝ) (C.H σ (position C σ ζ)) := le_min zero_le_one hH_pos_s.le
      exact mul_nonneg (mul_nonneg hCσ hε) (Real.rpow_nonneg hMinPos _)
    have hScale_pow : localScale Cσ ε (C.H σ (position C σ ζ)) ^ min (4 + (j : ℝ)) kappa ≤
        M_scale ^ (4 + 1 / 2 : ℝ) *
          neckParameter C σ ^ (min 4 (4 + (1 / 2 : ℝ) - (j : ℝ)) + (j : ℝ)) := by
      have h1 := Real.rpow_le_rpow hw_nonneg hw_le hMin_nonneg
      rw [Real.mul_rpow (zero_le_one.trans hM_one) hv_pos.le, hMin_eq] at h1
      rw [hMin_eq]
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hM_one (hMin_eq ▸ hMin_le))
        (Real.rpow_nonneg hv_pos.le _))
    have hPre : C.l σ ^ j / C.H σ (position C σ ζ) ^ (3 * j) ≤ (neckParameter C σ ^ j)⁻¹ := by
      rw [hH_s, mul_pow]
      dsimp only [neckParameter]
      rw [div_pow, inv_div]
      have hXpow : 1 ≤ X ζ ^ (3 * j) := one_le_pow₀ (hX_core ζ hζ).1
      have hm3j : (C.m σ ^ 3) ^ j = C.m σ ^ (3 * j) := (pow_mul (C.m σ) 3 j).symm
      rw [← hm3j]
      calc C.l σ ^ j / ((C.m σ ^ 3) ^ j * X ζ ^ (3 * j))
          ≤ C.l σ ^ j / ((C.m σ ^ 3) ^ j * 1) := by
            apply div_le_div_of_nonneg_left (pow_nonneg hScale.le j)
              (mul_pos (pow_pos (pow_pos hMass 3) j) zero_lt_one)
            exact mul_le_mul_of_nonneg_left hXpow (pow_nonneg (pow_pos hMass 3).le j)
        _ = C.l σ ^ j / (C.m σ ^ 3) ^ j := by rw [mul_one]
    have hDeriv_eq : iteratedDeriv j r_pos ζ =
        (C.l σ ^ j / C.H σ (position C σ ζ) ^ (3 * j)) *
          labelOperator j (C.H σ) r_lbl (position C σ ζ) := by
      rw [hr_pos_deriv, labelOperator]
      field_simp [hH_pos_s.ne']
    rw [hDeriv_eq, abs_mul, abs_of_pos (div_pos (pow_pos hScale j) (pow_pos hH_pos_s (3 * j))),
      min_eq_right hNeckLe]
    calc (C.l σ ^ j / C.H σ (position C σ ζ) ^ (3 * j)) *
          |labelOperator j (C.H σ) r_lbl (position C σ ζ)|
        ≤ (neckParameter C σ ^ j)⁻¹ *
            (ΨR * localScale Cσ ε (C.H σ (position C σ ζ)) ^ min (4 + (j : ℝ)) kappa) :=
          mul_le_mul hPre hLab (abs_nonneg _) (inv_nonneg.mpr (pow_nonneg hv_pos.le j))
      _ ≤ (neckParameter C σ ^ j)⁻¹ *
            (ΨR * (M_scale ^ (4 + 1 / 2 : ℝ) *
              neckParameter C σ ^ (min 4 (4 + (1 / 2 : ℝ) - (j : ℝ)) + (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hScale_pow hΨR)
            (inv_nonneg.mpr (pow_nonneg hv_pos.le j))
      _ = B_rem * (neckParameter C σ ^ min 4 (4 + (1 / 2 : ℝ) - (j : ℝ)) *
            (neckParameter C σ ^ (j : ℝ) * (neckParameter C σ ^ j)⁻¹)) := by
          rw [Real.rpow_add hv_pos]
          dsimp only [B_rem]
          ring
      _ = B_rem * neckParameter C σ ^ min 4 (4 + (1 / 2 : ℝ) - (j : ℝ)) := by
          rw [Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero j hv_pos.ne'), mul_one]

end DropFormation.Manuscript.S08.Prop01Conversion
