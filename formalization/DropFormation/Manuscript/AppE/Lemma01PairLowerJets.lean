import DropFormation.Manuscript.AppE.Lemma01Material
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lower material differences in Appendix E

Differentiating the fourth-jet remainder raises its weight to five. The
pure part uses only the first four height jets. Each other term is linear
in the closure and its derivatives through order four.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairLowerJets

open Lemma01Material Set

section Algebra

variable {A : Type*} [CommRing A]

private theorem derivationOfNat (D : Derivation ℤ A A) (n : ℕ) [n.AtLeastTwo] :
    D (ofNat(n) : A) = 0 := by
  simpa only [Nat.cast_ofNat] using D.map_natCast (ofNat(n) : ℕ)

attribute [local simp] derivationOfNat

private def tensionCoeff (r a b c d : A) : A :=
  -24 * (1 + r) * a ^ 5 + (96 + 48 * r) * a ^ 3 * b -
    (86 + 10 * r) * a * b ^ 2 - (28 + 20 * r) * a ^ 2 * c + 40 * b * c + 20 * a * d

private def closureCoeff₀ (r a b c d : A) : A :=
  12 * r * a ^ 5 - (20 + 28 * r) * a ^ 3 * b + (40 + 8 * r) * a * b ^ 2 +
    14 * r * a ^ 2 * c - 30 * b * c - 14 * a * d

private def closureCoeff₁ (r a b c d : A) : A :=
  -(12 + 16 * r) * a ^ 4 + (50 + 26 * r) * a ^ 2 * b -
    (18 + 11 * r) * a * c - 34 * b ^ 2 + 11 * d

private def closureCoeff₂ (r a b c : A) : A :=
  (16 + r) * a ^ 3 - (24 + 4 * r) * a * b + 15 * c

private def closureCoeff₃ (r a : A) : A := (4 * r - 1) * a ^ 2

private def closureCoeff₄ (a : A) : A := -4 * a

/-- The weight-five polynomial for `D P - r * a₁ * P`. The cases `r = 0`
and `r = 1` give `D P` and the numerator of `D (P/H)`, respectively. -/
def remainderDerivative (r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ : A) : A :=
  θ * tensionCoeff r a₁ a₂ a₃ a₄ + (1 + e) * closureCoeff₀ r a₁ a₂ a₃ a₄ +
    e₁ * closureCoeff₁ r a₁ a₂ a₃ a₄ + e₂ * closureCoeff₂ r a₁ a₂ a₃ +
    e₃ * closureCoeff₃ r a₁ + e₄ * closureCoeff₄ a₁

theorem remainderDerivative_eq (D : Derivation ℤ A A) (r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ : A)
    (hθ : D θ = -θ * a₁) (he : D e = e₁) (he₁ : D e₁ = e₂) (he₂ : D e₂ = e₃)
    (he₃ : D e₃ = e₄) (ha₁ : D a₁ = a₂) (ha₂ : D a₂ = a₁ * a₂ + a₃)
    (ha₃ : D a₃ = 2 * a₁ * a₃ + a₄) :
    D (remainder θ e e₁ e₂ e₃ a₁ a₂ a₃) - r * a₁ * remainder θ e e₁ e₂ e₃ a₁ a₂ a₃ =
      remainderDerivative r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ := by
  simp [remainder, remainderDerivative, tensionCoeff, closureCoeff₀, closureCoeff₁,
    closureCoeff₂, closureCoeff₃, closureCoeff₄, map_sub, hθ, he, he₁, he₂, he₃, ha₁, ha₂, ha₃]
  ring

theorem remainderDerivative_weight (s r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ : A) :
    remainderDerivative r θ e (s * e₁) (s ^ 2 * e₂) (s ^ 3 * e₃) (s ^ 4 * e₄)
      (s * a₁) (s ^ 2 * a₂) (s ^ 3 * a₃) (s ^ 4 * a₄) =
      s ^ 5 * remainderDerivative r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ := by
  unfold remainderDerivative tensionCoeff closureCoeff₀ closureCoeff₁ closureCoeff₂ closureCoeff₃ closureCoeff₄
  ring

/-- The derivative of the leading reaction coefficient divided by `H` uses
the same pure and closure terms, with one spatial weight. -/
theorem weighted_reactionDerivative (D : Derivation ℤ A A) (θ e e₁ a₁ : A)
    (hθ : D θ = -θ * a₁) (he : D e = e₁) :
    D (11 - 10 * θ + 11 * e) - a₁ * (11 - 10 * θ + 11 * e) =
      (20 * θ - 11) * a₁ + 11 * (e₁ - e * a₁) := by
  simp [map_sub, hθ, he]
  ring

end Algebra

private noncomputable def coefficientSize (r a₁ a₂ a₃ a₄ : ℝ) : ℝ :=
  |tensionCoeff r a₁ a₂ a₃ a₄| + |closureCoeff₀ r a₁ a₂ a₃ a₄| +
    |closureCoeff₁ r a₁ a₂ a₃ a₄| + |closureCoeff₂ r a₁ a₂ a₃| +
    |closureCoeff₃ r a₁| + |closureCoeff₄ a₁|

private theorem exists_coefficientSize_bound {U : ℝ} (hU : 1 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r a₁ a₂ a₃ a₄ : ℝ,
      |r| ≤ 1 → |a₁| ≤ U → |a₂| ≤ U → |a₃| ≤ U → |a₄| ≤ U →
      coefficientSize r a₁ a₂ a₃ a₄ ≤ C := by
  let K : Set (Fin 5 → ℝ) := Set.pi univ (fun _ => Icc (-U) U)
  let size : (Fin 5 → ℝ) → ℝ := fun a => coefficientSize (a 0) (a 1) (a 2) (a 3) (a 4)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hSize : Continuous size := by
    unfold size coefficientSize tensionCoeff closureCoeff₀ closureCoeff₁ closureCoeff₂ closureCoeff₃ closureCoeff₄
    fun_prop
  obtain ⟨B, hB⟩ := hK.bddAbove_image hSize.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro r a₁ a₂ a₃ a₄ hr ha₁ ha₂ ha₃ ha₄
  let w : Fin 5 → ℝ := ![r, a₁, a₂, a₃, a₄]
  have hw : w ∈ K := by
    intro j _
    apply abs_le.mp
    fin_cases j <;> simp [w, hr.trans hU, ha₁, ha₂, ha₃, ha₄]
  have hEval : size w = coefficientSize r a₁ a₂ a₃ a₄ := by simp [size, w]
  have h := hB (mem_image_of_mem size hw)
  rw [hEval] at h
  exact h.trans (le_max_left _ _)

private theorem abs_add_five_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  calc
    _ ≤ |a + b + c + d| + |e| := abs_add_le _ _
    _ ≤ |a + b + c| + |d| + |e| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |a + b| + |c| + |d| + |e| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl

private theorem normalized_estimates (r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ C E : ℝ)
    (h : coefficientSize r a₁ a₂ a₃ a₄ ≤ C) (hE : 0 ≤ E)
    (he : |e| ≤ E) (he₁ : |e₁| ≤ E) (he₂ : |e₂| ≤ E) (he₃ : |e₃| ≤ E) (he₄ : |e₄| ≤ E) :
    |remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄| ≤ C * (1 + |θ|) ∧
    |remainderDerivative r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ -
      remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄| ≤ C * E := by
  let t := tensionCoeff r a₁ a₂ a₃ a₄
  let p₀ := closureCoeff₀ r a₁ a₂ a₃ a₄
  let p₁ := closureCoeff₁ r a₁ a₂ a₃ a₄
  let p₂ := closureCoeff₂ r a₁ a₂ a₃
  let p₃ := closureCoeff₃ r a₁
  let p₄ := closureCoeff₄ a₁
  change |t| + |p₀| + |p₁| + |p₂| + |p₃| + |p₄| ≤ C at h
  have hT : |t| ≤ C := by
    linarith only [h, abs_nonneg p₀, abs_nonneg p₁, abs_nonneg p₂, abs_nonneg p₃, abs_nonneg p₄]
  have hP : |p₀| ≤ C := by
    linarith only [h, abs_nonneg t, abs_nonneg p₁, abs_nonneg p₂, abs_nonneg p₃, abs_nonneg p₄]
  have hClosure : |p₀| + |p₁| + |p₂| + |p₃| + |p₄| ≤ C := by
    linarith only [h, abs_nonneg t]
  have hPure : remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄ = θ * t + p₀ := by
    simp [remainderDerivative, t, p₀]
  refine ⟨?_, ?_⟩
  · rw [hPure]
    calc
      _ ≤ |θ| * |t| + |p₀| := by simpa only [abs_mul] using abs_add_le (θ * t) p₀
      _ ≤ |θ| * C + C := add_le_add (mul_le_mul_of_nonneg_left hT (abs_nonneg θ)) hP
      _ = _ := by ring
  · have hDiff : remainderDerivative r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ -
        remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄ =
        e * p₀ + e₁ * p₁ + e₂ * p₂ + e₃ * p₃ + e₄ * p₄ := by
      rw [hPure]
      change θ * t + (1 + e) * p₀ + e₁ * p₁ + e₂ * p₂ + e₃ * p₃ + e₄ * p₄ -
        (θ * t + p₀) = _
      ring
    rw [hDiff]
    calc
      _ ≤ |e| * |p₀| + |e₁| * |p₁| + |e₂| * |p₂| + |e₃| * |p₃| + |e₄| * |p₄| := by
        simpa only [abs_mul] using abs_add_five_le (e * p₀) (e₁ * p₁) (e₂ * p₂) (e₃ * p₃) (e₄ * p₄)
      _ ≤ E * |p₀| + E * |p₁| + E * |p₂| + E * |p₃| + E * |p₄| :=
        add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right he (abs_nonneg p₀))
          (mul_le_mul_of_nonneg_right he₁ (abs_nonneg p₁)))
          (mul_le_mul_of_nonneg_right he₂ (abs_nonneg p₂)))
          (mul_le_mul_of_nonneg_right he₃ (abs_nonneg p₃)))
          (mul_le_mul_of_nonneg_right he₄ (abs_nonneg p₄))
      _ = (|p₀| + |p₁| + |p₂| + |p₃| + |p₄|) * E := by ring
      _ ≤ C * E := mul_le_mul_of_nonneg_right hClosure hE

private theorem abs_div_pow_le {x b U : ℝ} (hb : 0 < b) (j : ℕ) (h : |x| ≤ U * b ^ j) :
    |x / b ^ j| ≤ U := by
  rw [abs_div, abs_of_pos (pow_pos hb j)]
  exact (div_le_iff₀ (pow_pos hb j)).mpr h

/-- The pure and closure contributions are controlled separately. The
constant depends only on a common bound for the first four normalized jets. -/
theorem exists_remainderDerivative_bounds {U : ℝ} (hU : 1 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ E : ℝ},
      0 < b → |r| ≤ 1 → 0 ≤ E → |a₁| ≤ U * b → |a₂| ≤ U * b ^ 2 →
      |a₃| ≤ U * b ^ 3 → |a₄| ≤ U * b ^ 4 → |e| ≤ E → |e₁| ≤ E * b →
      |e₂| ≤ E * b ^ 2 → |e₃| ≤ E * b ^ 3 → |e₄| ≤ E * b ^ 4 →
      |remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄| ≤ C * (1 + |θ|) * b ^ 5 ∧
      |remainderDerivative r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ -
        remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄| ≤ C * E * b ^ 5 := by
  obtain ⟨C, hC, hBound⟩ := exists_coefficientSize_bound hU
  refine ⟨C, hC, ?_⟩
  intro b r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ E hb hr hE ha₁ ha₂ ha₃ ha₄ he he₁ he₂ he₃ he₄
  have hSize := hBound r (a₁ / b) (a₂ / b ^ 2) (a₃ / b ^ 3) (a₄ / b ^ 4) hr
    (by simpa only [pow_one] using abs_div_pow_le hb 1 (by simpa only [pow_one] using ha₁))
    (abs_div_pow_le hb 2 ha₂) (abs_div_pow_le hb 3 ha₃) (abs_div_pow_le hb 4 ha₄)
  obtain ⟨hPure, hClosure⟩ := normalized_estimates r θ e (e₁ / b) (e₂ / b ^ 2) (e₃ / b ^ 3)
    (e₄ / b ^ 4) (a₁ / b) (a₂ / b ^ 2) (a₃ / b ^ 3) (a₄ / b ^ 4) C E hSize hE he
    (by simpa only [pow_one] using abs_div_pow_le hb 1 (by simpa only [pow_one] using he₁))
    (abs_div_pow_le hb 2 he₂) (abs_div_pow_le hb 3 he₃) (abs_div_pow_le hb 4 he₄)
  have hScale (q q₁ q₂ q₃ q₄ : ℝ) :
      remainderDerivative r θ q q₁ q₂ q₃ q₄ a₁ a₂ a₃ a₄ = b ^ 5 *
        remainderDerivative r θ q (q₁ / b) (q₂ / b ^ 2) (q₃ / b ^ 3) (q₄ / b ^ 4)
          (a₁ / b) (a₂ / b ^ 2) (a₃ / b ^ 3) (a₄ / b ^ 4) := by
    have hCancel (k : ℕ) (v : ℝ) : b ^ k * (v / b ^ k) = v :=
      mul_div_cancel₀ _ (pow_ne_zero k hb.ne')
    have heq := remainderDerivative_weight b r θ q (q₁ / b) (q₂ / b ^ 2) (q₃ / b ^ 3)
      (q₄ / b ^ 4) (a₁ / b) (a₂ / b ^ 2) (a₃ / b ^ 3) (a₄ / b ^ 4)
    rw [mul_div_cancel₀ q₁ hb.ne', hCancel 2 q₂, hCancel 3 q₃, hCancel 4 q₄,
      mul_div_cancel₀ a₁ hb.ne', hCancel 2 a₂, hCancel 3 a₃, hCancel 4 a₄] at heq
    exact heq
  have hScalePure := hScale 0 0 0 0 0
  simp only [zero_div] at hScalePure
  have hb₅ : 0 ≤ b ^ 5 := pow_nonneg hb.le _
  constructor
  · rw [hScalePure, abs_mul, abs_of_nonneg hb₅]
    simpa only [mul_comm (b ^ 5)] using mul_le_mul_of_nonneg_left hPure hb₅
  · rw [hScale e e₁ e₂ e₃ e₄, hScalePure, ← mul_sub, abs_mul, abs_of_nonneg hb₅]
    simpa only [mul_comm (b ^ 5)] using mul_le_mul_of_nonneg_left hClosure hb₅

/-- The closure estimates through order four have a common extra factor,
bounded by the supremum of the spatial scale to power `α`. -/
theorem closure_jet_bound_of_bootstrap {b B ce α x : ℝ} {j : ℕ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hbB : b ≤ B) (hce : 0 ≤ ce)
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hj : j ≤ 4)
    (hx : |x| ≤ ce * b ^ min (2 + (j : ℝ)) (4 + α)) :
    |x| ≤ (ce * B ^ α) * b ^ j := by
  have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
  have hGrade : (j : ℝ) + α ≤ min (2 + (j : ℝ)) (4 + α) :=
    le_min (by linarith only [hα₁]) (by linarith only [hj'])
  calc
    _ ≤ ce * b ^ min (2 + (j : ℝ)) (4 + α) := hx
    _ ≤ ce * b ^ ((j : ℝ) + α) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hb hb₁ hGrade) hce
    _ = (ce * b ^ α) * b ^ j := by
      rw [Real.rpow_add hb, Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le hbB hα) hce) (pow_nonneg hb.le _)

/-- The weight-five identity for the actual derivative of the lower material
term divided by the local height in the volume label. -/
theorem hasDerivAt_remainder_div_height
    {H θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ : ℝ → ℝ} {s : ℝ}
    (hPos : 0 < H s)
    (hH : HasDerivAt H (a₁ s / H s ^ (2 : ℕ)) s)
    (hθ : HasDerivAt θ (-(θ s * a₁ s) / H s ^ (3 : ℕ)) s)
    (he : HasDerivAt e (e₁ s / H s ^ (3 : ℕ)) s)
    (he₁ : HasDerivAt e₁ (e₂ s / H s ^ (3 : ℕ)) s)
    (he₂ : HasDerivAt e₂ (e₃ s / H s ^ (3 : ℕ)) s)
    (he₃ : HasDerivAt e₃ (e₄ s / H s ^ (3 : ℕ)) s)
    (ha₁ : HasDerivAt a₁ (a₂ s / H s ^ (3 : ℕ)) s)
    (ha₂ : HasDerivAt a₂ ((a₁ s * a₂ s + a₃ s) / H s ^ (3 : ℕ)) s)
    (ha₃ : HasDerivAt a₃ ((2 * a₁ s * a₃ s + a₄ s) / H s ^ (3 : ℕ)) s) :
    HasDerivAt (fun u => remainder (θ u) (e u) (e₁ u) (e₂ u) (e₃ u) (a₁ u) (a₂ u) (a₃ u) / H u)
      (remainderDerivative 1 (θ s) (e s) (e₁ s) (e₂ s) (e₃ s) (e₄ s)
        (a₁ s) (a₂ s) (a₃ s) (a₄ s) / H s ^ (4 : ℕ)) s := by
  have hC12 := hasDerivAt_const s (12 : ℝ)
  have hC28 := hasDerivAt_const s (28 : ℝ)
  have hC14 := hasDerivAt_const s (14 : ℝ)
  have hC8 := hasDerivAt_const s (8 : ℝ)
  have hAcoef := HasDerivAt.sub (HasDerivAt.sub (hθ.const_mul 24) (he.const_mul 12)) hC12
  have hBcoef := HasDerivAt.add (HasDerivAt.add (hθ.const_mul (-48)) (he.const_mul 28)) hC28
  have hCcoef := HasDerivAt.sub (HasDerivAt.sub (hθ.const_mul 20) (he.const_mul 14)) hC14
  have hDcoef := HasDerivAt.sub (HasDerivAt.sub (hθ.const_mul 10) (he.const_mul 8)) hC8
  have hA := HasDerivAt.mul hAcoef (ha₁.fun_pow 4)
  have hB := HasDerivAt.mul hBcoef (HasDerivAt.mul (ha₁.fun_pow 2) ha₂)
  have hC := HasDerivAt.mul hCcoef (HasDerivAt.mul ha₁ ha₃)
  have hD := HasDerivAt.mul hDcoef (ha₂.fun_pow 2)
  have hE₁coef := HasDerivAt.add (HasDerivAt.sub ((ha₁.fun_pow 3).const_mul 16)
    ((HasDerivAt.mul ha₁ ha₂).const_mul 26)) (ha₃.const_mul 11)
  have hE₂coef := HasDerivAt.add (HasDerivAt.neg (ha₁.fun_pow 2)) (ha₂.const_mul 4)
  have hE₁ := HasDerivAt.mul he₁ hE₁coef
  have hE₂ := HasDerivAt.mul he₂ hE₂coef
  have hE₃ := HasDerivAt.mul (he₃.const_mul 4) ha₁
  have hPure := HasDerivAt.add (HasDerivAt.add (HasDerivAt.add hA hB) hC) hD
  have hTotal := HasDerivAt.sub (HasDerivAt.add (HasDerivAt.add hPure hE₁) hE₂) hE₃
  refine ((HasDerivAt.fun_div hTotal hH hPos.ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => ?_)).congr_deriv ?_
  · apply congrArg (fun v : ℝ => v / H u)
    simp only [remainder, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
    ring
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
    norm_num [remainderDerivative, tensionCoeff, closureCoeff₀, closureCoeff₁,
      closureCoeff₂, closureCoeff₃, closureCoeff₄]
    field_simp [hPos.ne']
    ring

/-- The leading material reaction divided by the local height has the
one-weight derivative used for the second-label coefficient difference. -/
theorem hasDerivAt_reaction_div_height {H θ e e₁ a₁ : ℝ → ℝ} {s : ℝ}
    (hPos : 0 < H s) (hH : HasDerivAt H (a₁ s / H s ^ (2 : ℕ)) s)
    (hθ : HasDerivAt θ (-(θ s * a₁ s) / H s ^ (3 : ℕ)) s)
    (he : HasDerivAt e (e₁ s / H s ^ (3 : ℕ)) s) :
    HasDerivAt (fun u => (11 - 10 * θ u + 11 * e u) / H u)
      (((20 * θ s - 11) * a₁ s + 11 * (e₁ s - e s * a₁ s)) / H s ^ (4 : ℕ)) s := by
  have hC11 := hasDerivAt_const s (11 : ℝ)
  have hReact := HasDerivAt.add (HasDerivAt.sub hC11 (hθ.const_mul 10)) (he.const_mul 11)
  refine (HasDerivAt.fun_div hReact hH hPos.ne').congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  field_simp [hPos.ne']
  ring

/-- The pure reaction coefficient uses only the bound on the first jet.
The closure contribution carries the additional small factor `E`. -/
theorem abs_reactionDerivative_num_le {θ e e₁ a₁ U E b : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (hE : 0 ≤ E)
    (ha₁ : |a₁| ≤ U * b) (he : |e| ≤ E) (he₁ : |e₁| ≤ E * b) :
    |(20 * θ - 11) * a₁ + 11 * (e₁ - e * a₁)| ≤
      (19 * U + 11 * (1 + U) * E) * b := by
  have hT : |20 * θ - 11| ≤ 19 := abs_le.mpr
    ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩
  have hClosure : |e₁ - e * a₁| ≤ E * b + E * (U * b) := by
    refine (abs_sub _ _).trans (add_le_add he₁ ?_)
    rw [abs_mul]
    exact mul_le_mul he ha₁ (abs_nonneg _) hE
  calc
    _ ≤ |20 * θ - 11| * |a₁| + 11 * |e₁ - e * a₁| := by
      simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 11 by norm_num)] using
        abs_add_le ((20 * θ - 11) * a₁) (11 * (e₁ - e * a₁))
    _ ≤ 19 * (U * b) + 11 * (E * b + E * (U * b)) :=
      add_le_add (mul_le_mul hT ha₁ (abs_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_left hClosure (by norm_num))
    _ = _ := by ring

end DropFormation.Manuscript.AppE.Lemma01PairLowerJets
