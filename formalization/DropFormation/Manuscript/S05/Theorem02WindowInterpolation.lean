import DropFormation.Manuscript.AppC.Lemma05PhysicalInterpolation
import DropFormation.Manuscript.S05.Theorem02FirstContact
import DropFormation.Manuscript.S05.Theorem02TaylorCutoff
import DropFormation.Manuscript.S05.Theorem02TaylorRemainder

/-!
# Intermediate derivatives on moving windows

Taylor subtraction preserves orders five through ten. Applying the fixed
cutoff on a radius-two interval gives the two global interpolation
inputs. The resulting unit-chart estimate supplies the intermediate
orders in the first-contact argument.
-/

open Set
open scoped BigOperators ContDiff

namespace DropFormation.Manuscript.S05.Theorem02WindowInterpolation

open Theorem02FirstContact Theorem02HolderNorm Theorem02InductionQuantity
open Theorem02TaylorCutoff Theorem02TaylorRemainder Theorem02WindowHypotheses

private abbrev DoubleChart := Icc (-2 : ℝ) 2

/-- The localized interpolation estimate on a unit chart, with the
truncated order-four input and the recentered higher-order input. -/
theorem exists_unitChart_interpolation {α A : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hA : 0 ≤ A) :
    ∃ C > (0 : ℝ), ∀ {b : ℝ → ℝ} {ε B : ℝ}, ContDiff ℝ 10 b → 0 < ε → 0 ≤ B →
      (∀ x ∈ DoubleChart, ∀ y ∈ DoubleChart, |x - y| ≤ 1 →
        |iteratedDeriv 4 b x - iteratedDeriv 4 b y| ≤ ε ^ (4 + α) * |x - y| ^ α) →
      (∀ j : ℕ, 5 ≤ j → j ≤ 10 →
        (∀ x ∈ DoubleChart, |iteratedDeriv j b x| ≤ (2 : ℝ) ^ (12 : ℕ) *
          (B * (A * ε) ^ (4 + α))) ∧
        (∀ x ∈ DoubleChart, ∀ y ∈ DoubleChart,
          |iteratedDeriv j b x - iteratedDeriv j b y| ≤ ((2 : ℝ) ^ (12 : ℕ) *
            (B * (A * ε) ^ (4 + α))) * |x - y| ^ (α / 2))) →
      ∀ j : ℕ, 5 ≤ j → j ≤ 9 →
        let D := C * ε ^ (4 + α) * (1 + B) ^ (((j : ℝ) - 4) / 6)
        holderNorm (α / 2) (iteratedDeriv j b) ≤ D ∧
        (∀ x ∈ UnitChart, |iteratedDeriv j b x| ≤ D) ∧
        (∀ x ∈ UnitChart, ∀ y ∈ UnitChart,
          |iteratedDeriv j b x - iteratedDeriv j b y| ≤ D * |x - y| ^ (α / 2)) := by
  let σ := α / 2
  have hσ : 0 < σ := by dsimp only [σ]; linarith only [hα]
  have hσ₁ : σ < 1 := by dsimp only [σ]; linarith only [hα₁]
  let k (i : Fin 5) := i.val + 1
  have hk₀ (i : Fin 5) : 1 ≤ k i := by dsimp only [k]; omega
  have hk₁ (i : Fin 5) : k i ≤ 5 := by
    have := i.isLt
    dsimp only [k]
    omega
  choose C hC hInterpolation using fun i : Fin 5 =>
    AppC.Lemma05PhysicalInterpolation.exists_physical_holder_interpolation hσ hσ₁ (hk₀ i) (hk₁ i)
  obtain ⟨C₄, hC₄, hCut₄⟩ := exists_localization_bound hσ.le hσ₁.le 4
  obtain ⟨C₁₀, hC₁₀, hCut₁₀⟩ := exists_localization_bound hσ.le hσ₁.le 10
  let C₀ := ∑ i : Fin 5, C i
  have hC₀ (i : Fin 5) : C i ≤ C₀ :=
    Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)
  have hC₀pos : 0 < C₀ := (hC 0).trans_le (hC₀ 0)
  let A₀ := 128 + (2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α)
  have hA₀ : 0 < A₀ := by positivity
  have hA₀small : 128 ≤ A₀ :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.rpow_nonneg hA _))
  let K₀ := max (C₄ * 128) (C₁₀ * A₀)
  have hK₀ : 0 < K₀ := (mul_pos hC₄ (by norm_num)).trans_le (le_max_left _ _)
  refine ⟨2 * C₀ * K₀, by positivity, ?_⟩
  intro b ε B hb hε hB hFour hHigh j hj₅ hj₉
  let E := ε ^ (4 + α)
  let R := taylorRemainder b
  let f := localizedRemainder R
  let H := K₀ * E
  have hE : 0 < E := Real.rpow_pos_of_pos hε _
  have hH : 0 < H := mul_pos hK₀ hE
  have hOneB : 0 < 1 + B := by linarith only [hB]
  have hR := contDiff_taylorRemainder hb
  have hf := contDiff_localizedRemainder hR
  have hLow := bounds_taylorRemainder hb hα hα₁ hE.le hFour
  have hLowCap : C₄ * (128 * E) ≤ H := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le
  have hHighCap : (2 : ℝ) ^ (12 : ℕ) * (B * (A * ε) ^ (4 + α)) ≤ A₀ * E * (1 + B) := by
    rw [Real.mul_rpow hA hε.le]
    dsimp only [A₀]
    have hAPow : 0 ≤ A ^ (4 + α) := Real.rpow_nonneg hA _
    calc
      _ = ((2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α)) * E * B := by dsimp only [E]; ring
      _ ≤ ((2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α)) * E * (1 + B) :=
        mul_le_mul_of_nonneg_left (by linarith only [])
          (mul_nonneg (mul_nonneg (by norm_num) hAPow) hE.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hE.le) hOneB.le
  have hRHigher (i : ℕ) (hi : i ≤ 10) :
      (∀ x ∈ DoubleChart, |iteratedDeriv i R x| ≤ A₀ * E * (1 + B)) ∧
      (∀ x ∈ DoubleChart, ∀ y ∈ DoubleChart,
        |iteratedDeriv i R x - iteratedDeriv i R y| ≤ (A₀ * E * (1 + B)) * |x - y| ^ σ) := by
    by_cases hi₄ : i ≤ 4
    · have hCap : 128 * E ≤ A₀ * E * (1 + B) :=
        (mul_le_mul_of_nonneg_right hA₀small hE.le).trans
          (le_mul_of_one_le_right (mul_nonneg hA₀.le hE.le) (by linarith only [hB]))
      exact ⟨fun x hx => ((hLow i hi₄).1 x hx).trans hCap,
        fun x hx y hy => ((hLow i hi₄).2 x hx y hy).trans
          (mul_le_mul_of_nonneg_right hCap (Real.rpow_nonneg (abs_nonneg _) _))⟩
    · obtain ⟨hAbs, hInc⟩ := hHigh i (by omega) hi
      have hEq := iteratedDeriv_taylorRemainder_of_four_lt hb (by omega : 4 < i) hi
      exact ⟨fun x hx => (by dsimp only [R]; rw [hEq x]; exact hAbs x hx :
          |iteratedDeriv i R x| ≤ (2 : ℝ) ^ (12 : ℕ) * (B * (A * ε) ^ (4 + α))).trans hHighCap,
        fun x hx y hy => (by dsimp only [R]; rw [hEq x, hEq y]; exact hInc x hx y hy :
          |iteratedDeriv i R x - iteratedDeriv i R y| ≤ ((2 : ℝ) ^ (12 : ℕ) *
            (B * (A * ε) ^ (4 + α))) * |x - y| ^ σ).trans
          (mul_le_mul_of_nonneg_right hHighCap (Real.rpow_nonneg (abs_nonneg _) _))⟩
  have hHighCutCap : C₁₀ * (A₀ * E * (1 + B)) ≤ H * (1 + B) := by
    calc
      _ = ((C₁₀ * A₀) * E) * (1 + B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hE.le) hOneB.le
  have hCutLow := hCut₄ (r := R) (D := 128 * E) (hR.of_le (by norm_num))
    (by positivity) (fun i hi => (hLow i hi).1) (fun i hi => (hLow i hi).2)
  have hCutHigh := hCut₁₀ (r := R) (D := A₀ * E * (1 + B)) hR
    (by positivity) (fun i hi => (hRHigher i hi).1) (fun i hi => (hRHigher i hi).2)
  have hBound₄ (x : ℝ) : |f x| ≤ H := by
    simpa only [iteratedDeriv_zero] using ((hCutLow 0 (by omega)).1 x).trans hLowCap
  have hBound₁₀ (x : ℝ) : |f x| ≤ H * (1 + B) := by
    simpa only [iteratedDeriv_zero] using ((hCutHigh 0 (by omega)).1 x).trans hHighCutCap
  have hInc₄ (x y : ℝ) :
      |iteratedDeriv 4 f x - iteratedDeriv 4 f y| ≤ H * |x - y| ^ σ :=
    ((hCutLow 4 le_rfl).2 x y).trans
      (mul_le_mul_of_nonneg_right hLowCap (Real.rpow_nonneg (abs_nonneg _) _))
  have hInc₁₀ (x y : ℝ) :
      |iteratedDeriv 10 f x - iteratedDeriv 10 f y| ≤ (H * (1 + B)) * |x - y| ^ σ :=
    ((hCutHigh 10 le_rfl).2 x y).trans
      (mul_le_mul_of_nonneg_right hHighCutCap (Real.rpow_nonneg (abs_nonneg _) _))
  let i : Fin 5 := ⟨j - 5, by omega⟩
  have hk : 4 + k i = j := by dsimp only [k, i]; omega
  let θ : ℝ := ((j : ℝ) - 4) / 6
  have hθ : (k i : ℝ) / 6 = θ := by
    have hk' : k i + 4 = j := by omega
    have hc : (k i : ℝ) + 4 = (j : ℝ) := by exact_mod_cast hk'
    dsimp only [θ]
    linarith only [hc]
  have hGeometry : H ^ (1 - θ) * (H * (1 + B)) ^ θ = H * (1 + B) ^ θ := by
    rw [Real.mul_rpow hH.le hOneB.le, ← mul_assoc, ← Real.rpow_add hH,
      sub_add_cancel, Real.rpow_one]
  have hDyadic := hInterpolation i hf hH.le (mul_nonneg hH.le hOneB.le)
    hBound₄ hBound₁₀ hInc₄ hInc₁₀
  rw [hk, hθ, hGeometry] at hDyadic
  let D := C₀ * H * (1 + B) ^ θ
  have hD : 0 ≤ D := by positivity
  have hD' : C i * (H * (1 + B) ^ θ) ≤ D := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hC₀ i) hH.le) (Real.rpow_nonneg hOneB.le _)
  have hEq (x : ℝ) (hx : x ∈ UnitChart) :
      iteratedDeriv j (localizedRemainder (taylorRemainder b)) x = iteratedDeriv j b x := by
    rw [iteratedDeriv_localizedRemainder_eq R j hx]
    exact iteratedDeriv_taylorRemainder_of_four_lt hb (by omega) (by omega) x
  have hValue (x : ℝ) (hx : x ∈ UnitChart) : |iteratedDeriv j b x| ≤ D :=
    (by simpa only [hEq x hx] using hDyadic.1 j le_rfl x :
      |iteratedDeriv j b x| ≤ C i * (H * (1 + B) ^ θ)).trans hD'
  have hIncrement (x : ℝ) (hx : x ∈ UnitChart) (y : ℝ) (hy : y ∈ UnitChart) :
      |iteratedDeriv j b x - iteratedDeriv j b y| ≤ D * |x - y| ^ σ :=
    (by simpa only [hEq x hx, hEq y hy] using hDyadic.2 x y :
      |iteratedDeriv j b x - iteratedDeriv j b y| ≤
        C i * (H * (1 + B) ^ θ) * |x - y| ^ σ).trans
      (mul_le_mul_of_nonneg_right hD' (Real.rpow_nonneg (abs_nonneg _) _))
  have hNorm := holderNorm_le_of_bounds (σ := σ) hD hValue hIncrement
  have hD'' : 2 * D = (2 * C₀ * K₀) * ε ^ (4 + α) * (1 + B) ^ (((j : ℝ) - 4) / 6) := by
    dsimp only [D, H, E, θ]
    ring
  rw [← hD'']
  have hDouble : D ≤ 2 * D := by linarith only [hD]
  exact ⟨hNorm, fun x hx => (hValue x hx).trans hDouble,
    fun x hx y hy => (hIncrement x hx y hy).trans
      (mul_le_mul_of_nonneg_right hDouble (Real.rpow_nonneg (abs_nonneg _) _))⟩

/-- Unit-chart interpolation and pair covering on the inner half of a
moving-window slice. -/
theorem exists_innerWindow_interpolation {α A : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hA : 0 ≤ A) :
    ∃ C > (0 : ℝ), ∀ {b : ℝ → ℝ} {M ε B : ℝ}, 4 ≤ M → ContDiff ℝ 10 b →
      0 < ε → 0 ≤ B →
      (∀ x ∈ Icc (-M) M, ∀ y ∈ Icc (-M) M, |x - y| ≤ 1 →
        |iteratedDeriv 4 b x - iteratedDeriv 4 b y| ≤ ε ^ (4 + α) * |x - y| ^ α) →
      (∀ j : ℕ, 5 ≤ j → j ≤ 10 →
        (∀ x ∈ Icc (-M) M, |iteratedDeriv j b x| ≤ (2 : ℝ) ^ (12 : ℕ) *
          (B * (A * ε) ^ (4 + α))) ∧
        (∀ x ∈ Icc (-M) M, ∀ y ∈ Icc (-M) M,
          |iteratedDeriv j b x - iteratedDeriv j b y| ≤ ((2 : ℝ) ^ (12 : ℕ) *
            (B * (A * ε) ^ (4 + α))) * |x - y| ^ (α / 2))) →
      ∀ j : ℕ, 5 ≤ j → j ≤ 9 →
        let D := C * ε ^ (4 + α) * (1 + B) ^ (((j : ℝ) - 4) / 6)
        (∀ x ∈ Icc (-M / 2) (M / 2), |iteratedDeriv j b x| ≤ D) ∧
        (∀ x ∈ Icc (-M / 2) (M / 2), ∀ y ∈ Icc (-M / 2) (M / 2),
          |iteratedDeriv j b x - iteratedDeriv j b y| ≤ D * |x - y| ^ (α / 2)) := by
  obtain ⟨C, hC, hUnit⟩ := exists_unitChart_interpolation hα hα₁ hA
  refine ⟨2 * C, mul_pos zero_lt_two hC, ?_⟩
  intro b M ε B hM hb hε hB hFour hHigh j hj₅ hj₉
  let D := C * ε ^ (4 + α) * (1 + B) ^ (((j : ℝ) - 4) / 6)
  have hD : 0 ≤ D := by positivity
  have hChart (x : ℝ) (hx : x ∈ Icc (-M / 2) (M / 2)) :
      (∀ s ∈ UnitChart, |iteratedDeriv j b (x + s)| ≤ D) ∧
      (∀ s ∈ UnitChart, ∀ t ∈ UnitChart,
        |iteratedDeriv j b (x + s) - iteratedDeriv j b (x + t)| ≤ D * |s - t| ^ (α / 2)) := by
    let bx (s : ℝ) := b (x + s)
    have hbₓ : ContDiff ℝ 10 bx := hb.comp (contDiff_const.add contDiff_id)
    have hEq (i : ℕ) (s : ℝ) : iteratedDeriv i bx s = iteratedDeriv i b (x + s) :=
      congrFun (iteratedDeriv_comp_const_add i b x) s
    have hMem (s : ℝ) (hs : s ∈ DoubleChart) : x + s ∈ Icc (-M) M :=
      ⟨by linarith only [hx.1, hs.1, hM], by linarith only [hx.2, hs.2, hM]⟩
    have hFourₓ (s : ℝ) (hs : s ∈ DoubleChart) (t : ℝ) (ht : t ∈ DoubleChart)
        (hDist : |s - t| ≤ 1) :
        |iteratedDeriv 4 bx s - iteratedDeriv 4 bx t| ≤ ε ^ (4 + α) * |s - t| ^ α := by
      rw [hEq, hEq]
      simpa only [add_sub_add_left_eq_sub] using
        hFour (x + s) (hMem s hs) (x + t) (hMem t ht)
          (by simpa only [add_sub_add_left_eq_sub] using hDist)
    have hHighₓ (i : ℕ) (hi₅ : 5 ≤ i) (hi₁₀ : i ≤ 10) :
        (∀ s ∈ DoubleChart, |iteratedDeriv i bx s| ≤ (2 : ℝ) ^ (12 : ℕ) *
          (B * (A * ε) ^ (4 + α))) ∧
        (∀ s ∈ DoubleChart, ∀ t ∈ DoubleChart,
          |iteratedDeriv i bx s - iteratedDeriv i bx t| ≤ ((2 : ℝ) ^ (12 : ℕ) *
            (B * (A * ε) ^ (4 + α))) * |s - t| ^ (α / 2)) := by
      obtain ⟨hVal, hIncr⟩ := hHigh i hi₅ hi₁₀
      exact ⟨fun s hs => by simpa only [hEq] using hVal _ (hMem s hs),
        fun s hs t ht => by
          simpa only [hEq, add_sub_add_left_eq_sub] using
            hIncr (x + s) (hMem s hs) (x + t) (hMem t ht)⟩
    have hc := (hUnit hbₓ hε hB hFourₓ hHighₓ j hj₅ hj₉).2
    simpa only [hEq] using hc
  have hZero : (0 : ℝ) ∈ UnitChart := by norm_num [UnitChart]
  have hSup (x : ℝ) (hx : x ∈ Icc (-M / 2) (M / 2)) : |iteratedDeriv j b x| ≤ D := by
    simpa only [add_zero] using (hChart x hx).1 0 hZero
  have hFactor : (2 * C) * ε ^ (4 + α) * (1 + B) ^ (((j : ℝ) - 4) / 6) = 2 * D := by
    dsimp only [D]
    ring
  rw [hFactor]
  have hDouble : D ≤ 2 * D := by linarith only [hD]
  refine ⟨fun x hx => (hSup x hx).trans hDouble, ?_⟩
  intro x hx y hy
  by_cases hNear : |x - y| ≤ 1
  · have hy' : y - x ∈ UnitChart := abs_le.mp (by simpa only [abs_sub_comm] using hNear)
    have hDiff := (hChart x hx).2 0 hZero (y - x) hy'
    rw [add_zero, show x + (y - x) = y by ring,
      show 0 - (y - x) = x - y by ring] at hDiff
    exact hDiff.trans (mul_le_mul_of_nonneg_right hDouble (Real.rpow_nonneg (abs_nonneg _) _))
  · have hFar : 1 ≤ |x - y| ^ (α / 2) :=
      Real.one_le_rpow (lt_of_not_ge hNear).le (by linarith only [hα])
    calc
      _ ≤ |iteratedDeriv j b x| + |iteratedDeriv j b y| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (iteratedDeriv j b x) (iteratedDeriv j b y)
      _ ≤ 2 * D := (add_le_add (hSup x hx) (hSup y hy)).trans_eq (by ring)
      _ ≤ (2 * D) * |x - y| ^ (α / 2) := le_mul_of_one_le_right (by positivity) hFar

/-- The inner-slice estimate for the actual normalized characteristic
window of a periodic Stokes graph. -/
theorem exists_window_slice_interpolation {α A K BD M₂ : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hA : 0 ≤ A) :
    ∃ C > (0 : ℝ), ∀ {L KE : ℝ} (F : WindowFamily L α A K KE BD M₂)
      {B T t₀ z₀ M τ : ℝ} {Z : ℝ → ℝ},
      0 ≤ B → T ∈ Icc 0 F.tb → t₀ ∈ Icc 0 T → inductionQuantity F.h F.u T ≤ B →
      WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
        (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
        t₀ z₀ α A K KE BD M₂ M →
      4 ≤ M → τ ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀) →
      ∀ j : ℕ, 5 ≤ j → j ≤ 9 →
        let b := windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) τ
        let D := C * (F.u t₀ z₀) ^ (4 + α) * (1 + B) ^ (((j : ℝ) - 4) / 6)
        (∀ x ∈ Icc (-M / 2) (M / 2), |iteratedDeriv j b x| ≤ D) ∧
        (∀ x ∈ Icc (-M / 2) (M / 2), ∀ y ∈ Icc (-M / 2) (M / 2),
          |iteratedDeriv j b x - iteratedDeriv j b y| ≤ D * |x - y| ^ (α / 2)) := by
  obtain ⟨C, hC, hInterpolation⟩ := exists_innerWindow_interpolation hα hα₁ hA
  refine ⟨C, hC, ?_⟩
  intro L KE F B T t₀ z₀ M τ Z hB hT ht₀ hN win hM hτ
  let ρ := graphLift F.h t₀ z₀
  let t := physicalTime t₀ ρ τ
  have hb : ContDiff ℝ 10 (windowChart (graphLift F.h) Z t₀ ρ τ) :=
    (((F.h t).property.1.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ)
  exact hInterpolation hM hb win.scale_pos hB
    (fun x hx y hy => win.fourth_modulus τ hτ x y (abs_le.mpr hx) (abs_le.mpr hy))
    (F.highDerivative_bounds hα hα₁ hA hB hT ht₀ hN win hτ)

/-- Intermediate estimates at each physical centre, obtained by applying
the localized interpolation step to its final window slice. -/
theorem exists_windowInterpolation {α A K BD M₂ : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hA : 0 ≤ A) (hM₂ : 1 ≤ M₂) :
    ∃ CI > (0 : ℝ), HasWindowInterpolation α A K BD M₂ CI := by
  obtain ⟨C, hC, hInterp⟩ := exists_unitChart_interpolation hα hα₁ hA
  refine ⟨C, hC, fun _ _ _ hB => ⟨Real.exp (-2), Real.exp_pos _, ?_⟩⟩
  intro L F hSmall T hT hN t ht z j hj₅ hj₉
  have htFull : t ∈ Icc 0 F.tb := ⟨ht.1, ht.2.trans hT.2⟩
  obtain ⟨Z, M, win⟩ := F.windows t htFull z
  have hm := WindowFamily.two_le_window_width win hM₂ (hSmall t htFull z)
  have htτ := zero_mem_normalizedTimes win.time_nonneg win.radius_pos
  have hChart := win.windowChart_at_center
  have hSub (x : ℝ) (hx : x ∈ DoubleChart) : x ∈ Icc (-M) M :=
    ⟨(neg_le_neg hm).trans hx.1, hx.2.trans hm⟩
  have hDeriv := F.centerChart_contDiff t z
  have hHigh := F.highDerivative_bounds hα hα₁ hA hB hT ht hN win htτ
  dsimp only at hHigh
  rw [hChart] at hHigh
  refine (hInterp hDeriv (F.scale_positive t htFull z) hB ?_ ?_ j hj₅ hj₉).1
  · intro x hx y hy hxy
    have h := win.fourth_modulus 0 htτ x y (abs_le.mpr (hSub x hx)) (abs_le.mpr (hSub y hy)) hxy
    rw [hChart] at h
    exact h
  · intro i hi₅ hi₁₀
    exact ⟨fun x hx => (hHigh i hi₅ hi₁₀).1 x (hSub x hx),
      fun x hx y hy => (hHigh i hi₅ hi₁₀).2 x (hSub x hx) y (hSub y hy)⟩

/-- The first-contact conclusion using the proved intermediate estimates
and the localized top-order estimate. -/
theorem window_center_bounds_of_tenth_estimate {α A K BD M₂ CT : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hA : 1 ≤ A) (hBD : 1 ≤ BD) (hM₂ : 1 ≤ M₂)
    (hCT : 0 ≤ CT) (tenth : HasWindowTenthEstimate α A K BD M₂ CT) :
    ∃ C > (0 : ℝ), ∀ KE ≥ 1, ∃ ε₀ > (0 : ℝ), ∀ (L : ℝ) (F : WindowFamily L α A K KE BD M₂),
      F.scalesAtMost ε₀ → ∀ t ∈ Icc 0 F.tb, ∀ z : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      |iteratedDeriv j (centerChart (graphLift F.h) t z) 0| =
        |AppF.Lemma03.jet (graphLift F.h t) j z| ∧
      |iteratedDeriv j (centerChart (graphLift F.h) t z) 0| ≤
        C * (F.u t z) ^ min (j : ℝ) (4 + α) := by
  obtain ⟨CI, hCI, middle⟩ := exists_windowInterpolation (K := K) (BD := BD)
    hα hα₁ (zero_le_one.trans hA) hM₂
  exact window_center_bounds_of_suppliers hα hα₁ hBD hM₂ hCI.le hCT middle tenth

end DropFormation.Manuscript.S05.Theorem02WindowInterpolation
