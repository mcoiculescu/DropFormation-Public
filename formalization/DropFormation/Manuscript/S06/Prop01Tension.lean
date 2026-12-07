import DropFormation.Definitions.SimilarityProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Period tension error in Proposition 6.1

The neck and the complement contribute on different scales. The signed chart
reduces the neck integral to the power 3 / delta - 2, and the exterior lower
height bound controls the complement without a change of coordinates.
-/

namespace DropFormation.Manuscript.S06.Prop01Tension

open MeasureTheory Set Similarity

noncomputable section

/-- The bracket of the signed coordinate. -/
def labelBracket (y : ℝ) : ℝ := Real.sqrt (1 + y ^ 2)

/-- A power bound obtained from the implicit height coordinate. -/
def coordinatePowerConstant (δ : ℝ) : ℝ := (2 * δ) ^ ((2 * δ - 1) / 2)

private theorem heightCoordinate_le_power {δ x : ℝ} (hδ : 2 < δ) (hx : 1 ≤ x) :
    heightCoordinate δ x ≤ coordinatePowerConstant δ * x ^ δ := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hδ₀ : 0 < δ := by linarith
  let a := (2 * δ - 1) / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hPlus : x + (2 * δ - 1) ≤ 2 * δ * x := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * δ - 1 by linarith) (sub_nonneg.mpr hx)]
  have hSqrt : Real.sqrt (x - 1) ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (sub_le_self _ zero_le_one)
  calc
    heightCoordinate δ x ≤ x ^ (1 / 2 : ℝ) * (2 * δ * x) ^ a := by
      exact mul_le_mul hSqrt (Real.rpow_le_rpow (by linarith) hPlus ha)
        (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hx₀.le _)
    _ = coordinatePowerConstant δ * x ^ δ := by
      have hExp : 1 / 2 + a = δ := by dsimp [a]; ring
      have hPow : x ^ (1 / 2 : ℝ) * x ^ a = x ^ δ := by rw [← Real.rpow_add hx₀, hExp]
      change x ^ (1 / 2 : ℝ) * (2 * δ * x) ^ a = (2 * δ) ^ a * x ^ δ
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 * δ) hx₀.le, ← mul_left_comm, hPow]

/-- A uniform bound for the power of the height that appears in the neck density. -/
theorem profile_forcingPower_le {δ : ℝ} (hδ : 2 < δ) (y : ℝ) :
    profile δ hδ y ^ (3 - 2 * δ) ≤
      (1 + coordinatePowerConstant δ) ^ (2 - 3 / δ) * (1 + |y|) ^ (3 / δ - 2) := by
  let x := profile δ hδ y
  let C := coordinatePowerConstant δ
  let p := 3 / δ - 2
  have hδ₀ : 0 < δ := by linarith
  have hx : 1 ≤ x := one_le_profile δ hδ y
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hC : 0 < C := by
    dsimp only [C, coordinatePowerConstant]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hp : p ≤ 0 := by
    dsimp [p]
    have h := (div_lt_iff₀ hδ₀).mpr (show (3 : ℝ) < 2 * δ by linarith)
    linarith
  have hy : |y| ≤ C * x ^ δ := by
    rw [← heightCoordinate_profile δ hδ y]
    exact heightCoordinate_le_power hδ hx
  have hGrow : 1 + |y| ≤ (1 + C) * x ^ δ := by
    rw [add_mul, one_mul]
    exact add_le_add (Real.one_le_rpow hx hδ₀.le) hy
  have hExp : δ * p = 3 - 2 * δ := by dsimp [p]; field_simp [hδ₀.ne']
  have hScale : 0 < 1 + C := by positivity
  calc
    x ^ (3 - 2 * δ) = ((1 + C) * x ^ δ) ^ p * (1 + C) ^ (-p) := by
      rw [Real.mul_rpow hScale.le (Real.rpow_nonneg hx₀.le _), ← Real.rpow_mul hx₀.le, hExp,
        mul_right_comm, ← Real.rpow_add hScale, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (1 + |y|) ^ p * (1 + C) ^ (-p) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hGrow hp)
        (Real.rpow_nonneg hScale.le _)
    _ = _ := by
      change (1 + |y|) ^ p * (1 + C) ^ (-p) = (1 + C) ^ (2 - 3 / δ) * (1 + |y|) ^ p
      rw [mul_comm, show -p = 2 - 3 / δ by dsimp [p]; ring]

private theorem continuous_one_add_abs_rpow (q : ℝ) :
    Continuous (fun y : ℝ => (1 + |y|) ^ q) := by
  have hc : Continuous (fun y : ℝ => 1 + |y|) := continuous_const.add continuous_abs
  exact hc.rpow_const fun y => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg y)))

/-- The integral of the scalar majorant on the signed label interval. -/
theorem integral_one_add_abs_rpow_Icc {q L : ℝ} (hq : -1 < q) (hL : 0 ≤ L) :
    (∫ y in Icc (-L) L, (1 + |y|) ^ q) = 2 * ((1 + L) ^ (q + 1) - 1) / (q + 1) := by
  let g := fun y : ℝ => (1 + |y|) ^ q
  have hg := continuous_one_add_abs_rpow q
  have hNeg : -L ≤ (0 : ℝ) := neg_nonpos.mpr hL
  have hSplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable (-L) 0) (hg.intervalIntegrable 0 L)
  have hReflect : (∫ y in (-L)..(0 : ℝ), g y) = ∫ y in (0 : ℝ)..L, g y := by
    have heven : (fun y : ℝ => g (-y)) = g := by funext y; simp only [g, abs_neg]
    simpa only [heven, neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (a := -L) (b := 0) (f := g))
  have hPositive : (∫ y in (0 : ℝ)..L, g y) = ∫ y in (1 : ℝ)..(1 + L), y ^ q := by
    calc
      _ = ∫ y in (0 : ℝ)..L, (1 + y) ^ q := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hL] at hy
        simp only [g, abs_of_nonneg hy.1]
      _ = _ := by
        simpa only [add_zero, add_comm L 1] using
          (intervalIntegral.integral_comp_add_left (a := 0) (b := L) (f := fun y : ℝ => y ^ q) 1)
  have hP : (∫ y in (1 : ℝ)..(1 + L), y ^ q) = ((1 + L) ^ (q + 1) - 1) / (q + 1) := by
    rw [integral_rpow (Or.inl hq), Real.one_rpow]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hNeg.trans hL)]
  change (∫ y in (-L)..L, g y) = _
  rw [← hSplit, hReflect, hPositive, hP]
  ring

/-- The majorant integral grows as the bracket of L to the power q + 1. -/
theorem integral_one_add_abs_rpow_Icc_le {q L : ℝ} (hq : -1 < q) (hL : 0 ≤ L) :
    (∫ y in Icc (-L) L, (1 + |y|) ^ q) ≤
      (2 * Real.sqrt 2 ^ (q + 1) / (q + 1)) * labelBracket L ^ (q + 1) := by
  have hq₁ : 0 < q + 1 := by linarith
  have hPos : 0 < labelBracket L := Real.sqrt_pos.2 (by positivity)
  have hLe : 1 + L ≤ Real.sqrt 2 * labelBracket L := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL, labelBracket] using
      one_add_norm_le_sqrt_two_mul_sqrt L
  have hPow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + L) hLe hq₁.le
  rw [Real.mul_rpow (Real.sqrt_nonneg _) hPos.le] at hPow
  rw [integral_one_add_abs_rpow_Icc hq hL]
  apply (div_le_iff₀ hq₁).2
  calc
    _ ≤ 2 * (Real.sqrt 2 ^ (q + 1) * labelBracket L ^ (q + 1)) := by linarith
    _ = _ := by field_simp [hq₁.ne']

/-- The integrand of the signed correction to the period constraint. -/
def tensionDensity (H E : ℝ → ℝ) (Ecenter s : ℝ) : ℝ := (E s - Ecenter) / H s ^ 4

/-- The period error on a chosen fundamental label interval. -/
def periodTensionError (H E : ℝ → ℝ) (Ecenter m s₀ S : ℝ) : ℝ :=
  m ^ 3 * ∫ s in Icc s₀ (s₀ + S), tensionDensity H E Ecenter s

/-- The exterior supremum used in the period-tension error bound. -/
theorem exterior_sup_bound {P N : Set ℝ} {E : ℝ → ℝ}
    (hP : IsCompact P) (hE : ContinuousOn E P) :
    let Eout := sSup ((fun s => |E s|) '' (P \ N))
    0 ≤ Eout ∧ ∀ s ∈ P \ N, |E s| ≤ Eout := by
  let R := (fun s => |E s|) '' (P \ N)
  have hBound : BddAbove R := (hP.bddAbove_image hE.abs).mono (image_mono sdiff_subset)
  have hUpper (s : ℝ) (hs : s ∈ P \ N) : |E s| ≤ sSup R :=
    le_csSup hBound (mem_image_of_mem (fun s => |E s|) hs)
  refine ⟨?_, hUpper⟩
  rcases (P \ N).eq_empty_or_nonempty with h | ⟨s, hs⟩
  · simp only [h, image_empty, Real.sSup_empty, le_refl]
  · exact (abs_nonneg _).trans (hUpper s hs)

/-- An admissible tension error constant depending on B, A, and the profile exponent. -/
def neckTensionConstant (δ B A : ℝ) : ℝ :=
  (2 * B * A * (1 + coordinatePowerConstant δ) ^ (2 - 3 / δ)) *
    (2 * Real.sqrt 2 ^ (3 / δ - 1) / (3 / δ - 1))

private theorem forcing_error_sub_center {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3)
    {m l B : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    {D : Set ℝ} (hZero : (0 : ℝ) ∈ D) {z H E : ℝ → ℝ}
    (hNorm : ∀ y ∈ D, H (z y) = m * profile δ hδ y)
    (hForcing : ∀ y ∈ D, |E (z y) / H (z y)| ≤
      B * (m ^ 3 / l) ^ 2 * profile δ hδ y ^ (2 * (3 - δ)))
    {y : ℝ} (hy : y ∈ D) :
    |(E (z y) - E (z 0)) / m| ≤
      (2 * B * (m ^ 3 / l) ^ 2) * profile δ hδ y ^ (1 + 2 * (3 - δ)) := by
  let f := profile δ hδ
  let c := B * (m ^ 3 / l) ^ 2
  let q := 1 + 2 * (3 - δ)
  have hc : 0 ≤ c := mul_nonneg hB (sq_nonneg _)
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hForce (x : ℝ) (hx : x ∈ D) : |E (z x)| / m ≤ c * f x ^ q := by
    have hf : 0 < f x := zero_lt_one.trans_le (one_le_profile δ hδ x)
    have hn := hNorm x hx
    have hH : 0 < H (z x) := by rw [hn]; exact mul_pos hm hf
    have hw := hForcing x hx
    rw [abs_div, abs_of_pos hH, div_le_iff₀ hH, hn] at hw
    apply (div_le_iff₀ hm).2
    refine hw.trans_eq ?_
    change c * f x ^ (2 * (3 - δ)) * (m * f x) = c * f x ^ q * m
    rw [show q = 2 * (3 - δ) + 1 by dsimp [q]; ring, Real.rpow_add hf, Real.rpow_one]
    ring
  have hCenter : |E (z 0)| / m ≤ c := by
    simpa only [f, profile_zero, Real.one_rpow, mul_one] using hForce 0 hZero
  have hf : 1 ≤ f y ^ q := Real.one_le_rpow (one_le_profile δ hδ y) hq
  calc
    |(E (z y) - E (z 0)) / m| ≤ |E (z y)| / m + |E (z 0)| / m := by
      rw [abs_div, abs_of_pos hm, ← add_div]
      exact div_le_div_of_nonneg_right (by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (E (z y)) (-E (z 0))) hm.le
    _ ≤ c * f y ^ q + c := add_le_add (hForce y hy) hCenter
    _ ≤ c * f y ^ q + c * f y ^ q :=
      add_le_add le_rfl (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hc)
    _ = _ := by dsimp only [c, f, q]; ring

/-- The neck portion of the exact signed correction after the chart substitution. -/
theorem scaled_neckTension_le {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3)
    {m l B A L : ℝ} (hm : 0 < m) (hl : 0 < l) (hB : 0 ≤ B) (hA : 0 ≤ A) (hL : 0 ≤ L)
    {D : Set ℝ} (hD : MeasurableSet D) (hZero : (0 : ℝ) ∈ D) (hBox : D ⊆ Icc (-L) L)
    {z slope H E : ℝ → ℝ} (hz : MonotoneOn z D)
    (hDeriv : ∀ y ∈ D, HasDerivWithinAt z (l * slope y) D y)
    (hSlope : ∀ y ∈ D, 0 ≤ slope y ∧ slope y ≤ A)
    (hNorm : ∀ y ∈ D, H (z y) = m * profile δ hδ y)
    (hForcing : ∀ y ∈ D, |E (z y) / H (z y)| ≤
      B * (m ^ 3 / l) ^ 2 * profile δ hδ y ^ (2 * (3 - δ)))
    (hInt : IntegrableOn (tensionDensity H E (E (z 0))) (z '' D)) :
    |(m ^ 3 / l) * ∫ s in z '' D, tensionDensity H E (E (z 0)) s| ≤
      neckTensionConstant δ B A * (m ^ 3 / l) ^ 2 * labelBracket L ^ ((3 - δ) / δ) := by
  let ε := m ^ 3 / l
  let f := profile δ hδ
  let q := 3 / δ - 2
  let K := (1 + coordinatePowerConstant δ) ^ (2 - 3 / δ)
  let C := 2 * B * A * K * ε ^ 2
  let G := tensionDensity H E (E (z 0))
  let F := fun y => ε * ((l * slope y) * G (z y))
  let M := fun y : ℝ => (1 + |y|) ^ q
  have hδ₀ : 0 < δ := by linarith
  have hq : -1 < q := by
    dsimp [q]
    have h := (lt_div_iff₀ hδ₀).mpr (show (1 : ℝ) * δ < 3 by linarith)
    linarith
  have hq₁ : q + 1 = (3 - δ) / δ := by
    dsimp [q]
    field_simp [hδ₀.ne']
    ring
  have hK : 0 ≤ K := Real.rpow_nonneg (by dsimp [coordinatePowerConstant]; positivity) _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hFInt : IntegrableOn F D := by
    change Integrable F (volume.restrict D)
    simpa only [F, G, smul_eq_mul] using
      ((integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hD hDeriv hz G).1
        hInt).const_mul ε
  have hChange : ε * (∫ s in z '' D, G s) = ∫ y in D, F y := by
    rw [integral_image_eq_integral_deriv_smul_of_monotoneOn hD hDeriv hz G]
    simp only [smul_eq_mul, F, integral_const_mul]
  have hPoint (y : ℝ) (hy : y ∈ D) : |F y| ≤ C * M y := by
    have hf : 0 < f y := zero_lt_one.trans_le (one_le_profile δ hδ y)
    have hidentity : F y = slope y * ((E (z y) - E (z 0)) / m) / f y ^ 4 := by
      dsimp only [F, ε, G, tensionDensity]
      rw [show H (z y) = m * f y from hNorm y hy]
      field_simp [hm.ne', hl.ne', hf.ne']
    have hR := forcing_error_sub_center hδ hδ' hm hB hZero hNorm hForcing hy
    rw [hidentity, abs_div, abs_mul, abs_of_nonneg (hSlope y hy).1,
      abs_of_pos (pow_pos hf 4)]
    calc
      _ ≤ (A * ((2 * B * ε ^ 2) * f y ^ (1 + 2 * (3 - δ)))) / f y ^ 4 := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hf.le _)
        exact mul_le_mul (hSlope y hy).2 hR (abs_nonneg _) hA
      _ = (2 * B * A * ε ^ 2) * f y ^ (3 - 2 * δ) := by
        rw [← mul_assoc, mul_div_assoc, ← Real.rpow_sub_natCast hf.ne',
          show ((4 : ℕ) : ℝ) = 4 by norm_num,
          show 1 + 2 * (3 - δ) - 4 = 3 - 2 * δ by ring]
        ring
      _ ≤ (2 * B * A * ε ^ 2) * (K * M y) :=
        mul_le_mul_of_nonneg_left (profile_forcingPower_le hδ y) (by positivity)
      _ = _ := by dsimp only [C]; ring
  have hMcont := continuous_one_add_abs_rpow q
  have hMInt : IntegrableOn M (Icc (-L) L) := hMcont.continuousOn.integrableOn_compact isCompact_Icc
  have hAbsInt : ∫ y in D, |F y| ≤ C * ∫ y in D, M y := by
    rw [← integral_const_mul]
    simpa only [Real.norm_eq_abs] using
      setIntegral_mono_on hFInt.norm ((hMInt.mono_set hBox).const_mul C) hD
        (fun y hy => by simpa only [Real.norm_eq_abs] using hPoint y hy)
  have hBound : (∫ y in D, M y) ≤ ∫ y in Icc (-L) L, M y :=
    setIntegral_mono_set hMInt (ae_restrict_of_ae (Filter.Eventually.of_forall fun y =>
      Real.rpow_nonneg (by positivity) _)) (Filter.Eventually.of_forall hBox)
  rw [hChange]
  calc
    _ ≤ ∫ y in D, |F y| := by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict D) F
    _ ≤ C * (∫ y in D, M y) := hAbsInt
    _ ≤ C * (∫ y in Icc (-L) L, M y) := mul_le_mul_of_nonneg_left hBound hC
    _ ≤ C * ((2 * Real.sqrt 2 ^ (q + 1) / (q + 1)) * labelBracket L ^ (q + 1)) :=
      mul_le_mul_of_nonneg_left (integral_one_add_abs_rpow_Icc_le hq hL) hC
    _ = _ := by
      dsimp only [C, neckTensionConstant, K]
      rw [hq₁, show (3 - δ) / δ = 3 / δ - 1 by field_simp [hδ₀.ne']]
      ring

/-- The period tension bound in Proposition 6.1, with the exact exterior supremum. -/
theorem periodTensionError_div_length_le {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3)
    {m l B A L s₀ S c₀ : ℝ} (hm : 0 < m) (hl : 0 < l) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hS : 0 ≤ S) (hc₀ : 0 < c₀)
    {D : Set ℝ} (hD : MeasurableSet D) (hDconvex : Convex ℝ D)
    (hZero : (0 : ℝ) ∈ D) (hBox : D ⊆ Icc (-L) L)
    {z slope H E : ℝ → ℝ} (hPeriod : z '' D ⊆ Icc s₀ (s₀ + S))
    (hDeriv : ∀ y ∈ D, HasDerivWithinAt z (l * slope y) D y)
    (hSlope : ∀ y ∈ D, 0 ≤ slope y ∧ slope y ≤ A)
    (hNorm : ∀ y ∈ D, H (z y) = m * profile δ hδ y)
    (hForcing : ∀ y ∈ D, |E (z y) / H (z y)| ≤
      B * (m ^ 3 / l) ^ 2 * profile δ hδ y ^ (2 * (3 - δ)))
    (hH : ContinuousOn H (Icc s₀ (s₀ + S))) (hE : ContinuousOn E (Icc s₀ (s₀ + S)))
    (hHpos : ∀ s ∈ Icc s₀ (s₀ + S), 0 < H s)
    (hOut : ∀ s ∈ Icc s₀ (s₀ + S) \ z '' D, c₀ ≤ H s) :
    let Eout := sSup ((fun s => |E s|) '' (Icc s₀ (s₀ + S) \ z '' D))
    |periodTensionError H E (E (z 0)) m s₀ S| / l ≤
      neckTensionConstant δ B A * (m ^ 3 / l) ^ 2 * labelBracket L ^ ((3 - δ) / δ) +
        (m ^ 3 / l) * (S * (c₀ ^ 4)⁻¹ * (Eout + |E (z 0)|)) := by
  let P := Icc s₀ (s₀ + S)
  let N := z '' D
  let O := P \ N
  let Ecenter := E (z 0)
  let G := tensionDensity H E Ecenter
  let ε := m ^ 3 / l
  let Eout := sSup ((fun s => |E s|) '' O)
  let c := (Eout + |Ecenter|) / c₀ ^ 4
  have hz : MonotoneOn z D := monotoneOn_of_hasDerivWithinAt_nonneg hDconvex
    (fun y hy => (hDeriv y hy).continuousWithinAt)
    (fun y hy => (hDeriv y (interior_subset hy)).mono interior_subset)
    (fun y hy => mul_nonneg hl.le (hSlope y (interior_subset hy)).1)
  have ⟨hEout, hEoutBound⟩ := exterior_sup_bound (N := N) isCompact_Icc hE
  have he : 0 ≤ ε := div_nonneg (pow_nonneg hm.le _) hl.le
  have hc : 0 ≤ c := div_nonneg (add_nonneg hEout (abs_nonneg _)) (pow_nonneg hc₀.le _)
  have hN : MeasurableSet N := hD.image_of_monotoneOn hz
  have hO : MeasurableSet O := measurableSet_Icc.diff hN
  have hGcont : ContinuousOn G P := (hE.sub continuousOn_const).div (hH.pow 4)
    (fun s hs => (pow_pos (hHpos s hs) 4).ne')
  have hG : IntegrableOn G P := hGcont.integrableOn_compact isCompact_Icc
  have hGout : IntegrableOn G O := hG.mono_set sdiff_subset
  have hExtBound (s : ℝ) (hs : s ∈ O) : |G s| ≤ c := by
    have hLow := hOut s hs
    have hErr := hEoutBound s hs
    have hM : 0 < H s := hHpos s hs.1
    have hNum : |E s - Ecenter| ≤ Eout + |Ecenter| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le (E s) (-Ecenter)).trans
          (by simpa only [abs_neg] using add_le_add hErr (le_refl |Ecenter|))
    have hPow : c₀ ^ 4 ≤ H s ^ 4 := pow_le_pow_left₀ hc₀.le hLow _
    dsimp only [G, tensionDensity]
    rw [abs_div, abs_of_pos (pow_pos hM 4)]
    exact (div_le_div_of_nonneg_right hNum (pow_nonneg hM.le _)).trans
      (div_le_div_of_nonneg_left (add_nonneg hEout (abs_nonneg _)) (pow_pos hc₀ _) hPow)
  have hcInt : IntegrableOn (fun _ : ℝ => c) P := continuous_const.continuousOn.integrableOn_compact
    isCompact_Icc
  have hOutInt : |∫ s in O, G s| ≤ S * (c₀ ^ 4)⁻¹ * (Eout + |Ecenter|) := by
    calc
      _ ≤ ∫ s in O, |G s| := by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict O) G
      _ ≤ ∫ _ in O, c := by
        simpa only [Real.norm_eq_abs] using setIntegral_mono_on hGout.norm
          (hcInt.mono_set sdiff_subset) hO
          (fun s hs => by simpa only [Real.norm_eq_abs] using hExtBound s hs)
      _ ≤ ∫ _ in P, c := setIntegral_mono_set hcInt
        (Filter.Eventually.of_forall fun _ => hc) (Filter.Eventually.of_forall sdiff_subset)
      _ = _ := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (le_add_of_nonneg_right hS),
          add_sub_cancel_left, smul_eq_mul]
        dsimp only [c]
        rw [div_eq_mul_inv]
        ring
  have hNeck := scaled_neckTension_le hδ hδ' hm hl hB hA hL hD hZero hBox hz hDeriv hSlope
    hNorm hForcing (hG.mono_set hPeriod)
  have hSplit : (∫ s in P, G s) = (∫ s in N, G s) + ∫ s in O, G s := by
    rw [setIntegral_sdiff hN hG hPeriod, add_comm, sub_add_cancel]
  change |periodTensionError H E Ecenter m s₀ S| / l ≤
    neckTensionConstant δ B A * ε ^ 2 * labelBracket L ^ ((3 - δ) / δ) +
      ε * (S * (c₀ ^ 4)⁻¹ * (Eout + |Ecenter|))
  rw [periodTensionError, abs_mul, abs_of_nonneg (pow_nonneg hm.le _)]
  change m ^ 3 * |∫ s in P, G s| / l ≤ _
  rw [mul_div_right_comm, hSplit]
  change ε * |(∫ s in N, G s) + ∫ s in O, G s| ≤ _
  calc
    _ ≤ ε * (|∫ s in N, G s| + |∫ s in O, G s|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) he
    _ = |ε * ∫ s in N, G s| + ε * |∫ s in O, G s| := by
      rw [mul_add, abs_mul, abs_of_nonneg he]
    _ ≤ _ := add_le_add hNeck (mul_le_mul_of_nonneg_left hOutInt he)

end

end DropFormation.Manuscript.S06.Prop01Tension
