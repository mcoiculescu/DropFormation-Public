import DropFormation.Manuscript.AppE.Lemma01PairQuotient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Short label arcs in Lemma E.1

The midpoint height used in the pair weight is compared on a shortest lift.
All scale identities use the exponents of Appendix E.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairArc

open Set Lemma01PairQuotient

theorem exists_shortestLift {S : ℝ} (x : ℝ) (s : AddCircle S) :
    ∃ y : ℝ, (y : AddCircle S) = s ∧ |y - x| = dist s (x : AddCircle S) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective s
  let j := round (S⁻¹ * (z - x))
  refine ⟨z - j • S, ?_, ?_⟩
  · rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, sub_zero]
  · rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
    congr 1
    rw [zsmul_eq_mul]
    change z - (round (S⁻¹ * (z - x)) : ℝ) * S - x = z - x - (round (S⁻¹ * (z - x)) : ℝ) * S
    ring

private theorem dist_le_arcLength {x y u v : ℝ} (hu : u ∈ uIcc x y) (hv : v ∈ uIcc x y) :
    dist u v ≤ |y - x| := by
  rw [Real.dist_eq, abs_le]
  rcases le_total x y with hxy | hyx
  · rw [uIcc_of_le hxy] at hu hv
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact ⟨by linarith only [hu.1, hv.2], by linarith only [hu.2, hv.1]⟩
  · rw [uIcc_of_ge hyx] at hu hv
    rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
    exact ⟨by linarith only [hu.1, hv.2], by linarith only [hu.2, hv.1]⟩

/-- A bound on the derivative of `H^δ` gives the relative radius bound on the short arc. -/
theorem relativeHeight_on_shortArc {H Hpower' : ℝ → ℝ} {x y δ U ε c : ℝ}
    (hδ : 1 ≤ δ) (hU : 0 ≤ U) (hε : 0 < ε) (hc : 0 < c)
    (hThreshold : δ * U * c ≤ 1 / 250)
    (hH : ∀ u ∈ uIcc x y, 0 < H u)
    (hDeriv : ∀ u ∈ uIcc x y, HasDerivAt (fun v => H v ^ δ) (Hpower' u) u)
    (hDerivativeBound : ∀ u ∈ uIcc x y, |Hpower' u| ≤ δ * U * ε)
    (hShort : ε * |y - x| ≤ c * ((H x + H y) / 2) ^ δ) :
    ∀ u ∈ uIcc x y, |H u / H x - 1| ≤ 0.01 := by
  let M := max (H x) (H y)
  have hx := hH x left_mem_uIcc
  have hy := hH y right_mem_uIcc
  have hM : 0 < M := hx.trans_le (le_max_left _ _)
  have hδ₀ : 0 < δ := zero_lt_one.trans_le hδ
  have hMean : (H x + H y) / 2 ≤ M := by
    linarith only [le_max_left (H x) (H y), le_max_right (H x) (H y)]
  have hShort' : ε * |y - x| ≤ c * M ^ δ := hShort.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (half_pos (add_pos hx hy)).le hMean hδ₀.le) hc.le)
  obtain ⟨z, hz, hzEq⟩ : ∃ z ∈ uIcc x y, H z = M := by
    rcases le_total (H x) (H y) with h | h
    · exact ⟨y, right_mem_uIcc, (max_eq_right h).symm⟩
    · exact ⟨x, left_mem_uIcc, (max_eq_left h).symm⟩
  have hCompare (u : ℝ) (hu : u ∈ uIcc x y) : 0.996 * M ≤ H u ∧ H u ≤ 1.004 * M := by
    have huPos := hH u hu
    have hDiff := (convex_uIcc (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => H v ^ δ) (f' := Hpower')
      (fun v hv => (hDeriv v hv).hasDerivWithinAt)
      (fun v hv => by simpa only [Real.norm_eq_abs] using hDerivativeBound v hv) hz hu
    simp only [Real.norm_eq_abs, hzEq, ← Real.dist_eq u z, dist_comm u z] at hDiff
    have hScale : |H u ^ δ - M ^ δ| ≤ (1 / 250 : ℝ) * M ^ δ := by
      calc
        _ ≤ (δ * U * ε) * dist z u := hDiff
        _ ≤ (δ * U * ε) * |y - x| :=
          mul_le_mul_of_nonneg_left (dist_le_arcLength hz hu) (by positivity)
        _ = (δ * U) * (ε * |y - x|) := by ring
        _ ≤ (δ * U) * (c * M ^ δ) := mul_le_mul_of_nonneg_left hShort' (by positivity)
        _ = (δ * U * c) * M ^ δ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hThreshold (Real.rpow_nonneg hM.le _)
    constructor
    · apply (Real.rpow_le_rpow_iff (by positivity) huPos.le hδ₀).mp
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 0.996) hM.le]
      refine (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one (by norm_num) (by norm_num) hδ)
        (Real.rpow_nonneg hM.le _)).trans ?_
      linarith only [(abs_le.mp hScale).1]
    · apply (Real.rpow_le_rpow_iff huPos.le (by positivity) hδ₀).mp
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1.004) hM.le]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le (by norm_num) hδ)
        (Real.rpow_nonneg hM.le _))
      linarith only [(abs_le.mp hScale).2]
  intro u hu
  have hU' := hCompare u hu
  have hX := hCompare x left_mem_uIcc
  rw [abs_le]
  constructor
  · have hLo : (0.99 : ℝ) ≤ H u / H x := (le_div_iff₀ hx).mpr
      (by linarith only [hU'.1, hX.2, hM])
    linarith only [hLo]
  · have hHi : H u / H x ≤ (1.01 : ℝ) := (div_le_iff₀ hx).mpr
      (by linarith only [hU'.2, hX.1, hM])
    linarith only [hHi]

/-- The homogeneous first derivative is the derivative of the height power used on short arcs. -/
theorem hasDerivAt_heightPower {H : ℝ → ℝ} {s a₁ δ : ℝ} (hH : 0 < H s)
    (hDeriv : HasDerivAt H (a₁ / H s ^ (2 : ℕ)) s) :
    HasDerivAt (fun u => H u ^ δ) (δ * H s ^ (δ - 3) * a₁) s := by
  refine (hDeriv.rpow_const (p := δ) (Or.inl hH.ne')).congr_deriv ?_
  have hPow : H s ^ (δ - 1) = H s ^ (δ - 3) * H s ^ (2 : ℕ) := by
    have hPow₂ : H s ^ (2 : ℕ) = H s ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    rw [hPow₂, ← Real.rpow_add hH]
    congr 1
    ring
  rw [hPow]
  field_simp [hH.ne']

theorem relativeHeight_of_homogeneousSlope {H a₁ : ℝ → ℝ} {x y δ U ε c : ℝ}
    (hδ : 1 ≤ δ) (hU : 0 ≤ U) (hε : 0 < ε) (hc : 0 < c)
    (hThreshold : δ * U * c ≤ 1 / 250)
    (hH : ∀ u ∈ uIcc x y, 0 < H u)
    (hDeriv : ∀ u ∈ uIcc x y, HasDerivAt H (a₁ u / H u ^ (2 : ℕ)) u)
    (hSlope : ∀ u ∈ uIcc x y, |a₁ u| ≤ U * (ε * H u ^ (3 - δ)))
    (hShort : ε * |y - x| ≤ c * ((H x + H y) / 2) ^ δ) :
    ∀ u ∈ uIcc x y, |H u / H x - 1| ≤ 0.01 := by
  refine relativeHeight_on_shortArc hδ hU hε hc hThreshold hH
    (fun u hu => hasDerivAt_heightPower (hH u hu) (hDeriv u hu)) ?_ hShort
  intro u hu
  have hδ₀ : 0 ≤ δ := zero_le_one.trans hδ
  have hPowPos := Real.rpow_nonneg (hH u hu).le (δ - 3)
  rw [abs_mul, abs_mul, abs_of_nonneg hδ₀, abs_of_nonneg hPowPos]
  calc
    _ ≤ (δ * H u ^ (δ - 3)) * (U * (ε * H u ^ (3 - δ))) :=
      mul_le_mul_of_nonneg_left (hSlope u hu) (mul_nonneg hδ₀ hPowPos)
    _ = (δ * U * ε) * (H u ^ (δ - 3) * H u ^ (3 - δ)) := by ring
    _ = _ := by rw [← Real.rpow_add (hH u hu), sub_add_sub_cancel, sub_self, Real.rpow_zero, mul_one]

/-- The exact scale conversion in the short-arc estimate. -/
theorem pairScale_eq_radiusScale {ε δ α H₁ H₂ ell : ℝ}
    (hε : 0 < ε) (h₁ : 0 < H₁) (h₂ : 0 < H₂) (hell : 0 ≤ ell) :
    let ω := 3 - δ
    let κ := 4 + α
    let q := 4 * ω - δ * α
    let b := ε * H₁ ^ ω
    let d := ell / H₁ ^ (3 : ℕ)
    pairScale ε κ q α H₁ H₂ ell = b ^ κ * d ^ α * (((H₁ + H₂) / 2) / H₁) ^ q := by
  intro ω κ q b d
  have hMean : 0 ≤ (H₁ + H₂) / 2 := (half_pos (add_pos h₁ h₂)).le
  have hExp : ω * κ = 3 * α + q := by dsimp only [ω, κ, q]; ring
  have hb : b ^ κ = ε ^ κ * (H₁ ^ (3 * α) * H₁ ^ q) := by
    change (ε * H₁ ^ ω) ^ κ = _
    rw [Real.mul_rpow hε.le (Real.rpow_nonneg h₁.le _), ← Real.rpow_mul h₁.le, hExp, Real.rpow_add h₁]
  have hd : d ^ α = ell ^ α / H₁ ^ (3 * α) := by
    change (ell / H₁ ^ (3 : ℕ)) ^ α = _
    rw [Real.div_rpow hell (pow_nonneg h₁.le _), ← Real.rpow_natCast, ← Real.rpow_mul h₁.le]
    norm_num
  rw [pairScale, hb, hd, Real.div_rpow hMean h₁.le]
  field_simp [(Real.rpow_pos_of_pos h₁ (3 * α)).ne', (Real.rpow_pos_of_pos h₁ q).ne']

/-- Pair scale comparison on arcs with the relative radius bound. -/
theorem pairScale_comparable {ε δ α H₁ H₂ ell : ℝ}
    (hε : 0 < ε) (h₁ : 0 < H₁) (h₂ : 0 < H₂) (hell : 0 ≤ ell)
    (hRatio : |H₂ / H₁ - 1| ≤ 0.01)
    (hq : 4 * (3 - δ) - δ * α ∈ Icc (0 : ℝ) 3) :
    let ω := 3 - δ
    let κ := 4 + α
    let q := 4 * ω - δ * α
    let b := ε * H₁ ^ ω
    let d := ell / H₁ ^ (3 : ℕ)
    (b ^ κ * d ^ α) / 2 ≤ pairScale ε κ q α H₁ H₂ ell ∧
      pairScale ε κ q α H₁ H₂ ell ≤ 2 * (b ^ κ * d ^ α) := by
  intro ω κ q b d
  let r := ((H₁ + H₂) / 2) / H₁
  have hr : r = (1 + H₂ / H₁) / 2 := by dsimp [r]; field_simp [h₁.ne']
  have hRlo : (0.99 : ℝ) ≤ r := by rw [hr]; linarith only [(abs_le.mp hRatio).1]
  have hRhi : r ≤ (1.01 : ℝ) := by rw [hr]; linarith only [(abs_le.mp hRatio).2]
  have hq₀ : 0 ≤ q := hq.1
  have hq₃ : q ≤ 3 := hq.2
  have hPowLo : (1 / 2 : ℝ) ≤ r ^ q := by
    calc
      _ ≤ (0.99 : ℝ) ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      _ ≤ (0.99 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hq₃
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hRlo hq₀
  have hPowHi : r ^ q ≤ 2 := by
    calc
      _ ≤ (1.01 : ℝ) ^ q := Real.rpow_le_rpow ((by norm_num : (0 : ℝ) ≤ 0.99).trans hRlo) hRhi hq₀
      _ ≤ (1.01 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq₃
      _ ≤ _ := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hPos : 0 ≤ b ^ κ * d ^ α := by
    dsimp only [b, d]
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg hε.le (Real.rpow_nonneg h₁.le _)) _)
      (Real.rpow_nonneg (div_nonneg hell (pow_nonneg h₁.le _)) _)
  have hEq : pairScale ε κ q α H₁ H₂ ell = b ^ κ * d ^ α * r ^ q :=
    pairScale_eq_radiusScale hε h₁ h₂ hell
  rw [hEq]
  constructor
  · rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hPowLo hPos
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hPowHi hPos

end DropFormation.Manuscript.AppE.Lemma01PairArc
