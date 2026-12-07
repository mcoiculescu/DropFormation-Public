import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The initial fourth-jet pair modulus

For (boot:data-Da), the height power controls the radius along a short
volume-label interval. On a longer interval the two endpoint estimates
suffice. A centered representative of the label difference realizes the
shorter separation on the circle.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open Set

/-- A constant for the initial pair estimate depending only on the profile
exponent and the three bounds on the height and fourth jet. -/
def initialPairModulusConstant (δ A B D : ℝ) : ℝ :=
  let ω := 3 - δ
  let c := ((2 : ℝ) ^ δ + A) ^ δ⁻¹
  1 + D * c ^ (5 * ω - 3) + 2 * B * (2 : ℝ) ^ (4 * ω)

theorem initialPairModulusConstant_pos {δ A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) : 0 < initialPairModulusConstant δ A B D := by
  unfold initialPairModulusConstant
  positivity

/-- The derivative estimate for the height power gives the height-power
increment bound on the real label lift. -/
theorem heightPower_increment_le_of_deriv_bound {H : ℝ → ℝ} {δ ε A : ℝ}
    (hDiff : Differentiable ℝ (fun z => H z ^ δ))
    (hDeriv : ∀ z, |deriv (fun t => H t ^ δ) z| ≤ A * ε) (x y : ℝ) :
    |H y ^ δ - H x ^ δ| ≤ A * ε * |y - x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hDiff z)
      (fun z _ => by simpa only [Real.norm_eq_abs] using hDeriv z)
      left_mem_uIcc right_mem_uIcc

private theorem fourth_power_mul_half {ε ell : ℝ} (hε : 0 < ε) (hell : 0 ≤ ell) :
    ε ^ (4 : ℕ) * (ε * ell) ^ (1 / 2 : ℝ) =
      ε ^ (9 / 2 : ℝ) * ell ^ (1 / 2 : ℝ) := by
  rw [Real.mul_rpow hε.le hell, ← mul_assoc (ε ^ (4 : ℕ)),
    ← Real.rpow_ofNat ε 4, ← Real.rpow_add hε]
  rw [show (4 : ℝ) + 1 / 2 = 9 / 2 by norm_num]

private theorem fifth_power_mul_length {ε ell : ℝ} (hε : 0 < ε) (hell : 0 ≤ ell) :
    ε ^ (5 : ℕ) * ell =
      (ε ^ (9 / 2 : ℝ) * ell ^ (1 / 2 : ℝ)) * (ε * ell) ^ (1 / 2 : ℝ) := by
  rw [← fourth_power_mul_half hε hell, mul_assoc (ε ^ (4 : ℕ)),
    ← Real.rpow_add_of_nonneg (mul_nonneg hε.le hell)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, pow_succ ε 4]
  ring

/-- The initial pair estimate on a real volume-label interval, with the
mean of the two endpoint heights and with no restriction on the separation. -/
theorem initialPairModulus_segment
    {δ A B D ε : ℝ} {H a₄ : ℝ → ℝ}
    (hδ : 0 < δ) (hr : 0 < 5 * (3 - δ) - 3)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hε : 0 < ε)
    (hH : ∀ z, 0 < H z)
    (hLip : ∀ x y, |H y ^ δ - H x ^ δ| ≤ A * ε * |y - x|)
    (haDiff : Differentiable ℝ a₄)
    (haPrime : ∀ z, |deriv a₄ z| ≤ D * ε ^ (5 : ℕ) * (H z) ^ (5 * (3 - δ) - 3))
    (haBound : ∀ z, |a₄ z| ≤ B * ε ^ (4 : ℕ) * (H z) ^ (4 * (3 - δ)))
    (x y : ℝ) :
    |a₄ y - a₄ x| ≤ initialPairModulusConstant δ A B D * ε ^ (9 / 2 : ℝ) *
      ((H x + H y) / 2) ^ (4 * (3 - δ) - δ / 2) * |y - x| ^ (1 / 2 : ℝ) := by
  let ω := 3 - δ
  let r := 5 * ω - 3
  let p := 4 * ω
  let η := p - δ / 2
  let M := (H x + H y) / 2
  let ell := |y - x|
  let c := ((2 : ℝ) ^ δ + A) ^ δ⁻¹
  let Cshort := D * c ^ r
  let Clong := 2 * B * (2 : ℝ) ^ p
  change |a₄ y - a₄ x| ≤
    initialPairModulusConstant δ A B D * ε ^ (9 / 2 : ℝ) * M ^ η * ell ^ (1 / 2 : ℝ)
  have hM : 0 < M := by dsimp [M]; linarith [hH x, hH y]
  have hell : 0 ≤ ell := abs_nonneg _
  have hxM : H x ≤ 2 * M := by dsimp [M]; linarith [hH y]
  have hyM : H y ≤ 2 * M := by dsimp [M]; linarith [hH x]
  have hp : 0 ≤ p := by dsimp [p, ω]; linarith only [hr]
  have hG : 0 < (2 : ℝ) ^ δ + A := by positivity
  have hc : 0 < c := Real.rpow_pos_of_pos hG _
  have hcPow : c ^ δ = (2 : ℝ) ^ δ + A := Real.rpow_inv_rpow hG.le hδ.ne'
  have hShort0 : 0 ≤ Cshort := mul_nonneg hD (Real.rpow_nonneg hc.le _)
  have hLong0 : 0 ≤ Clong := by dsimp [Clong]; positivity
  have hShortK : Cshort ≤ initialPairModulusConstant δ A B D := by
    change Cshort ≤ 1 + Cshort + Clong
    linarith only [hLong0]
  have hLongK : Clong ≤ initialPairModulusConstant δ A B D := by
    change Clong ≤ 1 + Cshort + Clong
    linarith only [hShort0]
  have raiseConstant {k : ℝ} (hk : k ≤ initialPairModulusConstant δ A B D) :
      k * ε ^ (9 / 2 : ℝ) * M ^ η * ell ^ (1 / 2 : ℝ) ≤
        initialPairModulusConstant δ A B D * ε ^ (9 / 2 : ℝ) *
          M ^ η * ell ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hε.le _))
      (Real.rpow_nonneg hM.le _)) (Real.rpow_nonneg hell _)
  have hMhalf : (M ^ δ) ^ (1 / 2 : ℝ) = M ^ (δ / 2) := by
    rw [← Real.rpow_mul hM.le]
    congr 1
    ring
  by_cases hShort : ε * ell ≤ M ^ δ
  · have hComparable (z : ℝ) (hz : z ∈ uIcc x y) : H z ≤ c * M := by
      have hDist : |z - x| ≤ ell := abs_sub_left_of_mem_uIcc hz
      have hShift : H z ^ δ ≤ H x ^ δ + A * ε * ell := by
        have hd := (le_abs_self (H z ^ δ - H x ^ δ)).trans (hLip x z)
        have hd' := hd.trans (mul_le_mul_of_nonneg_left hDist (mul_nonneg hA hε.le))
        linarith only [hd']
      have hZpow : H z ^ δ ≤ ((2 : ℝ) ^ δ + A) * M ^ δ := by
        calc
          _ ≤ H x ^ δ + A * ε * ell := hShift
          _ ≤ (2 * M) ^ δ + A * M ^ δ :=
            add_le_add (Real.rpow_le_rpow (hH x).le hxM hδ.le)
              (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hShort hA)
          _ = _ := by rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hM.le]; ring
      apply (Real.rpow_le_rpow_iff (hH z).le (mul_nonneg hc.le hM.le) hδ).mp
      rw [Real.mul_rpow hc.le hM.le, hcPow]
      exact hZpow
    have haSegment (z : ℝ) (hz : z ∈ uIcc x y) :
        ‖deriv a₄ z‖ ≤ Cshort * ε ^ (5 : ℕ) * M ^ r := by
      rw [Real.norm_eq_abs]
      calc
        _ ≤ D * ε ^ (5 : ℕ) * (H z) ^ r := haPrime z
        _ ≤ D * ε ^ (5 : ℕ) * (c * M) ^ r :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hH z).le (hComparable z hz) hr.le)
            (mul_nonneg hD (pow_nonneg hε.le _))
        _ = _ := by rw [Real.mul_rpow hc.le hM.le]; dsimp [Cshort]; ring
    have hDelta : |a₄ y - a₄ x| ≤ Cshort * ε ^ (5 : ℕ) * M ^ r * ell := by
      simpa only [Real.norm_eq_abs] using
        (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le
          (fun z _ => haDiff z) haSegment left_mem_uIcc right_mem_uIcc
    have hHalf : (ε * ell) ^ (1 / 2 : ℝ) ≤ M ^ (δ / 2) := by
      rw [← hMhalf]
      exact Real.rpow_le_rpow (mul_nonneg hε.le hell) hShort (by norm_num)
    have hExp : δ / 2 + r = η := by dsimp [r, η, p, ω]; ring
    calc
      |a₄ y - a₄ x| ≤ Cshort * ε ^ (5 : ℕ) * M ^ r * ell := hDelta
      _ = Cshort * (ε ^ (5 : ℕ) * ell) * M ^ r := by ring
      _ = Cshort * (ε ^ (9 / 2 : ℝ) * ell ^ (1 / 2 : ℝ)) *
          (ε * ell) ^ (1 / 2 : ℝ) * M ^ r := by
        rw [fifth_power_mul_length hε hell]
        ring
      _ ≤ Cshort * (ε ^ (9 / 2 : ℝ) * ell ^ (1 / 2 : ℝ)) * M ^ (δ / 2) * M ^ r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHalf
          (mul_nonneg hShort0 (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hell _))))
          (Real.rpow_nonneg hM.le _)
      _ = Cshort * ε ^ (9 / 2 : ℝ) * M ^ η * ell ^ (1 / 2 : ℝ) := by
        calc
          _ = Cshort * ε ^ (9 / 2 : ℝ) * (M ^ (δ / 2) * M ^ r) * ell ^ (1 / 2 : ℝ) := by ring
          _ = _ := by rw [← Real.rpow_add hM, hExp]
      _ ≤ _ := raiseConstant hShortK
  · have hLarge : M ^ δ ≤ ε * ell := (lt_of_not_ge hShort).le
    have hHalf : M ^ (δ / 2) ≤ (ε * ell) ^ (1 / 2 : ℝ) := by
      rw [← hMhalf]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) hLarge (by norm_num)
    have hEndpoint (z : ℝ) (hz : H z ≤ 2 * M) :
        |a₄ z| ≤ B * (2 : ℝ) ^ p * ε ^ (4 : ℕ) * M ^ p := by
      calc
        _ ≤ B * ε ^ (4 : ℕ) * (H z) ^ p := haBound z
        _ ≤ B * ε ^ (4 : ℕ) * (2 * M) ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hH z).le hz hp)
            (mul_nonneg hB (pow_nonneg hε.le _))
        _ = _ := by rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hM.le]; ring
    have hTri : |a₄ y - a₄ x| ≤ |a₄ y| + |a₄ x| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (a₄ y) 0 (a₄ x)
    have hSplit : M ^ p = M ^ η * M ^ (δ / 2) := by
      rw [← Real.rpow_add hM, show η + δ / 2 = p by dsimp [η]; ring]
    calc
      |a₄ y - a₄ x| ≤ |a₄ y| + |a₄ x| := hTri
      _ ≤ (B * (2 : ℝ) ^ p * ε ^ (4 : ℕ) * M ^ p) +
          (B * (2 : ℝ) ^ p * ε ^ (4 : ℕ) * M ^ p) := add_le_add (hEndpoint y hyM) (hEndpoint x hxM)
      _ = Clong * ε ^ (4 : ℕ) * M ^ p := by dsimp [Clong]; ring
      _ = Clong * ε ^ (4 : ℕ) * M ^ η * M ^ (δ / 2) := by
        rw [hSplit, ← mul_assoc]
      _ ≤ Clong * ε ^ (4 : ℕ) * M ^ η * (ε * ell) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hHalf
          (mul_nonneg (mul_nonneg hLong0 (pow_nonneg hε.le _)) (Real.rpow_nonneg hM.le _))
      _ = Clong * ε ^ (9 / 2 : ℝ) * M ^ η * ell ^ (1 / 2 : ℝ) := by
        calc
          _ = Clong * (ε ^ (4 : ℕ) * (ε * ell) ^ (1 / 2 : ℝ)) * M ^ η := by ring
          _ = _ := by rw [fourth_power_mul_half hε hell]; ring
      _ ≤ _ := raiseConstant hLongK

/-- An integer shift of the second endpoint realizes the quotient distance
as the distance between real lifts. -/
theorem exists_shortestPeriodShift (S x y : ℝ) :
    ∃ k : ℤ, |y - (k : ℝ) * S - x| = dist (x : AddCircle S) (y : AddCircle S) := by
  let k : ℤ := round (S⁻¹ * (y - x))
  refine ⟨k, ?_⟩
  rw [dist_comm (x : AddCircle S) (y : AddCircle S), dist_eq_norm,
    ← AddCircle.coe_sub S y x, AddCircle.norm_eq S]
  change |y - (k : ℝ) * S - x| = |y - x - (k : ℝ) * S|
  rw [show y - (k : ℝ) * S - x = y - x - (k : ℝ) * S by ring]

/-- The initial pair estimate using the shorter separation on the volume
label circle. The height and fourth jet are the periodic real lifts. -/
theorem initialPairModulus_periodic
    {S δ A B D ε : ℝ} {H a₄ : ℝ → ℝ}
    (hδ : 0 < δ) (hr : 0 < 5 * (3 - δ) - 3)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hε : 0 < ε)
    (hH : ∀ z, 0 < H z)
    (hLip : ∀ x y, |H y ^ δ - H x ^ δ| ≤ A * ε * |y - x|)
    (haDiff : Differentiable ℝ a₄)
    (haPrime : ∀ z, |deriv a₄ z| ≤ D * ε ^ (5 : ℕ) * (H z) ^ (5 * (3 - δ) - 3))
    (haBound : ∀ z, |a₄ z| ≤ B * ε ^ (4 : ℕ) * (H z) ^ (4 * (3 - δ)))
    (hHPer : Function.Periodic H S) (haPer : Function.Periodic a₄ S)
    (x y : ℝ) :
    |a₄ y - a₄ x| ≤ initialPairModulusConstant δ A B D * ε ^ (9 / 2 : ℝ) *
      ((H x + H y) / 2) ^ (4 * (3 - δ) - δ / 2) *
        (dist (x : AddCircle S) (y : AddCircle S)) ^ (1 / 2 : ℝ) := by
  obtain ⟨k, hArc⟩ := exists_shortestPeriodShift S x y
  let y' := y - (k : ℝ) * S
  have hHy : H y' = H y := hHPer.sub_int_mul_eq k
  have haY : a₄ y' = a₄ y := haPer.sub_int_mul_eq k
  change |y' - x| = dist (x : AddCircle S) (y : AddCircle S) at hArc
  simpa only [hHy, haY, hArc] using
    (initialPairModulus_segment hδ hr hA hB hD hε hH hLip haDiff haPrime haBound x y')

end DropFormation.Manuscript.AppF
