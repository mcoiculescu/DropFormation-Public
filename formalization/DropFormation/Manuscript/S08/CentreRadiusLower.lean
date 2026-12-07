import DropFormation.Manuscript.S08.CentreResponse
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Radius lower bound in the rescaled fixed-label coordinates

The physical lower bound of §8 is expressed with the periodic label
distance. On the centered period this distance is the absolute signed
displacement, and the scale estimates give a uniform Japanese-bracket bound.
-/

namespace DropFormation.Manuscript.S08.CentreRadiusLower

open Filter Set
open scoped Topology
open CentreResponse

/-- On the rescaled signed period, the circle distance is the absolute
displacement from the central label. -/
theorem dist_rescaledCentre_eq {S ell sStar y : ℝ}
    (hS : 0 < S) (hell : 0 < ell) (hy : y ∈ centreWindow S ell) :
    dist ((sStar + ell * y : ℝ) : AddCircle S) (sStar : AddCircle S) = ell * |y| := by
  have hyAbs : |y| < S / (2 * ell) := abs_lt.mpr hy
  have hLe : |ell * y| ≤ |S| / 2 := by
    rw [abs_mul, abs_of_pos hell, abs_of_pos hS]
    calc
      ell * |y| ≤ ell * (S / (2 * ell)) := mul_le_mul_of_nonneg_left hyAbs.le hell.le
      _ = S / 2 := by field_simp [hell.ne']
  rw [dist_eq_norm, AddCircle.coe_add, add_sub_cancel_left,
    (AddCircle.norm_coe_eq_abs_iff S hS.ne').mpr hLe, abs_mul, abs_of_pos hell]

/-- The rescaled radius lower bound required by the fixed-label response. -/
theorem rescaledRadius_ge_japaneseBracket {S δ c A B τ ell m sStar y : ℝ} {H : ℝ → ℝ}
    (hS : 0 < S) (hδ : 0 < δ) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hτ : 0 < τ) (hell : 0 < ell) (hm : 0 < m)
    (hEll : A * τ ^ δ ≤ ell) (hMass : m ≤ B * τ)
    (hHeight : ∀ s : ℝ, c * (τ ^ δ + dist (s : AddCircle S) (sStar : AddCircle S)) ^
      (1 / δ : ℝ) ≤ H s)
    (hy : y ∈ centreWindow S ell) :
    (c * (min 1 A) ^ (1 / δ : ℝ) / B) * Real.sqrt (1 + y ^ 2) ^ (1 / δ : ℝ) ≤
      H (sStar + ell * y) / m := by
  let k := min 1 A
  let J := Real.sqrt (1 + y ^ 2)
  have hk : 0 < k := lt_min zero_lt_one hA
  have hJ₀ : 0 ≤ J := Real.sqrt_nonneg _
  have hJ : J ≤ 1 + |y| := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [abs_nonneg y, sq_abs y]
  have hτδ : 0 < τ ^ δ := Real.rpow_pos_of_pos hτ _
  have hOne : τ ^ δ * k ≤ τ ^ δ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 A) hτδ.le
  have hScale : τ ^ δ * k ≤ ell :=
    (mul_le_mul_of_nonneg_left (min_le_right 1 A) hτδ.le).trans (by simpa only [mul_comm] using hEll)
  have hBound : (τ ^ δ * k) * J ≤ τ ^ δ + ell * |y| := by
    calc
      _ ≤ (τ ^ δ * k) * (1 + |y|) := mul_le_mul_of_nonneg_left hJ (mul_nonneg hτδ.le hk.le)
      _ = τ ^ δ * k + (τ ^ δ * k) * |y| := by ring
      _ ≤ _ := add_le_add hOne (mul_le_mul_of_nonneg_right hScale (abs_nonneg y))
  have hPower : ((τ ^ δ * k) * J) ^ (1 / δ : ℝ) =
      τ * k ^ (1 / δ : ℝ) * J ^ (1 / δ : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg hτδ.le hk.le) hJ₀, Real.mul_rpow hτδ.le hk.le,
      ← Real.rpow_mul hτ.le, show δ * (1 / δ) = 1 by field_simp [hδ.ne'], Real.rpow_one]
  have hPowerBound := Real.rpow_le_rpow (mul_nonneg (mul_nonneg hτδ.le hk.le) hJ₀)
    hBound (by positivity : 0 ≤ (1 / δ : ℝ))
  rw [hPower] at hPowerBound
  have hLocal := hHeight (sStar + ell * y)
  rw [dist_rescaledCentre_eq (sStar := sStar) hS hell hy] at hLocal
  apply (le_div_iff₀ hm).mpr
  change (c * k ^ (1 / δ : ℝ) / B * J ^ (1 / δ : ℝ)) * m ≤ H (sStar + ell * y)
  calc
    _ ≤ (c * k ^ (1 / δ : ℝ) / B * J ^ (1 / δ : ℝ)) * (B * τ) :=
      mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = c * (τ * k ^ (1 / δ : ℝ) * J ^ (1 / δ : ℝ)) := by
      field_simp [hB.ne']
    _ ≤ c * (τ ^ δ + ell * |y|) ^ (1 / δ : ℝ) :=
      mul_le_mul_of_nonneg_left hPowerBound hc.le
    _ ≤ _ := hLocal

/-- Scale estimates valid near the terminal time give a single positive
constant for the rescaled radius bound throughout the signed window. -/
theorem eventually_exists_rescaledRadius_ge_japaneseBracket {ι : Type*}
    {l : Filter ι} {S δ c A B sStar : ℝ} {τ ell m : ι → ℝ} {H : ι → ℝ → ℝ}
    (hS : 0 < S) (hδ : 0 < δ) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hScales : ∀ᶠ t in l, 0 < τ t ∧ 0 < ell t ∧ 0 < m t ∧
      A * (τ t) ^ δ ≤ ell t ∧ m t ≤ B * τ t)
    (hHeight : ∀ᶠ t in l, ∀ s : ℝ, c *
      ((τ t) ^ δ + dist (s : AddCircle S) (sStar : AddCircle S)) ^ (1 / δ : ℝ) ≤ H t s) :
    ∃ C > 0, ∀ᶠ t in l, ∀ y ∈ centreWindow S (ell t),
      C * Real.sqrt (1 + y ^ 2) ^ (1 / δ : ℝ) ≤ H t (sStar + ell t * y) / m t := by
  refine ⟨c * (min 1 A) ^ (1 / δ : ℝ) / B,
    div_pos (mul_pos hc (Real.rpow_pos_of_pos (lt_min zero_lt_one hA) _)) hB, ?_⟩
  filter_upwards [hScales, hHeight] with t ht hLower
  intro y hy
  exact rescaledRadius_ge_japaneseBracket hS hδ hc hA hB ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1
    ht.2.2.2.2 hLower hy

/-- The late-time radius bound uses the mass clock in the radius term and
the physical time in the scale comparison. -/
theorem eventually_exists_rescaledRadius_ge_japaneseBracket_of_massClock {ι : Type*}
    {l : Filter ι} {S δ c A B χ sStar : ℝ} {τ ell m : ι → ℝ} {H : ι → ℝ → ℝ}
    (hS : 0 < S) (hδ : 0 < δ) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) (hχ : 0 < χ)
    (hScales : ∀ᶠ t in l, 0 < τ t ∧ 0 < ell t ∧ 0 < m t ∧
      A * (τ t) ^ δ ≤ ell t ∧ m t ≤ B * τ t)
    (hHeight : ∀ᶠ t in l, ∀ s : ℝ, c *
      ((m t / χ) ^ δ + dist (s : AddCircle S) (sStar : AddCircle S)) ^ (1 / δ : ℝ) ≤ H t s) :
    ∃ C > 0, ∀ᶠ t in l, ∀ y ∈ centreWindow S (ell t),
      C * Real.sqrt (1 + y ^ 2) ^ (1 / δ : ℝ) ≤ H t (sStar + ell t * y) / m t := by
  let β := B / χ
  let A' := A / β ^ δ
  have hβ : 0 < β := div_pos hB hχ
  have hβPow : 0 < β ^ δ := Real.rpow_pos_of_pos hβ _
  have hA' : 0 < A' := div_pos hA hβPow
  refine eventually_exists_rescaledRadius_ge_japaneseBracket
    (τ := fun t => m t / χ) hS hδ hc hA' hχ ?_ hHeight
  filter_upwards [hScales] with t ht
  obtain ⟨hτ, hell, hm, hlower, hupper⟩ := ht
  have hclock : 0 < m t / χ := div_pos hm hχ
  have hclock_upper : m t / χ ≤ β * τ t := by
    calc
      _ ≤ (B * τ t) / χ := div_le_div_of_nonneg_right hupper hχ.le
      _ = _ := by
        dsimp only [β]
        ring
  have hp := Real.rpow_le_rpow hclock.le hclock_upper hδ.le
  rw [Real.mul_rpow hβ.le hτ.le] at hp
  have hell' : A' * (m t / χ) ^ δ ≤ ell t := by
    calc
      _ ≤ A' * (β ^ δ * (τ t) ^ δ) := mul_le_mul_of_nonneg_left hp hA'.le
      _ = A * (τ t) ^ δ := by
        dsimp only [A']
        rw [← mul_assoc, div_mul_cancel₀ _ hβPow.ne']
      _ ≤ _ := hlower
  have hm' : m t ≤ χ * (m t / χ) :=
    le_of_eq (by rw [mul_comm χ, div_mul_cancel₀ _ hχ.ne'])
  exact ⟨hclock, hell, hm, hell', hm'⟩

/-- Dropping the mass-clock term gives the exterior radius bound in Proposition G.1. -/
theorem eventually_radius_ge_periodicDistance_of_massClock {ι : Type*}
    {l : Filter ι} {S δ c χ sStar : ℝ} {m : ι → ℝ} {H : ι → ℝ → ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hχ : 0 < χ)
    (hm : ∀ᶠ t in l, 0 ≤ m t)
    (hHeight : ∀ᶠ t in l, ∀ s : ℝ, c *
      ((m t / χ) ^ δ + dist (s : AddCircle S) (sStar : AddCircle S)) ^ (1 / δ : ℝ) ≤ H t s) :
    ∀ᶠ t in l, ∀ s : ℝ,
      c * dist (s : AddCircle S) (sStar : AddCircle S) ^ (1 / δ : ℝ) ≤ H t s := by
  filter_upwards [hm, hHeight] with t ht hLower s
  have hClock : 0 ≤ (m t / χ) ^ δ :=
    Real.rpow_nonneg (div_nonneg ht hχ.le) _
  have hDist : 0 ≤ dist (s : AddCircle S) (sStar : AddCircle S) := dist_nonneg
  have hBound : dist (s : AddCircle S) (sStar : AddCircle S) ≤
      (m t / χ) ^ δ + dist (s : AddCircle S) (sStar : AddCircle S) :=
    le_add_of_nonneg_left hClock
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hDist hBound (by positivity)) hc.le).trans
    (hLower s)

/-- Positive physical-time scale limits supply the comparisons for the mass-clock bound. -/
theorem eventually_exists_rescaledRadius_ge_japaneseBracket_of_limits
    {T S δ c χ lengthScale sStar : ℝ} {ell m : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hS : 0 < S) (hδ : 0 < δ) (hc : 0 < c) (hχ : 0 < χ) (hLengthScale : 0 < lengthScale)
    (hMass : Tendsto (fun t => m t / (T - t)) (𝓝[<] T) (𝓝 χ))
    (hLength : Tendsto (fun t => ell t / (T - t) ^ δ) (𝓝[<] T) (𝓝 lengthScale))
    (hHeight : ∀ᶠ t in 𝓝[<] T, ∀ s : ℝ, c *
      ((m t / χ) ^ δ + dist (s : AddCircle S) (sStar : AddCircle S)) ^ (1 / δ : ℝ) ≤ H t s) :
    ∃ C > 0, ∀ᶠ t in 𝓝[<] T, ∀ y ∈ centreWindow S (ell t),
      C * Real.sqrt (1 + y ^ 2) ^ (1 / δ : ℝ) ≤ H t (sStar + ell t * y) / m t := by
  let A := lengthScale / 2
  let B := χ + 1
  have hA : 0 < A := half_pos hLengthScale
  have hB : 0 < B := by positivity
  refine eventually_exists_rescaledRadius_ge_japaneseBracket_of_massClock
    (τ := fun t => T - t) hS hδ hc hA hB hχ ?_ hHeight
  have hTime : ∀ᶠ t in 𝓝[<] T, t < T := self_mem_nhdsWithin
  have hmPos := hMass.eventually (Ioi_mem_nhds hχ)
  have hmUpper := hMass.eventually (Iio_mem_nhds (lt_add_one χ))
  have hellLower := hLength.eventually (Ioi_mem_nhds (half_lt_self hLengthScale))
  filter_upwards [hTime, hmPos, hmUpper, hellLower] with t ht hm₀ hmU hellL
  have hτ : 0 < T - t := sub_pos.mpr ht
  have hτδ : 0 < (T - t) ^ δ := Real.rpow_pos_of_pos hτ _
  have hM : 0 < m t := by
    simpa only [zero_mul] using (lt_div_iff₀ hτ).mp hm₀
  have hL : A * (T - t) ^ δ < ell t := (lt_div_iff₀ hτδ).mp hellL
  have hU : m t < B * (T - t) := (div_lt_iff₀ hτ).mp hmU
  exact ⟨hτ, (mul_pos hA hτδ).trans hL, hM, hL.le, hU.le⟩

end DropFormation.Manuscript.S08.CentreRadiusLower
