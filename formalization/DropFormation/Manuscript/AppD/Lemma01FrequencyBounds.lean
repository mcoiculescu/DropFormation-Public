import DropFormation.Manuscript.AppC.Lemma04PositiveFrequency
import DropFormation.Manuscript.AppC.Lemma04LargeFrequency
import DropFormation.Manuscript.AppD.Lemma01Symbol

import DropFormation.Manuscript.AppC.Lemma04ZeroFrequency

/-!
# Positive-frequency comparison in Lemma D.1

At zero the Bessel series give the quadratic power. Compactness and strict
positivity handle intermediate frequencies. The large-frequency estimates
from Lemma C.4 give the linear power.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppD.Lemma01FrequencyBounds

open Asymptotics Filter Set
open scoped Topology
open DropFormation.Manuscript.AppA.Lemma04Integral
open DropFormation.Manuscript.AppC.Lemma04Bessel
open DropFormation.Manuscript.AppC.Lemma04ZeroFrequency
open DropFormation.Manuscript.AppC.Lemma04PositiveFrequency
open DropFormation.Manuscript.AppC.Lemma04LargeFrequency
open DropFormation.Manuscript.AppD.Lemma01Symbol

set_option maxHeartbeats 1000000 in
theorem cylinderPsi_compact_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ c > 0, ∃ C > 0, ∀ θ x : ℝ, 0 ≤ θ → θ ≤ 3 / 2 → a ≤ x → x ≤ b →
      c * min (x ^ 2) x ≤ cylinderPsi θ x (besselI0 x) (besselI1 x) ∧
      cylinderPsi θ x (besselI0 x) (besselI1 x) ≤ C * min (x ^ 2) x := by
  let s := Icc (0 : ℝ) (3 / 2) ×ˢ Icc a b
  let ψ : ℝ × ℝ → ℝ := fun p => cylinderPsi p.1 p.2 (besselI0 p.2) (besselI1 p.2)
  let q : ℝ × ℝ → ℝ := fun p => min (p.2 ^ 2) p.2
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  have hf : MapsTo Prod.snd s (Ioi (0 : ℝ)) :=
    fun _ hp => ha.trans_le hp.2.1
  have hω : ContinuousOn (fun p : ℝ × ℝ =>
      cylinderOmega p.2 (besselI0 p.2) (besselI1 p.2)) s :=
    contDiffOn_cylinderOmega.continuousOn.comp continuous_snd.continuousOn hf
  have hBe : ContinuousOn (fun p : ℝ × ℝ =>
      cylinderBe p.2 (besselI0 p.2) (besselI1 p.2)) s :=
    contDiffOn_cylinderBe.continuousOn.comp continuous_snd.continuousOn hf
  have hψ : ContinuousOn ψ s :=
    (continuousOn_const.sub (continuousOn_const.mul hω)).add
      ((continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const)).mul
        (continuousOn_const.sub hBe))
  have hq : ContinuousOn q s := ((continuous_snd.pow 2).min continuous_snd).continuousOn
  have hq_pos (p : ℝ × ℝ) (hp : p ∈ s) : 0 < q p :=
    lt_min (sq_pos_of_pos (hf hp)) (hf hp)
  have hψ_pos (p : ℝ × ℝ) (hp : p ∈ s) : 0 < ψ p :=
    cylinderPsi_positive_at_bessel p.1 p.2 hp.1.1 hp.1.2 (hf hp)
  have hratio : ContinuousOn (fun p => ψ p / q p) s :=
    hψ.div hq fun p hp => (hq_pos p hp).ne'
  have hne : s.Nonempty := ⟨(0, a), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, hab⟩⟩⟩
  obtain ⟨pmin, hpmin, hmin⟩ := hs.exists_isMinOn hne hratio
  obtain ⟨pmax, hpmax, hmax⟩ := hs.exists_isMaxOn hne hratio
  refine ⟨ψ pmin / q pmin, div_pos (hψ_pos _ hpmin) (hq_pos _ hpmin),
    ψ pmax / q pmax, div_pos (hψ_pos _ hpmax) (hq_pos _ hpmax), ?_⟩
  intro θ x hθ₀ hθ₁ hx₀ hx₁
  have hp : (θ, x) ∈ s := ⟨⟨hθ₀, hθ₁⟩, ⟨hx₀, hx₁⟩⟩
  change ψ pmin / q pmin * q (θ, x) ≤ ψ (θ, x) ∧
    ψ (θ, x) ≤ ψ pmax / q pmax * q (θ, x)
  exact ⟨(le_div_iff₀ (hq_pos (θ, x) hp)).mp (hmin hp),
    (div_le_iff₀ (hq_pos (θ, x) hp)).mp (hmax hp)⟩

theorem deriv_cylinderPsi (θ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun y => cylinderPsi θ y (besselI0 y) (besselI1 y)) x =
      -6 * deriv (fun y => cylinderOmega y (besselI0 y) (besselI1 y)) x -
      2 * (θ - 1) * deriv (fun y => cylinderBe y (besselI0 y) (besselI1 y)) x := by
  have hω := (contDiffOn_cylinderOmega.differentiableOn_one x hx).differentiableAt
    (isOpen_Ioi.mem_nhds hx)
  have hBe := (contDiffOn_cylinderBe.differentiableOn_one x hx).differentiableAt
    (isOpen_Ioi.mem_nhds hx)
  have hcap := (hasDerivAt_const x (1 : ℝ)).sub (hω.hasDerivAt.const_mul (6 : ℝ))
  have hstr := ((hasDerivAt_const x (1 : ℝ)).sub hBe.hasDerivAt).const_mul (2 * (θ - 1))
  calc
    _ = (0 - 6 * deriv (fun y => cylinderOmega y (besselI0 y) (besselI1 y)) x) +
        2 * (θ - 1) * (0 - deriv (fun y => cylinderBe y (besselI0 y) (besselI1 y)) x) :=
      (hcap.add hstr).deriv
    _ = _ := by ring

theorem abs_deriv_cylinderPsi_le {θ x : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 3 / 2)
    (hx : 0 < x) :
    |deriv (fun y => cylinderPsi θ y (besselI0 y) (besselI1 y)) x| ≤
      6 * |deriv (fun y => cylinderOmega y (besselI0 y) (besselI1 y)) x| +
      2 * |deriv (fun y => cylinderBe y (besselI0 y) (besselI1 y)) x| := by
  rw [deriv_cylinderPsi θ hx]
  let ω' := deriv (fun y => cylinderOmega y (besselI0 y) (besselI1 y)) x
  let Be' := deriv (fun y => cylinderBe y (besselI0 y) (besselI1 y)) x
  have hθ : |2 * (θ - 1)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ |(-6 : ℝ) * ω'| + |-(2 * (θ - 1) * Be')| := abs_add_le _ _
    _ = 6 * |ω'| + |2 * (θ - 1)| * |Be'| := by
      rw [abs_neg, abs_mul, abs_mul]
      norm_num
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hθ (abs_nonneg _)) _

theorem cylinderPsi_compact_deriv_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ θ x : ℝ, 0 ≤ θ → θ ≤ 3 / 2 → a ≤ x → x ≤ b →
      |x * deriv (fun y => cylinderPsi θ y (besselI0 y) (besselI1 y)) x| ≤
        C * min (x ^ 2) x := by
  obtain ⟨_, _, M, hM, hB⟩ := compact_cylinder_bounds ha hab
  have hb : 0 < b := ha.trans_le hab
  have hq : 0 < min (a ^ 2) a := lt_min (sq_pos_of_pos ha) ha
  refine ⟨6 * M * b / min (a ^ 2) a, by positivity, ?_⟩
  intro θ x hθ₀ hθ₁ hx₀ hx₁
  have hx : 0 < x := ha.trans_le hx₀
  let ω := fun y => cylinderOmega y (besselI0 y) (besselI1 y)
  let Be := fun y => cylinderBe y (besselI0 y) (besselI1 y)
  have hderivs : |deriv ω x| + |deriv Be x| ≤ M := by
    have hb' : |ω x| + |deriv ω x| + |Be x| + |deriv Be x| ≤ M := (hB x ⟨hx₀, hx₁⟩).2
    linarith [abs_nonneg (ω x), abs_nonneg (Be x)]
  have hweighted : 6 * |deriv ω x| + 2 * |deriv Be x| ≤ 6 * M := by
    linarith [abs_nonneg (deriv Be x)]
  have hmin : min (a ^ 2) a ≤ min (x ^ 2) x :=
    min_le_min (pow_le_pow_left₀ ha.le hx₀ 2) hx₀
  calc
    _ = x * |deriv (fun y => cylinderPsi θ y (besselI0 y) (besselI1 y)) x| := by
      rw [abs_mul, abs_of_pos hx]
    _ ≤ x * (6 * M) := mul_le_mul_of_nonneg_left
      ((abs_deriv_cylinderPsi_le hθ₀ hθ₁ hx).trans hweighted) hx.le
    _ ≤ b * (6 * M) := mul_le_mul_of_nonneg_right hx₁ (by positivity)
    _ = 6 * M * b / min (a ^ 2) a * min (a ^ 2) a := by
      rw [div_mul_cancel₀ _ hq.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)

theorem cylinderPsi_tail_bounds :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ θ x : ℝ, 0 ≤ θ → θ ≤ 3 / 2 → R ≤ x →
      2 * min (x ^ 2) x ≤ cylinderPsi θ x (besselI0 x) (besselI1 x) ∧
      cylinderPsi θ x (besselI0 x) (besselI1 x) ≤ 4 * min (x ^ 2) x := by
  obtain ⟨A, hA⟩ := isBigO_iff.mp cylinderOmega_plus_half_id
  obtain ⟨B, hB⟩ := isBigO_iff.mp cylinderBe_inv_id
  obtain ⟨rA, hrA⟩ := eventually_atTop.mp hA
  obtain ⟨rB, hrB⟩ := eventually_atTop.mp hB
  let M : ℝ := 1 + 6 * |A| + 2 * (1 + |B|)
  let R := max (max rA rB) (max 1 M)
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨R, hR₁, ?_⟩
  intro θ x hθ₀ hθ₁ hx
  have h1 : 1 ≤ x := hR₁.trans hx
  have hpos : 0 < x := zero_lt_one.trans_le h1
  have hMx : M ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  let ω := cylinderOmega x (besselI0 x) (besselI1 x)
  let Be := cylinderBe x (besselI0 x) (besselI1 x)
  have hA' : |ω + x / 2| ≤ |A| := by
    have hxA : rA ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
    exact (by simpa only [ω, Real.norm_eq_abs, abs_one, mul_one] using hrA x hxA :
      |ω + x / 2| ≤ A).trans (le_abs_self A)
  have hB' : |Be| ≤ |B| := by
    have hxB : rB ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
    have hInv : ‖x⁻¹‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact inv_le_one_of_one_le₀ h1
    calc
      |Be| ≤ B * ‖x⁻¹‖ := by simpa only [Be, Real.norm_eq_abs] using hrB x hxB
      _ ≤ |B| * 1 :=
        mul_le_mul (le_abs_self B) hInv (norm_nonneg _) (abs_nonneg _)
      _ = |B| := mul_one _
  have hθ : |2 * (θ - 1)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hCap : |1 - 6 * (ω + x / 2)| ≤ 1 + 6 * |A| := calc
    _ ≤ |(1 : ℝ)| + |-(6 * (ω + x / 2))| := abs_add_le _ _
    _ ≤ _ := by simpa only [abs_one, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
        using add_le_add_right (mul_le_mul_of_nonneg_left hA' (by norm_num : (0 : ℝ) ≤ 6)) 1
  have hStr : |1 - Be| ≤ 1 + |B| := calc
    _ ≤ |(1 : ℝ)| + |-Be| := abs_add_le _ _
    _ ≤ _ := by simpa only [abs_one, abs_neg] using add_le_add_right hB' 1
  have hErr : |cylinderPsi θ x (besselI0 x) (besselI1 x) - 3 * x| ≤ M := calc
    _ = |(1 - 6 * (ω + x / 2)) + 2 * (θ - 1) * (1 - Be)| := by
      congr 1
      dsimp [cylinderPsi, ω, Be]
      ring
    _ ≤ |1 - 6 * (ω + x / 2)| + |2 * (θ - 1) * (1 - Be)| := abs_add_le _ _
    _ ≤ M := by
      rw [abs_mul]
      exact add_le_add hCap (mul_le_mul hθ hStr (abs_nonneg _) (by norm_num))
  rw [min_eq_right (by nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr h1)] : x ≤ x ^ 2)]
  have h := abs_le.mp hErr
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem cylinderPsi_small_frequency_bounds :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ M > 0, ∀ x ∈ Ioc (0 : ℝ) a, ∀ θ ∈ Icc (0 : ℝ) (3 / 2),
      (1 / 9) * x ^ 2 ≤ cylinderPsi θ x (besselI0 x) (besselI1 x) ∧
        cylinderPsi θ x (besselI0 x) (besselI1 x) ≤ M * x ^ 2 := by
  have hnear : {x | x * besselI0 x / besselI1 x < 3} ∈ 𝓝[>] (0 : ℝ) :=
    tendsto_besselRatio_two (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3))
  obtain ⟨r, hr, hratio⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  let S := ∑' n : ℕ, 1 / (n.factorial : ℝ)
  have hS : 0 ≤ S := tsum_nonneg (fun _ => by positivity)
  refine ⟨min r 1, ⟨lt_min hr zero_lt_one, min_le_right _ _⟩, 9 * (S / 2) + 3, by positivity, ?_⟩
  intro x hx θ hθ
  have hx0 := hx.1
  have hx1 := hx.2.trans (min_le_right _ _)
  have hx2 : x ≤ 2 := hx1.trans (by norm_num)
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : θ ≤ 3 / 2 := hθ.2
  let v := x * besselI0 x / besselI1 x
  let Δ := cylinderDenominator x (besselI0 x) (besselI1 x) / besselI1 x ^ 2
  let ψ := cylinderPsi θ x (besselI0 x) (besselI1 x)
  let A := (2 - θ) * v + 1 + θ
  have hv₂ : 2 ≤ v := two_le_besselRatio hx0
  have hv₃ : v ≤ 3 := (hratio ⟨hx0, hx.2.trans (min_le_left _ _)⟩).le
  have hv0 : 0 ≤ v := by linarith
  have hθa : 0 ≤ 2 - θ := by linarith
  have hA0 : 0 ≤ A := by
    dsimp [A]
    linarith [mul_nonneg hθa hv0, hθ0]
  have hA9 : A ≤ 9 := by
    have hA : (2 - θ) * v ≤ 2 * 3 :=
      mul_le_mul (by linarith [hθ.1]) hv₃ hv0 (by norm_num)
    dsimp [A]
    linarith [hθ.2]
  have hΔ : Δ = v ^ 2 - x ^ 2 - 1 :=
    cylinderDenominator_over_sq x (besselI0 x) (besselI1 x) (besselI1_pos hx0).ne'
  have hΔ1 : 1 ≤ Δ := by
    rw [hΔ]
    nlinarith [sq_nonneg (v - 2), mul_nonneg hx0.le (sub_nonneg.mpr hx1)]
  have hΔ9 : Δ ≤ 9 := by
    rw [hΔ]
    nlinarith [mul_nonneg hv0 (sub_nonneg.mpr hv₃)]
  have hψ : 0 ≤ ψ :=
    (cylinderPsi_positive_at_bessel θ x hθ.1 hθ.2 hx0).le
  have hfactor : Δ * ψ = (v - 2) * A + (1 + θ) * x ^ 2 :=
    cylinderPsi_factor θ x (besselI0 x) (besselI1 x)
      (besselI1_pos hx0).ne' (cylinderDenominator_pos hx0).ne'
  have hval : 0 ≤ v - 2 := sub_nonneg.mpr hv₂
  have hvnear : v - 2 ≤ S / 2 * x ^ 2 := by
    simpa [v, S, div_mul_eq_mul_div] using besselRatio_sub_two_le hx0 hx2
  have hquad : x ^ 2 ≤ (1 + θ) * x ^ 2 := by
    have h : 1 ≤ 1 + θ := by linarith [hθ.1]
    simpa using mul_le_mul_of_nonneg_right h (sq_nonneg x)
  have hquad' : (1 + θ) * x ^ 2 ≤ 3 * x ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [hθ.2]) (sq_nonneg x)
  have hlo : x ^ 2 ≤ 9 * ψ := calc
    _ ≤ (v - 2) * A + (1 + θ) * x ^ 2 :=
      hquad.trans (le_add_of_nonneg_left (mul_nonneg hval hA0))
    _ = Δ * ψ := hfactor.symm
    _ ≤ 9 * ψ := mul_le_mul_of_nonneg_right hΔ9 hψ
  have hhi : ψ ≤ (9 * (S / 2) + 3) * x ^ 2 := calc
    _ ≤ Δ * ψ := by simpa using mul_le_mul_of_nonneg_right hΔ1 hψ
    _ = (v - 2) * A + (1 + θ) * x ^ 2 := hfactor
    _ ≤ (S / 2 * x ^ 2) * 9 + 3 * x ^ 2 :=
      add_le_add (mul_le_mul hvnear hA9 hA0 (by positivity)) hquad'
    _ = _ := by ring
  exact ⟨by linarith, hhi⟩

theorem cylinderPsi_frequency_bounds :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ θ x : ℝ, 0 ≤ θ → θ ≤ 3 / 2 → 0 < x →
      c * min (x ^ 2) x ≤ cylinderPsi θ x (besselI0 x) (besselI1 x) ∧
        cylinderPsi θ x (besselI0 x) (besselI1 x) ≤ C * min (x ^ 2) x := by
  obtain ⟨a, ha, M, hM, hsmall⟩ := cylinderPsi_small_frequency_bounds
  obtain ⟨R, hR, htail⟩ := cylinderPsi_tail_bounds
  have haR : a ≤ R := ha.2.trans hR
  obtain ⟨c₀, hc₀, C₀, hC₀, hmid⟩ := cylinderPsi_compact_bounds ha.1 haR
  let c := min (1 / 9 : ℝ) (min c₀ 2)
  let C := max M (max C₀ 4)
  have hc : 0 < c := lt_min (by norm_num) (lt_min hc₀ (by norm_num))
  have hC : 0 < C := hM.trans_le (le_max_left _ _)
  refine ⟨c, hc, C, hC, ?_⟩
  intro θ x hθ0 hθ1 hx
  have hmin : 0 ≤ min (x ^ 2) x := le_min (sq_nonneg x) hx.le
  have weaken {c' C' : ℝ} (hcc : c ≤ c') (hCC : C' ≤ C)
      (h : c' * min (x ^ 2) x ≤ cylinderPsi θ x (besselI0 x) (besselI1 x) ∧
        cylinderPsi θ x (besselI0 x) (besselI1 x) ≤ C' * min (x ^ 2) x) :
      c * min (x ^ 2) x ≤ cylinderPsi θ x (besselI0 x) (besselI1 x) ∧
        cylinderPsi θ x (besselI0 x) (besselI1 x) ≤ C * min (x ^ 2) x :=
    ⟨(mul_le_mul_of_nonneg_right hcc hmin).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right hCC hmin)⟩
  by_cases hxa : x ≤ a
  · have hxx : x ^ 2 ≤ x := by
      nlinarith [mul_nonneg hx.le (sub_nonneg.mpr (hxa.trans ha.2))]
    apply weaken (min_le_left _ _) (le_max_left _ _)
    simpa [min_eq_left hxx] using hsmall x ⟨hx, hxa⟩ θ ⟨hθ0, hθ1⟩
  by_cases hRx : R ≤ x
  · exact weaken ((min_le_right _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (htail θ x hθ0 hθ1 hRx)
  · exact weaken ((min_le_right _ _).trans (min_le_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
      (hmid θ x hθ0 hθ1 (le_of_not_ge hxa) (le_of_not_ge hRx))

end DropFormation.Manuscript.AppD.Lemma01FrequencyBounds
