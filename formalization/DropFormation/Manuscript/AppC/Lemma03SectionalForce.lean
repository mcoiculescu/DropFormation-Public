import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# An integrable constant sectional force is zero

Testing with axial translations multiplied by a compact scalar function
shows that the distributional axial derivative of the sectional force
vanishes. A square-integrable sectional force on the whole line then
vanishes almost everywhere.
-/

namespace DropFormation.Manuscript.AppC.Lemma03SectionalForce

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Interval

private theorem exists_compact_primitive {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hqK : HasCompactSupport q) (hIntegral : (∫ x, q x) = 0) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ HasCompactSupport P ∧ deriv P = q := by
  obtain ⟨a, ha⟩ := hqK.bddBelow
  obtain ⟨b, hb⟩ := hqK.bddAbove
  let A := min a b - 1
  let B := max a b + 1
  let P (x : ℝ) := ∫ t in A..x, q t
  have hD (x : ℝ) : HasDerivAt P (q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable A x)
      hq.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuous.continuousAt
  have hd : deriv P = q := funext fun x => (hD x).deriv
  have hP : ContDiff ℝ ∞ P := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hD x).differentiableAt, by rwa [hd]⟩
  refine ⟨P, hP, HasCompactSupport.of_support_subset_isCompact (K := Icc A B) isCompact_Icc ?_, hd⟩
  intro x hx
  by_contra hOutside
  have hA : A < a := by dsimp [A]; linarith [min_le_left a b]
  have hB : b < B := by dsimp [B]; linarith [le_max_right a b]
  rcases not_and_or.mp hOutside with hLeft | hRight
  · apply hx
    have hxA : x ≤ A := le_of_lt (lt_of_not_ge hLeft)
    have hZero : EqOn q (fun _ => 0) [[A, x]] := by
      intro y hy
      rw [uIcc_comm, uIcc_of_le hxA] at hy
      exact image_eq_zero_of_notMem_tsupport fun hz => (not_lt_of_ge (ha hz)) (hy.2.trans_lt hA)
    change (∫ t in A..x, q t) = 0
    rw [intervalIntegral.integral_congr hZero, intervalIntegral.integral_zero]
  · apply hx
    have hBx : B < x := lt_of_not_ge hRight
    have hAx : A ≤ x := by
      dsimp only [A, B] at hBx ⊢
      linarith [min_le_left a b, le_max_left a b]
    change (∫ t in A..x, q t) = 0
    rw [intervalIntegral.integral_of_le hAx, setIntegral_eq_integral_of_forall_compl_eq_zero,
      hIntegral]
    intro y hy
    exact image_eq_zero_of_notMem_tsupport fun hz =>
      hy ⟨hA.trans_le (ha hz), (hb hz).trans (hB.trans hBx).le⟩

theorem sectionalForce_ae_zero {F : ℝ → ℝ} (hF : MemLp F 2 volume)
    (hWeak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, deriv φ x * F x) = 0) : F =ᵐ[volume] fun _ => 0 := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let β := bump.normed (volume : Measure ℝ)
  have hβ : ContDiff ℝ ∞ β := bump.contDiff_normed
  have hβK : HasCompactSupport β := bump.hasCompactSupport_normed
  have hβMean : (∫ x, β x) = 1 := bump.integral_normed
  let c := ∫ x, β x * F x
  have hPair (φ : ℝ → ℝ) (hφ : Continuous φ) (hφK : HasCompactSupport φ) :
      Integrable (fun x => φ x * F x) :=
    (hφ.memLp_of_hasCompactSupport (p := 2) hφK).integrable_mul hF
  have hConst : F =ᵐ[volume] fun _ => c := by
    have hLocal : LocallyIntegrable (fun x => F x - c) volume :=
      (hF.locallyIntegrable (by norm_num)).sub (locallyIntegrable_const c)
    have he := ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal (fun φ hφ hφK => by
      let m := ∫ x, φ x
      let q := φ - m • β
      have hq : ContDiff ℝ ∞ q := hφ.sub (contDiff_const.smul hβ)
      have hscaled : HasCompactSupport (fun x => m * β x) := hβK.mul_left
      have hqK : HasCompactSupport q := hφK.sub hscaled
      have hqMean : (∫ x, q x) = 0 := by
        change (∫ x, φ x - m * β x) = 0
        rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφK)
          ((hβ.continuous.integrable_of_hasCompactSupport hβK).const_mul m),
          integral_const_mul, hβMean, mul_one, sub_self]
      obtain ⟨P, hP, hPK, hD⟩ := exists_compact_primitive hq hqK hqMean
      have hEq := hWeak P hP hPK
      rw [hD] at hEq
      change (∫ x, (φ x - m * β x) * F x) = 0 at hEq
      simp_rw [sub_mul, mul_assoc m] at hEq
      rw [integral_sub (hPair φ hφ.continuous hφK)
        ((hPair β hβ.continuous hβK).const_mul m), integral_const_mul] at hEq
      change (∫ x, φ x * (F x - c)) = 0
      simp_rw [mul_sub]
      exact (integral_sub (hPair φ hφ.continuous hφK)
        ((hφ.continuous.integrable_of_hasCompactSupport hφK).mul_const c)).trans (by
          rw [integral_mul_const]
          exact hEq))
    exact he.mono fun _ hx => sub_eq_zero.mp hx
  have hC : MemLp (fun _ : ℝ => c) 2 volume := hF.ae_eq hConst
  have hAlt := (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp hC
  have hInfinite : ¬ (volume : Measure ℝ) univ < (⊤ : ℝ≥0∞) := not_lt_of_ge Real.volume_univ.ge
  have hc0 : c = 0 := hAlt.resolve_right hInfinite
  rw [hc0] at hConst
  exact hConst

end DropFormation.Manuscript.AppC.Lemma03SectionalForce
