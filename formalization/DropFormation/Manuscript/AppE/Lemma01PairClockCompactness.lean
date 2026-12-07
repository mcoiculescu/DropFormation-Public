import DropFormation.Manuscript.AppE.Lemma01PairClock
import DropFormation.Manuscript.AppE.Lemma01PairScalarHistory

/-!
# The actual first-label clock limits

The two scalar compactness hypotheses come from the physical radius and
minimum laws on the closed histories and their uniform length bound.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairClockCompactness

open Filter Set
open Lemma01PairClock Lemma01PairCompactness Lemma01PairScalarHistory

/-- The first-label radius and minimum ratio have locally uniform limits.
The radius stays in the same explicit positive interval. -/
theorem exists_firstLabelClock_limits {a Hstar : ℕ → ℝ}
    {H m G χp : ℕ → ℝ → ℝ} {T₀ A B : ℝ}
    (ha : ∀ n, a n ∈ Icc (-T₀) 0) (hA : 0 ≤ A)
    (hH : ∀ n t, t ∈ Icc (a n) 0 → 0 < H n t) (hEnd : ∀ n, H n 0 = Hstar n)
    (hMin : ∀ n t, t ∈ Icc (a n) 0 → 0 ≤ m n t ∧ m n t ≤ H n t)
    (hRate : ∀ n t, t ∈ Icc (a n) 0 → |G n t| ≤ A)
    (hChi : ∀ n t, t ∈ Icc (a n) 0 → |χp n t| ≤ B)
    (hD : ∀ n t, t ∈ Icc (a n) 0 →
      HasDerivWithinAt (H n) (H n t * G n t) (Icc (a n) 0) t)
    (hmD : ∀ n t, t ∈ Icc (a n) 0 →
      HasDerivWithinAt (m n) (-(H n t * χp n t)) (Icc (a n) 0) t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ rLimit mLimit : ℝ → ℝ,
      Continuous rLimit ∧ Continuous mLimit ∧
      TendstoLocallyUniformly (fun n t =>
        (H (φ n) (historyTime (a (φ n)) t) / Hstar (φ n)) ^ (3 : ℕ)) rLimit atTop ∧
      TendstoLocallyUniformly (fun n t =>
        m (φ n) (historyTime (a (φ n)) t) / H (φ n) (historyTime (a (φ n)) t)) mLimit atTop ∧
      (∀ t, rLimit t ∈ Icc (Real.exp (-(3 * A * T₀))) (Real.exp (3 * A * T₀))) ∧
      ∀ t, mLimit t ∈ Icc (0 : ℝ) 1 := by
  have hTime (n : ℕ) : 3 * A * (-a n) ≤ 3 * A * T₀ :=
    mul_le_mul_of_nonneg_left (by linarith only [(ha n).1]) (by positivity)
  have hRadius (n : ℕ) (t : ℝ) (ht : t ∈ Icc (a n) 0) :
      (H n t / Hstar n) ^ (3 : ℕ) ∈ Icc (Real.exp (-(3 * A * T₀))) (Real.exp (3 * A * T₀)) := by
    have h := radius_bounds_in_firstLabelClock (T := -a n) (neg_nonneg.mpr (ha n).2) hA
      (by simpa only [neg_neg] using hH n) (hEnd n)
      (by simpa only [neg_neg] using hD n) (by simpa only [neg_neg] using hRate n)
      t (by simpa only [neg_neg] using ht)
    exact ⟨(Real.exp_le_exp.mpr (neg_le_neg (hTime n))).trans h.1,
      h.2.trans (Real.exp_le_exp.mpr (hTime n))⟩
  have hRadiusLip (n : ℕ) (t u : ℝ) (ht : t ∈ Icc (a n) 0) (hu : u ∈ Icc (a n) 0) :
      |(H n t / Hstar n) ^ (3 : ℕ) - (H n u / Hstar n) ^ (3 : ℕ)| ≤
        (3 * A * Real.exp (3 * A * T₀)) * |t - u| := by
    have h := radius_increment_le_in_firstLabelClock (T := -a n) (neg_nonneg.mpr (ha n).2) hA
      (by simpa only [neg_neg] using hH n) (hEnd n)
      (by simpa only [neg_neg] using hD n) (by simpa only [neg_neg] using hRate n)
      (by simpa only [neg_neg] using ht) (by simpa only [neg_neg] using hu)
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hTime n)) (by positivity)) (abs_nonneg _))
  have hRatio (n : ℕ) (t : ℝ) (ht : t ∈ Icc (a n) 0) : m n t / H n t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hMin n t ht).1 (hH n t ht).le, (div_le_one (hH n t ht)).mpr (hMin n t ht).2⟩
  have hRatioLip (n : ℕ) (t u : ℝ) (ht : t ∈ Icc (a n) 0) (hu : u ∈ Icc (a n) 0) :
      |m n t / H n t - m n u / H n u| ≤ (B + A) * |t - u| :=
    minimumRatio_increment_le_in_firstLabelClock (T := -a n)
      (by simpa only [neg_neg] using hRate n) (by simpa only [neg_neg] using hChi n)
      (by simpa only [neg_neg] using hH n) (by simpa only [neg_neg] using hMin n)
      (by simpa only [neg_neg] using hD n) (by simpa only [neg_neg] using hmD n)
      (by simpa only [neg_neg] using ht) (by simpa only [neg_neg] using hu)
  exact exists_scalarHistoryLimits (fun n => (ha n).2) (Real.exp_pos _) (by positivity)
    hRadius hRatio hRadiusLip hRatioLip

end DropFormation.Manuscript.AppE.Lemma01PairClockCompactness
