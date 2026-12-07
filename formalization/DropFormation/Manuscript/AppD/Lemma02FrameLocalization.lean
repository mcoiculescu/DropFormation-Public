import DropFormation.Manuscript.AppD.Lemma02FrameOperator
import DropFormation.Manuscript.AppC.Lemma06Kinematics
import DropFormation.Manuscript.S06.Prop01ClosureJets
import DropFormation.Manuscript.S06.Prop01HolderCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Localization of the closure in the frozen frame

The section-mean correction turns the velocity comparison into a comparison
of the normalized closure. The spatial jets of the comparison error give
the Hölder increment after applying the fourth-order frame operator.
-/

namespace DropFormation.Manuscript.AppD.Lemma02FrameLocalization

open Filter MeasureTheory Set
open scoped Topology
open AppC.Lemma06Cutoff AppC.Lemma06Kinematics AppC.Lemma06MovingFrame
open S06.Prop01ClosureJets
open S06.Prop01HolderCalculus (HolderBound)
open Lemma02FrameOperator

noncomputable section

/-- The closure at prescribed force for the localized comparison graph. -/
def localizedClosure (M θ : ℝ) (h : ℝ → ℝ) (uSharp : Cartesian → Cartesian) (x : ℝ) : ℝ :=
  θ / localizedRadius M h x - 1 + 6 * reducedGraphVelocity (localizedRadius M h) uSharp x

/-- On the common graph the reduced velocity difference includes the
section-mean difference times the physical slope. -/
theorem closure_eq_localized_add {h f : ℝ → ℝ} {u uSharp : Cartesian → Cartesian}
    {M θ x : ℝ} (hM : 0 < M) (hx : |x| < M / 2)
    (hu : IntervalIntegrable (fun r => r * u (meridianPoint r x) 2) volume 0 (h x))
    (huSharp : IntervalIntegrable (fun r => r * uSharp (meridianPoint r x) 2) volume 0 (h x))
    (hClosure : f x = θ / h x - 1 + 6 * reducedGraphVelocity h u x) :
    f x = localizedClosure M θ h uSharp x + 6 *
      (kinematicRemainder h u uSharp x +
        deriv h x * sectionAxialMean h (fun p => u p - uSharp p) x) := by
  have hMean : sectionAxialMean (localizedRadius M h) uSharp x = sectionAxialMean h uSharp x := by
    unfold sectionAxialMean
    rw [localizedRadius_eq_inner hM h hx.le]
  rw [hClosure, localizedClosure, reducedGraphVelocity, reducedGraphVelocity,
    localizedRadius_eq_inner hM h hx.le, localizedRadius_deriv_eq_inner hM h hx,
    hMean, sectionAxialMean_sub hu huSharp, kinematicRemainder, wallKinematicVelocity]
  simp only [PiLp.sub_apply]
  ring

/-- The polynomial loss in C.6 still gives seven powers of the small
parameter when the logarithmic window has `c₁ M₂ ≥ 8`. -/
theorem exists_small_localization_bound {A c M₂ : ℝ} (hc : 0 < c) (hM₂ : 0 < M₂)
    (hRate : 8 ≤ c * M₂) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ {u M : ℝ}, 0 < u → u ≤ u₀ → M₂ * Real.log (1 / u) ≤ M →
        A * M ^ (7 / 2 : ℝ) * Real.exp (-c * M) * u ≤ u ^ (7 : ℕ) := by
  have hLim : Tendsto (fun M : ℝ => A * (M ^ (7 / 2 : ℝ) * Real.exp (-(c / 8) * M)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (7 / 2) (c / 8) (by positivity))
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hLim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)))
  let u₀ := Real.exp (-(max B 0 / M₂))
  have h₀ : 0 < u₀ := Real.exp_pos _
  have h₁ : u₀ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine ⟨u₀, h₀, h₁, ?_⟩
  intro u M hu hSmall hM
  have hu₁ := hSmall.trans h₁
  have hLogSmall : Real.log u ≤ -(max B 0 / M₂) := by
    simpa only [u₀, Real.log_exp] using (Real.strictMonoOn_log.monotoneOn hu h₀ hSmall)
  have hLog : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((le_div_iff₀ hu).mpr (by simpa using hu₁))
  have hMlarge : B ≤ M := by
    have hHalf : max B 0 ≤ M₂ * Real.log (1 / u) := by
      rw [one_div, Real.log_inv]
      have h := (div_le_iff₀ hM₂).mp (by linarith only [hLogSmall] : max B 0 / M₂ ≤ -Real.log u)
      simpa only [mul_comm] using h
    exact (le_max_left B 0).trans (hHalf.trans hM)
  have hSeven : 7 ≤ (7 * c / 8) * M₂ := by linarith only [hRate,
    show (7 * c / 8) * M₂ = (7 / 8) * (c * M₂) by ring]
  have hWidth : 7 * Real.log (1 / u) ≤ (7 * c / 8) * M := calc
    _ ≤ ((7 * c / 8) * M₂) * Real.log (1 / u) := mul_le_mul_of_nonneg_right hSeven hLog
    _ = (7 * c / 8) * (M₂ * Real.log (1 / u)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)
  have hExp : Real.exp (-(7 * c / 8) * M) ≤ u ^ (7 : ℕ) := calc
    _ ≤ Real.exp (-(7 * Real.log (1 / u))) := Real.exp_le_exp.mpr (by
      simpa only [neg_mul] using neg_le_neg hWidth)
    _ = _ := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, ← Real.rpow_natCast,
        Real.rpow_def_of_pos hu]
      congr 1
      ring
  calc
    _ = (A * (M ^ (7 / 2 : ℝ) * Real.exp (-(c / 8) * M))) * (Real.exp (-(7 * c / 8) * M) * u) := by
      rw [show -c * M = -(c / 8) * M + (-(7 * c / 8) * M) by ring, Real.exp_add]
      ring
    _ ≤ 1 * (Real.exp (-(7 * c / 8) * M) * u) := mul_le_mul_of_nonneg_right (hB M hMlarge) (by positivity)
    _ ≤ u ^ (7 : ℕ) := by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_right hExp hu.le).trans (mul_le_of_le_one_right (by positivity) hu₁)

/-- The usual highest-jet Hölder bound controls the lower jet increments
on any convex set. Large distances use the two pointwise bounds. -/
theorem jetBounds_of_top_increment {K : Set ℝ} {α A : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hK : Convex ℝ K) (hA : 0 ≤ A) (hα : α ∈ Icc (0 : ℝ) 1)
    (hs : ∀ x ∈ K, ContDiffAt ℝ k f x)
    (hPoint : ∀ j ≤ k, ∀ x ∈ K, |iteratedDeriv j f x| ≤ A)
    (hTop : ∀ x ∈ K, ∀ y ∈ K, |iteratedDeriv k f y - iteratedDeriv k f x| ≤ A * |y - x| ^ α) :
    JetBounds K k α (2 * A) f := by
  have h₂ : A ≤ 2 * A := by linarith only [hA]
  refine ⟨by positivity, hs, fun j hj x hx => (hPoint j hj x hx).trans h₂, ?_⟩
  intro j hj x hx y hy
  by_cases hjk : j = k
  · subst j
    exact (hTop x hx y hy).trans (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg (abs_nonneg _) _))
  by_cases hNear : |y - x| ≤ 1
  · have hj' : j + 1 ≤ k := by omega
    have hd : ∀ z ∈ K, HasDerivWithinAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f z) K z :=
      fun z hz => (hasDerivAt_jet (hs z hz) hj').hasDerivWithinAt
    have h := hK.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun z hz => by simpa only [Real.norm_eq_abs] using hPoint _ hj' z hz) hx hy
    simp only [Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_le_one (abs_nonneg _) hNear hα.2) hA).trans
      (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg (abs_nonneg _) _)))
  · have hPow := Real.one_le_rpow (le_of_lt (lt_of_not_ge hNear)) hα.1
    calc
      _ ≤ |iteratedDeriv j f y| + |iteratedDeriv j f x| := abs_sub _ _
      _ ≤ 2 * A := by linarith only [hPoint j hj x hx, hPoint j hj y hy]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hPow

/-- Add the two C.6 remainder fields with the actual radius derivative. -/
theorem localization_error_jetBounds {K : Set ℝ} {α A L : ℝ} {h rem mean : ℝ → ℝ}
    (hh : JetBounds K 5 α L h)
    (hRem : JetBounds K 4 α A rem) (hMean : JetBounds K 4 α A mean) :
    JetBounds K 4 α (6 * (A + 32 * L * A))
      (fun x => 6 * (rem x + deriv h x * mean x)) := by
  have hDeriv : JetBounds K 4 α L (deriv h) := by
    simpa only [iteratedDeriv_one] using (JetBounds.shift (j := 1) (k := 4) hh)
  have hProd := hDeriv.mul hMean
  have hSum := (hRem.add hProd).scale 6
  norm_num at hSum ⊢
  exact hSum

/-- Applying `B` to a localized closure residual preserves its Hölder
increment when the radius and the first four jets of the radius are bounded. -/
theorem frameOperator_localization_increment {K : Set ℝ} {h f : ℝ → ℝ} {x y α A L : ℝ}
    (hh : JetBounds K 4 α L h) (hf : JetBounds K 4 α A f)
    (hx : x ∈ K) (hy : y ∈ K) (hPos : ∀ z ∈ K, h z ≠ 0) :
    |frameOperator h f y - frameOperator h f x| ≤
      (96 * L ^ (3 : ℕ)) * A * |y - x| ^ α := by
  have bnd {g : ℝ → ℝ} {M : ℝ} (hg : JetBounds K 4 α M g) (j : ℕ) (hj : j ≤ 4) :
      HolderBound K α M M (iteratedDeriv j g) := ⟨hg.nonneg, hg.nonneg,
        hg.pointwise _ hj, hg.increment _ hj⟩
  have h₀ : HolderBound K α L L h := by simpa only [iteratedDeriv_zero] using bnd hh 0 (by decide)
  have h₁ := bnd hh 1 (by decide)
  have h₂ := bnd hh 2 (by decide)
  have h₃ := bnd hh 3 (by decide)
  have four := ((h₀.mul h₀).mul h₀).mul (bnd hf 4 (by decide))
  have one := (((h₁.mul h₁).mul h₁).add (((h₀.mul h₁).mul h₂).scale 4)).add
    ((h₀.mul h₀).mul h₃)
  have two := ((h₀.mul (h₁.mul h₁)).scale 7).add (((h₀.mul h₀).mul h₂).scale 4)
  have three := ((h₀.mul h₀).mul h₁).scale 6
  have hFull := ((four.add (one.mul (bnd hf 1 (by decide)))).add
    (two.mul (bnd hf 2 (by decide)))).add (three.mul (bnd hf 3 (by decide)))
  have ho := hFull.abs_sub_le x hx y hy
  have hLeft (z : ℝ) (hz : z ∈ K) : frameOperator h f z =
      h z * h z * h z * iteratedDeriv 4 f z +
      (iteratedDeriv 1 h z * iteratedDeriv 1 h z * iteratedDeriv 1 h z +
        4 * (h z * iteratedDeriv 1 h z * iteratedDeriv 2 h z) +
        h z * h z * iteratedDeriv 3 h z) * iteratedDeriv 1 f z +
      (7 * (h z * (iteratedDeriv 1 h z * iteratedDeriv 1 h z)) +
        4 * (h z * h z * iteratedDeriv 2 h z)) * iteratedDeriv 2 f z +
      (6 * (h z * h z * iteratedDeriv 1 h z)) * iteratedDeriv 3 f z := by
    rw [frameOperator_eq_at (hh.smooth z hz) (hf.smooth z hz) (hPos z hz)]
    unfold coefficientOne coefficientTwo coefficientThree
    ring
  rw [hLeft y hy, hLeft x hx]
  apply ho.trans_eq
  congr 1
  norm_num
  ring

end

end DropFormation.Manuscript.AppD.Lemma02FrameLocalization
