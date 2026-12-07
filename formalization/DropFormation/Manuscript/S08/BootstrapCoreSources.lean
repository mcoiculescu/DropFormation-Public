import DropFormation.Manuscript.S08.BootstrapCoreTaylor
import DropFormation.Manuscript.S03.ProfileRegularity
import DropFormation.Manuscript.S03.Prop01
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr

/-!
The lower-jet terms in the central-neck derivative estimate. The relaxed
third derivative controls the change in curvature by the mean-value estimate
used in Lemma F.2. The explicit cubic and quartic chain-rule polynomials then
give a single core radius fixed independently of the evolving profile.
-/

namespace DropFormation.Manuscript.S08.BootstrapCoreSources

open Filter Metric Set
open scoped Topology
open BootstrapCoreTaylor
open Similarity S03.Prop01

/-- The central derivative target in the hierarchy, with `N` the maximum
of the two reference profile jet norms on `[-1,1]`. -/
noncomputable def target (k N : ℝ) : ℝ := 4 * (1 + 12 * k ^ 2 + N)

/-- Curvature at the selected reference profile's normalized minimum. -/
noncomputable def selectedCurvature : ℝ :=
  iteratedDeriv 2 (profile deltaZero two_lt_deltaZero) 0

theorem selectedCurvature_eq :
    selectedCurvature = 2 * (1 + (2 * deltaZero - 1)) ^ (-(2 * deltaZero - 1)) := by
  unfold selectedCurvature
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, profile_curvature]

/-- The absolute supremum of a selected profile jet on the reference core
interval. -/
noncomputable def referenceJetNorm (j : ℕ) : ℝ :=
  sSup ((fun z => |iteratedDeriv j (profile deltaZero two_lt_deltaZero) z|) ''
    Icc (-1 : ℝ) 1)

theorem abs_selected_jet_le_referenceJetNorm (j : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    |iteratedDeriv j (profile deltaZero two_lt_deltaZero) z| ≤ referenceJetNorm j := by
  have hf : ContDiff ℝ j (profile deltaZero two_lt_deltaZero) :=
    contDiff_iff_contDiffAt.mpr fun x => (analyticAt_profile deltaZero two_lt_deltaZero x).contDiffAt
  unfold referenceJetNorm
  apply le_csSup (isCompact_Icc.bddAbove_image (hf.continuous_iteratedDeriv' j).abs.continuousOn)
  exact mem_image_of_mem _ (abs_le.mp hz)

/-- The larger of the third and fourth reference profile jet norms. -/
noncomputable def selectedReferenceJetNorm : ℝ := max (referenceJetNorm 3) (referenceJetNorm 4)

theorem selectedReferenceJetNorm_nonneg : 0 ≤ selectedReferenceJetNorm :=
  (abs_nonneg _).trans ((abs_selected_jet_le_referenceJetNorm 3 (z := 0) (by norm_num)).trans
    (le_max_left _ _))

theorem target_pos (k : ℝ) {N : ℝ} (hN : 0 ≤ N) : 0 < target k N := by
  unfold target
  positivity

private theorem abs_inverse_term_le {b q x : ℝ} {n : ℕ}
    (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hx : 1 ≤ x) :
    |b * q / x ^ n| ≤ |b| * 2 := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  rw [abs_div, abs_mul, abs_of_nonneg hq, abs_of_nonneg (pow_nonneg hx₀ n)]
  exact (div_le_self (mul_nonneg (abs_nonneg _) hq) (one_le_pow₀ hx)).trans
    (mul_le_mul_of_nonneg_left hq₂ (abs_nonneg _))

private theorem abs_u2_le {q x : ℝ} (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hx : 1 ≤ x) :
    |u2 q x| ≤ 4 := by
  calc
    _ ≤ |-2| * 2 := abs_inverse_term_le (b := -2) (n := 3) hq hq₂ hx
    _ = _ := by norm_num

private theorem abs_u3_le {q x : ℝ} (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hx : 1 ≤ x) :
    |u3 q x| ≤ 12 := by
  calc
    _ ≤ |6| * 2 := abs_inverse_term_le (b := 6) (n := 4) hq hq₂ hx
    _ = _ := by norm_num

private theorem abs_u4_le {q x : ℝ} (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hx : 1 ≤ x) :
    |u4 q x| ≤ 48 := by
  calc
    _ ≤ |-24| * 2 := abs_inverse_term_le (b := -24) (n := 5) hq hq₂ hx
    _ = _ := by norm_num

private theorem source_three_bound {q x x₁ x₂ U V : ℝ} (hq : 0 ≤ q) (hq₂ : q ≤ 2)
    (hx : 1 ≤ x) (h₁ : |x₁| ≤ U) (h₂ : |x₂| ≤ V) :
    |sourceThree q x x₁ x₂| ≤ 12 * U ^ 3 + 12 * U * V := by
  have hU := (abs_nonneg x₁).trans h₁
  have hV := (abs_nonneg x₂).trans h₂
  have hc₂ := abs_u2_le hq hq₂ hx
  have hc₃ := abs_u3_le hq hq₂ hx
  unfold sourceThree
  calc
    _ ≤ |u3 q x * x₁ ^ 3| + |3 * u2 q x * x₁ * x₂| := abs_add_le _ _
    _ = |u3 q x| * |x₁| ^ 3 + 3 * |u2 q x| * |x₁| * |x₂| := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    _ ≤ 12 * U ^ 3 + 3 * 4 * U * V := by gcongr
    _ = _ := by ring

private theorem source_four_bound {q x x₁ x₂ x₃ U V D : ℝ} (hq : 0 ≤ q) (hq₂ : q ≤ 2)
    (hx : 1 ≤ x) (h₁ : |x₁| ≤ U) (h₂ : |x₂| ≤ V) (h₃ : |x₃| ≤ D) :
    |sourceFour q x x₁ x₂ x₃| ≤
      48 * U ^ 4 + 72 * U ^ 2 * V + 12 * V ^ 2 + 16 * U * D := by
  have hU := (abs_nonneg x₁).trans h₁
  have hV := (abs_nonneg x₂).trans h₂
  have hD := (abs_nonneg x₃).trans h₃
  have hc₂ := abs_u2_le hq hq₂ hx
  have hc₃ := abs_u3_le hq hq₂ hx
  have hc₄ := abs_u4_le hq hq₂ hx
  unfold sourceFour
  calc
    _ ≤ |u4 q x * x₁ ^ 4| + |6 * u3 q x * x₁ ^ 2 * x₂| +
        |3 * u2 q x * x₂ ^ 2| + |4 * u2 q x * x₁ * x₃| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ = |u4 q x| * |x₁| ^ 4 + 6 * |u3 q x| * |x₁| ^ 2 * |x₂| +
        3 * |u2 q x| * |x₂| ^ 2 + 4 * |u2 q x| * |x₁| * |x₃| := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    _ ≤ 48 * U ^ 4 + 6 * 12 * U ^ 2 * V + 3 * 4 * V ^ 2 + 4 * 4 * U * D := by gcongr
    _ = _ := by ring

private theorem hasDerivAt_spatial_jet {X : ℝ → ℝ} (hX : ContDiff ℝ 4 X)
    {j : ℕ} (hj : j < 4) (z : ℝ) :
    HasDerivAt (iteratedDeriv j X) (iteratedDeriv (j + 1) X z) z := by
  rw [iteratedDeriv_succ]
  exact (hX.differentiable_iteratedDeriv j (by exact_mod_cast hj) z).hasDerivAt

/-- The regular-core mean-value bound used for the slope and curvature in
Lemma F.2, retaining the distance to the centre. -/
theorem slope_curvature_on_core {X : ℝ → ℝ} {r D k z : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hX : ContDiff ℝ 4 X) (hFirst : iteratedDeriv 1 X 0 = 0)
    (hSecond : iteratedDeriv 2 X 0 = k)
    (hThird : ∀ w, |w| ≤ r → |iteratedDeriv 3 X w| ≤ D) (hz : |z| ≤ r) :
    |iteratedDeriv 1 X z| ≤ (|k| + D * r) * r ∧
      |iteratedDeriv 2 X z| ≤ |k| + D * r := by
  have h₀ : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr⟩
  have h₂ (w : ℝ) (hw : |w| ≤ r) : |iteratedDeriv 2 X w| ≤ |k| + D * r := by
    have hL := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hasDerivAt_spatial_jet hX (j := 2) (by norm_num) y).hasDerivWithinAt)
      (fun y hy => by simpa only [Real.norm_eq_abs] using hThird y (abs_le.mpr hy))
      h₀ (abs_le.mp hw)
    have hD₂ : |iteratedDeriv 2 X w - k| ≤ D * |w| := by
      simpa only [Real.norm_eq_abs, hSecond, sub_zero] using hL
    calc
      |iteratedDeriv 2 X w| ≤ |iteratedDeriv 2 X w - k| + |k| := by
        simpa only [sub_add_cancel] using abs_add_le (iteratedDeriv 2 X w - k) k
      _ ≤ D * |w| + |k| := add_le_add hD₂ le_rfl
      _ ≤ |k| + D * r := by linarith only [mul_le_mul_of_nonneg_left hw hD]
  have hL := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hasDerivAt_spatial_jet hX (j := 1) (by norm_num) y).hasDerivWithinAt)
    (fun y hy => by simpa only [Real.norm_eq_abs] using h₂ y (abs_le.mpr hy)) h₀ (abs_le.mp hz)
  have hD₁ : |iteratedDeriv 1 X z| ≤ (|k| + D * r) * |z| := by
    simpa only [Real.norm_eq_abs, hFirst, sub_zero] using hL
  exact ⟨hD₁.trans (mul_le_mul_of_nonneg_left hz (by positivity)), h₂ z hz⟩

/-- A radius can be fixed from the reference curvature and jet norm alone.
On this core the two nonlinear source terms are at most one quarter of the
derivative target, uniformly for the allowed tension ratios. -/
theorem exists_core_radius (k : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ∃ ρ ∈ Ioc (0 : ℝ) 1, ∀ {r : ℝ}, 0 ≤ r → r ≤ ρ →
      ∀ {X : ℝ → ℝ}, ContDiff ℝ 4 X → iteratedDeriv 1 X 0 = 0 →
        iteratedDeriv 2 X 0 = k →
        (∀ w, |w| ≤ r → |iteratedDeriv 3 X w| ≤ 2 * target k N) →
        ∀ {q z : ℝ}, 1 ≤ q → q ≤ 2 → |z| ≤ r → 1 ≤ X z →
          |sourceThree q (X z) (iteratedDeriv 1 X z) (iteratedDeriv 2 X z)| ≤ target k N / 4 ∧
          |sourceFour q (X z) (iteratedDeriv 1 X z) (iteratedDeriv 2 X z)
            (iteratedDeriv 3 X z)| ≤ target k N / 4 := by
  let D := 2 * target k N
  let V (r : ℝ) := |k| + D * r
  let U (r : ℝ) := V r * r
  let B₃ (r : ℝ) := 12 * U r ^ 3 + 12 * U r * V r
  let B₄ (r : ℝ) := 48 * U r ^ 4 + 72 * U r ^ 2 * V r + 12 * V r ^ 2 + 16 * U r * D
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (target_pos k hN).le
  have hV : Continuous V := continuous_const.add (continuous_const.mul continuous_id)
  have hU : Continuous U := hV.mul continuous_id
  have hB₃ : Continuous B₃ := by
    exact (continuous_const.mul (hU.pow _)).add ((continuous_const.mul hU).mul hV)
  have hB₄ : Continuous B₄ := by
    exact (((continuous_const.mul (hU.pow _)).add
      ((continuous_const.mul (hU.pow _)).mul hV)).add (continuous_const.mul (hV.pow _))).add
      ((continuous_const.mul hU).mul continuous_const)
  have h₃₀ : B₃ 0 < target k N / 4 := by
    simpa [B₃, U] using div_pos (target_pos k hN) (show (0 : ℝ) < 4 by norm_num)
  have h₄₀ : B₄ 0 < target k N / 4 := by
    simp only [B₄, U, V, mul_zero, zero_pow (by norm_num : (4 : ℕ) ≠ 0),
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, zero_add, add_zero, sq_abs, target]
    linarith only [hN]
  obtain ⟨η, hη, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hB₃.continuousAt.eventually_lt continuousAt_const h₃₀).and
      (hB₄.continuousAt.eventually_lt continuousAt_const h₄₀))
  let ρ := min (η / 2) 1
  refine ⟨ρ, ⟨lt_min (half_pos hη) zero_lt_one, min_le_right _ _⟩, ?_⟩
  intro r hr hrρ X hX hFirst hSecond hThird q z hq hq₂ hz hx
  have hrη : r < η := (hrρ.trans (min_le_left _ _)).trans_lt (half_lt_self hη)
  have hrBall : r ∈ ball (0 : ℝ) η := by
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr] using hrη
  have hk := slope_curvature_on_core hr hD hX hFirst hSecond hThird hz
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  exact ⟨(source_three_bound hq₀ hq₂ hx hk.1 hk.2).trans (hsmall r hrBall).1.le,
    (source_four_bound hq₀ hq₂ hx hk.1 hk.2 (hThird z hz)).trans (hsmall r hrBall).2.le⟩

end DropFormation.Manuscript.S08.BootstrapCoreSources
