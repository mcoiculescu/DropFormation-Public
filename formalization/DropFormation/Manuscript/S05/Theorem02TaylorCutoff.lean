import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Localizing the Taylor remainder for the moving-window interpolation

Multiplication by a fixed cutoff sends the Hölder bounds on the interval
of radius two to bounds on the whole line. The cutoff equals one on a
neighborhood of the closed unit interval, preserving all jets there.
-/

namespace DropFormation.Manuscript.S05.Theorem02TaylorCutoff

open Filter Set
open scoped ContDiff Topology

private noncomputable def taylorBump : ContDiffBump (0 : ℝ) :=
  ⟨5 / 4, 3 / 2, by norm_num, by norm_num⟩

/-- The Taylor remainder multiplied by the fixed cutoff. -/
noncomputable def localizedRemainder (r : ℝ → ℝ) : ℝ → ℝ :=
  fun x => taylorBump x * r x

theorem contDiff_localizedRemainder {r : ℝ → ℝ} {n : ℕ} (hr : ContDiff ℝ n r) :
    ContDiff ℝ n (localizedRemainder r) :=
  taylorBump.contDiff.mul hr

/-- The localized remainder has the original jets on the closed unit interval. -/
theorem iteratedDeriv_localizedRemainder_eq (r : ℝ → ℝ) (j : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    iteratedDeriv j (localizedRemainder r) x = iteratedDeriv j r x := by
  have hNear : {y : ℝ | |y| < 5 / 4} ∈ 𝓝 x :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds
      ((abs_le.mpr hx).trans_lt (by norm_num))
  apply Filter.EventuallyEq.iteratedDeriv_eq j
  filter_upwards [hNear] with y hy
  have hOne : taylorBump y = 1 := by
    apply taylorBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (show |y| < 5 / 4 from hy).le
  simp only [localizedRemainder, hOne, one_mul]

/-- All jets vanish at and beyond the endpoints of the outer chart. -/
theorem iteratedDeriv_localizedRemainder_eq_zero (r : ℝ → ℝ) (j : ℕ) {x : ℝ}
    (hx : 2 ≤ |x|) : iteratedDeriv j (localizedRemainder r) x = 0 := by
  have hNear : {y : ℝ | 3 / 2 < |y|} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds
      ((by norm_num : (3 / 2 : ℝ) < 2).trans_le hx)
  have hEq : localizedRemainder r =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [hNear] with y hy
    have hZero : taylorBump y = 0 := by
      apply taylorBump.zero_of_le_dist
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (show (3 / 2 : ℝ) < |y| from hy).le
    simp only [localizedRemainder, hZero, zero_mul]
  simpa only [iteratedDeriv_fun_const_zero] using Filter.EventuallyEq.iteratedDeriv_eq j hEq

private theorem exists_cutoff_jet_bound (n : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ j ≤ n, ∀ x ∈ Icc (-2 : ℝ) 2,
      |iteratedDeriv j (taylorBump : ℝ → ℝ) x| ≤ K := by
  induction n with
  | zero =>
      refine ⟨1, le_rfl, ?_⟩
      intro j hj x _
      rw [Nat.eq_zero_of_le_zero hj, iteratedDeriv_zero, abs_of_nonneg taylorBump.nonneg]
      exact taylorBump.le_one
  | succ n ih =>
      obtain ⟨K, hK, hJets⟩ := ih
      have hD : ContDiff ℝ (n + 1) (taylorBump : ℝ → ℝ) := taylorBump.contDiff
      have hCont := (hD.continuous_iteratedDeriv' (n + 1)).abs
      obtain ⟨u, _, hMax⟩ := isCompact_Icc.exists_isMaxOn
        (show (Icc (-2 : ℝ) 2).Nonempty from ⟨0, by norm_num, by norm_num⟩) hCont.continuousOn
      let A := |iteratedDeriv (n + 1) (taylorBump : ℝ → ℝ) u|
      refine ⟨max K A, hK.trans (le_max_left _ _), ?_⟩
      intro j hj x hx
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact (hJets j (Nat.lt_succ_iff.mp hlt) x hx).trans (le_max_left _ _)
      · exact ((isMaxOn_iff.mp hMax) x hx).trans (le_max_right _ _)

private theorem cutoff_jet_increment {σ K : ℝ} (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hK : 0 ≤ K) (j : ℕ)
    (hJet : ∀ x ∈ Icc (-2 : ℝ) 2, |iteratedDeriv j (taylorBump : ℝ → ℝ) x| ≤ K)
    (hSlope : ∀ x ∈ Icc (-2 : ℝ) 2, |iteratedDeriv (j + 1) (taylorBump : ℝ → ℝ) x| ≤ K)
    {x y : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) (hy : y ∈ Icc (-2 : ℝ) 2) :
    |iteratedDeriv j (taylorBump : ℝ → ℝ) x - iteratedDeriv j (taylorBump : ℝ → ℝ) y| ≤
      2 * K * |x - y| ^ σ := by
  let f := iteratedDeriv j (taylorBump : ℝ → ℝ)
  change |f x - f y| ≤ _
  by_cases hxy : |x - y| ≤ 1
  · have hDiff : Differentiable ℝ f := by
      have hD : ContDiff ℝ (j + 1) (taylorBump : ℝ → ℝ) := taylorBump.contDiff
      exact hD.differentiable_iteratedDeriv' j
    have hD (z : ℝ) (hz : z ∈ Icc (-2 : ℝ) 2) : ‖deriv f z‖ ≤ K := by
      dsimp only [f]
      rw [← iteratedDeriv_succ, Real.norm_eq_abs]
      exact hSlope z hz
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hDiff z) hD (convex_Icc (-2 : ℝ) 2) hy hx
    calc
      _ ≤ K * |x - y| := by simpa only [Real.norm_eq_abs] using hLip
      _ ≤ K * |x - y| ^ σ := mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one (abs_nonneg _) hxy hσ₁) hK
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hK])
        (Real.rpow_nonneg (abs_nonneg _) _)
  · calc
      _ ≤ |f x| + |f y| := by simpa only [Real.norm_eq_abs] using norm_sub_le (f x) (f y)
      _ ≤ 2 * K := (add_le_add (hJet x hx) (hJet y hy)).trans_eq (by ring)
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (lt_of_not_ge hxy).le hσ)

private theorem abs_choose_sum_le {j : ℕ} {a : ℕ → ℝ} {D : ℝ}
    (ha : ∀ i ≤ j, |a i| ≤ D) :
    |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a i| ≤ (2 : ℝ) ^ j * D := by
  have hChoose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) * a i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * D := by
      apply Finset.sum_le_sum
      intro i hi
      have hBinom : 0 ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
      rw [abs_mul, abs_of_nonneg hBinom]
      exact mul_le_mul_of_nonneg_left (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) hBinom
    _ = _ := by rw [← Finset.sum_mul, hChoose]

/-- A common bound for the local jets and their Hölder increments gives a
common bound for the corresponding localized jets and increments on the line. -/
theorem exists_localization_bound {σ : ℝ} (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ {r : ℝ → ℝ} {D : ℝ}, ContDiff ℝ n r → 0 ≤ D →
      (∀ j ≤ n, ∀ x ∈ Icc (-2 : ℝ) 2, |iteratedDeriv j r x| ≤ D) →
      (∀ j ≤ n, ∀ x ∈ Icc (-2 : ℝ) 2, ∀ y ∈ Icc (-2 : ℝ) 2,
        |iteratedDeriv j r x - iteratedDeriv j r y| ≤ D * |x - y| ^ σ) →
      ∀ j ≤ n, (∀ x, |iteratedDeriv j (localizedRemainder r) x| ≤ C * D) ∧
        ∀ x y, |iteratedDeriv j (localizedRemainder r) x -
          iteratedDeriv j (localizedRemainder r) y| ≤ C * D * |x - y| ^ σ := by
  obtain ⟨K, hK, hCutoff⟩ := exists_cutoff_jet_bound (n + 1)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let C := (2 : ℝ) ^ n * (3 * K)
  refine ⟨C, mul_pos (by positivity) (mul_pos (by norm_num) (zero_lt_one.trans_le hK)), ?_⟩
  intro r D hr hD hBound hIncrement j hj
  let f := iteratedDeriv j (localizedRemainder r)
  let χi (i : ℕ) := iteratedDeriv i (taylorBump : ℝ → ℝ)
  let ri (i : ℕ) := iteratedDeriv (j - i) r
  have hExpansion (x : ℝ) :
      f x = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (χi i x * ri i x) := by
    have hjCast : (j : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hj
    have hχ : ContDiffAt ℝ j (taylorBump : ℝ → ℝ) x := taylorBump.contDiffAt
    change iteratedDeriv j (fun i => (taylorBump : ℝ → ℝ) i * r i) x =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (χi i x * ri i x)
    simpa only [χi, ri, mul_assoc] using
      iteratedDeriv_fun_mul hχ ((hr.of_le hjCast).contDiffAt (x := x))
  have hPow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have hFactor : 0 ≤ 3 * K * D := mul_nonneg (mul_nonneg (by norm_num) hK₀) hD
  have hLocalBound (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) : |f x| ≤ C * D := by
    rw [hExpansion]
    calc
      _ ≤ (2 : ℝ) ^ j * (K * D) := by
        apply abs_choose_sum_le
        intro i hi
        rw [abs_mul]
        exact mul_le_mul (hCutoff i (by omega) x hx)
          (hBound (j - i) (by omega) x hx) (abs_nonneg _) hK₀
      _ ≤ (2 : ℝ) ^ n * (3 * K * D) := by
        apply mul_le_mul hPow _ (mul_nonneg hK₀ hD) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith only [hK₀]) hD
      _ = _ := by dsimp only [C]; ring
  have hLocalIncrement (x y : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) (hy : y ∈ Icc (-2 : ℝ) 2) :
      |f x - f y| ≤ C * D * |x - y| ^ σ := by
    rw [hExpansion x, hExpansion y, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    let d := |x - y| ^ σ
    have hd : 0 ≤ d := Real.rpow_nonneg (abs_nonneg _) _
    calc
      _ ≤ (2 : ℝ) ^ j * (3 * K * D * d) := by
        apply abs_choose_sum_le
        intro i hi
        have hCutInc : |χi i x - χi i y| ≤ 2 * K * d :=
          cutoff_jet_increment hσ hσ₁ hK₀ i (hCutoff i (by omega)) (hCutoff (i + 1) (by omega)) hx hy
        have hProd : χi i x * ri i x - χi i y * ri i y =
            χi i x * (ri i x - ri i y) + (χi i x - χi i y) * ri i y := by ring
        rw [hProd]
        calc
          _ ≤ |χi i x| * |ri i x - ri i y| + |χi i x - χi i y| * |ri i y| := by
            simpa only [abs_mul] using
              abs_add_le (χi i x * (ri i x - ri i y)) ((χi i x - χi i y) * ri i y)
          _ ≤ K * (D * d) + (2 * K * d) * D := add_le_add
            (mul_le_mul (hCutoff i (by omega) x hx)
              (hIncrement (j - i) (by omega) x hx y hy) (abs_nonneg _) hK₀)
            (mul_le_mul hCutInc (hBound (j - i) (by omega) y hy) (abs_nonneg _) (by positivity))
          _ = _ := by ring
      _ ≤ (2 : ℝ) ^ n * (3 * K * D * d) := mul_le_mul_of_nonneg_right hPow (mul_nonneg hFactor hd)
      _ = _ := by dsimp only [C, d]; ring
  let hI : (-2 : ℝ) ≤ 2 := by norm_num
  let p := projIcc (-2 : ℝ) 2 hI
  have hProject (x : ℝ) : f (p x : ℝ) = f x := by
    dsimp only [p]
    by_cases hx : x ∈ Icc (-2 : ℝ) 2
    · rw [projIcc_of_mem _ hx]
    · by_cases hLeft : x ≤ -2
      · rw [projIcc_of_le_left _ hLeft]
        change iteratedDeriv j (localizedRemainder r) (-2) = iteratedDeriv j (localizedRemainder r) x
        rw [iteratedDeriv_localizedRemainder_eq_zero r j (by norm_num : (2 : ℝ) ≤ |-2|),
          iteratedDeriv_localizedRemainder_eq_zero r j (by
            rw [abs_of_nonpos (hLeft.trans (by norm_num))]
            linarith only [hLeft])]
      · have hRight : (2 : ℝ) ≤ x := by
          by_contra! hlt
          exact hx ⟨(lt_of_not_ge hLeft).le, hlt.le⟩
        rw [projIcc_of_right_le _ hRight]
        change iteratedDeriv j (localizedRemainder r) 2 = iteratedDeriv j (localizedRemainder r) x
        rw [iteratedDeriv_localizedRemainder_eq_zero r j (by norm_num : (2 : ℝ) ≤ |2|),
          iteratedDeriv_localizedRemainder_eq_zero r j (hRight.trans (le_abs_self x))]
  constructor
  · intro x
    change |f x| ≤ C * D
    rw [← hProject x]
    exact hLocalBound (p x) (p x).property
  · intro x y
    change |f x - f y| ≤ C * D * |x - y| ^ σ
    rw [← hProject x, ← hProject y]
    have hDist : |(p x : ℝ) - (p y : ℝ)| ≤ |x - y| := by
      simpa only [p, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
        (LipschitzWith.projIcc hI).dist_le_mul x y
    exact (hLocalIncrement (p x) (p y) (p x).property (p y).property).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hDist hσ) (by positivity))

end DropFormation.Manuscript.S05.Theorem02TaylorCutoff
