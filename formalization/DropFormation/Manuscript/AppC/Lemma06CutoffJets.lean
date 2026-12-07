import DropFormation.Manuscript.AppC.Lemma06Cutoff
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum

/-!
# Jet bounds for the localized radius in Lemma C.6

The cutoff dilates a fixed smooth bump. Its product with the radius defect
has uniformly bounded derivatives through order four by (D2). The third
derivative's Lipschitz and supremum bounds give the global Hölder estimate.
-/

namespace DropFormation.Manuscript.AppC.Lemma06CutoffJets

open Filter Set Lemma06Cutoff
open scoped ContDiff Topology

private theorem exists_windowBump_jet_bound :
    ∃ A > (0 : ℝ), ∀ j ≤ 4, ∀ x, |iteratedDeriv j (windowBump : ℝ → ℝ) x| ≤ A := by
  have hSupport (j : ℕ) : HasCompactSupport (iteratedDeriv j (windowBump : ℝ → ℝ)) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using windowBump.hasCompactSupport
    | succ j ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv
  have hEach (j : Fin 5) :
      ∃ A ≥ (0 : ℝ), ∀ x, |iteratedDeriv (j : ℕ) (windowBump : ℝ → ℝ) x| ≤ A := by
    let f := iteratedDeriv (j : ℕ) (windowBump : ℝ → ℝ)
    have hCompact : IsCompact (tsupport f) := hSupport j
    have hCont : Continuous f := windowBump.contDiff.continuous_iteratedDeriv' j
    obtain ⟨A, hA⟩ := (hCompact.image hCont).isBounded.exists_norm_le
    refine ⟨max 0 A, le_max_left _ _, fun x => ?_⟩
    change |f x| ≤ max 0 A
    by_cases hx : x ∈ tsupport f
    · rw [← Real.norm_eq_abs]
      exact (hA _ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact le_max_left _ _
  choose A hA₀ hA using hEach
  have hSum : 0 ≤ ∑ j : Fin 5, A j := Finset.sum_nonneg fun j _ => hA₀ j
  refine ⟨1 + ∑ j : Fin 5, A j, add_pos_of_pos_of_nonneg zero_lt_one hSum, ?_⟩
  intro j hj x
  let i : Fin 5 := ⟨j, by omega⟩
  exact (hA i x).trans <| (Finset.single_le_sum (fun k _ => hA₀ k)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

private theorem windowCutoff_jet_bound {A M : ℝ} (hM : 1 ≤ M)
    (hBump : ∀ j ≤ 4, ∀ x, |iteratedDeriv j (windowBump : ℝ → ℝ) x| ≤ A)
    (j : ℕ) (hj : j ≤ 4) (x : ℝ) : |iteratedDeriv j (windowCutoff M) x| ≤ A := by
  have hScale := iteratedDeriv_comp_const_mul (f := (windowBump : ℝ → ℝ))
    (n := j) windowBump.contDiff M⁻¹
  have hEq : windowCutoff M = fun y => windowBump (M⁻¹ * y) := by
    funext y
    rw [windowCutoff, div_eq_inv_mul]
  have hInv : 0 ≤ M⁻¹ := inv_nonneg.mpr (zero_le_one.trans hM)
  rw [hEq, hScale, abs_mul, abs_of_nonneg (pow_nonneg hInv _)]
  exact (mul_le_mul (pow_le_one₀ hInv (inv_le_one_of_one_le₀ hM))
    (hBump j hj _) (abs_nonneg _) zero_le_one).trans_eq (one_mul A)

/-- The localized radius defect has a common supremum bound for the four
derivatives and its value. The constant depends only on the fixed bump. -/
theorem exists_uniform_localizedRadiusJet_bounds :
    ∃ C > (0 : ℝ), ∀ {M ε : ℝ} {b : ℝ → ℝ},
      1 ≤ M → 0 ≤ ε → ε ≤ 1 → ContDiff ℝ (4 : ℕ) b →
      (∀ x, |x| ≤ M → ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b x| ≤ ε ^ j) →
      ContDiff ℝ (4 : ℕ) (fun x => localizedRadius M b x - b 0) ∧
        ∀ j ≤ 4, ∀ x, |iteratedDeriv j (fun z => localizedRadius M b z - b 0) x| ≤ C * M * ε := by
  obtain ⟨A, hA, hBump⟩ := exists_windowBump_jet_bound
  refine ⟨16 * A, by positivity, fun {M ε b} hM hε₀ hε₁ hb hD2 => ?_⟩
  let g : ℝ → ℝ := fun z => b z - b 0
  let w : ℝ → ℝ := fun z => localizedRadius M b z - b 0
  have hw : w = fun z => windowCutoff M z * g z := by
    funext z
    simp [w, g, localizedRadius]
  have hg : ContDiff ℝ (4 : ℕ) g := hb.sub contDiff_const
  have hCut : ContDiff ℝ (4 : ℕ) (windowCutoff M) := contDiff_windowCutoff M
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hMε : 0 ≤ M * ε := mul_nonneg hM₀ hε₀
  have hSlope (z : ℝ) (hz : z ∈ Icc (-M) M) : |deriv b z| ≤ ε := by
    simpa only [iteratedDeriv_one, pow_one] using hD2 z (abs_le.mpr hz) 1 le_rfl (by norm_num)
  have hGap (n : ℕ) (hn : n ≤ 4) (x : ℝ) (hx : |x| ≤ M) :
      |iteratedDeriv n g x| ≤ M * ε := by
    cases n with
    | zero =>
        rw [iteratedDeriv_zero]
        calc
          |g x| ≤ ε * |x| := abs_sub_center_le_of_slope hM₀
            (fun z _ => hb.differentiable (by norm_num) z) hSlope (abs_le.mp hx)
          _ ≤ ε * M := mul_le_mul_of_nonneg_left hx hε₀
          _ = M * ε := mul_comm _ _
    | succ n =>
        have hg' : g = fun z => -b 0 + b z := by
          funext z
          exact sub_eq_neg_add _ _
        rw [hg', iteratedDeriv_const_add (Nat.succ_pos n)]
        calc
          _ ≤ ε ^ (n + 1) := hD2 x hx _ (Nat.succ_pos _) hn
          _ ≤ ε := (pow_le_pow_of_le_one hε₀ hε₁ (Nat.succ_pos n)).trans_eq (pow_one ε)
          _ ≤ M * ε := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hε₀
  have hwC : ContDiff ℝ (4 : ℕ) w := by
    rw [hw]
    exact hCut.mul hg
  refine ⟨hwC, fun j hj x => ?_⟩
  change |iteratedDeriv j w x| ≤ 16 * A * M * ε
  by_cases hx : |x| ≤ M
  · have hjCast : (j : ℕ∞ω) ≤ ((4 : ℕ) : ℕ∞ω) := by exact_mod_cast hj
    rw [hw, iteratedDeriv_fun_mul ((hCut.of_le hjCast).contDiffAt) ((hg.of_le hjCast).contDiffAt)]
    have hChoose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1),
          |(j.choose i : ℝ) * iteratedDeriv i (windowCutoff M) x * iteratedDeriv (j - i) g x| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range (j + 1))
          (fun i => (j.choose i : ℝ) * iteratedDeriv i (windowCutoff M) x * iteratedDeriv (j - i) g x)
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * (M * ε)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hBinom : 0 ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
        rw [abs_mul, abs_mul, abs_of_nonneg hBinom, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (windowCutoff_jet_bound hM hBump i (hi'.trans hj) x)
          (hGap (j - i) ((Nat.sub_le j i).trans hj) x hx) (abs_nonneg _) hA.le) hBinom
      _ = (2 : ℝ) ^ j * (A * (M * ε)) := by rw [← Finset.sum_mul, hChoose]
      _ ≤ 16 * (A * (M * ε)) := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans_eq (by norm_num))
        (mul_nonneg hA.le hMε)
      _ = _ := by ring
  · have hNear : {z : ℝ | M < |z|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds (lt_of_not_ge hx)
    have hEq : w =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) :=
      Filter.mem_of_superset hNear fun z hz => by
        have hz' : M < |z| := hz
        change localizedRadius M b z - b 0 = 0
        rw [localizedRadius_eq_center hMpos b (by linarith only [hz', hM₀]), sub_self]
    rw [(hEq.iteratedDeriv j).self_of_nhds, iteratedDeriv_fun_const_zero, abs_zero]
    positivity

/-- The cutoff product bound in `C^{3+σ}(ℝ)` used in the localization argument. -/
theorem exists_uniform_localizedRadius_holder_bound :
    ∃ C > (0 : ℝ), ∀ {M ε σ : ℝ} {b : ℝ → ℝ},
      1 ≤ M → 0 ≤ ε → ε ≤ 1 → 0 ≤ σ → σ ≤ 1 → ContDiff ℝ (4 : ℕ) b →
      (∀ x, |x| ≤ M → ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b x| ≤ ε ^ j) →
      ContDiff ℝ (4 : ℕ) (fun x => localizedRadius M b x - b 0) ∧
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j (fun z => localizedRadius M b z - b 0) x| ≤ C * M * ε) ∧
      ∀ x y : ℝ, |iteratedDeriv 3 (fun z => localizedRadius M b z - b 0) x -
        iteratedDeriv 3 (fun z => localizedRadius M b z - b 0) y| ≤ C * M * ε * |x - y| ^ σ := by
  obtain ⟨C, hC, hUniform⟩ := exists_uniform_localizedRadiusJet_bounds
  refine ⟨2 * C, by positivity, fun {M ε σ b} hM hε₀ hε₁ hσ₀ hσ₁ hb hD2 => ?_⟩
  let w := fun z => localizedRadius M b z - b 0
  obtain ⟨hw, hBound⟩ := hUniform hM hε₀ hε₁ hb hD2
  have hH : 0 ≤ C * M * ε := mul_nonneg (mul_nonneg hC.le (zero_le_one.trans hM)) hε₀
  have hDouble : C * M * ε + C * M * ε = 2 * C * M * ε := by ring
  have hLeDouble : C * M * ε ≤ 2 * C * M * ε :=
    (le_add_of_nonneg_right hH).trans_eq hDouble
  refine ⟨hw, fun j hj x => (hBound j (hj.trans (by norm_num)) x).trans hLeDouble, ?_⟩
  intro x y
  change |iteratedDeriv 3 w x - iteratedDeriv 3 w y| ≤ 2 * C * M * ε * |x - y| ^ σ
  by_cases hNear : |x - y| ≤ 1
  · have hDiff : Differentiable ℝ (iteratedDeriv 3 w) :=
      hw.differentiable_iteratedDeriv 3 (by norm_num)
    have hFourth (z : ℝ) : ‖deriv (iteratedDeriv 3 w) z‖ ≤ C * M * ε := by
      rw [← iteratedDeriv_succ, Real.norm_eq_abs]
      exact hBound 4 le_rfl z
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
      (fun _ _ => hDiff _) (fun z _ => hFourth z) convex_univ (mem_univ y) (mem_univ x)
    calc
      _ ≤ C * M * ε * |x - y| := by simpa only [Real.norm_eq_abs] using hLip
      _ ≤ C * M * ε * |x - y| ^ σ := mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one (abs_nonneg _) hNear hσ₁) hH
      _ ≤ _ := mul_le_mul_of_nonneg_right hLeDouble (Real.rpow_nonneg (abs_nonneg _) _)
  · calc
      _ ≤ |iteratedDeriv 3 w x| + |iteratedDeriv 3 w y| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (iteratedDeriv 3 w x) (iteratedDeriv 3 w y)
      _ ≤ 2 * C * M * ε := (add_le_add (hBound 3 (by norm_num) x)
        (hBound 3 (by norm_num) y)).trans_eq hDouble
      _ ≤ _ := le_mul_of_one_le_right (hH.trans hLeDouble)
        (Real.one_le_rpow (le_of_lt (lt_of_not_ge hNear)) hσ₀)

end DropFormation.Manuscript.AppC.Lemma06CutoffJets
