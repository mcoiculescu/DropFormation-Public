import DropFormation.Manuscript.AppC.Lemma06Cutoff
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum

/-!
# Graded cutoff bounds in Lemma D.2

The localized radius uses the cutoff of Lemma C.6 at `M`. The second cutoff
at `M / 16` separates the shape-derivative directions. The derivative
bounds are stated as sup and difference-quotient bounds on the real line.
-/

namespace DropFormation.Manuscript.AppD.Lemma02FrameCutoff

open Filter Set AppC.Lemma06Cutoff
open scoped ContDiff Topology

/-- Coordinatewise bounds for a bounded `C^{2+α}` function on the line. -/
structure HolderBounds (α C : ℝ) (f : ℝ → ℝ) : Prop where
  regularity : ContDiff ℝ (2 : ℕ) f
  sup_bound : ∀ j ≤ 2, ∀ x, |iteratedDeriv j f x| ≤ C
  increment_bound : ∀ x y : ℝ, |iteratedDeriv 2 f x - iteratedDeriv 2 f y| ≤ C * |x - y| ^ α

theorem HolderBounds.mono {α C D : ℝ} {f : ℝ → ℝ} (hf : HolderBounds α C f) (hCD : C ≤ D) :
    HolderBounds α D f :=
  ⟨hf.regularity, fun j hj x => (hf.sup_bound j hj x).trans hCD,
    fun x y => (hf.increment_bound x y).trans
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (abs_nonneg _) _))⟩

private theorem iteratedDeriv_iteratedDeriv (i k : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv i f) = iteratedDeriv (k + i) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

private theorem contDiff_iteratedDeriv_of_add_le {i k n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hik : k + i ≤ n) : ContDiff ℝ k (iteratedDeriv i f) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  constructor
  · intro j hj
    rw [iteratedDeriv_iteratedDeriv]
    exact hf.continuous_iteratedDeriv (j + i) (by exact_mod_cast (by omega : j + i ≤ n))
  · intro j hj
    rw [iteratedDeriv_iteratedDeriv]
    exact hf.differentiable_iteratedDeriv (j + i) (by exact_mod_cast (by omega : j + i < n))

/-- A bound on three derivatives gives the global `C^{2+α}` estimate. -/
theorem holderBounds_of_three_jets {f : ℝ → ℝ} {α K : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hK : 0 ≤ K) (hf : ContDiff ℝ (3 : ℕ) f)
    (hJet : ∀ j ≤ 3, ∀ x, |iteratedDeriv j f x| ≤ K) : HolderBounds α (2 * K) f := by
  have hDouble : K ≤ 2 * K := by linarith only [hK]
  refine ⟨hf.of_le (by norm_num), fun j hj x => (hJet j (by omega) x).trans hDouble, ?_⟩
  intro x y
  by_cases hNear : |x - y| ≤ 1
  · have hDiff : Differentiable ℝ (iteratedDeriv 2 f) :=
      hf.differentiable_iteratedDeriv 2 (by norm_num)
    have hThird (z : ℝ) : ‖deriv (iteratedDeriv 2 f) z‖ ≤ K := by
      rw [← iteratedDeriv_succ, Real.norm_eq_abs]
      exact hJet 3 le_rfl z
    have hLipschitz := Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
      (fun _ _ => hDiff _) (fun z _ => hThird z) convex_univ (mem_univ y) (mem_univ x)
    calc
      _ ≤ K * |x - y| := by simpa only [Real.norm_eq_abs] using hLipschitz
      _ ≤ K * |x - y| ^ α := mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one (abs_nonneg _) hNear hα₁) hK
      _ ≤ _ := mul_le_mul_of_nonneg_right hDouble (Real.rpow_nonneg (abs_nonneg _) _)
  · calc
      _ ≤ |iteratedDeriv 2 f x| + |iteratedDeriv 2 f y| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (iteratedDeriv 2 f x) (iteratedDeriv 2 f y)
      _ ≤ 2 * K := (add_le_add (hJet 2 (by norm_num) x) (hJet 2 (by norm_num) y)).trans_eq
        (two_mul K).symm
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (le_of_lt (lt_of_not_ge hNear)) hα₀)

private theorem exists_windowBump_jet_bound :
    ∃ A ≥ (1 : ℝ), ∀ j ≤ 7, ∀ x, |iteratedDeriv j (windowBump : ℝ → ℝ) x| ≤ A := by
  have hSupport (j : ℕ) : HasCompactSupport (iteratedDeriv j (windowBump : ℝ → ℝ)) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using windowBump.hasCompactSupport
    | succ j ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv
  have hEach (j : Fin 8) :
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
  have hSum : 0 ≤ ∑ j : Fin 8, A j := Finset.sum_nonneg fun j _ => hA₀ j
  refine ⟨1 + ∑ j : Fin 8, A j, le_add_of_nonneg_right hSum, ?_⟩
  intro j hj x
  let i : Fin 8 := ⟨j, by omega⟩
  exact (hA i x).trans <| (Finset.single_le_sum (fun k _ => hA₀ k)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

private theorem windowCutoff_jet_bound {A M : ℝ} (hM : 1 ≤ M)
    (hBump : ∀ j ≤ 7, ∀ x, |iteratedDeriv j (windowBump : ℝ → ℝ) x| ≤ A)
    (j : ℕ) (hj : j ≤ 7) (x : ℝ) : |iteratedDeriv j (windowCutoff M) x| ≤ A := by
  have hScale := iteratedDeriv_comp_const_mul (f := (windowBump : ℝ → ℝ))
    (n := j) windowBump.contDiff M⁻¹
  have hEq : windowCutoff M = fun y => windowBump (M⁻¹ * y) := by
    funext y
    rw [windowCutoff, div_eq_inv_mul]
  have hInv : 0 ≤ M⁻¹ := inv_nonneg.mpr (zero_le_one.trans hM)
  rw [hEq, hScale, abs_mul, abs_of_nonneg (pow_nonneg hInv _)]
  exact (mul_le_mul (pow_le_one₀ hInv (inv_le_one_of_one_le₀ hM))
    (hBump j hj _) (abs_nonneg _) zero_le_one).trans_eq (one_mul A)

private theorem cutoffComplement_jet_bound {A M : ℝ} (hA : 1 ≤ A) (hM : 1 ≤ M)
    (hBump : ∀ j ≤ 7, ∀ x, |iteratedDeriv j (windowBump : ℝ → ℝ) x| ≤ A)
    (j : ℕ) (hj : j ≤ 7) (x : ℝ) :
    |iteratedDeriv j (fun y => 1 - windowCutoff M y) x| ≤ A := by
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · rw [iteratedDeriv_zero, abs_of_nonneg (sub_nonneg.mpr (windowCutoff_mem_Icc M x).2)]
    exact (sub_le_self 1 (windowCutoff_mem_Icc M x).1).trans hA
  · rw [iteratedDeriv_const_sub hj₀, iteratedDeriv_neg, abs_neg]
    exact windowCutoff_jet_bound hM hBump j hj x

private theorem iteratedDeriv_product_le {f g : ℝ → ℝ} {n : ℕ} {x A B : ℝ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (hA : 0 ≤ A)
    (hF : ∀ i ≤ n, |iteratedDeriv i f x| ≤ A)
    (hG : ∀ i ≤ n, |iteratedDeriv i g x| ≤ B) :
    |iteratedDeriv n (fun y => f y * g y) x| ≤ (2 : ℝ) ^ n * (A * B) := by
  rw [iteratedDeriv_fun_mul hf hg]
  have hChoose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        |(n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range (n + 1))
        (fun i => (n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hBinom : 0 ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
      rw [abs_mul, abs_mul, abs_of_nonneg hBinom, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hF i hi') (hG (n - i) (Nat.sub_le n i))
        (abs_nonneg _) hA) hBinom
    _ = _ := by rw [← Finset.sum_mul, hChoose]

private theorem scaledCutoff_product_jet_bound {g : ℝ → ℝ} {A B M : ℝ} {m j : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 1 ≤ M) (hMax : m ≤ 7) (hj : j ≤ m)
    (hBump : ∀ i ≤ 7, ∀ x, |iteratedDeriv i (windowBump : ℝ → ℝ) x| ≤ A)
    (hg : ContDiff ℝ m g)
    (hG : ∀ x, |x| ≤ M → ∀ i ≤ m, |iteratedDeriv i g x| ≤ B) (x : ℝ) :
    |iteratedDeriv j (fun y => windowCutoff M y * g y) x| ≤ (2 : ℝ) ^ m * (A * B) := by
  by_cases hx : |x| ≤ M
  · have hj' : (j : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hj
    refine (iteratedDeriv_product_le (contDiff_windowCutoff M).contDiffAt
      (hg.of_le hj').contDiffAt hA (fun i hi => windowCutoff_jet_bound hM hBump i
        (hi.trans (hj.trans hMax)) x) (fun i hi => hG x hx i (hi.trans hj))).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
      (mul_nonneg hA hB)
  · have hNear : {y : ℝ | M < |y|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds (lt_of_not_ge hx)
    have hEq : (fun y => windowCutoff M y * g y) =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [hNear] with z hz
      have hz' : M < |z| := hz
      rw [windowCutoff_eq_zero (zero_lt_one.trans_le hM) (by linarith only [hz', hM]), zero_mul]
    rw [hEq.iteratedDeriv_eq j, iteratedDeriv_fun_const_zero, abs_zero]
    positivity

private theorem graded_jet_le {h : ℝ → ℝ} {C D u α x : ℝ} {i j : ℕ}
    (hC : 0 ≤ C) (hu₀ : 0 < u) (hu₁ : u ≤ 1) (hSmall : D * u ^ α ≤ 1)
    (hi : 1 ≤ i) (hi₄ : i ≤ 4) (hij : i ≤ j) (hj₇ : j ≤ 7)
    (hLow : ∀ k, 1 ≤ k → k ≤ 4 → |iteratedDeriv k h x| ≤ C * u ^ k)
    (hHigh : ∀ k, 5 ≤ k → k ≤ 7 → |iteratedDeriv k h x| ≤ C * D * u ^ (4 + α)) :
    |iteratedDeriv j h x| ≤ C * u ^ i := by
  by_cases hj₄ : j ≤ 4
  · exact (hLow j (hi.trans hij) hj₄).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hu₀.le hu₁ hij) hC)
  · have hPower : u ^ (4 + α) = u ^ (4 : ℕ) * u ^ α := by
      rw [Real.rpow_add hu₀, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ C * D * u ^ (4 + α) := hHigh j (by omega) hj₇
      _ = (C * u ^ (4 : ℕ)) * (D * u ^ α) := by rw [hPower]; ring
      _ ≤ C * u ^ (4 : ℕ) := mul_le_of_le_one_right (by positivity) hSmall
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu₀.le hu₁ hi₄) hC

/-- Both cutoffs preserve the orders needed for the bounded `C^{2+α}`
shape-derivative directions in the frozen estimate. -/
theorem exists_graded_frame_cutoff_bounds (C : ℝ) (hC : 0 ≤ C) :
    ∃ K > (0 : ℝ), ∀ {M u α D : ℝ} {h : ℝ → ℝ},
      16 ≤ M → 0 < u → u ≤ 1 → 0 ≤ α → α ≤ 1 → D * u ^ α ≤ 1 → h 0 = 1 →
      ContDiff ℝ (7 : ℕ) h →
      (∀ x, |x| ≤ M → ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j h x| ≤ C * u ^ j) →
      (∀ x, |x| ≤ M → ∀ j, 5 ≤ j → j ≤ 7 → |iteratedDeriv j h x| ≤ C * D * u ^ (4 + α)) →
      let b := localizedRadius M h
      let N := M / 16
      HolderBounds α (K * (M * u)) (fun x => b x - 1) ∧
      ∀ i, 1 ≤ i → i ≤ 4 →
        HolderBounds α (K * (M * u)) (iteratedDeriv i b) ∧
        HolderBounds α (K * u ^ i) (fun x => windowCutoff N x * iteratedDeriv i b x) ∧
        HolderBounds α (K * (M * u)) (fun x => (1 - windowCutoff N x) * iteratedDeriv i b x) ∧
        (∀ x, windowCutoff N x * iteratedDeriv i b x = windowCutoff N x * iteratedDeriv i h x) ∧
        (∀ x, |x| ≤ N / 2 → (1 - windowCutoff N x) * iteratedDeriv i b x = 0) := by
  obtain ⟨A, hA, hBump⟩ := exists_windowBump_jet_bound
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  let B := 128 * A * C
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let K := 1 + 2 * (B + 8 * A * C + 8 * A * B)
  have hAC : 0 ≤ 8 * A * C := by positivity
  have hAB : 0 ≤ 8 * A * B := by positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hKB : 2 * B ≤ K := by dsimp only [K]; linarith only [hAC, hAB]
  have hKA : 2 * (8 * A * C) ≤ K := by dsimp only [K]; linarith only [hB, hAB]
  have hKAB : 2 * (8 * A * B) ≤ K := by dsimp only [K]; linarith only [hB, hAC]
  refine ⟨K, hK, ?_⟩
  intro M u α D h hM hu₀ hu₁ hα₀ hα₁ hSmall hZero hh hLow hHigh
  let b := localizedRadius M h
  let N := M / 16
  let w := fun x => b x - 1
  let g := fun x => h x - 1
  have hM₁ : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 16).trans hM
  have hM₀ : 0 < M := zero_lt_one.trans_le hM₁
  have hN₁ : 1 ≤ N := by dsimp only [N]; linarith only [hM]
  have hN₀ : 0 < N := zero_lt_one.trans_le hN₁
  have hMu : 0 ≤ M * u := by positivity
  have hGraded (x : ℝ) (hx : |x| ≤ M) (i j : ℕ) (hi : 1 ≤ i) (hi₄ : i ≤ 4)
      (hij : i ≤ j) (hj₇ : j ≤ 7) : |iteratedDeriv j h x| ≤ C * u ^ i :=
    graded_jet_le hC hu₀ hu₁ hSmall hi hi₄ hij hj₇ (hLow x hx) (hHigh x hx)
  have hGap (x : ℝ) (hx : |x| ≤ M) (j : ℕ) (hj : j ≤ 7) :
      |iteratedDeriv j g x| ≤ C * (M * u) := by
    cases j with
    | zero =>
        rw [iteratedDeriv_zero]
        calc
          |g x| ≤ (C * u) * |x| := by
            rw [show g x = h x - h 0 by simp only [g, hZero]]
            apply abs_sub_center_le_of_slope hM₀.le (fun z _ => hh.differentiable (by norm_num) z)
            · intro z hz
              simpa only [iteratedDeriv_one, pow_one] using hLow z (abs_le.mpr hz) 1 le_rfl (by norm_num)
            · exact abs_le.mp hx
          _ ≤ (C * u) * M := mul_le_mul_of_nonneg_left hx (mul_nonneg hC hu₀.le)
          _ = C * (M * u) := by ring
    | succ j =>
        have hG : g = fun z => (-1 : ℝ) + h z := by
          funext z
          exact sub_eq_neg_add _ _
        rw [hG, iteratedDeriv_const_add (Nat.succ_pos j)]
        calc
          _ ≤ C * u := by
            simpa only [pow_one] using hGraded x hx 1 (j + 1) le_rfl (by norm_num)
              (Nat.succ_pos _) hj
          _ ≤ _ := by
            have hWidth := mul_le_mul_of_nonneg_right hM₁ hu₀.le
            simpa only [one_mul] using mul_le_mul_of_nonneg_left hWidth hC
  have hw : w = fun x => windowCutoff M x * g x := by
    funext x
    simp only [w, b, localizedRadius, hZero, g, add_sub_cancel_left]
  have hgC : ContDiff ℝ (7 : ℕ) g := hh.sub contDiff_const
  have hwC : ContDiff ℝ (7 : ℕ) w := by
    rw [hw]
    exact (contDiff_windowCutoff M).mul hgC
  have hbC : ContDiff ℝ (7 : ℕ) b := by
    change ContDiff ℝ (7 : ℕ) (fun x => h 0 + windowCutoff M x * (h x - h 0))
    exact contDiff_const.add ((contDiff_windowCutoff M).mul (hh.sub contDiff_const))
  have hW (j : ℕ) (hj : j ≤ 7) (x : ℝ) : |iteratedDeriv j w x| ≤ B * (M * u) := by
    rw [hw]
    have h := scaledCutoff_product_jet_bound hA₀ (mul_nonneg hC hMu) hM₁ le_rfl hj hBump hgC hGap x
    refine h.trans_eq ?_
    dsimp only [B]
    norm_num
    ring
  have hRadius : HolderBounds α (K * (M * u)) w := by
    refine (holderBounds_of_three_jets hα₀ hα₁ (mul_nonneg hB hMu)
      (hwC.of_le (by norm_num)) (fun j hj => hW j (by omega))).mono ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKB hMu
  refine ⟨hRadius, ?_⟩
  intro i hi hi₄
  let p := iteratedDeriv i b
  let inner := fun x => windowCutoff N x * p x
  let outer := fun x => (1 - windowCutoff N x) * p x
  have hpC : ContDiff ℝ (3 : ℕ) p := contDiff_iteratedDeriv_of_add_le hbC (by omega)
  have hP (j : ℕ) (hj : j ≤ 3) (x : ℝ) : |iteratedDeriv j p x| ≤ B * (M * u) := by
    change |iteratedDeriv j (iteratedDeriv i b) x| ≤ _
    rw [iteratedDeriv_iteratedDeriv]
    have hEq : b = fun z => (1 : ℝ) + w z := by
      funext z
      change b z = 1 + (b z - 1)
      ring
    nth_rw 1 [hEq]
    rw [iteratedDeriv_const_add (by omega : 0 < j + i)]
    exact hW (j + i) (by omega) x
  have hInnerEq : inner = fun x => windowCutoff N x * iteratedDeriv i h x := by
    funext x
    change windowCutoff N x * iteratedDeriv i b x = _
    by_cases hx : |x| < M / 2
    · rw [(localizedRadius_eventuallyEq hM₀ h hx).iteratedDeriv_eq i]
    · have hFar := le_of_not_gt hx
      have hOff : (3 / 4 : ℝ) * N ≤ |x| := by dsimp only [N]; linarith only [hFar, hM₀]
      simp only [windowCutoff_eq_zero hN₀ hOff, zero_mul]
  have hInnerC : ContDiff ℝ (3 : ℕ) inner := (contDiff_windowCutoff N).mul hpC
  have hIn (j : ℕ) (hj : j ≤ 3) (x : ℝ) : |iteratedDeriv j inner x| ≤ 8 * A * (C * u ^ i) := by
    rw [hInnerEq]
    have hiC : ContDiff ℝ (3 : ℕ) (iteratedDeriv i h) :=
      contDiff_iteratedDeriv_of_add_le hh (by omega)
    have hBnd (z : ℝ) (hz : |z| ≤ N) (k : ℕ) (hk : k ≤ 3) :
        |iteratedDeriv k (iteratedDeriv i h) z| ≤ C * u ^ i := by
      rw [iteratedDeriv_iteratedDeriv]
      have hzM : |z| ≤ M := by dsimp only [N] at hz; linarith only [hz, hM₀]
      exact hGraded z hzM i (k + i) hi hi₄ (by omega) (by omega)
    have h := scaledCutoff_product_jet_bound hA₀ (by positivity : 0 ≤ C * u ^ i) hN₁
      (by norm_num : (3 : ℕ) ≤ 7) hj hBump hiC hBnd x
    refine h.trans_eq ?_
    norm_num
    ring
  have hOuterC : ContDiff ℝ (3 : ℕ) outer := (contDiff_const.sub (contDiff_windowCutoff N)).mul hpC
  have hOut (j : ℕ) (hj : j ≤ 3) (x : ℝ) :
      |iteratedDeriv j outer x| ≤ 8 * A * (B * (M * u)) := by
    have hj' : (j : ℕ∞ω) ≤ (3 : ℕ∞ω) := by exact_mod_cast hj
    have hχ : ContDiff ℝ j (fun z => 1 - windowCutoff N z) :=
      contDiff_const.sub (contDiff_windowCutoff N)
    have h := iteratedDeriv_product_le hχ.contDiffAt (hpC.of_le hj').contDiffAt hA₀
      (fun k hk => cutoffComplement_jet_bound hA hN₁ hBump k (by omega) x)
      (fun k hk => hP k (hk.trans hj) x)
    refine h.trans ?_
    have hPow : (2 : ℝ) ^ j ≤ 8 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_right hPow (mul_nonneg hA₀ (mul_nonneg hB hMu))).trans_eq
      (by ring)
  refine ⟨(holderBounds_of_three_jets hα₀ hα₁ (mul_nonneg hB hMu) hpC hP).mono ?_,
    (holderBounds_of_three_jets hα₀ hα₁ (by positivity) hInnerC hIn).mono ?_,
    (holderBounds_of_three_jets hα₀ hα₁ (by positivity) hOuterC hOut).mono ?_,
    congrFun hInnerEq, ?_⟩
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKB hMu
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKA (pow_nonneg hu₀.le i)
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKAB hMu
  · intro x hx
    rw [windowCutoff_eq_one hN₀ hx, sub_self, zero_mul]

end DropFormation.Manuscript.AppD.Lemma02FrameCutoff
