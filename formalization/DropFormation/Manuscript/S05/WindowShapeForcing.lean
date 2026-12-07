import DropFormation.Manuscript.S05.WindowFixedForceRegularity
import DropFormation.Manuscript.S05.WindowCentralForcing
import DropFormation.Manuscript.S05.WindowReciprocalBounds
import DropFormation.Manuscript.S05.WindowCorrectedVelocity
import DropFormation.Manuscript.S05.WindowPartitionScreening
import DropFormation.Manuscript.S05.WindowLocalizedDirections
import DropFormation.Manuscript.S05.WindowShapePartitions
import DropFormation.Manuscript.S05.WindowRealCommutator
import DropFormation.Manuscript.S05.WindowScreeningAdapter
import DropFormation.Manuscript.S05.WindowForcingDecay
import DropFormation.Manuscript.S05.Theorem02WindowInterpolation
import DropFormation.Manuscript.AppD.Lemma02LineTranslation
import DropFormation.Manuscript.AppC.Lemma06Statement
import DropFormation.Manuscript.AppC.Prop01Statement

/-!
# Slice-wise order-nine forcing bounds for the moving window

At an interior normalized time `r ∈ (s₀, 0)`, the smoothed localized window radius
`bSharp = localizedRadius M (windowChart ... r)` satisfies C¹/C² smallness for C.1,
allowing us to instantiate `AppC.Prop01Statement`, translate the C.1 operator along
`AppD.Lemma02LineTranslation`, split the order-nine shape derivative into local and remote
parts, and assemble the Hölder estimate for `WindowCentralForcing.orderNineForcing`.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.S05.WindowShapeForcing

open Filter MeasureTheory Set
open scoped BigOperators ContDiff FourierTransform SchwartzMap Topology
open AppC.Lemma04AngularKernelBounds AppC.Lemma04CommutatorExtension
  AppC.Lemma04DyadicMultiplier AppC.Lemma04HolderInput AppC.Lemma04SeparatedConvolution
open AppC.Lemma06Cutoff AppC.Lemma06Kinematics AppC.Lemma06Statement
open AppC.Prop01GraphBoundary AppC.Prop01HolderRestriction AppC.Prop01Perturbation
  AppC.Prop01Statement AppC.WindowSetting
open AppD.Lemma02LineTranslation AppG.ExteriorShift AppG.ExteriorShiftPartitions
open S06.Prop01HolderCalculus Theorem02FirstContact Theorem02InductionQuantity
  Theorem02WindowHypotheses WindowBetaForcing WindowCentralForcing WindowCorrectedVelocity
  WindowFixedForceRegularity WindowForcingDecay WindowLocalizedDirections
  WindowOrderNineLeibniz WindowPartitionScreening WindowRealCommutator
  WindowReciprocalBounds WindowScreeningAdapter WindowShapePartitions

noncomputable section

/-- The central spatial half-width enclosing the dilated spatial cutoff `[-2*hi, 2*hi]`. -/
def centralHalfWidth (K : ℝ) : ℝ := 2 * Real.exp (2 * (K + 2))

theorem four_le_centralHalfWidth {K : ℝ} (hK : 0 ≤ K) : 4 ≤ centralHalfWidth K := by
  have hexp : 2 ≤ Real.exp (2 * (K + 2)) := by
    have h4 : (4 : ℝ) ≤ 2 * (K + 2) := by linarith only [hK]
    have hExp1 : 2 * (K + 2) + 1 ≤ Real.exp (2 * (K + 2)) := Real.add_one_le_exp (2 * (K + 2))
    linarith only [h4, hExp1]
  unfold centralHalfWidth
  linarith only [hexp]

private theorem contDiff_iteratedDeriv_nat {f : ℝ → ℝ} {n k : ℕ}
    (hf : ContDiff ℝ ((n + k : ℕ)) f) : ContDiff ℝ n (iteratedDeriv k f) := by
  induction k generalizing n with
  | zero =>
    simpa only [iteratedDeriv_zero, Nat.add_zero] using hf
  | succ k ih =>
    have hf1 : ContDiff ℝ (((n + 1) + k : ℕ)) f := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hf
    have hK := ih hf1
    rw [Nat.cast_succ] at hK
    rw [iteratedDeriv_succ]
    exact (contDiff_succ_iff_deriv.mp hK).2.2

private theorem contDiff_infty_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_iteratedDeriv_nat (hf.of_le (by simp))

private theorem coe_nat_le_infty (j : ℕ) : ((j : ℕ) : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private theorem contDiff_windowCutoff_infty (M : ℝ) : ContDiff ℝ ∞ (windowCutoff M) :=
  contDiff_windowCutoff M

private theorem iteratedDeriv_zero_fun (k : ℕ) (z : ℝ) : iteratedDeriv k (0 : ℝ → ℝ) z = 0 := by
  cases k with
  | zero => simp only [iteratedDeriv_zero, Pi.zero_apply]
  | succ k =>
    have hEq : (0 : ℝ → ℝ) = fun _ => (0 : ℝ) := rfl
    rw [hEq, iteratedDeriv_succ']
    simp

private theorem iteratedDeriv_const_zero (k : ℕ) (z : ℝ) :
    iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) z = 0 := by
  cases k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k =>
    have hD : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) := funext fun _ => deriv_const _ _
    rw [iteratedDeriv_succ']
    simp

private theorem onReal_injective {k : ℕ} {α : ℝ} :
    Function.Injective (LineHolderProfile.onReal (k := k) (α := α)) := by
  intro f g h
  apply Subtype.ext
  funext z
  refine Quotient.inductionOn z fun x => ?_
  exact congrFun h x

private theorem supported_eq_of_onReal_eq {α M : ℝ} {f g : LineSupportedHolderProfile 2 α M}
    (h : f.onReal = g.onReal) : f = g := by
  apply Subtype.ext
  exact onReal_injective h

private theorem iteratedDeriv_add_order (i j : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (i + j) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

private theorem hasCompactSupport_windowCutoff' {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (windowCutoff M) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) ?_
  intro z hz
  by_contra hOut
  have hAbs : (3 / 4 : ℝ) * M ≤ |z| := by
    have : M < |z| := lt_of_not_ge fun h => hOut (abs_le.mp h)
    linarith only [this, hM]
  exact (Function.mem_support.mp hz) (windowCutoff_eq_zero hM hAbs)

private theorem iteratedDeriv_scale {f : ℝ → ℝ} (c : ℝ) (k : ℕ)
    (hf : ContDiff ℝ k f) (x : ℝ) :
    iteratedDeriv k (fun y => f (c * y)) x = c ^ k * iteratedDeriv k f (c * x) := by
  induction k generalizing x with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ k ih =>
    have hf_k : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hEq : iteratedDeriv k (fun y => f (c * y)) =
        fun y => c ^ k * iteratedDeriv k f (c * y) :=
      funext (ih hf_k)
    have hCont1 : ContDiff ℝ 1 (iteratedDeriv k f) :=
      contDiff_iteratedDeriv_nat (by simpa only [Nat.add_comm 1 k] using hf)
    have hDiff : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) (c * x)) (c * x) :=
      (hCont1.differentiable (by decide) (c * x)).hasDerivAt
    have hComp : HasDerivAt (fun y => c ^ k * iteratedDeriv k f (c * y))
        (c ^ k * (deriv (iteratedDeriv k f) (c * x) * c)) x :=
      ((hDiff.comp x ((hasDerivAt_id x).const_mul c))).const_mul (c ^ k) |>.congr_deriv (by
        simp)
    rw [iteratedDeriv_succ, hEq, hComp.deriv, iteratedDeriv_succ, pow_succ']
    ring

private theorem exists_windowCutoff_unit_bound (K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ K, ∀ z : ℝ, |iteratedDeriv j (windowCutoff 1) z| ≤ C := by
  have hJet (j : ℕ) : ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ z : ℝ, |iteratedDeriv j (windowCutoff 1) z| ≤ Cj := by
    have hCont : Continuous (fun z => |iteratedDeriv j (windowCutoff 1) z|) :=
      ((contDiff_windowCutoff_infty 1).continuous_iteratedDeriv j (by simp)).abs
    obtain ⟨Cj, hCj⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hCont.continuousOn
    refine ⟨max 0 Cj, le_max_left 0 Cj, fun z => ?_⟩
    by_cases hz : z ∈ Icc (-1 : ℝ) 1
    · exact (le_abs_self _ |>.trans (by simpa only [Real.norm_eq_abs, abs_abs] using hCj z hz)).trans
        (le_max_right 0 Cj)
    · have hLt : (3 / 4 : ℝ) * 1 < |z| := by
        have : 1 < |z| := lt_of_not_ge fun h => hz (abs_le.mp h)
        linarith
      have hEv : windowCutoff 1 =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hLt] with y hy
        exact windowCutoff_eq_zero zero_lt_one hy.le
      rw [hEv.iteratedDeriv_eq j, iteratedDeriv_const_zero, abs_zero]
      exact le_max_left 0 Cj
  choose Cj hCj0 hCjB using hJet
  refine ⟨1 + ∑ j ∈ Finset.range (K + 1), Cj j,
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hCj0 j), fun j hj z => ?_⟩
  have hMem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (hCjB j z).trans <|
    (Finset.single_le_sum (fun i _ => hCj0 i) hMem).trans (le_add_of_nonneg_left zero_le_one)

/-- Fixed numerical bound for derivatives of `windowCutoff 1` up to order `K`. -/
def bumpBound (K : ℕ) : ℝ := Classical.choose (exists_windowCutoff_unit_bound K)

theorem one_le_bumpBound (K : ℕ) : 1 ≤ bumpBound K :=
  (Classical.choose_spec (exists_windowCutoff_unit_bound K)).1

theorem abs_iteratedDeriv_windowCutoff_le {K : ℕ} {M : ℝ} (hM : 1 ≤ M)
    {j : ℕ} (hj : j ≤ K) (z : ℝ) :
    |iteratedDeriv j (windowCutoff M) z| ≤ bumpBound K := by
  have hEq : windowCutoff M = fun y => windowCutoff 1 (M⁻¹ * y) := funext fun y => by
    simp only [windowCutoff, div_eq_inv_mul, inv_one, one_mul]
  rw [hEq, iteratedDeriv_scale M⁻¹ j ((contDiff_windowCutoff_infty 1).of_le (by simp)) z, abs_mul,
    abs_pow, abs_of_pos (inv_pos.mpr (by linarith only [hM]))]
  have hInv : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hPow : (M⁻¹) ^ j ≤ 1 := pow_le_one₀ (inv_pos.mpr (by linarith only [hM])).le hInv
  have hUnit := (Classical.choose_spec (exists_windowCutoff_unit_bound K)).2 j hj (M⁻¹ * z)
  exact (mul_le_mul hPow hUnit (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem abs_iteratedDeriv_windowCutoff_pos_le {K : ℕ} {M : ℝ} (hM : 1 ≤ M)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ K) (z : ℝ) :
    |iteratedDeriv j (windowCutoff M) z| ≤ M⁻¹ * bumpBound K := by
  have hEq : windowCutoff M = fun y => windowCutoff 1 (M⁻¹ * y) := funext fun y => by
    simp only [windowCutoff, div_eq_inv_mul, inv_one, one_mul]
  rw [hEq, iteratedDeriv_scale M⁻¹ j ((contDiff_windowCutoff_infty 1).of_le (by simp)) z, abs_mul,
    abs_pow, abs_of_pos (inv_pos.mpr (by linarith only [hM]))]
  have hInv0 : 0 ≤ M⁻¹ := (inv_pos.mpr (by linarith only [hM])).le
  have hInv1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hPow : (M⁻¹) ^ j ≤ M⁻¹ := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
    rw [pow_succ']
    exact mul_le_of_le_one_right hInv0 (pow_le_one₀ hInv0 hInv1)
  exact mul_le_mul hPow ((Classical.choose_spec (exists_windowCutoff_unit_bound K)).2 j hj (M⁻¹ * z))
    (abs_nonneg _) hInv0

theorem holderBound_Icc_of_deriv {a b σ B L : ℝ} (_hab : a ≤ b) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hfDiff : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hSup : ∀ x ∈ Icc a b, |f x| ≤ B) (hDeriv : ∀ x ∈ Icc a b, |deriv f x| ≤ L) :
    HolderBound (Icc a b) σ B (max L (2 * B)) f := by
  have hLip := abs_sub_le_of_derivative_bound (convex_Icc a b)
    (fun x hx => (hfDiff x hx).hasDerivAt.hasDerivWithinAt) hDeriv
  refine ⟨hB, le_max_of_le_left hL, hSup, fun x hx y hy => ?_⟩
  by_cases hNear : |y - x| ≤ 1
  · rcases eq_or_lt_of_le (abs_nonneg (y - x)) with h0 | hPos
    · have hEq : y = x := sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
      subst hEq
      simp only [sub_self, abs_zero]
      exact mul_nonneg (le_max_of_le_left hL) (Real.rpow_nonneg le_rfl _)
    · have hPow : |y - x| ≤ |y - x| ^ σ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hPos hNear hσ₁
      exact (hLip x hx y hy).trans
        (mul_le_mul (le_max_left L (2 * B)) hPow (abs_nonneg _) (le_max_of_le_left hL))
  · have hGt : 1 < |y - x| := lt_of_not_ge hNear
    have hPow : 1 ≤ |y - x| ^ σ := Real.one_le_rpow hGt.le hσ₀
    have hDiff : |f y - f x| ≤ 2 * B := (abs_sub _ _).trans (by
      linarith only [hSup y hy, hSup x hx])
    calc
      |f y - f x| ≤ (2 * B) * 1 := by linarith only [hDiff]
      _ ≤ (2 * B) * |y - x| ^ σ := mul_le_mul_of_nonneg_left hPow (by positivity)
      _ ≤ max L (2 * B) * |y - x| ^ σ :=
        mul_le_mul_of_nonneg_right (le_max_right L (2 * B)) (Real.rpow_nonneg (abs_nonneg _) _)

theorem holderBound_global_of_compact {M σ B H : ℝ} (hM : 1 ≤ M) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {f : ℝ → ℝ} (hSupp : ∀ z ∉ Icc (-(3 / 4 * M)) (3 / 4 * M), f z = 0)
    (hf : HolderBound (Icc (-M) M) σ B H f) :
    HolderBound univ σ B (max H (4 * B)) f := by
  have hSub : Icc (-(3 / 4 * M)) (3 / 4 * M) ⊆ Icc (-M) M := fun z hz =>
    ⟨by linarith only [hz.1, hM], by linarith only [hz.2, hM]⟩
  have hB : 0 ≤ B := hf.bound_nonneg
  have hSep (x y : ℝ) (hx : x ∈ Icc (-(3 / 4 * M)) (3 / 4 * M)) (hy : y ∉ Icc (-M) M) :
      |f x| ≤ 4 * B * |y - x| ^ σ := by
    have hDist : 1 / 4 ≤ |y - x| := by
      have hyAbs : M < |y| := lt_of_not_ge fun h => hy (abs_le.mp h)
      have hxAbs : |x| ≤ 3 / 4 * M := abs_le.mpr hx
      have hTri : |y| - |x| ≤ |y - x| := by
        simpa only [sub_add_cancel] using sub_le_iff_le_add.mpr (abs_add_le (y - x) x)
      linarith only [hyAbs, hxAbs, hTri, hM]
    have hPow : (1 / 4 : ℝ) ≤ |y - x| ^ σ := by
      have h1 : (1 / 4 : ℝ) ^ (1 : ℝ) ≤ (1 / 4 : ℝ) ^ σ :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hσ₁
      have h2 : (1 / 4 : ℝ) ^ σ ≤ |y - x| ^ σ :=
        Real.rpow_le_rpow (by norm_num) hDist hσ₀
      linarith only [Real.rpow_one (1 / 4 : ℝ), h1, h2]
    calc
      |f x| ≤ B := hf.abs_le x (hSub hx)
      _ = 4 * B * (1 / 4) := by ring
      _ ≤ 4 * B * |y - x| ^ σ := mul_le_mul_of_nonneg_left hPow (by positivity)
  refine ⟨hB, le_max_of_le_left hf.increment_nonneg, fun x _ => ?_, fun x _ y _ => ?_⟩
  · by_cases hx : x ∈ Icc (-M) M
    · exact hf.abs_le x hx
    · rw [hSupp x (fun h => hx (hSub h)), abs_zero]
      exact hB
  · by_cases hx : x ∈ Icc (-M) M <;> by_cases hy : y ∈ Icc (-M) M
    · exact (hf.abs_sub_le x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left H (4 * B)) (Real.rpow_nonneg (abs_nonneg _) _))
    · by_cases hxIn : x ∈ Icc (-(3 / 4 * M)) (3 / 4 * M)
      · rw [hSupp y (fun h => hy (hSub h)), zero_sub, abs_neg]
        exact (hSep x y hxIn hy).trans
          (mul_le_mul_of_nonneg_right (le_max_right H (4 * B)) (Real.rpow_nonneg (abs_nonneg _) _))
      · rw [hSupp x hxIn, hSupp y (fun h => hy (hSub h)), sub_self, abs_zero]
        exact mul_nonneg (le_max_of_le_left hf.increment_nonneg) (Real.rpow_nonneg (abs_nonneg _) _)
    · by_cases hyIn : y ∈ Icc (-(3 / 4 * M)) (3 / 4 * M)
      · rw [hSupp x (fun h => hx (hSub h)), sub_zero]
        have hS := hSep y x hyIn hx
        rw [abs_sub_comm] at hS
        exact hS.trans
          (mul_le_mul_of_nonneg_right (le_max_right H (4 * B)) (Real.rpow_nonneg (abs_nonneg _) _))
      · rw [hSupp x (fun h => hx (hSub h)), hSupp y hyIn, sub_self, abs_zero]
        exact mul_nonneg (le_max_of_le_left hf.increment_nonneg) (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [hSupp x (fun h => hx (hSub h)), hSupp y (fun h => hy (hSub h)), sub_self, abs_zero]
      exact mul_nonneg (le_max_of_le_left hf.increment_nonneg) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem holderBound_finset_sum {ι : Type*} (s : Finset ι) {D : Set ℝ} {σ : ℝ}
    {B : ι → ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, HolderBound D σ (B i) (B i) (f i)) :
    HolderBound D σ (∑ i ∈ s, B i) (∑ i ∈ s, B i) (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨le_rfl, le_rfl, fun _ _ => by simp, fun _ _ _ _ => by simp⟩
  | @insert a s ha ih =>
    have haB := hf a (Finset.mem_insert_self a s)
    have hsB := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hEq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z :=
      funext fun z => Finset.sum_insert ha
    rw [hEq, Finset.sum_insert ha]
    exact haB.add_same hsB

private theorem holderBound_mul_cut_Icc {M σ Cg D : ℝ} (hM : 1 ≤ M) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hCg : 0 ≤ Cg) (hD : 0 ≤ D) {g h : ℝ → ℝ}
    (hgDiff : ∀ z ∈ Icc (-M) M, DifferentiableAt ℝ g z)
    (hgSup : ∀ z ∈ Icc (-M) M, |g z| ≤ Cg)
    (hgDer : ∀ z ∈ Icc (-M) M, |deriv g z| ≤ Cg)
    (hgSupp : ∀ z ∉ Icc (-(3 / 4 * M)) (3 / 4 * M), g z = 0)
    (hh : HolderBound (Icc (-M) M) σ D D h) :
    HolderBound univ σ (16 * Cg * D) (16 * Cg * D) (fun z => g z * h z) := by
  have hgHB : HolderBound (Icc (-M) M) σ (2 * Cg) (2 * Cg) g :=
    (holderBound_Icc_of_deriv (by linarith only [hM]) hσ₀ hσ₁ hCg hCg hgDiff hgSup hgDer).weaken
      (by linarith only [hCg]) (by simp only [max_eq_right (by linarith only [hCg] : Cg ≤ 2 * Cg)]; rfl)
  have hProd : HolderBound (Icc (-M) M) σ (4 * Cg * D) (4 * Cg * D) (fun z => g z * h z) :=
    (hgHB.mul_same hh).weaken (by ring_nf; rfl) (by ring_nf; rfl)
  refine (holderBound_global_of_compact hM hσ₀ hσ₁
    (fun z hz => by rw [hgSupp z hz, zero_mul]) hProd).weaken ?_ ?_
  · have hPos : 0 ≤ Cg * D := mul_nonneg hCg hD
    linarith only [hPos]
  · simp only [max_eq_right (by linarith only [mul_nonneg hCg hD] :
      4 * Cg * D ≤ 4 * (4 * Cg * D))]
    ring_nf; rfl

private theorem lineSupportedProfile_of_bounds {M σ B H : ℝ} (_hM : 0 < M)
    (_hB : 0 ≤ B) (hH : 0 ≤ H) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hSupp : ∀ z ∉ Icc (-M) M, f z = 0)
    (hJet : ∀ j ≤ 2, ∀ z : ℝ, |iteratedDeriv j f z| ≤ B)
    (hInc : HolderBound univ σ B H (iteratedDeriv 2 f)) :
    ∃ w : LineSupportedHolderProfile 2 σ (M + 1), w.onReal = f ∧ ‖w‖ ≤ 3 * B + H := by
  let v := LineHolderProfile.ofBounds (k := 2) (α := σ) (hf.of_le (by norm_num)) hH
    (fun j hj z => hJet j hj z) (fun x y => hInc.abs_sub_le y (mem_univ y) x (mem_univ x))
  have hvSupp : v ∈ lineSupportedHolderSubmodule 2 σ (M + 1) := by
    intro z hz
    rw [LineHolderProfile.ofBounds_onReal]
    exact hSupp z (fun hm => hz ⟨by linarith only [hm.1], by linarith only [hm.2]⟩)
  refine ⟨⟨v, hvSupp⟩, rfl, ?_⟩
  change ‖v‖ ≤ 3 * B + H
  exact (LineHolderProfile.norm_ofBounds_le (k := 2) (α := σ) (hf.of_le (by norm_num)) hH
    (fun j hj z => hJet j hj z) (fun x y => hInc.abs_sub_le y (mem_univ y) x (mem_univ x))).trans_eq
    (by simp)

private theorem lineSupportedProfile_of_C3 {M σ B : ℝ} (hM : 0 < M)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hB : 0 ≤ B) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hSupp : ∀ z ∉ Icc (-M) M, f z = 0)
    (hJet : ∀ j ≤ 3, ∀ z : ℝ, |iteratedDeriv j f z| ≤ B) :
    ∃ w : LineSupportedHolderProfile 2 σ (M + 1), w.onReal = f ∧ ‖w‖ ≤ 7 * B := by
  have hInc2 : HolderBound univ σ B (4 * B) (iteratedDeriv 2 f) := by
    refine ⟨hB, by positivity, fun z _ => hJet 2 (by decide) z, fun x _ y _ => ?_⟩
    by_cases hNear : |y - x| ≤ 1
    · have h2Cont : ContDiff ℝ 1 (iteratedDeriv 2 f) :=
        contDiff_iteratedDeriv_nat (n := 1) (k := 2) (by simpa using hf)
      have hLip : |iteratedDeriv 2 f y - iteratedDeriv 2 f x| ≤ B * |y - x| :=
        abs_sub_le_of_derivative_bound convex_univ
          (fun z _ => (h2Cont.differentiable (by decide) z).hasDerivAt.hasDerivWithinAt)
          (fun z _ => by simpa only [← iteratedDeriv_succ] using hJet 3 (by decide) z)
          x (mem_univ x) y (mem_univ y)
      rcases eq_or_lt_of_le (abs_nonneg (y - x)) with h0 | hPos
      · have hEq : y = x := sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
        subst hEq; simp; positivity
      · have hPow : |y - x| ≤ |y - x| ^ σ := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hPos hNear hσ₁
        exact hLip.trans (mul_le_mul_of_nonneg_left hPow hB |>.trans
          (mul_le_mul_of_nonneg_right (by linarith only [hB]) (Real.rpow_nonneg (abs_nonneg _) _)))
    · have hPow : 1 ≤ |y - x| ^ σ := Real.one_le_rpow (lt_of_not_ge hNear).le hσ₀
      have hDiff : |iteratedDeriv 2 f y - iteratedDeriv 2 f x| ≤ 2 * B :=
        (abs_sub _ _).trans (by linarith only [hJet 2 (by decide) y, hJet 2 (by decide) x])
      calc
        _ ≤ 2 * B * 1 := by linarith only [hDiff]
        _ ≤ 4 * B * |y - x| ^ σ := mul_le_mul (by linarith only [hB]) hPow zero_le_one (by positivity)
  exact (lineSupportedProfile_of_bounds hM hB (by positivity) hf hSupp
    (fun j hj => hJet j (by omega)) hInc2).imp fun w hw => ⟨hw.1, hw.2.trans_eq (by ring)⟩

private theorem lineHolderProfile3_of_C4 {σ B : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hB : 0 ≤ B) {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hJet : ∀ j ≤ 4, ∀ z : ℝ, |iteratedDeriv j f z| ≤ B) :
    ∃ w : LineHolderProfile 3 σ, w.onReal = f ∧ ‖w‖ ≤ 6 * B := by
  have hInc : ∀ x y : ℝ, |iteratedDeriv 3 f x - iteratedDeriv 3 f y| ≤ (2 * B) * |x - y| ^ σ := by
    intro x y
    by_cases hNear : |x - y| ≤ 1
    · have h3Cont : ContDiff ℝ 1 (iteratedDeriv 3 f) :=
        contDiff_iteratedDeriv_nat (n := 1) (k := 3) (by simpa using hf)
      have hLip : |iteratedDeriv 3 f x - iteratedDeriv 3 f y| ≤ B * |x - y| :=
        abs_sub_le_of_derivative_bound convex_univ
          (fun z _ => (h3Cont.differentiable (by decide) z).hasDerivAt.hasDerivWithinAt)
          (fun z _ => by simpa only [← iteratedDeriv_succ] using hJet 4 (by decide) z)
          y (mem_univ y) x (mem_univ x)
      rcases eq_or_lt_of_le (abs_nonneg (x - y)) with h0 | hPos
      · have hEq : x = y := sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
        subst hEq; simp; positivity
      · have hPow : |x - y| ≤ |x - y| ^ σ := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hPos hNear hσ₁
        exact hLip.trans (mul_le_mul_of_nonneg_left hPow hB |>.trans
          (mul_le_mul_of_nonneg_right (by linarith only [hB]) (Real.rpow_nonneg (abs_nonneg _) _)))
    · have hPow : 1 ≤ |x - y| ^ σ := Real.one_le_rpow (lt_of_not_ge hNear).le hσ₀
      have hDiff : |iteratedDeriv 3 f x - iteratedDeriv 3 f y| ≤ 2 * B :=
        (abs_sub _ _).trans (by linarith only [hJet 3 (by decide) x, hJet 3 (by decide) y])
      calc
        _ ≤ 2 * B * 1 := by linarith only [hDiff]
        _ ≤ 2 * B * |x - y| ^ σ := mul_le_mul_of_nonneg_left hPow (by positivity)
  let w := LineHolderProfile.ofBounds (k := 3) (α := σ) (hf.of_le (by norm_num)) (by positivity)
    (fun j hj => hJet j (by omega)) hInc
  refine ⟨w, rfl, ?_⟩
  exact (LineHolderProfile.norm_ofBounds_le (k := 3) (α := σ) (hf.of_le (by norm_num)) (by positivity)
    (fun j hj => hJet j (by omega)) hInc).trans_eq (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)

private theorem lineHolderProfile1_of_bounds {σ B H : ℝ} (_hB : 0 ≤ B) (hH : 0 ≤ H)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hJet : ∀ j ≤ 1, ∀ z : ℝ, |iteratedDeriv j f z| ≤ B)
    (hInc : HolderBound univ σ B H (iteratedDeriv 1 f)) :
    ∃ w : LineHolderProfile 1 σ, w.onReal = f ∧ ‖w‖ ≤ 2 * B + H := by
  let w := LineHolderProfile.ofBounds (k := 1) (α := σ) (hf.of_le (by norm_num)) hH
    hJet (fun x y => hInc.abs_sub_le y (mem_univ y) x (mem_univ x))
  refine ⟨w, rfl, ?_⟩
  exact (LineHolderProfile.norm_ofBounds_le (k := 1) (α := σ) (hf.of_le (by norm_num)) hH
    hJet (fun x y => hInc.abs_sub_le y (mem_univ y) x (mem_univ x))).trans_eq
    (by simp)

theorem realProfileLInf_toTD_eq {f : ℝ → ℝ} {B₁ B₂ : ℝ}
    (hf : Continuous f) (hB₁ : ∀ x, |f x| ≤ B₁) (hB₂ : ∀ x, |f x| ≤ B₂) :
    Lp.toTemperedDistribution (realProfileLInf hf hB₁) =
      Lp.toTemperedDistribution (realProfileLInf hf hB₂) := by
  congr 1

theorem eq_of_toTemperedDistribution_realProfileLInf_eq {f g : ℝ → ℝ} {Bf Bg : ℝ}
    (hf : Continuous f) (hBf : ∀ x, |f x| ≤ Bf)
    (hg : Continuous g) (hBg : ∀ x, |g x| ≤ Bg)
    (hTD : Lp.toTemperedDistribution (realProfileLInf hf hBf) =
      Lp.toTemperedDistribution (realProfileLInf hg hBg)) :
    ∀ x : ℝ, f x = g x := by
  have hLp : realProfileLInf hf hBf = realProfileLInf hg hBg :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := ⊤)) hTD
  have hAE : (fun x : ℝ => (f x : ℂ)) =ᵐ[volume] fun x : ℝ => (g x : ℂ) :=
    (realProfileLInf_ae hf hBf).symm.trans (by rw [hLp]; exact realProfileLInf_ae hg hBg)
  have hEqC := Measure.eq_of_ae_eq hAE (Complex.continuous_ofReal.comp hf)
    (Complex.continuous_ofReal.comp hg)
  intro x
  exact Complex.ofReal_injective (congrFun hEqC x)

/-- Interior chart slices are `C^∞`. -/
theorem windowChart_contDiff_top {L α : ℝ} {h : ℝ → HolderProfile L 10 α} {tb : ℝ}
    (hSmooth : IsSmoothPositiveTime (fun t => (h t : AddCircle L → ℝ)) tb)
    {Z : ℝ → ℝ} {t₀ z₀ r : ℝ} (hr : physicalTime t₀ (graphLift h t₀ z₀) r ∈ Ioo 0 tb) :
    ContDiff ℝ ∞ (windowChart (graphLift h) Z t₀ (graphLift h t₀ z₀) r) := by
  let ρ := graphLift h t₀ z₀
  let t := physicalTime t₀ ρ r
  have hArg : ContDiff ℝ ∞ (fun x : ℝ => (t, Z r + ρ * x)) :=
    contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hComp : ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (fun x : ℝ => liftCircle L (h t).val (Z r + ρ * x)) univ :=
    hSmooth.comp hArg.contDiffOn (fun x _ => ⟨hr, mem_univ _⟩)
  rw [contDiffOn_univ] at hComp
  change ContDiff ℝ ∞ (fun x => liftCircle L (h t).val (Z r + ρ * x) / ρ)
  exact (hComp.of_le le_rfl).div_const ρ

private theorem localizedDefect_small_jets {b : ℝ → ℝ} {M ε : ℝ} (hM : 1 ≤ M) (hEps1 : ε ≤ 1)
    (hb : ContDiff ℝ 4 b)
    (hDeriv : ∀ z ∈ Icc (-M) M, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b z| ≤ ε ^ j) :
    (∀ z : ℝ, |localizedRadius M b z - b 0| ≤ M * ε) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        ∀ z : ℝ, |iteratedDeriv j (fun y => localizedRadius M b y - b 0) z| ≤
          16 * bumpBound 4 * ε := by
  have hM₀ : 0 < M := by linarith only [hM]
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨neg_nonpos.mpr hM₀.le, hM₀.le⟩
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (by
    simpa only [pow_one] using hDeriv 0 h0 1 le_rfl (by decide))
  have hSlope1 : ∀ z ∈ Icc (-M) M, |deriv b z| ≤ ε := fun z hz => by
    simpa only [iteratedDeriv_one, pow_one] using hDeriv z hz 1 le_rfl (by decide)
  have hC0 : ∀ z, |localizedRadius M b z - b 0| ≤ M * ε :=
    (localizedRadius_c0_bounds hM₀ (fun z _ => hb.differentiable (by decide) z) hSlope1).1
  refine ⟨hC0, fun j hj1 hj4 z => ?_⟩
  have hEqFun : (fun y => localizedRadius M b y - b 0) =
      fun y => windowCutoff M y * (b y - b 0) := funext fun y => by
    simp only [localizedRadius, add_sub_cancel_left]
  rw [hEqFun]
  by_cases hz : z ∈ Icc (-M) M
  · have hCutCont : ContDiffAt ℝ j (windowCutoff M) z :=
      ((contDiff_windowCutoff M (n := 4)).of_le (by exact_mod_cast hj4)).contDiffAt
    have hbSubCont : ContDiffAt ℝ j (fun y => b y - b 0) z :=
      ((hb.of_le (by exact_mod_cast hj4)).sub contDiff_const).contDiffAt
    rw [show (fun y => windowCutoff M y * (b y - b 0)) =
        (windowCutoff M) * (fun y => b y - b 0) from rfl,
      iteratedDeriv_mul hCutCont hbSubCont]
    have hTerm (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
        |↑(j.choose i) * iteratedDeriv i (windowCutoff M) z *
          iteratedDeriv (j - i) (fun y => b y - b 0) z| ≤
        (j.choose i : ℝ) * (bumpBound 4 * ε) := by
      have hiJ : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hiPos
      · have hCut0 : |iteratedDeriv 0 (windowCutoff M) z| ≤ bumpBound 4 :=
          abs_iteratedDeriv_windowCutoff_le hM (Nat.zero_le 4) z
        have hbSubEq : iteratedDeriv j (fun y => b y - b 0) z = iteratedDeriv j b z := by
          rw [show (fun y => b y - b 0) = fun y => (-b 0) + b y from funext fun y => by ring,
            iteratedDeriv_const_add hj1]
        have hPow : ε ^ j ≤ ε := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
          rw [pow_succ']
          exact mul_le_of_le_one_right hε0 (pow_le_one₀ hε0 hEps1)
        rw [Nat.sub_zero, hbSubEq]
        exact mul_le_mul hCut0 ((hDeriv z hz j hj1 hj4).trans hPow) (abs_nonneg _)
          ((zero_le_one).trans (one_le_bumpBound 4))
      · by_cases hij : i = j
        · rw [hij, Nat.sub_self, iteratedDeriv_zero]
          have hCutPos := abs_iteratedDeriv_windowCutoff_pos_le hM hiPos (hij ▸ hj4) z
          have hSubB : |b z - b 0| ≤ M * ε := by
            have hbDiff : ∀ y ∈ Icc (-M) M, DifferentiableAt ℝ b y := fun y _ =>
              hb.differentiable (by decide) y
            have hSubC := abs_sub_center_le_of_slope hM₀.le hbDiff hSlope1 hz
            exact hSubC.trans (by
              simpa only [mul_comm ε M] using mul_le_mul_of_nonneg_left (abs_le.mpr hz) hε0)
          calc
            |iteratedDeriv j (windowCutoff M) z| * |b z - b 0| ≤
                (M⁻¹ * bumpBound 4) * (M * ε) := by
              have hb4 : (0 : ℝ) ≤ bumpBound 4 := (zero_le_one).trans (one_le_bumpBound 4)
              exact mul_le_mul (hij ▸ hCutPos) hSubB (abs_nonneg _)
                (mul_nonneg (inv_nonneg.mpr hM₀.le) hb4)
            _ = (M⁻¹ * M) * (bumpBound 4 * ε) := by ring
            _ = bumpBound 4 * ε := by rw [inv_mul_cancel₀ hM₀.ne', one_mul]
        · have hSubPos : 1 ≤ j - i := by omega
          have hSubLe : j - i ≤ 4 := by omega
          have hbSubEq : iteratedDeriv (j - i) (fun y => b y - b 0) z =
              iteratedDeriv (j - i) b z := by
            rw [show (fun y => b y - b 0) = fun y => (-b 0) + b y from funext fun y => by ring,
              iteratedDeriv_const_add hSubPos]
          have hPow : ε ^ (j - i) ≤ ε := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : j - i ≠ 0) with ⟨m, hm⟩
            rw [hm, pow_succ']
            exact mul_le_of_le_one_right hε0 (pow_le_one₀ hε0 hEps1)
          rw [hbSubEq]
          exact mul_le_mul (abs_iteratedDeriv_windowCutoff_le hM (hiJ.trans hj4) z)
            ((hDeriv z hz (j - i) hSubPos hSubLe).trans hPow) (abs_nonneg _)
            ((zero_le_one).trans (one_le_bumpBound 4))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hTerm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    have h2 : ((2 ^ j : ℕ) : ℝ) ≤ 16 := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hj4
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (mul_nonneg ((zero_le_one).trans (one_le_bumpBound 4)) hε0)
  · have hLt : (3 / 4 : ℝ) * M < |z| := by
      have : M < |z| := lt_of_not_ge fun h => hz (abs_le.mp h)
      linarith only [this, hM]
    have hEv : (fun y => windowCutoff M y * (b y - b 0)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hLt] with y hy
      rw [windowCutoff_eq_zero hM₀ hy.le, zero_mul]
    rw [hEv.iteratedDeriv_eq j, iteratedDeriv_const_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) ((zero_le_one).trans (one_le_bumpBound 4))) hε0

private theorem localizedRadius_geometry_for_fixedForce {b : ℝ → ℝ} {M ε : ℝ}
    (hM : 1 ≤ M) (hEps1 : ε ≤ 1) (hME : M * ε ≤ 1 / 20)
    (hSlopeSmall : 32 * bumpBound 4 * ε ≤ 1 / 40)
    (hb : ContDiff ℝ 4 b)
    (hBand : ∀ z ∈ Icc (-M) M, b z ∈ Icc (1 / 2 : ℝ) 2)
    (hDeriv : ∀ z ∈ Icc (-M) M, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b z| ≤ ε ^ j) :
    let bSharp := localizedRadius M b
    (∀ z, 1 / 2 ≤ bSharp z ∧ bSharp z ≤ 2) ∧
      (∀ z ∉ Icc (-M) M, bSharp z = bSharp 0) ∧
      (let H₀ := fun y => bSharp (bSharp 0 * y) / bSharp 0
       (∀ y, 9 / 10 ≤ H₀ y ∧ H₀ y ≤ 11 / 10) ∧
         (∀ y, |deriv H₀ y| ≤ 1 / 40) ∧
         (∀ y, |H₀ y * deriv (deriv H₀) y| ≤ 1 / 40)) ∧
      (∀ z, |deriv bSharp z| ≤ 1 / 40) := by
  intro bSharp
  have hM₀ : 0 < M := by linarith only [hM]
  obtain ⟨hC0, hJet⟩ := localizedDefect_small_jets hM hEps1 hb hDeriv
  have hSharp0 : bSharp 0 = b 0 := by
    change b 0 + windowCutoff M 0 * (b 0 - b 0) = b 0
    ring
  have hBand0 : (1 / 2 : ℝ) ≤ b 0 ∧ b 0 ≤ 2 := hBand 0 ⟨neg_nonpos.mpr hM₀.le, hM₀.le⟩
  have hSharpPos : 0 < bSharp 0 := by linarith only [hSharp0, hBand0.1]
  have hbBump1 : 1 ≤ bumpBound 4 := one_le_bumpBound 4
  have hbSharpC2 : ContDiff ℝ 2 bSharp := by
    change ContDiff ℝ 2 (fun y => b 0 + windowCutoff M y * (b y - b 0))
    exact contDiff_const.add (((contDiff_windowCutoff M (n := 2))).mul
      ((hb.of_le (by norm_num)).sub contDiff_const))
  have hSlope (z : ℝ) : |deriv bSharp z| ≤ 16 * bumpBound 4 * ε := by
    have hEq : bSharp = fun y => b 0 + (bSharp y - b 0) := funext fun y => by ring
    rw [hEq, show deriv (fun y => b 0 + (bSharp y - b 0)) z =
        iteratedDeriv 1 (fun y => bSharp y - b 0) z from by
      rw [← iteratedDeriv_one, iteratedDeriv_const_add (by decide : 0 < 1)]]
    exact hJet 1 le_rfl (by decide) z
  have hCurv (z : ℝ) : |deriv (deriv bSharp) z| ≤ 16 * bumpBound 4 * ε := by
    have hD2 : deriv (deriv bSharp) z = iteratedDeriv 2 (fun y => bSharp y - b 0) z := by
      have hD1 : deriv bSharp = deriv (fun w => bSharp w - b 0) := funext fun y =>
        ((hbSharpC2.differentiable (by decide) y).hasDerivAt.sub_const (b 0)).deriv.symm
      change deriv (deriv bSharp) z = _
      rw [hD1]
      symm
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
    rw [hD2]
    exact hJet 2 (by decide) (by decide) z
  refine ⟨localizedRadius_bounds hM₀ hBand, fun z hz => ?_, ?_, fun z => (hSlope z).trans (by
    have hε0 := (abs_nonneg (deriv bSharp 0)).trans (hSlope 0)
    linarith only [hSlopeSmall, hε0, hbBump1])⟩
  · rw [hSharp0]
    exact localizedRadius_eq_center hM₀ b (by
      have := le_of_not_ge fun h => hz (abs_le.mp h)
      linarith only [this, hM₀])
  · intro H₀
    have hDiffH : ∀ z, |H₀ z - 1| ≤ 1 / 10 := fun y => by
      have hEq : H₀ y - 1 = (bSharp (bSharp 0 * y) - b 0) / b 0 := by
        dsimp only [H₀]; rw [hSharp0, sub_div, div_self (by linarith only [hBand0.1])]
      rw [hEq, abs_div, abs_of_pos (by linarith only [hBand0.1] : 0 < b 0),
        div_le_iff₀ (by linarith only [hBand0.1])]
      exact ((hC0 (bSharp 0 * y)).trans hME).trans (by linarith only [hBand0.1])
    refine ⟨fun y => ⟨by linarith only [(abs_le.mp (hDiffH y)).1],
        by linarith only [(abs_le.mp (hDiffH y)).2]⟩,
      fun y => ?_, fun y => ?_⟩
    · have hD : deriv H₀ y = deriv bSharp (bSharp 0 * y) := by
        have hbD := (hbSharpC2.differentiable (by decide) (bSharp 0 * y)).hasDerivAt
        have hd : HasDerivAt H₀ (deriv bSharp (bSharp 0 * y) * bSharp 0 / bSharp 0) y :=
          ((hbD.comp y ((hasDerivAt_id y).const_mul (bSharp 0))).div_const (bSharp 0)).congr_deriv (by
            simp only [mul_one])
        simpa only [mul_div_cancel_right₀ _ hSharpPos.ne'] using hd.deriv
      rw [hD]
      have hε0 := (abs_nonneg (deriv bSharp 0)).trans (hSlope 0)
      exact (hSlope _).trans (by linarith only [hSlopeSmall, hε0, hbBump1])
    · have hD1 : deriv H₀ = fun w => deriv bSharp (bSharp 0 * w) := funext fun w => by
        have hbD := (hbSharpC2.differentiable (by decide) (bSharp 0 * w)).hasDerivAt
        have hd : HasDerivAt H₀ (deriv bSharp (bSharp 0 * w) * bSharp 0 / bSharp 0) w :=
          ((hbD.comp w ((hasDerivAt_id w).const_mul (bSharp 0))).div_const (bSharp 0)).congr_deriv (by
            simp only [mul_one])
        simpa only [mul_div_cancel_right₀ _ hSharpPos.ne'] using hd.deriv
      have hD2 : deriv (deriv H₀) y = bSharp 0 * deriv (deriv bSharp) (bSharp 0 * y) := by
        rw [hD1]
        have h1Cont : ContDiff ℝ 1 (deriv bSharp) := by
          have h1 := contDiff_iteratedDeriv_nat (n := 1) (k := 1) hbSharpC2
          simpa [iteratedDeriv_one] using h1
        have hd := (h1Cont.differentiable (by decide) (bSharp 0 * y)).hasDerivAt
        exact ((hd.comp y ((hasDerivAt_id y).const_mul (bSharp 0))).deriv).trans (by
          simp only [mul_one]; ring)
      have hProd : H₀ y * deriv (deriv H₀) y = bSharp (bSharp 0 * y) * deriv (deriv bSharp) (bSharp 0 * y) := by
        rw [hD2]; dsimp only [H₀]; field_simp [hSharpPos.ne']
      rw [hProd, abs_mul]
      have hBnd := localizedRadius_bounds hM₀ hBand (bSharp 0 * y)
      have hAbsB : |bSharp (bSharp 0 * y)| ≤ 2 := abs_le.mpr ⟨by linarith only [hBnd.1], hBnd.2⟩
      exact (mul_le_mul hAbsB (hCurv _) (abs_nonneg _) (by norm_num)).trans (by
        linarith only [hSlopeSmall])

private theorem windowChart_highDeriv_Icc {L α A K KE BD M₂ B T t₀ z₀ M r : ℝ}
    {Z : ℝ → ℝ} (F : WindowFamily L α A K KE BD M₂)
    (hα : 0 < α) (hα₁ : α < 1) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T) (hN : inductionQuantity F.h F.u T ≤ B)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M)
    (hr : r ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀))
    (hM : 1 ≤ M) (hEps1 : F.u t₀ z₀ ≤ 1) :
    let b := windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r
    let ε := F.u t₀ z₀
    let Bh := max 2 ((2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α)) * (1 + B)
    ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      HolderBound (Icc (-M) M) (α / 2) (Bh * ε ^ min (j : ℝ) (4 + α))
        (Bh * ε ^ min (j : ℝ) (4 + α)) (iteratedDeriv j b) := by
  intro b ε Bh j hj1 hj10
  have hM₀ : 0 ≤ M := by linarith only [hM]
  have hσ₀ : 0 ≤ α / 2 := by linarith only [hα]
  have hσ₁ : α / 2 ≤ 1 := by linarith only [hα₁]
  have hε : 0 < ε := win.scale_pos
  have hbCont : ContDiff ℝ 10 b := by
    let ρ := graphLift F.h t₀ z₀
    have h10 : ContDiff ℝ 10 (graphLift F.h (physicalTime t₀ ρ r)) :=
      (F.h (physicalTime t₀ ρ r)).property.1
    exact ((h10.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ)
  by_cases hj4 : j ≤ 4
  · have hMin : min (j : ℝ) (4 + α) = j := min_eq_left (by
      have : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
      linarith only [this, hα])
    rw [hMin, Real.rpow_natCast]
    have hSup : ∀ z ∈ Icc (-M) M, |iteratedDeriv j b z| ≤ ε ^ j := fun z hz =>
      win.derivatives r hr z (abs_le.mpr hz) j hj1 hj4
    by_cases hj3 : j ≤ 3
    · have hDiff : ∀ z ∈ Icc (-M) M, DifferentiableAt ℝ (iteratedDeriv j b) z := fun z _ =>
        hbCont.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < 10)) z
      have hDer : ∀ z ∈ Icc (-M) M, |deriv (iteratedDeriv j b) z| ≤ ε ^ j := fun z hz => by
        rw [← iteratedDeriv_succ]
        have hSucc := win.derivatives r hr z (abs_le.mpr hz) (j + 1) (by omega) (by omega)
        have hPow : ε ^ (j + 1) ≤ ε ^ j := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hε.le j) hEps1
        exact hSucc.trans hPow
      have hHB := holderBound_Icc_of_deriv (by linarith only [hM₀]) hσ₀ hσ₁
        (pow_nonneg hε.le j) (pow_nonneg hε.le j) hDiff hSup hDer
      have hMax : max (ε ^ j) (2 * ε ^ j) = 2 * ε ^ j := max_eq_right (by
        linarith only [pow_nonneg hε.le j])
      rw [hMax] at hHB
      have h2Le : ε ^ j ≤ Bh * ε ^ j := by
        have h1Le : (1 : ℝ) ≤ Bh := by
          calc
            (1 : ℝ) ≤ 2 := by norm_num
            _ ≤ max 2 ((2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α)) := le_max_left _ _
            _ ≤ Bh := le_mul_of_one_le_right (by positivity) (by linarith only [hB])
        exact le_mul_of_one_le_left (pow_nonneg hε.le j) h1Le
      have h2Le2 : 2 * ε ^ j ≤ Bh * ε ^ j := by
        have h2B : (2 : ℝ) ≤ Bh :=
          (le_max_left 2 _).trans (le_mul_of_one_le_right (by positivity) (by linarith only [hB]))
        exact mul_le_mul_of_nonneg_right h2B (pow_nonneg hε.le j)
      exact hHB.weaken h2Le h2Le2
    · have hjEq : j = 4 := by omega
      subst hjEq
      have hSub : ∀ x ∈ Icc (-M) M, ∀ y ∈ Icc (-M) M,
          |iteratedDeriv 4 b y - iteratedDeriv 4 b x| ≤ (2 * ε ^ 4) * |y - x| ^ (α / 2) := by
        intro x hx y hy
        by_cases hNear : |y - x| ≤ 1
        · have hMod := win.fourth_modulus r hr y x (abs_le.mpr hy) (abs_le.mpr hx)
            (by simpa only [abs_sub_comm] using hNear)
          have hPow : |y - x| ^ α ≤ |y - x| ^ (α / 2) := by
            rcases eq_or_lt_of_le (abs_nonneg (y - x)) with h0 | hPos
            · rw [← h0, Real.zero_rpow hα.ne', Real.zero_rpow (by linarith only [hα] : α / 2 ≠ 0)]
            · exact Real.rpow_le_rpow_of_exponent_ge hPos hNear (by linarith only [hα])
          have hEpsPow : ε ^ (4 + α) ≤ ε ^ 4 := by
            rw [Real.rpow_add hε, Real.rpow_ofNat]
            exact mul_le_of_le_one_right (pow_nonneg hε.le 4) (Real.rpow_le_one hε.le hEps1 hα.le)
          calc
            _ ≤ ε ^ (4 + α) * |y - x| ^ α := by simpa only [abs_sub_comm] using hMod
            _ ≤ ε ^ 4 * |y - x| ^ (α / 2) := mul_le_mul hEpsPow hPow
              (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg hε.le 4)
            _ ≤ 2 * ε ^ 4 * |y - x| ^ (α / 2) := mul_le_mul_of_nonneg_right
              (by linarith only [pow_nonneg hε.le 4]) (Real.rpow_nonneg (abs_nonneg _) _)
        · have hPow : 1 ≤ |y - x| ^ (α / 2) :=
            Real.one_le_rpow (lt_of_not_ge hNear).le hσ₀
          have hDiff : |iteratedDeriv 4 b y - iteratedDeriv 4 b x| ≤ 2 * ε ^ 4 :=
            (abs_sub _ _).trans (by linarith only [hSup y hy, hSup x hx])
          calc
            _ ≤ 2 * ε ^ 4 * 1 := by linarith only [hDiff]
            _ ≤ 2 * ε ^ 4 * |y - x| ^ (α / 2) := mul_le_mul_of_nonneg_left hPow (by positivity)
      have hHB : HolderBound (Icc (-M) M) (α / 2) (2 * ε ^ 4) (2 * ε ^ 4) (iteratedDeriv 4 b) :=
        ⟨by positivity, by positivity, fun x hx => (hSup x hx).trans (by
          linarith only [pow_nonneg hε.le 4]), hSub⟩
      have h2B : (2 : ℝ) ≤ Bh :=
        (le_max_left 2 _).trans (le_mul_of_one_le_right (by positivity) (by linarith only [hB]))
      exact hHB.weaken (mul_le_mul_of_nonneg_right h2B (pow_nonneg hε.le 4))
        (mul_le_mul_of_nonneg_right h2B (pow_nonneg hε.le 4))
  · have hj5 : 5 ≤ j := by omega
    have hMin : min (j : ℝ) (4 + α) = 4 + α := min_eq_right (by
      have : (5 : ℝ) ≤ j := by exact_mod_cast hj5
      linarith only [this, hα₁])
    rw [hMin]
    obtain ⟨hSup, hSub⟩ := F.highDerivative_bounds hα hα₁ (by linarith only [hA]) hB
      hT ht₀ hN win hr j hj5 hj10
    have hD : (2 : ℝ) ^ (12 : ℕ) * (B * (A * ε) ^ (4 + α)) ≤ Bh * ε ^ (4 + α) := by
      rw [Real.mul_rpow (by linarith only [hA]) hε.le]
      have hCoeff : (2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α) * B ≤ Bh := by
        calc
          (2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α) * B ≤
              max 2 ((2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α)) * B :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hB
          _ ≤ Bh := mul_le_mul_of_nonneg_left (by linarith only [hB]) (by positivity)
      calc
        (2 : ℝ) ^ (12 : ℕ) * (B * (A ^ (4 + α) * ε ^ (4 + α))) =
            ((2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α) * B) * ε ^ (4 + α) := by ring
        _ ≤ Bh * ε ^ (4 + α) := mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hε.le _)
    refine ⟨by positivity, by positivity, fun x hx => (hSup x hx).trans hD, fun x hx y hy => ?_⟩
    exact (hSub y hy x hx).trans (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg (abs_nonneg _) _))

private theorem localizedRadius_highDeriv_bounds {b : ℝ → ℝ} {M σ Bh : ℝ}
    (hM : 1 ≤ M) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hBh : 1 ≤ Bh)
    (hb : ContDiff ℝ 10 b)
    (hBand : ∀ z ∈ Icc (-M) M, b z ∈ Icc (1 / 2 : ℝ) 2)
    (hDeriv : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → HolderBound (Icc (-M) M) σ Bh Bh (iteratedDeriv j b)) :
    ∀ l : ℕ, 1 ≤ l → l ≤ 10 →
      HolderBound univ σ (2 ^ (18 : ℕ) * bumpBound 11 * Bh) (2 ^ (18 : ℕ) * bumpBound 11 * Bh)
        (iteratedDeriv l (localizedRadius M b)) := by
  intro l hl1 hl10
  have hM₀ : 0 < M := by linarith only [hM]
  have hbSub : HolderBound (Icc (-M) M) σ (6 * Bh) (6 * Bh) (fun y => b y - b 0) := by
    have hSup : ∀ y ∈ Icc (-M) M, |b y - b 0| ≤ 3 := fun y hy => by
      have h0 := hBand 0 ⟨neg_nonpos.mpr hM₀.le, hM₀.le⟩
      have hyB := hBand y hy
      exact abs_le.mpr ⟨by linarith only [hyB.1, h0.2], by linarith only [hyB.2, h0.1]⟩
    have hDer : ∀ y ∈ Icc (-M) M, |deriv (fun z => b z - b 0) y| ≤ Bh := fun y hy => by
      simpa only [deriv_sub_const, ← iteratedDeriv_one] using (hDeriv 1 le_rfl (by decide)).abs_le y hy
    have hHB := holderBound_Icc_of_deriv (by linarith only [hM₀]) hσ₀ hσ₁ (by norm_num : (0 : ℝ) ≤ 3)
      (by positivity) (fun y _ => (hb.differentiable (by decide) y).sub_const _) hSup hDer
    exact hHB.weaken (by linarith only [hBh]) (max_le (by linarith only [hBh]) (by linarith only [hBh]))
  have hEq : (fun z => iteratedDeriv l (localizedRadius M b) z) =
      fun z => ∑ i ∈ Finset.range (l + 1),
        ((l.choose i : ℝ) * iteratedDeriv i (windowCutoff M) z) *
          iteratedDeriv (l - i) (fun y => b y - b 0) z := by
    funext z
    have hBase : localizedRadius M b = fun y => b 0 + windowCutoff M y * (b y - b 0) := funext fun y => by
      simp only [localizedRadius]
    rw [hBase, iteratedDeriv_const_add hl1]
    have hC1 : ContDiffAt ℝ l (windowCutoff M) z :=
      (contDiff_windowCutoff M (n := l)).contDiffAt
    have hC2 : ContDiffAt ℝ l (fun y => b y - b 0) z :=
      ((hb.of_le (by exact_mod_cast hl10)).sub contDiff_const).contDiffAt
    rw [show (fun y => windowCutoff M y * (b y - b 0)) =
        (windowCutoff M) * (fun y => b y - b 0) from rfl,
      iteratedDeriv_mul hC1 hC2]
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (l + 1)) :
      HolderBound univ σ (16 * ((l.choose i : ℝ) * bumpBound 11) * (6 * Bh))
        (16 * ((l.choose i : ℝ) * bumpBound 11) * (6 * Bh))
        (fun z => ((l.choose i : ℝ) * iteratedDeriv i (windowCutoff M) z) *
          iteratedDeriv (l - i) (fun y => b y - b 0) z) := by
    have hiL : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    let g := fun z => (l.choose i : ℝ) * iteratedDeriv i (windowCutoff M) z
    let Cg := (l.choose i : ℝ) * bumpBound 11
    have hCg0 : 0 ≤ Cg := mul_nonneg (Nat.cast_nonneg _) ((zero_le_one).trans (one_le_bumpBound 11))
    have hgDiff : ∀ z ∈ Icc (-M) M, DifferentiableAt ℝ g z := fun z _ =>
      ((contDiff_windowCutoff M (n := 11)).differentiable_iteratedDeriv i
        (by exact_mod_cast (by omega : i < 11)) z).const_mul _
    have hgSup : ∀ z ∈ Icc (-M) M, |g z| ≤ Cg := fun z _ => by
      dsimp only [g, Cg]; rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_windowCutoff_le hM (by omega : i ≤ 11) z)
        (Nat.cast_nonneg _)
    have hgDer : ∀ z ∈ Icc (-M) M, |deriv g z| ≤ Cg := fun z _ => by
      dsimp only [g, Cg]
      have hd0 := (contDiff_windowCutoff M (n := 11)).differentiable_iteratedDeriv i
        (by exact_mod_cast (by omega : i < 11)) z
      rw [deriv_const_mul _ hd0, ← iteratedDeriv_succ, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left
        (abs_iteratedDeriv_windowCutoff_le hM (by omega : i + 1 ≤ 11) z) (Nat.cast_nonneg _)
    have hgSupp : ∀ z ∉ Icc (-(3 / 4 * M)) (3 / 4 * M), g z = 0 := fun z hz => by
      have hLt : (3 / 4 : ℝ) * M < |z| := lt_of_not_ge fun h => hz (abs_le.mp h)
      have hEv : windowCutoff M =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hLt] with y hy
        exact windowCutoff_eq_zero hM₀ hy.le
      dsimp only [g]
      rw [hEv.iteratedDeriv_eq i, iteratedDeriv_const_zero, mul_zero]
    have hh : HolderBound (Icc (-M) M) σ (6 * Bh) (6 * Bh)
        (iteratedDeriv (l - i) (fun y => b y - b 0)) := by
      by_cases hiEq : i = l
      · subst hiEq; simpa only [Nat.sub_self, iteratedDeriv_zero] using hbSub
      · have hPos : 1 ≤ l - i := by omega
        have hLe : l - i ≤ 10 := by omega
        have hEqD : iteratedDeriv (l - i) (fun y => b y - b 0) = iteratedDeriv (l - i) b := by
          funext y
          rw [show (fun w => b w - b 0) = fun w => (-b 0) + b w from funext fun w => by ring,
            iteratedDeriv_const_add hPos]
        rw [hEqD]
        exact (hDeriv (l - i) hPos hLe).weaken (by linarith only [hBh]) (by linarith only [hBh])
    exact holderBound_mul_cut_Icc hM hσ₀ hσ₁ hCg0 (by positivity) hgDiff hgSup hgDer hgSupp hh
  change HolderBound univ σ (2 ^ (18 : ℕ) * bumpBound 11 * Bh) (2 ^ (18 : ℕ) * bumpBound 11 * Bh)
    (fun z => iteratedDeriv l (localizedRadius M b) z)
  rw [hEq]
  have hSum := holderBound_finset_sum (Finset.range (l + 1)) hTerm
  have hBound : (∑ i ∈ Finset.range (l + 1), 16 * ((l.choose i : ℝ) * bumpBound 11) * (6 * Bh)) ≤
      2 ^ (18 : ℕ) * bumpBound 11 * Bh := by
    have hFactor :
        (∑ i ∈ Finset.range (l + 1), 16 * ((l.choose i : ℝ) * bumpBound 11) * (6 * Bh)) =
        (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ)) * (96 * bumpBound 11 * Bh) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hFactor, ← Nat.cast_sum, Nat.sum_range_choose]
    have h2l : ((2 ^ l : ℕ) : ℝ) ≤ 2 ^ (10 : ℕ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hl10
    have h11 : (0 : ℝ) ≤ bumpBound 11 := (zero_le_one).trans (one_le_bumpBound 11)
    have hBh0 : (0 : ℝ) ≤ Bh := by linarith only [hBh]
    have hPos : 0 ≤ 96 * bumpBound 11 * Bh := by positivity
    have h96 : 96 * bumpBound 11 * Bh ≤ 2 ^ (8 : ℕ) * bumpBound 11 * Bh := by
      nlinarith only [h11, hBh0]
    calc
      ((2 ^ l : ℕ) : ℝ) * (96 * bumpBound 11 * Bh) ≤
          2 ^ (10 : ℕ) * (2 ^ (8 : ℕ) * bumpBound 11 * Bh) :=
        mul_le_mul h2l h96 hPos (by positivity)
      _ = 2 ^ (18 : ℕ) * bumpBound 11 * Bh := by ring
  exact hSum.weaken hBound hBound

private theorem remoteNinthJet_bounds {b : ℝ → ℝ} {M σ Bh : ℝ}
    (hM : 1 ≤ M) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hBh : 1 ≤ Bh)
    (hb : ContDiff ℝ ∞ b)
    (hBand : ∀ z ∈ Icc (-M) M, b z ∈ Icc (1 / 2 : ℝ) 2)
    (hDeriv : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → HolderBound (Icc (-M) M) σ Bh Bh (iteratedDeriv j b)) :
    let fRem := fun z => iteratedDeriv 9 (localizedRadius M b) z - windowCutoff M z * iteratedDeriv 9 b z
    ∃ v : LineSupportedHolderProfile 2 σ (M + 1),
      v.onReal = fRem ∧
      (∀ z ∈ Icc (-(M / 2)) (M / 2), v.onReal z = 0) ∧
      ‖v‖ ≤ 2 ^ (24 : ℕ) * bumpBound 12 * Bh := by
  intro fRem
  have hM₀ : 0 < M := by linarith only [hM]
  have hbSub : HolderBound (Icc (-M) M) σ (6 * Bh) (6 * Bh) (fun y => b y - b 0) := by
    have hSup : ∀ y ∈ Icc (-M) M, |b y - b 0| ≤ 3 := fun y hy => by
      have h0 := hBand 0 ⟨neg_nonpos.mpr hM₀.le, hM₀.le⟩
      have hyB := hBand y hy
      exact abs_le.mpr ⟨by linarith only [hyB.1, h0.2], by linarith only [hyB.2, h0.1]⟩
    have hDer : ∀ y ∈ Icc (-M) M, |deriv (fun z => b z - b 0) y| ≤ Bh := fun y hy => by
      simpa only [deriv_sub_const, ← iteratedDeriv_one] using (hDeriv 1 le_rfl (by decide)).abs_le y hy
    exact (holderBound_Icc_of_deriv (by linarith only [hM₀]) hσ₀ hσ₁ (by norm_num) (by positivity)
      (fun y _ => (hb.differentiable (by decide) y).sub_const _) hSup hDer).weaken
      (by linarith only [hBh]) (max_le (by linarith only [hBh]) (by linarith only [hBh]))
  have hfRemCont : ContDiff ℝ ∞ fRem := by
    have hLR : ContDiff ℝ ∞ (localizedRadius M b) :=
      contDiff_const.add ((contDiff_windowCutoff_infty M).mul (hb.sub contDiff_const))
    exact (contDiff_infty_iteratedDeriv hLR 9).sub
      ((contDiff_windowCutoff_infty M).mul (contDiff_infty_iteratedDeriv hb 9))
  have hLeibniz : fRem = fun z => ∑ i ∈ (Finset.range 10).erase 0,
      ((9 : ℕ).choose i : ℝ) * iteratedDeriv i (windowCutoff M) z *
        iteratedDeriv (9 - i) (fun y => b y - b 0) z := by
    funext z
    have hBase : localizedRadius M b = fun y => b 0 + windowCutoff M y * (b y - b 0) := funext fun y => by
      simp only [localizedRadius]
    have h1 : ContDiffAt ℝ (9 : ℕ) (windowCutoff M) z := (contDiff_windowCutoff M (n := 9)).contDiffAt
    have h2 : ContDiffAt ℝ (9 : ℕ) (fun y => b y - b 0) z :=
      ((hb.of_le (by simp)).sub contDiff_const).contDiffAt
    have h0Eq : iteratedDeriv 9 (fun y => b y - b 0) z = iteratedDeriv 9 b z := by
      rw [show (fun y => b y - b 0) = fun y => (-b 0) + b y from funext fun y => by ring,
        iteratedDeriv_const_add (by decide)]
    dsimp only [fRem]
    rw [hBase, iteratedDeriv_const_add (by decide : 0 < 9),
      show (fun y => windowCutoff M y * (b y - b 0)) =
        (windowCutoff M) * (fun y => b y - b 0) from rfl,
      iteratedDeriv_mul h1 h2, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by decide : 0 < 10)),
      Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero, h0Eq,
      add_sub_cancel_left]
  have hDerivFRem (j : ℕ) (hj2 : j ≤ 2) :
      HolderBound univ σ (2 ^ (20 : ℕ) * bumpBound 12 * Bh) (2 ^ (20 : ℕ) * bumpBound 12 * Bh)
        (iteratedDeriv j fRem) := by
    have hTerm (i : ℕ) (hi : i ∈ (Finset.range 10).erase 0) (k : ℕ) (hk : k ≤ j) :
        HolderBound univ σ (16 * (((9 : ℕ).choose i : ℝ) * ((j.choose k : ℝ) * bumpBound 12)) * (6 * Bh))
          (16 * (((9 : ℕ).choose i : ℝ) * ((j.choose k : ℝ) * bumpBound 12)) * (6 * Bh))
          (fun z => (((9 : ℕ).choose i : ℝ) * ((j.choose k : ℝ) *
            iteratedDeriv (i + k) (windowCutoff M) z)) *
            iteratedDeriv (9 - i + (j - k)) (fun y => b y - b 0) z) := by
      have hiMem := Finset.mem_erase.mp hi
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hiMem.1
      have hi9 : i ≤ 9 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiMem.2)
      let g := fun z => ((9 : ℕ).choose i : ℝ) * ((j.choose k : ℝ) *
        iteratedDeriv (i + k) (windowCutoff M) z)
      let Cg := ((9 : ℕ).choose i : ℝ) * ((j.choose k : ℝ) * bumpBound 12)
      have hCg0 : 0 ≤ Cg := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
        ((zero_le_one).trans (one_le_bumpBound 12)))
      have hgDiff : ∀ z ∈ Icc (-M) M, DifferentiableAt ℝ g z := fun z _ =>
        (((contDiff_windowCutoff M (n := 12)).differentiable_iteratedDeriv (i + k)
          (by exact_mod_cast (by omega : i + k < 12)) z).const_mul _).const_mul _
      have hgSup : ∀ z ∈ Icc (-M) M, |g z| ≤ Cg := fun z _ => by
        dsimp only [g, Cg]; rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (abs_iteratedDeriv_windowCutoff_le hM (by omega : i + k ≤ 12) z) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      have hgDer : ∀ z ∈ Icc (-M) M, |deriv g z| ≤ Cg := fun z _ => by
        dsimp only [g, Cg]
        have hd1 := (contDiff_windowCutoff M (n := 12)).differentiable_iteratedDeriv (i + k)
          (by exact_mod_cast (by omega : i + k < 12)) z
        rw [deriv_const_mul _ (hd1.const_mul _), deriv_const_mul _ hd1, ← iteratedDeriv_succ,
          abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (abs_iteratedDeriv_windowCutoff_le hM (by omega : i + k + 1 ≤ 12) z) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      have hgSupp : ∀ z ∉ Icc (-(3 / 4 * M)) (3 / 4 * M), g z = 0 := fun z hz => by
        have hLt : (3 / 4 : ℝ) * M < |z| := lt_of_not_ge fun h => hz (abs_le.mp h)
        have hEv : windowCutoff M =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hLt] with y hy
          exact windowCutoff_eq_zero hM₀ hy.le
        dsimp only [g]
        rw [hEv.iteratedDeriv_eq (i + k), iteratedDeriv_const_zero, mul_zero, mul_zero]
      have hh : HolderBound (Icc (-M) M) σ (6 * Bh) (6 * Bh)
          (iteratedDeriv (9 - i + (j - k)) (fun y => b y - b 0)) := by
        by_cases hm0 : 9 - i + (j - k) = 0
        · rw [hm0, iteratedDeriv_zero]; exact hbSub
        · have hPos : 1 ≤ 9 - i + (j - k) := Nat.pos_of_ne_zero hm0
          have hLe : 9 - i + (j - k) ≤ 10 := by omega
          have hEqD : iteratedDeriv (9 - i + (j - k)) (fun y => b y - b 0) =
              iteratedDeriv (9 - i + (j - k)) b := by
            funext y
            rw [show (fun w => b w - b 0) = fun w => (-b 0) + b w from funext fun w => by ring,
              iteratedDeriv_const_add hPos]
          rw [hEqD]
          exact (hDeriv _ hPos hLe).weaken (by linarith only [hBh]) (by linarith only [hBh])
      exact holderBound_mul_cut_Icc hM hσ₀ hσ₁ hCg0 (by positivity) hgDiff hgSup hgDer hgSupp hh
    have hEqJ : iteratedDeriv j fRem =
        fun z => ∑ i ∈ (Finset.range 10).erase 0, ∑ k ∈ Finset.range (j + 1),
          (((9 : ℕ).choose i : ℝ) * ((j.choose k : ℝ) *
            iteratedDeriv (i + k) (windowCutoff M) z)) *
            iteratedDeriv (9 - i + (j - k)) (fun y => b y - b 0) z := by
      funext z
      let G : ℕ → ℝ → ℝ := fun i y =>
        ((9 : ℕ).choose i : ℝ) * iteratedDeriv i (windowCutoff M) y *
          iteratedDeriv (9 - i) (fun w => b w - b 0) y
      have hGCont (i : ℕ) : ContDiff ℝ ∞ (G i) :=
        (contDiff_const.mul (contDiff_infty_iteratedDeriv (contDiff_windowCutoff_infty M) i)).mul
          (contDiff_infty_iteratedDeriv (hb.sub contDiff_const) (9 - i))
      have hSumEq : fRem = ∑ i ∈ (Finset.range 10).erase 0, G i := by
        funext y; rw [hLeibniz]; exact (Finset.sum_apply y _ G).symm
      rw [hSumEq, iteratedDeriv_sum (fun i _ => ((hGCont i).of_le (coe_nat_le_infty j)).contDiffAt)]
      refine Finset.sum_congr rfl fun i _ => ?_
      let f₁ := fun y => ((9 : ℕ).choose i : ℝ) * iteratedDeriv i (windowCutoff M) y
      let f₂ := fun y => iteratedDeriv (9 - i) (fun w => b w - b 0) y
      have hf₁ : ContDiffAt ℝ (j : ℕ) f₁ z :=
        (contDiff_const.mul ((contDiff_infty_iteratedDeriv (contDiff_windowCutoff_infty M) i).of_le
          (coe_nat_le_infty j))).contDiffAt
      have hf₂ : ContDiffAt ℝ (j : ℕ) f₂ z :=
        ((contDiff_infty_iteratedDeriv (hb.sub contDiff_const) (9 - i)).of_le
          (coe_nat_le_infty j)).contDiffAt
      change iteratedDeriv j (fun y => f₁ y * f₂ y) z = _
      rw [show (fun y => f₁ y * f₂ y) = f₁ * f₂ from rfl, iteratedDeriv_mul hf₁ hf₂]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hf1k : iteratedDeriv k f₁ z = ((9 : ℕ).choose i : ℝ) * iteratedDeriv (i + k) (windowCutoff M) z := by
        dsimp only [f₁]
        rw [iteratedDeriv_const_mul ((9 : ℕ).choose i : ℝ)
            (((contDiff_infty_iteratedDeriv (contDiff_windowCutoff_infty M) i).of_le
              (coe_nat_le_infty k)).contDiffAt),
          iteratedDeriv_add_order, Nat.add_comm k i]
      have hf2k : iteratedDeriv (j - k) f₂ z = iteratedDeriv (9 - i + (j - k)) (fun y => b y - b 0) z := by
        dsimp only [f₂]
        rw [iteratedDeriv_add_order, Nat.add_comm (j - k) (9 - i)]
      rw [hf1k, hf2k]
      ring
    rw [hEqJ]
    have hOuter := holderBound_finset_sum ((Finset.range 10).erase 0) fun i hi =>
      holderBound_finset_sum (Finset.range (j + 1)) fun k hk => hTerm i hi k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hSumB : (∑ i ∈ (Finset.range 10).erase 0, ∑ k ∈ Finset.range (j + 1),
        16 * (((9 : ℕ).choose i : ℝ) * ((j.choose k : ℝ) * bumpBound 12)) * (6 * Bh)) ≤
        2 ^ (20 : ℕ) * bumpBound 12 * Bh := by
      have hFact : (∑ i ∈ (Finset.range 10).erase 0, ∑ k ∈ Finset.range (j + 1),
          16 * (((9 : ℕ).choose i : ℝ) * ((j.choose k : ℝ) * bumpBound 12)) * (6 * Bh)) =
          (∑ i ∈ (Finset.range 10).erase 0, ((9 : ℕ).choose i : ℝ)) *
            ((∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) * (96 * bumpBound 12 * Bh)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hFact]
      have hC1 : (∑ i ∈ (Finset.range 10).erase 0, ((9 : ℕ).choose i : ℝ)) ≤ 2 ^ (9 : ℕ) := by
        calc
          _ ≤ ∑ i ∈ Finset.range 10, ((9 : ℕ).choose i : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => Nat.cast_nonneg _
          _ = 2 ^ (9 : ℕ) := by rw [← Nat.cast_sum, Nat.sum_range_choose]; norm_num
      have hC2 : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) ≤ 4 := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]
        exact_mod_cast (Nat.pow_le_pow_right (by decide) hj2 : 2 ^ j ≤ 2 ^ 2)
      have hPos96 : 0 ≤ 96 * bumpBound 12 * Bh := by
        have := (zero_le_one).trans (one_le_bumpBound 12)
        positivity
      have h96_128 : 96 * bumpBound 12 * Bh ≤ 128 * bumpBound 12 * Bh := by
        have := (zero_le_one).trans (one_le_bumpBound 12)
        nlinarith only [this, hBh]
      calc
        _ ≤ 2 ^ (9 : ℕ) * (4 * (128 * bumpBound 12 * Bh)) :=
          mul_le_mul hC1 (mul_le_mul_of_nonneg_right hC2 hPos96 |>.trans
            (mul_le_mul_of_nonneg_left h96_128 (by norm_num))) (by positivity) (by positivity)
        _ ≤ 2 ^ (20 : ℕ) * bumpBound 12 * Bh := by
          have h12 : (0 : ℝ) ≤ bumpBound 12 := (zero_le_one).trans (one_le_bumpBound 12)
          have hBh0 : (0 : ℝ) ≤ Bh := by linarith only [hBh]
          nlinarith only [h12, hBh0]
    exact hOuter.weaken hSumB hSumB
  have hSupp : ∀ z ∉ Icc (-M) M, fRem z = 0 := fun z hz => by
    have hLt : (3 / 4 : ℝ) * M < |z| := by
      have : M < |z| := lt_of_not_ge fun h => hz (abs_le.mp h)
      linarith only [this, hM]
    have hEvCut : windowCutoff M =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hLt] with y hy
      exact windowCutoff_eq_zero hM₀ hy.le
    have hEvLoc : localizedRadius M b =ᶠ[𝓝 z] fun _ => b 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hLt] with y hy
      exact localizedRadius_eq_center hM₀ b hy.le
    dsimp only [fRem]
    rw [hEvLoc.iteratedDeriv_eq 9, hEvCut.eq_of_nhds, zero_mul, sub_zero]
    rw [show (fun _ : ℝ => b 0) = fun _ => b 0 + (0 : ℝ) from funext fun _ => (add_zero _).symm,
      iteratedDeriv_const_add (by decide : 0 < 9), iteratedDeriv_const_zero]
  obtain ⟨v, hvEq, hvNorm⟩ := lineSupportedProfile_of_bounds hM₀
    (by have := (zero_le_one).trans (one_le_bumpBound 12); positivity)
    (by have := (zero_le_one).trans (one_le_bumpBound 12); positivity)
    (hfRemCont.of_le (by simp)) hSupp
    (fun j hj z => (hDerivFRem j hj).abs_le z (mem_univ z)) (hDerivFRem 2 le_rfl)
  refine ⟨v, hvEq, fun z hz => ?_, hvNorm.trans (by
    have h12 : (0 : ℝ) ≤ bumpBound 12 := (zero_le_one).trans (one_le_bumpBound 12)
    have hBh0 : (0 : ℝ) ≤ Bh := by linarith only [hBh]
    nlinarith only [h12, hBh0])⟩
  have hContV : Continuous v.onReal := v.val.contDiff.continuous
  have hZeroOpen : EqOn v.onReal (fun _ => 0) (Ioo (-(M / 2)) (M / 2)) := fun y hy => by
    have hyAbs : |y| < M / 2 := abs_lt.mpr hy
    have hEvCut : windowCutoff M =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hyAbs] with w hw
      exact windowCutoff_eq_one hM₀ hw.le
    have hEvLoc : localizedRadius M b =ᶠ[𝓝 y] b := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hyAbs] with w hw
      simp only [localizedRadius, windowCutoff_eq_one hM₀ hw.le, one_mul, add_sub_cancel]
    rw [hvEq]
    dsimp only [fRem]
    rw [hEvLoc.iteratedDeriv_eq 9, hEvCut.eq_of_nhds, one_mul, sub_self]
  have hCl : Icc (-(M / 2)) (M / 2) = closure (Ioo (-(M / 2)) (M / 2)) :=
    (closure_Ioo (by linarith only [hM₀] : -(M / 2) ≠ M / 2)).symm
  rw [hCl] at hz
  exact hZeroOpen.closure hContV continuous_const hz

private theorem localNinthJet_bounds {b : ℝ → ℝ} {M σ Bh ε κ : ℝ}
    (hM : 1 ≤ M) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hBh : 1 ≤ Bh) (hε : 0 ≤ ε)
    (hb : ContDiff ℝ ∞ b)
    (hTop9 : HolderBound (Icc (-M) M) σ (Bh * ε ^ κ) (Bh * ε ^ κ) (iteratedDeriv 9 b))
    (hTop10 : HolderBound (Icc (-M) M) σ (Bh * ε ^ κ) (Bh * ε ^ κ) (iteratedDeriv 10 b)) :
    let fLoc := fun z => windowCutoff M z * iteratedDeriv 9 b z
    ∃ (f : LineSupportedHolderProfile 2 σ (M + 1)) (f₁ : LineHolderProfile 1 σ),
      f.onReal = fLoc ∧ f₁.onReal = f.onReal ∧
      ‖f₁‖ ≤ 96 * bumpBound 2 * Bh * ε ^ κ := by
  intro fLoc
  have hM₀ : 0 < M := by linarith only [hM]
  have hfLocCont : ContDiff ℝ ∞ fLoc :=
    (contDiff_windowCutoff_infty M).mul (contDiff_infty_iteratedDeriv hb 9)
  have hfLocSupp : ∀ z ∉ Icc (-M) M, fLoc z = 0 := fun z hz => by
    have hLt : (3 / 4 : ℝ) * M ≤ |z| := by
      have : M < |z| := lt_of_not_ge fun h => hz (abs_le.mp h)
      linarith only [this, hM]
    dsimp only [fLoc]
    rw [windowCutoff_eq_zero hM₀ hLt, zero_mul]
  have hfLocCompact : ∃ Bq : ℝ, 0 ≤ Bq ∧ ∀ j ≤ 3, ∀ z : ℝ, |iteratedDeriv j fLoc z| ≤ Bq := by
    have hJ (j : ℕ) : ∃ Bqj : ℝ, 0 ≤ Bqj ∧ ∀ z : ℝ, |iteratedDeriv j fLoc z| ≤ Bqj := by
      obtain ⟨Bqj, hBqj⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
        ((hfLocCont.continuous_iteratedDeriv j (by simp)).abs.continuousOn)
      refine ⟨max 0 Bqj, le_max_left 0 Bqj, fun z => ?_⟩
      by_cases hz : z ∈ Icc (-M) M
      · exact (le_abs_self _ |>.trans (by simpa only [Real.norm_eq_abs, abs_abs] using hBqj z hz)).trans
          (le_max_right 0 Bqj)
      · have hLt : (3 / 4 : ℝ) * M < |z| := by
          have : M < |z| := lt_of_not_ge fun h => hz (abs_le.mp h)
          linarith only [this, hM]
        have hEv : fLoc =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hLt] with y hy
          dsimp only [fLoc]; rw [windowCutoff_eq_zero hM₀ hy.le, zero_mul]
        rw [hEv.iteratedDeriv_eq j, iteratedDeriv_const_zero, abs_zero]
        exact le_max_left 0 Bqj
    choose Bqj hBqj0 hBqjB using hJ
    refine ⟨∑ j ∈ Finset.range 4, Bqj j, Finset.sum_nonneg fun j _ => hBqj0 j, fun j hj z => ?_⟩
    exact (hBqjB j z).trans (Finset.single_le_sum (fun i _ => hBqj0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  obtain ⟨Bq, hBq0, hBqB⟩ := hfLocCompact
  obtain ⟨f, hfEq, _⟩ := lineSupportedProfile_of_C3 hM₀ hσ₀ hσ₁ hBq0 (hfLocCont.of_le (by simp))
    hfLocSupp hBqB
  have hD : 0 ≤ Bh * ε ^ κ := mul_nonneg ((zero_le_one).trans hBh) (Real.rpow_nonneg hε _)
  have hBump1 : 0 ≤ bumpBound 2 := (zero_le_one).trans (one_le_bumpBound 2)
  have hb9 : HolderBound univ σ (16 * bumpBound 2 * (Bh * ε ^ κ))
      (16 * bumpBound 2 * (Bh * ε ^ κ)) (fun z => windowCutoff M z * iteratedDeriv 9 b z) := by
    refine holderBound_mul_cut_Icc hM hσ₀ hσ₁ hBump1 hD
      (fun z _ => ((contDiff_windowCutoff M (n := 2))).differentiable (by decide) z)
      (fun z _ => by simpa only [iteratedDeriv_zero] using
        abs_iteratedDeriv_windowCutoff_le hM (Nat.zero_le 2) z)
      (fun z _ => by simpa only [← iteratedDeriv_one] using
        abs_iteratedDeriv_windowCutoff_le hM (by decide : 1 ≤ 2) z)
      (fun z hz => windowCutoff_eq_zero hM₀ (lt_of_not_ge fun h => hz (abs_le.mp h)).le)
      hTop9
  have hb10 : HolderBound univ σ (16 * bumpBound 2 * (Bh * ε ^ κ))
      (16 * bumpBound 2 * (Bh * ε ^ κ)) (fun z => windowCutoff M z * iteratedDeriv 10 b z) := by
    refine holderBound_mul_cut_Icc hM hσ₀ hσ₁ hBump1 hD
      (fun z _ => ((contDiff_windowCutoff M (n := 2))).differentiable (by decide) z)
      (fun z _ => by simpa only [iteratedDeriv_zero] using
        abs_iteratedDeriv_windowCutoff_le hM (Nat.zero_le 2) z)
      (fun z _ => by simpa only [← iteratedDeriv_one] using
        abs_iteratedDeriv_windowCutoff_le hM (by decide : 1 ≤ 2) z)
      (fun z hz => windowCutoff_eq_zero hM₀ (lt_of_not_ge fun h => hz (abs_le.mp h)).le)
      hTop10
  have hd9 : HolderBound univ σ (16 * bumpBound 2 * (Bh * ε ^ κ))
      (16 * bumpBound 2 * (Bh * ε ^ κ)) (fun z => deriv (windowCutoff M) z * iteratedDeriv 9 b z) := by
    refine holderBound_mul_cut_Icc hM hσ₀ hσ₁ hBump1 hD
      (fun z _ => by
        rw [← iteratedDeriv_one]
        exact (contDiff_windowCutoff M (n := 2)).differentiable_iteratedDeriv 1 (by decide) z)
      (fun z _ => by simpa only [← iteratedDeriv_one] using
        abs_iteratedDeriv_windowCutoff_le hM (by decide : 1 ≤ 2) z)
      (fun z _ => by
        rw [show deriv (deriv (windowCutoff M)) z = iteratedDeriv 2 (windowCutoff M) z from by
          symm
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]]
        exact abs_iteratedDeriv_windowCutoff_le hM (by decide : 2 ≤ 2) z)
      (fun z hz => by
        have hEv : windowCutoff M =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
            (lt_of_not_ge fun h => hz (abs_le.mp h))] with y hy
          exact windowCutoff_eq_zero hM₀ hy.le
        rw [hEv.deriv_eq, deriv_const])
      hTop9
  have hDerEq : iteratedDeriv 1 fLoc =
      fun z => deriv (windowCutoff M) z * iteratedDeriv 9 b z +
        windowCutoff M z * iteratedDeriv 10 b z := funext fun z => by
    rw [iteratedDeriv_one]
    have h1 := ((contDiff_windowCutoff M (n := 1)).differentiable (by decide) z).hasDerivAt
    have h2 := ((contDiff_infty_iteratedDeriv hb 9).differentiable (by simp) z).hasDerivAt
    have hProd := (h1.mul h2).deriv
    rw [← iteratedDeriv_succ] at hProd
    exact hProd
  have hDerHB : HolderBound univ σ (32 * bumpBound 2 * (Bh * ε ^ κ))
      (32 * bumpBound 2 * (Bh * ε ^ κ)) (iteratedDeriv 1 fLoc) := by
    rw [hDerEq]
    exact (hd9.add_same hb10).weaken (by ring_nf; rfl) (by ring_nf; rfl)
  let B1 : ℝ := 32 * bumpBound 2 * (Bh * ε ^ κ)
  have hB1 : 0 ≤ B1 := by positivity
  have hJet1 : ∀ j ≤ 1, ∀ z : ℝ, |iteratedDeriv j fLoc z| ≤ B1 := fun j hj z => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [iteratedDeriv_zero]
      have hNonneg : 0 ≤ bumpBound 2 * (Bh * ε ^ κ) :=
        mul_nonneg ((zero_le_one).trans (one_le_bumpBound 2)) hD
      dsimp only [B1]
      exact (hb9.abs_le z (mem_univ z)).trans (by linarith only [hNonneg])
    · exact hDerHB.abs_le z (mem_univ z)
  obtain ⟨f₁, hf₁Eq, hf₁Norm⟩ := lineHolderProfile1_of_bounds hB1 hB1 (hfLocCont.of_le (by simp))
    hJet1 (hDerHB.weaken le_rfl le_rfl)
  refine ⟨f, f₁, hfEq, hf₁Eq.trans hfEq.symm, hf₁Norm.trans_eq (by dsimp only [B1]; ring)⟩

private theorem sum_min_partSize_ge {p : ℕ} {κ : ℝ} (hκ4 : 4 < κ) (hκ5 : κ ≤ 5)
    (c : OrderedFinpartition p) :
    min (p : ℝ) κ ≤ ∑ i : Fin c.length, min (c.partSize i : ℝ) κ := by
  have hSum : (∑ i : Fin c.length, (c.partSize i : ℝ)) = (p : ℝ) := by
    exact_mod_cast sum_partSize c
  by_cases hBig : ∃ i : Fin c.length, 5 ≤ c.partSize i
  · obtain ⟨i₀, hi₀⟩ := hBig
    have hMi₀ : κ ≤ min (c.partSize i₀ : ℝ) κ := le_min (by
      have : (5 : ℝ) ≤ c.partSize i₀ := by exact_mod_cast hi₀
      linarith only [this, hκ5]) le_rfl
    have hMinP : min (p : ℝ) κ ≤ κ := min_le_right _ _
    have hSingle := Finset.single_le_sum (f := fun i => min (c.partSize i : ℝ) κ)
      (fun i _ => le_min (Nat.cast_nonneg _) (by linarith only [hκ4])) (Finset.mem_univ i₀)
    exact hMinP.trans (hMi₀.trans hSingle)
  · have hAll : ∀ i : Fin c.length, (c.partSize i : ℝ) ≤ κ := fun i => by
      have hLt : c.partSize i ≤ 4 := by
        by_contra hNot
        exact hBig ⟨i, by omega⟩
      have : (c.partSize i : ℝ) ≤ 4 := by exact_mod_cast hLt
      linarith only [this, hκ4]
    have hMinEq : (∑ i : Fin c.length, min (c.partSize i : ℝ) κ) = p := by
      calc
        _ = ∑ i : Fin c.length, (c.partSize i : ℝ) :=
          Finset.sum_congr rfl fun i _ => min_eq_left (hAll i)
        _ = p := hSum
    rw [hMinEq]
    exact min_le_left _ _

private theorem orbit_higher_norms {M σ Bh : ℝ} (hM : 1 ≤ M) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hBh : 1 ≤ Bh) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hBand : ∀ z ∈ Icc (-M) M, b z ∈ Icc (1 / 2 : ℝ) 2)
    (hDeriv : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → HolderBound (Icc (-M) M) σ Bh Bh (iteratedDeriv j b))
    {orbit : ℝ → LineSupportedHolderProfile 2 σ (M + 1)}
    (hJets : ∀ j, 0 < j → j ≤ 9 → ∀ z, (iteratedDeriv j orbit 0).onReal z = iteratedDeriv j (localizedRadius M b) z) :
    ∀ k : ℕ, 0 < k → k ≤ 8 →
      ‖iteratedDeriv k orbit 0‖ ≤ 2 ^ (20 : ℕ) * bumpBound 11 * Bh := by
  intro k hk1 hk8
  have hM₀ : 0 < M := by linarith only [hM]
  have hHigh := localizedRadius_highDeriv_bounds hM hσ₀ hσ₁ hBh (hb.of_le (by simp)) hBand hDeriv
  have hSupp (z : ℝ) (hz : z ∉ Icc (-M) M) : iteratedDeriv k (localizedRadius M b) z = 0 := by
    have hLt : (3 / 4 : ℝ) * M < |z| := by
      have : M < |z| := lt_of_not_ge fun h => hz (abs_le.mp h)
      linarith only [this, hM]
    have hEv : localizedRadius M b =ᶠ[𝓝 z] fun _ => b 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hLt] with y hy
      exact localizedRadius_eq_center hM₀ b hy.le
    rw [hEv.iteratedDeriv_eq k,
      show (fun _ : ℝ => b 0) = fun _ => b 0 + (0 : ℝ) from funext fun _ => (add_zero _).symm,
      iteratedDeriv_const_add hk1, iteratedDeriv_const_zero]
  have hLRCont : ContDiff ℝ 3 (iteratedDeriv k (localizedRadius M b)) :=
    (contDiff_infty_iteratedDeriv
      (contDiff_const.add ((contDiff_windowCutoff_infty M).mul (hb.sub contDiff_const))) k).of_le
      (by simp)
  have hJet2 (j : ℕ) (hj : j ≤ 2) (z : ℝ) :
      |iteratedDeriv j (iteratedDeriv k (localizedRadius M b)) z| ≤ 2 ^ (18 : ℕ) * bumpBound 11 * Bh := by
    rw [iteratedDeriv_add_order, Nat.add_comm j k]
    exact (hHigh (k + j) (by omega) (by omega)).abs_le z (mem_univ z)
  have hInc : HolderBound univ σ (2 ^ (18 : ℕ) * bumpBound 11 * Bh)
      (2 ^ (18 : ℕ) * bumpBound 11 * Bh) (iteratedDeriv 2 (iteratedDeriv k (localizedRadius M b))) := by
    rw [iteratedDeriv_add_order, Nat.add_comm 2 k]
    exact hHigh (k + 2) (by omega) (by omega)
  obtain ⟨vk, hvkEq, hvkNorm⟩ := lineSupportedProfile_of_bounds hM₀
    (by have := (zero_le_one).trans (one_le_bumpBound 11); positivity)
    (by have := (zero_le_one).trans (one_le_bumpBound 11); positivity)
    hLRCont hSupp hJet2 hInc
  have hEq : iteratedDeriv k orbit 0 = vk := by
    apply supported_eq_of_onReal_eq
    funext z
    rw [hJets k hk1 (by omega) z, hvkEq]
  rw [hEq]
  exact hvkNorm.trans_eq (by ring)

private theorem fixedForce_linearDefect_helper
    {α M ε a c cstar c_comm C_comm J_cut Cstar Pstar P_coeff pstar rM Bh C_w3 C_f1 C_rem C_lin R T_r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (ha4 : 4 ≤ a) (hM1 : 1 ≤ M) (hM16 : 16 * a ≤ M)
    (hε : 0 < ε) (_hEps1 : ε ≤ 1) (hBh1 : 1 ≤ Bh) (hCstar : 0 < Cstar)
    (hc_comm : 0 < c_comm) (hcstar : 0 < cstar) (hJ_cut_def : J_cut = 1 + bumpBound 1)
    (hC_cstar : c ≤ cstar / 8) (hC_ccomm : c ≤ c_comm / 8)
    (hPstar_le : Pstar ≤ P_coeff * (1 + M) ^ pstar)
    (hSubA_M4 : Icc (-a) a ⊆ Icc (-(M / 4)) (M / 4))
    (hC_rem_def : C_rem = 2 ^ (24 : ℕ) * bumpBound 12 * Bh)
    (hC_f1_def : C_f1 = 96 * bumpBound 2 * Bh)
    (hC_w3_def : C_w3 = 96 * bumpBound 4)
    (hP_coeff_def : P_coeff = Cstar * 2 ^ pstar)
    (hC_lin_def : C_lin = P_coeff * C_w3 * C_f1 + 3 * P_coeff * C_rem + C_comm * J_cut * 2 * C_rem)
    {b : ℝ → ℝ} (hbTop : ContDiff ℝ ∞ b)
    (hBandWin : ∀ z ∈ Icc (-M) M, b z ∈ Icc (1 / 2 : ℝ) 2)
    (hChartHigh_1 : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → HolderBound (Icc (-M) M) (α / 2) Bh Bh (iteratedDeriv j b))
    (hChartHigh9 : HolderBound (Icc (-M) M) (α / 2) (Bh * ε ^ (4 + α)) (Bh * ε ^ (4 + α)) (iteratedDeriv 9 b))
    (hChartHigh10 : HolderBound (Icc (-M) M) (α / 2) (Bh * ε ^ (4 + α)) (Bh * ε ^ (4 + α)) (iteratedDeriv 10 b))
    {V : LineSupportedHolderProfile 2 (α / 2) (M + 1) → LineHolderProfile 1 (α / 2)}
    {w : LineSupportedHolderProfile 2 (α / 2) (M + 1)} {w₃ : LineHolderProfile 3 (α / 2)}
    {orbit : ℝ → LineSupportedHolderProfile 2 (α / 2) (M + 1)}
    (hwNorm_rM : ‖w‖ ≤ rM / 4) (hw₃Norm : ‖w₃‖ ≤ C_w3 * (1 + M) * ε) (hw₃_eq_w : w₃.onReal = w.onReal)
    (hJets0_9 : ∀ z : ℝ, (iteratedDeriv 9 orbit 0).onReal z = iteratedDeriv 9 (localizedRadius M b) z)
    (hV_lin0 : ∀ g : LineSupportedHolderProfile 2 (α / 2) (M + 1),
      Lp.toTemperedDistribution
          (realProfileLInf (fderiv ℝ V 0 g).contDiff.continuous (fderiv ℝ V 0 g).abs_apply_le) =
        lineMultiplier (cylinderAngularSymbol R (backgroundStrain R T_r))
          (Lp.toTemperedDistribution (realProfileLInf g.val.contDiff.continuous g.val.abs_apply_le)))
    (hV_pert : ∀ w' : LineSupportedHolderProfile 2 (α / 2) (M + 1), ‖w'‖ ≤ rM / 4 →
      ∀ w₃' : LineHolderProfile 3 (α / 2), w₃'.onReal = w'.onReal →
      ∀ (f : LineSupportedHolderProfile 2 (α / 2) (M + 1)) (f₁ : LineHolderProfile 1 (α / 2)),
        f₁.onReal = f.onReal →
        ∃ (dVf₀ Af : LineHolderProfile 0 (α / 2)),
          dVf₀.onReal = (fderiv ℝ V w' f).onReal ∧
          Lp.toTemperedDistribution (realProfileLInf Af.contDiff.continuous Af.abs_apply_le) =
            lineMultiplier (cylinderAngularSymbol R (backgroundStrain R T_r))
              (Lp.toTemperedDistribution (realProfileLInf f.val.contDiff.continuous f.val.abs_apply_le)) ∧
          ‖dVf₀ - Af‖ ≤ Pstar * ‖w₃'‖ * ‖f₁‖)
    (hV_rem : ∀ w' : LineSupportedHolderProfile 2 (α / 2) (M + 1), ‖w'‖ ≤ rM / 4 →
      ∀ (a₀ d : ℝ), (hd : 0 ≤ d) → ∀ m : ℕ, 1 ≤ m → m ≤ 7 + 2 →
      ∀ f : Fin m → LineSupportedHolderProfile 2 (α / 2) (M + 1),
        (∃ i : Fin m, ∀ z ∈ Icc (a₀ - d) (a₀ + d), (f i).onReal z = 0) →
        ‖restrictLineHolder (show a₀ - d / 2 ≤ a₀ + d / 2 by linarith only [hd]) (by linarith only [hα] : 0 ≤ α / 2)
            (by linarith only [hα₁] : α / 2 ≤ 1) (iteratedFDeriv ℝ m V w' f)‖ ≤
          Pstar * Real.exp (-cstar * d) * ∏ i, ‖f i‖)
    {outerCut : 𝓢(ℝ, ℝ)} (hOuterCut_eq : (outerCut : ℝ → ℝ) = windowCutoff (2 * a))
    (hComm_RE : ∀ {d J B : ℝ}, 0 < d → 0 ≤ J → 0 ≤ B →
      ∀ (χ : 𝓢(ℝ, ℝ)) {f : ℝ → ℝ} (hf : Continuous f) (hB : ∀ y, |f y| ≤ B),
      (∀ x, |χ x| ≤ J) → (∀ x, |deriv (χ : ℝ → ℝ) x| ≤ J) →
      (∀ x ∈ tsupport (χ : ℝ → ℝ), ∀ y, |x - y| < d → f y = 0) →
      let v := fun x => (angularSeparatedProfile R (backgroundStrain R T_r) d χ f x).re
      let M₀ := C_comm * J * (1 + d⁻¹ ^ 2) * Real.exp (-c_comm * d) * B
      Continuous v ∧ (∀ x, |v x| ≤ M₀) ∧ (∀ x y, |v x - v y| ≤ M₀ * |x - y| ^ (α / 2)) ∧
        ∀ φ : 𝓢(ℝ, ℂ),
          cylinderAngularCommutator R (backgroundStrain R T_r) χ (Lp.toTemperedDistribution (realProfileLInf hf hB)) φ =
            ∫ x : ℝ, φ x * (v x : ℂ))
    (hC_comm : 0 < C_comm) (hpstar : 0 ≤ pstar) :
    HolderBound (Icc (-a) a) (α / 2)
      (C_lin * (1 + M) ^ (pstar + 1) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (C_lin * (1 + M) ^ (pstar + 1) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (fun z => ((fderiv ℝ V w) (iteratedDeriv 9 orbit 0)).onReal z -
        ((fderiv ℝ V 0) (iteratedDeriv 9 orbit 0)).onReal z) := by
  have hM₀ : 0 < M := by linarith only [hM1]
  have hb1_Jcut : bumpBound 1 ≤ J_cut := by rw [hJ_cut_def]; linarith only
  have h1_Jcut : 1 ≤ J_cut := (one_le_bumpBound 1).trans hb1_Jcut
  have hJ_cut : 0 ≤ J_cut := by linarith only [h1_Jcut]
  have hM4 : 4 ≤ M := by linarith only [ha4, hM16]
  have hσ₀ : 0 < α / 2 := by linarith only [hα]
  have hσ₁ : α / 2 < 1 := by linarith only [hα₁]
  have hPcoeff_pos : 0 ≤ P_coeff := by
    rw [hP_coeff_def]
    exact mul_nonneg hCstar.le (Real.rpow_nonneg (by norm_num) _)
  have hPstar_pos : 0 ≤ P_coeff * (1 + M) ^ pstar :=
    mul_nonneg hPcoeff_pos (Real.rpow_nonneg (by linarith only [hM1]) _)
  have hCw3_pos : 0 ≤ C_w3 := by
    rw [hC_w3_def]
    exact mul_nonneg (by norm_num) ((zero_le_one).trans (one_le_bumpBound 4))
  have hCf1_pos : 0 ≤ C_f1 := by
    rw [hC_f1_def]
    exact mul_nonneg (mul_nonneg (by norm_num) ((zero_le_one).trans (one_le_bumpBound 2)))
      (by linarith only [hBh1])
  have hC_rem_pos : 0 ≤ C_rem := by
    rw [hC_rem_def]
    have h12 : (0 : ℝ) ≤ bumpBound 12 := (zero_le_one).trans (one_le_bumpBound 12)
    exact mul_nonneg (mul_nonneg (pow_nonneg zero_le_two 24) h12) (by linarith only [hBh1])
  obtain ⟨f_rem, hfRemEq, hfRemZero, hfRemNorm⟩ := remoteNinthJet_bounds (σ := α / 2) hM1
    hσ₀.le hσ₁.le hBh1 hbTop hBandWin hChartHigh_1
  obtain ⟨f_loc, f₁, hfLocEq, hf₁Eq, hf₁Norm⟩ := localNinthJet_bounds (σ := α / 2) hM1
    hσ₀.le hσ₁.le hBh1 hε.le hbTop hChartHigh9 hChartHigh10
  have hSplitVec : f_loc + f_rem = iteratedDeriv 9 orbit 0 := by
    apply supported_eq_of_onReal_eq
    funext z
    change f_loc.onReal z + f_rem.onReal z = (iteratedDeriv 9 orbit 0).onReal z
    rw [hfLocEq, hfRemEq, hJets0_9 z]
    ring
  obtain ⟨dVf₀, Af, hdVfEq, hAfTD, hDiffNorm⟩ := hV_pert w hwNorm_rM w₃ hw₃_eq_w f_loc f₁ hf₁Eq
  have hAf_eq : ∀ z : ℝ, Af.onReal z = ((fderiv ℝ V 0) f_loc).onReal z :=
    eq_of_toTemperedDistribution_realProfileLInf_eq Af.contDiff.continuous Af.abs_apply_le
      ((fderiv ℝ V 0) f_loc).contDiff.continuous ((fderiv ℝ V 0) f_loc).abs_apply_le
      (hAfTD.trans (hV_lin0 f_loc).symm)
  have hInnerHB : HolderBound (Icc (-a) a) (α / 2)
      (P_coeff * C_w3 * C_f1 * (1 + M) ^ (pstar + 1) * ε ^ (4 + α + 1))
      (P_coeff * C_w3 * C_f1 * (1 + M) ^ (pstar + 1) * ε ^ (4 + α + 1))
      (fun z => (LineHolderProfile.eval z) ((fderiv ℝ V w) f_loc - (fderiv ℝ V 0) f_loc)) := by
    have hG : HolderBound (Icc (-a) a) (α / 2) ‖dVf₀ - Af‖ ‖dVf₀ - Af‖ (fun z => (dVf₀ - Af).onReal z) :=
      ⟨norm_nonneg _, norm_nonneg _, fun x _ => (dVf₀ - Af).abs_apply_le x,
        fun x _ y _ => by simpa only [iteratedDeriv_zero] using (dVf₀ - Af).abs_topJet_sub_le y x⟩
    have hCongr : EqOn (fun z => (dVf₀ - Af).onReal z)
        (fun z => (LineHolderProfile.eval z) ((fderiv ℝ V w) f_loc - (fderiv ℝ V 0) f_loc)) (Icc (-a) a) :=
      fun z _ => by
        change dVf₀.onReal z - Af.onReal z = ((fderiv ℝ V w) f_loc).onReal z - ((fderiv ℝ V 0) f_loc).onReal z
        rw [hdVfEq, hAf_eq z]
    have hBound : ‖dVf₀ - Af‖ ≤ P_coeff * C_w3 * C_f1 * (1 + M) ^ (pstar + 1) * ε ^ (4 + α + 1) := by
      have hf₁Norm' : ‖f₁‖ ≤ C_f1 * ε ^ (4 + α) := by
        rw [hC_f1_def]; exact hf₁Norm
      calc
        ‖dVf₀ - Af‖ ≤ Pstar * ‖w₃‖ * ‖f₁‖ := hDiffNorm
        _ ≤ (P_coeff * (1 + M) ^ pstar) * (C_w3 * (1 + M) * ε) * (C_f1 * ε ^ (4 + α)) :=
          mul_le_mul (mul_le_mul hPstar_le hw₃Norm (norm_nonneg _) hPstar_pos)
            hf₁Norm' (norm_nonneg _) (mul_nonneg hPstar_pos (mul_nonneg (mul_nonneg hCw3_pos (by linarith only [hM1])) hε.le))
        _ = P_coeff * C_w3 * C_f1 * (1 + M) ^ (pstar + 1) * ε ^ (4 + α + 1) := by
          have h1M : (1 + M) ^ pstar * (1 + M) = (1 + M) ^ (pstar + 1) := by
            rw [Real.rpow_add (by linarith only [hM1] : 0 < 1 + M), Real.rpow_one]
          have hEpsAdd : ε * ε ^ (4 + α) = ε ^ (4 + α + 1) := by
            rw [Real.rpow_add hε (4 + α) 1, Real.rpow_one]; ring
          calc
            (P_coeff * (1 + M) ^ pstar) * (C_w3 * (1 + M) * ε) * (C_f1 * ε ^ (4 + α)) =
                P_coeff * C_w3 * C_f1 * ((1 + M) ^ pstar * (1 + M)) * (ε * ε ^ (4 + α)) := by ring
            _ = P_coeff * C_w3 * C_f1 * (1 + M) ^ (pstar + 1) * ε ^ (4 + α + 1) := by
              rw [h1M, hEpsAdd]
    exact (hG.congr hCongr).weaken hBound hBound
  have hDremHB : HolderBound (Icc (-a) a) (α / 2)
      (3 * P_coeff * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M))
      (3 * P_coeff * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M))
      (fun z => (LineHolderProfile.eval z) ((fderiv ℝ V w) f_rem)) := by
    have hRemC := hV_rem w hwNorm_rM 0 (M / 2) (by positivity) 1 le_rfl (by omega)
      (fun _ => f_rem) ⟨0, fun z hz => hfRemZero z (by simpa only [zero_sub, zero_add] using hz)⟩
    have hFDeriv1 : (iteratedFDeriv ℝ 1 V w) (fun _ : Fin 1 => f_rem) = (fderiv ℝ V w) f_rem :=
      iteratedFDeriv_one_apply _
    rw [hFDeriv1, Fin.prod_univ_one] at hRemC
    have hHB0 := (holderBound_of_restrictLineHolder (by linarith only [hM₀] : 0 - (M / 2) / 2 ≤ 0 + (M / 2) / 2)
      hσ₀.le hσ₁.le ((fderiv ℝ V w) f_rem) hRemC).mono
      (fun z hz => ⟨by linarith only [(hSubA_M4 hz).1], by linarith only [(hSubA_M4 hz).2]⟩) |>.congr
      (fun _ _ => rfl)
    have hExp : Real.exp (-cstar * (M / 2)) ≤ Real.exp (-c * M) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hC_cstar, hM₀, hcstar.le]
    have hBound : Pstar * Real.exp (-cstar * (M / 2)) * ‖f_rem‖ ≤
        3 * P_coeff * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M) := by
      have h1M : 1 ≤ 1 + M := by linarith only [hM1]
      have hPow1 : (1 + M) ^ pstar ≤ (1 + M) ^ (pstar + 1) :=
        Real.rpow_le_rpow_of_exponent_le h1M (by linarith only)
      have hfRemNorm' : ‖f_rem‖ ≤ C_rem * 1 := by
        rw [hC_rem_def, mul_one]; exact hfRemNorm
      have h3 : (1 : ℝ) ≤ 3 := by norm_num
      calc
        Pstar * Real.exp (-cstar * (M / 2)) * ‖f_rem‖ ≤
            (P_coeff * (1 + M) ^ pstar) * Real.exp (-c * M) * (C_rem * 1) :=
          mul_le_mul (mul_le_mul hPstar_le hExp (Real.exp_pos _).le hPstar_pos)
            hfRemNorm' (norm_nonneg _) (mul_nonneg hPstar_pos (Real.exp_pos _).le)
        _ = 1 * P_coeff * C_rem * (1 + M) ^ pstar * Real.exp (-c * M) := by ring
        _ ≤ 3 * P_coeff * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M) := by
          gcongr
    exact (hHB0.congr (fun _ _ => rfl)).weaken hBound hBound
  have hAremHB : HolderBound (Icc (-a) a) (α / 2)
      (C_comm * J_cut * 2 * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M))
      (C_comm * J_cut * 2 * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M))
      (fun z => (LineHolderProfile.eval z) ((fderiv ℝ V 0) f_rem)) := by
    have hfRemCont : Continuous f_rem.onReal := f_rem.val.contDiff.continuous
    have hfRemBnd : ∀ y, |f_rem.onReal y| ≤ C_rem := fun y =>
      (f_rem.val.abs_apply_le y).trans (by rw [hC_rem_def]; exact hfRemNorm)
    have hOuterSup : ∀ x, |outerCut x| ≤ J_cut := fun x => by
      rw [hOuterCut_eq]
      have h01 := windowCutoff_mem_Icc (2 * a) x
      exact abs_le.mpr ⟨by linarith only [h01.1, h1_Jcut], h01.2.trans h1_Jcut⟩
    have hOuterDer : ∀ x, |deriv (outerCut : ℝ → ℝ) x| ≤ J_cut := fun x => by
      rw [hOuterCut_eq, ← iteratedDeriv_one]
      exact (abs_iteratedDeriv_windowCutoff_le (by linarith only [ha4] : 1 ≤ 2 * a) le_rfl x).trans hb1_Jcut
    have hSep : ∀ x ∈ tsupport (outerCut : ℝ → ℝ), ∀ y : ℝ, |x - y| < M / 4 → f_rem.onReal y = 0 := by
      intro x hx y hxy
      have hxBnd : |x| ≤ 3 / 2 * a := by
        have hSubT : tsupport (outerCut : ℝ → ℝ) ⊆ Icc (-(3 / 2 * a)) (3 / 2 * a) := by
          apply closure_minimal _ isClosed_Icc
          intro z hz
          by_contra hNot
          have hAbs : (3 / 4 : ℝ) * (2 * a) ≤ |z| := by
            have : 3 / 2 * a < |z| := lt_of_not_ge fun h => hNot (abs_le.mp h)
            linarith only [this]
          exact (Function.mem_support.mp hz) (by rw [hOuterCut_eq]; exact windowCutoff_eq_zero (by linarith only [ha4]) hAbs)
        exact abs_le.mpr (hSubT hx)
      have hyBnd : |y| ≤ M / 2 := by
        have hTri : |y| ≤ |x| + |y - x| := by
          simpa only [add_sub_cancel] using abs_add_le x (y - x)
        rw [abs_sub_comm] at hTri
        linarith only [hTri, hxBnd, hxy, hM16, ha4]
      exact hfRemZero y (abs_le.mp hyBnd)
    obtain ⟨hVCont, hVSup, hVHol, hVPair⟩ := hComm_RE (d := M / 4)
      (by linarith only [hM₀]) hJ_cut hC_rem_pos outerCut hfRemCont hfRemBnd hOuterSup hOuterDer hSep
    let A_rem := ((fderiv ℝ V 0) f_rem).onReal
    have hACont : Continuous A_rem := ((fderiv ℝ V 0) f_rem).contDiff.continuous
    have hABnd : ∀ x, |A_rem x| ≤ ‖(fderiv ℝ V 0) f_rem‖ := fun x =>
      ((fderiv ℝ V 0) f_rem).abs_apply_le x
    have hZeroProd : (fun x : ℝ => outerCut x * f_rem.onReal x) = fun _ => 0 := funext fun x => by
      by_cases hx : |x| < M / 2
      · rw [hfRemZero x (abs_le.mp hx.le), mul_zero]
      · have hAbs : (3 / 4 : ℝ) * (2 * a) ≤ |x| := by
          have : M / 2 ≤ |x| := le_of_not_gt hx
          linarith only [this, hM16, ha4]
        rw [hOuterCut_eq, windowCutoff_eq_zero (by linarith only [ha4]) hAbs, zero_mul]
    let g_cut := fun x => outerCut x * A_rem x
    have hgCont : Continuous g_cut := outerCut.continuous.mul hACont
    have hgBnd : ∀ x, |g_cut x| ≤ J_cut * ‖(fderiv ℝ V 0) f_rem‖ := fun x => by
      dsimp only [g_cut]; rw [abs_mul]
      exact mul_le_mul (hOuterSup x) (hABnd x) (abs_nonneg _) hJ_cut
    let χC : ℝ → ℂ := fun x => (outerCut x : ℂ)
    have hχC : χC.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp outerCut.hasTemperateGrowth
    have hSmulZero : TemperedDistribution.smulLeftCLM ℂ χC
        (Lp.toTemperedDistribution (realProfileLInf hfRemCont hfRemBnd)) = 0 := by
      ext1 φ
      simp only [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
        SchwartzMap.smulLeftCLM_apply_apply hχC, smul_eq_mul, zero_apply]
      have hEq0 : (fun x => (χC x * φ x) * (realProfileLInf hfRemCont hfRemBnd : ℝ → ℂ) x) =ᵐ[volume]
          fun _ => (0 : ℂ) := by
        filter_upwards [realProfileLInf_ae hfRemCont hfRemBnd] with x hx
        have hP := congrFun hZeroProd x
        rw [hx, show (χC x * φ x) * (f_rem.onReal x : ℂ) =
          ((outerCut x * f_rem.onReal x : ℝ) : ℂ) * φ x from by dsimp only [χC]; push_cast; ring,
          hP, Complex.ofReal_zero, zero_mul]
      rw [integral_congr_ae hEq0, integral_zero]
    have hSmulA : Lp.toTemperedDistribution (realProfileLInf hgCont hgBnd) =
        TemperedDistribution.smulLeftCLM ℂ χC
          (Lp.toTemperedDistribution (realProfileLInf hACont hABnd)) := by
      ext1 φ
      simp only [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
        SchwartzMap.smulLeftCLM_apply_apply hχC, smul_eq_mul]
      apply integral_congr_ae
      filter_upwards [realProfileLInf_ae hgCont hgBnd, realProfileLInf_ae hACont hABnd] with x hx1 hx2
      rw [hx1, hx2]
      dsimp only [g_cut, χC]
      push_cast; ring
    have hCommEq : Lp.toTemperedDistribution (realProfileLInf hgCont hgBnd) =
        cylinderAngularCommutator R (backgroundStrain R T_r) outerCut
          (Lp.toTemperedDistribution (realProfileLInf hfRemCont hfRemBnd)) := by
      have hMult0 : lineMultiplier (cylinderAngularSymbol R (backgroundStrain R T_r)) 0 = 0 := by
        ext1 φ; simp [lineMultiplier]
      have hSmulZero' : TemperedDistribution.smulLeftCLM ℂ (fun x => (outerCut x : ℂ))
          (Lp.toTemperedDistribution (realProfileLInf hfRemCont hfRemBnd)) = 0 := hSmulZero
      have hV0_frem : Lp.toTemperedDistribution (realProfileLInf hACont hABnd) =
          lineMultiplier (cylinderAngularSymbol R (backgroundStrain R T_r))
            (Lp.toTemperedDistribution (realProfileLInf hfRemCont hfRemBnd)) := by
        have hR : Lp.toTemperedDistribution
              (realProfileLInf f_rem.val.contDiff.continuous f_rem.val.abs_apply_le) =
            Lp.toTemperedDistribution (realProfileLInf hfRemCont hfRemBnd) := by
          congr 1
        exact (hV_lin0 f_rem).trans
          (congrArg (lineMultiplier (cylinderAngularSymbol R (backgroundStrain R T_r))) hR)
      rw [cylinderAngularCommutator, hSmulZero', hMult0, sub_zero, hSmulA, ← hV0_frem]
    let v_comm := fun x => (angularSeparatedProfile R (backgroundStrain R T_r) (M / 4) outerCut f_rem.onReal x).re
    have hv_eq : ∀ x, g_cut x = v_comm x := by
      have hVTD : Lp.toTemperedDistribution (realProfileLInf hVCont hVSup) =
          cylinderAngularCommutator R (backgroundStrain R T_r) outerCut
            (Lp.toTemperedDistribution (realProfileLInf hfRemCont hfRemBnd)) := by
        ext1 φ
        rw [hVPair φ, Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [realProfileLInf_ae hVCont hVSup] with x hx
        rw [hx, smul_eq_mul, mul_comm]
      exact eq_of_toTemperedDistribution_realProfileLInf_eq hgCont hgBnd hVCont hVSup
        (hCommEq.trans hVTD.symm)
    have hOnA : EqOn v_comm (fun z => (LineHolderProfile.eval z) ((fderiv ℝ V 0) f_rem)) (Icc (-a) a) := by
      intro x hx
      have hCut1 : outerCut x = 1 := by
        rw [hOuterCut_eq]
        exact windowCutoff_eq_one (by linarith only [ha4]) ((abs_le.mpr hx).trans (by linarith only [ha4]))
      rw [← hv_eq x]
      change outerCut x * A_rem x = A_rem x
      rw [hCut1, one_mul]
    have hExpC : Real.exp (-c_comm * (M / 4)) ≤ Real.exp (-c * M) := by
      apply Real.exp_le_exp.mpr
      have hcm : c ≤ c_comm / 4 := by linarith only [hC_ccomm, hc_comm]
      nlinarith only [hcm, hM₀]
    have hInvD : 1 + (M / 4)⁻¹ ^ 2 ≤ 2 := by
      have h1Le : 1 ≤ M / 4 := by linarith only [hM4]
      have hInv1 : (M / 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1Le
      have hInv0 : 0 ≤ (M / 4)⁻¹ := inv_nonneg.mpr (by positivity)
      have hSq1 : (M / 4)⁻¹ ^ 2 ≤ 1 := by nlinarith only [hInv0, hInv1]
      linarith only [hSq1]
    have hM_bound : C_comm * J_cut * (1 + (M / 4)⁻¹ ^ 2) * Real.exp (-c_comm * (M / 4)) * C_rem ≤
        C_comm * J_cut * 2 * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M) := by
      have h1M : 1 ≤ (1 + M) ^ (pstar + 1) := Real.one_le_rpow (by linarith only [hM1]) (by positivity)
      have hPosC : 0 ≤ C_comm * J_cut * 2 * C_rem :=
        mul_nonneg (mul_nonneg (mul_nonneg hC_comm.le hJ_cut) (by norm_num)) hC_rem_pos
      calc
        C_comm * J_cut * (1 + (M / 4)⁻¹ ^ 2) * Real.exp (-c_comm * (M / 4)) * C_rem ≤
            C_comm * J_cut * 2 * Real.exp (-c * M) * C_rem := by gcongr
        _ = C_comm * J_cut * 2 * C_rem * 1 * Real.exp (-c * M) := by ring
        _ ≤ C_comm * J_cut * 2 * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M) := by gcongr
    have hV_HB : HolderBound (Icc (-a) a) (α / 2)
        (C_comm * J_cut * (1 + (M / 4)⁻¹ ^ 2) * Real.exp (-c_comm * (M / 4)) * C_rem)
        (C_comm * J_cut * (1 + (M / 4)⁻¹ ^ 2) * Real.exp (-c_comm * (M / 4)) * C_rem) v_comm :=
      ⟨by positivity, by positivity, fun x _ => hVSup x, fun x _ y _ => hVHol y x⟩
    exact (hV_HB.congr hOnA).weaken hM_bound hM_bound
  have hSplitHB := holder_linearDefect_split (fderiv ℝ V w) (fderiv ℝ V 0)
    (LineHolderProfile.eval (k := 1) (α := α / 2)) (I := Icc (-a) a) (σ := α / 2)
    (B₀ := P_coeff * C_w3 * C_f1 * (1 + M) ^ (pstar + 1) * ε ^ (4 + α + 1))
    (B₁ := 3 * P_coeff * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M))
    (B₂ := C_comm * J_cut * 2 * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M))
    f_loc f_rem hInnerHB hDremHB hAremHB
  have hCongr : EqOn (fun z => (LineHolderProfile.eval z)
        ((fderiv ℝ V w) (f_loc + f_rem) - (fderiv ℝ V 0) (f_loc + f_rem)))
      (fun z => ((fderiv ℝ V w) (iteratedDeriv 9 orbit 0)).onReal z -
        ((fderiv ℝ V 0) (iteratedDeriv 9 orbit 0)).onReal z) (Icc (-a) a) := fun z _ => by
    rw [hSplitVec]; rfl
  have hSumEq : (P_coeff * C_w3 * C_f1 * (1 + M) ^ (pstar + 1) * ε ^ (4 + α + 1) +
      3 * P_coeff * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M) +
      C_comm * J_cut * 2 * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M)) ≤
      C_lin * (1 + M) ^ (pstar + 1) * (ε ^ (4 + α + 1) + Real.exp (-c * M)) := by
    have hM_pow_pos : 0 ≤ (1 + M) ^ (pstar + 1) := Real.rpow_nonneg (by linarith only [hM1]) _
    have h1 : 0 ≤ P_coeff * C_w3 * C_f1 * (1 + M) ^ (pstar + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hPcoeff_pos hCw3_pos) hCf1_pos) hM_pow_pos
    have h2 : 0 ≤ (3 * P_coeff * C_rem + C_comm * J_cut * 2 * C_rem) * (1 + M) ^ (pstar + 1) :=
      mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPcoeff_pos) hC_rem_pos)
        (mul_nonneg (mul_nonneg (mul_nonneg hC_comm.le hJ_cut) (by norm_num)) hC_rem_pos)) hM_pow_pos
    have hEpsNonneg : 0 ≤ ε ^ (4 + α + 1) := Real.rpow_nonneg hε.le _
    have hExpNonneg : 0 ≤ Real.exp (-c * M) := (Real.exp_pos _).le
    calc
      P_coeff * C_w3 * C_f1 * (1 + M) ^ (pstar + 1) * ε ^ (4 + α + 1) +
          3 * P_coeff * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M) +
          C_comm * J_cut * 2 * C_rem * (1 + M) ^ (pstar + 1) * Real.exp (-c * M) =
          (P_coeff * C_w3 * C_f1 * (1 + M) ^ (pstar + 1)) * ε ^ (4 + α + 1) +
            ((3 * P_coeff * C_rem + C_comm * J_cut * 2 * C_rem) * (1 + M) ^ (pstar + 1)) *
              Real.exp (-c * M) := by ring
      _ ≤ (P_coeff * C_w3 * C_f1 * (1 + M) ^ (pstar + 1)) * (ε ^ (4 + α + 1) + Real.exp (-c * M)) +
            ((3 * P_coeff * C_rem + C_comm * J_cut * 2 * C_rem) * (1 + M) ^ (pstar + 1)) *
              (ε ^ (4 + α + 1) + Real.exp (-c * M)) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hExpNonneg) h1)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hEpsNonneg) h2)
      _ = C_lin * (1 + M) ^ (pstar + 1) * (ε ^ (4 + α + 1) + Real.exp (-c * M)) := by
        rw [hC_lin_def]; ring
  exact (hSplitHB.congr hCongr).weaken hSumEq hSumEq

private theorem fixedForce_corr0_helper
    {α K M ε a pstar Pstar P_coeff rM C_corr0 R T_r e : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hK₀ : 0 ≤ K) (ha4 : 4 ≤ a) (hM1 : 1 ≤ M) (hM16 : 16 * a ≤ M)
    (hε : 0 < ε) (hrM : 0 ≤ rM) (hpstar : 0 ≤ pstar) (hPcoeff0 : 0 ≤ P_coeff)
    (hPstar_nonneg : 0 ≤ Pstar) (hPstar_le : Pstar ≤ P_coeff * (1 + M) ^ pstar)
    (hC_corr0_def : C_corr0 = 3 * P_coeff * (112 * bumpBound 4) + (K + 2) * (4 + 4 * a))
    (hR_band : R ∈ Icc (1 / 2) 2) (he_bound : |e| ≤ 2 * (K + 2)) (he_def : e = backgroundStrain R T_r)
    (hSubA_M : Icc (-a) a ⊆ Icc (-M) M)
    {b bSharp : ℝ → ℝ} (hR_def : R = b 0) (hbTop : ContDiff ℝ ∞ b)
    (hDeriv1 : ∀ z ∈ Icc (-M) M, |iteratedDeriv 1 b z| ≤ ε ^ (1 : ℝ))
    (hbSharp_def : bSharp = localizedRadius M b) (_hbSharpTop : ContDiff ℝ ∞ bSharp)
    {V : LineSupportedHolderProfile 2 (α / 2) (M + 1) → LineHolderProfile 1 (α / 2)}
    (hV_sol : ∀ w' : LineSupportedHolderProfile 2 (α / 2) (M + 1), ‖w'‖ ≤ rM / 4 →
      (∃ u p, IsRegularFixedForceSolution R T_r (fun z => R + w'.onReal z) u p) ∧
      (V w').onReal = graphOperator R T_r (fun z => R + w'.onReal z))
    (hV_an : AnalyticOnNhd ℝ V (Metric.closedBall 0 (rM / 4)))
    (hV_deriv : ∀ w' : LineSupportedHolderProfile 2 (α / 2) (M + 1), ‖w'‖ ≤ rM / 4 →
      ∀ m : ℕ, 1 ≤ m → m ≤ 7 + 2 →
      ∀ f : Fin m → LineSupportedHolderProfile 2 (α / 2) (M + 1),
        ‖iteratedFDeriv ℝ m V w' f‖ ≤ Pstar * ∏ i, ‖f i‖)
    {w : LineSupportedHolderProfile 2 (α / 2) (M + 1)}
    (hwNorm_rM : ‖w‖ ≤ rM / 4) (hwNorm : ‖w‖ ≤ 112 * bumpBound 4 * (1 + M) * ε)
    (hwEq : ∀ z, w.onReal z = bSharp z - R) :
    HolderBound (Icc (-a) a) (α / 2)
      (C_corr0 * (1 + M) ^ (pstar + 9) * ε) (C_corr0 * (1 + M) ^ (pstar + 9) * ε)
      (correctedGraphVelocity bSharp (fixedForceVelocity R T_r bSharp) e) := by
  have ha0 : 0 ≤ a := by linarith only [ha4]
  have hM₀ : 0 < M := by linarith only [hM1]
  have hσ₀ : 0 < α / 2 := by linarith only [hα]
  have hσ₁ : α / 2 < 1 := by linarith only [hα₁]
  have hPstar_pos : 0 ≤ P_coeff * (1 + M) ^ pstar :=
    mul_nonneg hPcoeff0 (Real.rpow_nonneg (by linarith only [hM1]) _)
  let uSharp := fixedForceVelocity R T_r bSharp
  let C_ball := Metric.closedBall (0 : LineSupportedHolderProfile 2 (α / 2) (M + 1)) (rM / 4)
  have h0NormLe : ‖(0 : LineSupportedHolderProfile 2 (α / 2) (M + 1))‖ ≤ rM / 4 := by
    rw [norm_zero]; exact div_nonneg hrM (by norm_num)
  have h0Mem : (0 : LineSupportedHolderProfile 2 (α / 2) (M + 1)) ∈ C_ball :=
    Metric.mem_closedBall_self (div_nonneg hrM (by norm_num))
  have hV0Ex : ∃ u p, IsRegularFixedForceSolution R T_r (fun _ => R) u p := by
    have h0 := (hV_sol 0 h0NormLe).1
    have hArg : (fun z : ℝ => R + (0 : LineSupportedHolderProfile 2 (α / 2) (M + 1)).onReal z) =
        fun _ => R := funext fun _ => by simp [LineSupportedHolderProfile.onReal]
    rw [hArg] at h0
    exact h0
  have hV0Eq : EqOn (V 0).onReal (reducedGraphVelocity (fun _ => R) (stretchGradient e)) (Icc (-a) a) := by
    intro z _
    rw [(hV_sol 0 h0NormLe).2]
    have hArg : (fun x : ℝ => R + (0 : LineSupportedHolderProfile 2 (α / 2) (M + 1)).onReal x) =
        fun _ => R := funext fun _ => by simp [LineSupportedHolderProfile.onReal]
    rw [hArg, he_def]
    exact graphOperator_const_eq (by linarith only [hR_band.1]) hV0Ex z
  have hVwEq : EqOn (V w).onReal (reducedGraphVelocity bSharp uSharp) (Icc (-a) a) := fun z _ => by
    rw [(hV_sol w hwNorm_rM).2]
    have hArg : (fun x : ℝ => R + w.onReal x) = bSharp := funext fun x => by rw [hwEq x]; ring
    rw [hArg]; rfl
  have hSubHB : HolderBound (Icc (-a) a) (α / 2) ((4 + 4 * a) * ε) ((4 + 4 * a) * ε)
      (fun z => bSharp z - R) := by
    have hEqB : EqOn (fun z => bSharp z - R) (fun z => b z - b 0) (Icc (-a) a) := fun z hz => by
      have hEqZ : bSharp z = b z := by
        rw [hbSharp_def]
        change b 0 + windowCutoff M z * (b z - b 0) = b z
        rw [windowCutoff_eq_one hM₀ ((abs_le.mpr hz).trans (by linarith only [ha4, hM16])), one_mul]
        ring
      have hR0 : R = b 0 := hR_def
      dsimp only
      rw [hEqZ, hR0]
    have hSupB : ∀ z ∈ Icc (-a) a, |b z - b 0| ≤ a * ε := fun z hz => by
      have hSlope : ∀ x ∈ Icc (-a) a, |deriv b x| ≤ ε := fun x hx => by
        simpa only [← iteratedDeriv_one, Real.rpow_one] using hDeriv1 x (hSubA_M hx)
      have hSubC := abs_sub_center_le_of_slope ha0 (fun x _ => hbTop.differentiable (by simp) x)
        hSlope hz
      exact hSubC.trans (by
        simpa only [mul_comm ε a] using mul_le_mul_of_nonneg_left (abs_le.mpr hz) hε.le)
    have hDerB : ∀ z ∈ Icc (-a) a, |deriv (fun x => b x - b 0) z| ≤ ε := fun z hz => by
      simpa only [deriv_sub_const, ← iteratedDeriv_one, Real.rpow_one] using hDeriv1 z (hSubA_M hz)
    have hHB0 := holderBound_Icc_of_deriv (σ := α / 2) (by linarith only [ha0]) hσ₀.le hσ₁.le
      (mul_nonneg ha0 hε.le) hε.le (fun z _ => (hbTop.differentiable (by simp) z).sub_const _) hSupB hDerB
    have hSub1 : a * ε ≤ (4 + 4 * a) * ε := by nlinarith only [ha4, hε.le]
    have hMax : max ε (2 * (a * ε)) ≤ (4 + 4 * a) * ε :=
      max_le (by nlinarith only [ha4, hε.le]) (by nlinarith only [ha4, hε.le])
    exact (hHB0.weaken hSub1 hMax).congr hEqB.symm
  have hDiffC : ∀ f ∈ C_ball, DifferentiableAt ℝ V f := fun f hf =>
    (hV_an f hf).differentiableAt
  have hFDerivC : ∀ f ∈ C_ball, ‖fderiv ℝ V f‖ ≤ Pstar := fun f hf => by
    refine (fderiv ℝ V f).opNorm_le_bound hPstar_nonneg fun g => ?_
    have h1 := hV_deriv f hf 1 le_rfl (by omega) (fun _ => g)
    rw [iteratedFDeriv_one_apply, Fin.prod_univ_one] at h1
    exact h1
  have hRaw := holder_correctedVelocity_of_firstDerivative (by linarith only [ha0] : -a ≤ a)
    hσ₀.le hσ₁.le (convex_closedBall _ _) h0Mem hwNorm_rM
    hDiffC hFDerivC hV0Eq hVwEq hSubHB
  have heHalf : |e / 2| ≤ K + 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [he_bound]
  have hPow1 : (1 + M) ^ (pstar + 1) ≤ (1 + M) ^ (pstar + 9) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hM1]) (by linarith only)
  have hPow0 : 1 ≤ (1 + M) ^ (pstar + 9) :=
    Real.one_le_rpow (by linarith only [hM1]) (by positivity)
  have h1M : (1 + M) ^ pstar * (1 + M) = (1 + M) ^ (pstar + 1) := by
    rw [Real.rpow_add (by linarith only [hM1] : 0 < 1 + M), Real.rpow_one]
  have hBound : 3 * (Pstar * ‖w‖) + |e / 2| * ((4 + 4 * a) * ε) ≤
      C_corr0 * (1 + M) ^ (pstar + 9) * ε := by
    have hB4 : 0 ≤ bumpBound 4 := (zero_le_one).trans (one_le_bumpBound 4)
    have hStep1 : 3 * (Pstar * ‖w‖) ≤ 3 * ((P_coeff * (1 + M) ^ pstar) * (112 * bumpBound 4 * (1 + M) * ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hPstar_le hwNorm (norm_nonneg _) hPstar_pos) (by norm_num)
    have hStep2 : |e / 2| * ((4 + 4 * a) * ε) ≤ (K + 2) * ((4 + 4 * a) * ε) :=
      mul_le_mul_of_nonneg_right heHalf (mul_nonneg (by linarith only [ha0]) hε.le)
    have h3Coeff : 0 ≤ 3 * P_coeff * (112 * bumpBound 4) :=
      mul_nonneg (mul_nonneg (by norm_num) hPcoeff0) (mul_nonneg (by norm_num) hB4)
    have hKCoeff : 0 ≤ (K + 2) * (4 + 4 * a) :=
      mul_nonneg (by linarith only [hK₀]) (by linarith only [ha0])
    calc
      3 * (Pstar * ‖w‖) + |e / 2| * ((4 + 4 * a) * ε) ≤
          3 * ((P_coeff * (1 + M) ^ pstar) * (112 * bumpBound 4 * (1 + M) * ε)) +
            (K + 2) * ((4 + 4 * a) * ε) := add_le_add hStep1 hStep2
      _ = 3 * P_coeff * (112 * bumpBound 4) * ((1 + M) ^ pstar * (1 + M)) * ε +
            (K + 2) * (4 + 4 * a) * 1 * ε := by ring
      _ ≤ 3 * P_coeff * (112 * bumpBound 4) * (1 + M) ^ (pstar + 9) * ε +
            (K + 2) * (4 + 4 * a) * (1 + M) ^ (pstar + 9) * ε :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [h1M]; exact hPow1) h3Coeff) hε.le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow0 hKCoeff) hε.le)
      _ = C_corr0 * (1 + M) ^ (pstar + 9) * ε := by rw [hC_corr0_def]; ring
  exact hRaw.weaken hBound hBound

private theorem fixedForce_corrP_helper
    {α K M ε a c cstar pstar Pstar P_coeff C_dir C_part_p C_corr0 C_corr Bh e : ℝ}
    {partCard8 : ℕ}
    (hα : 0 < α) (hα₁ : α < 1) (hK₀ : 0 ≤ K) (ha4 : 4 ≤ a) (hM1 : 1 ≤ M) (hM16 : 16 * a ≤ M)
    (hε : 0 < ε) (hEps1 : ε ≤ 1) (hc_cstar : c ≤ cstar / 8) (hpstar : 0 ≤ pstar)
    (hPcoeff0 : 0 ≤ P_coeff) (hPstar_nonneg : 0 ≤ Pstar) (hPstar_le : Pstar ≤ P_coeff * (1 + M) ^ pstar)
    (hBh1 : 1 ≤ Bh) (hCdir1 : 1 ≤ C_dir) (hC_corr0_pos : 0 ≤ C_corr0)
    (hPartCard8_def : partCard8 = ∑ q ∈ Finset.Icc 1 8, Fintype.card (OrderedFinpartition q))
    (hC_part_p_def : C_part_p = (partCard8 : ℝ) * (2 ^ (8 : ℕ) * (3 * P_coeff * C_dir ^ 8)))
    (hC_corr_def : C_corr = C_corr0 + C_part_p + (K + 2) * Bh)
    (he_bound : |e| ≤ 2 * (K + 2))
    (hSubA_M : Icc (-a) a ⊆ Icc (-M) M) (hSubA_M16 : Icc (-a) a ⊆ Icc (-(M / 16)) (M / 16))
    {b bSharp : ℝ → ℝ} {uSharp : Cartesian → Cartesian}
    (hbSharp_def : bSharp = localizedRadius M b) (hbSharpTop : ContDiff ℝ ∞ bSharp)
    {V : LineSupportedHolderProfile 2 (α / 2) (M + 1) → LineHolderProfile 1 (α / 2)}
    {orbit : ℝ → LineSupportedHolderProfile 2 (α / 2) (M + 1)}
    {w : LineSupportedHolderProfile 2 (α / 2) (M + 1)}
    (hOrb0 : orbit 0 = w) (hV_an_w : AnalyticAt ℝ V w)
    {p : ℕ} (hp1 : 1 ≤ p) (hp8 : p ≤ 8) (hOrbP : ContDiffAt ℝ p orbit 0)
    (hOrbGerm : ∀ z : ℝ, (fun a' => (LineHolderProfile.eval z) (V (orbit a'))) =ᶠ[𝓝 (0 : ℝ)]
      fun a' => reducedGraphVelocity bSharp uSharp (z + a'))
    (hV_op_norm : ∀ m : ℕ, 0 < m → m ≤ 9 → ‖iteratedFDeriv ℝ m V (orbit 0)‖ ≤ Pstar)
    (hEvalBound : ∀ v : LineHolderProfile 1 (α / 2),
      HolderBound (Icc (-a) a) (α / 2) (3 * ‖v‖) (3 * ‖v‖) (fun z => (LineHolderProfile.eval z) v))
    (hJets0 : ∀ j : ℕ, 0 < j → j ≤ 9 → ∀ z : ℝ,
      (iteratedDeriv j orbit 0).onReal z = iteratedDeriv j bSharp z)
    {scr : ℕ → LineSupportedHolderProfile 2 (α / 2) (M + 1)}
    (hScrSpec_eq : ∀ k : ℕ, 0 < k → k ≤ 8 →
      ∀ z : ℝ, (scr k).onReal z = screeningCutoff M z * iteratedDeriv k bSharp z)
    (hC_h1 : ∀ k : ℕ, 0 < k → k ≤ 8 → ‖scr k‖ ≤ C_dir * ε ^ min (k : ℝ) (4 + α))
    (hC_out : ∀ k : ℕ, 0 < k → k ≤ 8 → ‖iteratedDeriv k orbit 0 - scr k‖ ≤ C_dir)
    (hV_remote_M8 : ∀ m : ℕ, 0 < m → m ≤ 9 →
      ∀ f : Fin m → LineSupportedHolderProfile 2 (α / 2) (M + 1),
        (∃ i, EqOn (fun z => ((LineHolderProfile.eval (k := 2) (α := α / 2) z).comp
          (lineSupportedHolderSubmodule 2 (α / 2) (M + 1)).subtypeL) (f i))
          (fun _ => 0) (Icc (-(M / 8)) (M / 8))) →
        HolderBound (Icc (-(M / 16)) (M / 16)) (α / 2) (Pstar * Real.exp (-cstar * (M / 8)) * ∏ i, ‖f i‖)
          (Pstar * Real.exp (-cstar * (M / 8)) * ∏ i, ‖f i‖)
          (fun z => (LineHolderProfile.eval z) ((iteratedFDeriv ℝ m V (orbit 0)) f)))
    (hChartHighP : HolderBound (Icc (-M) M) (α / 2)
      (Bh * ε ^ min (p : ℝ) (4 + α)) (Bh * ε ^ min (p : ℝ) (4 + α)) (iteratedDeriv p b)) :
    HolderBound (Icc (-a) a) (α / 2)
      (C_corr * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)))
      (C_corr * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)))
      (iteratedDeriv p (correctedGraphVelocity bSharp uSharp e)) := by
  have hM₀ : 0 < M := by linarith only [hM1]
  have hSubA_M2 : Icc (-a) a ⊆ Ioo (-(M / 2)) (M / 2) := fun z hz =>
    ⟨by linarith only [hz.1, ha4, hM16], by linarith only [hz.2, ha4, hM16]⟩
  have hSubA_M82 : Icc (-a) a ⊆ Icc (-(M / 8 / 2)) (M / 8 / 2) :=
    hSubA_M16.trans fun z hz => ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  let evalSup (z : ℝ) : LineSupportedHolderProfile 2 (α / 2) (M + 1) →L[ℝ] ℝ :=
    (LineHolderProfile.eval (k := 2) (α := α / 2) z).comp
      (lineSupportedHolderSubmodule 2 (α / 2) (M + 1)).subtypeL
  have hbSharp_iter : EqOn (iteratedDeriv p bSharp) (iteratedDeriv p b) (Icc (-a) a) := fun z hz => by
    have hz2 : |z| < M / 2 := abs_lt.mpr (hSubA_M2 hz)
    have hEv : bSharp =ᶠ[𝓝 z] b := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz2] with y hy
      rw [hbSharp_def]
      simp only [localizedRadius, windowCutoff_eq_one hM₀ hy.le, one_mul, add_sub_cancel]
    exact hEv.iteratedDeriv_eq p
  have hbSharp_HB : HolderBound (Icc (-a) a) (α / 2)
      (Bh * ε ^ min (p : ℝ) (4 + α)) (Bh * ε ^ min (p : ℝ) (4 + α)) (iteratedDeriv p bSharp) :=
    (hChartHighP.mono hSubA_M).congr hbSharp_iter.symm
  have hTermHB (π : OrderedFinpartition p) :
      HolderBound (Icc (-a) a) (α / 2)
        (2 ^ (8 : ℕ) * (3 * P_coeff * C_dir ^ 8) * (1 + M) ^ (pstar + 9) *
          (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)))
        (2 ^ (8 : ℕ) * (3 * P_coeff * C_dir ^ 8) * (1 + M) ^ (pstar + 9) *
          (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)))
        (fun z => (LineHolderProfile.eval z)
          ((iteratedFDeriv ℝ π.length V (orbit 0)) fun i => iteratedDeriv (π.partSize i) orbit 0)) := by
    have hLen1 : 0 < π.length := π.length_pos hp1
    have hLenP : π.length ≤ p := π.length_le
    have hCut1 : ∀ i, ‖scr (π.partSize i)‖ ≤ C_dir * ε ^ min (π.partSize i : ℝ) (4 + α) := fun i =>
      hC_h1 _ (π.partSize_pos i) ((π.partSize_le i).trans hp8)
    have hOut : ∀ i, ‖iteratedDeriv (π.partSize i) orbit 0 - scr (π.partSize i)‖ ≤ C_dir := fun i =>
      hC_out _ (π.partSize_pos i) ((π.partSize_le i).trans hp8)
    have hOutZero : ∀ i, EqOn (fun z => evalSup z
        (iteratedDeriv (π.partSize i) orbit 0 - scr (π.partSize i))) (fun _ => 0) (Icc (-(M / 8)) (M / 8)) := by
      intro i z hz
      have hi1 : 0 < π.partSize i := π.partSize_pos i
      have hi8 : π.partSize i ≤ 8 := (π.partSize_le i).trans hp8
      change (iteratedDeriv (π.partSize i) orbit 0).onReal z - (scr (π.partSize i)).onReal z = 0
      rw [hJets0 _ hi1 (by omega) z, hScrSpec_eq _ hi1 hi8 z]
      have hCut : screeningCutoff M z = 1 :=
        windowCutoff_eq_one (by linarith only [hM₀]) ((abs_le.mpr hz).trans (by linarith only [hM₀]))
      rw [hCut, one_mul, sub_self]
    have hScrTerm := holder_screenedPartitionTerm (iteratedFDeriv ℝ π.length V (orbit 0))
      evalSup (LineHolderProfile.eval (k := 1) (α := α / 2))
      (fun i => scr (π.partSize i)) (fun i => iteratedDeriv (π.partSize i) orbit 0 - scr (π.partSize i))
      (fun i => π.partSize i) (I := Icc (-a) a) (σ := α / 2) (u := ε) (κ := 4 + α)
      (w := min (p : ℝ) (4 + α)) (A := 3) (C := C_dir) (P := Pstar) (c := cstar) (d := M / 8)
      hSubA_M82 hε hEps1 (by linarith only [hα]) (by norm_num) hCdir1
      (hV_op_norm π.length hLen1 (hLenP.trans (by omega))) hEvalBound
      (sum_min_partSize_ge (by linarith only [hα]) (by linarith only [hα₁]) π)
      hCut1 hOut hOutZero
      (fun f hf => (hV_remote_M8 π.length hLen1 (hLenP.trans (by omega)) f hf).mono
        fun z hz => ⟨by linarith only [hz.1], by linarith only [hz.2]⟩)
    have hEqTerm : EqOn (fun z => (LineHolderProfile.eval z)
        ((iteratedFDeriv ℝ π.length V (orbit 0))
          ((fun i => scr (π.partSize i)) + fun i => iteratedDeriv (π.partSize i) orbit 0 - scr (π.partSize i))))
        (fun z => (LineHolderProfile.eval z)
          ((iteratedFDeriv ℝ π.length V (orbit 0)) fun i => iteratedDeriv (π.partSize i) orbit 0)) (Icc (-a) a) := by
      intro z _
      dsimp only
      congr 2
      exact funext fun i => add_sub_cancel _ _
    have hExp8 : Real.exp (-cstar * (M / 8)) ≤ Real.exp (-c * M) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hc_cstar, hM₀]
    have h2m : (2 ^ π.length : ℝ) ≤ 2 ^ (8 : ℕ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (hLenP.trans hp8)
    have hCm : C_dir ^ π.length ≤ C_dir ^ 8 :=
      pow_le_pow_right₀ hCdir1 (hLenP.trans hp8)
    have hPow9 : (1 + M) ^ pstar ≤ (1 + M) ^ (pstar + 9) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hM1]) (by linarith only)
    have hBound : 2 ^ π.length * (3 * Pstar * C_dir ^ π.length *
        (ε ^ min (p : ℝ) (4 + α) + Real.exp (-cstar * (M / 8)))) ≤
        2 ^ (8 : ℕ) * (3 * P_coeff * C_dir ^ 8) * (1 + M) ^ (pstar + 9) *
          (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)) := by
      have hP0 : 0 ≤ Pstar := hPstar_nonneg
      calc
        _ ≤ 2 ^ (8 : ℕ) * (3 * (P_coeff * (1 + M) ^ pstar) * C_dir ^ 8 *
            (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M))) := by gcongr
        _ ≤ 2 ^ (8 : ℕ) * (3 * (P_coeff * (1 + M) ^ (pstar + 9)) * C_dir ^ 8 *
            (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M))) := by gcongr
        _ = _ := by ring
    exact (hScrTerm.congr hEqTerm).weaken hBound hBound
  have hSumPart := holderBound_finset_sum (Finset.univ : Finset (OrderedFinpartition p))
    (fun π _ => hTermHB π)
  have hCardNat : (Finset.univ : Finset (OrderedFinpartition p)).card ≤
      ∑ q ∈ Finset.Icc 1 8, Fintype.card (OrderedFinpartition q) := by
    rw [Finset.card_univ]
    exact Finset.single_le_sum (f := fun q => Fintype.card (OrderedFinpartition q))
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hp1, hp8⟩)
  have hCardLe : ((Finset.univ : Finset (OrderedFinpartition p)).card : ℝ) ≤ partCard8 := by
    rw [hPartCard8_def]
    exact_mod_cast hCardNat
  have hSumPart' : HolderBound (Icc (-a) a) (α / 2)
      (C_part_p * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)))
      (C_part_p * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)))
      (fun z => ∑ π : OrderedFinpartition p, (LineHolderProfile.eval z)
        ((iteratedFDeriv ℝ π.length V (orbit 0)) fun i => iteratedDeriv (π.partSize i) orbit 0)) := by
    have hSumBound : (∑ _π : OrderedFinpartition p,
        2 ^ (8 : ℕ) * (3 * P_coeff * C_dir ^ 8) * (1 + M) ^ (pstar + 9) *
          (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M))) ≤
        C_part_p * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (partCard8 : ℝ) * (2 ^ (8 : ℕ) * (3 * P_coeff * C_dir ^ 8) * (1 + M) ^ (pstar + 9) *
            (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M))) := by gcongr
        _ = _ := by rw [hC_part_p_def]; ring
    exact hSumPart.weaken hSumBound hSumBound
  have hPartVel := holder_correctedVelocity_of_partitionSum (j := p) (M := M) (e := e)
    (σ := α / 2) (I := Icc (-a) a) (b := b) (uSharp := uSharp) (shape := V) (orbit := orbit)
    (LineHolderProfile.eval (k := 1) (α := α / 2))
    (by rw [hOrb0]; exact hV_an_w.contDiffAt.of_le (coe_nat_le_infty p)) hOrbP
    (by simpa only [← hbSharp_def] using hOrbGerm)
    (fun _ _ => by rw [← hbSharp_def]; exact (ContDiff.contDiffAt hbSharpTop).of_le (coe_nat_le_infty p))
    hSumPart' (by simpa only [← hbSharp_def] using hbSharp_HB)
  have heHalf : |e / 2| ≤ K + 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [he_bound]
  have h1Pow : 1 ≤ (1 + M) ^ (pstar + 9) := Real.one_le_rpow (by linarith only [hM1]) (by positivity)
  have hBh0 : 0 ≤ Bh := by linarith only [hBh1]
  have hCdir0 : 0 ≤ C_dir := by linarith only [hCdir1]
  have hC_part_p_pos : 0 ≤ C_part_p := by
    rw [hC_part_p_def]
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg zero_le_two 8)
        (mul_nonneg (mul_nonneg (by norm_num) hPcoeff0) (pow_nonneg hCdir0 8)))
  have hBound : C_part_p * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)) +
      |e / 2| * (Bh * ε ^ min (p : ℝ) (4 + α)) ≤
      C_corr * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)) := by
    have hTerm2 : |e / 2| * (Bh * ε ^ min (p : ℝ) (4 + α)) ≤
        (K + 2) * Bh * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)) := by
      have hEpsAdd : ε ^ min (p : ℝ) (4 + α) ≤ ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M) :=
        le_add_of_nonneg_right (Real.exp_pos _).le
      have hKBh0 : 0 ≤ (K + 2) * Bh := mul_nonneg (by linarith only [hK₀]) hBh0
      calc
        |e / 2| * (Bh * ε ^ min (p : ℝ) (4 + α)) ≤
            (K + 2) * (Bh * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M))) := by
          exact mul_le_mul heHalf (mul_le_mul_of_nonneg_left hEpsAdd hBh0)
            (mul_nonneg hBh0 (Real.rpow_nonneg hε.le _)) (by linarith only [hK₀])
        _ = (K + 2) * Bh * 1 * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)) := by ring
        _ ≤ (K + 2) * Bh * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1Pow hKBh0)
            (add_nonneg (Real.rpow_nonneg hε.le _) (Real.exp_pos _).le)
    have hPosC0 : 0 ≤ C_corr0 * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)) :=
      mul_nonneg (mul_nonneg hC_corr0_pos (Real.rpow_nonneg (by linarith only [hM1]) _))
        (add_nonneg (Real.rpow_nonneg hε.le _) (Real.exp_pos _).le)
    calc
      _ ≤ C_part_p * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)) +
          (K + 2) * Bh * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)) :=
        add_le_add le_rfl hTerm2
      _ ≤ C_corr0 * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)) +
          (C_part_p * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M)) +
            (K + 2) * Bh * (1 + M) ^ (pstar + 9) * (ε ^ min (p : ℝ) (4 + α) + Real.exp (-c * M))) :=
        le_add_of_nonneg_left hPosC0
      _ = _ := by rw [hC_corr_def]; ring
  rw [hbSharp_def]
  exact hPartVel.weaken hBound hBound

private theorem fixedForce_shapeRem_helper
    {α M ε a c cstar pstar Pstar P_coeff C_dir C_chain : ℝ} {parts9Card : ℕ}
    (hα : 0 < α) (hα₁ : α < 1) (_ha4 : 4 ≤ a) (hM1 : 1 ≤ M) (_hM16 : 16 * a ≤ M)
    (hε : 0 < ε) (hEps1 : ε ≤ 1) (hc_cstar : c ≤ cstar / 8) (_hpstar : 0 ≤ pstar)
    (hPcoeff0 : 0 ≤ P_coeff) (hPstar_le : Pstar ≤ P_coeff * (1 + M) ^ pstar)
    (hCdir1 : 1 ≤ C_dir)
    (hParts9Card : parts9Card = (Finset.univ.erase (singleBlock 9 (by decide : 0 < 9))).card)
    (hC_chain_def : C_chain = (parts9Card : ℝ) * (2 ^ (9 : ℕ) * (3 * P_coeff * C_dir ^ 9)))
    (hSubA_M16 : Icc (-a) a ⊆ Icc (-(M / 16)) (M / 16))
    {bSharp : ℝ → ℝ}
    {V : LineSupportedHolderProfile 2 (α / 2) (M + 1) → LineHolderProfile 1 (α / 2)}
    {orbit : ℝ → LineSupportedHolderProfile 2 (α / 2) (M + 1)}
    (hV_op_norm : ∀ m : ℕ, 0 < m → m ≤ 9 → ‖iteratedFDeriv ℝ m V (orbit 0)‖ ≤ Pstar)
    (hEvalBound : ∀ v : LineHolderProfile 1 (α / 2),
      HolderBound (Icc (-a) a) (α / 2) (3 * ‖v‖) (3 * ‖v‖) (fun z => (LineHolderProfile.eval z) v))
    (hJets0 : ∀ j : ℕ, 0 < j → j ≤ 9 → ∀ z : ℝ,
      (iteratedDeriv j orbit 0).onReal z = iteratedDeriv j bSharp z)
    {scr : ℕ → LineSupportedHolderProfile 2 (α / 2) (M + 1)}
    (hScrSpec_eq : ∀ k : ℕ, 0 < k → k ≤ 8 →
      ∀ z : ℝ, (scr k).onReal z = screeningCutoff M z * iteratedDeriv k bSharp z)
    (hC_h1 : ∀ k : ℕ, 0 < k → k ≤ 8 → ‖scr k‖ ≤ C_dir * ε ^ min (k : ℝ) (4 + α))
    (hC_out : ∀ k : ℕ, 0 < k → k ≤ 8 → ‖iteratedDeriv k orbit 0 - scr k‖ ≤ C_dir)
    (hV_remote_M8 : ∀ m : ℕ, 0 < m → m ≤ 9 →
      ∀ f : Fin m → LineSupportedHolderProfile 2 (α / 2) (M + 1),
        (∃ i, EqOn (fun z => ((LineHolderProfile.eval (k := 2) (α := α / 2) z).comp
          (lineSupportedHolderSubmodule 2 (α / 2) (M + 1)).subtypeL) (f i))
          (fun _ => 0) (Icc (-(M / 8)) (M / 8))) →
        HolderBound (Icc (-(M / 16)) (M / 16)) (α / 2) (Pstar * Real.exp (-cstar * (M / 8)) * ∏ i, ‖f i‖)
          (Pstar * Real.exp (-cstar * (M / 8)) * ∏ i, ‖f i‖)
          (fun z => (LineHolderProfile.eval z) ((iteratedFDeriv ℝ m V (orbit 0)) f))) :
    HolderBound (Icc (-a) a) (α / 2)
      (C_chain * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (C_chain * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (fun z => (chainRemainder (by decide : 0 < 9) V orbit 0).onReal z) := by
  have hM₀ : 0 < M := by linarith only [hM1]
  have hCdir0 : 0 ≤ C_dir := by linarith only [hCdir1]
  let evalSup (z : ℝ) : LineSupportedHolderProfile 2 (α / 2) (M + 1) →L[ℝ] ℝ :=
    (LineHolderProfile.eval (k := 2) (α := α / 2) z).comp
      (lineSupportedHolderSubmodule 2 (α / 2) (M + 1)).subtypeL
  have hCut1 : ∀ z ∈ Icc (-(M / 8)) (M / 8), screeningCutoff M z = 1 := fun z hz => by
    change windowCutoff (M / 4) z = 1
    exact windowCutoff_eq_one (by linarith only [hM₀]) ((abs_le.mpr hz).trans (by linarith only [hM₀]))
  have hChainRaw := holder_orderNine_chainRemainder evalSup
    (LineHolderProfile.eval (k := 1) (α := α / 2)) scr (screeningCutoff M)
    (I := Icc (-a) a) (σ := α / 2) (u := ε) (κ := 4 + α) (A := 3) (C := C_dir)
    (P := Pstar) (c := cstar) (M := M)
    hSubA_M16 hε hEps1 (by linarith only [hα]) (by linarith only [hα₁]) (by norm_num) hCdir1
    hV_op_norm hEvalBound hCut1
    (fun k hk1 hk8 z => by
      change (scr k).onReal z = screeningCutoff M z * (iteratedDeriv k orbit 0).onReal z
      rw [hScrSpec_eq k hk1 hk8 z, hJets0 k hk1 (by omega) z])
    hC_h1 hC_out hV_remote_M8
  have hExp8 : Real.exp (-cstar * (M / 8)) ≤ Real.exp (-c * M) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hc_cstar, hM₀]
  have hPow9 : (1 + M) ^ pstar ≤ (1 + M) ^ (pstar + 9) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hM1]) (by linarith only)
  have hBound : ↑(Finset.univ.erase (singleBlock 9 (by decide : 0 < 9))).card *
      (2 ^ 9 * (3 * Pstar * C_dir ^ 9 * (ε ^ (4 + α + 1) + Real.exp (-cstar * (M / 8))))) ≤
      C_chain * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M)) := by
    rw [← hParts9Card]
    have hNonneg : 0 ≤ (parts9Card : ℝ) * 2 ^ 9 * 3 * C_dir ^ 9 :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (by norm_num)) (pow_nonneg hCdir0 9)
    have hInner1 : Pstar * (ε ^ (4 + α + 1) + Real.exp (-cstar * (M / 8))) ≤
        P_coeff * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M)) :=
      mul_le_mul (hPstar_le.trans (mul_le_mul_of_nonneg_left hPow9 hPcoeff0))
        (add_le_add le_rfl hExp8) (add_nonneg (Real.rpow_nonneg hε.le _) (Real.exp_pos _).le)
        (mul_nonneg hPcoeff0 (Real.rpow_nonneg (by linarith only [hM1]) _))
    calc
      ↑parts9Card * (2 ^ 9 * (3 * Pstar * C_dir ^ 9 * (ε ^ (4 + α + 1) + Real.exp (-cstar * (M / 8))))) =
          ((parts9Card : ℝ) * 2 ^ 9 * 3 * C_dir ^ 9) * (Pstar * (ε ^ (4 + α + 1) + Real.exp (-cstar * (M / 8)))) := by
        ring
      _ ≤ ((parts9Card : ℝ) * 2 ^ 9 * 3 * C_dir ^ 9) *
            (P_coeff * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M))) :=
        mul_le_mul_of_nonneg_left hInner1 hNonneg
      _ = C_chain * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M)) := by
        rw [hC_chain_def]; ring
  exact hChainRaw.weaken hBound hBound

private theorem fixedForce_rem_helper
    {L α A K KE BD M₂ T t₀ z₀ M r a c pstar Bh Lb θ δ₀_C6 C_C6 C_C6_tot ε : ℝ}
    {F : WindowFamily L α A K KE BD M₂} {Z : ℝ → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (ha4 : 4 ≤ a) (hM1 : 1 ≤ M) (hM16 : 16 * a ≤ M)
    (hKE : 1 ≤ KE) (hBh1 : 1 ≤ Bh) (hpstar : 0 ≤ pstar) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε : 0 < ε) (hEps1 : ε ≤ 1) (hEps_def : ε = F.u t₀ z₀)
    (hLb_def : Lb = Bh + 4)
    (hC_C6_tot_pos : 0 ≤ C_C6_tot) (hCC6_le : C_C6 * (1 + K) ≤ C_C6_tot)
    (hc_c6 : c ≤ 1 / 48 * Real.log (1 / θ))
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M)
    (hr : r ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀))
    (hC6Small : ε * M ≤ δ₀_C6)
    (hbTop : ContDiff ℝ ∞ (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r))
    (hBandWin : ∀ z ∈ Icc (-M) M, windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r z ∈ Icc (1 / 2 : ℝ) 2)
    (hChartHigh_1 : ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      HolderBound (Icc (-M) M) (α / 2) Bh Bh
        (iteratedDeriv j (windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r)))
    (hSliceC6 : ∀ (L' α' tb' : ℝ) (h' : ℝ → HolderProfile L' 10 α')
      (vel' : ℝ → Velocity L') (pres' : ℝ → Pressure L'),
      0 < α' → α' < 1 → StokesEvolution L' α' tb' h' vel' pres' →
      ∀ (Z' : ℝ → ℝ) (t₀' z₀' ε' K' KE' M' : ℝ),
        CentreWindow tb' h' vel' pres' Z' t₀' z₀' ε' K' KE' M' →
        20 < M' → ε' * M' ≤ δ₀_C6 → α / 2 ≤ α' →
        ∀ s ∈ normalizedTimes t₀' (graphLift h' t₀' z₀'),
        ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ M' / 4 - 5 →
        HolderNormLe (Icc (-ρ' - 4) (ρ' + 4)) (9 + 1) (α / 2) Lb
          (AppC.Lemma06Statement.windowRadius h' Z' t₀' z₀' s) →
        let Q := C_C6 * (1 + K') * (1 + KE') * M' ^ (7 / 2 : ℝ) *
          Real.exp (-(1 / 48 * Real.log (1 / θ)) * M') * ε'
        HolderNormLe (Icc (-ρ') ρ') 9 (α / 2) Q
          (AppC.Lemma06Statement.remainder h' vel' pres' Z' M' t₀' z₀' s) ∧
          HolderNormLe (Icc (-ρ') ρ') 9 (α / 2) Q
            (AppC.WindowSetting.sectionMean (AppC.Lemma06Statement.windowRadius h' Z' t₀' z₀' s)
              (AppC.Lemma06Statement.velocityDifference h' vel' pres' Z' M' t₀' z₀' s))) :
    (∀ ζ, |ζ| ≤ a →
      ContDiffAt ℝ (9 : ℕ∞ω) (AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ r) ζ) ∧
    HolderBound (Icc (-a) a) (α / 2)
      (C_C6_tot * (1 + KE) * (1 + M) ^ (pstar + 9) * Real.exp (-c * M))
      (C_C6_tot * (1 + KE) * (1 + M) ^ (pstar + 9) * Real.exp (-c * M))
      (iteratedDeriv 9 (AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ r)) := by
  let b := windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) r
  let rem := AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ r
  have hM₀ : 0 < M := by linarith only [hM1]
  have hM20 : 20 < M := by linarith only [ha4, hM16]
  have hWinCentre : CentreWindow F.tb F.h F.velocity F.pressure Z t₀ z₀ ε K KE M := {
    centre_time := ⟨ht₀.1, ht₀.2.trans hT.2⟩
    scale_pos := by rw [hEps_def]; exact win.scale_pos
    energy_nonneg := by linarith only [hKE]
    center := win.center
    trajectory := win.trajectory
    radius_band := by simpa only [← hEps_def] using win.radius_band
    derivatives := by simpa only [← hEps_def] using win.derivatives
    fourth_modulus := by simpa only [← hEps_def] using win.fourth_modulus
    tension_measurable := win.tension_measurable
    tension_bound := win.tension_bound
    strain := by simpa only [← hEps_def] using win.strain }
  have hStokes : StokesEvolution L α F.tb F.h F.velocity F.pressure := {
    period_pos := F.period_pos
    end_nonneg := F.end_nonneg
    graph_continuous := F.graph_continuous
    graph_positive := F.graph_positive
    smooth_positive_time := F.smooth_positive_time
    stokes := F.stokes
    kinematic := F.kinematic }
  have hWinChart_Holder : HolderNormLe (Icc (-(a + 1) - 4) (a + 1 + 4)) (9 + 1) (α / 2) Lb
      (windowRadius F.h Z t₀ z₀ r) := by
    change HolderNormLe (Icc (-(a + 1) - 4) (a + 1 + 4)) (9 + 1) (α / 2) Lb b
    have hSubCol : Icc (-(a + 1) - 4) (a + 1 + 4) ⊆ Icc (-M) M := fun z hz =>
      ⟨by linarith only [hz.1, ha4, hM16], by linarith only [hz.2, ha4, hM16]⟩
    have hbCol : ContDiff ℝ 10 b := hbTop.of_le (by simp)
    have hUniqueCol : UniqueDiffOn ℝ (Icc (-(a + 1) - 4) (a + 1 + 4)) :=
      uniqueDiffOn_Icc (by linarith only [ha4])
    have hJetCol (j : ℕ) (hj10 : j ≤ 10) (x : ℝ) (hx : x ∈ Icc (-(a + 1) - 4) (a + 1 + 4)) :
        |iteratedDerivWithin j b (Icc (-(a + 1) - 4) (a + 1 + 4)) x| ≤ Lb := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hUniqueCol ((hbCol.contDiffAt).of_le (by exact_mod_cast hj10)) hx]
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
      · rw [iteratedDeriv_zero]
        have hB := hBandWin x (hSubCol hx)
        exact (abs_le.mpr ⟨by linarith only [hB.1], hB.2⟩).trans (by rw [hLb_def]; linarith only [hBh1])
      · have hB := (hChartHigh_1 j hj1 hj10).abs_le x (hSubCol hx)
        exact hB.trans (by rw [hLb_def]; linarith only)
    refine ⟨hbCol.contDiffOn, hJetCol, fun x hx y hy => ?_⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv hUniqueCol ((hbCol.contDiffAt).of_le (by simp)) hx,
      iteratedDerivWithin_eq_iteratedDeriv hUniqueCol ((hbCol.contDiffAt).of_le (by simp)) hy]
    have hSub10 := (hChartHigh_1 10 (by decide) le_rfl).abs_sub_le y (hSubCol hy) x (hSubCol hx)
    exact hSub10.trans (mul_le_mul_of_nonneg_right (by rw [hLb_def]; linarith only)
      (Real.rpow_nonneg (abs_nonneg _) _))
  obtain ⟨hC6_rem, _⟩ := hSliceC6 L α F.tb F.h F.velocity F.pressure hα hα₁ hStokes
    Z t₀ z₀ ε K KE M hWinCentre hM20 hC6Small (by linarith only [hα] : α / 2 ≤ α) r hr (a + 1)
    (by linarith only [ha4]) (by linarith only [ha4, hM16]) hWinChart_Holder
  have hRemContA : ∀ ζ, |ζ| ≤ a → ContDiffAt ℝ (9 : ℕ∞ω) rem ζ := fun ζ hζ =>
    hC6_rem.1.contDiffAt (Icc_mem_nhds (by linarith only [(abs_le.mp hζ).1])
      (by linarith only [(abs_le.mp hζ).2]))
  refine ⟨hRemContA, ?_⟩
  let Q6 := C_C6 * (1 + K) * (1 + KE) * M ^ (7 / 2 : ℝ) *
    Real.exp (-(1 / 48 * Real.log (1 / θ)) * M) * ε
  have hQ6_pos : 0 ≤ Q6 := by
    dsimp only [Q6]
    have hC_C6_0 : 0 ≤ C_C6 * (1 + K) := by
      have hK₀ : 0 ≤ K := (abs_nonneg _).trans (win.tension_bound r hr)
      have := hC6_rem.2.1 0 (by decide) 0 ⟨by linarith only [ha4], by linarith only [ha4]⟩
      have hBnd := (abs_nonneg _).trans this
      by_contra hNeg
      push Not at hNeg
      have hKE0 : 0 < 1 + KE := by linarith only [hKE]
      have hNegProd : C_C6 * (1 + K) * (1 + KE) * M ^ (7 / 2 : ℝ) *
          Real.exp (-(1 / 48 * Real.log (1 / θ)) * M) * ε < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos hNeg hKE0) (Real.rpow_pos_of_pos hM₀ _)) (Real.exp_pos _)) hε
      linarith only [hBnd, hNegProd]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_C6_0 (by linarith only [hKE]))
      (Real.rpow_nonneg hM₀.le _)) (Real.exp_pos _).le) hε.le
  have hUnique6 : UniqueDiffOn ℝ (Icc (-(a + 1)) (a + 1)) := uniqueDiffOn_Icc (by linarith only [ha4])
  have hWithinEq (z : ℝ) (hz : z ∈ Icc (-a) a) :
      iteratedDerivWithin 9 rem (Icc (-(a + 1)) (a + 1)) z = iteratedDeriv 9 rem z :=
    iteratedDerivWithin_eq_iteratedDeriv hUnique6 (hRemContA z (abs_le.mpr hz))
      ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hRaw6 : HolderBound (Icc (-a) a) (α / 2) Q6 Q6 (iteratedDeriv 9 rem) := by
    refine ⟨hQ6_pos, hQ6_pos, fun x hx => ?_, fun x hx y hy => ?_⟩
    · rw [← hWithinEq x hx]
      exact hC6_rem.2.1 9 le_rfl x ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    · rw [← hWithinEq x hx, ← hWithinEq y hy]
      exact hC6_rem.2.2 y ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
        x ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hLog0 : 0 ≤ Real.log (1 / θ) := by
    rw [one_div, Real.log_inv, neg_nonneg]; exact (Real.log_neg hθ0 hθ1).le
  have hExpC6 : Real.exp (-(1 / 48 * Real.log (1 / θ)) * M) ≤ Real.exp (-c * M) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hc_c6, hM₀, hLog0]
  have hPowM : M ^ (7 / 2 : ℝ) ≤ (1 + M) ^ (pstar + 9) :=
    (Real.rpow_le_rpow hM₀.le (by linarith only : M ≤ 1 + M) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hM1]) (by linarith only [hpstar]))
  have hQ6Le : Q6 ≤ C_C6_tot * (1 + KE) * (1 + M) ^ (pstar + 9) * Real.exp (-c * M) := by
    have hKE0 : 0 ≤ 1 + KE := by linarith only [hKE]
    have hPowM0 : 0 ≤ (1 + M) ^ (pstar + 9) := Real.rpow_nonneg (by linarith only [hM1]) _
    calc
      Q6 = (C_C6 * (1 + K)) * (1 + KE) * M ^ (7 / 2 : ℝ) *
          Real.exp (-(1 / 48 * Real.log (1 / θ)) * M) * ε := rfl
      _ ≤ C_C6_tot * (1 + KE) * (1 + M) ^ (pstar + 9) * Real.exp (-c * M) * 1 :=
        mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hCC6_le hKE0)
          hPowM (Real.rpow_nonneg hM₀.le _) (mul_nonneg hC_C6_tot_pos hKE0))
          hExpC6 (Real.exp_pos _).le (mul_nonneg (mul_nonneg hC_C6_tot_pos hKE0) hPowM0))
          hEps1 hε.le (mul_nonneg (mul_nonneg (mul_nonneg hC_C6_tot_pos hKE0) hPowM0) (Real.exp_pos _).le)
      _ = C_C6_tot * (1 + KE) * (1 + M) ^ (pstar + 9) * Real.exp (-c * M) := by ring
  exact hRaw6.weaken hQ6Le hQ6Le

private theorem fixedForce_assemble_helper
    {α M ε a c pstar p_exp KE Bh C_inv C_corr0 C_corr C_lin C_chain C_C6_tot D_forcing e : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (ha0 : 0 ≤ a) (hM1 : 1 ≤ M) (hε : 0 < ε) (hEps1 : ε ≤ 1)
    (hKE : 1 ≤ KE) (hpstar : 0 ≤ pstar) (hC_C6_tot_pos : 0 ≤ C_C6_tot)
    (hp_exp_ge : 3 * (pstar + 9) ≤ p_exp)
    (hD_forcing_def : D_forcing = centralForcingConstant a (α / 2) C_C6_tot * (1 + KE))
    (hc_central_pos : 0 ≤ centralForcingConstant a (α / 2) C_C6_tot)
    (hC_corr_le : C_corr ≤ C_C6_tot) (hC_corr0_le : C_corr0 ≤ C_C6_tot)
    (hC_inv_le : C_inv ≤ C_C6_tot) (hBh_le : Bh ≤ C_C6_tot)
    (hC_lin_le : C_lin ≤ C_C6_tot) (hC_chain_le : C_chain ≤ C_C6_tot)
    {bSharp linearized frozen shapeRem rem : ℝ → ℝ} {uSharp : Cartesian → Cartesian}
    (hIntFlow : ∀ x ∈ (univ : Set ℝ), IntervalIntegrable (frameIntegrand bSharp uSharp e) volume 0 x)
    (hContFlow : ContinuousOn (frameIntegrand bSharp uSharp e) univ)
    (hSmoothVel : ContDiffOn ℝ 8 (correctedGraphVelocity bSharp uSharp e) univ)
    (hbSharpInvC : ContDiffOn ℝ 8 (fun x => (bSharp x)⁻¹) univ)
    (hbSharpBase : HolderBound (Icc (-a) a) (α / 2) 4 4 bSharp)
    (hbLower : ∀ z ∈ Icc (-a) a, (1 / 2 : ℝ) ≤ bSharp z)
    (hCorr0HB : HolderBound (Icc (-a) a) (α / 2)
      (C_corr0 * (1 + M) ^ (pstar + 9) * ε) (C_corr0 * (1 + M) ^ (pstar + 9) * ε)
      (correctedGraphVelocity bSharp uSharp e))
    (hCorrPHB : ∀ p : ℕ, p ≤ 8 →
      HolderBound (Icc (-a) a) (α / 2)
        (C_corr * (1 + M) ^ (pstar + 9) * (ε ^ max 1 (min (p : ℝ) (4 + α)) + Real.exp (-c * M)))
        (C_corr * (1 + M) ^ (pstar + 9) * (ε ^ max 1 (min (p : ℝ) (4 + α)) + Real.exp (-c * M)))
        (iteratedDeriv p (correctedGraphVelocity bSharp uSharp e)))
    (hbSharpInvHB : ∀ q : ℕ, q ≤ 8 →
      HolderBound (Icc (-a) a) (α / 2) (C_inv * ε ^ min (q : ℝ) (4 + α))
        (C_inv * ε ^ min (q : ℝ) (4 + α)) (iteratedDeriv q fun x => (bSharp x)⁻¹))
    (hbSharpDerivHB : ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      HolderBound (Icc (-a) a) (α / 2) (Bh * ε ^ min (j : ℝ) (4 + α))
        (Bh * ε ^ min (j : ℝ) (4 + α)) (iteratedDeriv j bSharp))
    (hLinDefectHB : HolderBound (Icc (-a) a) (α / 2)
      (C_lin * (1 + M) ^ (pstar + 1) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (C_lin * (1 + M) ^ (pstar + 1) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (fun z => linearized z - frozen z))
    (hShapeRemHB : HolderBound (Icc (-a) a) (α / 2)
      (C_chain * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (C_chain * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M))) shapeRem)
    (hRemHB : HolderBound (Icc (-a) a) (α / 2)
      (C_C6_tot * (1 + KE) * (1 + M) ^ (pstar + 9) * Real.exp (-c * M))
      (C_C6_tot * (1 + KE) * (1 + M) ^ (pstar + 9) * Real.exp (-c * M))
      (iteratedDeriv 9 rem)) :
    HolderBound (Icc (-a) a) (α / 2)
      (D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (orderNineForcing bSharp uSharp e linearized frozen shapeRem rem) := by
  have hσ₀ : 0 < α / 2 := by linarith only [hα]
  have hσ₁ : α / 2 ≤ 1 := by linarith only [hα₁]
  have hPowM0 : 0 ≤ (1 + M) ^ (pstar + 9) := Real.rpow_nonneg (by linarith only [hM1]) _
  have hEpsExp0 : 0 ≤ ε ^ (4 + α + 1) + Real.exp (-c * M) :=
    add_nonneg (Real.rpow_nonneg hε.le _) (Real.exp_pos _).le
  have hCorrWeaken (p : ℕ) (hp : p ≤ 8) :
      HolderBound (Icc (-a) a) (α / 2)
        (C_C6_tot * (1 + M) ^ (pstar + 9) * (ε ^ max 1 (min (p : ℝ) (4 + α)) + Real.exp (-c * M)))
        (C_C6_tot * (1 + M) ^ (pstar + 9) * (ε ^ max 1 (min (p : ℝ) (4 + α)) + Real.exp (-c * M)))
        (iteratedDeriv p (correctedGraphVelocity bSharp uSharp e)) := by
    have hBnd : C_corr * (1 + M) ^ (pstar + 9) * (ε ^ max 1 (min (p : ℝ) (4 + α)) + Real.exp (-c * M)) ≤
        C_C6_tot * (1 + M) ^ (pstar + 9) * (ε ^ max 1 (min (p : ℝ) (4 + α)) + Real.exp (-c * M)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_corr_le hPowM0)
        (add_nonneg (Real.rpow_nonneg hε.le _) (Real.exp_pos _).le)
    exact (hCorrPHB p hp).weaken hBnd hBnd
  have hCorr0Weaken : HolderBound (Icc (-a) a) (α / 2)
      (C_C6_tot * (1 + M) ^ (pstar + 9) * ε) (C_C6_tot * (1 + M) ^ (pstar + 9) * ε)
      (correctedGraphVelocity bSharp uSharp e) := by
    have hBnd : C_corr0 * (1 + M) ^ (pstar + 9) * ε ≤ C_C6_tot * (1 + M) ^ (pstar + 9) * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_corr0_le hPowM0) hε.le
    exact hCorr0HB.weaken hBnd hBnd
  have hInvWeaken (q : ℕ) (hq : q ≤ 8) :
      HolderBound (Icc (-a) a) (α / 2) (C_C6_tot * ε ^ min (q : ℝ) (4 + α))
        (C_C6_tot * ε ^ min (q : ℝ) (4 + α)) (iteratedDeriv q fun x => (bSharp x)⁻¹) := by
    have hBnd := mul_le_mul_of_nonneg_right hC_inv_le (Real.rpow_nonneg hε.le (min (q : ℝ) (4 + α)))
    exact (hbSharpInvHB q hq).weaken hBnd hBnd
  have hDerivWeaken (r_ord : ℕ) (hr1 : 1 ≤ r_ord) (hr9 : r_ord ≤ 9) :
      HolderBound (Icc (-a) a) (α / 2) (C_C6_tot * ε ^ min (r_ord : ℝ) (4 + α))
        (C_C6_tot * ε ^ min (r_ord : ℝ) (4 + α)) (iteratedDeriv r_ord bSharp) := by
    have hBnd := mul_le_mul_of_nonneg_right hBh_le (Real.rpow_nonneg hε.le (min (r_ord : ℝ) (4 + α)))
    exact (hbSharpDerivHB r_ord hr1 (by omega)).weaken hBnd hBnd
  have hDeriv10Weaken : HolderBound (Icc (-a) a) (α / 2) (C_C6_tot * ε ^ (4 + α))
      (C_C6_tot * ε ^ (4 + α)) (iteratedDeriv 10 bSharp) := by
    have hMin10 : min ((10 : ℕ) : ℝ) (4 + α) = 4 + α := min_eq_right (by norm_num; linarith only [hα₁])
    have h10 := hbSharpDerivHB 10 (by decide) le_rfl
    rw [hMin10] at h10
    have hBnd := mul_le_mul_of_nonneg_right hBh_le (Real.rpow_nonneg hε.le (4 + α))
    exact h10.weaken hBnd hBnd
  have hLinWeaken : HolderBound (Icc (-a) a) (α / 2)
      (C_C6_tot * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (C_C6_tot * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (fun z => linearized z - frozen z) := by
    have hPow : (1 + M) ^ (pstar + 1) ≤ (1 + M) ^ (pstar + 9) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hM1]) (by linarith only)
    have hBnd : C_lin * (1 + M) ^ (pstar + 1) * (ε ^ (4 + α + 1) + Real.exp (-c * M)) ≤
        C_C6_tot * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hC_lin_le hPow (Real.rpow_nonneg (by linarith only [hM1]) _) hC_C6_tot_pos)
        hEpsExp0
    exact hLinDefectHB.weaken hBnd hBnd
  have hShapeWeaken : HolderBound (Icc (-a) a) (α / 2)
      (C_C6_tot * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (C_C6_tot * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M))) shapeRem := by
    have hBnd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_chain_le hPowM0) hEpsExp0
    exact hShapeRemHB.weaken hBnd hBnd
  have hForcingRaw := holder_orderNineForcing_of_suppliers ha0 hσ₀ hσ₁
    hε hEps1 (by linarith only [hα] : 1 ≤ 4 + α) (by linarith only [hα₁] : 4 + α ≤ 5)
    hC_C6_tot_pos (Real.one_le_rpow (by linarith only [hM1]) (by linarith only [hpstar]))
    (Real.exp_pos _).le (by linarith only [hKE]) isOpen_univ (subset_univ _)
    hIntFlow hContFlow hSmoothVel hbSharpInvC hbSharpBase hbLower
    hCorr0Weaken hCorrWeaken hInvWeaken hDerivWeaken hDeriv10Weaken hLinWeaken hShapeWeaken hRemHB
  have hPowEq : ((1 + M) ^ (pstar + 9)) ^ (3 : ℕ) = (1 + M) ^ (3 * (pstar + 9)) := by
    rw [← Real.rpow_natCast ((1 + M) ^ (pstar + 9)) 3, ← Real.rpow_mul (by linarith only [hM1] : 0 ≤ 1 + M)]
    ring_nf
  have hPowExp : (1 + M) ^ (3 * (pstar + 9)) ≤ (1 + M) ^ p_exp :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hM1]) hp_exp_ge
  have hBoundW : centralForcingConstant a (α / 2) C_C6_tot *
      ((1 + KE) * ((1 + M) ^ (pstar + 9)) ^ 3 * (ε ^ (4 + α + 1) + Real.exp (-c * M))) ≤
      D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)) := by
    rw [hPowEq]
    calc
      _ = D_forcing * (1 + M) ^ (3 * (pstar + 9)) * (ε ^ (4 + α + 1) + Real.exp (-c * M)) := by
        rw [hD_forcing_def]; ring
      _ ≤ D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)) := by
        rw [hD_forcing_def]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPowExp (mul_nonneg hc_central_pos (by linarith only [hKE])))
          hEpsExp0
  exact hForcingRaw.weaken hBoundW hBoundW

/-- Slice-wise order-nine forcing bound at any interior normalized time `r ∈ (s₀, 0)`. -/
theorem exists_orderNineForcing_constants {α A K : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hB1 : AppB.Lemma01Statement.statement)
    (hC1 : AppC.Prop01Statement.statement)
    (hC6 : AppC.Lemma06Statement.statement) :
    ∃ (c p_exp δ₀_C6 δ_shape : ℝ),
      0 < c ∧ 0 ≤ p_exp ∧ 0 < δ₀_C6 ∧ 0 < δ_shape ∧
      ∀ (B KE : ℝ), 0 ≤ B → 1 ≤ KE →
      ∃ (D_forcing : ℝ), 0 ≤ D_forcing ∧
      ∀ {L BD M₂ : ℝ} (F : WindowFamily L α A K KE BD M₂)
        {T t₀ z₀ M r : ℝ} {Z : ℝ → ℝ},
        T ∈ Icc 0 F.tb → t₀ ∈ Icc 0 T → inductionQuantity F.h F.u T ≤ B →
        WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
          (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
          t₀ z₀ α A K KE BD M₂ M →
        r ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀) →
        0 < physicalTime t₀ (graphLift F.h t₀ z₀) r →
        physicalTime t₀ (graphLift F.h t₀ z₀) r < F.tb →
        16 * centralHalfWidth K ≤ M →
        F.u t₀ z₀ ≤ 1 →
        A * F.u t₀ z₀ ≤ 1 →
        F.u t₀ z₀ * M ≤ δ₀_C6 →
        (1 + M) * (1 + (M + 1)) ^ (3 / 2 : ℝ) * F.u t₀ z₀ ≤ δ_shape →
        let ρ := graphLift F.h t₀ z₀
        let b := windowChart (graphLift F.h) Z t₀ ρ r
        let bSharp := localizedRadius M b
        let R := b 0
        let T_r := normalizedTension (graphTension F.h F.velocity F.pressure) t₀ ρ r
        let e := backgroundStrain R T_r
        let a := centralHalfWidth K
        let rem := AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ r
        ContDiff ℝ ∞ bSharp ∧
        (∃ Bv ≥ (0 : ℝ), ∃ (hCv : Continuous (iteratedDeriv 9 bSharp))
            (hBv : ∀ x, |iteratedDeriv 9 bSharp x| ≤ Bv),
          ∃ (H_force frozen : ℝ → ℝ) (Bf : ℝ), 0 ≤ Bf ∧
            ∃ (hCf : Continuous frozen) (hBf : ∀ x, |frozen x| ≤ Bf),
            Lp.toTemperedDistribution (realProfileLInf hCf hBf) =
              lineMultiplier (cylinderAngularSymbol R e)
                (Lp.toTemperedDistribution (realProfileLInf hCv hBv)) ∧
            HolderBound (Icc (-a) a) (α / 2)
              (D_forcing * (1 + M) ^ p_exp * (F.u t₀ z₀ ^ (4 + α + 1) + Real.exp (-c * M)))
              (D_forcing * (1 + M) ^ p_exp * (F.u t₀ z₀ ^ (4 + α + 1) + Real.exp (-c * M)))
              H_force ∧
            ∀ ζ, |ζ| ≤ a →
              iteratedDeriv 9 (fun x => frameGraphOperator R T_r bSharp x + rem x) ζ =
                frozen ζ - e * ζ * deriv (iteratedDeriv 9 bSharp) ζ -
                  9 * e * iteratedDeriv 9 bSharp ζ + H_force ζ) := by
  have hK₀ : 0 ≤ K := by linarith only [hK]
  have hσ₀ : 0 < α / 2 := by linarith only [hα]
  have hσ₁ : α / 2 < 1 := by linarith only [hα₁]
  obtain ⟨c₀, hc₀, Cstar, hCstar, pstar, hpstar, cstar, hcstar, hProp01⟩ :=
    hC1 K (α / 2) 7 hK₀ hσ₀ hσ₁ (by omega)
  obtain ⟨c_comm, hc_comm, C_comm, hC_comm, hComm⟩ :=
    cylinderAngularCommutator_separated_real_holder (by positivity : 0 ≤ 2 * (K + 2)) hσ₀ hσ₁
  obtain ⟨θ, hθ0, hθ1, δ₀_C6, hδ₀_C6, _, hC6_rem⟩ := hC6
  let c : ℝ := min (cstar / 8) (min (c_comm / 8) (1 / 48 * Real.log (1 / θ)))
  have hc : 0 < c := by
    have hlog : 0 < Real.log (1 / θ) := by rw [one_div, Real.log_inv, neg_pos]; exact Real.log_neg hθ0 hθ1
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let p_exp : ℝ := 3 * (pstar + 9) + 12
  have hp_exp : 0 ≤ p_exp := by positivity
  let a : ℝ := centralHalfWidth K
  have ha4 : 4 ≤ a := four_le_centralHalfWidth hK₀
  have ha0 : 0 ≤ a := by linarith only [ha4]
  let δ_shape : ℝ := min (1 / 20) (min (c₀ / (448 * bumpBound 4)) (1 / (1280 * bumpBound 4)))
  have hδ_shape : 0 < δ_shape := by
    have := one_le_bumpBound 4
    positivity
  refine ⟨c, p_exp, δ₀_C6, δ_shape, hc, hp_exp, hδ₀_C6, hδ_shape, ?_⟩
  intro B KE hB hKE
  let Bh : ℝ := max 2 ((2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α)) * (1 + B)
  have hBh1 : 1 ≤ Bh := by
    have hM2 : (2 : ℝ) ≤ max 2 ((2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α)) := le_max_left _ _
    have h2 : 2 ≤ Bh := hM2.trans (le_mul_of_one_le_right (by positivity) (by linarith only [hB]))
    linarith only [h2]
  let Lb : ℝ := Bh + 4
  obtain ⟨C_C6, hC_C6, hSliceC6⟩ := hC6_rem 9 (α / 2) Lb (by decide) (by decide) hσ₀
  let outerCut : 𝓢(ℝ, ℝ) :=
    (hasCompactSupport_windowCutoff' (by linarith only [ha4] : 0 < 2 * a)).toSchwartzMap
      (contDiff_windowCutoff_infty (2 * a))
  have hOuterCut_eq : (outerCut : ℝ → ℝ) = windowCutoff (2 * a) := rfl
  let J_cut : ℝ := 1 + bumpBound 1
  have hb1_Jcut : bumpBound 1 ≤ J_cut := by dsimp only [J_cut]; linarith only
  let C_h_all : ℝ := 2 ^ (18 : ℕ) * bumpBound 11 * Bh
  let C_rem : ℝ := 2 ^ (24 : ℕ) * bumpBound 12 * Bh
  let C_orb : ℝ := 2 ^ (20 : ℕ) * bumpBound 11 * Bh
  let B_scr : ℝ := 64 * bumpBound 3 * Bh
  let C_dir : ℝ := C_orb + B_scr
  let C_f1 : ℝ := 96 * bumpBound 2 * Bh
  let C_w3 : ℝ := 96 * bumpBound 4
  let P_coeff : ℝ := Cstar * 2 ^ pstar
  let C_lin : ℝ := P_coeff * C_w3 * C_f1 + 3 * P_coeff * C_rem +
    C_comm * J_cut * 2 * C_rem
  obtain ⟨parts9Card, hParts9Card⟩ :
      ∃ n : ℕ, n = (Finset.univ.erase (singleBlock 9 (by decide : 0 < 9))).card := ⟨_, rfl⟩
  let C_chain : ℝ := (parts9Card : ℝ) * (2 ^ (9 : ℕ) * (3 * P_coeff * C_dir ^ 9))
  obtain ⟨partCard8, hPartCard8⟩ :
      ∃ n : ℕ, n = ∑ p ∈ Finset.Icc 1 8, Fintype.card (OrderedFinpartition p) := ⟨_, rfl⟩
  let C_part_p : ℝ := (partCard8 : ℝ) * (2 ^ (8 : ℕ) * (3 * P_coeff * C_dir ^ 8))
  let C_corr0 : ℝ := 3 * P_coeff * (112 * bumpBound 4) + (K + 2) * (4 + 4 * a)
  let C_corr : ℝ := C_corr0 + C_part_p + (K + 2) * Bh
  obtain ⟨C_inv, hC_inv, hRecip⟩ := exists_holderBound_iteratedDeriv_inv 4 Bh (by norm_num) hBh1
  let C_sup : ℝ := max 4 (max Bh (max C_inv (max C_corr (max C_lin C_chain))))
  let C_C6_tot : ℝ := C_C6 * (1 + K) + C_sup
  have hC_sup_4 : (4 : ℝ) ≤ C_sup := le_max_left _ _
  have hC_sup_pos : 0 ≤ C_sup := by linarith only [hC_sup_4]
  have hC_C6_tot_pos : 0 ≤ C_C6_tot := by positivity
  let D_forcing : ℝ := centralForcingConstant a (α / 2) C_C6_tot * (1 + KE)
  have hCentral_nonneg : 0 ≤ centralForcingConstant a (α / 2) C_C6_tot := by
    unfold centralForcingConstant
    have hBeta := betaForcingCoefficient_nonneg
    positivity
  refine ⟨D_forcing, by positivity, ?_⟩
  intro L BD M₂ F T t₀ z₀ M r Z hT ht₀ hN win hr hTimePos hTimeLt hM16 hEps1 hAE hC6Small hPertBound
  let ρ := graphLift F.h t₀ z₀
  let b := windowChart (graphLift F.h) Z t₀ ρ r
  let bSharp := localizedRadius M b
  let R := b 0
  let T_r := normalizedTension (graphTension F.h F.velocity F.pressure) t₀ ρ r
  let e := backgroundStrain R T_r
  let uSharp := fixedForceVelocity R T_r bSharp
  let rem := AppC.Lemma06Statement.remainder F.h F.velocity F.pressure Z M t₀ z₀ r
  let ε := F.u t₀ z₀
  have hε : 0 < ε := win.scale_pos
  have hM4 : 4 ≤ M := by linarith only [ha4, hM16]
  have hM1 : 1 ≤ M := by linarith only [hM4]
  have hM20 : 20 < M := by linarith only [ha4, hM16]
  have hM₀ : 0 < M := by linarith only [hM1]
  have h1_Jcut : 1 ≤ J_cut := (one_le_bumpBound 1).trans hb1_Jcut
  have hJ_cut : 0 ≤ J_cut := by linarith only [h1_Jcut]
  have hSubA_M : Icc (-a) a ⊆ Icc (-M) M := fun z hz =>
    ⟨by linarith only [hz.1, ha4, hM16], by linarith only [hz.2, ha4, hM16]⟩
  have hSubA_M16 : Icc (-a) a ⊆ Icc (-(M / 16)) (M / 16) := fun z hz =>
    ⟨by linarith only [hz.1, hM16], by linarith only [hz.2, hM16]⟩
  have hSubA_M4 : Icc (-a) a ⊆ Icc (-(M / 4)) (M / 4) := fun z hz =>
    ⟨by linarith only [hz.1, ha4, hM16], by linarith only [hz.2, ha4, hM16]⟩
  have hSubA_M2 : Icc (-a) a ⊆ Ioo (-(M / 2)) (M / 2) := fun z hz =>
    ⟨by linarith only [hz.1, ha4, hM16], by linarith only [hz.2, ha4, hM16]⟩
  have hbTop : ContDiff ℝ ∞ b := windowChart_contDiff_top F.smooth_positive_time ⟨hTimePos, hTimeLt⟩
  have hbSharpTop : ContDiff ℝ ∞ bSharp :=
    contDiff_const.add ((contDiff_windowCutoff_infty M).mul (hbTop.sub contDiff_const))
  have hBandWin : ∀ z ∈ Icc (-M) M, b z ∈ Icc (1 / 2 : ℝ) 2 := fun z hz =>
    win.radius_band r hr z (abs_le.mpr hz)
  have hDerivWin : ∀ z ∈ Icc (-M) M, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b z| ≤ ε ^ j :=
    fun z hz => win.derivatives r hr z (abs_le.mpr hz)
  have hR_band : R ∈ Icc (1 / 2 : ℝ) 2 := hBandWin 0 ⟨neg_nonpos.mpr hM₀.le, hM₀.le⟩
  have hTr_bound : |T_r| ≤ K := win.tension_bound r hr
  have he_bound : |e| ≤ 2 * (K + 2) := by
    have hR0 : 0 < R := by linarith only [hR_band.1]
    have hDen : (1 / 2 : ℝ) ≤ 3 * R ^ 2 := by nlinarith only [hR_band.1, sq_nonneg (R - 1 / 2)]
    have hNum : |T_r - R| ≤ K + 2 := (abs_sub _ _).trans (by
      linarith only [hTr_bound, abs_of_pos hR0, hR_band.2])
    change |(T_r - R) / (3 * R ^ 2)| ≤ 2 * (K + 2)
    rw [abs_div, abs_of_pos (by positivity : 0 < 3 * R ^ 2), div_le_iff₀ (by positivity)]
    calc
      |T_r - R| ≤ K + 2 := hNum
      _ = 2 * (K + 2) * (1 / 2) := by ring
      _ ≤ 2 * (K + 2) * (3 * R ^ 2) := mul_le_mul_of_nonneg_left hDen (by positivity)
  have hPowM32 : 1 ≤ (1 + (M + 1)) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith only [hM1]) (by norm_num)
  have hM32_1M : 1 ≤ (1 + M) * (1 + (M + 1)) ^ (3 / 2 : ℝ) := by nlinarith only [hM1, hPowM32]
  have hME : M * ε ≤ 1 / 20 := by
    have h1 : M * ε ≤ (1 + M) * (1 + (M + 1)) ^ (3 / 2 : ℝ) * ε := by
      refine mul_le_mul_of_nonneg_right ?_ hε.le
      nlinarith only [hM1, hPowM32]
    exact h1.trans (hPertBound.trans (min_le_left _ _))
  have hSlopeSmall : 32 * bumpBound 4 * ε ≤ 1 / 40 := by
    have h1 : ε ≤ δ_shape := (le_mul_of_one_le_left hε.le hM32_1M).trans hPertBound
    have h2 : ε ≤ 1 / (1280 * bumpBound 4) := h1.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hbPos : 0 < bumpBound 4 := (zero_lt_one).trans_le (one_le_bumpBound 4)
    have hMul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 32 * bumpBound 4 by positivity)
    calc
      32 * bumpBound 4 * ε ≤ 32 * bumpBound 4 * (1 / (1280 * bumpBound 4)) := hMul
      _ = 1 / 40 := by field_simp [hbPos.ne']; ring
  have hPertC1 : 112 * bumpBound 4 * (1 + M) * ε ≤ perturbationRadius c₀ (M + 1) / 4 := by
    have h1 : (1 + M) * (1 + (M + 1)) ^ (3 / 2 : ℝ) * ε ≤ c₀ / (448 * bumpBound 4) :=
      hPertBound.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hbPos : 0 < bumpBound 4 := (zero_lt_one).trans_le (one_le_bumpBound 4)
    have hDen : 0 < (1 + (M + 1)) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith only [hM1]) _
    unfold perturbationRadius
    rw [Real.rpow_neg (by linarith only [hM1] : 0 ≤ 1 + (M + 1)), ← div_eq_mul_inv,
      div_div, le_div_iff₀ (by positivity)]
    have hM2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 448 * bumpBound 4 by positivity)
    calc
      112 * bumpBound 4 * (1 + M) * ε * ((1 + (M + 1)) ^ (3 / 2 : ℝ) * 4) =
          448 * bumpBound 4 * ((1 + M) * (1 + (M + 1)) ^ (3 / 2 : ℝ) * ε) := by ring
      _ ≤ 448 * bumpBound 4 * (c₀ / (448 * bumpBound 4)) := hM2
      _ = c₀ := by field_simp [hbPos.ne']
  -- Geometry and C.1 setup
  obtain ⟨hGeomBand, hGeomOut, hGeomH0, hGeomSlope⟩ := localizedRadius_geometry_for_fixedForce
    hM1 hEps1 hME hSlopeSmall (hbTop.of_le (by simp)) hBandWin hDerivWin
  have hSharp0 : bSharp 0 = R := by
    change b 0 + windowCutoff M 0 * (b 0 - b 0) = b 0; ring
  have hGeomH0_R : let H₀ := fun y => bSharp (R * y) / R
      (∀ y, 9 / 10 ≤ H₀ y ∧ H₀ y ≤ 11 / 10) ∧
        (∀ y, |deriv H₀ y| ≤ 1 / 40) ∧
        (∀ y, |H₀ y * deriv (deriv H₀) y| ≤ 1 / 40) := by
    have hLoc0 : localizedRadius M b 0 = R := hSharp0
    simpa only [bSharp, hLoc0] using hGeomH0
  let rM := perturbationRadius c₀ (M + 1)
  let Pstar := Cstar * (1 + (M + 1)) ^ pstar
  obtain ⟨V, hV_sol, hV_an, hV_deriv, hV_lin0, hV_pert, hV_rem⟩ :=
    hProp01 (M + 1) (by linarith only [hM1]) R hR_band T_r hTr_bound
  have hPstar_le : Pstar ≤ P_coeff * (1 + M) ^ pstar := by
    have hBase : 1 + (M + 1) ≤ 2 * (1 + M) := by linarith only [hM1]
    have hPow := Real.rpow_le_rpow (by linarith only [hM1]) hBase hpstar
    rw [Real.mul_rpow (by norm_num) (by linarith only [hM1])] at hPow
    dsimp only [Pstar, P_coeff]
    calc
      Cstar * (1 + (M + 1)) ^ pstar ≤ Cstar * (2 ^ pstar * (1 + M) ^ pstar) :=
        mul_le_mul_of_nonneg_left hPow hCstar.le
      _ = Cstar * 2 ^ pstar * (1 + M) ^ pstar := by ring
  -- Construct `w`, `w₃`, `orbit`
  obtain ⟨hSmall0, hSmallPos⟩ := localizedDefect_small_jets hM1 hEps1 (hbTop.of_le (by simp)) hDerivWin
  have hW_Cont : ContDiff ℝ ∞ (fun z => bSharp z - R) := hbSharpTop.sub contDiff_const
  have hW_Supp : ∀ z ∉ Icc (-M) M, bSharp z - R = 0 := fun z hz => by
    have hLoc0 : localizedRadius M b 0 = R := hSharp0
    dsimp only [bSharp]
    rw [hGeomOut z hz, hLoc0, sub_self]
  have hW_C4 : ∀ j ≤ 4, ∀ z : ℝ, |iteratedDeriv j (fun y => bSharp y - R) z| ≤
      16 * bumpBound 4 * (1 + M) * ε := fun j hj z => by
    have hb4 : 0 ≤ bumpBound 4 := (zero_le_one).trans (one_le_bumpBound 4)
    have hε0 : 0 ≤ ε := hε.le
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjPos
    · rw [iteratedDeriv_zero]
      refine (hSmall0 z).trans ?_
      have hM_le : M ≤ 16 * bumpBound 4 * (1 + M) := by
        have h1 : 1 ≤ 16 * bumpBound 4 := by linarith only [one_le_bumpBound 4]
        calc
          M ≤ 1 + M := by linarith only
          _ = 1 * (1 + M) := by ring
          _ ≤ (16 * bumpBound 4) * (1 + M) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 16 * bumpBound 4 * (1 + M) := by ring
      calc
        M * F.u t₀ z₀ = M * ε := rfl
        _ ≤ (16 * bumpBound 4 * (1 + M)) * ε := mul_le_mul_of_nonneg_right hM_le hε0
        _ = 16 * bumpBound 4 * (1 + M) * ε := by ring
    · refine (hSmallPos j hjPos hj z).trans ?_
      have h1_le : 1 ≤ 1 + M := by linarith only [hM1]
      calc
        16 * bumpBound 4 * F.u t₀ z₀ = 16 * bumpBound 4 * 1 * ε := by simp only [ε]; ring
        _ ≤ 16 * bumpBound 4 * (1 + M) * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le (by positivity)) hε0
  obtain ⟨w, hwEq, hwNorm_raw⟩ := lineSupportedProfile_of_C3 (σ := α / 2) hM₀ (by linarith only [hσ₀])
    (by linarith only [hσ₁]) (by have := one_le_bumpBound 4; positivity) (hW_Cont.of_le (by simp))
    hW_Supp (fun j hj z => hW_C4 j (by omega) z)
  have hwNorm : ‖w‖ ≤ 112 * bumpBound 4 * (1 + M) * ε :=
    hwNorm_raw.trans_eq (by ring)
  have hwNorm_rM : ‖w‖ ≤ rM / 4 := hwNorm.trans hPertC1
  obtain ⟨w₃, hw₃Eq, hw₃Norm_raw⟩ := lineHolderProfile3_of_C4 (σ := α / 2) (by linarith only [hσ₀])
    (by linarith only [hσ₁]) (by have := one_le_bumpBound 4; positivity) (hW_Cont.of_le (by simp)) hW_C4
  have hw₃Norm : ‖w₃‖ ≤ C_w3 * (1 + M) * ε := hw₃Norm_raw.trans_eq (by dsimp only [C_w3]; ring)
  have hw₃_eq_w : w₃.onReal = w.onReal := hw₃Eq.trans hwEq.symm
  have hwEq_loc : w.onReal = fun x => localizedRadius M b x - b 0 := hwEq
  obtain ⟨orbit, hOrb0, hOrbSmooth, hOrbVal, hOrbNorm, hOrbJets⟩ :=
    exists_localized_defect_translation_orbit (by linarith only [hσ₀]) (by linarith only [hσ₁])
      hM₀ hbTop w hwEq_loc
  -- Regular fixed-force solution at `w` and translation equivariance
  have hEx0 : ∃ u p, IsRegularFixedForceSolution R T_r bSharp u p := by
    have h0 := (hV_sol w hwNorm_rM).1
    have hbEq : (fun z => R + w.onReal z) = bSharp := funext fun z => by rw [hwEq]; ring
    rwa [hbEq] at h0
  have hReg0 : ∃ p, IsRegularFixedForceSolution R T_r bSharp uSharp p := by
    dsimp only [uSharp, fixedForceVelocity]
    rw [dite_eq_left hEx0]
    exact hEx0.choose_spec
  obtain ⟨pSharp, ASharp, hSolSharp, hContSharp⟩ := hReg0
  have hUSharpR : uSharp = fixedForceVelocity (bSharp 0) T_r bSharp := by
    dsimp only [uSharp]; rw [hSharp0]
  have hSolSharpR : IsFixedForceSolution (bSharp 0) T_r bSharp
      (fixedForceVelocity (bSharp 0) T_r bSharp) ASharp pSharp := by
    rw [hSharp0]
    exact hSolSharp
  have hContSharpR : ContinuousOn (fixedForceVelocity (bSharp 0) T_r bSharp)
      (closure (AppC.Prop01GraphChange.graphTube bSharp)) := by
    rw [hSharp0]
    exact hContSharp
  have hVelReg := fixedForceVelocity_higher_regularity hB1 hM1 (hbSharpTop.of_le (by simp))
    hGeomBand (fun z hz => by dsimp only [bSharp]; rw [hGeomOut z hz]) hGeomH0 hGeomSlope
    hSolSharpR hContSharpR
  rw [← hUSharpR] at hVelReg
  let evalSup (z : ℝ) : LineSupportedHolderProfile 2 (α / 2) (M + 1) →L[ℝ] ℝ :=
    (LineHolderProfile.eval (k := 2) (α := α / 2) z).comp
      (lineSupportedHolderSubmodule 2 (α / 2) (M + 1)).subtypeL
  have hOrbGerm (z : ℝ) :
      (fun a' => (LineHolderProfile.eval z) (V (orbit a'))) =ᶠ[𝓝 (0 : ℝ)]
        fun a' => reducedGraphVelocity bSharp uSharp (z + a') := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with a' ha'
    have ha1 : |a'| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ha'
    have hOaR : ‖orbit a'‖ ≤ rM / 4 := (hOrbNorm a' ha1).le.trans hwNorm_rM
    have hOa := hV_sol (orbit a') hOaR
    have hAddEq : (fun x => R + (orbit a').onReal x) = fun x => bSharp (x + a') := funext fun x => by
      rw [hOrbVal a' ha1]; dsimp only [bSharp, R]; ring
    change (V (orbit a')).onReal z = _
    rw [hOa.2, hAddEq]
    have hExShift : ∃ u p, IsRegularFixedForceSolution (bSharp 0) T_r (fun x => bSharp (x + a')) u p := by
      have h1 := hOa.1
      rw [hAddEq, ← hSharp0] at h1
      exact h1
    have hTrans := fixedForceVelocity_translate_reducedGraphVelocity hM1
      (hbSharpTop.of_le (by simp)) hGeomBand (fun x hx => by dsimp only [bSharp]; rw [hGeomOut x hx])
      hGeomH0 hSolSharpR hContSharpR hExShift z
    rw [← hUSharpR] at hTrans
    rw [hSharp0] at hTrans
    exact hTrans
  have hOrbXGerm (z : ℝ) :
      (fun a' => evalSup z (orbit a')) =ᶠ[𝓝 (0 : ℝ)]
        fun a' => bSharp (z + a') - b 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with a' ha'
    have ha1 : |a'| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ha'
    change (orbit a').onReal z = _
    rw [hOrbVal a' ha1]
  have hV_an_w : AnalyticAt ℝ V w := hV_an w hwNorm_rM
  have hOrb9 : ContDiffAt ℝ (9 : ℕ) orbit 0 := hOrbSmooth 9 0 (by norm_num)
  obtain ⟨hJets0_raw, hLinear9⟩ := localized_defect_shape_order (by decide : 0 < 9)
    evalSup (LineHolderProfile.eval (k := 1) (α := α / 2))
    (M := M) (b := b) (uSharp := uSharp) (shape := V) (orbit := orbit) (w := w)
    hOrb0 hV_an_w (by simpa only using hOrb9) hOrbXGerm hOrbGerm
  have hJets0 : ∀ j : ℕ, 0 < j → j ≤ 9 → ∀ z : ℝ,
      (iteratedDeriv j orbit 0).onReal z = iteratedDeriv j (localizedRadius M b) z :=
    fun j hj1 hj9 z => hJets0_raw j hj1 hj9 z
  -- High derivatives of `b` and `bSharp`
  have hChartHigh : ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      HolderBound (Icc (-M) M) (α / 2) (Bh * ε ^ min (j : ℝ) (4 + α))
        (Bh * ε ^ min (j : ℝ) (4 + α)) (iteratedDeriv j b) :=
    windowChart_highDeriv_Icc F hα hα₁ hA hB hT ht₀ hN win hr hM1 hEps1
  have hChartHigh_1 : ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      HolderBound (Icc (-M) M) (α / 2) Bh Bh (iteratedDeriv j b) := fun j hj1 hj10 => by
    have hPow : ε ^ min (j : ℝ) (4 + α) ≤ 1 :=
      Real.rpow_le_one hε.le hEps1 (le_min (Nat.cast_nonneg _) (by linarith only [hα]))
    exact (hChartHigh j hj1 hj10).weaken
      (mul_le_of_le_one_right (by linarith only [hBh1]) hPow)
      (mul_le_of_le_one_right (by linarith only [hBh1]) hPow)
  have hSharpHigh : ∀ l : ℕ, 1 ≤ l → l ≤ 10 →
      HolderBound univ (α / 2) C_h_all C_h_all (iteratedDeriv l bSharp) :=
    localizedRadius_highDeriv_bounds hM1 hσ₀.le hσ₁.le
      hBh1 (hbTop.of_le (by simp)) hBandWin hChartHigh_1
  -- Linearized, frozen, shapeRem definitions
  let linearized := fun z => ((fderiv ℝ V w) (iteratedDeriv 9 orbit 0)).onReal z
  let frozen := fun z => ((fderiv ℝ V 0) (iteratedDeriv 9 orbit 0)).onReal z
  let shapeRem := fun z => (chainRemainder (by decide : 0 < 9) V orbit 0).onReal z
  have hV9_cont : Continuous (iteratedDeriv 9 bSharp) :=
    ((contDiff_infty_iteratedDeriv hbSharpTop 9).continuous)
  have hV9_bound : ∀ x, |iteratedDeriv 9 bSharp x| ≤ C_h_all := fun x =>
    (hSharpHigh 9 (by decide) (by decide)).abs_le x (mem_univ x)
  have hOrb9_cont : Continuous (iteratedDeriv 9 orbit 0).val.onReal :=
    (iteratedDeriv 9 orbit 0).val.contDiff.continuous
  have hOrb9_bound : ∀ x, |(iteratedDeriv 9 orbit 0).val.onReal x| ≤ ‖iteratedDeriv 9 orbit 0‖ :=
    fun x => (iteratedDeriv 9 orbit 0).val.abs_apply_le x
  have hOrb9_eq_v9 : (iteratedDeriv 9 orbit 0).val.onReal = iteratedDeriv 9 bSharp :=
    funext (hJets0 9 (by decide) (by decide))
  have hFrozen_cont : Continuous frozen := ((fderiv ℝ V 0) (iteratedDeriv 9 orbit 0)).contDiff.continuous
  have hFrozen_bound : ∀ x, |frozen x| ≤ ‖(fderiv ℝ V 0) (iteratedDeriv 9 orbit 0)‖ :=
    fun x => ((fderiv ℝ V 0) (iteratedDeriv 9 orbit 0)).abs_apply_le x
  have hFrozen_TD : Lp.toTemperedDistribution (realProfileLInf hFrozen_cont hFrozen_bound) =
      lineMultiplier (cylinderAngularSymbol R e)
        (Lp.toTemperedDistribution (realProfileLInf hV9_cont hV9_bound)) := by
    have hVlin := hV_lin0 (iteratedDeriv 9 orbit 0)
    have hEq1 : Lp.toTemperedDistribution (realProfileLInf hOrb9_cont hOrb9_bound) =
        Lp.toTemperedDistribution (realProfileLInf hV9_cont hV9_bound) := by
      congr 1
      apply Lp.ext
      have hAE : (fun x : ℝ => Complex.ofReal ((iteratedDeriv 9 orbit 0).val.onReal x)) =ᵐ[volume]
          fun x : ℝ => Complex.ofReal (iteratedDeriv 9 bSharp x) :=
        Filter.Eventually.of_forall fun x => congrArg Complex.ofReal (congrFun hOrb9_eq_v9 x)
      exact (realProfileLInf_ae hOrb9_cont hOrb9_bound).trans
        (hAE.trans (realProfileLInf_ae hV9_cont hV9_bound).symm)
    exact hVlin.trans (congrArg (lineMultiplier (cylinderAngularSymbol R e)) hEq1)
  -- Bound 1: `linearized - frozen`
  have hLinDefectHB : HolderBound (Icc (-a) a) (α / 2)
      (C_lin * (1 + M) ^ (pstar + 1) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (C_lin * (1 + M) ^ (pstar + 1) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (fun z => linearized z - frozen z) :=
    fixedForce_linearDefect_helper hα hα₁ ha4 hM1 hM16 hε hEps1 hBh1 hCstar
      hc_comm hcstar rfl (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      hPstar_le hSubA_M4 rfl rfl rfl rfl rfl (hbTop.of_le (by simp)) hBandWin hChartHigh_1
      (by simpa only [min_eq_right (by norm_num; linarith only [hα₁] : 4 + α ≤ (9 : ℕ))] using
        hChartHigh 9 (by decide) (by decide))
      (by simpa only [min_eq_right (by norm_num; linarith only [hα₁] : 4 + α ≤ (10 : ℕ))] using
        hChartHigh 10 (by decide) (by decide))
      hwNorm_rM hw₃Norm hw₃_eq_w (hJets0 9 (by decide) (by decide))
      hV_lin0 hV_pert hV_rem hOuterCut_eq (hComm R hR_band e he_bound) hC_comm hpstar
  -- Common Prop01 operator norm & remote screening bounds on `[-M/16, M/16]`
  have hV_op_norm : ∀ m : ℕ, 0 < m → m ≤ 9 → ‖iteratedFDeriv ℝ m V (orbit 0)‖ ≤ Pstar := fun m hm1 hm9 => by
    rw [hOrb0]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun f => ?_
    exact hV_deriv w hwNorm_rM m hm1 hm9 f
  have hV_remote_M8 : ∀ m : ℕ, 0 < m → m ≤ 9 →
      ∀ f : Fin m → LineSupportedHolderProfile 2 (α / 2) (M + 1),
        (∃ i, EqOn (fun z => evalSup z (f i)) (fun _ => 0) (Icc (-(M / 8)) (M / 8))) →
        HolderBound (Icc (-(M / 16)) (M / 16)) (α / 2) (Pstar * Real.exp (-cstar * (M / 8)) * ∏ i, ‖f i‖)
          (Pstar * Real.exp (-cstar * (M / 8)) * ∏ i, ‖f i‖)
          (fun z => (LineHolderProfile.eval z) ((iteratedFDeriv ℝ m V (orbit 0)) f)) := by
    intro m hm1 hm9 f ⟨i₀, hi₀⟩
    rw [hOrb0]
    have hRemC := hV_rem w hwNorm_rM 0 (M / 8) (by positivity) m hm1 hm9 f
      ⟨i₀, fun z hz => hi₀ (by simpa only [zero_sub, zero_add] using hz)⟩
    have hHB := holderBound_of_restrictLineHolder (by linarith only [hM₀] : 0 - (M / 8) / 2 ≤ 0 + (M / 8) / 2)
      hσ₀.le hσ₁.le ((iteratedFDeriv ℝ m V w) f) hRemC
    refine hHB.mono fun z hz => ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hEvalBound : ∀ v : LineHolderProfile 1 (α / 2),
      HolderBound (Icc (-a) a) (α / 2) (3 * ‖v‖) (3 * ‖v‖)
        (fun z => (LineHolderProfile.eval z) v) := fun v =>
    holderBound_onReal_one (by linarith only [ha4] : -a ≤ a) hσ₀.le hσ₁.le v
  have hEvalBound16 : ∀ v : LineHolderProfile 1 (α / 2),
      HolderBound (Icc (-(M / 16)) (M / 16)) (α / 2) (3 * ‖v‖) (3 * ‖v‖)
        (fun z => (LineHolderProfile.eval z) v) := fun v =>
    holderBound_onReal_one (by linarith only [hM₀] : -(M / 16) ≤ M / 16) hσ₀.le hσ₁.le v
  -- Screening directions `1 ≤ k ≤ 8`
  have hScrCut : ∀ j ≤ 3, ∀ z : ℝ, |iteratedDeriv j (screeningCutoff M) z| ≤ bumpBound 3 := fun j hj z => by
    simpa only [screeningCutoff] using abs_iteratedDeriv_windowCutoff_le (by linarith only [hM4] : 1 ≤ M / 4) hj z
  have hScrExists (k : ℕ) : ∃ v : LineSupportedHolderProfile 2 (α / 2) (M + 1),
      (0 < k → k ≤ 8 →
        (∀ z : ℝ, v.onReal z = screeningCutoff M z * iteratedDeriv k bSharp z) ∧
        ‖v‖ ≤ B_scr * ε ^ min (k : ℝ) (4 + α)) := by
    by_cases hk : 0 < k ∧ k ≤ 8
    · obtain ⟨v0, hv0Eq, hv0Norm⟩ := exists_supported_localizedShapeDirection hM₀
        hσ₀.le hσ₁.le hε hEps1
        ((zero_le_one).trans (one_le_bumpBound 3)) (by linarith only [hBh1])
        hk.1 hk.2 (hbTop.of_le (by simp)) hScrCut hChartHigh
      let v : LineSupportedHolderProfile 2 (α / 2) (M + 1) :=
        ⟨v0.val, fun z hz => v0.zero_of_not_mem (fun hm => hz ⟨by linarith only [hm.1], by linarith only [hm.2]⟩)⟩
      refine ⟨v, fun _ _ => ⟨fun z => ?_, hv0Norm.trans_eq rfl⟩⟩
      change (v0.val).onReal z = _
      rw [hv0Eq]
      rfl
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose scr hScrSpec using hScrExists
  have hOrbHigher := orbit_higher_norms hM1 hσ₀.le hσ₁.le hBh1
    hbTop hBandWin hChartHigh_1 hJets0
  have hBscr1 : 1 ≤ B_scr := by
    have h3 : 1 ≤ bumpBound 3 := one_le_bumpBound 3
    have h1 : 1 ≤ 64 * bumpBound 3 := by linarith only [h3]
    exact one_le_mul_of_one_le_of_one_le h1 hBh1
  have hCorb0 : 0 ≤ C_orb :=
    mul_nonneg (mul_nonneg (pow_nonneg zero_le_two 20) ((zero_le_one).trans (one_le_bumpBound 11)))
      (by linarith only [hBh1])
  have hCdir1 : 1 ≤ C_dir := by
    dsimp only [C_dir]
    linarith only [hBscr1, hCorb0]
  have hCdir0 : 0 ≤ C_dir := by linarith only [hCdir1]
  have hC_h1 : ∀ k, 0 < k → k ≤ 8 → ‖scr k‖ ≤ C_dir * ε ^ min (k : ℝ) (4 + α) := fun k hk1 hk8 => by
    refine (hScrSpec k hk1 hk8).2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε.le _))
    dsimp only [C_dir]
    linarith only [hCorb0]
  have hBscr0 : 0 ≤ B_scr := by linarith only [hBscr1]
  have hC_out : ∀ k, 0 < k → k ≤ 8 → ‖iteratedDeriv k orbit 0 - scr k‖ ≤ C_dir := fun k hk1 hk8 => by
    have hPow : ε ^ min (k : ℝ) (4 + α) ≤ 1 :=
      Real.rpow_le_one hε.le hEps1 (le_min (Nat.cast_nonneg _) (by linarith only [hα]))
    calc
      ‖iteratedDeriv k orbit 0 - scr k‖ ≤ ‖iteratedDeriv k orbit 0‖ + ‖scr k‖ := norm_sub_le _ _
      _ ≤ C_orb + B_scr * ε ^ min (k : ℝ) (4 + α) := add_le_add (hOrbHigher k hk1 hk8) (hScrSpec k hk1 hk8).2
      _ ≤ C_orb + B_scr * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hPow hBscr0)
      _ = C_dir := by ring
  have hPcoeff0 : 0 ≤ P_coeff := mul_nonneg hCstar.le (Real.rpow_nonneg (by norm_num) _)
  have hPstar_pos : 0 ≤ P_coeff * (1 + M) ^ pstar :=
    mul_nonneg hPcoeff0 (Real.rpow_nonneg (by linarith only [hM1]) _)
  -- Bound 2: `shapeRem` via `fixedForce_shapeRem_helper`
  have hShapeRemHB : HolderBound (Icc (-a) a) (α / 2)
      (C_chain * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (C_chain * (1 + M) ^ (pstar + 9) * (ε ^ (4 + α + 1) + Real.exp (-c * M))) shapeRem :=
    fixedForce_shapeRem_helper hα hα₁ ha4 hM1 hM16 hε hEps1 (min_le_left _ _) hpstar
      hPcoeff0 hPstar_le hCdir1 hParts9Card rfl hSubA_M16 hV_op_norm hEvalBound hJets0
      (fun k hk1 hk8 z => (hScrSpec k hk1 hk8).1 z) hC_h1 hC_out hV_remote_M8
  -- Bound 3: `correctedGraphVelocity bSharp uSharp e` for `p = 0` and `p ≤ 8`
  have hC_part_p_pos : 0 ≤ C_part_p :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg zero_le_two 8)
        (mul_nonneg (mul_nonneg (by norm_num) hPcoeff0) (pow_nonneg hCdir0 8)))
  have hC_corr0_pos : 0 ≤ C_corr0 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPcoeff0)
      (mul_nonneg (by norm_num) ((zero_le_one).trans (one_le_bumpBound 4))))
      (mul_nonneg (by linarith only [hK₀]) (by linarith only [ha0]))
  have hC_corr_pos : 0 ≤ C_corr :=
    add_nonneg (add_nonneg hC_corr0_pos hC_part_p_pos) (mul_nonneg (by linarith only [hK₀]) (by linarith only [hBh1]))
  have hPstar_pos2 : 0 ≤ Pstar := mul_nonneg hCstar.le (Real.rpow_nonneg (by linarith only [hM1]) _)
  have hCorr0HB : HolderBound (Icc (-a) a) (α / 2)
      (C_corr0 * (1 + M) ^ (pstar + 9) * ε) (C_corr0 * (1 + M) ^ (pstar + 9) * ε)
      (correctedGraphVelocity bSharp uSharp e) :=
    fixedForce_corr0_helper hα hα₁ hK₀ ha4 hM1 hM16 hε
      (by dsimp only [rM, perturbationRadius]; positivity) hpstar hPcoeff0 hPstar_pos2 hPstar_le rfl
      hR_band he_bound rfl hSubA_M rfl (hbTop.of_le (by simp))
      (fun z hz => by simpa only [pow_one, Real.rpow_one] using hDerivWin z hz 1 le_rfl (by decide))
      rfl hbSharpTop hV_sol hV_an hV_deriv hwNorm_rM hwNorm (fun z => congrFun hwEq z)
  have hCorrPHB : ∀ p : ℕ, p ≤ 8 →
      HolderBound (Icc (-a) a) (α / 2)
        (C_corr * (1 + M) ^ (pstar + 9) * (ε ^ max 1 (min (p : ℝ) (4 + α)) + Real.exp (-c * M)))
        (C_corr * (1 + M) ^ (pstar + 9) * (ε ^ max 1 (min (p : ℝ) (4 + α)) + Real.exp (-c * M)))
        (iteratedDeriv p (correctedGraphVelocity bSharp uSharp e)) := by
    intro p hp8
    rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hp1
    · rw [iteratedDeriv_zero]
      have hMax : max (1 : ℝ) (min ((0 : ℕ) : ℝ) (4 + α)) = 1 := by
        simp only [Nat.cast_zero, min_eq_left (by linarith only [hα] : (0 : ℝ) ≤ 4 + α)]
        exact max_eq_left zero_le_one
      rw [hMax, Real.rpow_one]
      have hBound : C_corr0 * (1 + M) ^ (pstar + 9) * ε ≤
          C_corr * (1 + M) ^ (pstar + 9) * (ε + Real.exp (-c * M)) := by
        have hC0Le : C_corr0 ≤ C_corr := by
          dsimp only [C_corr]
          linarith only [hC_part_p_pos, show 0 ≤ (K + 2) * Bh by positivity]
        have hEpsLe : ε ≤ ε + Real.exp (-c * M) := le_add_of_nonneg_right (Real.exp_pos _).le
        have hM_pos9 : 0 ≤ (1 + M) ^ (pstar + 9) := Real.rpow_nonneg (by linarith only [hM1]) _
        calc
          C_corr0 * (1 + M) ^ (pstar + 9) * ε ≤ C_corr * (1 + M) ^ (pstar + 9) * ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0Le hM_pos9) hε.le
          _ ≤ C_corr * (1 + M) ^ (pstar + 9) * (ε + Real.exp (-c * M)) :=
            mul_le_mul_of_nonneg_left hEpsLe (mul_nonneg hC_corr_pos hM_pos9)
      exact hCorr0HB.weaken hBound hBound
    · have hMax : max (1 : ℝ) (min (p : ℝ) (4 + α)) = min (p : ℝ) (4 + α) :=
        max_eq_right (le_min (by exact_mod_cast hp1) (by linarith only [hα]))
      rw [hMax]
      exact fixedForce_corrP_helper hα hα₁ hK₀ ha4 hM1 hM16 hε hEps1 (min_le_left _ _) hpstar
        hPcoeff0 hPstar_pos2 hPstar_le hBh1 hCdir1 hC_corr0_pos hPartCard8 rfl rfl he_bound hSubA_M hSubA_M16 rfl hbSharpTop
        hOrb0 hV_an_w hp1 hp8 (hOrbSmooth p 0 (by norm_num)) hOrbGerm hV_op_norm hEvalBound hJets0
        (fun k hk1 hk8 z => (hScrSpec k hk1 hk8).1 z) hC_h1 hC_out hV_remote_M8 (hChartHigh p hp1 (by omega))
  -- Bound 4: reciprocal `bSharp⁻¹` via `WindowReciprocalBounds`
  have hbSharpDerivHB : ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      HolderBound (Icc (-a) a) (α / 2) (Bh * ε ^ min (j : ℝ) (4 + α))
        (Bh * ε ^ min (j : ℝ) (4 + α)) (iteratedDeriv j bSharp) := by
    intro j hj1 hj10
    have hEq : EqOn (iteratedDeriv j b) (iteratedDeriv j bSharp) (Icc (-a) a) := fun z hz => by
      have hz2 : |z| < M / 2 := abs_lt.mpr (hSubA_M2 hz)
      have hEv : bSharp =ᶠ[𝓝 z] b := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz2] with y hy
        simp only [bSharp, localizedRadius, windowCutoff_eq_one hM₀ hy.le, one_mul, add_sub_cancel]
      exact (hEv.iteratedDeriv_eq j).symm
    exact ((hChartHigh j hj1 hj10).mono hSubA_M).congr hEq
  have hbSharpBase : HolderBound (Icc (-a) a) (α / 2) 4 4 bSharp := by
    have hSup : ∀ z ∈ Icc (-a) a, |bSharp z| ≤ 2 := fun z _ =>
      abs_le.mpr ⟨by linarith only [(hGeomBand z).1], by linarith only [(hGeomBand z).2]⟩
    have hDer : ∀ z ∈ Icc (-a) a, |deriv bSharp z| ≤ 1 := fun z _ =>
      (hGeomSlope z).trans (by norm_num)
    have hMax1 : max (1 : ℝ) (2 * 2) ≤ 4 := by norm_num
    have hB24 : (2 : ℝ) ≤ 4 := by norm_num
    exact (holderBound_Icc_of_deriv (σ := α / 2) (B := 2) (L := 1) (by linarith only [ha0]) hσ₀.le
      hσ₁.le (by norm_num) zero_le_one
      (fun z _ => hbSharpTop.differentiable (by simp) z) hSup hDer).weaken hB24 hMax1
  have hbSharpInvHB : ∀ q : ℕ, q ≤ 8 →
      HolderBound (Icc (-a) a) (α / 2) (C_inv * ε ^ min (q : ℝ) (4 + α))
        (C_inv * ε ^ min (q : ℝ) (4 + α)) (iteratedDeriv q fun x => (bSharp x)⁻¹) :=
    hRecip (by linarith only [hα]) hε hEps1 (hbSharpTop.of_le (by simp))
      (fun x => by linarith only [(hGeomBand x).1]) (fun z _ => (hGeomBand z).1)
      hbSharpBase (fun j hj1 hj8 => hbSharpDerivHB j hj1 (by omega))
  -- Bound 5: `rem` via `fixedForce_rem_helper`
  obtain ⟨hRemContA, hRemHB⟩ := fixedForce_rem_helper hα hα₁ ha4 hM1 hM16 hKE hBh1 hpstar hθ0 hθ1
    hε hEps1 rfl rfl hC_C6_tot_pos (by dsimp only [C_C6_tot]; linarith only [hC_sup_pos])
    ((min_le_right _ _).trans (min_le_right _ _)) hT ht₀ win hr hC6Small hbTop hBandWin hChartHigh_1
    hSliceC6
  -- Assemble all suppliers into `fixedForce_assemble_helper`
  have hC_sup_pos2 : 0 ≤ C_C6 * (1 + K) := mul_nonneg hC_C6 (by linarith only [hK₀])
  have hC_corr_le : C_corr ≤ C_C6_tot := by
    have h1 : C_corr ≤ C_sup :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact h1.trans (le_add_of_nonneg_left hC_sup_pos2)
  have hC_corr0_le : C_corr0 ≤ C_C6_tot := by
    have h0Le : C_corr0 ≤ C_corr := by
      dsimp only [C_corr]
      linarith only [hC_part_p_pos, show 0 ≤ (K + 2) * Bh by positivity]
    exact h0Le.trans hC_corr_le
  have hC_inv_le : C_inv ≤ C_C6_tot := by
    have h1 : C_inv ≤ C_sup :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact h1.trans (le_add_of_nonneg_left hC_sup_pos2)
  have hBh_le : Bh ≤ C_C6_tot := by
    have h1 : Bh ≤ C_sup := (le_max_left _ _).trans (le_max_right _ _)
    exact h1.trans (le_add_of_nonneg_left hC_sup_pos2)
  have hC_lin_le : C_lin ≤ C_C6_tot := by
    have h1 : C_lin ≤ C_sup :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    exact h1.trans (le_add_of_nonneg_left hC_sup_pos2)
  have hC_chain_le : C_chain ≤ C_C6_tot := by
    have h1 : C_chain ≤ C_sup :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    exact h1.trans (le_add_of_nonneg_left hC_sup_pos2)
  have hbSharpInvC : ContDiffOn ℝ 8 (fun x => (bSharp x)⁻¹) univ :=
    ((hbSharpTop.of_le (by simp)).inv fun x => (by linarith only [(hGeomBand x).1] : bSharp x ≠ 0)).contDiffOn
  have hForcingFinal : HolderBound (Icc (-a) a) (α / 2)
      (D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (D_forcing * (1 + M) ^ p_exp * (ε ^ (4 + α + 1) + Real.exp (-c * M)))
      (orderNineForcing bSharp uSharp e linearized frozen shapeRem rem) :=
    fixedForce_assemble_helper hα hα₁ ha0 hM1 hε hEps1 hKE hpstar hC_C6_tot_pos
      (by dsimp only [p_exp]; linarith only) rfl hCentral_nonneg
      hC_corr_le hC_corr0_le hC_inv_le hBh_le hC_lin_le hC_chain_le
      (fun x _ => (hVelReg.2.2.1 e).continuous.intervalIntegrable 0 x)
      (hVelReg.2.2.1 e).continuous.continuousOn
      ((hVelReg.2.1 e).of_le (by norm_num)).contDiffOn
      hbSharpInvC hbSharpBase (fun z _ => (hGeomBand z).1)
      hCorr0HB hCorrPHB hbSharpInvHB hbSharpDerivHB hLinDefectHB hShapeRemHB hRemHB
  refine ⟨hbSharpTop, C_h_all, by have := one_le_bumpBound 11; positivity, hV9_cont, hV9_bound,
    orderNineForcing bSharp uSharp e linearized frozen shapeRem rem, frozen,
    ‖(fderiv ℝ V 0) (iteratedDeriv 9 orbit 0)‖, norm_nonneg _, hFrozen_cont, hFrozen_bound,
    hFrozen_TD, hForcingFinal, fun ζ hζ => ?_⟩
  change iteratedDeriv 9 (fun x => framedGraphVelocity bSharp uSharp e x + rem x) ζ =
    frozen ζ - e * ζ * deriv (iteratedDeriv 9 bSharp) ζ - 9 * e * iteratedDeriv 9 bSharp ζ +
      orderNineForcing bSharp uSharp e linearized frozen shapeRem rem ζ
  exact iteratedDeriv_nine_graph_eq ((hbSharpTop.of_le (by simp)).contDiffAt)
    (hVelReg.1.contDiffAt) ((hVelReg.2.2.2.1 e).contDiffAt) (hRemContA ζ hζ) (hLinear9 ζ)

end
end DropFormation.Manuscript.S05.WindowShapeForcing
