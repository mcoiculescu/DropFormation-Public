import DropFormation.Manuscript.AppA.Lemma05FlatVolumeFourier
import DropFormation.Manuscript.AppA.Lemma05FlatVolumeProfile
import DropFormation.Manuscript.AppA.Lemma05WallHolder
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Whole-space Littlewood-Paley Schauder estimates in Lemma A.5

Constructs the smooth radial dyadic partition of unity on Euclidean space,
proves the vanishing-moment Taylor convolution estimate against rescaled
annular Schwartz kernels, and establishes the whole-space Stokes Schauder
estimate and decay bounds for smooth compactly supported data.
-/

open MeasureTheory Metric Set Filter Topology
open scoped BigOperators ContDiff FourierTransform InnerProductSpace Interval LineDeriv SchwartzMap Topology

namespace DropFormation.Manuscript.AppA.Lemma05FlatVolumeSchauder

open Lemma05FlatVolumeAlgebra Lemma05FlatVolumeKernel Lemma05FlatVolumeFourier
open Lemma05FlatVolumeMoment Lemma05FlatVolumeProfile Lemma05WallHolder
open Lemma05Statement Lemma05ClosedPatchAlgebra

noncomputable section

/-! ## Smooth radial Littlewood-Paley partition of unity -/

section PartitionOfUnity

private def lpBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1
    rOut := 4
    rIn_pos := zero_lt_one
    rIn_lt_rOut := by norm_num }

/-- Smooth radial low-frequency cutoff equal to `1` on `closedBall 0 1` and supported
inside `closedBall 0 2`. -/
def lpCutoff (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lpBump (‖ξ‖ ^ 2)

theorem contDiff_lpCutoff (d : ℕ) : ContDiff ℝ ∞ (lpCutoff d) := by
  have hSq : (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 2) = fun ξ => ⟪ξ, ξ⟫_ℝ := by
    ext ξ; exact (real_inner_self_eq_norm_sq ξ).symm
  have hCd : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 2) := by
    rw [hSq]
    exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
  exact lpBump.contDiff.comp hCd

theorem lpCutoff_nonneg (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ lpCutoff d ξ :=
  lpBump.nonneg

theorem lpCutoff_le_one (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : lpCutoff d ξ ≤ 1 :=
  lpBump.le_one

theorem lpCutoff_eq_one {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1) :
    lpCutoff d ξ = 1 := by
  apply lpBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change ‖ξ‖ ^ 2 ≤ 1
  nlinarith [norm_nonneg ξ]

theorem lpCutoff_eq_zero {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)} (hξ : 2 ≤ ‖ξ‖) :
    lpCutoff d ξ = 0 := by
  apply lpBump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change 4 ≤ ‖ξ‖ ^ 2
  nlinarith [norm_nonneg ξ]

theorem tsupport_lpCutoff_subset (d : ℕ) :
    tsupport (lpCutoff d) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 := by
  refine closure_minimal (fun ξ hξ => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hξ (lpCutoff_eq_zero h.le)

theorem hasCompactSupport_lpCutoff (d : ℕ) : HasCompactSupport (lpCutoff d) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
    (fun _ hx => tsupport_lpCutoff_subset d (subset_closure hx))

/-- Complex-valued smooth radial annulus cutoff supported in `{1 ≤ ‖ξ‖ ≤ 4}`:
`lpAnnulus d ξ = lpCutoff d (2⁻¹ • ξ) - lpCutoff d ξ`. -/
def lpAnnulus (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((lpCutoff d ((2 : ℝ)⁻¹ • ξ) - lpCutoff d ξ : ℝ) : ℂ)

theorem contDiff_lpAnnulus (d : ℕ) : ContDiff ℝ ∞ (lpAnnulus d) :=
  Complex.ofRealCLM.contDiff.comp
    (((contDiff_lpCutoff d).comp (contDiff_id.const_smul ((2 : ℝ)⁻¹))).sub (contDiff_lpCutoff d))

theorem lpAnnulus_eq_zero_of_norm_le {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ‖ξ‖ ≤ 1) : lpAnnulus d ξ = 0 := by
  have h2 : ‖(2 : ℝ)⁻¹ • ξ‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_ofNat]
    linarith [norm_nonneg ξ]
  simp only [lpAnnulus, lpCutoff_eq_one hξ, lpCutoff_eq_one h2, sub_self, Complex.ofReal_zero]

theorem lpAnnulus_eq_zero_of_le_norm {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : (4 : ℝ) ≤ ‖ξ‖) : lpAnnulus d ξ = 0 := by
  have h1 : (2 : ℝ) ≤ ‖ξ‖ := by linarith
  have h2 : (2 : ℝ) ≤ ‖(2 : ℝ)⁻¹ • ξ‖ := by
    rw [norm_smul, norm_inv, Real.norm_ofNat]
    linarith
  simp only [lpAnnulus, lpCutoff_eq_zero h1, lpCutoff_eq_zero h2, sub_self, Complex.ofReal_zero]

theorem zero_notMem_tsupport_lpAnnulus (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∉ tsupport (lpAnnulus d) := by
  intro h0
  have hDisj : Disjoint (ball (0 : EuclideanSpace ℝ (Fin d)) 1) (Function.support (lpAnnulus d)) := by
    rw [Set.disjoint_left]
    intro ξ hξ hSupp
    exact hSupp (lpAnnulus_eq_zero_of_norm_le (mem_ball_zero_iff.mp hξ).le)
  exact Set.disjoint_left.mp (hDisj.closure_right isOpen_ball)
    (Metric.mem_ball_self zero_lt_one) h0

theorem tsupport_lpAnnulus_subset (d : ℕ) :
    tsupport (lpAnnulus d) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) 4 := by
  refine closure_minimal (fun ξ hξ => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hξ (lpAnnulus_eq_zero_of_le_norm h.le)

theorem hasCompactSupport_lpAnnulus (d : ℕ) : HasCompactSupport (lpAnnulus d) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 4)
    (fun _ hx => tsupport_lpAnnulus_subset d (subset_closure hx))

theorem lpPartition_telescope (d N : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (lpCutoff d ξ : ℂ) + ∑ n ∈ Finset.range N, lpAnnulus d (((2 : ℝ) ^ n)⁻¹ • ξ) =
      (lpCutoff d (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hSmul : (2 : ℝ)⁻¹ • (((2 : ℝ) ^ n)⁻¹ • ξ) = ((2 : ℝ) ^ (n + 1))⁻¹ • ξ := by
      rw [smul_smul, ← mul_inv, mul_comm (2 : ℝ) _, ← pow_succ]
    simp only [lpAnnulus, hSmul, Complex.ofReal_sub]
    ring

theorem lpPartition_eq_one {d N : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ‖ξ‖ ≤ (2 : ℝ) ^ N) :
    (lpCutoff d ξ : ℂ) + ∑ n ∈ Finset.range N, lpAnnulus d (((2 : ℝ) ^ n)⁻¹ • ξ) = 1 := by
  rw [lpPartition_telescope]
  have hNorm : ‖((2 : ℝ) ^ N)⁻¹ • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) N))]
    exact inv_mul_le_one_of_le₀ hξ (by positivity)
  rw [lpCutoff_eq_one hNorm, Complex.ofReal_one]

end PartitionOfUnity

/-! ## Weighted polynomial decay integrals on `ℝᵈ` and `ball 0 r` integrability -/

section WeightedDecayIntegrals

/-- On `EuclideanSpace ℝ (Fin d)` with `d ≥ 1` and `α < d`, `‖x‖ ^ (-α)` is integrable
on any Euclidean ball around `0`. -/
theorem integrableOn_ball_norm_neg_rpow {d : ℕ} (hd : 1 ≤ d) {α r : ℝ} (hα : α < d) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ (-α)) (ball 0 r) volume := by
  have hd_rank : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa only [finrank_euclideanSpace_fin] using hd
  have hα_rank : α < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa only [finrank_euclideanSpace_fin] using hα
  refine integrableOn_ball_of_norm_le_rpow hd_rank hα_rank (C := 1) ?_ ?_
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul]
  · exact (measurable_norm.pow_const (-α)).aestronglyMeasurable

/-- Any function bounded by `(1 + ‖x‖)⁻¹ ^ N` with `N ≥ d + 1` is integrable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_one_add_norm_inv_pow {d N : ℕ} (hN : d + 1 ≤ N) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => (1 + ‖x‖)⁻¹ ^ N) volume := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (N : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self d) hN)
  have h := integrable_one_add_norm (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hdim
  refine h.congr (Eventually.of_forall fun x => ?_)
  have hPos : 0 < 1 + ‖x‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)
  dsimp only
  rw [Real.rpow_neg hPos.le, Real.rpow_natCast, inv_pow]

end WeightedDecayIntegrals

/-! ## Vanishing-moment Taylor convolution estimate on `ℝᵈ` -/

section VanishingMomentConvolution

/-- For `g : E → ℂ` of class `C^{l, β}` with `0 < β < 1`, subtracting the degree-`l` Taylor
polynomial along `t ↦ g (x - t • y)` leaves a remainder bounded by `H * ‖y‖ ^ (l + β)`.
Every lower term `0 ≤ j ≤ l` is a `j`-linear form in `y`, hence a finite linear combination
of coordinate monomials `∏ r : Fin j, y (α r)`. -/
private theorem contDiff_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {l : ℕ} (hg : ContDiff ℝ l g) (x y : E) :
    ContDiff ℝ l (fun t : ℝ => g (x - t • y)) :=
  hg.comp (contDiff_const.sub (contDiff_id.smul contDiff_const))

private theorem iteratedDeriv_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {l : ℕ} (hg : ContDiff ℝ l g) (x y : E) {j : ℕ} (hj : j ≤ l) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ => g (x - s • y)) t =
      (-1 : ℝ) ^ j • iteratedFDeriv ℝ j g (x - t • y) (fun _ => y) := by
  let γ : ℝ → E := fun s => x - s • y
  have hγ_deriv (s : ℝ) : HasDerivAt γ (-y) s := by
    have h1 : HasDerivAt (fun r : ℝ => r • y) y s := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const y
    exact h1.const_sub x
  induction j generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    have hj_lt : (j : ℕ∞ω) < l := by exact_mod_cast Nat.lt_of_succ_le hj
    have hg_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ j g) (x - t • y) :=
      (hg.differentiable_iteratedFDeriv hj_lt) (x - t • y)
    have hFn : iteratedDeriv j (fun s : ℝ => g (x - s • y)) =
        fun s => (-1 : ℝ) ^ j • iteratedFDeriv ℝ j g (x - s • y) (fun _ => y) :=
      funext fun s => ih (Nat.le_of_succ_le hj) s
    rw [iteratedDeriv_succ, hFn]
    have hLine : HasDerivAt (fun s => iteratedFDeriv ℝ j g (x - s • y) (fun _ => y))
        ((fderiv ℝ (iteratedFDeriv ℝ j g) (x - t • y) (-y)) (fun _ => y)) t := by
      have h1 := hg_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℂ (fun _ => y)).hasFDerivAt.comp_hasDerivAt t h1
    have hScaled : HasDerivAt (fun s => (-1 : ℝ) ^ j • iteratedFDeriv ℝ j g (x - s • y) (fun _ => y))
        ((-1 : ℝ) ^ j • ((fderiv ℝ (iteratedFDeriv ℝ j g) (x - t • y) (-y)) (fun _ => y))) t :=
      hLine.const_smul ((-1 : ℝ) ^ j)
    have hFin : Fin.cons y (fun _ : Fin j => y) = fun _ : Fin (j + 1) => y := by
      ext i
      induction i using Fin.cases with
      | zero => rfl
      | succ _ => rfl
    rw [hScaled.deriv, fderiv_iteratedFDeriv]
    simp only [Function.comp_apply, map_neg, neg_apply,
      continuousMultilinearCurryLeftEquiv_apply, smul_neg]
    rw [hFin, ← neg_smul, neg_eq_neg_one_mul, ← pow_succ']

theorem taylor_remainder_ray_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {l : ℕ} {β H : ℝ} (hg : ContDiff ℝ l g) (hβ₀ : 0 ≤ β) (hH : 0 ≤ H)
    (hHolder : ∀ a b : E, ‖iteratedFDeriv ℝ l g a - iteratedFDeriv ℝ l g b‖ ≤ H * dist a b ^ β)
    (x y : E) :
    ‖g (x - y) - ∑ j ∈ Finset.range (l + 1),
        ((j.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ j) • iteratedFDeriv ℝ j g x (fun _ => y)‖ ≤
      H * ‖y‖ ^ ((l : ℝ) + β) := by
  let φ : ℝ → ℂ := fun t => g (x - t • y)
  have hφ : ContDiff ℝ l φ := contDiff_ray hg x y
  have hDeriv (j : ℕ) (hj : j ≤ l) (t : ℝ) :
      iteratedDeriv j φ t = (-1 : ℝ) ^ j • iteratedFDeriv ℝ j g (x - t • y) (fun _ => y) :=
    iteratedDeriv_ray hg x y hj t
  cases l with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
      pow_zero, mul_one, one_smul, iteratedFDeriv_zero_apply, Nat.cast_zero, zero_add]
    have h0 := hHolder (x - y) x
    have hDist : dist (x - y) x = ‖y‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    rw [hDist] at h0
    have hVal : ‖g (x - y) - g x‖ ≤ ‖iteratedFDeriv ℝ 0 g (x - y) - iteratedFDeriv ℝ 0 g x‖ := by
      simpa only [iteratedFDeriv_zero_apply, sub_apply,
        Fintype.prod_empty, mul_one] using
        (iteratedFDeriv ℝ 0 g (x - y) - iteratedFDeriv ℝ 0 g x).le_opNorm Fin.elim0
    exact hVal.trans h0
  | succ m =>
    have hU : UniqueDiffOn ℝ ([[(0 : ℝ), 1]]) := uniqueDiffOn_uIcc zero_ne_one
    have hφ_on : ContDiffOn ℝ ((m : ℕ∞ω) + 1) φ [[(0 : ℝ), 1]] := by
      simpa only [Nat.cast_add, Nat.cast_one] using hφ.contDiffOn
    have hTaylor := taylor_integral_remainder (f := φ) (x₀ := 0) (x := 1) (n := m) hφ_on
    have hIterEq : ∀ j ≤ m + 1, ∀ t ∈ ([[(0 : ℝ), 1]] : Set ℝ),
        iteratedDerivWithin j φ [[(0 : ℝ), 1]] t = iteratedDeriv j φ t := by
      intro j hj t ht
      have hj_le : (j : ℕ∞ω) ≤ (m + 1 : ℕ) := by exact_mod_cast hj
      exact iteratedDerivWithin_eq_iteratedDeriv hU (hφ.of_le hj_le).contDiffAt ht
    have hEval : taylorWithinEval φ m [[(0 : ℝ), 1]] 0 1 =
        ∑ j ∈ Finset.range (m + 1),
          ((j.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ j) • iteratedFDeriv ℝ j g x (fun _ => y) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ m + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [sub_zero, one_pow, mul_one, hIterEq j hj_le 0 (by simp), hDeriv j hj_le 0,
        zero_smul, sub_zero, smul_smul]
    let cTop : ℂ := iteratedDeriv (m + 1) φ 0
    have hScalar : (∫ t in (0 : ℝ)..1, (1 - t) ^ m / (Nat.factorial m : ℝ)) =
        ((m + 1).factorial : ℝ)⁻¹ := by
      have hSub := intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => u ^ m) 1 (a := 0) (b := 1)
      simp only [sub_zero, sub_self] at hSub
      rw [intervalIntegral.integral_div, hSub, integral_pow, zero_pow (Nat.succ_ne_zero m),
        one_pow, sub_zero, div_eq_mul_inv, Nat.factorial_succ, Nat.cast_mul, mul_inv,
        one_div, Nat.cast_add, Nat.cast_one]
    have hTopInt : (∫ t in (0 : ℝ)..1, ((1 - t) ^ m / (Nat.factorial m : ℝ)) • cTop) =
        (((m + 1).factorial : ℝ)⁻¹ * (-1 : ℝ) ^ (m + 1)) •
          iteratedFDeriv ℝ (m + 1) g x (fun _ => y) := by
      rw [intervalIntegral.integral_smul_const, hScalar]
      dsimp only [cTop]
      rw [hDeriv (m + 1) le_rfl 0, zero_smul, sub_zero, smul_smul]
    have hRemCont : ContinuousOn (fun t => iteratedDeriv (m + 1) φ t) [[(0 : ℝ), 1]] :=
      (hφ.continuous_iteratedDeriv (m + 1) le_rfl).continuousOn
    have hWCont : Continuous (fun t : ℝ => (1 - t) ^ m / (Nat.factorial m : ℝ)) :=
      ((continuous_const.sub continuous_id).pow m).div_const _
    have hRemInt : IntervalIntegrable (fun t => ((1 - t) ^ m / (Nat.factorial m : ℝ)) •
        iteratedDerivWithin (m + 1) φ [[(0 : ℝ), 1]] t) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hWCont.continuousOn.smul (hRemCont.congr fun t ht => ?_)
      exact hIterEq (m + 1) le_rfl t ht
    have hConstInt : IntervalIntegrable (fun t => ((1 - t) ^ m / (Nat.factorial m : ℝ)) • cTop) volume 0 1 :=
      (hWCont.smul continuous_const).continuousOn.intervalIntegrable
    have hDiffEq : φ 1 - ∑ j ∈ Finset.range (m + 2),
          ((j.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ j) • iteratedFDeriv ℝ j g x (fun _ => y) =
        ∫ t in (0 : ℝ)..1, ((1 - t) ^ m / (Nat.factorial m : ℝ)) •
          (iteratedDeriv (m + 1) φ t - cTop) := by
      rw [Finset.sum_range_succ, ← sub_sub, ← hEval, hTaylor, ← hTopInt,
        ← intervalIntegral.integral_sub hRemInt hConstInt]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [hIterEq (m + 1) le_rfl t ht, smul_sub]
    have hPhi1 : φ 1 = g (x - y) := by simp [φ]
    rw [← hPhi1, hDiffEq]
    have hNormBound : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖((1 - t) ^ m / (Nat.factorial m : ℝ)) • (iteratedDeriv (m + 1) φ t - cTop)‖ ≤
          ((1 - t) ^ m / (Nat.factorial m : ℝ)) * (H * ‖y‖ ^ (((m + 1 : ℕ) : ℝ) + β)) := by
      intro t ht
      have hw : 0 ≤ (1 - t) ^ m / (Nat.factorial m : ℝ) := div_nonneg (pow_nonneg (by linarith [ht.2]) m)
        (Nat.cast_nonneg _)
      rw [norm_smul, Real.norm_of_nonneg hw]
      refine mul_le_mul_of_nonneg_left ?_ hw
      dsimp only [cTop]
      rw [hDeriv (m + 1) le_rfl t, hDeriv (m + 1) le_rfl 0]
      change ‖(-1 : ℝ) ^ (m + 1) • iteratedFDeriv ℝ (m + 1) g (x - t • y) (fun _ => y) -
          (-1 : ℝ) ^ (m + 1) • iteratedFDeriv ℝ (m + 1) g (x - (0 : ℝ) • y) (fun _ => y)‖ ≤ _
      rw [zero_smul, sub_zero, ← smul_sub, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      change ‖(iteratedFDeriv ℝ (m + 1) g (x - t • y) -
          iteratedFDeriv ℝ (m + 1) g x) (fun _ => y)‖ ≤ _
      have hOp := (iteratedFDeriv ℝ (m + 1) g (x - t • y) -
          iteratedFDeriv ℝ (m + 1) g x).le_opNorm (fun _ : Fin (m + 1) => y)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hOp
      have hHol := hHolder (x - t • y) x
      have hDist : dist (x - t • y) x ≤ ‖y‖ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg y) ht.2
      have hPow : dist (x - t • y) x ^ β ≤ ‖y‖ ^ β :=
        Real.rpow_le_rpow dist_nonneg hDist hβ₀
      have hPowSplit : ‖y‖ ^ (((m + 1 : ℕ) : ℝ) + β) = ‖y‖ ^ β * ‖y‖ ^ (m + 1) := by
        by_cases hy0 : y = 0
        · subst hy0
          simp only [norm_zero]
          have hPos1 : ((m + 1 : ℕ) : ℝ) + β ≠ 0 := by positivity
          rw [Real.zero_rpow hPos1, zero_pow (Nat.succ_ne_zero m), mul_zero]
        · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          rw [Real.rpow_add hy_pos, Real.rpow_natCast, mul_comm]
      rw [hPowSplit]
      calc
        ‖(iteratedFDeriv ℝ (m + 1) g (x - t • y) - iteratedFDeriv ℝ (m + 1) g x)
            (fun _ => y)‖
            ≤ ‖iteratedFDeriv ℝ (m + 1) g (x - t • y) - iteratedFDeriv ℝ (m + 1) g x‖ *
                ‖y‖ ^ (m + 1) := hOp
        _ ≤ (H * dist (x - t • y) x ^ β) * ‖y‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hHol (pow_nonneg (norm_nonneg y) _)
        _ ≤ (H * ‖y‖ ^ β) * ‖y‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hH) (pow_nonneg (norm_nonneg y) _)
        _ = H * (‖y‖ ^ β * ‖y‖ ^ (m + 1)) := mul_assoc _ _ _
    have hIntLe := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
      (Filter.Eventually.of_forall fun t ht => hNormBound t ⟨ht.1.le, ht.2⟩)
      ((hWCont.mul_const (H * ‖y‖ ^ (((m + 1 : ℕ) : ℝ) + β))).continuousOn.intervalIntegrable)
    have hIntEq : (∫ t in (0 : ℝ)..1, ((1 - t) ^ m / (Nat.factorial m : ℝ)) * (H * ‖y‖ ^ (((m + 1 : ℕ) : ℝ) + β))) =
        ((m + 1).factorial : ℝ)⁻¹ * (H * ‖y‖ ^ (((m + 1 : ℕ) : ℝ) + β)) := by
      rw [intervalIntegral.integral_mul_const, hScalar]
    have hFacLe : ((m + 1).factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m + 1)))
    calc
      ‖∫ t in (0 : ℝ)..1, ((1 - t) ^ m / (Nat.factorial m : ℝ)) • (iteratedDeriv (m + 1) φ t - cTop)‖
          ≤ ((m + 1).factorial : ℝ)⁻¹ * (H * ‖y‖ ^ (((m + 1 : ℕ) : ℝ) + β)) :=
            hIntLe.trans_eq hIntEq
      _ ≤ 1 * (H * ‖y‖ ^ (((m + 1 : ℕ) : ℝ) + β)) :=
            mul_le_mul_of_nonneg_right hFacLe (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg y) _))
      _ = H * ‖y‖ ^ (((m + 1 : ℕ) : ℝ) + β) := one_mul _

private theorem dilate_integral_one_add_norm_inv_pow {d N : ℕ} (_hN : d + 1 ≤ N)
    {a : ℝ} (ha : 0 < a) :
    (∫ y : EuclideanSpace ℝ (Fin d), (1 + a * ‖y‖)⁻¹ ^ N) =
      a ^ (-(d : ℤ)) * ∫ z : EuclideanSpace ℝ (Fin d), (1 + ‖z‖)⁻¹ ^ N := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z => (1 + ‖z‖)⁻¹ ^ N
  have hEq : (fun y : EuclideanSpace ℝ (Fin d) => (1 + a * ‖y‖)⁻¹ ^ N) = fun y => f (a • y) := by
    ext y
    simp only [f, norm_smul, Real.norm_of_nonneg ha.le]
  rw [hEq, Measure.integral_comp_smul volume f a, finrank_euclideanSpace_fin,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le d)), smul_eq_mul, ← zpow_natCast, ← zpow_neg]

private theorem integrable_kernel_of_decay {d N : ℕ} {q : ℤ} {a B_K : ℝ} (ha : 0 < a)
    (hBK : 0 ≤ B_K) (hN : d + 1 ≤ N) {K : EuclideanSpace ℝ (Fin d) → ℂ}
    (hK_meas : AEStronglyMeasurable K volume)
    (hK_decay : ∀ y, ‖K y‖ ≤ B_K * a ^ ((d : ℤ) + q) / (1 + a * ‖y‖) ^ N) :
    Integrable K volume ∧
      (∫ y, ‖K y‖) ≤ (∫ z : EuclideanSpace ℝ (Fin d), (1 + ‖z‖)⁻¹ ^ N) * B_K * a ^ q := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y => (1 + a * ‖y‖)⁻¹ ^ N
  have hf_int : Integrable f volume := by
    have hEq : f = fun y => (1 + ‖a • y‖)⁻¹ ^ N := by
      ext y; simp only [f, norm_smul, Real.norm_of_nonneg ha.le]
    rw [hEq]
    exact (integrable_one_add_norm_inv_pow hN).comp_smul ha.ne'
  let M : ℝ := B_K * a ^ ((d : ℤ) + q)
  have hM : 0 ≤ M := mul_nonneg hBK (zpow_pos ha _).le
  have hBound : ∀ y, ‖K y‖ ≤ M * f y := fun y => by
    simpa only [M, f, div_eq_mul_inv, inv_pow] using hK_decay y
  have hK_int : Integrable K volume :=
    (hf_int.const_mul M).mono' hK_meas (Eventually.of_forall hBound)
  refine ⟨hK_int, ?_⟩
  have hIntLe : (∫ y, ‖K y‖) ≤ ∫ y, M * f y :=
    integral_mono hK_int.norm (hf_int.const_mul M) hBound
  rw [integral_const_mul, dilate_integral_one_add_norm_inv_pow hN ha] at hIntLe
  refine hIntLe.trans_eq ?_
  have hZpow : a ^ ((d : ℤ) + q) * a ^ (-(d : ℤ)) = a ^ q := by
    rw [← zpow_add₀ ha.ne', add_comm (d : ℤ) q, add_assoc, add_neg_cancel, add_zero]
  calc
    M * (a ^ (-(d : ℤ)) * ∫ z, (1 + ‖z‖)⁻¹ ^ N)
        = (∫ z, (1 + ‖z‖)⁻¹ ^ N) * B_K * (a ^ ((d : ℤ) + q) * a ^ (-(d : ℤ))) := by
            dsimp [M]; ring
    _ = _ := by rw [hZpow]

theorem convolution_le_of_decay {d N : ℕ} {q : ℤ} {a B_K B_g : ℝ}
    (ha : 0 < a) (hBK : 0 ≤ B_K) (hBg : 0 ≤ B_g) (hN : d + 1 ≤ N)
    {K g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hK_meas : AEStronglyMeasurable K volume)
    (hK_decay : ∀ y, ‖K y‖ ≤ B_K * a ^ ((d : ℤ) + q) / (1 + a * ‖y‖) ^ N)
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_bound : ∀ y, ‖g y‖ ≤ B_g) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => K y * g (x - y)) volume ∧
      ‖∫ y, K y * g (x - y)‖ ≤
        (∫ z : EuclideanSpace ℝ (Fin d), (1 + ‖z‖)⁻¹ ^ N) * B_K * a ^ q * B_g := by
  obtain ⟨hK_int, hK_l1⟩ := integrable_kernel_of_decay ha hBK hN hK_meas hK_decay
  have hg_sub_meas : AEStronglyMeasurable (fun y => g (x - y)) volume :=
    hg_meas.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hProd_int : Integrable (fun y => K y * g (x - y)) volume := by
    refine (hK_int.norm.mul_const B_g).mono' (hK_meas.mul hg_sub_meas) ?_
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg_bound (x - y)) (norm_nonneg _)
  refine ⟨hProd_int, ?_⟩
  have hNorm : ‖∫ y, K y * g (x - y)‖ ≤ ∫ y, ‖K y‖ * B_g := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono hProd_int.norm
      (hK_int.norm.mul_const B_g) fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg_bound (x - y)) (norm_nonneg _)
  rw [integral_mul_const] at hNorm
  exact hNorm.trans (mul_le_mul_of_nonneg_right hK_l1 hBg)

private theorem clm_diag_expand {d j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => EuclideanSpace ℝ (Fin d)) ℂ)
    (y : EuclideanSpace ℝ (Fin d)) :
    M (fun _ => y) =
      ∑ α : Fin j → Fin d,
        (∏ r : Fin j, inner ℝ y (EuclideanSpace.basisFun (Fin d) ℝ (α r))) •
          M (fun r => EuclideanSpace.basisFun (Fin d) ℝ (α r)) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hy : y = ∑ i : Fin d, (inner ℝ y (e i)) • e i := by
    ext k
    simp only [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hy]
  change M.toMultilinearMap (fun _ => ∑ i ∈ (Finset.univ : Finset (Fin d)), (inner ℝ y (e i)) • e i) = _
  rw [M.toMultilinearMap.map_sum_finset (g := fun _ i => (inner ℝ y (e i)) • e i)
    (A := fun _ => (Finset.univ : Finset (Fin d)))]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun α _ => ?_
  exact M.toMultilinearMap.map_smul_univ (fun r => inner ℝ y (e (α r))) (fun r => e (α r))

theorem convolution_le_of_decay_of_moments {d l : ℕ} (_hd : 1 ≤ d) {q : ℤ} {β a B_K B_g H : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (ha : 0 < a) (hBK : 0 ≤ B_K) (hBg : 0 ≤ B_g) (hH : 0 ≤ H)
    {K g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hK_meas : AEStronglyMeasurable K volume)
    (hK_decay : ∀ y, ‖K y‖ ≤ B_K * a ^ ((d : ℤ) + q) / (1 + a * ‖y‖) ^ (d + l + 2))
    (hMom : ∀ j ≤ l, ∀ v : Fin j → EuclideanSpace ℝ (Fin d),
      Integrable (fun y => (∏ r, inner ℝ y (v r)) • K y) volume ∧
      (∫ y, (∏ r, inner ℝ y (v r)) • K y) = 0)
    (hg_cd : ContDiff ℝ l g) (hg_meas : AEStronglyMeasurable g volume)
    (hg_bound : ∀ y, ‖g y‖ ≤ B_g)
    (hg_hold : ∀ a b, ‖iteratedFDeriv ℝ l g a - iteratedFDeriv ℝ l g b‖ ≤ H * dist a b ^ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => K y * g (x - y)) volume ∧
      ‖∫ y, K y * g (x - y)‖ ≤
        (∫ z : EuclideanSpace ℝ (Fin d), (1 + ‖z‖)⁻¹ ^ (d + 1)) * B_K * H *
          a ^ ((q : ℝ) - (l : ℝ) - β) := by
  have hConv := convolution_le_of_decay ha hBK hBg (by omega : d + 1 ≤ d + l + 2)
    hK_meas hK_decay hg_meas hg_bound x
  refine ⟨hConv.1, ?_⟩
  let poly (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
    ∑ j ∈ Finset.range (l + 1),
      ((j.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ j) • iteratedFDeriv ℝ j g x (fun _ => y)
  have hPolyZero : Integrable (fun y => K y * poly y) volume ∧ (∫ y, K y * poly y) = 0 := by
    have hTerm : ∀ j ∈ Finset.range (l + 1),
        Integrable (fun y => K y * (((j.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ j) •
          iteratedFDeriv ℝ j g x (fun _ => y))) volume ∧
        (∫ y, K y * (((j.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ j) •
          iteratedFDeriv ℝ j g x (fun _ => y))) = 0 := by
      intro j hj
      have hj_le : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let c : ℝ := (j.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ j
      let e := EuclideanSpace.basisFun (Fin d) ℝ
      have hExpand (y : EuclideanSpace ℝ (Fin d)) :
          K y * (c • iteratedFDeriv ℝ j g x (fun _ => y)) =
            ∑ α : Fin j → Fin d,
              (c • iteratedFDeriv ℝ j g x (fun r => e (α r))) *
                ((∏ r : Fin j, inner ℝ y (e (α r))) • K y) := by
        rw [clm_diag_expand (iteratedFDeriv ℝ j g x) y, Finset.smul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [Complex.real_smul]
        ring
      rw [show (fun y => K y * (((j.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ j) •
          iteratedFDeriv ℝ j g x (fun _ => y))) = _ from funext hExpand]
      have hIntα (α : Fin j → Fin d) :
          Integrable (fun y => (c • iteratedFDeriv ℝ j g x (fun r => e (α r))) *
            ((∏ r : Fin j, inner ℝ y (e (α r))) • K y)) volume :=
        (hMom j hj_le (fun r => e (α r))).1.const_mul _
      have hZeroα (α : Fin j → Fin d) :
          (∫ y, (c • iteratedFDeriv ℝ j g x (fun r => e (α r))) *
            ((∏ r : Fin j, inner ℝ y (e (α r))) • K y)) = 0 := by
        rw [integral_const_mul, (hMom j hj_le (fun r => e (α r))).2, mul_zero]
      exact ⟨integrable_finsetSum Finset.univ fun α _ => hIntα α,
        by rw [integral_finsetSum Finset.univ fun α _ => hIntα α]; exact Finset.sum_eq_zero fun α _ => hZeroα α⟩
    have hSumEq : (fun y => K y * poly y) = fun y => ∑ j ∈ Finset.range (l + 1),
        K y * (((j.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ j) • iteratedFDeriv ℝ j g x (fun _ => y)) := by
      ext y; dsimp only [poly]; rw [Finset.mul_sum]
    rw [hSumEq]
    refine ⟨integrable_finsetSum _ fun j hj => (hTerm j hj).1, ?_⟩
    rw [integral_finsetSum _ fun j hj => (hTerm j hj).1]
    exact Finset.sum_eq_zero fun j hj => (hTerm j hj).2
  have hSub : (∫ y, K y * g (x - y)) = ∫ y, K y * (g (x - y) - poly y) := by
    have hEq : (fun y => K y * (g (x - y) - poly y)) =
        fun y => K y * g (x - y) - K y * poly y := by
      ext y; ring
    rw [hEq, integral_sub hConv.1 hPolyZero.1, hPolyZero.2, sub_zero]
  rw [hSub]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y => (1 + a * ‖y‖)⁻¹ ^ (d + 1)
  have hf_int : Integrable f volume := by
    have hEq : f = fun y => (1 + ‖a • y‖)⁻¹ ^ (d + 1) := by
      ext y; simp only [f, norm_smul, Real.norm_of_nonneg ha.le]
    rw [hEq]
    exact (integrable_one_add_norm_inv_pow le_rfl).comp_smul ha.ne'
  let M : ℝ := B_K * H * a ^ ((q : ℝ) - (l : ℝ) - β) * a ^ (d : ℤ)
  have hBound : ∀ y, ‖K y * (g (x - y) - poly y)‖ ≤ M * f y := by
    intro y
    have hTay := taylor_remainder_ray_bound hg_cd hβ₀ hH hg_hold x y
    have hKy := hK_decay y
    have h1a : 1 ≤ 1 + a * ‖y‖ := by linarith [mul_nonneg ha.le (norm_nonneg y)]
    have ha_y_le : a * ‖y‖ ≤ 1 + a * ‖y‖ := by linarith
    have hPow_y : ‖y‖ ^ ((l : ℝ) + β) ≤
        a ^ (-((l : ℝ) + β)) * (1 + a * ‖y‖) ^ (l + 1) := by
      have hy_eq : ‖y‖ = a⁻¹ * (a * ‖y‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      conv_lhs => rw [hy_eq]
      rw [Real.mul_rpow (inv_pos.mpr ha).le (mul_nonneg ha.le (norm_nonneg y)),
        ← Real.rpow_neg_one a, ← Real.rpow_mul ha.le, neg_one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha.le _)
      calc
        (a * ‖y‖) ^ ((l : ℝ) + β) ≤ (1 + a * ‖y‖) ^ ((l : ℝ) + β) :=
            Real.rpow_le_rpow (mul_nonneg ha.le (norm_nonneg y)) ha_y_le (by linarith)
        _ ≤ (1 + a * ‖y‖) ^ ((l + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1a (by push_cast; linarith)
        _ = (1 + a * ‖y‖) ^ (l + 1) := Real.rpow_natCast _ _
    have hDen_pos : 0 < 1 + a * ‖y‖ := by positivity
    have hPow_div : (1 + a * ‖y‖) ^ (l + 1) / (1 + a * ‖y‖) ^ (d + l + 2) =
        (1 + a * ‖y‖)⁻¹ ^ (d + 1) := by
      rw [inv_pow, show d + l + 2 = (l + 1) + (d + 1) by ring, pow_add _ (l + 1) (d + 1),
        div_mul_eq_div_div, div_self (pow_ne_zero _ hDen_pos.ne'), one_div]
    have hCoeff : a ^ ((d : ℤ) + q) * a ^ (-((l : ℝ) + β)) =
        a ^ ((q : ℝ) - (l : ℝ) - β) * a ^ (d : ℤ) := by
      rw [← Real.rpow_intCast a ((d : ℤ) + q), ← Real.rpow_intCast a (d : ℤ),
        ← Real.rpow_add ha, ← Real.rpow_add ha]
      congr 1
      push_cast
      ring
    rw [norm_mul]
    calc
      ‖K y‖ * ‖g (x - y) - poly y‖
          ≤ (B_K * a ^ ((d : ℤ) + q) / (1 + a * ‖y‖) ^ (d + l + 2)) *
              (H * ‖y‖ ^ ((l : ℝ) + β)) :=
            mul_le_mul hKy hTay (norm_nonneg _) (div_nonneg (mul_nonneg hBK (zpow_pos ha _).le)
              (pow_nonneg hDen_pos.le _))
      _ = (B_K * H * a ^ ((d : ℤ) + q)) * (‖y‖ ^ ((l : ℝ) + β) / (1 + a * ‖y‖) ^ (d + l + 2)) := by
            ring
      _ ≤ (B_K * H * a ^ ((d : ℤ) + q)) *
            (a ^ (-((l : ℝ) + β)) * ((1 + a * ‖y‖) ^ (l + 1) / (1 + a * ‖y‖) ^ (d + l + 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hBK hH) (zpow_pos ha _).le)
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hPow_y (pow_nonneg hDen_pos.le _)
      _ = (B_K * H * (a ^ ((d : ℤ) + q) * a ^ (-((l : ℝ) + β)))) *
            (1 + a * ‖y‖)⁻¹ ^ (d + 1) := by rw [hPow_div]; ring
      _ = M * f y := by
            rw [hCoeff]
            dsimp only [M, f]
            ring
  have hDiffInt : Integrable (fun y => K y * (g (x - y) - poly y)) volume := by
    refine (hConv.1.sub hPolyZero.1).congr (Eventually.of_forall fun y => ?_)
    rw [Pi.sub_apply]
    ring
  have hIntNorm := (norm_integral_le_integral_norm _).trans
    (integral_mono hDiffInt.norm (hf_int.const_mul M) hBound)
  rw [integral_const_mul, dilate_integral_one_add_norm_inv_pow le_rfl ha] at hIntNorm
  refine hIntNorm.trans_eq ?_
  have hZpow : a ^ (d : ℤ) * a ^ (-(d : ℤ)) = 1 := by
    rw [← zpow_add₀ ha.ne', add_neg_cancel, zpow_zero]
  calc
    M * (a ^ (-(d : ℤ)) * ∫ z, (1 + ‖z‖)⁻¹ ^ (d + 1))
        = (∫ z, (1 + ‖z‖)⁻¹ ^ (d + 1)) * B_K * H * a ^ ((q : ℝ) - (l : ℝ) - β) *
            (a ^ (d : ℤ) * a ^ (-(d : ℤ))) := by dsimp [M]; ring
    _ = _ := by rw [hZpow, mul_one]

end VanishingMomentConvolution

end

end DropFormation.Manuscript.AppA.Lemma05FlatVolumeSchauder
