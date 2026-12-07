import DropFormation.Manuscript.AppA.Lemma05FlatVolumeSchauder
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion

/-!
# Whole-space Stokes solver and smooth compactly supported Schauder estimates

Connects the whole-space Fourier Stokes formulas (`Lemma05FlatVolumeFourier`)
and annular kernel decay (`Lemma05FlatVolumeProfile`, `Lemma05FlatVolumeMoment`)
with `Lemma05FlatVolumeSchauder` and `Lemma05WallHolder` to produce:
1. Extension of compactly supported `HolderData` on `ball 0 R₀` to global `ℝ³`.
2. Whole-space Stokes a priori `C^{k+1,β} × C^{k,β}` Schauder estimate for smooth
   compactly supported solutions.
3. Explicit whole-space Stokes solver `(v_vol, π_vol)` with `(1 + ‖x‖)⁻¹` /
   `(1 + ‖x‖)⁻²` spatial decay and `C^{k+1,β} × C^{k,β}` estimates.
-/

open MeasureTheory Metric Set Filter Topology
open scoped BigOperators ContDiff FourierTransform InnerProductSpace LineDeriv SchwartzMap Topology

namespace DropFormation.Manuscript.AppA.Lemma05FlatVolumeStokes

open Lemma05FlatVolumeAlgebra Lemma05FlatVolumeKernel Lemma05FlatVolumeFourier
open Lemma05FlatVolumeMoment Lemma05FlatVolumeProfile Lemma05FlatVolumeSchauder
open Lemma05WallHolder Lemma05Statement Lemma05ClosedPatchAlgebra

noncomputable section

/-! ## Compact-support extension of HolderData to all of Euclidean space -/

section CompactSupportExtension

theorem le_bound_everywhere_of_ae_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [NormedAddCommGroup F]
    {R B : ℝ} (hR : 0 < R) {f : E → F} (hfCont : Continuous f)
    (hSupp : tsupport f ⊆ ball 0 R)
    (hAe : ∀ᵐ x ∂volume.restrict (ball 0 R), ‖f x‖ ≤ B) :
    0 ≤ B ∧ ∀ x : E, ‖f x‖ ≤ B := by
  have hNonempty : (ball (0 : E) R).Nonempty := ⟨0, Metric.mem_ball_self hR⟩
  have hBall : ∀ x ∈ ball (0 : E) R, ‖f x‖ ≤ B := by
    intro x hx
    by_contra! hLt
    let U := ball (0 : E) R ∩ {y | B < ‖f y‖}
    have hUOpen : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const hfCont.norm)
    have hUPos : 0 < volume U := hUOpen.measure_pos volume ⟨x, hx, hLt⟩
    have hZero : volume.restrict (ball (0 : E) R) {y | ¬ ‖f y‖ ≤ B} = 0 := ae_iff.mp hAe
    have hMeasBad : MeasurableSet {y : E | ¬ ‖f y‖ ≤ B} :=
      (isClosed_le hfCont.norm continuous_const).measurableSet.compl
    rw [Measure.restrict_apply hMeasBad] at hZero
    have hSub : U ⊆ {y : E | ¬ ‖f y‖ ≤ B} ∩ ball (0 : E) R := fun y hy => ⟨not_le.mpr hy.2, hy.1⟩
    exact hUPos.ne' (measure_mono_null hSub hZero)
  have hB : 0 ≤ B := (norm_nonneg (f 0)).trans (hBall 0 (Metric.mem_ball_self hR))
  refine ⟨hB, fun x => ?_⟩
  by_cases hx : x ∈ ball 0 R
  · exact hBall x hx
  · have hNot : x ∉ tsupport f := fun hm => hx (hSupp hm)
    rw [image_eq_zero_of_notMem_tsupport hNot, norm_zero]
    exact hB

/-- If `g` is smooth on `ℝᵈ`, supported inside `ball 0 R`, and has `HolderData (ball 0 R) g l β B`,
then `iteratedFDeriv ℝ j g` (`j ≤ l`) and its `β`-Hölder increment satisfy the same `M, H`
bounds globally on all of `ℝᵈ`. -/
theorem global_holderBound_of_tsupport_ball {d l : ℕ} {R β B : ℝ} (hR : 0 < R)
    (hβ₀ : 0 ≤ β) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin d) → F} (hgCont : ContDiff ℝ l g)
    (hSupp : tsupport g ⊆ ball 0 R) (hHold : HolderData (ball 0 R) g l β B) :
    ∃ (M : ℕ → ℝ) (H : ℝ),
      (∀ j ≤ l, 0 ≤ M j) ∧ 0 ≤ H ∧ (∑ j ∈ Finset.range (l + 1), M j) + H ≤ B ∧
      (∀ j ≤ l, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M j) ∧
      (∀ x y, ‖iteratedFDeriv ℝ l g x - iteratedFDeriv ℝ l g y‖ ≤ H * dist x y ^ β) := by
  obtain ⟨J, M, H, hBd, hSum⟩ := hHold
  have hB_nn : 0 ≤ B :=
    (add_nonneg (Finset.sum_nonneg fun i hi =>
      hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) hBd.H_nonneg).trans hSum
  have hJ_zero_outside : ∀ j ≤ l, ∀ z : EuclideanSpace ℝ (Fin d),
      z ∉ ball 0 R → iteratedFDeriv ℝ j g z = 0 := by
    intro j hj z hz
    have hz_supp : z ∉ tsupport g := fun hm => hz (hSupp hm)
    have hz_open : {w | w ∉ tsupport g} ∈ 𝓝 z := (isClosed_tsupport g).isOpen_compl.mem_nhds hz_supp
    have hZero_nhds : ∀ n : ℕ, ∀ w ∉ tsupport g, iteratedFDeriv ℝ n g w = 0 := by
      intro n
      induction n with
      | zero =>
        intro w hw
        ext v
        simp [image_eq_zero_of_notMem_tsupport hw]
      | succ n ih =>
        intro w hw
        have hev : iteratedFDeriv ℝ n g =ᶠ[𝓝 w] 0 := by
          filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hw] with u hu
          exact ih u hu
        have hf0 : fderiv ℝ (iteratedFDeriv ℝ n g) w = 0 := hev.fderiv_eq.trans (fderiv_const_apply 0)
        ext v
        rw [iteratedFDeriv_succ_apply_left, hf0]
        simp
    exact hZero_nhds j z hz_supp
  have hJet_eq_ball : ∀ j ≤ l, EqOn (iteratedFDeriv ℝ j g) (J.jet j) (ball 0 R) := by
    intro j hj x hx
    have hj_le : (j : ℕ∞ω) ≤ l := by exact_mod_cast hj
    have hW := iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
      (hgCont.of_le hj_le).contDiffAt hx
    exact hW.symm.trans (J.agree j hj hx).symm
  have hJet_eq_cl : EqOn (iteratedFDeriv ℝ l g) (J.jet l) (closure (ball 0 R)) := by
    intro z hz
    have hNe : (𝓝[ball (0 : EuclideanSpace ℝ (Fin d)) R] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hz
    have hT1 : Tendsto (iteratedFDeriv ℝ l g) (𝓝[ball 0 R] z) (𝓝 (iteratedFDeriv ℝ l g z)) :=
      (hgCont.continuous_iteratedFDeriv le_rfl).continuousWithinAt
    have hT2 : Tendsto (J.jet l) (𝓝[ball 0 R] z) (𝓝 (J.jet l z)) :=
      (J.continuous l le_rfl z hz).mono_left (nhdsWithin_mono z subset_closure)
    exact tendsto_nhds_unique (hT1.congr' (eventually_nhdsWithin_of_forall fun _ hw =>
      hJet_eq_ball l le_rfl hw)) hT2
  refine ⟨M, H, fun j hj => hBd.M_nonneg j hj, hBd.H_nonneg, hSum, ?_, ?_⟩
  · intro j hj x
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R
    · rw [hJet_eq_ball j hj hx]
      exact hBd.jet_le j hj x (subset_closure hx)
    · rw [hJ_zero_outside j hj x hx, norm_zero]
      exact hBd.M_nonneg j hj
  · intro x y
    have hSegment : ∀ a b : EuclideanSpace ℝ (Fin d),
        a ∈ ball 0 R → b ∉ ball 0 R →
        ‖iteratedFDeriv ℝ l g a - iteratedFDeriv ℝ l g b‖ ≤ H * dist a b ^ β := by
      intro a b ha hb
      let φ : ℝ → ℝ := fun t => ‖(1 - t) • a + t • b‖
      have hφCont : ContinuousOn φ (Icc 0 1) :=
        ((continuous_const.sub continuous_id).smul continuous_const |>.add
          (continuous_id.smul continuous_const)).norm.continuousOn
      have hφ0 : φ 0 < R := by simpa [φ] using ha
      have hφ1 : R ≤ φ 1 := by simpa [φ, not_lt] using hb
      obtain ⟨t, ht, htz⟩ := intermediate_value_Icc zero_le_one hφCont ⟨hφ0.le, hφ1⟩
      let z : EuclideanSpace ℝ (Fin d) := (1 - t) • a + t • b
      have hzNorm : ‖z‖ = R := htz
      have hzNotBall : z ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R := by
        rw [mem_ball_zero_iff, hzNorm]
        exact lt_irrefl R
      have hzCl : z ∈ closure (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
        rw [closure_ball 0 hR.ne', mem_closedBall_zero_iff, hzNorm]
      have hzZero : J.jet l z = 0 := by
        rw [← hJet_eq_cl hzCl]
        exact hJ_zero_outside l le_rfl z hzNotBall
      have haCl : a ∈ closure (ball (0 : EuclideanSpace ℝ (Fin d)) R) := subset_closure ha
      have hDistAz : dist a z ≤ dist a b := by
        have hSub : a - z = t • (a - b) := by
          dsimp [z]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [dist_eq_norm, hSub, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
        exact mul_le_of_le_one_left dist_nonneg ht.2
      rw [hJ_zero_outside l le_rfl b hb, sub_zero, hJet_eq_ball l le_rfl ha, ← sub_zero (J.jet l a),
        ← hzZero]
      by_cases haz : a = z
      · rw [haz, hzZero, sub_zero, norm_zero]
        exact mul_nonneg hBd.H_nonneg (Real.rpow_nonneg dist_nonneg β)
      · refine (hBd.increment_le a haCl z hzCl haz).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDistAz hβ₀) hBd.H_nonneg
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R
    · by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R
      · by_cases hxy : x = y
        · subst hxy; simp; exact mul_nonneg hBd.H_nonneg (Real.rpow_nonneg le_rfl β)
        · rw [hJet_eq_ball l le_rfl hx, hJet_eq_ball l le_rfl hy]
          exact hBd.increment_le x (subset_closure hx) y (subset_closure hy) hxy
      · exact hSegment x y hx hy
    · by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R
      · simpa only [norm_sub_rev, dist_comm] using hSegment y x hy hx
      · rw [hJ_zero_outside l le_rfl x hx, hJ_zero_outside l le_rfl y hy, sub_self, norm_zero]
        exact mul_nonneg hBd.H_nonneg (Real.rpow_nonneg dist_nonneg β)

end CompactSupportExtension

/-! ## Coordinate derivatives and basis-norm estimates for `ClosedPatchJets` -/

section CoordinateJets

/-- Every `ContinuousMultilinearMap` on `Fin r → Cartesian` is bounded in operator norm
by the sum of norms on basis tuples `α : Fin r → Fin 3`. -/
theorem norm_clm_le_sum_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin r => Cartesian) F) :
    ‖M‖ ≤ ∑ α : Fin r → Fin 3, ‖M (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i))‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hv (i : Fin r) : v i = ∑ a : Fin 3, (inner ℝ (v i) (e a)) • e a := by
    ext k
    simp only [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hExpand : M v = ∑ α : Fin r → Fin 3,
      (∏ i : Fin r, inner ℝ (v i) (e (α i))) • M (fun i => e (α i)) := by
    conv_lhs => rw [show v = fun i => ∑ a ∈ (Finset.univ : Finset (Fin 3)),
      (inner ℝ (v i) (e a)) • e a from funext hv]
    change M.toMultilinearMap (fun i => ∑ a ∈ (Finset.univ : Finset (Fin 3)),
      (inner ℝ (v i) (e a)) • e a) = _
    rw [M.toMultilinearMap.map_sum_finset (g := fun i a => (inner ℝ (v i) (e a)) • e a)
      (A := fun _ => (Finset.univ : Finset (Fin 3))), Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact M.toMultilinearMap.map_smul_univ (fun i => inner ℝ (v i) (e (α i))) (fun i => e (α i))
  rw [hExpand]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_comm ‖M _‖ _]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
  have he : ‖e (α i)‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 (α i)
  exact (abs_real_inner_le_norm (v i) (e (α i))).trans (by rw [he, mul_one])

/-- Coordinate derivative along `α : Fin r → Fin 3` via nested `fderiv`. -/
def coordIterDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    (g : Cartesian → F) (α : Fin r → Fin 3) (x : Cartesian) : F :=
  iteratedFDeriv ℝ r g x (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i))

theorem iteratedFDeriv_schwartz_eq_lineDeriv (g : Symbol) :
    ∀ {r : ℕ} (v : Fin r → Space) (x : Space),
      iteratedFDeriv ℝ r (g : Space → ℂ) x v = (∂^{v} g) x := by
  intro r
  induction r with
  | zero =>
    intro v x
    simp [iteratedFDeriv_zero_apply]
  | succ r ih =>
    intro v x
    have hFn : (fun y : Space => iteratedFDeriv ℝ r (g : Space → ℂ) y (Fin.tail v)) =
        fun y => (∂^{Fin.tail v} g) y :=
      funext fun y => ih (Fin.tail v) y
    have hg_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ r (g : Space → ℂ)) x :=
      (g.smooth (r + 1 : ℕ)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self r) x
    have hApp : fderiv ℝ (fun y => iteratedFDeriv ℝ r (g : Space → ℂ) y (Fin.tail v)) x (v 0) =
        fderiv ℝ (iteratedFDeriv ℝ r (g : Space → ℂ)) x (v 0) (Fin.tail v) := by
      have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Space) ℂ (Fin.tail v)).hasFDerivAt.comp
        x hg_diff.hasFDerivAt
      change fderiv ℝ (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Space) ℂ (Fin.tail v) ∘
        iteratedFDeriv ℝ r (g : Space → ℂ)) x (v 0) = _
      rw [hL.fderiv]
      rfl
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    change _ = (∂_{v 0} (∂^{Fin.tail v} g)) x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change _ = fderiv ℝ (fun y => (∂^{Fin.tail v} g) y) x (v 0)
    rw [← hFn, hApp, fderiv_iteratedFDeriv, Function.comp_apply,
      continuousMultilinearCurryLeftEquiv_apply, Fin.cons_self_tail]

theorem coordIterDeriv_eq_lineDeriv {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgSupp : HasCompactSupport g) :
    let gC : Symbol :=
      hgSupp.comp_left Complex.ofReal_zero |>.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
    ∀ {r : ℕ} (α : Fin r → Fin 3) (x : Cartesian),
      (coordIterDeriv (F := ℝ) g α x : ℂ) =
        (∂^{fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i)} gC) x := by
  intro gC r α x
  have hComp : (gC : Cartesian → ℂ) = Complex.ofRealCLM ∘ g := rfl
  have hIter : iteratedFDeriv ℝ r (gC : Cartesian → ℂ) x =
      Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ r g x) := by
    rw [hComp]
    exact Complex.ofRealCLM.iteratedFDeriv_comp_left hg.contDiffAt (by simp)
  rw [← iteratedFDeriv_schwartz_eq_lineDeriv gC (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i)) x,
    hIter]
  rfl

end CoordinateJets

/-! ## Dyadic Fourier-multiplier blocks and low-frequency bounds on `ℝ³` -/

section DyadicMultiplierBlocks

/-- Product of Fourier coordinate multipliers `(I * ξ_{w_0}) ⋯ (I * ξ_{w_{r-1}})`. -/
def freqMono (w : List (Fin 3)) (ξ : Space) : ℂ :=
  ∏ i : Fin w.length, Complex.I * (ξ (w.get i) : ℂ)

theorem contDiff_freqMono (w : List (Fin 3)) : ContDiff ℝ ∞ (freqMono w) := by
  unfold freqMono
  have hAux (s : Finset (Fin w.length)) :
      ContDiff ℝ ∞ (fun ξ : Space => ∏ i ∈ s, Complex.I * (ξ (w.get i) : ℂ)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using contDiff_const
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj (w.get a)).contDiff)).mul ih
  exact hAux Finset.univ

theorem freqMono_smul (w : List (Fin 3)) (a : ℝ) (ξ : Space) :
    freqMono w (a • ξ) = (a : ℝ) ^ (w.length : ℤ) • freqMono w ξ := by
  simp only [freqMono, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hProd : (∏ i : Fin w.length, Complex.I * ((a : ℂ) * (ξ (w.get i) : ℂ))) =
      (a : ℂ) ^ w.length * ∏ i : Fin w.length, Complex.I * (ξ (w.get i) : ℂ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← mul_assoc, mul_comm (Complex.I ^ w.length) ((a : ℂ) ^ w.length),
      mul_assoc]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hProd]
  simp only [Complex.real_smul, zpow_natCast]
  push_cast
  rfl

theorem freqMono_norm_le (w : List (Fin 3)) (ξ : Space) :
    ‖freqMono w ξ‖ ≤ ‖ξ‖ ^ w.length := by
  unfold freqMono
  rw [norm_prod]
  calc
    ∏ i : Fin w.length, ‖Complex.I * (ξ (w.get i) : ℂ)‖
        ≤ ∏ _i : Fin w.length, ‖ξ‖ := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact PiLp.norm_apply_le ξ (w.get i)
    _ = ‖ξ‖ ^ w.length := by simp

theorem fourier_lineDerivOp_list (w : List (Fin 3)) (g : Symbol) (ζ : Space) :
    (𝓕 (∂^{fun i : Fin w.length => EuclideanSpace.basisFun (Fin 3) ℝ (w.get i)} g)) ζ =
      freqMono w (angular ζ) * (𝓕 g) ζ := by
  induction w generalizing g with
  | nil => simp [freqMono]
  | cons a w ih =>
    let v : Fin (a :: w).length → Space :=
      fun i => EuclideanSpace.basisFun (Fin 3) ℝ ((a :: w).get i)
    have hv0 : v 0 = EuclideanSpace.single a (1 : ℝ) := by
      ext k; simp [v, EuclideanSpace.basisFun_apply]
    have hTail : Fin.tail v = fun i : Fin w.length => EuclideanSpace.basisFun (Fin 3) ℝ (w.get i) := by
      ext i k; rfl
    have hEq : ∂^{v} g = ∂_{v 0} (∂^{Fin.tail v} g) := LineDeriv.iteratedLineDerivOp_succ_left v g
    rw [show (fun i : Fin (a :: w).length => EuclideanSpace.basisFun (Fin 3) ℝ ((a :: w).get i)) = v from rfl,
      hEq, hv0]
    change (𝓕 (derivative a (∂^{Fin.tail v} g))) ζ = _
    rw [fourier_derivative, hTail, ih g]
    simp only [freqMono, Fin.prod_univ_succ, List.length_cons, List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    ring

private def basisVel (i : Fin 3) : Fin 3 → ℂ := fun j => if j = i then 1 else 0
private def basisFlux (l i : Fin 3) : Fin 3 → Fin 3 → ℂ :=
  fun a b => if a = l ∧ b = i then 1 else 0

private theorem velocityForce_basis_expand (η : ℝ) (ξ : Space) (f : Fin 3 → ℂ) (j : Fin 3) :
    velocityForce η ξ f j = ∑ i : Fin 3, f i * velocityForce η ξ (basisVel i) j := by
  simp only [velocityForce, project, dot, basisVel, Fin.sum_univ_three]
  fin_cases j <;> simp <;> ring

private theorem velocityFlux_basis_expand (η : ℝ) (ξ : Space) (Φ : Fin 3 → Fin 3 → ℂ) (j : Fin 3) :
    velocityFlux η ξ Φ j =
      ∑ l : Fin 3, ∑ i : Fin 3, Φ l i * velocityFlux η ξ (basisFlux l i) j := by
  simp only [velocityFlux, project, dot, fluxContract, basisFlux, Fin.sum_univ_three]
  fin_cases j <;> simp <;> ring

private theorem velocityDivergence_basis_expand (ξ : Space) (d : ℂ) (j : Fin 3) :
    velocityDivergence ξ d j = d * velocityDivergence ξ 1 j := by
  simp only [velocityDivergence]; ring

private theorem pressureForce_basis_expand (ξ : Space) (f : Fin 3 → ℂ) :
    pressureForce ξ f = ∑ i : Fin 3, f i * pressureForce ξ (basisVel i) := by
  simp only [pressureForce, dot, basisVel, Fin.sum_univ_three]
  simp; ring

private theorem pressureFlux_basis_expand (ξ : Space) (Φ : Fin 3 → Fin 3 → ℂ) :
    pressureFlux ξ Φ =
      ∑ l : Fin 3, ∑ i : Fin 3, Φ l i * pressureFlux ξ (basisFlux l i) := by
  simp only [pressureFlux, dot, fluxContract, basisFlux, Fin.sum_univ_three]
  simp; ring

private theorem pressureDivergence_basis_expand (η : ℝ) (d : ℂ) :
    pressureDivergence η d = d * pressureDivergence η 1 := by
  simp only [pressureDivergence]; ring

private theorem norm_project_le_sum (ξ : Space) (v : Fin 3 → ℂ) (j : Fin 3) :
    ‖project ξ v j‖ ≤ ‖v j‖ + ∑ i : Fin 3, ‖v i‖ := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [project, dot, radiusSq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Complex.ofReal_zero, mul_zero, div_zero, sub_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · have hNormSq : ‖radiusSq ξ‖ = ‖ξ‖ ^ 2 := by
      simp [radiusSq]
    have hCoord (i : Fin 3) : ‖(ξ i : ℂ)‖ ≤ ‖ξ‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
    have hDot : ‖dot ξ v‖ ≤ ‖ξ‖ * ∑ i : Fin 3, ‖v i‖ := by
      unfold dot
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hCoord i) (norm_nonneg _)
    unfold project
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, norm_div, hNormSq, mul_div_assoc']
    have hPos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    calc
      ‖(ξ j : ℂ)‖ * ‖dot ξ v‖ / ‖ξ‖ ^ 2
          ≤ ‖ξ‖ * (‖ξ‖ * ∑ i : Fin 3, ‖v i‖) / ‖ξ‖ ^ 2 := by
            gcongr
            exact hCoord j
      _ = ∑ i : Fin 3, ‖v i‖ := by
            field_simp [hPos.ne']

theorem norm_basis_blocks_le {η : ℝ} (hη : 0 < η) {ξ : Space} (hξ : ξ ≠ 0) (l i j : Fin 3) :
    ‖velocityForce η ξ (basisVel i) j‖ ≤ (2 / η) * ‖ξ‖ ^ (-2 : ℤ) ∧
    ‖velocityFlux η ξ (basisFlux l i) j‖ ≤ (2 / η) * ‖ξ‖ ^ (-1 : ℤ) ∧
    ‖velocityDivergence ξ 1 j‖ ≤ 1 * ‖ξ‖ ^ (-1 : ℤ) ∧
    ‖pressureForce ξ (basisVel i)‖ ≤ 1 * ‖ξ‖ ^ (-1 : ℤ) ∧
    ‖pressureFlux ξ (basisFlux l i)‖ ≤ 1 * ‖ξ‖ ^ (0 : ℤ) ∧
    ‖pressureDivergence η 1‖ ≤ (2 * η) * ‖ξ‖ ^ (0 : ℤ) := by
  have hPos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hRad : ‖radiusSq ξ‖ = ‖ξ‖ ^ 2 := by simp [radiusSq]
  have hCoord (a : Fin 3) : ‖(ξ a : ℂ)‖ ≤ ‖ξ‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using PiLp.norm_apply_le ξ a
  have hBV : ∑ a : Fin 3, ‖basisVel i a‖ = 1 := by
    simp only [basisVel, Fin.sum_univ_three]
    fin_cases i <;> simp
  have hBVal : ‖basisVel i j‖ ≤ 1 := by
    simp only [basisVel]; split_ifs <;> norm_num
  have hFluxNorm (a : Fin 3) : ‖fluxContract ξ (basisFlux l i) a‖ ≤ ‖ξ‖ := by
    fin_cases l <;> fin_cases i <;> fin_cases a <;>
      simp [fluxContract, basisFlux] <;>
      try simpa only [Complex.norm_real, Real.norm_eq_abs] using hCoord _
  have hFluxSum : ∑ a : Fin 3, ‖fluxContract ξ (basisFlux l i) a‖ ≤ ‖ξ‖ := by
    fin_cases l <;> fin_cases i <;>
      simp [fluxContract, basisFlux, Fin.sum_univ_three] <;>
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hCoord _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [velocityForce, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le, hRad,
      zpow_neg, zpow_two, div_eq_mul_inv]
    have hProj := (norm_project_le_sum ξ (basisVel i) j).trans (add_le_add hBVal hBV.le)
    rw [show (1 + 1 : ℝ) = 2 by norm_num] at hProj
    calc
      ‖project ξ (basisVel i) j‖ * (η * ‖ξ‖ ^ 2)⁻¹
          ≤ 2 * (η * ‖ξ‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hProj (by positivity)
      _ = 2 / η * (‖ξ‖ ^ 2)⁻¹ := by rw [mul_inv, div_eq_mul_inv, mul_assoc]
      _ = 2 / η * (‖ξ‖ * ‖ξ‖)⁻¹ := by rw [sq]
  · rw [velocityFlux, norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hη.le, hRad, zpow_neg_one, div_eq_mul_inv]
    have hProj : ‖project ξ (fluxContract ξ (basisFlux l i)) j‖ ≤ 2 * ‖ξ‖ :=
      (norm_project_le_sum ξ _ j).trans
        (add_le_add (hFluxNorm j) hFluxSum |>.trans_eq (two_mul _).symm)
    calc
      ‖project ξ (fluxContract ξ (basisFlux l i)) j‖ * (η * ‖ξ‖ ^ 2)⁻¹
          ≤ (2 * ‖ξ‖) * (η * ‖ξ‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hProj (by positivity)
      _ = 2 / η * ‖ξ‖⁻¹ := by field_simp [hη.ne', hPos.ne']
  · rw [velocityDivergence, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      norm_one, mul_one, hRad, zpow_neg_one]
    calc
      ‖(ξ j : ℂ)‖ / ‖ξ‖ ^ 2 ≤ ‖ξ‖ / ‖ξ‖ ^ 2 :=
        div_le_div_of_nonneg_right (hCoord j) (sq_nonneg _)
      _ = 1 * ‖ξ‖⁻¹ := by field_simp [hPos.ne']
  · rw [pressureForce, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, hRad, zpow_neg_one]
    have hDot : ‖dot ξ (basisVel i)‖ ≤ ‖ξ‖ := by
      simp only [dot, basisVel, Fin.sum_univ_three]
      fin_cases i <;> simp <;> simpa only [Complex.norm_real, Real.norm_eq_abs] using hCoord _
    calc
      ‖dot ξ (basisVel i)‖ / ‖ξ‖ ^ 2 ≤ ‖ξ‖ / ‖ξ‖ ^ 2 :=
        div_le_div_of_nonneg_right hDot (sq_nonneg _)
      _ = 1 * ‖ξ‖⁻¹ := by field_simp [hPos.ne']
  · rw [pressureFlux, norm_div, hRad, zpow_zero, mul_one]
    have hDot : ‖dot ξ (fluxContract ξ (basisFlux l i))‖ ≤ ‖ξ‖ ^ 2 := by
      unfold dot
      calc
        ‖∑ a : Fin 3, (ξ a : ℂ) * fluxContract ξ (basisFlux l i) a‖
            ≤ ∑ a : Fin 3, ‖(ξ a : ℂ) * fluxContract ξ (basisFlux l i) a‖ := norm_sum_le _ _
        _ ≤ ∑ a : Fin 3, ‖ξ‖ * ‖fluxContract ξ (basisFlux l i) a‖ := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hCoord a) (norm_nonneg _)
        _ = ‖ξ‖ * ∑ a : Fin 3, ‖fluxContract ξ (basisFlux l i) a‖ := by rw [← Finset.mul_sum]
        _ ≤ ‖ξ‖ * ‖ξ‖ := mul_le_mul_of_nonneg_left hFluxSum (norm_nonneg _)
        _ = ‖ξ‖ ^ 2 := (sq _).symm
    exact div_le_one_of_le₀ hDot (sq_nonneg _)
  · rw [pressureDivergence, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hη.le, norm_one, zpow_zero, mul_one]

private def angularEquiv : Space ≃L[ℝ] Space where
  toFun ζ := (2 * Real.pi) • ζ
  invFun ξ := (2 * Real.pi)⁻¹ • ξ
  left_inv ζ := by dsimp only; rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  right_inv ξ := by dsimp only; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  map_add' x y := smul_add _ _ _
  map_smul' r x := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Inverse Fourier transform of an annular-cutoff homogeneous multiplier against a Schwartz
function equals spatial convolution with `angularInverse`. -/
theorem fourierInv_annular_mul_eq_conv {m : Space → ℂ} (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ)
    (w_ker : List (Fin 3)) (n : ℤ) (g : Symbol) (x : Space) :
    let χ_n : Space → ℂ := fun ξ => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ)
    let m_ker : Space → ℂ := fun ξ => freqMono w_ker ξ * m ξ
    (𝓕⁻ (fun ζ : Space => χ_n (angular ζ) * m_ker (angular ζ) * (𝓕 g) ζ)) x =
      ∫ y : Space, angularInverse (fun ξ => χ_n ξ * m_ker ξ) y * g (x - y) := by
  intro χ_n m_ker
  have hχ_cd : ContDiff ℝ ∞ χ_n :=
    (contDiff_lpAnnulus 3).comp (contDiff_id.const_smul (((2 : ℝ) ^ n)⁻¹))
  have hPos2n : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hχ_supp : HasCompactSupport χ_n :=
    (hasCompactSupport_lpAnnulus 3).comp_smul (inv_ne_zero hPos2n.ne')
  have hχ₀ : (0 : Space) ∉ tsupport χ_n := by
    intro h0
    have hDisj : Disjoint (ball (0 : Space) ((2 : ℝ) ^ n)) (Function.support χ_n) := by
      rw [Set.disjoint_left]
      intro ξ hξ hS
      apply hS
      apply lpAnnulus_eq_zero_of_norm_le
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPos2n.le)]
      exact inv_mul_le_one_of_le₀ (mem_ball_zero_iff.mp hξ).le hPos2n.le
    exact Set.disjoint_left.mp (hDisj.closure_right isOpen_ball) (Metric.mem_ball_self hPos2n) h0
  have hm_ker : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m_ker ξ := fun ξ hξ =>
    (contDiff_freqMono w_ker).contDiffAt.mul (hm ξ hξ)
  let M_sym : Symbol := cutoffSchwartz hχ_cd hχ_supp hχ₀ hm_ker
  have hL_eq (ζ : Space) : angularEquiv ζ = angular ζ := rfl
  let M_ang : Symbol := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularEquiv M_sym
  let K_sym : Symbol := 𝓕⁻ M_ang
  have hK_eq (y : Space) : (K_sym : Space → ℂ) y = angularInverse (fun ξ => χ_n ξ * m_ker ξ) y := by
    change ((𝓕⁻ M_ang : Symbol) : Space → ℂ) y = _
    rw [SchwartzMap.fourierInv_coe, angularInverse_eq_inverse_frequency_dilate]
    rfl
  have hConv := SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) K_sym g x
  have hFour (ζ : Space) : (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K_sym g)) ζ =
      χ_n (angular ζ) * m_ker (angular ζ) * (𝓕 g) ζ := by
    rw [SchwartzMap.fourier_convolution]
    change (𝓕 K_sym) ζ * (𝓕 g) ζ = _
    have hKM : 𝓕 K_sym = M_ang := FourierTransform.fourier_fourierInv_eq M_ang
    rw [hKM]
    change M_sym (angularEquiv ζ) * (𝓕 g) ζ = _
    rw [hL_eq]
    rfl
  calc
    (𝓕⁻ (fun ζ : Space => χ_n (angular ζ) * m_ker (angular ζ) * (𝓕 g) ζ)) x
        = (𝓕⁻ (fun ζ : Space =>
            (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K_sym g)) ζ)) x := by
            exact congrArg (fun F : Space → ℂ => 𝓕⁻ F x)
              (funext fun ζ => (hFour ζ).symm)
    _ = ((𝓕⁻ (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K_sym g)) : Symbol) :
          Space → ℂ) x := by
            rw [SchwartzMap.fourierInv_coe]
    _ = (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K_sym g) x := by
            rw [FourierTransform.fourierInv_fourier_eq]
    _ = MeasureTheory.convolution (K_sym : Space → ℂ) (g : Space → ℂ)
          (ContinuousLinearMap.mul ℂ ℂ) volume x := hConv
    _ = ∫ y : Space, angularInverse (fun ξ => χ_n ξ * m_ker ξ) y * g (x - y) := by
            rw [MeasureTheory.convolution_def]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            simp only [ContinuousLinearMap.mul_apply', hK_eq y]

/-- Annular block bound for `C^{l,β}` smooth compactly supported data `g`. -/
theorem annular_block_bound_holder {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (w_ker : List (Fin 3)) (l : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g : Symbol) {B_g H : ℝ},
      0 ≤ B_g → 0 ≤ H →
      (∀ y, ‖g y‖ ≤ B_g) →
      (∀ a b, ‖iteratedFDeriv ℝ l (g : Space → ℂ) a - iteratedFDeriv ℝ l (g : Space → ℂ) b‖ ≤
        H * dist a b ^ β) →
      ∀ x : Space,
        ‖(𝓕⁻ (fun ζ : Space => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ) *
            (freqMono w_ker (angular ζ) * m (angular ζ)) * (𝓕 g) ζ)) x‖ ≤
          C * H * ((2 : ℝ) ^ (((q + (w_ker.length : ℤ) : ℤ) : ℝ) - (l : ℝ) - β)) ^ n := by
  let m_ker : Space → ℂ := fun ξ => freqMono w_ker ξ * m ξ
  have hm_ker : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m_ker ξ := fun ξ hξ =>
    (contDiff_freqMono w_ker).contDiffAt.mul (hm ξ hξ)
  let q' : ℤ := q + (w_ker.length : ℤ)
  have hHom_ker : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m_ker (a • ξ) = a ^ q' • m_ker ξ := by
    intro a ha ξ hξ
    dsimp [m_ker, q']
    rw [freqMono_smul, hHom a ha ξ hξ, smul_mul_smul_comm, ← zpow_add₀ ha.ne',
      add_comm (w_ker.length : ℤ) q, Complex.real_smul, Complex.ofReal_zpow]
  obtain ⟨C_K, hCK, hDecay⟩ := angularInverse_actual_cutoff_decay (contDiff_lpAnnulus 3)
    (hasCompactSupport_lpAnnulus 3) (zero_notMem_tsupport_lpAnnulus 3) hm_ker q' hHom_ker (3 + l + 2)
  let C_mom : ℝ := ∫ z : Space, (1 + ‖z‖)⁻¹ ^ (3 + 1)
  have hCmom : 0 ≤ C_mom := integral_nonneg fun _ => by positivity
  refine ⟨C_mom * C_K, mul_nonneg hCmom hCK, fun n g B_g H hBg hH hgBd hgHold x => ?_⟩
  rw [← zpow_natCast (2 : ℝ) n, fourierInv_annular_mul_eq_conv hm w_ker (n : ℤ) g x]
  let χ_n : Space → ℂ := fun ξ => lpAnnulus 3 (((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ)
  have hPos2n : 0 < (2 : ℝ) ^ (n : ℤ) := zpow_pos (by norm_num) _
  have hχ_cd : ContDiff ℝ ∞ χ_n :=
    (contDiff_lpAnnulus 3).comp (contDiff_id.const_smul (((2 : ℝ) ^ (n : ℤ))⁻¹))
  have hχ_supp : HasCompactSupport χ_n :=
    (hasCompactSupport_lpAnnulus 3).comp_smul (inv_ne_zero hPos2n.ne')
  have hχ₀ : (0 : Space) ∉ tsupport χ_n := by
    intro h0
    have hDisj : Disjoint (ball (0 : Space) ((2 : ℝ) ^ (n : ℤ))) (Function.support χ_n) := by
      rw [Set.disjoint_left]
      intro ξ hξ hS
      apply hS
      apply lpAnnulus_eq_zero_of_norm_le
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPos2n.le)]
      exact inv_mul_le_one_of_le₀ (mem_ball_zero_iff.mp hξ).le hPos2n.le
    exact Set.disjoint_left.mp (hDisj.closure_right isOpen_ball) (Metric.mem_ball_self hPos2n) h0
  let M_sym : Symbol := cutoffSchwartz hχ_cd hχ_supp hχ₀ hm_ker
  have hM_zero : (M_sym : Space → ℂ) =ᶠ[𝓝 0] 0 := cutoffSchwartz_eventually_zero hχ_cd hχ_supp hχ₀ hm_ker
  have hMeas_K : AEStronglyMeasurable (angularInverse (fun ξ => χ_n ξ * m_ker ξ)) volume := by
    let K_sym : Symbol := 𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularEquiv M_sym)
    have hK_eq : (K_sym : Space → ℂ) = angularInverse (fun ξ => χ_n ξ * m_ker ξ) := by
      ext y
      change ((𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularEquiv M_sym) : Symbol) :
        Space → ℂ) y = _
      rw [SchwartzMap.fourierInv_coe, angularInverse_eq_inverse_frequency_dilate]
      rfl
    rw [← hK_eq]
    exact K_sym.continuous.aestronglyMeasurable
  have hMom : ∀ j ≤ l, ∀ v : Fin j → Space,
      Integrable (fun y => (∏ r, inner ℝ y (v r)) • angularInverse (fun ξ => χ_n ξ * m_ker ξ) y) volume ∧
      (∫ y, (∏ r, inner ℝ y (v r)) • angularInverse (fun ξ => χ_n ξ * m_ker ξ) y) = 0 := by
    intro j _ v
    exact angular_kernel_directionalMoment M_sym (notMem_tsupport_iff_eventuallyEq.mpr hM_zero) v
  have hBound := (convolution_le_of_decay_of_moments (d := 3) (l := l) (q := q') (by norm_num)
    hβ₀ hβ₁ hPos2n hCK hBg hH hMeas_K (fun y => by
      have hy := hDecay (n : ℤ) y
      rw [mul_comm (3 + q') (n : ℤ), zpow_mul] at hy
      simpa only [Nat.cast_ofNat] using hy)
    hMom (g.smooth l) g.continuous.aestronglyMeasurable hgBd hgHold x).2
  refine hBound.trans_eq ?_
  have hPowEq : ((2 : ℝ) ^ n) ^ ((q' : ℝ) - (l : ℝ) - β) =
      ((2 : ℝ) ^ ((q' : ℝ) - (l : ℝ) - β)) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
      mul_comm (n : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [zpow_natCast, hPowEq]

/-- Annular block bound for bounded compactly supported data `g` (without moment cancellation). -/
theorem annular_block_bound_bounded {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (w_ker : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g : Symbol) {B_g : ℝ},
      0 ≤ B_g → (∀ y, ‖g y‖ ≤ B_g) →
      ∀ x : Space,
        ‖(𝓕⁻ (fun ζ : Space => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ) *
            (freqMono w_ker (angular ζ) * m (angular ζ)) * (𝓕 g) ζ)) x‖ ≤
          C * B_g * ((2 : ℝ) ^ (q + (w_ker.length : ℤ))) ^ n := by
  let m_ker : Space → ℂ := fun ξ => freqMono w_ker ξ * m ξ
  have hm_ker : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m_ker ξ := fun ξ hξ =>
    (contDiff_freqMono w_ker).contDiffAt.mul (hm ξ hξ)
  let q' : ℤ := q + (w_ker.length : ℤ)
  have hHom_ker : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m_ker (a • ξ) = a ^ q' • m_ker ξ := by
    intro a ha ξ hξ
    dsimp [m_ker, q']
    rw [freqMono_smul, hHom a ha ξ hξ, smul_mul_smul_comm, ← zpow_add₀ ha.ne',
      add_comm (w_ker.length : ℤ) q, Complex.real_smul, Complex.ofReal_zpow]
  obtain ⟨C_K, hCK, hDecay⟩ := angularInverse_actual_cutoff_decay (contDiff_lpAnnulus 3)
    (hasCompactSupport_lpAnnulus 3) (zero_notMem_tsupport_lpAnnulus 3) hm_ker q' hHom_ker 4
  let C_dec : ℝ := ∫ z : Space, (1 + ‖z‖)⁻¹ ^ 4
  have hCdec : 0 ≤ C_dec := integral_nonneg fun _ => by positivity
  refine ⟨C_dec * C_K, mul_nonneg hCdec hCK, fun n g B_g hBg hgBd x => ?_⟩
  rw [← zpow_natCast (2 : ℝ) n, fourierInv_annular_mul_eq_conv hm w_ker (n : ℤ) g x]
  let χ_n : Space → ℂ := fun ξ => lpAnnulus 3 (((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ)
  have hPos2n : 0 < (2 : ℝ) ^ (n : ℤ) := zpow_pos (by norm_num) _
  have hχ_cd : ContDiff ℝ ∞ χ_n :=
    (contDiff_lpAnnulus 3).comp (contDiff_id.const_smul (((2 : ℝ) ^ (n : ℤ))⁻¹))
  have hχ_supp : HasCompactSupport χ_n :=
    (hasCompactSupport_lpAnnulus 3).comp_smul (inv_ne_zero hPos2n.ne')
  have hχ₀ : (0 : Space) ∉ tsupport χ_n := by
    intro h0
    have hDisj : Disjoint (ball (0 : Space) ((2 : ℝ) ^ (n : ℤ))) (Function.support χ_n) := by
      rw [Set.disjoint_left]
      intro ξ hξ hS
      apply hS
      apply lpAnnulus_eq_zero_of_norm_le
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPos2n.le)]
      exact inv_mul_le_one_of_le₀ (mem_ball_zero_iff.mp hξ).le hPos2n.le
    exact Set.disjoint_left.mp (hDisj.closure_right isOpen_ball) (Metric.mem_ball_self hPos2n) h0
  let M_sym : Symbol := cutoffSchwartz hχ_cd hχ_supp hχ₀ hm_ker
  have hMeas_K : AEStronglyMeasurable (angularInverse (fun ξ => χ_n ξ * m_ker ξ)) volume := by
    let K_sym : Symbol := 𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularEquiv M_sym)
    have hK_eq : (K_sym : Space → ℂ) = angularInverse (fun ξ => χ_n ξ * m_ker ξ) := by
      ext y
      change ((𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularEquiv M_sym) : Symbol) :
        Space → ℂ) y = _
      rw [SchwartzMap.fourierInv_coe, angularInverse_eq_inverse_frequency_dilate]
      rfl
    rw [← hK_eq]
    exact K_sym.continuous.aestronglyMeasurable
  have hBound := (convolution_le_of_decay (d := 3) (N := 4) (q := q') hPos2n hCK hBg le_rfl
    hMeas_K (fun y => by
      have hy := hDecay (n : ℤ) y
      rw [mul_comm (3 + q') (n : ℤ), zpow_mul] at hy
      simpa only [Nat.cast_ofNat] using hy) g.continuous.aestronglyMeasurable hgBd x).2
  refine hBound.trans_eq ?_
  have hPowEq : ((2 : ℝ) ^ (n : ℤ)) ^ q' = ((2 : ℝ) ^ q') ^ n := by
    rw [zpow_natCast, ← zpow_natCast (2 : ℝ) n, ← zpow_mul, mul_comm (n : ℤ) q', zpow_mul,
      zpow_natCast]
  rw [hPowEq]
  ring

end DyadicMultiplierBlocks

/-! ## Low-frequency bounds, full dyadic reconstruction, Hölder & decay estimates -/

section LowFreqAndFullMultiplier

private theorem continuous_angular : Continuous angular :=
  (continuous_const (y := (2 * Real.pi : ℝ))).smul continuous_id

private theorem lpCutoff_angular_eq_zero {ζ : Space} (hζ : Real.pi⁻¹ ≤ ‖ζ‖) :
    lpCutoff 3 (angular ζ) = 0 := by
  apply lpCutoff_eq_zero
  change 2 ≤ ‖(2 * Real.pi) • ζ‖
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    (2 : ℝ) = (2 * Real.pi) * Real.pi⁻¹ := by field_simp [Real.pi_ne_zero]
    _ ≤ (2 * Real.pi) * ‖ζ‖ := by gcongr

private theorem norm_fourier_schwartz_le (g : Symbol) (ζ : Space) :
    ‖(𝓕 g) ζ‖ ≤ ∫ y : Space, ‖g y‖ := by
  change ‖𝓕 (g : Space → ℂ) ζ‖ ≤ _
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]

private theorem l1Norm_le_of_tsupport_ball {R₀ B_g : ℝ}
    {g : Symbol} (hSupp : tsupport (g : Space → ℂ) ⊆ ball 0 R₀) (hBd : ∀ y, ‖g y‖ ≤ B_g) :
    ∫ y : Space, ‖g y‖ ≤ volume.real (ball (0 : Space) R₀) * B_g := by
  have hInt : Integrable (fun y : Space => ‖g y‖) := g.integrable.norm
  have hEq : (fun y : Space => ‖g y‖) =
      (ball (0 : Space) R₀).indicator (fun y => ‖g y‖) := by
    ext y
    by_cases hy : y ∈ ball (0 : Space) R₀
    · simp [hy]
    · have hNot : y ∉ tsupport (g : Space → ℂ) := fun hm => hy (hSupp hm)
      rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hNot, norm_zero]
  rw [hEq, integral_indicator measurableSet_ball]
  calc
    ∫ y in ball (0 : Space) R₀, ‖g y‖
        ≤ ∫ _ in ball (0 : Space) R₀, B_g := by
          refine setIntegral_mono_on (hInt.integrableOn) (integrableOn_const (hs := measure_ball_lt_top.ne))
            measurableSet_ball fun y _ => hBd y
    _ = volume.real (ball (0 : Space) R₀) * B_g := by
          rw [setIntegral_const, smul_eq_mul]

theorem hom_multiplier_norm_le {m : Space → ℂ} (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ)
    {q : ℤ} (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ) :
    ∃ C_m : ℝ, 0 ≤ C_m ∧ ∀ ξ : Space, ξ ≠ 0 → ‖m ξ‖ ≤ C_m * ‖ξ‖ ^ q := by
  have hContSphere : ContinuousOn (fun ξ : Space => ‖m ξ‖) (sphere (0 : Space) 1) := by
    intro ξ hξ
    have hNe : ξ ≠ 0 := by
      intro h0
      have hNorm := mem_sphere_zero_iff_norm.mp hξ
      rw [h0, norm_zero] at hNorm
      norm_num at hNorm
    exact (hm ξ hNe).continuousAt.norm.continuousWithinAt
  obtain ⟨ξ₀, _, hMax⟩ := (isCompact_sphere (0 : Space) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hContSphere
  refine ⟨‖m ξ₀‖, norm_nonneg _, fun ξ hξ => ?_⟩
  have hPos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let u : Space := ‖ξ‖⁻¹ • ξ
  have huSphere : u ∈ sphere (0 : Space) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hPos.ne']
  have huNe : u ≠ 0 := by
    intro h0
    have := mem_sphere_zero_iff_norm.mp huSphere
    simp [h0] at this
  have hScale : m ξ = ‖ξ‖ ^ q • m u := by
    have hEq : ξ = ‖ξ‖ • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hPos.ne', one_smul]
    conv_lhs => rw [hEq, hHom ‖ξ‖ hPos u huNe]
  rw [hScale, norm_smul, Real.norm_of_nonneg (zpow_nonneg hPos.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hMax huSphere) (zpow_nonneg hPos.le _)

theorem ae_ne_zero_space : ∀ᵐ ζ : Space ∂volume, ζ ≠ 0 := by
  rw [ae_iff]
  simp [measure_singleton]

private theorem aesm_multiplier {m : Space → ℂ} (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) :
    AEStronglyMeasurable (fun ζ : Space => m (angular ζ)) volume := by
  have hCont : ContinuousOn (fun ζ : Space => m (angular ζ)) ({0} : Set Space)ᶜ := by
    intro ζ hζ
    have hNe : ζ ≠ 0 := by simpa using hζ
    have hAng : angular ζ ≠ 0 := by
      intro h0
      apply hNe
      simpa only [angular, smul_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero,
        or_self, false_or] using h0
    exact ((hm (angular ζ) hAng).continuousAt.comp
      continuous_angular.continuousAt).continuousWithinAt
  have hSub : AEStronglyMeasurable (({0} : Set Space)ᶜ.indicator (fun ζ => m (angular ζ))) volume :=
    (aestronglyMeasurable_indicator_iff (μ := volume)
      isClosed_singleton.isOpen_compl.measurableSet).mpr
      (hCont.aestronglyMeasurable isClosed_singleton.isOpen_compl.measurableSet)
  refine hSub.congr ?_
  filter_upwards [ae_ne_zero_space] with ζ hζ
  rw [Set.indicator_of_mem (by simpa using hζ)]

theorem lowFreq_multiplier_integrable {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (r : ℕ) :
    ∃ C_r : ℝ, 0 ≤ C_r ∧ ∀ (g : Symbol),
      Integrable (fun ζ : Space => ‖ζ‖ ^ r * ‖lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ‖) ∧
      ∫ ζ : Space, ‖ζ‖ ^ r * ‖lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ‖ ≤
        C_r * ∫ y : Space, ‖g y‖ := by
  obtain ⟨C_m, hCm, hmBd⟩ := hom_multiplier_norm_le hm hHom
  have hExp : -(q : ℝ) < (3 : ℕ) := by exact_mod_cast (by linarith : -q < (3 : ℤ))
  have hBallInt : IntegrableOn (fun ζ : Space => ‖ζ‖ ^ (q : ℝ)) (ball (0 : Space) Real.pi⁻¹) := by
    simpa only [neg_neg] using
      integrableOn_ball_norm_neg_rpow (d := 3) (r := Real.pi⁻¹) (by norm_num) hExp
  have hIndInt : Integrable
      ((ball (0 : Space) Real.pi⁻¹).indicator (fun ζ : Space => ‖ζ‖ ^ (q : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hBallInt
  let K : ℝ := (Real.pi⁻¹) ^ r * C_m * (2 * Real.pi) ^ q
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (pow_nonneg (by positivity) r) hCm) (zpow_nonneg (by positivity) q)
  let C_r : ℝ := K * ∫ ζ in ball (0 : Space) Real.pi⁻¹, ‖ζ‖ ^ (q : ℝ)
  have hCr : 0 ≤ C_r := mul_nonneg hK
    (setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨C_r, hCr, fun g => ?_⟩
  let I_g : ℝ := ∫ y : Space, ‖g y‖
  have hIg_nn : 0 ≤ I_g := integral_nonneg fun _ => norm_nonneg _
  have hM : AEStronglyMeasurable
      (fun ζ : Space => ‖ζ‖ ^ r * ‖lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ‖) volume := by
    have hCut : Continuous (fun ζ : Space => (lpCutoff 3 (angular ζ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((contDiff_lpCutoff 3).continuous.comp continuous_angular)
    have hFg : Continuous (fun ζ : Space => (𝓕 g) ζ) := (𝓕 g).continuous
    exact ((continuous_norm.pow r).aestronglyMeasurable.mul
      (((hCut.aestronglyMeasurable.mul (aesm_multiplier hm)).mul hFg.aestronglyMeasurable).norm))
  have hDom : ∀ᵐ ζ : Space ∂volume,
      ‖‖ζ‖ ^ r * ‖lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ‖‖ ≤
        (K * I_g) * (ball (0 : Space) Real.pi⁻¹).indicator (fun ζ : Space => ‖ζ‖ ^ (q : ℝ)) ζ := by
    filter_upwards [ae_ne_zero_space] with ζ hζ
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    by_cases hMem : ζ ∈ ball (0 : Space) Real.pi⁻¹
    · rw [Set.indicator_of_mem hMem]
      have hNormLt : ‖ζ‖ ≤ Real.pi⁻¹ := (mem_ball_zero_iff.mp hMem).le
      have hAngNe : angular ζ ≠ 0 := by
        intro h0
        apply hζ
        simpa only [angular, smul_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero,
          or_self, false_or] using h0
      have hmZ : ‖m (angular ζ)‖ ≤ C_m * (2 * Real.pi) ^ q * ‖ζ‖ ^ (q : ℝ) := by
        refine (hmBd (angular ζ) hAngNe).trans_eq ?_
        change C_m * ‖(2 * Real.pi) • ζ‖ ^ q = _
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_zpow, Real.rpow_intCast]
        ring
      have hCutBd : ‖(lpCutoff 3 (angular ζ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (lpCutoff_nonneg 3 _)]
        exact lpCutoff_le_one 3 _
      have hFgBd : ‖(𝓕 g) ζ‖ ≤ I_g := norm_fourier_schwartz_le g ζ
      calc
        ‖ζ‖ ^ r * ‖lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ‖
            ≤ (Real.pi⁻¹) ^ r * (‖(lpCutoff 3 (angular ζ) : ℂ)‖ * ‖m (angular ζ)‖ * ‖(𝓕 g) ζ‖) := by
              gcongr
              rw [norm_mul, norm_mul]
        _ ≤ (Real.pi⁻¹) ^ r * (1 * (C_m * (2 * Real.pi) ^ q * ‖ζ‖ ^ (q : ℝ)) * I_g) := by
              gcongr
        _ = (K * I_g) * ‖ζ‖ ^ (q : ℝ) := by dsimp [K]; ring
    · have hOut : Real.pi⁻¹ ≤ ‖ζ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hMem)
      rw [Set.indicator_of_notMem hMem, lpCutoff_angular_eq_zero hOut]
      simp
  have hInt : Integrable
      (fun ζ : Space => ‖ζ‖ ^ r * ‖lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ‖) volume :=
    (hIndInt.const_mul (K * I_g)).mono' hM hDom
  refine ⟨hInt, ?_⟩
  calc
    ∫ ζ : Space, ‖ζ‖ ^ r * ‖lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ‖
        ≤ ∫ ζ : Space, (K * I_g) *
            (ball (0 : Space) Real.pi⁻¹).indicator (fun ζ : Space => ‖ζ‖ ^ (q : ℝ)) ζ := by
          refine integral_mono_ae hInt (hIndInt.const_mul (K * I_g)) ?_
          filter_upwards [hDom] with ζ hζ
          exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hζ)
    _ = C_r * I_g := by
          rw [integral_const_mul, integral_indicator measurableSet_ball]
          dsimp [C_r]
          ring

theorem full_multiplier_integrable {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) (r : ℕ) :
    Integrable (fun ζ : Space => ‖ζ‖ ^ r * ‖m (angular ζ) * (𝓕 g) ζ‖) volume := by
  obtain ⟨C_m, hCm, hmBd⟩ := hom_multiplier_norm_le hm hHom
  have hExp : -(q : ℝ) < (3 : ℕ) := by exact_mod_cast (by linarith : -q < (3 : ℤ))
  have hBallPow : IntegrableOn (fun ζ : Space => ‖ζ‖ ^ (q : ℝ)) (ball (0 : Space) Real.pi⁻¹) := by
    simpa only [neg_neg] using
      integrableOn_ball_norm_neg_rpow (d := 3) (r := Real.pi⁻¹) (by norm_num) hExp
  have hM : AEStronglyMeasurable (fun ζ : Space => ‖ζ‖ ^ r * ‖m (angular ζ) * (𝓕 g) ζ‖) volume :=
    ((continuous_norm.pow r).aestronglyMeasurable.mul
      ((aesm_multiplier hm).mul (𝓕 g).continuous.aestronglyMeasurable).norm)
  have hOnBall : IntegrableOn
      (fun ζ : Space => ‖ζ‖ ^ r * ‖m (angular ζ) * (𝓕 g) ζ‖) (ball (0 : Space) Real.pi⁻¹) := by
    let I_g := ∫ y : Space, ‖g y‖
    have hIg_nn : 0 ≤ I_g := integral_nonneg fun _ => norm_nonneg _
    let K := (Real.pi⁻¹) ^ r * C_m * (2 * Real.pi) ^ q * I_g
    refine (hBallPow.const_mul K).mono' hM.restrict ?_
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [ae_ne_zero_space] with ζ hζ hMem
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    have hAngNe : angular ζ ≠ 0 := by
      intro h0
      apply hζ
      simpa only [angular, smul_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero,
        or_self, false_or] using h0
    have hNormLt : ‖ζ‖ ≤ Real.pi⁻¹ := (mem_ball_zero_iff.mp hMem).le
    have hmZ : ‖m (angular ζ)‖ ≤ C_m * (2 * Real.pi) ^ q * ‖ζ‖ ^ (q : ℝ) := by
      refine (hmBd (angular ζ) hAngNe).trans_eq ?_
      change C_m * ‖(2 * Real.pi) • ζ‖ ^ q = _
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_zpow, Real.rpow_intCast]
      ring
    calc
      ‖ζ‖ ^ r * ‖m (angular ζ) * (𝓕 g) ζ‖
          ≤ (Real.pi⁻¹) ^ r * (‖m (angular ζ)‖ * ‖(𝓕 g) ζ‖) := by
            rw [norm_mul]; gcongr
      _ ≤ (Real.pi⁻¹) ^ r * ((C_m * (2 * Real.pi) ^ q * ‖ζ‖ ^ (q : ℝ)) * I_g) := by
            gcongr; exact norm_fourier_schwartz_le g ζ
      _ = K * ‖ζ‖ ^ (q : ℝ) := by dsimp [K]; ring
  have hCompl : IntegrableOn
      (fun ζ : Space => ‖ζ‖ ^ r * ‖m (angular ζ) * (𝓕 g) ζ‖) (ball (0 : Space) Real.pi⁻¹)ᶜ := by
    rcases le_or_gt 0 q with hq0 | hqNeg
    · have hPowInt : Integrable (fun ζ : Space => ‖ζ‖ ^ (r + q.toNat) * ‖(𝓕 g) ζ‖) volume :=
        (𝓕 g).integrable_pow_mul volume (r + q.toNat)
      let K' : ℝ := C_m * (2 * Real.pi) ^ q
      have hK' : 0 ≤ K' := mul_nonneg hCm (zpow_nonneg (by positivity) q)
      refine (hPowInt.const_mul K').integrableOn.mono' hM.restrict ?_
      rw [ae_restrict_iff' measurableSet_ball.compl]
      filter_upwards [ae_ne_zero_space] with ζ hζ _
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
      have hAngNe : angular ζ ≠ 0 := by
        intro h0
        apply hζ
        simpa only [angular, smul_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero,
          or_self, false_or] using h0
      have hmZ : ‖m (angular ζ)‖ ≤ K' * ‖ζ‖ ^ q.toNat := by
        refine (hmBd (angular ζ) hAngNe).trans_eq ?_
        change C_m * ‖(2 * Real.pi) • ζ‖ ^ q = _
        have hqEq : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_zpow, ← hqEq, zpow_natCast,
          zpow_natCast]
        dsimp [K']
        rw [← zpow_natCast (2 * Real.pi) q.toNat, hqEq]
        ring
      calc
        ‖ζ‖ ^ r * ‖m (angular ζ) * (𝓕 g) ζ‖
            = ‖ζ‖ ^ r * (‖m (angular ζ)‖ * ‖(𝓕 g) ζ‖) := by rw [norm_mul]
        _ ≤ ‖ζ‖ ^ r * ((K' * ‖ζ‖ ^ q.toNat) * ‖(𝓕 g) ζ‖) := by gcongr
        _ = K' * (‖ζ‖ ^ (r + q.toNat) * ‖(𝓕 g) ζ‖) := by rw [pow_add]; ring
    · have hPowInt : Integrable (fun ζ : Space => ‖ζ‖ ^ r * ‖(𝓕 g) ζ‖) volume :=
        (𝓕 g).integrable_pow_mul volume r
      let K' : ℝ := C_m * (2 * Real.pi) ^ q * Real.pi ^ q.natAbs
      have hK' : 0 ≤ K' := mul_nonneg (mul_nonneg hCm (zpow_nonneg (by positivity) q)) (by positivity)
      refine (hPowInt.const_mul K').integrableOn.mono' hM.restrict ?_
      rw [ae_restrict_iff' measurableSet_ball.compl]
      filter_upwards [ae_ne_zero_space] with ζ hζ hMem
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
      have hOut : Real.pi⁻¹ ≤ ‖ζ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hMem)
      have hAngNe : angular ζ ≠ 0 := by
        intro h0
        apply hζ
        simpa only [angular, smul_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero,
          or_self, false_or] using h0
      have hmZ : ‖m (angular ζ)‖ ≤ K' := by
        refine (hmBd (angular ζ) hAngNe).trans ?_
        change C_m * ‖(2 * Real.pi) • ζ‖ ^ q ≤ K'
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_zpow]
        let k : ℕ := q.natAbs
        have hqEq : q = -(k : ℤ) := by
          have := Int.ofNat_natAbs_of_nonpos hqNeg.le
          dsimp [k]; omega
        have hInv : ‖ζ‖⁻¹ ≤ Real.pi := by
          rw [← inv_inv Real.pi]
          exact inv_anti₀ (by positivity) hOut
        have hZpow : ‖ζ‖ ^ q ≤ Real.pi ^ k := by
          rw [hqEq, zpow_neg, zpow_natCast, ← inv_pow]
          exact pow_le_pow_left₀ (by positivity) hInv k
        calc
          C_m * ((2 * Real.pi) ^ q * ‖ζ‖ ^ q)
              ≤ C_m * ((2 * Real.pi) ^ q * Real.pi ^ k) := by gcongr
          _ = K' := by dsimp [K', k]; ring
      calc
        ‖ζ‖ ^ r * ‖m (angular ζ) * (𝓕 g) ζ‖
            = ‖ζ‖ ^ r * (‖m (angular ζ)‖ * ‖(𝓕 g) ζ‖) := by rw [norm_mul]
        _ ≤ ‖ζ‖ ^ r * (K' * ‖(𝓕 g) ζ‖) := by gcongr
        _ = K' * (‖ζ‖ ^ r * ‖(𝓕 g) ζ‖) := by ring
  rw [← integrableOn_univ, ← Set.union_compl_self (ball (0 : Space) Real.pi⁻¹)]
  exact hOnBall.union hCompl

theorem contDiff_fourierInv_of_integrable {F : Space → ℂ}
    (hInt : ∀ r : ℕ, Integrable (fun ζ : Space => ‖ζ‖ ^ r * ‖F ζ‖) volume) :
    ContDiff ℝ ∞ (𝓕⁻ F) := by
  have hEq : 𝓕⁻ F = (𝓕 F) ∘ (ContinuousLinearEquiv.neg ℝ : Space ≃L[ℝ] Space) := by
    ext y; exact Real.fourierInv_eq_fourier_neg F y
  rw [hEq]
  exact ((Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun n _ => hInt n).of_le
    (WithTop.coe_le_coe.mpr le_top)).comp
      (ContinuousLinearEquiv.neg ℝ : Space ≃L[ℝ] Space).contDiff

theorem iteratedFDeriv_fourierInv_norm_le {F : Space → ℂ}
    (hMeas : AEStronglyMeasurable F volume)
    (hInt : ∀ r : ℕ, Integrable (fun ζ : Space => ‖ζ‖ ^ r * ‖F ζ‖) volume)
    (r : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ r (𝓕⁻ F) x‖ ≤
      (2 * Real.pi) ^ r * ∫ ζ : Space, ‖ζ‖ ^ r * ‖F ζ‖ := by
  have hFDeriv := Real.iteratedFDeriv_fourier (N := (⊤ : ℕ∞)) (fun n _ => hInt n)
    hMeas (n := r) (by simp)
  have hL : ‖(innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound (innerSL ℝ) zero_le_one fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound (innerSL ℝ v) (by positivity) fun w => ?_
    simpa [mul_comm] using abs_real_inner_le_norm v w
  have hNorm1 : ‖iteratedFDeriv ℝ r (𝓕 F) (-x)‖ ≤
      ∫ ζ : Space, (2 * Real.pi) ^ r * (‖ζ‖ ^ r * ‖F ζ‖) := by
    rw [hFDeriv, Real.fourier_eq']
    refine (norm_integral_le_integral_norm _).trans ?_
    have hBoundInt : Integrable (fun ζ : Space => (2 * Real.pi) ^ r * (‖ζ‖ ^ r * ‖F ζ‖)) volume :=
      (hInt r).const_mul _
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hBoundInt ?_
    filter_upwards with ζ
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ) _ ζ r).trans ?_
    calc
      (2 * Real.pi * ‖(innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)‖) ^ r * ‖ζ‖ ^ r * ‖F ζ‖
          ≤ (2 * Real.pi * 1) ^ r * ‖ζ‖ ^ r * ‖F ζ‖ := by gcongr
      _ = (2 * Real.pi) ^ r * (‖ζ‖ ^ r * ‖F ζ‖) := by ring
  rw [integral_const_mul] at hNorm1
  have hEq : 𝓕⁻ F = (𝓕 F) ∘ (ContinuousLinearEquiv.neg ℝ : Space ≃L[ℝ] Space) := by
    ext y; exact Real.fourierInv_eq_fourier_neg F y
  have hCD : ContDiff ℝ r (𝓕 F) :=
    (Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun n _ => hInt n).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hCompNeg : iteratedFDeriv ℝ r (𝓕⁻ F) x =
      (iteratedFDeriv ℝ r (𝓕 F) (-x)).compContinuousLinearMap
        (fun _ => (ContinuousLinearEquiv.neg ℝ : Space ≃L[ℝ] Space).toContinuousLinearMap) := by
    rw [hEq]
    exact (ContinuousLinearEquiv.neg ℝ).toContinuousLinearMap.iteratedFDeriv_comp_right
      hCD x (by exact_mod_cast le_rfl)
  have hOpNeg : ‖iteratedFDeriv ℝ r (𝓕⁻ F) x‖ ≤ ‖iteratedFDeriv ℝ r (𝓕 F) (-x)‖ := by
    rw [hCompNeg]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
    refine ((iteratedFDeriv ℝ r (𝓕 F) (-x)).le_opNorm _).trans_eq ?_
    simp
  exact hOpNeg.trans hNorm1

theorem iteratedFDeriv_fourierInv_basis (r : ℕ) {F : Space → ℂ}
    (hMeas : AEStronglyMeasurable F volume)
    (hInt : ∀ n : ℕ, Integrable (fun ζ : Space => ‖ζ‖ ^ n * ‖F ζ‖) volume)
    (α : Fin r → Fin 3) (x : Space) :
    iteratedFDeriv ℝ r (𝓕⁻ F) x (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i)) =
      𝓕⁻ (fun ζ : Space => freqMono (List.ofFn α) (angular ζ) * F ζ) x := by
  induction r generalizing F x with
  | zero =>
    have hFun : (fun ζ : Space => freqMono (List.ofFn α) (angular ζ) * F ζ) = F := by
      ext ζ
      have hEmpty : IsEmpty (Fin (List.ofFn α).length) := by rw [List.length_ofFn]; infer_instance
      simp [freqMono, Finset.univ_eq_empty]
    rw [hFun]
    simp [iteratedFDeriv_zero_apply]
  | succ r ih =>
    let G : Space → ℂ := fun ζ => freqMono (List.ofFn (Fin.tail α)) (angular ζ) * F ζ
    have hMeasG : AEStronglyMeasurable G volume :=
      ((contDiff_freqMono _).continuous.comp continuous_angular).aestronglyMeasurable.mul hMeas
    have hIntG : ∀ n : ℕ, Integrable (fun ζ : Space => ‖ζ‖ ^ n * ‖G ζ‖) volume := by
      intro n
      have hSub := hInt (n + (List.ofFn (Fin.tail α)).length)
      refine (hSub.const_mul ((2 * Real.pi) ^ (List.ofFn (Fin.tail α)).length)).mono'
        (((continuous_norm.pow n).aestronglyMeasurable.mul hMeasG.norm)) ?_
      filter_upwards with ζ
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
        norm_mul]
      have hMono : ‖freqMono (List.ofFn (Fin.tail α)) (angular ζ)‖ ≤
          (2 * Real.pi) ^ (List.ofFn (Fin.tail α)).length *
            ‖ζ‖ ^ (List.ofFn (Fin.tail α)).length := by
        refine (freqMono_norm_le _ _).trans_eq ?_
        change ‖(2 * Real.pi) • ζ‖ ^ _ = _
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      calc
        ‖ζ‖ ^ n * (‖freqMono (List.ofFn (Fin.tail α)) (angular ζ)‖ * ‖F ζ‖)
            ≤ ‖ζ‖ ^ n * (((2 * Real.pi) ^ (List.ofFn (Fin.tail α)).length *
                ‖ζ‖ ^ (List.ofFn (Fin.tail α)).length) * ‖F ζ‖) := by gcongr
        _ = (2 * Real.pi) ^ (List.ofFn (Fin.tail α)).length *
              (‖ζ‖ ^ (n + (List.ofFn (Fin.tail α)).length) * ‖F ζ‖) := by
            rw [pow_add]; ring
    have ihFun : (fun y : Space =>
        iteratedFDeriv ℝ r (𝓕⁻ F) y (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (Fin.tail α i))) =
        𝓕⁻ G := by
      ext y
      exact ih hMeas hInt (Fin.tail α) y
    have hDiff : DifferentiableAt ℝ (iteratedFDeriv ℝ r (𝓕⁻ F)) x :=
      (contDiff_fourierInv_of_integrable hInt).differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top r)) x
    have hApply : fderiv ℝ (fun y => iteratedFDeriv ℝ r (𝓕⁻ F) y
        (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (Fin.tail α i))) x
        (EuclideanSpace.basisFun (Fin 3) ℝ (α 0)) =
        iteratedFDeriv ℝ (r + 1) (𝓕⁻ F) x
          (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i)) := by
      have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Space) ℂ
        (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (Fin.tail α i))).hasFDerivAt.comp
        x hDiff.hasFDerivAt
      change fderiv ℝ (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Space) ℂ _ ∘
        iteratedFDeriv ℝ r (𝓕⁻ F)) x _ = _
      rw [hL.fderiv]
      change (fderiv ℝ (iteratedFDeriv ℝ r (𝓕⁻ F)) x (EuclideanSpace.basisFun (Fin 3) ℝ (α 0))) _ = _
      rw [fderiv_iteratedFDeriv, Function.comp_apply, continuousMultilinearCurryLeftEquiv_apply]
      congr 1
      exact funext (Fin.cases rfl fun _ => rfl)
    rw [← hApply, ihFun]
    have hGInt : Integrable G volume :=
      (integrable_norm_iff hMeasG).mp (by simpa only [pow_zero, one_mul] using hIntG 0)
    have hvGInt : Integrable (fun ζ : Space => ‖ζ‖ * ‖G ζ‖) volume := by
      simpa only [pow_one] using hIntG 1
    have hHasF : HasFDerivAt (𝓕 G)
        (𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) G) (-x)) (-x) :=
      Real.hasFDerivAt_fourier hGInt hvGInt (-x)
    have hDeriv : fderiv ℝ (𝓕⁻ G) x (EuclideanSpace.basisFun (Fin 3) ℝ (α 0)) =
        (𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) G) (-x))
          (-(EuclideanSpace.basisFun (Fin 3) ℝ (α 0))) := by
      have hComp := hHasF.comp x (hasFDerivAt_id x).neg
      rw [show (𝓕 G ∘ Neg.neg) = 𝓕⁻ G from by
        ext y; exact (Real.fourierInv_eq_fourier_neg G y).symm] at hComp
      rw [hComp.fderiv]
      simp
    rw [hDeriv]
    have hL : ‖(innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound (innerSL ℝ) zero_le_one fun v => ?_
      refine ContinuousLinearMap.opNorm_le_bound (innerSL ℝ v) (by positivity) fun w => ?_
      simpa [mul_comm] using abs_real_inner_le_norm v w
    have hSMulInt : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) G) volume := by
      refine (hvGInt.const_mul (2 * Real.pi)).mono'
        (hGInt.aestronglyMeasurable.fourierSMulRight) ?_
      filter_upwards with ζ
      refine (VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) _ ζ).trans ?_
      calc
        2 * Real.pi * ‖(innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)‖ * ‖ζ‖ * ‖G ζ‖
            ≤ 2 * Real.pi * 1 * ‖ζ‖ * ‖G ζ‖ := by gcongr
        _ = (2 * Real.pi) * (‖ζ‖ * ‖G ζ‖) := by ring
    rw [Real.fourier_continuousLinearMap_apply hSMulInt, Real.fourier_eq', Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [VectorFourier.fourierSMulRight_apply, map_neg, innerSL_apply_apply ℝ,
      inner_neg_right, mul_neg, neg_mul, smul_eq_mul, neg_neg]
    have hMonoSucc : freqMono (List.ofFn α) (angular ζ) =
        (Complex.I * (angular ζ (α 0) : ℂ)) *
          freqMono (List.ofFn (Fin.tail α)) (angular ζ) := by
      rw [List.ofFn_succ]
      simp only [freqMono, Fin.prod_univ_succ, List.length_cons, List.get_eq_getElem,
        Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
        Fin.tail, List.getElem_ofFn]
      rfl
    have hInner : ⟪ζ, EuclideanSpace.basisFun (Fin 3) ℝ (α 0)⟫_ℝ = ζ (α 0) := by
      rw [real_inner_comm, EuclideanSpace.basisFun_inner]
    have hAng0 : (angular ζ (α 0) : ℂ) = (2 * Real.pi : ℂ) * (ζ (α 0) : ℂ) := by
      simp [angular, Complex.ofReal_mul]
    rw [hMonoSucc, hInner, hAng0]
    simp only [Complex.real_smul]
    dsimp [G]
    ring

def fullBlock (m : Space → ℂ) (g : Symbol) (x : Space) : ℂ :=
  𝓕⁻ (fun ζ : Space => m (angular ζ) * (𝓕 g) ζ) x

def lowFreqBlock (m : Space → ℂ) (g : Symbol) (x : Space) : ℂ :=
  𝓕⁻ (fun ζ : Space => lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ) x

def annularBlock (m : Space → ℂ) (n : ℤ) (g : Symbol) (x : Space) : ℂ :=
  𝓕⁻ (fun ζ : Space => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ) x

private theorem norm_lpAnnulus_le_one (ξ : Space) : ‖lpAnnulus 3 ξ‖ ≤ 1 := by
  rw [lpAnnulus]
  change ‖((lpCutoff 3 ((2 : ℝ)⁻¹ • ξ) - lpCutoff 3 ξ : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 := lpCutoff_nonneg 3 ((2 : ℝ)⁻¹ • ξ)
  have h2 := lpCutoff_le_one 3 ((2 : ℝ)⁻¹ • ξ)
  have h3 := lpCutoff_nonneg 3 ξ
  have h4 := lpCutoff_le_one 3 ξ
  constructor <;> linarith

private theorem continuous_exp_fourier (x : Space) :
    Continuous (fun ζ : Space => Complex.exp (↑(2 * Real.pi * ⟪ζ, x⟫_ℝ) * Complex.I)) := by
  fun_prop

theorem annular_multiplier_integrable {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (n : ℤ) (g : Symbol) (r : ℕ) :
    Integrable (fun ζ : Space =>
      ‖ζ‖ ^ r * ‖lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ‖) volume := by
  have hFull := full_multiplier_integrable hm hHom hq g r
  have hCut : Continuous (fun ζ : Space => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ)) :=
    (contDiff_lpAnnulus 3).continuous.comp (continuous_angular.const_smul (((2 : ℝ) ^ n)⁻¹))
  have hMeas : AEStronglyMeasurable (fun ζ : Space =>
      ‖ζ‖ ^ r * ‖lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ‖) volume :=
    (continuous_norm.pow r).aestronglyMeasurable.mul
      ((hCut.aestronglyMeasurable.mul (aesm_multiplier hm)).mul
        (𝓕 g).continuous.aestronglyMeasurable).norm
  refine hFull.mono' hMeas (Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
    mul_assoc (lpAnnulus 3 _), norm_mul]
  calc
    ‖ζ‖ ^ r * (‖lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ)‖ * ‖m (angular ζ) * (𝓕 g) ζ‖)
        ≤ ‖ζ‖ ^ r * (1 * ‖m (angular ζ) * (𝓕 g) ζ‖) := by
          gcongr; exact norm_lpAnnulus_le_one _
    _ = ‖ζ‖ ^ r * ‖m (angular ζ) * (𝓕 g) ζ‖ := by ring

private theorem annular_integrand_bound {m : Space → ℂ} {q : ℤ} {C_m : ℝ} (hCm : 0 ≤ C_m)
    (hmBd : ∀ ξ : Space, ξ ≠ 0 → ‖m ξ‖ ≤ C_m * ‖ξ‖ ^ q) (n : ℕ) {ζ : Space} (hζ : ζ ≠ 0) :
    ‖lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ) * m (angular ζ)‖ ≤
      ((2 : ℝ)⁻¹) ^ n * (C_m * (2 * Real.pi) ^ (q.natAbs + 1)) * ‖ζ‖ ^ (q.natAbs + 1) := by
  let s : ℕ := q.natAbs + 1
  have hKm : 0 ≤ C_m * (2 * Real.pi) ^ s := by positivity
  by_cases hAnn : lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ) = 0
  · rw [hAnn, zero_mul, norm_zero]
    positivity
  · have hPos2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hNormGt : 1 < ‖((2 : ℝ) ^ n)⁻¹ • angular ζ‖ := by
      by_contra! hLe
      exact hAnn (lpAnnulus_eq_zero_of_norm_le hLe)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPos2n.le),
      inv_mul_eq_div, one_lt_div hPos2n] at hNormGt
    have hAngNorm : ‖angular ζ‖ = 2 * Real.pi * ‖ζ‖ := by
      change ‖(2 * Real.pi) • ζ‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hTwo : (1 : ℝ) ≤ 2 * Real.pi * ‖ζ‖ :=
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (hAngNorm ▸ hNormGt.le)
    have hTwoInv : 1 ≤ ((2 : ℝ) ^ n)⁻¹ * (2 * Real.pi * ‖ζ‖) := by
      rw [← hAngNorm, inv_mul_eq_div, one_le_div hPos2n]
      exact hNormGt.le
    have hAngNe : angular ζ ≠ 0 := by
      intro h0
      apply hζ
      simpa only [angular, smul_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero,
        or_self, false_or] using h0
    have hm1 : ‖m (angular ζ)‖ ≤ C_m * (2 * Real.pi * ‖ζ‖) ^ q := by
      refine (hmBd (angular ζ) hAngNe).trans_eq ?_
      change C_m * ‖(2 * Real.pi) • ζ‖ ^ q = _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hExpLe : q + 1 ≤ (s : ℤ) := by
      have := Int.le_natAbs (a := q)
      dsimp [s]; omega
    have hPow : (2 * Real.pi * ‖ζ‖) ^ (q + 1) ≤ (2 * Real.pi) ^ s * ‖ζ‖ ^ s :=
      (zpow_le_zpow_right₀ hTwo hExpLe).trans_eq (by rw [zpow_natCast, mul_pow])
    have hMulZ : ‖m (angular ζ)‖ * (2 * Real.pi * ‖ζ‖) ≤
        (C_m * (2 * Real.pi) ^ s) * ‖ζ‖ ^ s := by
      calc
        ‖m (angular ζ)‖ * (2 * Real.pi * ‖ζ‖)
            ≤ (C_m * (2 * Real.pi * ‖ζ‖) ^ q) * (2 * Real.pi * ‖ζ‖) :=
              mul_le_mul_of_nonneg_right hm1 (by positivity)
        _ = C_m * (2 * Real.pi * ‖ζ‖) ^ (q + 1) := by
            rw [mul_assoc, ← zpow_add_one₀ (by positivity)]
        _ ≤ C_m * ((2 * Real.pi) ^ s * ‖ζ‖ ^ s) :=
            mul_le_mul_of_nonneg_left hPow hCm
        _ = (C_m * (2 * Real.pi) ^ s) * ‖ζ‖ ^ s := by ring
    calc
      ‖lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ) * m (angular ζ)‖
          = ‖lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ)‖ * ‖m (angular ζ)‖ := norm_mul _ _
      _ ≤ 1 * (‖m (angular ζ)‖ * (((2 : ℝ) ^ n)⁻¹ * (2 * Real.pi * ‖ζ‖))) :=
          mul_le_mul (norm_lpAnnulus_le_one _)
            (le_mul_of_one_le_right (norm_nonneg _) hTwoInv) (norm_nonneg _) zero_le_one
      _ = ((2 : ℝ)⁻¹) ^ n * (‖m (angular ζ)‖ * (2 * Real.pi * ‖ζ‖)) := by
          rw [inv_pow]; ring
      _ ≤ ((2 : ℝ)⁻¹) ^ n * ((C_m * (2 * Real.pi) ^ s) * ‖ζ‖ ^ s) :=
          mul_le_mul_of_nonneg_left hMulZ (by positivity)
      _ = ((2 : ℝ)⁻¹) ^ n * (C_m * (2 * Real.pi) ^ s) * ‖ζ‖ ^ s := by ring

private theorem continuous_fourierInv_char (x : Space) :
    Continuous (fun ζ : Space => (𝐞 ⟪ζ, x⟫_ℝ : ℂ)) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))

theorem annularBlock_decay_in_n {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) :
    ∃ C_g : ℝ, 0 ≤ C_g ∧ ∀ (n : ℕ) (x : Space),
      ‖annularBlock m (n : ℤ) g x‖ ≤ C_g * ((2 : ℝ)⁻¹) ^ n := by
  obtain ⟨C_m, hCm, hmBd⟩ := hom_multiplier_norm_le hm hHom
  have hIntPow : Integrable (fun ζ : Space => ‖ζ‖ ^ (q.natAbs + 1) * ‖(𝓕 g) ζ‖) volume :=
    (𝓕 g).integrable_pow_mul volume (q.natAbs + 1)
  have hKm : 0 ≤ C_m * (2 * Real.pi) ^ (q.natAbs + 1) := by positivity
  have hIs : 0 ≤ ∫ ζ : Space, ‖ζ‖ ^ (q.natAbs + 1) * ‖(𝓕 g) ζ‖ :=
    integral_nonneg fun _ => by positivity
  refine ⟨C_m * (2 * Real.pi) ^ (q.natAbs + 1) * ∫ ζ : Space, ‖ζ‖ ^ (q.natAbs + 1) * ‖(𝓕 g) ζ‖,
    mul_nonneg hKm hIs, fun n x => ?_⟩
  rw [annularBlock, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hBound : Integrable (fun ζ : Space =>
      (((2 : ℝ)⁻¹) ^ n * (C_m * (2 * Real.pi) ^ (q.natAbs + 1))) *
        (‖ζ‖ ^ (q.natAbs + 1) * ‖(𝓕 g) ζ‖)) volume :=
    hIntPow.const_mul _
  have hMono : ∀ᵐ ζ : Space ∂volume,
      ‖𝐞 ⟪ζ, x⟫_ℝ • (lpAnnulus 3 (((2 : ℝ) ^ (n : ℤ))⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ)‖ ≤
      (((2 : ℝ)⁻¹) ^ n * (C_m * (2 * Real.pi) ^ (q.natAbs + 1))) *
        (‖ζ‖ ^ (q.natAbs + 1) * ‖(𝓕 g) ζ‖) := by
    filter_upwards [ae_ne_zero_space] with ζ hζ
    rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, norm_mul]
    have hAB := annular_integrand_bound hCm hmBd n hζ
    rw [← zpow_natCast (2 : ℝ) n] at hAB
    exact (mul_le_mul_of_nonneg_right hAB (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hAnnInt : Integrable (fun ζ : Space =>
      ‖𝐞 ⟪ζ, x⟫_ℝ • (lpAnnulus 3 (((2 : ℝ) ^ (n : ℤ))⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ)‖) volume := by
    refine (annular_multiplier_integrable hm hHom hq (n : ℤ) g 0).congr
      (Eventually.of_forall fun ζ => ?_)
    dsimp only
    rw [pow_zero, one_mul, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
  have hIntMono :
      ∫ ζ : Space, ‖𝐞 ⟪ζ, x⟫_ℝ • (lpAnnulus 3 (((2 : ℝ) ^ (n : ℤ))⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ)‖ ≤
        ∫ ζ : Space, (((2 : ℝ)⁻¹) ^ n * (C_m * (2 * Real.pi) ^ (q.natAbs + 1))) *
          (‖ζ‖ ^ (q.natAbs + 1) * ‖(𝓕 g) ζ‖) :=
    integral_mono_ae hAnnInt hBound hMono
  refine hIntMono.trans_eq ?_
  rw [integral_const_mul, mul_assoc, mul_comm (((2 : ℝ)⁻¹) ^ n)]

private theorem lowFreq_integrand_integrable {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) (x : Space) :
    Integrable (fun ζ : Space =>
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ)) volume := by
  obtain ⟨_, _, hL⟩ := lowFreq_multiplier_integrable hm hHom hq 0
  have h0 := (hL g).1
  have hCut : Continuous (fun ζ : Space => (lpCutoff 3 (angular ζ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((contDiff_lpCutoff 3).continuous.comp continuous_angular)
  have hMeas : AEStronglyMeasurable (fun ζ : Space =>
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ)) volume :=
    (continuous_fourierInv_char x).aestronglyMeasurable.mul
      ((hCut.aestronglyMeasurable.mul (aesm_multiplier hm)).mul
        (𝓕 g).continuous.aestronglyMeasurable)
  refine (integrable_norm_iff hMeas).mp (h0.congr (Eventually.of_forall fun ζ => ?_))
  dsimp only
  rw [pow_zero, one_mul]
  symm
  rw [norm_mul, Circle.norm_coe, one_mul]

private theorem annular_integrand_integrable {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) (x : Space) (n : ℕ) :
    Integrable (fun ζ : Space =>
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (lpAnnulus 3 (((2 : ℝ) ^ (n : ℤ))⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ)) volume := by
  have h0 := annular_multiplier_integrable hm hHom hq (n : ℤ) g 0
  have hCut : Continuous (fun ζ : Space => lpAnnulus 3 (((2 : ℝ) ^ (n : ℤ))⁻¹ • angular ζ)) :=
    (contDiff_lpAnnulus 3).continuous.comp (continuous_angular.const_smul (((2 : ℝ) ^ (n : ℤ))⁻¹))
  have hMeas : AEStronglyMeasurable (fun ζ : Space =>
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (lpAnnulus 3 (((2 : ℝ) ^ (n : ℤ))⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ)) volume :=
    (continuous_fourierInv_char x).aestronglyMeasurable.mul
      ((hCut.aestronglyMeasurable.mul (aesm_multiplier hm)).mul
        (𝓕 g).continuous.aestronglyMeasurable)
  refine (integrable_norm_iff hMeas).mp (h0.congr (Eventually.of_forall fun ζ => ?_))
  dsimp only
  rw [pow_zero, one_mul]
  symm
  rw [norm_mul, Circle.norm_coe, one_mul]

private theorem partial_sum_blocks_eq {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) (x : Space) (N : ℕ) :
    lowFreqBlock m g x + ∑ n ∈ Finset.range N, annularBlock m (n : ℤ) g x =
      ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
        ((lpCutoff 3 (((2 : ℝ) ^ N)⁻¹ • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ) := by
  have hLowInt := lowFreq_integrand_integrable hm hHom hq g x
  have hAnnInt (n : ℕ) := annular_integrand_integrable hm hHom hq g x n
  rw [lowFreqBlock, Real.fourierInv_eq]
  simp_rw [Circle.smul_def, smul_eq_mul, annularBlock, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  rw [← integral_finsetSum _ (fun n _ => hAnnInt n), ← integral_add hLowInt
    (integrable_finsetSum _ (fun n _ => hAnnInt n))]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  dsimp only
  have hTel := lpPartition_telescope 3 N (angular ζ)
  have hFactor :
      (∑ k ∈ Finset.range N, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
          (lpAnnulus 3 (((2 : ℝ) ^ (k : ℤ))⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ)) =
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
          ((∑ k ∈ Finset.range N, lpAnnulus 3 (((2 : ℝ) ^ k)⁻¹ • angular ζ)) *
            (m (angular ζ) * (𝓕 g) ζ)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zpow_natCast, mul_assoc]
  rw [hFactor, ← mul_add, mul_assoc (lpCutoff 3 (angular ζ) : ℂ), ← add_mul, hTel,
    ← mul_assoc (lpCutoff 3 _ : ℂ)]

private theorem partial_sum_integrand_meas {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) (g : Symbol) (x : Space) (N : ℕ) :
    AEStronglyMeasurable (fun ζ : Space => (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
      ((lpCutoff 3 (((2 : ℝ) ^ N)⁻¹ • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)) volume := by
  have hCut : Continuous (fun ζ : Space => (lpCutoff 3 (((2 : ℝ) ^ N)⁻¹ • angular ζ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((contDiff_lpCutoff 3).continuous.comp
      (continuous_angular.const_smul (((2 : ℝ) ^ N)⁻¹)))
  exact (continuous_fourierInv_char x).aestronglyMeasurable.mul
    ((hCut.aestronglyMeasurable.mul (aesm_multiplier hm)).mul
      (𝓕 g).continuous.aestronglyMeasurable)

private theorem partial_sum_integrand_dom (m : Space → ℂ) (g : Symbol) (x : Space) (N : ℕ) :
    ∀ᵐ ζ : Space ∂volume, ‖(𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
      ((lpCutoff 3 (((2 : ℝ) ^ N)⁻¹ • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)‖ ≤
      ‖m (angular ζ) * (𝓕 g) ζ‖ := by
  refine Eventually.of_forall fun ζ => ?_
  rw [norm_mul, Circle.norm_coe, one_mul, mul_assoc (lpCutoff 3 _ : ℂ), norm_mul]
  have hCutBd : ‖(lpCutoff 3 (((2 : ℝ) ^ N)⁻¹ • angular ζ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (lpCutoff_nonneg 3 _)]
    exact lpCutoff_le_one 3 _
  exact (mul_le_mul_of_nonneg_right hCutBd (norm_nonneg _)).trans_eq (one_mul _)

private theorem partial_sum_integrand_tendsto (m : Space → ℂ) (g : Symbol) (x : Space) :
    ∀ᵐ ζ : Space ∂volume, Tendsto (fun N : ℕ => (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
      ((lpCutoff 3 (((2 : ℝ) ^ N)⁻¹ • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ))
      atTop (𝓝 ((𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (m (angular ζ) * (𝓕 g) ζ))) := by
  refine Eventually.of_forall fun ζ => ?_
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt ‖angular ζ‖ (by norm_num : (1 : ℝ) < 2)
  refine Tendsto.mul tendsto_const_nhds ?_
  have hEv : ∀ᶠ N in atTop,
      (lpCutoff 3 (((2 : ℝ) ^ N)⁻¹ • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ =
        m (angular ζ) * (𝓕 g) ζ := by
    refine eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
    have hNormLe : ‖((2 : ℝ) ^ N)⁻¹ • angular ζ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) N))]
      refine inv_mul_le_one_of_le₀ ?_ (pow_nonneg (by norm_num) N)
      exact hN₀.le.trans (pow_le_pow_right₀ (by norm_num) hN)
    rw [lpCutoff_eq_one hNormLe, Complex.ofReal_one, one_mul]
  exact tendsto_const_nhds.congr' (hEv.mono fun N h => h.symm)

private theorem full_multiplier_integrable_zero {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) :
    Integrable (fun ζ : Space => ‖m (angular ζ) * (𝓕 g) ζ‖) volume := by
  refine (full_multiplier_integrable hm hHom hq g 0).congr (Eventually.of_forall fun ζ => ?_)
  dsimp only
  rw [pow_zero, one_mul]

private theorem fullBlock_dct {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) (x : Space) :
    Tendsto (fun N => ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
        ((lpCutoff 3 (((2 : ℝ) ^ N)⁻¹ • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ))
      atTop (𝓝 (∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (m (angular ζ) * (𝓕 g) ζ))) := by
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun ζ => ‖m (angular ζ) * (𝓕 g) ζ‖) ?_ ?_ ?_ ?_
  · exact partial_sum_integrand_meas hm g x
  · exact full_multiplier_integrable_zero hm hHom hq g
  · exact partial_sum_integrand_dom m g x
  · exact partial_sum_integrand_tendsto m g x

private theorem fullBlock_tendsto_partial_sums {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) (x : Space) :
    Tendsto (fun N => lowFreqBlock m g x + ∑ n ∈ Finset.range N, annularBlock m (n : ℤ) g x)
      atTop (𝓝 (fullBlock m g x)) := by
  have hFullEq : fullBlock m g x =
      ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (m (angular ζ) * (𝓕 g) ζ) := by
    rw [fullBlock, Real.fourierInv_eq]
    simp_rw [Circle.smul_def, smul_eq_mul]
  have hFunEq : (fun N => lowFreqBlock m g x + ∑ n ∈ Finset.range N, annularBlock m (n : ℤ) g x) =
      (fun N => ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
        ((lpCutoff 3 (((2 : ℝ) ^ N)⁻¹ • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)) :=
    funext fun N => partial_sum_blocks_eq hm hHom hq g x N
  rw [hFunEq, hFullEq]
  exact fullBlock_dct hm hHom hq g x

theorem fullBlock_eq_low_add_tsum {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) (x : Space) :
    fullBlock m g x = lowFreqBlock m g x + ∑' n : ℕ, annularBlock m (n : ℤ) g x := by
  obtain ⟨C_g, _, hDec⟩ := annularBlock_decay_in_n hm hHom hq g
  have hSum : Summable (fun n : ℕ => annularBlock m (n : ℤ) g x) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_g)
      (fun n => hDec n x)
  exact tendsto_nhds_unique (fullBlock_tendsto_partial_sums hm hHom hq g x)
    ((tendsto_const_nhds (x := lowFreqBlock m g x)).add hSum.hasSum.tendsto_sum_nat)

private theorem lowFreqBlock_contDiff {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) : ContDiff ℝ ∞ (lowFreqBlock m g) :=
  contDiff_fourierInv_of_integrable (fun r => (Classical.choose_spec
    (lowFreq_multiplier_integrable hm hHom hq r)).2 g |>.1)

private theorem annularBlock_contDiff {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (n : ℤ) (g : Symbol) : ContDiff ℝ ∞ (annularBlock m n g) :=
  contDiff_fourierInv_of_integrable (fun r => annular_multiplier_integrable hm hHom hq n g r)

private theorem lowFreqBlock_deriv_le {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (k : ℕ) :
    ∃ C_low : ℝ, 0 ≤ C_low ∧ ∀ {R₀ B_g : ℝ} (g : Symbol),
      tsupport (g : Space → ℂ) ⊆ ball (0 : Space) R₀ → (∀ y, ‖g y‖ ≤ B_g) → 0 ≤ B_g →
      ∀ j ≤ k + 1, ∀ x : Space,
        ‖iteratedFDeriv ℝ j (lowFreqBlock m g) x‖ ≤ (C_low * volume.real (ball (0 : Space) R₀)) * B_g := by
  let C_j (j : ℕ) : ℝ := Classical.choose (lowFreq_multiplier_integrable hm hHom hq j)
  have hC_j (j : ℕ) : 0 ≤ C_j j ∧ ∀ g : Symbol,
      Integrable (fun ζ : Space => ‖ζ‖ ^ j * ‖lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ‖) ∧
      ∫ ζ : Space, ‖ζ‖ ^ j * ‖lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ‖ ≤
        C_j j * ∫ y : Space, ‖g y‖ :=
    Classical.choose_spec (lowFreq_multiplier_integrable hm hHom hq j)
  let C_low : ℝ := ∑ j ∈ Finset.range (k + 2), (2 * Real.pi) ^ j * C_j j
  refine ⟨C_low, Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg (by positivity) j) (hC_j j).1,
    fun {R₀ B_g} g hSupp hgBd hBg j hj x => ?_⟩
  have hL1 := l1Norm_le_of_tsupport_ball hSupp hgBd
  have hCut : Continuous (fun ζ : Space => (lpCutoff 3 (angular ζ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((contDiff_lpCutoff 3).continuous.comp continuous_angular)
  have hMeas : AEStronglyMeasurable (fun ζ : Space =>
      lpCutoff 3 (angular ζ) * m (angular ζ) * (𝓕 g) ζ) volume :=
    (hCut.aestronglyMeasurable.mul (aesm_multiplier hm)).mul (𝓕 g).continuous.aestronglyMeasurable
  have hDer := iteratedFDeriv_fourierInv_norm_le hMeas (fun r => ((hC_j r).2 g).1) j x
  change ‖iteratedFDeriv ℝ j (lowFreqBlock m g) x‖ ≤ _ at hDer
  have hIntLe := ((hC_j j).2 g).2
  have hTermLe : (2 * Real.pi) ^ j * C_j j ≤ C_low :=
    Finset.single_le_sum (f := fun i => (2 * Real.pi) ^ i * C_j i)
      (fun i _ => mul_nonneg (pow_nonneg (by positivity) i) (hC_j i).1)
      (Finset.mem_range.mpr (by omega))
  have hIntNonneg : 0 ≤ ∫ y : Space, ‖g y‖ := integral_nonneg fun _ => norm_nonneg _
  have hClow_nn : 0 ≤ C_low :=
    Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (by positivity) i) (hC_j i).1
  have hStep1 :
      ‖iteratedFDeriv ℝ j (lowFreqBlock m g) x‖ ≤
        (2 * Real.pi) ^ j * (C_j j * ∫ y : Space, ‖g y‖) :=
    hDer.trans (mul_le_mul_of_nonneg_left hIntLe (pow_nonneg (by positivity) j))
  have hStep2 :
      (2 * Real.pi) ^ j * (C_j j * ∫ y : Space, ‖g y‖) ≤ C_low * ∫ y : Space, ‖g y‖ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hTermLe hIntNonneg
  have hStep3 :
      C_low * ∫ y : Space, ‖g y‖ ≤ (C_low * volume.real (ball (0 : Space) R₀)) * B_g :=
    (mul_le_mul_of_nonneg_left hL1 hClow_nn).trans_eq (mul_assoc _ _ _).symm
  exact hStep1.trans (hStep2.trans hStep3)

private theorem annularBlock_iteratedFDeriv_basis {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (n : ℕ) (g : Symbol) {j : ℕ} (α : Fin j → Fin 3) (x : Space) :
    iteratedFDeriv ℝ j (annularBlock m (n : ℤ) g) x
        (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i)) =
      (𝓕⁻ (fun ζ : Space => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ) *
        (freqMono (List.ofFn α) (angular ζ) * m (angular ζ)) * (𝓕 g) ζ)) x := by
  have hCut : Continuous (fun ζ : Space => lpAnnulus 3 (((2 : ℝ) ^ (n : ℤ))⁻¹ • angular ζ)) :=
    (contDiff_lpAnnulus 3).continuous.comp (continuous_angular.const_smul (((2 : ℝ) ^ (n : ℤ))⁻¹))
  have hMeas : AEStronglyMeasurable (fun ζ : Space =>
      lpAnnulus 3 (((2 : ℝ) ^ (n : ℤ))⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ) volume :=
    (hCut.aestronglyMeasurable.mul (aesm_multiplier hm)).mul (𝓕 g).continuous.aestronglyMeasurable
  change iteratedFDeriv ℝ j (𝓕⁻ (fun ζ : Space =>
      lpAnnulus 3 (((2 : ℝ) ^ (n : ℤ))⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ)) x
      (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i)) = _
  rw [iteratedFDeriv_fourierInv_basis j hMeas
    (fun r => annular_multiplier_integrable hm hHom hq (n : ℤ) g r) α x]
  refine congrArg (fun F : Space → ℂ => 𝓕⁻ F x) (funext fun ζ => ?_)
  rw [zpow_natCast]
  ring

private theorem fullBlock_holder_of_annular_bounds {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (k : ℕ) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    {R₁ A D : ℝ} (hR₁ : 0 < R₁) (hA : 0 ≤ A) (hD : 0 ≤ D) (g : Symbol)
    (hAnnLe : ∀ j ≤ k, ∀ (n : ℕ) (x : Space),
      ‖iteratedFDeriv ℝ j (annularBlock m (n : ℤ) g) x‖ ≤ A * ((2 : ℝ) ^ (-β)) ^ n)
    (hAnnNext : ∀ (n : ℕ) (x : Space),
      ‖iteratedFDeriv ℝ (k + 1) (annularBlock m (n : ℤ) g) x‖ ≤
        A * ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n)
    (hLow : ∀ j ≤ k + 1, ∀ x : Space, ‖iteratedFDeriv ℝ j (lowFreqBlock m g) x‖ ≤ D) :
    HolderData (ball (0 : Space) R₁) (fullBlock m g) k β
      (((k : ℝ) + 1) * (A * (1 - (2 : ℝ) ^ (-β))⁻¹ + D) +
        (2 * A * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
          (1 - (2 : ℝ) ^ (-β))⁻¹) + (2 * D))) := by
  let s : Set Space := ball (0 : Space) (R₁ + 1)
  have hsOpen : IsOpen s := isOpen_ball
  have hsUnique : UniqueDiffOn ℝ s := hsOpen.uniqueDiffOn
  have hsConv : Convex ℝ s := convex_ball (0 : Space) (R₁ + 1)
  let hi : ℕ → Space → ℂ := fun n x => annularBlock m (n : ℤ) g x
  let lo : ℕ → Space → ℂ := fun n x => if n = 0 then lowFreqBlock m g x else 0
  have hHiCd : ∀ n, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (hi n) s := fun n =>
    (annularBlock_contDiff hm hHom hq (n : ℤ) g).contDiffOn.of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hLoCd : ∀ n, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (lo n) s := fun n => by
    by_cases hn : n = 0
    · subst hn
      have hEq : lo 0 = lowFreqBlock m g := by ext x; simp [lo]
      rw [hEq]
      exact (lowFreqBlock_contDiff hm hHom hq g).contDiffOn.of_le
        (WithTop.coe_le_coe.mpr le_top)
    · have h0 : lo n = fun _ => 0 := by ext x; simp [lo, hn]
      rw [h0]
      exact contDiffOn_const
  have hHijet : ∀ j ≤ k, ∀ n x, x ∈ s →
      ‖iteratedFDerivWithin ℝ j (hi n) s x‖ ≤ A * ((2 : ℝ) ^ (-β)) ^ n := by
    intro j hj n x hx
    have hCdAt : ContDiffAt ℝ j (hi n) x :=
      (annularBlock_contDiff hm hHom hq (n : ℤ) g).contDiffAt.of_le
        (WithTop.coe_le_coe.mpr le_top)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hsUnique hCdAt hx]
    exact hAnnLe j hj n x
  have hHinext : ∀ n x, x ∈ s →
      ‖iteratedFDerivWithin ℝ (k + 1) (hi n) s x‖ ≤ A * ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n := by
    intro n x hx
    have hCdAt : ContDiffAt ℝ (k + 1) (hi n) x :=
      (annularBlock_contDiff hm hHom hq (n : ℤ) g).contDiffAt.of_le
        (WithTop.coe_le_coe.mpr le_top)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hsUnique hCdAt hx]
    exact hAnnNext n x
  have hLojet : ∀ j ≤ k + 1, ∀ n x, x ∈ s →
      ‖iteratedFDerivWithin ℝ j (lo n) s x‖ ≤ D * (0 : ℝ) ^ n := by
    intro j hj n x hx
    by_cases hn : n = 0
    · subst hn
      have hEq : lo 0 = lowFreqBlock m g := by ext y; simp [lo]
      have hCdAt : ContDiffAt ℝ j (lo 0) x := by
        rw [hEq]
        exact (lowFreqBlock_contDiff hm hHom hq g).contDiffAt.of_le
          (WithTop.coe_le_coe.mpr le_top)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hsUnique hCdAt hx, hEq, pow_zero, mul_one]
      exact hLow j hj x
    · have hEq : lo n = fun _ => 0 := by ext y; simp [lo, hn]
      rw [hEq]
      have h0 : iteratedFDerivWithin ℝ j (fun _ : Space => (0 : ℂ)) s x = 0 := by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hsUnique contDiffAt_const hx]
        by_cases hj0 : j = 0
        · subst hj0
          ext v
          rw [iteratedFDeriv_zero_apply]
          rfl
        · exact congrFun (iteratedFDeriv_const_of_ne hj0 (c := (0 : ℂ))) x
      rw [h0, norm_zero, zero_pow hn, mul_zero]
  obtain ⟨hCont, hJets, hInc⟩ := holder_of_dyadic_blocks hsConv hsUnique k hβ hβ₁ hA hD
    le_rfl zero_lt_one hi lo hHiCd hLoCd hHijet hHinext hLojet
  have hSumEq : (fun x => (∑' n, hi n x) + ∑' n, lo n x) = fullBlock m g := by
    ext x
    have hTsumLo : ∑' n, lo n x = lowFreqBlock m g x := by
      simp [lo]
    rw [hTsumLo, add_comm, fullBlock_eq_low_add_tsum hm hHom hq g x]
  rw [hSumEq] at hCont hJets hInc
  have hSubU : ball (0 : Space) R₁ ⊆ s := ball_subset_ball (by linarith)
  have hClosSub : closure (ball (0 : Space) R₁) ⊆ s := by
    rw [closure_ball (0 : Space) hR₁.ne']
    exact closedBall_subset_ball (by linarith)
  let J : ClosedPatchJets (ball (0 : Space) R₁) (fullBlock m g) k :=
    { isOpen := isOpen_ball
      contDiffOn := hCont.mono hSubU
      jet := fun j x => iteratedFDerivWithin ℝ j (fullBlock m g) s x
      agree := fun j hj x hx =>
        (iteratedFDerivWithin_subset hSubU isOpen_ball.uniqueDiffOn hsUnique
          (hCont.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast hj))) hx).symm
      continuous := fun j hj =>
        ((hCont.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast hj))).continuousOn_iteratedFDerivWithin
          le_rfl hsUnique).mono hClosSub }
  let M_val : ℝ := A * (1 - (2 : ℝ) ^ (-β))⁻¹ + D
  let H_val : ℝ := 2 * A * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
    (1 - (2 : ℝ) ^ (-β))⁻¹) + (2 * D)
  have hM_nn : 0 ≤ M_val := by
    have hqLt : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hβ)
    exact add_nonneg (mul_nonneg hA (inv_nonneg.mpr (sub_nonneg.mpr hqLt.le))) hD
  have hH_nn : 0 ≤ H_val := by
    have hqLt : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hβ)
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (1 - β) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hβ₁)
    have hFrac : 0 ≤ (2 : ℝ) ^ (1 - β) / ((2 : ℝ) ^ (1 - β) - 1) :=
      div_nonneg (by positivity) (sub_nonneg.mpr h1.le)
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA)
      (add_nonneg hFrac (inv_nonneg.mpr (sub_nonneg.mpr hqLt.le)))) (mul_nonneg (by norm_num) hD)
  refine ⟨J, fun _ => M_val, H_val, ⟨fun _ _ => hM_nn, hH_nn, ?_, ?_⟩, ?_⟩
  · intro j hj x hx
    simpa [J, M_val, sub_zero, inv_one, mul_one] using hJets j hj x (hClosSub hx)
  · intro x hx y hy _
    simpa [J, H_val, sub_zero, inv_one, mul_one] using hInc x (hClosSub hx) y (hClosSub hy)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- `C^{k,β}` Hölder estimate on `ball 0 R₁` from an `L^∞` bound when `k + q ≤ -1`. -/
theorem fullBlock_holder_of_bounded {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (k : ℕ) (hkq : (k : ℤ) + q ≤ -1) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R₀ R₁ B_g : ℝ}, 0 < R₀ → 0 < R₁ → 0 ≤ B_g →
      ∀ (g : Symbol), tsupport (g : Space → ℂ) ⊆ ball (0 : Space) R₀ → (∀ y, ‖g y‖ ≤ B_g) →
        HolderData (ball (0 : Space) R₁) (fullBlock m g) k β
          (C * (1 + volume.real (ball (0 : Space) R₀)) * B_g) := by
  let C_ann_α {j : ℕ} (α : Fin j → Fin 3) : ℝ :=
    Classical.choose (annular_block_bound_bounded hm hHom (List.ofFn α))
  have hC_ann_α {j : ℕ} (α : Fin j → Fin 3) : 0 ≤ C_ann_α α ∧
      ∀ (n : ℕ) (g : Symbol) {B_g : ℝ}, 0 ≤ B_g → (∀ y, ‖g y‖ ≤ B_g) → ∀ x : Space,
        ‖(𝓕⁻ (fun ζ : Space => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ) *
            (freqMono (List.ofFn α) (angular ζ) * m (angular ζ)) * (𝓕 g) ζ)) x‖ ≤
          C_ann_α α * B_g * ((2 : ℝ) ^ (q + ((List.ofFn α).length : ℤ))) ^ n :=
    Classical.choose_spec (annular_block_bound_bounded hm hHom (List.ofFn α))
  let C_ann_j (j : ℕ) : ℝ := ∑ α : Fin j → Fin 3, C_ann_α α
  have hC_ann_j (j : ℕ) : 0 ≤ C_ann_j j :=
    Finset.sum_nonneg fun α _ => (hC_ann_α α).1
  let C_ann : ℝ := ∑ j ∈ Finset.range (k + 2), C_ann_j j
  have hC_ann : 0 ≤ C_ann := Finset.sum_nonneg fun j _ => hC_ann_j j
  obtain ⟨C_low, hC_low, hLowBound⟩ := lowFreqBlock_deriv_le hm hHom hq k
  have hqLt : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hβ)
  have h1Lt : (1 : ℝ) < (2 : ℝ) ^ (1 - β) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hβ₁)
  refine ⟨(((k : ℝ) + 1) * ((1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann + C_low) +
      (2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
        (1 - (2 : ℝ) ^ (-β))⁻¹) + 2 * C_low)), ?_, ?_⟩
  · positivity
  · intro R₀ R₁ B_g hR₀ hR₁ hBg g hSupp hgBd
    have hBasisLe (j : ℕ) (hj : j ≤ k + 1) (n : ℕ) (x : Space) :
        ‖iteratedFDeriv ℝ j (annularBlock m (n : ℤ) g) x‖ ≤
          C_ann * B_g * ((2 : ℝ) ^ (q + (j : ℤ))) ^ n := by
      have hSum := norm_clm_le_sum_basis (iteratedFDeriv ℝ j (annularBlock m (n : ℤ) g) x)
      refine hSum.trans ?_
      have hTerm (α : Fin j → Fin 3) :
          ‖iteratedFDeriv ℝ j (annularBlock m (n : ℤ) g) x
              (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i))‖ ≤
            C_ann_α α * B_g * ((2 : ℝ) ^ (q + (j : ℤ))) ^ n := by
        rw [annularBlock_iteratedFDeriv_basis hm hHom hq n g α x]
        simpa only [List.length_ofFn] using (hC_ann_α α).2 n g hBg hgBd x
      have hSum1 : (∑ α : Fin j → Fin 3,
          ‖iteratedFDeriv ℝ j (annularBlock m (n : ℤ) g) x
              (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i))‖) ≤
            (C_ann_j j) * B_g * ((2 : ℝ) ^ (q + (j : ℤ))) ^ n := by
        refine (Finset.sum_le_sum fun α _ => hTerm α).trans_eq ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      refine hSum1.trans ?_
      have hLeC : C_ann_j j ≤ C_ann :=
        Finset.single_le_sum (f := C_ann_j) (fun i _ => hC_ann_j i)
          (Finset.mem_range.mpr (by omega))
      gcongr
    have hAnnLe : ∀ j ≤ k, ∀ (n : ℕ) (x : Space),
        ‖iteratedFDeriv ℝ j (annularBlock m (n : ℤ) g) x‖ ≤ (C_ann * B_g) * ((2 : ℝ) ^ (-β)) ^ n := by
      intro j hj n x
      refine (hBasisLe j (hj.trans (Nat.le_succ k)) n x).trans ?_
      have hExp : ((q + (j : ℤ) : ℤ) : ℝ) ≤ -β := by
        have h1 : q + (j : ℤ) ≤ -1 := by omega
        have h2 : ((q + (j : ℤ) : ℤ) : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast h1
        linarith
      have hPow : ((2 : ℝ) ^ (q + (j : ℤ))) ^ n ≤ ((2 : ℝ) ^ (-β)) ^ n := by
        gcongr
        rw [← Real.rpow_intCast (2 : ℝ) (q + (j : ℤ))]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
      exact mul_le_mul_of_nonneg_left hPow (mul_nonneg hC_ann hBg)
    have hAnnNext : ∀ (n : ℕ) (x : Space),
        ‖iteratedFDeriv ℝ (k + 1) (annularBlock m (n : ℤ) g) x‖ ≤
          (C_ann * B_g) * ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n := by
      intro n x
      refine (hBasisLe (k + 1) le_rfl n x).trans ?_
      have hExp : ((q + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ 1 - β := by
        have h1 : q + ((k + 1 : ℕ) : ℤ) ≤ 0 := by omega
        have h2 : ((q + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h1
        linarith
      have hR : (2 : ℝ) ^ (-β) * 2 = (2 : ℝ) ^ (1 - β) := by
        nth_rw 2 [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add (by norm_num), neg_add_eq_sub]
      have hBase : (2 : ℝ) ^ (q + ((k + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-β) * 2 := by
        rw [hR, ← Real.rpow_intCast (2 : ℝ) (q + ((k + 1 : ℕ) : ℤ))]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
      have hPow : ((2 : ℝ) ^ (q + ((k + 1 : ℕ) : ℤ))) ^ n ≤ ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (zpow_nonneg (by norm_num) _) hBase n
      rw [mul_assoc (C_ann * B_g)]
      exact mul_le_mul_of_nonneg_left hPow (mul_nonneg hC_ann hBg)
    have hHold := fullBlock_holder_of_annular_bounds hm hHom hq k hβ hβ₁ hR₁
      (mul_nonneg hC_ann hBg) (mul_nonneg (mul_nonneg hC_low measureReal_nonneg) hBg)
      g hAnnLe hAnnNext (hLowBound g hSupp hgBd hBg)
    obtain ⟨J, M, H, hBd, hSum⟩ := hHold
    refine ⟨J, M, H, hBd, hSum.trans ?_⟩
    have h1V : (1 : ℝ) ≤ 1 + volume.real (ball (0 : Space) R₀) := by
      linarith [measureReal_nonneg (s := ball (0 : Space) R₀) (μ := volume)]
    have hV : volume.real (ball (0 : Space) R₀) ≤ 1 + volume.real (ball (0 : Space) R₀) := by
      linarith
    have hPos1 : 0 ≤ (1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann :=
      mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hqLt.le)) hC_ann
    have hPos2 : 0 ≤ 2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
        (1 - (2 : ℝ) ^ (-β))⁻¹) :=
      mul_nonneg (mul_nonneg (by norm_num) hC_ann)
        (add_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr h1Lt.le))
          (inv_nonneg.mpr (sub_nonneg.mpr hqLt.le)))
    have hM1 : C_ann * B_g * (1 - (2 : ℝ) ^ (-β))⁻¹ + C_low * volume.real (ball (0 : Space) R₀) * B_g ≤
        ((1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann + C_low) * (1 + volume.real (ball (0 : Space) R₀)) * B_g := by
      have hL1 : C_ann * B_g * (1 - (2 : ℝ) ^ (-β))⁻¹ =
          ((1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann) * 1 * B_g := by ring
      have hL2 : C_low * volume.real (ball (0 : Space) R₀) * B_g =
          C_low * volume.real (ball (0 : Space) R₀) * B_g := rfl
      have hR : ((1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann + C_low) * (1 + volume.real (ball (0 : Space) R₀)) * B_g =
          ((1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann) * (1 + volume.real (ball (0 : Space) R₀)) * B_g +
            C_low * (1 + volume.real (ball (0 : Space) R₀)) * B_g := by ring
      rw [hL1, hR]
      gcongr
    have hH1 : 2 * (C_ann * B_g) * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
          (1 - (2 : ℝ) ^ (-β))⁻¹) + 2 * (C_low * volume.real (ball (0 : Space) R₀) * B_g) ≤
        (2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
          (1 - (2 : ℝ) ^ (-β))⁻¹) + 2 * C_low) * (1 + volume.real (ball (0 : Space) R₀)) * B_g := by
      have hL1 : 2 * (C_ann * B_g) * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
          (1 - (2 : ℝ) ^ (-β))⁻¹) =
          (2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
            (1 - (2 : ℝ) ^ (-β))⁻¹)) * 1 * B_g := by ring
      have hL2 : 2 * (C_low * volume.real (ball (0 : Space) R₀) * B_g) =
          (2 * C_low) * volume.real (ball (0 : Space) R₀) * B_g := by ring
      have hR : (2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
            (1 - (2 : ℝ) ^ (-β))⁻¹) + 2 * C_low) * (1 + volume.real (ball (0 : Space) R₀)) * B_g =
          (2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
            (1 - (2 : ℝ) ^ (-β))⁻¹)) * (1 + volume.real (ball (0 : Space) R₀)) * B_g +
            (2 * C_low) * (1 + volume.real (ball (0 : Space) R₀)) * B_g := by ring
      rw [hL1, hL2, hR]
      have h2C : 0 ≤ 2 * C_low := by positivity
      gcongr
    have hTot : ((k : ℝ) + 1) * (C_ann * B_g * (1 - (2 : ℝ) ^ (-β))⁻¹ +
          C_low * volume.real (ball (0 : Space) R₀) * B_g) +
        (2 * (C_ann * B_g) * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
          (1 - (2 : ℝ) ^ (-β))⁻¹) + 2 * (C_low * volume.real (ball (0 : Space) R₀) * B_g)) ≤
        ((k : ℝ) + 1) * (((1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann + C_low) *
          (1 + volume.real (ball (0 : Space) R₀)) * B_g) +
        (2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
          (1 - (2 : ℝ) ^ (-β))⁻¹) + 2 * C_low) * (1 + volume.real (ball (0 : Space) R₀)) * B_g := by
      gcongr
    exact hTot.trans_eq (by ring)

/-- `C^{k,β}` Hölder estimate on `ball 0 R₁` from `C^{l,β}` compactly supported data `g`
when `k + q ≤ l`. -/
theorem fullBlock_holder_of_holder {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (l k : ℕ) (hklq : (k : ℤ) + q ≤ l) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R₀ R₁ B_g : ℝ}, 0 < R₀ → 0 < R₁ → 0 ≤ B_g →
      ∀ (g : Symbol), tsupport (g : Space → ℂ) ⊆ ball (0 : Space) R₀ →
        (∀ y, ‖g y‖ ≤ B_g) →
        (∀ a b, ‖iteratedFDeriv ℝ l (g : Space → ℂ) a - iteratedFDeriv ℝ l (g : Space → ℂ) b‖ ≤
          B_g * dist a b ^ β) →
        HolderData (ball (0 : Space) R₁) (fullBlock m g) k β
          (C * (1 + volume.real (ball (0 : Space) R₀)) * B_g) := by
  let C_ann_α {j : ℕ} (α : Fin j → Fin 3) : ℝ :=
    Classical.choose (annular_block_bound_holder hm hHom (List.ofFn α) l hβ.le hβ₁.le)
  have hC_ann_α {j : ℕ} (α : Fin j → Fin 3) : 0 ≤ C_ann_α α ∧
      ∀ (n : ℕ) (g : Symbol) {B_g H : ℝ}, 0 ≤ B_g → 0 ≤ H →
        (∀ y, ‖g y‖ ≤ B_g) →
        (∀ a b, ‖iteratedFDeriv ℝ l (g : Space → ℂ) a - iteratedFDeriv ℝ l (g : Space → ℂ) b‖ ≤
          H * dist a b ^ β) →
        ∀ x : Space,
          ‖(𝓕⁻ (fun ζ : Space => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • angular ζ) *
              (freqMono (List.ofFn α) (angular ζ) * m (angular ζ)) * (𝓕 g) ζ)) x‖ ≤
            C_ann_α α * H *
              ((2 : ℝ) ^ (((q + ((List.ofFn α).length : ℤ) : ℤ) : ℝ) - (l : ℝ) - β)) ^ n :=
    Classical.choose_spec (annular_block_bound_holder hm hHom (List.ofFn α) l hβ.le hβ₁.le)
  let C_ann_j (j : ℕ) : ℝ := ∑ α : Fin j → Fin 3, C_ann_α α
  have hC_ann_j (j : ℕ) : 0 ≤ C_ann_j j :=
    Finset.sum_nonneg fun α _ => (hC_ann_α α).1
  let C_ann : ℝ := ∑ j ∈ Finset.range (k + 2), C_ann_j j
  have hC_ann : 0 ≤ C_ann := Finset.sum_nonneg fun j _ => hC_ann_j j
  obtain ⟨C_low, hC_low, hLowBound⟩ := lowFreqBlock_deriv_le hm hHom hq k
  have hqLt : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hβ)
  have h1Lt : (1 : ℝ) < (2 : ℝ) ^ (1 - β) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hβ₁)
  refine ⟨(((k : ℝ) + 1) * ((1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann + C_low) +
      (2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
        (1 - (2 : ℝ) ^ (-β))⁻¹) + 2 * C_low)), ?_, ?_⟩
  · positivity
  · intro R₀ R₁ B_g hR₀ hR₁ hBg g hSupp hgBd hgHold
    have hBasisLe (j : ℕ) (hj : j ≤ k + 1) (n : ℕ) (x : Space) :
        ‖iteratedFDeriv ℝ j (annularBlock m (n : ℤ) g) x‖ ≤
          C_ann * B_g * ((2 : ℝ) ^ (((q + (j : ℤ) : ℤ) : ℝ) - (l : ℝ) - β)) ^ n := by
      have hSum := norm_clm_le_sum_basis (iteratedFDeriv ℝ j (annularBlock m (n : ℤ) g) x)
      refine hSum.trans ?_
      have hTerm (α : Fin j → Fin 3) :
          ‖iteratedFDeriv ℝ j (annularBlock m (n : ℤ) g) x
              (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i))‖ ≤
            C_ann_α α * B_g * ((2 : ℝ) ^ (((q + (j : ℤ) : ℤ) : ℝ) - (l : ℝ) - β)) ^ n := by
        rw [annularBlock_iteratedFDeriv_basis hm hHom hq n g α x]
        simpa only [List.length_ofFn] using (hC_ann_α α).2 n g hBg hBg hgBd hgHold x
      have hSum1 : (∑ α : Fin j → Fin 3,
          ‖iteratedFDeriv ℝ j (annularBlock m (n : ℤ) g) x
              (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i))‖) ≤
            (C_ann_j j) * B_g * ((2 : ℝ) ^ (((q + (j : ℤ) : ℤ) : ℝ) - (l : ℝ) - β)) ^ n := by
        refine (Finset.sum_le_sum fun α _ => hTerm α).trans_eq ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      refine hSum1.trans ?_
      have hLeC : C_ann_j j ≤ C_ann :=
        Finset.single_le_sum (f := C_ann_j) (fun i _ => hC_ann_j i)
          (Finset.mem_range.mpr (by omega))
      gcongr
    have hAnnLe : ∀ j ≤ k, ∀ (n : ℕ) (x : Space),
        ‖iteratedFDeriv ℝ j (annularBlock m (n : ℤ) g) x‖ ≤ (C_ann * B_g) * ((2 : ℝ) ^ (-β)) ^ n := by
      intro j hj n x
      refine (hBasisLe j (hj.trans (Nat.le_succ k)) n x).trans ?_
      have hExp : ((q + (j : ℤ) : ℤ) : ℝ) - (l : ℝ) - β ≤ -β := by
        have h1 : q + (j : ℤ) ≤ (l : ℤ) := by omega
        have h2 : ((q + (j : ℤ) : ℤ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast h1
        linarith
      have hPow : ((2 : ℝ) ^ (((q + (j : ℤ) : ℤ) : ℝ) - (l : ℝ) - β)) ^ n ≤ ((2 : ℝ) ^ (-β)) ^ n :=
        pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp) n
      exact mul_le_mul_of_nonneg_left hPow (mul_nonneg hC_ann hBg)
    have hAnnNext : ∀ (n : ℕ) (x : Space),
        ‖iteratedFDeriv ℝ (k + 1) (annularBlock m (n : ℤ) g) x‖ ≤
          (C_ann * B_g) * ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n := by
      intro n x
      refine (hBasisLe (k + 1) le_rfl n x).trans ?_
      have hExp : ((q + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) - (l : ℝ) - β ≤ 1 - β := by
        have h1 : q + ((k + 1 : ℕ) : ℤ) ≤ (l : ℤ) + 1 := by omega
        have h2 : ((q + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have hR : (2 : ℝ) ^ (-β) * 2 = (2 : ℝ) ^ (1 - β) := by
        nth_rw 2 [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add (by norm_num), neg_add_eq_sub]
      have hBase : (2 : ℝ) ^ (((q + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) - (l : ℝ) - β) ≤
          (2 : ℝ) ^ (-β) * 2 := by
        rw [hR]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
      have hPow : ((2 : ℝ) ^ (((q + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) - (l : ℝ) - β)) ^ n ≤
          ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hBase n
      rw [mul_assoc (C_ann * B_g)]
      exact mul_le_mul_of_nonneg_left hPow (mul_nonneg hC_ann hBg)
    have hHold := fullBlock_holder_of_annular_bounds hm hHom hq k hβ hβ₁ hR₁
      (mul_nonneg hC_ann hBg) (mul_nonneg (mul_nonneg hC_low measureReal_nonneg) hBg)
      g hAnnLe hAnnNext (hLowBound g hSupp hgBd hBg)
    obtain ⟨J, M, H, hBd, hSum⟩ := hHold
    refine ⟨J, M, H, hBd, hSum.trans ?_⟩
    have h1V : (1 : ℝ) ≤ 1 + volume.real (ball (0 : Space) R₀) := by
      linarith [measureReal_nonneg (s := ball (0 : Space) R₀) (μ := volume)]
    have hV : volume.real (ball (0 : Space) R₀) ≤ 1 + volume.real (ball (0 : Space) R₀) := by
      linarith
    have hPos1 : 0 ≤ (1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann :=
      mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hqLt.le)) hC_ann
    have hPos2 : 0 ≤ 2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
        (1 - (2 : ℝ) ^ (-β))⁻¹) :=
      mul_nonneg (mul_nonneg (by norm_num) hC_ann)
        (add_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr h1Lt.le))
          (inv_nonneg.mpr (sub_nonneg.mpr hqLt.le)))
    have hM1 : C_ann * B_g * (1 - (2 : ℝ) ^ (-β))⁻¹ + C_low * volume.real (ball (0 : Space) R₀) * B_g ≤
        ((1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann + C_low) * (1 + volume.real (ball (0 : Space) R₀)) * B_g := by
      have hL1 : C_ann * B_g * (1 - (2 : ℝ) ^ (-β))⁻¹ =
          ((1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann) * 1 * B_g := by ring
      have hL2 : C_low * volume.real (ball (0 : Space) R₀) * B_g =
          C_low * volume.real (ball (0 : Space) R₀) * B_g := rfl
      have hR : ((1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann + C_low) * (1 + volume.real (ball (0 : Space) R₀)) * B_g =
          ((1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann) * (1 + volume.real (ball (0 : Space) R₀)) * B_g +
            C_low * (1 + volume.real (ball (0 : Space) R₀)) * B_g := by ring
      rw [hL1, hR]
      gcongr
    have hH1 : 2 * (C_ann * B_g) * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
          (1 - (2 : ℝ) ^ (-β))⁻¹) + 2 * (C_low * volume.real (ball (0 : Space) R₀) * B_g) ≤
        (2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
          (1 - (2 : ℝ) ^ (-β))⁻¹) + 2 * C_low) * (1 + volume.real (ball (0 : Space) R₀)) * B_g := by
      have hL1 : 2 * (C_ann * B_g) * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
          (1 - (2 : ℝ) ^ (-β))⁻¹) =
          (2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
            (1 - (2 : ℝ) ^ (-β))⁻¹)) * 1 * B_g := by ring
      have hL2 : 2 * (C_low * volume.real (ball (0 : Space) R₀) * B_g) =
          (2 * C_low) * volume.real (ball (0 : Space) R₀) * B_g := by ring
      have hR : (2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
            (1 - (2 : ℝ) ^ (-β))⁻¹) + 2 * C_low) * (1 + volume.real (ball (0 : Space) R₀)) * B_g =
          (2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
            (1 - (2 : ℝ) ^ (-β))⁻¹)) * (1 + volume.real (ball (0 : Space) R₀)) * B_g +
            (2 * C_low) * (1 + volume.real (ball (0 : Space) R₀)) * B_g := by ring
      rw [hL1, hL2, hR]
      have h2C : 0 ≤ 2 * C_low := by positivity
      gcongr
    have hTot : ((k : ℝ) + 1) * (C_ann * B_g * (1 - (2 : ℝ) ^ (-β))⁻¹ +
          C_low * volume.real (ball (0 : Space) R₀) * B_g) +
        (2 * (C_ann * B_g) * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
          (1 - (2 : ℝ) ^ (-β))⁻¹) + 2 * (C_low * volume.real (ball (0 : Space) R₀) * B_g)) ≤
        ((k : ℝ) + 1) * (((1 - (2 : ℝ) ^ (-β))⁻¹ * C_ann + C_low) *
          (1 + volume.real (ball (0 : Space) R₀)) * B_g) +
        (2 * C_ann * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
          (1 - (2 : ℝ) ^ (-β))⁻¹) + 2 * C_low) * (1 + volume.real (ball (0 : Space) R₀)) * B_g := by
      gcongr
    exact hTot.trans_eq (by ring)

private theorem annularBlock_far_pointwise_bound {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ {R₀ B_g : ℝ} (g : Symbol),
      tsupport (g : Space → ℂ) ⊆ ball 0 R₀ → (∀ y, ‖g y‖ ≤ B_g) → 0 ≤ B_g →
      ∀ (n : ℤ) (x : Space), max 1 (2 * R₀) ≤ ‖x‖ →
        ‖annularBlock m n g x‖ ≤
          C_K * volume.real (ball (0 : Space) R₀) * B_g *
            min (((2 : ℝ) ^ n) ^ (3 + q))
              (16 * ‖x‖ ^ (-4 : ℤ) * ((2 : ℝ) ^ n) ^ (q - 1)) := by
  obtain ⟨C_K, hCK, hDecay⟩ := angularInverse_actual_cutoff_decay (contDiff_lpAnnulus 3)
    (hasCompactSupport_lpAnnulus 3) (zero_notMem_tsupport_lpAnnulus 3) hm q hHom 4
  refine ⟨C_K, hCK, fun {R₀ B_g} g hSupp hgBd hBg n x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ ‖x‖ := le_trans (le_max_left _ _) hx
  have hx2R : 2 * R₀ ≤ ‖x‖ := le_trans (le_max_right _ _) hx
  have hxPos : 0 < ‖x‖ := by linarith
  have hConv : annularBlock m n g x =
      ∫ y : Space, angularInverse (fun ξ => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) y * g (x - y) := by
    rw [annularBlock]
    have h0 := fourierInv_annular_mul_eq_conv hm [] n g x
    simpa only [freqMono, List.length_nil, Finset.univ_eq_empty, Finset.prod_empty, one_mul] using h0
  rw [hConv, ← integral_sub_left_eq_self (fun y =>
      angularInverse (fun ξ => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) y * g (x - y)) volume x]
  simp_rw [sub_sub_cancel]
  have hPos2n : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hχ_cd : ContDiff ℝ ∞ (fun ξ : Space => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ)) :=
    (contDiff_lpAnnulus 3).comp (contDiff_id.const_smul (((2 : ℝ) ^ n)⁻¹))
  have hχ_supp : HasCompactSupport (fun ξ : Space => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ)) :=
    (hasCompactSupport_lpAnnulus 3).comp_smul (inv_ne_zero hPos2n.ne')
  have hχ₀ : (0 : Space) ∉ tsupport (fun ξ : Space => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ)) := by
    intro h0
    have hDisj : Disjoint (ball (0 : Space) ((2 : ℝ) ^ n))
        (Function.support (fun ξ : Space => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ))) := by
      rw [Set.disjoint_left]
      intro ξ hξ hS
      apply hS
      apply lpAnnulus_eq_zero_of_norm_le
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPos2n.le)]
      exact inv_mul_le_one_of_le₀ (mem_ball_zero_iff.mp hξ).le hPos2n.le
    exact Set.disjoint_left.mp (hDisj.closure_right isOpen_ball) (Metric.mem_ball_self hPos2n) h0
  let M_sym : Symbol := cutoffSchwartz hχ_cd hχ_supp hχ₀ hm
  let K_sym : Symbol := 𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularEquiv M_sym)
  have hK_eq (y : Space) : (K_sym : Space → ℂ) y =
      angularInverse (fun ξ => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) y := by
    change ((𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularEquiv M_sym) : Symbol) :
      Space → ℂ) y = _
    rw [SchwartzMap.fourierInv_coe, angularInverse_eq_inverse_frequency_dilate]
    rfl
  have hMeasK : AEStronglyMeasurable
      (fun u => angularInverse (fun ξ => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) (x - u)) volume := by
    have hEq : (fun u => angularInverse (fun ξ => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) (x - u)) =
        fun u => (K_sym : Space → ℂ) (x - u) := funext fun u => (hK_eq (x - u)).symm
    rw [hEq]
    exact (K_sym.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  let M_far : ℝ := C_K * min (((2 : ℝ) ^ n) ^ (3 + q))
    (16 * ‖x‖ ^ (-4 : ℤ) * ((2 : ℝ) ^ n) ^ (q - 1))
  have hM_nn : 0 ≤ M_far := by
    refine mul_nonneg hCK (le_min (zpow_nonneg hPos2n.le _) ?_)
    positivity
  have hIntDom : Integrable (fun u : Space =>
      M_far * B_g * (ball (0 : Space) R₀).indicator (fun _ => (1 : ℝ)) u) volume :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (hs := measure_ball_lt_top.ne))).const_mul _
  have hMeasInt : AEStronglyMeasurable (fun u =>
      angularInverse (fun ξ => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) (x - u) * g u) volume :=
    hMeasK.mul g.continuous.aestronglyMeasurable
  have hPt : ∀ u : Space,
      ‖angularInverse (fun ξ => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) (x - u) * g u‖ ≤
        M_far * B_g * (ball (0 : Space) R₀).indicator (fun _ => (1 : ℝ)) u := by
    intro u
    by_cases hu : u ∈ ball (0 : Space) R₀
    · rw [Set.indicator_of_mem hu, mul_one, norm_mul]
      have hDist : ‖x‖ / 2 ≤ ‖x - u‖ := by
        have huR : ‖u‖ < R₀ := mem_ball_zero_iff.mp hu
        have hTri : ‖x‖ ≤ ‖x - u‖ + ‖u‖ := norm_le_norm_sub_add x u
        linarith
      have hDecU := hDecay n (x - u)
      have hSmall : (1 + (2 : ℝ) ^ n * ‖x - u‖)⁻¹ ^ 4 ≤ 1 := by
        have hOne : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ n * ‖x - u‖ := by
          linarith [mul_nonneg hPos2n.le (norm_nonneg (x - u))]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hOne)
      have hBig : (1 + (2 : ℝ) ^ n * ‖x - u‖)⁻¹ ^ 4 ≤
          16 * ‖x‖ ^ (-4 : ℤ) * ((2 : ℝ) ^ n) ^ (-4 : ℤ) := by
        have hDen : (2 : ℝ) ^ n * ‖x‖ / 2 ≤ 1 + (2 : ℝ) ^ n * ‖x - u‖ := by
          have h1 : (2 : ℝ) ^ n * (‖x‖ / 2) ≤ (2 : ℝ) ^ n * ‖x - u‖ :=
            mul_le_mul_of_nonneg_left hDist hPos2n.le
          linarith
        have hInv : (1 + (2 : ℝ) ^ n * ‖x - u‖)⁻¹ ≤ ((2 : ℝ) ^ n * ‖x‖ / 2)⁻¹ :=
          inv_anti₀ (by positivity) hDen
        have hPow4 : (1 + (2 : ℝ) ^ n * ‖x - u‖)⁻¹ ^ 4 ≤ (((2 : ℝ) ^ n * ‖x‖ / 2)⁻¹) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hInv 4
        refine hPow4.trans_eq ?_
        simp only [zpow_neg, div_eq_mul_inv, mul_inv, inv_inv, mul_pow]
        norm_num
        ring
      have hK_bd : ‖angularInverse (fun ξ => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) (x - u)‖ ≤
          M_far := by
        dsimp [M_far]
        refine (hDecay n (x - u)).trans ?_
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hCK
        · rw [mul_comm (3 + q) n, zpow_mul, div_eq_mul_inv, ← inv_pow]
          exact mul_le_of_le_one_right (zpow_nonneg hPos2n.le (3 + q)) hSmall
        · rw [mul_comm (3 + q) n, zpow_mul, div_eq_mul_inv, ← inv_pow]
          have hStep := mul_le_mul_of_nonneg_left hBig (zpow_nonneg hPos2n.le (3 + q))
          refine hStep.trans_eq ?_
          rw [show ((2 : ℝ) ^ n) ^ (3 + q) * (16 * ‖x‖ ^ (-4 : ℤ) * ((2 : ℝ) ^ n) ^ (-4 : ℤ)) =
              16 * ‖x‖ ^ (-4 : ℤ) * (((2 : ℝ) ^ n) ^ (3 + q) * ((2 : ℝ) ^ n) ^ (-4 : ℤ)) by ring,
            ← zpow_add₀ hPos2n.ne', show (3 + q : ℤ) + -4 = q - 1 by ring]
      exact mul_le_mul hK_bd (hgBd u) (norm_nonneg _) hM_nn
    · have hNot : u ∉ tsupport (g : Space → ℂ) := fun hm => hu (hSupp hm)
      rw [Set.indicator_of_notMem hu, mul_zero, image_eq_zero_of_notMem_tsupport hNot,
        mul_zero, norm_zero]
  have hInt : Integrable (fun u =>
      angularInverse (fun ξ => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) (x - u) * g u) volume :=
    hIntDom.mono' hMeasInt (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hPt u)
  have hIntMono :
      ∫ u : Space, ‖angularInverse (fun ξ => lpAnnulus 3 (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) (x - u) * g u‖ ≤
        ∫ u : Space, M_far * B_g * (ball (0 : Space) R₀).indicator (fun _ => (1 : ℝ)) u :=
    integral_mono_ae hInt.norm hIntDom (Eventually.of_forall hPt)
  refine (norm_integral_le_integral_norm _).trans (hIntMono.trans_eq ?_)
  rw [integral_const_mul, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
    mul_one]
  dsimp [M_far]; ring

private theorem lowFreq_telescope_neg {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) (x : Space) (M : ℕ) :
    lowFreqBlock m g x =
      (𝓕⁻ (fun ζ : Space =>
          (lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)) x +
        ∑ k ∈ Finset.range M, annularBlock m (-((k : ℤ) + 1)) g x := by
  have hLowInt := lowFreq_integrand_integrable hm hHom hq g x
  have hAnnInt (k : ℕ) : Integrable (fun ζ : Space =>
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
        (lpAnnulus 3 (((2 : ℝ) ^ (-((k : ℤ) + 1)))⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ)) volume := by
    have h0 := annular_multiplier_integrable hm hHom hq (-((k : ℤ) + 1)) g 0
    have hCut : Continuous (fun ζ : Space =>
        lpAnnulus 3 (((2 : ℝ) ^ (-((k : ℤ) + 1)))⁻¹ • angular ζ)) :=
      (contDiff_lpAnnulus 3).continuous.comp
        (continuous_angular.const_smul (((2 : ℝ) ^ (-((k : ℤ) + 1)))⁻¹))
    have hMeas : AEStronglyMeasurable (fun ζ : Space =>
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
          (lpAnnulus 3 (((2 : ℝ) ^ (-((k : ℤ) + 1)))⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ)) volume :=
      (continuous_fourierInv_char x).aestronglyMeasurable.mul
        ((hCut.aestronglyMeasurable.mul (aesm_multiplier hm)).mul
          (𝓕 g).continuous.aestronglyMeasurable)
    refine (integrable_norm_iff hMeas).mp (h0.congr (Eventually.of_forall fun ζ => ?_))
    dsimp only
    rw [pow_zero, one_mul]
    symm
    rw [norm_mul, Circle.norm_coe, one_mul]
  have hResInt : Integrable (fun ζ : Space =>
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
        ((lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)) volume := by
    have hDom := full_multiplier_integrable_zero hm hHom hq g
    have hCut : Continuous (fun ζ : Space => (lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((contDiff_lpCutoff 3).continuous.comp
        (continuous_angular.const_smul ((2 : ℝ) ^ M)))
    have hMeas : AEStronglyMeasurable (fun ζ : Space =>
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
          ((lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)) volume :=
      (continuous_fourierInv_char x).aestronglyMeasurable.mul
        ((hCut.aestronglyMeasurable.mul (aesm_multiplier hm)).mul
          (𝓕 g).continuous.aestronglyMeasurable)
    refine hDom.mono' hMeas (Eventually.of_forall fun ζ => ?_)
    rw [norm_mul, Circle.norm_coe, one_mul, mul_assoc (lpCutoff 3 _ : ℂ), norm_mul]
    have hBd : ‖(lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (lpCutoff_nonneg 3 _)]
      exact lpCutoff_le_one 3 _
    exact (mul_le_mul_of_nonneg_right hBd (norm_nonneg _)).trans_eq (one_mul _)
  rw [lowFreqBlock, Real.fourierInv_eq, Real.fourierInv_eq]
  simp_rw [Circle.smul_def, smul_eq_mul, annularBlock, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  rw [← integral_finsetSum _ (fun k _ => hAnnInt k),
    ← integral_add hResInt (integrable_finsetSum _ (fun k _ => hAnnInt k))]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  dsimp only
  have hTel := lpPartition_telescope 3 M ((2 : ℝ) ^ M • angular ζ)
  have hTop : ((2 : ℝ) ^ M)⁻¹ • ((2 : ℝ) ^ M • angular ζ) = angular ζ := by
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero M (by norm_num)), one_smul]
  rw [hTop] at hTel
  have hRev : (∑ k ∈ Finset.range M,
      lpAnnulus 3 (((2 : ℝ) ^ (-((k : ℤ) + 1)))⁻¹ • angular ζ)) =
      ∑ k ∈ Finset.range M, lpAnnulus 3 (((2 : ℝ) ^ k)⁻¹ • ((2 : ℝ) ^ M • angular ζ)) := by
    refine Finset.sum_bij (fun k _ => M - 1 - k)
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ hEq => by
        have h1 := Finset.mem_range.mp hk₁
        have h2 := Finset.mem_range.mp hk₂
        omega)
      (fun j hj => ⟨M - 1 - j, Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hj; omega), by
        have := Finset.mem_range.mp hj; omega⟩)
      (fun k hk => ?_)
    have hkLt : k < M := Finset.mem_range.mp hk
    have hArg : ((2 : ℝ) ^ (-((k : ℤ) + 1)))⁻¹ • angular ζ =
        ((2 : ℝ) ^ (M - 1 - k))⁻¹ • ((2 : ℝ) ^ M • angular ζ) := by
      rw [smul_smul]
      congr 1
      rw [zpow_neg, inv_inv, ← zpow_natCast (2 : ℝ) (M - 1 - k),
        ← zpow_natCast (2 : ℝ) M, ← zpow_neg, ← zpow_add₀ (by norm_num)]
      congr 1; omega
    rw [hArg]
  have hFactor : (∑ k ∈ Finset.range M, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
        (lpAnnulus 3 (((2 : ℝ) ^ (-((k : ℤ) + 1)))⁻¹ • angular ζ) * m (angular ζ) * (𝓕 g) ζ)) =
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((∑ k ∈ Finset.range M,
        lpAnnulus 3 (((2 : ℝ) ^ k)⁻¹ • ((2 : ℝ) ^ M • angular ζ))) * (m (angular ζ) * (𝓕 g) ζ)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [← hRev, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc]
  rw [hFactor, ← mul_add, mul_assoc (lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ), ← add_mul, hTel,
    ← mul_assoc (lpCutoff 3 (angular ζ) : ℂ)]

private theorem residual_integrand_meas {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) (g : Symbol) (x : Space) (M : ℕ) :
    AEStronglyMeasurable (fun ζ : Space => (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
      ((lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)) volume := by
  have hCut : Continuous (fun ζ : Space => (lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((contDiff_lpCutoff 3).continuous.comp
      (continuous_angular.const_smul ((2 : ℝ) ^ M)))
  exact (continuous_fourierInv_char x).aestronglyMeasurable.mul
    ((hCut.aestronglyMeasurable.mul (aesm_multiplier hm)).mul
      (𝓕 g).continuous.aestronglyMeasurable)

private theorem residual_integrand_dom (m : Space → ℂ) (g : Symbol) (x : Space) (M : ℕ) :
    ∀ᵐ ζ : Space ∂volume, ‖(𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
      ((lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)‖ ≤
      ‖m (angular ζ) * (𝓕 g) ζ‖ := by
  refine Eventually.of_forall fun ζ => ?_
  rw [norm_mul, Circle.norm_coe, one_mul, mul_assoc (lpCutoff 3 _ : ℂ), norm_mul]
  have hBd : ‖(lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (lpCutoff_nonneg 3 _)]
    exact lpCutoff_le_one 3 _
  exact (mul_le_mul_of_nonneg_right hBd (norm_nonneg _)).trans_eq (one_mul _)

private theorem residual_integrand_lim (m : Space → ℂ) (g : Symbol) (x : Space) :
    ∀ᵐ ζ : Space ∂volume, Tendsto (fun M : ℕ => (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
      ((lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)) atTop (𝓝 0) := by
  filter_upwards [ae_ne_zero_space] with ζ hζ
  have hAngPos : 0 < ‖angular ζ‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hζ
    simpa only [angular, smul_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero,
      or_self, false_or] using h0
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (2 * ‖angular ζ‖⁻¹) (by norm_num : (1 : ℝ) < 2)
  have hEv : ∀ᶠ M in atTop,
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ) = 0 := by
    refine eventually_atTop.mpr ⟨M₀, fun M hM => ?_⟩
    have hTwo : 2 ≤ ‖(2 : ℝ) ^ M • angular ζ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) M)]
      have hPow : 2 * ‖angular ζ‖⁻¹ ≤ (2 : ℝ) ^ M :=
        hM₀.le.trans (pow_le_pow_right₀ (by norm_num) hM)
      calc
        (2 : ℝ) = (2 * ‖angular ζ‖⁻¹) * ‖angular ζ‖ := by field_simp [hAngPos.ne']
        _ ≤ (2 : ℝ) ^ M * ‖angular ζ‖ := mul_le_mul_of_nonneg_right hPow hAngPos.le
    rw [lpCutoff_eq_zero hTwo, Complex.ofReal_zero, zero_mul, zero_mul, mul_zero]
  exact tendsto_const_nhds.congr' (hEv.mono fun M h => h.symm)

private theorem residualBlock_dct {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) (x : Space) :
    Tendsto (fun M : ℕ => ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
        ((lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ))
      atTop (𝓝 (∫ _ : Space, (0 : ℂ))) := by
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun ζ => ‖m (angular ζ) * (𝓕 g) ζ‖) ?_ ?_ ?_ ?_
  · exact residual_integrand_meas hm g x
  · exact full_multiplier_integrable_zero hm hHom hq g
  · exact residual_integrand_dom m g x
  · exact residual_integrand_lim m g x

private theorem residualBlock_tendsto_zero {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) (x : Space) :
    Tendsto (fun M : ℕ => (𝓕⁻ (fun ζ : Space =>
        (lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)) x)
      atTop (𝓝 0) := by
  have hFunEq : (fun M : ℕ => (𝓕⁻ (fun ζ : Space =>
      (lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)) x) =
      fun M : ℕ => ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
        ((lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ) := by
    ext M
    rw [Real.fourierInv_eq]
    simp_rw [Circle.smul_def, smul_eq_mul]
  rw [hFunEq, ← integral_zero (α := Space) (G := ℂ) (μ := volume)]
  exact residualBlock_dct hm hHom hq g x

/-- Spatial decay `‖fullBlock m g x‖ ≤ C * volume.real (ball 0 R₀) * B_g * ‖x‖ ^ (-(3 + q))`
for `-2 ≤ q ≤ 0` and `max 1 (2 * R₀) ≤ ‖x‖`. -/
theorem fullBlock_decay {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (hq0 : q ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R₀ B_g : ℝ} (g : Symbol),
      tsupport (g : Space → ℂ) ⊆ ball (0 : Space) R₀ → (∀ y, ‖g y‖ ≤ B_g) → 0 ≤ B_g →
      ∀ x : Space, max 1 (2 * R₀) ≤ ‖x‖ →
        ‖fullBlock m g x‖ ≤ C * volume.real (ball (0 : Space) R₀) * B_g * ‖x‖ ^ (-(3 + q)) := by
  obtain ⟨C_K, hCK, hFar⟩ := annularBlock_far_pointwise_bound hm hHom
  refine ⟨C_K * 64, by positivity, fun {R₀ B_g} g hSupp hgBd hBg x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ ‖x‖ := le_trans (le_max_left _ _) hx
  have hxPos : 0 < ‖x‖ := by linarith
  let K₀ : ℕ := Nat.log 2 ⌊‖x‖⌋₊
  have hFloorPos : 0 < ⌊‖x‖⌋₊ := Nat.floor_pos.mpr hx1
  have hK₀_lo : (2 : ℝ) ^ K₀ ≤ ‖x‖ := by
    have h1 : 2 ^ K₀ ≤ ⌊‖x‖⌋₊ := Nat.pow_log_le_self 2 hFloorPos.ne'
    have h2 : ((2 ^ K₀ : ℕ) : ℝ) ≤ (⌊‖x‖⌋₊ : ℝ) := by exact_mod_cast h1
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2.trans (Nat.floor_le hxPos.le)
  have hK₀_hi : ‖x‖ < (2 : ℝ) ^ (K₀ + 1) := by
    have h1 : ⌊‖x‖⌋₊ < 2 ^ (K₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊‖x‖⌋₊
    have h2 : (⌊‖x‖⌋₊ : ℝ) + 1 ≤ ((2 ^ (K₀ + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    exact (Nat.lt_floor_add_one ‖x‖).trans_le (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2)
  have hGeomSum (L : ℕ) : (∑ d ∈ Finset.range L, ((2 : ℝ)⁻¹) ^ d) ≤ 2 := by
    have hEq := geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1) L
    have hNonneg : 0 ≤ ((2 : ℝ)⁻¹) ^ L := pow_nonneg (by norm_num) L
    have hSimp : (((2 : ℝ)⁻¹) ^ L - 1) / ((2 : ℝ)⁻¹ - 1) = 2 - 2 * ((2 : ℝ)⁻¹) ^ L := by ring
    rw [hEq, hSimp]
    linarith
  have hIcoBound (M N : ℕ) :
      (∑ n ∈ Finset.Ico (-(M : ℤ)) (N : ℤ), ‖annularBlock m n g x‖) ≤
        (C_K * 64) * volume.real (ball (0 : Space) R₀) * B_g * ‖x‖ ^ (-(3 + q)) := by
    let F : ℤ → ℝ := fun n => ‖annularBlock m n g x‖
    let s := Finset.Ico (-(M : ℤ)) (N : ℤ)
    let sLo := s.filter (fun n : ℤ => n < -(K₀ : ℤ))
    let sHi := s.filter (fun n : ℤ => -(K₀ : ℤ) ≤ n)
    have hSplit : (∑ n ∈ s, F n) = (∑ n ∈ sLo, F n) + ∑ n ∈ sHi, F n := by
      simpa only [sLo, sHi, not_lt] using (Finset.sum_filter_add_sum_filter_not s (· < -(K₀ : ℤ)) F).symm
    have hVolB : 0 ≤ C_K * volume.real (ball (0 : Space) R₀) * B_g :=
      mul_nonneg (mul_nonneg hCK measureReal_nonneg) hBg
    have hLoSum : (∑ n ∈ sLo, F n) ≤
        2 * (C_K * volume.real (ball (0 : Space) R₀) * B_g * ‖x‖ ^ (-(3 + q))) := by
      have hTerm : ∀ n ∈ sLo,
          F n ≤ (C_K * volume.real (ball (0 : Space) R₀) * B_g * ‖x‖ ^ (-(3 + q))) *
            ((2 : ℝ)⁻¹) ^ ((-(K₀ : ℤ) - 1 - n).toNat) := by
        intro n hn
        have hnLt : n < -(K₀ : ℤ) := (Finset.mem_filter.mp hn).2
        let d : ℕ := (-(K₀ : ℤ) - 1 - n).toNat
        have hnEq : n = -((K₀ : ℤ) + 1) + -(d : ℤ) := by
          dsimp [d]; omega
        have hPow2 : (2 : ℝ) ^ n ≤ ‖x‖⁻¹ * ((2 : ℝ)⁻¹) ^ d := by
          rw [hnEq, zpow_add₀ (by norm_num), zpow_neg, zpow_neg, zpow_natCast, ← inv_pow]
          have hBase : ((2 : ℝ) ^ ((K₀ : ℤ) + 1))⁻¹ ≤ ‖x‖⁻¹ := by
            refine inv_anti₀ hxPos ?_
            have hK1 : ((2 : ℝ) ^ ((K₀ : ℤ) + 1)) = (2 : ℝ) ^ (K₀ + 1) := by
              rw [← zpow_natCast (2 : ℝ) (K₀ + 1)]; norm_cast
            rw [hK1]
            exact hK₀_hi.le
          exact mul_le_mul_of_nonneg_right hBase (pow_nonneg (by norm_num) d)
        have hExp3q : 1 ≤ 3 + q := by omega
        have hPow3q : ((2 : ℝ) ^ n) ^ (3 + q) ≤ ‖x‖ ^ (-(3 + q)) * ((2 : ℝ)⁻¹) ^ d := by
          have hPos2n : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
          rw [← Real.rpow_intCast ((2 : ℝ) ^ n), ← Real.rpow_intCast ‖x‖]
          have h1 : ((2 : ℝ) ^ n) ^ ((3 + q : ℤ) : ℝ) ≤
              (‖x‖⁻¹ * ((2 : ℝ)⁻¹) ^ d) ^ ((3 + q : ℤ) : ℝ) :=
            Real.rpow_le_rpow hPos2n.le hPow2 (by exact_mod_cast (by omega : (0 : ℤ) ≤ 3 + q))
          refine h1.trans ?_
          rw [Real.mul_rpow (inv_nonneg.mpr hxPos.le) (pow_nonneg (by norm_num) d),
            Real.inv_rpow hxPos.le, ← Real.rpow_neg hxPos.le,
            show -((3 + q : ℤ) : ℝ) = ((-(3 + q) : ℤ) : ℝ) by push_cast; ring,
            Real.rpow_intCast ‖x‖ (-(3 + q)),
            Real.rpow_intCast (((2 : ℝ)⁻¹) ^ d) (3 + q)]
          refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hxPos.le _)
          have hLe : d ≤ d * (3 + q).toNat := Nat.le_mul_of_pos_right d (by omega)
          have hExpEq : (d : ℤ) * (3 + q) = ((d * (3 + q).toNat : ℕ) : ℤ) := by
            push_cast
            have : ((3 + q).toNat : ℤ) = 3 + q := by omega
            rw [this]
          rw [← zpow_natCast (2 : ℝ)⁻¹ d, ← zpow_mul, hExpEq, zpow_natCast]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hLe
        have hF := (hFar g hSupp hgBd hBg n x hx).trans
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hVolB)
        exact hF.trans ((mul_le_mul_of_nonneg_left hPow3q hVolB).trans_eq (by ring))
      refine (Finset.sum_le_sum hTerm).trans ?_
      rw [← Finset.mul_sum]
      have hInj : ∑ n ∈ sLo, ((2 : ℝ)⁻¹) ^ ((-(K₀ : ℤ) - 1 - n).toNat) ≤
          ∑ d ∈ Finset.range (M + K₀ + 2), ((2 : ℝ)⁻¹) ^ d := by
        have hImg : ∑ n ∈ sLo, ((2 : ℝ)⁻¹) ^ ((-(K₀ : ℤ) - 1 - n).toNat) =
            ∑ d ∈ sLo.image (fun n => (-(K₀ : ℤ) - 1 - n).toNat), ((2 : ℝ)⁻¹) ^ d := by
          symm
          refine Finset.sum_image fun n₁ hn₁ n₂ hn₂ hEq => ?_
          have h1 := (Finset.mem_filter.mp hn₁).2
          have h2 := (Finset.mem_filter.mp hn₂).2
          omega
        rw [hImg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (by norm_num) _)
        intro d hd
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
        have h2 := (Finset.mem_filter.mp hn).2
        exact Finset.mem_range.mpr (by omega)
      exact (mul_le_mul_of_nonneg_left (hInj.trans (hGeomSum _))
        (mul_nonneg hVolB (zpow_nonneg hxPos.le _))).trans_eq (by ring)
    have hHiSum : (∑ n ∈ sHi, F n) ≤
        32 * (C_K * volume.real (ball (0 : Space) R₀) * B_g * ‖x‖ ^ (-(3 + q))) := by
      have hTerm : ∀ n ∈ sHi,
          F n ≤ (16 * (C_K * volume.real (ball (0 : Space) R₀) * B_g * ‖x‖ ^ (-(3 + q)))) *
            ((2 : ℝ)⁻¹) ^ ((n + (K₀ : ℤ)).toNat) := by
        intro n hn
        have hnGe : -(K₀ : ℤ) ≤ n := (Finset.mem_filter.mp hn).2
        let d : ℕ := (n + (K₀ : ℤ)).toNat
        have hnEq : n = -(K₀ : ℤ) + (d : ℤ) := by
          dsimp [d]; omega
        have hPow2 : ‖x‖⁻¹ * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ n := by
          rw [hnEq, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_natCast]
          have hBase : ‖x‖⁻¹ ≤ ((2 : ℝ) ^ K₀)⁻¹ := by
            refine inv_anti₀ (by positivity) ?_
            exact hK₀_lo
          exact mul_le_mul_of_nonneg_right hBase (pow_nonneg (by norm_num) d)
        have hExpQ1 : q - 1 ≤ -1 := by omega
        have hPowQ1 : ((2 : ℝ) ^ n) ^ (q - 1) ≤ ‖x‖ ^ (1 - q) * ((2 : ℝ)⁻¹) ^ d := by
          have hPosProd : 0 < ‖x‖⁻¹ * (2 : ℝ) ^ d := by positivity
          have hPos2n : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
          have hInvLe : ((2 : ℝ) ^ n)⁻¹ ≤ (‖x‖⁻¹ * (2 : ℝ) ^ d)⁻¹ := inv_anti₀ hPosProd hPow2
          have hInvEq : ((2 : ℝ) ^ n) ^ (q - 1) = (((2 : ℝ) ^ n)⁻¹) ^ (1 - q) := by
            rw [inv_zpow, ← zpow_neg, show -(1 - q) = q - 1 by ring]
          have hRhsEq : (‖x‖⁻¹ * (2 : ℝ) ^ d)⁻¹ ^ (1 - q) =
              ‖x‖ ^ (1 - q) * ((2 : ℝ) ^ d) ^ (q - 1) := by
            rw [mul_inv, inv_inv, mul_zpow, inv_zpow, ← zpow_neg, show -(1 - q) = q - 1 by ring]
          have h1 : ((2 : ℝ) ^ n) ^ (q - 1) ≤ ‖x‖ ^ (1 - q) * ((2 : ℝ) ^ d) ^ (q - 1) := by
            rw [hInvEq, ← hRhsEq, ← Real.rpow_intCast (((2 : ℝ) ^ n)⁻¹),
              ← Real.rpow_intCast (‖x‖⁻¹ * (2 : ℝ) ^ d)⁻¹]
            exact Real.rpow_le_rpow (inv_nonneg.mpr hPos2n.le) hInvLe
              (by exact_mod_cast (by omega : (0 : ℤ) ≤ 1 - q))
          refine h1.trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hxPos.le _)
          have hLe : d ≤ d * (1 - q).toNat := Nat.le_mul_of_pos_right d (by omega)
          have hExpEq : (d : ℤ) * (q - 1) = -((d * (1 - q).toNat : ℕ) : ℤ) := by
            push_cast
            have : ((1 - q).toNat : ℤ) = 1 - q := by omega
            rw [this]; ring
          rw [← zpow_natCast (2 : ℝ) d, ← zpow_mul, hExpEq, zpow_neg, zpow_natCast, ← inv_pow]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hLe
        have hF := (hFar g hSupp hgBd hBg n x hx).trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hVolB)
        refine hF.trans ?_
        have hMul1 : 16 * ‖x‖ ^ (-4 : ℤ) * ((2 : ℝ) ^ n) ^ (q - 1) ≤
            16 * ‖x‖ ^ (-4 : ℤ) * (‖x‖ ^ (1 - q) * ((2 : ℝ)⁻¹) ^ d) :=
          mul_le_mul_of_nonneg_left hPowQ1 (by positivity)
        have hMul : 16 * ‖x‖ ^ (-4 : ℤ) * ((2 : ℝ) ^ n) ^ (q - 1) ≤
            16 * ‖x‖ ^ (-(3 + q)) * ((2 : ℝ)⁻¹) ^ d := by
          refine hMul1.trans_eq ?_
          rw [mul_assoc 16, ← mul_assoc (‖x‖ ^ (-4 : ℤ)), ← zpow_add₀ hxPos.ne',
            show (-4 : ℤ) + (1 - q) = -(3 + q) by ring, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hMul hVolB).trans_eq (by ring)
      refine (Finset.sum_le_sum hTerm).trans ?_
      rw [← Finset.mul_sum]
      have hInj : ∑ n ∈ sHi, ((2 : ℝ)⁻¹) ^ ((n + (K₀ : ℤ)).toNat) ≤
          ∑ d ∈ Finset.range (N + K₀ + 2), ((2 : ℝ)⁻¹) ^ d := by
        have hImg : ∑ n ∈ sHi, ((2 : ℝ)⁻¹) ^ ((n + (K₀ : ℤ)).toNat) =
            ∑ d ∈ sHi.image (fun n => (n + (K₀ : ℤ)).toNat), ((2 : ℝ)⁻¹) ^ d := by
          symm
          refine Finset.sum_image fun n₁ hn₁ n₂ hn₂ hEq => ?_
          have h1 := (Finset.mem_filter.mp hn₁).2
          have h2 := (Finset.mem_filter.mp hn₂).2
          omega
        rw [hImg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (by norm_num) _)
        intro d hd
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
        have h2 := (Finset.mem_filter.mp hn).2
        exact Finset.mem_range.mpr (by omega)
      exact (mul_le_mul_of_nonneg_left (hInj.trans (hGeomSum _))
        (show 0 ≤ 16 * (C_K * volume.real (ball (0 : Space) R₀) * B_g * ‖x‖ ^ (-(3 + q))) by positivity)).trans_eq
          (by ring)
    rw [hSplit]
    have hNonneg : 0 ≤ C_K * volume.real (ball (0 : Space) R₀) * B_g * ‖x‖ ^ (-(3 + q)) :=
      mul_nonneg hVolB (zpow_nonneg hxPos.le _)
    linarith
  have hPartMN (M N : ℕ) :
      ‖lowFreqBlock m g x + ∑ n ∈ Finset.range N, annularBlock m (n : ℤ) g x‖ ≤
        ‖(𝓕⁻ (fun ζ : Space =>
            (lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)) x‖ +
          (C_K * 64) * volume.real (ball (0 : Space) R₀) * B_g * ‖x‖ ^ (-(3 + q)) := by
    rw [lowFreq_telescope_neg hm hHom hq g x M, add_assoc]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))).trans ?_
    have hNegEq : (∑ k ∈ Finset.range M, ‖annularBlock m (-((k : ℤ) + 1)) g x‖) =
        ∑ n ∈ Finset.Ico (-(M : ℤ)) 0, ‖annularBlock m n g x‖ := by
      refine Finset.sum_bij (fun k _ => -((k : ℤ) + 1))
        (fun k hk => Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hk; omega))
        (fun k₁ _ k₂ _ hEq => by omega)
        (fun n hn => ⟨(-n - 1).toNat, Finset.mem_range.mpr (by
          have h1 := Finset.mem_Ico.mp hn; omega), by
          have h1 := Finset.mem_Ico.mp hn; omega⟩)
        (fun _ _ => rfl)
    have hPosEq : (∑ n ∈ Finset.range N, ‖annularBlock m (n : ℤ) g x‖) =
        ∑ n ∈ Finset.Ico 0 (N : ℤ), ‖annularBlock m n g x‖ := by
      refine Finset.sum_bij (fun n : ℕ => fun _ => (n : ℤ))
        (fun n hn => Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hn; omega))
        (fun n₁ _ n₂ _ hEq => by omega)
        (fun n hn => ⟨n.toNat, Finset.mem_range.mpr (by
          have h1 := Finset.mem_Ico.mp hn; omega), by
          have h1 := Finset.mem_Ico.mp hn; omega⟩)
        (fun _ _ => rfl)
    have hDisj : Disjoint (Finset.Ico (-(M : ℤ)) 0) (Finset.Ico 0 (N : ℤ)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := Finset.mem_Ico.mp hn1
      have h2 := Finset.mem_Ico.mp hn2
      omega
    have hUnion : Finset.Ico (-(M : ℤ)) 0 ∪ Finset.Ico 0 (N : ℤ) = Finset.Ico (-(M : ℤ)) (N : ℤ) :=
      Finset.Ico_union_Ico_eq_Ico (by omega : -(M : ℤ) ≤ 0) (by omega : (0 : ℤ) ≤ (N : ℤ))
    rw [hNegEq, hPosEq, ← Finset.sum_union hDisj, hUnion]
    exact hIcoBound M N
  have hLimitN (M : ℕ) :
      ‖fullBlock m g x‖ ≤
        ‖(𝓕⁻ (fun ζ : Space =>
            (lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)) x‖ +
          (C_K * 64) * volume.real (ball (0 : Space) R₀) * B_g * ‖x‖ ^ (-(3 + q)) :=
    le_of_tendsto ((fullBlock_tendsto_partial_sums hm hHom hq g x).norm)
      (Eventually.of_forall fun N => hPartMN M N)
  have hLimM : Tendsto (fun M : ℕ =>
      ‖(𝓕⁻ (fun ζ : Space =>
          (lpCutoff 3 ((2 : ℝ) ^ M • angular ζ) : ℂ) * m (angular ζ) * (𝓕 g) ζ)) x‖ +
        (C_K * 64) * volume.real (ball (0 : Space) R₀) * B_g * ‖x‖ ^ (-(3 + q)))
      atTop (𝓝 ((C_K * 64) * volume.real (ball (0 : Space) R₀) * B_g * ‖x‖ ^ (-(3 + q)))) := by
    have hZ := (residualBlock_tendsto_zero hm hHom hq g x).norm
    simpa only [norm_zero, zero_add] using hZ.add tendsto_const_nhds
  exact ge_of_tendsto hLimM (Eventually.of_forall hLimitN)

end LowFreqAndFullMultiplier

/-! ## Whole-space Stokes solver, weak uniqueness, Schauder & spatial decay -/

section WholeSpaceStokes

private def basisVec (j : Fin 3) : Space := EuclideanSpace.single j (1 : ℝ)

private lemma norm_basisVec (j : Fin 3) : ‖basisVec j‖ = 1 := by
  simp [basisVec, PiLp.norm_single]

private def coordProjCLM (j : Fin 3) : Cartesian →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

private lemma coordProjCLM_apply (j : Fin 3) (x : Cartesian) : coordProjCLM j x = x j := rfl

private lemma norm_coordProjCLM_le (j : Fin 3) : ‖coordProjCLM j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, coordProjCLM_apply, Real.norm_eq_abs]
  exact PiLp.norm_apply_le x j

private def coordInjectCLM (j : Fin 3) : ℝ →L[ℝ] Cartesian :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec j)

private lemma coordInjectCLM_apply (j : Fin 3) (c : ℝ) : coordInjectCLM j c = c • basisVec j := rfl

private lemma norm_coordInjectCLM_le (j : Fin 3) : ‖coordInjectCLM j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
  rw [one_mul, coordInjectCLM_apply, norm_smul, norm_basisVec, mul_one]

private def tensorEntryCLM (l k : Fin 3) : Tensor →L[ℝ] ℝ :=
  (coordProjCLM l).comp (ContinuousLinearMap.apply ℝ Cartesian (basisVec k))

private lemma tensorEntryCLM_apply (l k : Fin 3) (A : Tensor) :
    tensorEntryCLM l k A = A (basisVec k) l := rfl

private lemma norm_tensorEntryCLM_le (l k : Fin 3) : ‖tensorEntryCLM l k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  rw [one_mul, tensorEntryCLM_apply, Real.norm_eq_abs]
  refine (PiLp.norm_apply_le (A (basisVec k)) l).trans ?_
  exact (A.le_opNorm (basisVec k)).trans (by rw [norm_basisVec, mul_one])

private lemma norm_ofRealCLM_le : ‖Complex.ofRealCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  simp

private lemma norm_reCLM_le : ‖Complex.reCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm z

private lemma contDiff_coord_complex (a : Fin 3) :
    ContDiff ℝ ∞ (fun ξ : Space => (ξ a : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (coordProjCLM a).contDiff

private lemma contDiff_radiusSq : ContDiff ℝ ∞ radiusSq := by
  have hEq : radiusSq = fun ξ : Space => ∑ j : Fin 3, (ξ j : ℂ) ^ 2 := by
    ext ξ; exact (sum_coords_sq ξ).symm
  rw [hEq]
  exact ContDiff.sum fun j _ => (contDiff_coord_complex j).pow 2

private lemma radiusSq_smul (a : ℝ) (ξ : Space) :
    radiusSq (a • ξ) = (a : ℂ) ^ 2 * radiusSq ξ := by
  rw [← sum_coords_sq, ← sum_coords_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [PiLp.smul_apply, mul_pow]

private lemma contDiffAt_velocityForce (η : ℝ) (hη : 0 < η) (i j : Fin 3) :
    ∀ ξ ≠ 0, ContDiffAt ℝ ∞ (fun ξ => velocityForce η ξ (basisVel i) j) ξ := by
  intro ξ hξ
  have hQ := radiusSq_ne_zero hξ
  have hηQ : (η : ℂ) * radiusSq ξ ≠ 0 := mul_ne_zero (by exact_mod_cast hη.ne') hQ
  have hDotCd : ContDiffAt ℝ ∞ (fun ξ => dot ξ (basisVel i)) ξ :=
    ContDiffAt.sum fun k _ => (contDiff_coord_complex k).contDiffAt.mul contDiffAt_const
  have hProjCd : ContDiffAt ℝ ∞ (fun ξ => project ξ (basisVel i) j) ξ := by
    have hEq : (fun ξ => project ξ (basisVel i) j) =
        fun ξ => (basisVel i j) - (ξ j : ℂ) * (dot ξ (basisVel i) * (radiusSq ξ)⁻¹) := by
      ext ζ; simp [project, div_eq_mul_inv]
    rw [hEq]
    exact contDiffAt_const.sub ((contDiff_coord_complex j).contDiffAt.mul
      (hDotCd.mul (contDiff_radiusSq.contDiffAt.inv hQ)))
  have hEq : (fun ξ => velocityForce η ξ (basisVel i) j) =
      fun ξ => project ξ (basisVel i) j * ((η : ℂ) * radiusSq ξ)⁻¹ := by
    ext ζ; simp [velocityForce, div_eq_mul_inv]
  rw [hEq]
  exact hProjCd.mul ((contDiffAt_const.mul contDiff_radiusSq.contDiffAt).inv hηQ)

private lemma hom_velocityForce (η : ℝ) (i j : Fin 3) :
    ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 →
      velocityForce η (a • ξ) (basisVel i) j = a ^ (-2 : ℤ) • velocityForce η ξ (basisVel i) j := by
  intro a ha ξ hξ
  have hQ := radiusSq_ne_zero hξ
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [velocityForce, project, dot, radiusSq_smul, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.real_smul, Complex.ofReal_zpow]
  rw [Finset.sum_congr rfl (fun k _ => show (a : ℂ) * (ξ k : ℂ) * basisVel i k =
    (a : ℂ) * ((ξ k : ℂ) * basisVel i k) by ring), ← Finset.mul_sum]
  field_simp [haC, hQ]

private lemma contDiffAt_velocityFlux (η : ℝ) (hη : 0 < η) (l i j : Fin 3) :
    ∀ ξ ≠ 0, ContDiffAt ℝ ∞ (fun ξ => velocityFlux η ξ (basisFlux l i) j) ξ := by
  intro ξ hξ
  have hQ := radiusSq_ne_zero hξ
  have hηQ : (η : ℂ) * radiusSq ξ ≠ 0 := mul_ne_zero (by exact_mod_cast hη.ne') hQ
  have hFluxCd (a : Fin 3) : ContDiffAt ℝ ∞ (fun ξ => fluxContract ξ (basisFlux l i) a) ξ :=
    ContDiffAt.sum fun k _ => (contDiff_coord_complex k).contDiffAt.mul contDiffAt_const
  have hDotCd : ContDiffAt ℝ ∞ (fun ξ => dot ξ (fluxContract ξ (basisFlux l i))) ξ :=
    ContDiffAt.sum fun a _ => (contDiff_coord_complex a).contDiffAt.mul (hFluxCd a)
  have hProjCd : ContDiffAt ℝ ∞ (fun ξ => project ξ (fluxContract ξ (basisFlux l i)) j) ξ := by
    have hEq : (fun ξ => project ξ (fluxContract ξ (basisFlux l i)) j) =
        fun ξ => fluxContract ξ (basisFlux l i) j -
          (ξ j : ℂ) * (dot ξ (fluxContract ξ (basisFlux l i)) * (radiusSq ξ)⁻¹) := by
      ext ζ; simp [project, div_eq_mul_inv]
    rw [hEq]
    exact (hFluxCd j).sub ((contDiff_coord_complex j).contDiffAt.mul
      (hDotCd.mul (contDiff_radiusSq.contDiffAt.inv hQ)))
  have hEq : (fun ξ => velocityFlux η ξ (basisFlux l i) j) =
      fun ξ => (Complex.I * project ξ (fluxContract ξ (basisFlux l i)) j) *
        ((η : ℂ) * radiusSq ξ)⁻¹ := by
    ext ζ; simp [velocityFlux, div_eq_mul_inv]
  rw [hEq]
  exact (contDiffAt_const.mul hProjCd).mul
    ((contDiffAt_const.mul contDiff_radiusSq.contDiffAt).inv hηQ)

private lemma hom_velocityFlux (η : ℝ) (l i j : Fin 3) :
    ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 →
      velocityFlux η (a • ξ) (basisFlux l i) j =
        a ^ (-1 : ℤ) • velocityFlux η ξ (basisFlux l i) j := by
  intro a ha ξ hξ
  have hQ := radiusSq_ne_zero hξ
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [velocityFlux, project, dot, fluxContract, radiusSq_smul, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.real_smul, Complex.ofReal_zpow]
  have hF (b : Fin 3) : (∑ k : Fin 3, (a : ℂ) * (ξ k : ℂ) * basisFlux l i b k) =
      (a : ℂ) * ∑ k : Fin 3, (ξ k : ℂ) * basisFlux l i b k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hF]
  rw [Finset.sum_congr rfl (fun b _ => show (a : ℂ) * (ξ b : ℂ) *
      ((a : ℂ) * ∑ k : Fin 3, (ξ k : ℂ) * basisFlux l i b k) =
    (a : ℂ) ^ 2 * ((ξ b : ℂ) * ∑ k : Fin 3, (ξ k : ℂ) * basisFlux l i b k) by ring),
    ← Finset.mul_sum]
  field_simp [haC, hQ]

private lemma contDiffAt_velocityDivergence (j : Fin 3) :
    ∀ ξ ≠ 0, ContDiffAt ℝ ∞ (fun ξ => velocityDivergence ξ 1 j) ξ := by
  intro ξ hξ
  have hEq : (fun ξ => velocityDivergence ξ 1 j) =
      fun ξ => (-Complex.I * (ξ j : ℂ) * 1) * (radiusSq ξ)⁻¹ := by
    ext ζ; simp [velocityDivergence, div_eq_mul_inv]
  rw [hEq]
  exact ((contDiffAt_const.mul (contDiff_coord_complex j).contDiffAt).mul contDiffAt_const).mul
    (contDiff_radiusSq.contDiffAt.inv (radiusSq_ne_zero hξ))

private lemma hom_velocityDivergence (j : Fin 3) :
    ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 →
      velocityDivergence (a • ξ) 1 j = a ^ (-1 : ℤ) • velocityDivergence ξ 1 j := by
  intro a ha ξ hξ
  have hQ := radiusSq_ne_zero hξ
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [velocityDivergence, radiusSq_smul, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.real_smul, Complex.ofReal_zpow]
  field_simp [haC, hQ]

private lemma contDiffAt_pressureForce (i : Fin 3) :
    ∀ ξ ≠ 0, ContDiffAt ℝ ∞ (fun ξ => pressureForce ξ (basisVel i)) ξ := by
  intro ξ hξ
  have hDotCd : ContDiffAt ℝ ∞ (fun ξ => dot ξ (basisVel i)) ξ :=
    ContDiffAt.sum fun k _ => (contDiff_coord_complex k).contDiffAt.mul contDiffAt_const
  have hEq : (fun ξ => pressureForce ξ (basisVel i)) =
      fun ξ => (-Complex.I * dot ξ (basisVel i)) * (radiusSq ξ)⁻¹ := by
    ext ζ; simp [pressureForce, div_eq_mul_inv]
  rw [hEq]
  exact (contDiffAt_const.mul hDotCd).mul (contDiff_radiusSq.contDiffAt.inv (radiusSq_ne_zero hξ))

private lemma hom_pressureForce (i : Fin 3) :
    ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 →
      pressureForce (a • ξ) (basisVel i) = a ^ (-1 : ℤ) • pressureForce ξ (basisVel i) := by
  intro a ha ξ hξ
  have hQ := radiusSq_ne_zero hξ
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [pressureForce, dot, radiusSq_smul, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.real_smul, Complex.ofReal_zpow]
  rw [Finset.sum_congr rfl (fun k _ => show (a : ℂ) * (ξ k : ℂ) * basisVel i k =
    (a : ℂ) * ((ξ k : ℂ) * basisVel i k) by ring), ← Finset.mul_sum]
  field_simp [haC, hQ]

private lemma contDiffAt_pressureFlux (l i : Fin 3) :
    ∀ ξ ≠ 0, ContDiffAt ℝ ∞ (fun ξ => pressureFlux ξ (basisFlux l i)) ξ := by
  intro ξ hξ
  have hFluxCd (a : Fin 3) : ContDiffAt ℝ ∞ (fun ξ => fluxContract ξ (basisFlux l i) a) ξ :=
    ContDiffAt.sum fun k _ => (contDiff_coord_complex k).contDiffAt.mul contDiffAt_const
  have hDotCd : ContDiffAt ℝ ∞ (fun ξ => dot ξ (fluxContract ξ (basisFlux l i))) ξ :=
    ContDiffAt.sum fun a _ => (contDiff_coord_complex a).contDiffAt.mul (hFluxCd a)
  have hEq : (fun ξ => pressureFlux ξ (basisFlux l i)) =
      fun ξ => dot ξ (fluxContract ξ (basisFlux l i)) * (radiusSq ξ)⁻¹ := by
    ext ζ; simp [pressureFlux, div_eq_mul_inv]
  rw [hEq]
  exact hDotCd.mul (contDiff_radiusSq.contDiffAt.inv (radiusSq_ne_zero hξ))

private lemma hom_pressureFlux (l i : Fin 3) :
    ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 →
      pressureFlux (a • ξ) (basisFlux l i) = a ^ (0 : ℤ) • pressureFlux ξ (basisFlux l i) := by
  intro a ha ξ hξ
  have hQ := radiusSq_ne_zero hξ
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [pressureFlux, dot, fluxContract, radiusSq_smul, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.real_smul, zpow_zero, Complex.ofReal_one, one_mul]
  have hF (b : Fin 3) : (∑ k : Fin 3, (a : ℂ) * (ξ k : ℂ) * basisFlux l i b k) =
      (a : ℂ) * ∑ k : Fin 3, (ξ k : ℂ) * basisFlux l i b k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hF]
  rw [Finset.sum_congr rfl (fun b _ => show (a : ℂ) * (ξ b : ℂ) *
      ((a : ℂ) * ∑ k : Fin 3, (ξ k : ℂ) * basisFlux l i b k) =
    (a : ℂ) ^ 2 * ((ξ b : ℂ) * ∑ k : Fin 3, (ξ k : ℂ) * basisFlux l i b k) by ring),
    ← Finset.mul_sum]
  field_simp [haC, hQ]

private lemma contDiffAt_mul_coord {m : Space → ℂ} (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ)
    (k : Fin 3) : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ (fun ξ => Complex.I * (ξ k : ℂ) * m ξ) ξ :=
  fun ξ hξ => (contDiffAt_const.mul (contDiff_coord_complex k).contDiffAt).mul (hm ξ hξ)

private lemma hom_mul_coord {m : Space → ℂ} {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ) (k : Fin 3) :
    ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 →
      Complex.I * ((a • ξ) k : ℂ) * m (a • ξ) = a ^ (q + 1) • (Complex.I * (ξ k : ℂ) * m ξ) := by
  intro a ha ξ hξ
  rw [hHom a ha ξ hξ, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul,
    Complex.real_smul, Complex.ofReal_zpow, zpow_add₀ ha.ne', zpow_one]
  push_cast
  ring

private def toSymbolReal {g : Cartesian → ℝ} (hg_supp : HasCompactSupport g)
    (hg_cd : ContDiff ℝ ∞ g) : Symbol :=
  HasCompactSupport.toSchwartzMap (hg_supp.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp hg_cd)

@[simp]
private lemma toSymbolReal_apply {g : Cartesian → ℝ} (hg_supp : HasCompactSupport g)
    (hg_cd : ContDiff ℝ ∞ g) (x : Cartesian) :
    (toSymbolReal hg_supp hg_cd : Space → ℂ) x = (g x : ℂ) := rfl

/-- Explicit complex whole-space velocity component `j` constructed from Schwartzified inputs. -/
def wholeSpaceVelocityC (η : ℝ) (fSym : Fin 3 → Symbol) (ΦSym : Fin 3 → Fin 3 → Symbol)
    (dSym : Symbol) (j : Fin 3) (x : Space) : ℂ :=
  (∑ i : Fin 3, fullBlock (fun ξ => velocityForce η ξ (basisVel i) j) (fSym i) x) +
    (∑ l : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ => velocityFlux η ξ (basisFlux l i) j) (ΦSym l i) x) +
    fullBlock (fun ξ => velocityDivergence ξ 1 j) dSym x

/-- Explicit complex whole-space pressure constructed from Schwartzified inputs. -/
def wholeSpacePressureC (η : ℝ) (fSym : Fin 3 → Symbol) (ΦSym : Fin 3 → Fin 3 → Symbol)
    (dSym : Symbol) (x : Space) : ℂ :=
  (∑ i : Fin 3, fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) x) +
    (∑ l : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ => pressureFlux ξ (basisFlux l i)) (ΦSym l i) x) +
    (2 * (η : ℂ) * dSym x)

private def fSymFun {f : Cartesian → Cartesian} (hf_supp : HasCompactSupport f)
    (hf_cd : ContDiff ℝ ∞ f) (i : Fin 3) : Symbol :=
  toSymbolReal (by simpa only [coordProjCLM_apply] using hf_supp.comp_left (map_zero (coordProjCLM i)))
    ((coordProjCLM i).contDiff.comp hf_cd)

private def ΦSymFun {Φ : Cartesian → Tensor} (hΦ_supp : HasCompactSupport Φ)
    (hΦ_cd : ContDiff ℝ ∞ Φ) (l i : Fin 3) : Symbol :=
  toSymbolReal (by simpa only [tensorEntryCLM_apply] using hΦ_supp.comp_left (map_zero (tensorEntryCLM l i)))
    ((tensorEntryCLM l i).contDiff.comp hΦ_cd)

/-- Explicit real whole-space velocity field. -/
def wholeSpaceVelocity (η : ℝ) (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor)
    (d : Cartesian → ℝ) (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ ∞ d) : Cartesian → Cartesian :=
  fun x => ∑ j : Fin 3,
    (wholeSpaceVelocityC η (fSymFun hf_supp hf_cd) (ΦSymFun hΦ_supp hΦ_cd)
      (toSymbolReal hd_supp hd_cd) j x).re • basisVec j

/-- Explicit real whole-space pressure field. -/
def wholeSpacePressure (η : ℝ) (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor)
    (d : Cartesian → ℝ) (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ ∞ d) : Cartesian → ℝ :=
  fun x => (wholeSpacePressureC η (fSymFun hf_supp hf_cd) (ΦSymFun hΦ_supp hΦ_cd)
    (toSymbolReal hd_supp hd_cd) x).re

private lemma fullBlock_contDiff {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) : ContDiff ℝ ∞ (fullBlock m g) :=
  contDiff_fourierInv_of_integrable (fun r => full_multiplier_integrable hm hHom hq g r)

private lemma wholeSpaceVelocityC_contDiff {η : ℝ} (hη : 0 < η)
    (fSym : Fin 3 → Symbol) (ΦSym : Fin 3 → Fin 3 → Symbol) (dSym : Symbol) (j : Fin 3) :
    ContDiff ℝ ∞ (wholeSpaceVelocityC η fSym ΦSym dSym j) := by
  have h1 : ContDiff ℝ ∞ (fun x => ∑ i : Fin 3,
      fullBlock (fun ξ => velocityForce η ξ (basisVel i) j) (fSym i) x) :=
    ContDiff.sum fun i _ =>
      fullBlock_contDiff (contDiffAt_velocityForce η hη i j) (hom_velocityForce η i j) (by norm_num) (fSym i)
  have h2 : ContDiff ℝ ∞ (fun x => ∑ l : Fin 3, ∑ i : Fin 3,
      fullBlock (fun ξ => velocityFlux η ξ (basisFlux l i) j) (ΦSym l i) x) :=
    ContDiff.sum fun l _ => ContDiff.sum fun i _ =>
      fullBlock_contDiff (contDiffAt_velocityFlux η hη l i j) (hom_velocityFlux η l i j) (by norm_num) (ΦSym l i)
  have h3 : ContDiff ℝ ∞ (fullBlock (fun ξ => velocityDivergence ξ 1 j) dSym) :=
    fullBlock_contDiff (contDiffAt_velocityDivergence j) (hom_velocityDivergence j) (by norm_num) dSym
  exact (h1.add h2).add h3

private lemma wholeSpacePressureC_contDiff (η : ℝ)
    (fSym : Fin 3 → Symbol) (ΦSym : Fin 3 → Fin 3 → Symbol) (dSym : Symbol) :
    ContDiff ℝ ∞ (wholeSpacePressureC η fSym ΦSym dSym) := by
  have h1 : ContDiff ℝ ∞ (fun x => ∑ i : Fin 3,
      fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) x) :=
    ContDiff.sum fun i _ =>
      fullBlock_contDiff (contDiffAt_pressureForce i) (hom_pressureForce i) (by norm_num) (fSym i)
  have h2 : ContDiff ℝ ∞ (fun x => ∑ l : Fin 3, ∑ i : Fin 3,
      fullBlock (fun ξ => pressureFlux ξ (basisFlux l i)) (ΦSym l i) x) :=
    ContDiff.sum fun l _ => ContDiff.sum fun i _ =>
      fullBlock_contDiff (contDiffAt_pressureFlux l i) (hom_pressureFlux l i) (by norm_num) (ΦSym l i)
  have h3 : ContDiff ℝ ∞ (fun x : Space => 2 * (η : ℂ) * dSym x) :=
    contDiff_const.mul (dSym.smooth (⊤ : ℕ∞))
  exact (h1.add h2).add h3

theorem wholeSpaceVelocity_contDiff {η : ℝ} (hη : 0 < η)
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) :=
  ContDiff.sum fun j _ =>
    (Complex.reCLM.contDiff.comp
      (wholeSpaceVelocityC_contDiff hη (fSymFun hf_supp hf_cd) (ΦSymFun hΦ_supp hΦ_cd)
        (toSymbolReal hd_supp hd_cd) j)).smul contDiff_const

theorem wholeSpacePressure_contDiff
    {η : ℝ} {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) :=
  Complex.reCLM.contDiff.comp
    (wholeSpacePressureC_contDiff η (fSymFun hf_supp hf_cd) (ΦSymFun hΦ_supp hΦ_cd)
      (toSymbolReal hd_supp hd_cd))

private lemma lineDeriv_re {g : Space → ℂ} {x v : Space} (hg : DifferentiableAt ℝ g x) :
    lineDeriv ℝ (fun y => (g y).re) x v = (lineDeriv ℝ g x v).re := by
  have hre : DifferentiableAt ℝ (fun y => Complex.reCLM (g y)) x :=
    Complex.reCLM.differentiableAt.comp x hg
  change lineDeriv ℝ (fun y => Complex.reCLM (g y)) x v = Complex.reCLM (lineDeriv ℝ g x v)
  rw [DifferentiableAt.lineDeriv_eq_fderiv hre, DifferentiableAt.lineDeriv_eq_fderiv hg]
  have hF : fderiv ℝ (fun y => Complex.reCLM (g y)) x = Complex.reCLM.comp (fderiv ℝ g x) :=
    (Complex.reCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  rw [hF, ContinuousLinearMap.comp_apply]

private lemma lineDeriv_ofReal {g : Space → ℝ} {x v : Space} (hg : DifferentiableAt ℝ g x) :
    lineDeriv ℝ (fun y => (g y : ℂ)) x v = Complex.ofReal (lineDeriv ℝ g x v) := by
  have hof : DifferentiableAt ℝ (fun y => Complex.ofRealCLM (g y)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hg
  change lineDeriv ℝ (fun y => Complex.ofRealCLM (g y)) x v = Complex.ofRealCLM (lineDeriv ℝ g x v)
  rw [DifferentiableAt.lineDeriv_eq_fderiv hof, DifferentiableAt.lineDeriv_eq_fderiv hg]
  have hF : fderiv ℝ (fun y => Complex.ofRealCLM (g y)) x = Complex.ofRealCLM.comp (fderiv ℝ g x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  rw [hF, ContinuousLinearMap.comp_apply]

private lemma lineDeriv_finsetSum {ι : Type*} (s : Finset ι) {F : ι → Space → ℂ}
    {x v : Space} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    lineDeriv ℝ (fun y => ∑ i ∈ s, F i y) x v = ∑ i ∈ s, lineDeriv ℝ (F i) x v := by
  have hDiff : DifferentiableAt ℝ (fun y => ∑ i ∈ s, F i y) x :=
    DifferentiableAt.fun_sum hF
  rw [DifferentiableAt.lineDeriv_eq_fderiv hDiff, fderiv_fun_sum hF, sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (DifferentiableAt.lineDeriv_eq_fderiv (hF i hi)).symm

private lemma lineDeriv_finsetSum_real {ι : Type*} (s : Finset ι) {F : ι → Space → ℝ}
    {x v : Space} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    lineDeriv ℝ (fun y => ∑ i ∈ s, F i y) x v = ∑ i ∈ s, lineDeriv ℝ (F i) x v := by
  have hDiff : DifferentiableAt ℝ (fun y => ∑ i ∈ s, F i y) x :=
    DifferentiableAt.fun_sum hF
  rw [DifferentiableAt.lineDeriv_eq_fderiv hDiff, fderiv_fun_sum hF, sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (DifferentiableAt.lineDeriv_eq_fderiv (hF i hi)).symm

private lemma basisVec_eq_basisFun (k : Fin 3) :
    basisVec k = EuclideanSpace.basisFun (Fin 3) ℝ k := by
  ext a
  simp [basisVec, EuclideanSpace.basisFun_apply]

private lemma lineDeriv_fullBlock {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) (k : Fin 3) (x : Space) :
    lineDeriv ℝ (fullBlock m g) x (basisVec k) =
      fullBlock (fun ξ => Complex.I * (ξ k : ℂ) * m ξ) g x := by
  have hCd := fullBlock_contDiff hm hHom hq g
  rw [DifferentiableAt.lineDeriv_eq_fderiv (hCd.differentiable (by simp) x)]
  have h1 : (fderiv ℝ (fullBlock m g) x) (basisVec k) =
      iteratedFDeriv ℝ 1 (fullBlock m g) x (fun _ => basisVec k) :=
    (iteratedFDeriv_one_apply (𝕜 := ℝ) (f := fullBlock m g) (x := x) (fun _ => basisVec k)).symm
  rw [h1]
  have hMeas : AEStronglyMeasurable (fun ζ : Space => m (angular ζ) * (𝓕 g) ζ) volume :=
    (aesm_multiplier hm).mul (𝓕 g).continuous.aestronglyMeasurable
  have hBasis := iteratedFDeriv_fourierInv_basis 1 hMeas
    (fun r => full_multiplier_integrable hm hHom hq g r) (fun _ => k) x
  have hEqFull : fullBlock m g = 𝓕⁻ (fun ζ : Space => m (angular ζ) * (𝓕 g) ζ) := rfl
  have hFun : (fun _ : Fin 1 => basisVec k) = fun _ : Fin 1 => EuclideanSpace.basisFun (Fin 3) ℝ k :=
    funext fun _ => basisVec_eq_basisFun k
  rw [hEqFull, hFun, hBasis]
  change 𝓕⁻ (fun ζ : Space => freqMono (List.ofFn fun _ : Fin 1 => k) (angular ζ) * (m (angular ζ) * (𝓕 g) ζ)) x =
    𝓕⁻ (fun ζ : Space => Complex.I * (angular ζ k : ℂ) * m (angular ζ) * (𝓕 g) ζ) x
  refine congrArg (fun F : Space → ℂ => 𝓕⁻ F x) (funext fun ζ => ?_)
  simp only [freqMono, List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  ring

private lemma fullBlock_integrand_integrable {m : Space → ℂ}
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) {q : ℤ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Space, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (hq : -2 ≤ q) (g : Symbol) (x : Space) :
    Integrable (fun ζ : Space => (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (m (angular ζ) * (𝓕 g) ζ)) volume := by
  have hMeas : AEStronglyMeasurable (fun ζ : Space =>
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (m (angular ζ) * (𝓕 g) ζ)) volume :=
    (continuous_fourierInv_char x).aestronglyMeasurable.mul
      ((aesm_multiplier hm).mul (𝓕 g).continuous.aestronglyMeasurable)
  refine (integrable_norm_iff hMeas).mp ((full_multiplier_integrable_zero hm hHom hq g).congr
    (Eventually.of_forall fun ζ => ?_))
  dsimp only
  symm
  rw [norm_mul, Circle.norm_coe, one_mul]

private lemma fourierInv_eq_schwartz_coe (g : Symbol) (x : Space) :
    𝓕⁻ (fun ζ : Space => ((𝓕 g : Symbol) ζ)) x = g x := by
  have h1 : (fun ζ : Space => ((𝓕 g : Symbol) ζ)) = ⇑(𝓕 g : Symbol) := rfl
  rw [h1, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

private lemma lineDeriv_wholeSpaceVelocityC {η : ℝ} (hη : 0 < η)
    (fSym : Fin 3 → Symbol) (ΦSym : Fin 3 → Fin 3 → Symbol) (dSym : Symbol)
    (j k : Fin 3) (x : Space) :
    lineDeriv ℝ (wholeSpaceVelocityC η fSym ΦSym dSym j) x (basisVec k) =
      (∑ i : Fin 3, fullBlock (fun ξ => Complex.I * (ξ k : ℂ) *
          velocityForce η ξ (basisVel i) j) (fSym i) x) +
        (∑ l : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ => Complex.I * (ξ k : ℂ) *
          velocityFlux η ξ (basisFlux l i) j) (ΦSym l i) x) +
        fullBlock (fun ξ => Complex.I * (ξ k : ℂ) * velocityDivergence ξ 1 j) dSym x := by
  have hD1 (i : Fin 3) : DifferentiableAt ℝ
      (fullBlock (fun ξ => velocityForce η ξ (basisVel i) j) (fSym i)) x :=
    (fullBlock_contDiff (contDiffAt_velocityForce η hη i j) (hom_velocityForce η i j)
      (by norm_num) (fSym i)).differentiable (by simp) x
  have hD2 (l i : Fin 3) : DifferentiableAt ℝ
      (fullBlock (fun ξ => velocityFlux η ξ (basisFlux l i) j) (ΦSym l i)) x :=
    (fullBlock_contDiff (contDiffAt_velocityFlux η hη l i j) (hom_velocityFlux η l i j)
      (by norm_num) (ΦSym l i)).differentiable (by simp) x
  have hD3 : DifferentiableAt ℝ
      (fullBlock (fun ξ => velocityDivergence ξ 1 j) dSym) x :=
    (fullBlock_contDiff (contDiffAt_velocityDivergence j) (hom_velocityDivergence j)
      (by norm_num) dSym).differentiable (by simp) x
  have hSum1 : DifferentiableAt ℝ (fun y => ∑ i : Fin 3,
      fullBlock (fun ξ => velocityForce η ξ (basisVel i) j) (fSym i) y) x :=
    DifferentiableAt.fun_sum fun i _ => hD1 i
  have hSum2 : DifferentiableAt ℝ (fun y => ∑ l : Fin 3, ∑ i : Fin 3,
      fullBlock (fun ξ => velocityFlux η ξ (basisFlux l i) j) (ΦSym l i) y) x :=
    DifferentiableAt.fun_sum fun l _ => DifferentiableAt.fun_sum fun i _ => hD2 l i
  have h12 : DifferentiableAt ℝ (fun y =>
      (∑ i : Fin 3, fullBlock (fun ξ => velocityForce η ξ (basisVel i) j) (fSym i) y) +
      (∑ l : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ => velocityFlux η ξ (basisFlux l i) j) (ΦSym l i) y)) x :=
    hSum1.fun_add hSum2
  have hAll : DifferentiableAt ℝ (wholeSpaceVelocityC η fSym ΦSym dSym j) x :=
    h12.fun_add hD3
  rw [DifferentiableAt.lineDeriv_eq_fderiv hAll]
  change (fderiv ℝ (fun y =>
      ((∑ i : Fin 3, fullBlock (fun ξ => velocityForce η ξ (basisVel i) j) (fSym i) y) +
       (∑ l : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ => velocityFlux η ξ (basisFlux l i) j) (ΦSym l i) y)) +
      fullBlock (fun ξ => velocityDivergence ξ 1 j) dSym y) x) (basisVec k) = _
  rw [fderiv_fun_add h12 hD3, fderiv_fun_add hSum1 hSum2]
  simp only [add_apply]
  have hL1 : (fderiv ℝ (fun y => ∑ i : Fin 3,
      fullBlock (fun ξ => velocityForce η ξ (basisVel i) j) (fSym i) y) x) (basisVec k) =
      ∑ i : Fin 3, lineDeriv ℝ (fullBlock (fun ξ => velocityForce η ξ (basisVel i) j) (fSym i))
        x (basisVec k) := by
    rw [← DifferentiableAt.lineDeriv_eq_fderiv hSum1,
      lineDeriv_finsetSum Finset.univ (fun i _ => hD1 i)]
  have hL2 : (fderiv ℝ (fun y => ∑ l : Fin 3, ∑ i : Fin 3,
      fullBlock (fun ξ => velocityFlux η ξ (basisFlux l i) j) (ΦSym l i) y) x) (basisVec k) =
      ∑ l : Fin 3, ∑ i : Fin 3,
        lineDeriv ℝ (fullBlock (fun ξ => velocityFlux η ξ (basisFlux l i) j) (ΦSym l i))
          x (basisVec k) := by
    rw [← DifferentiableAt.lineDeriv_eq_fderiv hSum2,
      lineDeriv_finsetSum Finset.univ (fun l _ => DifferentiableAt.fun_sum fun i _ => hD2 l i)]
    refine Finset.sum_congr rfl fun l _ =>
      lineDeriv_finsetSum Finset.univ (fun i _ => hD2 l i)
  have hL3 : (fderiv ℝ (fullBlock (fun ξ => velocityDivergence ξ 1 j) dSym) x) (basisVec k) =
      lineDeriv ℝ (fullBlock (fun ξ => velocityDivergence ξ 1 j) dSym) x (basisVec k) :=
    (DifferentiableAt.lineDeriv_eq_fderiv hD3).symm
  rw [hL1, hL2, hL3]
  simp_rw [lineDeriv_fullBlock (contDiffAt_velocityForce η hη _ j) (hom_velocityForce η _ j) (by norm_num),
    lineDeriv_fullBlock (contDiffAt_velocityFlux η hη _ _ j) (hom_velocityFlux η _ _ j) (by norm_num),
    lineDeriv_fullBlock (contDiffAt_velocityDivergence j) (hom_velocityDivergence j) (by norm_num)]

private lemma wholeSpaceVelocityC_div_eq {η : ℝ} (hη : 0 < η)
    (fSym : Fin 3 → Symbol) (ΦSym : Fin 3 → Fin 3 → Symbol) (dSym : Symbol) (x : Space) :
    ∑ j : Fin 3, lineDeriv ℝ (wholeSpaceVelocityC η fSym ΦSym dSym j) x (basisVec j) = dSym x := by
  simp_rw [lineDeriv_wholeSpaceVelocityC hη, fullBlock, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  have hInt1 (j i : Fin 3) := fullBlock_integrand_integrable (q := (-2 : ℤ) + 1)
    (contDiffAt_mul_coord (contDiffAt_velocityForce η hη i j) j)
    (hom_mul_coord (m := fun ξ => velocityForce η ξ (basisVel i) j) (hom_velocityForce η i j) j)
    (by norm_num) (fSym i) x
  have hInt2 (j l i : Fin 3) := fullBlock_integrand_integrable (q := (-1 : ℤ) + 1)
    (contDiffAt_mul_coord (contDiffAt_velocityFlux η hη l i j) j)
    (hom_mul_coord (m := fun ξ => velocityFlux η ξ (basisFlux l i) j) (hom_velocityFlux η l i j) j)
    (by norm_num) (ΦSym l i) x
  have hInt3 (j : Fin 3) := fullBlock_integrand_integrable (q := (-1 : ℤ) + 1)
    (contDiffAt_mul_coord (contDiffAt_velocityDivergence j) j)
    (hom_mul_coord (m := fun ξ => velocityDivergence ξ 1 j) (hom_velocityDivergence j) j)
    (by norm_num) dSym x
  have hSumInt (j : Fin 3) : Integrable (fun ζ : Space =>
      (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityForce η (angular ζ) (basisVel i) j) * (𝓕 (fSym i)) ζ)) +
        (∑ l : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityFlux η (angular ζ) (basisFlux l i) j) * (𝓕 (ΦSym l i)) ζ)) +
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityDivergence (angular ζ) 1 j) * (𝓕 dSym) ζ)) volume :=
    ((integrable_finsetSum Finset.univ fun i _ => hInt1 j i).add
      (integrable_finsetSum Finset.univ fun l _ =>
        integrable_finsetSum Finset.univ fun i _ => hInt2 j l i)).add (hInt3 j)
  have hCombine (j : Fin 3) :
      (∑ i : Fin 3, ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityForce η (angular ζ) (basisVel i) j) * (𝓕 (fSym i)) ζ)) +
        (∑ l : Fin 3, ∑ i : Fin 3, ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityFlux η (angular ζ) (basisFlux l i) j) * (𝓕 (ΦSym l i)) ζ)) +
        ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityDivergence (angular ζ) 1 j) * (𝓕 dSym) ζ) =
        ∫ ζ : Space,
          (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityForce η (angular ζ) (basisVel i) j) * (𝓕 (fSym i)) ζ)) +
          (∑ l : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityFlux η (angular ζ) (basisFlux l i) j) * (𝓕 (ΦSym l i)) ζ)) +
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityDivergence (angular ζ) 1 j) * (𝓕 dSym) ζ) := by
    rw [← integral_finsetSum _ (fun i _ => hInt1 j i)]
    have h2 : ∑ l : Fin 3, ∑ i : Fin 3, ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
        velocityFlux η (angular ζ) (basisFlux l i) j) * (𝓕 (ΦSym l i)) ζ) =
        ∫ ζ : Space, ∑ l : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityFlux η (angular ζ) (basisFlux l i) j) * (𝓕 (ΦSym l i)) ζ) := by
      simp_rw [← integral_finsetSum _ (fun i _ => hInt2 j _ i)]
      exact (integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun i _ => hInt2 j l i)).symm
    have h12 :
        (∫ ζ : Space, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityForce η (angular ζ) (basisVel i) j) * (𝓕 (fSym i)) ζ)) +
        (∫ ζ : Space, ∑ l : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityFlux η (angular ζ) (basisFlux l i) j) * (𝓕 (ΦSym l i)) ζ)) =
        ∫ ζ : Space,
          (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityForce η (angular ζ) (basisVel i) j) * (𝓕 (fSym i)) ζ)) +
          (∑ l : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityFlux η (angular ζ) (basisFlux l i) j) * (𝓕 (ΦSym l i)) ζ)) :=
      (integral_add (integrable_finsetSum _ fun i _ => hInt1 j i)
        (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => hInt2 j l i)).symm
    have h123 :
        (∫ ζ : Space,
          (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityForce η (angular ζ) (basisVel i) j) * (𝓕 (fSym i)) ζ)) +
          (∑ l : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityFlux η (angular ζ) (basisFlux l i) j) * (𝓕 (ΦSym l i)) ζ))) +
        ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityDivergence (angular ζ) 1 j) * (𝓕 dSym) ζ) =
        ∫ ζ : Space,
          (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityForce η (angular ζ) (basisVel i) j) * (𝓕 (fSym i)) ζ)) +
          (∑ l : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityFlux η (angular ζ) (basisFlux l i) j) * (𝓕 (ΦSym l i)) ζ)) +
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityDivergence (angular ζ) 1 j) * (𝓕 dSym) ζ) :=
      (integral_add ((integrable_finsetSum _ fun i _ => hInt1 j i).add
        (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => hInt2 j l i)) (hInt3 j)).symm
    rw [h2, h12, h123]
  simp_rw [hCombine]
  rw [← integral_finsetSum _ (fun j _ => hSumInt j)]
  have hAe : ∀ᵐ ζ : Space ∂volume,
      (∑ j : Fin 3, ((∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityForce η (angular ζ) (basisVel i) j) * (𝓕 (fSym i)) ζ)) +
        (∑ l : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityFlux η (angular ζ) (basisFlux l i) j) * (𝓕 (ΦSym l i)) ζ)) +
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
          velocityDivergence (angular ζ) 1 j) * (𝓕 dSym) ζ))) =
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (𝓕 dSym) ζ := by
    filter_upwards [ae_ne_zero_space] with ζ hζ
    have hAng : angular ζ ≠ 0 := smul_ne_zero (by positivity : 2 * Real.pi ≠ 0) hζ
    let F_hat := rhs η (angular ζ) (fun i => (𝓕 (fSym i)) ζ)
      (fun l i => (𝓕 (ΦSym l i)) ζ) ((𝓕 dSym) ζ)
    let V_hat := velocity η (angular ζ) F_hat ((𝓕 dSym) ζ)
    have hBlocks := (formulas_blocks η hAng (fun i => (𝓕 (fSym i)) ζ)
      (fun l i => (𝓕 (ΦSym l i)) ζ) ((𝓕 dSym) ζ)).1
    have hV (j : Fin 3) : V_hat j =
        (∑ i : Fin 3, (𝓕 (fSym i)) ζ * velocityForce η (angular ζ) (basisVel i) j) +
        (∑ l : Fin 3, ∑ i : Fin 3, (𝓕 (ΦSym l i)) ζ *
          velocityFlux η (angular ζ) (basisFlux l i) j) +
        (𝓕 dSym) ζ * velocityDivergence (angular ζ) 1 j := by
      have h1 := congrFun hBlocks j
      change V_hat j = velocityForce η (angular ζ) _ j + velocityFlux η (angular ζ) _ j +
        velocityDivergence (angular ζ) ((𝓕 dSym) ζ) j at h1
      rw [h1, velocityForce_basis_expand, velocityFlux_basis_expand, velocityDivergence_basis_expand]
    have hDivAlg := (formulas_solve hη hAng F_hat ((𝓕 dSym) ζ)).2
    have hTermJAlg (j : Fin 3) :
        ((∑ i : Fin 3, (Complex.I * (angular ζ j : ℂ) *
            velocityForce η (angular ζ) (basisVel i) j) * (𝓕 (fSym i)) ζ) +
          (∑ l : Fin 3, ∑ i : Fin 3, (Complex.I * (angular ζ j : ℂ) *
            velocityFlux η (angular ζ) (basisFlux l i) j) * (𝓕 (ΦSym l i)) ζ) +
          (Complex.I * (angular ζ j : ℂ) *
            velocityDivergence (angular ζ) 1 j) * (𝓕 dSym) ζ) =
          Complex.I * ((angular ζ j : ℂ) * V_hat j) := by
      rw [hV j]
      simp_rw [mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ => by ring)
        (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)) (by ring)
    have hTermJ (j : Fin 3) :
        ((∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityForce η (angular ζ) (basisVel i) j) * (𝓕 (fSym i)) ζ)) +
          (∑ l : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityFlux η (angular ζ) (basisFlux l i) j) * (𝓕 (ΦSym l i)) ζ)) +
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ j : ℂ) *
            velocityDivergence (angular ζ) 1 j) * (𝓕 dSym) ζ)) =
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (Complex.I * ((angular ζ j : ℂ) * V_hat j)) := by
      simp_rw [← Finset.mul_sum, ← mul_add]
      exact congrArg ((𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ·) (hTermJAlg j)
    simp_rw [hTermJ, ← Finset.mul_sum]
    refine congrArg ((𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ·) ?_
    change Complex.I * dot (angular ζ) V_hat = (𝓕 dSym) ζ
    exact hDivAlg
  rw [integral_congr_ae hAe]
  have hFourD := fourierInv_eq_schwartz_coe dSym x
  rw [Real.fourierInv_eq] at hFourD
  simp_rw [Circle.smul_def, smul_eq_mul] at hFourD
  exact hFourD

private lemma wholeSpaceVelocityC_mom_eq {η : ℝ} (hη : 0 < η)
    (fSym : Fin 3 → Symbol) (ΦSym : Fin 3 → Fin 3 → Symbol) (dSym : Symbol) (l : Fin 3) (x : Space) :
    (-(η : ℂ)) * (∑ k : Fin 3, lineDeriv ℝ (fun y => lineDeriv ℝ
        (wholeSpaceVelocityC η fSym ΦSym dSym l) y (basisVec k)) x (basisVec k)) +
      lineDeriv ℝ (wholeSpacePressureC η fSym ΦSym dSym) x (basisVec l) =
      fSym l x + (∑ k : Fin 3, ∂_{basisVec k} (ΦSym l k) x) + (η : ℂ) * ∂_{basisVec l} dSym x := by
  have hVelK (k : Fin 3) :
      lineDeriv ℝ (fun y => lineDeriv ℝ
          (wholeSpaceVelocityC η fSym ΦSym dSym l) y (basisVec k)) x (basisVec k) =
        (∑ i : Fin 3, fullBlock (fun ξ => Complex.I * (ξ k : ℂ) *
            (Complex.I * (ξ k : ℂ) * velocityForce η ξ (basisVel i) l)) (fSym i) x) +
          (∑ a : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ => Complex.I * (ξ k : ℂ) *
            (Complex.I * (ξ k : ℂ) * velocityFlux η ξ (basisFlux a i) l)) (ΦSym a i) x) +
          fullBlock (fun ξ => Complex.I * (ξ k : ℂ) *
            (Complex.I * (ξ k : ℂ) * velocityDivergence ξ 1 l)) dSym x := by
    have hFirst : (fun y => lineDeriv ℝ (wholeSpaceVelocityC η fSym ΦSym dSym l) y (basisVec k)) =
        fun y => (∑ i : Fin 3, fullBlock (fun ξ => Complex.I * (ξ k : ℂ) *
            velocityForce η ξ (basisVel i) l) (fSym i) y) +
          (∑ a : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ => Complex.I * (ξ k : ℂ) *
            velocityFlux η ξ (basisFlux a i) l) (ΦSym a i) y) +
          fullBlock (fun ξ => Complex.I * (ξ k : ℂ) * velocityDivergence ξ 1 l) dSym y :=
      funext fun y => lineDeriv_wholeSpaceVelocityC hη fSym ΦSym dSym l k y
    rw [hFirst]
    have hD1 (i : Fin 3) : DifferentiableAt ℝ (fullBlock (fun ξ =>
        Complex.I * (ξ k : ℂ) * velocityForce η ξ (basisVel i) l) (fSym i)) x :=
      (fullBlock_contDiff (contDiffAt_mul_coord (contDiffAt_velocityForce η hη i l) k)
        (hom_mul_coord (m := fun ξ => velocityForce η ξ (basisVel i) l)
          (hom_velocityForce η i l) k) (by norm_num) (fSym i)).differentiable (by simp) x
    have hD2 (a i : Fin 3) : DifferentiableAt ℝ (fullBlock (fun ξ =>
        Complex.I * (ξ k : ℂ) * velocityFlux η ξ (basisFlux a i) l) (ΦSym a i)) x :=
      (fullBlock_contDiff (contDiffAt_mul_coord (contDiffAt_velocityFlux η hη a i l) k)
        (hom_mul_coord (m := fun ξ => velocityFlux η ξ (basisFlux a i) l)
          (hom_velocityFlux η a i l) k) (by norm_num) (ΦSym a i)).differentiable (by simp) x
    have hD3 : DifferentiableAt ℝ (fullBlock (fun ξ =>
        Complex.I * (ξ k : ℂ) * velocityDivergence ξ 1 l) dSym) x :=
      (fullBlock_contDiff (contDiffAt_mul_coord (contDiffAt_velocityDivergence l) k)
        (hom_mul_coord (m := fun ξ => velocityDivergence ξ 1 l)
          (hom_velocityDivergence l) k) (by norm_num) dSym).differentiable (by simp) x
    have hSum1 : DifferentiableAt ℝ (fun z => ∑ i : Fin 3, fullBlock (fun ξ =>
        Complex.I * (ξ k : ℂ) * velocityForce η ξ (basisVel i) l) (fSym i) z) x :=
      DifferentiableAt.fun_sum fun i _ => hD1 i
    have hSum2 : DifferentiableAt ℝ (fun z => ∑ a : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ =>
        Complex.I * (ξ k : ℂ) * velocityFlux η ξ (basisFlux a i) l) (ΦSym a i) z) x :=
      DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun i _ => hD2 a i
    have h12 : DifferentiableAt ℝ (fun z =>
        (∑ i : Fin 3, fullBlock (fun ξ => Complex.I * (ξ k : ℂ) *
          velocityForce η ξ (basisVel i) l) (fSym i) z) +
        (∑ a : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ => Complex.I * (ξ k : ℂ) *
          velocityFlux η ξ (basisFlux a i) l) (ΦSym a i) z)) x :=
      hSum1.fun_add hSum2
    rw [DifferentiableAt.lineDeriv_eq_fderiv (h12.fun_add hD3),
      fderiv_fun_add h12 hD3, fderiv_fun_add hSum1 hSum2]
    simp only [add_apply]
    have hL1 : (fderiv ℝ (fun z => ∑ i : Fin 3, fullBlock (fun ξ =>
        Complex.I * (ξ k : ℂ) * velocityForce η ξ (basisVel i) l) (fSym i) z) x) (basisVec k) =
        ∑ i : Fin 3, lineDeriv ℝ (fullBlock (fun ξ =>
          Complex.I * (ξ k : ℂ) * velocityForce η ξ (basisVel i) l) (fSym i)) x (basisVec k) := by
      rw [← DifferentiableAt.lineDeriv_eq_fderiv hSum1,
        lineDeriv_finsetSum Finset.univ (fun i _ => hD1 i)]
    have hL2 : (fderiv ℝ (fun z => ∑ a : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ =>
        Complex.I * (ξ k : ℂ) * velocityFlux η ξ (basisFlux a i) l) (ΦSym a i) z) x) (basisVec k) =
        ∑ a : Fin 3, ∑ i : Fin 3, lineDeriv ℝ (fullBlock (fun ξ =>
          Complex.I * (ξ k : ℂ) * velocityFlux η ξ (basisFlux a i) l) (ΦSym a i)) x (basisVec k) := by
      rw [← DifferentiableAt.lineDeriv_eq_fderiv hSum2,
        lineDeriv_finsetSum Finset.univ (fun a _ => DifferentiableAt.fun_sum fun i _ => hD2 a i)]
      refine Finset.sum_congr rfl fun a _ =>
        lineDeriv_finsetSum Finset.univ (fun i _ => hD2 a i)
    have hL3 : (fderiv ℝ (fullBlock (fun ξ =>
        Complex.I * (ξ k : ℂ) * velocityDivergence ξ 1 l) dSym) x) (basisVec k) =
        lineDeriv ℝ (fullBlock (fun ξ =>
          Complex.I * (ξ k : ℂ) * velocityDivergence ξ 1 l) dSym) x (basisVec k) :=
      (DifferentiableAt.lineDeriv_eq_fderiv hD3).symm
    rw [hL1, hL2, hL3]
    simp_rw [lineDeriv_fullBlock (contDiffAt_mul_coord (contDiffAt_velocityForce η hη _ l) k)
        (fun a ha ξ hξ => hom_mul_coord (m := fun ξ => velocityForce η ξ (basisVel _) l)
          (hom_velocityForce η _ l) k a ha ξ hξ) (by norm_num),
      lineDeriv_fullBlock (contDiffAt_mul_coord (contDiffAt_velocityFlux η hη _ _ l) k)
        (fun a ha ξ hξ => hom_mul_coord (m := fun ξ => velocityFlux η ξ (basisFlux _ _) l)
          (hom_velocityFlux η _ _ l) k a ha ξ hξ) (by norm_num),
      lineDeriv_fullBlock (contDiffAt_mul_coord (contDiffAt_velocityDivergence l) k)
        (hom_mul_coord (m := fun ξ => velocityDivergence ξ 1 l)
          (hom_velocityDivergence l) k) (by norm_num)]
  have hPres : lineDeriv ℝ (wholeSpacePressureC η fSym ΦSym dSym) x (basisVec l) =
      (∑ i : Fin 3, fullBlock (fun ξ => Complex.I * (ξ l : ℂ) *
          pressureForce ξ (basisVel i)) (fSym i) x) +
        (∑ a : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ => Complex.I * (ξ l : ℂ) *
          pressureFlux ξ (basisFlux a i)) (ΦSym a i) x) +
        2 * (η : ℂ) * ∂_{basisVec l} dSym x := by
    have hD1 (i : Fin 3) : DifferentiableAt ℝ
        (fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i)) x :=
      (fullBlock_contDiff (contDiffAt_pressureForce i) (hom_pressureForce i)
        (by norm_num) (fSym i)).differentiable (by simp) x
    have hD2 (a i : Fin 3) : DifferentiableAt ℝ
        (fullBlock (fun ξ => pressureFlux ξ (basisFlux a i)) (ΦSym a i)) x :=
      (fullBlock_contDiff (contDiffAt_pressureFlux a i) (hom_pressureFlux a i)
        (by norm_num) (ΦSym a i)).differentiable (by simp) x
    have hD3 : DifferentiableAt ℝ (fun y : Space => 2 * (η : ℂ) * dSym y) x :=
      (dSym.smooth (⊤ : ℕ∞)).differentiable (by simp) x |>.const_mul _
    have hSum1 : DifferentiableAt ℝ (fun y => ∑ i : Fin 3,
        fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) y) x :=
      DifferentiableAt.fun_sum fun i _ => hD1 i
    have hSum2 : DifferentiableAt ℝ (fun y => ∑ a : Fin 3, ∑ i : Fin 3,
        fullBlock (fun ξ => pressureFlux ξ (basisFlux a i)) (ΦSym a i) y) x :=
      DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun i _ => hD2 a i
    have h12 : DifferentiableAt ℝ (fun y =>
        (∑ i : Fin 3, fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) y) +
        (∑ a : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ => pressureFlux ξ (basisFlux a i)) (ΦSym a i) y)) x :=
      hSum1.fun_add hSum2
    change lineDeriv ℝ (fun y => ((∑ i : Fin 3,
        fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) y) +
      (∑ a : Fin 3, ∑ i : Fin 3,
        fullBlock (fun ξ => pressureFlux ξ (basisFlux a i)) (ΦSym a i) y)) +
      2 * (η : ℂ) * dSym y) x (basisVec l) = _
    rw [DifferentiableAt.lineDeriv_eq_fderiv (h12.fun_add hD3),
      fderiv_fun_add h12 hD3, fderiv_fun_add hSum1 hSum2]
    simp only [add_apply]
    have hL1 : (fderiv ℝ (fun y => ∑ i : Fin 3,
        fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) y) x) (basisVec l) =
        ∑ i : Fin 3, lineDeriv ℝ (fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i))
          x (basisVec l) := by
      rw [← DifferentiableAt.lineDeriv_eq_fderiv hSum1,
        lineDeriv_finsetSum Finset.univ (fun i _ => hD1 i)]
    have hL2 : (fderiv ℝ (fun y => ∑ a : Fin 3, ∑ i : Fin 3,
        fullBlock (fun ξ => pressureFlux ξ (basisFlux a i)) (ΦSym a i) y) x) (basisVec l) =
        ∑ a : Fin 3, ∑ i : Fin 3,
          lineDeriv ℝ (fullBlock (fun ξ => pressureFlux ξ (basisFlux a i)) (ΦSym a i))
            x (basisVec l) := by
      rw [← DifferentiableAt.lineDeriv_eq_fderiv hSum2,
        lineDeriv_finsetSum Finset.univ (fun a _ => DifferentiableAt.fun_sum fun i _ => hD2 a i)]
      refine Finset.sum_congr rfl fun a _ =>
        lineDeriv_finsetSum Finset.univ (fun i _ => hD2 a i)
    have hL3 : (fderiv ℝ (fun y : Space => 2 * (η : ℂ) * dSym y) x) (basisVec l) =
        2 * (η : ℂ) * ∂_{basisVec l} dSym x := by
      have hd : DifferentiableAt ℝ (dSym : Space → ℂ) x :=
        (dSym.smooth (⊤ : ℕ∞)).differentiable (by simp) x
      rw [fderiv_const_mul hd]
      change (2 * (η : ℂ)) * fderiv ℝ (dSym : Space → ℂ) x (basisVec l) = _
      rw [← DifferentiableAt.lineDeriv_eq_fderiv hd, SchwartzMap.lineDerivOp_apply]
    rw [hL1, hL2, hL3]
    simp_rw [lineDeriv_fullBlock (contDiffAt_pressureForce _) (hom_pressureForce _) (by norm_num),
      lineDeriv_fullBlock (contDiffAt_pressureFlux _ _) (hom_pressureFlux _ _) (by norm_num)]
  have hRhsSym : fSym l x + (∑ k : Fin 3, ∂_{basisVec k} (ΦSym l k) x) + (η : ℂ) * ∂_{basisVec l} dSym x =
      (fSym l + divergence (ΦSym l) + (η : ℂ) • derivative l dSym) x := by
    change _ = (fSym l) x + ∑ k : Fin 3, ∂_{EuclideanSpace.single k (1 : ℝ)} (ΦSym l k) x +
      (η : ℂ) * ∂_{EuclideanSpace.single l (1 : ℝ)} dSym x
    rfl
  have hRHS : fSym l x + (∑ k : Fin 3, ∂_{basisVec k} (ΦSym l k) x) + (η : ℂ) * ∂_{basisVec l} dSym x =
      (𝓕⁻ (fun ζ : Space => (𝓕 (fSym l + divergence (ΦSym l) +
          (η : ℂ) • derivative l dSym)) ζ)) x := by
    rw [hRhsSym, ← fourierInv_eq_schwartz_coe]
  have hDerivD : (2 * (η : ℂ) * ∂_{basisVec l} dSym x) =
      (𝓕⁻ (fun ζ : Space => Complex.I * (angular ζ l : ℂ) *
        pressureDivergence η ((𝓕 dSym) ζ))) x := by
    have h1 : (2 * (η : ℂ) * ∂_{basisVec l} dSym x) =
        (𝓕⁻ (fun ζ : Space => (𝓕 ((2 * (η : ℂ)) • derivative l dSym)) ζ)) x := by
      rw [fourierInv_eq_schwartz_coe]
      change 2 * (η : ℂ) * ∂_{EuclideanSpace.single l (1 : ℝ)} dSym x =
        2 * (η : ℂ) * ∂_{EuclideanSpace.single l (1 : ℝ)} dSym x
      rfl
    rw [h1]
    refine congrArg (fun F : Space → ℂ => 𝓕⁻ F x) (funext fun ζ => ?_)
    have hFSmul : (𝓕 ((2 * (η : ℂ)) • derivative l dSym)) ζ =
        (2 * (η : ℂ)) * (𝓕 (derivative l dSym)) ζ := by
      change (SchwartzMap.fourierTransformCLM ℂ ((2 * (η : ℂ)) • derivative l dSym)) ζ = _
      rw [(SchwartzMap.fourierTransformCLM ℂ).map_smul, smul_apply, smul_eq_mul]
      rfl
    rw [hFSmul, fourier_derivative, pressureDivergence]
    ring
  rw [hPres, hDerivD, hRHS]
  simp_rw [hVelK, fullBlock, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  have hIVel1 (k i : Fin 3) := fullBlock_integrand_integrable (q := (-2 : ℤ) + 1 + 1)
    (contDiffAt_mul_coord (contDiffAt_mul_coord (contDiffAt_velocityForce η hη i l) k) k)
    (hom_mul_coord (m := fun ξ => Complex.I * (ξ k : ℂ) * velocityForce η ξ (basisVel i) l)
      (hom_mul_coord (m := fun ξ => velocityForce η ξ (basisVel i) l)
        (hom_velocityForce η i l) k) k) (by norm_num) (fSym i) x
  have hIVel2 (k a i : Fin 3) := fullBlock_integrand_integrable (q := (-1 : ℤ) + 1 + 1)
    (contDiffAt_mul_coord (contDiffAt_mul_coord (contDiffAt_velocityFlux η hη a i l) k) k)
    (hom_mul_coord (m := fun ξ => Complex.I * (ξ k : ℂ) * velocityFlux η ξ (basisFlux a i) l)
      (hom_mul_coord (m := fun ξ => velocityFlux η ξ (basisFlux a i) l)
        (hom_velocityFlux η a i l) k) k) (by norm_num) (ΦSym a i) x
  have hIVel3 (k : Fin 3) := fullBlock_integrand_integrable (q := (-1 : ℤ) + 1 + 1)
    (contDiffAt_mul_coord (contDiffAt_mul_coord (contDiffAt_velocityDivergence l) k) k)
    (hom_mul_coord (m := fun ξ => Complex.I * (ξ k : ℂ) * velocityDivergence ξ 1 l)
      (hom_mul_coord (m := fun ξ => velocityDivergence ξ 1 l)
        (hom_velocityDivergence l) k) k) (by norm_num) dSym x
  have hIPre1 (i : Fin 3) := fullBlock_integrand_integrable (q := (-1 : ℤ) + 1)
    (contDiffAt_mul_coord (contDiffAt_pressureForce i) l)
    (hom_mul_coord (m := fun ξ => pressureForce ξ (basisVel i))
      (hom_pressureForce i) l) (by norm_num) (fSym i) x
  have hIPre2 (a i : Fin 3) := fullBlock_integrand_integrable (q := (0 : ℤ) + 1)
    (contDiffAt_mul_coord (contDiffAt_pressureFlux a i) l)
    (hom_mul_coord (m := fun ξ => pressureFlux ξ (basisFlux a i))
      (hom_pressureFlux a i) l) (by norm_num) (ΦSym a i) x
  have hIPre3 : Integrable (fun ζ : Space => (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
      (Complex.I * (angular ζ l : ℂ) * pressureDivergence η ((𝓕 dSym) ζ))) volume := by
    have hEq : (fun ζ : Space => (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
        (Complex.I * (angular ζ l : ℂ) * pressureDivergence η ((𝓕 dSym) ζ))) =
        fun ζ => (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((𝓕 ((2 * (η : ℂ)) • derivative l dSym)) ζ) := by
      ext ζ
      have hFSmul : (𝓕 ((2 * (η : ℂ)) • derivative l dSym)) ζ =
          (2 * (η : ℂ)) * (𝓕 (derivative l dSym)) ζ := by
        change (SchwartzMap.fourierTransformCLM ℂ ((2 * (η : ℂ)) • derivative l dSym)) ζ = _
        rw [(SchwartzMap.fourierTransformCLM ℂ).map_smul, smul_apply, smul_eq_mul]
        rfl
      rw [hFSmul, fourier_derivative, pressureDivergence]
      ring
    rw [hEq]
    have hMeas : AEStronglyMeasurable (fun ζ : Space =>
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (𝓕 ((2 * (η : ℂ)) • derivative l dSym)) ζ) volume :=
      (continuous_fourierInv_char x).aestronglyMeasurable.mul
        (𝓕 ((2 * (η : ℂ)) • derivative l dSym)).continuous.aestronglyMeasurable
    refine (integrable_norm_iff hMeas).mp ((𝓕 ((2 * (η : ℂ)) • derivative l dSym)).integrable.norm.congr
      (Eventually.of_forall fun ζ => ?_))
    dsimp only; symm; rw [norm_mul, Circle.norm_coe, one_mul]
  have hCombineVelK (k : Fin 3) :
      (∑ i : Fin 3, ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityForce η (angular ζ) (basisVel i) l)) * (𝓕 (fSym i)) ζ)) +
        (∑ a : Fin 3, ∑ i : Fin 3, ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityFlux η (angular ζ) (basisFlux a i) l)) * (𝓕 (ΦSym a i)) ζ)) +
        ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityDivergence (angular ζ) 1 l)) * (𝓕 dSym) ζ) =
        ∫ ζ : Space,
          (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
            (Complex.I * (angular ζ k : ℂ) * velocityForce η (angular ζ) (basisVel i) l)) * (𝓕 (fSym i)) ζ)) +
          (∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
            (Complex.I * (angular ζ k : ℂ) * velocityFlux η (angular ζ) (basisFlux a i) l)) * (𝓕 (ΦSym a i)) ζ)) +
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
            (Complex.I * (angular ζ k : ℂ) * velocityDivergence (angular ζ) 1 l)) * (𝓕 dSym) ζ) := by
    rw [← integral_finsetSum _ (fun i _ => hIVel1 k i)]
    have h2 : ∑ a : Fin 3, ∑ i : Fin 3, ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
        (Complex.I * (angular ζ k : ℂ) * velocityFlux η (angular ζ) (basisFlux a i) l)) * (𝓕 (ΦSym a i)) ζ) =
        ∫ ζ : Space, ∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityFlux η (angular ζ) (basisFlux a i) l)) * (𝓕 (ΦSym a i)) ζ) := by
      simp_rw [← integral_finsetSum _ (fun i _ => hIVel2 k _ i)]
      exact (integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun i _ => hIVel2 k a i)).symm
    have h12 :
        (∫ ζ : Space, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityForce η (angular ζ) (basisVel i) l)) * (𝓕 (fSym i)) ζ)) +
        (∫ ζ : Space, ∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityFlux η (angular ζ) (basisFlux a i) l)) * (𝓕 (ΦSym a i)) ζ)) =
        ∫ ζ : Space,
          (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
            (Complex.I * (angular ζ k : ℂ) * velocityForce η (angular ζ) (basisVel i) l)) * (𝓕 (fSym i)) ζ)) +
          (∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
            (Complex.I * (angular ζ k : ℂ) * velocityFlux η (angular ζ) (basisFlux a i) l)) * (𝓕 (ΦSym a i)) ζ)) :=
      (integral_add (integrable_finsetSum _ fun i _ => hIVel1 k i)
        (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => hIVel2 k a i)).symm
    have h123 :
        (∫ ζ : Space,
          (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
            (Complex.I * (angular ζ k : ℂ) * velocityForce η (angular ζ) (basisVel i) l)) * (𝓕 (fSym i)) ζ)) +
          (∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
            (Complex.I * (angular ζ k : ℂ) * velocityFlux η (angular ζ) (basisFlux a i) l)) * (𝓕 (ΦSym a i)) ζ))) +
        ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityDivergence (angular ζ) 1 l)) * (𝓕 dSym) ζ) =
        ∫ ζ : Space,
          (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
            (Complex.I * (angular ζ k : ℂ) * velocityForce η (angular ζ) (basisVel i) l)) * (𝓕 (fSym i)) ζ)) +
          (∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
            (Complex.I * (angular ζ k : ℂ) * velocityFlux η (angular ζ) (basisFlux a i) l)) * (𝓕 (ΦSym a i)) ζ)) +
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
            (Complex.I * (angular ζ k : ℂ) * velocityDivergence (angular ζ) 1 l)) * (𝓕 dSym) ζ) :=
      (integral_add ((integrable_finsetSum _ fun i _ => hIVel1 k i).add
        (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => hIVel2 k a i)) (hIVel3 k)).symm
    rw [h2, h12, h123]
  have hVelSumInt (k : Fin 3) : Integrable (fun ζ : Space =>
      (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityForce η (angular ζ) (basisVel i) l)) * (𝓕 (fSym i)) ζ)) +
        (∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityFlux η (angular ζ) (basisFlux a i) l)) * (𝓕 (ΦSym a i)) ζ)) +
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityDivergence (angular ζ) 1 l)) * (𝓕 dSym) ζ)) volume :=
    ((integrable_finsetSum _ fun i _ => hIVel1 k i).add
      (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => hIVel2 k a i)).add (hIVel3 k)
  have hCombinePre :
      (∑ i : Fin 3, ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
          pressureForce (angular ζ) (basisVel i)) * (𝓕 (fSym i)) ζ)) +
        (∑ a : Fin 3, ∑ i : Fin 3, ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
          pressureFlux (angular ζ) (basisFlux a i)) * (𝓕 (ΦSym a i)) ζ)) +
        ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
          (Complex.I * (angular ζ l : ℂ) * pressureDivergence η ((𝓕 dSym) ζ)) =
        ∫ ζ : Space,
          (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
            pressureForce (angular ζ) (basisVel i)) * (𝓕 (fSym i)) ζ)) +
          (∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
            pressureFlux (angular ζ) (basisFlux a i)) * (𝓕 (ΦSym a i)) ζ)) +
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
            (Complex.I * (angular ζ l : ℂ) * pressureDivergence η ((𝓕 dSym) ζ)) := by
    rw [← integral_finsetSum _ (fun i _ => hIPre1 i)]
    have h2 : ∑ a : Fin 3, ∑ i : Fin 3, ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
        pressureFlux (angular ζ) (basisFlux a i)) * (𝓕 (ΦSym a i)) ζ) =
        ∫ ζ : Space, ∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
          pressureFlux (angular ζ) (basisFlux a i)) * (𝓕 (ΦSym a i)) ζ) := by
      simp_rw [← integral_finsetSum _ (fun i _ => hIPre2 _ i)]
      exact (integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun i _ => hIPre2 a i)).symm
    have h12 :
        (∫ ζ : Space, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
          pressureForce (angular ζ) (basisVel i)) * (𝓕 (fSym i)) ζ)) +
        (∫ ζ : Space, ∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
          pressureFlux (angular ζ) (basisFlux a i)) * (𝓕 (ΦSym a i)) ζ)) =
        ∫ ζ : Space,
          (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
            pressureForce (angular ζ) (basisVel i)) * (𝓕 (fSym i)) ζ)) +
          (∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
            pressureFlux (angular ζ) (basisFlux a i)) * (𝓕 (ΦSym a i)) ζ)) :=
      (integral_add (integrable_finsetSum _ fun i _ => hIPre1 i)
        (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => hIPre2 a i)).symm
    have h123 :
        (∫ ζ : Space,
          (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
            pressureForce (angular ζ) (basisVel i)) * (𝓕 (fSym i)) ζ)) +
          (∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
            pressureFlux (angular ζ) (basisFlux a i)) * (𝓕 (ΦSym a i)) ζ))) +
        ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
          (Complex.I * (angular ζ l : ℂ) * pressureDivergence η ((𝓕 dSym) ζ)) =
        ∫ ζ : Space,
          (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
            pressureForce (angular ζ) (basisVel i)) * (𝓕 (fSym i)) ζ)) +
          (∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
            pressureFlux (angular ζ) (basisFlux a i)) * (𝓕 (ΦSym a i)) ζ)) +
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
            (Complex.I * (angular ζ l : ℂ) * pressureDivergence η ((𝓕 dSym) ζ)) :=
      (integral_add ((integrable_finsetSum _ fun i _ => hIPre1 i).add
        (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => hIPre2 a i)) hIPre3).symm
    rw [h2, h12, h123]
  have hPreInt : Integrable (fun ζ : Space =>
      (∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
          pressureForce (angular ζ) (basisVel i)) * (𝓕 (fSym i)) ζ)) +
        (∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
          pressureFlux (angular ζ) (basisFlux a i)) * (𝓕 (ΦSym a i)) ζ)) +
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
          (Complex.I * (angular ζ l : ℂ) * pressureDivergence η ((𝓕 dSym) ζ))) volume :=
    ((integrable_finsetSum _ fun i _ => hIPre1 i).add
      (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => hIPre2 a i)).add hIPre3
  simp_rw [hCombineVelK]
  rw [← integral_finsetSum _ (fun k _ => hVelSumInt k),
    ← integral_const_mul (-(η : ℂ)), hCombinePre,
    ← integral_add ((integrable_finsetSum _ fun k _ => hVelSumInt k).const_mul _) hPreInt]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_space] with ζ hζ
  have hAng : angular ζ ≠ 0 := smul_ne_zero (by positivity : 2 * Real.pi ≠ 0) hζ
  let F_hat := rhs η (angular ζ) (fun i => (𝓕 (fSym i)) ζ)
    (fun a i => (𝓕 (ΦSym a i)) ζ) ((𝓕 dSym) ζ)
  let V_hat := velocity η (angular ζ) F_hat ((𝓕 dSym) ζ)
  let P_hat := pressure η (angular ζ) F_hat ((𝓕 dSym) ζ)
  have hBlocks := formulas_blocks η hAng (fun i => (𝓕 (fSym i)) ζ)
    (fun a i => (𝓕 (ΦSym a i)) ζ) ((𝓕 dSym) ζ)
  have hV : V_hat l =
      (∑ i : Fin 3, (𝓕 (fSym i)) ζ * velocityForce η (angular ζ) (basisVel i) l) +
      (∑ a : Fin 3, ∑ i : Fin 3, (𝓕 (ΦSym a i)) ζ *
        velocityFlux η (angular ζ) (basisFlux a i) l) +
      (𝓕 dSym) ζ * velocityDivergence (angular ζ) 1 l := by
    have h1 := congrFun hBlocks.1 l
    change V_hat l = velocityForce η (angular ζ) _ l + velocityFlux η (angular ζ) _ l +
      velocityDivergence (angular ζ) ((𝓕 dSym) ζ) l at h1
    rw [h1, velocityForce_basis_expand, velocityFlux_basis_expand, velocityDivergence_basis_expand]
  have hP : P_hat =
      (∑ i : Fin 3, (𝓕 (fSym i)) ζ * pressureForce (angular ζ) (basisVel i)) +
      (∑ a : Fin 3, ∑ i : Fin 3, (𝓕 (ΦSym a i)) ζ *
        pressureFlux (angular ζ) (basisFlux a i)) +
      (𝓕 dSym) ζ * pressureDivergence η 1 := by
    have hBlocks2 := hBlocks.2
    change P_hat = pressureForce (angular ζ) _ + pressureFlux (angular ζ) _ +
      pressureDivergence η ((𝓕 dSym) ζ) at hBlocks2
    rw [hBlocks2, pressureForce_basis_expand, pressureFlux_basis_expand,
      pressureDivergence_basis_expand]
  have hTermVelAlg (k : Fin 3) :
      ((∑ i : Fin 3, (Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityForce η (angular ζ) (basisVel i) l)) * (𝓕 (fSym i)) ζ) +
        (∑ a : Fin 3, ∑ i : Fin 3, (Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityFlux η (angular ζ) (basisFlux a i) l)) * (𝓕 (ΦSym a i)) ζ) +
        (Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityDivergence (angular ζ) 1 l)) * (𝓕 dSym) ζ) =
        -((angular ζ k : ℂ) ^ 2) * V_hat l := by
    rw [hV]
    simp_rw [mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => by
        linear_combination ((angular ζ k : ℂ) ^ 2 *
          velocityForce η (angular ζ) (basisVel i) l * (𝓕 (fSym i)) ζ) * Complex.I_mul_I)
      (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by
        linear_combination ((angular ζ k : ℂ) ^ 2 *
          velocityFlux η (angular ζ) (basisFlux a i) l * (𝓕 (ΦSym a i)) ζ) * Complex.I_mul_I))
      (by linear_combination ((angular ζ k : ℂ) ^ 2 *
        velocityDivergence (angular ζ) 1 l * (𝓕 dSym) ζ) * Complex.I_mul_I)
  have hTermVel (k : Fin 3) :
      ((∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityForce η (angular ζ) (basisVel i) l)) * (𝓕 (fSym i)) ζ)) +
        (∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityFlux η (angular ζ) (basisFlux a i) l)) * (𝓕 (ΦSym a i)) ζ)) +
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ k : ℂ) *
          (Complex.I * (angular ζ k : ℂ) * velocityDivergence (angular ζ) 1 l)) * (𝓕 dSym) ζ)) =
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (-((angular ζ k : ℂ) ^ 2) * V_hat l) := by
    simp_rw [← Finset.mul_sum, ← mul_add]
    exact congrArg ((𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ·) (hTermVelAlg k)
  have hTermPreAlg :
      ((∑ i : Fin 3, (Complex.I * (angular ζ l : ℂ) *
          pressureForce (angular ζ) (basisVel i)) * (𝓕 (fSym i)) ζ) +
        (∑ a : Fin 3, ∑ i : Fin 3, (Complex.I * (angular ζ l : ℂ) *
          pressureFlux (angular ζ) (basisFlux a i)) * (𝓕 (ΦSym a i)) ζ) +
        Complex.I * (angular ζ l : ℂ) * pressureDivergence η ((𝓕 dSym) ζ)) =
        Complex.I * (angular ζ l : ℂ) * P_hat := by
    rw [hP]
    simp_rw [mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ => by ring)
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
      (by rw [pressureDivergence, pressureDivergence]; ring)
  have hTermPre :
      ((∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
          pressureForce (angular ζ) (basisVel i)) * (𝓕 (fSym i)) ζ)) +
        (∑ a : Fin 3, ∑ i : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((Complex.I * (angular ζ l : ℂ) *
          pressureFlux (angular ζ) (basisFlux a i)) * (𝓕 (ΦSym a i)) ζ)) +
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
          (Complex.I * (angular ζ l : ℂ) * pressureDivergence η ((𝓕 dSym) ζ))) =
        (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (Complex.I * (angular ζ l : ℂ) * P_hat) := by
    simp_rw [← Finset.mul_sum, ← mul_add]
    exact congrArg ((𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ·) hTermPreAlg
  simp_rw [hTermVel, hTermPre]
  have hSumSq : ∑ k : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (-((angular ζ k : ℂ) ^ 2) * V_hat l) =
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (-(radiusSq (angular ζ)) * V_hat l) := by
    rw [← Finset.mul_sum]
    refine congrArg ((𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ·) ?_
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, sum_coords_sq, ← neg_mul]
  rw [hSumSq]
  have hMomAlg := (formulas_solve hη hAng F_hat ((𝓕 dSym) ζ)).1 l
  have hForce := fourier_force η fSym ΦSym dSym l ζ
  change (𝓕 (fSym l + divergence (ΦSym l) + (η : ℂ) • derivative l dSym)) ζ = F_hat l at hForce
  rw [hForce]
  have hAlg : (-(η : ℂ)) * ((𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (-radiusSq (angular ζ) * V_hat l)) +
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (Complex.I * (angular ζ l : ℂ) * P_hat) =
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((η : ℂ) * radiusSq (angular ζ) * V_hat l +
        Complex.I * (angular ζ l : ℂ) * P_hat) := by ring
  rw [hAlg, hMomAlg]

private lemma wholeSpaceVelocity_apply (η : ℝ) (f : Cartesian → Cartesian)
    (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
    (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ ∞ d)
    (x : Cartesian) (j : Fin 3) :
    wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd x j =
      (wholeSpaceVelocityC η (fSymFun hf_supp hf_cd) (ΦSymFun hΦ_supp hΦ_cd)
        (toSymbolReal hd_supp hd_cd) j x).re := by
  have h1 : (∑ i : Fin 3, (wholeSpaceVelocityC η (fSymFun hf_supp hf_cd)
      (ΦSymFun hΦ_supp hΦ_cd) (toSymbolReal hd_supp hd_cd) i x).re • basisVec i) j =
      ∑ i : Fin 3, if j = i then (wholeSpaceVelocityC η (fSymFun hf_supp hf_cd)
        (ΦSymFun hΦ_supp hΦ_cd) (toSymbolReal hd_supp hd_cd) i x).re else 0 := by
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      basisVec, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero]
  exact h1.trans (by rw [Finset.sum_ite_eq Finset.univ j]; simp)

private lemma contDiff_lineDeriv {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) (k : Fin 3) :
    ContDiff ℝ ∞ (fun x => lineDeriv ℝ g x (basisVec k)) := by
  have hEq : (fun x => lineDeriv ℝ g x (basisVec k)) = fun x => fderiv ℝ g x (basisVec k) :=
    funext fun x => DifferentiableAt.lineDeriv_eq_fderiv (hg.differentiable (by simp) x)
  rw [hEq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec k)).contDiff).comp (hg.fderiv_right (by simp))

private lemma hasCompactSupport_finsetSum {ι F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    (s : Finset ι) {f : ι → Cartesian → F} (h : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine HasCompactSupport.of_support_subset_isCompact isCompact_empty fun x hx => ?_
    simp at hx
  | @insert a s ha ih =>
    have hSum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hSum]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma hasCompactSupport_lineDeriv {g : Cartesian → ℝ} (hg_cd : ContDiff ℝ ∞ g)
    (hg_supp : HasCompactSupport g) (k : Fin 3) :
    HasCompactSupport (fun x => lineDeriv ℝ g x (basisVec k)) := by
  refine HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun x hx => ?_
  by_contra hNot
  have hev : g =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
    Filter.eventuallyEq_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hNot)
      fun y hy => image_eq_zero_of_notMem_tsupport hy
  apply hx
  change lineDeriv ℝ g x (basisVec k) = 0
  rw [DifferentiableAt.lineDeriv_eq_fderiv (hg_cd.differentiable (by simp) x),
    hev.fderiv_eq, fderiv_const_apply]
  rfl

private lemma lineDeriv_toSymbolReal_re {g : Cartesian → ℝ} (hg_supp : HasCompactSupport g)
    (hg_cd : ContDiff ℝ ∞ g) (x : Cartesian) (k : Fin 3) :
    ((∂_{basisVec k} (toSymbolReal hg_supp hg_cd)) x).re = lineDeriv ℝ g x (basisVec k) := by
  have hd : DifferentiableAt ℝ (toSymbolReal hg_supp hg_cd : Space → ℂ) x :=
    ((toSymbolReal hg_supp hg_cd).smooth (⊤ : ℕ∞)).differentiable (by simp) x
  have hg_d : DifferentiableAt ℝ g x := hg_cd.differentiable (by simp) x
  rw [SchwartzMap.lineDerivOp_apply, DifferentiableAt.lineDeriv_eq_fderiv hd]
  have hComp : (toSymbolReal hg_supp hg_cd : Space → ℂ) = Complex.ofRealCLM ∘ g := rfl
  have hFd : fderiv ℝ (toSymbolReal hg_supp hg_cd : Space → ℂ) x =
      Complex.ofRealCLM.comp (fderiv ℝ g x) := by
    rw [hComp]
    exact (Complex.ofRealCLM.hasFDerivAt.comp x hg_d.hasFDerivAt).fderiv
  rw [hFd, ContinuousLinearMap.comp_apply]
  change (Complex.ofReal (fderiv ℝ g x (basisVec k))).re = lineDeriv ℝ g x (basisVec k)
  rw [Complex.ofReal_re, DifferentiableAt.lineDeriv_eq_fderiv hg_d]

private lemma lineDeriv_toSymbolReal_eq {g : Cartesian → ℝ} (hg_supp : HasCompactSupport g)
    (hg_cd : ContDiff ℝ ∞ g) (x : Cartesian) (k : Fin 3) :
    (∂_{basisVec k} (toSymbolReal hg_supp hg_cd)) x =
      Complex.ofReal (lineDeriv ℝ g x (basisVec k)) := by
  have hd : DifferentiableAt ℝ (toSymbolReal hg_supp hg_cd : Space → ℂ) x :=
    ((toSymbolReal hg_supp hg_cd).smooth (⊤ : ℕ∞)).differentiable (by simp) x
  have hg_d : DifferentiableAt ℝ g x := hg_cd.differentiable (by simp) x
  rw [SchwartzMap.lineDerivOp_apply, DifferentiableAt.lineDeriv_eq_fderiv hd]
  have hComp : (toSymbolReal hg_supp hg_cd : Space → ℂ) = Complex.ofRealCLM ∘ g := rfl
  have hFd : fderiv ℝ (toSymbolReal hg_supp hg_cd : Space → ℂ) x =
      Complex.ofRealCLM.comp (fderiv ℝ g x) := by
    rw [hComp]
    exact (Complex.ofRealCLM.hasFDerivAt.comp x hg_d.hasFDerivAt).fderiv
  rw [hFd, ContinuousLinearMap.comp_apply]
  change Complex.ofReal (fderiv ℝ g x (basisVec k)) =
    Complex.ofReal (lineDeriv ℝ g x (basisVec k))
  exact congrArg Complex.ofReal (DifferentiableAt.lineDeriv_eq_fderiv hg_d).symm

/-- Explicit whole-space Stokes solution satisfies the strong divergence and momentum PDE
pointwise everywhere on `ℝ³`. -/
theorem wholeSpace_solves_pde {η : ℝ} (hη : 0 < η)
    (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
    (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ ∞ d) :
    (∀ x : Cartesian,
      ∑ j : Fin 3, lineDeriv ℝ (fun y => wholeSpaceVelocity η f Φ d hf_supp hf_cd
        hΦ_supp hΦ_cd hd_supp hd_cd y j) x (basisVec j) = d x) ∧
    (∀ l : Fin 3, ∀ x : Cartesian,
      -η * (∑ k : Fin 3, lineDeriv ℝ (fun y => lineDeriv ℝ (fun z =>
          wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd z l)
          y (basisVec k)) x (basisVec k)) +
        lineDeriv ℝ (wholeSpacePressure η f Φ d hf_supp hf_cd
          hΦ_supp hΦ_cd hd_supp hd_cd) x (basisVec l) =
      f x l + (∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) +
        η * lineDeriv ℝ d x (basisVec l)) := by
  let fSym := fSymFun hf_supp hf_cd
  let ΦSym := ΦSymFun hΦ_supp hΦ_cd
  let dSym := toSymbolReal hd_supp hd_cd
  refine ⟨fun x => ?_, fun l x => ?_⟩
  · have hC := congrArg Complex.re (wholeSpaceVelocityC_div_eq hη fSym ΦSym dSym x)
    rw [Complex.re_sum] at hC
    have hDiff (j : Fin 3) : DifferentiableAt ℝ (wholeSpaceVelocityC η fSym ΦSym dSym j) x :=
      (wholeSpaceVelocityC_contDiff hη fSym ΦSym dSym j).differentiable (by simp) x
    have hTerm (j : Fin 3) :
        (lineDeriv ℝ (wholeSpaceVelocityC η fSym ΦSym dSym j) x (basisVec j)).re =
          lineDeriv ℝ (fun y => wholeSpaceVelocity η f Φ d hf_supp hf_cd
            hΦ_supp hΦ_cd hd_supp hd_cd y j) x (basisVec j) := by
      have hEq : (fun y => wholeSpaceVelocity η f Φ d hf_supp hf_cd
          hΦ_supp hΦ_cd hd_supp hd_cd y j) =
          fun y => (wholeSpaceVelocityC η fSym ΦSym dSym j y).re :=
        funext fun y => wholeSpaceVelocity_apply η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd y j
      rw [hEq, lineDeriv_re (hDiff j)]
    simp_rw [hTerm] at hC
    exact hC
  · have hC := congrArg Complex.re (wholeSpaceVelocityC_mom_eq hη fSym ΦSym dSym l x)
    have hVelCd := wholeSpaceVelocityC_contDiff hη fSym ΦSym dSym l
    have hFirstDiff (k : Fin 3) : DifferentiableAt ℝ
        (fun y => lineDeriv ℝ (wholeSpaceVelocityC η fSym ΦSym dSym l) y (basisVec k)) x := by
      have hD : ContDiff ℝ ∞ (fun y => lineDeriv ℝ (wholeSpaceVelocityC η fSym ΦSym dSym l) y (basisVec k)) := by
        have hEq : (fun y => lineDeriv ℝ (wholeSpaceVelocityC η fSym ΦSym dSym l) y (basisVec k)) =
            fun y => (fderiv ℝ (wholeSpaceVelocityC η fSym ΦSym dSym l) y) (basisVec k) :=
          funext fun y => DifferentiableAt.lineDeriv_eq_fderiv (hVelCd.differentiable (by simp) y)
        rw [hEq]
        exact ((ContinuousLinearMap.apply ℝ ℂ (basisVec k)).contDiff).comp
          (hVelCd.fderiv_right (by simp))
      exact hD.differentiable (by simp) x
    have hPresDiff : DifferentiableAt ℝ (wholeSpacePressureC η fSym ΦSym dSym) x :=
      (wholeSpacePressureC_contDiff η fSym ΦSym dSym).differentiable (by simp) x
    have hLhsVel : (-(η : ℂ) * (∑ k : Fin 3, lineDeriv ℝ (fun y => lineDeriv ℝ
        (wholeSpaceVelocityC η fSym ΦSym dSym l) y (basisVec k)) x (basisVec k))).re =
        -η * (∑ k : Fin 3, lineDeriv ℝ (fun y => lineDeriv ℝ (fun z =>
          wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd z l)
          y (basisVec k)) x (basisVec k)) := by
      rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        neg_zero, zero_mul, sub_zero, Complex.re_sum]
      refine congrArg (-η * ·) (Finset.sum_congr rfl fun k _ => ?_)
      have hEq1 : (fun y => lineDeriv ℝ (fun z =>
          wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd z l) y (basisVec k)) =
          fun y => (lineDeriv ℝ (wholeSpaceVelocityC η fSym ΦSym dSym l) y (basisVec k)).re :=
        funext fun y => by
          have hEq0 : (fun z => wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd z l) =
              fun z => (wholeSpaceVelocityC η fSym ΦSym dSym l z).re :=
            funext fun z => wholeSpaceVelocity_apply η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd z l
          rw [hEq0, lineDeriv_re (hVelCd.differentiable (by simp) y)]
      rw [hEq1, lineDeriv_re (hFirstDiff k)]
    have hLhsPres : (lineDeriv ℝ (wholeSpacePressureC η fSym ΦSym dSym) x (basisVec l)).re =
        lineDeriv ℝ (wholeSpacePressure η f Φ d hf_supp hf_cd
          hΦ_supp hΦ_cd hd_supp hd_cd) x (basisVec l) := by
      have hEqP : wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd =
          fun y => (wholeSpacePressureC η fSym ΦSym dSym y).re := rfl
      rw [hEqP, lineDeriv_re hPresDiff]
    have hRhs : (fSym l x + (∑ k : Fin 3, ∂_{basisVec k} (ΦSym l k) x) +
        (η : ℂ) * ∂_{basisVec l} dSym x).re =
        f x l + (∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) +
          η * lineDeriv ℝ d x (basisVec l) := by
      rw [Complex.add_re, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hfRe : (fSym l x).re = f x l := rfl
      have hΦRe (k : Fin 3) : ((∂_{basisVec k} (ΦSym l k)) x).re =
          lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k) :=
        lineDeriv_toSymbolReal_re
          (by simpa only [tensorEntryCLM_apply] using hΦ_supp.comp_left (map_zero (tensorEntryCLM l k)))
          ((tensorEntryCLM l k).contDiff.comp hΦ_cd) x k
      have hdRe : ((∂_{basisVec l} dSym) x).re = lineDeriv ℝ d x (basisVec l) :=
        lineDeriv_toSymbolReal_re hd_supp hd_cd x l
      rw [hfRe, hdRe]
      simp_rw [hΦRe]
    rw [Complex.add_re, hLhsVel, hLhsPres, hRhs] at hC
    exact hC

private lemma integral_mul_lineDeriv_eq_neg {F G : Cartesian → ℝ}
    (hF_cd : ContDiff ℝ ∞ F) (hG_supp : HasCompactSupport G) (hG_cd : ContDiff ℝ ∞ G)
    (k : Fin 3) :
    ∫ x : Cartesian, F x * lineDeriv ℝ G x (basisVec k) =
      - ∫ x : Cartesian, lineDeriv ℝ F x (basisVec k) * G x := by
  obtain ⟨R₀, hR₀⟩ := hG_supp.isCompact.isBounded.subset_ball (0 : Cartesian)
  let R : ℝ := max 1 R₀
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  have hG_ball : tsupport G ⊆ ball (0 : Cartesian) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_right 1 R₀))
  let χ : Cartesian → ℝ := fun x => lpCutoff 3 (R⁻¹ • x)
  have hχ_cd : ContDiff ℝ ∞ χ := (contDiff_lpCutoff 3).comp (contDiff_id.const_smul R⁻¹)
  have hχ_supp : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cartesian) (2 * R))
      fun x hx => ?_
    by_contra hNot
    rw [mem_closedBall_zero_iff, not_le] at hNot
    have hNorm : 2 < ‖R⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul,
        lt_div_iff₀ hR]
      linarith
    exact hx (lpCutoff_eq_zero hNorm.le)
  let χF : Cartesian → ℝ := fun x => χ x * F x
  have hχF_supp : HasCompactSupport χF := hχ_supp.mul_right
  have hχF_cd : ContDiff ℝ ∞ χF := hχ_cd.mul hF_cd
  have hEqOn : EqOn χF F (ball (0 : Cartesian) R) := fun x hx => by
    have hNorm : ‖R⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul,
        div_le_one hR]
      exact (mem_ball_zero_iff.mp hx).le
    simp only [χF, χ, lpCutoff_eq_one hNorm, one_mul]
  have hDerivOn : ∀ x ∈ ball (0 : Cartesian) R,
      lineDeriv ℝ χF x (basisVec k) = lineDeriv ℝ F x (basisVec k) := fun x hx => by
    have hev : χF =ᶠ[𝓝 x] F :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) hEqOn
    rw [DifferentiableAt.lineDeriv_eq_fderiv (hχF_cd.differentiable (by simp) x),
      DifferentiableAt.lineDeriv_eq_fderiv (hF_cd.differentiable (by simp) x),
      hev.fderiv_eq]
  have hG_zero_out : ∀ x ∉ ball (0 : Cartesian) R, G x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hm => hx (hG_ball hm)
  have hdG_zero_out : ∀ x ∉ ball (0 : Cartesian) R, lineDeriv ℝ G x (basisVec k) = 0 := fun x hx => by
    have hNot : x ∉ tsupport G := fun hm => hx (hG_ball hm)
    have hev : G =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem ((isClosed_tsupport G).isOpen_compl.mem_nhds hNot)
        fun y hy => image_eq_zero_of_notMem_tsupport hy
    rw [DifferentiableAt.lineDeriv_eq_fderiv (hG_cd.differentiable (by simp) x),
      hev.fderiv_eq, fderiv_const_apply]
    rfl
  have hIntEq1 : (fun x => F x * lineDeriv ℝ G x (basisVec k)) =
      fun x => χF x * lineDeriv ℝ G x (basisVec k) := by
    ext x
    by_cases hx : x ∈ ball (0 : Cartesian) R
    · rw [hEqOn hx]
    · rw [hdG_zero_out x hx, mul_zero, mul_zero]
  have hIntEq2 : (fun x => lineDeriv ℝ F x (basisVec k) * G x) =
      fun x => lineDeriv ℝ χF x (basisVec k) * G x := by
    ext x
    by_cases hx : x ∈ ball (0 : Cartesian) R
    · rw [hDerivOn x hx]
    · rw [hG_zero_out x hx, mul_zero, mul_zero]
  rw [hIntEq1, hIntEq2]
  let fSym := toSymbolReal hχF_supp hχF_cd
  let gSym := toSymbolReal hG_supp hG_cd
  have hIBP := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) fSym gSym (basisVec k)
  have hRe := congrArg Complex.re hIBP
  have hInt1 : Integrable (fun x : Cartesian => fSym x * (∂_{basisVec k} gSym) x) volume :=
    (fSym.continuous.mul (∂_{basisVec k} gSym).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hχF_supp.isCompact fun x hx => by
        by_contra hNot
        apply hx
        have h0 : fSym x = 0 := by
          change Complex.ofReal (χF x) = 0
          rw [image_eq_zero_of_notMem_tsupport hNot, Complex.ofReal_zero]
        change fSym x * (∂_{basisVec k} gSym) x = 0
        rw [h0, zero_mul])
  have hInt2 : Integrable (fun x : Cartesian => (∂_{basisVec k} fSym) x * gSym x) volume :=
    ((∂_{basisVec k} fSym).continuous.mul gSym.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hG_supp.isCompact fun x hx => by
        by_contra hNot
        apply hx
        have h0 : gSym x = 0 := by
          change Complex.ofReal (G x) = 0
          rw [image_eq_zero_of_notMem_tsupport hNot, Complex.ofReal_zero]
        change (∂_{basisVec k} fSym) x * gSym x = 0
        rw [h0, mul_zero])
  have hRe1 : (∫ x : Cartesian, fSym x * (∂_{basisVec k} gSym) x).re =
      ∫ x : Cartesian, (fSym x * (∂_{basisVec k} gSym) x).re :=
    (integral_re hInt1).symm
  have hRe2 : (∫ x : Cartesian, (∂_{basisVec k} fSym) x * gSym x).re =
      ∫ x : Cartesian, ((∂_{basisVec k} fSym) x * gSym x).re :=
    (integral_re hInt2).symm
  have hL : (∫ x : Cartesian, fSym x * (∂_{basisVec k} gSym) x).re =
      ∫ x : Cartesian, χF x * lineDeriv ℝ G x (basisVec k) := by
    rw [hRe1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : (fSym x).re = χF x := rfl
    have h2 : (fSym x).im = 0 := rfl
    dsimp only
    rw [Complex.mul_re, h1, h2, zero_mul, sub_zero, lineDeriv_toSymbolReal_re hG_supp hG_cd x k]
  have hR' : (-(∫ x : Cartesian, (∂_{basisVec k} fSym) x * gSym x)).re =
      - ∫ x : Cartesian, lineDeriv ℝ χF x (basisVec k) * G x := by
    rw [Complex.neg_re, hRe2]
    refine congrArg (- ·) (integral_congr_ae (Eventually.of_forall fun x => ?_))
    have h1 : (gSym x).re = G x := rfl
    have h2 : (gSym x).im = 0 := rfl
    dsimp only
    rw [Complex.mul_re, h1, h2, mul_zero, sub_zero, lineDeriv_toSymbolReal_re hχF_supp hχF_cd x k]
  rw [hL, hR'] at hRe
  exact hRe

private theorem schwartz_stokes_eq_wholeSpaceC {η : ℝ} (hη : 0 < η)
    (uSym fSym : Fin 3 → Symbol) (pSym dSym : Symbol) (ΦSym : Fin 3 → Fin 3 → Symbol)
    (hSymMom : ∀ l : Fin 3,
      (-(η : ℂ) • laplacian (uSym l) + derivative l pSym) =
        fSym l + divergence (ΦSym l) + (η : ℂ) • derivative l dSym)
    (hSymDiv : divergence uSym = dSym) :
    (∀ (i : Fin 3) (x : Cartesian), (uSym i) x = wholeSpaceVelocityC η fSym ΦSym dSym i x) ∧
      (∀ (x : Cartesian), pSym x = wholeSpacePressureC η fSym ΦSym dSym x) := by
  have hFour {ζ : Space} (hζ : ζ ≠ 0) :=
    flatVolume_fourier hη uSym fSym pSym dSym ΦSym hSymMom hSymDiv hζ
  refine ⟨fun i x => ?_, fun x => ?_⟩
  · rw [← fourierInv_eq_schwartz_coe (uSym i) x]
    have hU : wholeSpaceVelocityC η fSym ΦSym dSym i x =
        (𝓕⁻ (fun ζ : Space =>
          velocity η (angular ζ)
            (rhs η (angular ζ) (fun a => (𝓕 (fSym a)) ζ)
              (fun a b => (𝓕 (ΦSym a b)) ζ) ((𝓕 dSym) ζ)) ((𝓕 dSym) ζ) i)) x := by
      rw [wholeSpaceVelocityC]
      simp_rw [fullBlock, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
      have hI1 (a : Fin 3) := fullBlock_integrand_integrable (q := (-2 : ℤ))
        (contDiffAt_velocityForce η hη a i) (hom_velocityForce η a i) (by norm_num) (fSym a) x
      have hI2 (a b : Fin 3) := fullBlock_integrand_integrable (q := (-1 : ℤ))
        (contDiffAt_velocityFlux η hη a b i) (hom_velocityFlux η a b i) (by norm_num) (ΦSym a b) x
      have hI3 := fullBlock_integrand_integrable (q := (-1 : ℤ))
        (contDiffAt_velocityDivergence i) (hom_velocityDivergence i) (by norm_num) dSym x
      have hI1Sum : Integrable (fun ζ : Space => ∑ a : Fin 3,
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (velocityForce η (angular ζ) (basisVel a) i * (𝓕 (fSym a)) ζ)) volume :=
        integrable_finsetSum Finset.univ fun a _ => hI1 a
      have hI2Sum : Integrable (fun ζ : Space => ∑ a : Fin 3, ∑ b : Fin 3,
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (velocityFlux η (angular ζ) (basisFlux a b) i * (𝓕 (ΦSym a b)) ζ)) volume :=
        integrable_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun b _ => hI2 a b
      rw [← integral_finsetSum Finset.univ (fun a _ => hI1 a)]
      have h2 : ∑ a : Fin 3, ∑ b : Fin 3, ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
          (velocityFlux η (angular ζ) (basisFlux a b) i * (𝓕 (ΦSym a b)) ζ) =
          ∫ ζ : Space, ∑ a : Fin 3, ∑ b : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
            (velocityFlux η (angular ζ) (basisFlux a b) i * (𝓕 (ΦSym a b)) ζ) := by
        simp_rw [← integral_finsetSum Finset.univ (fun b _ => hI2 _ b)]
        exact (integral_finsetSum Finset.univ (fun a _ =>
          integrable_finsetSum Finset.univ fun b _ => hI2 a b)).symm
      have h12 := (integral_add hI1Sum hI2Sum).symm
      have h123 := (integral_add (hI1Sum.add hI2Sum) hI3).symm
      dsimp only [Pi.add_apply] at h12 h123
      rw [h2, h12, h123]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_space] with ζ hζ
      have hAng : angular ζ ≠ 0 := smul_ne_zero (by positivity : 2 * Real.pi ≠ 0) hζ
      let F_hat := rhs η (angular ζ) (fun a => (𝓕 (fSym a)) ζ)
        (fun a b => (𝓕 (ΦSym a b)) ζ) ((𝓕 dSym) ζ)
      let V_hat := velocity η (angular ζ) F_hat ((𝓕 dSym) ζ)
      have hB := (formulas_blocks η hAng (fun a => (𝓕 (fSym a)) ζ)
        (fun a b => (𝓕 (ΦSym a b)) ζ) ((𝓕 dSym) ζ)).1
      have hBi := congrFun hB i
      change V_hat i = velocityForce η (angular ζ) _ i + velocityFlux η (angular ζ) _ i +
          velocityDivergence (angular ζ) ((𝓕 dSym) ζ) i at hBi
      have hV : V_hat i =
          (∑ a : Fin 3, (𝓕 (fSym a)) ζ * velocityForce η (angular ζ) (basisVel a) i) +
          (∑ a : Fin 3, ∑ b : Fin 3, (𝓕 (ΦSym a b)) ζ *
            velocityFlux η (angular ζ) (basisFlux a b) i) +
          (𝓕 dSym) ζ * velocityDivergence (angular ζ) 1 i := by
        rw [hBi, velocityForce_basis_expand, velocityFlux_basis_expand, velocityDivergence_basis_expand]
      change _ = (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * V_hat i
      rw [hV]
      simp_rw [mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ => by ring)
        (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)) (by ring)
    rw [hU]
    simp_rw [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_space] with ζ hζ
    exact congrArg (fun z : ℂ => (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * z) (congrFun (hFour hζ).1 i)
  · rw [← fourierInv_eq_schwartz_coe pSym x]
    have hP : wholeSpacePressureC η fSym ΦSym dSym x =
        (𝓕⁻ (fun ζ : Space =>
          pressure η (angular ζ)
            (rhs η (angular ζ) (fun a => (𝓕 (fSym a)) ζ)
              (fun a b => (𝓕 (ΦSym a b)) ζ) ((𝓕 dSym) ζ)) ((𝓕 dSym) ζ))) x := by
      rw [wholeSpacePressureC]
      have hD : 2 * (η : ℂ) * dSym x =
          (𝓕⁻ (fun ζ : Space => pressureDivergence η ((𝓕 dSym) ζ))) x := by
        have h1 : 2 * (η : ℂ) * dSym x =
            (𝓕⁻ (fun ζ : Space => (𝓕 ((2 * (η : ℂ)) • dSym)) ζ)) x := by
          rw [fourierInv_eq_schwartz_coe]
          rfl
        rw [h1]
        refine congrArg (fun F : Space → ℂ => 𝓕⁻ F x) (funext fun ζ => ?_)
        change (SchwartzMap.fourierTransformCLM ℂ ((2 * (η : ℂ)) • dSym)) ζ = _
        rw [(SchwartzMap.fourierTransformCLM ℂ).map_smul, smul_apply, smul_eq_mul, pressureDivergence]
        rfl
      rw [hD]
      simp_rw [fullBlock, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
      have hI1 (a : Fin 3) := fullBlock_integrand_integrable (q := (-1 : ℤ))
        (contDiffAt_pressureForce a) (hom_pressureForce a) (by norm_num) (fSym a) x
      have hI2 (a b : Fin 3) := fullBlock_integrand_integrable (q := (0 : ℤ))
        (contDiffAt_pressureFlux a b) (hom_pressureFlux a b) (by norm_num) (ΦSym a b) x
      have hI3 : Integrable (fun ζ : Space =>
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * pressureDivergence η ((𝓕 dSym) ζ)) volume := by
        have hEq : (fun ζ : Space => (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * pressureDivergence η ((𝓕 dSym) ζ)) =
            fun ζ => (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (𝓕 ((2 * (η : ℂ)) • dSym)) ζ := by
          ext ζ
          change _ = (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (SchwartzMap.fourierTransformCLM ℂ ((2 * (η : ℂ)) • dSym)) ζ
          rw [(SchwartzMap.fourierTransformCLM ℂ).map_smul, smul_apply, smul_eq_mul, pressureDivergence]
          rfl
        rw [hEq]
        have hMeas : AEStronglyMeasurable (fun ζ : Space =>
            (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (𝓕 ((2 * (η : ℂ)) • dSym)) ζ) volume :=
          (continuous_fourierInv_char x).aestronglyMeasurable.mul
            (𝓕 ((2 * (η : ℂ)) • dSym)).continuous.aestronglyMeasurable
        refine (integrable_norm_iff hMeas).mp ((𝓕 ((2 * (η : ℂ)) • dSym)).integrable.norm.congr
          (Eventually.of_forall fun ζ => ?_))
        dsimp only; symm; rw [norm_mul, Circle.norm_coe, one_mul]
      have hI1Sum : Integrable (fun ζ : Space => ∑ a : Fin 3,
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (pressureForce (angular ζ) (basisVel a) * (𝓕 (fSym a)) ζ)) volume :=
        integrable_finsetSum Finset.univ fun a _ => hI1 a
      have hI2Sum : Integrable (fun ζ : Space => ∑ a : Fin 3, ∑ b : Fin 3,
          (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (pressureFlux (angular ζ) (basisFlux a b) * (𝓕 (ΦSym a b)) ζ)) volume :=
        integrable_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun b _ => hI2 a b
      rw [← integral_finsetSum Finset.univ (fun a _ => hI1 a)]
      have h2 : ∑ a : Fin 3, ∑ b : Fin 3, ∫ ζ : Space, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
          (pressureFlux (angular ζ) (basisFlux a b) * (𝓕 (ΦSym a b)) ζ) =
          ∫ ζ : Space, ∑ a : Fin 3, ∑ b : Fin 3, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
            (pressureFlux (angular ζ) (basisFlux a b) * (𝓕 (ΦSym a b)) ζ) := by
        simp_rw [← integral_finsetSum Finset.univ (fun b _ => hI2 _ b)]
        exact (integral_finsetSum Finset.univ (fun a _ =>
          integrable_finsetSum Finset.univ fun b _ => hI2 a b)).symm
      have h12 := (integral_add hI1Sum hI2Sum).symm
      have h123 := (integral_add (hI1Sum.add hI2Sum) hI3).symm
      dsimp only [Pi.add_apply] at h12 h123
      rw [h2, h12, h123]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_space] with ζ hζ
      have hAng : angular ζ ≠ 0 := smul_ne_zero (by positivity : 2 * Real.pi ≠ 0) hζ
      let F_hat := rhs η (angular ζ) (fun a => (𝓕 (fSym a)) ζ)
        (fun a b => (𝓕 (ΦSym a b)) ζ) ((𝓕 dSym) ζ)
      let P_hat := pressure η (angular ζ) F_hat ((𝓕 dSym) ζ)
      have hB := (formulas_blocks η hAng (fun a => (𝓕 (fSym a)) ζ)
        (fun a b => (𝓕 (ΦSym a b)) ζ) ((𝓕 dSym) ζ)).2
      change P_hat = pressureForce (angular ζ) _ + pressureFlux (angular ζ) _ +
          pressureDivergence η ((𝓕 dSym) ζ) at hB
      have hP' : P_hat =
          (∑ a : Fin 3, (𝓕 (fSym a)) ζ * pressureForce (angular ζ) (basisVel a)) +
          (∑ a : Fin 3, ∑ b : Fin 3, (𝓕 (ΦSym a b)) ζ *
            pressureFlux (angular ζ) (basisFlux a b)) +
          (𝓕 dSym) ζ * pressureDivergence η 1 := by
        rw [hB, pressureForce_basis_expand, pressureFlux_basis_expand, pressureDivergence_basis_expand]
      change _ = (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * P_hat
      rw [hP']
      simp_rw [mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ => by ring)
        (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
        (by rw [pressureDivergence_basis_expand])
    rw [hP]
    simp_rw [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_space] with ζ hζ
    exact congrArg (fun z : ℂ => (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * z) (hFour hζ).2

/-- Any smooth, compactly supported strong solution `(u, p)` of the whole-space Stokes system
with smooth compactly supported data `(f, Φ, d)` coincides with `(wholeSpaceVelocity, wholeSpacePressure)`. -/
theorem strong_stokes_implies_fourier {η : ℝ} (hη : 0 < η)
    (u : Cartesian → Cartesian) (p : Cartesian → ℝ)
    (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
    (hu_supp : HasCompactSupport u) (hu_cd : ContDiff ℝ ∞ u)
    (hp_supp : HasCompactSupport p) (hp_cd : ContDiff ℝ ∞ p)
    (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ ∞ d)
    (hDiv : ∀ x : Cartesian,
      ∑ j : Fin 3, lineDeriv ℝ (fun y => u y j) x (basisVec j) = d x)
    (hMom : ∀ l : Fin 3, ∀ x : Cartesian,
      -η * (∑ k : Fin 3, lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k))
          x (basisVec k)) +
        lineDeriv ℝ p x (basisVec l) =
      f x l + (∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) +
        η * lineDeriv ℝ d x (basisVec l)) :
    u = wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd ∧
      p = wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd := by
  let uSym (i : Fin 3) : Symbol :=
    toSymbolReal (by simpa only [coordProjCLM_apply] using hu_supp.comp_left (map_zero (coordProjCLM i)))
      ((coordProjCLM i).contDiff.comp hu_cd)
  let pSym : Symbol := toSymbolReal hp_supp hp_cd
  let fSym := fSymFun hf_supp hf_cd
  let ΦSym := ΦSymFun hΦ_supp hΦ_cd
  let dSym := toSymbolReal hd_supp hd_cd
  have hu_deriv (i k : Fin 3) (x : Cartesian) :
      (derivative k (uSym i)) x = Complex.ofReal (lineDeriv ℝ (fun y => u y i) x (basisVec k)) := by
    change (∂_{basisVec k} (uSym i)) x = _
    exact lineDeriv_toSymbolReal_eq
      (by simpa only [coordProjCLM_apply] using hu_supp.comp_left (map_zero (coordProjCLM i)))
      ((coordProjCLM i).contDiff.comp hu_cd) x k
  have hu_lap (l k : Fin 3) (x : Cartesian) :
      (derivative k (derivative k (uSym l))) x =
        Complex.ofReal (lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k))
          x (basisVec k)) := by
    have hCd1 := contDiff_lineDeriv ((coordProjCLM l).contDiff.comp hu_cd) k
    have hD1 : DifferentiableAt ℝ (derivative k (uSym l) : Space → ℂ) x :=
      ((derivative k (uSym l)).smooth (⊤ : ℕ∞)).differentiable (by simp) x
    have hD2 : DifferentiableAt ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k)) x :=
      hCd1.differentiable (by simp) x
    change (∂_{basisVec k} (derivative k (uSym l))) x = _
    rw [SchwartzMap.lineDerivOp_apply, DifferentiableAt.lineDeriv_eq_fderiv hD1]
    have hComp : (derivative k (uSym l) : Space → ℂ) =
        Complex.ofRealCLM ∘ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k)) :=
      funext fun y => hu_deriv l k y
    have hFd : fderiv ℝ (derivative k (uSym l) : Space → ℂ) x =
        Complex.ofRealCLM.comp
          (fderiv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k)) x) := by
      rw [hComp]
      exact (Complex.ofRealCLM.hasFDerivAt.comp x hD2.hasFDerivAt).fderiv
    rw [hFd, ContinuousLinearMap.comp_apply]
    change Complex.ofReal ((fderiv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k)) x)
        (basisVec k)) =
      Complex.ofReal (lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k)) x
        (basisVec k))
    exact congrArg Complex.ofReal (DifferentiableAt.lineDeriv_eq_fderiv hD2).symm
  have hSymDiv : divergence uSym = dSym := by
    ext x
    change (∑ j : Fin 3, (derivative j (uSym j)) x) = dSym x
    simp_rw [hu_deriv]
    rw [← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (hDiv x)
  have hSymMom (l : Fin 3) :
      (-(η : ℂ) • laplacian (uSym l) + derivative l pSym) =
        fSym l + divergence (ΦSym l) + (η : ℂ) • derivative l dSym := by
    ext x
    change (-(η : ℂ)) * (∑ k : Fin 3, (derivative k (derivative k (uSym l))) x) +
        (derivative l pSym) x =
      (fSym l) x + (∑ k : Fin 3, (derivative k (ΦSym l k)) x) + (η : ℂ) * (derivative l dSym) x
    simp_rw [hu_lap]
    have hpD : (derivative l pSym) x = Complex.ofReal (lineDeriv ℝ p x (basisVec l)) :=
      lineDeriv_toSymbolReal_eq hp_supp hp_cd x l
    have hdD : (derivative l dSym) x = Complex.ofReal (lineDeriv ℝ d x (basisVec l)) :=
      lineDeriv_toSymbolReal_eq hd_supp hd_cd x l
    have hΦD (k : Fin 3) : (derivative k (ΦSym l k)) x =
        Complex.ofReal (lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) :=
      lineDeriv_toSymbolReal_eq
        (by simpa only [tensorEntryCLM_apply] using hΦ_supp.comp_left (map_zero (tensorEntryCLM l k)))
        ((tensorEntryCLM l k).contDiff.comp hΦ_cd) x k
    rw [hpD, hdD]
    simp_rw [hΦD]
    have hfD : (fSym l) x = Complex.ofReal (f x l) := rfl
    rw [hfD, ← Complex.ofReal_sum, ← Complex.ofReal_sum]
    have hM := congrArg Complex.ofReal (hMom l x)
    push_cast at hM
    simp_rw [← Complex.ofReal_sum] at hM
    exact hM
  obtain ⟨hEqU, hEqP⟩ := schwartz_stokes_eq_wholeSpaceC hη uSym fSym pSym dSym ΦSym hSymMom hSymDiv
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · ext i
    rw [wholeSpaceVelocity_apply]
    exact congrArg Complex.re (hEqU i x)
  · exact congrArg Complex.re (hEqP x)

/-- Any smooth, compactly supported weak solution `(u, p)` of the whole-space Stokes system
with smooth compactly supported data `(f, Φ, d)` coincides with `(wholeSpaceVelocity, wholeSpacePressure)`. -/
theorem weak_stokes_implies_fourier {η : ℝ} (hη : 0 < η)
    (u : Cartesian → Cartesian) (p : Cartesian → ℝ)
    (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
    (hu_supp : HasCompactSupport u) (hu_cd : ContDiff ℝ ∞ u)
    (hp_supp : HasCompactSupport p) (hp_cd : ContDiff ℝ ∞ p)
    (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ ∞ d)
    (hWeakDiv : ∀ φ : Cartesian → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      ∫ x : Cartesian, (∑ j : Fin 3, u x j * lineDeriv ℝ φ x (basisVec j)) =
        - ∫ x : Cartesian, d x * φ x)
    (hWeakMom : ∀ ψ : Cartesian → Cartesian, HasCompactSupport ψ → ContDiff ℝ ∞ ψ →
      η * (∫ x : Cartesian, ∑ l : Fin 3, ∑ k : Fin 3,
        lineDeriv ℝ (fun y => u y l) x (basisVec k) *
          lineDeriv ℝ (fun y => ψ y l) x (basisVec k)) -
        ∫ x : Cartesian, p x * (∑ l : Fin 3, lineDeriv ℝ (fun y => ψ y l) x (basisVec l)) =
      ∫ x : Cartesian, (∑ l : Fin 3, f x l * ψ x l) -
        (∑ l : Fin 3, ∑ k : Fin 3, Φ x (basisVec k) l * lineDeriv ℝ (fun y => ψ y l) x (basisVec k)) -
        η * (∑ l : Fin 3, d x * lineDeriv ℝ (fun y => ψ y l) x (basisVec l))) :
    u = wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd ∧
      p = wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd := by
  have hu_comp_cd (j : Fin 3) : ContDiff ℝ ∞ (fun y => u y j) :=
    (coordProjCLM j).contDiff.comp hu_cd
  have hΦ_comp_cd (l k : Fin 3) : ContDiff ℝ ∞ (fun y => Φ y (basisVec k) l) :=
    (tensorEntryCLM l k).contDiff.comp hΦ_cd
  have hu_comp_supp (j : Fin 3) : HasCompactSupport (fun y => u y j) :=
    HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => by
      by_contra hNot
      apply hx
      have h0 : u x = 0 := image_eq_zero_of_notMem_tsupport hNot
      simp [h0]
  have hΦ_comp_supp (l k : Fin 3) : HasCompactSupport (fun y => Φ y (basisVec k) l) :=
    HasCompactSupport.of_support_subset_isCompact hΦ_supp.isCompact fun x hx => by
      by_contra hNot
      apply hx
      have h0 : Φ x = 0 := image_eq_zero_of_notMem_tsupport hNot
      simp [h0]
  have hDivStrong : ∀ x : Cartesian,
      ∑ j : Fin 3, lineDeriv ℝ (fun y => u y j) x (basisVec j) = d x := by
    let r : Cartesian → ℝ := fun x =>
      (∑ j : Fin 3, lineDeriv ℝ (fun y => u y j) x (basisVec j)) - d x
    have hr_cd : ContDiff ℝ ∞ r :=
      (ContDiff.sum fun j _ => contDiff_lineDeriv (hu_comp_cd j) j).sub hd_cd
    have hr_supp : HasCompactSupport r :=
      (hasCompactSupport_finsetSum Finset.univ fun j _ =>
        hasCompactSupport_lineDeriv (hu_comp_cd j) (hu_comp_supp j) j).sub hd_supp
    have hr_int : ∫ x : Cartesian, r x ^ 2 = 0 := by
      have hWeak := hWeakDiv r hr_supp hr_cd
      have hIBP (j : Fin 3) : ∫ x : Cartesian, u x j * lineDeriv ℝ r x (basisVec j) =
          - ∫ x : Cartesian, lineDeriv ℝ (fun y => u y j) x (basisVec j) * r x :=
        integral_mul_lineDeriv_eq_neg (hu_comp_cd j) hr_supp hr_cd j
      have hIntA (j : Fin 3) : Integrable (fun x : Cartesian => u x j * lineDeriv ℝ r x (basisVec j)) volume :=
        ((hu_comp_cd j).continuous.mul (contDiff_lineDeriv hr_cd j).continuous).integrable_of_hasCompactSupport
          (hu_comp_supp j).mul_right
      have hIntB (j : Fin 3) : Integrable
          (fun x : Cartesian => lineDeriv ℝ (fun y => u y j) x (basisVec j) * r x) volume :=
        ((contDiff_lineDeriv (hu_comp_cd j) j).continuous.mul hr_cd.continuous).integrable_of_hasCompactSupport
          hr_supp.mul_left
      rw [integral_finsetSum _ (fun j _ => hIntA j)] at hWeak
      simp_rw [hIBP, Finset.sum_neg_distrib] at hWeak
      rw [← integral_finsetSum _ (fun j _ => hIntB j)] at hWeak
      have hSq : (fun x : Cartesian => r x ^ 2) = fun x =>
          (∑ j : Fin 3, lineDeriv ℝ (fun y => u y j) x (basisVec j) * r x) - d x * r x := by
        ext x
        rw [sq, sub_mul, Finset.sum_mul]
      have hInt1 : Integrable (fun x : Cartesian =>
          ∑ j : Fin 3, lineDeriv ℝ (fun y => u y j) x (basisVec j) * r x) volume :=
        integrable_finsetSum _ fun j _ => hIntB j
      have hInt2 : Integrable (fun x : Cartesian => d x * r x) volume :=
        (hd_cd.continuous.mul hr_cd.continuous).integrable_of_hasCompactSupport hr_supp.mul_left
      rw [hSq, integral_sub hInt1 hInt2]
      linarith
    have hr_nonneg : 0 ≤ᵐ[volume] fun x : Cartesian => r x ^ 2 :=
      Eventually.of_forall fun x => sq_nonneg (r x)
    have hr_cont : Continuous (fun x : Cartesian => r x ^ 2) := hr_cd.continuous.pow 2
    have hr_int_sq : Integrable (fun x : Cartesian => r x ^ 2) volume :=
      hr_cont.integrable_of_hasCompactSupport hr_supp.mul_left
    have hr_ae : (fun x : Cartesian => r x ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hr_nonneg hr_int_sq).mp hr_int
    have hr_all : ∀ x : Cartesian, r x ^ 2 = 0 := by
      intro x
      by_contra hNe
      have hOpen : IsOpen {y : Cartesian | r y ^ 2 ≠ 0} :=
        (isClosed_eq hr_cont continuous_const).isOpen_compl
      have hPos : 0 < volume {y : Cartesian | r y ^ 2 ≠ 0} := hOpen.measure_pos volume ⟨x, hNe⟩
      have hZero : volume {y : Cartesian | r y ^ 2 ≠ 0} = 0 := ae_iff.mp hr_ae
      exact hPos.ne' hZero
    intro x
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hr_all x))
  have hMomStrong : ∀ l : Fin 3, ∀ x : Cartesian,
      -η * (∑ k : Fin 3, lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k))
          x (basisVec k)) +
        lineDeriv ℝ p x (basisVec l) =
      f x l + (∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) +
        η * lineDeriv ℝ d x (basisVec l) := by
    let R : Fin 3 → Cartesian → ℝ := fun l x =>
      (-η * (∑ k : Fin 3, lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k))
          x (basisVec k)) + lineDeriv ℝ p x (basisVec l)) -
        (f x l + (∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) +
          η * lineDeriv ℝ d x (basisVec l))
    have hU1_cd (l k : Fin 3) : ContDiff ℝ ∞ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k)) :=
      contDiff_lineDeriv (hu_comp_cd l) k
    have hU2_cd (l k : Fin 3) : ContDiff ℝ ∞ (fun x => lineDeriv ℝ
        (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k)) x (basisVec k)) :=
      contDiff_lineDeriv (hU1_cd l k) k
    have hP1_cd (l : Fin 3) : ContDiff ℝ ∞ (fun x => lineDeriv ℝ p x (basisVec l)) :=
      contDiff_lineDeriv hp_cd l
    have hΦ1_cd (l k : Fin 3) : ContDiff ℝ ∞ (fun x => lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) :=
      contDiff_lineDeriv (hΦ_comp_cd l k) k
    have hD1_cd (l : Fin 3) : ContDiff ℝ ∞ (fun x => lineDeriv ℝ d x (basisVec l)) :=
      contDiff_lineDeriv hd_cd l
    have hR_cd (l : Fin 3) : ContDiff ℝ ∞ (R l) :=
      ((contDiff_const.mul (ContDiff.sum fun k _ => hU2_cd l k)).add (hP1_cd l)).sub
        ((((coordProjCLM l).contDiff.comp hf_cd).add (ContDiff.sum fun k _ => hΦ1_cd l k)).add
          (contDiff_const.mul (hD1_cd l)))
    have hR_supp (l : Fin 3) : HasCompactSupport (R l) := by
      have hU1_supp (k : Fin 3) := hasCompactSupport_lineDeriv (hu_comp_cd l) (hu_comp_supp l) k
      have hU2_supp := hasCompactSupport_finsetSum Finset.univ fun k _ =>
        hasCompactSupport_lineDeriv (hU1_cd l k) (hU1_supp k) k
      have hΦ1_supp := hasCompactSupport_finsetSum Finset.univ fun k _ =>
        hasCompactSupport_lineDeriv (hΦ_comp_cd l k) (hΦ_comp_supp l k) k
      refine (hU2_supp.mul_left.add (hasCompactSupport_lineDeriv hp_cd hp_supp l)).sub ?_
      refine ((hf_supp.comp_left (map_zero (coordProjCLM l))).add hΦ1_supp).add
        ((hasCompactSupport_lineDeriv hd_cd hd_supp l).mul_left)
    let ψ : Cartesian → Cartesian := fun x => ∑ l : Fin 3, R l x • basisVec l
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      ContDiff.sum fun l _ => (hR_cd l).smul contDiff_const
    have hψ_supp : HasCompactSupport ψ :=
      hasCompactSupport_finsetSum Finset.univ fun l _ => (hR_supp l).smul_right
    have hψ_comp (l : Fin 3) : (fun y => ψ y l) = R l := funext fun y => by
      have h1 : (∑ i : Fin 3, R i y • basisVec i) l = ∑ i : Fin 3, if l = i then R i y else 0 := by
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          basisVec, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero]
      exact h1.trans (by rw [Finset.sum_ite_eq Finset.univ l]; simp)
    have hψ_pt (l : Fin 3) (x : Cartesian) : ψ x l = R l x := congrFun (hψ_comp l) x
    have hWeak := hWeakMom ψ hψ_supp hψ_cd
    simp_rw [hψ_comp, hψ_pt] at hWeak
    have hIBP_u (l k : Fin 3) :
        ∫ x : Cartesian, lineDeriv ℝ (fun y => u y l) x (basisVec k) * lineDeriv ℝ (R l) x (basisVec k) =
          - ∫ x : Cartesian, lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k))
            x (basisVec k) * R l x :=
      integral_mul_lineDeriv_eq_neg (hU1_cd l k) (hR_supp l) (hR_cd l) k
    have hIBP_p (l : Fin 3) :
        ∫ x : Cartesian, p x * lineDeriv ℝ (R l) x (basisVec l) =
          - ∫ x : Cartesian, lineDeriv ℝ p x (basisVec l) * R l x :=
      integral_mul_lineDeriv_eq_neg hp_cd (hR_supp l) (hR_cd l) l
    have hIBP_Φ (l k : Fin 3) :
        ∫ x : Cartesian, Φ x (basisVec k) l * lineDeriv ℝ (R l) x (basisVec k) =
          - ∫ x : Cartesian, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k) * R l x :=
      integral_mul_lineDeriv_eq_neg (hΦ_comp_cd l k) (hR_supp l) (hR_cd l) k
    have hIBP_d (l : Fin 3) :
        ∫ x : Cartesian, d x * lineDeriv ℝ (R l) x (basisVec l) =
          - ∫ x : Cartesian, lineDeriv ℝ d x (basisVec l) * R l x :=
      integral_mul_lineDeriv_eq_neg hd_cd (hR_supp l) (hR_cd l) l
    have hInt_dR (F : Cartesian → ℝ) (hF_cd : ContDiff ℝ ∞ F) (l k : Fin 3) :
        Integrable (fun x : Cartesian => F x * lineDeriv ℝ (R l) x (basisVec k)) volume :=
      (hF_cd.continuous.mul (contDiff_lineDeriv (hR_cd l) k).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_lineDeriv (hR_cd l) (hR_supp l) k).mul_left
    have hInt_FR (F : Cartesian → ℝ) (hF_cd : ContDiff ℝ ∞ F) (l : Fin 3) :
        Integrable (fun x : Cartesian => F x * R l x) volume :=
      (hF_cd.continuous.mul (hR_cd l).continuous).integrable_of_hasCompactSupport (hR_supp l).mul_left
    have hInt_u1 (l k : Fin 3) := hInt_dR _ (hU1_cd l k) l k
    have hInt_p1 (l : Fin 3) := hInt_dR p hp_cd l l
    have hInt_f1 (l : Fin 3) := hInt_FR (fun x => f x l) ((coordProjCLM l).contDiff.comp hf_cd) l
    have hInt_Φ1 (l k : Fin 3) := hInt_dR (fun x => Φ x (basisVec k) l) (hΦ_comp_cd l k) l k
    have hInt_d1 (l : Fin 3) := hInt_dR d hd_cd l l
    have hLhs1 : η * (∫ x : Cartesian, ∑ l : Fin 3, ∑ k : Fin 3,
          lineDeriv ℝ (fun y => u y l) x (basisVec k) * lineDeriv ℝ (R l) x (basisVec k)) =
        ∫ x : Cartesian, ∑ l : Fin 3,
          (-η * (∑ k : Fin 3, lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k))
            x (basisVec k))) * R l x := by
      rw [integral_finsetSum Finset.univ (fun l _ => integrable_finsetSum Finset.univ fun k _ => hInt_u1 l k)]
      simp_rw [integral_finsetSum Finset.univ (fun k _ => hInt_u1 _ k), hIBP_u]
      have hLHS : η * ∑ l : Fin 3, ∑ k : Fin 3, - ∫ x : Cartesian,
            lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k)) x (basisVec k) * R l x =
          ∑ l : Fin 3, ∫ x : Cartesian, (-η * ∑ k : Fin 3,
            lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k)) x (basisVec k)) * R l x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        have hTermSwap (k : Fin 3) : η * - ∫ x : Cartesian,
            lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k)) x (basisVec k) * R l x =
            ∫ x : Cartesian, -η * (lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k))
              x (basisVec k) * R l x) := by
          rw [mul_neg, ← neg_mul, ← integral_const_mul]
        simp_rw [hTermSwap]
        have hSumI : (∑ k : Fin 3, ∫ x : Cartesian, -η * (lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k))
              x (basisVec k) * R l x)) =
            ∫ x : Cartesian, ∑ k : Fin 3, -η * (lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k))
              x (basisVec k) * R l x) :=
          (integral_finsetSum Finset.univ (fun k _ => (hInt_FR _ (hU2_cd l k) l).const_mul (-η))).symm
        rw [hSumI]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      exact hLHS.trans (integral_finsetSum Finset.univ fun l _ =>
        hInt_FR _ (contDiff_const.mul (ContDiff.sum fun k _ => hU2_cd l k)) l).symm
    have hLhs2 : - ∫ x : Cartesian, p x * (∑ l : Fin 3, lineDeriv ℝ (R l) x (basisVec l)) =
        ∫ x : Cartesian, ∑ l : Fin 3, lineDeriv ℝ p x (basisVec l) * R l x := by
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum _ fun l _ => hInt_p1 l]
      simp_rw [hIBP_p, Finset.sum_neg_distrib, neg_neg]
      exact (integral_finsetSum _ fun l _ => hInt_FR _ (hP1_cd l) l).symm
    have hRhs1 : ∫ x : Cartesian, (∑ l : Fin 3, f x l * R l x) -
          (∑ l : Fin 3, ∑ k : Fin 3, Φ x (basisVec k) l * lineDeriv ℝ (R l) x (basisVec k)) -
          η * (∑ l : Fin 3, d x * lineDeriv ℝ (R l) x (basisVec l)) =
        ∫ x : Cartesian, ∑ l : Fin 3,
          (f x l + (∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) +
            η * lineDeriv ℝ d x (basisVec l)) * R l x := by
      have hI_f : Integrable (fun x : Cartesian => ∑ l : Fin 3, f x l * R l x) volume :=
        integrable_finsetSum _ fun l _ => hInt_f1 l
      have hI_Φ : Integrable (fun x : Cartesian =>
          ∑ l : Fin 3, ∑ k : Fin 3, Φ x (basisVec k) l * lineDeriv ℝ (R l) x (basisVec k)) volume :=
        integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => hInt_Φ1 l k
      have hI_d : Integrable (fun x : Cartesian =>
          η * ∑ l : Fin 3, d x * lineDeriv ℝ (R l) x (basisVec l)) volume :=
        (integrable_finsetSum _ fun l _ => hInt_d1 l).const_mul η
      have hSub1 : ∫ x : Cartesian, ((∑ l : Fin 3, f x l * R l x) -
            (∑ l : Fin 3, ∑ k : Fin 3, Φ x (basisVec k) l * lineDeriv ℝ (R l) x (basisVec k))) -
            η * (∑ l : Fin 3, d x * lineDeriv ℝ (R l) x (basisVec l)) =
          (∫ x : Cartesian, (∑ l : Fin 3, f x l * R l x) -
            (∑ l : Fin 3, ∑ k : Fin 3, Φ x (basisVec k) l * lineDeriv ℝ (R l) x (basisVec k))) -
          (∫ x : Cartesian, η * ∑ l : Fin 3, d x * lineDeriv ℝ (R l) x (basisVec l)) :=
        integral_sub (hI_f.sub hI_Φ) hI_d
      have hSub2 : ∫ x : Cartesian, (∑ l : Fin 3, f x l * R l x) -
            (∑ l : Fin 3, ∑ k : Fin 3, Φ x (basisVec k) l * lineDeriv ℝ (R l) x (basisVec k)) =
          (∫ x : Cartesian, ∑ l : Fin 3, f x l * R l x) -
          (∫ x : Cartesian, ∑ l : Fin 3, ∑ k : Fin 3, Φ x (basisVec k) l * lineDeriv ℝ (R l) x (basisVec k)) :=
        integral_sub hI_f hI_Φ
      rw [hSub1, hSub2,
        integral_const_mul, integral_finsetSum _ (fun l _ => hInt_f1 l),
        integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun k _ => hInt_Φ1 l k),
        integral_finsetSum _ (fun l _ => hInt_d1 l)]
      simp_rw [integral_finsetSum _ (fun k _ => hInt_Φ1 _ k), hIBP_Φ, hIBP_d,
        Finset.sum_neg_distrib, sub_neg_eq_add, mul_neg, sub_neg_eq_add]
      have hSwapΦ (l : Fin 3) : ∑ k : Fin 3, ∫ x : Cartesian,
          lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k) * R l x =
          ∫ x : Cartesian, (∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) * R l x := by
        rw [← integral_finsetSum Finset.univ (fun k _ => hInt_FR _ (hΦ1_cd l k) l)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Finset.sum_mul]
      have hSwapD : η * ∑ l : Fin 3, ∫ x : Cartesian, lineDeriv ℝ d x (basisVec l) * R l x =
          ∑ l : Fin 3, ∫ x : Cartesian, (η * lineDeriv ℝ d x (basisVec l)) * R l x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hCM : η * ∫ x : Cartesian, lineDeriv ℝ d x (basisVec l) * R l x =
            ∫ x : Cartesian, η * (lineDeriv ℝ d x (basisVec l) * R l x) :=
          (integral_const_mul η _).symm
        rw [hCM]
        refine integral_congr_ae (Eventually.of_forall fun x => (mul_assoc _ _ _).symm)
      simp_rw [hSwapΦ]
      rw [hSwapD, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hTerm (l : Fin 3) :
          (∫ x : Cartesian, f x l * R l x) +
            (∫ x : Cartesian, (∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) * R l x) +
            (∫ x : Cartesian, (η * lineDeriv ℝ d x (basisVec l)) * R l x) =
          ∫ x : Cartesian, (f x l + (∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) +
            η * lineDeriv ℝ d x (basisVec l)) * R l x := by
        let F1 : Cartesian → ℝ := fun x => f x l * R l x
        let F2 : Cartesian → ℝ := fun x =>
          (∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) * R l x
        let F3 : Cartesian → ℝ := fun x => (η * lineDeriv ℝ d x (basisVec l)) * R l x
        have hI1 : Integrable F1 volume := hInt_f1 l
        have hI2 : Integrable F2 volume :=
          hInt_FR (fun x => ∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k))
            (ContDiff.sum fun k _ => hΦ1_cd l k) l
        have hI3 : Integrable F3 volume :=
          hInt_FR (fun x => η * lineDeriv ℝ d x (basisVec l)) (contDiff_const.mul (hD1_cd l)) l
        have h1 : (∫ x : Cartesian, F1 x) + (∫ x : Cartesian, F2 x) = ∫ x : Cartesian, F1 x + F2 x :=
          (integral_add hI1 hI2).symm
        have h2 : (∫ x : Cartesian, F1 x + F2 x) + (∫ x : Cartesian, F3 x) =
            ∫ x : Cartesian, (F1 x + F2 x) + F3 x :=
          (integral_add (hI1.add hI2) hI3).symm
        rw [h1, h2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [F1, F2, F3]
        ring
      simp_rw [hTerm]
      exact (integral_finsetSum Finset.univ fun l _ => hInt_FR _
        ((((coordProjCLM l).contDiff.comp hf_cd).add (ContDiff.sum fun k _ => hΦ1_cd l k)).add
          (contDiff_const.mul (hD1_cd l))) l).symm
    have hIntSumSq : ∫ x : Cartesian, ∑ l : Fin 3, R l x ^ 2 = 0 := by
      have hL1Int : Integrable (fun x : Cartesian => ∑ l : Fin 3,
          (-η * (∑ k : Fin 3, lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k))
            x (basisVec k))) * R l x) volume :=
        integrable_finsetSum Finset.univ fun l _ =>
          hInt_FR _ (contDiff_const.mul (ContDiff.sum fun k _ => hU2_cd l k)) l
      have hL2Int : Integrable (fun x : Cartesian => ∑ l : Fin 3, lineDeriv ℝ p x (basisVec l) * R l x) volume :=
        integrable_finsetSum _ fun l _ => hInt_FR _ (hP1_cd l) l
      have hR1Int : Integrable (fun x : Cartesian => ∑ l : Fin 3,
          (f x l + (∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) +
            η * lineDeriv ℝ d x (basisVec l)) * R l x) volume :=
        integrable_finsetSum _ fun l _ => hInt_FR _
          ((((coordProjCLM l).contDiff.comp hf_cd).add (ContDiff.sum fun k _ => hΦ1_cd l k)).add
            (contDiff_const.mul (hD1_cd l))) l
      rw [sub_eq_add_neg, hLhs1, hLhs2, hRhs1] at hWeak
      have hEqSq : (fun x : Cartesian => ∑ l : Fin 3, R l x ^ 2) = fun x =>
          ((∑ l : Fin 3, (-η * (∑ k : Fin 3,
            lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => u z l) y (basisVec k)) x (basisVec k))) * R l x) +
           (∑ l : Fin 3, lineDeriv ℝ p x (basisVec l) * R l x)) -
          (∑ l : Fin 3, (f x l + (∑ k : Fin 3, lineDeriv ℝ (fun y => Φ y (basisVec k) l) x (basisVec k)) +
            η * lineDeriv ℝ d x (basisVec l)) * R l x) := by
        ext x
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [R]
        ring
      have hSubI := integral_sub (hL1Int.add hL2Int) hR1Int
      have hAddI := integral_add hL1Int hL2Int
      dsimp only [Pi.add_apply, Pi.sub_apply] at hSubI hAddI
      rw [hEqSq, hSubI, hAddI]
      linarith
    have hNonneg : 0 ≤ᵐ[volume] fun x : Cartesian => ∑ l : Fin 3, R l x ^ 2 :=
      Eventually.of_forall fun x => Finset.sum_nonneg fun l _ => sq_nonneg (R l x)
    have hCont : Continuous (fun x : Cartesian => ∑ l : Fin 3, R l x ^ 2) :=
      continuous_finsetSum _ fun l _ => (hR_cd l).continuous.pow 2
    have hIntSq : Integrable (fun x : Cartesian => ∑ l : Fin 3, R l x ^ 2) volume :=
      hCont.integrable_of_hasCompactSupport (hasCompactSupport_finsetSum Finset.univ fun l _ =>
        (hR_supp l).mul_left)
    have hAe : (fun x : Cartesian => ∑ l : Fin 3, R l x ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hNonneg hIntSq).mp hIntSumSq
    have hAll : ∀ x : Cartesian, ∑ l : Fin 3, R l x ^ 2 = 0 := by
      intro x
      by_contra hNe
      have hOpen : IsOpen {y : Cartesian | ∑ l : Fin 3, R l y ^ 2 ≠ 0} :=
        (isClosed_eq hCont continuous_const).isOpen_compl
      have hPos : 0 < volume {y : Cartesian | ∑ l : Fin 3, R l y ^ 2 ≠ 0} :=
        hOpen.measure_pos volume ⟨x, hNe⟩
      have hZero : volume {y : Cartesian | ∑ l : Fin 3, R l y ^ 2 ≠ 0} = 0 := ae_iff.mp hAe
      exact hPos.ne' hZero
    intro l x
    have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (R j x)).mp
      (hAll x) l (Finset.mem_univ l)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hTerm0)
  exact strong_stokes_implies_fourier hη u p f Φ d hu_supp hu_cd hp_supp hp_cd
    hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd hDivStrong hMomStrong

private def closedPatchJetsOfGlobal {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ} (l : ℕ) {g : Cartesian → F} (hg : ContDiff ℝ l g) :
    ClosedPatchJets (ball (0 : Cartesian) R) g l where
  isOpen := isOpen_ball
  contDiffOn := hg.contDiffOn
  jet j x := iteratedFDeriv ℝ j g x
  agree j hj x hx := by
    have hj' : (j : ℕ∞ω) ≤ l := by exact_mod_cast hj
    exact (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
      ((hg.of_le hj').contDiffAt (x := x)) hx).symm
  continuous j hj :=
    (hg.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn

private lemma holderBudget_closedPatchJetsOfGlobal {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {R : ℝ} (l : ℕ) {g : Cartesian → F} (hg : ContDiff ℝ l g)
    {M : ℕ → ℝ} {H β B : ℝ}
    (hM0 : ∀ j ≤ l, 0 ≤ M j) (hH0 : 0 ≤ H) (hSum : (∑ j ∈ Finset.range (l + 1), M j) + H ≤ B)
    (hJet : ∀ j ≤ l, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M j)
    (hInc : ∀ x y, ‖iteratedFDeriv ℝ l g x - iteratedFDeriv ℝ l g y‖ ≤ H * dist x y ^ β) :
    HolderBudget (closedPatchJetsOfGlobal (R := R) l hg) β B :=
  ⟨M, H, ⟨hM0, hH0, fun j hj x _ => hJet j hj x, fun x _ y _ _ => hInc x y⟩, hSum⟩

private lemma norm_reCLM_smulRight_basisVec_le (j : Fin 3) :
    ‖Complex.reCLM.smulRight (basisVec j)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_basisVec j, mul_one,
      Complex.reCLM_apply, Real.norm_eq_abs, one_mul]
    exact Complex.abs_re_le_norm z

private lemma component_global_holder_of_holderData {R₀ β B_g : ℝ} {l : ℕ}
    (hR₀ : 0 < R₀) (hβ : 0 ≤ β) {g : Cartesian → ℝ}
    (hg_supp : HasCompactSupport g) (hg_cd : ContDiff ℝ ∞ g)
    (hg_hold : HolderData (ball (0 : Cartesian) R₀) g l β B_g) :
    0 ≤ B_g ∧
      (tsupport ((toSymbolReal hg_supp hg_cd : Space → ℂ)) ⊆ ball (0 : Cartesian) R₀ →
        (∀ y, ‖toSymbolReal hg_supp hg_cd y‖ ≤ B_g) ∧
        (∀ a b, ‖iteratedFDeriv ℝ l (toSymbolReal hg_supp hg_cd : Space → ℂ) a -
          iteratedFDeriv ℝ l (toSymbolReal hg_supp hg_cd : Space → ℂ) b‖ ≤ B_g * dist a b ^ β)) := by
  have hB0 : 0 ≤ B_g := by
    obtain ⟨_, hHold⟩ := hg_hold
    exact holderBudget_nonneg hHold
  refine ⟨hB0, fun hSupp => ?_⟩
  have hSuppR : tsupport g ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun x hx => ?_) hSupp
    simpa [toSymbolReal_apply] using hx
  obtain ⟨M, H, hM0, hH0, hSum, hJet, hInc⟩ :=
    global_holderBound_of_tsupport_ball hR₀ hβ (hg_cd.of_le (by simp)) hSuppR hg_hold
  have hM0_le : M 0 ≤ B_g := by
    have hLe : M 0 ≤ ∑ j ∈ Finset.range (l + 1), M j :=
      Finset.single_le_sum (fun j hj => hM0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.zero_lt_succ l))
    linarith
  have hH_le : H ≤ B_g := by
    have hMsum : 0 ≤ ∑ j ∈ Finset.range (l + 1), M j :=
      Finset.sum_nonneg fun j hj => hM0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    linarith
  refine ⟨fun y => ?_, fun a b => ?_⟩
  · have hNorm : ‖toSymbolReal hg_supp hg_cd y‖ = ‖iteratedFDeriv ℝ 0 g y‖ := by
      rw [toSymbolReal_apply, Complex.norm_real, norm_iteratedFDeriv_zero]
    rw [hNorm]
    exact (hJet 0 (Nat.zero_le l) y).trans hM0_le
  · have hComp : (toSymbolReal hg_supp hg_cd : Space → ℂ) = Complex.ofRealCLM ∘ g := rfl
    have hIter (z : Space) :
        iteratedFDeriv ℝ l (toSymbolReal hg_supp hg_cd : Space → ℂ) z =
          Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ l g z) := by
      rw [hComp]
      exact Complex.ofRealCLM.iteratedFDeriv_comp_left hg_cd.contDiffAt (by simp)
    let compMap := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin l => Space) ℝ ℂ Complex.ofRealCLM
    have hIter2 (z : Space) :
        iteratedFDeriv ℝ l (toSymbolReal hg_supp hg_cd : Space → ℂ) z =
          compMap (iteratedFDeriv ℝ l g z) := hIter z
    rw [hIter2 a, hIter2 b, ← compMap.map_sub]
    refine (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) norm_ofRealCLM_le).trans ?_
    refine (hInc a b).trans ?_
    exact mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg β)

private lemma holderData_fin3_sum {U : Set Cartesian} {k : ℕ} {β : ℝ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Fin 3 → Cartesian → F} {B : Fin 3 → ℝ}
    (hg : ∀ i : Fin 3, HolderData U (g i) k β (B i)) :
    HolderData U (fun x => ∑ i : Fin 3, g i x) k β (∑ i : Fin 3, B i) := by
  have hSum3 : (fun x : Cartesian => (g 0 x + g 1 x) + g 2 x) =
      fun x : Cartesian => ∑ i : Fin 3, g i x :=
    funext fun x => (Fin.sum_univ_three fun i => g i x).symm
  have hEqB : (B 0 + B 1) + B 2 = ∑ i : Fin 3, B i :=
    (Fin.sum_univ_three B).symm
  rw [← hSum3, ← hEqB]
  exact ⟨closedPatchJetsAdd (closedPatchJetsAdd (Classical.choose (hg 0)) (Classical.choose (hg 1)))
      (Classical.choose (hg 2)),
    holderBudget_closedPatchJetsAdd
      (holderBudget_closedPatchJetsAdd (Classical.choose_spec (hg 0)) (Classical.choose_spec (hg 1)))
      (Classical.choose_spec (hg 2))⟩

private lemma holderData_fin3_sum2 {U : Set Cartesian} {k : ℕ} {β : ℝ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Fin 3 → Fin 3 → Cartesian → F} {B : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ l i : Fin 3, HolderData U (g l i) k β (B l i)) :
    HolderData U (fun x => ∑ l : Fin 3, ∑ i : Fin 3, g l i x) k β
      (∑ l : Fin 3, ∑ i : Fin 3, B l i) :=
  holderData_fin3_sum fun l => holderData_fin3_sum fun i => hg l i

/-- `C^{k+2,β} × C^{k+1,β}` Schauder estimate on `ball 0 R₁` for the explicit whole-space
Stokes solution `(v_vol, π_vol)` when `f` lies in `C^{k,β}` and `Φ, d` lie in `C^{k+1,β}`. -/
theorem wholeSpace_holder_force_succ {η : ℝ} (hη : 0 < η) (k : ℕ) {β : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R₀ R₁ B_f B_Φ B_d : ℝ},
      0 < R₀ → 0 < R₁ → 0 ≤ B_f → 0 ≤ B_Φ → 0 ≤ B_d →
      ∀ (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
        (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f)
        (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ ∞ Φ)
        (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ ∞ d),
        tsupport f ⊆ ball (0 : Cartesian) R₀ →
        tsupport Φ ⊆ ball (0 : Cartesian) R₀ →
        tsupport d ⊆ ball (0 : Cartesian) R₀ →
        HolderData (ball (0 : Cartesian) R₀) f k β B_f →
        HolderData (ball (0 : Cartesian) R₀) Φ (k + 1) β B_Φ →
        HolderData (ball (0 : Cartesian) R₀) d (k + 1) β B_d →
        HolderData (ball (0 : Cartesian) R₁)
            (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) (k + 2) β
            (C * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) ∧
          HolderData (ball (0 : Cartesian) R₁)
            (wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) (k + 1) β
            (C * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) := by
  let CvF (i j : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_velocityForce η hη i j) (hom_velocityForce η i j) (by norm_num)
    k (k + 2) (by omega) hβ hβ₁)
  have hCvF (i j : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_velocityForce η hη i j) (hom_velocityForce η i j) (by norm_num)
    k (k + 2) (by omega) hβ hβ₁)
  let CvΦ (l i j : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_velocityFlux η hη l i j) (hom_velocityFlux η l i j) (by norm_num)
    (k + 1) (k + 2) (by omega) hβ hβ₁)
  have hCvΦ (l i j : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_velocityFlux η hη l i j) (hom_velocityFlux η l i j) (by norm_num)
    (k + 1) (k + 2) (by omega) hβ hβ₁)
  let CvD (j : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_velocityDivergence j) (hom_velocityDivergence j) (by norm_num)
    (k + 1) (k + 2) (by omega) hβ hβ₁)
  have hCvD (j : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_velocityDivergence j) (hom_velocityDivergence j) (by norm_num)
    (k + 1) (k + 2) (by omega) hβ hβ₁)
  let CpF (i : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_pressureForce i) (hom_pressureForce i) (by norm_num)
    k (k + 1) (by omega) hβ hβ₁)
  have hCpF (i : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_pressureForce i) (hom_pressureForce i) (by norm_num)
    k (k + 1) (by omega) hβ hβ₁)
  let CpΦ (l i : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_pressureFlux l i) (hom_pressureFlux l i) (by norm_num)
    (k + 1) (k + 1) (by omega) hβ hβ₁)
  have hCpΦ (l i : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_pressureFlux l i) (hom_pressureFlux l i) (by norm_num)
    (k + 1) (k + 1) (by omega) hβ hβ₁)
  let C_vel : ℝ :=
    ∑ j : Fin 3, ((∑ i : Fin 3, CvF i j) + (∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) + CvD j)
  let C_pre : ℝ := (∑ i : Fin 3, CpF i) + (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) + 2 * η
  have hCpre_nn : 0 ≤ C_pre := by
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => (hCpF i).1)
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => (hCpΦ l i).1)) (by linarith)
  refine ⟨max C_vel C_pre, hCpre_nn.trans (le_max_right _ _), ?_⟩
  intro R₀ R₁ B_f B_Φ B_d hR₀ hR₁ hBf hBΦ hBd f Φ d hf_supp hf_cd hΦ_supp hΦ_cd
    hd_supp hd_cd hf_ball hΦ_ball hd_ball hf_hold hΦ_hold hd_hold
  have hV_vol : (1 : ℝ) ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by
    linarith [measureReal_nonneg (s := ball (0 : Cartesian) R₀) (μ := volume)]
  let fSym := fSymFun hf_supp hf_cd
  let ΦSym := ΦSymFun hΦ_supp hΦ_cd
  let dSym := toSymbolReal hd_supp hd_cd
  have hfSym_supp (i : Fin 3) : tsupport (fSym i : Space → ℂ) ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun x hx => ?_) hf_ball
    intro hx0; apply hx
    change Complex.ofReal (coordProjCLM i (f x)) = 0
    rw [hx0, map_zero, Complex.ofReal_zero]
  have hf_comp (i : Fin 3) : HolderData (ball (0 : Cartesian) R₀) (fun x => f x i) k β B_f := by
    obtain ⟨J, hJ⟩ := hf_hold
    exact ⟨closedPatchJetsCompCLM (coordProjCLM i) J,
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM (coordProjCLM i) hJ)
        (mul_le_of_le_one_left hBf (norm_coordProjCLM_le i))⟩
  have hfSym_bd (i : Fin 3) := (component_global_holder_of_holderData hR₀ hβ.le
    (by simpa only [coordProjCLM_apply] using hf_supp.comp_left (map_zero (coordProjCLM i)))
    ((coordProjCLM i).contDiff.comp hf_cd) (hf_comp i)).2 (hfSym_supp i)
  have hΦSym_supp (l i : Fin 3) : tsupport (ΦSym l i : Space → ℂ) ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun x hx => ?_) hΦ_ball
    intro hx0; apply hx
    change Complex.ofReal (tensorEntryCLM l i (Φ x)) = 0
    rw [hx0, map_zero, Complex.ofReal_zero]
  have hΦ_comp (l i : Fin 3) :
      HolderData (ball (0 : Cartesian) R₀) (fun x => Φ x (basisVec i) l) (k + 1) β B_Φ := by
    obtain ⟨J, hJ⟩ := hΦ_hold
    exact ⟨closedPatchJetsCompCLM (tensorEntryCLM l i) J,
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM (tensorEntryCLM l i) hJ)
        (mul_le_of_le_one_left hBΦ (norm_tensorEntryCLM_le l i))⟩
  have hΦSym_bd (l i : Fin 3) := (component_global_holder_of_holderData hR₀ hβ.le
    (by simpa only [tensorEntryCLM_apply] using hΦ_supp.comp_left (map_zero (tensorEntryCLM l i)))
    ((tensorEntryCLM l i).contDiff.comp hΦ_cd) (hΦ_comp l i)).2 (hΦSym_supp l i)
  have hdSym_supp : tsupport (dSym : Space → ℂ) ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun x hx => ?_) hd_ball
    intro hx0; apply hx
    change Complex.ofReal (d x) = 0
    rw [hx0, Complex.ofReal_zero]
  have hdSym_bd := (component_global_holder_of_holderData hR₀ hβ.le hd_supp hd_cd hd_hold).2 hdSym_supp
  have hVelComp (j : Fin 3) :
      HolderData (ball (0 : Cartesian) R₁)
        (fun x => (Complex.reCLM.smulRight (basisVec j))
          (wholeSpaceVelocityC η fSym ΦSym dSym j x)) (k + 2) β
        (((∑ i : Fin 3, CvF i j) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f) +
          ((∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) *
            (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) +
          (CvD j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d)) := by
    have hF (i : Fin 3) := (hCvF i j).2 hR₀ hR₁ hBf (fSym i) (hfSym_supp i)
      (hfSym_bd i).1 (hfSym_bd i).2
    have hΦ' (l i : Fin 3) := (hCvΦ l i j).2 hR₀ hR₁ hBΦ (ΦSym l i) (hΦSym_supp l i)
      (hΦSym_bd l i).1 (hΦSym_bd l i).2
    have hD := (hCvD j).2 hR₀ hR₁ hBd dSym hdSym_supp hdSym_bd.1 hdSym_bd.2
    obtain ⟨J1, hJ1⟩ := holderData_fin3_sum hF
    obtain ⟨J2, hJ2⟩ := holderData_fin3_sum2 hΦ'
    obtain ⟨J3, hJ3⟩ := hD
    let hSumAll := closedPatchJetsAdd (closedPatchJetsAdd J1 J2) J3
    let hbSumAll : HolderBudget hSumAll β _ :=
      holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJ1 hJ2) hJ3
    refine ⟨closedPatchJetsCompCLM (Complex.reCLM.smulRight (basisVec j)) hSumAll,
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM
        (Complex.reCLM.smulRight (basisVec j)) hbSumAll) ?_⟩
    have hSumB : 0 ≤ (∑ i : Fin 3, CvF i j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f) +
        (∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) +
        CvD j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d :=
      add_nonneg (add_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hCvF i j).1 (by linarith)) hBf)
        (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (hCvΦ l i j).1 (by linarith)) hBΦ))
        (mul_nonneg (mul_nonneg (hCvD j).1 (by linarith)) hBd)
    refine (mul_le_of_le_one_left hSumB (norm_reCLM_smulRight_basisVec_le j)).trans_eq ?_
    simp_rw [← Finset.sum_mul]
  have hVelSum := holderData_fin3_sum hVelComp
  have hVelEq : (fun x => ∑ j : Fin 3, (Complex.reCLM.smulRight (basisVec j))
      (wholeSpaceVelocityC η fSym ΦSym dSym j x)) =
      wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd := rfl
  have hVelBd : HolderData (ball (0 : Cartesian) R₁)
      (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) (k + 2) β
      (max C_vel C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) := by
    rw [← hVelEq]
    obtain ⟨J, hJ⟩ := hVelSum
    refine ⟨J, holderBudget_mono hJ ?_⟩
    have hStep1 : (∑ j : Fin 3,
        (((∑ i : Fin 3, CvF i j) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f) +
         ((∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) *
            (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) +
          (CvD j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d))) ≤
        C_vel * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1 : (∑ j : Fin 3, ∑ i : Fin 3, CvF i j) ≤ C_vel := by
        dsimp only [C_vel]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hPhiNn : 0 ≤ ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
            Finset.sum_nonneg fun i _ => (hCvΦ l i j).1
        have hDNn : 0 ≤ ∑ j : Fin 3, CvD j := Finset.sum_nonneg fun j _ => (hCvD j).1
        linarith
      have h2 : (∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) ≤ C_vel := by
        dsimp only [C_vel]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hFNn : 0 ≤ ∑ j : Fin 3, ∑ i : Fin 3, CvF i j :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hCvF i j).1
        have hDNn : 0 ≤ ∑ j : Fin 3, CvD j := Finset.sum_nonneg fun j _ => (hCvD j).1
        linarith
      have h3 : (∑ j : Fin 3, CvD j) ≤ C_vel := by
        dsimp only [C_vel]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hFNn : 0 ≤ ∑ j : Fin 3, ∑ i : Fin 3, CvF i j :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hCvF i j).1
        have hPhiNn : 0 ≤ ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
            Finset.sum_nonneg fun i _ => (hCvΦ l i j).1
        linarith
      have hV0 : 0 ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by linarith
      have hA1 : (∑ j : Fin 3, ∑ i : Fin 3, CvF i j) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f ≤
          C_vel * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f := by gcongr
      have hA2 : (∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) *
          (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ ≤
          C_vel * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ := by gcongr
      have hA3 : (∑ j : Fin 3, CvD j) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d ≤
          C_vel * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d := by gcongr
      linarith
    exact hStep1.trans (by
      have hNonneg : 0 ≤ (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d) := by
        positivity
      rw [mul_assoc C_vel, mul_assoc (max C_vel C_pre)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hNonneg)
  have hPreBd : HolderData (ball (0 : Cartesian) R₁)
      (wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) (k + 1) β
      (max C_vel C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) := by
    have hPF (i : Fin 3) : HolderData (ball (0 : Cartesian) R₁)
        (fun x => (fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) x).re) (k + 1) β
        (CpF i * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f) := by
      obtain ⟨J, hJ⟩ := (hCpF i).2 hR₀ hR₁ hBf (fSym i) (hfSym_supp i)
        (hfSym_bd i).1 (hfSym_bd i).2
      exact ⟨closedPatchJetsCompCLM Complex.reCLM J,
        holderBudget_mono (holderBudget_closedPatchJetsCompCLM Complex.reCLM hJ)
          (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (hCpF i).1 (by linarith)) hBf)
            norm_reCLM_le)⟩
    have hPΦ (l i : Fin 3) : HolderData (ball (0 : Cartesian) R₁)
        (fun x => (fullBlock (fun ξ => pressureFlux ξ (basisFlux l i)) (ΦSym l i) x).re) (k + 1) β
        (CpΦ l i * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) := by
      obtain ⟨J, hJ⟩ := (hCpΦ l i).2 hR₀ hR₁ hBΦ (ΦSym l i) (hΦSym_supp l i)
        (hΦSym_bd l i).1 (hΦSym_bd l i).2
      exact ⟨closedPatchJetsCompCLM Complex.reCLM J,
        holderBudget_mono (holderBudget_closedPatchJetsCompCLM Complex.reCLM hJ)
          (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (hCpΦ l i).1 (by linarith)) hBΦ)
            norm_reCLM_le)⟩
    have hPD : HolderData (ball (0 : Cartesian) R₁) (fun x => 2 * η * d x) (k + 1) β
        (2 * η * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d) := by
      obtain ⟨M, H, hM0, hH0, hSum, hJet, hInc⟩ :=
        global_holderBound_of_tsupport_ball hR₀ hβ.le (hd_cd.of_le (by simp)) hd_ball hd_hold
      have hdR₁ : HolderData (ball (0 : Cartesian) R₁) d (k + 1) β B_d :=
        ⟨closedPatchJetsOfGlobal (R := R₁) (k + 1) (hd_cd.of_le (by simp)),
          holderBudget_closedPatchJetsOfGlobal (k + 1) (hd_cd.of_le (by simp)) hM0 hH0 hSum hJet hInc⟩
      obtain ⟨J, hJ⟩ := hdR₁
      let L : ℝ →L[ℝ] ℝ := (2 * η) • ContinuousLinearMap.id ℝ ℝ
      have hL_norm : ‖L‖ ≤ 2 * η :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun r => by
          simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
            Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 2 * η)]
          rfl
      refine ⟨closedPatchJetsCompCLM L J,
        holderBudget_mono (holderBudget_closedPatchJetsCompCLM L hJ) ?_⟩
      have h1 : ‖L‖ * B_d ≤ 2 * η * B_d := mul_le_mul_of_nonneg_right hL_norm hBd
      have h2 : 2 * η * B_d ≤ 2 * η * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d :=
        (by ring : 2 * η * B_d = 2 * η * 1 * B_d).trans_le (by gcongr)
      exact h1.trans h2
    obtain ⟨J1, hJ1⟩ := holderData_fin3_sum hPF
    obtain ⟨J2, hJ2⟩ := holderData_fin3_sum2 hPΦ
    obtain ⟨J3, hJ3⟩ := hPD
    have hPreEq : (fun x : Cartesian =>
        ((∑ i : Fin 3, (fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) x).re) +
          (∑ l : Fin 3, ∑ i : Fin 3,
            (fullBlock (fun ξ => pressureFlux ξ (basisFlux l i)) (ΦSym l i) x).re)) +
          2 * η * d x) =
        wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd := by
      ext x
      simp only [wholeSpacePressure, wholeSpacePressureC, Complex.add_re, Complex.re_sum,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
        toSymbolReal_apply]
      ring
    rw [← hPreEq]
    refine ⟨closedPatchJetsAdd (closedPatchJetsAdd J1 J2) J3,
      holderBudget_mono (holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJ1 hJ2) hJ3) ?_⟩
    simp_rw [← Finset.sum_mul]
    have hStep : ((∑ i : Fin 3, CpF i) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f +
          (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) *
            (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) +
          2 * η * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d ≤
        C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d) := by
      have h1 : (∑ i : Fin 3, CpF i) ≤ C_pre := by
        have hPhiNn : 0 ≤ ∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i :=
          Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => (hCpΦ l i).1
        dsimp [C_pre]; linarith
      have h2 : (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) ≤ C_pre := by
        have hFNn : 0 ≤ ∑ i : Fin 3, CpF i := Finset.sum_nonneg fun i _ => (hCpF i).1
        dsimp [C_pre]; linarith
      have h3 : 2 * η ≤ C_pre := by
        have hFNn : 0 ≤ ∑ i : Fin 3, CpF i := Finset.sum_nonneg fun i _ => (hCpF i).1
        have hPhiNn : 0 ≤ ∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i :=
          Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => (hCpΦ l i).1
        dsimp [C_pre]; linarith
      have hV0 : 0 ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by linarith
      have hA1 : (∑ i : Fin 3, CpF i) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f ≤
          C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f := by gcongr
      have hA2 : (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) *
          (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ ≤
          C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ := by gcongr
      have hA3 : 2 * η * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d ≤
          C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d := by gcongr
      linarith
    exact hStep.trans (by
      have hNonneg : 0 ≤ (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d) := by
        positivity
      rw [mul_assoc C_pre, mul_assoc (max C_vel C_pre)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hNonneg)
  exact ⟨hVelBd, hPreBd⟩

/-- `C^{1,β} × C^{0,β}` Schauder estimate on `ball 0 R₁` for the explicit whole-space
Stokes solution `(v_vol, π_vol)` when `f` is bounded (`L^∞`), and `Φ, d` lie in `C^{0,β}`. -/
theorem wholeSpace_holder_zero {η : ℝ} (hη : 0 < η) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R₀ R₁ B_f B_Φ B_d : ℝ},
      0 < R₀ → 0 < R₁ → 0 ≤ B_f → 0 ≤ B_Φ → 0 ≤ B_d →
      ∀ (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
        (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f)
        (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ ∞ Φ)
        (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ ∞ d),
        tsupport f ⊆ ball (0 : Cartesian) R₀ →
        tsupport Φ ⊆ ball (0 : Cartesian) R₀ →
        tsupport d ⊆ ball (0 : Cartesian) R₀ →
        (∀ x, ‖f x‖ ≤ B_f) →
        HolderData (ball (0 : Cartesian) R₀) Φ 0 β B_Φ →
        HolderData (ball (0 : Cartesian) R₀) d 0 β B_d →
        HolderData (ball (0 : Cartesian) R₁)
          (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) 1 β
          (C * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) ∧
        HolderData (ball (0 : Cartesian) R₁)
          (wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) 0 β
          (C * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) := by
  let CvF (i j : Fin 3) := Classical.choose (fullBlock_holder_of_bounded
    (contDiffAt_velocityForce η hη i j) (hom_velocityForce η i j) (by norm_num) 1 (by norm_num) hβ hβ₁)
  have hCvF (i j : Fin 3) := Classical.choose_spec (fullBlock_holder_of_bounded
    (contDiffAt_velocityForce η hη i j) (hom_velocityForce η i j) (by norm_num) 1 (by norm_num) hβ hβ₁)
  let CvΦ (l i j : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_velocityFlux η hη l i j) (hom_velocityFlux η l i j) (by norm_num) 0 1 (by norm_num) hβ hβ₁)
  have hCvΦ (l i j : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_velocityFlux η hη l i j) (hom_velocityFlux η l i j) (by norm_num) 0 1 (by norm_num) hβ hβ₁)
  let CvD (j : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_velocityDivergence j) (hom_velocityDivergence j) (by norm_num) 0 1 (by norm_num) hβ hβ₁)
  have hCvD (j : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_velocityDivergence j) (hom_velocityDivergence j) (by norm_num) 0 1 (by norm_num) hβ hβ₁)
  let CpF (i : Fin 3) := Classical.choose (fullBlock_holder_of_bounded
    (contDiffAt_pressureForce i) (hom_pressureForce i) (by norm_num) 0 (by norm_num) hβ hβ₁)
  have hCpF (i : Fin 3) := Classical.choose_spec (fullBlock_holder_of_bounded
    (contDiffAt_pressureForce i) (hom_pressureForce i) (by norm_num) 0 (by norm_num) hβ hβ₁)
  let CpΦ (l i : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_pressureFlux l i) (hom_pressureFlux l i) (by norm_num) 0 0 (by norm_num) hβ hβ₁)
  have hCpΦ (l i : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_pressureFlux l i) (hom_pressureFlux l i) (by norm_num) 0 0 (by norm_num) hβ hβ₁)
  let C_vel : ℝ :=
    ∑ j : Fin 3, ((∑ i : Fin 3, CvF i j) + (∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) + CvD j)
  let C_pre : ℝ := (∑ i : Fin 3, CpF i) + (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) + 2 * η
  have hCpre_nn : 0 ≤ C_pre := by
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => (hCpF i).1)
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => (hCpΦ l i).1)) (by linarith)
  refine ⟨max C_vel C_pre, hCpre_nn.trans (le_max_right _ _), ?_⟩
  intro R₀ R₁ B_f B_Φ B_d hR₀ hR₁ hBf hBΦ hBd f Φ d hf_supp hf_cd hΦ_supp hΦ_cd
    hd_supp hd_cd hf_ball hΦ_ball hd_ball hf_bd hΦ_hold hd_hold
  have hV_vol : (1 : ℝ) ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by
    linarith [measureReal_nonneg (s := ball (0 : Cartesian) R₀) (μ := volume)]
  let fSym := fSymFun hf_supp hf_cd
  let ΦSym := ΦSymFun hΦ_supp hΦ_cd
  let dSym := toSymbolReal hd_supp hd_cd
  have hfSym_supp (i : Fin 3) : tsupport (fSym i : Space → ℂ) ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun x hx => ?_) hf_ball
    intro hx0; apply hx
    change Complex.ofReal (coordProjCLM i (f x)) = 0
    rw [hx0, map_zero, Complex.ofReal_zero]
  have hfSym_bd (i : Fin 3) (y : Cartesian) : ‖fSym i y‖ ≤ B_f := by
    simp only [fSym, fSymFun, toSymbolReal_apply, Complex.norm_real,
      Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (f y) i).trans (hf_bd y)
  have hΦSym_supp (l i : Fin 3) : tsupport (ΦSym l i : Space → ℂ) ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun x hx => ?_) hΦ_ball
    intro hx0; apply hx
    change Complex.ofReal (tensorEntryCLM l i (Φ x)) = 0
    rw [hx0, map_zero, Complex.ofReal_zero]
  have hΦ_comp (l i : Fin 3) : HolderData (ball (0 : Cartesian) R₀) (fun x => Φ x (basisVec i) l) 0 β B_Φ := by
    obtain ⟨J, hJ⟩ := hΦ_hold
    exact ⟨closedPatchJetsCompCLM (tensorEntryCLM l i) J,
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM (tensorEntryCLM l i) hJ)
        (mul_le_of_le_one_left hBΦ (norm_tensorEntryCLM_le l i))⟩
  have hΦSym_bd (l i : Fin 3) := (component_global_holder_of_holderData hR₀ hβ.le
    (by simpa only [tensorEntryCLM_apply] using hΦ_supp.comp_left (map_zero (tensorEntryCLM l i)))
    ((tensorEntryCLM l i).contDiff.comp hΦ_cd) (hΦ_comp l i)).2 (hΦSym_supp l i)
  have hdSym_supp : tsupport (dSym : Space → ℂ) ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun x hx => ?_) hd_ball
    intro hx0; apply hx
    change Complex.ofReal (d x) = 0
    rw [hx0, Complex.ofReal_zero]
  have hdSym_bd := (component_global_holder_of_holderData hR₀ hβ.le hd_supp hd_cd hd_hold).2 hdSym_supp
  have hVelComp (j : Fin 3) :
      HolderData (ball (0 : Cartesian) R₁)
        (fun x => (Complex.reCLM.smulRight (basisVec j))
          (wholeSpaceVelocityC η fSym ΦSym dSym j x)) 1 β
        (((∑ i : Fin 3, CvF i j) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f) +
          ((∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) *
            (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) +
          (CvD j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d)) := by
    have hF (i : Fin 3) := (hCvF i j).2 hR₀ hR₁ hBf (fSym i) (hfSym_supp i) (hfSym_bd i)
    have hΦ' (l i : Fin 3) := (hCvΦ l i j).2 hR₀ hR₁ hBΦ (ΦSym l i) (hΦSym_supp l i)
      (hΦSym_bd l i).1 (hΦSym_bd l i).2
    have hD := (hCvD j).2 hR₀ hR₁ hBd dSym hdSym_supp hdSym_bd.1 hdSym_bd.2
    obtain ⟨J1, hJ1⟩ := holderData_fin3_sum hF
    obtain ⟨J2, hJ2⟩ := holderData_fin3_sum2 hΦ'
    obtain ⟨J3, hJ3⟩ := hD
    let hSumAll := closedPatchJetsAdd (closedPatchJetsAdd J1 J2) J3
    let hbSumAll : HolderBudget hSumAll β _ :=
      holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJ1 hJ2) hJ3
    refine ⟨closedPatchJetsCompCLM (Complex.reCLM.smulRight (basisVec j)) hSumAll,
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM
        (Complex.reCLM.smulRight (basisVec j)) hbSumAll) ?_⟩
    have hSumB : 0 ≤ (∑ i : Fin 3, CvF i j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f) +
        (∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) +
        CvD j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d :=
      add_nonneg (add_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hCvF i j).1 (by linarith)) hBf)
        (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (hCvΦ l i j).1 (by linarith)) hBΦ))
        (mul_nonneg (mul_nonneg (hCvD j).1 (by linarith)) hBd)
    refine (mul_le_of_le_one_left hSumB (norm_reCLM_smulRight_basisVec_le j)).trans_eq ?_
    simp_rw [← Finset.sum_mul]
  have hVelSum := holderData_fin3_sum hVelComp
  have hVelEq : (fun x => ∑ j : Fin 3, (Complex.reCLM.smulRight (basisVec j))
      (wholeSpaceVelocityC η fSym ΦSym dSym j x)) =
      wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd := rfl
  have hVelBd : HolderData (ball (0 : Cartesian) R₁)
      (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) 1 β
      (max C_vel C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) := by
    rw [← hVelEq]
    obtain ⟨J, hJ⟩ := hVelSum
    refine ⟨J, holderBudget_mono hJ ?_⟩
    have hStep1 : (∑ j : Fin 3,
        (((∑ i : Fin 3, CvF i j) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f) +
         ((∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) *
            (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) +
          (CvD j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d))) ≤
        C_vel * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1 : (∑ j : Fin 3, ∑ i : Fin 3, CvF i j) ≤ C_vel := by
        dsimp only [C_vel]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hPhiNn : 0 ≤ ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
            Finset.sum_nonneg fun i _ => (hCvΦ l i j).1
        have hDNn : 0 ≤ ∑ j : Fin 3, CvD j := Finset.sum_nonneg fun j _ => (hCvD j).1
        linarith
      have h2 : (∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) ≤ C_vel := by
        dsimp only [C_vel]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hFNn : 0 ≤ ∑ j : Fin 3, ∑ i : Fin 3, CvF i j :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hCvF i j).1
        have hDNn : 0 ≤ ∑ j : Fin 3, CvD j := Finset.sum_nonneg fun j _ => (hCvD j).1
        linarith
      have h3 : (∑ j : Fin 3, CvD j) ≤ C_vel := by
        dsimp only [C_vel]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hFNn : 0 ≤ ∑ j : Fin 3, ∑ i : Fin 3, CvF i j :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hCvF i j).1
        have hPhiNn : 0 ≤ ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
            Finset.sum_nonneg fun i _ => (hCvΦ l i j).1
        linarith
      have hA1 : (∑ j : Fin 3, ∑ i : Fin 3, CvF i j) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f ≤
          C_vel * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f := by
        have hV0 : 0 ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by linarith
        gcongr
      have hA2 : (∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) *
          (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ ≤
          C_vel * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ := by
        have hV0 : 0 ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by linarith
        gcongr
      have hA3 : (∑ j : Fin 3, CvD j) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d ≤
          C_vel * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d := by
        have hV0 : 0 ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by linarith
        gcongr
      linarith
    exact hStep1.trans (by
      have hNonneg : 0 ≤ (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d) := by
        positivity
      rw [mul_assoc C_vel, mul_assoc (max C_vel C_pre)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hNonneg)
  have hPreBd : HolderData (ball (0 : Cartesian) R₁)
      (wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) 0 β
      (max C_vel C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) := by
    have hPF (i : Fin 3) : HolderData (ball (0 : Cartesian) R₁)
        (fun x => (fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) x).re) 0 β
        (CpF i * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f) := by
      obtain ⟨J, hJ⟩ := (hCpF i).2 hR₀ hR₁ hBf (fSym i) (hfSym_supp i) (hfSym_bd i)
      exact ⟨closedPatchJetsCompCLM Complex.reCLM J,
        holderBudget_mono (holderBudget_closedPatchJetsCompCLM Complex.reCLM hJ)
          (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (hCpF i).1 (by linarith)) hBf)
            norm_reCLM_le)⟩
    have hPΦ (l i : Fin 3) : HolderData (ball (0 : Cartesian) R₁)
        (fun x => (fullBlock (fun ξ => pressureFlux ξ (basisFlux l i)) (ΦSym l i) x).re) 0 β
        (CpΦ l i * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) := by
      obtain ⟨J, hJ⟩ := (hCpΦ l i).2 hR₀ hR₁ hBΦ (ΦSym l i) (hΦSym_supp l i)
        (hΦSym_bd l i).1 (hΦSym_bd l i).2
      exact ⟨closedPatchJetsCompCLM Complex.reCLM J,
        holderBudget_mono (holderBudget_closedPatchJetsCompCLM Complex.reCLM hJ)
          (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (hCpΦ l i).1 (by linarith)) hBΦ)
            norm_reCLM_le)⟩
    have hPD : HolderData (ball (0 : Cartesian) R₁) (fun x => 2 * η * d x) 0 β
        (2 * η * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d) := by
      obtain ⟨M, H, hM0, hH0, hSum, hJet, hInc⟩ :=
        global_holderBound_of_tsupport_ball hR₀ hβ.le (hd_cd.of_le (by simp)) hd_ball hd_hold
      have hdR₁ : HolderData (ball (0 : Cartesian) R₁) d 0 β B_d :=
        ⟨closedPatchJetsOfGlobal (R := R₁) 0 (hd_cd.of_le (by simp)),
          holderBudget_closedPatchJetsOfGlobal 0 (hd_cd.of_le (by simp)) hM0 hH0 hSum hJet hInc⟩
      obtain ⟨J, hJ⟩ := hdR₁
      let L : ℝ →L[ℝ] ℝ := (2 * η) • ContinuousLinearMap.id ℝ ℝ
      have hL_norm : ‖L‖ ≤ 2 * η :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun r => by
          simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
            Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 2 * η)]
          rfl
      refine ⟨closedPatchJetsCompCLM L J,
        holderBudget_mono (holderBudget_closedPatchJetsCompCLM L hJ) ?_⟩
      have h1 : ‖L‖ * B_d ≤ 2 * η * B_d := mul_le_mul_of_nonneg_right hL_norm hBd
      have h2 : 2 * η * B_d ≤ 2 * η * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d :=
        (by ring : 2 * η * B_d = 2 * η * 1 * B_d).trans_le (by gcongr)
      exact h1.trans h2
    obtain ⟨J1, hJ1⟩ := holderData_fin3_sum hPF
    obtain ⟨J2, hJ2⟩ := holderData_fin3_sum2 hPΦ
    obtain ⟨J3, hJ3⟩ := hPD
    have hPreEq : (fun x : Cartesian =>
        ((∑ i : Fin 3, (fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) x).re) +
          (∑ l : Fin 3, ∑ i : Fin 3,
            (fullBlock (fun ξ => pressureFlux ξ (basisFlux l i)) (ΦSym l i) x).re)) +
          2 * η * d x) =
        wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd := by
      ext x
      simp only [wholeSpacePressure, wholeSpacePressureC, Complex.add_re, Complex.re_sum,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
        toSymbolReal_apply]
      ring
    rw [← hPreEq]
    refine ⟨closedPatchJetsAdd (closedPatchJetsAdd J1 J2) J3,
      holderBudget_mono (holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJ1 hJ2) hJ3) ?_⟩
    simp_rw [← Finset.sum_mul]
    have hStep : ((∑ i : Fin 3, CpF i) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f +
          (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) *
            (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) +
          2 * η * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d ≤
        C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d) := by
      have h1 : (∑ i : Fin 3, CpF i) ≤ C_pre := by
        have hPhiNn : 0 ≤ ∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i :=
          Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => (hCpΦ l i).1
        dsimp [C_pre]; linarith
      have h2 : (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) ≤ C_pre := by
        have hFNn : 0 ≤ ∑ i : Fin 3, CpF i := Finset.sum_nonneg fun i _ => (hCpF i).1
        dsimp [C_pre]; linarith
      have h3 : 2 * η ≤ C_pre := by
        have hFNn : 0 ≤ ∑ i : Fin 3, CpF i := Finset.sum_nonneg fun i _ => (hCpF i).1
        have hPhiNn : 0 ≤ ∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i :=
          Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => (hCpΦ l i).1
        dsimp [C_pre]; linarith
      have hV0 : 0 ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by linarith
      have hA1 : (∑ i : Fin 3, CpF i) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f ≤
          C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f := by gcongr
      have hA2 : (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) *
          (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ ≤
          C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ := by gcongr
      have hA3 : 2 * η * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d ≤
          C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d := by gcongr
      linarith
    exact hStep.trans (by
      have hNonneg : 0 ≤ (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d) := by
        positivity
      rw [mul_assoc C_pre, mul_assoc (max C_vel C_pre)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hNonneg)
  exact ⟨hVelBd, hPreBd⟩

/-- `C^{k+1,β} × C^{k,β}` Schauder estimate on `ball 0 R₁` for the explicit whole-space
Stokes solution `(v_vol, π_vol)` when `f, Φ, d` lie in `C^{k,β}`. -/
theorem wholeSpace_holder_succ {η : ℝ} (hη : 0 < η) (k : ℕ)
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R₀ R₁ B_f B_Φ B_d : ℝ},
      0 < R₀ → 0 < R₁ → 0 ≤ B_f → 0 ≤ B_Φ → 0 ≤ B_d →
      ∀ (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
        (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f)
        (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ ∞ Φ)
        (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ ∞ d),
        tsupport f ⊆ ball (0 : Cartesian) R₀ →
        tsupport Φ ⊆ ball (0 : Cartesian) R₀ →
        tsupport d ⊆ ball (0 : Cartesian) R₀ →
        HolderData (ball (0 : Cartesian) R₀) f k β B_f →
        HolderData (ball (0 : Cartesian) R₀) Φ k β B_Φ →
        HolderData (ball (0 : Cartesian) R₀) d k β B_d →
        HolderData (ball (0 : Cartesian) R₁)
          (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) (k + 1) β
          (C * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) ∧
        HolderData (ball (0 : Cartesian) R₁)
          (wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) k β
          (C * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) := by
  let CvF (i j : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_velocityForce η hη i j) (hom_velocityForce η i j) (by norm_num)
    k (k + 1) (by omega) hβ hβ₁)
  have hCvF (i j : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_velocityForce η hη i j) (hom_velocityForce η i j) (by norm_num)
    k (k + 1) (by omega) hβ hβ₁)
  let CvΦ (l i j : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_velocityFlux η hη l i j) (hom_velocityFlux η l i j) (by norm_num)
    k (k + 1) (by omega) hβ hβ₁)
  have hCvΦ (l i j : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_velocityFlux η hη l i j) (hom_velocityFlux η l i j) (by norm_num)
    k (k + 1) (by omega) hβ hβ₁)
  let CvD (j : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_velocityDivergence j) (hom_velocityDivergence j) (by norm_num)
    k (k + 1) (by omega) hβ hβ₁)
  have hCvD (j : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_velocityDivergence j) (hom_velocityDivergence j) (by norm_num)
    k (k + 1) (by omega) hβ hβ₁)
  let CpF (i : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_pressureForce i) (hom_pressureForce i) (by norm_num)
    k k (by omega) hβ hβ₁)
  have hCpF (i : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_pressureForce i) (hom_pressureForce i) (by norm_num)
    k k (by omega) hβ hβ₁)
  let CpΦ (l i : Fin 3) := Classical.choose (fullBlock_holder_of_holder
    (contDiffAt_pressureFlux l i) (hom_pressureFlux l i) (by norm_num)
    k k (by omega) hβ hβ₁)
  have hCpΦ (l i : Fin 3) := Classical.choose_spec (fullBlock_holder_of_holder
    (contDiffAt_pressureFlux l i) (hom_pressureFlux l i) (by norm_num)
    k k (by omega) hβ hβ₁)
  let C_vel : ℝ :=
    ∑ j : Fin 3, ((∑ i : Fin 3, CvF i j) + (∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) + CvD j)
  let C_pre : ℝ := (∑ i : Fin 3, CpF i) + (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) + 2 * η
  have hCpre_nn : 0 ≤ C_pre := by
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => (hCpF i).1)
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => (hCpΦ l i).1)) (by linarith)
  refine ⟨max C_vel C_pre, hCpre_nn.trans (le_max_right _ _), ?_⟩
  intro R₀ R₁ B_f B_Φ B_d hR₀ hR₁ hBf hBΦ hBd f Φ d hf_supp hf_cd hΦ_supp hΦ_cd
    hd_supp hd_cd hf_ball hΦ_ball hd_ball hf_hold hΦ_hold hd_hold
  have hV_vol : (1 : ℝ) ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by
    linarith [measureReal_nonneg (s := ball (0 : Cartesian) R₀) (μ := volume)]
  let fSym := fSymFun hf_supp hf_cd
  let ΦSym := ΦSymFun hΦ_supp hΦ_cd
  let dSym := toSymbolReal hd_supp hd_cd
  have hfSym_supp (i : Fin 3) : tsupport (fSym i : Space → ℂ) ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun x hx => ?_) hf_ball
    intro hx0; apply hx
    change Complex.ofReal (coordProjCLM i (f x)) = 0
    rw [hx0, map_zero, Complex.ofReal_zero]
  have hf_comp (i : Fin 3) : HolderData (ball (0 : Cartesian) R₀) (fun x => f x i) k β B_f := by
    obtain ⟨J, hJ⟩ := hf_hold
    exact ⟨closedPatchJetsCompCLM (coordProjCLM i) J,
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM (coordProjCLM i) hJ)
        (mul_le_of_le_one_left hBf (norm_coordProjCLM_le i))⟩
  have hfSym_bd (i : Fin 3) := (component_global_holder_of_holderData hR₀ hβ.le
    (by simpa only [coordProjCLM_apply] using hf_supp.comp_left (map_zero (coordProjCLM i)))
    ((coordProjCLM i).contDiff.comp hf_cd) (hf_comp i)).2 (hfSym_supp i)
  have hΦSym_supp (l i : Fin 3) : tsupport (ΦSym l i : Space → ℂ) ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun x hx => ?_) hΦ_ball
    intro hx0; apply hx
    change Complex.ofReal (tensorEntryCLM l i (Φ x)) = 0
    rw [hx0, map_zero, Complex.ofReal_zero]
  have hΦ_comp (l i : Fin 3) : HolderData (ball (0 : Cartesian) R₀) (fun x => Φ x (basisVec i) l) k β B_Φ := by
    obtain ⟨J, hJ⟩ := hΦ_hold
    exact ⟨closedPatchJetsCompCLM (tensorEntryCLM l i) J,
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM (tensorEntryCLM l i) hJ)
        (mul_le_of_le_one_left hBΦ (norm_tensorEntryCLM_le l i))⟩
  have hΦSym_bd (l i : Fin 3) := (component_global_holder_of_holderData hR₀ hβ.le
    (by simpa only [tensorEntryCLM_apply] using hΦ_supp.comp_left (map_zero (tensorEntryCLM l i)))
    ((tensorEntryCLM l i).contDiff.comp hΦ_cd) (hΦ_comp l i)).2 (hΦSym_supp l i)
  have hdSym_supp : tsupport (dSym : Space → ℂ) ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun x hx => ?_) hd_ball
    intro hx0; apply hx
    change Complex.ofReal (d x) = 0
    rw [hx0, Complex.ofReal_zero]
  have hdSym_bd := (component_global_holder_of_holderData hR₀ hβ.le hd_supp hd_cd hd_hold).2 hdSym_supp
  have hVelComp (j : Fin 3) :
      HolderData (ball (0 : Cartesian) R₁)
        (fun x => (Complex.reCLM.smulRight (basisVec j))
          (wholeSpaceVelocityC η fSym ΦSym dSym j x)) (k + 1) β
        (((∑ i : Fin 3, CvF i j) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f) +
          ((∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) *
            (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) +
          (CvD j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d)) := by
    have hF (i : Fin 3) := (hCvF i j).2 hR₀ hR₁ hBf (fSym i) (hfSym_supp i)
      (hfSym_bd i).1 (hfSym_bd i).2
    have hΦ' (l i : Fin 3) := (hCvΦ l i j).2 hR₀ hR₁ hBΦ (ΦSym l i) (hΦSym_supp l i)
      (hΦSym_bd l i).1 (hΦSym_bd l i).2
    have hD := (hCvD j).2 hR₀ hR₁ hBd dSym hdSym_supp hdSym_bd.1 hdSym_bd.2
    obtain ⟨J1, hJ1⟩ := holderData_fin3_sum hF
    obtain ⟨J2, hJ2⟩ := holderData_fin3_sum2 hΦ'
    obtain ⟨J3, hJ3⟩ := hD
    let hSumAll := closedPatchJetsAdd (closedPatchJetsAdd J1 J2) J3
    let hbSumAll : HolderBudget hSumAll β _ :=
      holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJ1 hJ2) hJ3
    refine ⟨closedPatchJetsCompCLM (Complex.reCLM.smulRight (basisVec j)) hSumAll,
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM
        (Complex.reCLM.smulRight (basisVec j)) hbSumAll) ?_⟩
    have hSumB : 0 ≤ (∑ i : Fin 3, CvF i j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f) +
        (∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) +
        CvD j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d :=
      add_nonneg (add_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hCvF i j).1 (by linarith)) hBf)
        (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (hCvΦ l i j).1 (by linarith)) hBΦ))
        (mul_nonneg (mul_nonneg (hCvD j).1 (by linarith)) hBd)
    refine (mul_le_of_le_one_left hSumB (norm_reCLM_smulRight_basisVec_le j)).trans_eq ?_
    simp_rw [← Finset.sum_mul]
  have hVelSum := holderData_fin3_sum hVelComp
  have hVelEq : (fun x => ∑ j : Fin 3, (Complex.reCLM.smulRight (basisVec j))
      (wholeSpaceVelocityC η fSym ΦSym dSym j x)) =
      wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd := rfl
  have hVelBd : HolderData (ball (0 : Cartesian) R₁)
      (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) (k + 1) β
      (max C_vel C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) := by
    rw [← hVelEq]
    obtain ⟨J, hJ⟩ := hVelSum
    refine ⟨J, holderBudget_mono hJ ?_⟩
    have hStep1 : (∑ j : Fin 3,
        (((∑ i : Fin 3, CvF i j) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f) +
         ((∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) *
            (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) +
          (CvD j * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d))) ≤
        C_vel * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1 : (∑ j : Fin 3, ∑ i : Fin 3, CvF i j) ≤ C_vel := by
        dsimp only [C_vel]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hPhiNn : 0 ≤ ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
            Finset.sum_nonneg fun i _ => (hCvΦ l i j).1
        have hDNn : 0 ≤ ∑ j : Fin 3, CvD j := Finset.sum_nonneg fun j _ => (hCvD j).1
        linarith
      have h2 : (∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) ≤ C_vel := by
        dsimp only [C_vel]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hFNn : 0 ≤ ∑ j : Fin 3, ∑ i : Fin 3, CvF i j :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hCvF i j).1
        have hDNn : 0 ≤ ∑ j : Fin 3, CvD j := Finset.sum_nonneg fun j _ => (hCvD j).1
        linarith
      have h3 : (∑ j : Fin 3, CvD j) ≤ C_vel := by
        dsimp only [C_vel]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hFNn : 0 ≤ ∑ j : Fin 3, ∑ i : Fin 3, CvF i j :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hCvF i j).1
        have hPhiNn : 0 ≤ ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
            Finset.sum_nonneg fun i _ => (hCvΦ l i j).1
        linarith
      have hA1 : (∑ j : Fin 3, ∑ i : Fin 3, CvF i j) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f ≤
          C_vel * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f := by
        have hV0 : 0 ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by linarith
        gcongr
      have hA2 : (∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) *
          (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ ≤
          C_vel * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ := by
        have hV0 : 0 ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by linarith
        gcongr
      have hA3 : (∑ j : Fin 3, CvD j) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d ≤
          C_vel * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d := by
        have hV0 : 0 ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by linarith
        gcongr
      linarith
    exact hStep1.trans (by
      have hNonneg : 0 ≤ (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d) := by
        positivity
      rw [mul_assoc C_vel, mul_assoc (max C_vel C_pre)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hNonneg)
  have hPreBd : HolderData (ball (0 : Cartesian) R₁)
      (wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) k β
      (max C_vel C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) := by
    have hPF (i : Fin 3) : HolderData (ball (0 : Cartesian) R₁)
        (fun x => (fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) x).re) k β
        (CpF i * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f) := by
      obtain ⟨J, hJ⟩ := (hCpF i).2 hR₀ hR₁ hBf (fSym i) (hfSym_supp i)
        (hfSym_bd i).1 (hfSym_bd i).2
      exact ⟨closedPatchJetsCompCLM Complex.reCLM J,
        holderBudget_mono (holderBudget_closedPatchJetsCompCLM Complex.reCLM hJ)
          (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (hCpF i).1 (by linarith)) hBf)
            norm_reCLM_le)⟩
    have hPΦ (l i : Fin 3) : HolderData (ball (0 : Cartesian) R₁)
        (fun x => (fullBlock (fun ξ => pressureFlux ξ (basisFlux l i)) (ΦSym l i) x).re) k β
        (CpΦ l i * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) := by
      obtain ⟨J, hJ⟩ := (hCpΦ l i).2 hR₀ hR₁ hBΦ (ΦSym l i) (hΦSym_supp l i)
        (hΦSym_bd l i).1 (hΦSym_bd l i).2
      exact ⟨closedPatchJetsCompCLM Complex.reCLM J,
        holderBudget_mono (holderBudget_closedPatchJetsCompCLM Complex.reCLM hJ)
          (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (hCpΦ l i).1 (by linarith)) hBΦ)
            norm_reCLM_le)⟩
    have hPD : HolderData (ball (0 : Cartesian) R₁) (fun x => 2 * η * d x) k β
        (2 * η * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d) := by
      obtain ⟨M, H, hM0, hH0, hSum, hJet, hInc⟩ :=
        global_holderBound_of_tsupport_ball hR₀ hβ.le (hd_cd.of_le (by simp)) hd_ball hd_hold
      have hdR₁ : HolderData (ball (0 : Cartesian) R₁) d k β B_d :=
        ⟨closedPatchJetsOfGlobal (R := R₁) k (hd_cd.of_le (by simp)),
          holderBudget_closedPatchJetsOfGlobal k (hd_cd.of_le (by simp)) hM0 hH0 hSum hJet hInc⟩
      obtain ⟨J, hJ⟩ := hdR₁
      let L : ℝ →L[ℝ] ℝ := (2 * η) • ContinuousLinearMap.id ℝ ℝ
      have hL_norm : ‖L‖ ≤ 2 * η :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun r => by
          simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
            Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 2 * η)]
          rfl
      refine ⟨closedPatchJetsCompCLM L J,
        holderBudget_mono (holderBudget_closedPatchJetsCompCLM L hJ) ?_⟩
      have h1 : ‖L‖ * B_d ≤ 2 * η * B_d := mul_le_mul_of_nonneg_right hL_norm hBd
      have h2 : 2 * η * B_d ≤ 2 * η * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d :=
        (by ring : 2 * η * B_d = 2 * η * 1 * B_d).trans_le (by gcongr)
      exact h1.trans h2
    obtain ⟨J1, hJ1⟩ := holderData_fin3_sum hPF
    obtain ⟨J2, hJ2⟩ := holderData_fin3_sum2 hPΦ
    obtain ⟨J3, hJ3⟩ := hPD
    have hPreEq : (fun x : Cartesian =>
        ((∑ i : Fin 3, (fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) x).re) +
          (∑ l : Fin 3, ∑ i : Fin 3,
            (fullBlock (fun ξ => pressureFlux ξ (basisFlux l i)) (ΦSym l i) x).re)) +
          2 * η * d x) =
        wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd := by
      ext x
      simp only [wholeSpacePressure, wholeSpacePressureC, Complex.add_re, Complex.re_sum,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
        toSymbolReal_apply]
      ring
    rw [← hPreEq]
    refine ⟨closedPatchJetsAdd (closedPatchJetsAdd J1 J2) J3,
      holderBudget_mono (holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJ1 hJ2) hJ3) ?_⟩
    simp_rw [← Finset.sum_mul]
    have hStep : ((∑ i : Fin 3, CpF i) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f +
          (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) *
            (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ) +
          2 * η * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d ≤
        C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d) := by
      have h1 : (∑ i : Fin 3, CpF i) ≤ C_pre := by
        have hPhiNn : 0 ≤ ∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i :=
          Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => (hCpΦ l i).1
        dsimp [C_pre]; linarith
      have h2 : (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) ≤ C_pre := by
        have hFNn : 0 ≤ ∑ i : Fin 3, CpF i := Finset.sum_nonneg fun i _ => (hCpF i).1
        dsimp [C_pre]; linarith
      have h3 : 2 * η ≤ C_pre := by
        have hFNn : 0 ≤ ∑ i : Fin 3, CpF i := Finset.sum_nonneg fun i _ => (hCpF i).1
        have hPhiNn : 0 ≤ ∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i :=
          Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => (hCpΦ l i).1
        dsimp [C_pre]; linarith
      have hV0 : 0 ≤ 1 + volume.real (ball (0 : Cartesian) R₀) := by linarith
      have hA1 : (∑ i : Fin 3, CpF i) * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f ≤
          C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_f := by gcongr
      have hA2 : (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) *
          (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ ≤
          C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_Φ := by gcongr
      have hA3 : 2 * η * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d ≤
          C_pre * (1 + volume.real (ball (0 : Cartesian) R₀)) * B_d := by gcongr
      linarith
    exact hStep.trans (by
      have hNonneg : 0 ≤ (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d) := by
        positivity
      rw [mul_assoc C_pre, mul_assoc (max C_vel C_pre)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hNonneg)
  exact ⟨hVelBd, hPreBd⟩

/-- Whole-space `C^{1,β} × C^{0,β}` a priori Schauder estimate for any smooth, compactly
supported weak Stokes solution `(u, p)` on `ℝ³`. -/
theorem wholeSpace_schauder_zero_of_compactSupport {η : ℝ} (hη : 0 < η)
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R₀ R₁ B_f B_Φ B_d : ℝ},
      0 < R₀ → 0 < R₁ → 0 ≤ B_f → 0 ≤ B_Φ → 0 ≤ B_d →
      ∀ (u : Cartesian → Cartesian) (p : Cartesian → ℝ)
        (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ),
        HasCompactSupport u → ContDiff ℝ ∞ u →
        HasCompactSupport p → ContDiff ℝ ∞ p →
        HasCompactSupport f → ContDiff ℝ ∞ f →
        HasCompactSupport Φ → ContDiff ℝ ∞ Φ →
        HasCompactSupport d → ContDiff ℝ ∞ d →
        tsupport f ⊆ ball (0 : Cartesian) R₀ →
        tsupport Φ ⊆ ball (0 : Cartesian) R₀ →
        tsupport d ⊆ ball (0 : Cartesian) R₀ →
        (∀ x, ‖f x‖ ≤ B_f) →
        HolderData (ball (0 : Cartesian) R₀) Φ 0 β B_Φ →
        HolderData (ball (0 : Cartesian) R₀) d 0 β B_d →
        (∀ φ : Cartesian → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
          ∫ x : Cartesian, (∑ j : Fin 3, u x j * lineDeriv ℝ φ x (basisVec j)) =
            - ∫ x : Cartesian, d x * φ x) →
        (∀ ψ : Cartesian → Cartesian, HasCompactSupport ψ → ContDiff ℝ ∞ ψ →
          η * (∫ x : Cartesian, ∑ l : Fin 3, ∑ k : Fin 3,
            lineDeriv ℝ (fun y => u y l) x (basisVec k) *
              lineDeriv ℝ (fun y => ψ y l) x (basisVec k)) -
            ∫ x : Cartesian, p x * (∑ l : Fin 3, lineDeriv ℝ (fun y => ψ y l) x (basisVec l)) =
          ∫ x : Cartesian, (∑ l : Fin 3, f x l * ψ x l) -
            (∑ l : Fin 3, ∑ k : Fin 3, Φ x (basisVec k) l * lineDeriv ℝ (fun y => ψ y l) x (basisVec k)) -
            η * (∑ l : Fin 3, d x * lineDeriv ℝ (fun y => ψ y l) x (basisVec l))) →
        HolderData (ball (0 : Cartesian) R₁) u 1 β
          (C * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) ∧
        HolderData (ball (0 : Cartesian) R₁) p 0 β
          (C * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) := by
  obtain ⟨C, hC, hBd⟩ := wholeSpace_holder_zero hη hβ hβ₁
  refine ⟨C, hC, fun {R₀ R₁ B_f B_Φ B_d} hR₀ hR₁ hBf hBΦ hBd' u p f Φ d
      hu_s hu_c hp_s hp_c hf_s hf_c hΦ_s hΦ_c hd_s hd_c hf_b hΦ_b hd_b hfL hΦH hdH hWDiv hWMom => ?_⟩
  obtain ⟨huEq, hpEq⟩ := weak_stokes_implies_fourier hη u p f Φ d
    hu_s hu_c hp_s hp_c hf_s hf_c hΦ_s hΦ_c hd_s hd_c hWDiv hWMom
  subst huEq hpEq
  exact hBd hR₀ hR₁ hBf hBΦ hBd' f Φ d hf_s hf_c hΦ_s hΦ_c hd_s hd_c hf_b hΦ_b hd_b hfL hΦH hdH

/-- Whole-space `C^{k+1,β} × C^{k,β}` a priori Schauder estimate for any smooth, compactly
supported weak Stokes solution `(u, p)` on `ℝ³`. -/
theorem wholeSpace_schauder_of_compactSupport {η : ℝ} (hη : 0 < η) (k : ℕ)
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R₀ R₁ B_f B_Φ B_d : ℝ},
      0 < R₀ → 0 < R₁ → 0 ≤ B_f → 0 ≤ B_Φ → 0 ≤ B_d →
      ∀ (u : Cartesian → Cartesian) (p : Cartesian → ℝ)
        (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ),
        HasCompactSupport u → ContDiff ℝ ∞ u →
        HasCompactSupport p → ContDiff ℝ ∞ p →
        HasCompactSupport f → ContDiff ℝ ∞ f →
        HasCompactSupport Φ → ContDiff ℝ ∞ Φ →
        HasCompactSupport d → ContDiff ℝ ∞ d →
        tsupport f ⊆ ball (0 : Cartesian) R₀ →
        tsupport Φ ⊆ ball (0 : Cartesian) R₀ →
        tsupport d ⊆ ball (0 : Cartesian) R₀ →
        HolderData (ball (0 : Cartesian) R₀) f k β B_f →
        HolderData (ball (0 : Cartesian) R₀) Φ k β B_Φ →
        HolderData (ball (0 : Cartesian) R₀) d k β B_d →
        (∀ φ : Cartesian → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
          ∫ x : Cartesian, (∑ j : Fin 3, u x j * lineDeriv ℝ φ x (basisVec j)) =
            - ∫ x : Cartesian, d x * φ x) →
        (∀ ψ : Cartesian → Cartesian, HasCompactSupport ψ → ContDiff ℝ ∞ ψ →
          η * (∫ x : Cartesian, ∑ l : Fin 3, ∑ k : Fin 3,
            lineDeriv ℝ (fun y => u y l) x (basisVec k) *
              lineDeriv ℝ (fun y => ψ y l) x (basisVec k)) -
            ∫ x : Cartesian, p x * (∑ l : Fin 3, lineDeriv ℝ (fun y => ψ y l) x (basisVec l)) =
          ∫ x : Cartesian, (∑ l : Fin 3, f x l * ψ x l) -
            (∑ l : Fin 3, ∑ k : Fin 3, Φ x (basisVec k) l * lineDeriv ℝ (fun y => ψ y l) x (basisVec k)) -
            η * (∑ l : Fin 3, d x * lineDeriv ℝ (fun y => ψ y l) x (basisVec l))) →
        HolderData (ball (0 : Cartesian) R₁) u (k + 1) β
          (C * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) ∧
        HolderData (ball (0 : Cartesian) R₁) p k β
          (C * (1 + volume.real (ball (0 : Cartesian) R₀)) * (B_f + B_Φ + B_d)) := by
  obtain ⟨C, hC, hBd⟩ := wholeSpace_holder_succ hη k hβ hβ₁
  refine ⟨C, hC, fun {R₀ R₁ B_f B_Φ B_d} hR₀ hR₁ hBf hBΦ hBd' u p f Φ d
      hu_s hu_c hp_s hp_c hf_s hf_c hΦ_s hΦ_c hd_s hd_c hf_b hΦ_b hd_b hfH hΦH hdH hWDiv hWMom => ?_⟩
  obtain ⟨huEq, hpEq⟩ := weak_stokes_implies_fourier hη u p f Φ d
    hu_s hu_c hp_s hp_c hf_s hf_c hΦ_s hΦ_c hd_s hd_c hWDiv hWMom
  subst huEq hpEq
  exact hBd hR₀ hR₁ hBf hBΦ hBd' f Φ d hf_s hf_c hΦ_s hΦ_c hd_s hd_c hf_b hΦ_b hd_b hfH hΦH hdH

/-- Spatial far-field decay for the explicit whole-space Stokes solution `(v_vol, π_vol)`:
`‖v_vol x‖ ≤ C * vol(B_{R₀}) * B * ‖x‖⁻¹`,
`‖fderiv ℝ v_vol x‖ ≤ C * vol(B_{R₀}) * B * ‖x‖⁻²`,
`‖π_vol x‖ ≤ C * vol(B_{R₀}) * B * ‖x‖⁻²`
for `max 1 (2 * R₀) ≤ ‖x‖`. -/
theorem wholeSpace_far_decay {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R₀ B_f B_Φ B_d : ℝ},
      0 < R₀ → 0 ≤ B_f → 0 ≤ B_Φ → 0 ≤ B_d →
      ∀ (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
        (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f)
        (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ ∞ Φ)
        (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ ∞ d),
        tsupport f ⊆ ball (0 : Cartesian) R₀ →
        tsupport Φ ⊆ ball (0 : Cartesian) R₀ →
        tsupport d ⊆ ball (0 : Cartesian) R₀ →
        (∀ y, ‖f y‖ ≤ B_f) → (∀ y, ‖Φ y‖ ≤ B_Φ) → (∀ y, ‖d y‖ ≤ B_d) →
        ∀ x : Cartesian, max 1 (2 * R₀) ≤ ‖x‖ →
          ‖wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd x‖ ≤
            C * volume.real (ball (0 : Cartesian) R₀) * (B_f + B_Φ + B_d) * ‖x‖ ^ (-1 : ℝ) ∧
          ‖fderiv ℝ (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) x‖ ≤
            C * volume.real (ball (0 : Cartesian) R₀) * (B_f + B_Φ + B_d) * ‖x‖ ^ (-2 : ℝ) ∧
          ‖wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd x‖ ≤
            C * volume.real (ball (0 : Cartesian) R₀) * (B_f + B_Φ + B_d) * ‖x‖ ^ (-2 : ℝ) := by
  let CvF (i j : Fin 3) := Classical.choose (fullBlock_decay
    (contDiffAt_velocityForce η hη i j) (hom_velocityForce η i j) (by norm_num) (by norm_num))
  have hCvF (i j : Fin 3) := Classical.choose_spec (fullBlock_decay
    (contDiffAt_velocityForce η hη i j) (hom_velocityForce η i j) (by norm_num) (by norm_num))
  let CvΦ (l i j : Fin 3) := Classical.choose (fullBlock_decay
    (contDiffAt_velocityFlux η hη l i j) (hom_velocityFlux η l i j) (by norm_num) (by norm_num))
  have hCvΦ (l i j : Fin 3) := Classical.choose_spec (fullBlock_decay
    (contDiffAt_velocityFlux η hη l i j) (hom_velocityFlux η l i j) (by norm_num) (by norm_num))
  let CvD (j : Fin 3) := Classical.choose (fullBlock_decay
    (contDiffAt_velocityDivergence j) (hom_velocityDivergence j) (by norm_num) (by norm_num))
  have hCvD (j : Fin 3) := Classical.choose_spec (fullBlock_decay
    (contDiffAt_velocityDivergence j) (hom_velocityDivergence j) (by norm_num) (by norm_num))
  let CdvF (k i j : Fin 3) := Classical.choose (fullBlock_decay
    (contDiffAt_mul_coord (contDiffAt_velocityForce η hη i j) k)
    (hom_mul_coord (m := fun ξ => velocityForce η ξ (basisVel i) j) (hom_velocityForce η i j) k)
    (by norm_num) (by norm_num))
  have hCdvF (k i j : Fin 3) := Classical.choose_spec (fullBlock_decay
    (contDiffAt_mul_coord (contDiffAt_velocityForce η hη i j) k)
    (hom_mul_coord (m := fun ξ => velocityForce η ξ (basisVel i) j) (hom_velocityForce η i j) k)
    (by norm_num) (by norm_num))
  let CdvΦ (k l i j : Fin 3) := Classical.choose (fullBlock_decay
    (contDiffAt_mul_coord (contDiffAt_velocityFlux η hη l i j) k)
    (hom_mul_coord (m := fun ξ => velocityFlux η ξ (basisFlux l i) j) (hom_velocityFlux η l i j) k)
    (by norm_num) (by norm_num))
  have hCdvΦ (k l i j : Fin 3) := Classical.choose_spec (fullBlock_decay
    (contDiffAt_mul_coord (contDiffAt_velocityFlux η hη l i j) k)
    (hom_mul_coord (m := fun ξ => velocityFlux η ξ (basisFlux l i) j) (hom_velocityFlux η l i j) k)
    (by norm_num) (by norm_num))
  let CdvD (k j : Fin 3) := Classical.choose (fullBlock_decay
    (contDiffAt_mul_coord (contDiffAt_velocityDivergence j) k)
    (hom_mul_coord (m := fun ξ => velocityDivergence ξ 1 j) (hom_velocityDivergence j) k)
    (by norm_num) (by norm_num))
  have hCdvD (k j : Fin 3) := Classical.choose_spec (fullBlock_decay
    (contDiffAt_mul_coord (contDiffAt_velocityDivergence j) k)
    (hom_mul_coord (m := fun ξ => velocityDivergence ξ 1 j) (hom_velocityDivergence j) k)
    (by norm_num) (by norm_num))
  let CpF (i : Fin 3) := Classical.choose (fullBlock_decay
    (contDiffAt_pressureForce i) (hom_pressureForce i) (by norm_num) (by norm_num))
  have hCpF (i : Fin 3) := Classical.choose_spec (fullBlock_decay
    (contDiffAt_pressureForce i) (hom_pressureForce i) (by norm_num) (by norm_num))
  let CpΦ (l i : Fin 3) := Classical.choose (fullBlock_decay
    (contDiffAt_pressureFlux l i) (hom_pressureFlux l i) (by norm_num) (by norm_num))
  have hCpΦ (l i : Fin 3) := Classical.choose_spec (fullBlock_decay
    (contDiffAt_pressureFlux l i) (hom_pressureFlux l i) (by norm_num) (by norm_num))
  let C_v : ℝ := ∑ j : Fin 3, ((∑ i : Fin 3, CvF i j) + (∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) + CvD j)
  let C_dv : ℝ := ∑ k : Fin 3, ∑ j : Fin 3,
    ((∑ i : Fin 3, CdvF k i j) + (∑ l : Fin 3, ∑ i : Fin 3, CdvΦ k l i j) + CdvD k j)
  let C_p : ℝ := (∑ i : Fin 3, CpF i) + (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i)
  have hCp_nn : 0 ≤ C_p :=
    add_nonneg (Finset.sum_nonneg fun i _ => (hCpF i).1)
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => (hCpΦ l i).1)
  refine ⟨max C_v (max C_dv C_p), hCp_nn.trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro R₀ B_f B_Φ B_d hR₀ hBf hBΦ hBd f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
    hf_ball hΦ_ball hd_ball hf_bd hΦ_bd hd_bd x hx
  have hx1 : (1 : ℝ) ≤ ‖x‖ := le_trans (le_max_left _ _) hx
  have hx2R : 2 * R₀ ≤ ‖x‖ := le_trans (le_max_right _ _) hx
  have hxR : R₀ ≤ ‖x‖ := by linarith
  have hx_not_ball : x ∉ ball (0 : Cartesian) R₀ := by
    rw [mem_ball_zero_iff, not_lt]
    exact hxR
  have hV_nonneg : 0 ≤ volume.real (ball (0 : Cartesian) R₀) := measureReal_nonneg
  have hRpow32 : ‖x‖ ^ (-3 : ℝ) ≤ ‖x‖ ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hRpow21 : ‖x‖ ^ (-2 : ℝ) ≤ ‖x‖ ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  let fSym := fSymFun hf_supp hf_cd
  let ΦSym := ΦSymFun hΦ_supp hΦ_cd
  let dSym := toSymbolReal hd_supp hd_cd
  have hfSym_supp (i : Fin 3) : tsupport (fSym i : Space → ℂ) ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun y hy => ?_) hf_ball
    intro hy0; apply hy
    change Complex.ofReal (coordProjCLM i (f y)) = 0
    rw [hy0, map_zero, Complex.ofReal_zero]
  have hfSym_bd (i : Fin 3) (y : Cartesian) : ‖fSym i y‖ ≤ B_f := by
    simp only [fSym, fSymFun, toSymbolReal_apply, Complex.norm_real,
      Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (f y) i).trans (hf_bd y)
  have hΦSym_supp (l i : Fin 3) : tsupport (ΦSym l i : Space → ℂ) ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun y hy => ?_) hΦ_ball
    intro hy0; apply hy
    change Complex.ofReal (tensorEntryCLM l i (Φ y)) = 0
    rw [hy0, map_zero, Complex.ofReal_zero]
  have hΦSym_bd (l i : Fin 3) (y : Cartesian) : ‖ΦSym l i y‖ ≤ B_Φ := by
    simp only [ΦSym, ΦSymFun, toSymbolReal_apply, Complex.norm_real]
    exact (ContinuousLinearMap.le_opNorm (tensorEntryCLM l i) (Φ y)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_tensorEntryCLM_le l i)).trans (hΦ_bd y))
  have hdSym_supp : tsupport (dSym : Space → ℂ) ⊆ ball (0 : Cartesian) R₀ := by
    refine Subset.trans (closure_mono fun y hy => ?_) hd_ball
    intro hy0; apply hy
    change Complex.ofReal (d y) = 0
    rw [hy0, Complex.ofReal_zero]
  have hdSym_bd (y : Cartesian) : ‖dSym y‖ ≤ B_d := by
    simp only [dSym, toSymbolReal_apply, Complex.norm_real]
    exact hd_bd y
  have hVelComp (j : Fin 3) :
      ‖wholeSpaceVelocityC η fSym ΦSym dSym j x‖ ≤
        ((∑ i : Fin 3, CvF i j) * volume.real (ball (0 : Cartesian) R₀) * B_f +
         (∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) * volume.real (ball (0 : Cartesian) R₀) * B_Φ +
         CvD j * volume.real (ball (0 : Cartesian) R₀) * B_d) * ‖x‖ ^ (-1 : ℝ) := by
    rw [wholeSpaceVelocityC]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have h1 : ‖∑ i : Fin 3, fullBlock (fun ξ => velocityForce η ξ (basisVel i) j) (fSym i) x‖ ≤
        (∑ i : Fin 3, CvF i j) * volume.real (ball (0 : Cartesian) R₀) * B_f * ‖x‖ ^ (-1 : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hDec := (hCvF i j).2 (fSym i) (hfSym_supp i) (hfSym_bd i) hBf x hx
      rw [← Real.rpow_intCast, show ((-(3 + (-2 : ℤ)) : ℤ) : ℝ) = (-1 : ℝ) by norm_num] at hDec
      exact hDec
    have h2 : ‖∑ l : Fin 3, ∑ i : Fin 3,
          fullBlock (fun ξ => velocityFlux η ξ (basisFlux l i) j) (ΦSym l i) x‖ ≤
        (∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) * volume.real (ball (0 : Cartesian) R₀) * B_Φ * ‖x‖ ^ (-1 : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hDec := (hCvΦ l i j).2 (ΦSym l i) (hΦSym_supp l i) (hΦSym_bd l i) hBΦ x hx
      rw [← Real.rpow_intCast, show ((-(3 + (-1 : ℤ)) : ℤ) : ℝ) = (-2 : ℝ) by norm_num] at hDec
      exact hDec.trans (mul_le_mul_of_nonneg_left hRpow21
        (mul_nonneg (mul_nonneg (hCvΦ l i j).1 hV_nonneg) hBΦ))
    have h3 : ‖fullBlock (fun ξ => velocityDivergence ξ 1 j) dSym x‖ ≤
        CvD j * volume.real (ball (0 : Cartesian) R₀) * B_d * ‖x‖ ^ (-1 : ℝ) := by
      have hDec := (hCvD j).2 dSym hdSym_supp hdSym_bd hBd x hx
      rw [← Real.rpow_intCast, show ((-(3 + (-1 : ℤ)) : ℤ) : ℝ) = (-2 : ℝ) by norm_num] at hDec
      exact hDec.trans (mul_le_mul_of_nonneg_left hRpow21
        (mul_nonneg (mul_nonneg (hCvD j).1 hV_nonneg) hBd))
    exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)
  have hVel : ‖wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd x‖ ≤
      max C_v (max C_dv C_p) * volume.real (ball (0 : Cartesian) R₀) * (B_f + B_Φ + B_d) * ‖x‖ ^ (-1 : ℝ) := by
    rw [wholeSpaceVelocity]
    refine (norm_sum_le _ _).trans ?_
    have hTerm (j : Fin 3) : ‖(wholeSpaceVelocityC η fSym ΦSym dSym j x).re • basisVec j‖ ≤
        ‖wholeSpaceVelocityC η fSym ΦSym dSym j x‖ := by
      rw [norm_smul, norm_basisVec j, mul_one, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    refine ((Finset.sum_le_sum fun j _ => hTerm j).trans (Finset.sum_le_sum fun j _ => hVelComp j)).trans ?_
    rw [← Finset.sum_mul]
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have h1 : (∑ j : Fin 3, ∑ i : Fin 3, CvF i j) ≤ C_v := by
      dsimp only [C_v]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hPhiNn : 0 ≤ ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun i _ => (hCvΦ l i j).1
      have hDNn : 0 ≤ ∑ j : Fin 3, CvD j := Finset.sum_nonneg fun j _ => (hCvD j).1
      linarith
    have h2 : (∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) ≤ C_v := by
      dsimp only [C_v]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hFNn : 0 ≤ ∑ j : Fin 3, ∑ i : Fin 3, CvF i j :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hCvF i j).1
      have hDNn : 0 ≤ ∑ j : Fin 3, CvD j := Finset.sum_nonneg fun j _ => (hCvD j).1
      linarith
    have h3 : (∑ j : Fin 3, CvD j) ≤ C_v := by
      dsimp only [C_v]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hFNn : 0 ≤ ∑ j : Fin 3, ∑ i : Fin 3, CvF i j :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hCvF i j).1
      have hPhiNn : 0 ≤ ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun i _ => (hCvΦ l i j).1
      linarith
    have hA1 : (∑ j : Fin 3, ∑ i : Fin 3, CvF i j) * volume.real (ball (0 : Cartesian) R₀) * B_f ≤
        C_v * volume.real (ball (0 : Cartesian) R₀) * B_f := by gcongr
    have hA2 : (∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) *
        volume.real (ball (0 : Cartesian) R₀) * B_Φ ≤
        C_v * volume.real (ball (0 : Cartesian) R₀) * B_Φ := by gcongr
    have hA3 : (∑ j : Fin 3, CvD j) * volume.real (ball (0 : Cartesian) R₀) * B_d ≤
        C_v * volume.real (ball (0 : Cartesian) R₀) * B_d := by gcongr
    have hC1 : (((∑ j : Fin 3, ∑ i : Fin 3, CvF i j) * volume.real (ball (0 : Cartesian) R₀) * B_f +
          (∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CvΦ l i j) *
            volume.real (ball (0 : Cartesian) R₀) * B_Φ) +
          (∑ j : Fin 3, CvD j) * volume.real (ball (0 : Cartesian) R₀) * B_d) ≤
        C_v * volume.real (ball (0 : Cartesian) R₀) * (B_f + B_Φ + B_d) := by linarith
    refine (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg (norm_nonneg x) _)).trans ?_
    gcongr
    exact le_max_left _ _
  have hdVel : ‖fderiv ℝ (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) x‖ ≤
      max C_v (max C_dv C_p) * volume.real (ball (0 : Cartesian) R₀) * (B_f + B_Φ + B_d) * ‖x‖ ^ (-2 : ℝ) := by
    let v := wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
    have hv_cd : ContDiff ℝ ∞ v :=
      wholeSpaceVelocity_contDiff hη hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
    have hSum : ‖fderiv ℝ v x‖ ≤ ∑ k : Fin 3, ‖fderiv ℝ v x (basisVec k)‖ := by
      have h1 : ‖fderiv ℝ v x‖ ≤ ∑ α : Fin 1 → Fin 3,
          ‖(iteratedFDeriv ℝ 1 v x) (fun i => EuclideanSpace.basisFun (Fin 3) ℝ (α i))‖ := by
        have hEq := norm_clm_le_sum_basis (iteratedFDeriv ℝ 1 v x)
        simpa only [norm_iteratedFDeriv_one] using hEq
      refine h1.trans_eq ?_
      rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _
        (fun k => ‖fderiv ℝ v x (basisVec k)‖) fun α => ?_]
      rw [iteratedFDeriv_one_apply]
      congr 1
      exact congrArg (fderiv ℝ v x) (basisVec_eq_basisFun (α 0)).symm
    have hDir (k : Fin 3) : ‖fderiv ℝ v x (basisVec k)‖ ≤
        ((∑ j : Fin 3, ((∑ i : Fin 3, CdvF k i j) * volume.real (ball (0 : Cartesian) R₀) * B_f +
          (∑ l : Fin 3, ∑ i : Fin 3, CdvΦ k l i j) * volume.real (ball (0 : Cartesian) R₀) * B_Φ +
          CdvD k j * volume.real (ball (0 : Cartesian) R₀) * B_d))) * ‖x‖ ^ (-2 : ℝ) := by
      have hCoord (j : Fin 3) : (fderiv ℝ v x (basisVec k)) j =
          (lineDeriv ℝ (wholeSpaceVelocityC η fSym ΦSym dSym j) x (basisVec k)).re := by
        have hvj : DifferentiableAt ℝ (fun y => v y j) x :=
          ((coordProjCLM j).contDiff.comp hv_cd).differentiable (by simp) x
        have hF : fderiv ℝ (fun y => v y j) x = (coordProjCLM j).comp (fderiv ℝ v x) :=
          ((coordProjCLM j).hasFDerivAt.comp x (hv_cd.differentiable (by simp) x).hasFDerivAt).fderiv
        have h1 : (fderiv ℝ v x (basisVec k)) j = lineDeriv ℝ (fun y => v y j) x (basisVec k) := by
          rw [DifferentiableAt.lineDeriv_eq_fderiv hvj, hF, ContinuousLinearMap.comp_apply,
            coordProjCLM_apply]
        have hEqJ : (fun y => v y j) = fun y => (wholeSpaceVelocityC η fSym ΦSym dSym j y).re :=
          funext fun y => wholeSpaceVelocity_apply η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd y j
        rw [h1, hEqJ, lineDeriv_re
          ((wholeSpaceVelocityC_contDiff hη fSym ΦSym dSym j).differentiable (by simp) x)]
      have hNormVec : ‖fderiv ℝ v x (basisVec k)‖ ≤
          ∑ j : Fin 3, |(fderiv ℝ v x (basisVec k)) j| := by
        have hExp : fderiv ℝ v x (basisVec k) = ∑ j : Fin 3, ((fderiv ℝ v x (basisVec k)) j) • basisVec j := by
          ext a
          have hS : (∑ j : Fin 3, ((fderiv ℝ v x (basisVec k)) j) • basisVec j) a =
              ∑ j : Fin 3, if a = j then (fderiv ℝ v x (basisVec k)) j else 0 := by
            simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, basisVec, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero]
          exact (hS.trans (by rw [Finset.sum_ite_eq Finset.univ a]; simp)).symm
        nth_rw 1 [hExp]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul, norm_basisVec j, mul_one, Real.norm_eq_abs]
      refine hNormVec.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hCoord j]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [lineDeriv_wholeSpaceVelocityC hη fSym ΦSym dSym j k x]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      have h1 : ‖∑ i : Fin 3, fullBlock (fun ξ => Complex.I * (ξ k : ℂ) *
            velocityForce η ξ (basisVel i) j) (fSym i) x‖ ≤
          (∑ i : Fin 3, CdvF k i j) * volume.real (ball (0 : Cartesian) R₀) * B_f * ‖x‖ ^ (-2 : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have hDec := (hCdvF k i j).2 (fSym i) (hfSym_supp i) (hfSym_bd i) hBf x hx
        rw [← Real.rpow_intCast, show ((-(3 + ((-2 : ℤ) + 1)) : ℤ) : ℝ) = (-2 : ℝ) by norm_num] at hDec
        exact hDec
      have h2 : ‖∑ l : Fin 3, ∑ i : Fin 3, fullBlock (fun ξ => Complex.I * (ξ k : ℂ) *
            velocityFlux η ξ (basisFlux l i) j) (ΦSym l i) x‖ ≤
          (∑ l : Fin 3, ∑ i : Fin 3, CdvΦ k l i j) *
            volume.real (ball (0 : Cartesian) R₀) * B_Φ * ‖x‖ ^ (-2 : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have hDec := (hCdvΦ k l i j).2 (ΦSym l i) (hΦSym_supp l i) (hΦSym_bd l i) hBΦ x hx
        rw [← Real.rpow_intCast, show ((-(3 + ((-1 : ℤ) + 1)) : ℤ) : ℝ) = (-3 : ℝ) by norm_num] at hDec
        exact hDec.trans (mul_le_mul_of_nonneg_left hRpow32
          (mul_nonneg (mul_nonneg (hCdvΦ k l i j).1 hV_nonneg) hBΦ))
      have h3 : ‖fullBlock (fun ξ => Complex.I * (ξ k : ℂ) * velocityDivergence ξ 1 j) dSym x‖ ≤
          CdvD k j * volume.real (ball (0 : Cartesian) R₀) * B_d * ‖x‖ ^ (-2 : ℝ) := by
        have hDec := (hCdvD k j).2 dSym hdSym_supp hdSym_bd hBd x hx
        rw [← Real.rpow_intCast, show ((-(3 + ((-1 : ℤ) + 1)) : ℤ) : ℝ) = (-3 : ℝ) by norm_num] at hDec
        exact hDec.trans (mul_le_mul_of_nonneg_left hRpow32
          (mul_nonneg (mul_nonneg (hCdvD k j).1 hV_nonneg) hBd))
      exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)
    refine (hSum.trans (Finset.sum_le_sum fun k _ => hDir k)).trans ?_
    rw [← Finset.sum_mul]
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have h1 : (∑ k : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3, CdvF k i j) ≤ C_dv := by
      dsimp only [C_dv]
      simp_rw [Finset.sum_add_distrib]
      have hPhiNn : 0 ≤ ∑ k : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CdvΦ k l i j :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun i _ => (hCdvΦ k l i j).1
      have hDNn : 0 ≤ ∑ k : Fin 3, ∑ j : Fin 3, CdvD k j :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => (hCdvD k j).1
      linarith
    have h2 : (∑ k : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CdvΦ k l i j) ≤ C_dv := by
      dsimp only [C_dv]
      simp_rw [Finset.sum_add_distrib]
      have hFNn : 0 ≤ ∑ k : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3, CdvF k i j :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ =>
          Finset.sum_nonneg fun i _ => (hCdvF k i j).1
      have hDNn : 0 ≤ ∑ k : Fin 3, ∑ j : Fin 3, CdvD k j :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => (hCdvD k j).1
      linarith
    have h3 : (∑ k : Fin 3, ∑ j : Fin 3, CdvD k j) ≤ C_dv := by
      dsimp only [C_dv]
      simp_rw [Finset.sum_add_distrib]
      have hFNn : 0 ≤ ∑ k : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3, CdvF k i j :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ =>
          Finset.sum_nonneg fun i _ => (hCdvF k i j).1
      have hPhiNn : 0 ≤ ∑ k : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CdvΦ k l i j :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun i _ => (hCdvΦ k l i j).1
      linarith
    have hA1 : (∑ k : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3, CdvF k i j) *
        volume.real (ball (0 : Cartesian) R₀) * B_f ≤
        C_dv * volume.real (ball (0 : Cartesian) R₀) * B_f := by gcongr
    have hA2 : (∑ k : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CdvΦ k l i j) *
        volume.real (ball (0 : Cartesian) R₀) * B_Φ ≤
        C_dv * volume.real (ball (0 : Cartesian) R₀) * B_Φ := by gcongr
    have hA3 : (∑ k : Fin 3, ∑ j : Fin 3, CdvD k j) *
        volume.real (ball (0 : Cartesian) R₀) * B_d ≤
        C_dv * volume.real (ball (0 : Cartesian) R₀) * B_d := by gcongr
    have hC1 : (((∑ k : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3, CdvF k i j) *
            volume.real (ball (0 : Cartesian) R₀) * B_f +
          (∑ k : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, CdvΦ k l i j) *
            volume.real (ball (0 : Cartesian) R₀) * B_Φ) +
          (∑ k : Fin 3, ∑ j : Fin 3, CdvD k j) *
            volume.real (ball (0 : Cartesian) R₀) * B_d) ≤
        C_dv * volume.real (ball (0 : Cartesian) R₀) * (B_f + B_Φ + B_d) := by linarith
    refine (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg (norm_nonneg x) _)).trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hPre : ‖wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd x‖ ≤
      max C_v (max C_dv C_p) * volume.real (ball (0 : Cartesian) R₀) * (B_f + B_Φ + B_d) * ‖x‖ ^ (-2 : ℝ) := by
    have hdZero : d x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx_not_ball (hd_ball hm)
    have hEqP : wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd x =
        ((∑ i : Fin 3, fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) x) +
          (∑ l : Fin 3, ∑ i : Fin 3,
            fullBlock (fun ξ => pressureFlux ξ (basisFlux l i)) (ΦSym l i) x)).re := by
      simp only [wholeSpacePressure, wholeSpacePressureC, toSymbolReal_apply, hdZero,
        Complex.ofReal_zero, mul_zero, add_zero]
      rfl
    rw [hEqP, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    have h1 : ‖∑ i : Fin 3, fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) x‖ ≤
        (∑ i : Fin 3, CpF i) * volume.real (ball (0 : Cartesian) R₀) * B_f * ‖x‖ ^ (-2 : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hDec := (hCpF i).2 (fSym i) (hfSym_supp i) (hfSym_bd i) hBf x hx
      rw [← Real.rpow_intCast, show ((-(3 + (-1 : ℤ)) : ℤ) : ℝ) = (-2 : ℝ) by norm_num] at hDec
      exact hDec
    have h2 : ‖∑ l : Fin 3, ∑ i : Fin 3,
          fullBlock (fun ξ => pressureFlux ξ (basisFlux l i)) (ΦSym l i) x‖ ≤
        (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) * volume.real (ball (0 : Cartesian) R₀) * B_Φ * ‖x‖ ^ (-2 : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hDec := (hCpΦ l i).2 (ΦSym l i) (hΦSym_supp l i) (hΦSym_bd l i) hBΦ x hx
      rw [← Real.rpow_intCast, show ((-(3 + (0 : ℤ)) : ℤ) : ℝ) = (-3 : ℝ) by norm_num] at hDec
      exact hDec.trans (mul_le_mul_of_nonneg_left hRpow32
        (mul_nonneg (mul_nonneg (hCpΦ l i).1 hV_nonneg) hBΦ))
    have h12 : ‖∑ i : Fin 3, fullBlock (fun ξ => pressureForce ξ (basisVel i)) (fSym i) x‖ +
          ‖∑ l : Fin 3, ∑ i : Fin 3,
            fullBlock (fun ξ => pressureFlux ξ (basisFlux l i)) (ΦSym l i) x‖ ≤
        ((∑ i : Fin 3, CpF i) * volume.real (ball (0 : Cartesian) R₀) * B_f +
          (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) * volume.real (ball (0 : Cartesian) R₀) * B_Φ) *
          ‖x‖ ^ (-2 : ℝ) :=
      (add_le_add h1 h2).trans_eq (by ring)
    refine h12.trans ?_
    have hC1 : ((∑ i : Fin 3, CpF i) * volume.real (ball (0 : Cartesian) R₀) * B_f +
          (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) * volume.real (ball (0 : Cartesian) R₀) * B_Φ) ≤
        C_p * volume.real (ball (0 : Cartesian) R₀) * (B_f + B_Φ + B_d) := by
      have h1C : (∑ i : Fin 3, CpF i) ≤ C_p := by
        have hPhiNn : 0 ≤ ∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i :=
          Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => (hCpΦ l i).1
        dsimp [C_p]; linarith
      have h2C : (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) ≤ C_p := by
        have hFNn : 0 ≤ ∑ i : Fin 3, CpF i := Finset.sum_nonneg fun i _ => (hCpF i).1
        dsimp [C_p]; linarith
      have hA1 : (∑ i : Fin 3, CpF i) * volume.real (ball (0 : Cartesian) R₀) * B_f ≤
          C_p * volume.real (ball (0 : Cartesian) R₀) * B_f := by gcongr
      have hA2 : (∑ l : Fin 3, ∑ i : Fin 3, CpΦ l i) * volume.real (ball (0 : Cartesian) R₀) * B_Φ ≤
          C_p * volume.real (ball (0 : Cartesian) R₀) * B_Φ := by gcongr
      have hA3 : 0 ≤ C_p * volume.real (ball (0 : Cartesian) R₀) * B_d :=
        mul_nonneg (mul_nonneg hCp_nn hV_nonneg) hBd
      linarith
    refine (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg (norm_nonneg x) _)).trans ?_
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨hVel, hdVel, hPre⟩

end WholeSpaceStokes

end

end DropFormation.Manuscript.AppA.Lemma05FlatVolumeStokes
