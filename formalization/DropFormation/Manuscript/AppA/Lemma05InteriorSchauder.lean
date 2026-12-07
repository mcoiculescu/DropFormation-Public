import DropFormation.Manuscript.AppA.Lemma05FlatVolumeStokes
import DropFormation.Manuscript.AppA.Lemma05GeometricIteration
import DropFormation.Manuscript.AppA.Lemma05Hestenes
import DropFormation.Manuscript.AppA.Lemma05Statement
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Interior Schauder estimate for Appendix A.5 (`LocalChart.interior`)

Proves the `LocalChart.interior` branch (`Metric.ball c R ⊆ U`) of
`AppA.Lemma05Statement.localStatement` for all orders `k ≥ 0`, including
both the `HolderData` estimate (`L^∞` forcing for `k = 0`, `C^{k-1,β}` forcing
for `k ≥ 1`) and the `1 ≤ k` `LittleData` preservation clause.

The argument:
1. Reduces to `c = 0` by translation invariance.
2. Mollifies a `LocalWeakSolution` directly inside `ball 0 R` to obtain smooth
   approximate Stokes solutions `(u_ε, p_ε)` on `ball 0 R₂` (`r < R₂ < R`).
3. Cuts off `(u_ε, p_ε)` on concentric balls `r_n = R₂ - (R₂ - r) * 2⁻¹ⁿ` and
   applies `Lemma05FlatVolumeStokes.wholeSpace_schauder_zero_of_compactSupport`
   (for `k = 0`) and `wholeSpace_holder_force_succ` + `weak_stokes_implies_fourier`
   (for `k ≥ 1`), together with radial contraction interpolation and
   `Lemma05GeometricIteration.dyadic_geometric_iteration`, giving uniform a priori
   `C^{k+1,β} × C^{k,β}` bounds on `ball 0 r`.
4. Extracts `(ur, pr)` via Arzelà–Ascoli on `closedBall 0 r` with `L²` agreement
   from `tendsto_mollify_bump_L2`, and establishes `LittleData` for `1 ≤ k` by
   applying the smooth a priori estimate to differences `(u_n - u_m, p_n - p_m)`.
-/

open Filter MeasureTheory Metric Set
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal InnerProductSpace LineDeriv
  Topology

namespace DropFormation.Manuscript.AppA.Lemma05InteriorSchauder

open AppC.Lemma02Stress
open Lemma03LocalMollify Lemma03MollifierConvergence
open Lemma05Statement Lemma05ClosedPatchAlgebra Lemma05FlatVolumeAlgebra
open Lemma05FlatVolumeFourier Lemma05FlatVolumeSchauder Lemma05FlatVolumeStokes
open Lemma05GeometricIteration Lemma05Hestenes

noncomputable section

/-! ## Section 1: `ClosedPatchJets` on balls, radial scaled bumps, cutoffs, and interpolation -/

section BallJetsAndCutoffs

private def jetsBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Cartesian → F) (m : ℕ) (s : ℝ) (hg : ContDiff ℝ ∞ g) :
    ClosedPatchJets (ball (0 : Cartesian) s) g m where
  isOpen := isOpen_ball
  contDiffOn := (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  jet j x := iteratedFDeriv ℝ j g x
  agree j _hj x hx := (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
    ((hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := x)) hx).symm
  continuous _ _ := (hg.continuous_iteratedFDeriv (by simp)).continuousOn

private theorem norm_iteratedFDeriv_sub_le_of_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Cartesian → F} (hg : ContDiff ℝ ∞ g) {j : ℕ} {s M : ℝ}
    (hBd : ∀ z ∈ closedBall (0 : Cartesian) s, ‖iteratedFDeriv ℝ (j + 1) g z‖ ≤ M)
    {x y : Cartesian} (hx : x ∈ closedBall (0 : Cartesian) s)
    (hy : y ∈ closedBall (0 : Cartesian) s) :
    ‖iteratedFDeriv ℝ j g x - iteratedFDeriv ℝ j g y‖ ≤ M * dist x y := by
  let curryL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F
  have hDiff : ∀ z ∈ closedBall (0 : Cartesian) s,
      HasFDerivWithinAt (iteratedFDeriv ℝ j g)
        (curryL (iteratedFDeriv ℝ (j + 1) g z)) (closedBall (0 : Cartesian) s) z := by
    intro z _
    have hD : HasFDerivAt (iteratedFDeriv ℝ j g)
        (fderiv ℝ (iteratedFDeriv ℝ j g) z) z :=
      (hg.differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) z).hasFDerivAt
    have hS := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := g) (n := j)) z
    simp only [Function.comp_apply] at hS
    have hA := congrArg curryL hS
    rw [curryL.apply_symm_apply] at hA
    rw [hA]
    exact hD.hasFDerivWithinAt
  have hNorm : ∀ z ∈ closedBall (0 : Cartesian) s,
      ‖curryL (iteratedFDeriv ℝ (j + 1) g z)‖ ≤ M := fun z hz => by
    rw [LinearIsometryEquiv.norm_map]
    exact hBd z hz
  simpa only [dist_eq_norm] using
    (convex_closedBall (0 : Cartesian) s).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hDiff hNorm hy hx

private theorem bddAbove_jetImg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Cartesian → F) (j : ℕ) {s : ℝ} (hs : 0 < s) (hg : ContDiff ℝ ∞ g) :
    BddAbove ((fun x => ‖iteratedFDeriv ℝ j g x‖) '' closure (ball (0 : Cartesian) s)) := by
  rw [closure_ball 0 hs.ne']
  exact ((isCompact_closedBall (0 : Cartesian) s).image_of_continuousOn
    (hg.continuous_iteratedFDeriv (by simp)).norm.continuousOn).bddAbove

private theorem jetSup_jetsBall_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Cartesian → F) (m : ℕ) {s : ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    0 ≤ (jetsBall g m s hg).jetSup j :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ => hy ▸ norm_nonneg _

private theorem holderSeminorm_jetsBall_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Cartesian → F) (m : ℕ) {s β : ℝ} (hg : ContDiff ℝ ∞ g) :
    0 ≤ (jetsBall g m s hg).holderSeminorm β :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hq⟩ =>
    hq ▸ div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)

private theorem bddAbove_highestQuotients_jetsBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : Cartesian → F) (m : ℕ) {s β : ℝ} (hs : 0 < s)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hg : ContDiff ℝ ∞ g) :
    BddAbove ((jetsBall g m s hg).highestQuotients β) := by
  have hNE : (closedBall (0 : Cartesian) s).Nonempty := ⟨0, mem_closedBall_self hs.le⟩
  obtain ⟨x₀, hx₀, hMax₀⟩ := (isCompact_closedBall (0 : Cartesian) s).exists_isMaxOn hNE
    ((hg.continuous_iteratedFDeriv (by simp)).norm.continuousOn)
  obtain ⟨x₁, hx₁, hMax₁⟩ := (isCompact_closedBall (0 : Cartesian) s).exists_isMaxOn hNE
    ((hg.continuous_iteratedFDeriv (by simp)).norm.continuousOn)
  let M₀ := ‖iteratedFDeriv ℝ m g x₀‖
  let M₁ := ‖iteratedFDeriv ℝ (m + 1) g x₁‖
  refine ⟨max M₁ (2 * M₀), ?_⟩
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  have hx' : x ∈ closedBall (0 : Cartesian) s := by rwa [closure_ball 0 hs.ne'] at hx
  have hy' : y ∈ closedBall (0 : Cartesian) s := by rwa [closure_ball 0 hs.ne'] at hy
  have hDistPos : 0 < dist x y := dist_pos.mpr hxy
  have hPowPos : 0 < dist x y ^ β := Real.rpow_pos_of_pos hDistPos β
  refine (div_le_iff₀ hPowPos).mpr ?_
  by_cases hd : dist x y ≤ 1
  · have hLip := norm_iteratedFDeriv_sub_le_of_closedBall hg (j := m) (M := M₁)
      (fun z hz => hMax₁ hz) hx' hy'
    have hPow : dist x y ≤ dist x y ^ β := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hDistPos hd hβ₁
    calc
      ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ M₁ * dist x y := hLip
      _ ≤ M₁ * dist x y ^ β := mul_le_mul_of_nonneg_left hPow (norm_nonneg _)
      _ ≤ max M₁ (2 * M₀) * dist x y ^ β :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hPowPos.le
  · have hd1 : 1 ≤ dist x y := (not_le.mp hd).le
    have hPow : 1 ≤ dist x y ^ β := Real.one_le_rpow hd1 hβ₀
    have hBdX : ‖iteratedFDeriv ℝ m g x‖ ≤ M₀ := hMax₀ hx'
    have hBdY : ‖iteratedFDeriv ℝ m g y‖ ≤ M₀ := hMax₀ hy'
    have hSup : ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ 2 * M₀ :=
      (norm_sub_le _ _).trans (by linarith)
    calc
      ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ 2 * M₀ := hSup
      _ ≤ (2 * M₀) * dist x y ^ β := le_mul_of_one_le_right (by positivity) hPow
      _ ≤ max M₁ (2 * M₀) * dist x y ^ β :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hPowPos.le

private theorem holderBound_jetsBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Cartesian → F) (m : ℕ) {s β : ℝ} (hs : 0 < s) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hg : ContDiff ℝ ∞ g) :
    (jetsBall g m s hg).HolderBound β
      (fun j => (jetsBall g m s hg).jetSup j) ((jetsBall g m s hg).holderSeminorm β) := by
  refine ⟨fun j _ => jetSup_jetsBall_nonneg g m hg j, holderSeminorm_jetsBall_nonneg g m hg,
    ?_, ?_⟩
  · intro j _ x hx
    exact le_csSup (bddAbove_jetImg g j hs hg) ⟨x, hx, rfl⟩
  · intro x hx y hy hxy
    have hPow : 0 < dist x y ^ β := Real.rpow_pos_of_pos (dist_pos.mpr hxy) β
    exact (div_le_iff₀ hPow).mp
      (le_csSup (bddAbove_highestQuotients_jetsBall g m hs hβ₀ hβ₁ hg) ⟨x, hx, y, hy, hxy, rfl⟩)

private theorem holderBudget_jetsBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Cartesian → F) (m : ℕ) {s β : ℝ} (hs : 0 < s) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hg : ContDiff ℝ ∞ g) :
    HolderBudget (jetsBall g m s hg) β ((jetsBall g m s hg).holderNorm β) :=
  ⟨_, _, holderBound_jetsBall g m hs hβ₀ hβ₁ hg, le_rfl⟩

private theorem holderNorm_jetsBall_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Cartesian → F) (m : ℕ) {s β : ℝ} (hg : ContDiff ℝ ∞ g) :
    0 ≤ (jetsBall g m s hg).holderNorm β :=
  add_nonneg (Finset.sum_nonneg fun j _ => jetSup_jetsBall_nonneg g m hg j)
    (holderSeminorm_jetsBall_nonneg g m hg)

private theorem norm_iteratedFDeriv_le_holderNorm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Cartesian → F} {m : ℕ} {s β : ℝ} (hs : 0 < s)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hg : ContDiff ℝ ∞ g) {j : ℕ} (hj : j ≤ m)
    {x : Cartesian} (hx : x ∈ closedBall (0 : Cartesian) s) :
    ‖iteratedFDeriv ℝ j g x‖ ≤ (jetsBall g m s hg).holderNorm β := by
  have hxCl : x ∈ closure (ball (0 : Cartesian) s) := by rwa [closure_ball 0 hs.ne']
  have hJet : ‖iteratedFDeriv ℝ j g x‖ ≤ (jetsBall g m s hg).jetSup j :=
    (holderBound_jetsBall g m hs hβ₀ hβ₁ hg).jet_le j hj x hxCl
  have hSupLe : (jetsBall g m s hg).jetSup j ≤ ∑ i ∈ Finset.range (m + 1),
      (jetsBall g m s hg).jetSup i :=
    Finset.single_le_sum (fun i _ => jetSup_jetsBall_nonneg g m hg i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact hJet.trans (hSupLe.trans (le_add_of_nonneg_right (holderSeminorm_jetsBall_nonneg g m hg)))

private theorem holderSeminorm_le_holderNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Cartesian → F) (m : ℕ) (s β : ℝ) (hg : ContDiff ℝ ∞ g) :
    (jetsBall g m s hg).holderSeminorm β ≤ (jetsBall g m s hg).holderNorm β :=
  le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => jetSup_jetsBall_nonneg g m hg i)

private theorem norm_iteratedFDeriv_sub_le_holderNorm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Cartesian → F} {m : ℕ} {s β : ℝ} (hs : 0 < s)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hg : ContDiff ℝ ∞ g)
    {x y : Cartesian} (hx : x ∈ closedBall (0 : Cartesian) s)
    (hy : y ∈ closedBall (0 : Cartesian) s) :
    ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤
      (jetsBall g m s hg).holderNorm β * dist x y ^ β := by
  by_cases hxy : x = y
  · subst hxy; simp only [sub_self, norm_zero, dist_self]
    exact mul_nonneg (holderNorm_jetsBall_nonneg g m hg) (Real.rpow_nonneg le_rfl β)
  · have hxCl : x ∈ closure (ball (0 : Cartesian) s) := by rwa [closure_ball 0 hs.ne']
    have hyCl : y ∈ closure (ball (0 : Cartesian) s) := by rwa [closure_ball 0 hs.ne']
    have hInc := (holderBound_jetsBall g m hs hβ₀ hβ₁ hg).increment_le x hxCl y hyCl hxy
    exact hInc.trans (mul_le_mul_of_nonneg_right
      (holderSeminorm_le_holderNorm g m s β hg) (Real.rpow_nonneg dist_nonneg β))

private theorem holderNorm_jetsBall_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Cartesian → F) (m : ℕ) {s t β : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hg : ContDiff ℝ ∞ g) :
    (jetsBall g m s hg).holderNorm β ≤ (jetsBall g m t hg).holderNorm β := by
  have ht : 0 < t := hs.trans_le hst
  have hSub : closure (ball (0 : Cartesian) s) ⊆ closure (ball (0 : Cartesian) t) :=
    closure_mono (ball_subset_ball hst)
  have hBound : (jetsBall g m s hg).HolderBound β
      (fun j => (jetsBall g m t hg).jetSup j) ((jetsBall g m t hg).holderSeminorm β) :=
    ⟨fun j _ => jetSup_jetsBall_nonneg g m hg j, holderSeminorm_jetsBall_nonneg g m hg,
      fun j hj x hx => (holderBound_jetsBall g m ht hβ₀ hβ₁ hg).jet_le j hj x (hSub hx),
      fun x hx y hy hxy =>
        (holderBound_jetsBall g m ht hβ₀ hβ₁ hg).increment_le x (hSub hx) y (hSub hy) hxy⟩
  exact (holderBound_jetsBall g m hs hβ₀ hβ₁ hg).holderNorm_le.trans (add_le_add
    (Finset.sum_le_sum fun j hj => csSup_le (by
      rw [closure_ball 0 hs.ne']
      exact ⟨‖iteratedFDeriv ℝ j g 0‖, 0, mem_closedBall_self hs.le, rfl⟩)
      fun _ hy => by
        rcases hy with ⟨x, hx, rfl⟩
        exact (holderBound_jetsBall g m ht hβ₀ hβ₁ hg).jet_le j
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x (hSub hx))
    (Real.sSup_le
      (fun _ hq => by
        rcases hq with ⟨x, hx, y, hy, hxy, rfl⟩
        exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) β)).mpr
          ((holderBound_jetsBall g m ht hβ₀ hβ₁ hg).increment_le x (hSub hx) y (hSub hy) hxy))
      (holderSeminorm_jetsBall_nonneg g m hg)))

private theorem eqOn_closedBall_of_closedPatchJets {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Cartesian → F} {m : ℕ} {s : ℝ} (_hs : 0 < s)
    (hg : ContDiff ℝ ∞ g) (J : ClosedPatchJets (ball (0 : Cartesian) s) g m)
    {j : ℕ} (hj : j ≤ m) :
    EqOn (J.jet j) (iteratedFDeriv ℝ j g) (closure (ball (0 : Cartesian) s)) := by
  intro z hz
  have hNe : (𝓝[ball (0 : Cartesian) s] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hT1 : Tendsto (J.jet j) (𝓝[ball 0 s] z) (𝓝 (J.jet j z)) :=
    (J.continuous j hj z hz).mono_left (nhdsWithin_mono z subset_closure)
  have hT2 : Tendsto (iteratedFDeriv ℝ j g) (𝓝[ball 0 s] z) (𝓝 (iteratedFDeriv ℝ j g z)) :=
    (hg.continuous_iteratedFDeriv (by simp)).continuousWithinAt
  have hEq : EqOn (J.jet j) (iteratedFDeriv ℝ j g) (ball (0 : Cartesian) s) := fun x hx => by
    rw [J.agree j hj hx]
    exact iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
      ((hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := x)) hx
  exact tendsto_nhds_unique (hT1.congr' (eventually_nhdsWithin_of_forall fun _ hw => hEq hw)) hT2

private theorem holderNorm_jetsBall_le_of_holderData {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Cartesian → F} {m : ℕ} {s β B : ℝ} (hs : 0 < s)
    (hg : ContDiff ℝ ∞ g) (hHold : HolderData (ball (0 : Cartesian) s) g m β B) :
    (jetsBall g m s hg).holderNorm β ≤ B := by
  obtain ⟨J, M, H, hBd, hSum⟩ := hHold
  have hEq : ∀ {j : ℕ}, j ≤ m →
      EqOn (J.jet j) (iteratedFDeriv ℝ j g) (closure (ball (0 : Cartesian) s)) :=
    fun hj => eqOn_closedBall_of_closedPatchJets hs hg J hj
  have hBd' : (jetsBall g m s hg).HolderBound β M H :=
    ⟨hBd.M_nonneg, hBd.H_nonneg,
      fun j hj x hx => by
        change ‖iteratedFDeriv ℝ j g x‖ ≤ M j
        rw [← hEq hj hx]
        exact hBd.jet_le j hj x hx,
      fun x hx y hy hxy => by
        change ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ H * dist x y ^ β
        rw [← hEq le_rfl hx, ← hEq le_rfl hy]
        exact hBd.increment_le x hx y hy hxy⟩
  exact hBd'.holderNorm_le.trans hSum

private theorem holderData_of_smooth_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Cartesian → F} {m : ℕ} {s R_top β Y : ℝ} (hs : 0 < s) (hsTop : s ≤ R_top)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hg : ContDiff ℝ ∞ g) (hY : 0 ≤ Y)
    (hDer : ∀ j ≤ m + 1, ∀ x ∈ closedBall (0 : Cartesian) s, ‖iteratedFDeriv ℝ j g x‖ ≤ Y) :
    HolderData (ball (0 : Cartesian) s) g m β (((m + 1 : ℕ) + max 1 (2 * R_top)) * Y) := by
  let H_fac : ℝ := max 1 (2 * R_top)
  have hHfac1 : 1 ≤ H_fac := le_max_left _ _
  have hHfac2 : 2 * R_top ≤ H_fac := le_max_right _ _
  refine ⟨jetsBall g m s hg, fun _ => Y, H_fac * Y, ⟨fun _ _ => hY, by positivity, ?_, ?_⟩, ?_⟩
  · intro j hj x hx
    rw [closure_ball 0 hs.ne'] at hx
    exact hDer j (hj.trans (Nat.le_succ m)) x hx
  · intro x hx y hy hxy
    rw [closure_ball 0 hs.ne'] at hx hy
    have hDistPos : 0 < dist x y := dist_pos.mpr hxy
    have hLip := norm_iteratedFDeriv_sub_le_of_closedBall hg (j := m) (M := Y)
      (hDer (m + 1) le_rfl) hx hy
    have hDistPow : dist x y ≤ H_fac * dist x y ^ β := by
      by_cases hd : dist x y ≤ 1
      · have hPow : dist x y ≤ dist x y ^ β := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hDistPos hd hβ₁
        exact hPow.trans (le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _) hHfac1)
      · have hd1 : 1 ≤ dist x y := (not_le.mp hd).le
        have hPow : 1 ≤ dist x y ^ β := Real.one_le_rpow hd1 hβ₀
        have hDist2R : dist x y ≤ 2 * R_top := by
          calc
            dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
            _ ≤ s + s := add_le_add (mem_closedBall.mp hx)
                (by simpa only [dist_comm] using mem_closedBall.mp hy)
            _ ≤ 2 * R_top := by linarith
        exact (hDist2R.trans hHfac2).trans (le_mul_of_one_le_right (by positivity) hPow)
    exact hLip.trans ((mul_le_mul_of_nonneg_left hDistPow hY).trans_eq (by ring))
  · dsimp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith

private theorem holderData_fderiv_of_contDiff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Cartesian → F} {m : ℕ} {s β B : ℝ} (hs : 0 < s)
    (hg : ContDiff ℝ ∞ g) (hHold : HolderData (ball (0 : Cartesian) s) g (m + 1) β B) :
    HolderData (ball (0 : Cartesian) s) (fderiv ℝ g) m β B := by
  obtain ⟨J, M, H, hBd, hSum⟩ := hHold
  have hEq : ∀ {j : ℕ}, j ≤ m + 1 →
      EqOn (J.jet j) (iteratedFDeriv ℝ j g) (closure (ball (0 : Cartesian) s)) :=
    fun hj => eqOn_closedBall_of_closedPatchJets hs hg J hj
  have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hIterEq (j : ℕ) (x : Cartesian) :
      iteratedFDeriv ℝ j (fderiv ℝ g) x =
        continuousMultilinearCurryRightEquiv' ℝ j Cartesian F (iteratedFDeriv ℝ (j + 1) g x) := by
    have hR := congrArg (continuousMultilinearCurryRightEquiv' ℝ j Cartesian F)
      (iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := g) (x := x) (n := j))
    simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] at hR
    exact hR.symm
  refine ⟨jetsBall (fderiv ℝ g) m s hg', fun j => M (j + 1), H,
    ⟨fun j hj => hBd.M_nonneg (j + 1) (Nat.add_le_add_right hj 1), hBd.H_nonneg,
      fun j hj x hx => ?_, fun x hx y hy hxy => ?_⟩, ?_⟩
  · change ‖iteratedFDeriv ℝ j (fderiv ℝ g) x‖ ≤ M (j + 1)
    rw [hIterEq j x, LinearIsometryEquiv.norm_map, ← hEq (Nat.add_le_add_right hj 1) hx]
    exact hBd.jet_le (j + 1) (Nat.add_le_add_right hj 1) x hx
  · change ‖iteratedFDeriv ℝ m (fderiv ℝ g) x - iteratedFDeriv ℝ m (fderiv ℝ g) y‖ ≤ H * dist x y ^ β
    rw [hIterEq m x, hIterEq m y, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map,
      ← hEq le_rfl hx, ← hEq le_rfl hy]
    exact hBd.increment_le x hx y hy hxy
  · have hSub : ∑ j ∈ Finset.range (m + 1), M (j + 1) ≤ ∑ j ∈ Finset.range (m + 2), M j := by
      conv_rhs => rw [Finset.sum_range_succ']
      linarith [hBd.M_nonneg 0 (Nat.zero_le _)]
    linarith

/-! ### Scaled bump kernel and `iteratedFDeriv` of mollifications -/

private def unitBump : Cartesian → ℝ := bumpKernel (E := Cartesian) 1 one_pos

private def scaledBump (l : ℝ) (x : Cartesian) : ℝ :=
  l ^ (-3 : ℝ) * unitBump (l⁻¹ • x)

private theorem scaledBump_contDiff (l : ℝ) : ContDiff ℝ ∞ (scaledBump l) :=
  contDiff_const.mul ((bumpKernel_contDiff 1 one_pos).comp (contDiff_id.const_smul l⁻¹))

private theorem scaledBump_nonneg {l : ℝ} (hl : 0 < l) (x : Cartesian) :
    0 ≤ scaledBump l x :=
  mul_nonneg (Real.rpow_nonneg hl.le _) (bumpKernel_nonneg 1 one_pos _)

private theorem scaledBump_tsupport {l : ℝ} (hl : 0 < l) :
    tsupport (scaledBump l) ⊆ closedBall (0 : Cartesian) l := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra! hGt
  apply hx
  have hNorm : 1 < ‖l⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le), ← div_eq_inv_mul,
      one_lt_div hl]
    exact hGt
  simp only [scaledBump, unitBump, bumpKernel_eq_zero_of_lt one_pos hNorm, mul_zero]

private theorem scaledBump_hasCompactSupport {l : ℝ} (hl : 0 < l) :
    HasCompactSupport (scaledBump l) :=
  (isCompact_closedBall (0 : Cartesian) l).of_isClosed_subset (isClosed_tsupport _)
    (scaledBump_tsupport hl)

private theorem iteratedFDeriv_eq_zero_of_outside_tsupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Cartesian → F} {a : ℝ} (hKa : tsupport K ⊆ closedBall 0 a)
    (j : ℕ) {z : Cartesian} (hz : a < ‖z‖) :
    iteratedFDeriv ℝ j K z = 0 := by
  have hzNot : z ∉ tsupport K := fun hm =>
    (not_le.mpr hz) (mem_closedBall_zero_iff.mp (hKa hm))
  have hev : K =ᶠ[𝓝 z] (fun _ => (0 : F)) :=
    Filter.eventuallyEq_of_mem ((isClosed_tsupport K).isOpen_compl.mem_nhds hzNot)
      fun w hw => image_eq_zero_of_notMem_tsupport hw
  exact ((hev.iteratedFDeriv ℝ j).eq_of_nhds).trans (congrFun iteratedFDeriv_fun_zero z)

private theorem scaledBump_integral {l : ℝ} (hl : 0 < l) :
    ∫ x : Cartesian, scaledBump l x = 1 := by
  simp only [scaledBump, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume unitBump l⁻¹ (hR := (inv_nonneg.mpr hl.le)),
    finrank_euclideanSpace_fin, smul_eq_mul, unitBump, bumpKernel_integral 1 one_pos, mul_one]
  rw [inv_pow, inv_inv, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hl.le,
    Real.rpow_natCast]
  exact inv_mul_cancel₀ (pow_ne_zero 3 hl.ne')

private theorem scaledBump_iteratedFDeriv_norm_le (j : ℕ) {l : ℝ} (hl : 0 < l) (x : Cartesian) :
    ‖iteratedFDeriv ℝ j (scaledBump l) x‖ ≤
      l ^ (-((j : ℝ) + 3)) * ‖iteratedFDeriv ℝ j unitBump (l⁻¹ • x)‖ := by
  let L : ℝ →L[ℝ] ℝ := (l ^ (-3 : ℝ)) • ContinuousLinearMap.id ℝ ℝ
  let S : Cartesian →L[ℝ] Cartesian := l⁻¹ • ContinuousLinearMap.id ℝ Cartesian
  have hEq : scaledBump l = fun z => L (unitBump (S z)) := by
    ext z
    simp [scaledBump, L, S, smul_eq_mul]
  have hD1 : iteratedFDeriv ℝ j (fun z => unitBump (S z)) x =
      (iteratedFDeriv ℝ j unitBump (S x)).compContinuousLinearMap (fun _ => S) :=
    S.iteratedFDeriv_comp_right (bumpKernel_contDiff 1 one_pos) x (by simp)
  have hD2 : iteratedFDeriv ℝ j (fun z => L (unitBump (S z))) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fun z => unitBump (S z)) x) :=
    L.iteratedFDeriv_comp_left ((bumpKernel_contDiff 1 one_pos).comp S.contDiff).contDiffAt
      (by simp)
  rw [hEq, hD2, hD1]
  have hL : ‖L‖ ≤ l ^ (-3 : ℝ) := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun r => by
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl (-3 : ℝ))]
    rfl
  have hS : ‖S‖ ≤ l⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hl.le) fun z => by
    simp only [S, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hl.le)]
    rfl
  have hComp1 := L.norm_compContinuousMultilinearMap_le
    ((iteratedFDeriv ℝ j unitBump (S x)).compContinuousLinearMap fun _ => S)
  have hComp2 := (iteratedFDeriv ℝ j unitBump (S x)).norm_compContinuousLinearMap_le (fun _ => S)
  have hProd : (∏ _ : Fin j, ‖S‖) ≤ (l⁻¹) ^ j := by
    calc
      (∏ _ : Fin j, ‖S‖) ≤ ∏ _ : Fin j, l⁻¹ := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun _ _ => hS)
      _ = (l⁻¹) ^ j := by simp
  have hPowEq : l ^ (-3 : ℝ) * (l⁻¹) ^ j = l ^ (-((j : ℝ) + 3)) := by
    rw [Real.rpow_neg_one l |>.symm, ← Real.rpow_natCast (l ^ (-1 : ℝ)) j, ← Real.rpow_mul hl.le,
      ← Real.rpow_add hl]
    congr 1; ring
  calc
    ‖L.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ j unitBump (S x)).compContinuousLinearMap fun _ => S)‖
      ≤ ‖L‖ * ‖(iteratedFDeriv ℝ j unitBump (S x)).compContinuousLinearMap fun _ => S‖ := hComp1
    _ ≤ l ^ (-3 : ℝ) * (‖iteratedFDeriv ℝ j unitBump (S x)‖ * ∏ _ : Fin j, ‖S‖) :=
        mul_le_mul hL hComp2 (norm_nonneg _) (by positivity)
    _ ≤ l ^ (-3 : ℝ) * (‖iteratedFDeriv ℝ j unitBump (S x)‖ * (l⁻¹) ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hProd (norm_nonneg _)) (by positivity)
    _ = l ^ (-((j : ℝ) + 3)) * ‖iteratedFDeriv ℝ j unitBump (l⁻¹ • x)‖ := by
        simp only [S, smul_apply, ContinuousLinearMap.id_apply]
        rw [← hPowEq]; ring

private theorem scaledBump_iteratedFDeriv_l1 (j : ℕ) :
    ∃ C ≥ 0, ∀ {l : ℝ}, 0 < l →
      ∫ x : Cartesian, ‖iteratedFDeriv ℝ j (scaledBump l) x‖ ≤ C * l ^ (-(j : ℝ)) := by
  have hCont : Continuous (fun z : Cartesian => ‖iteratedFDeriv ℝ j unitBump z‖) :=
    ((bumpKernel_contDiff 1 one_pos).continuous_iteratedFDeriv (by simp)).norm
  have hSupp : HasCompactSupport (fun z : Cartesian => ‖iteratedFDeriv ℝ j unitBump z‖) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cartesian) 1) ?_
    intro z hz
    by_contra hNot
    apply hz
    have hSuppUnit : tsupport unitBump ⊆ closedBall (0 : Cartesian) 1 := by
      dsimp only [unitBump]
      exact (bumpKernel_tsupport 1 one_pos).subset
    have hZ := iteratedFDeriv_eq_zero_of_outside_tsupport hSuppUnit j
      (not_le.mp (by simpa [mem_closedBall_zero_iff] using hNot))
    rw [norm_eq_zero]
    exact hZ
  let I : ℝ := ∫ z : Cartesian, ‖iteratedFDeriv ℝ j unitBump z‖
  have hI_nn : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  refine ⟨I, hI_nn, fun {l} hl => ?_⟩
  have hInt : Integrable (fun z : Cartesian => ‖iteratedFDeriv ℝ j unitBump (l⁻¹ • z)‖) volume := by
    have h1 := hCont.integrable_of_hasCompactSupport (μ := volume) hSupp
    exact h1.comp_smul (inv_ne_zero hl.ne')
  have hIntScaled : Integrable (fun x : Cartesian => ‖iteratedFDeriv ℝ j (scaledBump l) x‖) volume :=
    ((scaledBump_contDiff l).continuous_iteratedFDeriv (by simp)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 l) fun x hx => by
        by_contra hNot
        apply hx
        rw [norm_eq_zero]
        exact iteratedFDeriv_eq_zero_of_outside_tsupport (scaledBump_tsupport hl) j
          (not_le.mp (by simpa [mem_closedBall_zero_iff] using hNot)))
  calc
    ∫ x : Cartesian, ‖iteratedFDeriv ℝ j (scaledBump l) x‖
      ≤ ∫ x : Cartesian, l ^ (-((j : ℝ) + 3)) * ‖iteratedFDeriv ℝ j unitBump (l⁻¹ • x)‖ :=
        integral_mono hIntScaled (hInt.const_mul _) (scaledBump_iteratedFDeriv_norm_le j hl)
    _ = l ^ (-((j : ℝ) + 3)) * ∫ x : Cartesian, ‖iteratedFDeriv ℝ j unitBump (l⁻¹ • x)‖ :=
        integral_const_mul _ _
    _ = l ^ (-((j : ℝ) + 3)) * (l ^ (3 : ℝ) * I) := by
        rw [Measure.integral_comp_smul_of_nonneg volume
          (fun z : Cartesian => ‖iteratedFDeriv ℝ j unitBump z‖) l⁻¹ (hR := (inv_nonneg.mpr hl.le)),
          finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv,
          ← Real.rpow_natCast l 3]
        rfl
    _ = I * l ^ (-(j : ℝ)) := by
        rw [mul_comm (l ^ (3 : ℝ)) I, ← mul_assoc, mul_comm (l ^ (-((j : ℝ) + 3))) _,
          mul_assoc, ← Real.rpow_add hl]
        congr 2; ring

private theorem scaledBump_iteratedFDeriv_l2 (j : ℕ) :
    ∃ C ≥ 0, ∀ {l : ℝ}, 0 < l →
      l2Norm univ (iteratedFDeriv ℝ j (scaledBump l)) ≤ C * l ^ (-(j : ℝ) - 3 / 2) := by
  have hCont : Continuous (fun z : Cartesian => ‖iteratedFDeriv ℝ j unitBump z‖ ^ 2) :=
    ((bumpKernel_contDiff 1 one_pos).continuous_iteratedFDeriv (by simp)).norm.pow 2
  have hSupp : HasCompactSupport (fun z : Cartesian => ‖iteratedFDeriv ℝ j unitBump z‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cartesian) 1) ?_
    intro z hz
    by_contra hNot
    apply hz
    have hSuppUnit : tsupport unitBump ⊆ closedBall (0 : Cartesian) 1 := by
      dsimp only [unitBump]
      exact (bumpKernel_tsupport 1 one_pos).subset
    have hZ := iteratedFDeriv_eq_zero_of_outside_tsupport hSuppUnit j
      (not_le.mp (by simpa [mem_closedBall_zero_iff] using hNot))
    simp [hZ]
  let I : ℝ := Real.sqrt (∫ z : Cartesian, ‖iteratedFDeriv ℝ j unitBump z‖ ^ 2)
  refine ⟨I, Real.sqrt_nonneg _, fun {l} hl => ?_⟩
  have hS_supp : HasCompactSupport (iteratedFDeriv ℝ j (scaledBump l)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 l) fun x hx => by
      by_contra hNot
      apply hx
      exact iteratedFDeriv_eq_zero_of_outside_tsupport (scaledBump_tsupport hl) j
        (not_le.mp (by simpa [mem_closedBall_zero_iff] using hNot))
  have hMem : MemLp (iteratedFDeriv ℝ j (scaledBump l)) 2 volume :=
    ((scaledBump_contDiff l).continuous_iteratedFDeriv (by simp)).memLp_of_hasCompactSupport hS_supp
  have hInt : Integrable (fun z : Cartesian => ‖iteratedFDeriv ℝ j unitBump (l⁻¹ • z)‖ ^ 2) volume :=
    (hCont.integrable_of_hasCompactSupport (μ := volume) hSupp).comp_smul (inv_ne_zero hl.ne')
  have hSqInt : ∫ x : Cartesian, ‖iteratedFDeriv ℝ j (scaledBump l) x‖ ^ 2 ≤
      (I * l ^ (-(j : ℝ) - 3 / 2)) ^ 2 := by
    have hIntLHS : Integrable (fun x : Cartesian => ‖iteratedFDeriv ℝ j (scaledBump l) x‖ ^ 2) volume :=
      hMem.norm.integrable_sq
    have hPt (x : Cartesian) :
        ‖iteratedFDeriv ℝ j (scaledBump l) x‖ ^ 2 ≤
          l ^ (-2 * (j : ℝ) - 6) * ‖iteratedFDeriv ℝ j unitBump (l⁻¹ • x)‖ ^ 2 := by
      have h1 := scaledBump_iteratedFDeriv_norm_le j hl x
      have hSq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
      rw [mul_pow, ← Real.rpow_natCast (l ^ (-((j : ℝ) + 3))) 2, ← Real.rpow_mul hl.le] at hSq
      refine hSq.trans_eq ?_
      congr 2; ring
    calc
      ∫ x : Cartesian, ‖iteratedFDeriv ℝ j (scaledBump l) x‖ ^ 2
        ≤ ∫ x : Cartesian, l ^ (-2 * (j : ℝ) - 6) * ‖iteratedFDeriv ℝ j unitBump (l⁻¹ • x)‖ ^ 2 :=
          integral_mono hIntLHS (hInt.const_mul _) hPt
      _ = l ^ (-2 * (j : ℝ) - 6) * ∫ x : Cartesian, ‖iteratedFDeriv ℝ j unitBump (l⁻¹ • x)‖ ^ 2 :=
          integral_const_mul _ _
      _ = l ^ (-2 * (j : ℝ) - 6) * (l ^ (3 : ℝ) * I ^ 2) := by
          rw [Measure.integral_comp_smul_of_nonneg volume
            (fun z : Cartesian => ‖iteratedFDeriv ℝ j unitBump z‖ ^ 2) l⁻¹ (hR := (inv_nonneg.mpr hl.le)),
            finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv,
            ← Real.rpow_natCast l 3, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
          rfl
      _ = (I * l ^ (-(j : ℝ) - 3 / 2)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (l ^ (-(j : ℝ) - 3 / 2)) 2, ← Real.rpow_mul hl.le]
          calc
            l ^ (-2 * (j : ℝ) - 6) * (l ^ (3 : ℝ) * I ^ 2)
              = I ^ 2 * (l ^ (-2 * (j : ℝ) - 6) * l ^ (3 : ℝ)) := by ring
            _ = I ^ 2 * l ^ ((-(j : ℝ) - 3 / 2) * 2) := by
                rw [← Real.rpow_add hl]
                congr 2; ring
  have hL2Eq : l2Norm univ (iteratedFDeriv ℝ j (scaledBump l)) =
      Real.sqrt (∫ x : Cartesian, ‖iteratedFDeriv ℝ j (scaledBump l) x‖ ^ 2) := by
    rw [l2Norm, Measure.restrict_univ, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, one_div]
    congr 1
    have h1 : ENNReal.ofReal (∫ x : Cartesian, ‖iteratedFDeriv ℝ j (scaledBump l) x‖ ^ 2) =
        ∫⁻ x : Cartesian, ‖iteratedFDeriv ℝ j (scaledBump l) x‖ₑ ^ (2 : ℝ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hMem.norm.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
    have h2 := congrArg ENNReal.toReal h1.symm
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at h2
    exact h2
  rw [hL2Eq]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hSqInt⟩

/-! ### Differentiating mollification on the kernel and on smooth fields -/

private noncomputable def smulRightBilin (j : ℕ) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    SpatialJet Cartesian ℝ j →L[ℝ] F →L[ℝ] SpatialJet Cartesian F j :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun L (w : F) => L.smulRight w)
      (fun L₁ L₂ w => by
        ext v
        exact add_smul (L₁ v) (L₂ v) w)
      (fun c L w => by
        ext v
        exact mul_smul c (L v) w)
      (fun L w₁ w₂ => by
        ext v
        exact smul_add (L v) w₁ w₂)
      (fun c L w => by
        ext v
        exact smul_comm (L v) c w))
    1
    (fun L w => by
      rw [one_mul]
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      change ‖L v • w‖ ≤ ‖L‖ * ‖w‖ * ∏ i : Fin j, ‖v i‖
      rw [norm_smul]
      calc
        ‖L v‖ * ‖w‖ ≤ (‖L‖ * ∏ i : Fin j, ‖v i‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg w)
        _ = ‖L‖ * ‖w‖ * ∏ i : Fin j, ‖v i‖ := by ring)

@[simp]
private theorem smulRightBilin_apply (j : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : SpatialJet Cartesian ℝ j) (w : F) :
    smulRightBilin j F L w = L.smulRight w := rfl

private theorem norm_smulRightBilin_le (j : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : SpatialJet Cartesian ℝ j) (w : F) :
    ‖L.smulRight w‖ ≤ ‖L‖ * ‖w‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  change ‖L v • w‖ ≤ ‖L‖ * ‖w‖ * ∏ i : Fin j, ‖v i‖
  rw [norm_smul]
  calc
    ‖L v‖ * ‖w‖ ≤ (‖L‖ * ∏ i : Fin j, ‖v i‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg w)
    _ = ‖L‖ * ‖w‖ * ∏ i : Fin j, ‖v i‖ := by ring

private theorem sup_iteratedFDeriv_of_tsupport {K : Cartesian → ℝ} {a : ℝ} (ha : 0 < a)
    (hK : ContDiff ℝ ∞ K) (hKa : tsupport K ⊆ closedBall 0 a) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Cartesian, ‖iteratedFDeriv ℝ j K z‖ ≤ M := by
  have hNE : (closedBall (0 : Cartesian) a).Nonempty := ⟨0, mem_closedBall_self ha.le⟩
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : Cartesian) a).exists_isMaxOn hNE
    (hK.continuous_iteratedFDeriv (by simp)).norm.continuousOn
  refine ⟨‖iteratedFDeriv ℝ j K z₀‖, norm_nonneg _, fun z => ?_⟩
  by_cases hz : z ∈ closedBall (0 : Cartesian) a
  · exact hz₀ hz
  · rw [mem_closedBall_zero_iff, not_le] at hz
    rw [iteratedFDeriv_eq_zero_of_outside_tsupport hKa j hz, norm_zero]
    exact norm_nonneg _

private theorem iteratedFDeriv_mollify_kernel_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {K : Cartesian → ℝ} {a : ℝ} (ha : 0 < a)
    (hK : ContDiff ℝ ∞ K) (hKa : tsupport K ⊆ closedBall 0 a)
    {g : Cartesian → F} (hg : LocallyIntegrable g volume) :
    ∀ (j : ℕ) (x : Cartesian),
      iteratedFDeriv ℝ j (mollify volume K g) x =
        ∫ y : Cartesian, (iteratedFDeriv ℝ j K (x - y)).smulRight (g y) := by
  have hIntegrable (n : ℕ) (x : Cartesian) :
      Integrable (fun y : Cartesian => (iteratedFDeriv ℝ n K (x - y)).smulRight (g y)) volume := by
    obtain ⟨M, _, hM⟩ := sup_iteratedFDeriv_of_tsupport ha hK hKa n
    have hMeas : AEStronglyMeasurable
        (fun y : Cartesian => (iteratedFDeriv ℝ n K (x - y)).smulRight (g y)) volume :=
      (smulRightBilin n F).continuous₂.comp_aestronglyMeasurable₂
        ((hK.continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
        hg.aestronglyMeasurable
    have hDom : Integrable
        ((closedBall x a).indicator (fun y : Cartesian => M * ‖g y‖)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        ((hg.integrableOn_isCompact (isCompact_closedBall x a)).norm.const_mul M)
    refine hDom.mono' hMeas (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ closedBall x a
    · rw [indicator_of_mem hy]
      exact (norm_smulRightBilin_le n _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    · have hDist : a < ‖x - y‖ := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
        exact hy
      have hZ : (0 : SpatialJet Cartesian ℝ n).smulRight (g y) = 0 := by ext v; simp
      rw [iteratedFDeriv_eq_zero_of_outside_tsupport hKa n hDist, hZ, norm_zero,
        indicator_of_notMem hy]
  intro j
  induction j with
  | zero =>
    intro x
    ext v
    have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
    subst hv
    rw [iteratedFDeriv_zero_apply, ContinuousMultilinearMap.integral_apply (hIntegrable 0 x)]
    dsimp only [mollify]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro x₀
    have hKsupp : HasCompactSupport K :=
      (isCompact_closedBall (0 : Cartesian) a).of_isClosed_subset (isClosed_tsupport K) hKa
    have hMollCD : ContDiff ℝ ∞ (mollify volume K g) := contDiff_mollify volume hK hKsupp hg
    let curryL_F := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F
    let curryL_R := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) ℝ
    obtain ⟨M₁, _, hBd₁⟩ := sup_iteratedFDeriv_of_tsupport ha hK hKa (j + 1)
    ext v
    let e : Cartesian := v 0
    let w : Fin j → Cartesian := Fin.tail v
    let evF : SpatialJet Cartesian F j →L[ℝ] F :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Cartesian) F w
    let evR : SpatialJet Cartesian ℝ j →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Cartesian) ℝ w
    let evR1 : SpatialJet Cartesian ℝ (j + 1) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => Cartesian) ℝ v
    have hMoll_fd : HasFDerivAt (iteratedFDeriv ℝ j (mollify volume K g))
        (curryL_F (iteratedFDeriv ℝ (j + 1) (mollify volume K g) x₀)) x₀ := by
      have hD : HasFDerivAt (iteratedFDeriv ℝ j (mollify volume K g))
          (fderiv ℝ (iteratedFDeriv ℝ j (mollify volume K g)) x₀) x₀ :=
        (hMollCD.differentiable_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) x₀).hasFDerivAt
      have hS := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ)
        (f := mollify volume K g) (n := j)) x₀
      simp only [Function.comp_apply] at hS
      have hA := congrArg curryL_F hS
      rw [curryL_F.apply_symm_apply] at hA
      rwa [← hA] at hD
    have hLine : HasDerivAt (fun s : ℝ => x₀ + s • e) e 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s • e) ((1 : ℝ) • e) (0 : ℝ) :=
        (hasDerivAt_id' (0 : ℝ)).smul_const e
      rw [one_smul] at h1
      exact h1.const_add x₀
    have hMoll_at0 : HasFDerivAt (fun z => evF (iteratedFDeriv ℝ j (mollify volume K g) z))
        (evF.comp (curryL_F (iteratedFDeriv ℝ (j + 1) (mollify volume K g) x₀)))
        (x₀ + (0 : ℝ) • e) := by
      have hC := evF.hasFDerivAt.comp x₀ hMoll_fd
      rw [zero_smul, add_zero]
      exact hC
    have hLHS : HasDerivAt (fun s : ℝ => (iteratedFDeriv ℝ j (mollify volume K g) (x₀ + s • e)) w)
        ((iteratedFDeriv ℝ (j + 1) (mollify volume K g) x₀) v) 0 := by
      have hC := hMoll_at0.comp_hasDerivAt 0 hLine
      have hVal : (evF.comp (curryL_F (iteratedFDeriv ℝ (j + 1) (mollify volume K g) x₀))) e =
          (iteratedFDeriv ℝ (j + 1) (mollify volume K g) x₀) v := by
        dsimp only [evF, curryL_F, w, e]
        rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
          continuousMultilinearCurryLeftEquiv_apply, Fin.cons_self_tail]
      rwa [hVal] at hC
    let Ff : ℝ → Cartesian → F := fun s y =>
      (iteratedFDeriv ℝ j K ((x₀ + s • e) - y) w) • g y
    let F' : ℝ → Cartesian → F := fun s y =>
      (iteratedFDeriv ℝ (j + 1) K ((x₀ + s • e) - y) v) • g y
    have hEqInt (s : ℝ) : (iteratedFDeriv ℝ j (mollify volume K g) (x₀ + s • e)) w =
        ∫ y : Cartesian, Ff s y := by
      rw [ih (x₀ + s • e), ContinuousMultilinearMap.integral_apply (hIntegrable j (x₀ + s • e)) w]
      rfl
    let Vprod : ℝ := ∏ i : Fin (j + 1), ‖v i‖
    let R_loc : ℝ := ‖e‖ + a
    let bound : Cartesian → ℝ := (closedBall x₀ R_loc).indicator fun y => (M₁ * Vprod) * ‖g y‖
    have hBoundInt : Integrable bound volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        ((hg.integrableOn_isCompact (isCompact_closedBall x₀ R_loc)).norm.const_mul (M₁ * Vprod))
    have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (Ff s) volume :=
      Eventually.of_forall fun s =>
        ((evR.continuous.comp ((hK.continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable).smul hg.aestronglyMeasurable
    have hF_int : Integrable (Ff 0) volume := by
      have h0 : Ff 0 = fun y => evF ((iteratedFDeriv ℝ j K (x₀ - y)).smulRight (g y)) := by
        ext y; simp [Ff, evF]
      rw [h0]
      exact evF.integrable_comp (hIntegrable j x₀)
    have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
      ((evR1.continuous.comp ((hK.continuous_iteratedFDeriv (by simp)).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable).smul hg.aestronglyMeasurable
    have hBound : ∀ᵐ y ∂volume, ∀ s ∈ ball (0 : ℝ) 1, ‖F' s y‖ ≤ bound y := by
      refine Eventually.of_forall fun y s hs => ?_
      have hs1 : ‖s‖ ≤ 1 := (mem_ball_zero_iff.mp hs).le
      dsimp only [F', bound]
      by_cases hy : y ∈ closedBall x₀ R_loc
      · rw [indicator_of_mem hy, norm_smul, Real.norm_eq_abs]
        have hK_le : |iteratedFDeriv ℝ (j + 1) K ((x₀ + s • e) - y) v| ≤ M₁ * Vprod := by
          simpa only [Real.norm_eq_abs] using
            ((iteratedFDeriv ℝ (j + 1) K ((x₀ + s • e) - y)).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hBd₁ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        exact mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)
      · rw [indicator_of_notMem hy]
        have hy_gt : R_loc < ‖y - x₀‖ := not_le.mp (by simpa [mem_closedBall, dist_eq_norm] using hy)
        have hDist : a < ‖(x₀ + s • e) - y‖ := by
          have hTri : ‖y - x₀‖ ≤ ‖(x₀ + s • e) - y‖ + ‖s • e‖ := by
            calc
              ‖y - x₀‖ = ‖(y - (x₀ + s • e)) + s • e‖ := by congr 1; abel
              _ ≤ ‖y - (x₀ + s • e)‖ + ‖s • e‖ := norm_add_le _ _
              _ = ‖(x₀ + s • e) - y‖ + ‖s • e‖ := by rw [norm_sub_rev]
          have hse : ‖s • e‖ ≤ ‖e‖ := by
            rw [norm_smul]
            exact mul_le_of_le_one_left (norm_nonneg _) hs1
          dsimp only [R_loc] at hy_gt
          linarith
        rw [iteratedFDeriv_eq_zero_of_outside_tsupport hKa (j + 1) hDist,
          zero_apply, zero_smul, norm_zero]
    have hDeriv : ∀ᵐ y ∂volume, ∀ s ∈ ball (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => Ff u y) (F' s y) s := by
      refine Eventually.of_forall fun y s _ => ?_
      have hK_fd : HasFDerivAt (iteratedFDeriv ℝ j K)
          (curryL_R (iteratedFDeriv ℝ (j + 1) K ((x₀ + s • e) - y))) ((x₀ + s • e) - y) := by
        have hD : HasFDerivAt (iteratedFDeriv ℝ j K)
            (fderiv ℝ (iteratedFDeriv ℝ j K) ((x₀ + s • e) - y)) ((x₀ + s • e) - y) :=
          (hK.differentiable_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) ((x₀ + s • e) - y)).hasFDerivAt
        have hS := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := K) (n := j))
          ((x₀ + s • e) - y)
        simp only [Function.comp_apply] at hS
        have hA := congrArg curryL_R hS
        rw [curryL_R.apply_symm_apply] at hA
        rwa [← hA] at hD
      have hShift : HasDerivAt (fun u : ℝ => (x₀ + u • e) - y) e s := by
        have h1 : HasDerivAt (fun u : ℝ => u • e) ((1 : ℝ) • e) s :=
          (hasDerivAt_id' s).smul_const e
        rw [one_smul] at h1
        exact (h1.const_add x₀).sub_const y
      have hComp := (evR.hasFDerivAt.comp ((x₀ + s • e) - y) hK_fd).comp_hasDerivAt s hShift
      have hVal : (evR.comp (curryL_R (iteratedFDeriv ℝ (j + 1) K ((x₀ + s • e) - y)))) e =
          iteratedFDeriv ℝ (j + 1) K ((x₀ + s • e) - y) v := by
        dsimp only [evR, curryL_R, w, e]
        rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
          continuousMultilinearCurryLeftEquiv_apply, Fin.cons_self_tail]
      rw [hVal] at hComp
      exact hComp.smul_const (g y)
    have hRHS : HasDerivAt (fun s : ℝ => ∫ y : Cartesian, Ff s y) (∫ y : Cartesian, F' 0 y) 0 :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF_int hF'_meas
        hBound hBoundInt hDeriv).2
    have hFunEq : (fun s : ℝ => (iteratedFDeriv ℝ j (mollify volume K g) (x₀ + s • e)) w) =
        fun s : ℝ => ∫ y : Cartesian, Ff s y := funext hEqInt
    rw [hFunEq] at hLHS
    have hUniq := hLHS.unique hRHS
    rw [hUniq, ContinuousMultilinearMap.integral_apply (hIntegrable (j + 1) x₀) v]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [F']

private theorem iteratedFDeriv_mollify_smooth_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {K : Cartesian → ℝ} {a : ℝ} (_ha : 0 < a)
    (hK : ContDiff ℝ ∞ K) (hKsupp : HasCompactSupport K) (hKa : tsupport K ⊆ closedBall 0 a)
    {f : Cartesian → F} (hf : ContDiff ℝ ∞ f) :
    ∀ (j : ℕ) (x : Cartesian),
      iteratedFDeriv ℝ j (mollify volume K f) x = mollify volume K (iteratedFDeriv ℝ j f) x := by
  have hKc : Continuous K := hK.continuous
  intro j
  induction j with
  | zero =>
    intro x
    ext v
    have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
    subst hv
    rw [iteratedFDeriv_zero_apply]
    dsimp only [mollify]
    have hK_supp_x : HasCompactSupport (fun y : Cartesian => K (x - y)) :=
      hKsupp.comp_homeomorph (Homeomorph.subLeft x)
    have hInt : Integrable (fun y : Cartesian => K (x - y) • iteratedFDeriv ℝ 0 f y) volume :=
      ((hKc.comp (continuous_const.sub continuous_id)).smul
        (hf.continuous_iteratedFDeriv (by simp))).integrable_of_hasCompactSupport
          hK_supp_x.smul_right
    rw [ContinuousMultilinearMap.integral_apply hInt Fin.elim0]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro x₀
    have hMollCD : ContDiff ℝ ∞ (mollify volume K f) :=
      contDiff_mollify volume hK hKsupp hf.continuous.locallyIntegrable
    let curryL_F := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F
    have hTrans (g : Cartesian → SpatialJet Cartesian F j) (x : Cartesian) :
        mollify volume K g x = ∫ t : Cartesian, K t • g (x - t) := by
      dsimp only [mollify]
      simpa only [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun y : Cartesian => K (x - y) • g y) volume x).symm
    have hTrans1 (g : Cartesian → SpatialJet Cartesian F (j + 1)) (x : Cartesian) :
        mollify volume K g x = ∫ t : Cartesian, K t • g (x - t) := by
      dsimp only [mollify]
      simpa only [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun y : Cartesian => K (x - y) • g y) volume x).symm
    ext v
    let e : Cartesian := v 0
    let w : Fin j → Cartesian := Fin.tail v
    let evF : SpatialJet Cartesian F j →L[ℝ] F :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Cartesian) F w
    let evF1 : SpatialJet Cartesian F (j + 1) →L[ℝ] F :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => Cartesian) F v
    have hMoll_fd : HasFDerivAt (iteratedFDeriv ℝ j (mollify volume K f))
        (curryL_F (iteratedFDeriv ℝ (j + 1) (mollify volume K f) x₀)) x₀ := by
      have hD : HasFDerivAt (iteratedFDeriv ℝ j (mollify volume K f))
          (fderiv ℝ (iteratedFDeriv ℝ j (mollify volume K f)) x₀) x₀ :=
        (hMollCD.differentiable_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) x₀).hasFDerivAt
      have hS := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ)
        (f := mollify volume K f) (n := j)) x₀
      simp only [Function.comp_apply] at hS
      have hA := congrArg curryL_F hS
      rw [curryL_F.apply_symm_apply] at hA
      rwa [← hA] at hD
    have hLine : HasDerivAt (fun s : ℝ => x₀ + s • e) e 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s • e) ((1 : ℝ) • e) (0 : ℝ) :=
        (hasDerivAt_id' (0 : ℝ)).smul_const e
      rw [one_smul] at h1
      exact h1.const_add x₀
    have hMoll_at0 : HasFDerivAt (fun z => evF (iteratedFDeriv ℝ j (mollify volume K f) z))
        (evF.comp (curryL_F (iteratedFDeriv ℝ (j + 1) (mollify volume K f) x₀)))
        (x₀ + (0 : ℝ) • e) := by
      have hC := evF.hasFDerivAt.comp x₀ hMoll_fd
      rw [zero_smul, add_zero]
      exact hC
    have hLHS : HasDerivAt (fun s : ℝ => (iteratedFDeriv ℝ j (mollify volume K f) (x₀ + s • e)) w)
        ((iteratedFDeriv ℝ (j + 1) (mollify volume K f) x₀) v) 0 := by
      have hC := hMoll_at0.comp_hasDerivAt 0 hLine
      have hVal : (evF.comp (curryL_F (iteratedFDeriv ℝ (j + 1) (mollify volume K f) x₀))) e =
          (iteratedFDeriv ℝ (j + 1) (mollify volume K f) x₀) v := by
        dsimp only [evF, curryL_F, w, e]
        rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
          continuousMultilinearCurryLeftEquiv_apply, Fin.cons_self_tail]
      rwa [hVal] at hC
    let Ff : ℝ → Cartesian → F := fun s t =>
      K t • (iteratedFDeriv ℝ j f ((x₀ + s • e) - t) w)
    let F' : ℝ → Cartesian → F := fun s t =>
      K t • (iteratedFDeriv ℝ (j + 1) f ((x₀ + s • e) - t) v)
    have hIntBase (s : ℝ) :
        Integrable (fun t : Cartesian => K t • iteratedFDeriv ℝ j f ((x₀ + s • e) - t)) volume :=
      (hKc.smul ((hf.continuous_iteratedFDeriv (by simp)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hKsupp.smul_right
    have hEqInt (s : ℝ) : (iteratedFDeriv ℝ j (mollify volume K f) (x₀ + s • e)) w =
        ∫ t : Cartesian, Ff s t := by
      rw [ih (x₀ + s • e), hTrans _ (x₀ + s • e),
        ContinuousMultilinearMap.integral_apply (hIntBase s) w]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [Ff]
    let Vprod : ℝ := ∏ i : Fin (j + 1), ‖v i‖
    let R_loc : ℝ := ‖e‖ + a
    have hNE : (closedBall x₀ R_loc).Nonempty :=
      ⟨x₀, mem_closedBall_self (add_nonneg (norm_nonneg _) _ha.le)⟩
    obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall x₀ R_loc).exists_isMaxOn hNE
      (hf.continuous_iteratedFDeriv (by simp)).norm.continuousOn
    let M : ℝ := ‖iteratedFDeriv ℝ (j + 1) f z₀‖
    have hK_int : Integrable (fun t : Cartesian => ‖K t‖) volume :=
      hKc.norm.integrable_of_hasCompactSupport hKsupp.norm
    have hBoundInt : Integrable (fun t : Cartesian => ‖K t‖ * (M * Vprod)) volume :=
      hK_int.mul_const (M * Vprod)
    have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (Ff s) volume :=
      Eventually.of_forall fun s =>
        (hKc.smul (evF.continuous.comp ((hf.continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.sub continuous_id)))).aestronglyMeasurable
    have hF_int : Integrable (Ff 0) volume := by
      have h0 : Ff 0 = fun t => evF (K t • iteratedFDeriv ℝ j f ((x₀ + (0 : ℝ) • e) - t)) := by
        ext t; simp [Ff, evF]
      rw [h0]
      exact evF.integrable_comp (hIntBase 0)
    have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
      (hKc.smul (evF1.continuous.comp ((hf.continuous_iteratedFDeriv (by simp)).comp
        (continuous_const.sub continuous_id)))).aestronglyMeasurable
    have hBound : ∀ᵐ t ∂volume, ∀ s ∈ ball (0 : ℝ) 1, ‖F' s t‖ ≤ ‖K t‖ * (M * Vprod) := by
      refine Eventually.of_forall fun t s hs => ?_
      have hs1 : ‖s‖ ≤ 1 := (mem_ball_zero_iff.mp hs).le
      by_cases ht : t ∈ closedBall (0 : Cartesian) a
      · have hxt : (x₀ + s • e) - t ∈ closedBall x₀ R_loc := by
          rw [mem_closedBall, dist_eq_norm]
          calc
            ‖(x₀ + s • e) - t - x₀‖ = ‖s • e - t‖ := by congr 1; abel
            _ ≤ ‖s • e‖ + ‖t‖ := norm_sub_le _ _
            _ ≤ ‖e‖ + a := add_le_add
                (by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hs1)
                (mem_closedBall_zero_iff.mp ht)
        dsimp only [F']
        rw [norm_smul]
        have hF_le : ‖iteratedFDeriv ℝ (j + 1) f ((x₀ + s • e) - t) v‖ ≤ M * Vprod :=
          ((iteratedFDeriv ℝ (j + 1) f ((x₀ + s • e) - t)).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hz₀ hxt) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        exact mul_le_mul_of_nonneg_left hF_le (norm_nonneg _)
      · have hKt : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKa hm)
        dsimp only [F']
        rw [hKt, zero_smul, norm_zero]
        exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    have hDeriv : ∀ᵐ t ∂volume, ∀ s ∈ ball (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => Ff u t) (F' s t) s := by
      refine Eventually.of_forall fun t s _ => ?_
      have hDf : HasFDerivAt (iteratedFDeriv ℝ j f)
          (curryL_F (iteratedFDeriv ℝ (j + 1) f ((x₀ + s • e) - t))) ((x₀ + s • e) - t) := by
        have hD : HasFDerivAt (iteratedFDeriv ℝ j f)
            (fderiv ℝ (iteratedFDeriv ℝ j f) ((x₀ + s • e) - t)) ((x₀ + s • e) - t) :=
          (hf.differentiable_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) ((x₀ + s • e) - t)).hasFDerivAt
        have hS := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := f) (n := j))
          ((x₀ + s • e) - t)
        simp only [Function.comp_apply] at hS
        have hA := congrArg curryL_F hS
        rw [curryL_F.apply_symm_apply] at hA
        rwa [← hA] at hD
      have hShift : HasDerivAt (fun u : ℝ => (x₀ + u • e) - t) e s := by
        have h1 : HasDerivAt (fun u : ℝ => u • e) ((1 : ℝ) • e) s :=
          (hasDerivAt_id' s).smul_const e
        rw [one_smul] at h1
        exact (h1.const_add x₀).sub_const t
      have hComp := (evF.hasFDerivAt.comp ((x₀ + s • e) - t) hDf).comp_hasDerivAt s hShift
      have hVal : (evF.comp (curryL_F (iteratedFDeriv ℝ (j + 1) f ((x₀ + s • e) - t)))) e =
          iteratedFDeriv ℝ (j + 1) f ((x₀ + s • e) - t) v := by
        dsimp only [evF, curryL_F, w, e]
        rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
          continuousMultilinearCurryLeftEquiv_apply, Fin.cons_self_tail]
      rw [hVal] at hComp
      exact hComp.const_smul (K t)
    have hRHS : HasDerivAt (fun s : ℝ => ∫ t : Cartesian, Ff s t) (∫ t : Cartesian, F' 0 t) 0 :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF_int hF'_meas
        hBound hBoundInt hDeriv).2
    have hFunEq : (fun s : ℝ => (iteratedFDeriv ℝ j (mollify volume K f) (x₀ + s • e)) w) =
        fun s : ℝ => ∫ t : Cartesian, Ff s t := funext hEqInt
    rw [hFunEq] at hLHS
    have hUniq := hLHS.unique hRHS
    have hInt1 : Integrable (fun t : Cartesian => K t • iteratedFDeriv ℝ (j + 1) f (x₀ - t)) volume :=
      (hKc.smul ((hf.continuous_iteratedFDeriv (by simp)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hKsupp.smul_right
    rw [hUniq, hTrans1 _ x₀, ContinuousMultilinearMap.integral_apply hInt1 v]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [F']

/-! ### Smooth radial shell cutoff and radial contraction interpolation -/

private def shellCutoff (s t : ℝ) : Cartesian → ℝ :=
  let δ : ℝ := (t - s) / 4
  mollify volume (scaledBump δ) ((ball (0 : Cartesian) (s + 2 * δ)).indicator fun _ => (1 : ℝ))

private theorem shellCutoff_contDiff {s t : ℝ} (_hs : 0 < s) (hst : s < t) :
    ContDiff ℝ ∞ (shellCutoff s t) := by
  let δ : ℝ := (t - s) / 4
  have hδ : 0 < δ := div_pos (sub_pos.mpr hst) (by norm_num)
  have hLoc : LocallyIntegrable ((ball (0 : Cartesian) (s + 2 * δ)).indicator fun _ => (1 : ℝ)) volume :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (μ := volume) (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)))).locallyIntegrable
  exact contDiff_mollify volume (scaledBump_contDiff δ)
    (scaledBump_hasCompactSupport hδ) hLoc

private theorem shellCutoff_nonneg {s t : ℝ} (_hs : 0 < s) (hst : s < t) (x : Cartesian) :
    0 ≤ shellCutoff s t x := by
  let δ : ℝ := (t - s) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine integral_nonneg fun y => ?_
  dsimp only
  rw [smul_eq_mul]
  refine mul_nonneg (scaledBump_nonneg hδ _) ?_
  by_cases hy : y ∈ ball (0 : Cartesian) (s + 2 * δ)
  · rw [indicator_of_mem hy]; exact zero_le_one
  · rw [indicator_of_notMem hy]

private theorem shellCutoff_le_one {s t : ℝ} (_hs : 0 < s) (hst : s < t) (x : Cartesian) :
    shellCutoff s t x ≤ 1 := by
  let δ : ℝ := (t - s) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hInt : Integrable (fun y : Cartesian =>
      scaledBump δ (x - y) *
        (ball (0 : Cartesian) (s + 2 * δ)).indicator (fun _ => (1 : ℝ)) y) volume := by
    have hCont : Continuous (fun y : Cartesian => scaledBump δ (x - y)) :=
      (scaledBump_contDiff δ).continuous.comp (continuous_const.sub continuous_id)
    have hSupp : HasCompactSupport (fun y : Cartesian => scaledBump δ (x - y)) :=
      (scaledBump_hasCompactSupport hδ).comp_homeomorph (Homeomorph.subLeft x)
    have hBdd : Integrable (fun y : Cartesian =>
        (ball (0 : Cartesian) (s + 2 * δ)).indicator (fun _ => (1 : ℝ)) y *
          scaledBump δ (x - y)) volume :=
      (hCont.integrable_of_hasCompactSupport hSupp).bdd_mul
        ((measurable_const.indicator measurableSet_ball).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          by_cases hy : y ∈ ball (0 : Cartesian) (s + 2 * δ)
          · rw [indicator_of_mem hy, norm_one]
          · rw [indicator_of_notMem hy, norm_zero]; exact zero_le_one)
    simpa only [mul_comm] using hBdd
  have hBump : Integrable (fun y : Cartesian => scaledBump δ (x - y)) volume :=
    ((scaledBump_contDiff δ).continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      ((scaledBump_hasCompactSupport hδ).comp_homeomorph (Homeomorph.subLeft x))
  calc
    shellCutoff s t x
      ≤ ∫ y : Cartesian, scaledBump δ (x - y) := by
        refine integral_mono hInt hBump fun y => ?_
        dsimp only
        rw [smul_eq_mul]
        by_cases hy : y ∈ ball (0 : Cartesian) (s + 2 * δ)
        · rw [indicator_of_mem hy, mul_one]
        · rw [indicator_of_notMem hy, mul_zero]; exact scaledBump_nonneg hδ _
    _ = ∫ z : Cartesian, scaledBump δ z := integral_sub_left_eq_self _ volume x
    _ = 1 := scaledBump_integral hδ

private theorem shellCutoff_eq_one {s t : ℝ} (_hs : 0 < s) (hst : s < t)
    {x : Cartesian} (hx : x ∈ closedBall (0 : Cartesian) s) :
    shellCutoff s t x = 1 := by
  let δ : ℝ := (t - s) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hEq : (fun y : Cartesian =>
      scaledBump δ (x - y) *
        (ball (0 : Cartesian) (s + 2 * δ)).indicator (fun _ => (1 : ℝ)) y) =
      fun y => scaledBump δ (x - y) := by
    ext y
    by_cases hxy : x - y ∈ closedBall (0 : Cartesian) δ
    · have hy : y ∈ ball (0 : Cartesian) (s + 2 * δ) := by
        rw [mem_ball_zero_iff]
        calc
          ‖y‖ = ‖x - (x - y)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
          _ ≤ s + δ := add_le_add (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hxy)
          _ < s + 2 * δ := by linarith
      simp [indicator_of_mem hy]
    · have hGt : δ < ‖x - y‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hxy)
      have h0 : scaledBump δ (x - y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm =>
          (not_le.mpr hGt) (mem_closedBall_zero_iff.mp (scaledBump_tsupport hδ hm))
      simp [h0]
  dsimp only [shellCutoff]
  simp only [mollify, smul_eq_mul] at hEq ⊢
  rw [hEq, integral_sub_left_eq_self (scaledBump δ) volume x, scaledBump_integral hδ]

private theorem shellCutoff_tsupport {s t : ℝ} (_hs : 0 < s) (hst : s < t) :
    tsupport (shellCutoff s t) ⊆ ball (0 : Cartesian) t ∧
    HasCompactSupport (shellCutoff s t) := by
  let δ : ℝ := (t - s) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hSubCl : tsupport (shellCutoff s t) ⊆ closedBall (0 : Cartesian) (s + 3 * δ) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra! hGt
    apply hx
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    change scaledBump δ (x - y) •
      (ball (0 : Cartesian) (s + 2 * δ)).indicator (fun _ => (1 : ℝ)) y = 0
    rw [smul_eq_mul]
    by_cases hy : y ∈ ball (0 : Cartesian) (s + 2 * δ)
    · have hDist : δ < ‖x - y‖ := by
        have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
        linarith [mem_ball_zero_iff.mp hy]
      have h0 : scaledBump δ (x - y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm =>
          (not_le.mpr hDist) (mem_closedBall_zero_iff.mp (scaledBump_tsupport hδ hm))
      rw [indicator_of_mem hy, h0, zero_mul]
    · rw [indicator_of_notMem hy, mul_zero]
  have hSubOpen : closedBall (0 : Cartesian) (s + 3 * δ) ⊆ ball (0 : Cartesian) t := fun x hx => by
    rw [mem_ball_zero_iff]
    have hx' : ‖x‖ ≤ s + 3 * δ := mem_closedBall_zero_iff.mp hx
    dsimp [δ] at hx'
    linarith
  exact ⟨hSubCl.trans hSubOpen,
    (isCompact_closedBall (0 : Cartesian) (s + 3 * δ)).of_isClosed_subset
      (isClosed_tsupport _) hSubCl⟩

private theorem shellCutoff_iteratedFDeriv_norm_le (j : ℕ) :
    ∃ C ≥ 0, ∀ {s t : ℝ}, 0 < s → s < t → ∀ (x : Cartesian),
      ‖iteratedFDeriv ℝ j (shellCutoff s t) x‖ ≤ C * (t - s) ^ (-(j : ℝ)) := by
  obtain ⟨C₀, hC₀, hL1⟩ := scaledBump_iteratedFDeriv_l1 j
  refine ⟨C₀ * (4 : ℝ) ^ j, by positivity, fun {s t} _hs hst x => ?_⟩
  let δ : ℝ := (t - s) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let g : Cartesian → ℝ := (ball (0 : Cartesian) (s + 2 * δ)).indicator fun _ => (1 : ℝ)
  have hg : LocallyIntegrable g volume :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (μ := volume) (hs := measure_ball_lt_top.ne) (C := (1 : ℝ)))).locallyIntegrable
  have hEq := iteratedFDeriv_mollify_kernel_eq hδ (scaledBump_contDiff δ)
    (scaledBump_tsupport hδ) hg j x
  change ‖iteratedFDeriv ℝ j (shellCutoff s t) x‖ ≤ _
  have hShellEq : shellCutoff s t = mollify volume (scaledBump δ) g := rfl
  rw [hShellEq, hEq]
  have hInt1 : Integrable (fun y : Cartesian =>
      (iteratedFDeriv ℝ j (scaledBump δ) (x - y)).smulRight (g y)) volume := by
    have hCont : Continuous (fun z : Cartesian => iteratedFDeriv ℝ j (scaledBump δ) z) :=
      (scaledBump_contDiff δ).continuous_iteratedFDeriv (by simp)
    have hSupp : HasCompactSupport (fun y : Cartesian => iteratedFDeriv ℝ j (scaledBump δ) (x - y)) := by
      have hS0 : HasCompactSupport (iteratedFDeriv ℝ j (scaledBump δ)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ) fun z hz => by
          by_contra hNot
          apply hz
          exact iteratedFDeriv_eq_zero_of_outside_tsupport (scaledBump_tsupport hδ) j
            (not_le.mp (by simpa [mem_closedBall_zero_iff] using hNot))
      exact hS0.comp_homeomorph (Homeomorph.subLeft x)
    have hMeas : AEStronglyMeasurable (fun y : Cartesian =>
        (iteratedFDeriv ℝ j (scaledBump δ) (x - y)).smulRight (g y)) volume :=
      (smulRightBilin j ℝ).continuous₂.comp_aestronglyMeasurable₂
        (hCont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        hg.aestronglyMeasurable
    have hDom : Integrable (fun y : Cartesian => ‖iteratedFDeriv ℝ j (scaledBump δ) (x - y)‖) volume :=
      (hCont.comp (continuous_const.sub continuous_id)).norm.integrable_of_hasCompactSupport hSupp.norm
    exact hDom.mono' hMeas (Eventually.of_forall fun y => by
      refine (norm_smulRightBilin_le j _ _).trans ?_
      have hgy : ‖g y‖ ≤ 1 := by
        by_cases hy : y ∈ ball (0 : Cartesian) (s + 2 * δ) <;> simp [g, hy]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hgy (norm_nonneg _))
  have hInt2 : Integrable (fun y : Cartesian =>
      ‖iteratedFDeriv ℝ j (scaledBump δ) (x - y)‖) volume := by
    have hCont : Continuous (fun z : Cartesian => iteratedFDeriv ℝ j (scaledBump δ) z) :=
      (scaledBump_contDiff δ).continuous_iteratedFDeriv (by simp)
    have hSupp : HasCompactSupport (fun y : Cartesian => iteratedFDeriv ℝ j (scaledBump δ) (x - y)) := by
      have hS0 : HasCompactSupport (iteratedFDeriv ℝ j (scaledBump δ)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ) fun z hz => by
          by_contra hNot
          apply hz
          exact iteratedFDeriv_eq_zero_of_outside_tsupport (scaledBump_tsupport hδ) j
            (not_le.mp (by simpa [mem_closedBall_zero_iff] using hNot))
      exact hS0.comp_homeomorph (Homeomorph.subLeft x)
    exact (hCont.comp (continuous_const.sub continuous_id)).norm.integrable_of_hasCompactSupport hSupp.norm
  calc
    ‖∫ y : Cartesian, (iteratedFDeriv ℝ j (scaledBump δ) (x - y)).smulRight (g y)‖
      ≤ ∫ y : Cartesian, ‖(iteratedFDeriv ℝ j (scaledBump δ) (x - y)).smulRight (g y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : Cartesian, ‖iteratedFDeriv ℝ j (scaledBump δ) (x - y)‖ := by
        refine integral_mono hInt1.norm hInt2 fun y => ?_
        refine (norm_smulRightBilin_le j _ _).trans ?_
        have hgy : ‖g y‖ ≤ 1 := by
          by_cases hy : y ∈ ball (0 : Cartesian) (s + 2 * δ) <;> simp [g, hy]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hgy (norm_nonneg _)
    _ = ∫ z : Cartesian, ‖iteratedFDeriv ℝ j (scaledBump δ) z‖ :=
        integral_sub_left_eq_self (fun z : Cartesian => ‖iteratedFDeriv ℝ j (scaledBump δ) z‖) volume x
    _ ≤ C₀ * δ ^ (-(j : ℝ)) := hL1 hδ
    _ = (C₀ * (4 : ℝ) ^ j) * (t - s) ^ (-(j : ℝ)) := by
        have hδEq : δ = (t - s) * (4 : ℝ)⁻¹ := by dsimp [δ]; ring
        rw [hδEq, Real.mul_rpow (sub_nonneg.mpr hst.le) (by positivity),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
          Real.rpow_natCast]
        ring

private theorem shellCutoff_holderData (m : ℕ) {R_top β : ℝ} (_hRtop : 0 < R_top)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C ≥ 0, ∀ {s t : ℝ}, 0 < s → s < t → t ≤ R_top →
      HolderData (ball (0 : Cartesian) t) (shellCutoff s t) m β
        (C * (t - s) ^ (-((m + 1 : ℕ) : ℝ))) := by
  have hExDer : ∃ C_der : Fin (m + 2) → ℝ,
      ∀ j : Fin (m + 2), 0 ≤ C_der j ∧
        ∀ {s t : ℝ}, 0 < s → s < t → ∀ (x : Cartesian),
          ‖iteratedFDeriv ℝ j.1 (shellCutoff s t) x‖ ≤ C_der j * (t - s) ^ (-(j.1 : ℝ)) := by
    choose C_f hC_f using fun j : Fin (m + 2) => shellCutoff_iteratedFDeriv_norm_le j.1
    exact ⟨C_f, fun j => ⟨(hC_f j).1, fun hs hst x => (hC_f j).2 hs hst x⟩⟩
  obtain ⟨C_der, hC_der⟩ := hExDer
  let C_max : ℝ := ∑ j : Fin (m + 2), C_der j * (max 1 R_top) ^ (m + 1)
  have hC_max_nn : 0 ≤ C_max :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hC_der j).1 (pow_nonneg (by positivity) _)
  let C_tot : ℝ := ((m + 1 : ℕ) + max 1 (2 * R_top)) * C_max
  refine ⟨C_tot, mul_nonneg (by positivity) hC_max_nn, fun {s t} hs hst htTop => ?_⟩
  have hΔ : 0 < t - s := sub_pos.mpr hst
  have hΔTop : t - s ≤ max 1 R_top := by
    have : t - s ≤ R_top := by linarith
    exact this.trans (le_max_right 1 R_top)
  have htPos : 0 < t := hs.trans hst
  have hDer : ∀ j ≤ m + 1, ∀ x ∈ closedBall (0 : Cartesian) t,
      ‖iteratedFDeriv ℝ j (shellCutoff s t) x‖ ≤
        C_max * (t - s) ^ (-((m + 1 : ℕ) : ℝ)) := by
    intro j hj x _
    let i : Fin (m + 2) := ⟨j, Nat.lt_succ_iff.mpr hj⟩
    have h1 := (hC_der i).2 hs hst x
    have hPowEq : (t - s) ^ (-(j : ℝ)) =
        (t - s) ^ ((m + 1 - j : ℕ) : ℝ) * (t - s) ^ (-((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hΔ]
      congr 1
      have hj' : (j : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast hj
      rw [Nat.cast_sub hj]; push_cast; ring
    have hPowLe : (t - s) ^ ((m + 1 - j : ℕ) : ℝ) ≤ (max 1 R_top) ^ (m + 1) := by
      rw [Real.rpow_natCast]
      calc
        (t - s) ^ (m + 1 - j) ≤ (max 1 R_top) ^ (m + 1 - j) :=
          pow_le_pow_left₀ hΔ.le hΔTop _
        _ ≤ (max 1 R_top) ^ (m + 1) :=
          pow_le_pow_right₀ (le_max_left 1 R_top) (Nat.sub_le (m + 1) j)
    have hCi_le : C_der i * (max 1 R_top) ^ (m + 1) ≤ C_max :=
      Finset.single_le_sum (fun a _ => mul_nonneg (hC_der a).1 (pow_nonneg (by positivity) _))
        (Finset.mem_univ i)
    calc
      ‖iteratedFDeriv ℝ j (shellCutoff s t) x‖ ≤ C_der i * (t - s) ^ (-(j : ℝ)) := h1
      _ = (C_der i * (t - s) ^ ((m + 1 - j : ℕ) : ℝ)) * (t - s) ^ (-((m + 1 : ℕ) : ℝ)) := by
          rw [hPowEq]; ring
      _ ≤ (C_der i * (max 1 R_top) ^ (m + 1)) * (t - s) ^ (-((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hPowLe (hC_der i).1)
            (Real.rpow_nonneg hΔ.le _)
      _ ≤ C_max * (t - s) ^ (-((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hCi_le (Real.rpow_nonneg hΔ.le _)
  have hHd := holderData_of_smooth_bound htPos htTop hβ₀.le hβ₁.le
    (shellCutoff_contDiff hs hst) (mul_nonneg hC_max_nn (Real.rpow_nonneg hΔ.le _)) hDer
  simpa only [C_tot, mul_assoc] using hHd

/-! ### Radial contraction interpolation on `closedBall 0 t` -/

private theorem l2Norm_ball_le_univ_translate {F : Type*} [NormedAddCommGroup F]
    {g : Cartesian → F} (hg : AEStronglyMeasurable g volume) (s : Set Cartesian) (z : Cartesian) :
    eLpNorm (fun y : Cartesian => g (z - y)) 2 (volume.restrict s) ≤ eLpNorm g 2 volume := by
  calc
    eLpNorm (fun y : Cartesian => g (z - y)) 2 (volume.restrict s)
      ≤ eLpNorm (fun y : Cartesian => g (z - y)) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm g 2 volume := by
        have hw : MeasurePreserving (fun y : Cartesian => z - y) volume volume :=
          (volume : Measure Cartesian).measurePreserving_sub_left z
        exact eLpNorm_comp_measurePreserving hg hw

private theorem l2Norm_mul_le_l2Norm_mul_l2Norm {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {μ : Measure Cartesian} {f : Cartesian → F} {g : Cartesian → G}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ y : Cartesian, ‖f y‖ * ‖g y‖ ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hfN : MemLp (fun y => ‖f y‖) 2 μ := hf.norm
  have hgN : MemLp (fun y => ‖g y‖) 2 μ := hg.norm
  let fLp : Lp ℝ 2 μ := hfN.toLp (fun y => ‖f y‖)
  let gLp : Lp ℝ 2 μ := hgN.toLp (fun y => ‖g y‖)
  have hInn : ∫ y : Cartesian, ‖f y‖ * ‖g y‖ ∂μ = ⟪fLp, gLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfN.coeFn_toLp, hgN.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hCS : |⟪fLp, gLp⟫_ℝ| ≤ ‖fLp‖ * ‖gLp‖ := by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) fLp gLp
  have hNormF : ‖fLp‖ = (eLpNorm f 2 μ).toReal := by
    rw [Lp.norm_toLp, eLpNorm_norm]
  have hNormG : ‖gLp‖ = (eLpNorm g 2 μ).toReal := by
    rw [Lp.norm_toLp, eLpNorm_norm]
  calc
    ∫ y : Cartesian, ‖f y‖ * ‖g y‖ ∂μ ≤ |⟪fLp, gLp⟫_ℝ| := by
        rw [hInn]; exact le_abs_self _
    _ ≤ ‖fLp‖ * ‖gLp‖ := hCS
    _ = (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by rw [hNormF, hNormG]

private theorem radial_interpolation_mollified_l2_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {m j : ℕ} (hj : j ≤ m)
    {C_bump : ℝ} (hC_bump : ∀ {l : ℝ}, 0 < l →
      l2Norm univ (iteratedFDeriv ℝ j (scaledBump l)) ≤ C_bump * l ^ (-(j : ℝ) - 3 / 2))
    (hC_nn : 0 ≤ C_bump) {t l : ℝ} (_ht : 0 < t) (hl : 0 < l) (hl_one : l ≤ 1)
    {w : Cartesian → F} (hw : ContDiff ℝ ∞ w) (hw_lp : MemLp w 2 (volume.restrict (ball 0 t)))
    {z : Cartesian} (hz_norm : ‖z‖ ≤ t - 2 * l) :
    ‖mollify volume (scaledBump l) (iteratedFDeriv ℝ j w) z‖ ≤
      C_bump * l ^ (-((m + 2 : ℕ) : ℝ)) * l2Norm (ball 0 t) w := by
  let K := scaledBump l
  have hEq1 := (iteratedFDeriv_mollify_smooth_eq hl (scaledBump_contDiff l)
    (scaledBump_hasCompactSupport hl) (scaledBump_tsupport hl) hw j z).symm
  have hEq2 := iteratedFDeriv_mollify_kernel_eq hl (scaledBump_contDiff l)
    (scaledBump_tsupport hl) hw.continuous.locallyIntegrable j z
  rw [hEq1, hEq2]
  have hVanish : ∀ y ∉ ball (0 : Cartesian) t,
      (iteratedFDeriv ℝ j K (z - y)).smulRight (w y) = 0 := fun y hy => by
    have hyNorm : t ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hy)
    have hDist : l < ‖z - y‖ := by
      have h1 : ‖y‖ - ‖z‖ ≤ ‖z - y‖ := by
        simpa only [norm_sub_rev] using norm_sub_norm_le y z
      linarith
    rw [iteratedFDeriv_eq_zero_of_outside_tsupport (scaledBump_tsupport hl) j hDist]
    ext v; simp
  have hSetInt : (∫ y : Cartesian, (iteratedFDeriv ℝ j K (z - y)).smulRight (w y)) =
      ∫ y in ball (0 : Cartesian) t, (iteratedFDeriv ℝ j K (z - y)).smulRight (w y) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hVanish).symm
  rw [hSetInt]
  have hK_cont : Continuous (fun y : Cartesian => iteratedFDeriv ℝ j K (z - y)) :=
    ((scaledBump_contDiff l).continuous_iteratedFDeriv (by simp)).comp
      (continuous_const.sub continuous_id)
  have hK_mem : MemLp (fun y : Cartesian => iteratedFDeriv ℝ j K (z - y)) 2
      (volume.restrict (ball 0 t)) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Cartesian) t)) :=
      ⟨by simp [measure_ball_lt_top]⟩
    obtain ⟨MK, _, hMK⟩ := sup_iteratedFDeriv_of_tsupport hl (scaledBump_contDiff l)
      (scaledBump_tsupport hl) j
    exact MemLp.of_bound hK_cont.aestronglyMeasurable MK (Eventually.of_forall fun y => hMK _)
  have hIntKer : IntegrableOn (fun y : Cartesian => ‖iteratedFDeriv ℝ j K (z - y)‖ * ‖w y‖)
      (ball 0 t) volume :=
    hK_mem.norm.integrable_mul hw_lp.norm
  have hIntLHS : IntegrableOn (fun y : Cartesian => (iteratedFDeriv ℝ j K (z - y)).smulRight (w y))
      (ball 0 t) volume := by
    refine hIntKer.mono' ((smulRightBilin j F).continuous₂.comp_aestronglyMeasurable₂
      hK_cont.aestronglyMeasurable hw_lp.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    exact norm_smulRightBilin_le j _ _
  have hL2K : (eLpNorm (fun y : Cartesian => iteratedFDeriv ℝ j K (z - y)) 2
      (volume.restrict (ball 0 t))).toReal ≤ C_bump * l ^ (-(j : ℝ) - 3 / 2) := by
    have hM1 := l2Norm_ball_le_univ_translate (g := iteratedFDeriv ℝ j K)
      (((scaledBump_contDiff l).continuous_iteratedFDeriv (by simp) :
        Continuous (iteratedFDeriv ℝ j K)).aestronglyMeasurable)
      (ball (0 : Cartesian) t) z
    have hTopNe : eLpNorm (iteratedFDeriv ℝ j K) 2 volume ≠ ⊤ := by
      have hSupp : HasCompactSupport (iteratedFDeriv ℝ j K) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 l) fun u hu => by
          by_contra hNot
          apply hu
          exact iteratedFDeriv_eq_zero_of_outside_tsupport (scaledBump_tsupport hl) j
            (not_le.mp (by simpa [mem_closedBall_zero_iff] using hNot))
      exact (((scaledBump_contDiff l).continuous_iteratedFDeriv (by simp)).memLp_of_hasCompactSupport
        hSupp).eLpNorm_ne_top
    have hCB := hC_bump hl
    rw [l2Norm, Measure.restrict_univ] at hCB
    exact (ENNReal.toReal_mono hTopNe hM1).trans hCB
  have hPow_le : l ^ (-(j : ℝ) - 3 / 2) ≤ l ^ (-((m + 2 : ℕ) : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_ge hl hl_one ?_
    have hj' : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
    push_cast; linarith
  calc
    ‖∫ y in ball (0 : Cartesian) t, (iteratedFDeriv ℝ j K (z - y)).smulRight (w y)‖
      ≤ ∫ y in ball (0 : Cartesian) t, ‖(iteratedFDeriv ℝ j K (z - y)).smulRight (w y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in ball (0 : Cartesian) t, ‖iteratedFDeriv ℝ j K (z - y)‖ * ‖w y‖ :=
        integral_mono hIntLHS.norm hIntKer fun y => norm_smulRightBilin_le j _ _
    _ ≤ (eLpNorm (fun y : Cartesian => iteratedFDeriv ℝ j K (z - y)) 2
          (volume.restrict (ball 0 t))).toReal * l2Norm (ball 0 t) w :=
        l2Norm_mul_le_l2Norm_mul_l2Norm hK_mem hw_lp
    _ ≤ (C_bump * l ^ (-(j : ℝ) - 3 / 2)) * l2Norm (ball 0 t) w :=
        mul_le_mul_of_nonneg_right hL2K (by dsimp [l2Norm]; positivity)
    _ ≤ (C_bump * l ^ (-((m + 2 : ℕ) : ℝ))) * l2Norm (ball 0 t) w :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPow_le hC_nn)
          (by dsimp [l2Norm]; positivity)
    _ = C_bump * l ^ (-((m + 2 : ℕ) : ℝ)) * l2Norm (ball 0 t) w := rfl

private theorem radial_interpolation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (m : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C_I ≥ 0, ∀ {r t l : ℝ}, 0 < r → r ≤ t → 0 < l → l ≤ min (1 / 2) (r / 4) →
      ∀ (w : Cartesian → F) (hw : ContDiff ℝ ∞ w),
        MemLp w 2 (volume.restrict (ball 0 t)) →
        ∀ j ≤ m, ∀ x ∈ closedBall (0 : Cartesian) t,
          ‖iteratedFDeriv ℝ j w x‖ ≤
            3 * l ^ β * (jetsBall w m t hw).holderNorm β +
              C_I * l ^ (-((m + 2 : ℕ) : ℝ)) * l2Norm (ball 0 t) w := by
  have hExBump : ∃ C_bump : Fin (m + 1) → ℝ,
      ∀ j : Fin (m + 1), 0 ≤ C_bump j ∧
        ∀ {l : ℝ} (hl : 0 < l),
          l2Norm univ (iteratedFDeriv ℝ j.1 (scaledBump l)) ≤ C_bump j * l ^ (-(j.1 : ℝ) - 3 / 2) := by
    choose C_f hC_f using fun j : Fin (m + 1) => scaledBump_iteratedFDeriv_l2 j.1
    exact ⟨C_f, fun j => ⟨(hC_f j).1, fun hl => (hC_f j).2 hl⟩⟩
  obtain ⟨C_bump, hC_bump⟩ := hExBump
  let C_I : ℝ := ∑ j : Fin (m + 1), C_bump j
  have hCI_nn : 0 ≤ C_I := Finset.sum_nonneg fun j _ => (hC_bump j).1
  refine ⟨C_I, hCI_nn, fun {r t l} hr hrt hl hl_bd w hw hw_lp j hj x hx => ?_⟩
  have ht : 0 < t := hr.trans_le hrt
  have hl_half : l ≤ 1 / 2 := hl_bd.trans (min_le_left _ _)
  have hl_r4 : l ≤ r / 4 := hl_bd.trans (min_le_right _ _)
  have hl_one : l ≤ 1 := hl_half.trans (by norm_num)
  have h2l_one : 2 * l ≤ 1 := by linarith
  have h2lt : 2 * l / t ≤ 1 / 2 := by
    have : 2 * l ≤ t / 2 := by linarith
    exact (div_le_iff₀ ht).mpr (by linarith)
  let c : ℝ := 1 - 2 * l / t
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_le1 : c ≤ 1 := by dsimp [c]; linarith [div_nonneg (by positivity : 0 ≤ 2 * l) ht.le]
  let z : Cartesian := c • x
  have hz_norm : ‖z‖ ≤ t - 2 * l := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    calc
      (1 - 2 * l / t) * ‖x‖ ≤ (1 - 2 * l / t) * t :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hc_pos.le
      _ = t - 2 * l := by field_simp [ht.ne']
  have hz_mem : z ∈ closedBall (0 : Cartesian) t := by
    rw [mem_closedBall_zero_iff]; linarith
  have hxz_dist : dist x z ≤ 2 * l := by
    rw [dist_eq_norm]
    have hSub : x - z = (2 * l / t) • x := by
      dsimp [z, c]; rw [sub_smul, one_smul]; abel
    rw [hSub, norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) ht.le)]
    calc
      (2 * l / t) * ‖x‖ ≤ (2 * l / t) * t :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (div_nonneg (by positivity) ht.le)
      _ = 2 * l := by field_simp [ht.ne']
  let X : ℝ := (jetsBall w m t hw).holderNorm β
  have hX_nn : 0 ≤ X := holderNorm_jetsBall_nonneg w m hw
  have hPow2l : (2 * l) ^ β ≤ 2 * l ^ β := by
    rw [Real.mul_rpow (by norm_num) hl.le]
    have h2β : (2 : ℝ) ^ β ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ₁.le
    exact mul_le_mul_of_nonneg_right h2β (Real.rpow_nonneg hl.le _)
  have hOsc : ∀ {a b : Cartesian}, a ∈ closedBall (0 : Cartesian) t →
      b ∈ closedBall (0 : Cartesian) t → dist a b ≤ 2 * l →
      ‖iteratedFDeriv ℝ j w a - iteratedFDeriv ℝ j w b‖ ≤ 2 * l ^ β * X := by
    intro a b ha hb hDist
    by_cases hjm : j = m
    · have hSub := norm_iteratedFDeriv_sub_le_holderNorm (m := m) ht hβ₀.le hβ₁.le hw ha hb
      have hSub' : ‖iteratedFDeriv ℝ j w a - iteratedFDeriv ℝ j w b‖ ≤ X * dist a b ^ β := by
        rw [hjm]; exact hSub
      have hPow : dist a b ^ β ≤ (2 * l) ^ β := Real.rpow_le_rpow dist_nonneg hDist hβ₀.le
      calc
        ‖iteratedFDeriv ℝ j w a - iteratedFDeriv ℝ j w b‖ ≤ X * dist a b ^ β := hSub'
        _ ≤ X * (2 * l) ^ β := mul_le_mul_of_nonneg_left hPow hX_nn
        _ ≤ X * (2 * l ^ β) := mul_le_mul_of_nonneg_left hPow2l hX_nn
        _ = 2 * l ^ β * X := by ring
    · have hj_lt : j < m := lt_of_le_of_ne hj hjm
      have hLip := norm_iteratedFDeriv_sub_le_of_closedBall hw (j := j) (M := X)
        (fun u hu => norm_iteratedFDeriv_le_holderNorm ht hβ₀.le hβ₁.le hw hj_lt hu) ha hb
      have hPow_l : 2 * l ≤ 2 * l ^ β := by
        have hLle : l ≤ l ^ β := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hl hl_one hβ₁.le
        linarith
      calc
        ‖iteratedFDeriv ℝ j w a - iteratedFDeriv ℝ j w b‖ ≤ X * dist a b := hLip
        _ ≤ X * (2 * l) := mul_le_mul_of_nonneg_left hDist hX_nn
        _ ≤ X * (2 * l ^ β) := mul_le_mul_of_nonneg_left hPow_l hX_nn
        _ = 2 * l ^ β * X := by ring
  have hTerm1 : ‖iteratedFDeriv ℝ j w x - iteratedFDeriv ℝ j w z‖ ≤ 2 * l ^ β * X :=
    hOsc hx hz_mem hxz_dist
  let K := scaledBump l
  have hTerm2 : ‖iteratedFDeriv ℝ j w z - mollify volume K (iteratedFDeriv ℝ j w) z‖ ≤
      l ^ β * X := by
    have hK_int : Integrable K volume :=
      (scaledBump_contDiff l).continuous.integrable_of_hasCompactSupport
        (scaledBump_hasCompactSupport hl)
    have hSubEq : iteratedFDeriv ℝ j w z - mollify volume K (iteratedFDeriv ℝ j w) z =
        ∫ y : Cartesian, K y • (iteratedFDeriv ℝ j w z - iteratedFDeriv ℝ j w (z - y)) := by
      have hM : mollify volume K (iteratedFDeriv ℝ j w) z =
          ∫ y : Cartesian, K y • iteratedFDeriv ℝ j w (z - y) := by
        dsimp only [mollify]
        simpa only [sub_sub_cancel] using
          (integral_sub_left_eq_self (fun u : Cartesian => K (z - u) • iteratedFDeriv ℝ j w u)
            volume z).symm
      have h1 : iteratedFDeriv ℝ j w z = ∫ y : Cartesian, K y • iteratedFDeriv ℝ j w z := by
        rw [integral_smul_const, scaledBump_integral hl, one_smul]
      have hIntA : Integrable (fun y : Cartesian => K y • iteratedFDeriv ℝ j w z) volume :=
        hK_int.smul_const _
      have hIntB : Integrable (fun y : Cartesian => K y • iteratedFDeriv ℝ j w (z - y)) volume :=
        ((scaledBump_contDiff l).continuous.smul ((hw.continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
            (scaledBump_hasCompactSupport hl).smul_right
      rw [hM]; conv_lhs => rw [h1, ← integral_sub hIntA hIntB]
      refine integral_congr_ae (Eventually.of_forall fun y => by simp [smul_sub])
    have hIntDiff : Integrable (fun y : Cartesian =>
        K y • (iteratedFDeriv ℝ j w z - iteratedFDeriv ℝ j w (z - y))) volume :=
      ((scaledBump_contDiff l).continuous.smul (continuous_const.sub
        ((hw.continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
            (scaledBump_hasCompactSupport hl).smul_right
    rw [hSubEq]
    calc
      ‖∫ y : Cartesian, K y • (iteratedFDeriv ℝ j w z - iteratedFDeriv ℝ j w (z - y))‖
        ≤ ∫ y : Cartesian, ‖K y • (iteratedFDeriv ℝ j w z - iteratedFDeriv ℝ j w (z - y))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : Cartesian, K y * (l ^ β * X) := by
          refine integral_mono hIntDiff.norm (hK_int.mul_const _) fun y => ?_
          rw [norm_smul, Real.norm_of_nonneg (scaledBump_nonneg hl y)]
          by_cases hy : y ∈ closedBall (0 : Cartesian) l
          · have hyNorm : ‖y‖ ≤ l := mem_closedBall_zero_iff.mp hy
            have hzy : z - y ∈ closedBall (0 : Cartesian) t := by
              rw [mem_closedBall_zero_iff]
              exact (norm_sub_le z y).trans (by linarith)
            have hDist_zy : dist z (z - y) ≤ l := by
              rw [dist_eq_norm, sub_sub_cancel]; exact hyNorm
            have hOsc' : ‖iteratedFDeriv ℝ j w z - iteratedFDeriv ℝ j w (z - y)‖ ≤ l ^ β * X := by
              by_cases hjm : j = m
              · have hSub := norm_iteratedFDeriv_sub_le_holderNorm (m := m) ht hβ₀.le hβ₁.le hw hz_mem hzy
                have hSub' : ‖iteratedFDeriv ℝ j w z - iteratedFDeriv ℝ j w (z - y)‖ ≤
                    X * dist z (z - y) ^ β := by rw [hjm]; exact hSub
                exact hSub'.trans
                  ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDist_zy hβ₀.le) hX_nn).trans_eq (by ring))
              · have hj_lt : j < m := lt_of_le_of_ne hj hjm
                have hLip := norm_iteratedFDeriv_sub_le_of_closedBall hw (j := j) (M := X)
                  (fun u hu => norm_iteratedFDeriv_le_holderNorm ht hβ₀.le hβ₁.le hw hj_lt hu)
                  hz_mem hzy
                have hLle : l ≤ l ^ β := by
                  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hl hl_one hβ₁.le
                exact hLip.trans ((mul_le_mul_of_nonneg_left (hDist_zy.trans hLle) hX_nn).trans_eq (by ring))
            exact mul_le_mul_of_nonneg_left hOsc' (scaledBump_nonneg hl y)
          · have hK0 : K y = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
              hy (scaledBump_tsupport hl hm)
            simp only [K] at hK0 ⊢
            simp only [hK0, zero_mul, le_rfl]
      _ = l ^ β * X := by rw [integral_mul_const, scaledBump_integral hl, one_mul]
  have hTerm3 : ‖mollify volume K (iteratedFDeriv ℝ j w) z‖ ≤
      C_I * l ^ (-((m + 2 : ℕ) : ℝ)) * l2Norm (ball 0 t) w := by
    let jf : Fin (m + 1) := ⟨j, Nat.lt_succ_iff.mpr hj⟩
    have hBase := radial_interpolation_mollified_l2_bound hj
      (fun {_l} _hl => (hC_bump jf).2 _hl) (hC_bump jf).1 ht hl hl_one hw hw_lp hz_norm
    have hC_le : C_bump jf ≤ C_I :=
      Finset.single_le_sum (fun a _ => (hC_bump a).1) (Finset.mem_univ jf)
    exact hBase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le
      (Real.rpow_nonneg hl.le _)) (by dsimp [l2Norm]; positivity))
  calc
    ‖iteratedFDeriv ℝ j w x‖
      ≤ ‖iteratedFDeriv ℝ j w x - iteratedFDeriv ℝ j w z‖ +
          ‖iteratedFDeriv ℝ j w z - mollify volume K (iteratedFDeriv ℝ j w) z‖ +
          ‖mollify volume K (iteratedFDeriv ℝ j w) z‖ := by
        have h1 : iteratedFDeriv ℝ j w x =
            (iteratedFDeriv ℝ j w x - iteratedFDeriv ℝ j w z) +
            ((iteratedFDeriv ℝ j w z - mollify volume K (iteratedFDeriv ℝ j w) z) +
              mollify volume K (iteratedFDeriv ℝ j w) z) := by abel
        conv_lhs => rw [h1]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _)) |>.trans_eq (by ring)
    _ ≤ 2 * l ^ β * X + l ^ β * X + C_I * l ^ (-((m + 2 : ℕ) : ℝ)) * l2Norm (ball 0 t) w :=
        add_le_add (add_le_add hTerm1 hTerm2) hTerm3
    _ = 3 * l ^ β * X + C_I * l ^ (-((m + 2 : ℕ) : ℝ)) * l2Norm (ball 0 t) w := by ring

end BallJetsAndCutoffs

/-! ## Section 2: Cutoff Stokes bridge and smooth interior Schauder estimate -/

section StokesCutoffAndSchauder

private def basisVec (i : Fin 3) : Cartesian := EuclideanSpace.single i (1 : ℝ)

private theorem norm_basisVec (i : Fin 3) : ‖basisVec i‖ = 1 := by
  simp [basisVec]

private theorem inner_basisVec_right (x : Cartesian) (i : Fin 3) :
    inner ℝ x (basisVec i) = x.ofLp i := by
  rw [PiLp.inner_apply]
  simp only [basisVec, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro j _ hji
    simp [EuclideanSpace.single, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem inner_basisVec_left (x : Cartesian) (i : Fin 3) :
    inner ℝ (basisVec i) x = x.ofLp i := by
  rw [real_inner_comm, inner_basisVec_right]

private theorem shellCutoff_eq_one_of_norm_le {s t : ℝ} (_hs : 0 < s) (hst : s < t)
    {x : Cartesian} (hx : ‖x‖ ≤ s + (t - s) / 8) :
    shellCutoff s t x = 1 := by
  let δ : ℝ := (t - s) / 4
  have hδ : 0 < δ := div_pos (sub_pos.mpr hst) (by norm_num)
  have hEq : (fun y : Cartesian =>
      scaledBump δ (x - y) *
        (ball (0 : Cartesian) (s + 2 * δ)).indicator (fun _ => (1 : ℝ)) y) =
      fun y => scaledBump δ (x - y) := by
    ext y
    by_cases hxy : x - y ∈ closedBall (0 : Cartesian) δ
    · have hy : y ∈ ball (0 : Cartesian) (s + 2 * δ) := by
        rw [mem_ball_zero_iff]
        calc
          ‖y‖ = ‖x - (x - y)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
          _ ≤ (s + (t - s) / 8) + δ := add_le_add hx (mem_closedBall_zero_iff.mp hxy)
          _ < s + 2 * δ := by dsimp [δ]; linarith
      simp [indicator_of_mem hy]
    · have hGt : δ < ‖x - y‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hxy)
      have h0 : scaledBump δ (x - y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm =>
          (not_le.mpr hGt) (mem_closedBall_zero_iff.mp (scaledBump_tsupport hδ hm))
      simp [h0]
  dsimp only [shellCutoff]
  simp only [mollify, smul_eq_mul] at hEq ⊢
  rw [hEq, integral_sub_left_eq_self (scaledBump δ) volume x, scaledBump_integral hδ]

private theorem shellCutoff_eventuallyEq_one {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {x : Cartesian} (hx : x ∈ closedBall (0 : Cartesian) s) :
    shellCutoff s t =ᶠ[𝓝 x] fun _ => 1 := by
  have hxMem : x ∈ ball (0 : Cartesian) (s + (t - s) / 8) := by
    rw [mem_ball_zero_iff]
    linarith [mem_closedBall_zero_iff.mp hx, sub_pos.mpr hst]
  refine Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hxMem) fun y hy => ?_
  exact shellCutoff_eq_one_of_norm_le hs hst (mem_ball_zero_iff.mp hy).le

/-! ### `HolderData` algebraic combinators -/

private theorem holderData_mono {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {g : E → F} {m : ℕ} {β B₁ B₂ : ℝ}
    (h1 : HolderData U g m β B₁) (h12 : B₁ ≤ B₂) :
    HolderData U g m β B₂ := by
  obtain ⟨J, M, H, hBd, hSum⟩ := h1
  exact ⟨J, M, H, hBd, hSum.trans h12⟩

private theorem holderData_add {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f g : E → F} {m : ℕ} {β Bf Bg : ℝ}
    (hf : HolderData U f m β Bf) (hg : HolderData U g m β Bg) :
    HolderData U (fun x => f x + g x) m β (Bf + Bg) := by
  obtain ⟨Jf, hJf⟩ := hf
  obtain ⟨Jg, hJg⟩ := hg
  exact ⟨closedPatchJetsAdd Jf Jg, holderBudget_closedPatchJetsAdd hJf hJg⟩

private theorem holderData_compCLM {E F₁ F₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {U : Set E} {f : E → F₁} {m : ℕ} {β B : ℝ} (L : F₁ →L[ℝ] F₂)
    (hf : HolderData U f m β B) :
    HolderData U (fun x => L (f x)) m β (‖L‖ * B) := by
  obtain ⟨J, hJ⟩ := hf
  exact ⟨closedPatchJetsCompCLM L J, holderBudget_closedPatchJetsCompCLM L hJ⟩

private theorem holderData_neg {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {m : ℕ} {β B : ℝ}
    (hf : HolderData U f m β B) (hB : 0 ≤ B) :
    HolderData U (fun x => -f x) m β B := by
  let L : F →L[ℝ] F := -ContinuousLinearMap.id ℝ F
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun v => by
    simp [L]
  have hC := holderData_compCLM L hf
  exact holderData_mono hC ((mul_le_of_le_one_left hB hL))

private theorem holderData_sub {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f g : E → F} {m : ℕ} {β Bf Bg : ℝ}
    (hf : HolderData U f m β Bf) (hg : HolderData U g m β Bg) (hBg : 0 ≤ Bg) :
    HolderData U (fun x => f x - g x) m β (Bf + Bg) := by
  have hSub : (fun x => f x - g x) = fun x => f x + (-g x) := by ext x; rw [sub_eq_add_neg]
  rw [hSub]
  exact holderData_add hf (holderData_neg hg hBg)

private theorem holderData_bilinear (m : ℕ) {U₁ U₂ W : Type}
    [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : U₁ →L[ℝ] U₂ →L[ℝ] W) (Bnorm : ℝ) (hBnorm : 0 ≤ Bnorm)
    (hBound : ∀ (u : U₁) (v : U₂), ‖B u v‖ ≤ Bnorm * ‖u‖ * ‖v‖) :
    ∃ C ≥ 0, ∀ {s β Bf Bg : ℝ}, 0 < s → 0 ≤ β → β ≤ 1 →
      ∀ {f : Cartesian → U₁} {g : Cartesian → U₂},
        HolderData (ball (0 : Cartesian) s) f m β Bf →
        HolderData (ball (0 : Cartesian) s) g m β Bg →
        HolderData (ball (0 : Cartesian) s) (fun x => B (f x) (g x)) m β (C * Bnorm * Bf * Bg) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_closedPatchJets_bilinear (E := Cartesian) m
  refine ⟨C, hC_nn, fun {s β Bf Bg} _hs hβ₀ hβ₁ {f g} hf hg => ?_⟩
  obtain ⟨Jf, hJf⟩ := hf
  obtain ⟨Jg, hJg⟩ := hg
  obtain ⟨Jw, hJw⟩ := hC B Bnorm hBnorm hBound (convex_ball (0 : Cartesian) s) Jf Jg hβ₀ hβ₁ hJf hJg
  exact ⟨Jw, hJw⟩

private theorem holderData_restrict_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Cartesian → F} {m : ℕ} {s t β B : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hg : ContDiff ℝ ∞ g)
    (hHold : HolderData (ball (0 : Cartesian) t) g m β B) :
    HolderData (ball (0 : Cartesian) s) g m β B := by
  have ht : 0 < t := hs.trans_le hst
  have hNorm : (jetsBall g m s hg).holderNorm β ≤ B :=
    (holderNorm_jetsBall_mono g m hs hst hβ₀ hβ₁ hg).trans
      (holderNorm_jetsBall_le_of_holderData ht hg hHold)
  exact holderData_mono ⟨jetsBall g m s hg, holderBudget_jetsBall g m hs hβ₀ hβ₁ hg⟩ hNorm

private theorem holderData_lower_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Cartesian → F} {m : ℕ} {s R_top β B : ℝ} (hs : 0 < s) (hsTop : s ≤ R_top)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hg : ContDiff ℝ ∞ g)
    (hHold : HolderData (ball (0 : Cartesian) s) g (m + 1) β B) :
    HolderData (ball (0 : Cartesian) s) g m β (((m + 1 : ℕ) + max 1 (2 * R_top)) * B) := by
  have hNorm : (jetsBall g (m + 1) s hg).holderNorm β ≤ B :=
    holderNorm_jetsBall_le_of_holderData hs hg hHold
  have hB : 0 ≤ B := (holderNorm_jetsBall_nonneg g (m + 1) hg).trans hNorm
  have hDer : ∀ j ≤ m + 1, ∀ x ∈ closedBall (0 : Cartesian) s, ‖iteratedFDeriv ℝ j g x‖ ≤ B :=
    fun j hj x hx =>
      (norm_iteratedFDeriv_le_holderNorm hs hβ₀ hβ₁ hg hj hx).trans hNorm
  exact holderData_of_smooth_bound hs hsTop hβ₀ hβ₁ hg hB hDer

private theorem holderData_congr_closedBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g h : Cartesian → F} {m : ℕ} {s β B : ℝ} (hs : 0 < s)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hEv : ∀ x ∈ closedBall (0 : Cartesian) s, g =ᶠ[𝓝 x] h)
    (hHold : HolderData (ball (0 : Cartesian) s) g m β B) :
    HolderData (ball (0 : Cartesian) s) h m β B := by
  obtain ⟨J, M, H, hBd, hSum⟩ := hHold
  have hEq : ∀ {j : ℕ}, j ≤ m →
      EqOn (J.jet j) (iteratedFDeriv ℝ j g) (closure (ball (0 : Cartesian) s)) :=
    fun hj => eqOn_closedBall_of_closedPatchJets hs hg J hj
  have hIterEq : ∀ (j : ℕ), ∀ x ∈ closure (ball (0 : Cartesian) s),
      iteratedFDeriv ℝ j h x = iteratedFDeriv ℝ j g x := by
    intro j x hx
    rw [closure_ball 0 hs.ne'] at hx
    exact (((hEv x hx).symm.iteratedFDeriv ℝ j).eq_of_nhds)
  refine ⟨jetsBall h m s hh, M, H, ⟨hBd.M_nonneg, hBd.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro j hj x hx
    change ‖iteratedFDeriv ℝ j h x‖ ≤ M j
    rw [hIterEq j x hx, ← hEq hj hx]
    exact hBd.jet_le j hj x hx
  · intro x hx y hy hxy
    change ‖iteratedFDeriv ℝ m h x - iteratedFDeriv ℝ m h y‖ ≤ H * dist x y ^ β
    rw [hIterEq m x hx, hIterEq m y hy, ← hEq le_rfl hx, ← hEq le_rfl hy]
    exact hBd.increment_le x hx y hy hxy

/-! ### Contraction bilinear maps and integration by parts -/

private noncomputable def strainCLM : Tensor →L[ℝ] Tensor :=
  LinearMap.mkContinuous
    { toFun := strain
      map_add' := fun A B => by
        ext x
        simp only [strain, add_apply, smul_apply, map_add]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun c A => by
        ext x
        have hAdj : ContinuousLinearMap.adjoint (c • A) = c • ContinuousLinearMap.adjoint A :=
          ContinuousLinearMap.adjoint.map_smul c A
        simp only [strain, smul_apply, add_apply, hAdj, RingHom.id_apply]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring }
    1
    (fun A => by
      rw [one_mul]
      change ‖(1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A)‖ ≤ ‖A‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hAdj : ‖ContinuousLinearMap.adjoint A‖ = ‖A‖ :=
        ContinuousLinearMap.adjoint.norm_map A
      calc
        (1 / 2 : ℝ) * ‖A + ContinuousLinearMap.adjoint A‖
          ≤ (1 / 2 : ℝ) * (‖A‖ + ‖ContinuousLinearMap.adjoint A‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = ‖A‖ := by rw [hAdj]; ring)

private theorem norm_strainCLM_le (A : Tensor) : ‖strainCLM A‖ ≤ ‖A‖ := by
  change ‖strain A‖ ≤ ‖A‖
  exact (strainCLM.le_opNorm A).trans (mul_le_of_le_one_left (norm_nonneg A)
    (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private noncomputable def vecContractionCLM : Tensor →L[ℝ] (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun (A : Tensor) (L : Cartesian →L[ℝ] ℝ) => ∑ j : Fin 3, L (basisVec j) • A (basisVec j))
      (fun A₁ A₂ L => by
        simp only [add_apply, smul_add, Finset.sum_add_distrib])
      (fun c A L => by
        simp_rw [smul_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => smul_comm _ c _)
      (fun A L₁ L₂ => by
        simp only [add_apply, add_smul, Finset.sum_add_distrib])
      (fun c A L => by
        simp_rw [smul_apply, smul_eq_mul, mul_smul]
        rw [← Finset.smul_sum]))
    3
    (fun A L => by
      refine (norm_sum_le (Finset.univ : Finset (Fin 3))
        (fun j : Fin 3 => L (basisVec j) • A (basisVec j))).trans ?_
      calc
        ∑ j : Fin 3, ‖L (basisVec j) • A (basisVec j)‖
          ≤ ∑ _j : Fin 3, ‖A‖ * ‖L‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hL : |L (basisVec j)| ≤ ‖L‖ := by
              simpa only [Real.norm_eq_abs, norm_basisVec, mul_one] using L.le_opNorm (basisVec j)
            have hA : ‖A (basisVec j)‖ ≤ ‖A‖ := by
              simpa only [norm_basisVec, mul_one] using A.le_opNorm (basisVec j)
            exact (mul_le_mul hL hA (norm_nonneg _) (norm_nonneg L)).trans_eq (by ring)
        _ = 3 * ‖A‖ * ‖L‖ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)

private theorem norm_vecContractionCLM_le (A : Tensor) (L : Cartesian →L[ℝ] ℝ) :
    ‖vecContractionCLM A L‖ ≤ 3 * ‖A‖ * ‖L‖ := by
  change ‖∑ j : Fin 3, L (basisVec j) • A (basisVec j)‖ ≤ 3 * ‖A‖ * ‖L‖
  refine (norm_sum_le Finset.univ _).trans ?_
  calc
    ∑ j : Fin 3, ‖L (basisVec j) • A (basisVec j)‖
      ≤ ∑ _j : Fin 3, ‖A‖ * ‖L‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hL : |L (basisVec j)| ≤ ‖L‖ := by
          simpa only [Real.norm_eq_abs, norm_basisVec, mul_one] using L.le_opNorm (basisVec j)
        have hA : ‖A (basisVec j)‖ ≤ ‖A‖ := by
          simpa only [norm_basisVec, mul_one] using A.le_opNorm (basisVec j)
        exact (mul_le_mul hL hA (norm_nonneg _) (norm_nonneg L)).trans_eq (by ring)
    _ = 3 * ‖A‖ * ‖L‖ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private noncomputable def strainSmulRightCLM : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian →L[ℝ] Tensor :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun (L : Cartesian →L[ℝ] ℝ) (w : Cartesian) => strain (L.smulRight w))
      (fun L₁ L₂ w => by
        have hEq : (L₁ + L₂).smulRight w = L₁.smulRight w + L₂.smulRight w := by
          ext h; simp [add_smul]
        change strain ((L₁ + L₂).smulRight w) = strain (L₁.smulRight w) + strain (L₂.smulRight w)
        rw [hEq]
        exact strainCLM.map_add _ _)
      (fun c L w => by
        have hEq : (c • L).smulRight w = c • (L.smulRight w) := by
          ext h; simp [mul_smul]
        change strain ((c • L).smulRight w) = c • strain (L.smulRight w)
        rw [hEq]
        exact strainCLM.map_smul _ _)
      (fun L w₁ w₂ => by
        have hEq : L.smulRight (w₁ + w₂) = L.smulRight w₁ + L.smulRight w₂ := by
          ext h; simp [smul_add]
        change strain (L.smulRight (w₁ + w₂)) = strain (L.smulRight w₁) + strain (L.smulRight w₂)
        rw [hEq]
        exact strainCLM.map_add _ _)
      (fun c L w => by
        have hEq : L.smulRight (c • w) = c • (L.smulRight w) := by
          ext h
          rw [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
            smul_comm]
        change strain (L.smulRight (c • w)) = c • strain (L.smulRight w)
        rw [hEq]
        exact strainCLM.map_smul _ _))
    1
    (fun L w => by
      rw [one_mul]
      refine (norm_strainCLM_le (L.smulRight w)).trans ?_
      exact ContinuousLinearMap.opNorm_le_bound (L.smulRight w) (by positivity) fun h => by
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
        calc
          |L h| * ‖w‖ ≤ (‖L‖ * ‖h‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (L.le_opNorm h) (norm_nonneg w)
          _ = ‖L‖ * ‖w‖ * ‖h‖ := by ring)

private noncomputable def innerScalCLM : Cartesian →L[ℝ] (Cartesian →L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun (u : Cartesian) (L : Cartesian →L[ℝ] ℝ) => ∑ j : Fin 3, u.ofLp j * L (basisVec j))
      (fun u₁ u₂ L => by simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib])
      (fun c u L => by simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
      (fun u L₁ L₂ => by simp only [add_apply, mul_add, Finset.sum_add_distrib])
      (fun c u L => by
        simp only [smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring))
    3
    (fun u L => by
      refine (norm_sum_le (Finset.univ : Finset (Fin 3))
        (fun j : Fin 3 => u.ofLp j * L (basisVec j))).trans ?_
      calc
        ∑ j : Fin 3, ‖u.ofLp j * L (basisVec j)‖
          ≤ ∑ _j : Fin 3, ‖u‖ * ‖L‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul]
            have hu : ‖u.ofLp j‖ ≤ ‖u‖ := PiLp.norm_apply_le u j
            have hL : ‖L (basisVec j)‖ ≤ ‖L‖ := by
              simpa only [norm_basisVec, mul_one] using L.le_opNorm (basisVec j)
            exact mul_le_mul hu hL (norm_nonneg _) (norm_nonneg u)
        _ = 3 * ‖u‖ * ‖L‖ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)

private theorem lineDeriv_ofLp_eq {g : Cartesian → Cartesian} {x : Cartesian}
    (hg : DifferentiableAt ℝ g x) (l : Fin 3) (v : Cartesian) :
    lineDeriv ℝ (fun y => (g y).ofLp l) x v = (fderiv ℝ g x v).ofLp l := by
  let π := EuclideanSpace.proj l (𝕜 := ℝ) (ι := Fin 3)
  have hD : HasFDerivAt (fun y => (g y).ofLp l) (π.comp (fderiv ℝ g x)) x :=
    π.hasFDerivAt.comp x hg.hasFDerivAt
  rw [hD.differentiableAt.lineDeriv_eq_fderiv, hD.fderiv]
  rfl

private theorem lineDeriv_comm {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) (x v w : Cartesian) :
    lineDeriv ℝ (fun y => lineDeriv ℝ g y v) x w =
      lineDeriv ℝ (fun y => lineDeriv ℝ g y w) x v := by
  have hgDiff : ∀ y, DifferentiableAt ℝ g y := fun y => hg.differentiable (by simp) y
  have hFun (u : Cartesian) : (fun y => lineDeriv ℝ g y u) = fun y => (fderiv ℝ g y) u :=
    funext fun y => (hgDiff y).lineDeriv_eq_fderiv
  have hF1 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := (2 : ℕ∞)) (by simp)).differentiable (by simp) x
  have hApply (u : Cartesian) :
      lineDeriv ℝ (fun y => lineDeriv ℝ g y u) x =
        fun z => ((fderiv ℝ (fderiv ℝ g) x) z) u := by
    ext z
    rw [hFun u]
    let ev : (Cartesian →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
    have hD : HasFDerivAt (fun y => ev (fderiv ℝ g y)) (ev.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      ev.hasFDerivAt.comp x hF1.hasFDerivAt
    change lineDeriv ℝ (fun y => ev (fderiv ℝ g y)) x z = _
    rw [hD.differentiableAt.lineDeriv_eq_fderiv, hD.fderiv]
    rfl
  rw [congrFun (hApply v) w, congrFun (hApply w) v]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v

private theorem integral_mul_lineDeriv_eq_neg
    {a b : Cartesian → ℝ} (ha_supp : HasCompactSupport a) (ha_cd : ContDiff ℝ ∞ a)
    (hb_cd : ContDiff ℝ ∞ b) (v : Cartesian) :
    ∫ x : Cartesian, a x * lineDeriv ℝ b x v = - ∫ x : Cartesian, lineDeriv ℝ a x v * b x := by
  obtain ⟨r₀, hr₀⟩ := (Metric.isBounded_iff_subset_ball (0 : Cartesian)).mp
    ha_supp.isCompact.isBounded
  let r₁ : ℝ := max 1 r₀
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 r₀)
  have ha_ball : tsupport a ⊆ ball (0 : Cartesian) r₁ :=
    hr₀.trans (ball_subset_ball (le_max_right 1 r₀))
  let χ : Cartesian → ℝ := fun x => lpCutoff 3 (r₁⁻¹ • x)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    (contDiff_lpCutoff 3).comp (contDiff_id.const_smul r₁⁻¹)
  let bc : Cartesian → ℝ := fun x => χ x * b x
  have hbc_cd : ContDiff ℝ ∞ bc := hχ_cd.mul hb_cd
  have hbc_supp : HasCompactSupport bc := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cartesian) (2 * r₁))
      fun x hx => ?_
    by_contra hNot
    apply hx
    have hxGt : 2 * r₁ < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hNot)
    have hNorm : 2 ≤ ‖r₁⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁_pos.le), ← div_eq_inv_mul,
        le_div_iff₀ hr₁_pos]
      linarith
    simp [bc, χ, lpCutoff_eq_zero hNorm]
  have hSameB : ∀ x ∈ ball (0 : Cartesian) r₁, bc =ᶠ[𝓝 x] b := by
    intro x hx
    refine Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy => ?_
    have hNorm : ‖r₁⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁_pos.le), ← div_eq_inv_mul,
        div_le_one hr₁_pos]
      exact (mem_ball_zero_iff.mp hy).le
    simp [bc, χ, lpCutoff_eq_one hNorm]
  have hLHS_eq : (fun x : Cartesian => a x * lineDeriv ℝ b x v) =
      fun x : Cartesian => a x * lineDeriv ℝ bc x v := by
    ext x
    by_cases hx : x ∈ tsupport a
    · have hEv := hSameB x (ha_ball hx)
      have hDf : fderiv ℝ bc x = fderiv ℝ b x := hEv.fderiv_eq
      have h1 := (hb_cd.differentiable (by simp) x).lineDeriv_eq_fderiv (v := v)
      have h2 := (hbc_cd.differentiable (by simp) x).lineDeriv_eq_fderiv (v := v)
      rw [h1, h2, hDf]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hRHS_eq : (fun x : Cartesian => lineDeriv ℝ a x v * b x) =
      fun x : Cartesian => lineDeriv ℝ a x v * bc x := by
    ext x
    by_cases hx : x ∈ tsupport a
    · have hEv := hSameB x (ha_ball hx)
      rw [hEv.eq_of_nhds]
    · have ha0 : a =ᶠ[𝓝 x] 0 :=
        Filter.eventuallyEq_of_mem ((isClosed_tsupport a).isOpen_compl.mem_nhds hx)
          fun y hy => image_eq_zero_of_notMem_tsupport hy
      have hDf0 : fderiv ℝ a x = 0 := by rw [ha0.fderiv_eq]; simp
      have h1 := (ha_cd.differentiable (by simp) x).lineDeriv_eq_fderiv (v := v)
      rw [h1, hDf0, zero_apply, zero_mul, zero_mul]
  let Sa : SchwartzMap Cartesian ℝ := ha_supp.toSchwartzMap ha_cd
  let Sbc : SchwartzMap Cartesian ℝ := hbc_supp.toSchwartzMap hbc_cd
  have hSa : (⇑Sa : Cartesian → ℝ) = a := funext (HasCompactSupport.toSchwartzMap_toFun ha_supp ha_cd)
  have hSbc : (⇑Sbc : Cartesian → ℝ) = bc := funext (HasCompactSupport.toSchwartzMap_toFun hbc_supp hbc_cd)
  have hIBP := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) Sa Sbc v
  simp only [SchwartzMap.lineDerivOp_apply, hSa, hSbc] at hIBP
  rw [hLHS_eq, hRHS_eq]
  exact hIBP

/-! ### `frobeniusPairing` algebra and cutoff Stokes identity -/

private theorem frobeniusPairing_add_left (S₁ S₂ A : Tensor) :
    frobeniusPairing (S₁ + S₂) A = frobeniusPairing S₁ A + frobeniusPairing S₂ A := by
  simp only [frobeniusPairing, add_apply, inner_add_left, Finset.sum_add_distrib]

private theorem frobeniusPairing_add_right (S A₁ A₂ : Tensor) :
    frobeniusPairing S (A₁ + A₂) = frobeniusPairing S A₁ + frobeniusPairing S A₂ := by
  simp only [frobeniusPairing, add_apply, inner_add_right, Finset.sum_add_distrib]

private theorem frobeniusPairing_sub_right (S A₁ A₂ : Tensor) :
    frobeniusPairing S (A₁ - A₂) = frobeniusPairing S A₁ - frobeniusPairing S A₂ := by
  simp only [frobeniusPairing, sub_apply, inner_sub_right, Finset.sum_sub_distrib]

private theorem frobeniusPairing_smul_left (c : ℝ) (S A : Tensor) :
    frobeniusPairing (c • S) A = c * frobeniusPairing S A := by
  simp only [frobeniusPairing, smul_apply, real_inner_smul_left, Finset.mul_sum]

private theorem frobeniusPairing_smul_right (c : ℝ) (S A : Tensor) :
    frobeniusPairing S (c • A) = c * frobeniusPairing S A := by
  simp only [frobeniusPairing, smul_apply, real_inner_smul_right, Finset.mul_sum]

private theorem frobeniusPairing_id (B : Tensor) :
    frobeniusPairing (ContinuousLinearMap.id ℝ Cartesian) B = divergenceOf B := by
  simp only [frobeniusPairing, ContinuousLinearMap.id_apply, divergenceOf]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact inner_basisVec_left (B (EuclideanSpace.single j 1)) j

private theorem frobeniusPairing_smulRight (A : Tensor) (L : Cartesian →L[ℝ] ℝ) (w : Cartesian) :
    frobeniusPairing A (L.smulRight w) = inner ℝ (vecContractionCLM A L) w := by
  change (∑ j : Fin 3, inner ℝ (A (basisVec j)) (L (basisVec j) • w)) =
    inner ℝ (∑ j : Fin 3, L (basisVec j) • A (basisVec j)) w
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, real_inner_smul_left]

private theorem frobeniusPairing_adjoint_eq (A B : Tensor) :
    frobeniusPairing (ContinuousLinearMap.adjoint A) B =
      ∑ k : Fin 3, ∑ l : Fin 3, (A (basisVec l)).ofLp k * (B (basisVec k)).ofLp l := by
  simp only [frobeniusPairing]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  have hAdjKL : ((ContinuousLinearMap.adjoint A) (basisVec k)).ofLp l = (A (basisVec l)).ofLp k := by
    rw [← inner_basisVec_right ((ContinuousLinearMap.adjoint A) (basisVec k)) l,
      ContinuousLinearMap.adjoint_inner_left, inner_basisVec_left]
  have h1 : ((ContinuousLinearMap.adjoint A) (EuclideanSpace.single k 1)).ofLp l =
      (A (basisVec l)).ofLp k := hAdjKL
  change _ * ((ContinuousLinearMap.adjoint A) (EuclideanSpace.single k 1)).ofLp l =
    (A (basisVec l)).ofLp k * (B (basisVec k)).ofLp l
  rw [h1, mul_comm]
  rfl

private theorem divergenceOf_fderiv_eq {g : Cartesian → Cartesian} {x : Cartesian}
    (hg : DifferentiableAt ℝ g x) :
    divergenceOf (fderiv ℝ g x) =
      ∑ l : Fin 3, lineDeriv ℝ (fun y => (g y).ofLp l) x (basisVec l) := by
  simp only [divergenceOf]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (lineDeriv_ofLp_eq hg l (basisVec l)).symm

private theorem tsupport_fderiv_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Cartesian → F} :
    tsupport (fderiv ℝ g) ⊆ tsupport g := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport g)
  by_contra hNot
  apply hx
  have hEv : g =ᶠ[𝓝 x] 0 :=
    Filter.eventuallyEq_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hNot)
      fun y hy => image_eq_zero_of_notMem_tsupport hy
  rw [hEv.fderiv_eq]
  simp

private theorem hasCompactSupport_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Cartesian → F} (hg : HasCompactSupport g) :
    HasCompactSupport (fderiv ℝ g) :=
  hg.isCompact.of_isClosed_subset (isClosed_tsupport _) tsupport_fderiv_subset

private theorem hasCompactSupport_lineDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Cartesian → F} (hg : HasCompactSupport g) (hg_cd : ContDiff ℝ ∞ g) (v : Cartesian) :
    HasCompactSupport (fun x => lineDeriv ℝ g x v) := by
  refine hg.isCompact.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport g)
  by_contra hNot
  apply hx
  have hEv : g =ᶠ[𝓝 x] 0 :=
    Filter.eventuallyEq_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hNot)
      fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hDf0 : fderiv ℝ g x = 0 := by rw [hEv.fderiv_eq]; simp
  dsimp only
  rw [(hg_cd.differentiable (by simp) x).lineDeriv_eq_fderiv (v := v), hDf0, zero_apply]

private theorem integral_frobeniusPairing_adjoint {u ψ : Cartesian → Cartesian}
    (hu_supp : HasCompactSupport u) (hu_cd : ContDiff ℝ ∞ u)
    (hψ_supp : HasCompactSupport ψ) (hψ_cd : ContDiff ℝ ∞ ψ) :
    ∫ x : Cartesian, frobeniusPairing (ContinuousLinearMap.adjoint (fderiv ℝ u x)) (fderiv ℝ ψ x) =
      ∫ x : Cartesian, divergenceOf (fderiv ℝ u x) * divergenceOf (fderiv ℝ ψ x) := by
  have hu_diff : ∀ x, DifferentiableAt ℝ u x := fun x => hu_cd.differentiable (by simp) x
  have hψ_diff : ∀ x, DifferentiableAt ℝ ψ x := fun x => hψ_cd.differentiable (by simp) x
  have hu_comp (k : Fin 3) : ContDiff ℝ ∞ (fun y => (u y).ofLp k) :=
    (EuclideanSpace.proj k (𝕜 := ℝ) (ι := Fin 3)).contDiff.comp hu_cd
  have hψ_comp (l : Fin 3) : ContDiff ℝ ∞ (fun y => (ψ y).ofLp l) :=
    (EuclideanSpace.proj l (𝕜 := ℝ) (ι := Fin 3)).contDiff.comp hψ_cd
  have hψ_comp_supp (l : Fin 3) : HasCompactSupport (fun y => (ψ y).ofLp l) :=
    hψ_supp.comp_left (map_zero (EuclideanSpace.proj l (𝕜 := ℝ) (ι := Fin 3)))
  have hu_comp_supp (k : Fin 3) : HasCompactSupport (fun y => (u y).ofLp k) :=
    hu_supp.comp_left (map_zero (EuclideanSpace.proj k (𝕜 := ℝ) (ι := Fin 3)))
  have hIntTerm (k l : Fin 3) (v₁ v₂ : Cartesian) :
      Integrable (fun x : Cartesian =>
        lineDeriv ℝ (fun y => (u y).ofLp k) x v₁ *
          lineDeriv ℝ (fun y => (ψ y).ofLp l) x v₂) volume := by
    have hC1 : Continuous (fun x => lineDeriv ℝ (fun y => (u y).ofLp k) x v₁) := by
      have hEq : (fun x => lineDeriv ℝ (fun y => (u y).ofLp k) x v₁) =
          fun x => (fderiv ℝ u x v₁).ofLp k :=
        funext fun x => lineDeriv_ofLp_eq (hu_diff x) k v₁
      rw [hEq]
      exact (EuclideanSpace.proj k (𝕜 := ℝ) (ι := Fin 3)).continuous.comp
        ((ContinuousLinearMap.apply ℝ Cartesian v₁).continuous.comp
          (hu_cd.continuous_fderiv (by simp)))
    have hC2 : Continuous (fun x => lineDeriv ℝ (fun y => (ψ y).ofLp l) x v₂) := by
      have hEq : (fun x => lineDeriv ℝ (fun y => (ψ y).ofLp l) x v₂) =
          fun x => (fderiv ℝ ψ x v₂).ofLp l :=
        funext fun x => lineDeriv_ofLp_eq (hψ_diff x) l v₂
      rw [hEq]
      exact (EuclideanSpace.proj l (𝕜 := ℝ) (ι := Fin 3)).continuous.comp
        ((ContinuousLinearMap.apply ℝ Cartesian v₂).continuous.comp
          (hψ_cd.continuous_fderiv (by simp)))
    have hS : HasCompactSupport (fun x =>
        lineDeriv ℝ (fun y => (u y).ofLp k) x v₁ *
          lineDeriv ℝ (fun y => (ψ y).ofLp l) x v₂) :=
      (hasCompactSupport_lineDeriv (hu_comp_supp k) (hu_comp k) v₁).mul_right
    exact (hC1.mul hC2).integrable_of_hasCompactSupport hS
  have hSwap (k l : Fin 3) :
      ∫ x : Cartesian, lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec l) *
          lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec k) =
        ∫ x : Cartesian, lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec k) *
          lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec l) := by
    have hDψ_cd (v : Cartesian) : ContDiff ℝ ∞ (fun y => lineDeriv ℝ (fun z => (ψ z).ofLp l) y v) := by
      have hEq : (fun y => lineDeriv ℝ (fun z => (ψ z).ofLp l) y v) =
          fun y => (fderiv ℝ ψ y v).ofLp l :=
        funext fun y => lineDeriv_ofLp_eq (hψ_diff y) l v
      rw [hEq]
      exact (EuclideanSpace.proj l (𝕜 := ℝ) (ι := Fin 3)).contDiff.comp
        ((ContinuousLinearMap.apply ℝ Cartesian v).contDiff.comp (hψ_cd.fderiv_right (by simp)))
    have hDψ_supp (v : Cartesian) :
        HasCompactSupport (fun y => lineDeriv ℝ (fun z => (ψ z).ofLp l) y v) :=
      hasCompactSupport_lineDeriv (hψ_comp_supp l) (hψ_comp l) v
    have h1 := integral_mul_lineDeriv_eq_neg (hDψ_supp (basisVec k)) (hDψ_cd (basisVec k))
      (hu_comp k) (basisVec l)
    have h2 := integral_mul_lineDeriv_eq_neg (hDψ_supp (basisVec l)) (hDψ_cd (basisVec l))
      (hu_comp k) (basisVec k)
    have hSymm : (fun x : Cartesian =>
        lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => (ψ z).ofLp l) y (basisVec k)) x (basisVec l) *
          (u x).ofLp k) =
        fun x =>
          lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => (ψ z).ofLp l) y (basisVec l)) x (basisVec k) *
            (u x).ofLp k := by
      ext x
      rw [lineDeriv_comm (hψ_comp l) x (basisVec k) (basisVec l)]
    calc
      ∫ x : Cartesian, lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec l) *
          lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec k)
        = ∫ x : Cartesian, lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec k) *
            lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec l) := by
            refine integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
      _ = - ∫ x : Cartesian,
            lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => (ψ z).ofLp l) y (basisVec k)) x (basisVec l) *
              (u x).ofLp k := h1
      _ = - ∫ x : Cartesian,
            lineDeriv ℝ (fun y => lineDeriv ℝ (fun z => (ψ z).ofLp l) y (basisVec l)) x (basisVec k) *
              (u x).ofLp k := by rw [hSymm]
      _ = ∫ x : Cartesian, lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec l) *
            lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec k) := h2.symm
      _ = ∫ x : Cartesian, lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec k) *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec l) := by
            refine integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have hLHS_pt (x : Cartesian) :
      frobeniusPairing (ContinuousLinearMap.adjoint (fderiv ℝ u x)) (fderiv ℝ ψ x) =
        ∑ k : Fin 3, ∑ l : Fin 3,
          lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec l) *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec k) := by
    rw [frobeniusPairing_adjoint_eq]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [lineDeriv_ofLp_eq (hu_diff x) k (basisVec l), lineDeriv_ofLp_eq (hψ_diff x) l (basisVec k)]
  have hRHS_pt (x : Cartesian) :
      divergenceOf (fderiv ℝ u x) * divergenceOf (fderiv ℝ ψ x) =
        ∑ k : Fin 3, ∑ l : Fin 3,
          lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec k) *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec l) := by
    rw [divergenceOf_fderiv_eq (hu_diff x), divergenceOf_fderiv_eq (hψ_diff x), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  calc
    ∫ x : Cartesian, frobeniusPairing (ContinuousLinearMap.adjoint (fderiv ℝ u x)) (fderiv ℝ ψ x)
      = ∫ x : Cartesian, ∑ k : Fin 3, ∑ l : Fin 3,
          lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec l) *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec k) := by
          refine integral_congr_ae (Eventually.of_forall hLHS_pt)
    _ = ∑ k : Fin 3, ∫ x : Cartesian, ∑ l : Fin 3,
          lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec l) *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec k) :=
          integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hIntTerm k l _ _
    _ = ∑ k : Fin 3, ∑ l : Fin 3, ∫ x : Cartesian,
          lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec l) *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec k) := by
          refine Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => hIntTerm k l _ _
    _ = ∑ k : Fin 3, ∑ l : Fin 3, ∫ x : Cartesian,
          lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec k) *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec l) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hSwap k l
    _ = ∑ k : Fin 3, ∫ x : Cartesian, ∑ l : Fin 3,
          lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec k) *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec l) := by
          refine Finset.sum_congr rfl fun k _ =>
            (integral_finsetSum _ fun l _ => hIntTerm k l _ _).symm
    _ = ∫ x : Cartesian, ∑ k : Fin 3, ∑ l : Fin 3,
          lineDeriv ℝ (fun y => (u y).ofLp k) x (basisVec k) *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (basisVec l) :=
          (integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hIntTerm k l _ _).symm
    _ = ∫ x : Cartesian, divergenceOf (fderiv ℝ u x) * divergenceOf (fderiv ℝ ψ x) := by
          refine integral_congr_ae (Eventually.of_forall fun x => (hRHS_pt x).symm)

private def cutoffU (ζ : Cartesian → ℝ) (u : Cartesian → Cartesian) (x : Cartesian) : Cartesian :=
  ζ x • u x

private def cutoffP (ζ : Cartesian → ℝ) (p : Cartesian → ℝ) (x : Cartesian) : ℝ :=
  ζ x * p x

private def cutoffF (η : ℝ) (ζ : Cartesian → ℝ) (u : Cartesian → Cartesian) (p : Cartesian → ℝ)
    (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (x : Cartesian) : Cartesian :=
  ζ x • f x -
    vecContractionCLM (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζ x)

private def cutoffPhi (η : ℝ) (ζ : Cartesian → ℝ) (u : Cartesian → Cartesian)
    (Φ : Cartesian → Tensor) (x : Cartesian) : Tensor :=
  ζ x • Φ x - (2 * η) • strainSmulRightCLM (fderiv ℝ ζ x) (u x)

private def cutoffD (ζ : Cartesian → ℝ) (u : Cartesian → Cartesian) (d : Cartesian → ℝ)
    (x : Cartesian) : ℝ :=
  ζ x * d x + innerScalCLM (u x) (fderiv ℝ ζ x)

private theorem cutoff_stokes_reg {η : ℝ} {t : ℝ} {ζ : Cartesian → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_supp : HasCompactSupport ζ)
    (hζ_ball : tsupport ζ ⊆ ball (0 : Cartesian) t)
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {f : Cartesian → Cartesian}
    {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (hf : ContDiff ℝ ∞ f)
    (hΦ : ContDiff ℝ ∞ Φ) (hd : ContDiff ℝ ∞ d) :
    HasCompactSupport (cutoffU ζ u) ∧ ContDiff ℝ ∞ (cutoffU ζ u) ∧
    HasCompactSupport (cutoffP ζ p) ∧ ContDiff ℝ ∞ (cutoffP ζ p) ∧
    HasCompactSupport (cutoffF η ζ u p f Φ) ∧ ContDiff ℝ ∞ (cutoffF η ζ u p f Φ) ∧
      tsupport (cutoffF η ζ u p f Φ) ⊆ ball (0 : Cartesian) t ∧
    HasCompactSupport (cutoffPhi η ζ u Φ) ∧ ContDiff ℝ ∞ (cutoffPhi η ζ u Φ) ∧
      tsupport (cutoffPhi η ζ u Φ) ⊆ ball (0 : Cartesian) t ∧
    HasCompactSupport (cutoffD ζ u d) ∧ ContDiff ℝ ∞ (cutoffD ζ u d) ∧
      tsupport (cutoffD ζ u d) ⊆ ball (0 : Cartesian) t := by
  have hDζ_cd : ContDiff ℝ ∞ (fderiv ℝ ζ) := hζ_cd.fderiv_right (by simp)
  have hDu_cd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  let idT : Tensor := ContinuousLinearMap.id ℝ Cartesian
  have hStress_cd : ContDiff ℝ ∞ (fun x => stress η (p x) (fderiv ℝ u x) + Φ x) :=
    ((hp.neg.smul contDiff_const).add ((strainCLM.contDiff.comp hDu_cd).const_smul (2 * η))).add hΦ
  have hfc_tsupp : tsupport (cutoffF η ζ u p f Φ) ⊆ tsupport ζ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ζ)
    by_contra hNot
    apply hx
    have h1 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hNot
    have h2 : fderiv ℝ ζ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hNot (tsupport_fderiv_subset hm))
    simp [cutoffF, h1, h2]
  have hΦc_tsupp : tsupport (cutoffPhi η ζ u Φ) ⊆ tsupport ζ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ζ)
    by_contra hNot
    apply hx
    have h1 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hNot
    have h2 : fderiv ℝ ζ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hNot (tsupport_fderiv_subset hm))
    ext v i
    simp [cutoffPhi, h1, h2]
  have hdc_tsupp : tsupport (cutoffD ζ u d) ⊆ tsupport ζ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ζ)
    by_contra hNot
    apply hx
    have h1 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hNot
    have h2 : fderiv ℝ ζ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hNot (tsupport_fderiv_subset hm))
    rw [cutoffD, h1, h2, zero_mul, map_zero, add_zero]
  have hvc_cd : ContDiff ℝ ∞ (fun x => vecContractionCLM (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζ x)) := by
    have hEq : (fun x => vecContractionCLM (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζ x)) =
        fun x => ∑ j : Fin 3, (fderiv ℝ ζ x (basisVec j)) •
          (stress η (p x) (fderiv ℝ u x) + Φ x) (basisVec j) := by
      ext x; rfl
    rw [hEq]
    exact ContDiff.sum fun j _ =>
      (hDζ_cd.clm_apply contDiff_const).smul (hStress_cd.clm_apply contDiff_const)
  have his_cd : ContDiff ℝ ∞ (fun x => innerScalCLM (u x) (fderiv ℝ ζ x)) := by
    have hEq : (fun x => innerScalCLM (u x) (fderiv ℝ ζ x)) =
        fun x => ∑ j : Fin 3, (u x).ofLp j * fderiv ℝ ζ x (basisVec j) := by
      ext x; rfl
    rw [hEq]
    exact ContDiff.sum fun j _ =>
      ((EuclideanSpace.proj j (𝕜 := ℝ) (ι := Fin 3)).contDiff.comp hu).mul
        (hDζ_cd.clm_apply contDiff_const)
  exact ⟨hζ_supp.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left ζ u),
    hζ_cd.smul hu,
    hζ_supp.mul_right, hζ_cd.mul hp,
    hζ_supp.isCompact.of_isClosed_subset (isClosed_tsupport _) hfc_tsupp,
    (hζ_cd.smul hf).sub hvc_cd,
    hfc_tsupp.trans hζ_ball,
    hζ_supp.isCompact.of_isClosed_subset (isClosed_tsupport _) hΦc_tsupp,
    (hζ_cd.smul hΦ).sub (((strainSmulRightCLM.contDiff.comp hDζ_cd).clm_apply hu).const_smul (2 * η)),
    hΦc_tsupp.trans hζ_ball,
    hζ_supp.isCompact.of_isClosed_subset (isClosed_tsupport _) hdc_tsupp,
    (hζ_cd.mul hd).add his_cd,
    hdc_tsupp.trans hζ_ball⟩

private theorem cutoff_stokes_div_eq {t : ℝ} {ζ : Cartesian → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_ball : tsupport ζ ⊆ ball (0 : Cartesian) t)
    {u : Cartesian → Cartesian} {d : Cartesian → ℝ} (hu : ContDiff ℝ ∞ u)
    (hDiv : ∀ x ∈ ball (0 : Cartesian) t, divergenceOf (fderiv ℝ u x) = d x) (x : Cartesian) :
    divergenceOf (fderiv ℝ (cutoffU ζ u) x) = cutoffD ζ u d x := by
  have hfder : fderiv ℝ (cutoffU ζ u) x = ζ x • fderiv ℝ u x + (fderiv ℝ ζ x).smulRight (u x) :=
    fderiv_smul (hζ_cd.differentiable (by simp) x) (hu.differentiable (by simp) x)
  have hDivExp : divergenceOf (fderiv ℝ (cutoffU ζ u) x) =
      ζ x * divergenceOf (fderiv ℝ u x) + innerScalCLM (u x) (fderiv ℝ ζ x) := by
    simp only [divergenceOf, hfder, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    have hMul : (∑ i : Fin 3, ζ x * (fderiv ℝ u x (EuclideanSpace.single i 1)).ofLp i) =
        ζ x * ∑ i : Fin 3, (fderiv ℝ u x (EuclideanSpace.single i 1)).ofLp i :=
      (Finset.mul_sum Finset.univ _ _).symm
    rw [hMul]
    congr 1
    simp only [innerScalCLM, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (fderiv ℝ ζ x (basisVec j)) * (u x).ofLp j = (u x).ofLp j * fderiv ℝ ζ x (basisVec j)
    ring
  rw [hDivExp]
  by_cases hx : x ∈ ball (0 : Cartesian) t
  · rw [hDiv x hx]; rfl
  · have hxNot : x ∉ tsupport ζ := fun hm => hx (hζ_ball hm)
    have h1 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hxNot
    have h2 : fderiv ℝ ζ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hxNot (tsupport_fderiv_subset hm))
    rw [cutoffD, h1, h2, zero_mul, zero_mul, map_zero, add_zero]

private theorem cutoff_stokes_weakDiv {t : ℝ} {ζ : Cartesian → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_supp : HasCompactSupport ζ)
    (hζ_ball : tsupport ζ ⊆ ball (0 : Cartesian) t)
    {u : Cartesian → Cartesian} {d : Cartesian → ℝ} (hu : ContDiff ℝ ∞ u)
    (hDiv : ∀ x ∈ ball (0 : Cartesian) t, divergenceOf (fderiv ℝ u x) = d x)
    (φ : Cartesian → ℝ) (_hφ_supp : HasCompactSupport φ) (hφ_cd : ContDiff ℝ ∞ φ) :
    ∫ x : Cartesian, ∑ j : Fin 3, (cutoffU ζ u x).ofLp j * lineDeriv ℝ φ x (EuclideanSpace.single j 1) =
      - ∫ x : Cartesian, cutoffD ζ u d x * φ x := by
  have huc_cd : ContDiff ℝ ∞ (cutoffU ζ u) := hζ_cd.smul hu
  have huc_supp : HasCompactSupport (cutoffU ζ u) :=
    hζ_supp.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left ζ u)
  have hTerm (j : Fin 3) :
      ∫ x : Cartesian, (cutoffU ζ u x).ofLp j * lineDeriv ℝ φ x (EuclideanSpace.single j 1) =
        - ∫ x : Cartesian,
          lineDeriv ℝ (fun y => (cutoffU ζ u y).ofLp j) x (EuclideanSpace.single j 1) * φ x :=
    integral_mul_lineDeriv_eq_neg
      (huc_supp.comp_left (map_zero (EuclideanSpace.proj j (𝕜 := ℝ) (ι := Fin 3))))
      ((EuclideanSpace.proj j (𝕜 := ℝ) (ι := Fin 3)).contDiff.comp huc_cd) hφ_cd _
  have hIntTerm (j : Fin 3) :
      Integrable (fun x : Cartesian =>
        lineDeriv ℝ (fun y => (cutoffU ζ u y).ofLp j) x (basisVec j) * φ x) volume := by
    have hC1 : Continuous (fun x => lineDeriv ℝ (fun y => (cutoffU ζ u y).ofLp j) x (basisVec j)) := by
      have hEq : (fun x => lineDeriv ℝ (fun y => (cutoffU ζ u y).ofLp j) x (basisVec j)) =
          fun x => (fderiv ℝ (cutoffU ζ u) x (basisVec j)).ofLp j :=
        funext fun x => lineDeriv_ofLp_eq (huc_cd.differentiable (by simp) x) j (basisVec j)
      rw [hEq]
      exact (EuclideanSpace.proj j (𝕜 := ℝ) (ι := Fin 3)).continuous.comp
        ((ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp
          (huc_cd.continuous_fderiv (by simp)))
    have hS1 := hasCompactSupport_lineDeriv
      (huc_supp.comp_left (map_zero (EuclideanSpace.proj j (𝕜 := ℝ) (ι := Fin 3))))
      ((EuclideanSpace.proj j (𝕜 := ℝ) (ι := Fin 3)).contDiff.comp huc_cd) (basisVec j)
    exact (hC1.mul hφ_cd.continuous).integrable_of_hasCompactSupport hS1.mul_right
  calc
    ∫ x : Cartesian, ∑ j : Fin 3,
        (cutoffU ζ u x).ofLp j * lineDeriv ℝ φ x (EuclideanSpace.single j 1)
      = ∑ j : Fin 3, ∫ x : Cartesian,
          (cutoffU ζ u x).ofLp j * lineDeriv ℝ φ x (EuclideanSpace.single j 1) := by
        refine integral_finsetSum _ fun j _ => ?_
        have hC1 := (EuclideanSpace.proj j (𝕜 := ℝ) (ι := Fin 3)).continuous.comp huc_cd.continuous
        have hC2 : Continuous (fun x => lineDeriv ℝ φ x (EuclideanSpace.single j 1)) := by
          have hEq : (fun x => lineDeriv ℝ φ x (EuclideanSpace.single j 1)) =
              fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) :=
            funext fun x => (hφ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv
          rw [hEq]
          exact (ContinuousLinearMap.apply ℝ ℝ (basisVec j)).continuous.comp
            (hφ_cd.continuous_fderiv (by simp))
        exact (hC1.mul hC2).integrable_of_hasCompactSupport
          ((huc_supp.comp_left (map_zero (EuclideanSpace.proj j (𝕜 := ℝ) (ι := Fin 3)))).mul_right)
    _ = ∑ j : Fin 3, - ∫ x : Cartesian,
          lineDeriv ℝ (fun y => (cutoffU ζ u y).ofLp j) x (EuclideanSpace.single j 1) * φ x :=
        Finset.sum_congr rfl fun j _ => hTerm j
    _ = - ∑ j : Fin 3, ∫ x : Cartesian,
          lineDeriv ℝ (fun y => (cutoffU ζ u y).ofLp j) x (basisVec j) * φ x := by
        rw [Finset.sum_neg_distrib]; rfl
    _ = - ∫ x : Cartesian, ∑ j : Fin 3,
          lineDeriv ℝ (fun y => (cutoffU ζ u y).ofLp j) x (basisVec j) * φ x := by
        rw [← integral_finsetSum _ fun j _ => hIntTerm j]
    _ = - ∫ x : Cartesian, cutoffD ζ u d x * φ x := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← Finset.sum_mul, ← divergenceOf_fderiv_eq (huc_cd.differentiable (by simp) x),
          cutoff_stokes_div_eq hζ_cd hζ_ball hu hDiv x]

private theorem cutoff_stokes_weakMom {η : ℝ} {t : ℝ} {ζ : Cartesian → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_supp : HasCompactSupport ζ)
    (hζ_ball : tsupport ζ ⊆ ball (0 : Cartesian) t)
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {f : Cartesian → Cartesian}
    {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (hf : ContDiff ℝ ∞ f)
    (hΦ : ContDiff ℝ ∞ Φ) (hd : ContDiff ℝ ∞ d)
    (hDiv : ∀ x ∈ ball (0 : Cartesian) t, divergenceOf (fderiv ℝ u x) = d x)
    (hMom : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Cartesian) t →
      ∫ x : Cartesian, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
        ∫ x : Cartesian, inner ℝ (f x) (ψ x))
    (ψ : Cartesian → Cartesian) (hψ_supp : HasCompactSupport ψ) (hψ_cd : ContDiff ℝ ∞ ψ) :
    η * (∫ x : Cartesian, ∑ l : Fin 3, ∑ k : Fin 3,
      lineDeriv ℝ (fun y => (cutoffU ζ u y).ofLp l) x (EuclideanSpace.single k 1) *
        lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single k 1)) -
      ∫ x : Cartesian, cutoffP ζ p x * ∑ l : Fin 3,
        lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single l 1) =
    ∫ x : Cartesian, ∑ l : Fin 3, (cutoffF η ζ u p f Φ x).ofLp l * (ψ x).ofLp l -
      ∑ l : Fin 3, ∑ k : Fin 3,
        ((cutoffPhi η ζ u Φ x) (EuclideanSpace.single k 1)).ofLp l *
          lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single k 1) -
      η * ∑ l : Fin 3,
        cutoffD ζ u d x * lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single l 1) := by
  have hDζ_cd : ContDiff ℝ ∞ (fderiv ℝ ζ) := hζ_cd.fderiv_right (by simp)
  have hDu_cd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  obtain ⟨huc_supp, huc_cd, hpc_supp, hpc_cd, hfc_supp, hfc_cd, _,
    hΦc_supp, hΦc_cd, _, hdc_supp, hdc_cd, _⟩ :=
    cutoff_stokes_reg (η := η) hζ_cd hζ_supp hζ_ball hu hp hf hΦ hd
  let idT : Tensor := ContinuousLinearMap.id ℝ Cartesian
  have hStress_cd : ContDiff ℝ ∞ (fun x => stress η (p x) (fderiv ℝ u x) + Φ x) :=
    ((hp.neg.smul contDiff_const).add ((strainCLM.contDiff.comp hDu_cd).const_smul (2 * η))).add hΦ
  let ζψ : Cartesian → Cartesian := fun y => ζ y • ψ y
  have hζψ_cd : ContDiff ℝ ∞ ζψ := hζ_cd.smul hψ_cd
  have hζψ_supp : HasCompactSupport ζψ :=
    hζ_supp.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left ζ ψ)
  have hζψ_ball : tsupport ζψ ⊆ ball (0 : Cartesian) t :=
    (tsupport_smul_subset_left ζ ψ).trans hζ_ball
  have hPtStress (x : Cartesian) :
      frobeniusPairing (stress η (cutoffP ζ p x) (fderiv ℝ (cutoffU ζ u) x) +
          cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x) =
        frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζψ x) -
          inner ℝ (vecContractionCLM (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζ x))
            (ψ x) := by
    have hfdu : fderiv ℝ (cutoffU ζ u) x = ζ x • fderiv ℝ u x + (fderiv ℝ ζ x).smulRight (u x) :=
      fderiv_smul (hζ_cd.differentiable (by simp) x) (hu.differentiable (by simp) x)
    have hfdψ : fderiv ℝ ζψ x = ζ x • fderiv ℝ ψ x + (fderiv ℝ ζ x).smulRight (ψ x) :=
      fderiv_smul (hζ_cd.differentiable (by simp) x) (hψ_cd.differentiable (by simp) x)
    have hStrEq : stress η (cutoffP ζ p x) (fderiv ℝ (cutoffU ζ u) x) + cutoffPhi η ζ u Φ x =
        ζ x • (stress η (p x) (fderiv ℝ u x) + Φ x) := by
      have hAdjAdd : ContinuousLinearMap.adjoint (ζ x • fderiv ℝ u x + (fderiv ℝ ζ x).smulRight (u x)) =
          ζ x • ContinuousLinearMap.adjoint (fderiv ℝ u x) +
            ContinuousLinearMap.adjoint ((fderiv ℝ ζ x).smulRight (u x)) := by
        have hAdjSmul : ContinuousLinearMap.adjoint (ζ x • fderiv ℝ u x) =
            ζ x • ContinuousLinearMap.adjoint (fderiv ℝ u x) :=
          ContinuousLinearMap.adjoint.map_smul (ζ x) (fderiv ℝ u x)
        rw [map_add, hAdjSmul]
      ext y
      simp only [cutoffP, cutoffPhi, stress, hfdu, strain, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, hAdjAdd, strainSmulRightCLM, LinearMap.mkContinuous₂_apply,
        LinearMap.mk₂_apply, ContinuousLinearMap.smulRight_apply]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hStrEq, frobeniusPairing_smul_left, ← frobeniusPairing_smul_right, hfdψ,
      frobeniusPairing_add_right, frobeniusPairing_smulRight]
    ring
  have hIntLeft : Integrable (fun x : Cartesian =>
      frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζψ x)) volume := by
    have hCont : Continuous (fun x =>
        frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζψ x)) := by
      refine continuous_finsetSum _ fun k _ => Continuous.inner ?_ ?_
      · exact (ContinuousLinearMap.apply ℝ Cartesian (basisVec k)).continuous.comp hStress_cd.continuous
      · exact (ContinuousLinearMap.apply ℝ Cartesian (basisVec k)).continuous.comp
          (hζψ_cd.continuous_fderiv (by simp))
    have hSupp : HasCompactSupport (fun x =>
        frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζψ x)) := by
      refine hζψ_supp.isCompact.of_isClosed_subset (isClosed_tsupport _) ?_
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ζψ)
      by_contra hNot
      apply hx
      have h0 : fderiv ℝ ζψ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => hNot (tsupport_fderiv_subset hm))
      simp [frobeniusPairing, h0]
    exact hCont.integrable_of_hasCompactSupport hSupp
  have hIntRight : Integrable (fun x : Cartesian =>
      inner ℝ (vecContractionCLM (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζ x))
        (ψ x)) volume := by
    have hCont : Continuous (fun x =>
        inner ℝ (vecContractionCLM (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζ x)) (ψ x)) :=
      Continuous.inner ((vecContractionCLM.continuous.comp hStress_cd.continuous).clm_apply hDζ_cd.continuous)
        hψ_cd.continuous
    have hSupp : HasCompactSupport (fun x =>
        inner ℝ (vecContractionCLM (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζ x)) (ψ x)) := by
      refine hψ_supp.isCompact.of_isClosed_subset (isClosed_tsupport _) ?_
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ψ)
      by_contra hNot
      apply hx
      simp [image_eq_zero_of_notMem_tsupport hNot]
    exact hCont.integrable_of_hasCompactSupport hSupp
  have hMomFc : ∫ x : Cartesian,
      frobeniusPairing (stress η (cutoffP ζ p x) (fderiv ℝ (cutoffU ζ u) x) +
        cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x) =
      ∫ x : Cartesian, inner ℝ (cutoffF η ζ u p f Φ x) (ψ x) := by
    calc
      ∫ x : Cartesian,
          frobeniusPairing (stress η (cutoffP ζ p x) (fderiv ℝ (cutoffU ζ u) x) +
            cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x)
        = (∫ x : Cartesian,
            frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζψ x)) -
            ∫ x : Cartesian,
              inner ℝ (vecContractionCLM (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζ x))
                (ψ x) := by
            rw [integral_congr_ae (Eventually.of_forall hPtStress), integral_sub hIntLeft hIntRight]
      _ = (∫ x : Cartesian, inner ℝ (f x) (ζψ x)) -
            ∫ x : Cartesian,
              inner ℝ (vecContractionCLM (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζ x))
                (ψ x) := by
            congr 1
            exact hMom ζψ hζψ_cd hζψ_supp hζψ_ball
      _ = ∫ x : Cartesian, inner ℝ (cutoffF η ζ u p f Φ x) (ψ x) := by
            have hIntF : Integrable (fun x : Cartesian => inner ℝ (f x) (ζψ x)) volume := by
              refine (Continuous.inner hf.continuous hζψ_cd.continuous).integrable_of_hasCompactSupport ?_
              refine hζψ_supp.isCompact.of_isClosed_subset (isClosed_tsupport _) ?_
              refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ζψ)
              by_contra hNot; apply hx
              simp [image_eq_zero_of_notMem_tsupport hNot]
            rw [← integral_sub hIntF hIntRight]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            simp only [cutoffF, ζψ, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
  have hPtLHS (x : Cartesian) :
      frobeniusPairing (stress η (cutoffP ζ p x) (fderiv ℝ (cutoffU ζ u) x) +
          cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x) =
        η * frobeniusPairing (fderiv ℝ (cutoffU ζ u) x) (fderiv ℝ ψ x) +
        η * frobeniusPairing (ContinuousLinearMap.adjoint (fderiv ℝ (cutoffU ζ u) x)) (fderiv ℝ ψ x) -
        cutoffP ζ p x * divergenceOf (fderiv ℝ ψ x) +
        frobeniusPairing (cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x) := by
    have hExp : stress η (cutoffP ζ p x) (fderiv ℝ (cutoffU ζ u) x) + cutoffPhi η ζ u Φ x =
        η • fderiv ℝ (cutoffU ζ u) x +
          η • ContinuousLinearMap.adjoint (fderiv ℝ (cutoffU ζ u) x) +
          (-cutoffP ζ p x) • idT + cutoffPhi η ζ u Φ x := by
      simp only [stress, strain, idT]
      ext y
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hExp, frobeniusPairing_add_left, frobeniusPairing_add_left, frobeniusPairing_add_left,
      frobeniusPairing_smul_left, frobeniusPairing_smul_left, frobeniusPairing_smul_left,
      frobeniusPairing_id]
    ring
  have hC1 : Integrable (fun x : Cartesian =>
      η * frobeniusPairing (fderiv ℝ (cutoffU ζ u) x) (fderiv ℝ ψ x)) volume := by
    have hCont : Continuous (fun x => η * frobeniusPairing (fderiv ℝ (cutoffU ζ u) x) (fderiv ℝ ψ x)) :=
      continuous_const.mul (continuous_finsetSum _ fun k _ => Continuous.inner
        ((ContinuousLinearMap.apply ℝ Cartesian (basisVec k)).continuous.comp (huc_cd.continuous_fderiv (by simp)))
        ((ContinuousLinearMap.apply ℝ Cartesian (basisVec k)).continuous.comp (hψ_cd.continuous_fderiv (by simp))))
    have hSupp : HasCompactSupport (fun x =>
        η * frobeniusPairing (fderiv ℝ (cutoffU ζ u) x) (fderiv ℝ ψ x)) :=
      (hasCompactSupport_fderiv hψ_supp).isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx => by
          by_contra hNot; apply hx
          have h0 := image_eq_zero_of_notMem_tsupport hNot
          simp [frobeniusPairing, h0]) (isClosed_tsupport _))
    exact hCont.integrable_of_hasCompactSupport hSupp
  have hC2 : Integrable (fun x : Cartesian =>
      η * frobeniusPairing (ContinuousLinearMap.adjoint (fderiv ℝ (cutoffU ζ u) x))
        (fderiv ℝ ψ x)) volume := by
    have hCont : Continuous (fun x =>
        η * frobeniusPairing (ContinuousLinearMap.adjoint (fderiv ℝ (cutoffU ζ u) x))
          (fderiv ℝ ψ x)) := by
      have hEq : (fun x =>
          η * frobeniusPairing (ContinuousLinearMap.adjoint (fderiv ℝ (cutoffU ζ u) x))
            (fderiv ℝ ψ x)) =
          fun x => η * ∑ k : Fin 3, ∑ l : Fin 3,
            (fderiv ℝ (cutoffU ζ u) x (basisVec l)).ofLp k * (fderiv ℝ ψ x (basisVec k)).ofLp l := by
        ext x; rw [frobeniusPairing_adjoint_eq]
      rw [hEq]
      exact continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
        ((EuclideanSpace.proj k (𝕜 := ℝ) (ι := Fin 3)).continuous.comp
          ((ContinuousLinearMap.apply ℝ Cartesian (basisVec l)).continuous.comp
            (huc_cd.continuous_fderiv (by simp)))).mul
        ((EuclideanSpace.proj l (𝕜 := ℝ) (ι := Fin 3)).continuous.comp
          ((ContinuousLinearMap.apply ℝ Cartesian (basisVec k)).continuous.comp
            (hψ_cd.continuous_fderiv (by simp)))))
    have hSupp : HasCompactSupport (fun x =>
        η * frobeniusPairing (ContinuousLinearMap.adjoint (fderiv ℝ (cutoffU ζ u) x))
          (fderiv ℝ ψ x)) :=
      (hasCompactSupport_fderiv hψ_supp).isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx => by
          by_contra hNot; apply hx
          have h0 := image_eq_zero_of_notMem_tsupport hNot
          simp [frobeniusPairing, h0]) (isClosed_tsupport _))
    exact hCont.integrable_of_hasCompactSupport hSupp
  have hC3 : Integrable (fun x : Cartesian => cutoffP ζ p x * divergenceOf (fderiv ℝ ψ x)) volume := by
    have hCont : Continuous (fun x => cutoffP ζ p x * divergenceOf (fderiv ℝ ψ x)) :=
      hpc_cd.continuous.mul (continuous_finsetSum _ fun i _ =>
        (EuclideanSpace.proj i (𝕜 := ℝ) (ι := Fin 3)).continuous.comp
          ((ContinuousLinearMap.apply ℝ Cartesian (basisVec i)).continuous.comp
            (hψ_cd.continuous_fderiv (by simp))))
    exact hCont.integrable_of_hasCompactSupport hpc_supp.mul_right
  have hC4 : Integrable (fun x : Cartesian => frobeniusPairing (cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x)) volume := by
    have hCont : Continuous (fun x => frobeniusPairing (cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x)) :=
      continuous_finsetSum _ fun k _ => Continuous.inner
        ((ContinuousLinearMap.apply ℝ Cartesian (basisVec k)).continuous.comp hΦc_cd.continuous)
        ((ContinuousLinearMap.apply ℝ Cartesian (basisVec k)).continuous.comp (hψ_cd.continuous_fderiv (by simp)))
    have hSupp : HasCompactSupport (fun x => frobeniusPairing (cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x)) :=
      hΦc_supp.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx => by
          by_contra hNot; apply hx
          have h0 := image_eq_zero_of_notMem_tsupport hNot
          simp [frobeniusPairing, h0]) (isClosed_tsupport _))
    exact hCont.integrable_of_hasCompactSupport hSupp
  have hC5 : Integrable (fun x : Cartesian => inner ℝ (cutoffF η ζ u p f Φ x) (ψ x)) volume :=
    (Continuous.inner hfc_cd.continuous hψ_cd.continuous).integrable_of_hasCompactSupport
      (hfc_supp.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx => by
          by_contra hNot; apply hx
          simp [image_eq_zero_of_notMem_tsupport hNot]) (isClosed_tsupport _)))
  have hIBP_adj := congrArg (η * ·)
    (integral_frobeniusPairing_adjoint huc_supp huc_cd hψ_supp hψ_cd)
  have hSplit :
      η * (∫ x : Cartesian, frobeniusPairing (fderiv ℝ (cutoffU ζ u) x) (fderiv ℝ ψ x)) +
      η * (∫ x : Cartesian, cutoffD ζ u d x * divergenceOf (fderiv ℝ ψ x)) -
      (∫ x : Cartesian, cutoffP ζ p x * divergenceOf (fderiv ℝ ψ x)) +
      (∫ x : Cartesian, frobeniusPairing (cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x)) =
      ∫ x : Cartesian, inner ℝ (cutoffF η ζ u p f Φ x) (ψ x) := by
    have h1234 :
        (∫ x : Cartesian,
          frobeniusPairing (stress η (cutoffP ζ p x) (fderiv ℝ (cutoffU ζ u) x) +
            cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x)) =
          (∫ x, η * frobeniusPairing (fderiv ℝ (cutoffU ζ u) x) (fderiv ℝ ψ x)) +
          (∫ x, η * frobeniusPairing (ContinuousLinearMap.adjoint (fderiv ℝ (cutoffU ζ u) x))
            (fderiv ℝ ψ x)) -
          (∫ x, cutoffP ζ p x * divergenceOf (fderiv ℝ ψ x)) +
          (∫ x, frobeniusPairing (cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x)) := by
      rw [integral_congr_ae (Eventually.of_forall hPtLHS)]
      have ha := integral_add ((hC1.add hC2).sub hC3) hC4
      have hb := integral_sub (hC1.add hC2) hC3
      have hc := integral_add hC1 hC2
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb hc
      rw [ha, hb, hc]
    rw [integral_const_mul, integral_const_mul] at h1234
    rw [h1234, hIBP_adj] at hMomFc
    have hD_cong : (∫ x : Cartesian,
        divergenceOf (fderiv ℝ (cutoffU ζ u) x) * divergenceOf (fderiv ℝ ψ x)) =
        ∫ x : Cartesian, cutoffD ζ u d x * divergenceOf (fderiv ℝ ψ x) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only
        rw [cutoff_stokes_div_eq hζ_cd hζ_ball hu hDiv x])
    rwa [hD_cong] at hMomFc
  have hC2_dc : Integrable (fun x : Cartesian => η * (cutoffD ζ u d x * divergenceOf (fderiv ℝ ψ x))) volume := by
    have hCont : Continuous (fun x => η * (cutoffD ζ u d x * divergenceOf (fderiv ℝ ψ x))) :=
      continuous_const.mul (hdc_cd.continuous.mul (continuous_finsetSum _ fun i _ =>
        (EuclideanSpace.proj i (𝕜 := ℝ) (ι := Fin 3)).continuous.comp
          ((ContinuousLinearMap.apply ℝ Cartesian (basisVec i)).continuous.comp
            (hψ_cd.continuous_fderiv (by simp)))))
    exact hCont.integrable_of_hasCompactSupport
      (hdc_supp.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx => by
          by_contra hNot; apply hx
          have h0 : cutoffD ζ u d x = 0 := image_eq_zero_of_notMem_tsupport hNot
          simp [h0]) (isClosed_tsupport _)))
  have hEtaD :
      (∫ x : Cartesian, η * (cutoffD ζ u d x * divergenceOf (fderiv ℝ ψ x))) =
        η * ∫ x : Cartesian, cutoffD ζ u d x * divergenceOf (fderiv ℝ ψ x) :=
    integral_const_mul η _
  have hMoved :
      η * (∫ x : Cartesian, frobeniusPairing (fderiv ℝ (cutoffU ζ u) x) (fderiv ℝ ψ x)) -
        ∫ x : Cartesian, cutoffP ζ p x * divergenceOf (fderiv ℝ ψ x) =
      ∫ x : Cartesian,
        inner ℝ (cutoffF η ζ u p f Φ x) (ψ x) -
          frobeniusPairing (cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x) -
          η * (cutoffD ζ u d x * divergenceOf (fderiv ℝ ψ x)) := by
    have hs1 := integral_sub hC5 hC4
    have hs2 := integral_sub (hC5.sub hC4) hC2_dc
    dsimp only [Pi.sub_apply] at hs1 hs2
    rw [hs2, hs1]
    linarith [hSplit, hEtaD]
  have hEqL :
      (∫ x : Cartesian, frobeniusPairing (fderiv ℝ (cutoffU ζ u) x) (fderiv ℝ ψ x)) =
        ∫ x : Cartesian, ∑ l : Fin 3, ∑ k : Fin 3,
          lineDeriv ℝ (fun y => (cutoffU ζ u y).ofLp l) x (EuclideanSpace.single k 1) *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single k 1) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    simp only [frobeniusPairing, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [lineDeriv_ofLp_eq (huc_cd.differentiable (by simp) x) l (EuclideanSpace.single k 1),
      lineDeriv_ofLp_eq (hψ_cd.differentiable (by simp) x) l (EuclideanSpace.single k 1), mul_comm]
    rfl
  have hEqP :
      (∫ x : Cartesian, cutoffP ζ p x * divergenceOf (fderiv ℝ ψ x)) =
        ∫ x : Cartesian, cutoffP ζ p x * ∑ l : Fin 3,
          lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single l 1) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [divergenceOf_fderiv_eq (hψ_cd.differentiable (by simp) x)]
    rfl
  have hEqR :
      (∫ x : Cartesian,
          inner ℝ (cutoffF η ζ u p f Φ x) (ψ x) -
            frobeniusPairing (cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x) -
            η * (cutoffD ζ u d x * divergenceOf (fderiv ℝ ψ x))) =
        ∫ x : Cartesian, ∑ l : Fin 3, (cutoffF η ζ u p f Φ x).ofLp l * (ψ x).ofLp l -
          ∑ l : Fin 3, ∑ k : Fin 3,
            ((cutoffPhi η ζ u Φ x) (EuclideanSpace.single k 1)).ofLp l *
              lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single k 1) -
          η * ∑ l : Fin 3, cutoffD ζ u d x *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single l 1) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have h1 : inner ℝ (cutoffF η ζ u p f Φ x) (ψ x) =
        ∑ l : Fin 3, (cutoffF η ζ u p f Φ x).ofLp l * (ψ x).ofLp l := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : frobeniusPairing (cutoffPhi η ζ u Φ x) (fderiv ℝ ψ x) =
        ∑ l : Fin 3, ∑ k : Fin 3,
          ((cutoffPhi η ζ u Φ x) (EuclideanSpace.single k 1)).ofLp l *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single k 1) := by
      simp only [frobeniusPairing, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      rw [lineDeriv_ofLp_eq (hψ_cd.differentiable (by simp) x) l (EuclideanSpace.single k 1), mul_comm]
      rfl
    have h3 : η * (cutoffD ζ u d x * divergenceOf (fderiv ℝ ψ x)) =
        η * ∑ l : Fin 3, cutoffD ζ u d x *
          lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single l 1) := by
      rw [divergenceOf_fderiv_eq (hψ_cd.differentiable (by simp) x), Finset.mul_sum]
      rfl
    rw [h1, h2, h3]
  rw [hEqL, hEqP, hEqR] at hMoved
  exact hMoved

/-! ### Step bounds and dyadic interior Schauder iteration for smooth solutions -/

private theorem norm_le_of_forceBound_zero {f : Cartesian → Cartesian} {s β Bf : ℝ}
    (_hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hFB : ForceBound (ball (0 : Cartesian) s) β f Bf 0) :
    ∀ x ∈ ball (0 : Cartesian) s, ‖f x‖ ≤ Bf := by
  intro x hx
  by_contra! hLt
  let W : Set Cartesian := ball (0 : Cartesian) s ∩ (fun y => ‖f y‖) ⁻¹' Ioi Bf
  have hW_open : IsOpen W :=
    isOpen_ball.inter (isOpen_Ioi.preimage hf.continuous.norm)
  have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨x, hx, hLt⟩
  have hNull : volume (ball (0 : Cartesian) s ∩ {y | ¬ ‖f y‖ ≤ Bf}) = 0 := by
    have hAe : ∀ᵐ y ∂(volume.restrict (ball (0 : Cartesian) s)), ‖f y‖ ≤ Bf := hFB.2.2
    rw [ae_iff, Measure.restrict_apply'] at hAe
    · simpa only [Set.inter_comm] using hAe
    · exact measurableSet_ball
  have hSub : W ⊆ ball (0 : Cartesian) s ∩ {y | ¬ ‖f y‖ ≤ Bf} := fun y hy =>
    ⟨hy.1, not_le.mpr hy.2⟩
  exact absurd (hW_pos.trans_le (measure_mono hSub)) (by rw [hNull]; exact lt_irrefl 0)

private theorem l2Norm_ball_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Cartesian → F} {s t : ℝ} (hst : s ≤ t)
    (hg : MemLp g 2 (volume.restrict (ball (0 : Cartesian) t))) :
    l2Norm (ball (0 : Cartesian) s) g ≤ l2Norm (ball (0 : Cartesian) t) g := by
  dsimp only [l2Norm]
  exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
    (eLpNorm_mono_measure g (Measure.restrict_mono (ball_subset_ball hst) le_rfl))

private theorem rpow_neg_mono_delta {δ R_max : ℝ} (hδ₀ : 0 < δ) (hδR : δ ≤ R_max)
    {a b : ℕ} (hab : a ≤ b) :
    δ ^ (-(a : ℝ)) ≤ (max 1 R_max) ^ b * δ ^ (-(b : ℝ)) := by
  have hExp : -(a : ℝ) = ((b - a : ℕ) : ℝ) + -(b : ℝ) := by
    rw [Nat.cast_sub hab]; ring
  rw [hExp, Real.rpow_add hδ₀]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hδ₀.le _)
  have hBase : δ ^ ((b - a : ℕ) : ℝ) ≤ (max 1 R_max) ^ ((b - a : ℕ) : ℝ) :=
    Real.rpow_le_rpow hδ₀.le (hδR.trans (le_max_right 1 R_max)) (Nat.cast_nonneg _)
  have hExpLe : (max 1 R_max) ^ ((b - a : ℕ) : ℝ) ≤ (max 1 R_max) ^ (b : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (le_max_left 1 R_max)
      (Nat.cast_le.mpr (Nat.sub_le b a))
  simpa only [Real.rpow_natCast] using hBase.trans hExpLe

private theorem rpow_neg_mono_unit {l : ℝ} (hl₀ : 0 < l) (hl₁ : l ≤ 1)
    {a b : ℕ} (hab : a ≤ b) :
    l ^ (-(a : ℝ)) ≤ l ^ (-(b : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_ge hl₀ hl₁ (neg_le_neg (Nat.cast_le.mpr hab))

private theorem norm_strainSmulRightCLM_le (L : Cartesian →L[ℝ] ℝ) (w : Cartesian) :
    ‖strainSmulRightCLM L w‖ ≤ 1 * ‖L‖ * ‖w‖ := by
  rw [one_mul]
  change ‖strain (L.smulRight w)‖ ≤ ‖L‖ * ‖w‖
  refine (norm_strainCLM_le (L.smulRight w)).trans ?_
  exact ContinuousLinearMap.opNorm_le_bound (L.smulRight w) (by positivity) fun h => by
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    calc
      |L h| * ‖w‖ ≤ (‖L‖ * ‖h‖) * ‖w‖ := mul_le_mul_of_nonneg_right (L.le_opNorm h) (norm_nonneg w)
      _ = ‖L‖ * ‖w‖ * ‖h‖ := by ring

private theorem norm_innerScalCLM_le (u : Cartesian) (L : Cartesian →L[ℝ] ℝ) :
    ‖innerScalCLM u L‖ ≤ 3 * ‖u‖ * ‖L‖ := by
  change ‖∑ j : Fin 3, u.ofLp j * L (basisVec j)‖ ≤ 3 * ‖u‖ * ‖L‖
  refine (norm_sum_le Finset.univ _).trans ?_
  calc
    ∑ j : Fin 3, ‖u.ofLp j * L (basisVec j)‖
      ≤ ∑ _j : Fin 3, ‖u‖ * ‖L‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        have hu : ‖u.ofLp j‖ ≤ ‖u‖ := PiLp.norm_apply_le u j
        have hL : ‖L (basisVec j)‖ ≤ ‖L‖ := by
          simpa only [norm_basisVec, mul_one] using L.le_opNorm (basisVec j)
        exact mul_le_mul hu hL (norm_nonneg _) (norm_nonneg u)
    _ = 3 * ‖u‖ * ‖L‖ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private noncomputable def scalarToTensorCLM : ℝ →L[ℝ] Tensor :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (-ContinuousLinearMap.id ℝ Cartesian)

private theorem norm_scalarToTensorCLM_le : ‖scalarToTensorCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound scalarToTensorCLM zero_le_one fun c => ?_
  simp only [scalarToTensorCLM, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    norm_smul, Real.norm_eq_abs, norm_neg, one_mul]
  have hid : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  exact mul_le_of_le_one_right (abs_nonneg c) hid

private theorem stress_eq_linear (η : ℝ) (c : ℝ) (A : Tensor) :
    stress η c A = scalarToTensorCLM c + ((2 * η) • strainCLM) A := by
  ext v
  simp only [stress, scalarToTensorCLM, strainCLM, add_apply, smul_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

private theorem holderData_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {g : E → F} {m : ℕ} {β B : ℝ}
    (h : HolderData U g m β B) : 0 ≤ B := by
  obtain ⟨_J, M, H, hBd, hSum⟩ := h
  exact (add_nonneg (Finset.sum_nonneg fun j hj => hBd.M_nonneg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    hBd.H_nonneg).trans hSum

private theorem holderNorm_jetsBall_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Cartesian → F) (m : ℕ) {s t β : ℝ} (hst : s = t) (hg : ContDiff ℝ ∞ g) :
    (jetsBall g m s hg).holderNorm β = (jetsBall g m t hg).holderNorm β := by
  subst hst; rfl

private theorem holderData_stress {η : ℝ} (hη : 0 < η) {p : Cartesian → ℝ} {u : Cartesian → Cartesian}
    {m : ℕ} {t β Bp Bu : ℝ}
    (hpB : HolderData (ball (0 : Cartesian) t) p m β Bp)
    (hDuB : HolderData (ball (0 : Cartesian) t) (fderiv ℝ u) m β Bu) :
    HolderData (ball (0 : Cartesian) t) (fun x => stress η (p x) (fderiv ℝ u x)) m β
      (Bp + (2 * η) * Bu) := by
  have hBp : 0 ≤ Bp := holderData_nonneg hpB
  have hBu : 0 ≤ Bu := holderData_nonneg hDuB
  have h1 : HolderData (ball (0 : Cartesian) t) (fun x => scalarToTensorCLM (p x)) m β Bp :=
    holderData_mono (holderData_compCLM scalarToTensorCLM hpB)
      (mul_le_of_le_one_left hBp norm_scalarToTensorCLM_le)
  have hNormL : ‖(2 * η) • strainCLM‖ ≤ 2 * η := by
    refine ContinuousLinearMap.opNorm_le_bound ((2 * η) • strainCLM) (by positivity) fun A => ?_
    rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_strainCLM_le A) (by positivity)
  have h2 : HolderData (ball (0 : Cartesian) t) (fun x => ((2 * η) • strainCLM) (fderiv ℝ u x))
      m β ((2 * η) * Bu) :=
    holderData_mono (holderData_compCLM ((2 * η) • strainCLM) hDuB)
      (mul_le_mul_of_nonneg_right hNormL hBu)
  have hEq : (fun x => stress η (p x) (fderiv ℝ u x)) =
      fun x => scalarToTensorCLM (p x) + ((2 * η) • strainCLM) (fderiv ℝ u x) := by
    funext x; exact stress_eq_linear η (p x) (fderiv ℝ u x)
  rw [hEq]
  exact holderData_add h1 h2

private theorem cutoff_schauder_step_zero {η β r R_max : ℝ}
    (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hR : r < R_max) :
    ∃ C_step ≥ 0, ∀ {s t l : ℝ}, r ≤ s → s < t → t ≤ R_max →
      0 < l → l ≤ min (1 / 2) (r / 4) →
      ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {f : Cartesian → Cartesian}
        {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
        (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (_hf : ContDiff ℝ ∞ f)
        (_hΦ : ContDiff ℝ ∞ Φ) (_hd : ContDiff ℝ ∞ d),
        MemLp u 2 (volume.restrict (ball (0 : Cartesian) R_max)) →
        MemLp p 2 (volume.restrict (ball (0 : Cartesian) R_max)) →
        (∀ x ∈ ball (0 : Cartesian) R_max, divergenceOf (fderiv ℝ u x) = d x) →
        (∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ ball (0 : Cartesian) R_max →
          ∫ x : Cartesian, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
            ∫ x : Cartesian, inner ℝ (f x) (ψ x)) →
        ∀ {Bf BΦ Bd : ℝ},
          ForceBound (ball (0 : Cartesian) R_max) β f Bf 0 →
          HolderData (ball (0 : Cartesian) R_max) Φ 0 β BΦ →
          HolderData (ball (0 : Cartesian) R_max) d 0 β Bd →
          (jetsBall u 1 s hu).holderNorm β + (jetsBall p 0 s hp).holderNorm β ≤
            C_step * (t - s) ^ (-(2 : ℝ)) *
              (Bf + BΦ + Bd +
                l ^ β * ((jetsBall u 1 t hu).holderNorm β + (jetsBall p 0 t hp).holderNorm β) +
                l ^ (-(3 : ℝ)) * (l2Norm (ball (0 : Cartesian) R_max) u +
                  l2Norm (ball (0 : Cartesian) R_max) p)) := by
  have hRpos : 0 < R_max := hr.trans hR
  obtain ⟨C_ws, hC_ws_nn, hWS⟩ := wholeSpace_schauder_zero_of_compactSupport hη hβ₀ hβ₁
  obtain ⟨C_I0, hCI0_nn, hInterp0⟩ := radial_interpolation (F := ℝ) 0 hβ₀ hβ₁
  obtain ⟨C_I1, hCI1_nn, hInterp1⟩ := radial_interpolation (F := Cartesian) 1 hβ₀ hβ₁
  obtain ⟨C_ζ0, hCζ0_nn, hShell0⟩ := shellCutoff_holderData 0 hRpos hβ₀ hβ₁
  obtain ⟨C_ζ1, hCζ1_nn, hShell1⟩ := shellCutoff_holderData 1 hRpos hβ₀ hβ₁
  obtain ⟨C_Dζ, hCDζ_nn, hDζ_norm⟩ := shellCutoff_iteratedFDeriv_norm_le 1
  obtain ⟨C_bRT, hCbRT_nn, hB_RT⟩ := holderData_bilinear 0
    (ContinuousLinearMap.lsmul ℝ (E := Tensor) ℝ)
    1 zero_le_one (fun c T => by rw [ContinuousLinearMap.lsmul_apply, norm_smul, one_mul])
  obtain ⟨C_bSS, hCbSS_nn, hB_SS⟩ := holderData_bilinear 0 strainSmulRightCLM
    1 zero_le_one norm_strainSmulRightCLM_le
  obtain ⟨C_bRR, hCbRR_nn, hB_RR⟩ := holderData_bilinear 0
    (ContinuousLinearMap.lsmul ℝ (E := ℝ) ℝ)
    1 zero_le_one (fun a b => by rw [ContinuousLinearMap.lsmul_apply, norm_smul, one_mul])
  obtain ⟨C_bIS, hCbIS_nn, hB_IS⟩ := holderData_bilinear 0 innerScalCLM
    3 (by norm_num) norm_innerScalCLM_le
  let R_ball : ℝ := max 1 (2 * R_max)
  let R_d : ℝ := max 1 R_max
  let V_max : ℝ := 1 + volume.real (ball (0 : Cartesian) R_max)
  let C_Y : ℝ := max 3 (max C_I0 C_I1)
  let K_F : ℝ := R_d ^ 2 + 3 * C_Dζ * R_d ^ 2 * (1 + 2 * η)
  let K_Phi : ℝ := C_bRT * C_ζ0 * R_d ^ 2 + (2 * η) * C_bSS * (1 + R_ball) * C_ζ1
  let K_D : ℝ := C_bRR * C_ζ0 * R_d ^ 2 + 3 * C_bIS * (1 + R_ball) * C_ζ1
  have hKF_nn : 0 ≤ K_F := by positivity
  have hKPhi_nn : 0 ≤ K_Phi := by positivity
  have hKD_nn : 0 ≤ K_D := by positivity
  have hVmax_nn : 0 ≤ V_max := by dsimp [V_max]; positivity
  let C_step : ℝ := 2 * C_ws * V_max * ((K_F + K_Phi + K_D) * (1 + C_Y))
  refine ⟨C_step, by positivity, fun {s t l} hrs hst htR hl hl_bd
      {u p f Φ d} hu hp hf hΦ hd hu_lp hp_lp hDiv hMom {Bf BΦ Bd} hFB hΦB hdB => ?_⟩
  have hs : 0 < s := hr.trans_le hrs
  have ht : 0 < t := hs.trans hst
  have hδ₀ : 0 < t - s := sub_pos.mpr hst
  have hδR : t - s ≤ R_max := by linarith
  have hl_one : l ≤ 1 := hl_bd.trans ((min_le_left _ _).trans (by norm_num))
  have hBf : 0 ≤ Bf := hFB.1
  have hBΦ : 0 ≤ BΦ := holderData_nonneg hΦB
  have hBd : 0 ≤ Bd := holderData_nonneg hdB
  let X_t : ℝ := (jetsBall u 1 t hu).holderNorm β + (jetsBall p 0 t hp).holderNorm β
  let L_max : ℝ := l2Norm (ball (0 : Cartesian) R_max) u + l2Norm (ball (0 : Cartesian) R_max) p
  have hXt_nn : 0 ≤ X_t := add_nonneg (holderNorm_jetsBall_nonneg u 1 hu) (holderNorm_jetsBall_nonneg p 0 hp)
  have hLmax_nn : 0 ≤ L_max := add_nonneg (by dsimp [l2Norm]; positivity) (by dsimp [l2Norm]; positivity)
  let Y : ℝ := C_Y * (l ^ β * X_t + l ^ (-(3 : ℝ)) * L_max)
  have hY_nn : 0 ≤ Y := by positivity
  have hp_mem_t : MemLp p 2 (volume.restrict (ball (0 : Cartesian) t)) :=
    hp_lp.mono_measure (Measure.restrict_mono (ball_subset_ball htR) le_rfl)
  have hu_mem_t : MemLp u 2 (volume.restrict (ball (0 : Cartesian) t)) :=
    hu_lp.mono_measure (Measure.restrict_mono (ball_subset_ball htR) le_rfl)
  have hp_bd : ∀ x ∈ closedBall (0 : Cartesian) t, ‖p x‖ ≤ Y := by
    intro x hx
    have h0 := hInterp0 hr (hrs.trans hst.le) hl hl_bd p hp hp_mem_t 0 le_rfl x hx
    rw [norm_iteratedFDeriv_zero] at h0
    have hX : (jetsBall p 0 t hp).holderNorm β ≤ X_t :=
      le_add_of_nonneg_left (holderNorm_jetsBall_nonneg u 1 hu)
    have hPow : l ^ (-(2 : ℝ)) ≤ l ^ (-(3 : ℝ)) := rpow_neg_mono_unit hl hl_one (by norm_num : 2 ≤ 3)
    have hL2 : l2Norm (ball (0 : Cartesian) t) p ≤ L_max :=
      (l2Norm_ball_mono htR hp_lp).trans (le_add_of_nonneg_left (by dsimp [l2Norm]; positivity))
    calc
      ‖p x‖ ≤ 3 * l ^ β * (jetsBall p 0 t hp).holderNorm β +
          C_I0 * l ^ (-(2 : ℝ)) * l2Norm (ball (0 : Cartesian) t) p := h0
      _ ≤ C_Y * (l ^ β * X_t) + C_Y * (l ^ (-(3 : ℝ)) * L_max) := by
          refine add_le_add ?_ ?_
          · have h3 : (3 : ℝ) ≤ C_Y := le_max_left 3 _
            calc
              3 * l ^ β * (jetsBall p 0 t hp).holderNorm β
                ≤ C_Y * l ^ β * (jetsBall p 0 t hp).holderNorm β :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hl.le _))
                    (holderNorm_jetsBall_nonneg p 0 hp)
              _ ≤ C_Y * (l ^ β * X_t) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hl.le _)) (by positivity)
          · have hC : C_I0 ≤ C_Y := (le_max_left C_I0 C_I1).trans (le_max_right 3 _)
            calc
              C_I0 * l ^ (-(2 : ℝ)) * l2Norm (ball (0 : Cartesian) t) p
                ≤ C_Y * l ^ (-(3 : ℝ)) * l2Norm (ball (0 : Cartesian) t) p :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hC hPow (Real.rpow_nonneg hl.le _) (by positivity))
                    (by dsimp [l2Norm]; positivity)
              _ ≤ C_Y * (l ^ (-(3 : ℝ)) * L_max) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hl.le _)) (by positivity)
      _ = Y := by dsimp [Y]; ring
  have hu_der_bd : ∀ j ≤ 1, ∀ x ∈ closedBall (0 : Cartesian) t, ‖iteratedFDeriv ℝ j u x‖ ≤ Y := by
    intro j hj x hx
    have h0 := hInterp1 hr (hrs.trans hst.le) hl hl_bd u hu hu_mem_t j hj x hx
    have hX : (jetsBall u 1 t hu).holderNorm β ≤ X_t :=
      le_add_of_nonneg_right (holderNorm_jetsBall_nonneg p 0 hp)
    have hL2 : l2Norm (ball (0 : Cartesian) t) u ≤ L_max :=
      (l2Norm_ball_mono htR hu_lp).trans (le_add_of_nonneg_right (by dsimp [l2Norm]; positivity))
    calc
      ‖iteratedFDeriv ℝ j u x‖ ≤ 3 * l ^ β * (jetsBall u 1 t hu).holderNorm β +
          C_I1 * l ^ (-(3 : ℝ)) * l2Norm (ball (0 : Cartesian) t) u := h0
      _ ≤ C_Y * (l ^ β * X_t) + C_Y * (l ^ (-(3 : ℝ)) * L_max) := by
          refine add_le_add ?_ ?_
          · have h3 : (3 : ℝ) ≤ C_Y := le_max_left 3 _
            calc
              3 * l ^ β * (jetsBall u 1 t hu).holderNorm β
                ≤ C_Y * l ^ β * (jetsBall u 1 t hu).holderNorm β :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hl.le _))
                    (holderNorm_jetsBall_nonneg u 1 hu)
              _ ≤ C_Y * (l ^ β * X_t) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hl.le _)) (by positivity)
          · have hC : C_I1 ≤ C_Y := (le_max_right C_I0 C_I1).trans (le_max_right 3 _)
            calc
              C_I1 * l ^ (-(3 : ℝ)) * l2Norm (ball (0 : Cartesian) t) u
                ≤ C_Y * l ^ (-(3 : ℝ)) * l2Norm (ball (0 : Cartesian) t) u :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hl.le _))
                    (by dsimp [l2Norm]; positivity)
              _ ≤ C_Y * (l ^ (-(3 : ℝ)) * L_max) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hl.le _)) (by positivity)
      _ = Y := by dsimp [Y]; ring
  have hDu_bd : ∀ x ∈ closedBall (0 : Cartesian) t, ‖fderiv ℝ u x‖ ≤ Y := by
    intro x hx
    have hEq : ‖fderiv ℝ u x‖ = ‖iteratedFDeriv ℝ 1 u x‖ := by
      simpa only [norm_iteratedFDeriv_zero] using norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := u) (x := x) (n := 0)
    rw [hEq]
    exact hu_der_bd 1 le_rfl x hx
  have hu_hold0 : HolderData (ball (0 : Cartesian) t) u 0 β ((1 + R_ball) * Y) := by
    simpa only [R_ball, Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one] using
      holderData_of_smooth_bound (m := 0) ht htR hβ₀.le hβ₁.le hu hY_nn hu_der_bd
  let ζ : Cartesian → ℝ := shellCutoff s t
  have hζ_cd : ContDiff ℝ ∞ ζ := shellCutoff_contDiff hs hst
  obtain ⟨hζ_ball, hζ_supp⟩ := shellCutoff_tsupport hs hst
  obtain ⟨huc_supp, huc_cd, hpc_supp, hpc_cd, hfc_supp, hfc_cd, hfc_ball,
    hΦc_supp, hΦc_cd, hΦc_ball, hdc_supp, hdc_cd, hdc_ball⟩ :=
    cutoff_stokes_reg (η := η) hζ_cd hζ_supp hζ_ball hu hp hf hΦ hd
  have hDiv_t : ∀ x ∈ ball (0 : Cartesian) t, divergenceOf (fderiv ℝ u x) = d x :=
    fun x hx => hDiv x (ball_subset_ball htR hx)
  have hMom_t : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Cartesian) t →
      ∫ x : Cartesian, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
        ∫ x : Cartesian, inner ℝ (f x) (ψ x) :=
    fun ψ hψ_cd hψ_supp hψ_ball =>
      hMom ψ hψ_cd hψ_supp (hψ_ball.trans (ball_subset_ball htR))
  have hWeakDiv : ∀ φ : Cartesian → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      ∫ x : Cartesian, ∑ j : Fin 3,
        (cutoffU ζ u x).ofLp j * lineDeriv ℝ φ x (EuclideanSpace.single j 1) =
        - ∫ x : Cartesian, cutoffD ζ u d x * φ x :=
    fun φ hφ_supp hφ_cd =>
      cutoff_stokes_weakDiv hζ_cd hζ_supp hζ_ball hu hDiv_t φ hφ_supp hφ_cd
  have hWeakMom : ∀ ψ : Cartesian → Cartesian, HasCompactSupport ψ → ContDiff ℝ ∞ ψ →
      η * (∫ x : Cartesian, ∑ l : Fin 3, ∑ k : Fin 3,
        lineDeriv ℝ (fun y => (cutoffU ζ u y).ofLp l) x (EuclideanSpace.single k 1) *
          lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single k 1)) -
        ∫ x : Cartesian, cutoffP ζ p x * ∑ l : Fin 3,
          lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single l 1) =
      ∫ x : Cartesian, ∑ l : Fin 3, (cutoffF η ζ u p f Φ x).ofLp l * (ψ x).ofLp l -
        ∑ l : Fin 3, ∑ k : Fin 3,
          ((cutoffPhi η ζ u Φ x) (EuclideanSpace.single k 1)).ofLp l *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single k 1) -
        η * ∑ l : Fin 3,
          cutoffD ζ u d x * lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single l 1) :=
    fun ψ hψ_supp hψ_cd =>
      cutoff_stokes_weakMom hζ_cd hζ_supp hζ_ball hu hp hf hΦ hd hDiv_t hMom_t ψ hψ_supp hψ_cd
  have hΦ_t : HolderData (ball (0 : Cartesian) t) Φ 0 β BΦ :=
    holderData_restrict_ball ht htR hβ₀.le hβ₁.le hΦ hΦB
  have hd_t : HolderData (ball (0 : Cartesian) t) d 0 β Bd :=
    holderData_restrict_ball ht htR hβ₀.le hβ₁.le hd hdB
  have hζ_h0 : HolderData (ball (0 : Cartesian) t) ζ 0 β (C_ζ0 * (t - s) ^ (-(1 : ℝ))) := by
    change HolderData (ball (0 : Cartesian) t) (shellCutoff s t) 0 β (C_ζ0 * (t - s) ^ (-(1 : ℝ)))
    simpa only [zero_add, Nat.cast_one] using hShell0 hs hst htR
  have hDζ_h0 : HolderData (ball (0 : Cartesian) t) (fderiv ℝ ζ) 0 β (C_ζ1 * (t - s) ^ (-(2 : ℝ))) := by
    have h1 : HolderData (ball (0 : Cartesian) t) ζ 1 β (C_ζ1 * (t - s) ^ (-(2 : ℝ))) := by
      simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hShell1 hs hst htR
    exact holderData_fderiv_of_contDiff ht hζ_cd h1
  let B_fc : ℝ := K_F * (t - s) ^ (-(2 : ℝ)) * (Bf + BΦ + Y)
  have hBfc_nn : 0 ≤ B_fc := by positivity
  have hfc_bd : ∀ x : Cartesian, ‖cutoffF η ζ u p f Φ x‖ ≤ B_fc := by
    intro x
    by_cases hx : x ∈ ball (0 : Cartesian) t
    · have hxR : x ∈ ball (0 : Cartesian) R_max := ball_subset_ball htR hx
      have hxCl : x ∈ closedBall (0 : Cartesian) t := ball_subset_closedBall hx
      have hf_x : ‖f x‖ ≤ Bf := norm_le_of_forceBound_zero hRpos hf hFB x hxR
      have hΦ_x : ‖Φ x‖ ≤ BΦ := by
        have h1 := norm_iteratedFDeriv_le_holderNorm ht hβ₀.le hβ₁.le hΦ (j := 0) le_rfl hxCl
        have h2 := holderNorm_jetsBall_le_of_holderData ht hΦ hΦ_t
        rw [norm_iteratedFDeriv_zero] at h1
        exact h1.trans h2
      have hStress_x : ‖stress η (p x) (fderiv ℝ u x) + Φ x‖ ≤ (1 + 2 * η) * Y + BΦ := by
        rw [stress_eq_linear]
        have hS1 : ‖scalarToTensorCLM (p x)‖ ≤ ‖p x‖ := by
          simpa only [Real.norm_eq_abs, one_mul] using
            (scalarToTensorCLM.le_opNorm (p x)).trans
              (mul_le_mul_of_nonneg_right norm_scalarToTensorCLM_le (norm_nonneg _))
        have hS2 : ‖((2 * η) • strainCLM) (fderiv ℝ u x)‖ ≤ (2 * η) * ‖fderiv ℝ u x‖ := by
          rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (norm_strainCLM_le _) (by positivity)
        have hS := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hS1 hS2)) hΦ_x)
        exact hS.trans ((add_le_add (add_le_add (hp_bd x hxCl)
          (mul_le_mul_of_nonneg_left (hDu_bd x hxCl) (by positivity))) le_rfl).trans_eq (by ring))
      have hζ_x : ‖ζ x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (shellCutoff_nonneg hs hst x)]
        exact shellCutoff_le_one hs hst x
      have hDζ_x : ‖fderiv ℝ ζ x‖ ≤ C_Dζ * R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) := by
        have h1 : ‖fderiv ℝ ζ x‖ ≤ C_Dζ * (t - s) ^ (-(1 : ℝ)) := by
          change ‖fderiv ℝ (shellCutoff s t) x‖ ≤ C_Dζ * (t - s) ^ (-(1 : ℝ))
          have hEq := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := shellCutoff s t) (x := x) (n := 0)
          rw [norm_iteratedFDeriv_zero] at hEq
          rw [hEq]
          simpa only [Nat.cast_one] using hDζ_norm hs hst x
        have h2 : (t - s) ^ (-(1 : ℝ)) ≤ R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) := by
          simpa only [R_d, Nat.cast_one, Nat.cast_ofNat] using
            rpow_neg_mono_delta hδ₀ hδR (a := 1) (b := 2) (by norm_num)
        calc
          ‖fderiv ℝ ζ x‖ ≤ C_Dζ * (t - s) ^ (-(1 : ℝ)) := h1
          _ ≤ C_Dζ * (R_d ^ 2 * (t - s) ^ (-(2 : ℝ))) :=
              mul_le_mul_of_nonneg_left h2 hCDζ_nn
          _ = C_Dζ * R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) := by ring
      have h1_le : (1 : ℝ) ≤ R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) := by
        simpa only [R_d, Nat.cast_zero, neg_zero, Real.rpow_zero, Nat.cast_ofNat] using
          rpow_neg_mono_delta hδ₀ hδR (a := 0) (b := 2) (by norm_num)
      have hTerm1 : ‖ζ x • f x‖ ≤ R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) * Bf := by
        rw [norm_smul]
        exact (mul_le_mul hζ_x hf_x (norm_nonneg _) zero_le_one).trans
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le hBf)
      have hTerm2 : ‖vecContractionCLM (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζ x)‖ ≤
          3 * C_Dζ * R_d ^ 2 * (1 + 2 * η) * (t - s) ^ (-(2 : ℝ)) * (BΦ + Y) := by
        refine (norm_vecContractionCLM_le _ _).trans ?_
        have hPos : 0 ≤ (1 + 2 * η) * Y + BΦ := by positivity
        have hLe : (1 + 2 * η) * Y + BΦ ≤ (1 + 2 * η) * (BΦ + Y) := by
          have : BΦ ≤ (1 + 2 * η) * BΦ := le_mul_of_one_le_left hBΦ (by linarith)
          linarith
        calc
          3 * ‖stress η (p x) (fderiv ℝ u x) + Φ x‖ * ‖fderiv ℝ ζ x‖
            ≤ 3 * ((1 + 2 * η) * (BΦ + Y)) * (C_Dζ * R_d ^ 2 * (t - s) ^ (-(2 : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hStress_x.trans hLe) (by norm_num))
                  hDζ_x (norm_nonneg _) (by positivity)
          _ = 3 * C_Dζ * R_d ^ 2 * (1 + 2 * η) * (t - s) ^ (-(2 : ℝ)) * (BΦ + Y) := by ring
      calc
        ‖cutoffF η ζ u p f Φ x‖ ≤ ‖ζ x • f x‖ +
            ‖vecContractionCLM (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ζ x)‖ :=
            norm_sub_le _ _
        _ ≤ R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) * Bf +
              3 * C_Dζ * R_d ^ 2 * (1 + 2 * η) * (t - s) ^ (-(2 : ℝ)) * (BΦ + Y) :=
            add_le_add hTerm1 hTerm2
        _ ≤ K_F * (t - s) ^ (-(2 : ℝ)) * (Bf + BΦ + Y) := by
            have hT1 : R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) * Bf ≤
                R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) * (Bf + BΦ + Y) :=
              mul_le_mul_of_nonneg_left (by linarith only [hBΦ, hY_nn]) (by positivity)
            have hT2 : 3 * C_Dζ * R_d ^ 2 * (1 + 2 * η) * (t - s) ^ (-(2 : ℝ)) * (BΦ + Y) ≤
                3 * C_Dζ * R_d ^ 2 * (1 + 2 * η) * (t - s) ^ (-(2 : ℝ)) * (Bf + BΦ + Y) :=
              mul_le_mul_of_nonneg_left (by linarith only [hBf]) (by positivity)
            dsimp only [K_F, B_fc]
            exact (add_le_add hT1 hT2).trans_eq (by ring)
    · have h0 : cutoffF η ζ u p f Φ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => hx (hfc_ball hm))
      rw [h0, norm_zero]
      exact hBfc_nn
  let B_Φc : ℝ := K_Phi * (t - s) ^ (-(2 : ℝ)) * (BΦ + Y)
  have hBΦc_nn : 0 ≤ B_Φc := by positivity
  have hΦc_hold : HolderData (ball (0 : Cartesian) t) (cutoffPhi η ζ u Φ) 0 β B_Φc := by
    have hT1 := hB_RT ht hβ₀.le hβ₁.le hζ_h0 hΦ_t
    have hT2 := hB_SS ht hβ₀.le hβ₁.le hDζ_h0 hu_hold0
    have hT2' := holderData_compCLM ((2 * η) • ContinuousLinearMap.id ℝ Tensor) hT2
    have hNormSmul : ‖(2 * η) • ContinuousLinearMap.id ℝ Tensor‖ ≤ 2 * η := by
      refine ContinuousLinearMap.opNorm_le_bound ((2 * η) • ContinuousLinearMap.id ℝ Tensor) (by positivity) fun T => ?_
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hT2_bd : HolderData (ball (0 : Cartesian) t)
        (fun x => (2 * η) • strainSmulRightCLM (fderiv ℝ ζ x) (u x)) 0 β
        ((2 * η) * (C_bSS * 1 * (C_ζ1 * (t - s) ^ (-(2 : ℝ))) * ((1 + R_ball) * Y))) :=
      holderData_mono hT2' (mul_le_mul_of_nonneg_right hNormSmul (by positivity))
    have hSub := holderData_sub hT1 hT2_bd (by positivity)
    have hR1 : (t - s) ^ (-(1 : ℝ)) ≤ R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) := by
      simpa only [R_d, Nat.cast_one, Nat.cast_ofNat] using
        rpow_neg_mono_delta hδ₀ hδR (a := 1) (b := 2) (by norm_num)
    refine holderData_mono hSub ?_
    calc
      C_bRT * 1 * (C_ζ0 * (t - s) ^ (-(1 : ℝ))) * BΦ +
          (2 * η) * (C_bSS * 1 * (C_ζ1 * (t - s) ^ (-(2 : ℝ))) * ((1 + R_ball) * Y))
        ≤ C_bRT * C_ζ0 * R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) * BΦ +
            (2 * η) * C_bSS * (1 + R_ball) * C_ζ1 * (t - s) ^ (-(2 : ℝ)) * Y := by
            refine add_le_add ?_ (le_of_eq (by ring))
            have hSub1 : C_bRT * 1 * (C_ζ0 * (t - s) ^ (-(1 : ℝ))) * BΦ ≤
                C_bRT * 1 * (C_ζ0 * (R_d ^ 2 * (t - s) ^ (-(2 : ℝ)))) * BΦ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hR1 hCζ0_nn) (by positivity)) hBΦ
            exact hSub1.trans_eq (by ring)
      _ ≤ B_Φc := by
            dsimp only [B_Φc, K_Phi]
            have h1 : C_bRT * C_ζ0 * R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) * BΦ ≤
                C_bRT * C_ζ0 * R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) * (BΦ + Y) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY_nn) (by positivity)
            have h2 : (2 * η) * C_bSS * (1 + R_ball) * C_ζ1 * (t - s) ^ (-(2 : ℝ)) * Y ≤
                (2 * η) * C_bSS * (1 + R_ball) * C_ζ1 * (t - s) ^ (-(2 : ℝ)) * (BΦ + Y) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hBΦ) (by positivity)
            exact (add_le_add h1 h2).trans_eq (by ring)
  let B_dc : ℝ := K_D * (t - s) ^ (-(2 : ℝ)) * (Bd + Y)
  have hBdc_nn : 0 ≤ B_dc := by positivity
  have hdc_hold : HolderData (ball (0 : Cartesian) t) (cutoffD ζ u d) 0 β B_dc := by
    have hT1 := hB_RR ht hβ₀.le hβ₁.le hζ_h0 hd_t
    have hT2 := hB_IS ht hβ₀.le hβ₁.le hu_hold0 hDζ_h0
    have hAdd := holderData_add hT1 hT2
    have hR1 : (t - s) ^ (-(1 : ℝ)) ≤ R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) := by
      simpa only [R_d, Nat.cast_one, Nat.cast_ofNat] using
        rpow_neg_mono_delta hδ₀ hδR (a := 1) (b := 2) (by norm_num)
    refine holderData_mono hAdd ?_
    calc
      C_bRR * 1 * (C_ζ0 * (t - s) ^ (-(1 : ℝ))) * Bd +
          C_bIS * 3 * ((1 + R_ball) * Y) * (C_ζ1 * (t - s) ^ (-(2 : ℝ)))
        ≤ C_bRR * C_ζ0 * R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) * Bd +
            3 * C_bIS * (1 + R_ball) * C_ζ1 * (t - s) ^ (-(2 : ℝ)) * Y := by
            refine add_le_add ?_ (le_of_eq (by ring))
            have hSub1 : C_bRR * 1 * (C_ζ0 * (t - s) ^ (-(1 : ℝ))) * Bd ≤
                C_bRR * 1 * (C_ζ0 * (R_d ^ 2 * (t - s) ^ (-(2 : ℝ)))) * Bd :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hR1 hCζ0_nn) (by positivity)) hBd
            exact hSub1.trans_eq (by ring)
      _ ≤ B_dc := by
            dsimp only [B_dc, K_D]
            have h1 : C_bRR * C_ζ0 * R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) * Bd ≤
                C_bRR * C_ζ0 * R_d ^ 2 * (t - s) ^ (-(2 : ℝ)) * (Bd + Y) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY_nn) (by positivity)
            have h2 : 3 * C_bIS * (1 + R_ball) * C_ζ1 * (t - s) ^ (-(2 : ℝ)) * Y ≤
                3 * C_bIS * (1 + R_ball) * C_ζ1 * (t - s) ^ (-(2 : ℝ)) * (Bd + Y) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hBd) (by positivity)
            exact (add_le_add h1 h2).trans_eq (by ring)
  obtain ⟨huc_hold, hpc_hold⟩ := hWS ht hs hBfc_nn hBΦc_nn hBdc_nn
    (cutoffU ζ u) (cutoffP ζ p) (cutoffF η ζ u p f Φ) (cutoffPhi η ζ u Φ) (cutoffD ζ u d)
    huc_supp huc_cd hpc_supp hpc_cd hfc_supp hfc_cd hΦc_supp hΦc_cd hdc_supp hdc_cd
    hfc_ball hΦc_ball hdc_ball hfc_bd hΦc_hold hdc_hold hWeakDiv hWeakMom
  have hEvU : ∀ x ∈ closedBall (0 : Cartesian) s, cutoffU ζ u =ᶠ[𝓝 x] u := by
    intro x hx
    filter_upwards [shellCutoff_eventuallyEq_one hs hst hx] with y hy
    simp [cutoffU, ζ, hy]
  have hEvP : ∀ x ∈ closedBall (0 : Cartesian) s, cutoffP ζ p =ᶠ[𝓝 x] p := by
    intro x hx
    filter_upwards [shellCutoff_eventuallyEq_one hs hst hx] with y hy
    simp [cutoffP, ζ, hy]
  have hu_hold := holderData_congr_closedBall hs huc_cd hu hEvU huc_hold
  have hp_hold := holderData_congr_closedBall hs hpc_cd hp hEvP hpc_hold
  have hu_norm := holderNorm_jetsBall_le_of_holderData hs hu hu_hold
  have hp_norm := holderNorm_jetsBall_le_of_holderData hs hp hp_hold
  have hV : 1 + volume.real (ball (0 : Cartesian) t) ≤ V_max := by
    dsimp [V_max]
    exact add_le_add le_rfl (ENNReal.toReal_mono (measure_ball_lt_top (x := (0 : Cartesian))).ne
      (measure_mono (ball_subset_ball htR)))
  have hDelta2_nn : 0 ≤ (t - s) ^ (-(2 : ℝ)) := Real.rpow_nonneg hδ₀.le _
  have hRHS_sum : B_fc + B_Φc + B_dc ≤
      (K_F + K_Phi + K_D) * (1 + C_Y) * (t - s) ^ (-(2 : ℝ)) *
        (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-(3 : ℝ)) * L_max) := by
    have hSumLe : B_fc + B_Φc + B_dc ≤
        (K_F + K_Phi + K_D) * (t - s) ^ (-(2 : ℝ)) * (Bf + BΦ + Bd + Y) := by
      dsimp only [B_fc, B_Φc, B_dc]
      have h1 : K_F * (t - s) ^ (-(2 : ℝ)) * (Bf + BΦ + Y) ≤
          K_F * (t - s) ^ (-(2 : ℝ)) * (Bf + BΦ + Bd + Y) :=
        mul_le_mul_of_nonneg_left (by linarith only [hBd]) (mul_nonneg hKF_nn hDelta2_nn)
      have h2 : K_Phi * (t - s) ^ (-(2 : ℝ)) * (BΦ + Y) ≤
          K_Phi * (t - s) ^ (-(2 : ℝ)) * (Bf + BΦ + Bd + Y) :=
        mul_le_mul_of_nonneg_left (by linarith only [hBf, hBd]) (mul_nonneg hKPhi_nn hDelta2_nn)
      have h3 : K_D * (t - s) ^ (-(2 : ℝ)) * (Bd + Y) ≤
          K_D * (t - s) ^ (-(2 : ℝ)) * (Bf + BΦ + Bd + Y) :=
        mul_le_mul_of_nonneg_left (by linarith only [hBf, hBΦ]) (mul_nonneg hKD_nn hDelta2_nn)
      exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)
    have hY_expand : Bf + BΦ + Bd + Y ≤
        (1 + C_Y) * (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-(3 : ℝ)) * L_max) := by
      dsimp only [Y]
      have hC_nn : 0 ≤ C_Y := (by norm_num : (0 : ℝ) ≤ 3).trans (le_max_left 3 _)
      have hNonneg1 : 0 ≤ Bf + BΦ + Bd := add_nonneg (add_nonneg hBf hBΦ) hBd
      have hNonneg2 : 0 ≤ l ^ β * X_t + l ^ (-(3 : ℝ)) * L_max :=
        add_nonneg (mul_nonneg (Real.rpow_nonneg hl.le _) hXt_nn)
          (mul_nonneg (Real.rpow_nonneg hl.le _) hLmax_nn)
      have hCY_SZ : 0 ≤ C_Y * (Bf + BΦ + Bd) + (l ^ β * X_t + l ^ (-(3 : ℝ)) * L_max) :=
        add_nonneg (mul_nonneg hC_nn hNonneg1) hNonneg2
      have hId : (1 + C_Y) * (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-(3 : ℝ)) * L_max) =
          (Bf + BΦ + Bd + C_Y * (l ^ β * X_t + l ^ (-(3 : ℝ)) * L_max)) +
            (C_Y * (Bf + BΦ + Bd) + (l ^ β * X_t + l ^ (-(3 : ℝ)) * L_max)) := by
        ring
      rw [hId]
      exact le_add_of_nonneg_right hCY_SZ
    have hKsum_nn : 0 ≤ (K_F + K_Phi + K_D) * (t - s) ^ (-(2 : ℝ)) :=
      mul_nonneg (add_nonneg (add_nonneg hKF_nn hKPhi_nn) hKD_nn) hDelta2_nn
    calc
      B_fc + B_Φc + B_dc
        ≤ (K_F + K_Phi + K_D) * (t - s) ^ (-(2 : ℝ)) * (Bf + BΦ + Bd + Y) := hSumLe
      _ ≤ (K_F + K_Phi + K_D) * (t - s) ^ (-(2 : ℝ)) *
            ((1 + C_Y) * (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-(3 : ℝ)) * L_max)) :=
          mul_le_mul_of_nonneg_left hY_expand hKsum_nn
      _ = (K_F + K_Phi + K_D) * (1 + C_Y) * (t - s) ^ (-(2 : ℝ)) *
            (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-(3 : ℝ)) * L_max) := by ring
  have hBsum_nn : 0 ≤ B_fc + B_Φc + B_dc :=
    add_nonneg (add_nonneg hBfc_nn hBΦc_nn) hBdc_nn
  have hV_nn : 0 ≤ 1 + volume.real (ball (0 : Cartesian) t) := by positivity
  calc
    (jetsBall u 1 s hu).holderNorm β + (jetsBall p 0 s hp).holderNorm β
      ≤ 2 * (C_ws * (1 + volume.real (ball (0 : Cartesian) t)) * (B_fc + B_Φc + B_dc)) :=
        (add_le_add hu_norm hp_norm).trans_eq (by ring)
    _ ≤ 2 * (C_ws * V_max * ((K_F + K_Phi + K_D) * (1 + C_Y) * (t - s) ^ (-(2 : ℝ)) *
          (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-(3 : ℝ)) * L_max))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hV hC_ws_nn)
          hRHS_sum hBsum_nn (mul_nonneg hC_ws_nn hVmax_nn)) (by norm_num)
    _ = C_step * (t - s) ^ (-(2 : ℝ)) *
          (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-(3 : ℝ)) * L_max) := by
        dsimp only [C_step]; ring

private theorem cutoff_schauder_step_succ (m : ℕ) {η β r R_max : ℝ}
    (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hR : r < R_max) :
    ∃ C_step ≥ 0, ∀ {s t l : ℝ}, r ≤ s → s < t → t ≤ R_max →
      0 < l → l ≤ min (1 / 2) (r / 4) →
      ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {f : Cartesian → Cartesian}
        {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
        (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (_hf : ContDiff ℝ ∞ f)
        (_hΦ : ContDiff ℝ ∞ Φ) (_hd : ContDiff ℝ ∞ d),
        MemLp u 2 (volume.restrict (ball (0 : Cartesian) R_max)) →
        MemLp p 2 (volume.restrict (ball (0 : Cartesian) R_max)) →
        (∀ x ∈ ball (0 : Cartesian) R_max, divergenceOf (fderiv ℝ u x) = d x) →
        (∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ ball (0 : Cartesian) R_max →
          ∫ x : Cartesian, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
            ∫ x : Cartesian, inner ℝ (f x) (ψ x)) →
        ∀ {Bf BΦ Bd : ℝ},
          ForceBound (ball (0 : Cartesian) R_max) β f Bf (m + 1) →
          HolderData (ball (0 : Cartesian) R_max) Φ (m + 1) β BΦ →
          HolderData (ball (0 : Cartesian) R_max) d (m + 1) β Bd →
          (jetsBall u (m + 2) s hu).holderNorm β + (jetsBall p (m + 1) s hp).holderNorm β ≤
            C_step * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) *
              (Bf + BΦ + Bd +
                l ^ β * ((jetsBall u (m + 2) t hu).holderNorm β +
                  (jetsBall p (m + 1) t hp).holderNorm β) +
                l ^ (-((m + 4 : ℕ) : ℝ)) * (l2Norm (ball (0 : Cartesian) R_max) u +
                  l2Norm (ball (0 : Cartesian) R_max) p)) := by
  have hRpos : 0 < R_max := hr.trans hR
  obtain ⟨C_ws, hC_ws_nn, hWS⟩ := wholeSpace_holder_force_succ hη m hβ₀ hβ₁
  obtain ⟨C_Ip, hCIp_nn, hInterp_p⟩ := radial_interpolation (F := ℝ) (m + 1) hβ₀ hβ₁
  obtain ⟨C_Iu, hCIu_nn, hInterp_u⟩ := radial_interpolation (F := Cartesian) (m + 2) hβ₀ hβ₁
  obtain ⟨C_ζm, hCζm_nn, hShell_m⟩ := shellCutoff_holderData m hRpos hβ₀ hβ₁
  obtain ⟨C_ζm1, hCζm1_nn, hShell_m1⟩ := shellCutoff_holderData (m + 1) hRpos hβ₀ hβ₁
  obtain ⟨C_ζm2, hCζm2_nn, hShell_m2⟩ := shellCutoff_holderData (m + 2) hRpos hβ₀ hβ₁
  obtain ⟨C_bRCm, hCbRCm_nn, hB_RCm⟩ := holderData_bilinear m
    (ContinuousLinearMap.lsmul ℝ (E := Cartesian) ℝ)
    1 zero_le_one (fun c v => by rw [ContinuousLinearMap.lsmul_apply, norm_smul, one_mul])
  obtain ⟨C_bVCm, hCbVCm_nn, hB_VCm⟩ := holderData_bilinear m vecContractionCLM
    3 (by norm_num) norm_vecContractionCLM_le
  obtain ⟨C_bRT, hCbRT_nn, hB_RT⟩ := holderData_bilinear (m + 1)
    (ContinuousLinearMap.lsmul ℝ (E := Tensor) ℝ)
    1 zero_le_one (fun c T => by rw [ContinuousLinearMap.lsmul_apply, norm_smul, one_mul])
  obtain ⟨C_bSS, hCbSS_nn, hB_SS⟩ := holderData_bilinear (m + 1) strainSmulRightCLM
    1 zero_le_one norm_strainSmulRightCLM_le
  obtain ⟨C_bRR, hCbRR_nn, hB_RR⟩ := holderData_bilinear (m + 1)
    (ContinuousLinearMap.lsmul ℝ (E := ℝ) ℝ)
    1 zero_le_one (fun a b => by rw [ContinuousLinearMap.lsmul_apply, norm_smul, one_mul])
  obtain ⟨C_bIS, hCbIS_nn, hB_IS⟩ := holderData_bilinear (m + 1) innerScalCLM
    3 (by norm_num) norm_innerScalCLM_le
  let R_ball : ℝ := max 1 (2 * R_max)
  let R_d : ℝ := max 1 R_max
  let M_low : ℝ := (m + 1 : ℕ) + R_ball
  let M_high : ℝ := (m + 2 : ℕ) + R_ball
  let V_max : ℝ := 1 + volume.real (ball (0 : Cartesian) R_max)
  let C_Y : ℝ := max 3 (max C_Ip C_Iu)
  have hRd_nn : 0 ≤ R_d := le_trans zero_le_one (le_max_left _ _)
  have hMlow_nn : 0 ≤ M_low := add_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have hMhigh_nn : 0 ≤ M_high := add_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have hCY_nn : 0 ≤ C_Y := le_trans (by norm_num) (le_max_left _ _)
  let K_F : ℝ := C_bRCm * C_ζm * R_d ^ (m + 3) +
    3 * C_bVCm * C_ζm1 * R_d ^ (m + 3) * (M_low * (1 + 2 * η))
  let K_Phi : ℝ := C_bRT * C_ζm1 * R_d ^ (m + 3) + (2 * η) * C_bSS * M_high * C_ζm2
  let K_D : ℝ := C_bRR * C_ζm1 * R_d ^ (m + 3) + 3 * C_bIS * M_high * C_ζm2
  have hKF_nn : 0 ≤ K_F := add_nonneg
    (mul_nonneg (mul_nonneg hCbRCm_nn hCζm_nn) (pow_nonneg hRd_nn _))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbVCm_nn) hCζm1_nn)
      (pow_nonneg hRd_nn _)) (mul_nonneg hMlow_nn (by linarith only [hη])))
  have hKPhi_nn : 0 ≤ K_Phi := add_nonneg
    (mul_nonneg (mul_nonneg hCbRT_nn hCζm1_nn) (pow_nonneg hRd_nn _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hη]) hCbSS_nn) hMhigh_nn) hCζm2_nn)
  have hKD_nn : 0 ≤ K_D := add_nonneg
    (mul_nonneg (mul_nonneg hCbRR_nn hCζm1_nn) (pow_nonneg hRd_nn _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbIS_nn) hMhigh_nn) hCζm2_nn)
  have hVmax_nn : 0 ≤ V_max := add_nonneg zero_le_one ENNReal.toReal_nonneg
  let C_step : ℝ := 2 * C_ws * V_max * ((K_F + K_Phi + K_D) * (1 + C_Y))
  have hCstep_nn : 0 ≤ C_step := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_ws_nn) hVmax_nn)
    (mul_nonneg (add_nonneg (add_nonneg hKF_nn hKPhi_nn) hKD_nn) (add_nonneg zero_le_one hCY_nn))
  refine ⟨C_step, hCstep_nn, fun {s t l} hrs hst htR hl hl_bd
      {u p f Φ d} hu hp hf hΦ hd hu_lp hp_lp hDiv hMom {Bf BΦ Bd} hFB hΦB hdB => ?_⟩
  have hs : 0 < s := hr.trans_le hrs
  have ht : 0 < t := hs.trans hst
  have hδ₀ : 0 < t - s := sub_pos.mpr hst
  have hδR : t - s ≤ R_max := by linarith
  have hl_one : l ≤ 1 := hl_bd.trans ((min_le_left _ _).trans (by norm_num))
  have hf_t : HolderData (ball (0 : Cartesian) t) f m β Bf :=
    holderData_restrict_ball ht htR hβ₀.le hβ₁.le hf hFB
  have hΦ_t : HolderData (ball (0 : Cartesian) t) Φ (m + 1) β BΦ :=
    holderData_restrict_ball ht htR hβ₀.le hβ₁.le hΦ hΦB
  have hd_t : HolderData (ball (0 : Cartesian) t) d (m + 1) β Bd :=
    holderData_restrict_ball ht htR hβ₀.le hβ₁.le hd hdB
  have hBf : 0 ≤ Bf := holderData_nonneg hf_t
  have hBΦ : 0 ≤ BΦ := holderData_nonneg hΦ_t
  have hBd : 0 ≤ Bd := holderData_nonneg hd_t
  let X_t : ℝ := (jetsBall u (m + 2) t hu).holderNorm β + (jetsBall p (m + 1) t hp).holderNorm β
  let L_max : ℝ := l2Norm (ball (0 : Cartesian) R_max) u + l2Norm (ball (0 : Cartesian) R_max) p
  have hXt_nn : 0 ≤ X_t := add_nonneg
    (holderNorm_jetsBall_nonneg u (m + 2) hu) (holderNorm_jetsBall_nonneg p (m + 1) hp)
  have hLmax_nn : 0 ≤ L_max := add_nonneg (by dsimp [l2Norm]; positivity) (by dsimp [l2Norm]; positivity)
  let Y : ℝ := C_Y * (l ^ β * X_t + l ^ (-((m + 4 : ℕ) : ℝ)) * L_max)
  have hY_nn : 0 ≤ Y := by positivity
  have hp_mem_t : MemLp p 2 (volume.restrict (ball (0 : Cartesian) t)) :=
    hp_lp.mono_measure (Measure.restrict_mono (ball_subset_ball htR) le_rfl)
  have hu_mem_t : MemLp u 2 (volume.restrict (ball (0 : Cartesian) t)) :=
    hu_lp.mono_measure (Measure.restrict_mono (ball_subset_ball htR) le_rfl)
  have hp_der_bd : ∀ j ≤ m + 1, ∀ x ∈ closedBall (0 : Cartesian) t, ‖iteratedFDeriv ℝ j p x‖ ≤ Y := by
    intro j hj x hx
    have h0 := hInterp_p hr (hrs.trans hst.le) hl hl_bd p hp hp_mem_t j hj x hx
    have hX : (jetsBall p (m + 1) t hp).holderNorm β ≤ X_t :=
      le_add_of_nonneg_left (holderNorm_jetsBall_nonneg u (m + 2) hu)
    have hPow : l ^ (-((m + 3 : ℕ) : ℝ)) ≤ l ^ (-((m + 4 : ℕ) : ℝ)) :=
      rpow_neg_mono_unit hl hl_one (by omega)
    have hL2 : l2Norm (ball (0 : Cartesian) t) p ≤ L_max :=
      (l2Norm_ball_mono htR hp_lp).trans (le_add_of_nonneg_left (by dsimp [l2Norm]; positivity))
    calc
      ‖iteratedFDeriv ℝ j p x‖ ≤ 3 * l ^ β * (jetsBall p (m + 1) t hp).holderNorm β +
          C_Ip * l ^ (-((m + 3 : ℕ) : ℝ)) * l2Norm (ball (0 : Cartesian) t) p := h0
      _ ≤ C_Y * (l ^ β * X_t) + C_Y * (l ^ (-((m + 4 : ℕ) : ℝ)) * L_max) := by
          refine add_le_add ?_ ?_
          · have h3 : (3 : ℝ) ≤ C_Y := le_max_left 3 _
            calc
              3 * l ^ β * (jetsBall p (m + 1) t hp).holderNorm β
                ≤ C_Y * l ^ β * (jetsBall p (m + 1) t hp).holderNorm β :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hl.le _))
                    (holderNorm_jetsBall_nonneg p (m + 1) hp)
              _ ≤ C_Y * (l ^ β * X_t) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hl.le _)) (by positivity)
          · have hC : C_Ip ≤ C_Y := (le_max_left C_Ip C_Iu).trans (le_max_right 3 _)
            calc
              C_Ip * l ^ (-((m + 3 : ℕ) : ℝ)) * l2Norm (ball (0 : Cartesian) t) p
                ≤ C_Y * l ^ (-((m + 4 : ℕ) : ℝ)) * l2Norm (ball (0 : Cartesian) t) p :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hC hPow (Real.rpow_nonneg hl.le _) (by positivity))
                    (by dsimp [l2Norm]; positivity)
              _ ≤ C_Y * (l ^ (-((m + 4 : ℕ) : ℝ)) * L_max) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hl.le _)) (by positivity)
      _ = Y := by dsimp [Y]; ring
  have hu_der_bd : ∀ j ≤ m + 2, ∀ x ∈ closedBall (0 : Cartesian) t, ‖iteratedFDeriv ℝ j u x‖ ≤ Y := by
    intro j hj x hx
    have h0 := hInterp_u hr (hrs.trans hst.le) hl hl_bd u hu hu_mem_t j hj x hx
    have hX : (jetsBall u (m + 2) t hu).holderNorm β ≤ X_t :=
      le_add_of_nonneg_right (holderNorm_jetsBall_nonneg p (m + 1) hp)
    have hL2 : l2Norm (ball (0 : Cartesian) t) u ≤ L_max :=
      (l2Norm_ball_mono htR hu_lp).trans (le_add_of_nonneg_right (by dsimp [l2Norm]; positivity))
    calc
      ‖iteratedFDeriv ℝ j u x‖ ≤ 3 * l ^ β * (jetsBall u (m + 2) t hu).holderNorm β +
          C_Iu * l ^ (-((m + 4 : ℕ) : ℝ)) * l2Norm (ball (0 : Cartesian) t) u := h0
      _ ≤ C_Y * (l ^ β * X_t) + C_Y * (l ^ (-((m + 4 : ℕ) : ℝ)) * L_max) := by
          refine add_le_add ?_ ?_
          · have h3 : (3 : ℝ) ≤ C_Y := le_max_left 3 _
            calc
              3 * l ^ β * (jetsBall u (m + 2) t hu).holderNorm β
                ≤ C_Y * l ^ β * (jetsBall u (m + 2) t hu).holderNorm β :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hl.le _))
                    (holderNorm_jetsBall_nonneg u (m + 2) hu)
              _ ≤ C_Y * (l ^ β * X_t) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hl.le _)) (by positivity)
          · have hC : C_Iu ≤ C_Y := (le_max_right C_Ip C_Iu).trans (le_max_right 3 _)
            calc
              C_Iu * l ^ (-((m + 4 : ℕ) : ℝ)) * l2Norm (ball (0 : Cartesian) t) u
                ≤ C_Y * l ^ (-((m + 4 : ℕ) : ℝ)) * l2Norm (ball (0 : Cartesian) t) u :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hl.le _))
                    (by dsimp [l2Norm]; positivity)
              _ ≤ C_Y * (l ^ (-((m + 4 : ℕ) : ℝ)) * L_max) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hl.le _)) (by positivity)
      _ = Y := by dsimp [Y]; ring
  have hp_hold_m : HolderData (ball (0 : Cartesian) t) p m β (M_low * Y) :=
    holderData_of_smooth_bound ht htR hβ₀.le hβ₁.le hp hY_nn hp_der_bd
  have hDu_hold_m : HolderData (ball (0 : Cartesian) t) (fderiv ℝ u) m β (M_low * Y) := by
    refine holderData_of_smooth_bound ht htR hβ₀.le hβ₁.le (hu.fderiv_right (by simp)) hY_nn ?_
    intro j hj x hx
    rw [norm_iteratedFDeriv_fderiv]
    exact hu_der_bd (j + 1) (by omega) x hx
  have hu_hold_m1 : HolderData (ball (0 : Cartesian) t) u (m + 1) β (M_high * Y) := by
    simpa only [M_high, R_ball, show (m + 1 + 1 : ℕ) = m + 2 by omega] using
      holderData_of_smooth_bound (m := m + 1) ht htR hβ₀.le hβ₁.le hu hY_nn hu_der_bd
  have hΦ_hold_m : HolderData (ball (0 : Cartesian) t) Φ m β (M_low * BΦ) :=
    holderData_lower_contDiff ht htR hβ₀.le hβ₁.le hΦ hΦ_t
  let ζ : Cartesian → ℝ := shellCutoff s t
  have hζ_cd : ContDiff ℝ ∞ ζ := shellCutoff_contDiff hs hst
  obtain ⟨hζ_ball, hζ_supp⟩ := shellCutoff_tsupport hs hst
  obtain ⟨huc_supp, huc_cd, hpc_supp, hpc_cd, hfc_supp, hfc_cd, hfc_ball,
    hΦc_supp, hΦc_cd, hΦc_ball, hdc_supp, hdc_cd, hdc_ball⟩ :=
    cutoff_stokes_reg (η := η) hζ_cd hζ_supp hζ_ball hu hp hf hΦ hd
  have hDiv_t : ∀ x ∈ ball (0 : Cartesian) t, divergenceOf (fderiv ℝ u x) = d x :=
    fun x hx => hDiv x (ball_subset_ball htR hx)
  have hMom_t : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Cartesian) t →
      ∫ x : Cartesian, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
        ∫ x : Cartesian, inner ℝ (f x) (ψ x) :=
    fun ψ hψ_cd hψ_supp hψ_ball =>
      hMom ψ hψ_cd hψ_supp (hψ_ball.trans (ball_subset_ball htR))
  have hWeakDiv : ∀ φ : Cartesian → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      ∫ x : Cartesian, ∑ j : Fin 3,
        (cutoffU ζ u x).ofLp j * lineDeriv ℝ φ x (EuclideanSpace.single j 1) =
        - ∫ x : Cartesian, cutoffD ζ u d x * φ x :=
    fun φ hφ_supp hφ_cd =>
      cutoff_stokes_weakDiv hζ_cd hζ_supp hζ_ball hu hDiv_t φ hφ_supp hφ_cd
  have hWeakMom : ∀ ψ : Cartesian → Cartesian, HasCompactSupport ψ → ContDiff ℝ ∞ ψ →
      η * (∫ x : Cartesian, ∑ l : Fin 3, ∑ k : Fin 3,
        lineDeriv ℝ (fun y => (cutoffU ζ u y).ofLp l) x (EuclideanSpace.single k 1) *
          lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single k 1)) -
        ∫ x : Cartesian, cutoffP ζ p x * ∑ l : Fin 3,
          lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single l 1) =
      ∫ x : Cartesian, ∑ l : Fin 3, (cutoffF η ζ u p f Φ x).ofLp l * (ψ x).ofLp l -
        ∑ l : Fin 3, ∑ k : Fin 3,
          ((cutoffPhi η ζ u Φ x) (EuclideanSpace.single k 1)).ofLp l *
            lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single k 1) -
        η * ∑ l : Fin 3,
          cutoffD ζ u d x * lineDeriv ℝ (fun y => (ψ y).ofLp l) x (EuclideanSpace.single l 1) :=
    fun ψ hψ_supp hψ_cd =>
      cutoff_stokes_weakMom hζ_cd hζ_supp hζ_ball hu hp hf hΦ hd hDiv_t hMom_t ψ hψ_supp hψ_cd
  have hζ_hm : HolderData (ball (0 : Cartesian) t) ζ m β (C_ζm * (t - s) ^ (-((m + 1 : ℕ) : ℝ))) :=
    hShell_m hs hst htR
  have hζ_hm1 : HolderData (ball (0 : Cartesian) t) ζ (m + 1) β
      (C_ζm1 * (t - s) ^ (-((m + 2 : ℕ) : ℝ))) := hShell_m1 hs hst htR
  have hζ_hm2 : HolderData (ball (0 : Cartesian) t) ζ (m + 2) β
      (C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ))) := hShell_m2 hs hst htR
  have hDζ_hm : HolderData (ball (0 : Cartesian) t) (fderiv ℝ ζ) m β
      (C_ζm1 * (t - s) ^ (-((m + 2 : ℕ) : ℝ))) :=
    holderData_fderiv_of_contDiff ht hζ_cd hζ_hm1
  have hDζ_hm1 : HolderData (ball (0 : Cartesian) t) (fderiv ℝ ζ) (m + 1) β
      (C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ))) :=
    holderData_fderiv_of_contDiff ht hζ_cd hζ_hm2
  have hR_m1 : (t - s) ^ (-((m + 1 : ℕ) : ℝ)) ≤
      R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) :=
    rpow_neg_mono_delta hδ₀ hδR (by omega)
  have hR_m2 : (t - s) ^ (-((m + 2 : ℕ) : ℝ)) ≤
      R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) :=
    rpow_neg_mono_delta hδ₀ hδR (by omega)
  have hDeltaM_nn : 0 ≤ (t - s) ^ (-((m + 3 : ℕ) : ℝ)) := Real.rpow_nonneg hδ₀.le _
  let B_fc : ℝ := K_F * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bf + BΦ + Y)
  have hBfc_nn : 0 ≤ B_fc := mul_nonneg (mul_nonneg hKF_nn hDeltaM_nn)
    (add_nonneg (add_nonneg hBf hBΦ) hY_nn)
  have hfc_hold : HolderData (ball (0 : Cartesian) t) (cutoffF η ζ u p f Φ) m β B_fc := by
    have hT1 := hB_RCm ht hβ₀.le hβ₁.le hζ_hm hf_t
    have hStress := holderData_stress hη hp_hold_m hDu_hold_m
    have hStressPhi := holderData_add hStress hΦ_hold_m
    have hT2 := hB_VCm ht hβ₀.le hβ₁.le hStressPhi hDζ_hm
    have hSub := holderData_sub hT1 hT2 (holderData_nonneg hT2)
    refine holderData_mono hSub ?_
    have hComb : M_low * Y + (2 * η) * (M_low * Y) + M_low * BΦ ≤
        M_low * (1 + 2 * η) * (BΦ + Y) := by
      have h2η : 0 ≤ 2 * η * (M_low * BΦ) := mul_nonneg (by linarith only [hη]) (mul_nonneg hMlow_nn hBΦ)
      have hId : M_low * (1 + 2 * η) * (BΦ + Y) =
          (M_low * Y + (2 * η) * (M_low * Y) + M_low * BΦ) + 2 * η * (M_low * BΦ) := by ring
      rw [hId]
      exact le_add_of_nonneg_right h2η
    have hDζm1_nn : 0 ≤ C_ζm1 * (t - s) ^ (-((m + 2 : ℕ) : ℝ)) :=
      mul_nonneg hCζm1_nn (Real.rpow_nonneg hδ₀.le _)
    have hSt_nn : 0 ≤ M_low * Y + (2 * η) * (M_low * Y) + M_low * BΦ :=
      add_nonneg (add_nonneg (mul_nonneg hMlow_nn hY_nn)
        (mul_nonneg (by linarith only [hη]) (mul_nonneg hMlow_nn hY_nn))) (mul_nonneg hMlow_nn hBΦ)
    calc
      C_bRCm * 1 * (C_ζm * (t - s) ^ (-((m + 1 : ℕ) : ℝ))) * Bf +
          C_bVCm * 3 * (M_low * Y + 2 * η * (M_low * Y) + M_low * BΦ) *
            (C_ζm1 * (t - s) ^ (-((m + 2 : ℕ) : ℝ)))
        ≤ C_bRCm * C_ζm * R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * Bf +
            3 * C_bVCm * C_ζm1 * R_d ^ (m + 3) * (M_low * (1 + 2 * η)) *
              (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (BΦ + Y) := by
            refine add_le_add ?_ ?_
            · have hSub1 : C_bRCm * 1 * (C_ζm * (t - s) ^ (-((m + 1 : ℕ) : ℝ))) * Bf ≤
                  C_bRCm * 1 * (C_ζm * (R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)))) * Bf :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hR_m1 hCζm_nn) (mul_nonneg hCbRCm_nn zero_le_one)) hBf
              exact hSub1.trans_eq (by ring)
            · have hSub2 : C_bVCm * 3 * (M_low * Y + 2 * η * (M_low * Y) + M_low * BΦ) *
                  (C_ζm1 * (t - s) ^ (-((m + 2 : ℕ) : ℝ))) ≤
                  C_bVCm * 3 * (M_low * (1 + 2 * η) * (BΦ + Y)) *
                    (C_ζm1 * (R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hComb (mul_nonneg hCbVCm_nn (by norm_num)))
                  (mul_le_mul_of_nonneg_left hR_m2 hCζm1_nn) hDζm1_nn
                  (mul_nonneg (mul_nonneg hCbVCm_nn (by norm_num)) (hSt_nn.trans hComb))
              exact hSub2.trans_eq (by ring)
      _ ≤ B_fc := by
            dsimp only [B_fc, K_F]
            have hC1 : 0 ≤ C_bRCm * C_ζm * R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) :=
              mul_nonneg (mul_nonneg (mul_nonneg hCbRCm_nn hCζm_nn) (pow_nonneg hRd_nn _)) hDeltaM_nn
            have hC2 : 0 ≤ 3 * C_bVCm * C_ζm1 * R_d ^ (m + 3) * (M_low * (1 + 2 * η)) *
                (t - s) ^ (-((m + 3 : ℕ) : ℝ)) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbVCm_nn) hCζm1_nn)
                (pow_nonneg hRd_nn _)) (mul_nonneg hMlow_nn (by linarith only [hη]))) hDeltaM_nn
            have h1 : C_bRCm * C_ζm * R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * Bf ≤
                C_bRCm * C_ζm * R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bf + BΦ + Y) :=
              mul_le_mul_of_nonneg_left (by linarith only [hBΦ, hY_nn]) hC1
            have h2 : 3 * C_bVCm * C_ζm1 * R_d ^ (m + 3) * (M_low * (1 + 2 * η)) *
                  (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (BΦ + Y) ≤
                3 * C_bVCm * C_ζm1 * R_d ^ (m + 3) * (M_low * (1 + 2 * η)) *
                  (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bf + BΦ + Y) :=
              mul_le_mul_of_nonneg_left (by linarith only [hBf]) hC2
            exact (add_le_add h1 h2).trans_eq (by ring)
  let B_Φc : ℝ := K_Phi * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (BΦ + Y)
  have hBΦc_nn : 0 ≤ B_Φc := mul_nonneg (mul_nonneg hKPhi_nn hDeltaM_nn) (add_nonneg hBΦ hY_nn)
  have hΦc_hold : HolderData (ball (0 : Cartesian) t) (cutoffPhi η ζ u Φ) (m + 1) β B_Φc := by
    have hT1 := hB_RT ht hβ₀.le hβ₁.le hζ_hm1 hΦ_t
    have hT2 := hB_SS ht hβ₀.le hβ₁.le hDζ_hm1 hu_hold_m1
    have hT2' := holderData_compCLM ((2 * η) • ContinuousLinearMap.id ℝ Tensor) hT2
    have h2η_nn : 0 ≤ 2 * η := by linarith only [hη]
    have hNormSmul : ‖(2 * η) • ContinuousLinearMap.id ℝ Tensor‖ ≤ 2 * η := by
      refine ContinuousLinearMap.opNorm_le_bound ((2 * η) • ContinuousLinearMap.id ℝ Tensor) h2η_nn fun T => ?_
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg h2η_nn]
    have hT2_bd : HolderData (ball (0 : Cartesian) t)
        (fun x => (2 * η) • strainSmulRightCLM (fderiv ℝ ζ x) (u x)) (m + 1) β
        ((2 * η) * (C_bSS * 1 * (C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ))) * (M_high * Y))) :=
      holderData_mono hT2' (mul_le_mul_of_nonneg_right hNormSmul (holderData_nonneg hT2))
    have hSub := holderData_sub hT1 hT2_bd (holderData_nonneg hT2_bd)
    refine holderData_mono hSub ?_
    calc
      C_bRT * 1 * (C_ζm1 * (t - s) ^ (-((m + 2 : ℕ) : ℝ))) * BΦ +
          (2 * η) * (C_bSS * 1 * (C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ))) * (M_high * Y))
        ≤ C_bRT * C_ζm1 * R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * BΦ +
            (2 * η) * C_bSS * M_high * C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * Y := by
            refine add_le_add ?_ (le_of_eq (by ring))
            have hSub1 : C_bRT * 1 * (C_ζm1 * (t - s) ^ (-((m + 2 : ℕ) : ℝ))) * BΦ ≤
                C_bRT * 1 * (C_ζm1 * (R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)))) * BΦ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hR_m2 hCζm1_nn) (mul_nonneg hCbRT_nn zero_le_one)) hBΦ
            exact hSub1.trans_eq (by ring)
      _ ≤ B_Φc := by
            dsimp only [B_Φc, K_Phi]
            have hC1 : 0 ≤ C_bRT * C_ζm1 * R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) :=
              mul_nonneg (mul_nonneg (mul_nonneg hCbRT_nn hCζm1_nn) (pow_nonneg hRd_nn _)) hDeltaM_nn
            have hC2 : 0 ≤ (2 * η) * C_bSS * M_high * C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2η_nn hCbSS_nn) hMhigh_nn) hCζm2_nn) hDeltaM_nn
            have h1 : C_bRT * C_ζm1 * R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * BΦ ≤
                C_bRT * C_ζm1 * R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (BΦ + Y) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY_nn) hC1
            have h2 : (2 * η) * C_bSS * M_high * C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * Y ≤
                (2 * η) * C_bSS * M_high * C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (BΦ + Y) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hBΦ) hC2
            exact (add_le_add h1 h2).trans_eq (by ring)
  let B_dc : ℝ := K_D * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bd + Y)
  have hBdc_nn : 0 ≤ B_dc := mul_nonneg (mul_nonneg hKD_nn hDeltaM_nn) (add_nonneg hBd hY_nn)
  have hdc_hold : HolderData (ball (0 : Cartesian) t) (cutoffD ζ u d) (m + 1) β B_dc := by
    have hT1 := hB_RR ht hβ₀.le hβ₁.le hζ_hm1 hd_t
    have hT2 := hB_IS ht hβ₀.le hβ₁.le hu_hold_m1 hDζ_hm1
    have hAdd := holderData_add hT1 hT2
    refine holderData_mono hAdd ?_
    calc
      C_bRR * 1 * (C_ζm1 * (t - s) ^ (-((m + 2 : ℕ) : ℝ))) * Bd +
          C_bIS * 3 * (M_high * Y) * (C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ)))
        ≤ C_bRR * C_ζm1 * R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * Bd +
            3 * C_bIS * M_high * C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * Y := by
            refine add_le_add ?_ (le_of_eq (by ring))
            have hSub1 : C_bRR * 1 * (C_ζm1 * (t - s) ^ (-((m + 2 : ℕ) : ℝ))) * Bd ≤
                C_bRR * 1 * (C_ζm1 * (R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)))) * Bd :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hR_m2 hCζm1_nn) (mul_nonneg hCbRR_nn zero_le_one)) hBd
            exact hSub1.trans_eq (by ring)
      _ ≤ B_dc := by
            dsimp only [B_dc, K_D]
            have hC1 : 0 ≤ C_bRR * C_ζm1 * R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) :=
              mul_nonneg (mul_nonneg (mul_nonneg hCbRR_nn hCζm1_nn) (pow_nonneg hRd_nn _)) hDeltaM_nn
            have hC2 : 0 ≤ 3 * C_bIS * M_high * C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbIS_nn) hMhigh_nn) hCζm2_nn) hDeltaM_nn
            have h1 : C_bRR * C_ζm1 * R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * Bd ≤
                C_bRR * C_ζm1 * R_d ^ (m + 3) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bd + Y) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY_nn) hC1
            have h2 : 3 * C_bIS * M_high * C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * Y ≤
                3 * C_bIS * M_high * C_ζm2 * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bd + Y) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hBd) hC2
            exact (add_le_add h1 h2).trans_eq (by ring)
  obtain ⟨hU_eq, hP_eq⟩ := weak_stokes_implies_fourier hη
    (cutoffU ζ u) (cutoffP ζ p) (cutoffF η ζ u p f Φ) (cutoffPhi η ζ u Φ) (cutoffD ζ u d)
    huc_supp huc_cd hpc_supp hpc_cd hfc_supp hfc_cd hΦc_supp hΦc_cd hdc_supp hdc_cd
    hWeakDiv hWeakMom
  obtain ⟨huc_ws, hpc_ws⟩ := hWS ht hs hBfc_nn hBΦc_nn hBdc_nn
    (cutoffF η ζ u p f Φ) (cutoffPhi η ζ u Φ) (cutoffD ζ u d)
    hfc_supp hfc_cd hΦc_supp hΦc_cd hdc_supp hdc_cd
    hfc_ball hΦc_ball hdc_ball hfc_hold hΦc_hold hdc_hold
  have huc_hold : HolderData (ball (0 : Cartesian) s) (cutoffU ζ u) (m + 2) β
      (C_ws * (1 + volume.real (ball (0 : Cartesian) t)) * (B_fc + B_Φc + B_dc)) := by
    rw [hU_eq]; exact huc_ws
  have hpc_hold : HolderData (ball (0 : Cartesian) s) (cutoffP ζ p) (m + 1) β
      (C_ws * (1 + volume.real (ball (0 : Cartesian) t)) * (B_fc + B_Φc + B_dc)) := by
    rw [hP_eq]; exact hpc_ws
  have hEvU : ∀ x ∈ closedBall (0 : Cartesian) s, cutoffU ζ u =ᶠ[𝓝 x] u := by
    intro x hx
    filter_upwards [shellCutoff_eventuallyEq_one hs hst hx] with y hy
    simp [cutoffU, ζ, hy]
  have hEvP : ∀ x ∈ closedBall (0 : Cartesian) s, cutoffP ζ p =ᶠ[𝓝 x] p := by
    intro x hx
    filter_upwards [shellCutoff_eventuallyEq_one hs hst hx] with y hy
    simp [cutoffP, ζ, hy]
  have hu_hold := holderData_congr_closedBall hs huc_cd hu hEvU huc_hold
  have hp_hold := holderData_congr_closedBall hs hpc_cd hp hEvP hpc_hold
  have hu_norm := holderNorm_jetsBall_le_of_holderData hs hu hu_hold
  have hp_norm := holderNorm_jetsBall_le_of_holderData hs hp hp_hold
  have hV : 1 + volume.real (ball (0 : Cartesian) t) ≤ V_max := by
    dsimp [V_max]
    exact add_le_add le_rfl (ENNReal.toReal_mono (measure_ball_lt_top (x := (0 : Cartesian))).ne
      (measure_mono (ball_subset_ball htR)))
  have hRHS_sum : B_fc + B_Φc + B_dc ≤
      (K_F + K_Phi + K_D) * (1 + C_Y) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) *
        (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-((m + 4 : ℕ) : ℝ)) * L_max) := by
    have hSumLe : B_fc + B_Φc + B_dc ≤
        (K_F + K_Phi + K_D) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bf + BΦ + Bd + Y) := by
      dsimp only [B_fc, B_Φc, B_dc]
      have h1 : K_F * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bf + BΦ + Y) ≤
          K_F * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bf + BΦ + Bd + Y) :=
        mul_le_mul_of_nonneg_left (by linarith only [hBd]) (mul_nonneg hKF_nn hDeltaM_nn)
      have h2 : K_Phi * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (BΦ + Y) ≤
          K_Phi * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bf + BΦ + Bd + Y) :=
        mul_le_mul_of_nonneg_left (by linarith only [hBf, hBd]) (mul_nonneg hKPhi_nn hDeltaM_nn)
      have h3 : K_D * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bd + Y) ≤
          K_D * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bf + BΦ + Bd + Y) :=
        mul_le_mul_of_nonneg_left (by linarith only [hBf, hBΦ]) (mul_nonneg hKD_nn hDeltaM_nn)
      exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)
    have hY_expand : Bf + BΦ + Bd + Y ≤
        (1 + C_Y) * (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-((m + 4 : ℕ) : ℝ)) * L_max) := by
      dsimp only [Y]
      have hC_nn : 0 ≤ C_Y := (by norm_num : (0 : ℝ) ≤ 3).trans (le_max_left 3 _)
      have hNonneg1 : 0 ≤ Bf + BΦ + Bd := add_nonneg (add_nonneg hBf hBΦ) hBd
      have hNonneg2 : 0 ≤ l ^ β * X_t + l ^ (-((m + 4 : ℕ) : ℝ)) * L_max :=
        add_nonneg (mul_nonneg (Real.rpow_nonneg hl.le _) hXt_nn)
          (mul_nonneg (Real.rpow_nonneg hl.le _) hLmax_nn)
      have hCY_SZ : 0 ≤ C_Y * (Bf + BΦ + Bd) + (l ^ β * X_t + l ^ (-((m + 4 : ℕ) : ℝ)) * L_max) :=
        add_nonneg (mul_nonneg hC_nn hNonneg1) hNonneg2
      have hId : (1 + C_Y) * (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-((m + 4 : ℕ) : ℝ)) * L_max) =
          (Bf + BΦ + Bd + C_Y * (l ^ β * X_t + l ^ (-((m + 4 : ℕ) : ℝ)) * L_max)) +
            (C_Y * (Bf + BΦ + Bd) + (l ^ β * X_t + l ^ (-((m + 4 : ℕ) : ℝ)) * L_max)) := by
        ring
      rw [hId]
      exact le_add_of_nonneg_right hCY_SZ
    have hKsum_nn : 0 ≤ (K_F + K_Phi + K_D) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) :=
      mul_nonneg (add_nonneg (add_nonneg hKF_nn hKPhi_nn) hKD_nn) hDeltaM_nn
    calc
      B_fc + B_Φc + B_dc
        ≤ (K_F + K_Phi + K_D) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) * (Bf + BΦ + Bd + Y) := hSumLe
      _ ≤ (K_F + K_Phi + K_D) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) *
            ((1 + C_Y) * (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-((m + 4 : ℕ) : ℝ)) * L_max)) :=
          mul_le_mul_of_nonneg_left hY_expand hKsum_nn
      _ = (K_F + K_Phi + K_D) * (1 + C_Y) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) *
            (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-((m + 4 : ℕ) : ℝ)) * L_max) := by ring
  have hBsum_nn : 0 ≤ B_fc + B_Φc + B_dc :=
    add_nonneg (add_nonneg hBfc_nn hBΦc_nn) hBdc_nn
  calc
    (jetsBall u (m + 2) s hu).holderNorm β + (jetsBall p (m + 1) s hp).holderNorm β
      ≤ 2 * (C_ws * (1 + volume.real (ball (0 : Cartesian) t)) * (B_fc + B_Φc + B_dc)) :=
        (add_le_add hu_norm hp_norm).trans_eq (by ring)
    _ ≤ 2 * (C_ws * V_max * ((K_F + K_Phi + K_D) * (1 + C_Y) * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) *
          (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-((m + 4 : ℕ) : ℝ)) * L_max))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hV hC_ws_nn)
          hRHS_sum hBsum_nn (mul_nonneg hC_ws_nn hVmax_nn)) (by norm_num)
    _ = C_step * (t - s) ^ (-((m + 3 : ℕ) : ℝ)) *
          (Bf + BΦ + Bd + l ^ β * X_t + l ^ (-((m + 4 : ℕ) : ℝ)) * L_max) := by
        dsimp only [C_step]; ring

private theorem cutoff_schauder_step (k : ℕ) {η β r R_max : ℝ}
    (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hR : r < R_max) :
    ∃ C_step ≥ 0, ∀ {s t l : ℝ}, r ≤ s → s < t → t ≤ R_max →
      0 < l → l ≤ min (1 / 2) (r / 4) →
      ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {f : Cartesian → Cartesian}
        {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
        (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (_hf : ContDiff ℝ ∞ f)
        (_hΦ : ContDiff ℝ ∞ Φ) (_hd : ContDiff ℝ ∞ d),
        MemLp u 2 (volume.restrict (ball (0 : Cartesian) R_max)) →
        MemLp p 2 (volume.restrict (ball (0 : Cartesian) R_max)) →
        (∀ x ∈ ball (0 : Cartesian) R_max, divergenceOf (fderiv ℝ u x) = d x) →
        (∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ ball (0 : Cartesian) R_max →
          ∫ x : Cartesian, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
            ∫ x : Cartesian, inner ℝ (f x) (ψ x)) →
        ∀ {Bf BΦ Bd : ℝ},
          ForceBound (ball (0 : Cartesian) R_max) β f Bf k →
          HolderData (ball (0 : Cartesian) R_max) Φ k β BΦ →
          HolderData (ball (0 : Cartesian) R_max) d k β Bd →
          (jetsBall u (k + 1) s hu).holderNorm β + (jetsBall p k s hp).holderNorm β ≤
            C_step * (t - s) ^ (-((k + 2 : ℕ) : ℝ)) *
              (Bf + BΦ + Bd +
                l ^ β * ((jetsBall u (k + 1) t hu).holderNorm β + (jetsBall p k t hp).holderNorm β) +
                l ^ (-((k + 3 : ℕ) : ℝ)) * (l2Norm (ball (0 : Cartesian) R_max) u +
                  l2Norm (ball (0 : Cartesian) R_max) p)) := by
  cases k with
  | zero =>
      simpa only [zero_add, Nat.cast_ofNat] using
        cutoff_schauder_step_zero hη hβ₀ hβ₁ hr hR
  | succ m =>
      simpa only [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega,
        show m + 1 + 3 = m + 4 by omega] using
        cutoff_schauder_step_succ m hη hβ₀ hβ₁ hr hR

private theorem smooth_interior_schauder (k : ℕ) {η β r R_max : ℝ}
    (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hR : r < R_max) :
    ∃ C ≥ 0, ∀ {u : Cartesian → Cartesian} {p : Cartesian → ℝ} {f : Cartesian → Cartesian}
        {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
        (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (_hf : ContDiff ℝ ∞ f)
        (_hΦ : ContDiff ℝ ∞ Φ) (_hd : ContDiff ℝ ∞ d),
        MemLp u 2 (volume.restrict (ball (0 : Cartesian) R_max)) →
        MemLp p 2 (volume.restrict (ball (0 : Cartesian) R_max)) →
        (∀ x ∈ ball (0 : Cartesian) R_max, divergenceOf (fderiv ℝ u x) = d x) →
        (∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ ball (0 : Cartesian) R_max →
          ∫ x : Cartesian, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
            ∫ x : Cartesian, inner ℝ (f x) (ψ x)) →
        ∀ {Bf BΦ Bd : ℝ},
          ForceBound (ball (0 : Cartesian) R_max) β f Bf k →
          HolderData (ball (0 : Cartesian) R_max) Φ k β BΦ →
          HolderData (ball (0 : Cartesian) R_max) d k β Bd →
          (jetsBall u (k + 1) r hu).holderNorm β + (jetsBall p k r hp).holderNorm β ≤
            C * (Bf + BΦ + Bd +
              l2Norm (ball (0 : Cartesian) R_max) u + l2Norm (ball (0 : Cartesian) R_max) p) := by
  obtain ⟨C_step, hCs_nn, hStep⟩ := cutoff_schauder_step k hη hβ₀ hβ₁ hr hR
  let D : ℝ := R_max - r
  have hD : 0 < D := sub_pos.mpr hR
  let q : ℝ := ((k + 2 : ℕ) : ℝ) / β
  have hq : 0 < q := div_pos (by positivity) hβ₀
  let κ : ℝ := ((k + 2 : ℕ) : ℝ) + q * ((k + 3 : ℕ) : ℝ)
  have hκ : 0 ≤ κ := by positivity
  let θ : ℝ := (1 / 2 : ℝ) * (2 ^ κ)⁻¹
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_pos : 0 < θ := by positivity
  have hContract : θ * (2 : ℝ) ^ κ < 1 := by
    have h2κ : (2 : ℝ) ^ κ ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two κ).ne'
    calc
      θ * (2 : ℝ) ^ κ = (1 / 2 : ℝ) := by dsimp only [θ]; field_simp [h2κ]
      _ < 1 := by norm_num
  let C_pre : ℝ := C_step * D ^ (-((k + 2 : ℕ) : ℝ))
  have hCpre_nn : 0 ≤ C_pre := by positivity
  let α : ℝ := θ / max 1 C_pre
  have hα_pos : 0 < α := div_pos hθ_pos (by positivity)
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    refine div_le_one_of_le₀ ?_ (by positivity)
    have hθ_le1 : θ ≤ 1 := by
      have h2κ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ κ := Real.one_le_rpow (by norm_num) hκ
      have hInv_le1 : ((2 : ℝ) ^ κ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2κ_ge1
      dsimp only [θ]; linarith
    exact hθ_le1.trans (le_max_left 1 C_pre)
  let l₀ : ℝ := min (min (1 / 2) (r / 4)) (α ^ β⁻¹)
  have hl₀_pos : 0 < l₀ := lt_min (lt_min (by norm_num) (by linarith)) (Real.rpow_pos_of_pos hα_pos _)
  have hl₀_bd : l₀ ≤ min (1 / 2) (r / 4) := min_le_left _ _
  have hl₀_pow : C_pre * l₀ ^ β ≤ θ := by
    have hl₀_le_α : l₀ ≤ α ^ β⁻¹ := min_le_right _ _
    have hPow : l₀ ^ β ≤ (α ^ β⁻¹) ^ β :=
      Real.rpow_le_rpow hl₀_pos.le hl₀_le_α hβ₀.le
    rw [← Real.rpow_mul hα_pos.le, inv_mul_cancel₀ hβ₀.ne', Real.rpow_one] at hPow
    calc
      C_pre * l₀ ^ β ≤ C_pre * α := mul_le_mul_of_nonneg_left hPow hCpre_nn
      _ ≤ max 1 C_pre * (θ / max 1 C_pre) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 C_pre) hα_pos.le
      _ = θ := by
          have hm : max 1 C_pre ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left 1 C_pre)).ne'
          field_simp [hm]
  let C_A : ℝ := max C_pre (C_pre * l₀ ^ (-((k + 3 : ℕ) : ℝ)))
  let C_final : ℝ := C_A * (2 : ℝ) ^ κ / (1 - θ * (2 : ℝ) ^ κ)
  have hCA_nn : 0 ≤ C_A := le_trans hCpre_nn (le_max_left _ _)
  have hDenom_pos : 0 < 1 - θ * (2 : ℝ) ^ κ := sub_pos.mpr hContract
  refine ⟨C_final, div_nonneg (mul_nonneg hCA_nn (Real.rpow_nonneg (by norm_num) _)) hDenom_pos.le,
    fun {u p f Φ d} hu hp hf hΦ hd hu_lp hp_lp hDiv hMom {Bf BΦ Bd} hFB hΦB hdB => ?_⟩
  let ρ : ℕ → ℝ := fun n => R_max - D * (2⁻¹ : ℝ) ^ n
  have hρ₀ : ρ 0 = r := by dsimp [ρ, D]; ring
  have hρ_ge : ∀ n : ℕ, r ≤ ρ n := fun n => by
    dsimp [ρ, D]
    have hPow : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith
  have hρ_step : ∀ n : ℕ, ρ n < ρ (n + 1) := fun n => by
    dsimp [ρ]
    have hPow : (2⁻¹ : ℝ) ^ (n + 1) < (2⁻¹ : ℝ) ^ n := by
      rw [pow_succ]
      have hp_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := pow_pos (by norm_num) n
      linarith
    linarith [mul_lt_mul_of_pos_left hPow hD]
  have hρ_lt : ∀ n : ℕ, ρ n < R_max := fun n => by
    dsimp [ρ]
    have hp_pos : (0 : ℝ) < D * (2⁻¹ : ℝ) ^ n := mul_pos hD (pow_pos (by norm_num) n)
    linarith
  have hρ_diff : ∀ n : ℕ, ρ (n + 1) - ρ n = D * (2⁻¹ : ℝ) ^ (n + 1) := fun n => by
    dsimp [ρ]; rw [pow_succ]; ring
  let X : ℕ → ℝ := fun n =>
    (jetsBall u (k + 1) (ρ n) hu).holderNorm β + (jetsBall p k (ρ n) hp).holderNorm β
  have hBounded : ∃ M : ℝ, ∀ n : ℕ, X n ≤ M := by
    refine ⟨(jetsBall u (k + 1) R_max hu).holderNorm β + (jetsBall p k R_max hp).holderNorm β,
      fun n => ?_⟩
    have hρn_pos : 0 < ρ n := hr.trans_le (hρ_ge n)
    exact add_le_add
      (holderNorm_jetsBall_mono u (k + 1) hρn_pos (hρ_lt n).le hβ₀.le hβ₁.le hu)
      (holderNorm_jetsBall_mono p k hρn_pos (hρ_lt n).le hβ₀.le hβ₁.le hp)
  let L_max : ℝ := l2Norm (ball (0 : Cartesian) R_max) u + l2Norm (ball (0 : Cartesian) R_max) p
  let A : ℝ := C_A * (Bf + BΦ + Bd + L_max)
  have hLmax_nn : 0 ≤ L_max := add_nonneg (by dsimp [l2Norm]; positivity) (by dsimp [l2Norm]; positivity)
  have hBf : 0 ≤ Bf := by
    cases k with
    | zero => exact hFB.1
    | succ m => exact holderData_nonneg hFB
  have hBΦ : 0 ≤ BΦ := holderData_nonneg hΦB
  have hBd : 0 ≤ Bd := holderData_nonneg hdB
  have hStepN : ∀ n : ℕ, X n ≤ θ * X (n + 1) + A * ((2 : ℝ) ^ κ) ^ (n + 1) := by
    intro n
    let ln : ℝ := l₀ * ((2⁻¹ : ℝ) ^ q) ^ (n + 1)
    have h2q_pos : 0 < (2⁻¹ : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
    have h2q_le1 : (2⁻¹ : ℝ) ^ q ≤ 1 := Real.rpow_le_one (by positivity) (by norm_num) hq.le
    have hln_pos : 0 < ln := mul_pos hl₀_pos (pow_pos h2q_pos (n + 1))
    have hln_bd : ln ≤ min (1 / 2) (r / 4) :=
      (mul_le_of_le_one_right hl₀_pos.le (pow_le_one₀ h2q_pos.le h2q_le1)).trans hl₀_bd
    have hRaw := hStep (hρ_ge n) (hρ_step n) (hρ_lt (n + 1)).le hln_pos hln_bd
      hu hp hf hΦ hd hu_lp hp_lp hDiv hMom hFB hΦB hdB
    have hDeltaEq : (ρ (n + 1) - ρ n) ^ (-((k + 2 : ℕ) : ℝ)) =
        D ^ (-((k + 2 : ℕ) : ℝ)) * ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) := by
      rw [hρ_diff n, Real.mul_rpow hD.le (pow_nonneg (by positivity) _)]
      congr 1
      calc
        ((2⁻¹ : ℝ) ^ (n + 1)) ^ (-((k + 2 : ℕ) : ℝ))
          = (((2 : ℝ) ^ (n + 1))⁻¹) ^ (-((k + 2 : ℕ) : ℝ)) := by rw [inv_pow]
        _ = ((2 : ℝ) ^ (n + 1)) ^ ((k + 2 : ℕ) : ℝ) := by
            rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
        _ = (2 : ℝ) ^ ((((n + 1 : ℕ) : ℝ)) * ((k + 2 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast (2 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num)]
        _ = ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) (n + 1),
              ← Real.rpow_mul (by norm_num), mul_comm]
    have hln_beta : ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) * ln ^ β = l₀ ^ β := by
      have hPowL : ln ^ β = l₀ ^ β * (((2⁻¹ : ℝ) ^ q) ^ (n + 1)) ^ β :=
        Real.mul_rpow hl₀_pos.le (pow_nonneg h2q_pos.le _)
      have hBasePow : (((2⁻¹ : ℝ) ^ q) ^ (n + 1)) ^ β =
          ((2 : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) ^ (n + 1) := by
        rw [← Real.rpow_natCast ((2⁻¹ : ℝ) ^ q) (n + 1), ← Real.rpow_mul (by positivity),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) (n + 1), ← Real.rpow_mul (by norm_num)]
        have hqb : q * β = ((k + 2 : ℕ) : ℝ) := by dsimp only [q]; field_simp [hβ₀.ne']
        congr 1
        calc
          -q * (((n + 1 : ℕ) : ℝ) * β) = -(((n + 1 : ℕ) : ℝ) * (q * β)) := by ring
          _ = -(((k + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by rw [hqb]; ring
          _ = (-((k + 2 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) := by ring
      rw [hPowL, hBasePow]
      have hProd : ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) *
          ((2 : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) ^ (n + 1) = 1 := by
        rw [← mul_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero,
          one_pow]
      calc
        ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) *
            (l₀ ^ β * ((2 : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) ^ (n + 1))
          = l₀ ^ β * (((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) *
              ((2 : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) ^ (n + 1)) := by ring
        _ = l₀ ^ β := by rw [hProd, mul_one]
    have hln_neg : ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) * ln ^ (-((k + 3 : ℕ) : ℝ)) =
        l₀ ^ (-((k + 3 : ℕ) : ℝ)) * ((2 : ℝ) ^ κ) ^ (n + 1) := by
      have hPowL : ln ^ (-((k + 3 : ℕ) : ℝ)) =
          l₀ ^ (-((k + 3 : ℕ) : ℝ)) * (((2⁻¹ : ℝ) ^ q) ^ (n + 1)) ^ (-((k + 3 : ℕ) : ℝ)) :=
        Real.mul_rpow hl₀_pos.le (pow_nonneg h2q_pos.le _)
      have hBasePow : (((2⁻¹ : ℝ) ^ q) ^ (n + 1)) ^ (-((k + 3 : ℕ) : ℝ)) =
          ((2 : ℝ) ^ (q * ((k + 3 : ℕ) : ℝ))) ^ (n + 1) := by
        rw [← Real.rpow_natCast ((2⁻¹ : ℝ) ^ q) (n + 1), ← Real.rpow_mul (by positivity),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (q * ((k + 3 : ℕ) : ℝ))) (n + 1),
          ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have h2κ : ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) *
          ((2 : ℝ) ^ (q * ((k + 3 : ℕ) : ℝ))) ^ (n + 1) = ((2 : ℝ) ^ κ) ^ (n + 1) := by
        rw [← mul_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [hPowL, hBasePow]
      calc
        ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) *
            (l₀ ^ (-((k + 3 : ℕ) : ℝ)) * ((2 : ℝ) ^ (q * ((k + 3 : ℕ) : ℝ))) ^ (n + 1))
          = l₀ ^ (-((k + 3 : ℕ) : ℝ)) * (((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) *
              ((2 : ℝ) ^ (q * ((k + 3 : ℕ) : ℝ))) ^ (n + 1)) := by ring
        _ = l₀ ^ (-((k + 3 : ℕ) : ℝ)) * ((2 : ℝ) ^ κ) ^ (n + 1) := by rw [h2κ]
    have h2leκ : ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) ≤ ((2 : ℝ) ^ κ) ^ (n + 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ (n + 1)
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      dsimp only [κ]
      linarith [mul_nonneg hq.le (Nat.cast_nonneg (k + 3))]
    have hRaw' : X n ≤
        C_step * (ρ (n + 1) - ρ n) ^ (-((k + 2 : ℕ) : ℝ)) *
          (Bf + BΦ + Bd + ln ^ β * X (n + 1) + ln ^ (-((k + 3 : ℕ) : ℝ)) * L_max) := hRaw
    rw [hDeltaEq] at hRaw'
    have hExpand : C_step * (D ^ (-((k + 2 : ℕ) : ℝ)) * ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1)) *
          (Bf + BΦ + Bd + ln ^ β * X (n + 1) + ln ^ (-((k + 3 : ℕ) : ℝ)) * L_max) =
        (C_pre * (((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) * ln ^ β)) * X (n + 1) +
          C_pre * ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) * (Bf + BΦ + Bd) +
          C_pre * (((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) * ln ^ (-((k + 3 : ℕ) : ℝ))) * L_max := by
      dsimp only [C_pre]; ring
    rw [hExpand, hln_beta, hln_neg] at hRaw'
    have hX_nn : 0 ≤ X (n + 1) :=
      add_nonneg (holderNorm_jetsBall_nonneg u (k + 1) hu) (holderNorm_jetsBall_nonneg p k hp)
    have hT1 : C_pre * l₀ ^ β * X (n + 1) ≤ θ * X (n + 1) :=
      mul_le_mul_of_nonneg_right hl₀_pow hX_nn
    have hT2 : C_pre * ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) * (Bf + BΦ + Bd) ≤
        C_A * (Bf + BΦ + Bd) * ((2 : ℝ) ^ κ) ^ (n + 1) := by
      have hC : C_pre ≤ C_A := le_max_left _ _
      calc
        C_pre * ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) * (Bf + BΦ + Bd)
          ≤ C_A * ((2 : ℝ) ^ κ) ^ (n + 1) * (Bf + BΦ + Bd) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hC h2leκ (by positivity) hCA_nn) (by positivity)
        _ = C_A * (Bf + BΦ + Bd) * ((2 : ℝ) ^ κ) ^ (n + 1) := by ring
    have hT3 : C_pre * (l₀ ^ (-((k + 3 : ℕ) : ℝ)) * ((2 : ℝ) ^ κ) ^ (n + 1)) * L_max ≤
        C_A * L_max * ((2 : ℝ) ^ κ) ^ (n + 1) := by
      have hC : C_pre * l₀ ^ (-((k + 3 : ℕ) : ℝ)) ≤ C_A := le_max_right _ _
      calc
        C_pre * (l₀ ^ (-((k + 3 : ℕ) : ℝ)) * ((2 : ℝ) ^ κ) ^ (n + 1)) * L_max
          = (C_pre * l₀ ^ (-((k + 3 : ℕ) : ℝ))) * L_max * ((2 : ℝ) ^ κ) ^ (n + 1) := by ring
        _ ≤ C_A * L_max * ((2 : ℝ) ^ κ) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hLmax_nn) (by positivity)
    calc
      X n ≤ C_pre * l₀ ^ β * X (n + 1) +
            C_pre * ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (n + 1) * (Bf + BΦ + Bd) +
            C_pre * (l₀ ^ (-((k + 3 : ℕ) : ℝ)) * ((2 : ℝ) ^ κ) ^ (n + 1)) * L_max := hRaw'
      _ ≤ θ * X (n + 1) + C_A * (Bf + BΦ + Bd) * ((2 : ℝ) ^ κ) ^ (n + 1) +
            C_A * L_max * ((2 : ℝ) ^ κ) ^ (n + 1) := add_le_add (add_le_add hT1 hT2) hT3
      _ = θ * X (n + 1) + A * ((2 : ℝ) ^ κ) ^ (n + 1) := by dsimp only [A]; ring
  have hIter := dyadic_geometric_iteration hθ_nn hκ hContract hBounded hStepN
  have hX0 : X 0 = (jetsBall u (k + 1) r hu).holderNorm β + (jetsBall p k r hp).holderNorm β := by
    dsimp only [X]
    rw [holderNorm_jetsBall_congr u (k + 1) hρ₀ hu, holderNorm_jetsBall_congr p k hρ₀ hp]
  rw [← hX0]
  calc
    X 0 ≤ A * (2 : ℝ) ^ κ / (1 - θ * (2 : ℝ) ^ κ) := hIter
    _ = C_final * (Bf + BΦ + Bd + l2Norm (ball (0 : Cartesian) R_max) u +
          l2Norm (ball (0 : Cartesian) R_max) p) := by
        dsimp only [C_final, A, L_max]; ring

end StokesCutoffAndSchauder

/-! ## Section 3: Weak-to-smooth mollification, Arzelà–Ascoli limit, and little Hölder persistence -/

section MollificationAndLimit

private theorem finDim_spatialJet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (j : ℕ) : FiniteDimensional ℝ (SpatialJet Cartesian F j) := by
  induction j with
  | zero =>
      exact (continuousMultilinearCurryFin0 ℝ Cartesian F).toLinearEquiv.symm.finiteDimensional
  | succ j ih =>
      have := ih
      let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F).toLinearEquiv
      exact e.symm.finiteDimensional

private theorem integrableOn_ball_of_memLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Cartesian → F} {R : ℝ} (hg : MemLp g 2 (volume.restrict (ball (0 : Cartesian) R))) :
    Integrable ((ball (0 : Cartesian) R).indicator g) volume := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Cartesian) R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using measure_ball_lt_top (x := (0 : Cartesian)) (r := R)⟩
  exact (integrable_indicator_iff measurableSet_ball).mpr (hg.integrable one_le_two)

private theorem integrable_indicator_ball_of_holderData {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Cartesian → F} {R : ℝ} {m : ℕ} {β B : ℝ}
    (hHold : HolderData (ball (0 : Cartesian) R) g m β B) :
    Integrable ((ball (0 : Cartesian) R).indicator g) volume := by
  rw [integrable_indicator_iff measurableSet_ball]
  have : IsFiniteMeasure (volume.restrict (ball (0 : Cartesian) R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using measure_ball_lt_top (x := (0 : Cartesian)) (r := R)⟩
  obtain ⟨J, M, H, hBd, _hSum⟩ := hHold
  have hMeas : AEStronglyMeasurable g (volume.restrict (ball (0 : Cartesian) R)) :=
    J.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_ball
  have hConst : Integrable (fun _ : Cartesian => M 0) (volume.restrict (ball (0 : Cartesian) R)) :=
    integrable_const _
  refine hConst.mono' hMeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hEq : g x = J.jet 0 x Fin.elim0 := by
    have hAg := congrArg (fun T => T Fin.elim0) (J.agree 0 (Nat.zero_le m) hx)
    rw [iteratedFDerivWithin_zero_apply] at hAg
    exact hAg.symm
  rw [hEq]
  have h0 : ‖J.jet 0 x Fin.elim0‖ ≤ ‖J.jet 0 x‖ :=
    (le_of_eq (by simp)).trans' ((J.jet 0 x).le_opNorm Fin.elim0)
  exact h0.trans (hBd.jet_le 0 (Nat.zero_le m) x (subset_closure hx))

private theorem integrable_indicator_ball_of_forceBound {f : Cartesian → Cartesian} {R β Bf : ℝ}
    (k : ℕ) (hFB : ForceBound (ball (0 : Cartesian) R) β f Bf k) :
    Integrable ((ball (0 : Cartesian) R).indicator f) volume := by
  cases k with
  | zero =>
      rw [integrable_indicator_iff measurableSet_ball]
      have : IsFiniteMeasure (volume.restrict (ball (0 : Cartesian) R)) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using
          measure_ball_lt_top (x := (0 : Cartesian)) (r := R)⟩
      have hConst : Integrable (fun _ : Cartesian => max Bf 0)
          (volume.restrict (ball (0 : Cartesian) R)) := integrable_const _
      refine hConst.mono' hFB.2.1 (hFB.2.2.mono fun x hx => ?_)
      exact hx.trans (le_max_left Bf 0)
  | succ _m =>
      exact integrable_indicator_ball_of_holderData hFB

private theorem memLp_indicator_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Cartesian → F} {R : ℝ} (hw : MemLp w 2 (volume.restrict (ball (0 : Cartesian) R))) :
    MemLp ((ball (0 : Cartesian) R).indicator w) 2 volume := by
  refine ⟨(aestronglyMeasurable_indicator_iff measurableSet_ball).mpr hw.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball]
  exact hw.eLpNorm_lt_top

private theorem l2Norm_mollify_ball_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {w : Cartesian → F} {R R_max ε : ℝ} (hε : 0 < ε)
    (hw : MemLp w 2 (volume.restrict (ball (0 : Cartesian) R))) :
    l2Norm (ball (0 : Cartesian) R_max) (mollify volume (scaledBump ε) ((ball 0 R).indicator w)) ≤
      3 * l2Norm (ball (0 : Cartesian) R) w := by
  let K := scaledBump ε
  let w_ext : Cartesian → F := (ball (0 : Cartesian) R).indicator w
  have hw_ext : MemLp w_ext 2 volume := memLp_indicator_ball hw
  have hDiff_le : ∀ t ∈ Function.support K,
      eLpNorm (fun x => w_ext (x - t) - w_ext x) 2 volume ≤ 2 * eLpNorm w_ext 2 volume := by
    intro t _ht
    have hMP : MeasurePreserving (fun x : Cartesian => x - t) volume volume :=
      measurePreserving_sub_right volume t
    have hTrans : eLpNorm (fun x => w_ext (x - t)) 2 volume = eLpNorm w_ext 2 volume := by
      change eLpNorm (w_ext ∘ fun x => x - t) 2 volume = eLpNorm w_ext 2 volume
      exact eLpNorm_comp_measurePreserving hw_ext.aestronglyMeasurable hMP
    have hw_shift_meas : AEStronglyMeasurable (fun x => w_ext (x - t)) volume := by
      change AEStronglyMeasurable (w_ext ∘ fun x => x - t) volume
      exact hw_ext.aestronglyMeasurable.comp_measurePreserving hMP
    have hSub : (fun x => w_ext (x - t) - w_ext x) = (fun x => w_ext (x - t)) + (-w_ext) := by
      ext x; simp [sub_eq_add_neg]
    rw [hSub]
    calc
      eLpNorm ((fun x => w_ext (x - t)) + (-w_ext)) 2 volume
        ≤ eLpNorm (fun x => w_ext (x - t)) 2 volume + eLpNorm (-w_ext) 2 volume :=
          eLpNorm_add_le hw_shift_meas hw_ext.aestronglyMeasurable.neg (by norm_num)
      _ = 2 * eLpNorm w_ext 2 volume := by
          rw [hTrans, eLpNorm_neg, two_mul]
  have hSub := eLpNorm_mollify_sub_le volume (scaledBump_contDiff ε).continuous
    (scaledBump_hasCompactSupport hε) (scaledBump_nonneg hε) (scaledBump_integral hε)
    hw_ext hDiff_le
  have hw_ε_cd : ContDiff ℝ ∞ (mollify volume K w_ext) :=
    contDiff_mollify volume (scaledBump_contDiff ε) (scaledBump_hasCompactSupport hε)
      (hw_ext.locallyIntegrable one_le_two)
  have hSum : eLpNorm (mollify volume K w_ext) 2 volume ≤ 3 * eLpNorm w_ext 2 volume := by
    have hEq : mollify volume K w_ext = (fun x => mollify volume K w_ext x - w_ext x) + w_ext := by
      ext x; simp
    calc
      eLpNorm (mollify volume K w_ext) 2 volume
        = eLpNorm ((fun x => mollify volume K w_ext x - w_ext x) + w_ext) 2 volume :=
          congrArg (fun f => eLpNorm f 2 volume) hEq
      _ ≤ eLpNorm (fun x => mollify volume K w_ext x - w_ext x) 2 volume +
            eLpNorm w_ext 2 volume :=
          eLpNorm_add_le (hw_ε_cd.continuous.aestronglyMeasurable.sub hw_ext.aestronglyMeasurable)
            hw_ext.aestronglyMeasurable (by norm_num)
      _ ≤ 2 * eLpNorm w_ext 2 volume + eLpNorm w_ext 2 volume := add_le_add hSub le_rfl
      _ = 3 * eLpNorm w_ext 2 volume := by ring
  have hRestr : eLpNorm (mollify volume K w_ext) 2 (volume.restrict (ball (0 : Cartesian) R_max)) ≤
      3 * eLpNorm w 2 (volume.restrict (ball (0 : Cartesian) R)) := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    simpa only [w_ext, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball] using hSum
  have hNeTop : (3 * eLpNorm w 2 (volume.restrict (ball (0 : Cartesian) R))) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) hw.eLpNorm_lt_top.ne
  dsimp only [l2Norm]
  calc
    (eLpNorm (mollify volume K w_ext) 2 (volume.restrict (ball (0 : Cartesian) R_max))).toReal
      ≤ (3 * eLpNorm w 2 (volume.restrict (ball (0 : Cartesian) R))).toReal :=
        ENNReal.toReal_mono hNeTop hRestr
    _ = 3 * (eLpNorm w 2 (volume.restrict (ball (0 : Cartesian) R))).toReal := by
        rw [ENNReal.toReal_mul]; norm_num

private theorem tendsto_mollify_ball_l2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {w : Cartesian → F} {R R_max : ℝ} (hRmax : R_max ≤ R)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (nhds 0))
    (hw : MemLp w 2 (volume.restrict (ball (0 : Cartesian) R))) :
    Tendsto (fun n => l2Norm (ball (0 : Cartesian) R_max)
      (fun x => mollify volume (scaledBump (ε n)) ((ball 0 R).indicator w) x - w x))
      atTop (nhds 0) := by
  let w_ext : Cartesian → F := (ball (0 : Cartesian) R).indicator w
  have hw_ext : MemLp w_ext 2 volume := memLp_indicator_ball hw
  have hSuppTend : Tendsto (fun n => Function.support (scaledBump (ε n))) atTop (nhds 0).smallSets := by
    rw [((nhds_basis_ball (x := (0 : Cartesian))).smallSets).tendsto_right_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_lim) δ hδ
    refine eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
    have hεn : ε n < δ := by
      have hDist := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hDist
    have hMem := scaledBump_tsupport (hε_pos n) (subset_closure hx)
    rw [mem_closedBall_zero_iff] at hMem
    exact mem_ball_zero_iff.mpr (hMem.trans_lt hεn)
  have hConv := tendsto_eLpNorm_mollify_sub volume hw_ext
    (fun n => (scaledBump_contDiff (ε n)).continuous)
    (fun n => scaledBump_hasCompactSupport (hε_pos n))
    (fun n => scaledBump_nonneg (hε_pos n))
    (fun n => scaledBump_integral (hε_pos n))
    hSuppTend
  have hToReal : Tendsto (fun n =>
      (eLpNorm (fun x => mollify volume (scaledBump (ε n)) w_ext x - w_ext x) 2 volume).toReal)
      atTop (nhds 0) := by
    have hConv' : Tendsto
        (fun n => eLpNorm (fun x => mollify volume (scaledBump (ε n)) w_ext x - w_ext x) 2 volume)
        atTop (nhds 0) := hConv
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hConv'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hToReal
    (fun n => ENNReal.toReal_nonneg) (fun n => ?_)
  have hEq : eLpNorm (fun x => mollify volume (scaledBump (ε n)) w_ext x - w x) 2
        (volume.restrict (ball (0 : Cartesian) R_max)) =
      eLpNorm (fun x => mollify volume (scaledBump (ε n)) w_ext x - w_ext x) 2
        (volume.restrict (ball (0 : Cartesian) R_max)) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp [w_ext, ball_subset_ball hRmax hx]
  have hDiff_cd := contDiff_mollify volume (scaledBump_contDiff (ε n))
    (scaledBump_hasCompactSupport (hε_pos n)) (hw_ext.locallyIntegrable one_le_two)
  have hDiff_mem : MemLp (fun x => mollify volume (scaledBump (ε n)) w_ext x - w_ext x) 2 volume := by
    have hB : eLpNorm (fun x => mollify volume (scaledBump (ε n)) w_ext x - w_ext x) 2 volume ≤
        2 * eLpNorm w_ext 2 volume := by
      refine eLpNorm_mollify_sub_le volume (scaledBump_contDiff (ε n)).continuous
        (scaledBump_hasCompactSupport (hε_pos n)) (scaledBump_nonneg (hε_pos n))
        (scaledBump_integral (hε_pos n)) hw_ext fun t _ => ?_
      have hMP := measurePreserving_sub_right volume t
      have hT : eLpNorm (fun x => w_ext (x - t)) 2 volume = eLpNorm w_ext 2 volume := by
        change eLpNorm (w_ext ∘ fun x => x - t) 2 volume = eLpNorm w_ext 2 volume
        exact eLpNorm_comp_measurePreserving hw_ext.aestronglyMeasurable hMP
      have hw_shift_meas : AEStronglyMeasurable (fun x => w_ext (x - t)) volume := by
        change AEStronglyMeasurable (w_ext ∘ fun x => x - t) volume
        exact hw_ext.aestronglyMeasurable.comp_measurePreserving hMP
      have hSub : (fun x => w_ext (x - t) - w_ext x) = (fun x => w_ext (x - t)) + (-w_ext) := by
        ext x; simp [sub_eq_add_neg]
      rw [hSub]
      calc
        eLpNorm ((fun x => w_ext (x - t)) + (-w_ext)) 2 volume
          ≤ eLpNorm (fun x => w_ext (x - t)) 2 volume + eLpNorm (-w_ext) 2 volume :=
            eLpNorm_add_le hw_shift_meas hw_ext.aestronglyMeasurable.neg (by norm_num)
        _ = 2 * eLpNorm w_ext 2 volume := by rw [hT, eLpNorm_neg, two_mul]
    exact ⟨hDiff_cd.continuous.aestronglyMeasurable.sub hw_ext.aestronglyMeasurable,
      hB.trans_lt (ENNReal.mul_lt_top (by norm_num) hw_ext.eLpNorm_lt_top)⟩
  dsimp only [l2Norm]
  rw [hEq]
  exact ENNReal.toReal_mono hDiff_mem.eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem iteratedFDeriv_mollify_patch_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {R a : ℝ} (ha : 0 < a) (_haR : a < R)
    {K : Cartesian → ℝ} (hK : ContDiff ℝ ∞ K) (hKsupp : HasCompactSupport K)
    (hKa : tsupport K ⊆ closedBall 0 a)
    {g : Cartesian → F} {m : ℕ} (hg : ContDiffOn ℝ m g (ball (0 : Cartesian) R))
    (hg_int : Integrable ((ball (0 : Cartesian) R).indicator g) volume) :
    ∀ j ≤ m, ∀ x ∈ ball (0 : Cartesian) (R - a),
      iteratedFDeriv ℝ j (mollify volume K ((ball (0 : Cartesian) R).indicator g)) x =
        ∫ t : Cartesian, K t • iteratedFDeriv ℝ j g (x - t) := by
  have hKc : Continuous K := hK.continuous
  let g_ext : Cartesian → F := (ball (0 : Cartesian) R).indicator g
  have hMollCD : ContDiff ℝ ∞ (mollify volume K g_ext) :=
    contDiff_mollify volume hK hKsupp hg_int.locallyIntegrable
  intro j hj
  induction j with
  | zero =>
      intro x hx
      ext v
      have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
      subst hv
      rw [iteratedFDeriv_zero_apply]
      have hTrans : mollify volume K g_ext x = ∫ t : Cartesian, K t • g_ext (x - t) := by
        dsimp only [mollify]
        simpa only [sub_sub_cancel] using
          (integral_sub_left_eq_self (fun y : Cartesian => K (x - y) • g_ext y) volume x).symm
      have hInt : Integrable (fun t : Cartesian => K t • iteratedFDeriv ℝ 0 g (x - t)) volume := by
        have hCont : ContinuousOn (fun t : Cartesian => K t • iteratedFDeriv ℝ 0 g (x - t))
            (closedBall (0 : Cartesian) a) := by
          refine Continuous.continuousOn hKc |>.smul ?_
          intro t ht
          have hxt : x - t ∈ ball (0 : Cartesian) R := by
            rw [mem_ball_zero_iff]
            have h1 := mem_ball_zero_iff.mp hx
            have h2 := mem_closedBall_zero_iff.mp ht
            exact (norm_sub_le x t).trans_lt (by linarith)
          have hC0 : ContinuousOn (iteratedFDeriv ℝ 0 g) (ball (0 : Cartesian) R) :=
            (hg.continuousOn_iteratedFDerivWithin (by simp) isOpen_ball.uniqueDiffOn).congr
              fun z hz => (iteratedFDerivWithin_of_isOpen 0 isOpen_ball hz).symm
          have hDiff : ContinuousWithinAt (iteratedFDeriv ℝ 0 g) (ball (0 : Cartesian) R) (x - t) :=
            hC0 (x - t) hxt
          exact (hDiff.continuousAt (isOpen_ball.mem_nhds hxt)).comp_continuousWithinAt
            (continuous_const.sub continuous_id).continuousWithinAt
        have hMeas : AEStronglyMeasurable (fun t : Cartesian => K t • iteratedFDeriv ℝ 0 g (x - t))
            volume := by
          have hEq : (fun t : Cartesian => K t • iteratedFDeriv ℝ 0 g (x - t)) =
              (closedBall (0 : Cartesian) a).indicator
                (fun t => K t • iteratedFDeriv ℝ 0 g (x - t)) := by
            ext t
            by_cases ht : t ∈ closedBall (0 : Cartesian) a
            · simp [ht]
            · have hK0 : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKa hm)
              simp [ht, hK0]
          rw [hEq]
          exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
            (hCont.aestronglyMeasurable measurableSet_closedBall)
        have hBdd : ∃ M : ℝ, ∀ t ∈ closedBall (0 : Cartesian) a,
            ‖iteratedFDeriv ℝ 0 g (x - t)‖ ≤ M := by
          have hC0 : ContinuousOn (fun t => ‖iteratedFDeriv ℝ 0 g (x - t)‖) (closedBall 0 a) := by
            refine ContinuousOn.norm ?_
            intro t ht
            have hxt : x - t ∈ ball (0 : Cartesian) R := by
              rw [mem_ball_zero_iff]
              exact (norm_sub_le x t).trans_lt (by linarith [mem_ball_zero_iff.mp hx, mem_closedBall_zero_iff.mp ht])
            have hCg : ContinuousOn (iteratedFDeriv ℝ 0 g) (ball (0 : Cartesian) R) :=
              (hg.continuousOn_iteratedFDerivWithin (by simp) isOpen_ball.uniqueDiffOn).congr
                fun z hz => (iteratedFDerivWithin_of_isOpen 0 isOpen_ball hz).symm
            exact ((hCg _ hxt).continuousAt (isOpen_ball.mem_nhds hxt)).comp_continuousWithinAt
              (continuous_const.sub continuous_id).continuousWithinAt
          obtain ⟨t₀, _, ht₀⟩ := (isCompact_closedBall (0 : Cartesian) a).exists_isMaxOn
            ⟨0, mem_closedBall_self ha.le⟩ hC0
          exact ⟨‖iteratedFDeriv ℝ 0 g (x - t₀)‖, fun t ht => ht₀ ht⟩
        obtain ⟨M, hM⟩ := hBdd
        have hK_int : Integrable (fun t : Cartesian => ‖K t‖ * M) volume :=
          (hKc.norm.integrable_of_hasCompactSupport hKsupp.norm).mul_const M
        refine hK_int.mono' hMeas (Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ closedBall (0 : Cartesian) a
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)
        · have hK0 : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKa hm)
          simp [hK0]
      rw [hTrans, ContinuousMultilinearMap.integral_apply hInt Fin.elim0]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ closedBall (0 : Cartesian) a
      · have hxt : x - t ∈ ball (0 : Cartesian) R := by
          rw [mem_ball_zero_iff]
          exact (norm_sub_le x t).trans_lt (by linarith [mem_ball_zero_iff.mp hx, mem_closedBall_zero_iff.mp ht])
        simp [g_ext, hxt, iteratedFDeriv_zero_apply]
      · have hK0 : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKa hm)
        simp [hK0]
  | succ j ih =>
      intro x₀ hx₀
      let curryL_F := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F
      have hx₀_norm : ‖x₀‖ < R - a := mem_ball_zero_iff.mp hx₀
      have hj_le : j ≤ m := Nat.le_of_succ_le hj
      have hj1_le : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ m := by exact_mod_cast hj
      have hj_lt : ((j : ℕ) : WithTop ℕ∞) < m := by exact_mod_cast (Nat.lt_of_succ_le hj)
      have hCg_j : ContinuousOn (iteratedFDeriv ℝ j g) (ball (0 : Cartesian) R) :=
        (hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj_le) isOpen_ball.uniqueDiffOn).congr
          fun z hz => (iteratedFDerivWithin_of_isOpen j isOpen_ball hz).symm
      have hCg_j1 : ContinuousOn (iteratedFDeriv ℝ (j + 1) g) (ball (0 : Cartesian) R) :=
        (hg.continuousOn_iteratedFDerivWithin hj1_le isOpen_ball.uniqueDiffOn).congr
          fun z hz => (iteratedFDerivWithin_of_isOpen (j + 1) isOpen_ball hz).symm
      ext v
      let e : Cartesian := v 0
      let w : Fin j → Cartesian := Fin.tail v
      let evF : SpatialJet Cartesian F j →L[ℝ] F :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Cartesian) F w
      let evF1 : SpatialJet Cartesian F (j + 1) →L[ℝ] F :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => Cartesian) F v
      let ρ : ℝ := min (1 / 2 : ℝ) ((R - a - ‖x₀‖) / (2 * (‖e‖ + 1)))
      have hρ_pos : 0 < ρ := by
        refine lt_min (by norm_num) (div_pos (sub_pos.mpr hx₀_norm) (by positivity))
      let R_loc : ℝ := ‖x₀‖ + (R - a - ‖x₀‖) / 2 + a
      have hR_loc_lt : R_loc < R := by dsimp [R_loc]; linarith
      have hs_ball : ∀ s ∈ ball (0 : ℝ) ρ, x₀ + s • e ∈ ball (0 : Cartesian) (R - a) := by
        intro s hs
        rw [mem_ball_zero_iff] at hs ⊢
        have hs1 : ‖s‖ * ‖e‖ ≤ (R - a - ‖x₀‖) / 2 := by
          have hs_le : ‖s‖ ≤ (R - a - ‖x₀‖) / (2 * (‖e‖ + 1)) := hs.le.trans (min_le_right _ _)
          calc
            ‖s‖ * ‖e‖ ≤ ((R - a - ‖x₀‖) / (2 * (‖e‖ + 1))) * (‖e‖ + 1) :=
              mul_le_mul hs_le (by linarith) (norm_nonneg e) (by positivity)
            _ = (R - a - ‖x₀‖) / 2 := by field_simp [(by positivity : 0 < ‖e‖ + 1).ne']
        exact (norm_add_le x₀ (s • e)).trans_lt (by rw [norm_smul]; linarith)
      have hst_mem : ∀ s ∈ ball (0 : ℝ) ρ, ∀ t ∈ closedBall (0 : Cartesian) a,
          (x₀ + s • e) - t ∈ closedBall (0 : Cartesian) R_loc := by
        intro s hs t ht
        rw [mem_closedBall_zero_iff]
        have hs1 := mem_ball_zero_iff.mp (hs_ball s hs)
        have ht1 := mem_closedBall_zero_iff.mp ht
        have hs2 : ‖x₀ + s • e‖ ≤ ‖x₀‖ + (R - a - ‖x₀‖) / 2 := by
          have hse : ‖s‖ * ‖e‖ ≤ (R - a - ‖x₀‖) / 2 := by
            have hs_le : ‖s‖ ≤ (R - a - ‖x₀‖) / (2 * (‖e‖ + 1)) :=
              (mem_ball_zero_iff.mp hs).le.trans (min_le_right _ _)
            calc
              ‖s‖ * ‖e‖ ≤ ((R - a - ‖x₀‖) / (2 * (‖e‖ + 1))) * (‖e‖ + 1) :=
                mul_le_mul hs_le (by linarith) (norm_nonneg e) (by positivity)
              _ = (R - a - ‖x₀‖) / 2 := by field_simp [(by positivity : 0 < ‖e‖ + 1).ne']
          exact (norm_add_le _ _).trans (by rw [norm_smul]; linarith)
        exact (norm_sub_le _ _).trans (by dsimp [R_loc]; linarith)
      have hMoll_fd : HasFDerivAt (iteratedFDeriv ℝ j (mollify volume K g_ext))
          (curryL_F (iteratedFDeriv ℝ (j + 1) (mollify volume K g_ext) x₀)) x₀ := by
        have hD : HasFDerivAt (iteratedFDeriv ℝ j (mollify volume K g_ext))
            (fderiv ℝ (iteratedFDeriv ℝ j (mollify volume K g_ext)) x₀) x₀ :=
          (hMollCD.differentiable_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) x₀).hasFDerivAt
        have hS := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ)
          (f := mollify volume K g_ext) (n := j)) x₀
        simp only [Function.comp_apply] at hS
        have hA := congrArg curryL_F hS
        rw [curryL_F.apply_symm_apply] at hA
        rwa [← hA] at hD
      have hLine : HasDerivAt (fun s : ℝ => x₀ + s • e) e 0 := by
        have h1 : HasDerivAt (fun s : ℝ => s • e) ((1 : ℝ) • e) (0 : ℝ) :=
          (hasDerivAt_id' (0 : ℝ)).smul_const e
        rw [one_smul] at h1
        exact h1.const_add x₀
      have hMoll_at0 : HasFDerivAt (fun z => evF (iteratedFDeriv ℝ j (mollify volume K g_ext) z))
          (evF.comp (curryL_F (iteratedFDeriv ℝ (j + 1) (mollify volume K g_ext) x₀)))
          (x₀ + (0 : ℝ) • e) := by
        have hC := evF.hasFDerivAt.comp x₀ hMoll_fd
        rw [zero_smul, add_zero]
        exact hC
      have hLHS : HasDerivAt (fun s : ℝ => (iteratedFDeriv ℝ j (mollify volume K g_ext) (x₀ + s • e)) w)
          ((iteratedFDeriv ℝ (j + 1) (mollify volume K g_ext) x₀) v) 0 := by
        have hC := hMoll_at0.comp_hasDerivAt 0 hLine
        have hVal : (evF.comp (curryL_F (iteratedFDeriv ℝ (j + 1) (mollify volume K g_ext) x₀))) e =
            (iteratedFDeriv ℝ (j + 1) (mollify volume K g_ext) x₀) v := by
          dsimp only [evF, curryL_F, w, e]
          rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
            continuousMultilinearCurryLeftEquiv_apply, Fin.cons_self_tail]
        rwa [hVal] at hC
      let Ff : ℝ → Cartesian → F := fun s t =>
        K t • ((ball (0 : Cartesian) R).indicator (iteratedFDeriv ℝ j g) ((x₀ + s • e) - t) w)
      let F' : ℝ → Cartesian → F := fun s t =>
        K t • ((ball (0 : Cartesian) R).indicator (iteratedFDeriv ℝ (j + 1) g) ((x₀ + s • e) - t) v)
      have hIntInd (j' : ℕ) (hCj' : ContinuousOn (iteratedFDeriv ℝ j' g) (ball (0 : Cartesian) R))
          (s : ℝ) (hs : s ∈ ball (0 : ℝ) ρ) :
          Integrable (fun t : Cartesian =>
            K t • (ball (0 : Cartesian) R).indicator (iteratedFDeriv ℝ j' g) ((x₀ + s • e) - t)) volume := by
        have hMeasInd : AEStronglyMeasurable
            ((ball (0 : Cartesian) R).indicator (iteratedFDeriv ℝ j' g)) volume :=
          (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
            (hCj'.aestronglyMeasurable measurableSet_ball)
        have hSubCont : Homeomorph Cartesian Cartesian :=
          (Homeomorph.neg Cartesian).trans (Homeomorph.addLeft (x₀ + s • e))
        have hMP : MeasurePreserving (fun t : Cartesian => (x₀ + s • e) - t) volume volume := by
          have h1 : (fun t : Cartesian => (x₀ + s • e) - t) = fun t => (x₀ + s • e) + (-t) := by
            ext t; rw [sub_eq_add_neg]
          rw [h1]
          exact (measurePreserving_add_left volume (x₀ + s • e)).comp (Measure.measurePreserving_neg volume)
        have hMeas : AEStronglyMeasurable (fun t : Cartesian =>
            K t • (ball (0 : Cartesian) R).indicator (iteratedFDeriv ℝ j' g) ((x₀ + s • e) - t))
            volume :=
          hKc.aestronglyMeasurable.smul (hMeasInd.comp_measurePreserving hMP)
        obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : Cartesian) R_loc).exists_isMaxOn
          ⟨0, mem_closedBall_self (by dsimp [R_loc]; positivity)⟩
          ((hCj'.mono (closedBall_subset_ball hR_loc_lt)).norm)
        let M : ℝ := ‖iteratedFDeriv ℝ j' g z₀‖
        refine ((hKc.norm.integrable_of_hasCompactSupport hKsupp.norm).mul_const M).mono' hMeas
          (Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ closedBall (0 : Cartesian) a
        · have hzt : (x₀ + s • e) - t ∈ closedBall (0 : Cartesian) R_loc := hst_mem s hs t ht
          have hBall : (x₀ + s • e) - t ∈ ball (0 : Cartesian) R := closedBall_subset_ball hR_loc_lt hzt
          rw [norm_smul, indicator_of_mem hBall]
          exact mul_le_mul_of_nonneg_left (hz₀ hzt) (norm_nonneg _)
        · have hK0 : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKa hm)
          simp [hK0]
      have hIntBase (s : ℝ) (hs : s ∈ ball (0 : ℝ) ρ) :
          Integrable (fun t : Cartesian => K t • iteratedFDeriv ℝ j g ((x₀ + s • e) - t)) volume := by
        have hEq : (fun t : Cartesian => K t • iteratedFDeriv ℝ j g ((x₀ + s • e) - t)) =
            fun t => K t • (ball (0 : Cartesian) R).indicator (iteratedFDeriv ℝ j g)
              ((x₀ + s • e) - t) := by
          ext t
          by_cases ht : t ∈ closedBall (0 : Cartesian) a
          · have hBall : (x₀ + s • e) - t ∈ ball (0 : Cartesian) R :=
              closedBall_subset_ball hR_loc_lt (hst_mem s hs t ht)
            simp [hBall]
          · have hK0 : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKa hm)
            simp [hK0]
        rw [hEq]
        exact hIntInd j hCg_j s hs
      have hEqInt : ∀ s ∈ ball (0 : ℝ) ρ,
          (iteratedFDeriv ℝ j (mollify volume K g_ext) (x₀ + s • e)) w = ∫ t : Cartesian, Ff s t := by
        intro s hs
        rw [ih hj_le (x₀ + s • e) (hs_ball s hs),
          ContinuousMultilinearMap.integral_apply (hIntBase s hs) w]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ closedBall (0 : Cartesian) a
        · have hBall : (x₀ + s • e) - t ∈ ball (0 : Cartesian) R :=
            closedBall_subset_ball hR_loc_lt (hst_mem s hs t ht)
          simp [Ff, hBall]
        · have hK0 : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKa hm)
          simp [Ff, hK0]
      let Vprod : ℝ := ∏ i : Fin (j + 1), ‖v i‖
      obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : Cartesian) R_loc).exists_isMaxOn
        ⟨0, mem_closedBall_self (by dsimp [R_loc]; positivity)⟩
        ((hCg_j1.mono (closedBall_subset_ball hR_loc_lt)).norm)
      let M : ℝ := ‖iteratedFDeriv ℝ (j + 1) g z₀‖
      have hK_int : Integrable (fun t : Cartesian => ‖K t‖) volume :=
        hKc.norm.integrable_of_hasCompactSupport hKsupp.norm
      have hBoundInt : Integrable (fun t : Cartesian => ‖K t‖ * (M * Vprod)) volume :=
        hK_int.mul_const (M * Vprod)
      have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (Ff s) volume := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ_pos] with s hs
        have hEq : Ff s = fun t => evF (K t •
            (ball (0 : Cartesian) R).indicator (iteratedFDeriv ℝ j g) ((x₀ + s • e) - t)) := by
          ext t; simp [Ff, evF]
        rw [hEq]
        exact evF.continuous.comp_aestronglyMeasurable (hIntInd j hCg_j s hs).aestronglyMeasurable
      have hF_int : Integrable (Ff 0) volume := by
        have h0 : Ff 0 = fun t => evF (K t •
            (ball (0 : Cartesian) R).indicator (iteratedFDeriv ℝ j g) ((x₀ + (0 : ℝ) • e) - t)) := by
          ext t; simp [Ff, evF]
        rw [h0]
        exact evF.integrable_comp (hIntInd j hCg_j 0 (mem_ball_self hρ_pos))
      have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
        have h0 : F' 0 = fun t => evF1 (K t •
            (ball (0 : Cartesian) R).indicator (iteratedFDeriv ℝ (j + 1) g) ((x₀ + (0 : ℝ) • e) - t)) := by
          ext t; simp [F', evF1]
        rw [h0]
        exact evF1.continuous.comp_aestronglyMeasurable
          (hIntInd (j + 1) hCg_j1 0 (mem_ball_self hρ_pos)).aestronglyMeasurable
      have hBound : ∀ᵐ t ∂volume, ∀ s ∈ ball (0 : ℝ) ρ, ‖F' s t‖ ≤ ‖K t‖ * (M * Vprod) := by
        refine Eventually.of_forall fun t s hs => ?_
        by_cases ht : t ∈ closedBall (0 : Cartesian) a
        · have hzt : (x₀ + s • e) - t ∈ closedBall (0 : Cartesian) R_loc := hst_mem s hs t ht
          have hBall : (x₀ + s • e) - t ∈ ball (0 : Cartesian) R := closedBall_subset_ball hR_loc_lt hzt
          have hNorm : ‖iteratedFDeriv ℝ (j + 1) g ((x₀ + s • e) - t) v‖ ≤ M * Vprod :=
            ((iteratedFDeriv ℝ (j + 1) g ((x₀ + s • e) - t)).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hz₀ hzt)
                (Finset.prod_nonneg fun _ _ => norm_nonneg _))
          dsimp only [F']
          rw [indicator_of_mem hBall, norm_smul]
          exact mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)
        · have hK0 : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKa hm)
          dsimp only [F']
          rw [hK0, zero_smul, norm_zero]
          exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      have hDeriv : ∀ᵐ t ∂volume, ∀ s ∈ ball (0 : ℝ) ρ,
          HasDerivAt (fun u : ℝ => Ff u t) (F' s t) s := by
        refine Eventually.of_forall fun t s hs => ?_
        by_cases ht : t ∈ closedBall (0 : Cartesian) a
        · have hBall : (x₀ + s • e) - t ∈ ball (0 : Cartesian) R :=
            closedBall_subset_ball hR_loc_lt (hst_mem s hs t ht)
          have hg_at : ContDiffAt ℝ m g ((x₀ + s • e) - t) :=
            hg.contDiffAt (isOpen_ball.mem_nhds hBall)
          have hK_fd : HasFDerivAt (iteratedFDeriv ℝ j g)
              (curryL_F (iteratedFDeriv ℝ (j + 1) g ((x₀ + s • e) - t))) ((x₀ + s • e) - t) := by
            have hD : HasFDerivAt (iteratedFDeriv ℝ j g)
                (fderiv ℝ (iteratedFDeriv ℝ j g) ((x₀ + s • e) - t)) ((x₀ + s • e) - t) :=
              (hg_at.differentiableAt_iteratedFDeriv
                (by exact_mod_cast (Nat.lt_of_succ_le hj))).hasFDerivAt
            have hS := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := g) (n := j))
              ((x₀ + s • e) - t)
            simp only [Function.comp_apply] at hS
            have hA := congrArg curryL_F hS
            rw [curryL_F.apply_symm_apply] at hA
            rwa [← hA] at hD
          have hShift : HasDerivAt (fun u : ℝ => (x₀ + u • e) - t) e s := by
            have h1 : HasDerivAt (fun u : ℝ => u • e) ((1 : ℝ) • e) s :=
              (hasDerivAt_id' s).smul_const e
            rw [one_smul] at h1
            exact (h1.const_add x₀).sub_const t
          have hComp := (evF.hasFDerivAt.comp ((x₀ + s • e) - t) hK_fd).comp_hasDerivAt s hShift
          have hVal : (evF.comp (curryL_F (iteratedFDeriv ℝ (j + 1) g ((x₀ + s • e) - t)))) e =
              iteratedFDeriv ℝ (j + 1) g ((x₀ + s • e) - t) v := by
            dsimp only [evF, curryL_F, w, e]
            rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
              continuousMultilinearCurryLeftEquiv_apply, Fin.cons_self_tail]
          rw [hVal] at hComp
          have hSm := hComp.const_smul (K t)
          have hEv : (fun u : ℝ => Ff u t) =ᶠ[𝓝 s]
              fun u => K t • ((iteratedFDeriv ℝ j g ((x₀ + u • e) - t)) w) := by
            filter_upwards [isOpen_ball.mem_nhds hs] with u hu
            have hBu : (x₀ + u • e) - t ∈ ball (0 : Cartesian) R :=
              closedBall_subset_ball hR_loc_lt (hst_mem u hu t ht)
            simp [Ff, hBu]
          have hDeriv' := hSm.congr_of_eventuallyEq hEv
          simpa only [F', indicator_of_mem hBall] using hDeriv'
        · have hK0 : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKa hm)
          have hConst : (fun u : ℝ => Ff u t) = fun _ => 0 := by ext u; simp [Ff, hK0]
          rw [hConst]
          simpa only [F', hK0, zero_smul] using hasDerivAt_const s (0 : F)
      have hRHS : HasDerivAt (fun s : ℝ => ∫ t : Cartesian, Ff s t) (∫ t : Cartesian, F' 0 t) 0 :=
        (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (Metric.ball_mem_nhds (0 : ℝ) hρ_pos) hF_meas hF_int hF'_meas
          hBound hBoundInt hDeriv).2
      have hEvLHS : (fun s : ℝ => (iteratedFDeriv ℝ j (mollify volume K g_ext) (x₀ + s • e)) w) =ᶠ[𝓝 0]
          fun s : ℝ => ∫ t : Cartesian, Ff s t := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_pos)] with s hs
        exact hEqInt s hs
      have hLHS' := hLHS.congr_of_eventuallyEq hEvLHS.symm
      have hUniq := hLHS'.unique hRHS
      have hIntOut1 : Integrable (fun t : Cartesian => K t • iteratedFDeriv ℝ (j + 1) g (x₀ - t)) volume := by
        have hEq : (fun t : Cartesian => K t • iteratedFDeriv ℝ (j + 1) g (x₀ - t)) =
            fun t => K t • (ball (0 : Cartesian) R).indicator (iteratedFDeriv ℝ (j + 1) g)
              ((x₀ + (0 : ℝ) • e) - t) := by
          funext t
          by_cases ht : t ∈ closedBall (0 : Cartesian) a
          · have hBall : x₀ - t ∈ ball (0 : Cartesian) R := by
              simpa only [zero_smul, add_zero] using
                closedBall_subset_ball hR_loc_lt (hst_mem 0 (mem_ball_self hρ_pos) t ht)
            rw [zero_smul, add_zero, indicator_of_mem hBall]
          · have hK0 : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKa hm)
            simp [hK0]
        rw [hEq]
        exact hIntInd (j + 1) hCg_j1 0 (mem_ball_self hρ_pos)
      rw [hUniq, ContinuousMultilinearMap.integral_apply hIntOut1 v]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ closedBall (0 : Cartesian) a
      · have hBall : x₀ - t ∈ ball (0 : Cartesian) R := by
          simpa only [zero_smul, add_zero] using
            closedBall_subset_ball hR_loc_lt (hst_mem 0 (mem_ball_self hρ_pos) t ht)
        dsimp only [F']
        rw [zero_smul, add_zero, indicator_of_mem hBall]
        rfl
      · have hK0 : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKa hm)
        simp [F', hK0]

private theorem mollify_holderData {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : Cartesian → F} {R R_max ε : ℝ} (hRmax_pos : 0 < R_max)
    (hRmax : R_max < R) (hε : 0 < ε) (hε_bd : ε ≤ (R - R_max) / 4)
    {m : ℕ} {β B : ℝ} (_hβ₀ : 0 ≤ β) (_hβ₁ : β ≤ 1)
    (hHold : HolderData (ball (0 : Cartesian) R) g m β B) :
    HolderData (ball (0 : Cartesian) R_max)
      (mollify volume (scaledBump ε) ((ball (0 : Cartesian) R).indicator g)) m β B := by
  have hR_pos : 0 < R := hRmax_pos.trans hRmax
  have hεR : ε < R := by linarith
  have hRmax_sub : R_max < R - ε := by linarith
  have hg_int : Integrable ((ball (0 : Cartesian) R).indicator g) volume :=
    integrable_indicator_ball_of_holderData hHold
  let g_ε := mollify volume (scaledBump ε) ((ball (0 : Cartesian) R).indicator g)
  have hg_ε_cd : ContDiff ℝ ∞ g_ε :=
    contDiff_mollify volume (scaledBump_contDiff ε) (scaledBump_hasCompactSupport hε)
      hg_int.locallyIntegrable
  obtain ⟨J, M, H, hBd, hSum⟩ := hHold
  have hAgree : ∀ {j : ℕ}, j ≤ m → ∀ z ∈ ball (0 : Cartesian) R, iteratedFDeriv ℝ j g z = J.jet j z := by
    intro j hj z hz
    rw [← iteratedFDerivWithin_of_isOpen j isOpen_ball hz]
    exact (J.agree j hj hz).symm
  have hPatch : ∀ j ≤ m, ∀ x ∈ closedBall (0 : Cartesian) R_max,
      iteratedFDeriv ℝ j g_ε x = ∫ t : Cartesian, scaledBump ε t • J.jet j (x - t) := by
    intro j hj x hx
    have hx_sub : x ∈ ball (0 : Cartesian) (R - ε) :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hRmax_sub)
    rw [iteratedFDeriv_mollify_patch_eq hε hεR (scaledBump_contDiff ε)
      (scaledBump_hasCompactSupport hε) (scaledBump_tsupport hε) J.contDiffOn hg_int j hj x hx_sub]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ closedBall (0 : Cartesian) ε
    · have hxt : x - t ∈ ball (0 : Cartesian) R := by
        rw [mem_ball_zero_iff]
        exact (norm_sub_le x t).trans_lt (by linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp ht])
      dsimp only
      rw [hAgree hj (x - t) hxt]
    · have hK0 : scaledBump ε t = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport hε hm)
      simp [hK0]
  have hK_int : Integrable (scaledBump ε) volume :=
    (scaledBump_contDiff ε).continuous.integrable_of_hasCompactSupport (scaledBump_hasCompactSupport hε)
  refine ⟨jetsBall g_ε m R_max hg_ε_cd, M, H, ⟨hBd.M_nonneg, hBd.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro j hj x hx
    rw [closure_ball 0 hRmax_pos.ne'] at hx
    change ‖iteratedFDeriv ℝ j g_ε x‖ ≤ M j
    rw [hPatch j hj x hx]
    have hInt : Integrable (fun t : Cartesian => scaledBump ε t • J.jet j (x - t)) volume := by
      have hC : ContinuousOn (fun t => J.jet j (x - t)) (closedBall (0 : Cartesian) ε) := by
        refine (J.continuous j hj).comp (continuous_const.sub continuous_id).continuousOn fun t ht => ?_
        exact subset_closure (mem_ball_zero_iff.mpr ((norm_sub_le x t).trans_lt
          (by linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp ht])))
      have hEq : (fun t : Cartesian => scaledBump ε t • J.jet j (x - t)) =
          (closedBall (0 : Cartesian) ε).indicator (fun t => scaledBump ε t • J.jet j (x - t)) := by
        ext t
        by_cases ht : t ∈ closedBall (0 : Cartesian) ε
        · simp [ht]
        · have hK0 : scaledBump ε t = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport hε hm)
          simp [ht, hK0]
      have hMeas : AEStronglyMeasurable (fun t : Cartesian => scaledBump ε t • J.jet j (x - t)) volume := by
        rw [hEq]
        exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
          (((Continuous.continuousOn (scaledBump_contDiff ε).continuous).smul hC).aestronglyMeasurable
            measurableSet_closedBall)
      refine (hK_int.mul_const (M j)).mono' hMeas (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ closedBall (0 : Cartesian) ε
      · rw [norm_smul, Real.norm_of_nonneg (scaledBump_nonneg hε t)]
        have hxt_cl : x - t ∈ closure (ball (0 : Cartesian) R) :=
          subset_closure (mem_ball_zero_iff.mpr ((norm_sub_le x t).trans_lt
            (by linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp ht])))
        exact mul_le_mul_of_nonneg_left (hBd.jet_le j hj (x - t) hxt_cl) (scaledBump_nonneg hε t)
      · have hK0 : scaledBump ε t = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport hε hm)
        simp [hK0]
    calc
      ‖∫ t : Cartesian, scaledBump ε t • J.jet j (x - t)‖
        ≤ ∫ t : Cartesian, ‖scaledBump ε t • J.jet j (x - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : Cartesian, scaledBump ε t * M j := by
          refine integral_mono hInt.norm (hK_int.mul_const (M j)) fun t => ?_
          by_cases ht : t ∈ closedBall (0 : Cartesian) ε
          · rw [norm_smul, Real.norm_of_nonneg (scaledBump_nonneg hε t)]
            have hxt_cl : x - t ∈ closure (ball (0 : Cartesian) R) :=
              subset_closure (mem_ball_zero_iff.mpr ((norm_sub_le x t).trans_lt
                (by linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp ht])))
            exact mul_le_mul_of_nonneg_left (hBd.jet_le j hj (x - t) hxt_cl) (scaledBump_nonneg hε t)
          · have hK0 : scaledBump ε t = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport hε hm)
            simp [hK0]
      _ = M j := by rw [integral_mul_const, scaledBump_integral hε, one_mul]
  · intro x hx y hy hxy
    rw [closure_ball 0 hRmax_pos.ne'] at hx hy
    change ‖iteratedFDeriv ℝ m g_ε x - iteratedFDeriv ℝ m g_ε y‖ ≤ H * dist x y ^ β
    rw [hPatch m le_rfl x hx, hPatch m le_rfl y hy]
    have hIntJet (z : Cartesian) (hz : z ∈ closedBall (0 : Cartesian) R_max) :
        Integrable (fun t : Cartesian => scaledBump ε t • J.jet m (z - t)) volume := by
      have hC : ContinuousOn (fun t => J.jet m (z - t)) (closedBall (0 : Cartesian) ε) :=
        (J.continuous m le_rfl).comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
          subset_closure (mem_ball_zero_iff.mpr ((norm_sub_le z t).trans_lt
            (by linarith [mem_closedBall_zero_iff.mp hz, mem_closedBall_zero_iff.mp ht])))
      have hEq : (fun t : Cartesian => scaledBump ε t • J.jet m (z - t)) =
          (closedBall (0 : Cartesian) ε).indicator (fun t => scaledBump ε t • J.jet m (z - t)) := by
        ext t
        by_cases ht : t ∈ closedBall (0 : Cartesian) ε
        · simp [ht]
        · have hK0 : scaledBump ε t = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport hε hm)
          simp [ht, hK0]
      have hMeas : AEStronglyMeasurable (fun t : Cartesian => scaledBump ε t • J.jet m (z - t)) volume := by
        rw [hEq]
        exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
          (((Continuous.continuousOn (scaledBump_contDiff ε).continuous).smul hC).aestronglyMeasurable
            measurableSet_closedBall)
      refine (hK_int.mul_const (M m)).mono' hMeas (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ closedBall (0 : Cartesian) ε
      · rw [norm_smul, Real.norm_of_nonneg (scaledBump_nonneg hε t)]
        have hzt_cl : z - t ∈ closure (ball (0 : Cartesian) R) :=
          subset_closure (mem_ball_zero_iff.mpr ((norm_sub_le z t).trans_lt
            (by linarith [mem_closedBall_zero_iff.mp hz, mem_closedBall_zero_iff.mp ht])))
        exact mul_le_mul_of_nonneg_left (hBd.jet_le m le_rfl (z - t) hzt_cl) (scaledBump_nonneg hε t)
      · have hK0 : scaledBump ε t = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport hε hm)
        simp [hK0]
    have hIx := hIntJet x hx
    have hIy := hIntJet y hy
    rw [← integral_sub hIx hIy]
    calc
      ‖∫ t : Cartesian, scaledBump ε t • J.jet m (x - t) - scaledBump ε t • J.jet m (y - t)‖
        ≤ ∫ t : Cartesian, ‖scaledBump ε t • J.jet m (x - t) - scaledBump ε t • J.jet m (y - t)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : Cartesian, scaledBump ε t * (H * dist x y ^ β) := by
          refine integral_mono (hIx.sub hIy).norm (hK_int.mul_const _) fun t => ?_
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (scaledBump_nonneg hε t)]
          by_cases ht : t ∈ closedBall (0 : Cartesian) ε
          · have hxt_cl : x - t ∈ closure (ball (0 : Cartesian) R) :=
              subset_closure (mem_ball_zero_iff.mpr ((norm_sub_le x t).trans_lt
                (by linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp ht])))
            have hyt_cl : y - t ∈ closure (ball (0 : Cartesian) R) :=
              subset_closure (mem_ball_zero_iff.mpr ((norm_sub_le y t).trans_lt
                (by linarith [mem_closedBall_zero_iff.mp hy, mem_closedBall_zero_iff.mp ht])))
            have hne : x - t ≠ y - t := fun hEq => hxy (by
              calc x = (x - t) + t := by abel
                _ = (y - t) + t := by rw [hEq]
                _ = y := by abel)
            have hInc := hBd.increment_le (x - t) hxt_cl (y - t) hyt_cl hne
            have hDist : dist (x - t) (y - t) = dist x y := by
              rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
            rw [hDist] at hInc
            exact mul_le_mul_of_nonneg_left hInc (scaledBump_nonneg hε t)
          · have hK0 : scaledBump ε t = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport hε hm)
            simp [hK0]
      _ = H * dist x y ^ β := by rw [integral_mul_const, scaledBump_integral hε, one_mul]

private theorem mollify_forceBound {f : Cartesian → Cartesian} {R R_max ε β Bf : ℝ}
    (hRmax_pos : 0 < R_max) (hRmax : R_max < R) (hε : 0 < ε) (hε_bd : ε ≤ (R - R_max) / 4)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (k : ℕ)
    (hFB : ForceBound (ball (0 : Cartesian) R) β f Bf k) :
    ForceBound (ball (0 : Cartesian) R_max) β
      (mollify volume (scaledBump ε) ((ball (0 : Cartesian) R).indicator f)) Bf k := by
  cases k with
  | zero =>
      have hf_int : Integrable ((ball (0 : Cartesian) R).indicator f) volume :=
        integrable_indicator_ball_of_forceBound 0 hFB
      have hf_cd : ContDiff ℝ ∞
          (mollify volume (scaledBump ε) ((ball (0 : Cartesian) R).indicator f)) :=
        contDiff_mollify volume (scaledBump_contDiff ε) (scaledBump_hasCompactSupport hε)
          hf_int.locallyIntegrable
      have hBf : 0 ≤ Bf := hFB.1
      refine ⟨hBf, hf_cd.continuous.aestronglyMeasurable, Eventually.of_forall fun x => ?_⟩
      have hK_int : Integrable (scaledBump ε) volume :=
        (scaledBump_contDiff ε).continuous.integrable_of_hasCompactSupport
          (scaledBump_hasCompactSupport hε)
      have hTrans : mollify volume (scaledBump ε) ((ball (0 : Cartesian) R).indicator f) x =
          ∫ t : Cartesian, scaledBump ε t • (ball (0 : Cartesian) R).indicator f (x - t) := by
        dsimp only [mollify]
        simpa only [sub_sub_cancel] using
          (integral_sub_left_eq_self
            (fun y : Cartesian => scaledBump ε (x - y) • (ball (0 : Cartesian) R).indicator f y)
            volume x).symm
      have hAe : ∀ᵐ t ∂volume, ‖scaledBump ε t • (ball (0 : Cartesian) R).indicator f (x - t)‖ ≤
          scaledBump ε t * Bf := by
        have hAeInd : ∀ᵐ y ∂volume, ‖(ball (0 : Cartesian) R).indicator f y‖ ≤ Bf := by
          have h1 := ae_iff.mp hFB.2.2
          rw [Measure.restrict_apply' measurableSet_ball] at h1
          rw [ae_iff]
          have hSub : {y : Cartesian | ¬ ‖(ball (0 : Cartesian) R).indicator f y‖ ≤ Bf} ⊆
              {y : Cartesian | ¬ ‖f y‖ ≤ Bf} ∩ ball (0 : Cartesian) R := by
            intro y hy
            by_cases hyb : y ∈ ball (0 : Cartesian) R
            · change ¬ ‖(ball (0 : Cartesian) R).indicator f y‖ ≤ Bf at hy
              rw [indicator_of_mem hyb] at hy
              exact ⟨hy, hyb⟩
            · exfalso; apply hy
              rw [indicator_of_notMem hyb, norm_zero]
              exact hBf
          exact measure_mono_null hSub h1
        have hMP : MeasurePreserving (fun t : Cartesian => x - t) volume volume := by
          have h1 : (fun t : Cartesian => x - t) = fun t => x + (-t) := by ext t; rw [sub_eq_add_neg]
          rw [h1]
          exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
        filter_upwards [hMP.quasiMeasurePreserving.ae hAeInd] with t ht
        rw [norm_smul, Real.norm_of_nonneg (scaledBump_nonneg hε t)]
        exact mul_le_mul_of_nonneg_left ht (scaledBump_nonneg hε t)
      have hInt : Integrable (fun t : Cartesian =>
          scaledBump ε t • (ball (0 : Cartesian) R).indicator f (x - t)) volume := by
        have hMP : MeasurePreserving (fun t : Cartesian => x - t) volume volume := by
          have h1 : (fun t : Cartesian => x - t) = fun t => x + (-t) := by ext t; rw [sub_eq_add_neg]
          rw [h1]
          exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
        have hMeas := (scaledBump_contDiff ε).continuous.aestronglyMeasurable.smul
          (hf_int.aestronglyMeasurable.comp_measurePreserving hMP)
        exact (hK_int.mul_const Bf).mono' hMeas hAe
      rw [hTrans]
      calc
        ‖∫ t : Cartesian, scaledBump ε t • (ball (0 : Cartesian) R).indicator f (x - t)‖
          ≤ ∫ t : Cartesian, ‖scaledBump ε t • (ball (0 : Cartesian) R).indicator f (x - t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : Cartesian, scaledBump ε t * Bf :=
            integral_mono_ae hInt.norm (hK_int.mul_const Bf) hAe
        _ = Bf := by rw [integral_mul_const, scaledBump_integral hε, one_mul]
  | succ _m =>
      exact mollify_holderData hRmax_pos hRmax hε hε_bd hβ₀ hβ₁ hFB

private theorem mollify_little_cauchy {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : Cartesian → F} {R R_max β B : ℝ}
    (hRmax_pos : 0 < R_max) (hRmax : R_max < R) (hβ₀ : 0 < β) (_hβ₁ : β < 1)
    {m : ℕ} (hHold : HolderData (ball (0 : Cartesian) R) g m β B)
    (hLit : LittleData (ball (0 : Cartesian) R) g m β)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_bd : ∀ n, ε n ≤ (R - R_max) / 4)
    (hε_lim : Tendsto ε atTop (nhds 0)) :
    ∀ δ₀ > 0, ∃ N : ℕ, ∀ n₁ ≥ N, ∀ n₂ ≥ N,
      HolderData (ball (0 : Cartesian) R_max)
        (fun x => mollify volume (scaledBump (ε n₁)) ((ball (0 : Cartesian) R).indicator g) x -
          mollify volume (scaledBump (ε n₂)) ((ball (0 : Cartesian) R).indicator g) x)
        m β δ₀ := by
  have hR_pos : 0 < R := hRmax_pos.trans hRmax
  have hg_int : Integrable ((ball (0 : Cartesian) R).indicator g) volume :=
    integrable_indicator_ball_of_holderData hHold
  obtain ⟨J, hLitJ⟩ := hLit
  have hAgree : ∀ {j : ℕ}, j ≤ m → ∀ z ∈ ball (0 : Cartesian) R, iteratedFDeriv ℝ j g z = J.jet j z := by
    intro j hj z hz
    rw [← iteratedFDerivWithin_of_isOpen j isOpen_ball hz]
    exact (J.agree j hj hz).symm
  have hPatch : ∀ (n : ℕ) (j : ℕ), j ≤ m → ∀ x ∈ closedBall (0 : Cartesian) R_max,
      iteratedFDeriv ℝ j (mollify volume (scaledBump (ε n)) ((ball (0 : Cartesian) R).indicator g)) x =
        ∫ t : Cartesian, scaledBump (ε n) t • J.jet j (x - t) := by
    intro n j hj x hx
    have hεnR : ε n < R := by linarith [hε_bd n]
    have hx_sub : x ∈ ball (0 : Cartesian) (R - ε n) :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith [hε_bd n]))
    rw [iteratedFDeriv_mollify_patch_eq (hε_pos n) hεnR (scaledBump_contDiff (ε n))
      (scaledBump_hasCompactSupport (hε_pos n)) (scaledBump_tsupport (hε_pos n)) J.contDiffOn
      hg_int j hj x hx_sub]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ closedBall (0 : Cartesian) (ε n)
    · have hxt : x - t ∈ ball (0 : Cartesian) R := by
        rw [mem_ball_zero_iff]
        exact (norm_sub_le x t).trans_lt (by linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp ht, hε_bd n])
      dsimp only
      rw [hAgree hj (x - t) hxt]
    · have hK0 : scaledBump (ε n) t = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport (hε_pos n) hm)
      simp [hK0]
  have hUnif : ∀ (j : ℕ) (hj : j ≤ m) (η₀ : ℝ) (_hη₀ : 0 < η₀),
      ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ closedBall (0 : Cartesian) R_max,
        ‖iteratedFDeriv ℝ j (mollify volume (scaledBump (ε n)) ((ball (0 : Cartesian) R).indicator g)) x -
          J.jet j x‖ ≤ η₀ := by
    intro j hj η₀ hη₀
    have hUC : UniformContinuousOn (J.jet j) (closedBall (0 : Cartesian) R) := by
      have hContCl : ContinuousOn (J.jet j) (closedBall (0 : Cartesian) R) := by
        rw [← closure_ball 0 hR_pos.ne']
        exact J.continuous j hj
      exact (isCompact_closedBall (0 : Cartesian) R).uniformContinuousOn_of_continuous hContCl
    rw [Metric.uniformContinuousOn_iff] at hUC
    obtain ⟨δ, hδ_pos, hδ⟩ := hUC η₀ hη₀
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_lim) δ hδ_pos
    refine ⟨N, fun n hn x hx => ?_⟩
    have hεn_lt : ε n < δ := by
      have hD := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hD
    rw [hPatch n j hj x hx]
    have hK_int : Integrable (scaledBump (ε n)) volume :=
      (scaledBump_contDiff (ε n)).continuous.integrable_of_hasCompactSupport
        (scaledBump_hasCompactSupport (hε_pos n))
    have h1 : J.jet j x = ∫ t : Cartesian, scaledBump (ε n) t • J.jet j x := by
      rw [integral_smul_const, scaledBump_integral (hε_pos n), one_smul]
    have hIntA : Integrable (fun t : Cartesian => scaledBump (ε n) t • J.jet j (x - t)) volume := by
      have hC : ContinuousOn (fun t => J.jet j (x - t)) (closedBall (0 : Cartesian) (ε n)) :=
        (J.continuous j hj).comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
          subset_closure (mem_ball_zero_iff.mpr ((norm_sub_le x t).trans_lt
            (by linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp ht, hε_bd n])))
      have hEq : (fun t : Cartesian => scaledBump (ε n) t • J.jet j (x - t)) =
          (closedBall (0 : Cartesian) (ε n)).indicator (fun t => scaledBump (ε n) t • J.jet j (x - t)) := by
        ext t
        by_cases ht : t ∈ closedBall (0 : Cartesian) (ε n)
        · simp [ht]
        · have hK0 : scaledBump (ε n) t = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport (hε_pos n) hm)
          simp [ht, hK0]
      have hMeas : AEStronglyMeasurable (fun t : Cartesian => scaledBump (ε n) t • J.jet j (x - t)) volume := by
        rw [hEq]
        exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
          (((Continuous.continuousOn (scaledBump_contDiff (ε n)).continuous).smul hC).aestronglyMeasurable
            measurableSet_closedBall)
      have hNormCl : ContinuousOn (fun t : Cartesian => ‖J.jet j t‖) (closedBall (0 : Cartesian) R) := by
        rw [← closure_ball 0 hR_pos.ne']
        exact (J.continuous j hj).norm
      obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : Cartesian) R).exists_isMaxOn
        ⟨0, mem_closedBall_self hR_pos.le⟩ hNormCl
      refine (hK_int.mul_const ‖J.jet j z₀‖).mono' hMeas (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ closedBall (0 : Cartesian) (ε n)
      · rw [norm_smul, Real.norm_of_nonneg (scaledBump_nonneg (hε_pos n) t)]
        have hxt_cl : x - t ∈ closedBall (0 : Cartesian) R := by
          rw [mem_closedBall_zero_iff]
          exact (norm_sub_le x t).trans (by linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp ht, hε_bd n])
        exact mul_le_mul_of_nonneg_left (hz₀ hxt_cl) (scaledBump_nonneg (hε_pos n) t)
      · have hK0 : scaledBump (ε n) t = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport (hε_pos n) hm)
        simp [hK0]
    have hIntB : Integrable (fun t : Cartesian => scaledBump (ε n) t • J.jet j x) volume :=
      hK_int.smul_const _
    conv_lhs => rw [h1, ← integral_sub hIntA hIntB]
    calc
      ‖∫ t : Cartesian, scaledBump (ε n) t • J.jet j (x - t) - scaledBump (ε n) t • J.jet j x‖
        ≤ ∫ t : Cartesian, ‖scaledBump (ε n) t • J.jet j (x - t) - scaledBump (ε n) t • J.jet j x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : Cartesian, scaledBump (ε n) t * η₀ := by
          refine integral_mono (hIntA.sub hIntB).norm (hK_int.mul_const η₀) fun t => ?_
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (scaledBump_nonneg (hε_pos n) t)]
          by_cases ht : t ∈ closedBall (0 : Cartesian) (ε n)
          · have hxt_cl : x - t ∈ closedBall (0 : Cartesian) R := by
              rw [mem_closedBall_zero_iff]
              exact (norm_sub_le x t).trans (by linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp ht, hε_bd n])
            have hx_cl : x ∈ closedBall (0 : Cartesian) R :=
              closedBall_subset_closedBall hRmax.le hx
            have hDist : dist (x - t) x < δ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact (mem_closedBall_zero_iff.mp ht).trans_lt hεn_lt
            have hLe := hδ (x - t) hxt_cl x hx_cl hDist
            rw [dist_eq_norm] at hLe
            exact mul_le_mul_of_nonneg_left hLe.le (scaledBump_nonneg (hε_pos n) t)
          · have hK0 : scaledBump (ε n) t = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport (hε_pos n) hm)
            simp [hK0]
      _ = η₀ := by rw [integral_mul_const, scaledBump_integral (hε_pos n), one_mul]
  intro δ₀ hδ₀
  let η₁ : ℝ := δ₀ / (2 * (m + 1 : ℕ) + 1)
  have hη₁_pos : 0 < η₁ := div_pos hδ₀ (by positivity)
  have hUnifAll : ∃ N₀ : ℕ, ∀ j ≤ m, ∀ n ≥ N₀, ∀ x ∈ closedBall (0 : Cartesian) R_max,
      ‖iteratedFDeriv ℝ j (mollify volume (scaledBump (ε n)) ((ball (0 : Cartesian) R).indicator g)) x -
        J.jet j x‖ ≤ η₁ := by
    have hEx : ∀ j : Fin (m + 1), ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ closedBall (0 : Cartesian) R_max,
        ‖iteratedFDeriv ℝ j.1 (mollify volume (scaledBump (ε n)) ((ball (0 : Cartesian) R).indicator g)) x -
          J.jet j.1 x‖ ≤ η₁ := fun j => hUnif j.1 (Nat.le_of_lt_succ j.isLt) η₁ hη₁_pos
    choose Nf hNf using hEx
    refine ⟨Finset.univ.sup Nf, fun j hj n hn x hx => ?_⟩
    exact hNf ⟨j, Nat.lt_succ_iff.mpr hj⟩ n
      ((Finset.le_sup (f := Nf) (Finset.mem_univ ⟨j, Nat.lt_succ_iff.mpr hj⟩)).trans hn) x hx
  obtain ⟨γ, hγ_pos, hγ⟩ := hLitJ (η₁ / 2) (by positivity)
  let η₂ : ℝ := (η₁ / 4) * γ ^ β
  have hη₂_pos : 0 < η₂ := mul_pos (by positivity) (Real.rpow_pos_of_pos hγ_pos β)
  obtain ⟨N₀, hN₀⟩ := hUnifAll
  obtain ⟨N₁, hN₁⟩ := hUnif m le_rfl η₂ hη₂_pos
  refine ⟨max N₀ N₁, fun n₁ hn₁ n₂ hn₂ => ?_⟩
  let g₁ := mollify volume (scaledBump (ε n₁)) ((ball (0 : Cartesian) R).indicator g)
  let g₂ := mollify volume (scaledBump (ε n₂)) ((ball (0 : Cartesian) R).indicator g)
  have hg₁_cd : ContDiff ℝ ∞ g₁ :=
    contDiff_mollify volume (scaledBump_contDiff (ε n₁)) (scaledBump_hasCompactSupport (hε_pos n₁))
      hg_int.locallyIntegrable
  have hg₂_cd : ContDiff ℝ ∞ g₂ :=
    contDiff_mollify volume (scaledBump_contDiff (ε n₂)) (scaledBump_hasCompactSupport (hε_pos n₂))
      hg_int.locallyIntegrable
  have hDiff_cd : ContDiff ℝ ∞ (fun x => g₁ x - g₂ x) := hg₁_cd.sub hg₂_cd
  refine ⟨jetsBall (fun x => g₁ x - g₂ x) m R_max hDiff_cd, fun _ => 2 * η₁, η₁,
    ⟨fun _ _ => by positivity, hη₁_pos.le, ?_, ?_⟩, ?_⟩
  · intro j hj x hx
    rw [closure_ball 0 hRmax_pos.ne'] at hx
    change ‖iteratedFDeriv ℝ j (fun x => g₁ x - g₂ x) x‖ ≤ 2 * η₁
    have hSub : iteratedFDeriv ℝ j (fun x => g₁ x - g₂ x) x =
        iteratedFDeriv ℝ j g₁ x - iteratedFDeriv ℝ j g₂ x :=
      congrFun (iteratedFDeriv_sub (hg₁_cd.of_le (by simp)) (hg₂_cd.of_le (by simp))) x
    rw [hSub]
    have h1 := hN₀ j hj n₁ ((le_max_left N₀ N₁).trans hn₁) x hx
    have h2 := hN₀ j hj n₂ ((le_max_left N₀ N₁).trans hn₂) x hx
    calc
      ‖iteratedFDeriv ℝ j g₁ x - iteratedFDeriv ℝ j g₂ x‖
        = ‖(iteratedFDeriv ℝ j g₁ x - J.jet j x) - (iteratedFDeriv ℝ j g₂ x - J.jet j x)‖ := by
          congr 1; abel
      _ ≤ ‖iteratedFDeriv ℝ j g₁ x - J.jet j x‖ + ‖iteratedFDeriv ℝ j g₂ x - J.jet j x‖ :=
          norm_sub_le _ _
      _ ≤ η₁ + η₁ := add_le_add h1 h2
      _ = 2 * η₁ := by ring
  · intro x hx y hy _hxy
    rw [closure_ball 0 hRmax_pos.ne'] at hx hy
    change ‖iteratedFDeriv ℝ m (fun x => g₁ x - g₂ x) x -
      iteratedFDeriv ℝ m (fun x => g₁ x - g₂ x) y‖ ≤ η₁ * dist x y ^ β
    have hSubZ (z : Cartesian) : iteratedFDeriv ℝ m (fun x => g₁ x - g₂ x) z =
        iteratedFDeriv ℝ m g₁ z - iteratedFDeriv ℝ m g₂ z :=
      congrFun (iteratedFDeriv_sub (hg₁_cd.of_le (by simp)) (hg₂_cd.of_le (by simp))) z
    rw [hSubZ x, hSubZ y]
    by_cases hDist : dist x y < γ
    · have hInc (n : ℕ) : ‖iteratedFDeriv ℝ m (mollify volume (scaledBump (ε n)) ((ball (0 : Cartesian) R).indicator g)) x -
          iteratedFDeriv ℝ m (mollify volume (scaledBump (ε n)) ((ball (0 : Cartesian) R).indicator g)) y‖ ≤
          (η₁ / 2) * dist x y ^ β := by
        rw [hPatch n m le_rfl x hx, hPatch n m le_rfl y hy]
        have hK_int : Integrable (scaledBump (ε n)) volume :=
          (scaledBump_contDiff (ε n)).continuous.integrable_of_hasCompactSupport
            (scaledBump_hasCompactSupport (hε_pos n))
        have hIntJ (z : Cartesian) (hz : z ∈ closedBall (0 : Cartesian) R_max) :
            Integrable (fun t : Cartesian => scaledBump (ε n) t • J.jet m (z - t)) volume := by
          have hC : ContinuousOn (fun t => J.jet m (z - t)) (closedBall (0 : Cartesian) (ε n)) :=
            (J.continuous m le_rfl).comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
              subset_closure (mem_ball_zero_iff.mpr ((norm_sub_le z t).trans_lt
                (by linarith [mem_closedBall_zero_iff.mp hz, mem_closedBall_zero_iff.mp ht, hε_bd n])))
          have hEq : (fun t : Cartesian => scaledBump (ε n) t • J.jet m (z - t)) =
              (closedBall (0 : Cartesian) (ε n)).indicator (fun t => scaledBump (ε n) t • J.jet m (z - t)) := by
            ext t
            by_cases ht : t ∈ closedBall (0 : Cartesian) (ε n)
            · simp [ht]
            · have hK0 : scaledBump (ε n) t = 0 :=
                image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport (hε_pos n) hm)
              simp [ht, hK0]
          have hMeas : AEStronglyMeasurable (fun t : Cartesian => scaledBump (ε n) t • J.jet m (z - t)) volume := by
            rw [hEq]
            exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
              (((Continuous.continuousOn (scaledBump_contDiff (ε n)).continuous).smul hC).aestronglyMeasurable
                measurableSet_closedBall)
          have hNormCl : ContinuousOn (fun t : Cartesian => ‖J.jet m t‖) (closedBall (0 : Cartesian) R) := by
            rw [← closure_ball 0 hR_pos.ne']
            exact (J.continuous m le_rfl).norm
          obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : Cartesian) R).exists_isMaxOn
            ⟨0, mem_closedBall_self hR_pos.le⟩ hNormCl
          refine (hK_int.mul_const ‖J.jet m z₀‖).mono' hMeas (Eventually.of_forall fun t => ?_)
          by_cases ht : t ∈ closedBall (0 : Cartesian) (ε n)
          · rw [norm_smul, Real.norm_of_nonneg (scaledBump_nonneg (hε_pos n) t)]
            have hzt_cl : z - t ∈ closedBall (0 : Cartesian) R := by
              rw [mem_closedBall_zero_iff]
              exact (norm_sub_le z t).trans (by linarith [mem_closedBall_zero_iff.mp hz, mem_closedBall_zero_iff.mp ht, hε_bd n])
            exact mul_le_mul_of_nonneg_left (hz₀ hzt_cl) (scaledBump_nonneg (hε_pos n) t)
          · have hK0 : scaledBump (ε n) t = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport (hε_pos n) hm)
            simp [hK0]
        have hIx := hIntJ x hx
        have hIy := hIntJ y hy
        rw [← integral_sub hIx hIy]
        calc
          ‖∫ t : Cartesian, scaledBump (ε n) t • J.jet m (x - t) - scaledBump (ε n) t • J.jet m (y - t)‖
            ≤ ∫ t : Cartesian, ‖scaledBump (ε n) t • J.jet m (x - t) - scaledBump (ε n) t • J.jet m (y - t)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t : Cartesian, scaledBump (ε n) t * ((η₁ / 2) * dist x y ^ β) := by
              refine integral_mono (hIx.sub hIy).norm (hK_int.mul_const _) fun t => ?_
              rw [← smul_sub, norm_smul, Real.norm_of_nonneg (scaledBump_nonneg (hε_pos n) t)]
              by_cases ht : t ∈ closedBall (0 : Cartesian) (ε n)
              · have hxt_cl : x - t ∈ closure (ball (0 : Cartesian) R) :=
                  subset_closure (mem_ball_zero_iff.mpr ((norm_sub_le x t).trans_lt
                    (by linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp ht, hε_bd n])))
                have hyt_cl : y - t ∈ closure (ball (0 : Cartesian) R) :=
                  subset_closure (mem_ball_zero_iff.mpr ((norm_sub_le y t).trans_lt
                    (by linarith [mem_closedBall_zero_iff.mp hy, mem_closedBall_zero_iff.mp ht, hε_bd n])))
                have hDist_t : dist (x - t) (y - t) < γ := by
                  simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hDist
                have hLit := hγ (x - t) hxt_cl (y - t) hyt_cl hDist_t
                have hDistEq : dist (x - t) (y - t) = dist x y := by
                  rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
                rw [hDistEq] at hLit
                exact mul_le_mul_of_nonneg_left hLit (scaledBump_nonneg (hε_pos n) t)
              · have hK0 : scaledBump (ε n) t = 0 :=
                  image_eq_zero_of_notMem_tsupport fun hm => ht (scaledBump_tsupport (hε_pos n) hm)
                simp [hK0]
          _ = (η₁ / 2) * dist x y ^ β := by rw [integral_mul_const, scaledBump_integral (hε_pos n), one_mul]
      calc
        ‖(iteratedFDeriv ℝ m g₁ x - iteratedFDeriv ℝ m g₂ x) -
            (iteratedFDeriv ℝ m g₁ y - iteratedFDeriv ℝ m g₂ y)‖
          = ‖(iteratedFDeriv ℝ m g₁ x - iteratedFDeriv ℝ m g₁ y) -
              (iteratedFDeriv ℝ m g₂ x - iteratedFDeriv ℝ m g₂ y)‖ := by congr 1; abel
        _ ≤ ‖iteratedFDeriv ℝ m g₁ x - iteratedFDeriv ℝ m g₁ y‖ +
              ‖iteratedFDeriv ℝ m g₂ x - iteratedFDeriv ℝ m g₂ y‖ := norm_sub_le _ _
        _ ≤ (η₁ / 2) * dist x y ^ β + (η₁ / 2) * dist x y ^ β :=
            add_le_add (hInc n₁) (hInc n₂)
        _ = η₁ * dist x y ^ β := by ring
    · have hGe : γ ≤ dist x y := not_lt.mp hDist
      have hx1 := hN₁ n₁ ((le_max_right N₀ N₁).trans hn₁) x hx
      have hx2 := hN₁ n₂ ((le_max_right N₀ N₁).trans hn₂) x hx
      have hy1 := hN₁ n₁ ((le_max_right N₀ N₁).trans hn₁) y hy
      have hy2 := hN₁ n₂ ((le_max_right N₀ N₁).trans hn₂) y hy
      have hPow : γ ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hγ_pos.le hGe hβ₀.le
      calc
        ‖(iteratedFDeriv ℝ m g₁ x - iteratedFDeriv ℝ m g₂ x) -
            (iteratedFDeriv ℝ m g₁ y - iteratedFDeriv ℝ m g₂ y)‖
          ≤ ‖iteratedFDeriv ℝ m g₁ x - J.jet m x‖ + ‖iteratedFDeriv ℝ m g₂ x - J.jet m x‖ +
              (‖iteratedFDeriv ℝ m g₁ y - J.jet m y‖ + ‖iteratedFDeriv ℝ m g₂ y - J.jet m y‖) := by
            have hEq : (iteratedFDeriv ℝ m g₁ x - iteratedFDeriv ℝ m g₂ x) -
                (iteratedFDeriv ℝ m g₁ y - iteratedFDeriv ℝ m g₂ y) =
                ((iteratedFDeriv ℝ m g₁ x - J.jet m x) - (iteratedFDeriv ℝ m g₂ x - J.jet m x)) -
                ((iteratedFDeriv ℝ m g₁ y - J.jet m y) - (iteratedFDeriv ℝ m g₂ y - J.jet m y)) := by
              abel
            rw [hEq]
            exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
        _ ≤ (η₂ + η₂) + (η₂ + η₂) := add_le_add (add_le_add hx1 hx2) (add_le_add hy1 hy2)
        _ = η₁ * γ ^ β := by dsimp [η₂]; ring
        _ ≤ η₁ * dist x y ^ β := mul_le_mul_of_nonneg_left hPow hη₁_pos.le
  · refine le_of_eq ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [η₁]
    have hDen : (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    calc
      ↑(m + 1) * (2 * (δ₀ / (2 * ↑(m + 1) + 1))) + δ₀ / (2 * ↑(m + 1) + 1)
        = (2 * ↑(m + 1) + 1) * (δ₀ / (2 * ↑(m + 1) + 1)) := by ring
      _ = δ₀ := by field_simp [hDen]

private theorem integrable_prod_mollify_pairing
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {ε R_max : ℝ} (hε : 0 < ε) (hRmax_pos : 0 < R_max)
    {K : Cartesian → ℝ} (hK_cont : Continuous K) (hK_ball : tsupport K ⊆ closedBall (0 : Cartesian) ε)
    {A : Cartesian → E₁} (hA_int : Integrable A volume)
    {B : Cartesian → E₂} (hB_cont : Continuous B) (hB_ball : tsupport B ⊆ ball (0 : Cartesian) R_max)
    (P : E₁ → E₂ → ℝ) (hP_cont : Continuous (fun q : E₁ × E₂ => P q.1 q.2))
    (C_P : ℝ) (hC_P : 0 ≤ C_P) (hP_bd : ∀ a b, |P a b| ≤ C_P * ‖a‖ * ‖b‖)
    (hZero : ∀ a : E₁, P a 0 = 0) :
    Integrable (Function.uncurry fun x y : Cartesian => K (x - y) * P (A y) (B x))
      (volume.prod volume) := by
  have hMeas : AEStronglyMeasurable
      (Function.uncurry fun x y : Cartesian => K (x - y) * P (A y) (B x)) (volume.prod volume) := by
    have hK_meas : AEStronglyMeasurable (fun q : Cartesian × Cartesian => K (q.1 - q.2))
        (volume.prod volume) :=
      (hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    have hP_meas : AEStronglyMeasurable (fun q : Cartesian × Cartesian => P (A q.2) (B q.1))
        (volume.prod volume) :=
      hP_cont.comp_aestronglyMeasurable
        (hA_int.aestronglyMeasurable.comp_snd.prodMk (hB_cont.comp continuous_fst).aestronglyMeasurable)
    exact hK_meas.mul hP_meas
  rw [integrable_prod_iff hMeas]
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : Cartesian) ε).exists_isMaxOn
    ⟨0, mem_closedBall_self hε.le⟩ hK_cont.norm.continuousOn
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Cartesian) R_max).exists_isMaxOn
    ⟨0, mem_closedBall_self hRmax_pos.le⟩ hB_cont.norm.continuousOn
  have hK_le (z : Cartesian) : |K z| ≤ ‖K z₀‖ := by
    by_cases hz : z ∈ closedBall (0 : Cartesian) ε
    · exact hz₀ hz
    · have hK0 : K z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hK_ball hm)
      rw [hK0, abs_zero]; exact norm_nonneg _
  have hB_le (x : Cartesian) : ‖B x‖ ≤ ‖B x₀‖ := by
    by_cases hx : x ∈ closedBall (0 : Cartesian) R_max
    · exact hx₀ hx
    · have hNot : x ∉ ball (0 : Cartesian) R_max := fun hm => hx (ball_subset_closedBall hm)
      have h0 : B x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hNot (hB_ball hm)
      rw [h0, norm_zero]; exact norm_nonneg _
  let C_bound : ℝ := C_P * ‖K z₀‖ * ‖B x₀‖
  have hRowInt (x : Cartesian) :
      Integrable (fun y : Cartesian => K (x - y) * P (A y) (B x)) volume := by
    have hMy : AEStronglyMeasurable (fun y : Cartesian => K (x - y) * P (A y) (B x)) volume := by
      refine (hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul ?_
      exact hP_cont.comp_aestronglyMeasurable
        (hA_int.aestronglyMeasurable.prodMk aestronglyMeasurable_const)
    refine (hA_int.norm.const_mul C_bound).mono' hMy (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      |K (x - y)| * |P (A y) (B x)|
        ≤ ‖K z₀‖ * (C_P * ‖A y‖ * ‖B x₀‖) :=
          mul_le_mul (hK_le (x - y)) ((hP_bd (A y) (B x)).trans
            (mul_le_mul_of_nonneg_left (hB_le x) (mul_nonneg hC_P (norm_nonneg _))))
            (abs_nonneg _) (norm_nonneg _)
      _ = C_bound * ‖A y‖ := by dsimp [C_bound]; ring
  refine ⟨Eventually.of_forall hRowInt, ?_⟩
  have hMeasNorm : AEStronglyMeasurable
      (fun x : Cartesian => ∫ y : Cartesian, ‖K (x - y) * P (A y) (B x)‖) volume :=
    hMeas.norm.integral_prod_right'
  have hDom : Integrable (fun x : Cartesian =>
      (ball (0 : Cartesian) R_max).indicator (fun _ => C_bound * ∫ y : Cartesian, ‖A y‖) x) volume :=
    (integrableOn_const (C := C_bound * ∫ y : Cartesian, ‖A y‖)
      (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  refine hDom.mono' hMeasNorm (Eventually.of_forall fun x => ?_)
  dsimp only [Function.uncurry]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  by_cases hx : x ∈ ball (0 : Cartesian) R_max
  · rw [indicator_of_mem hx, ← integral_const_mul]
    refine integral_mono (hRowInt x).norm (hA_int.norm.const_mul C_bound) fun y => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      |K (x - y)| * |P (A y) (B x)|
        ≤ ‖K z₀‖ * (C_P * ‖A y‖ * ‖B x₀‖) :=
          mul_le_mul (hK_le (x - y)) ((hP_bd (A y) (B x)).trans
            (mul_le_mul_of_nonneg_left (hB_le x) (mul_nonneg hC_P (norm_nonneg _))))
            (abs_nonneg _) (norm_nonneg _)
      _ = C_bound * ‖A y‖ := by dsimp [C_bound]; ring
  · rw [indicator_of_notMem hx]
    have h0 : B x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hB_ball hm)
    have hZ : (fun y : Cartesian => ‖K (x - y) * P (A y) (B x)‖) = fun _ => 0 := by
      ext y; simp [h0, hZero]
    rw [hZ, integral_zero]

private noncomputable def frobRightCLM (B : Tensor) : Tensor →L[ℝ] ℝ :=
  { toFun := fun A => frobeniusPairing A B
    map_add' := fun A₁ A₂ => frobeniusPairing_add_left A₁ A₂ B
    map_smul' := fun c A => by rw [frobeniusPairing_smul_left]; rfl
    cont := continuous_finsetSum _ fun j _ =>
      (Continuous.inner
        (ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous
        continuous_const) }

private noncomputable def frobLeftCLM (A : Tensor) : Tensor →L[ℝ] ℝ :=
  { toFun := fun B => frobeniusPairing A B
    map_add' := fun B₁ B₂ => frobeniusPairing_add_right A B₁ B₂
    map_smul' := fun c B => by rw [frobeniusPairing_smul_right]; rfl
    cont := continuous_finsetSum _ fun j _ =>
      (Continuous.inner
        continuous_const
        (ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous) }

private theorem mollify_weak_stokes_on_ball {η R R_max ε β Bf BΦ Bd : ℝ}
    {k : ℕ} (hRmax_pos : 0 < R_max) (_hRmax : R_max < R) (hε : 0 < ε) (hε_bd : ε ≤ (R - R_max) / 4)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (ball (0 : Cartesian) R) (ball (0 : Cartesian) R)
      (fun _ _ => 0) u G p f Φ d b)
    (hFB : ForceBound (ball (0 : Cartesian) R) β f Bf k)
    (hΦB : HolderData (ball (0 : Cartesian) R) Φ k β BΦ)
    (hdB : HolderData (ball (0 : Cartesian) R) d k β Bd) :
    let K := scaledBump ε
    let u_ε := mollify volume K ((ball (0 : Cartesian) R).indicator u)
    let p_ε := mollify volume K ((ball (0 : Cartesian) R).indicator p)
    let f_ε := mollify volume K ((ball (0 : Cartesian) R).indicator f)
    let Φ_ε := mollify volume K ((ball (0 : Cartesian) R).indicator Φ)
    let d_ε := mollify volume K ((ball (0 : Cartesian) R).indicator d)
    (∀ x ∈ ball (0 : Cartesian) R_max, divergenceOf (fderiv ℝ u_ε x) = d_ε x) ∧
    (∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Cartesian) R_max →
      ∫ x : Cartesian, frobeniusPairing (stress η (p_ε x) (fderiv ℝ u_ε x) + Φ_ε x) (fderiv ℝ ψ x) =
        ∫ x : Cartesian, inner ℝ (f_ε x) (ψ x)) := by
  intro K u_ε p_ε f_ε Φ_ε d_ε
  have hK_cd : ContDiff ℝ ∞ K := scaledBump_contDiff ε
  have hK_supp : HasCompactSupport K := scaledBump_hasCompactSupport hε
  have hK_ball : tsupport K ⊆ closedBall (0 : Cartesian) ε := scaledBump_tsupport hε
  have hu_int := integrableOn_ball_of_memLp hSol.velocity_memLp
  have hG_int := integrableOn_ball_of_memLp hSol.gradient_memLp
  have hp_int := integrableOn_ball_of_memLp hSol.pressure_memLp
  have hf_int := integrable_indicator_ball_of_forceBound k hFB
  have hΦ_int := integrable_indicator_ball_of_holderData hΦB
  have hd_int := integrable_indicator_ball_of_holderData hdB
  let u_ext : Cartesian → Cartesian := (ball (0 : Cartesian) R).indicator u
  let G_ext : Cartesian → Tensor := (ball (0 : Cartesian) R).indicator G
  let p_ext : Cartesian → ℝ := (ball (0 : Cartesian) R).indicator p
  let f_ext : Cartesian → Cartesian := (ball (0 : Cartesian) R).indicator f
  let Φ_ext : Cartesian → Tensor := (ball (0 : Cartesian) R).indicator Φ
  let d_ext : Cartesian → ℝ := (ball (0 : Cartesian) R).indicator d
  have hWD_ext : WeakDerivative volume (ball (0 : Cartesian) R) u_ext G_ext := by
    intro e φ hφ_cd hφ_supp hφ_ball
    have hL : ∫ y in ball (0 : Cartesian) R, (fderiv ℝ φ y) e • u_ext y =
        ∫ y in ball (0 : Cartesian) R, (fderiv ℝ φ y) e • u y :=
      setIntegral_congr_fun measurableSet_ball fun y hy => by simp [u_ext, hy]
    have hR' : ∫ y in ball (0 : Cartesian) R, φ y • G_ext y e =
        ∫ y in ball (0 : Cartesian) R, φ y • G y e :=
      setIntegral_congr_fun measurableSet_ball fun y hy => by simp [G_ext, hy]
    rw [hL, hR']
    exact hSol.weakGradient e φ hφ_cd hφ_supp hφ_ball
  have hfdu_eq : ∀ x ∈ ball (0 : Cartesian) R_max,
      fderiv ℝ u_ε x = mollify volume K G_ext x := by
    intro x hx
    have hBallSub : closedBall x ε ⊆ ball (0 : Cartesian) R := fun z hz => by
      rw [mem_ball_zero_iff]
      have hx_norm := mem_ball_zero_iff.mp hx
      have hzx : ‖z - x‖ ≤ ε := by simpa only [mem_closedBall, dist_eq_norm] using hz
      have hEq : z = (z - x) + x := by abel
      calc
        ‖z‖ = ‖(z - x) + x‖ := by rw [← hEq]
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ < R := by linarith
    exact fderiv_mollify_eq volume hK_cd hK_supp hu_int.locallyIntegrable
      hG_int.locallyIntegrable hK_ball hBallSub hWD_ext
  have hDiv_eq : ∀ x ∈ ball (0 : Cartesian) R_max, divergenceOf (fderiv ℝ u_ε x) = d_ε x := by
    intro x hx
    rw [hfdu_eq x hx]
    dsimp only [mollify]
    have hK_int_x : Integrable (fun y : Cartesian => K (x - y) • G_ext y) volume := by
      have hCont : Continuous (fun y : Cartesian => K (x - y)) :=
        hK_cd.continuous.comp (continuous_const.sub continuous_id)
      obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall (0 : Cartesian) ε).exists_isMaxOn
        ⟨0, mem_closedBall_self hε.le⟩ (hK_cd.continuous.norm.continuousOn)
      refine (hG_int.norm.const_mul ‖K y₀‖).mono'
        (hCont.aestronglyMeasurable.smul hG_int.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_smul]
      by_cases hxy : x - y ∈ closedBall (0 : Cartesian) ε
      · exact mul_le_mul_of_nonneg_right (hy₀ hxy) (norm_nonneg _)
      · have hK0 : K (x - y) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hxy (hK_ball hm)
        rw [hK0, norm_zero, zero_mul]
        exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hDiv_lin : ∀ A : Tensor, divergenceOf A = ∑ i : Fin 3, (A (basisVec i)).ofLp i :=
      fun _ => rfl
    rw [hDiv_lin]
    have hCoord (i : Fin 3) :
        ((∫ y : Cartesian, K (x - y) • G_ext y) (basisVec i)).ofLp i =
          ∫ y : Cartesian, K (x - y) * (G_ext y (basisVec i)).ofLp i := by
      let L : Tensor →L[ℝ] ℝ :=
        (EuclideanSpace.proj i (𝕜 := ℝ) (ι := Fin 3)).comp
          (ContinuousLinearMap.apply ℝ Cartesian (basisVec i))
      change L (∫ y : Cartesian, K (x - y) • G_ext y) =
        ∫ y : Cartesian, L (K (x - y) • G_ext y)
      exact (L.integral_comp_comm hK_int_x).symm
    have hIntCoord (i : Fin 3) :
        Integrable (fun y : Cartesian => K (x - y) * (G_ext y (basisVec i)).ofLp i) volume := by
      let L : Tensor →L[ℝ] ℝ :=
        (EuclideanSpace.proj i (𝕜 := ℝ) (ι := Fin 3)).comp
          (ContinuousLinearMap.apply ℝ Cartesian (basisVec i))
      exact L.integrable_comp hK_int_x
    simp_rw [hCoord]
    rw [← integral_finsetSum _ fun i _ => hIntCoord i]
    refine integral_congr_ae ?_
    have hDivAe : ∀ᵐ y ∂volume, divergenceOf (G_ext y) = d_ext y := by
      have h1 := ae_iff.mp hSol.divergence
      rw [Measure.restrict_apply' measurableSet_ball] at h1
      rw [ae_iff]
      have hSub : {y : Cartesian | ¬ divergenceOf (G_ext y) = d_ext y} ⊆
          {y : Cartesian | ¬ divergenceOf (G y) = d y} ∩ ball (0 : Cartesian) R := by
        intro y hy
        by_cases hyb : y ∈ ball (0 : Cartesian) R
        · change ¬ divergenceOf (G_ext y) = d_ext y at hy
          simp only [G_ext, d_ext, indicator_of_mem hyb] at hy
          exact ⟨hy, hyb⟩
        · exfalso; apply hy
          simp only [G_ext, d_ext, indicator_of_notMem hyb, divergenceOf,
            zero_apply, PiLp.zero_apply, Finset.sum_const_zero]
      exact measure_mono_null hSub h1
    filter_upwards [hDivAe] with y hy
    have hSum : (∑ i : Fin 3, K (x - y) * (G_ext y (basisVec i)).ofLp i) =
        K (x - y) * divergenceOf (G_ext y) := by
      rw [← Finset.mul_sum]; rfl
    rw [hSum, hy]
    rfl
  refine ⟨hDiv_eq, fun ψ hψ_cd hψ_supp hψ_ball => ?_⟩
  let K_rev : Cartesian → ℝ := fun z => K (-z)
  have hKrev_cd : ContDiff ℝ ∞ K_rev := hK_cd.comp contDiff_neg
  have hKrev_supp : HasCompactSupport K_rev := hK_supp.comp_homeomorph (Homeomorph.neg Cartesian)
  have hKrev_ball : tsupport K_rev ⊆ closedBall (0 : Cartesian) ε := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    by_contra hNot
    apply hz
    have hNeg : -z ∉ closedBall (0 : Cartesian) ε := by
      simpa only [mem_closedBall_zero_iff, norm_neg] using hNot
    exact image_eq_zero_of_notMem_tsupport (f := K) (x := -z) fun hm => hNeg (hK_ball hm)
  let ψ_rev : Cartesian → Cartesian := mollify volume K_rev ψ
  have hψr_cd : ContDiff ℝ ∞ ψ_rev :=
    contDiff_mollify volume hKrev_cd hKrev_supp hψ_cd.continuous.locallyIntegrable
  have hψr_sub : tsupport ψ_rev ⊆ closedBall (0 : Cartesian) (R_max + ε) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra! hGt
    apply hy
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    change K (-(y - x)) • ψ x = 0
    by_cases hx : x ∈ ball (0 : Cartesian) R_max
    · have hDist : ε < ‖-(y - x)‖ := by
        rw [norm_neg]
        have hx_norm := mem_ball_zero_iff.mp hx
        linarith [norm_sub_norm_le y x]
      have hK0 : K (-(y - x)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm =>
          (not_le.mpr hDist) (mem_closedBall_zero_iff.mp (hK_ball hm))
      rw [hK0, zero_smul]
    · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hψ_ball hm)
      rw [hψ0, smul_zero]
  have hψr_supp : HasCompactSupport ψ_rev :=
    (isCompact_closedBall (0 : Cartesian) (R_max + ε)).of_isClosed_subset
      (isClosed_tsupport _) hψr_sub
  have hψr_ball : tsupport ψ_rev ⊆ ball (0 : Cartesian) R :=
    hψr_sub.trans fun y hy => mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy])
  have hWD_ψ : WeakDerivative volume univ ψ (fderiv ℝ ψ) := by
    intro e φ hφ_cd hφ_supp _hφ_univ
    rw [Measure.restrict_univ]
    have hLHS_int : Integrable (fun y : Cartesian => (fderiv ℝ φ y) e • ψ y) volume := by
      have hCont : Continuous (fun y : Cartesian => (fderiv ℝ φ y) e • ψ y) :=
        ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hφ_cd.continuous_fderiv (by simp))).smul
          hψ_cd.continuous
      have hSuppL : HasCompactSupport (fun y : Cartesian => (fderiv ℝ φ y) e • ψ y) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cartesian) R_max)
          fun y hy => by
            by_contra hyc
            have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
              hyc (ball_subset_closedBall (hψ_ball hm))
            exact hy (by simp [h0])
      exact hCont.integrable_of_hasCompactSupport hSuppL
    have hRHS_int : Integrable (fun y : Cartesian => φ y • fderiv ℝ ψ y e) volume := by
      have hCont : Continuous (fun y : Cartesian => φ y • fderiv ℝ ψ y e) :=
        hφ_cd.continuous.smul
          ((ContinuousLinearMap.apply ℝ Cartesian e).continuous.comp (hψ_cd.continuous_fderiv (by simp)))
      have hSuppR : HasCompactSupport (fun y : Cartesian => φ y • fderiv ℝ ψ y e) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cartesian) R_max)
          fun y hy => by
            by_contra hyc
            have h0 : fderiv ℝ ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
              hyc (ball_subset_closedBall (hψ_ball (tsupport_fderiv_subset hm)))
            exact hy (by simp [h0])
      exact hCont.integrable_of_hasCompactSupport hSuppR
    ext l
    let π := EuclideanSpace.proj l (𝕜 := ℝ) (ι := Fin 3)
    change π (∫ y : Cartesian, (fderiv ℝ φ y) e • ψ y) =
      -(π (∫ y : Cartesian, φ y • fderiv ℝ ψ y e))
    rw [← π.integral_comp_comm hLHS_int, ← π.integral_comp_comm hRHS_int]
    have hIBP := integral_mul_lineDeriv_eq_neg
      (hψ_supp.comp_left (map_zero π)) (π.contDiff.comp hψ_cd) hφ_cd e
    have hL : (∫ y : Cartesian, π ((fderiv ℝ φ y) e • ψ y)) =
        ∫ y : Cartesian, (⇑π ∘ ψ) y * lineDeriv ℝ φ y e := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [map_smul, smul_eq_mul, mul_comm,
        (hφ_cd.differentiable (by simp) y).lineDeriv_eq_fderiv]
      rfl
    have hR' : (∫ y : Cartesian, π (φ y • fderiv ℝ ψ y e)) =
        ∫ y : Cartesian, lineDeriv ℝ (⇑π ∘ ψ) y e * φ y := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      have hF : fderiv ℝ (⇑π ∘ ψ) y = π.comp (fderiv ℝ ψ y) :=
        (π.hasFDerivAt.comp y (hψ_cd.differentiable (by simp) y).hasFDerivAt).fderiv
      rw [((π.contDiff.comp hψ_cd).differentiable (by simp) y).lineDeriv_eq_fderiv, hF,
        ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul, mul_comm]
    rw [hL, hR', hIBP]
  have hFd_ψr : ∀ y : Cartesian, fderiv ℝ ψ_rev y = mollify volume K_rev (fderiv ℝ ψ) y :=
    fun y => fderiv_mollify_eq volume hKrev_cd hKrev_supp hψ_cd.continuous.locallyIntegrable
      (hψ_cd.continuous_fderiv (by simp)).locallyIntegrable hKrev_ball (subset_univ _) hWD_ψ
  have hMom_ψr := hSol.momentum ψ_rev hψr_cd hψr_supp hψr_ball
  simp only [add_zero] at hMom_ψr
  let S_ext : Cartesian → Tensor := fun y => stress η (p_ext y) (G_ext y) + Φ_ext y
  have hS_int : Integrable S_ext volume := by
    have hEq : S_ext = (ball (0 : Cartesian) R).indicator (fun y => stress η (p y) (G y) + Φ y) := by
      ext y
      by_cases hy : y ∈ ball (0 : Cartesian) R
      · simp [S_ext, p_ext, G_ext, Φ_ext, hy]
      · simp [S_ext, p_ext, G_ext, Φ_ext, hy, stress, strain]
    have hS1 : Integrable (fun y => scalarToTensorCLM (p_ext y)) volume :=
      scalarToTensorCLM.integrable_comp hp_int
    have hS2 : Integrable (fun y => ((2 * η) • strainCLM) (G_ext y)) volume :=
      ((2 * η) • strainCLM).integrable_comp hG_int
    have hSE : S_ext = fun y => scalarToTensorCLM (p_ext y) + ((2 * η) • strainCLM) (G_ext y) + Φ_ext y := by
      ext y; dsimp [S_ext]; rw [stress_eq_linear]
    rw [hSE]
    exact (hS1.add hS2).add hΦ_int
  have hFrobCont : Continuous (fun q : Tensor × Tensor => frobeniusPairing q.1 q.2) :=
    continuous_finsetSum _ fun j _ => Continuous.inner
      ((ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp continuous_fst)
      ((ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp continuous_snd)
  have hFrobLe (A B : Tensor) : |frobeniusPairing A B| ≤ 3 * ‖A‖ * ‖B‖ := by
    change |∑ j : Fin 3, inner ℝ (A (basisVec j)) (B (basisVec j))| ≤ 3 * ‖A‖ * ‖B‖
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j : Fin 3, |inner ℝ (A (basisVec j)) (B (basisVec j))|
        ≤ ∑ _j : Fin 3, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun j _ => by
            refine (abs_real_inner_le_norm _ _).trans ?_
            have hA : ‖A (basisVec j)‖ ≤ ‖A‖ := by
              simpa only [norm_basisVec, mul_one] using A.le_opNorm (basisVec j)
            have hB : ‖B (basisVec j)‖ ≤ ‖B‖ := by
              simpa only [norm_basisVec, mul_one] using B.le_opNorm (basisVec j)
            exact mul_le_mul hA hB (norm_nonneg _) (norm_nonneg A)
      _ = 3 * ‖A‖ * ‖B‖ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hProdS : Integrable (Function.uncurry fun x y : Cartesian =>
      K (x - y) * frobeniusPairing (S_ext y) (fderiv ℝ ψ x)) (volume.prod volume) :=
    integrable_prod_mollify_pairing hε hRmax_pos hK_cd.continuous hK_ball hS_int
      (hψ_cd.continuous_fderiv (by simp)) ((tsupport_fderiv_subset).trans hψ_ball)
      frobeniusPairing hFrobCont 3 (by norm_num) hFrobLe (fun _ => by simp [frobeniusPairing])
  have hProdF : Integrable (Function.uncurry fun x y : Cartesian =>
      K (x - y) * inner ℝ (f_ext y) (ψ x)) (volume.prod volume) :=
    integrable_prod_mollify_pairing hε hRmax_pos hK_cd.continuous hK_ball hf_int
      hψ_cd.continuous hψ_ball (fun a b => inner ℝ a b) (continuous_fst.inner continuous_snd)
      1 zero_le_one (fun a b => by simpa only [one_mul] using abs_real_inner_le_norm a b)
      (fun _ => inner_zero_right _)
  have hK_bdd : ∃ M_K : ℝ, ∀ z : Cartesian, |K z| ≤ M_K := by
    obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : Cartesian) ε).exists_isMaxOn
      ⟨0, mem_closedBall_self hε.le⟩ hK_cd.continuous.norm.continuousOn
    refine ⟨‖K z₀‖, fun z => ?_⟩
    by_cases hz : z ∈ closedBall (0 : Cartesian) ε
    · exact hz₀ hz
    · have hK0 : K z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hK_ball hm)
      rw [hK0, abs_zero]; exact norm_nonneg _
  obtain ⟨M_K, hMK⟩ := hK_bdd
  have hS_mol_eq (x : Cartesian) :
      stress η (p_ε x) (mollify volume K G_ext x) + Φ_ε x = ∫ y : Cartesian, K (x - y) • S_ext y := by
    have hK_cont_x : Continuous (fun y : Cartesian => K (x - y)) :=
      hK_cd.continuous.comp (continuous_const.sub continuous_id)
    have hp_x : Integrable (fun y : Cartesian => K (x - y) • p_ext y) volume :=
      (hp_int.norm.const_mul M_K).mono' (hK_cont_x.aestronglyMeasurable.smul hp_int.aestronglyMeasurable)
        (Eventually.of_forall fun y => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMK _) (norm_nonneg _))
    have hG_x : Integrable (fun y : Cartesian => K (x - y) • G_ext y) volume :=
      (hG_int.norm.const_mul M_K).mono' (hK_cont_x.aestronglyMeasurable.smul hG_int.aestronglyMeasurable)
        (Eventually.of_forall fun y => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMK _) (norm_nonneg _))
    have hΦ_x : Integrable (fun y : Cartesian => K (x - y) • Φ_ext y) volume :=
      (hΦ_int.norm.const_mul M_K).mono' (hK_cont_x.aestronglyMeasurable.smul hΦ_int.aestronglyMeasurable)
        (Eventually.of_forall fun y => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMK _) (norm_nonneg _))
    have h1 := scalarToTensorCLM.integral_comp_comm hp_x
    have h2 := ((2 * η) • strainCLM).integral_comp_comm hG_x
    have hp_int1 := scalarToTensorCLM.integrable_comp hp_x
    have hG_int2 := ((2 * η) • strainCLM).integrable_comp hG_x
    have hS12 : Integrable (fun y : Cartesian =>
        scalarToTensorCLM (K (x - y) • p_ext y) + ((2 * η) • strainCLM) (K (x - y) • G_ext y))
        volume := hp_int1.add hG_int2
    rw [stress_eq_linear]
    change scalarToTensorCLM (∫ y, K (x - y) • p_ext y) +
        ((2 * η) • strainCLM) (∫ y, K (x - y) • G_ext y) + ∫ y, K (x - y) • Φ_ext y =
      ∫ y, K (x - y) • S_ext y
    rw [← h1, ← h2, ← integral_add hp_int1 hG_int2, ← integral_add hS12 hΦ_x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [S_ext, stress_eq_linear, map_smul, smul_add]
  have hLeftSwap :
      (∫ x : Cartesian, frobeniusPairing (stress η (p_ε x) (fderiv ℝ u_ε x) + Φ_ε x) (fderiv ℝ ψ x)) =
        ∫ y : Cartesian, ∫ x : Cartesian, K (x - y) * frobeniusPairing (S_ext y) (fderiv ℝ ψ x) := by
    have hCong :
        (∫ x : Cartesian, frobeniusPairing (stress η (p_ε x) (fderiv ℝ u_ε x) + Φ_ε x) (fderiv ℝ ψ x)) =
          ∫ x : Cartesian, frobeniusPairing (∫ y : Cartesian, K (x - y) • S_ext y) (fderiv ℝ ψ x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ ball (0 : Cartesian) R_max
      · rw [hfdu_eq x hx, hS_mol_eq x]
      · have h0 : fderiv ℝ ψ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hx (hψ_ball (tsupport_fderiv_subset hm))
        simp [frobeniusPairing, h0]
    rw [hCong]
    have hInnerEq :
        (∫ x : Cartesian, frobeniusPairing (∫ y : Cartesian, K (x - y) • S_ext y) (fderiv ℝ ψ x)) =
          ∫ x : Cartesian, ∫ y : Cartesian, K (x - y) * frobeniusPairing (S_ext y) (fderiv ℝ ψ x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hK_cont_x : Continuous (fun y : Cartesian => K (x - y)) :=
        hK_cd.continuous.comp (continuous_const.sub continuous_id)
      have hSx_int : Integrable (fun y : Cartesian => K (x - y) • S_ext y) volume :=
        (hS_int.norm.const_mul M_K).mono' (hK_cont_x.aestronglyMeasurable.smul hS_int.aestronglyMeasurable)
          (Eventually.of_forall fun y => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMK _) (norm_nonneg _))
      change frobRightCLM (fderiv ℝ ψ x) (∫ y : Cartesian, K (x - y) • S_ext y) =
        ∫ y : Cartesian, K (x - y) * frobRightCLM (fderiv ℝ ψ x) (S_ext y)
      rw [← (frobRightCLM (fderiv ℝ ψ x)).integral_comp_comm hSx_int]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [map_smul, smul_eq_mul]
    rw [hInnerEq, integral_integral_swap hProdS]
  have hMomLeft :
      (∫ y : Cartesian, ∫ x : Cartesian, K (x - y) * frobeniusPairing (S_ext y) (fderiv ℝ ψ x)) =
        ∫ y in ball (0 : Cartesian) R, frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ ψ_rev y) := by
    have hSym :
        (∫ y : Cartesian, ∫ x : Cartesian, K (x - y) * frobeniusPairing (S_ext y) (fderiv ℝ ψ x)) =
          ∫ y : Cartesian, frobeniusPairing (S_ext y) (fderiv ℝ ψ_rev y) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [hFd_ψr y]
      have hCont_Dψ : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv (by simp)
      have hSupp_Dy : HasCompactSupport (fun x : Cartesian => K_rev (y - x) • fderiv ℝ ψ x) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cartesian) R_max)
          fun x hx => by
            by_contra hxc
            have h0 : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
              hxc (ball_subset_closedBall (hψ_ball (tsupport_fderiv_subset hm)))
            exact hx (by change K_rev (y - x) • fderiv ℝ ψ x = 0; rw [h0]; ext v; simp)
      have hDy_int : Integrable (fun x : Cartesian => K_rev (y - x) • fderiv ℝ ψ x) volume :=
        ((hKrev_cd.continuous.comp (continuous_const.sub continuous_id)).smul hCont_Dψ).integrable_of_hasCompactSupport
          hSupp_Dy
      change _ = frobLeftCLM (S_ext y) (∫ x : Cartesian, K_rev (y - x) • fderiv ℝ ψ x)
      rw [← (frobLeftCLM (S_ext y)).integral_comp_comm hDy_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change K (x - y) * frobLeftCLM (S_ext y) (fderiv ℝ ψ x) =
        frobLeftCLM (S_ext y) (K_rev (y - x) • fderiv ℝ ψ x)
      simp only [map_smul, smul_eq_mul, K_rev, neg_sub]
    rw [hSym, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : Cartesian) R
    · simp [S_ext, p_ext, G_ext, Φ_ext, hy]
    · simp [S_ext, p_ext, G_ext, Φ_ext, hy, stress, strain, frobeniusPairing]
  have hMomRight :
      (∫ y in ball (0 : Cartesian) R, inner ℝ (f y) (ψ_rev y)) =
        ∫ x : Cartesian, inner ℝ (f_ε x) (ψ x) := by
    have hInd :
        (∫ y in ball (0 : Cartesian) R, inner ℝ (f y) (ψ_rev y)) =
          ∫ y : Cartesian, inner ℝ (f_ext y) (ψ_rev y) := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ ball (0 : Cartesian) R <;> simp [f_ext, hy]
    have hIn :
        (∫ y : Cartesian, inner ℝ (f_ext y) (ψ_rev y)) =
          ∫ y : Cartesian, ∫ x : Cartesian, K (x - y) * inner ℝ (f_ext y) (ψ x) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hSupp_ψy : HasCompactSupport (fun x : Cartesian => K_rev (y - x) • ψ x) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cartesian) R_max)
          fun x hx => by
            by_contra hxc
            have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
              hxc (ball_subset_closedBall (hψ_ball hm))
            exact hx (by change K_rev (y - x) • ψ x = 0; rw [h0]; ext i; simp)
      have hψy_int : Integrable (fun x : Cartesian => K_rev (y - x) • ψ x) volume :=
        ((hKrev_cd.continuous.comp (continuous_const.sub continuous_id)).smul hψ_cd.continuous).integrable_of_hasCompactSupport
          hSupp_ψy
      let L : Cartesian →L[ℝ] ℝ := innerSL ℝ (f_ext y)
      change inner ℝ (f_ext y) (∫ x : Cartesian, K_rev (y - x) • ψ x) = _
      have hLeq : inner ℝ (f_ext y) (∫ x : Cartesian, K_rev (y - x) • ψ x) =
          L (∫ x : Cartesian, K_rev (y - x) • ψ x) := rfl
      rw [hLeq, ← L.integral_comp_comm hψy_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [map_smul, smul_eq_mul]
      simp only [K_rev, neg_sub]
      rfl
    have hOut :
        (∫ x : Cartesian, ∫ y : Cartesian, K (x - y) * inner ℝ (f_ext y) (ψ x)) =
          ∫ x : Cartesian, inner ℝ (f_ε x) (ψ x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hK_cont_x : Continuous (fun y : Cartesian => K (x - y)) :=
        hK_cd.continuous.comp (continuous_const.sub continuous_id)
      have hfx_int : Integrable (fun y : Cartesian => K (x - y) • f_ext y) volume :=
        (hf_int.norm.const_mul M_K).mono' (hK_cont_x.aestronglyMeasurable.smul hf_int.aestronglyMeasurable)
          (Eventually.of_forall fun y => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMK _) (norm_nonneg _))
      let L : Cartesian →L[ℝ] ℝ := innerSL ℝ (ψ x)
      dsimp only [f_ε, mollify]
      rw [real_inner_comm]
      change _ = L (∫ y : Cartesian, K (x - y) • f_ext y)
      rw [← L.integral_comp_comm hfx_int]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [map_smul, smul_eq_mul]
      change K (x - y) * inner ℝ (f_ext y) (ψ x) = K (x - y) * inner ℝ (ψ x) (f_ext y)
      rw [real_inner_comm]
    rw [hInd, hIn, ← integral_integral_swap hProdF, hOut]
  rw [hLeftSwap, hMomLeft, hMom_ψr, hMomRight]

end MollificationAndLimit

section InteriorLimitAndStatement

open scoped Pointwise

private abbrev PackJet (k : ℕ) : Type :=
  (∀ j : Fin (k + 2), SpatialJet Cartesian Cartesian j.1) ×
    (∀ j : Fin (k + 1), SpatialJet Cartesian ℝ j.1) ×
    (Fin (k + 2) → ℝ) × ℝ × (Fin (k + 1) → ℝ) × ℝ

private theorem finDim_packJet (k : ℕ) : FiniteDimensional ℝ (PackJet k) := by
  have : ∀ j : Fin (k + 2), FiniteDimensional ℝ (SpatialJet Cartesian Cartesian j.1) :=
    fun j => finDim_spatialJet j.1
  have : ∀ j : Fin (k + 1), FiniteDimensional ℝ (SpatialJet Cartesian ℝ j.1) :=
    fun j => finDim_spatialJet j.1
  infer_instance

private theorem exists_uniform_subseq_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (_hr : 0 < r) (F : ℕ → Cartesian → E)
    (hCont : ∀ n, ContinuousOn (F n) (closedBall (0 : Cartesian) r))
    (hBdd : ∃ M : ℝ, ∀ n, ∀ x ∈ closedBall (0 : Cartesian) r, ‖F n x‖ ≤ M)
    (hEqui : Equicontinuous (fun n (x : closedBall (0 : Cartesian) r) => F n x)) :
    ∃ (F_lim : Cartesian → E) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousOn F_lim (closedBall (0 : Cartesian) r) ∧
        TendstoUniformlyOn (fun n => F (φ n)) F_lim atTop (closedBall (0 : Cartesian) r) := by
  let Kset : Set Cartesian := closedBall (0 : Cartesian) r
  have : CompactSpace Kset := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Cartesian) r)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let f_bcf (n : ℕ) : BoundedContinuousFunction Kset E :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => F n x.1, continuousOn_iff_continuous_domRestrict.mp (hCont n)⟩
  obtain ⟨M, hM⟩ := hBdd
  let s : Set E := closedBall (0 : E) (max M 0)
  have hs_cpt : IsCompact s := isCompact_closedBall (0 : E) (max M 0)
  have hs_mem : ∀ (f : BoundedContinuousFunction Kset E) (x : Kset), f ∈ Set.range f_bcf → f x ∈ s := by
    intro f x hf
    rcases hf with ⟨n, rfl⟩
    exact mem_closedBall_zero_iff.mpr ((hM n x.1 x.2).trans (le_max_left M 0))
  have hEqui_rng : Equicontinuous (fun (x : Set.range f_bcf) => ⇑(x : BoundedContinuousFunction Kset E)) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro δ hδ
    obtain ⟨γ, hγ_pos, hγ⟩ := Metric.equicontinuousAt_iff.mp (hEqui x₀) δ hδ
    refine ⟨γ, hγ_pos, fun x hx ⟨f, n, hn⟩ => ?_⟩
    subst hn
    exact hγ x hx n
  have hCpt : IsCompact (closure (Set.range f_bcf)) :=
    BoundedContinuousFunction.arzela_ascoli s hs_cpt (Set.range f_bcf) hs_mem hEqui_rng
  obtain ⟨g_lim, _, φ, hφ_mono, hφ_lim⟩ := hCpt.isSeqCompact.subseq_of_frequently_in
    (Eventually.frequently (Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩))
  have hUnifSub : TendstoUniformly (fun n (x : Kset) => F (φ n) x.1) (⇑g_lim) atTop :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly).mp hφ_lim
  classical
  let F_lim : Cartesian → E := fun x => if hx : x ∈ Kset then g_lim ⟨x, hx⟩ else 0
  refine ⟨F_lim, φ, hφ_mono, ?_, ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have hEq : Kset.domRestrict F_lim = (g_lim : Kset → E) := by
      ext x
      dsimp only [Set.domRestrict, F_lim]
      split_ifs with h
      · rfl
      · exact absurd x.2 h
    rw [hEq]
    exact g_lim.continuous
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.mp hUnifSub) ε hε] with n hn x hx
    dsimp only [F_lim]
    split_ifs with h
    · simpa only using hn ⟨x, hx⟩
    · exact absurd hx h

private theorem jets_from_uniform_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (N : ℕ) (f_n : ℕ → Cartesian → E) (hf_n : ∀ n, ContDiff ℝ ∞ (f_n n))
    (F_lim : ∀ j : ℕ, Cartesian → SpatialJet Cartesian E j)
    (hCont : ∀ j ≤ N, ContinuousOn (F_lim j) (closedBall (0 : Cartesian) r))
    (hTend : ∀ j ≤ N,
      TendstoUniformlyOn (fun n => iteratedFDeriv ℝ j (f_n n)) (F_lim j) atTop
        (closedBall (0 : Cartesian) r)) :
    ∃ J : ClosedPatchJets (ball (0 : Cartesian) r) (fun x => F_lim 0 x Fin.elim0) N,
      ∀ j ≤ N, ∀ x ∈ closedBall (0 : Cartesian) r, J.jet j x = F_lim j x := by
  let f_lim : Cartesian → E := fun x => F_lim 0 x Fin.elim0
  have hFD : ∀ j < N, ∀ x ∈ ball (0 : Cartesian) r,
      HasFDerivAt (F_lim j)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) E
          (F_lim (j + 1) x)) x := by
    intro j hj x hx
    let curryL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) E
    have hUnifD : TendstoUniformlyOn (fun n z => curryL (iteratedFDeriv ℝ (j + 1) (f_n n) z))
        (fun z => curryL (F_lim (j + 1) z)) atTop (ball (0 : Cartesian) r) :=
      curryL.isometry.uniformContinuous.comp_tendstoUniformlyOn
        ((hTend (j + 1) hj).mono ball_subset_closedBall)
    have hDeriv_n : ∀ n : ℕ, ∀ z ∈ ball (0 : Cartesian) r,
        HasFDerivAt (iteratedFDeriv ℝ j (f_n n))
          (curryL (iteratedFDeriv ℝ (j + 1) (f_n n) z)) z := by
      intro n z _
      have hD : HasFDerivAt (iteratedFDeriv ℝ j (f_n n))
          (fderiv ℝ (iteratedFDeriv ℝ j (f_n n)) z) z :=
        ((hf_n n).differentiable_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) z).hasFDerivAt
      have hS := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := f_n n) (n := j)) z
      dsimp only [Function.comp_apply] at hS
      have hA := congrArg curryL hS
      rw [curryL.apply_symm_apply] at hA
      rwa [← hA] at hD
    have hPt : ∀ z ∈ ball (0 : Cartesian) r,
        Tendsto (fun n => iteratedFDeriv ℝ j (f_n n) z) atTop (nhds (F_lim j z)) := by
      intro z hz
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hTend j hj.le)) ε hε] with n hn
      rw [dist_comm]
      exact hn z (ball_subset_closedBall hz)
    exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_ball hUnifD.tendstoLocallyUniformlyOn
      hDeriv_n hPt hx
  have hAgree : ∀ j ≤ N,
      EqOn (F_lim j) (iteratedFDerivWithin ℝ j f_lim (ball (0 : Cartesian) r))
        (ball (0 : Cartesian) r) := by
    intro j
    induction j with
    | zero =>
        intro _ x hx
        ext v
        rw [Subsingleton.elim v Fin.elim0, iteratedFDerivWithin_zero_apply]
    | succ j ih =>
        intro hj1 x hx
        have ih_eq := ih (Nat.le_of_succ_le hj1)
        let curryL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) E
        have hFDw : HasFDerivWithinAt
            (iteratedFDerivWithin ℝ j f_lim (ball (0 : Cartesian) r))
            (curryL (F_lim (j + 1) x)) (ball (0 : Cartesian) r) x :=
          (hFD j hj1 x hx).hasFDerivWithinAt.congr ih_eq.symm (ih_eq hx).symm
        have hFdw_eq :
            fderivWithin ℝ (iteratedFDerivWithin ℝ j f_lim (ball (0 : Cartesian) r))
              (ball (0 : Cartesian) r) x = curryL (F_lim (j + 1) x) :=
          hFDw.fderivWithin (isOpen_ball.uniqueDiffWithinAt hx)
        have hI := congrFun (iteratedFDerivWithin_succ_eq_comp_left (𝕜 := ℝ)
          (f := f_lim) (s := ball (0 : Cartesian) r) (n := j)) x
        dsimp only [Function.comp_apply] at hI
        rw [hI, hFdw_eq, curryL.symm_apply_apply]
  have hContWithin : ∀ m : ℕ, (m : ℕ∞) ≤ (N : ℕ∞) →
      ContinuousOn (fun x => iteratedFDerivWithin ℝ m f_lim (ball (0 : Cartesian) r) x)
        (ball (0 : Cartesian) r) := by
    intro m hm
    have hmN : m ≤ N := by exact_mod_cast hm
    exact ((hCont m hmN).mono ball_subset_closedBall).congr fun x hx => (hAgree m hmN hx).symm
  have hDiffWithin : ∀ m : ℕ, (m : ℕ∞) < (N : ℕ∞) →
      DifferentiableOn ℝ (fun x => iteratedFDerivWithin ℝ m f_lim (ball (0 : Cartesian) r) x)
        (ball (0 : Cartesian) r) := by
    intro m hm
    have hmN : m < N := by exact_mod_cast hm
    intro x hx
    exact ((hFD m hmN x hx).hasFDerivWithinAt.congr
      (fun z hz => (hAgree m hmN.le hz).symm) (hAgree m hmN.le hx).symm).differentiableWithinAt
  have hCD : ContDiffOn ℝ (N : ℕ) f_lim (ball (0 : Cartesian) r) :=
    (contDiffOn_of_continuousOn_differentiableOn hContWithin hDiffWithin).of_le
      (by exact_mod_cast (le_refl N))
  refine ⟨⟨isOpen_ball, hCD, F_lim, hAgree, fun j hj => ?_⟩, fun j _ x _ => rfl⟩
  rw [closure_ball 0 hr.ne']
  exact hCont j hj

private theorem littleData_of_uniform_cauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r β : ℝ} (hr : 0 < r) (hβ₀ : 0 < β) (hβ₁ : β < 1) {m : ℕ}
    (g_n : ℕ → Cartesian → E) (hg_n : ∀ n, ContDiff ℝ ∞ (g_n n)) (g : Cartesian → E)
    (J : ClosedPatchJets (ball (0 : Cartesian) r) g m)
    (hTend : TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (g_n n)) (J.jet m) atTop
      (closedBall (0 : Cartesian) r))
    (hCauchy : ∀ δ₀ > 0, ∃ N₀ : ℕ, ∀ n₁ ≥ N₀, ∀ n₂ ≥ N₀,
      HolderData (ball (0 : Cartesian) r) (fun x => g_n n₁ x - g_n n₂ x) m β δ₀) :
    LittleData (ball (0 : Cartesian) r) g m β := by
  refine ⟨J, fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hCauchy (ε / 2) (by positivity)
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : Cartesian) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr.le⟩ ((hg_n N₀).continuous_iteratedFDeriv (by simp)).norm.continuousOn
  let L_N : ℝ := ‖iteratedFDeriv ℝ (m + 1) (g_n N₀) z₀‖
  have hLN : 0 ≤ L_N := norm_nonneg _
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  let δ : ℝ := min 1 ((ε / (2 * (L_N + 1))) ^ (1 / (1 - β)))
  have hδ_pos : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨δ, hδ_pos, fun x hx y hy hxy_dist => ?_⟩
  rw [closure_ball 0 hr.ne'] at hx hy
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero, dist_self]
    exact mul_nonneg hε.le (Real.rpow_nonneg le_rfl β)
  · have hDistPos : 0 < dist x y := dist_pos.mpr hxy
    have hLip : ‖iteratedFDeriv ℝ m (g_n N₀) x - iteratedFDeriv ℝ m (g_n N₀) y‖ ≤
        L_N * dist x y :=
      norm_iteratedFDeriv_sub_le_of_closedBall (hg_n N₀) (j := m) (M := L_N)
        (fun z hz => hz₀ hz) hx hy
    have hDist_le : dist x y ≤ (ε / (2 * (L_N + 1))) ^ (1 / (1 - β)) :=
      hxy_dist.le.trans (min_le_right _ _)
    have hPow_le : dist x y ^ (1 - β) ≤ ε / (2 * (L_N + 1)) := by
      have hR := Real.rpow_le_rpow dist_nonneg hDist_le h1β.le
      have hInv : ((ε / (2 * (L_N + 1))) ^ (1 / (1 - β))) ^ (1 - β) = ε / (2 * (L_N + 1)) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1β.ne', Real.rpow_one]
      rwa [hInv] at hR
    have hSplit : dist x y = dist x y ^ (1 - β) * dist x y ^ β := by
      rw [← Real.rpow_add hDistPos, sub_add_cancel, Real.rpow_one]
    have hLipPow : L_N * dist x y ≤ (ε / 2) * dist x y ^ β := by
      conv_lhs => rw [hSplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg β)
      have hDen : L_N + 1 ≠ 0 := by positivity
      calc
        L_N * dist x y ^ (1 - β)
          ≤ L_N * (ε / (2 * (L_N + 1))) := mul_le_mul_of_nonneg_left hPow_le hLN
        _ = (ε / 2) * (L_N / (L_N + 1)) := by field_simp [hDen]
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
            (by positivity)
        _ = ε / 2 := mul_one _
    have hCauchyTail : ∀ n₂ ≥ N₀,
        ‖(iteratedFDeriv ℝ m (g_n N₀) x - iteratedFDeriv ℝ m (g_n n₂) x) -
          (iteratedFDeriv ℝ m (g_n N₀) y - iteratedFDeriv ℝ m (g_n n₂) y)‖ ≤
          (ε / 2) * dist x y ^ β := by
      intro n₂ hn₂
      obtain ⟨J_d, M_d, H_d, hBd_d, hSum_d⟩ := hN₀ N₀ le_rfl n₂ hn₂
      have hH_le : H_d ≤ ε / 2 := by
        have hM_sum : 0 ≤ ∑ j ∈ Finset.range (m + 1), M_d j :=
          Finset.sum_nonneg fun j hj =>
            hBd_d.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        linarith
      have hDiff_cd : ContDiff ℝ ∞ (fun z => g_n N₀ z - g_n n₂ z) :=
        (hg_n N₀).sub (hg_n n₂)
      have hEq_d : EqOn (J_d.jet m) (iteratedFDeriv ℝ m (fun z => g_n N₀ z - g_n n₂ z))
          (closure (ball (0 : Cartesian) r)) :=
        eqOn_closedBall_of_closedPatchJets hr hDiff_cd J_d le_rfl
      have hxCl : x ∈ closure (ball (0 : Cartesian) r) := by rwa [closure_ball 0 hr.ne']
      have hyCl : y ∈ closure (ball (0 : Cartesian) r) := by rwa [closure_ball 0 hr.ne']
      have hSubZ (z : Cartesian) :
          iteratedFDeriv ℝ m (fun z => g_n N₀ z - g_n n₂ z) z =
            iteratedFDeriv ℝ m (g_n N₀) z - iteratedFDeriv ℝ m (g_n n₂) z :=
        congrFun (iteratedFDeriv_sub ((hg_n N₀).of_le (by simp)) ((hg_n n₂).of_le (by simp))) z
      have hInc := hBd_d.increment_le x hxCl y hyCl hxy
      rw [hEq_d hxCl, hEq_d hyCl, hSubZ x, hSubZ y] at hInc
      exact hInc.trans (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg β))
    have hPt (z : Cartesian) (hz : z ∈ closedBall (0 : Cartesian) r) :
        Tendsto (fun n₂ => iteratedFDeriv ℝ m (g_n n₂) z) atTop (nhds (J.jet m z)) := by
      rw [Metric.tendsto_nhds]
      intro η' hη'
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hTend) η' hη'] with n₂ hn₂
      rw [dist_comm]
      exact hn₂ z hz
    have hLimNorm : Tendsto (fun n₂ =>
        ‖(iteratedFDeriv ℝ m (g_n N₀) x - iteratedFDeriv ℝ m (g_n n₂) x) -
          (iteratedFDeriv ℝ m (g_n N₀) y - iteratedFDeriv ℝ m (g_n n₂) y)‖)
        atTop
        (nhds ‖(iteratedFDeriv ℝ m (g_n N₀) x - J.jet m x) -
          (iteratedFDeriv ℝ m (g_n N₀) y - J.jet m y)‖) :=
      ((tendsto_const_nhds.sub (hPt x hx)).sub (tendsto_const_nhds.sub (hPt y hy))).norm
    have hRem : ‖(iteratedFDeriv ℝ m (g_n N₀) x - J.jet m x) -
        (iteratedFDeriv ℝ m (g_n N₀) y - J.jet m y)‖ ≤ (ε / 2) * dist x y ^ β :=
      le_of_tendsto hLimNorm (eventually_atTop.mpr ⟨N₀, hCauchyTail⟩)
    calc
      ‖J.jet m x - J.jet m y‖
        = ‖(iteratedFDeriv ℝ m (g_n N₀) x - iteratedFDeriv ℝ m (g_n N₀) y) -
            ((iteratedFDeriv ℝ m (g_n N₀) x - J.jet m x) -
              (iteratedFDeriv ℝ m (g_n N₀) y - J.jet m y))‖ := by
          congr 1; abel
      _ ≤ ‖iteratedFDeriv ℝ m (g_n N₀) x - iteratedFDeriv ℝ m (g_n N₀) y‖ +
            ‖(iteratedFDeriv ℝ m (g_n N₀) x - J.jet m x) -
              (iteratedFDeriv ℝ m (g_n N₀) y - J.jet m y)‖ := norm_sub_le _ _
      _ ≤ L_N * dist x y + (ε / 2) * dist x y ^ β := add_le_add hLip hRem
      _ ≤ (ε / 2) * dist x y ^ β + (ε / 2) * dist x y ^ β := add_le_add hLipPow le_rfl
      _ = ε * dist x y ^ β := by ring

private theorem ae_eq_of_uniform_and_l2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {w : Cartesian → E}
    (hw_mem : MemLp w 2 (volume.restrict (ball (0 : Cartesian) R)))
    {w_n : ℕ → Cartesian → E} (hw_n_cont : ∀ n, ContinuousOn (w_n n) (closedBall (0 : Cartesian) r))
    {wr : Cartesian → E} (hwr_cont : ContinuousOn wr (closedBall (0 : Cartesian) r))
    (hUnif : TendstoUniformlyOn w_n wr atTop (closedBall (0 : Cartesian) r))
    (hL2 : Tendsto (fun n => l2Norm (ball (0 : Cartesian) r) (fun x => w_n n x - w x))
      atTop (nhds 0)) :
    wr =ᵐ[volume.restrict (ball (0 : Cartesian) r)] w := by
  let μ := volume.restrict (ball (0 : Cartesian) r)
  have hw_mem_r : MemLp w 2 μ :=
    hw_mem.mono_measure (Measure.restrict_mono (ball_subset_ball hrR.le) le_rfl)
  have hwr_meas : AEStronglyMeasurable wr μ :=
    (hwr_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hDiff_meas : AEStronglyMeasurable (fun x => wr x - w x) μ :=
    hwr_meas.sub hw_mem_r.aestronglyMeasurable
  have hZeroNorm : eLpNorm (fun x => wr x - w x) 2 μ = 0 := by
    refine le_antisymm ?_ (by simp)
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    let M_vol : ℝ := (μ univ ^ ((2 : ℝ)⁻¹)).toReal
    have hμ_lt : μ univ < ⊤ := by
      simpa only [μ, Measure.restrict_apply_univ] using measure_ball_lt_top (x := (0 : Cartesian)) (r := r)
    have hV_ne_top : μ univ ^ ((2 : ℝ)⁻¹) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hμ_lt.ne
    have hM_vol_nn : 0 ≤ M_vol := ENNReal.toReal_nonneg
    let δ₁ : ℝ := (δ : ℝ) / (2 * (M_vol + 1))
    have hδ₁_pos : 0 < δ₁ := div_pos hδ_pos (by positivity)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (show Tendsto (fun n => l2Norm (ball (0 : Cartesian) r)
        (fun x => w_n n x - w x)) atTop (nhds 0) from hL2)) ((δ : ℝ) / 2) (by positivity)
    have hUnif_ev := (Metric.tendstoUniformlyOn_iff.mp hUnif) δ₁ hδ₁_pos
    rw [eventually_atTop] at hUnif_ev
    obtain ⟨N₂, hN₂⟩ := hUnif_ev
    let n : ℕ := max N₁ N₂
    have hn₁ : N₁ ≤ n := le_max_left N₁ N₂
    have hn₂ : N₂ ≤ n := le_max_right N₁ N₂
    have hUnif_n : ∀ x ∈ ball (0 : Cartesian) r, ‖wr x - w_n n x‖ ≤ δ₁ := fun x hx => by
      simpa only [dist_eq_norm] using (hN₂ n hn₂ x (ball_subset_closedBall hx)).le
    have hAe_n : ∀ᵐ x ∂μ, ‖wr x - w_n n x‖ ≤ δ₁ :=
      (ae_restrict_mem measurableSet_ball).mono fun x hx => hUnif_n x hx
    have hE1 : eLpNorm (fun x => wr x - w_n n x) 2 μ ≤ ENNReal.ofReal ((δ : ℝ) / 2) := by
      have hPow := eLpNorm_le_of_ae_bound hAe_n (p := (2 : ENNReal))
      have hExp : (2 : ENNReal).toReal⁻¹ = (2 : ℝ)⁻¹ := by norm_num
      rw [hExp] at hPow
      refine hPow.trans ?_
      have hVol_eq : μ univ ^ ((2 : ℝ)⁻¹) = ENNReal.ofReal M_vol :=
        (ENNReal.ofReal_toReal hV_ne_top).symm
      rw [hVol_eq, ← ENNReal.ofReal_mul hM_vol_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hDen : M_vol + 1 ≠ 0 := by positivity
      calc
        M_vol * δ₁ = ((δ : ℝ) / 2) * (M_vol / (M_vol + 1)) := by
          dsimp [δ₁]; field_simp [hDen]
        _ ≤ ((δ : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
        _ = (δ : ℝ) / 2 := mul_one _
    have hwn_mem : MemLp (w_n n) 2 μ := by
      have : IsFiniteMeasure μ := ⟨hμ_lt⟩
      obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Cartesian) r).exists_isMaxOn
        ⟨0, mem_closedBall_self hr.le⟩ (hw_n_cont n).norm
      refine MemLp.of_bound ((hw_n_cont n).mono ball_subset_closedBall |>.aestronglyMeasurable
        measurableSet_ball) ‖w_n n x₀‖ ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hx₀ (ball_subset_closedBall hx)
    have hDiff_nw_mem : MemLp (fun x => w_n n x - w x) 2 μ := hwn_mem.sub hw_mem_r
    have hE2 : eLpNorm (fun x => w_n n x - w x) 2 μ ≤ ENNReal.ofReal ((δ : ℝ) / 2) := by
      have hL2_lt : l2Norm (ball (0 : Cartesian) r) (fun x => w_n n x - w x) < (δ : ℝ) / 2 := by
        have hD := hN₁ n hn₁
        have hNN : 0 ≤ l2Norm (ball (0 : Cartesian) r) (fun x => w_n n x - w x) :=
          ENNReal.toReal_nonneg
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hNN] at hD
      rw [← ENNReal.ofReal_toReal hDiff_nw_mem.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal hL2_lt.le
    have hEqSum : (fun x => wr x - w x) =
        (fun x => wr x - w_n n x) + (fun x => w_n n x - w x) := by
      ext x; simp [sub_add_sub_cancel]
    have hMeas1 : AEStronglyMeasurable (fun x => wr x - w_n n x) μ :=
      hwr_meas.sub ((hw_n_cont n).mono ball_subset_closedBall |>.aestronglyMeasurable measurableSet_ball)
    calc
      eLpNorm (fun x => wr x - w x) 2 μ
        = eLpNorm ((fun x => wr x - w_n n x) + (fun x => w_n n x - w x)) 2 μ := by rw [hEqSum]
      _ ≤ eLpNorm (fun x => wr x - w_n n x) 2 μ + eLpNorm (fun x => w_n n x - w x) 2 μ :=
          eLpNorm_add_le hMeas1 hDiff_nw_mem.aestronglyMeasurable (by norm_num)
      _ ≤ ENNReal.ofReal ((δ : ℝ) / 2) + ENNReal.ofReal ((δ : ℝ) / 2) := add_le_add hE1 hE2
      _ = ENNReal.ofReal ((δ : ℝ) / 2 + (δ : ℝ) / 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ = (0 : ENNReal) + (δ : ENNReal) := by
          have hSum : (δ : ℝ) / 2 + (δ : ℝ) / 2 = (δ : ℝ) := by ring
          rw [hSum, zero_add, ENNReal.ofReal_coe_nnreal]
  have hAeZero : (fun x => wr x - w x) =ᵐ[μ] 0 :=
    (eLpNorm_eq_zero_iff hDiff_meas (by norm_num)).mp hZeroNorm
  exact hAeZero.mono fun x hx => sub_eq_zero.mp hx

private theorem l2Norm_sub_le_add_of_ball {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) {w₁ w₂ w : Cartesian → E}
    (h1 : MemLp (fun x => w₁ x - w x) 2 (volume.restrict (ball (0 : Cartesian) s)))
    (h2 : MemLp (fun x => w₂ x - w x) 2 (volume.restrict (ball (0 : Cartesian) s))) :
    l2Norm (ball (0 : Cartesian) s) (fun x => w₁ x - w₂ x) ≤
      l2Norm (ball (0 : Cartesian) s) (fun x => w₁ x - w x) +
        l2Norm (ball (0 : Cartesian) s) (fun x => w₂ x - w x) := by
  let μ := volume.restrict (ball (0 : Cartesian) s)
  have hEq : (fun x => w₁ x - w₂ x) = (fun x => w₁ x - w x) + (-fun x => w₂ x - w x) := by
    ext x; simp [sub_eq_add_neg]
  have hTri : eLpNorm (fun x => w₁ x - w₂ x) 2 μ ≤
      eLpNorm (fun x => w₁ x - w x) 2 μ + eLpNorm (fun x => w₂ x - w x) 2 μ := by
    rw [hEq]
    calc
      eLpNorm ((fun x => w₁ x - w x) + (-fun x => w₂ x - w x)) 2 μ
        ≤ eLpNorm (fun x => w₁ x - w x) 2 μ + eLpNorm (-fun x => w₂ x - w x) 2 μ :=
          eLpNorm_add_le h1.aestronglyMeasurable h2.aestronglyMeasurable.neg (by norm_num)
      _ = eLpNorm (fun x => w₁ x - w x) 2 μ + eLpNorm (fun x => w₂ x - w x) 2 μ := by
          rw [eLpNorm_neg]
  dsimp only [l2Norm]
  calc
    (eLpNorm (fun x => w₁ x - w₂ x) 2 μ).toReal
      ≤ (eLpNorm (fun x => w₁ x - w x) 2 μ + eLpNorm (fun x => w₂ x - w x) 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_lt_top.ne, h2.eLpNorm_lt_top.ne⟩) hTri
    _ = (eLpNorm (fun x => w₁ x - w x) 2 μ).toReal +
          (eLpNorm (fun x => w₂ x - w x) 2 μ).toReal :=
        ENNReal.toReal_add h1.eLpNorm_lt_top.ne h2.eLpNorm_lt_top.ne

private theorem divergenceOf_sub (A B : Tensor) :
    divergenceOf (A - B) = divergenceOf A - divergenceOf B := by
  dsimp only [divergenceOf]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sub_apply]

private theorem stokes_diff_momentum {η R_max : ℝ} (_hRmax_pos : 0 < R_max)
    {u₁ u₂ f₁ f₂ : Cartesian → Cartesian} {p₁ p₂ : Cartesian → ℝ}
    {Φ₁ Φ₂ : Cartesian → Tensor}
    (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂)
    (hp₁ : ContDiff ℝ ∞ p₁) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂)
    (hM₁ : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Cartesian) R_max →
      ∫ x : Cartesian, frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x) + Φ₁ x) (fderiv ℝ ψ x) =
        ∫ x : Cartesian, inner ℝ (f₁ x) (ψ x))
    (hM₂ : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Cartesian) R_max →
      ∫ x : Cartesian, frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x) + Φ₂ x) (fderiv ℝ ψ x) =
        ∫ x : Cartesian, inner ℝ (f₂ x) (ψ x)) :
    ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Cartesian) R_max →
      ∫ x : Cartesian,
          frobeniusPairing
            (stress η (p₁ x - p₂ x) (fderiv ℝ (fun z => u₁ z - u₂ z) x) + (Φ₁ x - Φ₂ x))
            (fderiv ℝ ψ x) =
        ∫ x : Cartesian, inner ℝ (f₁ x - f₂ x) (ψ x) := by
  intro ψ hψ_cd _hψ_supp hψ_ball
  have hIntS (u' : Cartesian → Cartesian) (p' : Cartesian → ℝ) (Φ' : Cartesian → Tensor)
      (hu' : ContDiff ℝ ∞ u') (hp' : ContDiff ℝ ∞ p') (hΦ' : ContDiff ℝ ∞ Φ') :
      Integrable (fun x : Cartesian =>
        frobeniusPairing (stress η (p' x) (fderiv ℝ u' x) + Φ' x) (fderiv ℝ ψ x)) volume := by
    have hC : Continuous (fun x : Cartesian =>
        frobeniusPairing (stress η (p' x) (fderiv ℝ u' x) + Φ' x) (fderiv ℝ ψ x)) := by
      have hS1 : Continuous (fun x => stress η (p' x) (fderiv ℝ u' x)) := by
        have hEq : (fun x => stress η (p' x) (fderiv ℝ u' x)) =
            fun x => scalarToTensorCLM (p' x) + ((2 * η) • strainCLM) (fderiv ℝ u' x) :=
          funext fun x => stress_eq_linear η _ _
        rw [hEq]
        exact (scalarToTensorCLM.continuous.comp hp'.continuous).add
          (((2 * η) • strainCLM).continuous.comp (hu'.continuous_fderiv (by simp)))
      have hS : Continuous (fun x => stress η (p' x) (fderiv ℝ u' x) + Φ' x) := hS1.add hΦ'.continuous
      have hDψ : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv (by simp)
      refine continuous_finsetSum _ fun j _ => Continuous.inner ?_ ?_
      · exact (ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp hS
      · exact (ContinuousLinearMap.apply ℝ Cartesian (basisVec j)).continuous.comp hDψ
    have hSupp : HasCompactSupport (fun x : Cartesian =>
        frobeniusPairing (stress η (p' x) (fderiv ℝ u' x) + Φ' x) (fderiv ℝ ψ x)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cartesian) R_max)
        fun x hx => by
          by_contra hxc
          have h0 : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
            hxc (ball_subset_closedBall (hψ_ball (tsupport_fderiv_subset hm)))
          exact hx (by dsimp only; rw [h0]; simp [frobeniusPairing])
    exact hC.integrable_of_hasCompactSupport hSupp
  have hIntF (f' : Cartesian → Cartesian) (hf' : ContDiff ℝ ∞ f') :
      Integrable (fun x : Cartesian => inner ℝ (f' x) (ψ x)) volume := by
    have hC : Continuous (fun x : Cartesian => inner ℝ (f' x) (ψ x)) :=
      hf'.continuous.inner hψ_cd.continuous
    have hSupp : HasCompactSupport (fun x : Cartesian => inner ℝ (f' x) (ψ x)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cartesian) R_max)
        fun x hx => by
          by_contra hxc
          have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
            hxc (ball_subset_closedBall (hψ_ball hm))
          exact hx (by dsimp only; rw [h0, inner_zero_right])
    exact hC.integrable_of_hasCompactSupport hSupp
  have hLhsEq : (fun x : Cartesian =>
      frobeniusPairing
        (stress η (p₁ x - p₂ x) (fderiv ℝ (fun z => u₁ z - u₂ z) x) + (Φ₁ x - Φ₂ x))
        (fderiv ℝ ψ x)) =
      fun x =>
        frobeniusPairing (stress η (p₁ x) (fderiv ℝ u₁ x) + Φ₁ x) (fderiv ℝ ψ x) -
          frobeniusPairing (stress η (p₂ x) (fderiv ℝ u₂ x) + Φ₂ x) (fderiv ℝ ψ x) := by
    ext x
    have hFd : fderiv ℝ (fun z => u₁ z - u₂ z) x = fderiv ℝ u₁ x - fderiv ℝ u₂ x :=
      fderiv_sub (hu₁.differentiable (by simp) x) (hu₂.differentiable (by simp) x)
    have hS : stress η (p₁ x - p₂ x) (fderiv ℝ (fun z => u₁ z - u₂ z) x) + (Φ₁ x - Φ₂ x) =
        (stress η (p₁ x) (fderiv ℝ u₁ x) + Φ₁ x) -
          (stress η (p₂ x) (fderiv ℝ u₂ x) + Φ₂ x) := by
      rw [hFd, stress_eq_linear, stress_eq_linear, stress_eq_linear, map_sub, map_sub]
      abel
    rw [hS]
    exact (frobRightCLM (fderiv ℝ ψ x)).map_sub _ _
  have hRhsEq : (fun x : Cartesian => inner ℝ (f₁ x - f₂ x) (ψ x)) =
      fun x => inner ℝ (f₁ x) (ψ x) - inner ℝ (f₂ x) (ψ x) := by
    ext x; exact inner_sub_left _ _ _
  rw [hLhsEq, hRhsEq,
    integral_sub (hIntS u₁ p₁ Φ₁ hu₁ hp₁ hΦ₁) (hIntS u₂ p₂ Φ₂ hu₂ hp₂ hΦ₂),
    integral_sub (hIntF f₁ hf₁) (hIntF f₂ hf₂),
    hM₁ ψ hψ_cd _hψ_supp hψ_ball, hM₂ ψ hψ_cd _hψ_supp hψ_ball]

private theorem localStatement_interior_zero :
    ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 → ∀ (k : ℕ) (r R : ℝ), 0 < r → r < R →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
          (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
          (b : Cartesian → Cartesian) (Bf BΦ Bd Bb : ℝ),
          LocalWeakSolution η (ball (0 : Cartesian) R) (ball (0 : Cartesian) R)
            (fun _ _ => 0) u G p f Φ d b →
          ForceBound (ball (0 : Cartesian) R) β f Bf k →
          HolderData (ball (0 : Cartesian) R) Φ k β BΦ →
          HolderData (ball (0 : Cartesian) R) d k β Bd →
          0 ≤ Bb →
          ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ) (Bu Bp : ℝ),
            ur =ᵐ[volume.restrict (ball (0 : Cartesian) r)] u ∧
            pr =ᵐ[volume.restrict (ball (0 : Cartesian) r)] p ∧
            HolderData (ball (0 : Cartesian) r) ur (k + 1) β Bu ∧
            HolderData (ball (0 : Cartesian) r) pr k β Bp ∧
            Bu + Bp ≤ C * (Bf + BΦ + Bd + Bb +
              l2Norm (ball (0 : Cartesian) R) u + l2Norm (ball (0 : Cartesian) R) p) ∧
            (1 ≤ k → ForceLittle (ball (0 : Cartesian) R) β f k →
              LittleData (ball (0 : Cartesian) R) Φ k β →
              LittleData (ball (0 : Cartesian) R) d k β →
              LittleData (ball (0 : Cartesian) r) ur (k + 1) β ∧
                LittleData (ball (0 : Cartesian) r) pr k β) := by
  intro η β hη hβ₀ hβ₁ k r R hr hrR
  let R_max : ℝ := (r + R) / 2
  have hRmax_pos : 0 < R_max := by dsimp [R_max]; linarith
  have hrRmax : r < R_max := by dsimp [R_max]; linarith
  have hRmaxR : R_max < R := by dsimp [R_max]; linarith
  obtain ⟨C_sch, hC_sch0, hSch⟩ := smooth_interior_schauder k hη hβ₀ hβ₁ hr hrRmax
  refine ⟨3 * C_sch, by positivity, ?_⟩
  intro u G p f Φ d b Bf BΦ Bd Bb hSol hFB hΦB hdB hBb
  have hBf_nn : 0 ≤ Bf := by
    cases k with
    | zero => exact hFB.1
    | succ _m => exact holderData_nonneg hFB
  have hBΦ_nn : 0 ≤ BΦ := holderData_nonneg hΦB
  have hBd_nn : 0 ≤ Bd := holderData_nonneg hdB
  let ε : ℕ → ℝ := fun n => ((R - R_max) / 4) / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n => div_pos (by linarith) (by positivity)
  have hε_bd : ∀ n, ε n ≤ (R - R_max) / 4 := fun n =>
    div_le_self (by linarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hε_lim : Tendsto ε atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let u_n (n : ℕ) : Cartesian → Cartesian :=
    mollify volume (scaledBump (ε n)) ((ball (0 : Cartesian) R).indicator u)
  let p_n (n : ℕ) : Cartesian → ℝ :=
    mollify volume (scaledBump (ε n)) ((ball (0 : Cartesian) R).indicator p)
  let f_n (n : ℕ) : Cartesian → Cartesian :=
    mollify volume (scaledBump (ε n)) ((ball (0 : Cartesian) R).indicator f)
  let Φ_n (n : ℕ) : Cartesian → Tensor :=
    mollify volume (scaledBump (ε n)) ((ball (0 : Cartesian) R).indicator Φ)
  let d_n (n : ℕ) : Cartesian → ℝ :=
    mollify volume (scaledBump (ε n)) ((ball (0 : Cartesian) R).indicator d)
  have hu_int := integrableOn_ball_of_memLp hSol.velocity_memLp
  have hp_int := integrableOn_ball_of_memLp hSol.pressure_memLp
  have hf_int := integrable_indicator_ball_of_forceBound k hFB
  have hΦ_int := integrable_indicator_ball_of_holderData hΦB
  have hd_int := integrable_indicator_ball_of_holderData hdB
  have hu_cd (n : ℕ) : ContDiff ℝ ∞ (u_n n) :=
    contDiff_mollify volume (scaledBump_contDiff (ε n))
      (scaledBump_hasCompactSupport (hε_pos n)) hu_int.locallyIntegrable
  have hp_cd (n : ℕ) : ContDiff ℝ ∞ (p_n n) :=
    contDiff_mollify volume (scaledBump_contDiff (ε n))
      (scaledBump_hasCompactSupport (hε_pos n)) hp_int.locallyIntegrable
  have hf_cd (n : ℕ) : ContDiff ℝ ∞ (f_n n) :=
    contDiff_mollify volume (scaledBump_contDiff (ε n))
      (scaledBump_hasCompactSupport (hε_pos n)) hf_int.locallyIntegrable
  have hΦ_cd (n : ℕ) : ContDiff ℝ ∞ (Φ_n n) :=
    contDiff_mollify volume (scaledBump_contDiff (ε n))
      (scaledBump_hasCompactSupport (hε_pos n)) hΦ_int.locallyIntegrable
  have hd_cd (n : ℕ) : ContDiff ℝ ∞ (d_n n) :=
    contDiff_mollify volume (scaledBump_contDiff (ε n))
      (scaledBump_hasCompactSupport (hε_pos n)) hd_int.locallyIntegrable
  have hWeak_n (n : ℕ) :=
    mollify_weak_stokes_on_ball hRmax_pos hRmaxR (hε_pos n) (hε_bd n) hSol hFB hΦB hdB
  have hu_mem_n (n : ℕ) : MemLp (u_n n) 2 (volume.restrict (ball (0 : Cartesian) R_max)) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Cartesian) R_max)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using
        measure_ball_lt_top (x := (0 : Cartesian)) (r := R_max)⟩
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Cartesian) R_max).exists_isMaxOn
      ⟨0, mem_closedBall_self hRmax_pos.le⟩ (hu_cd n).continuous.norm.continuousOn
    refine MemLp.of_bound ((hu_cd n).continuous.aestronglyMeasurable) ‖u_n n x₀‖ ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hx₀ (ball_subset_closedBall hx)
  have hp_mem_n (n : ℕ) : MemLp (p_n n) 2 (volume.restrict (ball (0 : Cartesian) R_max)) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Cartesian) R_max)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using
        measure_ball_lt_top (x := (0 : Cartesian)) (r := R_max)⟩
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Cartesian) R_max).exists_isMaxOn
      ⟨0, mem_closedBall_self hRmax_pos.le⟩ (hp_cd n).continuous.norm.continuousOn
    refine MemLp.of_bound ((hp_cd n).continuous.aestronglyMeasurable) ‖p_n n x₀‖ ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hx₀ (ball_subset_closedBall hx)
  have hFB_n (n : ℕ) : ForceBound (ball (0 : Cartesian) R_max) β (f_n n) Bf k :=
    mollify_forceBound hRmax_pos hRmaxR (hε_pos n) (hε_bd n) hβ₀.le hβ₁.le k hFB
  have hΦB_n (n : ℕ) : HolderData (ball (0 : Cartesian) R_max) (Φ_n n) k β BΦ :=
    mollify_holderData hRmax_pos hRmaxR (hε_pos n) (hε_bd n) hβ₀.le hβ₁.le hΦB
  have hdB_n (n : ℕ) : HolderData (ball (0 : Cartesian) R_max) (d_n n) k β Bd :=
    mollify_holderData hRmax_pos hRmaxR (hε_pos n) (hε_bd n) hβ₀.le hβ₁.le hdB
  let B_unif : ℝ := (3 * C_sch) * (Bf + BΦ + Bd + Bb +
    l2Norm (ball (0 : Cartesian) R) u + l2Norm (ball (0 : Cartesian) R) p)
  have hSch_n (n : ℕ) :
      (jetsBall (u_n n) (k + 1) r (hu_cd n)).holderNorm β +
        (jetsBall (p_n n) k r (hp_cd n)).holderNorm β ≤ B_unif := by
    have h1 := hSch (hu_cd n) (hp_cd n) (hf_cd n) (hΦ_cd n) (hd_cd n)
      (hu_mem_n n) (hp_mem_n n) (hWeak_n n).1 (hWeak_n n).2 (hFB_n n) (hΦB_n n) (hdB_n n)
    have hL2u : l2Norm (ball (0 : Cartesian) R_max) (u_n n) ≤ 3 * l2Norm (ball (0 : Cartesian) R) u :=
      l2Norm_mollify_ball_le (hε_pos n) hSol.velocity_memLp
    have hL2p : l2Norm (ball (0 : Cartesian) R_max) (p_n n) ≤ 3 * l2Norm (ball (0 : Cartesian) R) p :=
      l2Norm_mollify_ball_le (hε_pos n) hSol.pressure_memLp
    have hSumLe : Bf + BΦ + Bd + l2Norm (ball (0 : Cartesian) R_max) (u_n n) +
        l2Norm (ball (0 : Cartesian) R_max) (p_n n) ≤
        3 * (Bf + BΦ + Bd + Bb + l2Norm (ball (0 : Cartesian) R) u +
          l2Norm (ball (0 : Cartesian) R) p) := by
      linarith [hBf_nn, hBΦ_nn, hBd_nn, hBb, hL2u, hL2p]
    calc
      (jetsBall (u_n n) (k + 1) r (hu_cd n)).holderNorm β +
          (jetsBall (p_n n) k r (hp_cd n)).holderNorm β
        ≤ C_sch * (Bf + BΦ + Bd + l2Norm (ball (0 : Cartesian) R_max) (u_n n) +
            l2Norm (ball (0 : Cartesian) R_max) (p_n n)) := h1
      _ ≤ C_sch * (3 * (Bf + BΦ + Bd + Bb + l2Norm (ball (0 : Cartesian) R) u +
            l2Norm (ball (0 : Cartesian) R) p)) := mul_le_mul_of_nonneg_left hSumLe hC_sch0
      _ = B_unif := by dsimp [B_unif]; ring
  have hBunif_nn : 0 ≤ B_unif :=
    (add_nonneg (holderNorm_jetsBall_nonneg (u_n 0) (k + 1) (hu_cd 0))
      (holderNorm_jetsBall_nonneg (p_n 0) k (hp_cd 0))).trans (hSch_n 0)
  have hu_hn_le (n : ℕ) : (jetsBall (u_n n) (k + 1) r (hu_cd n)).holderNorm β ≤ B_unif :=
    (le_add_of_nonneg_right (holderNorm_jetsBall_nonneg (p_n n) k (hp_cd n))).trans (hSch_n n)
  have hp_hn_le (n : ℕ) : (jetsBall (p_n n) k r (hp_cd n)).holderNorm β ≤ B_unif :=
    (le_add_of_nonneg_left (holderNorm_jetsBall_nonneg (u_n n) (k + 1) (hu_cd n))).trans (hSch_n n)
  let F : ℕ → Cartesian → PackJet k := fun n x =>
    (fun j => iteratedFDeriv ℝ j.1 (u_n n) x,
      fun j => iteratedFDeriv ℝ j.1 (p_n n) x,
      fun j => (jetsBall (u_n n) (k + 1) r (hu_cd n)).jetSup j.1,
      (jetsBall (u_n n) (k + 1) r (hu_cd n)).holderSeminorm β,
      fun j => (jetsBall (p_n n) k r (hp_cd n)).jetSup j.1,
      (jetsBall (p_n n) k r (hp_cd n)).holderSeminorm β)
  have hF_cont (n : ℕ) : ContinuousOn (F n) (closedBall (0 : Cartesian) r) := by
    refine Continuous.continuousOn ?_
    refine Continuous.prodMk (continuous_pi fun j => (hu_cd n).continuous_iteratedFDeriv (by simp)) ?_
    refine Continuous.prodMk (continuous_pi fun j => (hp_cd n).continuous_iteratedFDeriv (by simp)) ?_
    exact continuous_const
  have hF_bdd : ∃ M : ℝ, ∀ n, ∀ x ∈ closedBall (0 : Cartesian) r, ‖F n x‖ ≤ M := by
    refine ⟨B_unif, fun n x hx => ?_⟩
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hBunif_nn]
      intro j
      exact (norm_iteratedFDeriv_le_holderNorm hr hβ₀.le hβ₁.le (hu_cd n)
        (Nat.le_of_lt_succ j.isLt) hx).trans (hu_hn_le n)
    · rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg hBunif_nn]
        intro j
        exact (norm_iteratedFDeriv_le_holderNorm hr hβ₀.le hβ₁.le (hp_cd n)
          (Nat.le_of_lt_succ j.isLt) hx).trans (hp_hn_le n)
      · rw [Prod.norm_def]
        refine max_le ?_ ?_
        · rw [pi_norm_le_iff_of_nonneg hBunif_nn]
          intro j
          have hLe : (jetsBall (u_n n) (k + 1) r (hu_cd n)).jetSup j.1 ≤
              (jetsBall (u_n n) (k + 1) r (hu_cd n)).holderNorm β :=
            (Finset.single_le_sum (fun i _ => jetSup_jetsBall_nonneg (u_n n) (k + 1) (hu_cd n) i)
              (Finset.mem_range.mpr j.isLt)).trans
              (le_add_of_nonneg_right (holderSeminorm_jetsBall_nonneg (u_n n) (k + 1) (hu_cd n)))
          rw [Real.norm_of_nonneg (jetSup_jetsBall_nonneg (u_n n) (k + 1) (hu_cd n) j.1)]
          exact hLe.trans (hu_hn_le n)
        · rw [Prod.norm_def]
          refine max_le ?_ ?_
          · rw [Real.norm_of_nonneg (holderSeminorm_jetsBall_nonneg (u_n n) (k + 1) (hu_cd n))]
            exact (holderSeminorm_le_holderNorm (u_n n) (k + 1) r β (hu_cd n)).trans (hu_hn_le n)
          · rw [Prod.norm_def]
            refine max_le ?_ ?_
            · rw [pi_norm_le_iff_of_nonneg hBunif_nn]
              intro j
              have hLe : (jetsBall (p_n n) k r (hp_cd n)).jetSup j.1 ≤
                  (jetsBall (p_n n) k r (hp_cd n)).holderNorm β :=
                (Finset.single_le_sum (fun i _ => jetSup_jetsBall_nonneg (p_n n) k (hp_cd n) i)
                  (Finset.mem_range.mpr j.isLt)).trans
                  (le_add_of_nonneg_right (holderSeminorm_jetsBall_nonneg (p_n n) k (hp_cd n)))
              rw [Real.norm_of_nonneg (jetSup_jetsBall_nonneg (p_n n) k (hp_cd n) j.1)]
              exact hLe.trans (hp_hn_le n)
            · rw [Real.norm_of_nonneg (holderSeminorm_jetsBall_nonneg (p_n n) k (hp_cd n))]
              exact (holderSeminorm_le_holderNorm (p_n n) k r β (hp_cd n)).trans (hp_hn_le n)
  have hF_equi : Equicontinuous (fun n (x : closedBall (0 : Cartesian) r) => F n x) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro δ hδ
    let γ : ℝ := min 1 (min (δ / (2 * (B_unif + 1))) ((δ / (2 * (B_unif + 1))) ^ (1 / β)))
    have hγ_pos : 0 < γ := lt_min one_pos (lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
    refine ⟨γ, hγ_pos, fun x hx n => ?_⟩
    have hx_dist : dist x.1 x₀.1 ≤ γ := hx.le
    have hDist1 : B_unif * dist x₀.1 x.1 ≤ δ / 2 := by
      rw [dist_comm]
      have h1 : dist x.1 x₀.1 ≤ δ / (2 * (B_unif + 1)) := hx_dist.trans (min_le_right _ _ |>.trans (min_le_left _ _))
      have hDen : B_unif + 1 ≠ 0 := by positivity
      calc
        B_unif * dist x.1 x₀.1 ≤ B_unif * (δ / (2 * (B_unif + 1))) :=
          mul_le_mul_of_nonneg_left h1 hBunif_nn
        _ = (δ / 2) * (B_unif / (B_unif + 1)) := by field_simp [hDen]
        _ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
            (by positivity)
        _ = δ / 2 := mul_one _
    have hDistPow : B_unif * dist x₀.1 x.1 ^ β ≤ δ / 2 := by
      rw [dist_comm]
      have h1 : dist x.1 x₀.1 ≤ (δ / (2 * (B_unif + 1))) ^ (1 / β) :=
        hx_dist.trans (min_le_right _ _ |>.trans (min_le_right _ _))
      have hPow : dist x.1 x₀.1 ^ β ≤ δ / (2 * (B_unif + 1)) := by
        have hR := Real.rpow_le_rpow dist_nonneg h1 hβ₀.le
        have hInv : ((δ / (2 * (B_unif + 1))) ^ (1 / β)) ^ β = δ / (2 * (B_unif + 1)) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₀.ne', Real.rpow_one]
        rwa [hInv] at hR
      have hDen : B_unif + 1 ≠ 0 := by positivity
      calc
        B_unif * dist x.1 x₀.1 ^ β ≤ B_unif * (δ / (2 * (B_unif + 1))) :=
          mul_le_mul_of_nonneg_left hPow hBunif_nn
        _ = (δ / 2) * (B_unif / (B_unif + 1)) := by field_simp [hDen]
        _ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
            (by positivity)
        _ = δ / 2 := mul_one _
    have hNorm_le : ‖F n x₀.1 - F n x.1‖ ≤ δ / 2 := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        by_cases hj : j.1 < k + 1
        · have hLip := norm_iteratedFDeriv_sub_le_of_closedBall (hu_cd n) (j := j.1)
            (M := B_unif) (fun z hz => (norm_iteratedFDeriv_le_holderNorm hr hβ₀.le hβ₁.le (hu_cd n)
              hj hz).trans (hu_hn_le n)) x₀.2 x.2
          exact hLip.trans hDist1
        · have hjEq : j.1 = k + 1 := Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (not_lt.mp hj)
          have hInc := norm_iteratedFDeriv_sub_le_holderNorm hr hβ₀.le hβ₁.le (hu_cd n)
            (m := k + 1) x₀.2 x.2
          have hSub_le : ‖iteratedFDeriv ℝ j.1 (u_n n) x₀.1 - iteratedFDeriv ℝ j.1 (u_n n) x.1‖ ≤
              (jetsBall (u_n n) (k + 1) r (hu_cd n)).holderNorm β * dist x₀.1 x.1 ^ β := by
            rw [hjEq]
            exact hInc
          exact (hSub_le.trans (mul_le_mul_of_nonneg_right (hu_hn_le n)
            (Real.rpow_nonneg dist_nonneg β))).trans hDistPow
      · rw [Prod.norm_def]
        refine max_le ?_ ?_
        · rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro j
          by_cases hj : j.1 < k
          · have hLip := norm_iteratedFDeriv_sub_le_of_closedBall (hp_cd n) (j := j.1)
              (M := B_unif) (fun z hz => (norm_iteratedFDeriv_le_holderNorm hr hβ₀.le hβ₁.le (hp_cd n)
                hj hz).trans (hp_hn_le n)) x₀.2 x.2
            exact hLip.trans hDist1
          · have hjEq : j.1 = k := Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (not_lt.mp hj)
            have hInc := norm_iteratedFDeriv_sub_le_holderNorm hr hβ₀.le hβ₁.le (hp_cd n)
              (m := k) x₀.2 x.2
            have hSub_le : ‖iteratedFDeriv ℝ j.1 (p_n n) x₀.1 - iteratedFDeriv ℝ j.1 (p_n n) x.1‖ ≤
                (jetsBall (p_n n) k r (hp_cd n)).holderNorm β * dist x₀.1 x.1 ^ β := by
              rw [hjEq]
              exact hInc
            exact (hSub_le.trans (mul_le_mul_of_nonneg_right (hp_hn_le n)
              (Real.rpow_nonneg dist_nonneg β))).trans hDistPow
        · simp only [F, Prod.snd_sub, sub_self, norm_zero]
          positivity
    rw [dist_eq_norm]
    exact hNorm_le.trans_lt (by linarith)
  obtain ⟨F_lim, φ, hφ_mono, hF_lim_cont, hF_lim_tend⟩ :=
    @exists_uniform_subseq_on_closedBall (PackJet k) _ _ (finDim_packJet k) r hr F
      hF_cont hF_bdd hF_equi
  let Fu_lim : ∀ j : ℕ, Cartesian → SpatialJet Cartesian Cartesian j := fun j x =>
    if hj : j < k + 2 then (F_lim x).1 ⟨j, hj⟩ else 0
  let Fp_lim : ∀ j : ℕ, Cartesian → SpatialJet Cartesian ℝ j := fun j x =>
    if hj : j < k + 1 then (F_lim x).2.1 ⟨j, hj⟩ else 0
  have hFu_cont : ∀ j ≤ k + 1, ContinuousOn (Fu_lim j) (closedBall (0 : Cartesian) r) := by
    intro j hj
    have hj_lt : j < k + 2 := Nat.lt_succ_of_le hj
    have hComp : ContinuousOn (fun x => (F_lim x).1 ⟨j, hj_lt⟩) (closedBall (0 : Cartesian) r) := by
      change ContinuousOn ((fun z : PackJet k => z.1 ⟨j, hj_lt⟩) ∘ F_lim) (closedBall (0 : Cartesian) r)
      exact ((continuous_apply (⟨j, hj_lt⟩ : Fin (k + 2))).comp continuous_fst).comp_continuousOn hF_lim_cont
    refine hComp.congr fun x _ => ?_
    dsimp only [Fu_lim]
    split_ifs
    rfl
  have hFp_cont : ∀ j ≤ k, ContinuousOn (Fp_lim j) (closedBall (0 : Cartesian) r) := by
    intro j hj
    have hj_lt : j < k + 1 := Nat.lt_succ_of_le hj
    have hComp : ContinuousOn (fun x => (F_lim x).2.1 ⟨j, hj_lt⟩) (closedBall (0 : Cartesian) r) := by
      change ContinuousOn ((fun z : PackJet k => z.2.1 ⟨j, hj_lt⟩) ∘ F_lim) (closedBall (0 : Cartesian) r)
      exact ((continuous_apply (⟨j, hj_lt⟩ : Fin (k + 1))).comp
        (continuous_fst.comp continuous_snd)).comp_continuousOn hF_lim_cont
    refine hComp.congr fun x _ => ?_
    dsimp only [Fp_lim]
    split_ifs
    rfl
  have hFu_tend : ∀ j ≤ k + 1,
      TendstoUniformlyOn (fun n => iteratedFDeriv ℝ j (u_n (φ n))) (Fu_lim j) atTop
        (closedBall (0 : Cartesian) r) := by
    intro j hj
    have hj_lt : j < k + 2 := Nat.lt_succ_of_le hj
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hF_lim_tend) δ hδ] with n hn x hx
    have hN := hn x hx
    rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub] at hN
    have hD1 : dist (F_lim x).1 (F (φ n) x).1 < δ := by
      rw [dist_eq_norm]
      exact (le_max_left _ _).trans_lt hN
    have hD2 : dist ((F_lim x).1 ⟨j, hj_lt⟩) ((F (φ n) x).1 ⟨j, hj_lt⟩) ≤
        dist (F_lim x).1 (F (φ n) x).1 := by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_le_pi_norm ((F_lim x).1 - (F (φ n) x).1) ⟨j, hj_lt⟩
    dsimp only [Fu_lim]
    split_ifs
    exact hD2.trans_lt hD1
  have hFp_tend : ∀ j ≤ k,
      TendstoUniformlyOn (fun n => iteratedFDeriv ℝ j (p_n (φ n))) (Fp_lim j) atTop
        (closedBall (0 : Cartesian) r) := by
    intro j hj
    have hj_lt : j < k + 1 := Nat.lt_succ_of_le hj
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hF_lim_tend) δ hδ] with n hn x hx
    have hN := hn x hx
    rw [dist_eq_norm, Prod.norm_def, Prod.snd_sub, Prod.norm_def, Prod.fst_sub] at hN
    have hD1 : dist (F_lim x).2.1 (F (φ n) x).2.1 < δ := by
      rw [dist_eq_norm]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
    have hD2 : dist ((F_lim x).2.1 ⟨j, hj_lt⟩) ((F (φ n) x).2.1 ⟨j, hj_lt⟩) ≤
        dist (F_lim x).2.1 (F (φ n) x).2.1 := by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_le_pi_norm ((F_lim x).2.1 - (F (φ n) x).2.1) ⟨j, hj_lt⟩
    dsimp only [Fp_lim]
    split_ifs
    exact hD2.trans_lt hD1
  obtain ⟨Ju, hJu_eq⟩ := jets_from_uniform_limit hr (k + 1) (fun n => u_n (φ n))
    (fun n => hu_cd (φ n)) Fu_lim hFu_cont hFu_tend
  obtain ⟨Jp, hJp_eq⟩ := jets_from_uniform_limit hr k (fun n => p_n (φ n))
    (fun n => hp_cd (φ n)) Fp_lim hFp_cont hFp_tend
  let ur : Cartesian → Cartesian := fun x => Fu_lim 0 x Fin.elim0
  let pr : Cartesian → ℝ := fun x => Fp_lim 0 x Fin.elim0
  let M_u_lim : ℕ → ℝ := fun j => if hj : j < k + 2 then (F_lim 0).2.2.1 ⟨j, hj⟩ else 0
  let H_u_lim : ℝ := (F_lim 0).2.2.2.1
  let M_p_lim : ℕ → ℝ := fun j => if hj : j < k + 1 then (F_lim 0).2.2.2.2.1 ⟨j, hj⟩ else 0
  let H_p_lim : ℝ := (F_lim 0).2.2.2.2.2
  have hF0_lim : Tendsto (fun n => F (φ n) 0) atTop (nhds (F_lim 0)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hF_lim_tend) δ hδ] with n hn
    rw [dist_comm]
    exact hn 0 (mem_closedBall_self hr.le)
  have hMu_tend (j : ℕ) (hj : j ≤ k + 1) :
      Tendsto (fun n => (jetsBall (u_n (φ n)) (k + 1) r (hu_cd (φ n))).jetSup j)
        atTop (nhds (M_u_lim j)) := by
    have hj_lt : j < k + 2 := Nat.lt_succ_of_le hj
    have hC : Continuous (fun z : PackJet k => z.2.2.1 ⟨j, hj_lt⟩) :=
      (continuous_apply (⟨j, hj_lt⟩ : Fin (k + 2))).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have hT := hC.continuousAt.tendsto.comp hF0_lim
    have hEq : M_u_lim j = (F_lim 0).2.2.1 ⟨j, hj_lt⟩ := by
      dsimp only [M_u_lim]
      split_ifs
      rfl
    rw [hEq]
    exact hT
  have hHu_tend :
      Tendsto (fun n => (jetsBall (u_n (φ n)) (k + 1) r (hu_cd (φ n))).holderSeminorm β)
        atTop (nhds H_u_lim) := by
    have hC : Continuous (fun z : PackJet k => z.2.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    exact hC.continuousAt.tendsto.comp hF0_lim
  have hMp_tend (j : ℕ) (hj : j ≤ k) :
      Tendsto (fun n => (jetsBall (p_n (φ n)) k r (hp_cd (φ n))).jetSup j)
        atTop (nhds (M_p_lim j)) := by
    have hj_lt : j < k + 1 := Nat.lt_succ_of_le hj
    have hC : Continuous (fun z : PackJet k => z.2.2.2.2.1 ⟨j, hj_lt⟩) :=
      (continuous_apply (⟨j, hj_lt⟩ : Fin (k + 1))).comp
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    have hT := hC.continuousAt.tendsto.comp hF0_lim
    have hEq : M_p_lim j = (F_lim 0).2.2.2.2.1 ⟨j, hj_lt⟩ := by
      dsimp only [M_p_lim]
      split_ifs
      rfl
    rw [hEq]
    exact hT
  have hHp_tend :
      Tendsto (fun n => (jetsBall (p_n (φ n)) k r (hp_cd (φ n))).holderSeminorm β)
        atTop (nhds H_p_lim) := by
    have hC : Continuous (fun z : PackJet k => z.2.2.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    exact hC.continuousAt.tendsto.comp hF0_lim
  have hJu_bd : Ju.HolderBound β M_u_lim H_u_lim := by
    refine ⟨fun j hj => ge_of_tendsto (hMu_tend j hj) (Eventually.of_forall fun n =>
        jetSup_jetsBall_nonneg (u_n (φ n)) (k + 1) (hu_cd (φ n)) j),
      ge_of_tendsto hHu_tend (Eventually.of_forall fun n =>
        holderSeminorm_jetsBall_nonneg (u_n (φ n)) (k + 1) (hu_cd (φ n))),
      ?_, ?_⟩
    · intro j hj x hx
      rw [closure_ball 0 hr.ne'] at hx
      rw [hJu_eq j hj x hx]
      have hJet_tend : Tendsto (fun n => ‖iteratedFDeriv ℝ j (u_n (φ n)) x‖) atTop
          (nhds ‖Fu_lim j x‖) := by
        have hPt : Tendsto (fun n => iteratedFDeriv ℝ j (u_n (φ n)) x) atTop (nhds (Fu_lim j x)) := by
          rw [Metric.tendsto_nhds]
          intro δ hδ
          filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFu_tend j hj)) δ hδ] with n hn
          rw [dist_comm]
          exact hn x hx
        exact hPt.norm
      refine le_of_tendsto_of_tendsto hJet_tend (hMu_tend j hj) (Eventually.of_forall fun n => ?_)
      exact (holderBound_jetsBall (u_n (φ n)) (k + 1) hr hβ₀.le hβ₁.le (hu_cd (φ n))).jet_le
        j hj x (by rwa [closure_ball 0 hr.ne'])
    · intro x hx y hy hxy
      rw [closure_ball 0 hr.ne'] at hx hy
      rw [hJu_eq (k + 1) le_rfl x hx, hJu_eq (k + 1) le_rfl y hy]
      have hPtx : Tendsto (fun n => iteratedFDeriv ℝ (k + 1) (u_n (φ n)) x) atTop
          (nhds (Fu_lim (k + 1) x)) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFu_tend (k + 1) le_rfl)) δ hδ] with n hn
        rw [dist_comm]
        exact hn x hx
      have hPty : Tendsto (fun n => iteratedFDeriv ℝ (k + 1) (u_n (φ n)) y) atTop
          (nhds (Fu_lim (k + 1) y)) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFu_tend (k + 1) le_rfl)) δ hδ] with n hn
        rw [dist_comm]
        exact hn y hy
      refine le_of_tendsto_of_tendsto (hPtx.sub hPty).norm
        (hHu_tend.mul_const (dist x y ^ β)) (Eventually.of_forall fun n => ?_)
      exact (holderBound_jetsBall (u_n (φ n)) (k + 1) hr hβ₀.le hβ₁.le (hu_cd (φ n))).increment_le
        x (by rwa [closure_ball 0 hr.ne']) y (by rwa [closure_ball 0 hr.ne']) hxy
  have hJp_bd : Jp.HolderBound β M_p_lim H_p_lim := by
    refine ⟨fun j hj => ge_of_tendsto (hMp_tend j hj) (Eventually.of_forall fun n =>
        jetSup_jetsBall_nonneg (p_n (φ n)) k (hp_cd (φ n)) j),
      ge_of_tendsto hHp_tend (Eventually.of_forall fun n =>
        holderSeminorm_jetsBall_nonneg (p_n (φ n)) k (hp_cd (φ n))),
      ?_, ?_⟩
    · intro j hj x hx
      rw [closure_ball 0 hr.ne'] at hx
      rw [hJp_eq j hj x hx]
      have hPt : Tendsto (fun n => iteratedFDeriv ℝ j (p_n (φ n)) x) atTop (nhds (Fp_lim j x)) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFp_tend j hj)) δ hδ] with n hn
        rw [dist_comm]
        exact hn x hx
      refine le_of_tendsto_of_tendsto hPt.norm (hMp_tend j hj) (Eventually.of_forall fun n => ?_)
      exact (holderBound_jetsBall (p_n (φ n)) k hr hβ₀.le hβ₁.le (hp_cd (φ n))).jet_le
        j hj x (by rwa [closure_ball 0 hr.ne'])
    · intro x hx y hy hxy
      rw [closure_ball 0 hr.ne'] at hx hy
      rw [hJp_eq k le_rfl x hx, hJp_eq k le_rfl y hy]
      have hPtx : Tendsto (fun n => iteratedFDeriv ℝ k (p_n (φ n)) x) atTop (nhds (Fp_lim k x)) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFp_tend k le_rfl)) δ hδ] with n hn
        rw [dist_comm]
        exact hn x hx
      have hPty : Tendsto (fun n => iteratedFDeriv ℝ k (p_n (φ n)) y) atTop (nhds (Fp_lim k y)) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFp_tend k le_rfl)) δ hδ] with n hn
        rw [dist_comm]
        exact hn y hy
      refine le_of_tendsto_of_tendsto (hPtx.sub hPty).norm
        (hHp_tend.mul_const (dist x y ^ β)) (Eventually.of_forall fun n => ?_)
      exact (holderBound_jetsBall (p_n (φ n)) k hr hβ₀.le hβ₁.le (hp_cd (φ n))).increment_le
        x (by rwa [closure_ball 0 hr.ne']) y (by rwa [closure_ball 0 hr.ne']) hxy
  let Bu : ℝ := (∑ j ∈ Finset.range (k + 2), M_u_lim j) + H_u_lim
  let Bp : ℝ := (∑ j ∈ Finset.range (k + 1), M_p_lim j) + H_p_lim
  have hSumTend : Tendsto (fun n =>
      ((jetsBall (u_n (φ n)) (k + 1) r (hu_cd (φ n))).holderNorm β +
        (jetsBall (p_n (φ n)) k r (hp_cd (φ n))).holderNorm β))
      atTop (nhds (Bu + Bp)) := by
    have hSu := (tendsto_finsetSum (Finset.range (k + 2)) fun j hj =>
      hMu_tend j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).add hHu_tend
    have hSp := (tendsto_finsetSum (Finset.range (k + 1)) fun j hj =>
      hMp_tend j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).add hHp_tend
    exact hSu.add hSp
  have hB_le : Bu + Bp ≤ B_unif :=
    le_of_tendsto hSumTend (Eventually.of_forall fun n => hSch_n (φ n))
  have hur_cont : ContinuousOn ur (closedBall (0 : Cartesian) r) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) Cartesian Fin.elim0).continuous.comp_continuousOn
      (hFu_cont 0 (Nat.zero_le _))
  have hpr_cont : ContinuousOn pr (closedBall (0 : Cartesian) r) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) ℝ Fin.elim0).continuous.comp_continuousOn
      (hFp_cont 0 (Nat.zero_le _))
  have hur_unif : TendstoUniformlyOn (fun n => u_n (φ n)) ur atTop (closedBall (0 : Cartesian) r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFu_tend 0 (Nat.zero_le _))) δ hδ] with n hn x hx
    have hD := hn x hx
    have hVal : u_n (φ n) x = iteratedFDeriv ℝ 0 (u_n (φ n)) x Fin.elim0 :=
      (iteratedFDeriv_zero_apply Fin.elim0).symm
    rw [dist_eq_norm, hVal]
    change ‖ur x - iteratedFDeriv ℝ 0 (u_n (φ n)) x Fin.elim0‖ < δ
    have hEq : ur x - iteratedFDeriv ℝ 0 (u_n (φ n)) x Fin.elim0 =
        (Fu_lim 0 x - iteratedFDeriv ℝ 0 (u_n (φ n)) x) Fin.elim0 := rfl
    rw [hEq]
    have hNorm : ‖(Fu_lim 0 x - iteratedFDeriv ℝ 0 (u_n (φ n)) x) Fin.elim0‖ ≤
        ‖Fu_lim 0 x - iteratedFDeriv ℝ 0 (u_n (φ n)) x‖ :=
      (le_of_eq (by simp)).trans'
        ((Fu_lim 0 x - iteratedFDeriv ℝ 0 (u_n (φ n)) x).le_opNorm Fin.elim0)
    rw [dist_eq_norm] at hD
    exact hNorm.trans_lt hD
  have hpr_unif : TendstoUniformlyOn (fun n => p_n (φ n)) pr atTop (closedBall (0 : Cartesian) r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFp_tend 0 (Nat.zero_le _))) δ hδ] with n hn x hx
    have hD := hn x hx
    have hVal : p_n (φ n) x = iteratedFDeriv ℝ 0 (p_n (φ n)) x Fin.elim0 :=
      (iteratedFDeriv_zero_apply Fin.elim0).symm
    rw [dist_eq_norm, hVal]
    change ‖pr x - iteratedFDeriv ℝ 0 (p_n (φ n)) x Fin.elim0‖ < δ
    have hEq : pr x - iteratedFDeriv ℝ 0 (p_n (φ n)) x Fin.elim0 =
        (Fp_lim 0 x - iteratedFDeriv ℝ 0 (p_n (φ n)) x) Fin.elim0 := rfl
    rw [hEq]
    have hNorm : ‖(Fp_lim 0 x - iteratedFDeriv ℝ 0 (p_n (φ n)) x) Fin.elim0‖ ≤
        ‖Fp_lim 0 x - iteratedFDeriv ℝ 0 (p_n (φ n)) x‖ :=
      (le_of_eq (by simp)).trans'
        ((Fp_lim 0 x - iteratedFDeriv ℝ 0 (p_n (φ n)) x).le_opNorm Fin.elim0)
    rw [dist_eq_norm] at hD
    exact hNorm.trans_lt hD
  have hu_l2 : Tendsto (fun n => l2Norm (ball (0 : Cartesian) r) (fun x => u_n (φ n) x - u x))
      atTop (nhds 0) :=
    (tendsto_mollify_ball_l2 hrR.le hε_pos hε_lim hSol.velocity_memLp).comp hφ_mono.tendsto_atTop
  have hp_l2 : Tendsto (fun n => l2Norm (ball (0 : Cartesian) r) (fun x => p_n (φ n) x - p x))
      atTop (nhds 0) :=
    (tendsto_mollify_ball_l2 hrR.le hε_pos hε_lim hSol.pressure_memLp).comp hφ_mono.tendsto_atTop
  have hu_ae : ur =ᵐ[volume.restrict (ball (0 : Cartesian) r)] u :=
    ae_eq_of_uniform_and_l2 hr hrR hSol.velocity_memLp
      (fun n => (hu_cd (φ n)).continuous.continuousOn) hur_cont hur_unif hu_l2
  have hp_ae : pr =ᵐ[volume.restrict (ball (0 : Cartesian) r)] p :=
    ae_eq_of_uniform_and_l2 hr hrR hSol.pressure_memLp
      (fun n => (hp_cd (φ n)).continuous.continuousOn) hpr_cont hpr_unif hp_l2
  refine ⟨ur, pr, Bu, Bp, hu_ae, hp_ae, ⟨Ju, M_u_lim, H_u_lim, hJu_bd, le_rfl⟩,
    ⟨Jp, M_p_lim, H_p_lim, hJp_bd, le_rfl⟩, hB_le, ?_⟩
  intro hk1 hFL hΦL hdL
  cases k with
  | zero => exact absurd hk1 (by omega)
  | succ m =>
      have hFB_hold : HolderData (ball (0 : Cartesian) R) f m β Bf := hFB
      have hFL_lit : LittleData (ball (0 : Cartesian) R) f m β := hFL
      have hf_cauch := mollify_little_cauchy hRmax_pos hRmaxR hβ₀ hβ₁ hFB_hold hFL_lit
        hε_pos hε_bd hε_lim
      have hΦ_cauch := mollify_little_cauchy hRmax_pos hRmaxR hβ₀ hβ₁ hΦB hΦL
        hε_pos hε_bd hε_lim
      have hd_cauch := mollify_little_cauchy hRmax_pos hRmaxR hβ₀ hβ₁ hdB hdL
        hε_pos hε_bd hε_lim
      have hu_l2_max : Tendsto (fun n => l2Norm (ball (0 : Cartesian) R_max) (fun x => u_n (φ n) x - u x))
          atTop (nhds 0) :=
        (tendsto_mollify_ball_l2 hRmaxR.le hε_pos hε_lim hSol.velocity_memLp).comp hφ_mono.tendsto_atTop
      have hp_l2_max : Tendsto (fun n => l2Norm (ball (0 : Cartesian) R_max) (fun x => p_n (φ n) x - p x))
          atTop (nhds 0) :=
        (tendsto_mollify_ball_l2 hRmaxR.le hε_pos hε_lim hSol.pressure_memLp).comp hφ_mono.tendsto_atTop
      have hCauchyBoth : ∀ δ₀ > 0, ∃ N₀ : ℕ, ∀ n₁ ≥ N₀, ∀ n₂ ≥ N₀,
          HolderData (ball (0 : Cartesian) r) (fun x => u_n (φ n₁) x - u_n (φ n₂) x) (m + 1 + 1) β δ₀ ∧
          HolderData (ball (0 : Cartesian) r) (fun x => p_n (φ n₁) x - p_n (φ n₂) x) (m + 1) β δ₀ := by
        intro δ₀ hδ₀
        let η_data : ℝ := δ₀ / (5 * (C_sch + 1))
        have hη_pos : 0 < η_data := div_pos hδ₀ (by positivity)
        obtain ⟨Nf, hNf⟩ := hf_cauch η_data hη_pos
        obtain ⟨NΦ, hNΦ⟩ := hΦ_cauch η_data hη_pos
        obtain ⟨Nd, hNd⟩ := hd_cauch η_data hη_pos
        obtain ⟨Nu, hNu⟩ := (Metric.tendsto_atTop.mp hu_l2_max) (η_data / 2) (by positivity)
        obtain ⟨Np, hNp⟩ := (Metric.tendsto_atTop.mp hp_l2_max) (η_data / 2) (by positivity)
        let N₀ : ℕ := max (max Nf NΦ) (max Nd (max Nu Np))
        refine ⟨N₀, fun n₁ hn₁ n₂ hn₂ => ?_⟩
        have hφ1 (n : ℕ) (hn : N₀ ≤ n) : N₀ ≤ φ n := hn.trans (hφ_mono.id_le n)
        have hNf_n : HolderData (ball (0 : Cartesian) R_max)
            (fun x => f_n (φ n₁) x - f_n (φ n₂) x) m β η_data :=
          hNf (φ n₁) ((le_max_left _ _ |>.trans (le_max_left _ _)).trans (hφ1 n₁ hn₁))
            (φ n₂) ((le_max_left _ _ |>.trans (le_max_left _ _)).trans (hφ1 n₂ hn₂))
        have hNΦ_n : HolderData (ball (0 : Cartesian) R_max)
            (fun x => Φ_n (φ n₁) x - Φ_n (φ n₂) x) (m + 1) β η_data :=
          hNΦ (φ n₁) ((le_max_right _ _ |>.trans (le_max_left _ _)).trans (hφ1 n₁ hn₁))
            (φ n₂) ((le_max_right _ _ |>.trans (le_max_left _ _)).trans (hφ1 n₂ hn₂))
        have hNd_n : HolderData (ball (0 : Cartesian) R_max)
            (fun x => d_n (φ n₁) x - d_n (φ n₂) x) (m + 1) β η_data :=
          hNd (φ n₁) ((le_max_left _ _ |>.trans (le_max_right _ _)).trans (hφ1 n₁ hn₁))
            (φ n₂) ((le_max_left _ _ |>.trans (le_max_right _ _)).trans (hφ1 n₂ hn₂))
        have hu_mem_Rmax : MemLp u 2 (volume.restrict (ball (0 : Cartesian) R_max)) :=
          hSol.velocity_memLp.mono_measure (Measure.restrict_mono (ball_subset_ball hRmaxR.le) le_rfl)
        have hp_mem_Rmax : MemLp p 2 (volume.restrict (ball (0 : Cartesian) R_max)) :=
          hSol.pressure_memLp.mono_measure (Measure.restrict_mono (ball_subset_ball hRmaxR.le) le_rfl)
        have hL2u_d : l2Norm (ball (0 : Cartesian) R_max) (fun x => u_n (φ n₁) x - u_n (φ n₂) x) ≤
            η_data := by
          have hu1 := hNu n₁ ((le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))).trans hn₁)
          have hu2 := hNu n₂ ((le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))).trans hn₂)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ l2Norm (ball (0 : Cartesian) R_max) _
            from ENNReal.toReal_nonneg)] at hu1 hu2
          exact (l2Norm_sub_le_add_of_ball R_max ((hu_mem_n (φ n₁)).sub hu_mem_Rmax)
            ((hu_mem_n (φ n₂)).sub hu_mem_Rmax)).trans (by linarith)
        have hL2p_d : l2Norm (ball (0 : Cartesian) R_max) (fun x => p_n (φ n₁) x - p_n (φ n₂) x) ≤
            η_data := by
          have hp1 := hNp n₁ ((le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))).trans hn₁)
          have hp2 := hNp n₂ ((le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))).trans hn₂)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ l2Norm (ball (0 : Cartesian) R_max) _
            from ENNReal.toReal_nonneg)] at hp1 hp2
          exact (l2Norm_sub_le_add_of_ball R_max ((hp_mem_n (φ n₁)).sub hp_mem_Rmax)
            ((hp_mem_n (φ n₂)).sub hp_mem_Rmax)).trans (by linarith)
        let ud := fun x => u_n (φ n₁) x - u_n (φ n₂) x
        let pd := fun x => p_n (φ n₁) x - p_n (φ n₂) x
        let fd := fun x => f_n (φ n₁) x - f_n (φ n₂) x
        let Φd := fun x => Φ_n (φ n₁) x - Φ_n (φ n₂) x
        let dd := fun x => d_n (φ n₁) x - d_n (φ n₂) x
        have hud_cd : ContDiff ℝ ∞ ud := (hu_cd (φ n₁)).sub (hu_cd (φ n₂))
        have hpd_cd : ContDiff ℝ ∞ pd := (hp_cd (φ n₁)).sub (hp_cd (φ n₂))
        have hDiv_d : ∀ x ∈ ball (0 : Cartesian) R_max, divergenceOf (fderiv ℝ ud x) = dd x := by
          intro x hx
          have hFd : fderiv ℝ ud x = fderiv ℝ (u_n (φ n₁)) x - fderiv ℝ (u_n (φ n₂)) x :=
            fderiv_sub ((hu_cd (φ n₁)).differentiable (by simp) x)
              ((hu_cd (φ n₂)).differentiable (by simp) x)
          rw [hFd, divergenceOf_sub, (hWeak_n (φ n₁)).1 x hx, (hWeak_n (φ n₂)).1 x hx]
        have hMom_d : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ ball (0 : Cartesian) R_max →
            ∫ x : Cartesian, frobeniusPairing (stress η (pd x) (fderiv ℝ ud x) + Φd x) (fderiv ℝ ψ x) =
              ∫ x : Cartesian, inner ℝ (fd x) (ψ x) :=
          stokes_diff_momentum hRmax_pos (hu_cd (φ n₁)) (hu_cd (φ n₂))
            (hp_cd (φ n₁)) (hp_cd (φ n₂)) (hf_cd (φ n₁)) (hf_cd (φ n₂))
            (hΦ_cd (φ n₁)) (hΦ_cd (φ n₂)) (hWeak_n (φ n₁)).2 (hWeak_n (φ n₂)).2
        have hSch_d := hSch hud_cd hpd_cd ((hf_cd (φ n₁)).sub (hf_cd (φ n₂)))
          ((hΦ_cd (φ n₁)).sub (hΦ_cd (φ n₂))) ((hd_cd (φ n₁)).sub (hd_cd (φ n₂)))
          ((hu_mem_n (φ n₁)).sub (hu_mem_n (φ n₂))) ((hp_mem_n (φ n₁)).sub (hp_mem_n (φ n₂)))
          hDiv_d hMom_d hNf_n hNΦ_n hNd_n
        have hBdTot : (jetsBall ud (m + 1 + 1) r hud_cd).holderNorm β +
            (jetsBall pd (m + 1) r hpd_cd).holderNorm β ≤ δ₀ := by
          have hSum_d : η_data + η_data + η_data + l2Norm (ball (0 : Cartesian) R_max) ud +
              l2Norm (ball (0 : Cartesian) R_max) pd ≤ 5 * η_data := by
            linarith [hL2u_d, hL2p_d]
          have hDen : C_sch + 1 ≠ 0 := by positivity
          calc
            (jetsBall ud (m + 1 + 1) r hud_cd).holderNorm β +
                (jetsBall pd (m + 1) r hpd_cd).holderNorm β
              ≤ C_sch * (η_data + η_data + η_data + l2Norm (ball (0 : Cartesian) R_max) ud +
                  l2Norm (ball (0 : Cartesian) R_max) pd) := hSch_d
            _ ≤ C_sch * (5 * η_data) := mul_le_mul_of_nonneg_left hSum_d hC_sch0
            _ = δ₀ * (C_sch / (C_sch + 1)) := by dsimp [η_data]; field_simp [hDen]
            _ ≤ δ₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
                hδ₀.le
            _ = δ₀ := mul_one _
        have hud_le : (jetsBall ud (m + 1 + 1) r hud_cd).holderNorm β ≤ δ₀ :=
          (le_add_of_nonneg_right (holderNorm_jetsBall_nonneg pd (m + 1) hpd_cd)).trans hBdTot
        have hpd_le : (jetsBall pd (m + 1) r hpd_cd).holderNorm β ≤ δ₀ :=
          (le_add_of_nonneg_left (holderNorm_jetsBall_nonneg ud (m + 1 + 1) hud_cd)).trans hBdTot
        exact ⟨⟨jetsBall ud (m + 1 + 1) r hud_cd, _, _,
            holderBound_jetsBall ud (m + 1 + 1) hr hβ₀.le hβ₁.le hud_cd, hud_le⟩,
          ⟨jetsBall pd (m + 1) r hpd_cd, _, _,
            holderBound_jetsBall pd (m + 1) hr hβ₀.le hβ₁.le hpd_cd, hpd_le⟩⟩
      refine ⟨littleData_of_uniform_cauchy hr hβ₀ hβ₁ (fun n => u_n (φ n)) (fun n => hu_cd (φ n)) ur Ju ?_
          (fun δ₀ hδ₀ => let ⟨N₀, hN₀⟩ := hCauchyBoth δ₀ hδ₀; ⟨N₀, fun n₁ hn₁ n₂ hn₂ => (hN₀ n₁ hn₁ n₂ hn₂).1⟩),
        littleData_of_uniform_cauchy hr hβ₀ hβ₁ (fun n => p_n (φ n)) (fun n => hp_cd (φ n)) pr Jp ?_
          (fun δ₀ hδ₀ => let ⟨N₀, hN₀⟩ := hCauchyBoth δ₀ hδ₀; ⟨N₀, fun n₁ hn₁ n₂ hn₂ => (hN₀ n₁ hn₁ n₂ hn₂).2⟩)⟩
      · rw [Metric.tendstoUniformlyOn_iff]
        intro δ hδ
        filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFu_tend (m + 1 + 1) le_rfl)) δ hδ] with n hn x hx
        rw [hJu_eq (m + 1 + 1) le_rfl x hx]
        exact hn x hx
      · rw [Metric.tendstoUniformlyOn_iff]
        intro δ hδ
        filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFp_tend (m + 1) le_rfl)) δ hδ] with n hn x hx
        rw [hJp_eq (m + 1) le_rfl x hx]
        exact hn x hx

private theorem measurePreserving_add_ball (c : Cartesian) (R : ℝ) :
    MeasurePreserving (fun x : Cartesian => c + x)
      (volume.restrict (ball (0 : Cartesian) R)) (volume.restrict (ball c R)) := by
  have hPre : (fun x : Cartesian => c + x) ⁻¹' ball c R = ball (0 : Cartesian) R := by
    ext x
    simp [dist_eq_norm]
  have hM : Measurable (fun x : Cartesian => c + x) := (continuous_const.add continuous_id).measurable
  refine ⟨hM, ?_⟩
  ext s hs
  rw [Measure.map_apply hM hs, Measure.restrict_apply (hM hs), Measure.restrict_apply hs]
  have hS : (fun x : Cartesian => c + x) ⁻¹' s ∩ ball (0 : Cartesian) R =
      (fun x : Cartesian => c + x) ⁻¹' (s ∩ ball c R) := by
    rw [preimage_inter, hPre]
  rw [hS, ← Measure.map_apply hM (hs.inter measurableSet_ball),
    (measurePreserving_add_left volume c).map_eq]

private theorem measurePreserving_sub_ball (c : Cartesian) (R : ℝ) :
    MeasurePreserving (fun y : Cartesian => y - c)
      (volume.restrict (ball c R)) (volume.restrict (ball (0 : Cartesian) R)) := by
  have hPre : (fun y : Cartesian => y - c) ⁻¹' ball (0 : Cartesian) R = ball c R := by
    ext y
    simp [dist_eq_norm]
  have hM : Measurable (fun y : Cartesian => y - c) := (continuous_id.sub continuous_const).measurable
  refine ⟨hM, ?_⟩
  ext s hs
  rw [Measure.map_apply hM hs, Measure.restrict_apply (hM hs), Measure.restrict_apply hs]
  have hS : (fun y : Cartesian => y - c) ⁻¹' s ∩ ball c R =
      (fun y : Cartesian => y - c) ⁻¹' (s ∩ ball (0 : Cartesian) R) := by
    rw [preimage_inter, hPre]
  rw [hS, ← Measure.map_apply hM (hs.inter measurableSet_ball),
    (measurePreserving_sub_right volume c).map_eq]

private theorem add_mem_closure_ball {c x : Cartesian} {R : ℝ}
    (hx : x ∈ closure (ball (0 : Cartesian) R)) : c + x ∈ closure (ball c R) := by
  have hPre : (fun z : Cartesian => c + z) ⁻¹' ball c R = ball (0 : Cartesian) R := by
    ext z; simp [dist_eq_norm]
  have hCl := (Homeomorph.addLeft c).preimage_closure (ball c R)
  change (fun z : Cartesian => c + z) ⁻¹' closure (ball c R) =
    closure ((fun z : Cartesian => c + z) ⁻¹' ball c R) at hCl
  rw [hPre] at hCl
  exact (Set.ext_iff.mp hCl x).mpr hx

private theorem sub_mem_closure_ball {c y : Cartesian} {r : ℝ}
    (hy : y ∈ closure (ball c r)) : y - c ∈ closure (ball (0 : Cartesian) r) := by
  have hPre : (fun z : Cartesian => z - c) ⁻¹' ball (0 : Cartesian) r = ball c r := by
    ext z; simp [dist_eq_norm]
  have hCl := (Homeomorph.subRight c).preimage_closure (ball (0 : Cartesian) r)
  change (fun z : Cartesian => z - c) ⁻¹' closure (ball (0 : Cartesian) r) =
    closure ((fun z : Cartesian => z - c) ⁻¹' ball (0 : Cartesian) r) at hCl
  rw [hPre] at hCl
  exact (Set.ext_iff.mp hCl y).mpr hy

private def translateJetsAdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Cartesian) (R : ℝ) {m : ℕ} {g : Cartesian → E} (J : ClosedPatchJets (ball c R) g m) :
    ClosedPatchJets (ball (0 : Cartesian) R) (fun x => g (c + x)) m where
  isOpen := isOpen_ball
  contDiffOn := by
    have hMap : MapsTo (fun x : Cartesian => c + x) (ball (0 : Cartesian) R) (ball c R) := by
      intro x hx
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using mem_ball_zero_iff.mp hx
    exact J.contDiffOn.comp (contDiff_const.add contDiff_id).contDiffOn hMap
  jet j x := J.jet j (c + x)
  agree j hj x hx := by
    have hxc : c + x ∈ ball c R := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using mem_ball_zero_iff.mp hx
    have hEqFun : (fun z : Cartesian => g (c + z)) = fun z => g (z + c) := by
      ext z; rw [add_comm]
    have hVadd : c +ᵥ ball (0 : Cartesian) R = ball c R := by
      rw [vadd_ball, vadd_eq_add, add_zero]
    rw [hEqFun, iteratedFDerivWithin_comp_add_right j c x, hVadd, add_comm x c]
    exact J.agree j hj hxc
  continuous j hj :=
    (J.continuous j hj).comp (continuous_const.add continuous_id).continuousOn
      fun _ hx => add_mem_closure_ball hx

private def translateJetsSub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Cartesian) (r : ℝ) {m : ℕ} {g : Cartesian → E} (J : ClosedPatchJets (ball (0 : Cartesian) r) g m) :
    ClosedPatchJets (ball c r) (fun y => g (y - c)) m where
  isOpen := isOpen_ball
  contDiffOn := by
    have hMap : MapsTo (fun y : Cartesian => y - c) (ball c r) (ball (0 : Cartesian) r) := by
      intro y hy
      simpa only [mem_ball_zero_iff, ← dist_eq_norm] using mem_ball.mp hy
    exact J.contDiffOn.comp (contDiff_id.sub contDiff_const).contDiffOn hMap
  jet j y := J.jet j (y - c)
  agree j hj y hy := by
    have hy0 : y - c ∈ ball (0 : Cartesian) r := by
      simpa only [mem_ball_zero_iff, ← dist_eq_norm] using mem_ball.mp hy
    have hEqFun : (fun z : Cartesian => g (z - c)) = fun z => g (z + (-c)) := by
      ext z; rw [sub_eq_add_neg]
    have hVadd : (-c) +ᵥ ball c r = ball (0 : Cartesian) r := by
      rw [vadd_ball, vadd_eq_add, neg_add_cancel]
    rw [hEqFun, iteratedFDerivWithin_comp_add_right j (-c) y, hVadd, ← sub_eq_add_neg y c]
    exact J.agree j hj hy0
  continuous j hj :=
    (J.continuous j hj).comp (continuous_id.sub continuous_const).continuousOn
      fun _ hy => sub_mem_closure_ball hy

private theorem holderData_translate_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Cartesian) (R : ℝ) {m : ℕ} {β B : ℝ} {g : Cartesian → E}
    (hHold : HolderData (ball c R) g m β B) :
    HolderData (ball (0 : Cartesian) R) (fun x => g (c + x)) m β B := by
  obtain ⟨J, M, H, hBd, hSum⟩ := hHold
  refine ⟨translateJetsAdd c R J, M, H, ⟨hBd.M_nonneg, hBd.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro j hj x hx
    exact hBd.jet_le j hj (c + x) (add_mem_closure_ball hx)
  · intro x hx y hy hxy
    have hne : c + x ≠ c + y := fun h => hxy (add_left_cancel h)
    have hDist : dist (c + x) (c + y) = dist x y := by simp [dist_eq_norm]
    simpa only [translateJetsAdd, hDist] using
      hBd.increment_le (c + x) (add_mem_closure_ball hx) (c + y) (add_mem_closure_ball hy) hne

private theorem holderData_translate_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Cartesian) (r : ℝ) {m : ℕ} {β B : ℝ} {g : Cartesian → E}
    (hHold : HolderData (ball (0 : Cartesian) r) g m β B) :
    HolderData (ball c r) (fun y => g (y - c)) m β B := by
  obtain ⟨J, M, H, hBd, hSum⟩ := hHold
  refine ⟨translateJetsSub c r J, M, H, ⟨hBd.M_nonneg, hBd.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro j hj y hy
    exact hBd.jet_le j hj (y - c) (sub_mem_closure_ball hy)
  · intro x hx y hy hxy
    have hne : x - c ≠ y - c := fun h => hxy (sub_left_inj.mp h)
    have hDist : dist (x - c) (y - c) = dist x y := by simp [dist_eq_norm]
    simpa only [translateJetsSub, hDist] using
      hBd.increment_le (x - c) (sub_mem_closure_ball hx) (y - c) (sub_mem_closure_ball hy) hne

private theorem littleData_translate_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Cartesian) (R : ℝ) {m : ℕ} {β : ℝ} {g : Cartesian → E}
    (hLit : LittleData (ball c R) g m β) :
    LittleData (ball (0 : Cartesian) R) (fun x => g (c + x)) m β := by
  obtain ⟨J, hLJ⟩ := hLit
  refine ⟨translateJetsAdd c R J, fun ε hε => ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hLJ ε hε
  refine ⟨δ, hδ_pos, fun x hx y hy hxy => ?_⟩
  have hDist : dist (c + x) (c + y) = dist x y := by simp [dist_eq_norm]
  have hD : dist (c + x) (c + y) < δ := by rwa [hDist]
  simpa only [translateJetsAdd, hDist] using
    hδ (c + x) (add_mem_closure_ball hx) (c + y) (add_mem_closure_ball hy) hD

private theorem littleData_translate_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Cartesian) (r : ℝ) {m : ℕ} {β : ℝ} {g : Cartesian → E}
    (hLit : LittleData (ball (0 : Cartesian) r) g m β) :
    LittleData (ball c r) (fun y => g (y - c)) m β := by
  obtain ⟨J, hLJ⟩ := hLit
  refine ⟨translateJetsSub c r J, fun ε hε => ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hLJ ε hε
  refine ⟨δ, hδ_pos, fun x hx y hy hxy => ?_⟩
  have hDist : dist (x - c) (y - c) = dist x y := by simp [dist_eq_norm]
  have hD : dist (x - c) (y - c) < δ := by rwa [hDist]
  simpa only [translateJetsSub, hDist] using
    hδ (x - c) (sub_mem_closure_ball hx) (y - c) (sub_mem_closure_ball hy) hD

private theorem forceBound_translate_add (c : Cartesian) (R β Bf : ℝ) (k : ℕ)
    {f : Cartesian → Cartesian} (hFB : ForceBound (ball c R) β f Bf k) :
    ForceBound (ball (0 : Cartesian) R) β (fun x => f (c + x)) Bf k := by
  cases k with
  | zero =>
      have hMP := measurePreserving_add_ball c R
      exact ⟨hFB.1, hFB.2.1.comp_measurePreserving hMP, hMP.quasiMeasurePreserving.ae hFB.2.2⟩
  | succ _m =>
      exact holderData_translate_add c R hFB

private theorem forceLittle_translate_add (c : Cartesian) (R β : ℝ) (k : ℕ)
    {f : Cartesian → Cartesian} (hFL : ForceLittle (ball c R) β f k) :
    ForceLittle (ball (0 : Cartesian) R) β (fun x => f (c + x)) k := by
  cases k with
  | zero => trivial
  | succ _m => exact littleData_translate_add c R hFL

private theorem l2Norm_translate_add {E : Type*} [NormedAddCommGroup E] (c : Cartesian) (R : ℝ)
    {w : Cartesian → E} (hw : AEStronglyMeasurable w (volume.restrict (ball c R))) :
    l2Norm (ball (0 : Cartesian) R) (fun x => w (c + x)) = l2Norm (ball c R) w := by
  have hMP := measurePreserving_add_ball c R
  dsimp only [l2Norm]
  change (eLpNorm (w ∘ fun x => c + x) 2 (volume.restrict (ball (0 : Cartesian) R))).toReal =
    (eLpNorm w 2 (volume.restrict (ball c R))).toReal
  rw [eLpNorm_comp_measurePreserving hw hMP]

private theorem setIntegral_translate_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Cartesian) (R : ℝ) (F : Cartesian → E) :
    (∫ x in ball (0 : Cartesian) R, F (c + x)) = ∫ y in ball c R, F y := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hEq : (fun x : Cartesian => (ball (0 : Cartesian) R).indicator (fun z => F (c + z)) x) =
      fun x => (ball c R).indicator F (c + x) := by
    ext x
    by_cases hx : x ∈ ball (0 : Cartesian) R
    · have hcx : c + x ∈ ball c R := by
        simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hx
      simp [hx, hcx]
    · have hcx : c + x ∉ ball c R := by
        simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hx
      simp [hx, hcx]
  rw [hEq]
  exact integral_add_left_eq_self (fun y => (ball c R).indicator F y) c

private theorem weakSolution_translate_add {η R : ℝ} (c : Cartesian)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (ball c R) (ball c R) (fun _ _ => 0) u G p f Φ d b) :
    LocalWeakSolution η (ball (0 : Cartesian) R) (ball (0 : Cartesian) R) (fun _ _ => 0)
      (fun x => u (c + x)) (fun x => G (c + x)) (fun x => p (c + x))
      (fun x => f (c + x)) (fun x => Φ (c + x)) (fun x => d (c + x)) b := by
  have hMP := measurePreserving_add_ball c R
  refine
    { velocity_memLp := hSol.velocity_memLp.comp_measurePreserving hMP
      gradient_memLp := hSol.gradient_memLp.comp_measurePreserving hMP
      pressure_memLp := hSol.pressure_memLp.comp_measurePreserving hMP
      weakGradient := ?_
      divergence := hMP.quasiMeasurePreserving.ae hSol.divergence
      momentum := ?_ }
  · intro e φ hφ_cd hφ_supp hφ_ball
    let φ_c : Cartesian → ℝ := fun y => φ (y - c)
    have hφc_cd : ContDiff ℝ ∞ φ_c := hφ_cd.comp (contDiff_id.sub contDiff_const)
    have hφc_supp : HasCompactSupport φ_c :=
      hφ_supp.comp_homeomorph (Homeomorph.subRight c)
    have hφc_ball : tsupport φ_c ⊆ ball c R := fun y hy => by
      have hPre := (continuous_id.sub continuous_const).closure_preimage_subset (Function.support φ) hy
      have hy0 : y - c ∈ ball (0 : Cartesian) R := hφ_ball hPre
      simpa only [mem_ball, dist_eq_norm] using mem_ball_zero_iff.mp hy0
    have hFd (y : Cartesian) : fderiv ℝ φ_c y = fderiv ℝ φ (y - c) := by
      have hD := ((hφ_cd.differentiable (by simp) (y - c)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const c)).fderiv
      change fderiv ℝ φ_c y = (fderiv ℝ φ (y - c)).comp (ContinuousLinearMap.id ℝ Cartesian) at hD
      rwa [ContinuousLinearMap.comp_id] at hD
    have hWG := hSol.weakGradient e φ_c hφc_cd hφc_supp hφc_ball
    have hL : (∫ x in ball (0 : Cartesian) R, (fderiv ℝ φ x) e • u (c + x)) =
        ∫ y in ball c R, (fderiv ℝ φ_c y) e • u y := by
      rw [← setIntegral_translate_add c R (fun y => (fderiv ℝ φ_c y) e • u y)]
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      rw [hFd (c + x), add_sub_cancel_left]
    have hR : (∫ x in ball (0 : Cartesian) R, φ x • G (c + x) e) =
        ∫ y in ball c R, φ_c y • G y e := by
      rw [← setIntegral_translate_add c R (fun y => φ_c y • G y e)]
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      simp only [φ_c, add_sub_cancel_left]
    rw [hL, hR, hWG]
  · intro ψ hψ_cd hψ_supp hψ_ball
    let ψ_c : Cartesian → Cartesian := fun y => ψ (y - c)
    have hψc_cd : ContDiff ℝ ∞ ψ_c := hψ_cd.comp (contDiff_id.sub contDiff_const)
    have hψc_supp : HasCompactSupport ψ_c :=
      hψ_supp.comp_homeomorph (Homeomorph.subRight c)
    have hψc_ball : tsupport ψ_c ⊆ ball c R := fun y hy => by
      have hPre := (continuous_id.sub continuous_const).closure_preimage_subset (Function.support ψ) hy
      have hy0 : y - c ∈ ball (0 : Cartesian) R := hψ_ball hPre
      simpa only [mem_ball, dist_eq_norm] using mem_ball_zero_iff.mp hy0
    have hFd (y : Cartesian) : fderiv ℝ ψ_c y = fderiv ℝ ψ (y - c) := by
      have hD := ((hψ_cd.differentiable (by simp) (y - c)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const c)).fderiv
      change fderiv ℝ ψ_c y = (fderiv ℝ ψ (y - c)).comp (ContinuousLinearMap.id ℝ Cartesian) at hD
      rwa [ContinuousLinearMap.comp_id] at hD
    have hMom := hSol.momentum ψ_c hψc_cd hψc_supp hψc_ball
    have hL : (∫ x in ball (0 : Cartesian) R,
          frobeniusPairing (stress η (p (c + x)) (G (c + x)) + Φ (c + x)) (fderiv ℝ ψ x)) =
        ∫ y in ball c R, frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ ψ_c y) := by
      rw [← setIntegral_translate_add c R
        (fun y => frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ ψ_c y))]
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      rw [hFd (c + x), add_sub_cancel_left]
    have hR : (∫ x in ball (0 : Cartesian) R, inner ℝ (f (c + x)) (ψ x)) =
        ∫ y in ball c R, inner ℝ (f y) (ψ_c y) := by
      rw [← setIntegral_translate_add c R (fun y => inner ℝ (f y) (ψ_c y))]
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      simp only [ψ_c, add_sub_cancel_left]
    rw [hL, hR, hMom]

/-- Interior branch of Lemma A.5 (`LocalChart.interior`), matching
`AppA.Lemma05Statement.localStatement` cleanly on `U ∩ ball c R` with `ball c R ⊆ U`. -/
theorem localStatement_interior :
    ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 → ∀ (k : ℕ) (r R K : ℝ), 0 < r → r < R →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (U : Set Cartesian) (c : Cartesian) (hBall : ball c R ⊆ U)
          (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
          (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
          (b : Cartesian → Cartesian) (Bf BΦ Bd Bb : ℝ),
          LocalWeakSolution η (U ∩ ball c R) (ball c R)
            (LocalChart.interior (j := max 2 (k + 1)) (β := β) (K := K) hBall).wallPairing
            u G p f Φ d b →
          ForceBound (U ∩ ball c R) β f Bf k →
          HolderData (U ∩ ball c R) Φ k β BΦ →
          HolderData (U ∩ ball c R) d k β Bd →
          (LocalChart.interior (j := max 2 (k + 1)) (β := β) (K := K) hBall).TractionData b k β Bb →
          ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ) (Bu Bp : ℝ),
            ur =ᵐ[volume.restrict (U ∩ ball c r)] u ∧
            pr =ᵐ[volume.restrict (U ∩ ball c r)] p ∧
            HolderData (U ∩ ball c r) ur (k + 1) β Bu ∧
            HolderData (U ∩ ball c r) pr k β Bp ∧
            Bu + Bp ≤ C * (Bf + BΦ + Bd + Bb +
              l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p) ∧
            (1 ≤ k →
              (LocalChart.interior (j := max 2 (k + 1)) (β := β) (K := K) hBall).ChartLittle →
              ForceLittle (U ∩ ball c R) β f k →
              LittleData (U ∩ ball c R) Φ k β → LittleData (U ∩ ball c R) d k β →
              (LocalChart.interior (j := max 2 (k + 1)) (β := β) (K := K) hBall).TractionLittle b k →
              LittleData (U ∩ ball c r) ur (k + 1) β ∧ LittleData (U ∩ ball c r) pr k β) := by
  intro η β hη hβ₀ hβ₁ k r R _K hr hrR
  obtain ⟨C, hC0, hZero⟩ := localStatement_interior_zero η β hη hβ₀ hβ₁ k r R hr hrR
  refine ⟨C, hC0, fun U c hBall u G p f Φ d b Bf BΦ Bd Bb hSol hFB hΦB hdB hBb => ?_⟩
  have hQ : U ∩ ball c R = ball c R := inter_eq_right.mpr hBall
  have hV : U ∩ ball c r = ball c r := inter_eq_right.mpr ((ball_subset_ball hrR.le).trans hBall)
  rw [hQ] at hSol hFB hΦB hdB
  change LocalWeakSolution η (ball c R) (ball c R) (fun _ _ => 0) u G p f Φ d b at hSol
  change 0 ≤ Bb at hBb
  have hSol0 := weakSolution_translate_add c hSol
  have hFB0 := forceBound_translate_add c R β Bf k hFB
  have hΦB0 := holderData_translate_add c R hΦB
  have hdB0 := holderData_translate_add c R hdB
  obtain ⟨ur₀, pr₀, Bu, Bp, hur0_ae, hpr0_ae, hur0_hold, hpr0_hold, hBound0, hLit0⟩ :=
    hZero (fun x => u (c + x)) (fun x => G (c + x)) (fun x => p (c + x))
      (fun x => f (c + x)) (fun x => Φ (c + x)) (fun x => d (c + x))
      b Bf BΦ Bd Bb hSol0 hFB0 hΦB0 hdB0 hBb
  let ur : Cartesian → Cartesian := fun y => ur₀ (y - c)
  let pr : Cartesian → ℝ := fun y => pr₀ (y - c)
  have hMPsub := measurePreserving_sub_ball c r
  have hur_ae : ur =ᵐ[volume.restrict (U ∩ ball c r)] u := by
    rw [hV]
    filter_upwards [hMPsub.quasiMeasurePreserving.ae hur0_ae] with y hy
    simpa only [ur, add_sub_cancel] using hy
  have hpr_ae : pr =ᵐ[volume.restrict (U ∩ ball c r)] p := by
    rw [hV]
    filter_upwards [hMPsub.quasiMeasurePreserving.ae hpr0_ae] with y hy
    simpa only [pr, add_sub_cancel] using hy
  have hL2u : l2Norm (ball (0 : Cartesian) R) (fun x => u (c + x)) = l2Norm (U ∩ ball c R) u := by
    rw [hQ]
    exact l2Norm_translate_add c R hSol.velocity_memLp.aestronglyMeasurable
  have hL2p : l2Norm (ball (0 : Cartesian) R) (fun x => p (c + x)) = l2Norm (U ∩ ball c R) p := by
    rw [hQ]
    exact l2Norm_translate_add c R hSol.pressure_memLp.aestronglyMeasurable
  refine ⟨ur, pr, Bu, Bp, hur_ae, hpr_ae, ?_, ?_, ?_, ?_⟩
  · rw [hV]; exact holderData_translate_sub c r hur0_hold
  · rw [hV]; exact holderData_translate_sub c r hpr0_hold
  · rwa [hL2u, hL2p] at hBound0
  · intro hk1 _hChart hFL hΦL hdL _hTr
    rw [hQ] at hFL hΦL hdL
    rw [hV]
    have hL := hLit0 hk1 (forceLittle_translate_add c R β k hFL)
      (littleData_translate_add c R hΦL) (littleData_translate_add c R hdL)
    exact ⟨littleData_translate_sub c r hL.1, littleData_translate_sub c r hL.2⟩

end InteriorLimitAndStatement

end

end DropFormation.Manuscript.AppA.Lemma05InteriorSchauder
