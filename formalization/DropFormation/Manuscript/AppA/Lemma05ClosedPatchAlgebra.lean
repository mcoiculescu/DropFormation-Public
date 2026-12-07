import DropFormation.Manuscript.AppA.Lemma05Statement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closed Hölder jet algebra and coordinate covariance

Provides uniform `ClosedPatchJets` and `HolderBudget` constructors on convex
open patches for `HasFDerivWithinAt` lifts, restriction to smaller jet orders,
bilinear pairings, compositions with `C^{max 1 k, β}` maps, reciprocals, and
square roots.
-/

namespace DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra

open Metric Set ContinuousLinearMap Filter
open DropFormation.Manuscript.AppA.Lemma05Statement
open scoped ContDiff Topology

noncomputable section

section Basic

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem value_eq_curryFin0 {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (x : E) :
    J.value x = (continuousMultilinearCurryFin0 ℝ E F) (J.jet 0 x) :=
  congrArg (J.jet 0 x) (Subsingleton.elim _ _)

/-- Restrict a `ClosedPatchJets` of order `k` to any smaller order `m ≤ k`. -/
def closedPatchJetsOfLe {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) {m : ℕ} (hm : m ≤ k) : ClosedPatchJets U f m where
  isOpen := J.isOpen
  contDiffOn := J.contDiffOn.of_le (by exact_mod_cast hm)
  jet := J.jet
  agree j hj x hx := J.agree j (hj.trans hm) hx
  continuous j hj := J.continuous j (hj.trans hm)

theorem closedPatchJetsOfLe_jet {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) {m : ℕ} (hm : m ≤ k) (j : ℕ) (x : E) :
    (closedPatchJetsOfLe J hm).jet j x = J.jet j x := rfl

theorem closedPatchJets_value_continuousOn {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) : ContinuousOn J.value (closure U) := by
  have hCont : ContinuousOn (fun x => (continuousMultilinearCurryFin0 ℝ E F) (J.jet 0 x))
      (closure U) :=
    (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn
      (J.continuous 0 (Nat.zero_le k))
  exact hCont.congr fun x _ => value_eq_curryFin0 J x

theorem holderBudget_mono {U : Set E} {f : E → F} {k : ℕ}
    {J : ClosedPatchJets U f k} {β B₁ B₂ : ℝ} (hJ : HolderBudget J β B₁) (hB : B₁ ≤ B₂) :
    HolderBudget J β B₂ := by
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  exact ⟨M, H, hBound, hSum.trans hB⟩

theorem holderBudget_nonneg {U : Set E} {f : E → F} {k : ℕ}
    {J : ClosedPatchJets U f k} {β B : ℝ} (hJ : HolderBudget J β B) : 0 ≤ B := by
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  have hM : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j :=
    Finset.sum_nonneg fun j hj =>
      hBound.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  linarith [hBound.H_nonneg]

/-- On an open set, if `j < k`, then `fderivWithin` of `J.jet j` on `U` is the curried `(j + 1)`-st
jet `J.jet (j + 1)`. -/
theorem hasFDerivWithinAt_jet {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) {j : ℕ} (hj : j + 1 ≤ k) {x : E} (hx : x ∈ U) :
    HasFDerivWithinAt (J.jet j)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F (J.jet (j + 1) x))
      U x := by
  have hDiff : ContDiffOn ℝ (j + 1 : ℕ) f U := J.contDiffOn.of_le (by exact_mod_cast hj)
  have hDiffJ : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ j f U) U x :=
    (hDiff.differentiableOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_self j)
      J.isOpen.uniqueDiffOn) x hx
  have hFd : HasFDerivWithinAt (iteratedFDerivWithin ℝ j f U)
      (fderivWithin ℝ (iteratedFDerivWithin ℝ j f U) U x) U x := hDiffJ.hasFDerivWithinAt
  have hEq : EqOn (J.jet j) (iteratedFDerivWithin ℝ j f U) U := fun y hy =>
    J.agree j (Nat.le_of_succ_le hj) hy
  have hFd' := hFd.congr hEq (hEq hx)
  have hCur : fderivWithin ℝ (iteratedFDerivWithin ℝ j f U) U x =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F (J.jet (j + 1) x) := by
    rw [J.agree (j + 1) hj hx, iteratedFDerivWithin_succ_eq_comp_left]
    simp
  rwa [hCur] at hFd'

/-- On a convex open set, any lower-order jet `J.jet j` (`j < k`) is Lipschitz on `closure U`
with constant `M (j + 1)`. -/
theorem norm_jet_sub_le_lipschitz_of_convex {U : Set E} {f : E → F} {k : ℕ}
    (hConv : Convex ℝ U) (J : ClosedPatchJets U f k)
    {β H : ℝ} {M : ℕ → ℝ} (hJ : J.HolderBound β M H)
    {j : ℕ} (hj : j + 1 ≤ k) {x y : E} (hx : x ∈ closure U) (hy : y ∈ closure U) :
    ‖J.jet j x - J.jet j y‖ ≤ M (j + 1) * dist x y := by
  have hOnU : ∀ a ∈ U, ∀ b ∈ U, ‖J.jet j a - J.jet j b‖ ≤ M (j + 1) * dist a b := by
    intro a ha b hb
    have hBound : ∀ z ∈ U, ‖fderivWithin ℝ (J.jet j) U z‖ ≤ M (j + 1) := by
      intro z hz
      have hFd := (hasFDerivWithinAt_jet J hj hz).fderivWithin (J.isOpen.uniqueDiffOn z hz)
      rw [hFd, LinearIsometryEquiv.norm_map]
      exact hJ.jet_le (j + 1) hj z (subset_closure hz)
    have hDiffOn : DifferentiableOn ℝ (J.jet j) U := fun z hz =>
      (hasFDerivWithinAt_jet J hj hz).differentiableWithinAt
    simpa only [dist_eq_norm] using
      hConv.norm_image_sub_le_of_norm_fderivWithin_le hDiffOn hBound hb ha
  obtain ⟨ax, hax_mem, hax_tend⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨by_, hby_mem, hby_tend⟩ := mem_closure_iff_seq_limit.mp hy
  have hContX : Tendsto (fun n => J.jet j (ax n)) atTop (𝓝 (J.jet j x)) :=
    ((J.continuous j (Nat.le_of_succ_le hj)).continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hax_tend
        (Eventually.of_forall fun n => subset_closure (hax_mem n)))
  have hContY : Tendsto (fun n => J.jet j (by_ n)) atTop (𝓝 (J.jet j y)) :=
    ((J.continuous j (Nat.le_of_succ_le hj)).continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hby_tend
        (Eventually.of_forall fun n => subset_closure (hby_mem n)))
  have hL : Tendsto (fun n => ‖J.jet j (ax n) - J.jet j (by_ n)‖) atTop
      (𝓝 ‖J.jet j x - J.jet j y‖) := (hContX.sub hContY).norm
  have hR : Tendsto (fun n => M (j + 1) * dist (ax n) (by_ n)) atTop (𝓝 (M (j + 1) * dist x y)) :=
    tendsto_const_nhds.mul (hax_tend.dist hby_tend)
  exact le_of_tendsto_of_tendsto hL hR
    (Eventually.of_forall fun n => hOnU (ax n) (hax_mem n) (by_ n) (hby_mem n))

/-- On a convex open set, `J.value` is Lipschitz on `closure U` whenever `1 ≤ k`. -/
theorem norm_value_sub_le_lipschitz_of_convex {U : Set E} {f : E → F} {k : ℕ}
    (hConv : Convex ℝ U) (J : ClosedPatchJets U f k)
    {β B : ℝ} (hJ : HolderBudget J β B) (hk : 1 ≤ k)
    {x y : E} (hx : x ∈ closure U) (hy : y ∈ closure U) :
    ‖J.value x - J.value y‖ ≤ B * dist x y := by
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  have hSub : J.value x - J.value y =
      (continuousMultilinearCurryFin0 ℝ E F) (J.jet 0 x - J.jet 0 y) := by
    rw [value_eq_curryFin0 J x, value_eq_curryFin0 J y, ← map_sub]
  rw [hSub, LinearIsometryEquiv.norm_map]
  have hM1_le : M 1 ≤ B := by
    have h1 : M 1 ≤ ∑ j ∈ Finset.range (k + 1), M j :=
      Finset.single_le_sum (fun j hj => hBound.M_nonneg j
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    linarith [hBound.H_nonneg]
  exact (norm_jet_sub_le_lipschitz_of_convex hConv J hBound hk hx hy).trans
    (mul_le_mul_of_nonneg_right hM1_le dist_nonneg)

/-- On a convex open set, restricting `ClosedPatchJets` to `m ≤ k` retains a `HolderBudget`. -/
theorem holderBudget_ofLe_convex {U : Set E} {f : E → F} {k : ℕ}
    (hConv : Convex ℝ U) (J : ClosedPatchJets U f k)
    {β B : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hB : HolderBudget J β B)
    {m : ℕ} (hm : m ≤ k) :
    HolderBudget (closedPatchJetsOfLe J hm) β (4 * B) := by
  have hB_nn : 0 ≤ B := holderBudget_nonneg hB
  obtain ⟨M, H, hBound, hSum⟩ := hB
  let H' : ℝ := if m < k then 2 * M m + M (m + 1) else H
  refine ⟨M, H', ⟨fun j hj => hBound.M_nonneg j (hj.trans hm), ?_,
    fun j hj => hBound.jet_le j (hj.trans hm), ?_⟩, ?_⟩
  · dsimp [H']
    split_ifs with hlt
    · exact add_nonneg (mul_nonneg (by norm_num) (hBound.M_nonneg m hm))
        (hBound.M_nonneg (m + 1) hlt)
    · exact hBound.H_nonneg
  · intro x hx y hy hxy
    dsimp [H']
    split_ifs with hlt
    · change ‖J.jet m x - J.jet m y‖ ≤ (2 * M m + M (m + 1)) * dist x y ^ β
      have hMnn : 0 ≤ M m := hBound.M_nonneg m hm
      have hM1nn : 0 ≤ M (m + 1) := hBound.M_nonneg (m + 1) hlt
      by_cases hd : dist x y ≤ 1
      · have hLip := norm_jet_sub_le_lipschitz_of_convex hConv J hBound hlt hx hy
        have hDistPos : 0 < dist x y := dist_pos.mpr hxy
        have hPow : dist x y ≤ dist x y ^ β := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hDistPos hd hβ₁
        calc
          ‖J.jet m x - J.jet m y‖ ≤ M (m + 1) * dist x y := hLip
          _ ≤ M (m + 1) * dist x y ^ β := mul_le_mul_of_nonneg_left hPow hM1nn
          _ ≤ (2 * M m + M (m + 1)) * dist x y ^ β :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
      · have hd1 : 1 ≤ dist x y := (not_le.mp hd).le
        have hPow : 1 ≤ dist x y ^ β := Real.one_le_rpow hd1 hβ₀
        have hSup : ‖J.jet m x - J.jet m y‖ ≤ 2 * M m :=
          (norm_sub_le _ _).trans (by linarith [hBound.jet_le m hm x hx, hBound.jet_le m hm y hy])
        calc
          ‖J.jet m x - J.jet m y‖ ≤ 2 * M m := hSup
          _ ≤ (2 * M m) * dist x y ^ β := le_mul_of_one_le_right (by positivity) hPow
          _ ≤ (2 * M m + M (m + 1)) * dist x y ^ β :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
    · obtain rfl : m = k := le_antisymm hm (not_lt.mp hlt)
      exact hBound.increment_le x hx y hy hxy
  · have hSub : ∑ j ∈ Finset.range (m + 1), M j ≤ ∑ j ∈ Finset.range (k + 1), M j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hm))
        fun j hj _ => hBound.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    dsimp [H']
    split_ifs with hlt
    · have hMm_le : M m ≤ B := by
        calc
          M m ≤ ∑ j ∈ Finset.range (k + 1), M j :=
              Finset.single_le_sum (fun j hj => hBound.M_nonneg j
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
          _ ≤ B := by linarith [hBound.H_nonneg]
      have hMm1_le : M (m + 1) ≤ B := by
        calc
          M (m + 1) ≤ ∑ j ∈ Finset.range (k + 1), M j :=
              Finset.single_le_sum (fun j hj => hBound.M_nonneg j
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
                (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hlt))
          _ ≤ B := by linarith [hBound.H_nonneg]
      have hSum_le : ∑ j ∈ Finset.range (m + 1), M j ≤ B :=
        hSub.trans (by linarith [hBound.H_nonneg])
      linarith
    · calc
        ∑ j ∈ Finset.range (m + 1), M j + H
            ≤ ∑ j ∈ Finset.range (k + 1), M j + H := add_le_add hSub le_rfl
        _ ≤ B := hSum
        _ ≤ 4 * B := by linarith

/-- Assemble `ClosedPatchJets U f (k + 1)` from a continuous extension `f₀` on `closure U`
agreeing with `f` on `U`, a Fréchet derivative `f'` on `U`, and `ClosedPatchJets U f' k`. -/
def closedPatchJetsOfFDeriv {U : Set E} {f f₀ : E → F} {f' : E → E →L[ℝ] F} {k : ℕ}
    (hCont : ContinuousOn f₀ (closure U)) (hEq₀ : EqOn f₀ f U)
    (hDeriv : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x)
    (J' : ClosedPatchJets U f' k) : ClosedPatchJets U f (k + 1) where
  isOpen := J'.isOpen
  contDiffOn := by
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin J'.isOpen.uniqueDiffOn]
    refine ⟨fun x hx => (hDeriv x hx).differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    have hEq : EqOn (fderivWithin ℝ f U) f' U := fun x hx =>
      (hDeriv x hx).fderivWithin (J'.isOpen.uniqueDiffOn x hx)
    exact J'.contDiffOn.congr hEq
  jet j x := match j with
    | 0 => (continuousMultilinearCurryFin0 ℝ E F).symm (f₀ x)
    | m + 1 => (continuousMultilinearCurryRightEquiv' ℝ m E F).symm (J'.jet m x)
  agree j hj x hx := by
    cases j with
    | zero =>
      simp [iteratedFDerivWithin_zero_eq_comp, hEq₀ hx]
    | succ m =>
      have hm : m ≤ k := Nat.le_of_succ_le_succ hj
      have hEq : EqOn (fun y => fderivWithin ℝ f U y) f' U := fun y hy =>
        (hDeriv y hy).fderivWithin (J'.isOpen.uniqueDiffOn y hy)
      rw [iteratedFDerivWithin_succ_eq_comp_right J'.isOpen.uniqueDiffOn hx]
      change (continuousMultilinearCurryRightEquiv' ℝ m E F).symm (J'.jet m x) =
        (continuousMultilinearCurryRightEquiv' ℝ m E F).symm
          (iteratedFDerivWithin ℝ m (fun y => fderivWithin ℝ f U y) U x)
      rw [J'.agree m hm hx, iteratedFDerivWithin_congr hEq hx]
  continuous j hj := by
    cases j with
    | zero =>
      exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_continuousOn hCont
    | succ m =>
      have hm : m ≤ k := Nat.le_of_succ_le_succ hj
      exact (continuousMultilinearCurryRightEquiv' ℝ m E F).symm.continuous.comp_continuousOn
        (J'.continuous m hm)

theorem holderBound_closedPatchJetsOfFDeriv {U : Set E} {f f₀ : E → F} {f' : E → E →L[ℝ] F} {k : ℕ}
    (hCont : ContinuousOn f₀ (closure U)) (hEq₀ : EqOn f₀ f U)
    (hDeriv : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x)
    {J' : ClosedPatchJets U f' k} {β H' : ℝ} {M' : ℕ → ℝ} (hJ' : J'.HolderBound β M' H')
    {M₀ : ℝ} (hM₀nn : 0 ≤ M₀) (hM₀ : ∀ x ∈ closure U, ‖f₀ x‖ ≤ M₀) :
    (closedPatchJetsOfFDeriv hCont hEq₀ hDeriv J').HolderBound β
      (fun j => match j with | 0 => M₀ | m + 1 => M' m) H' := by
  refine ⟨?_, hJ'.H_nonneg, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => exact hM₀nn
    | succ m => exact hJ'.M_nonneg m (Nat.le_of_succ_le_succ hj)
  · intro j hj x hx
    cases j with
    | zero =>
      change ‖(continuousMultilinearCurryFin0 ℝ E F).symm (f₀ x)‖ ≤ M₀
      rw [LinearIsometryEquiv.norm_map]
      exact hM₀ x hx
    | succ m =>
      have hm : m ≤ k := Nat.le_of_succ_le_succ hj
      change ‖(continuousMultilinearCurryRightEquiv' ℝ m E F).symm (J'.jet m x)‖ ≤ M' m
      rw [LinearIsometryEquiv.norm_map]
      exact hJ'.jet_le m hm x hx
  · intro x hx y hy hxy
    change ‖(continuousMultilinearCurryRightEquiv' ℝ k E F).symm (J'.jet k x) -
        (continuousMultilinearCurryRightEquiv' ℝ k E F).symm (J'.jet k y)‖ ≤ H' * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    exact hJ'.increment_le x hx y hy hxy

/-- Order-0 `ClosedPatchJets` from a continuous extension `f₀` on `closure U` agreeing with `f`
on `U`. -/
def closedPatchJetsZero {U : Set E} (hU : IsOpen U) {f f₀ : E → F}
    (hCont : ContinuousOn f₀ (closure U)) (hEq₀ : EqOn f₀ f U) : ClosedPatchJets U f 0 where
  isOpen := hU
  contDiffOn := (contDiffOn_zero.mpr (hCont.mono subset_closure)).congr hEq₀.symm
  jet j x := match j with
    | 0 => (continuousMultilinearCurryFin0 ℝ E F).symm (f₀ x)
    | _ + 1 => 0
  agree j hj x hx := by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simp [iteratedFDerivWithin_zero_eq_comp, hEq₀ hx]
  continuous j hj := by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_continuousOn hCont

theorem holderBound_closedPatchJetsZero {U : Set E} (hU : IsOpen U) {f f₀ : E → F}
    (hCont : ContinuousOn f₀ (closure U)) (hEq₀ : EqOn f₀ f U)
    {β M₀ H : ℝ} (hM₀ : 0 ≤ M₀) (hH : 0 ≤ H)
    (hBound : ∀ x ∈ closure U, ‖f₀ x‖ ≤ M₀)
    (hInc : ∀ x ∈ closure U, ∀ y ∈ closure U, x ≠ y → ‖f₀ x - f₀ y‖ ≤ H * dist x y ^ β) :
    (closedPatchJetsZero hU hCont hEq₀).HolderBound β (fun _ => M₀) H := by
  refine ⟨fun _ _ => hM₀, hH, ?_, ?_⟩
  · intro j hj x hx
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    change ‖(continuousMultilinearCurryFin0 ℝ E F).symm (f₀ x)‖ ≤ M₀
    rw [LinearIsometryEquiv.norm_map]
    exact hBound x hx
  · intro x hx y hy hxy
    change ‖(continuousMultilinearCurryFin0 ℝ E F).symm (f₀ x) -
        (continuousMultilinearCurryFin0 ℝ E F).symm (f₀ y)‖ ≤ H * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    exact hInc x hx y hy hxy

end Basic

section LinearOps

variable {E F₁ F₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- Post-composition of `ClosedPatchJets` by a continuous linear map. -/
def closedPatchJetsCompCLM {U : Set E} {f : E → F₁} {k : ℕ}
    (L : F₁ →L[ℝ] F₂) (J : ClosedPatchJets U f k) :
    ClosedPatchJets U (fun x => L (f x)) k where
  isOpen := J.isOpen
  contDiffOn := L.contDiff.comp_contDiffOn J.contDiffOn
  jet j x := L.compContinuousMultilinearMap (J.jet j x)
  agree j hj x hx := by
    have hf : ContDiffWithinAt ℝ k f U x := J.contDiffOn x hx
    have hL := L.iteratedFDerivWithin_comp_left hf J.isOpen.uniqueDiffOn hx (by exact_mod_cast hj)
    change L.compContinuousMultilinearMap (J.jet j x) =
      iteratedFDerivWithin ℝ j (⇑L ∘ f) U x
    rw [J.agree j hj hx, hL]
  continuous j hj :=
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => E) F₁ F₂ L).continuous.comp_continuousOn
      (J.continuous j hj)

theorem holderBudget_closedPatchJetsCompCLM {U : Set E} {f : E → F₁} {k : ℕ}
    (L : F₁ →L[ℝ] F₂) {J : ClosedPatchJets U f k} {β B : ℝ} (hJ : HolderBudget J β B) :
    HolderBudget (closedPatchJetsCompCLM L J) β (‖L‖ * B) := by
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  refine ⟨fun j => ‖L‖ * M j, ‖L‖ * H, ⟨fun j hj => mul_nonneg (norm_nonneg L) (hBound.M_nonneg j hj),
    mul_nonneg (norm_nonneg L) hBound.H_nonneg, ?_, ?_⟩, ?_⟩
  · intro j hj x hx
    change ‖L.compContinuousMultilinearMap (J.jet j x)‖ ≤ ‖L‖ * M j
    exact (L.norm_compContinuousMultilinearMap_le (J.jet j x)).trans
      (mul_le_mul_of_nonneg_left (hBound.jet_le j hj x hx) (norm_nonneg L))
  · intro x hx y hy hxy
    let compMap := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) F₁ F₂ L
    change ‖compMap (J.jet k x) - compMap (J.jet k y)‖ ≤ (‖L‖ * H) * dist x y ^ β
    rw [← compMap.map_sub]
    exact (L.norm_compContinuousMultilinearMap_le (J.jet k x - J.jet k y)).trans
      ((mul_le_mul_of_nonneg_left (hBound.increment_le x hx y hy hxy) (norm_nonneg L)).trans_eq (by ring))
  · rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left hSum (norm_nonneg L)

/-- Sum of two `ClosedPatchJets` on the same patch. -/
def closedPatchJetsAdd {U : Set E} {f g : E → F₁} {k : ℕ}
    (Jf : ClosedPatchJets U f k) (Jg : ClosedPatchJets U g k) :
    ClosedPatchJets U (fun x => f x + g x) k where
  isOpen := Jf.isOpen
  contDiffOn := Jf.contDiffOn.add Jg.contDiffOn
  jet j x := Jf.jet j x + Jg.jet j x
  agree j hj x hx := by
    have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
    change Jf.jet j x + Jg.jet j x = iteratedFDerivWithin ℝ j (f + g) U x
    rw [iteratedFDerivWithin_add_apply (Jf.contDiffOn.of_le hj' x hx)
      (Jg.contDiffOn.of_le hj' x hx) Jf.isOpen.uniqueDiffOn hx,
      Jf.agree j hj hx, Jg.agree j hj hx]
  continuous j hj := (Jf.continuous j hj).add (Jg.continuous j hj)

theorem holderBudget_closedPatchJetsAdd {U : Set E} {f g : E → F₁} {k : ℕ}
    {Jf : ClosedPatchJets U f k} {Jg : ClosedPatchJets U g k} {β Bf Bg : ℝ}
    (hJf : HolderBudget Jf β Bf) (hJg : HolderBudget Jg β Bg) :
    HolderBudget (closedPatchJetsAdd Jf Jg) β (Bf + Bg) := by
  obtain ⟨Mf, Hf, hBf, hSumF⟩ := hJf
  obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
  refine ⟨fun j => Mf j + Mg j, Hf + Hg, ⟨fun j hj => add_nonneg (hBf.M_nonneg j hj) (hBg.M_nonneg j hj),
    add_nonneg hBf.H_nonneg hBg.H_nonneg, ?_, ?_⟩, ?_⟩
  · intro j hj x hx
    exact (norm_add_le _ _).trans (add_le_add (hBf.jet_le j hj x hx) (hBg.jet_le j hj x hx))
  · intro x hx y hy hxy
    change ‖(Jf.jet k x + Jg.jet k x) - (Jf.jet k y + Jg.jet k y)‖ ≤ (Hf + Hg) * dist x y ^ β
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans
      ((add_le_add (hBf.increment_le x hx y hy hxy) (hBg.increment_le x hx y hy hxy)).trans_eq (by ring))
  · rw [Finset.sum_add_distrib]
    linarith

private theorem iteratedFDerivWithin_const_succ {U : Set E} (hU : UniqueDiffOn ℝ U) (c : F₁) :
    ∀ m : ℕ, ∀ x ∈ U, iteratedFDerivWithin ℝ (m + 1) (fun _ : E => c) U x = 0 := by
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [iteratedFDerivWithin_succ_eq_comp_right hU hx]
    have hEq : EqOn (fun y => fderivWithin ℝ (fun _ : E => c) U y) (fun _ => 0) U := fun y _ => by
      change fderivWithin ℝ (Function.const E c) U y = 0
      rw [fderivWithin_const c]
      rfl
    have hEq0 : iteratedFDerivWithin ℝ 0 (fun y => fderivWithin ℝ (fun _ : E => c) U y) U x =
        iteratedFDerivWithin ℝ 0 (fun _ : E => (0 : E →L[ℝ] F₁)) U x :=
      iteratedFDerivWithin_congr hEq hx 0
    change (continuousMultilinearCurryRightEquiv' ℝ 0 E F₁).symm
        (iteratedFDerivWithin ℝ 0 (fun y => fderivWithin ℝ (fun _ : E => c) U y) U x) = 0
    rw [hEq0]
    ext m
    simp
  | succ m ih =>
    intro x hx
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    have hEq : EqOn (iteratedFDerivWithin ℝ (m + 1) (fun _ : E => c) U) (fun _ => 0) U := fun y hy =>
      ih y hy
    have hFd : fderivWithin ℝ (iteratedFDerivWithin ℝ (m + 1) (fun _ : E => c) U) U x = 0 := by
      rw [fderivWithin_congr hEq (hEq hx)]
      change fderivWithin ℝ (Function.const E (0 : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) F₁)) U x = 0
      rw [fderivWithin_const (0 : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) F₁)]
      rfl
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 2) => E) F₁).symm
        (fderivWithin ℝ (iteratedFDerivWithin ℝ (m + 1) (fun _ : E => c) U) U x) = 0
    rw [hFd]
    ext v
    simp

/-- Constant-function `ClosedPatchJets` of any order `k`. -/
def closedPatchJetsConst {U : Set E} (hU : IsOpen U) (c : F₁) (k : ℕ) :
    ClosedPatchJets U (fun _ : E => c) k where
  isOpen := hU
  contDiffOn := contDiffOn_const
  jet j _ := match j with
    | 0 => (continuousMultilinearCurryFin0 ℝ E F₁).symm c
    | _ + 1 => 0
  agree j _ x hx := by
    cases j with
    | zero => simp [iteratedFDerivWithin_zero_eq_comp]
    | succ m => exact (iteratedFDerivWithin_const_succ hU.uniqueDiffOn c m x hx).symm
  continuous j _ := continuousOn_const

theorem holderBudget_closedPatchJetsConst {U : Set E} (hU : IsOpen U) (c : F₁) (k : ℕ)
    {β : ℝ} : HolderBudget (closedPatchJetsConst hU c k) β ‖c‖ := by
  refine ⟨fun j => if j = 0 then ‖c‖ else 0, 0, ⟨fun j _ => by split_ifs <;> positivity, le_rfl,
    ?_, ?_⟩, ?_⟩
  · intro j _ x _
    cases j with
    | zero => simp [closedPatchJetsConst]
    | succ m => simp [closedPatchJetsConst]
  · intro x _ y _ _
    cases k with
    | zero => simp [closedPatchJetsConst]
    | succ m => simp [closedPatchJetsConst]
  · rw [Finset.sum_range_succ']
    simp

end LinearOps

section Bilinear

/-- On a convex open set, the bilinear pairing `x ↦ B (f x) (g x)` preserves `ClosedPatchJets`
and `HolderBudget` with a constant independent of the patch, the data, and `U`, and linear in
`Bnorm`, `Bf`, and `Bg`. -/
theorem exists_closedPatchJets_bilinear {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∃ C ≥ 0, ∀ {U₁ U₂ W : Type}
      [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
      [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (B : U₁ →L[ℝ] U₂ →L[ℝ] W) (Bnorm : ℝ), 0 ≤ Bnorm →
      (∀ u v, ‖B u v‖ ≤ Bnorm * ‖u‖ * ‖v‖) →
      ∀ {U : Set E}, Convex ℝ U → ∀ {f : E → U₁} {g : E → U₂}
      (Jf : ClosedPatchJets U f k) (Jg : ClosedPatchJets U g k)
      {β Bf Bg : ℝ}, 0 ≤ β → β ≤ 1 → HolderBudget Jf β Bf → HolderBudget Jg β Bg →
      ∃ J : ClosedPatchJets U (fun x => B (f x) (g x)) k,
        HolderBudget J β (C * Bnorm * Bf * Bg) := by
  intro k
  induction k with
  | zero =>
    refine ⟨4, by norm_num, ?_⟩
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U _hConv f g Jf Jg β Bf Bg _hβ₀ _hβ₁ hJf hJg
    obtain ⟨Mf, Hf, hBf, hSumF⟩ := hJf
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
    simp only [Nat.zero_add, Finset.sum_range_one] at hSumF hSumG
    have hMf0 : 0 ≤ Mf 0 := hBf.M_nonneg 0 le_rfl
    have hMg0 : 0 ≤ Mg 0 := hBg.M_nonneg 0 le_rfl
    have hMf0_le : Mf 0 ≤ Bf := by linarith [hBf.H_nonneg]
    have hMg0_le : Mg 0 ≤ Bg := by linarith [hBg.H_nonneg]
    have hHf_le : Hf ≤ Bf := by linarith
    have hHg_le : Hg ≤ Bg := by linarith
    have hCont : ContinuousOn (fun x => B (Jf.value x) (Jg.value x)) (closure U) :=
      B.continuous₂.comp_continuousOn
        ((closedPatchJets_value_continuousOn Jf).prodMk (closedPatchJets_value_continuousOn Jg))
    have hEq₀ : EqOn (fun x => B (Jf.value x) (Jg.value x)) (fun x => B (f x) (g x)) U :=
      fun x hx => by dsimp only; rw [Jf.value_eq hx, Jg.value_eq hx]
    let J := closedPatchJetsZero Jf.isOpen hCont hEq₀
    have hH_nn : 0 ≤ Bnorm * (Mf 0 * Hg + Hf * Mg 0) :=
      mul_nonneg hBnorm0 (add_nonneg (mul_nonneg hMf0 hBg.H_nonneg) (mul_nonneg hBf.H_nonneg hMg0))
    refine ⟨J, fun _ => Bnorm * Mf 0 * Mg 0, Bnorm * (Mf 0 * Hg + Hf * Mg 0),
      holderBound_closedPatchJetsZero Jf.isOpen hCont hEq₀
        (mul_nonneg (mul_nonneg hBnorm0 hMf0) hMg0) hH_nn ?_ ?_, ?_⟩
    · intro x hx
      have hfx : ‖Jf.value x‖ ≤ Mf 0 := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact hBf.jet_le 0 le_rfl x hx
      have hgx : ‖Jg.value x‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg x, LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 le_rfl x hx
      calc
        ‖B (Jf.value x) (Jg.value x)‖ ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x‖ := hBnorm _ _
        _ ≤ Bnorm * Mf 0 * Mg 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfx hBnorm0) hgx (norm_nonneg _)
              (by positivity)
    · intro x hx y hy hxy
      have hfx : ‖Jf.value x‖ ≤ Mf 0 := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact hBf.jet_le 0 le_rfl x hx
      have hgy : ‖Jg.value y‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg y, LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 le_rfl y hy
      have hfx_y : ‖Jf.value x - Jf.value y‖ ≤ Hf * dist x y ^ β := by
        have hSub : Jf.value x - Jf.value y =
            (continuousMultilinearCurryFin0 ℝ E U₁) (Jf.jet 0 x - Jf.jet 0 y) := by
          rw [value_eq_curryFin0 Jf x, value_eq_curryFin0 Jf y, ← map_sub]
        rw [hSub, LinearIsometryEquiv.norm_map]
        exact hBf.increment_le x hx y hy hxy
      have hgx_y : ‖Jg.value x - Jg.value y‖ ≤ Hg * dist x y ^ β := by
        have hSub : Jg.value x - Jg.value y =
            (continuousMultilinearCurryFin0 ℝ E U₂) (Jg.jet 0 x - Jg.jet 0 y) := by
          rw [value_eq_curryFin0 Jg x, value_eq_curryFin0 Jg y, ← map_sub]
        rw [hSub, LinearIsometryEquiv.norm_map]
        exact hBg.increment_le x hx y hy hxy
      have hSplit : B (Jf.value x) (Jg.value x) - B (Jf.value y) (Jg.value y) =
          B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y) := by
        simp [map_sub]
      rw [hSplit]
      calc
        ‖B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y)‖
            ≤ ‖B (Jf.value x) (Jg.value x - Jg.value y)‖ +
                ‖B (Jf.value x - Jf.value y) (Jg.value y)‖ := norm_add_le _ _
        _ ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x - Jg.value y‖ +
              Bnorm * ‖Jf.value x - Jf.value y‖ * ‖Jg.value y‖ :=
            add_le_add (hBnorm _ _) (hBnorm _ _)
        _ ≤ Bnorm * Mf 0 * (Hg * dist x y ^ β) + Bnorm * (Hf * dist x y ^ β) * Mg 0 :=
            add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left hfx hBnorm0) hgx_y (norm_nonneg _)
                (mul_nonneg hBnorm0 hMf0))
              (mul_le_mul (mul_le_mul_of_nonneg_left hfx_y hBnorm0) hgy (norm_nonneg _)
                (mul_nonneg hBnorm0 (mul_nonneg hBf.H_nonneg (Real.rpow_nonneg dist_nonneg _))))
        _ = Bnorm * (Mf 0 * Hg + Hf * Mg 0) * dist x y ^ β := by ring
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h1 : Bnorm * Mf 0 * Mg 0 ≤ Bnorm * Bf * Bg :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMf0_le hBnorm0) hMg0_le hMg0
          (mul_nonneg hBnorm0 (hMf0.trans hMf0_le))
      have h2 : Bnorm * (Mf 0 * Hg) ≤ Bnorm * Bf * Bg := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hMf0_le hBnorm0) hHg_le hBg.H_nonneg
          (mul_nonneg hBnorm0 (hMf0.trans hMf0_le))
      have h3 : Bnorm * (Hf * Mg 0) ≤ Bnorm * Bf * Bg := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hHf_le hBnorm0) hMg0_le hMg0
          (mul_nonneg hBnorm0 (hBf.H_nonneg.trans hHf_le))
      have h4 : 0 ≤ Bnorm * Bf * Bg :=
        mul_nonneg (mul_nonneg hBnorm0 (hMf0.trans hMf0_le)) (hMg0.trans hMg0_le)
      linarith
  | succ k ih =>
    obtain ⟨C, hC, hIH⟩ := ih
    refine ⟨1 + 8 * C, by linarith, ?_⟩
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U hConv f g Jf Jg β Bf Bg hβ₀ hβ₁ hJf hJg
    have hBf_nn : 0 ≤ Bf := holderBudget_nonneg hJf
    have hBg_nn : 0 ≤ Bg := holderBudget_nonneg hJg
    let B₁ : U₁ →L[ℝ] (E →L[ℝ] U₂) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E U₂ W).comp B
    let B₂ : U₂ →L[ℝ] (E →L[ℝ] U₁) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E U₁ W).comp B.flip
    have hB₁_norm : ∀ u L, ‖B₁ u L‖ ≤ Bnorm * ‖u‖ * ‖L‖ := fun u L => by
      change ‖(B u).comp L‖ ≤ Bnorm * ‖u‖ * ‖L‖
      have hu : ‖B u‖ ≤ Bnorm * ‖u‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBnorm0 (norm_nonneg u)) fun v => by
          simpa only [mul_assoc] using hBnorm u v
      exact (ContinuousLinearMap.opNorm_comp_le (B u) L).trans
        (mul_le_mul_of_nonneg_right hu (norm_nonneg L))
    have hB₂_norm : ∀ v L, ‖B₂ v L‖ ≤ Bnorm * ‖v‖ * ‖L‖ := fun v L => by
      change ‖(B.flip v).comp L‖ ≤ Bnorm * ‖v‖ * ‖L‖
      have hv : ‖B.flip v‖ ≤ Bnorm * ‖v‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBnorm0 (norm_nonneg v)) fun u => by
          change ‖B u v‖ ≤ Bnorm * ‖v‖ * ‖u‖
          exact (hBnorm u v).trans_eq (by ring)
      exact (ContinuousLinearMap.opNorm_comp_le (B.flip v) L).trans
        (mul_le_mul_of_nonneg_right hv (norm_nonneg L))
    have hJfLe : HolderBudget (closedPatchJetsOfLe Jf (Nat.le_succ k)) β (4 * Bf) :=
      holderBudget_ofLe_convex hConv Jf hβ₀ hβ₁ hJf (Nat.le_succ k)
    have hJgLe : HolderBudget (closedPatchJetsOfLe Jg (Nat.le_succ k)) β (4 * Bg) :=
      holderBudget_ofLe_convex hConv Jg hβ₀ hβ₁ hJg (Nat.le_succ k)
    have hJfD : HolderBudget Jf.derivative β Bf := by
      obtain ⟨M, H, hB, hSum⟩ := hJf
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    have hJgD : HolderBudget Jg.derivative β Bg := by
      obtain ⟨M, H, hB, hSum⟩ := hJg
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    obtain ⟨J₁, hJ₁⟩ := hIH B₁ Bnorm hBnorm0 hB₁_norm hConv
      (closedPatchJetsOfLe Jf (Nat.le_succ k)) Jg.derivative hβ₀ hβ₁ hJfLe hJgD
    obtain ⟨J₂, hJ₂⟩ := hIH B₂ Bnorm hBnorm0 hB₂_norm hConv
      (closedPatchJetsOfLe Jg (Nat.le_succ k)) Jf.derivative hβ₀ hβ₁ hJgLe hJfD
    let J' := closedPatchJetsAdd J₁ J₂
    have hJ' : HolderBudget J' β (8 * C * Bnorm * Bf * Bg) := by
      have hSum := holderBudget_closedPatchJetsAdd hJ₁ hJ₂
      have h1 : C * Bnorm * (4 * Bf) * Bg = 4 * C * Bnorm * Bf * Bg := by ring
      have h2 : C * Bnorm * (4 * Bg) * Bf = 4 * C * Bnorm * Bf * Bg := by ring
      exact holderBudget_mono hSum (by linarith)
    have hCont0 : ContinuousOn (fun x => B (Jf.value x) (Jg.value x)) (closure U) :=
      B.continuous₂.comp_continuousOn
        ((closedPatchJets_value_continuousOn Jf).prodMk (closedPatchJets_value_continuousOn Jg))
    have hEq0 : EqOn (fun x => B (Jf.value x) (Jg.value x)) (fun x => B (f x) (g x)) U :=
      fun x hx => by dsimp only; rw [Jf.value_eq hx, Jg.value_eq hx]
    have hDeriv : ∀ x ∈ U, HasFDerivWithinAt (fun y => B (f y) (g y))
        (B₁ (f x) (fderivWithin ℝ g U x) + B₂ (g x) (fderivWithin ℝ f U x)) U x := by
      intro x hx
      have hfx := (Jf.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hgx := (Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hBxy := (B.isBoundedBilinearMap.hasFDerivAt (f x, g x)).hasFDerivWithinAt (s := Set.univ)
      have hComp := hBxy.comp x (hfx.prodMk hgx) (fun _ _ => mem_univ _)
      refine hComp.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [B₁, B₂, ContinuousLinearMap.compL_apply, IsBoundedBilinearMap.deriv_apply]
    obtain ⟨M', H', hB', hSum'⟩ := hJ'
    obtain ⟨Mf, Hf, hBf, hSumF⟩ := hJf
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
    have hMf0_le : Mf 0 ≤ Bf := by
      have : Mf 0 ≤ ∑ j ∈ Finset.range (k + 2), Mf j :=
        Finset.single_le_sum (fun j hj => hBf.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hBf.H_nonneg]
    have hMg0_le : Mg 0 ≤ Bg := by
      have : Mg 0 ≤ ∑ j ∈ Finset.range (k + 2), Mg j :=
        Finset.single_le_sum (fun j hj => hBg.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hBg.H_nonneg]
    have hM₀_bd : ∀ x ∈ closure U, ‖B (Jf.value x) (Jg.value x)‖ ≤ Bnorm * Bf * Bg := by
      intro x hx
      have hfx : ‖Jf.value x‖ ≤ Mf 0 := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact hBf.jet_le 0 (Nat.zero_le _) x hx
      have hgx : ‖Jg.value x‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg x, LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 (Nat.zero_le _) x hx
      calc
        ‖B (Jf.value x) (Jg.value x)‖ ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x‖ := hBnorm _ _
        _ ≤ Bnorm * Bf * Bg :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hfx.trans hMf0_le) hBnorm0)
              (hgx.trans hMg0_le) (norm_nonneg _) (by positivity)
    let J := closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv J'
    refine ⟨J, fun j => match j with | 0 => Bnorm * Bf * Bg | m + 1 => M' m, H',
      holderBound_closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv hB' (by positivity) hM₀_bd, ?_⟩
    rw [Finset.sum_range_succ']
    dsimp only
    linarith

end Bilinear

section Composition

/-- On convex open domains, pre-composition by a map `φ` of order `max 1 k` with `φ '' U ⊆ W`
preserves `ClosedPatchJets` of order `k` with a `HolderBudget` linear in `Bg`. -/
theorem exists_closedPatchJets_comp {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ k : ℕ, ∀ (β Kφ : ℝ), 0 ≤ β → β ≤ 1 → 0 ≤ Kφ →
      ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
        {U : Set E} {W : Set V}, Convex ℝ U →
        ∀ {φ : E → V} {g : V → W_sp},
        MapsTo φ U W →
        ∀ (Jφ : ClosedPatchJets U φ (max 1 k)) (Jg : ClosedPatchJets W g k)
        {Bg : ℝ}, HolderBudget Jφ β Kφ → HolderBudget Jg β Bg →
        ∃ J : ClosedPatchJets U (fun x => g (φ x)) k,
          HolderBudget J β (C * Bg) := by
  intro k
  induction k with
  | zero =>
    intro β Kφ hβ₀ hβ₁ hKφ
    refine ⟨1 + Kφ ^ β, by positivity, ?_⟩
    intro W_sp _ _ U W hConvU φ g hMap Jφ Jg Bg hJφ hJg
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
    simp only [Nat.zero_add, Finset.sum_range_one] at hSumG
    have hMg0 : 0 ≤ Mg 0 := hBg.M_nonneg 0 le_rfl
    have hBg_nn : 0 ≤ Bg := by linarith [hBg.H_nonneg]
    have hContφ : ContinuousOn Jφ.value (closure U) := closedPatchJets_value_continuousOn Jφ
    have hImage : MapsTo Jφ.value (closure U) (closure W) := by
      intro x hx
      have hMem := hContφ.image_closure (mem_image_of_mem Jφ.value hx)
      have hEqImg : Jφ.value '' U = φ '' U := by
        ext y
        simp only [mem_image]
        exact ⟨fun ⟨a, ha, hay⟩ => ⟨a, ha, (Jφ.value_eq ha).symm.trans hay⟩,
          fun ⟨a, ha, hay⟩ => ⟨a, ha, (Jφ.value_eq ha).trans hay⟩⟩
      rw [hEqImg] at hMem
      exact closure_mono hMap.image_subset hMem
    have hCont : ContinuousOn (fun x => Jg.value (Jφ.value x)) (closure U) :=
      (closedPatchJets_value_continuousOn Jg).comp hContφ hImage
    have hEq0 : EqOn (fun x => Jg.value (Jφ.value x)) (fun x => g (φ x)) U := fun x hx => by
      dsimp only
      rw [Jφ.value_eq hx, Jg.value_eq (hMap hx)]
    let J := closedPatchJetsZero Jφ.isOpen hCont hEq0
    refine ⟨J, fun _ => Mg 0, Hg * Kφ ^ β,
      holderBound_closedPatchJetsZero Jφ.isOpen hCont hEq0 hMg0
        (mul_nonneg hBg.H_nonneg (Real.rpow_nonneg hKφ _)) ?_ ?_, ?_⟩
    · intro x hx
      rw [value_eq_curryFin0 Jg (Jφ.value x), LinearIsometryEquiv.norm_map]
      exact hBg.jet_le 0 le_rfl (Jφ.value x) (hImage hx)
    · intro x hx y hy _hxy
      have hLip := norm_value_sub_le_lipschitz_of_convex hConvU Jφ hJφ le_rfl hx hy
      have hPow : ‖Jφ.value x - Jφ.value y‖ ^ β ≤ (Kφ * dist x y) ^ β :=
        Real.rpow_le_rpow (norm_nonneg _) hLip hβ₀
      rw [Real.mul_rpow hKφ dist_nonneg] at hPow
      by_cases hEqv : Jφ.value x = Jφ.value y
      · simp only [hEqv, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg hBg.H_nonneg (Real.rpow_nonneg hKφ _))
          (Real.rpow_nonneg dist_nonneg _)
      · have hInc : ‖Jg.value (Jφ.value x) - Jg.value (Jφ.value y)‖ ≤
            Hg * dist (Jφ.value x) (Jφ.value y) ^ β := by
          have hSub : Jg.value (Jφ.value x) - Jg.value (Jφ.value y) =
              (continuousMultilinearCurryFin0 ℝ V W_sp)
                (Jg.jet 0 (Jφ.value x) - Jg.jet 0 (Jφ.value y)) := by
            rw [value_eq_curryFin0 Jg (Jφ.value x), value_eq_curryFin0 Jg (Jφ.value y), ← map_sub]
          rw [hSub, LinearIsometryEquiv.norm_map]
          exact hBg.increment_le (Jφ.value x) (hImage hx) (Jφ.value y) (hImage hy) hEqv
        rw [dist_eq_norm] at hInc
        calc
          ‖Jg.value (Jφ.value x) - Jg.value (Jφ.value y)‖
              ≤ Hg * ‖Jφ.value x - Jφ.value y‖ ^ β := hInc
          _ ≤ Hg * (Kφ ^ β * dist x y ^ β) :=
              mul_le_mul_of_nonneg_left hPow hBg.H_nonneg
          _ = Hg * Kφ ^ β * dist x y ^ β := by ring
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h1 : Mg 0 ≤ Bg := by linarith [hBg.H_nonneg]
      have h2 : Hg ≤ Bg := by linarith
      have h3 : Hg * Kφ ^ β ≤ Bg * Kφ ^ β :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hKφ _)
      linarith
  | succ k ih =>
    intro β Kφ hβ₀ hβ₁ hKφ
    obtain ⟨C_ih, hC_ih, hIH⟩ := ih β (4 * Kφ) hβ₀ hβ₁ (by positivity)
    obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    refine ⟨1 + C_bil * C_ih * Kφ, by positivity, ?_⟩
    intro W_sp _ _ U W hConvU φ g hMap Jφ Jg Bg hJφ hJg
    have hBg_nn : 0 ≤ Bg := holderBudget_nonneg hJg
    have hm : max 1 k ≤ max 1 (k + 1) := max_le_max_left 1 (Nat.le_succ k)
    have hJφLe : HolderBudget (closedPatchJetsOfLe Jφ hm) β (4 * Kφ) :=
      holderBudget_ofLe_convex hConvU Jφ hβ₀ hβ₁ hJφ hm
    have hJgD : HolderBudget Jg.derivative β Bg := by
      obtain ⟨M, H, hB, hSum⟩ := hJg
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    obtain ⟨JgComp, hJgComp⟩ := hIH hConvU hMap (closedPatchJetsOfLe Jφ hm) Jg.derivative hJφLe hJgD
    have hk1_eq : max 1 (k + 1) = k + 1 := max_eq_right (Nat.succ_pos k)
    let Jφ_exact : ClosedPatchJets U φ (k + 1) := hk1_eq ▸ Jφ
    have hJφD_exact : HolderBudget Jφ_exact.derivative β Kφ := by
      have hJ' : HolderBudget Jφ_exact β Kφ := by
        cases hk1_eq
        exact hJφ
      obtain ⟨M, H, hB, hSum⟩ := hJ'
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    let compBilin : (V →L[ℝ] W_sp) →L[ℝ] (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] W_sp) :=
      ContinuousLinearMap.compL ℝ E V W_sp
    have hCompNorm : ∀ L R, ‖compBilin L R‖ ≤ 1 * ‖L‖ * ‖R‖ := fun L R => by
      change ‖L.comp R‖ ≤ 1 * ‖L‖ * ‖R‖
      simpa only [one_mul] using L.opNorm_comp_le R
    obtain ⟨J', hJ'⟩ := hBil compBilin 1 zero_le_one hCompNorm hConvU JgComp Jφ_exact.derivative
      hβ₀ hβ₁ hJgComp hJφD_exact
    have hContφ : ContinuousOn Jφ.value (closure U) := closedPatchJets_value_continuousOn Jφ
    have hImage : MapsTo Jφ.value (closure U) (closure W) := by
      intro x hx
      have hSub := hContφ.image_closure (mem_image_of_mem Jφ.value hx)
      have hEqImg : Jφ.value '' U = φ '' U := by
        ext y
        simp only [mem_image]
        exact ⟨fun ⟨a, ha, hay⟩ => ⟨a, ha, (Jφ.value_eq ha).symm.trans hay⟩,
          fun ⟨a, ha, hay⟩ => ⟨a, ha, (Jφ.value_eq ha).trans hay⟩⟩
      rw [hEqImg] at hSub
      exact closure_mono hMap.image_subset hSub
    have hCont0 : ContinuousOn (fun x => Jg.value (Jφ.value x)) (closure U) :=
      (closedPatchJets_value_continuousOn Jg).comp hContφ hImage
    have hEq0 : EqOn (fun x => Jg.value (Jφ.value x)) (fun x => g (φ x)) U := fun x hx => by
      dsimp only
      rw [Jφ.value_eq hx, Jg.value_eq (hMap hx)]
    have hDeriv : ∀ x ∈ U, HasFDerivWithinAt (fun y => g (φ y))
        (compBilin (fderivWithin ℝ g W (φ x)) (fderivWithin ℝ φ U x)) U x := by
      intro x hx
      have hφx := ((Jφ.contDiffOn.of_le (by exact_mod_cast le_max_left 1 (k + 1))).differentiableOn
        one_ne_zero x hx).hasFDerivWithinAt
      have hgx := ((Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero (φ x) (hMap hx)).hasFDerivWithinAt
      exact hgx.comp x hφx hMap
    have hJ'_mono : HolderBudget J' β (C_bil * C_ih * Kφ * Bg) := by
      have h1 : C_bil * 1 * (C_ih * Bg) * Kφ = C_bil * C_ih * Kφ * Bg := by ring
      exact holderBudget_mono hJ' h1.le
    obtain ⟨M', H', hB', hSum'⟩ := hJ'_mono
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
    have hMg0_le : Mg 0 ≤ Bg := by
      have : Mg 0 ≤ ∑ j ∈ Finset.range (k + 2), Mg j :=
        Finset.single_le_sum (fun j hj => hBg.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hBg.H_nonneg]
    have hM₀_bd : ∀ x ∈ closure U, ‖Jg.value (Jφ.value x)‖ ≤ Bg := fun x hx => by
      rw [value_eq_curryFin0 Jg (Jφ.value x), LinearIsometryEquiv.norm_map]
      exact (hBg.jet_le 0 (Nat.zero_le _) (Jφ.value x) (hImage hx)).trans hMg0_le
    let J := closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv J'
    refine ⟨J, fun j => match j with | 0 => Bg | m + 1 => M' m, H',
      holderBound_closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv hB' hBg_nn hM₀_bd, ?_⟩
    rw [Finset.sum_range_succ']
    dsimp only
    linarith

end Composition

section ReciprocalAndSqrt

/-- On a convex open set, if `0 < c₀ ≤ Jp.value x` on `closure U` and `Jp : ClosedPatchJets U p k`
has `HolderBudget ≤ Bp`, then `x ↦ (p x)⁻¹` has `ClosedPatchJets` of order `k` with uniform
`HolderBudget` depending only on `(k, c₀, Bp)`. -/
theorem exists_closedPatchJets_inv {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∀ (β c₀ Bp : ℝ), 0 ≤ β → β ≤ 1 → 0 < c₀ → 0 ≤ Bp →
      ∃ Binv ≥ 0, ∀ {U : Set E}, Convex ℝ U → ∀ {p : E → ℝ}
        (Jp : ClosedPatchJets U p k), (∀ x ∈ closure U, c₀ ≤ Jp.value x) →
        HolderBudget Jp β Bp →
        ∃ J : ClosedPatchJets U (fun x => (p x)⁻¹) k,
          HolderBudget J β Binv := by
  intro k
  induction k with
  | zero =>
    intro β c₀ Bp hβ₀ hβ₁ hc₀ hBp
    refine ⟨c₀⁻¹ + c₀⁻¹ ^ 2 * Bp, by positivity, ?_⟩
    intro U _hConv p Jp hc₀_bd hJp
    obtain ⟨Mp, Hp, hBp_bd, hSumP⟩ := hJp
    simp only [Nat.zero_add, Finset.sum_range_one] at hSumP
    have hHp_le : Hp ≤ Bp := by linarith [hBp_bd.M_nonneg 0 le_rfl]
    have hPos : ∀ x ∈ closure U, Jp.value x ≠ 0 := fun x hx => (hc₀.trans_le (hc₀_bd x hx)).ne'
    have hCont : ContinuousOn (fun x => (Jp.value x)⁻¹) (closure U) :=
      (closedPatchJets_value_continuousOn Jp).inv₀ hPos
    have hEq0 : EqOn (fun x => (Jp.value x)⁻¹) (fun x => (p x)⁻¹) U := fun x hx => by
      dsimp only
      rw [Jp.value_eq hx]
    let J := closedPatchJetsZero Jp.isOpen hCont hEq0
    refine ⟨J, fun _ => c₀⁻¹, c₀⁻¹ ^ 2 * Hp,
      holderBound_closedPatchJetsZero Jp.isOpen hCont hEq0 (inv_nonneg.mpr hc₀.le)
        (mul_nonneg (sq_nonneg _) hBp_bd.H_nonneg) ?_ ?_, ?_⟩
    · intro x hx
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hc₀.trans_le (hc₀_bd x hx))]
      exact inv_anti₀ hc₀ (hc₀_bd x hx)
    · intro x hx y hy hxy
      have hpx := hc₀.trans_le (hc₀_bd x hx)
      have hpy := hc₀.trans_le (hc₀_bd y hy)
      have hDiff : (Jp.value x)⁻¹ - (Jp.value y)⁻¹ =
          (Jp.value y - Jp.value x) / (Jp.value x * Jp.value y) := by
        field_simp [hpx.ne', hpy.ne']
      have hSub : ‖Jp.value y - Jp.value x‖ ≤ Hp * dist x y ^ β := by
        have hS : Jp.value y - Jp.value x =
            (continuousMultilinearCurryFin0 ℝ E ℝ) (Jp.jet 0 y - Jp.jet 0 x) := by
          rw [value_eq_curryFin0 Jp y, value_eq_curryFin0 Jp x, ← map_sub]
        rw [hS, LinearIsometryEquiv.norm_map, norm_sub_rev]
        exact hBp_bd.increment_le x hx y hy hxy
      rw [Real.norm_eq_abs, hDiff, abs_div, abs_of_pos (mul_pos hpx hpy)]
      have hProd : c₀ ^ 2 ≤ Jp.value x * Jp.value y := by
        rw [sq]
        exact mul_le_mul (hc₀_bd x hx) (hc₀_bd y hy) hc₀.le hpx.le
      calc
        |Jp.value y - Jp.value x| / (Jp.value x * Jp.value y)
            ≤ |Jp.value y - Jp.value x| / c₀ ^ 2 :=
              div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hc₀) hProd
        _ = c₀⁻¹ ^ 2 * ‖Jp.value y - Jp.value x‖ := by
              rw [Real.norm_eq_abs, inv_pow, div_eq_inv_mul]
        _ ≤ c₀⁻¹ ^ 2 * (Hp * dist x y ^ β) := mul_le_mul_of_nonneg_left hSub (by positivity)
        _ = c₀⁻¹ ^ 2 * Hp * dist x y ^ β := by ring
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have := mul_le_mul_of_nonneg_left hHp_le (by positivity : 0 ≤ c₀⁻¹ ^ 2)
      linarith
  | succ k ih =>
    intro β c₀ Bp hβ₀ hβ₁ hc₀ hBp
    obtain ⟨Binv_ih, hBinv_nn, hIH⟩ := ih β c₀ (4 * Bp) hβ₀ hβ₁ hc₀ (by positivity)
    obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    let B₂ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    let Bsmul : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      ContinuousLinearMap.lsmul ℝ ℝ
    have hB₂_norm : ∀ a b : ℝ, ‖B₂ a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by
      simp [B₂]
    have hBsmul_norm : ∀ a : ℝ, ∀ L : E →L[ℝ] ℝ, ‖Bsmul a L‖ ≤ 1 * ‖a‖ * ‖L‖ := fun a L => by
      change ‖a • L‖ ≤ 1 * ‖a‖ * ‖L‖
      rw [one_mul, norm_smul]
    refine ⟨c₀⁻¹ + C_bil * 1 * (C_bil * 1 * Binv_ih * Binv_ih) * Bp, by positivity, ?_⟩
    intro U hConv p Jp hc₀_bd hJp
    have hJpLe : HolderBudget (closedPatchJetsOfLe Jp (Nat.le_succ k)) β (4 * Bp) :=
      holderBudget_ofLe_convex hConv Jp hβ₀ hβ₁ hJp (Nat.le_succ k)
    have hc₀_le : ∀ x ∈ closure U, c₀ ≤ (closedPatchJetsOfLe Jp (Nat.le_succ k)).value x :=
      hc₀_bd
    obtain ⟨Jinv, hJinv⟩ := hIH hConv (closedPatchJetsOfLe Jp (Nat.le_succ k)) hc₀_le hJpLe
    obtain ⟨Jsq, hJsq⟩ := hBil B₂ 1 zero_le_one hB₂_norm hConv Jinv Jinv hβ₀ hβ₁ hJinv hJinv
    let Jneg := closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) Jsq
    have hJneg : HolderBudget Jneg β (C_bil * 1 * Binv_ih * Binv_ih) := by
      have hId : ‖-ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
        rw [norm_neg]
        exact ContinuousLinearMap.norm_id_le
      have h1 := holderBudget_closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) hJsq
      exact holderBudget_mono h1 (mul_le_of_le_one_left (by positivity) hId)
    have hJpD : HolderBudget Jp.derivative β Bp := by
      obtain ⟨M, H, hB, hSum⟩ := hJp
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    obtain ⟨J', hJ'⟩ := hBil Bsmul 1 zero_le_one hBsmul_norm hConv Jneg Jp.derivative
      hβ₀ hβ₁ hJneg hJpD
    have hPos : ∀ x ∈ closure U, Jp.value x ≠ 0 := fun x hx => (hc₀.trans_le (hc₀_bd x hx)).ne'
    have hCont0 : ContinuousOn (fun x => (Jp.value x)⁻¹) (closure U) :=
      (closedPatchJets_value_continuousOn Jp).inv₀ hPos
    have hEq0 : EqOn (fun x => (Jp.value x)⁻¹) (fun x => (p x)⁻¹) U := fun x hx => by
      dsimp only
      rw [Jp.value_eq hx]
    have hDeriv : ∀ x ∈ U, HasFDerivWithinAt (fun y => (p y)⁻¹)
        (Bsmul (-((p x)⁻¹ * (p x)⁻¹)) (fderivWithin ℝ p U x)) U x := by
      intro x hx
      have hpx := ((Jp.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero x hx).hasFDerivWithinAt
      have hp_ne : p x ≠ 0 := by rw [← Jp.value_eq hx]; exact hPos x (subset_closure hx)
      have hInv : HasDerivAt (fun t : ℝ => t⁻¹) (-(p x ^ 2)⁻¹) (p x) := hasDerivAt_inv hp_ne
      have hComp := hInv.comp_hasFDerivWithinAt x hpx
      refine hComp.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [Bsmul, sq, mul_inv_rev]
    obtain ⟨M', H', hB', hSum'⟩ := hJ'
    have hM₀_bd : ∀ x ∈ closure U, ‖(Jp.value x)⁻¹‖ ≤ c₀⁻¹ := fun x hx => by
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hc₀.trans_le (hc₀_bd x hx))]
      exact inv_anti₀ hc₀ (hc₀_bd x hx)
    let J := closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv J'
    refine ⟨J, fun j => match j with | 0 => c₀⁻¹ | m + 1 => M' m, H',
      holderBound_closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv hB' (by positivity) hM₀_bd, ?_⟩
    rw [Finset.sum_range_succ']
    dsimp only
    linarith

/-- On a convex open set, if `0 < c₀ ≤ Jp.value x` on `closure U` and `Jp : ClosedPatchJets U p k`
has `HolderBudget ≤ Bp`, then `x ↦ √(p x)` has `ClosedPatchJets` of order `k` with uniform
`HolderBudget` depending only on `(k, c₀, Bp)`. -/
theorem exists_closedPatchJets_sqrt {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∀ (β c₀ Bp : ℝ), 0 ≤ β → β ≤ 1 → 0 < c₀ → 0 ≤ Bp →
      ∃ Bsq ≥ 0, ∀ {U : Set E}, Convex ℝ U → ∀ {p : E → ℝ}
        (Jp : ClosedPatchJets U p k), (∀ x ∈ closure U, c₀ ≤ Jp.value x) →
        HolderBudget Jp β Bp →
        ∃ J : ClosedPatchJets U (fun x => Real.sqrt (p x)) k,
          HolderBudget J β Bsq := by
  intro k
  induction k with
  | zero =>
    intro β c₀ Bp hβ₀ hβ₁ hc₀ hBp
    refine ⟨Real.sqrt Bp + (2 * Real.sqrt c₀)⁻¹ * Bp, by positivity, ?_⟩
    intro U _hConv p Jp hc₀_bd hJp
    obtain ⟨Mp, Hp, hBp_bd, hSumP⟩ := hJp
    simp only [Nat.zero_add, Finset.sum_range_one] at hSumP
    have hHp_le : Hp ≤ Bp := by linarith [hBp_bd.M_nonneg 0 le_rfl]
    have hMp0_le : Mp 0 ≤ Bp := by linarith [hBp_bd.H_nonneg]
    have hCont : ContinuousOn (fun x => Real.sqrt (Jp.value x)) (closure U) :=
      Real.continuous_sqrt.continuousOn.comp (closedPatchJets_value_continuousOn Jp)
        (fun _ _ => mem_univ _)
    have hEq0 : EqOn (fun x => Real.sqrt (Jp.value x)) (fun x => Real.sqrt (p x)) U := fun x hx => by
      dsimp only
      rw [Jp.value_eq hx]
    let J := closedPatchJetsZero Jp.isOpen hCont hEq0
    refine ⟨J, fun _ => Real.sqrt Bp, (2 * Real.sqrt c₀)⁻¹ * Hp,
      holderBound_closedPatchJetsZero Jp.isOpen hCont hEq0 (Real.sqrt_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hBp_bd.H_nonneg)
        ?_ ?_, ?_⟩
    · intro x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hfx : Jp.value x ≤ Mp 0 := by
        rw [value_eq_curryFin0 Jp x]
        have hx' := hBp_bd.jet_le 0 le_rfl x hx
        rw [← (continuousMultilinearCurryFin0 ℝ E ℝ).norm_map (Jp.jet 0 x), Real.norm_eq_abs] at hx'
        exact (le_abs_self _).trans hx'
      exact Real.sqrt_le_sqrt (hfx.trans hMp0_le)
    · intro x hx y hy hxy
      have hpx := hc₀.trans_le (hc₀_bd x hx)
      have hpy := hc₀.trans_le (hc₀_bd y hy)
      have hSumPos : 0 < Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y) := by positivity
      have hDiff : Real.sqrt (Jp.value x) - Real.sqrt (Jp.value y) =
          (Jp.value x - Jp.value y) / (Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y)) := by
        have hSq : (Real.sqrt (Jp.value x) - Real.sqrt (Jp.value y)) *
            (Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y)) = Jp.value x - Jp.value y := by
          nlinarith [Real.mul_self_sqrt hpx.le, Real.mul_self_sqrt hpy.le]
        exact eq_div_of_mul_eq hSumPos.ne' hSq
      have hDen : 2 * Real.sqrt c₀ ≤ Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y) := by
        have h1 := Real.sqrt_le_sqrt (hc₀_bd x hx)
        have h2 := Real.sqrt_le_sqrt (hc₀_bd y hy)
        linarith
      have hSub : ‖Jp.value x - Jp.value y‖ ≤ Hp * dist x y ^ β := by
        have hS : Jp.value x - Jp.value y =
            (continuousMultilinearCurryFin0 ℝ E ℝ) (Jp.jet 0 x - Jp.jet 0 y) := by
          rw [value_eq_curryFin0 Jp x, value_eq_curryFin0 Jp y, ← map_sub]
        rw [hS, LinearIsometryEquiv.norm_map]
        exact hBp_bd.increment_le x hx y hy hxy
      rw [Real.norm_eq_abs, hDiff, abs_div, abs_of_pos hSumPos]
      calc
        |Jp.value x - Jp.value y| / (Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y))
            ≤ |Jp.value x - Jp.value y| / (2 * Real.sqrt c₀) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hDen
        _ = (2 * Real.sqrt c₀)⁻¹ * ‖Jp.value x - Jp.value y‖ := by
              rw [Real.norm_eq_abs, div_eq_inv_mul]
        _ ≤ (2 * Real.sqrt c₀)⁻¹ * (Hp * dist x y ^ β) :=
              mul_le_mul_of_nonneg_left hSub (by positivity)
        _ = (2 * Real.sqrt c₀)⁻¹ * Hp * dist x y ^ β := by ring
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have := mul_le_mul_of_nonneg_left hHp_le (by positivity : 0 ≤ (2 * Real.sqrt c₀)⁻¹)
      linarith
  | succ k ih =>
    intro β c₀ Bp hβ₀ hβ₁ hc₀ hBp
    obtain ⟨Bsq_ih, hBsq_nn, hIH⟩ := ih β c₀ (4 * Bp) hβ₀ hβ₁ hc₀ (by positivity)
    obtain ⟨Binv, hBinv_nn, hInv⟩ :=
      exists_closedPatchJets_inv (E := E) k β (Real.sqrt c₀) Bsq_ih hβ₀ hβ₁
        (Real.sqrt_pos.mpr hc₀) hBsq_nn
    obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    let Bsmul : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      ContinuousLinearMap.lsmul ℝ ℝ
    have hBsmul_norm : ∀ a : ℝ, ∀ L : E →L[ℝ] ℝ, ‖Bsmul a L‖ ≤ 1 * ‖a‖ * ‖L‖ := fun a L => by
      change ‖a • L‖ ≤ 1 * ‖a‖ * ‖L‖
      rw [one_mul, norm_smul]
    refine ⟨Real.sqrt Bp + C_bil * 1 * ((1 / 2 : ℝ) * Binv) * Bp, by positivity, ?_⟩
    intro U hConv p Jp hc₀_bd hJp
    have hJpLe : HolderBudget (closedPatchJetsOfLe Jp (Nat.le_succ k)) β (4 * Bp) :=
      holderBudget_ofLe_convex hConv Jp hβ₀ hβ₁ hJp (Nat.le_succ k)
    obtain ⟨Jsq, hJsq⟩ := hIH hConv (closedPatchJetsOfLe Jp (Nat.le_succ k)) hc₀_bd hJpLe
    have hSqrtLower : ∀ x ∈ closure U, Real.sqrt c₀ ≤ Jsq.value x := by
      intro x hx
      have hContSq : ContinuousOn (fun y => Real.sqrt (Jp.value y)) (closure U) :=
        Real.continuous_sqrt.continuousOn.comp (closedPatchJets_value_continuousOn Jp)
          (fun _ _ => mem_univ _)
      have hEqSq : EqOn Jsq.value (fun y => Real.sqrt (Jp.value y)) U := fun y hy => by
        have h1 := Jsq.value_eq hy
        have h2 := (closedPatchJetsOfLe Jp (Nat.le_succ k)).value_eq hy
        exact h1.trans (congrArg Real.sqrt h2.symm)
      have hAgree := hEqSq.of_subset_closure (closedPatchJets_value_continuousOn Jsq) hContSq
        subset_closure Subset.rfl hx
      rw [hAgree]
      exact Real.sqrt_le_sqrt (hc₀_bd x hx)
    obtain ⟨Jinv, hJinv⟩ := hInv hConv Jsq hSqrtLower hJsq
    let halfId : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let Jhalf := closedPatchJetsCompCLM halfId Jinv
    have hHalfNorm : ‖halfId‖ ≤ 1 / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun t => ?_
      simp [halfId, mul_comm]
    have hJhalf : HolderBudget Jhalf β ((1 / 2 : ℝ) * Binv) :=
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM halfId hJinv)
        (mul_le_mul_of_nonneg_right hHalfNorm hBinv_nn)
    have hJpD : HolderBudget Jp.derivative β Bp := by
      obtain ⟨M, H, hB, hSum⟩ := hJp
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    obtain ⟨J', hJ'⟩ := hBil Bsmul 1 zero_le_one hBsmul_norm hConv Jhalf Jp.derivative
      hβ₀ hβ₁ hJhalf hJpD
    have hCont0 : ContinuousOn (fun x => Real.sqrt (Jp.value x)) (closure U) :=
      Real.continuous_sqrt.continuousOn.comp (closedPatchJets_value_continuousOn Jp)
        (fun _ _ => mem_univ _)
    have hEq0 : EqOn (fun x => Real.sqrt (Jp.value x)) (fun x => Real.sqrt (p x)) U := fun x hx => by
      dsimp only
      rw [Jp.value_eq hx]
    have hDeriv : ∀ x ∈ U, HasFDerivWithinAt (fun y => Real.sqrt (p y))
        (Bsmul ((1 / 2 : ℝ) * (Real.sqrt (p x))⁻¹) (fderivWithin ℝ p U x)) U x := by
      intro x hx
      have hpx := ((Jp.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero x hx).hasFDerivWithinAt
      have hp_ne : p x ≠ 0 := by
        rw [← Jp.value_eq hx]
        exact (hc₀.trans_le (hc₀_bd x (subset_closure hx))).ne'
      have hId : HasDerivAt id (1 : ℝ) (p x) := hasDerivAt_id (p x)
      have hComp := (HasDerivAt.sqrt hId hp_ne).comp_hasFDerivWithinAt x hpx
      refine hComp.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [Bsmul, mul_comm, mul_assoc]
    obtain ⟨M', H', hB', hSum'⟩ := hJ'
    obtain ⟨Mp, Hp, hBp_bd, hSumP⟩ := hJp
    have hMp0_le : Mp 0 ≤ Bp := by
      have : Mp 0 ≤ ∑ j ∈ Finset.range (k + 2), Mp j :=
        Finset.single_le_sum (fun j hj => hBp_bd.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hBp_bd.H_nonneg]
    have hM₀_bd : ∀ x ∈ closure U, ‖Real.sqrt (Jp.value x)‖ ≤ Real.sqrt Bp := fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hfx : Jp.value x ≤ Mp 0 := by
        rw [value_eq_curryFin0 Jp x]
        have hx' := hBp_bd.jet_le 0 (Nat.zero_le _) x hx
        rw [← (continuousMultilinearCurryFin0 ℝ E ℝ).norm_map (Jp.jet 0 x), Real.norm_eq_abs] at hx'
        exact (le_abs_self _).trans hx'
      exact Real.sqrt_le_sqrt (hfx.trans hMp0_le)
    let J := closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv J'
    refine ⟨J, fun j => match j with | 0 => Real.sqrt Bp | m + 1 => M' m, H',
      holderBound_closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv hB' (Real.sqrt_nonneg _) hM₀_bd, ?_⟩
    rw [Finset.sum_range_succ']
    dsimp only
    linarith

end ReciprocalAndSqrt

end

end DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra