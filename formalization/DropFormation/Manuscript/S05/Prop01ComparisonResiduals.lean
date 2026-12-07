import DropFormation.Manuscript.S05.Prop01ComparisonField
import DropFormation.Manuscript.S05.Prop01Rate
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppB.Lemma01LateralMeasure
import DropFormation.Manuscript.AppF.Lemma04ClosureBounds

/-!
# Residual and closed-patch Hölder bounds for the quintic comparison field

Establishes:
1. Scale covariance of `jet` under the normalized local profile `scaleProfile h z₀ h₀`.
2. Global pointwise bounds for `comparisonBodyForce` and `comparisonWallTraction` in terms of
   `jetScale ν 6` (including the axial traction residual `wallAxialResidual`).
3. Closed-patch Hölder (`ClosedPatchJets` / `HolderBudget`) bounds for:
   - the rescaled radius `ht`,
   - the momentum forcing `-comparisonBodyForce ht Tt` on `unitSlab ht 1`,
   - the polar wall traction `polarTraction ht (-comparisonWallTraction ht Tt)` on `lateralParameters`,
   with constants depending only on `(ν, α₅)` and linear in `localJetSup hl T ν ν z₀`.
-/

namespace DropFormation.Manuscript.S05.Prop01ComparisonResiduals

open Filter MeasureTheory Set ContinuousLinearMap
open AppA.Lemma05Statement AppA.Lemma05ClosedPatchAlgebra
open AppB.Lemma01OrthogonalAction AppB.Lemma01PolarAverage AppB.Lemma01LateralMeasure AppB.Lemma01Statement
open AppB.ScreenedPressureSlab
open AppC.Lemma02Stress AppC.Prop01GraphBoundary AppC.Prop01GraphChange
open AppF.Lemma04ClosureBounds
open S02.Prop01Balance
open Prop01ComparisonRecursion Prop01JetIdentities Prop01JetScale Prop01ExactNormalResidual
open Prop01PolynomialResidual Prop01ComparisonField
open scoped BigOperators ContDiff Topology

noncomputable section

section ScaleProfile

/-- Local rescaled radius profile centered at `(z₀, h₀)`. -/
def scaleProfile (h : ℝ → ℝ) (z₀ h₀ ζ : ℝ) : ℝ :=
  h (z₀ + h₀ * ζ) / h₀

theorem scaleProfile_pos {h : ℝ → ℝ} (hp : ∀ z, 0 < h z) {z₀ h₀ : ℝ} (hh₀ : 0 < h₀) (ζ : ℝ) :
    0 < scaleProfile h z₀ h₀ ζ :=
  div_pos (hp _) hh₀

theorem continuous_scaleProfile {h : ℝ → ℝ} (hc : Continuous h) (z₀ h₀ : ℝ) :
    Continuous (scaleProfile h z₀ h₀) :=
  (hc.comp (continuous_const.add (continuous_const.mul continuous_id))).div_const h₀

theorem contDiff_scaleProfile {h : ℝ → ℝ} {k : ℕ} (hh : ContDiff ℝ k h) (z₀ h₀ : ℝ) :
    ContDiff ℝ k (scaleProfile h z₀ h₀) :=
  (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const h₀

theorem contDiffOn_scaleProfile {h : ℝ → ℝ} {k : ℕ} {z₀ h₀ : ℝ} (hh₀ : 0 < h₀)
    (hh : ContDiffOn ℝ k h (Icc (z₀ - h₀) (z₀ + h₀))) :
    ContDiffOn ℝ k (scaleProfile h z₀ h₀) (Icc (-1 : ℝ) 1) := by
  have hMap : MapsTo (fun ζ : ℝ => z₀ + h₀ * ζ) (Icc (-1 : ℝ) 1) (Icc (z₀ - h₀) (z₀ + h₀)) := by
    intro ζ hζ
    refine ⟨?_, ?_⟩ <;> nlinarith [hζ.1, hζ.2]
  exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hMap).div_const h₀

private theorem hasDerivAt_affine (z₀ h₀ ζ : ℝ) :
    HasDerivAt (fun t : ℝ => z₀ + h₀ * t) h₀ ζ := by
  have h1 := ((hasDerivAt_id' ζ).const_mul h₀).const_add z₀
  rw [mul_one] at h1
  exact h1

private theorem iteratedDeriv_comp_affine {f : ℝ → ℝ} {k : ℕ} {s : Set ℝ} (z₀ h₀ ζ : ℝ)
    (hs : IsOpen s) (hf : ContDiffOn ℝ k f s) (hmem : z₀ + h₀ * ζ ∈ s) :
    iteratedDeriv k (fun t => f (z₀ + h₀ * t)) ζ = h₀ ^ k * iteratedDeriv k f (z₀ + h₀ * ζ) := by
  induction k generalizing ζ with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hEq : (fun t => iteratedDeriv k (fun u => f (z₀ + h₀ * u)) t) =ᶠ[𝓝 ζ]
        fun t => h₀ ^ k * iteratedDeriv k f (z₀ + h₀ * t) := by
      have hAffCont : Continuous fun t : ℝ => z₀ + h₀ * t :=
        continuous_const.add (continuous_const.mul continuous_id)
      filter_upwards [hAffCont.continuousAt.preimage_mem_nhds (hs.mem_nhds hmem)] with t ht
      exact ih t (hf.of_le (by exact_mod_cast Nat.le_succ k)) ht
    rw [iteratedDeriv_succ, hEq.deriv_eq]
    have hDiffWithin : DifferentiableWithinAt ℝ (iteratedDerivWithin k f s) s (z₀ + h₀ * ζ) := by
      have hmn : (k : WithTop ℕ∞) < ((k + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
      exact (hf.contDiffWithinAt hmem).differentiableWithinAt_iteratedDerivWithin hmn
        (by rw [insert_eq_of_mem hmem]; exact hs.uniqueDiffOn)
    have hDiffK : DifferentiableAt ℝ (iteratedDeriv k f) (z₀ + h₀ * ζ) := by
      have hAt : DifferentiableAt ℝ (iteratedDerivWithin k f s) (z₀ + h₀ * ζ) :=
        hDiffWithin.differentiableAt (hs.mem_nhds hmem)
      have hLoc : iteratedDerivWithin k f s =ᶠ[𝓝 (z₀ + h₀ * ζ)] iteratedDeriv k f := by
        filter_upwards [hs.mem_nhds hmem] with y hy
        exact iteratedDerivWithin_of_isOpen hs hy
      exact hAt.congr_of_eventuallyEq hLoc.symm
    have hComp : HasDerivAt (fun t : ℝ => h₀ ^ k * iteratedDeriv k f (z₀ + h₀ * t))
        (h₀ ^ k * (deriv (iteratedDeriv k f) (z₀ + h₀ * ζ) * h₀)) ζ :=
      (hDiffK.hasDerivAt.comp ζ (hasDerivAt_affine z₀ h₀ ζ)).const_mul (h₀ ^ k)
    rw [hComp.deriv, iteratedDeriv_succ]
    ring

theorem iteratedDeriv_scaleProfile {h : ℝ → ℝ} {k : ℕ} {s : Set ℝ} {z₀ h₀ ζ : ℝ}
    (hs : IsOpen s) (hh₀ : 0 < h₀) (hk : 1 ≤ k) (hh : ContDiffOn ℝ k h s) (hmem : z₀ + h₀ * ζ ∈ s) :
    iteratedDeriv k (scaleProfile h z₀ h₀) ζ =
      h₀ ^ (k - 1) * iteratedDeriv k h (z₀ + h₀ * ζ) := by
  have hEq : scaleProfile h z₀ h₀ = fun t => h₀⁻¹ * h (z₀ + h₀ * t) := by
    ext t; simp [scaleProfile, div_eq_inv_mul]
  rw [hEq, iteratedDeriv_const_mul_field, iteratedDeriv_comp_affine z₀ h₀ ζ hs hh hmem]
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp [hh₀.ne']

theorem jet_scaleProfile {h : ℝ → ℝ} {k : ℕ} {s : Set ℝ} {z₀ h₀ ζ : ℝ}
    (hs : IsOpen s) (hh₀ : 0 < h₀) (hk : 1 ≤ k) (hh : ContDiffOn ℝ k h s) (hmem : z₀ + h₀ * ζ ∈ s) :
    jet (scaleProfile h z₀ h₀) k ζ = jet h k (z₀ + h₀ * ζ) := by
  unfold jet
  rw [iteratedDeriv_scaleProfile hs hh₀ hk hh hmem]
  simp only [scaleProfile, div_pow]
  have hne : h₀ ^ (k - 1) ≠ 0 := pow_ne_zero _ hh₀.ne'
  field_simp [hne]

theorem deriv_scaleProfile {h : ℝ → ℝ} {z₀ h₀ ζ : ℝ} (hh₀ : 0 < h₀)
    (hh : DifferentiableAt ℝ h (z₀ + h₀ * ζ)) :
    deriv (scaleProfile h z₀ h₀) ζ = deriv h (z₀ + h₀ * ζ) := by
  have hComp : HasDerivAt (scaleProfile h z₀ h₀) (deriv h (z₀ + h₀ * ζ) * h₀ / h₀) ζ :=
    (hh.hasDerivAt.comp ζ (hasDerivAt_affine z₀ h₀ ζ)).div_const h₀
  rw [hComp.deriv]
  field_simp [hh₀.ne']

theorem abs_jet_le_jetScale_rpow {ν : ℝ} {k j : ℕ} {a : ℕ → ℝ} {s : ℝ}
    (hν : 0 < ν) (hj1 : 1 ≤ j) (hjk : j ≤ k) (hs : jetScale ν k a ≤ s) :
    |a j| ≤ s ^ min (j : ℝ) ν := by
  have hMinPos : 0 < min (j : ℝ) ν := lt_min (by exact_mod_cast hj1) hν
  have hRoot : |a j| ^ (1 / min (j : ℝ) ν) ≤ s :=
    (jet_root_le_jetScale hj1 hjk).trans hs
  have hPow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hRoot hMinPos.le
  rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hMinPos.ne', Real.rpow_one] at hPow
  exact hPow

theorem abs_deriv_le_of_jetScale {h : ℝ → ℝ} {ν δ : ℝ} {k : ℕ} {z : ℝ}
    (hν : 1 ≤ ν) (hk : 1 ≤ k) (hSc : jetScale ν k (fun m => jet h m z) ≤ δ) :
    |deriv h z| ≤ δ := by
  have h1 := abs_jet_le_jetScale_rpow (lt_of_lt_of_le zero_lt_one hν) le_rfl hk hSc
  have hJet1 : jet h 1 z = deriv h z := by simp [jet, iteratedDeriv_one]
  have hMin : min (1 : ℝ) ν = 1 := min_eq_left hν
  rwa [hJet1, Nat.cast_one, hMin, Real.rpow_one] at h1

theorem scaleProfile_bounds_on_Icc {h : ℝ → ℝ} {ν δ₀ z₀ : ℝ}
    (hν : 4 < ν) (_hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 9 / 200)
    (hp : ∀ z, 0 < h z) (hh : ContDiff ℝ 2 h)
    (hSc1 : ∀ z ∈ Ioo (z₀ - h z₀) (z₀ + h z₀), |deriv h z| ≤ δ₀)
    (hSc2 : ∀ z ∈ Ioo (z₀ - h z₀) (z₀ + h z₀), |jet h 2 z| ≤ δ₀) :
    let ht := scaleProfile h z₀ (h z₀)
    (∀ ζ ∈ Icc (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ ht ζ ∧ ht ζ ≤ 11 / 10) ∧
    (∀ ζ ∈ Ioo (-1 : ℝ) 1, |deriv ht ζ| ≤ 1 / 20 ∧ |deriv (deriv ht) ζ| ≤ 1 / 20) := by
  intro ht
  have hh₀ : 0 < h z₀ := hp z₀
  have hDiff : ∀ z, DifferentiableAt ℝ h z := fun z => (hh.differentiable (by decide)) z
  have hMean : ∀ ζ ∈ Icc (-1 : ℝ) 1, |h (z₀ + h z₀ * ζ) - h z₀| ≤ δ₀ * (h z₀ * |ζ|) := by
    intro ζ hζ
    have hConv : Convex ℝ (Icc (-1 : ℝ) 1) := convex_Icc (-1) 1
    have hDerivOn : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt (fun s => h (z₀ + h z₀ * s))
        (deriv h (z₀ + h z₀ * t) * h z₀) (Icc (-1 : ℝ) 1) t := fun t _ =>
      ((hDiff _).hasDerivAt.comp t (hasDerivAt_affine z₀ (h z₀) t)).hasDerivWithinAt
    have hLip : ∀ t ∈ Ioo (-1 : ℝ) 1, ‖deriv h (z₀ + h z₀ * t) * h z₀‖ ≤ δ₀ * h z₀ := fun t ht => by
      have hz : z₀ + h z₀ * t ∈ Ioo (z₀ - h z₀) (z₀ + h z₀) := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hh₀]
      exact mul_le_mul_of_nonneg_right (hSc1 _ hz) hh₀.le
    have hIccLip : ∀ t ∈ Icc (-1 : ℝ) 1, ‖deriv h (z₀ + h z₀ * t) * h z₀‖ ≤ δ₀ * h z₀ := by
      have hContLip : Continuous fun t : ℝ => ‖deriv h (z₀ + h z₀ * t) * h z₀‖ :=
        ((hh.continuous_deriv (by norm_num)).comp
          (continuous_const.add (continuous_const.mul continuous_id)) |>.mul continuous_const).norm
      have hClosed : IsClosed ((fun t : ℝ => ‖deriv h (z₀ + h z₀ * t) * h z₀‖) ⁻¹' Iic (δ₀ * h z₀)) :=
        isClosed_Iic.preimage hContLip
      have hSub : closure (Ioo (-1 : ℝ) 1) ⊆
          (fun t : ℝ => ‖deriv h (z₀ + h z₀ * t) * h z₀‖) ⁻¹' Iic (δ₀ * h z₀) :=
        hClosed.closure_subset_iff.mpr hLip
      rw [closure_Ioo (by norm_num)] at hSub
      exact fun t ht => hSub ht
    have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDerivOn hIccLip hConv
      (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) hζ
    simp only [mul_zero, add_zero, Real.norm_eq_abs] at hMVT
    rw [sub_zero] at hMVT
    calc
      |h (z₀ + h z₀ * ζ) - h z₀| ≤ (δ₀ * h z₀) * |ζ| := hMVT
      _ = δ₀ * (h z₀ * |ζ|) := by ring
  have hRatio : ∀ ζ ∈ Icc (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ ht ζ ∧ ht ζ ≤ 11 / 10 := by
    intro ζ hζ
    have hB := hMean ζ hζ
    have hAbs : |ζ| ≤ 1 := abs_le.mpr hζ
    have hStep : |h (z₀ + h z₀ * ζ) - h z₀| ≤ (1 / 10 : ℝ) * h z₀ := by
      calc
        |h (z₀ + h z₀ * ζ) - h z₀| ≤ δ₀ * (h z₀ * |ζ|) := hB
        _ ≤ (9 / 200) * (h z₀ * 1) :=
            mul_le_mul hδ₁ (mul_le_mul_of_nonneg_left hAbs hh₀.le) (by positivity) (by positivity)
        _ ≤ (1 / 10) * h z₀ := by linarith
    have hLower : (9 / 10 : ℝ) * h z₀ ≤ h (z₀ + h z₀ * ζ) := by linarith [(abs_le.mp hStep).1]
    have hUpper : h (z₀ + h z₀ * ζ) ≤ (11 / 10 : ℝ) * h z₀ := by linarith [(abs_le.mp hStep).2]
    exact ⟨(le_div_iff₀ hh₀).mpr hLower, (div_le_iff₀ hh₀).mpr hUpper⟩
  refine ⟨hRatio, fun ζ hζ => ?_⟩
  have hz : z₀ + h z₀ * ζ ∈ Ioo (z₀ - h z₀) (z₀ + h z₀) := ⟨by nlinarith [hζ.1], by nlinarith [hζ.2]⟩
  have hd1 : |deriv ht ζ| ≤ 1 / 20 := by
    rw [deriv_scaleProfile hh₀ (hDiff _)]
    exact (hSc1 _ hz).trans (by linarith [hδ₁])
  have hd2 : |deriv (deriv ht) ζ| ≤ 1 / 20 := by
    have hIter : deriv (deriv ht) ζ = iteratedDeriv 2 ht ζ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hIter, iteratedDeriv_scaleProfile isOpen_univ hh₀ (by norm_num) hh.contDiffOn (mem_univ _)]
    have hJet2Eq : jet h 2 (z₀ + h z₀ * ζ) = h (z₀ + h z₀ * ζ) * iteratedDeriv 2 h (z₀ + h z₀ * ζ) := by
      simp [jet]
    have hAbs2 : h (z₀ + h z₀ * ζ) * |iteratedDeriv 2 h (z₀ + h z₀ * ζ)| = |jet h 2 (z₀ + h z₀ * ζ)| := by
      rw [hJet2Eq, abs_mul, abs_of_pos (hp _)]
    have hH2 : |h z₀ * iteratedDeriv 2 h (z₀ + h z₀ * ζ)| ≤ (10 / 9 : ℝ) * δ₀ := by
      rw [abs_mul, abs_of_pos hh₀]
      have hLow := (hRatio ζ (Ioo_subset_Icc_self hζ)).1
      dsimp [ht, scaleProfile] at hLow
      have hDiv : h z₀ ≤ (10 / 9 : ℝ) * h (z₀ + h z₀ * ζ) := by
        have h1 : (9 / 10 : ℝ) * h z₀ ≤ h (z₀ + h z₀ * ζ) := (le_div_iff₀ hh₀).mp hLow
        linarith
      calc
        h z₀ * |iteratedDeriv 2 h (z₀ + h z₀ * ζ)|
            ≤ ((10 / 9 : ℝ) * h (z₀ + h z₀ * ζ)) * |iteratedDeriv 2 h (z₀ + h z₀ * ζ)| :=
              mul_le_mul_of_nonneg_right hDiv (abs_nonneg _)
        _ = (10 / 9 : ℝ) * (h (z₀ + h z₀ * ζ) * |iteratedDeriv 2 h (z₀ + h z₀ * ζ)|) := by ring
        _ = (10 / 9 : ℝ) * |jet h 2 (z₀ + h z₀ * ζ)| := by rw [hAbs2]
        _ ≤ (10 / 9 : ℝ) * δ₀ := mul_le_mul_of_nonneg_left (hSc2 _ hz) (by positivity)
    have hEq2 : h z₀ ^ (2 - 1) * iteratedDeriv 2 h (z₀ + h z₀ * ζ) =
        h z₀ * iteratedDeriv 2 h (z₀ + h z₀ * ζ) := by simp
    rw [hEq2]
    have _ := hν
    linarith [hδ₁]
  exact ⟨hd1, hd2⟩

end ScaleProfile

section PointwiseBounds

theorem min_le_sum_map {ν : ℝ} (hν : 4 < ν) (hν5 : ν < 5) (js : List ℕ) (_hPos : ∀ j ∈ js, 1 ≤ j)
    (hSum : 5 ≤ js.sum) :
    ν ≤ (js.map fun (j : ℕ) => min (j : ℝ) ν).sum := by
  by_cases hBig : ∃ j ∈ js, 5 ≤ j
  · obtain ⟨j, hjMem, hj5⟩ := hBig
    have hjMin : ν ≤ min (j : ℝ) ν :=
      le_min ((show (5 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj5).trans' (by linarith)) le_rfl
    have hMem : min (j : ℝ) ν ∈ js.map (fun (m : ℕ) => min (m : ℝ) ν) :=
      List.mem_map.mpr ⟨j, hjMem, rfl⟩
    have hAllNN : ∀ x ∈ js.map (fun (m : ℕ) => min (m : ℝ) ν), 0 ≤ x := by
      intro x hx
      obtain ⟨m, _hm, rfl⟩ := List.mem_map.mp hx
      exact le_min (Nat.cast_nonneg m) (by linarith)
    exact hjMin.trans (List.single_le_sum hAllNN _ hMem)
  · push Not at hBig
    have hEq : js.map (fun (m : ℕ) => min (m : ℝ) ν) = js.map (fun (m : ℕ) => (m : ℝ)) := by
      refine List.map_congr_left fun m hm => ?_
      have hm4 : m ≤ 4 := Nat.lt_succ_iff.mp (hBig m hm)
      exact min_eq_left ((show (m : ℝ) ≤ 4 by exact_mod_cast hm4).trans (by linarith))
    have hCastSum : (js.map fun (m : ℕ) => (m : ℝ)).sum = (js.sum : ℝ) := by simp
    rw [hEq, hCastSum]
    have h5 : (5 : ℝ) ≤ (js.sum : ℝ) := by exact_mod_cast hSum
    linarith

private theorem list_prod_rpow_eq_rpow_sum {s : ℝ} (hs0 : 0 ≤ s) (l : List ℝ) (hl : ∀ x ∈ l, 0 < x) :
    (l.map fun x => s ^ x).prod = s ^ l.sum := by
  by_cases hsZero : s = 0
  · subst hsZero
    cases l with
    | nil => simp
    | cons x xs =>
      have hx : 0 < x := hl x List.mem_cons_self
      have hxs : 0 ≤ xs.sum := List.sum_nonneg fun y hy => (hl y (List.mem_cons_of_mem _ hy)).le
      have hSumPos : 0 < x + xs.sum := by linarith
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.zero_rpow hx.ne',
        Real.zero_rpow hSumPos.ne', zero_mul]
  · have hsPos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsZero)
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, List.sum_cons,
        ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), ← Real.rpow_add hsPos]

private theorem rpow_sum_le_rpow_nu {ν s : ℝ} (hν : 4 < ν) (hν5 : ν < 5) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (js : List ℕ) (hPos : ∀ j ∈ js, 1 ≤ j) (hSum : 5 ≤ js.sum) :
    (js.map fun (j : ℕ) => s ^ min (j : ℝ) ν).prod ≤ s ^ ν := by
  have hMap : (js.map fun (j : ℕ) => s ^ min (j : ℝ) ν) =
      (js.map fun (j : ℕ) => min (j : ℝ) ν).map (fun x => s ^ x) := by
    rw [List.map_map]; rfl
  have hPosL : ∀ x ∈ js.map (fun (j : ℕ) => min (j : ℝ) ν), 0 < x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact lt_min (by exact_mod_cast hPos j hj) (by linarith)
  rw [hMap, list_prod_rpow_eq_rpow_sum hs0 _ hPosL]
  exact Real.rpow_le_rpow_of_exponent_ge' hs0 hs1 (by linarith) (min_le_sum_map hν hν5 js hPos hSum)

private theorem list_prod_abs_le {s ν : ℝ} {a : ℕ → ℝ} (hs0 : 0 ≤ s)
    (js : List ℕ) (hBd : ∀ j ∈ js, |a j| ≤ s ^ min (j : ℝ) ν) :
    |(js.map a).prod| ≤ (js.map fun (j : ℕ) => s ^ min (j : ℝ) ν).prod := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul]
    exact mul_le_mul (hBd j List.mem_cons_self)
      (ih fun u hu => hBd u (List.mem_cons_of_mem _ hu))
      (abs_nonneg _) (Real.rpow_nonneg hs0 _)

private theorem abs_evalEvenSq_le_of_small {ν s rsq θ : ℝ} {a : ℕ → ℝ} {m : ℕ}
    (hν : 4 < ν) (hν5 : ν < 5) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 0 ≤ rsq) (hr1 : rsq ≤ 1)
    (ha : ∀ j, 1 ≤ j → j ≤ m → |a j| ≤ s ^ min (j : ℝ) ν)
    (p : Expansion) (hp : ∀ t ∈ p, t.powers.force ≤ 1 ∧ 5 ≤ t.powers.jets.sum ∧
      ∀ j ∈ t.powers.jets, 1 ≤ j ∧ j ≤ m) :
    |evalEvenSq rsq θ a p| ≤
      ((p.map fun t => |(t.coeff : ℝ)|).sum) * (1 + |θ|) * s ^ ν := by
  induction p with
  | nil => simp [evalEvenSq]
  | cons t p ih =>
    have hRest := ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))
    simp only [evalEvenSq, List.map_cons, List.sum_cons] at hRest ⊢
    obtain ⟨htF, htS, htJ⟩ := hp t List.mem_cons_self
    have hRad : |rsq ^ (t.powers.radial / 2)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hr0 _)]
      exact pow_le_one₀ hr0 hr1
    have hForce : |θ ^ t.powers.force| ≤ 1 + |θ| := by
      have hPow : t.powers.force = 0 ∨ t.powers.force = 1 := by omega
      rcases hPow with h0 | h1
      · simp [h0, abs_nonneg θ]
      · simp [h1]
    have hProd : |(t.powers.jets.map a).prod| ≤ s ^ ν := by
      have h1 := list_prod_abs_le (ν := ν) (a := a) hs0 t.powers.jets
        fun j hj => ha j (htJ j hj).1 (htJ j hj).2
      exact h1.trans (rpow_sum_le_rpow_nu hν hν5 hs0 hs1 t.powers.jets (fun j hj => (htJ j hj).1) htS)
    have hTerm : |(t.coeff : ℝ) * rsq ^ (t.powers.radial / 2) * θ ^ t.powers.force *
        (t.powers.jets.map a).prod| ≤ |(t.coeff : ℝ)| * (1 + |θ|) * s ^ ν := by
      rw [abs_mul, abs_mul, abs_mul]
      have h1 : |(t.coeff : ℝ)| * |rsq ^ (t.powers.radial / 2)| ≤ |(t.coeff : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left hRad (abs_nonneg _)
      have h2 : |(t.coeff : ℝ)| * |rsq ^ (t.powers.radial / 2)| * |θ ^ t.powers.force| ≤
          |(t.coeff : ℝ)| * (1 + |θ|) := by
        have := mul_le_mul h1 hForce (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
        simpa only [mul_one] using this
      calc
        |(t.coeff : ℝ)| * |rsq ^ (t.powers.radial / 2)| * |θ ^ t.powers.force| *
            |(t.powers.jets.map a).prod|
            ≤ (|(t.coeff : ℝ)| * (1 + |θ|)) * s ^ ν :=
              mul_le_mul h2 hProd (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by positivity))
        _ = |(t.coeff : ℝ)| * (1 + |θ|) * s ^ ν := by ring
    calc
      |(t.coeff : ℝ) * rsq ^ (t.powers.radial / 2) * θ ^ t.powers.force * (t.powers.jets.map a).prod +
          (p.map fun t => ↑t.coeff * rsq ^ (t.powers.radial / 2) * θ ^ t.powers.force *
            (t.powers.jets.map a).prod).sum|
          ≤ |(t.coeff : ℝ) * rsq ^ (t.powers.radial / 2) * θ ^ t.powers.force *
              (t.powers.jets.map a).prod| +
            |(p.map fun t => ↑t.coeff * rsq ^ (t.powers.radial / 2) * θ ^ t.powers.force *
              (t.powers.jets.map a).prod).sum| := abs_add_le _ _
      _ ≤ |(t.coeff : ℝ)| * (1 + |θ|) * s ^ ν + (p.map fun t => |(t.coeff : ℝ)|).sum * (1 + |θ|) * s ^ ν :=
          add_le_add hTerm hRest
      _ = (|(t.coeff : ℝ)| + (p.map fun t => |(t.coeff : ℝ)|).sum) * (1 + |θ|) * s ^ ν := by ring

private theorem radMomEvenPoly_props :
    ∀ t ∈ radMomEvenPoly, t.powers.force ≤ 1 ∧ 5 ≤ t.powers.jets.sum ∧
      ∀ j ∈ t.powers.jets, 1 ≤ j ∧ j ≤ 6 := by decide +kernel

private theorem axMomPoly_props :
    ∀ t ∈ axMomPoly, t.powers.force ≤ 1 ∧ 5 ≤ t.powers.jets.sum ∧
      ∀ j ∈ t.powers.jets, 1 ≤ j ∧ j ≤ 5 := by decide +kernel

private theorem radialTraction_C5_props :
    ∀ t ∈ radialTraction C5, t.powers.force ≤ 1 ∧ 5 ≤ t.powers.jets.sum ∧
      ∀ j ∈ t.powers.jets, 1 ≤ j ∧ j ≤ 5 := by decide +kernel

private theorem axialTractionPoly_props :
    ∀ t ∈ axialTractionPoly, t.powers.force ≤ 1 ∧ 5 ≤ t.powers.jets.sum ∧
      ∀ j ∈ t.powers.jets, 1 ≤ j ∧ j ≤ 5 := by decide +kernel

private theorem evaluate_one_eq_evalEvenSq (θ : ℝ) (a : ℕ → ℝ) (p : Expansion) :
    evaluate 1 θ a p = evalEvenSq 1 θ a p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [evaluate, evalEvenSq, Term.eval, List.map_cons, List.sum_cons, ih]
    simp [Powers.eval, mul_assoc]

theorem normalTail_eq_rationalized (a₁ : ℝ) :
    normalTail a₁ =
      a₁ ^ 6 * (-5 / 8 + 15 / 64 * a₁ ^ 2 - 9 / 64 * a₁ ^ 4) *
        ((1 + a₁ ^ 2) * (Prop01ExactNormalResidual.normalFactor a₁ + normalPolynomial a₁))⁻¹ := by
  let nf := Prop01ExactNormalResidual.normalFactor a₁
  let P := normalPolynomial a₁
  have h1p : 0 < 1 + a₁ ^ 2 := by positivity
  have hnf_pos : 0 < nf := by dsimp [nf, Prop01ExactNormalResidual.normalFactor]; positivity
  have hnf_sq : (1 + a₁ ^ 2) * nf ^ 2 = 1 := by
    dsimp [nf, Prop01ExactNormalResidual.normalFactor]
    rw [inv_pow, Real.sq_sqrt h1p.le]
    field_simp [h1p.ne']
  have hPolyPos : (1 : ℝ) / 2 ≤ P := by
    dsimp [P, normalPolynomial]
    nlinarith [sq_nonneg (a₁ ^ 2 - 2 / 3)]
  have hDenPos : 0 < nf + P := by linarith
  have hFullDen : (1 + a₁ ^ 2) * (nf + P) ≠ 0 := by positivity
  have hDiffMul : (nf - P) * ((1 + a₁ ^ 2) * (nf + P)) =
      (1 + a₁ ^ 2) * nf ^ 2 - (1 + a₁ ^ 2) * P ^ 2 := by ring
  rw [hnf_sq] at hDiffMul
  have hPoly : 1 - (1 + a₁ ^ 2) * P ^ 2 =
      a₁ ^ 6 * (-5 / 8 + 15 / 64 * a₁ ^ 2 - 9 / 64 * a₁ ^ 4) := by
    dsimp [P, normalPolynomial]
    ring
  rw [hPoly] at hDiffMul
  change nf - P = _
  exact (eq_mul_inv_iff_mul_eq₀ hFullDen).mpr hDiffMul

theorem normalCubeTail_eq_rationalized (a₁ : ℝ) :
    normalCubeTail a₁ =
      a₁ ^ 6 * (-35 / 8 - 105 / 64 * a₁ ^ 2 + 21 / 64 * a₁ ^ 4 - 315 / 64 * a₁ ^ 6 - 225 / 64 * a₁ ^ 8) *
        ((1 + a₁ ^ 2) ^ 3 * (Prop01ExactNormalResidual.normalFactor a₁ ^ 3 + normalCubePolynomial a₁))⁻¹ := by
  let nf := Prop01ExactNormalResidual.normalFactor a₁
  let Q := normalCubePolynomial a₁
  have h1p : 0 < 1 + a₁ ^ 2 := by positivity
  have hnf_pos : 0 < nf := by dsimp [nf, Prop01ExactNormalResidual.normalFactor]; positivity
  have hnf_sq : (1 + a₁ ^ 2) * nf ^ 2 = 1 := by
    dsimp [nf, Prop01ExactNormalResidual.normalFactor]
    rw [inv_pow, Real.sq_sqrt h1p.le]
    field_simp [h1p.ne']
  have hnf6 : (1 + a₁ ^ 2) ^ 3 * (nf ^ 3) ^ 2 = 1 := by
    calc
      (1 + a₁ ^ 2) ^ 3 * (nf ^ 3) ^ 2 = ((1 + a₁ ^ 2) * nf ^ 2) ^ 3 := by ring
      _ = 1 ^ 3 := by rw [hnf_sq]
      _ = 1 := one_pow 3
  have hDenPos : 0 < nf ^ 3 + Q := by
    have hQ : (1 / 2 : ℝ) ≤ Q := by
      dsimp [Q, normalCubePolynomial]
      nlinarith [sq_nonneg (a₁ ^ 2 - 2 / 5)]
    linarith [pow_pos hnf_pos 3]
  have hFullDen : (1 + a₁ ^ 2) ^ 3 * (nf ^ 3 + Q) ≠ 0 := by positivity
  have hDiffMul : (nf ^ 3 - Q) * ((1 + a₁ ^ 2) ^ 3 * (nf ^ 3 + Q)) =
      (1 + a₁ ^ 2) ^ 3 * (nf ^ 3) ^ 2 - (1 + a₁ ^ 2) ^ 3 * Q ^ 2 := by ring
  rw [hnf6] at hDiffMul
  have hPoly : 1 - (1 + a₁ ^ 2) ^ 3 * Q ^ 2 =
      a₁ ^ 6 * (-35 / 8 - 105 / 64 * a₁ ^ 2 + 21 / 64 * a₁ ^ 4 - 315 / 64 * a₁ ^ 6 - 225 / 64 * a₁ ^ 8) := by
    dsimp [Q, normalCubePolynomial]
    ring
  rw [hPoly] at hDiffMul
  change nf ^ 3 - Q = _
  exact (eq_mul_inv_iff_mul_eq₀ hFullDen).mpr hDiffMul

theorem normalTailD_eq_rationalized (a₁ a₂ : ℝ) (ha₁ : |a₁| ≤ 1 / 2) :
    normalTailD a₁ a₂ =
      a₁ ^ 5 * a₂ * (-15 / 4 - 5 / 4 * a₁ ^ 2 + 15 / 4 * a₁ ^ 4 + 9 / 4 * a₁ ^ 6) *
        ((1 + a₁ ^ 2) ^ 3 * (1 - 3 * a₁ ^ 2 / 2 + Prop01ExactNormalResidual.normalFactor a₁ ^ 3))⁻¹ := by
  let nf := Prop01ExactNormalResidual.normalFactor a₁
  have h1p : 0 < 1 + a₁ ^ 2 := by positivity
  have hnf_pos : 0 < nf := by dsimp [nf, Prop01ExactNormalResidual.normalFactor]; positivity
  have hnf_sq : (1 + a₁ ^ 2) * nf ^ 2 = 1 := by
    dsimp [nf, Prop01ExactNormalResidual.normalFactor]
    rw [inv_pow, Real.sq_sqrt h1p.le]
    field_simp [h1p.ne']
  have hnf6 : (1 + a₁ ^ 2) ^ 3 * (nf ^ 3) ^ 2 = 1 := by
    calc
      (1 + a₁ ^ 2) ^ 3 * (nf ^ 3) ^ 2 = ((1 + a₁ ^ 2) * nf ^ 2) ^ 3 := by ring
      _ = 1 ^ 3 := by rw [hnf_sq]
      _ = 1 := one_pow 3
  have ha1sq : a₁ ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_le.mp ha₁]
  have hDenPos : 0 < 1 - 3 * a₁ ^ 2 / 2 + nf ^ 3 := by
    linarith [pow_pos hnf_pos 3]
  have hFullDen : (1 + a₁ ^ 2) ^ 3 * (1 - 3 * a₁ ^ 2 / 2 + nf ^ 3) ≠ 0 := by positivity
  have hDiffMul : (1 - 3 * a₁ ^ 2 / 2 - nf ^ 3) * ((1 + a₁ ^ 2) ^ 3 * (1 - 3 * a₁ ^ 2 / 2 + nf ^ 3)) =
      (1 + a₁ ^ 2) ^ 3 * (1 - 3 * a₁ ^ 2 / 2) ^ 2 - (1 + a₁ ^ 2) ^ 3 * (nf ^ 3) ^ 2 := by ring
  rw [hnf6] at hDiffMul
  have hPoly : (1 + a₁ ^ 2) ^ 3 * (1 - 3 * a₁ ^ 2 / 2) ^ 2 - 1 =
      a₁ ^ 4 * (-15 / 4 - 5 / 4 * a₁ ^ 2 + 15 / 4 * a₁ ^ 4 + 9 / 4 * a₁ ^ 6) := by ring
  rw [hPoly] at hDiffMul
  have hSub : 1 - 3 * a₁ ^ 2 / 2 - nf ^ 3 =
      a₁ ^ 4 * (-15 / 4 - 5 / 4 * a₁ ^ 2 + 15 / 4 * a₁ ^ 4 + 9 / 4 * a₁ ^ 6) *
        ((1 + a₁ ^ 2) ^ 3 * (1 - 3 * a₁ ^ 2 / 2 + nf ^ 3))⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hFullDen).mpr hDiffMul
  change a₁ * a₂ * (1 - 3 * a₁ ^ 2 / 2 - nf ^ 3) = _
  rw [hSub]
  ring

theorem abs_normalTail_le {ν s a₁ : ℝ} (hν : 4 < ν) (hν6 : ν ≤ 6) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (ha₁ : |a₁| ≤ s) :
    |normalTail a₁| ≤ 2 * s ^ ν := by
  have hs1' : s ≤ 1 := by linarith
  have hAbs1 : |a₁| ≤ 1 / 2 := ha₁.trans hs1
  have ha1sq : a₁ ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_le.mp hAbs1]
  have hNf : (1 / 2 : ℝ) ≤ Prop01ExactNormalResidual.normalFactor a₁ := by
    dsimp [Prop01ExactNormalResidual.normalFactor]
    have hSqrt : Real.sqrt (1 + a₁ ^ 2) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, by linarith⟩
    rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    linarith
  have hPoly : (1 / 2 : ℝ) ≤ normalPolynomial a₁ := by
    dsimp [normalPolynomial]
    nlinarith [sq_nonneg a₁]
  have hDen : 1 ≤ (1 + a₁ ^ 2) * (Prop01ExactNormalResidual.normalFactor a₁ + normalPolynomial a₁) := by
    have h1 : 1 ≤ 1 + a₁ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have h2 : 1 ≤ Prop01ExactNormalResidual.normalFactor a₁ + normalPolynomial a₁ := by linarith
    nlinarith
  have hNum : |-5 / 8 + 15 / 64 * a₁ ^ 2 - 9 / 64 * a₁ ^ 4| ≤ 2 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg a₁, pow_nonneg (sq_nonneg a₁) 2]
  rw [normalTail_eq_rationalized, abs_mul, abs_mul, abs_inv, abs_of_pos (lt_of_lt_of_le zero_lt_one hDen)]
  have hInv : ((1 + a₁ ^ 2) * (Prop01ExactNormalResidual.normalFactor a₁ + normalPolynomial a₁))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hDen
  have hPow : |a₁ ^ 6| ≤ s ^ ν := by
    rw [abs_pow]
    calc
      |a₁| ^ 6 ≤ s ^ 6 := pow_le_pow_left₀ (abs_nonneg _) ha₁ 6
      _ = s ^ (6 : ℝ) := by norm_cast
      _ ≤ s ^ ν := Real.rpow_le_rpow_of_exponent_ge' hs0 hs1' (by linarith) hν6
  calc
    |a₁ ^ 6| * |-5 / 8 + 15 / 64 * a₁ ^ 2 - 9 / 64 * a₁ ^ 4| *
        ((1 + a₁ ^ 2) * (Prop01ExactNormalResidual.normalFactor a₁ + normalPolynomial a₁))⁻¹
        ≤ s ^ ν * 2 * 1 :=
          mul_le_mul (mul_le_mul hPow hNum (abs_nonneg _) (Real.rpow_nonneg hs0 _)) hInv
            (by positivity) (by positivity)
    _ = 2 * s ^ ν := by ring

theorem abs_normalCubeTail_le {ν s a₁ : ℝ} (hν : 4 < ν) (hν6 : ν ≤ 6) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (ha₁ : |a₁| ≤ s) :
    |normalCubeTail a₁| ≤ 12 * s ^ ν := by
  have hs1' : s ≤ 1 := by linarith
  have hAbs1 : |a₁| ≤ 1 / 2 := ha₁.trans hs1
  have ha1sq : a₁ ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_le.mp hAbs1]
  have hNf : (4 / 5 : ℝ) ≤ Prop01ExactNormalResidual.normalFactor a₁ := by
    dsimp [Prop01ExactNormalResidual.normalFactor]
    have hSqrt : Real.sqrt (1 + a₁ ^ 2) ≤ 5 / 4 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, by linarith⟩
    rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    linarith
  have hNf3 : (64 / 125 : ℝ) ≤ Prop01ExactNormalResidual.normalFactor a₁ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) hNf 3
    linarith
  have hQ : (5 / 8 : ℝ) ≤ normalCubePolynomial a₁ := by
    dsimp [normalCubePolynomial]
    nlinarith [sq_nonneg a₁]
  have hDen : 1 ≤ (1 + a₁ ^ 2) ^ 3 * (Prop01ExactNormalResidual.normalFactor a₁ ^ 3 + normalCubePolynomial a₁) := by
    have h1 : 1 ≤ (1 + a₁ ^ 2) ^ 3 := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : 1 ≤ Prop01ExactNormalResidual.normalFactor a₁ ^ 3 + normalCubePolynomial a₁ := by linarith
    nlinarith
  have hNum : |-35 / 8 - 105 / 64 * a₁ ^ 2 + 21 / 64 * a₁ ^ 4 - 315 / 64 * a₁ ^ 6 - 225 / 64 * a₁ ^ 8| ≤ 12 := by
    have h4 : a₁ ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg a₁]
    have h6 : a₁ ^ 6 ≤ 1 / 64 := by nlinarith [sq_nonneg a₁]
    have h8 : a₁ ^ 8 ≤ 1 / 256 := by nlinarith [sq_nonneg a₁]
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;> linarith [sq_nonneg a₁, pow_nonneg (sq_nonneg a₁) 2, pow_nonneg (sq_nonneg a₁) 3, pow_nonneg (sq_nonneg a₁) 4]
  rw [normalCubeTail_eq_rationalized, abs_mul, abs_mul, abs_inv,
    abs_of_pos (lt_of_lt_of_le zero_lt_one hDen)]
  have hInv : ((1 + a₁ ^ 2) ^ 3 * (Prop01ExactNormalResidual.normalFactor a₁ ^ 3 + normalCubePolynomial a₁))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hDen
  have hPow : |a₁ ^ 6| ≤ s ^ ν := by
    rw [abs_pow]
    calc
      |a₁| ^ 6 ≤ s ^ 6 := pow_le_pow_left₀ (abs_nonneg _) ha₁ 6
      _ = s ^ (6 : ℝ) := by norm_cast
      _ ≤ s ^ ν := Real.rpow_le_rpow_of_exponent_ge' hs0 hs1' (by linarith) hν6
  calc
    |a₁ ^ 6| * |-35 / 8 - 105 / 64 * a₁ ^ 2 + 21 / 64 * a₁ ^ 4 - 315 / 64 * a₁ ^ 6 - 225 / 64 * a₁ ^ 8| *
        ((1 + a₁ ^ 2) ^ 3 * (Prop01ExactNormalResidual.normalFactor a₁ ^ 3 + normalCubePolynomial a₁))⁻¹
        ≤ s ^ ν * 12 * 1 :=
          mul_le_mul (mul_le_mul hPow hNum (abs_nonneg _) (Real.rpow_nonneg hs0 _)) hInv
            (by positivity) (by positivity)
    _ = 12 * s ^ ν := by ring

theorem abs_wallAxialResidual_le {ν s θ : ℝ} {a : ℕ → ℝ}
    (hν : 4 < ν) (hν5 : ν < 5) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (ha : ∀ j, 1 ≤ j → j ≤ 5 → |a j| ≤ s ^ min (j : ℝ) ν) :
    |wallAxialResidual θ a| ≤
      ((axialTractionPoly.map fun t => |(t.coeff : ℝ)|).sum + 14) * (1 + |θ|) * s ^ ν := by
  have hs1' : s ≤ 1 := by linarith
  have ha1 : |a 1| ≤ s := by
    simpa [min_eq_left (by linarith : (1 : ℝ) ≤ ν)] using ha 1 le_rfl (by norm_num)
  have ha2 : |a 2| ≤ 1 := by
    have h2 := ha 2 (by norm_num) (by norm_num)
    rw [Nat.cast_ofNat, min_eq_left (by linarith : (2 : ℝ) ≤ ν)] at h2
    exact h2.trans (Real.rpow_le_one hs0 hs1' (by norm_num))
  have ha1_bd : |a 1| ≤ 1 := ha1.trans hs1'
  have hPoly := abs_evalEvenSq_le_of_small (rsq := 1) (θ := θ) hν hν5 hs0 hs1' zero_le_one le_rfl ha
    axialTractionPoly axialTractionPoly_props
  rw [← evaluate_one_eq_evalEvenSq] at hPoly
  have hT1 : |a 1 * normalTail (a 1)| ≤ 2 * s ^ ν := by
    rw [abs_mul]
    calc
      |a 1| * |normalTail (a 1)| ≤ 1 * (2 * s ^ ν) :=
        mul_le_mul ha1_bd (abs_normalTail_le hν (by linarith) hs0 hs1 ha1) (abs_nonneg _) zero_le_one
      _ = 2 * s ^ ν := one_mul _
  have hT2 : |a 1 * a 2 * normalCubeTail (a 1)| ≤ 12 * s ^ ν := by
    rw [abs_mul, abs_mul]
    calc
      |a 1| * |a 2| * |normalCubeTail (a 1)| ≤ (1 * 1) * (12 * s ^ ν) :=
        mul_le_mul (mul_le_mul ha1_bd ha2 (abs_nonneg _) zero_le_one)
          (abs_normalCubeTail_le hν (by linarith) hs0 hs1 ha1) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
      _ = 12 * s ^ ν := by ring
  have hTheta : (14 : ℝ) * s ^ ν ≤ 14 * (1 + |θ|) * s ^ ν := by
    nlinarith [abs_nonneg θ, Real.rpow_nonneg hs0 ν]
  have _ := hν5
  unfold wallAxialResidual
  calc
    |evaluate 1 θ a axialTractionPoly + a 1 * normalTail (a 1) + a 1 * a 2 * normalCubeTail (a 1)|
        ≤ |evaluate 1 θ a axialTractionPoly| + |a 1 * normalTail (a 1)| +
            |a 1 * a 2 * normalCubeTail (a 1)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (axialTractionPoly.map fun t => |(t.coeff : ℝ)|).sum * (1 + |θ|) * s ^ ν +
          (2 * s ^ ν + 12 * s ^ ν) := by linarith
    _ ≤ (axialTractionPoly.map fun t => |(t.coeff : ℝ)|).sum * (1 + |θ|) * s ^ ν +
          14 * (1 + |θ|) * s ^ ν := by linarith
    _ = ((axialTractionPoly.map fun t => |(t.coeff : ℝ)|).sum + 14) * (1 + |θ|) * s ^ ν := by ring

theorem exists_comparison_global_pointwise_bounds {ν : ℝ} (hν4 : 4 < ν) (hν5 : ν < 5) :
    ∃ C > 0, ∀ {h : ℝ → ℝ} (T : ℝ),
      (∀ z, 0 < h z) → ContDiff ℝ 6 h →
      (∀ z, jetScale ν 6 (fun k => jet h k z) ≤ 1 / 2) →
      (∀ x : Cartesian, rSq x ≤ h (x 2) ^ 2 →
        ‖comparisonBodyForce h T x‖ ≤
          C * (h (x 2))⁻¹ ^ 2 * (1 + |T / h (x 2)|) *
            (jetScale ν 6 (fun k => jet h k (x 2))) ^ ν) ∧
      (∀ q : ℝ × Real.Angle,
        ‖comparisonWallTraction h T (wallPoint h q.2 q.1)‖ ≤
          C * (h q.1)⁻¹ * (1 + |T / h q.1|) *
            (jetScale ν 6 (fun k => jet h k q.1)) ^ ν) := by
  let C_rm := (radMomEvenPoly.map fun t => |(t.coeff : ℝ)|).sum
  let C_ex := quinticResidualConstant + 5
  let C_wa := (axialTractionPoly.map fun t => |(t.coeff : ℝ)|).sum + 14
  let C₀ := max C_rm (max C_ex C_wa)
  have hC_wa_nn : 0 ≤ C_wa := add_nonneg
    (List.sum_nonneg fun _ hx => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
    (by norm_num)
  have hC0_wa : C_wa ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hC0_nn : 0 ≤ C₀ := hC_wa_nn.trans hC0_wa
  refine ⟨3 * C₀ + 1, by linarith, fun {h} T hp _hh hSc => ?_⟩
  have hC0_rm : C_rm ≤ C₀ := le_max_left _ _
  have hC0_ex : C_ex ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hMin5 : min (5 : ℝ) ν = ν := min_eq_right hν5.le
  refine ⟨fun x hRad => ?_, fun q => ?_⟩
  · let z := x 2
    let s := jetScale ν 6 (fun k => jet h k z)
    have hs0 : 0 ≤ s := jetScale_nonneg ν 6 _
    have hs_half : s ≤ 1 / 2 := hSc z
    have hs1 : s ≤ 1 := hs_half.trans (by norm_num)
    have ha : ∀ j, 1 ≤ j → j ≤ 6 → |jet h j z| ≤ s ^ min (j : ℝ) ν := fun j hj1 hj6 =>
      abs_jet_le_jetScale_rpow (a := fun k => jet h k z) (by linarith [hν4] : 0 < ν) hj1 hj6 le_rfl
    have hz_pos : 0 < h z := hp z
    have hrSq_nn : 0 ≤ ρSq h x := div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    have hrSq_le : ρSq h x ≤ 1 := (div_le_one (pow_pos hz_pos 2)).mpr hRad
    have hSqrt_le : |Real.sqrt (ρSq h x)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      exact hrSq_le
    have hRadM : |evalEvenSq (ρSq h x) (T / h z) (fun j => jet h j z) radMomEvenPoly| ≤
        C₀ * (1 + |T / h z|) * s ^ ν := by
      have h0 := abs_evalEvenSq_le_of_small (θ := T / h z) hν4 hν5 hs0 hs1 hrSq_nn hrSq_le ha radMomEvenPoly
        radMomEvenPoly_props
      exact h0.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC0_rm (by positivity)) (Real.rpow_nonneg hs0 _))
    have hAxM : |axialResidual C5 (Real.sqrt (ρSq h x)) (T / h z) (fun j => jet h j z)| ≤
        C₀ * (1 + |T / h z|) * s ^ ν := by
      have hEx := (exact_quintic_residuals_le (θ := T / h z) (by linarith : (2 : ℝ) ≤ ν) hs0 hs1 hSqrt_le ha).2.1
      rw [hMin5, ← mul_assoc] at hEx
      exact hEx.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC0_ex (add_nonneg zero_le_one (abs_nonneg _)))
        (Real.rpow_nonneg hs0 ν))
    have hx0_bd : |x 0| ≤ h z := by
      have hx0sq : x 0 ^ 2 ≤ h z ^ 2 := (le_add_of_nonneg_right (sq_nonneg (x 1))).trans hRad
      simpa [sq_abs, abs_of_pos hz_pos] using (sq_le_sq.mp hx0sq)
    have hx1_bd : |x 1| ≤ h z := by
      have hx1sq : x 1 ^ 2 ≤ h z ^ 2 := (le_add_of_nonneg_left (sq_nonneg (x 0))).trans hRad
      simpa [sq_abs, abs_of_pos hz_pos] using (sq_le_sq.mp hx1sq)
    let K := C₀ * (h z)⁻¹ ^ 2 * (1 + |T / h z|) * s ^ ν
    have hK_nn : 0 ≤ K := by positivity
    have hc0 : |(-(h z ^ 3)⁻¹ * evalEvenSq (ρSq h x) (T / h z) (fun j => jet h j z) radMomEvenPoly) * x 0| ≤ K := by
      rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_of_pos (pow_pos hz_pos 3)]
      have h1 : (h z ^ 3)⁻¹ * |evalEvenSq (ρSq h x) (T / h z) (fun j => jet h j z) radMomEvenPoly| * |x 0| ≤
          (h z ^ 3)⁻¹ * (C₀ * (1 + |T / h z|) * s ^ ν) * h z :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRadM (by positivity)) hx0_bd (abs_nonneg _) (by positivity)
      calc
        (h z ^ 3)⁻¹ * |evalEvenSq (ρSq h x) (T / h z) (fun j => jet h j z) radMomEvenPoly| * |x 0|
            ≤ (h z ^ 3)⁻¹ * (C₀ * (1 + |T / h z|) * s ^ ν) * h z := h1
        _ = K := by dsimp [K]; field_simp [hz_pos.ne']
    have hc1 : |(-(h z ^ 3)⁻¹ * evalEvenSq (ρSq h x) (T / h z) (fun j => jet h j z) radMomEvenPoly) * x 1| ≤ K := by
      rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_of_pos (pow_pos hz_pos 3)]
      have h1 : (h z ^ 3)⁻¹ * |evalEvenSq (ρSq h x) (T / h z) (fun j => jet h j z) radMomEvenPoly| * |x 1| ≤
          (h z ^ 3)⁻¹ * (C₀ * (1 + |T / h z|) * s ^ ν) * h z :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRadM (by positivity)) hx1_bd (abs_nonneg _) (by positivity)
      calc
        (h z ^ 3)⁻¹ * |evalEvenSq (ρSq h x) (T / h z) (fun j => jet h j z) radMomEvenPoly| * |x 1|
            ≤ (h z ^ 3)⁻¹ * (C₀ * (1 + |T / h z|) * s ^ ν) * h z := h1
        _ = K := by dsimp [K]; field_simp [hz_pos.ne']
    have hc2 : |-(h z ^ 2)⁻¹ * axialResidual C5 (Real.sqrt (ρSq h x)) (T / h z) (fun j => jet h j z)| ≤ K := by
      rw [abs_mul, abs_neg, abs_inv, abs_of_pos (pow_pos hz_pos 2), ← inv_pow]
      calc
        (h z)⁻¹ ^ 2 * |axialResidual C5 (Real.sqrt (ρSq h x)) (T / h z) (fun j => jet h j z)|
            ≤ (h z)⁻¹ ^ 2 * (C₀ * (1 + |T / h z|) * s ^ ν) :=
              mul_le_mul_of_nonneg_left hAxM (by positivity)
        _ = K := by dsimp [K]; ring
    have hNorm : ‖comparisonBodyForce h T x‖ ≤ 3 * K := by
      have hSq : ‖comparisonBodyForce h T x‖ ^ 2 =
          comparisonBodyForce h T x 0 ^ 2 + comparisonBodyForce h T x 1 ^ 2 + comparisonBodyForce h T x 2 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have h0_eq : comparisonBodyForce h T x 0 =
          (-(h z ^ 3)⁻¹ * evalEvenSq (ρSq h x) (T / h z) (fun j => jet h j z) radMomEvenPoly) * x 0 := rfl
      have h1_eq : comparisonBodyForce h T x 1 =
          (-(h z ^ 3)⁻¹ * evalEvenSq (ρSq h x) (T / h z) (fun j => jet h j z) radMomEvenPoly) * x 1 := rfl
      have h2_eq : comparisonBodyForce h T x 2 =
          -(h z ^ 2)⁻¹ * axialResidual C5 (Real.sqrt (ρSq h x)) (T / h z) (fun j => jet h j z) := rfl
      have h0 : comparisonBodyForce h T x 0 ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [h0_eq]; exact hc0) 2
      have h1 : comparisonBodyForce h T x 1 ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [h1_eq]; exact hc1) 2
      have h2 : comparisonBodyForce h T x 2 ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [h2_eq]; exact hc2) 2
      have hSqLe : ‖comparisonBodyForce h T x‖ ^ 2 ≤ (3 * K) ^ 2 := by
        have hKsq : (0 : ℝ) ≤ K ^ 2 := sq_nonneg K
        calc
          ‖comparisonBodyForce h T x‖ ^ 2
              = comparisonBodyForce h T x 0 ^ 2 + comparisonBodyForce h T x 1 ^ 2 + comparisonBodyForce h T x 2 ^ 2 := hSq
          _ ≤ K ^ 2 + K ^ 2 + K ^ 2 := add_le_add (add_le_add h0 h1) h2
          _ ≤ (3 * K) ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by norm_num) hK_nn) (by norm_num : 2 ≠ 0)).mp hSqLe
    calc
      ‖comparisonBodyForce h T x‖ ≤ 3 * K := hNorm
      _ = (3 * C₀) * (h z)⁻¹ ^ 2 * (1 + |T / h z|) * s ^ ν := by dsimp [K]; ring
      _ ≤ (3 * C₀ + 1) * (h z)⁻¹ ^ 2 * (1 + |T / h z|) * s ^ ν := by
          gcongr; linarith
  · let z := q.1
    let θ := q.2
    let s := jetScale ν 6 (fun k => jet h k z)
    have hs0 : 0 ≤ s := jetScale_nonneg ν 6 _
    have hs_half : s ≤ 1 / 2 := hSc z
    have hs1 : s ≤ 1 := hs_half.trans (by norm_num)
    have ha : ∀ j, 1 ≤ j → j ≤ 6 → |jet h j z| ≤ s ^ min (j : ℝ) ν := fun j hj1 hj6 =>
      abs_jet_le_jetScale_rpow (a := fun k => jet h k z) (by linarith [hν4] : 0 < ν) hj1 hj6 le_rfl
    have hz_pos : 0 < h z := hp z
    have hIota : |inverseSlope h z| ≤ 1 := abs_inverseSlope_le_one h z
    have hWR : |wallResidual C5 (T / h z) (fun j => jet h j z)| ≤ C₀ * (1 + |T / h z|) * s ^ ν := by
      have hEx := (exact_quintic_residuals_le (θ := T / h z) (by linarith : (2 : ℝ) ≤ ν) hs0 hs1
        (by norm_num : |(1 : ℝ)| ≤ 1) ha).2.2
      rw [hMin5, ← mul_assoc] at hEx
      exact hEx.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC0_ex (add_nonneg zero_le_one (abs_nonneg _)))
        (Real.rpow_nonneg hs0 ν))
    have hWZ : |wallAxialResidual (T / h z) (fun j => jet h j z)| ≤ C₀ * (1 + |T / h z|) * s ^ ν := by
      have hW := abs_wallAxialResidual_le (θ := T / h z) hν4 hν5 hs0 hs_half fun j hj1 hj5 =>
        ha j hj1 (by omega)
      exact hW.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC0_wa (add_nonneg zero_le_one (abs_nonneg _)))
        (Real.rpow_nonneg hs0 ν))
    let K := C₀ * (h z)⁻¹ * (1 + |T / h z|) * s ^ ν
    have hK_nn : 0 ≤ K := by positivity
    have hWpt : wallPoint h θ z = !₂[h z * θ.cos, h z * θ.sin, z] := wallPoint_eq h θ z
    have hTrig : θ.cos ^ 2 + θ.sin ^ 2 = 1 := Real.Angle.cos_sq_add_sin_sq θ
    have hCos : |θ.cos| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
      rw [sq_abs, one_pow]; linarith [sq_nonneg θ.sin])
    have hSin : |θ.sin| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
      rw [sq_abs, one_pow]; linarith [sq_nonneg θ.cos])
    have hHinv : 1 / h z ^ 2 * (h z * 1) = (h z)⁻¹ := by
      field_simp [hz_pos.ne']
    have hc0 : |inverseSlope h z / h z ^ 2 * wallResidual C5 (T / h z) (fun j => jet h j z) *
        (h z * θ.cos)| ≤ K := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hz_pos 2), abs_mul, abs_of_pos hz_pos]
      have h1 : |inverseSlope h z| / h z ^ 2 * |wallResidual C5 (T / h z) (fun j => jet h j z)| *
          (h z * |θ.cos|) ≤ 1 / h z ^ 2 * (C₀ * (1 + |T / h z|) * s ^ ν) * (h z * 1) :=
        mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hIota (by positivity)) hWR (abs_nonneg _)
          (by positivity)) (mul_le_mul_of_nonneg_left hCos hz_pos.le) (by positivity) (by positivity)
      calc
        |inverseSlope h z| / h z ^ 2 * |wallResidual C5 (T / h z) (fun j => jet h j z)| *
            (h z * |θ.cos|) ≤ 1 / h z ^ 2 * (C₀ * (1 + |T / h z|) * s ^ ν) * (h z * 1) := h1
        _ = (1 / h z ^ 2 * (h z * 1)) * (C₀ * (1 + |T / h z|) * s ^ ν) := by ring
        _ = K := by rw [hHinv]; dsimp [K]; ring
    have hc1 : |inverseSlope h z / h z ^ 2 * wallResidual C5 (T / h z) (fun j => jet h j z) *
        (h z * θ.sin)| ≤ K := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hz_pos 2), abs_mul, abs_of_pos hz_pos]
      have h1 : |inverseSlope h z| / h z ^ 2 * |wallResidual C5 (T / h z) (fun j => jet h j z)| *
          (h z * |θ.sin|) ≤ 1 / h z ^ 2 * (C₀ * (1 + |T / h z|) * s ^ ν) * (h z * 1) :=
        mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hIota (by positivity)) hWR (abs_nonneg _)
          (by positivity)) (mul_le_mul_of_nonneg_left hSin hz_pos.le) (by positivity) (by positivity)
      calc
        |inverseSlope h z| / h z ^ 2 * |wallResidual C5 (T / h z) (fun j => jet h j z)| *
            (h z * |θ.sin|) ≤ 1 / h z ^ 2 * (C₀ * (1 + |T / h z|) * s ^ ν) * (h z * 1) := h1
        _ = (1 / h z ^ 2 * (h z * 1)) * (C₀ * (1 + |T / h z|) * s ^ ν) := by ring
        _ = K := by rw [hHinv]; dsimp [K]; ring
    have hc2 : |inverseSlope h z / h z * wallAxialResidual (T / h z) (fun j => jet h j z)| ≤ K := by
      rw [abs_mul, abs_div, abs_of_pos hz_pos]
      calc
        |inverseSlope h z| / h z * |wallAxialResidual (T / h z) (fun j => jet h j z)|
            ≤ 1 / h z * (C₀ * (1 + |T / h z|) * s ^ ν) :=
              mul_le_mul (div_le_div_of_nonneg_right hIota hz_pos.le) hWZ (abs_nonneg _) (by positivity)
        _ = K := by dsimp [K]; rw [one_div]; ring
    have hNorm : ‖comparisonWallTraction h T (wallPoint h θ z)‖ ≤ 3 * K := by
      have hSq : ‖comparisonWallTraction h T (wallPoint h θ z)‖ ^ 2 =
          comparisonWallTraction h T (wallPoint h θ z) 0 ^ 2 +
          comparisonWallTraction h T (wallPoint h θ z) 1 ^ 2 +
          comparisonWallTraction h T (wallPoint h θ z) 2 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have h0_eq : comparisonWallTraction h T (wallPoint h θ z) 0 =
          inverseSlope h z / h z ^ 2 * wallResidual C5 (T / h z) (fun j => jet h j z) * (h z * θ.cos) := by
        dsimp only [comparisonWallTraction]; rw [hWpt]; rfl
      have h1_eq : comparisonWallTraction h T (wallPoint h θ z) 1 =
          inverseSlope h z / h z ^ 2 * wallResidual C5 (T / h z) (fun j => jet h j z) * (h z * θ.sin) := by
        dsimp only [comparisonWallTraction]; rw [hWpt]; rfl
      have h2_eq : comparisonWallTraction h T (wallPoint h θ z) 2 =
          inverseSlope h z / h z * wallAxialResidual (T / h z) (fun j => jet h j z) := by
        dsimp only [comparisonWallTraction]; rw [hWpt]; rfl
      have h0 : comparisonWallTraction h T (wallPoint h θ z) 0 ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [h0_eq]; exact hc0) 2
      have h1 : comparisonWallTraction h T (wallPoint h θ z) 1 ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [h1_eq]; exact hc1) 2
      have h2 : comparisonWallTraction h T (wallPoint h θ z) 2 ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [h2_eq]; exact hc2) 2
      have hSqLe : ‖comparisonWallTraction h T (wallPoint h θ z)‖ ^ 2 ≤ (3 * K) ^ 2 := by
        have hKsq : (0 : ℝ) ≤ K ^ 2 := sq_nonneg K
        calc
          ‖comparisonWallTraction h T (wallPoint h θ z)‖ ^ 2
              = comparisonWallTraction h T (wallPoint h θ z) 0 ^ 2 +
                comparisonWallTraction h T (wallPoint h θ z) 1 ^ 2 +
                comparisonWallTraction h T (wallPoint h θ z) 2 ^ 2 := hSq
          _ ≤ K ^ 2 + K ^ 2 + K ^ 2 := add_le_add (add_le_add h0 h1) h2
          _ ≤ (3 * K) ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by norm_num) hK_nn) (by norm_num : 2 ≠ 0)).mp hSqLe
    calc
      ‖comparisonWallTraction h T (wallPoint h θ z)‖ ≤ 3 * K := hNorm
      _ = (3 * C₀) * (h z)⁻¹ * (1 + |T / h z|) * s ^ ν := by dsimp [K]; ring
      _ ≤ (3 * C₀ + 1) * (h z)⁻¹ * (1 + |T / h z|) * s ^ ν := by
          gcongr; linarith

end PointwiseBounds

section ClosedPatchHelpers

private theorem continuousOn_le_on_closure_Ioo {F : ℝ → ℝ} {B : ℝ}
    (hCont : ContinuousOn F (Icc (-1 : ℝ) 1)) (hOpen : ∀ ζ ∈ Ioo (-1 : ℝ) 1, F ζ ≤ B)
    {ζ : ℝ} (hζ : ζ ∈ Icc (-1 : ℝ) 1) : F ζ ≤ B := by
  have hClos : ζ ∈ closure (Ioo (-1 : ℝ) 1) := by rwa [closure_Ioo (by norm_num)]
  have : NeBot (𝓝[Ioo (-1 : ℝ) 1] ζ) := mem_closure_iff_nhdsWithin_neBot.mp hClos
  have hTen : Tendsto F (𝓝[Ioo (-1 : ℝ) 1] ζ) (𝓝 (F ζ)) :=
    (hCont ζ hζ).mono_left (nhdsWithin_mono ζ Ioo_subset_Icc_self)
  exact le_of_tendsto hTen (eventually_mem_nhdsWithin.mono fun x hx => hOpen x hx)

private theorem continuousOn_abs_le_on_closure_Ioo {F : ℝ → ℝ} {B : ℝ}
    (hCont : ContinuousOn F (Icc (-1 : ℝ) 1)) (hOpen : ∀ ζ ∈ Ioo (-1 : ℝ) 1, |F ζ| ≤ B)
    {ζ : ℝ} (hζ : ζ ∈ Icc (-1 : ℝ) 1) : |F ζ| ≤ B :=
  continuousOn_le_on_closure_Ioo hCont.abs hOpen hζ

private theorem closedPatchJets_value_eq_on_closure {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (hf : ContinuousOn f (closure U)) {x : E} (hx : x ∈ closure U) :
    J.value x = f x := by
  have hEq : EqOn J.value f U := fun _ hy => J.value_eq hy
  exact hEq.of_subset_closure (closedPatchJets_value_continuousOn J) hf subset_closure Subset.rfl hx

private def closedPatchJetsCongrOn {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f₁ f₂ : E → F} {k : ℕ}
    (J : ClosedPatchJets U f₁ k) (hEq : EqOn f₁ f₂ U) : ClosedPatchJets U f₂ k where
  isOpen := J.isOpen
  contDiffOn := J.contDiffOn.congr hEq.symm
  jet := J.jet
  agree j hj _x hx := (J.agree j hj hx).trans (iteratedFDerivWithin_congr hEq hx j)
  continuous := J.continuous

private theorem holderBudget_congrOn {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f₁ f₂ : E → F} {k : ℕ}
    {J : ClosedPatchJets U f₁ k} (hEq : EqOn f₁ f₂ U) {β B : ℝ}
    (hB : HolderBudget J β B) : HolderBudget (closedPatchJetsCongrOn J hEq) β B := by
  rcases hB with ⟨M, H, hBd, hSum⟩
  rcases hBd with ⟨hM, hH, hJet, hInc⟩
  exact ⟨M, H, ⟨hM, hH, hJet, hInc⟩, hSum⟩

private theorem holderBudget_restrict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : Set E} {f : E → F} {k : ℕ}
    {J : ClosedPatchJets U f k} (hV : IsOpen V) (hVU : V ⊆ U) {β B : ℝ}
    (hB : HolderBudget J β B) : HolderBudget (J.restrict hV hVU) β B := by
  rcases hB with ⟨M, H, hBd, hSum⟩
  refine ⟨M, H, ⟨hBd.M_nonneg, hBd.H_nonneg, fun j hj x hx => ?_, fun x hx y hy hxy => ?_⟩, hSum⟩
  · exact hBd.jet_le j hj x (closure_mono hVU hx)
  · exact hBd.increment_le x (closure_mono hVU hx) y (closure_mono hVU hy) hxy

private theorem norm_multilinear_real {j : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ) ℝ) :
    ‖L‖ = |L (fun _ => 1)| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun m => ?_
    have hm : m = fun i => m i • (1 : ℝ) := funext fun i => ((smul_eq_mul _ _).trans (mul_one _)).symm
    conv_lhs => rw [hm, L.map_smul_univ]
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    simp_rw [Real.norm_eq_abs]
    rw [mul_comm]
  · simpa [Real.norm_eq_abs] using L.le_opNorm (fun _ : Fin j => (1 : ℝ))

private theorem contDiffOn_iteratedDerivWithin_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) {n j : ℕ} (hf : ContDiffOn ℝ (n : WithTop ℕ∞) f s) (hjn : j ≤ n) :
    ContDiffOn ℝ ((n - j : ℕ) : WithTop ℕ∞) (iteratedDerivWithin j f s) s := by
  induction j generalizing n with
  | zero => simpa [iteratedDerivWithin_zero] using hf
  | succ j ih =>
    have hj1 : j ≤ n := Nat.le_of_succ_le hjn
    have hPrev := ih hf hj1
    have hCast : ((n - j : ℕ) : WithTop ℕ∞) = ((n - (j + 1) : ℕ) : WithTop ℕ∞) + 1 := by
      have : n - j = n - (j + 1) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    rw [hCast] at hPrev
    have hDeriv := ((contDiffOn_succ_iff_derivWithin hs).mp hPrev).2.2
    have hEq : iteratedDerivWithin (j + 1) f s = derivWithin (iteratedDerivWithin j f s) s := by
      have hFun : (fun g => derivWithin g s)^[j] f = iteratedDerivWithin j f s := by
        ext y; exact (iteratedDerivWithin_eq_iterate).symm
      ext x
      rw [iteratedDerivWithin_eq_iterate, Function.iterate_succ_apply', hFun]
    rwa [hEq]

private theorem iteratedFDerivWithin_Icc_eq_Ioo {f : ℝ → ℝ} (j : ℕ) {ζ : ℝ}
    (hζ : ζ ∈ Ioo (-1 : ℝ) 1) :
    iteratedFDerivWithin ℝ j f (Icc (-1 : ℝ) 1) ζ =
      iteratedFDerivWithin ℝ j f (Ioo (-1 : ℝ) 1) ζ := by
  refine iteratedFDerivWithin_congr_set ?_ j
  exact Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hζ) fun y hy =>
    propext ⟨fun _ => hy, fun _ => Ioo_subset_Icc_self hy⟩

private theorem iteratedDerivWithin_Icc_eq_iteratedDeriv {f : ℝ → ℝ} (j : ℕ) {ζ : ℝ}
    (hζ : ζ ∈ Ioo (-1 : ℝ) 1) :
    iteratedDerivWithin j f (Icc (-1 : ℝ) 1) ζ = iteratedDeriv j f ζ := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_Icc_eq_Ioo j hζ, iteratedFDerivWithin_of_isOpen j isOpen_Ioo hζ]

private theorem exists_closedPatchJets_1d_Icc {φ : ℝ → ℝ} {k : ℕ} {β : ℝ} {B_arr : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hCD : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) φ (Icc (-1 : ℝ) 1))
    (hB_nn : ∀ m ≤ k + 1, 0 ≤ B_arr m)
    (hB : ∀ m ≤ k + 1, ∀ ζ ∈ Icc (-1 : ℝ) 1, |iteratedDerivWithin m φ (Icc (-1 : ℝ) 1) ζ| ≤ B_arr m) :
    ∃ J : ClosedPatchJets (Ioo (-1 : ℝ) 1) φ k,
      HolderBudget J β ((∑ m ∈ Finset.range (k + 1), B_arr m) + 2 * B_arr (k + 1)) := by
  have hUniq : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hClos : closure (Ioo (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
  let J : ClosedPatchJets (Ioo (-1 : ℝ) 1) φ k :=
    { isOpen := isOpen_Ioo
      contDiffOn := (hCD.mono Ioo_subset_Icc_self).of_le (by exact_mod_cast Nat.le_succ k)
      jet j ζ := iteratedFDerivWithin ℝ j φ (Icc (-1 : ℝ) 1) ζ
      agree j _hj ζ hζ := iteratedFDerivWithin_Icc_eq_Ioo j hζ
      continuous j hj := by
        rw [hClos]
        exact hCD.continuousOn_iteratedFDerivWithin
          (by exact_mod_cast (hj.trans (Nat.le_succ k))) hUniq }
  refine ⟨J, B_arr, 2 * B_arr (k + 1), ?_, le_rfl⟩
  refine ⟨fun j hj => hB_nn j (hj.trans (Nat.le_succ k)), mul_nonneg zero_le_two (hB_nn _ le_rfl),
    fun j hj ζ hζ => ?_, fun x hx y hy _hxy => ?_⟩
  · rw [hClos] at hζ
    dsimp [J]
    rw [norm_multilinear_real, ← iteratedDerivWithin_eq_iteratedFDerivWithin]
    exact hB j (hj.trans (Nat.le_succ k)) ζ hζ
  · rw [hClos] at hx hy
    have hDiffK : DifferentiableOn ℝ (iteratedFDerivWithin ℝ k φ (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) :=
      hCD.differentiableOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_self k) hUniq
    have hDerivBd : ∀ t ∈ Icc (-1 : ℝ) 1,
        ‖fderivWithin ℝ (iteratedFDerivWithin ℝ k φ (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) t‖ ≤ B_arr (k + 1) := by
      intro t ht
      have hCurry : ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ) ℝ).symm
          (fderivWithin ℝ (iteratedFDerivWithin ℝ k φ (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) t)‖ =
          ‖fderivWithin ℝ (iteratedFDerivWithin ℝ k φ (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) t‖ :=
        LinearIsometryEquiv.norm_map _ _
      have hSucc : iteratedFDerivWithin ℝ (k + 1) φ (Icc (-1 : ℝ) 1) t =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ) ℝ).symm
            (fderivWithin ℝ (iteratedFDerivWithin ℝ k φ (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) t) :=
        congrFun (iteratedFDerivWithin_succ_eq_comp_left (n := k)) t
      rw [← hCurry, ← hSucc]
      rw [norm_multilinear_real, ← iteratedDerivWithin_eq_iteratedFDerivWithin]
      exact hB (k + 1) le_rfl t ht
    have hMVT := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun t ht => (hDiffK t ht).hasFDerivWithinAt) hDerivBd (convex_Icc (-1) 1) hy hx
    dsimp [J]
    have hDist : dist x y ≤ 2 := by
      rw [Real.dist_eq, abs_le]
      refine ⟨?_, ?_⟩ <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hExp : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
    have hDistPow : dist x y ≤ 2 * dist x y ^ β := by
      by_cases h0 : dist x y = 0
      · rw [h0, Real.zero_rpow hβ0.ne']; norm_num
      · have hp : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
        calc
          dist x y = dist x y ^ (1 - β) * dist x y ^ β := by
            rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
          _ ≤ 2 ^ (1 - β) * dist x y ^ β :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg hDist hExp)
              (Real.rpow_nonneg dist_nonneg _)
          _ ≤ 2 ^ (1 : ℝ) * dist x y ^ β :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
              (Real.rpow_nonneg dist_nonneg _)
          _ = 2 * dist x y ^ β := by rw [Real.rpow_one]
    calc
      ‖iteratedFDerivWithin ℝ k φ (Icc (-1 : ℝ) 1) x - iteratedFDerivWithin ℝ k φ (Icc (-1 : ℝ) 1) y‖
          ≤ B_arr (k + 1) * ‖x - y‖ := hMVT
      _ = B_arr (k + 1) * dist x y := by rw [← dist_eq_norm]
      _ ≤ B_arr (k + 1) * (2 * dist x y ^ β) := mul_le_mul_of_nonneg_left hDistPow (hB_nn _ le_rfl)
      _ = 2 * B_arr (k + 1) * dist x y ^ β := by ring

private def closedPatchJetsOfCLM {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set E} (hU : IsOpen U) (L : E →L[ℝ] W)
    (k : ℕ) : ClosedPatchJets U L (k + 1) :=
  closedPatchJetsOfFDeriv L.continuous.continuousOn (fun _ _ => rfl) (fun _ _ => L.hasFDerivWithinAt)
    (closedPatchJetsConst hU L k)

private theorem holderBudget_closedPatchJetsOfCLM {E W : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set E} (hU : IsOpen U)
    (L : E →L[ℝ] W) (k : ℕ) {β M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hBd : ∀ x ∈ closure U, ‖L x‖ ≤ M₀) :
    HolderBudget (closedPatchJetsOfCLM hU L k) β (M₀ + ‖L‖) := by
  obtain ⟨M', H', hB', hSum'⟩ := holderBudget_closedPatchJetsConst hU L k (β := β)
  refine ⟨fun j => match j with | 0 => M₀ | m + 1 => M' m, H',
    holderBound_closedPatchJetsOfFDeriv L.continuous.continuousOn (fun _ _ => rfl)
      (fun _ _ => L.hasFDerivWithinAt) hB' hM₀ hBd, ?_⟩
  rw [Finset.sum_range_succ']
  dsimp only
  linarith

private theorem exists_closedPatchJets_pow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (β Bx : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hBx : 0 ≤ Bx) (r : ℕ) :
    ∃ C ≥ 0, ∀ {U : Set E}, Convex ℝ U → ∀ {f : E → ℝ} (Jf : ClosedPatchJets U f k),
      HolderBudget Jf β Bx → ∃ J : ClosedPatchJets U (fun x => f x ^ r) k, HolderBudget J β C := by
  induction r with
  | zero =>
    refine ⟨1, zero_le_one, fun {U} _hConv {f} Jf _hJ => ?_⟩
    have hEq0 : EqOn (fun _ : E => (1 : ℝ)) (fun x => f x ^ 0) U := fun _ _ => (pow_zero _).symm
    exact ⟨closedPatchJetsCongrOn (closedPatchJetsConst Jf.isOpen (1 : ℝ) k) hEq0,
      holderBudget_congrOn hEq0
        (by simpa using holderBudget_closedPatchJetsConst Jf.isOpen (1 : ℝ) k (β := β))⟩
  | succ r ih =>
    obtain ⟨C_ih, hC_ih, hIH⟩ := ih
    obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    refine ⟨C_bil * Bx * C_ih, by positivity, fun {U} hConv {f} Jf hJ => ?_⟩
    obtain ⟨Jr, hJr⟩ := hIH hConv Jf hJ
    let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    have hBnorm : ∀ u v : ℝ, ‖Bmul u v‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v => by
      simp [Bmul]
    obtain ⟨Jprod, hJprod⟩ := hBil Bmul 1 zero_le_one hBnorm hConv Jf Jr hβ0 hβ1 hJ hJr
    have hEq : EqOn (fun x => Bmul (f x) (f x ^ r)) (fun x => f x ^ (r + 1)) U := fun x _ => by
      simp [Bmul, pow_succ']
    exact ⟨closedPatchJetsCongrOn Jprod hEq,
      by simpa only [mul_one] using holderBudget_congrOn hEq hJprod⟩

private theorem exists_closedPatchJets_jetProd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k m : ℕ) {ν β : ℝ} (hν0 : 0 < ν) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (Ba : ℝ) (hBa : 0 ≤ Ba)
    (js : List ℕ) (hJs : ∀ j ∈ js, 1 ≤ j ∧ j ≤ m) :
    ∃ C ≥ 0, ∀ {U : Set E} (_hU : IsOpen U), Convex ℝ U → ∀ {a : ℕ → E → ℝ}
      (Ja : ∀ j, 1 ≤ j → j ≤ m → ClosedPatchJets U (a j) k) {s : ℝ},
      0 ≤ s → s ≤ 1 →
      (∀ j (hj1 : 1 ≤ j) (hjm : j ≤ m), HolderBudget (Ja j hj1 hjm) β (Ba * s ^ min (j : ℝ) ν)) →
      ∃ J : ClosedPatchJets U (fun x => (js.map fun j => a j x).prod) k,
        HolderBudget J β (C * s ^ (js.map fun (j : ℕ) => min (j : ℝ) ν).sum) := by
  induction js with
  | nil =>
    refine ⟨1, zero_le_one, fun {U} hU _hConv {a} _Ja {s} _hs0 _hs1 _hJa => ?_⟩
    have hEqN : EqOn (fun _ : E => (1 : ℝ)) (fun x => (([] : List ℕ).map fun j => a j x).prod) U :=
      fun _ _ => rfl
    have hBdN : HolderBudget (closedPatchJetsCongrOn (closedPatchJetsConst hU (1 : ℝ) k) hEqN) β
        (1 * s ^ (([] : List ℕ).map fun (j : ℕ) => min (j : ℝ) ν).sum) := by
      simp only [List.map_nil, List.sum_nil, Real.rpow_zero, mul_one]
      exact holderBudget_congrOn hEqN
        (by simpa using holderBudget_closedPatchJetsConst hU (1 : ℝ) k (β := β))
    exact ⟨closedPatchJetsCongrOn (closedPatchJetsConst hU (1 : ℝ) k) hEqN, hBdN⟩
  | cons j js ih =>
    have hjMem := hJs j List.mem_cons_self
    have hRestMem : ∀ u ∈ js, 1 ≤ u ∧ u ≤ m := fun u hu => hJs u (List.mem_cons_of_mem _ hu)
    obtain ⟨C_ih, hC_ih, hIH⟩ := ih hRestMem
    obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    refine ⟨C_bil * Ba * C_ih, by positivity, fun {U} hU hConv {a} Ja {s} hs0 hs1 hJa => ?_⟩
    obtain ⟨Jrest, hJrest⟩ := hIH hU hConv Ja hs0 hs1 hJa
    let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    have hBnorm : ∀ u v : ℝ, ‖Bmul u v‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v => by
      simp [Bmul]
    obtain ⟨Jprod, hJprod⟩ := hBil Bmul 1 zero_le_one hBnorm hConv (Ja j hjMem.1 hjMem.2) Jrest
      hβ0 hβ1 (hJa j hjMem.1 hjMem.2) hJrest
    have hEq : EqOn (fun x => Bmul (a j x) (js.map fun u => a u x).prod)
        (fun x => ((j :: js).map fun u => a u x).prod) U := fun x _ => by
      simp [Bmul]
    have hPowEq : (s ^ min (j : ℝ) ν) * (s ^ (js.map fun (u : ℕ) => min (u : ℝ) ν).sum) =
        s ^ ((j :: js).map fun (u : ℕ) => min (u : ℝ) ν).sum := by
      have hList : ((j :: js).map fun (u : ℕ) => min (u : ℝ) ν).sum =
          min (j : ℝ) ν + (js.map fun (u : ℕ) => min (u : ℝ) ν).sum := rfl
      rw [hList]
      by_cases hsZero : s = 0
      · subst hsZero
        have h1 : 0 < min (j : ℝ) ν := lt_min (by exact_mod_cast hjMem.1) hν0
        have hS_nn : 0 ≤ (js.map fun (u : ℕ) => min (u : ℝ) ν).sum := List.sum_nonneg fun x hx => by
          obtain ⟨u, _hu, rfl⟩ := List.mem_map.mp hx
          exact le_min (Nat.cast_nonneg u) hν0.le
        have h2 : 0 < min (j : ℝ) ν + (js.map fun (u : ℕ) => min (u : ℝ) ν).sum := by linarith
        rw [Real.zero_rpow h1.ne', Real.zero_rpow h2.ne', zero_mul]
      · rw [← Real.rpow_add (lt_of_le_of_ne hs0 (Ne.symm hsZero))]
    have hBd : HolderBudget (closedPatchJetsCongrOn Jprod hEq) β
        ((C_bil * Ba * C_ih) * s ^ ((j :: js).map fun (u : ℕ) => min (u : ℝ) ν).sum) := by
      refine holderBudget_mono (holderBudget_congrOn hEq hJprod) ?_
      rw [← hPowEq]
      exact le_of_eq (by ring)
    exact ⟨closedPatchJetsCongrOn Jprod hEq, hBd⟩

private theorem exists_closedPatchJets_evalEvenSq_of_bounds {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k m : ℕ) {ν β : ℝ} (hν4 : 4 < ν) (hν5 : ν < 5) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (Bρ Binv Ba : ℝ) (hBρ : 0 ≤ Bρ) (hBinv : 0 ≤ Binv) (hBa : 0 ≤ Ba)
    (p : Expansion) (hpJets : ∀ t ∈ p, t.powers.force ≤ 1 ∧ 5 ≤ t.powers.jets.sum ∧
      ∀ j ∈ t.powers.jets, 1 ≤ j ∧ j ≤ m) :
    ∃ C ≥ 0, ∀ {U : Set E} (_hU : IsOpen U), Convex ℝ U →
      ∀ {ρs f_inv : E → ℝ} {a : ℕ → E → ℝ}
        (Jρ : ClosedPatchJets U ρs k) (Jinv : ClosedPatchJets U f_inv k)
        (Ja : ∀ j, 1 ≤ j → j ≤ m → ClosedPatchJets U (a j) k)
        {s : ℝ} (_hs0 : 0 ≤ s) (_hs1 : s ≤ 1),
        HolderBudget Jρ β Bρ →
        HolderBudget Jinv β Binv →
        (∀ j (hj1 : 1 ≤ j) (hjm : j ≤ m), HolderBudget (Ja j hj1 hjm) β (Ba * s ^ min (j : ℝ) ν)) →
        ∀ θ : ℝ,
        ∃ J : ClosedPatchJets U (fun x => evalEvenSq (ρs x) (θ * f_inv x) (fun j => a j x) p) k,
          HolderBudget J β (C * (1 + |θ|) * s ^ ν) := by
  induction p with
  | nil =>
    refine ⟨0, le_rfl, fun {U} hU _hConv {ρs f_inv a} _Jρ _Jinv _Ja {s} _hs0 _hs1 _ _ _ θ => ?_⟩
    have hEq0 : EqOn (fun _ : E => (0 : ℝ))
        (fun x => evalEvenSq (ρs x) (θ * f_inv x) (fun j => a j x) []) U := fun _ _ => rfl
    have hBd0 : HolderBudget (closedPatchJetsCongrOn (closedPatchJetsConst hU (0 : ℝ) k) hEq0) β
        (0 * (1 + |θ|) * s ^ ν) := by
      simp only [zero_mul]
      exact holderBudget_congrOn hEq0
        (by simpa using holderBudget_closedPatchJetsConst hU (0 : ℝ) k (β := β))
    exact ⟨closedPatchJetsCongrOn (closedPatchJetsConst hU (0 : ℝ) k) hEq0, hBd0⟩
  | cons t p ih =>
    have htProps := hpJets t List.mem_cons_self
    have hRestProps := fun u hu => hpJets u (List.mem_cons_of_mem _ hu)
    obtain ⟨C_ih, hC_ih, hIH⟩ := ih hRestProps
    obtain ⟨C_rad, hC_rad, hPow⟩ := exists_closedPatchJets_pow (E := E) k β Bρ hβ0 hβ1 hBρ (t.powers.radial / 2)
    obtain ⟨C_prod, hC_prod, hProd⟩ :=
      exists_closedPatchJets_jetProd (E := E) k m (by linarith [hν4] : 0 < ν) hβ0 hβ1 Ba hBa t.powers.jets htProps.2.2
    obtain ⟨C_bil1, hC_bil1, hBil1⟩ := exists_closedPatchJets_bilinear (E := E) k
    obtain ⟨C_bil2, hC_bil2, hBil2⟩ := exists_closedPatchJets_bilinear (E := E) k
    let Bforce := max Binv 1
    have hBforce_nn : 0 ≤ Bforce := le_trans zero_le_one (le_max_right _ _)
    let C_term := C_bil2 * (|(t.coeff : ℝ)| * (C_bil1 * C_rad * Bforce)) * C_prod
    refine ⟨C_term + C_ih, by positivity,
      fun {U} hU hConv {ρs f_inv a} Jρ Jinv Ja {s} hs0 hs1 hJρ hJinv hJa θ => ?_⟩
    obtain ⟨Jrest, hJrest⟩ := hIH hU hConv Jρ Jinv Ja hs0 hs1 hJρ hJinv hJa θ
    obtain ⟨Jrad, hJrad⟩ := hPow hConv Jρ hJρ
    obtain ⟨Jprod, hJprod⟩ := hProd hU hConv Ja hs0 hs1 hJa
    have hS_le : s ^ (t.powers.jets.map fun (j : ℕ) => min (j : ℝ) ν).sum ≤ s ^ ν :=
      Real.rpow_le_rpow_of_exponent_ge' hs0 hs1 (by linarith [hν4])
        (min_le_sum_map hν4 hν5 t.powers.jets (fun j hj => (htProps.2.2 j hj).1) htProps.2.1)
    have hJprod' : HolderBudget Jprod β (C_prod * s ^ ν) :=
      holderBudget_mono hJprod (mul_le_mul_of_nonneg_left hS_le hC_prod)
    have hForcePow : ∃ Jf : ClosedPatchJets U (fun x => (θ * f_inv x) ^ t.powers.force) k,
        HolderBudget Jf β (Bforce * (1 + |θ|)) := by
      have hCase : t.powers.force = 0 ∨ t.powers.force = 1 := by omega
      rcases hCase with h0 | h1
      · have hEqF : EqOn (fun _ : E => (1 : ℝ)) (fun x => (θ * f_inv x) ^ t.powers.force) U :=
          fun x _ => by simp [h0]
        have hC : HolderBudget (closedPatchJetsConst hU (1 : ℝ) k) β (Bforce * (1 + |θ|)) := by
          refine holderBudget_mono (by simpa using holderBudget_closedPatchJetsConst hU (1 : ℝ) k (β := β)) ?_
          have h1B : (1 : ℝ) ≤ Bforce := le_max_right _ _
          nlinarith [abs_nonneg θ]
        exact ⟨closedPatchJetsCongrOn (closedPatchJetsConst hU (1 : ℝ) k) hEqF, holderBudget_congrOn hEqF hC⟩
      · let smulT : ℝ →L[ℝ] ℝ := θ • ContinuousLinearMap.id ℝ ℝ
        have hNorm : ‖smulT‖ ≤ |θ| := by
          refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg θ) fun v => ?_
          simp [smulT, Real.norm_eq_abs]
        have hComp : HolderBudget (closedPatchJetsCompCLM smulT Jinv) β (Bforce * (1 + |θ|)) := by
          refine holderBudget_mono (holderBudget_closedPatchJetsCompCLM smulT hJinv) ?_
          have h1 : ‖smulT‖ * Binv ≤ |θ| * Bforce :=
            mul_le_mul hNorm (le_max_left _ _) hBinv (abs_nonneg θ)
          nlinarith [hBforce_nn]
        have hEq : EqOn (fun x => smulT (f_inv x)) (fun x => (θ * f_inv x) ^ t.powers.force) U := fun x _ => by
          simp [smulT, h1]
        exact ⟨closedPatchJetsCongrOn (closedPatchJetsCompCLM smulT Jinv) hEq, holderBudget_congrOn hEq hComp⟩
    obtain ⟨Jforce, hJforce⟩ := hForcePow
    let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    have hBnorm : ∀ u v : ℝ, ‖Bmul u v‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v => by
      simp [Bmul]
    obtain ⟨Jrf, hJrf⟩ := hBil1 Bmul 1 zero_le_one hBnorm hConv Jrad Jforce hβ0 hβ1 hJrad hJforce
    let smulC : ℝ →L[ℝ] ℝ := (t.coeff : ℝ) • ContinuousLinearMap.id ℝ ℝ
    have hNormC : ‖smulC‖ ≤ |(t.coeff : ℝ)| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs]
    have hJcrf : HolderBudget (closedPatchJetsCompCLM smulC Jrf) β
        (|(t.coeff : ℝ)| * (C_bil1 * 1 * C_rad * (Bforce * (1 + |θ|)))) :=
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM smulC hJrf)
        (mul_le_mul_of_nonneg_right hNormC (by positivity))
    obtain ⟨Jterm, hJterm⟩ := hBil2 Bmul 1 zero_le_one hBnorm hConv
      (closedPatchJetsCompCLM smulC Jrf) Jprod hβ0 hβ1 hJcrf hJprod'
    have hEqTerm : EqOn (fun x => Bmul (smulC (Bmul (ρs x ^ (t.powers.radial / 2)) ((θ * f_inv x) ^ t.powers.force)))
        (t.powers.jets.map fun j => a j x).prod)
        (fun x => (t.coeff : ℝ) * ρs x ^ (t.powers.radial / 2) * (θ * f_inv x) ^ t.powers.force *
          (t.powers.jets.map fun j => a j x).prod) U := fun x _ => by
      simp [Bmul, smulC, mul_assoc]
    have hJterm' : HolderBudget (closedPatchJetsCongrOn Jterm hEqTerm) β (C_term * (1 + |θ|) * s ^ ν) := by
      refine holderBudget_mono (holderBudget_congrOn hEqTerm hJterm) ?_
      dsimp [C_term]
      exact le_of_eq (by ring)
    have hAdd := holderBudget_closedPatchJetsAdd hJterm' hJrest
    have hEqSum : EqOn
        (fun x => ((t.coeff : ℝ) * ρs x ^ (t.powers.radial / 2) * (θ * f_inv x) ^ t.powers.force *
            (t.powers.jets.map fun j => a j x).prod) +
          evalEvenSq (ρs x) (θ * f_inv x) (fun j => a j x) p)
        (fun x => evalEvenSq (ρs x) (θ * f_inv x) (fun j => a j x) (t :: p)) U := fun x _ => by
      simp [evalEvenSq]
    have hFinal : HolderBudget (closedPatchJetsCongrOn (closedPatchJetsAdd (closedPatchJetsCongrOn Jterm hEqTerm) Jrest) hEqSum) β
        ((C_term + C_ih) * (1 + |θ|) * s ^ ν) := by
      refine holderBudget_mono (holderBudget_congrOn hEqSum hAdd) ?_
      exact le_of_eq (by ring)
    exact ⟨closedPatchJetsCongrOn (closedPatchJetsAdd (closedPatchJetsCongrOn Jterm hEqTerm) Jrest) hEqSum, hFinal⟩

private theorem exists_closedPatchJets_of_product3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {B₁ B₂ : ℝ} (_hB₁ : 0 ≤ B₁) (_hB₂ : 0 ≤ B₂) :
    ∃ C ≥ 0, ∀ {U : Set E}, Convex ℝ U → ∀ {f : E → ℝ} {g : E → ℝ}
      (Jf : ClosedPatchJets U f k) (Jg : ClosedPatchJets U g k),
      HolderBudget Jf β B₁ → HolderBudget Jg β B₂ →
      ∃ J : ClosedPatchJets U (fun x => f x * g x) k, HolderBudget J β (C * B₁ * B₂) := by
  obtain ⟨C, hC, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
  refine ⟨C, hC, fun {U} hConv {f g} Jf Jg hf hg => ?_⟩
  let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hBnorm : ∀ u v : ℝ, ‖Bmul u v‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v => by
    simp [Bmul]
  obtain ⟨Jp, hJp⟩ := hBil Bmul 1 zero_le_one hBnorm hConv Jf Jg hβ0 hβ1 hf hg
  have hEq : EqOn (fun x => Bmul (f x) (g x)) (fun x => f x * g x) U := fun _ _ => rfl
  exact ⟨closedPatchJetsCongrOn Jp hEq, by simpa only [mul_one] using holderBudget_congrOn hEq hJp⟩

end ClosedPatchHelpers

section LocalJetBudgets

private theorem scaleProfile_iteratedDerivWithin_le {hl : ℝ → ℝ} {ν δ₀ z₀ σ₀ : ℝ}
    (hν4 : 4 < ν) (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1 / 100)
    (hp : ∀ z, 0 < hl z) (hh6 : ContDiff ℝ 6 hl) (hh10 : ContDiffOn ℝ 10 hl (Icc (z₀ - hl z₀) (z₀ + hl z₀)))
    (hSc : ∀ z ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀), jetScale ν 10 (fun m => jet hl m z) ≤ δ₀)
    (hσ : σ₀ = sSup ((fun z => jetScale ν 10 (fun m => jet hl m z)) '' Ioo (z₀ - hl z₀) (z₀ + hl z₀))) :
    let h₀ := hl z₀
    let ht := scaleProfile hl z₀ h₀
    (0 ≤ σ₀ ∧ σ₀ ≤ δ₀) ∧
    (∀ ζ ∈ Icc (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ ht ζ ∧ ht ζ ≤ 11 / 10) ∧
    (∀ m, 1 ≤ m → m ≤ 10 → ∀ ζ ∈ Icc (-1 : ℝ) 1,
      |iteratedDerivWithin m ht (Icc (-1 : ℝ) 1) ζ| ≤ 3 * σ₀ ^ min (m : ℝ) ν) := by
  intro h₀ ht
  have hh₀ : 0 < h₀ := hp z₀
  have hNE : ((fun z => jetScale ν 10 (fun m => jet hl m z)) '' Ioo (z₀ - h₀) (z₀ + h₀)).Nonempty :=
    ⟨_, z₀, ⟨by linarith, by linarith⟩, rfl⟩
  have hBdd : BddAbove ((fun z => jetScale ν 10 (fun m => jet hl m z)) '' Ioo (z₀ - h₀) (z₀ + h₀)) :=
    ⟨δ₀, by rintro _ ⟨z, hz, rfl⟩; exact hSc z (Ioo_subset_Icc_self hz)⟩
  have hσ_nn : 0 ≤ σ₀ := by
    rw [hσ]
    exact le_csSup_of_le hBdd hNE.some_mem (by
      obtain ⟨z, _, hzEq⟩ := hNE.some_mem
      rw [← hzEq]
      exact jetScale_nonneg ν 10 _)
  have hσ_le : σ₀ ≤ δ₀ := by
    rw [hσ]
    exact csSup_le hNE fun _ ⟨z, hz, hy⟩ => hy ▸ hSc z (Ioo_subset_Icc_self hz)
  have hSc1 : ∀ z ∈ Ioo (z₀ - h₀) (z₀ + h₀), |deriv hl z| ≤ δ₀ := fun z hz =>
    abs_deriv_le_of_jetScale (by linarith) (by norm_num) (hSc z (Ioo_subset_Icc_self hz))
  have hSc2 : ∀ z ∈ Ioo (z₀ - h₀) (z₀ + h₀), |jet hl 2 z| ≤ δ₀ := fun z hz => by
    have h2 := abs_jet_le_jetScale_rpow (by linarith) (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 10)
      (hSc z (Ioo_subset_Icc_self hz))
    have hMin : min (2 : ℝ) ν = 2 := min_eq_left (by linarith)
    rw [Nat.cast_ofNat, hMin] at h2
    have hSq : δ₀ ^ (2 : ℝ) ≤ δ₀ := by
      have : (δ₀ : ℝ) ^ (2 : ℕ) ≤ δ₀ := by nlinarith [hδ₀, hδ₁]
      exact_mod_cast this
    exact h2.trans hSq
  have hGeom := scaleProfile_bounds_on_Icc hν4 hδ₀ (by linarith) hp (hh6.of_le (by norm_num)) hSc1 hSc2
  refine ⟨⟨hσ_nn, hσ_le⟩, hGeom.1, fun m hm1 hm10 ζ hζ => ?_⟩
  have hCD10 : ContDiffOn ℝ ((10 : ℕ) : WithTop ℕ∞) ht (Icc (-1 : ℝ) 1) :=
    contDiffOn_scaleProfile hh₀ hh10
  have hContM : ContinuousOn (iteratedDerivWithin m ht (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) :=
    (contDiffOn_iteratedDerivWithin_of_contDiffOn (uniqueDiffOn_Icc (by norm_num)) hCD10 hm10).continuousOn
  refine continuousOn_abs_le_on_closure_Ioo hContM (fun η hη => ?_) hζ
  rw [iteratedDerivWithin_Icc_eq_iteratedDeriv m hη]
  have hzMem : z₀ + h₀ * η ∈ Ioo (z₀ - h₀) (z₀ + h₀) := ⟨by nlinarith [hη.1], by nlinarith [hη.2]⟩
  have hJetEq : jet ht m η = jet hl m (z₀ + h₀ * η) :=
    jet_scaleProfile isOpen_Ioo hh₀ hm1
      ((hh10.mono Ioo_subset_Icc_self).of_le (by exact_mod_cast hm10)) hzMem
  have hhLow : (9 / 10 : ℝ) ≤ ht η := (hGeom.1 η (Ioo_subset_Icc_self hη)).1
  have hInvLe : (ht η)⁻¹ ≤ 10 / 9 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPowInv : (ht η)⁻¹ ^ (m - 1) ≤ 3 := by
    have h1 : (ht η)⁻¹ ^ (m - 1) ≤ (10 / 9 : ℝ) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) hInvLe _
    have h2 : (10 / 9 : ℝ) ^ (m - 1) ≤ (10 / 9 : ℝ) ^ 9 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (10 / 9 : ℝ) ^ 9 ≤ 3 := by norm_num
    exact h1.trans (h2.trans h3)
  have hJetLe : |jet hl m (z₀ + h₀ * η)| ≤ σ₀ ^ min (m : ℝ) ν := by
    have hScZ : jetScale ν 10 (fun r => jet hl r (z₀ + h₀ * η)) ≤ σ₀ := by
      rw [hσ]
      exact le_csSup hBdd ⟨z₀ + h₀ * η, hzMem, rfl⟩
    exact abs_jet_le_jetScale_rpow (by linarith) hm1 hm10 hScZ
  have hAbsEq : |iteratedDeriv m ht η| = (ht η)⁻¹ ^ (m - 1) * |jet ht m η| := by
    have hJetDef : jet ht m η = ht η ^ (m - 1) * iteratedDeriv m ht η := rfl
    have hhPos : 0 < ht η := by linarith
    rw [hJetDef, abs_mul, abs_of_pos (pow_pos hhPos _), inv_pow]
    field_simp [hhPos.ne']
  rw [hAbsEq, hJetEq]
  exact mul_le_mul hPowInv hJetLe (abs_nonneg _) zero_le_three

theorem exists_localJet_scale_decoupling {hl : ℝ → ℝ} {T ν z₀ δ₀ σ₀ : ℝ}
    (hν : 0 < ν) (_hδ₀ : 0 ≤ δ₀) (hp : ∀ z, 0 < hl z) (_hc : Continuous hl)
    (hSc : ∀ z ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀), jetScale ν 10 (fun m => jet hl m z) ≤ δ₀)
    (hRatio : ∀ z ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀),
      (9 / 10 : ℝ) * hl z₀ ≤ hl z ∧ hl z ≤ (11 / 10 : ℝ) * hl z₀)
    (hσ : σ₀ = sSup ((fun z => jetScale ν 10 (fun m => jet hl m z)) '' Ioo (z₀ - hl z₀) (z₀ + hl z₀))) :
    (1 + |T / hl z₀|) * σ₀ ^ ν ≤ (11 / 10 : ℝ) * localJetSup hl T ν ν z₀ := by
  let h₀ := hl z₀
  have hh₀ : 0 < h₀ := hp z₀
  have hNE_sup : ((fun z => (1 + |forceRatio hl T z|) *
      (jetScale ν 10 (fun k => jet hl k z)) ^ ν) '' Icc (z₀ - h₀) (z₀ + h₀)).Nonempty :=
    ⟨_, z₀, ⟨by linarith, by linarith⟩, rfl⟩
  have hBdd_sup : BddAbove ((fun z => (1 + |forceRatio hl T z|) *
      (jetScale ν 10 (fun k => jet hl k z)) ^ ν) '' Icc (z₀ - h₀) (z₀ + h₀)) := by
    refine ⟨(1 + (10 / 9 : ℝ) * |T / h₀|) * δ₀ ^ ν, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hLow := (hRatio z hz).1
    have hFR : |forceRatio hl T z| ≤ (10 / 9 : ℝ) * |T / h₀| := by
      dsimp [forceRatio]
      rw [abs_div, abs_div, abs_of_pos (hp z), abs_of_pos hh₀]
      have hInv : (hl z)⁻¹ ≤ (10 / 9 : ℝ) * h₀⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (hp z)]
        have h1 : 1 ≤ h₀ * h₀⁻¹ := (mul_inv_cancel₀ hh₀.ne').ge
        nlinarith [inv_pos.mpr hh₀]
      calc
        |T| / hl z = |T| * (hl z)⁻¹ := div_eq_mul_inv _ _
        _ ≤ |T| * ((10 / 9 : ℝ) * h₀⁻¹) := mul_le_mul_of_nonneg_left hInv (abs_nonneg T)
        _ = (10 / 9 : ℝ) * (|T| / h₀) := by rw [div_eq_mul_inv]; ring
    have hScPow : (jetScale ν 10 (fun k => jet hl k z)) ^ ν ≤ δ₀ ^ ν :=
      Real.rpow_le_rpow (jetScale_nonneg ν 10 _) (hSc z hz) hν.le
    exact mul_le_mul (add_le_add le_rfl hFR) hScPow (Real.rpow_nonneg (jetScale_nonneg ν 10 _) _) (by positivity)
  have hSupNN : 0 ≤ localJetSup hl T ν ν z₀ := by
    dsimp [localJetSup]
    refine le_csSup_of_le hBdd_sup hNE_sup.some_mem ?_
    obtain ⟨z, _, hzEq⟩ := hNE_sup.some_mem
    rw [← hzEq]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (jetScale_nonneg ν 10 _) _)
  by_cases hσ0 : σ₀ = 0
  · rw [hσ0, Real.zero_rpow hν.ne', mul_zero]
    positivity
  · have hNE : ((fun z => jetScale ν 10 (fun m => jet hl m z)) '' Ioo (z₀ - h₀) (z₀ + h₀)).Nonempty :=
      ⟨_, z₀, ⟨by linarith, by linarith⟩, rfl⟩
    have hBdd : BddAbove ((fun z => jetScale ν 10 (fun m => jet hl m z)) '' Ioo (z₀ - h₀) (z₀ + h₀)) :=
      ⟨δ₀, by rintro _ ⟨z, hz, rfl⟩; exact hSc z (Ioo_subset_Icc_self hz)⟩
    have hσ_nn : 0 ≤ σ₀ := by
      rw [hσ]
      exact le_csSup_of_le hBdd hNE.some_mem (by
        obtain ⟨z, _, hzEq⟩ := hNE.some_mem
        rw [← hzEq]
        exact jetScale_nonneg ν 10 _)
    have hEach : ∀ z ∈ Ioo (z₀ - h₀) (z₀ + h₀),
        jetScale ν 10 (fun m => jet hl m z) ≤
          ((11 / 10 : ℝ) * localJetSup hl T ν ν z₀ / (1 + |T / h₀|)) ^ (1 / ν) := by
      intro z hz
      have hzIcc : z ∈ Icc (z₀ - h₀) (z₀ + h₀) := Ioo_subset_Icc_self hz
      have hUpper : hl z ≤ (11 / 10 : ℝ) * h₀ := (hRatio z hzIcc).2
      have hFR : 1 + |T / h₀| ≤ (11 / 10 : ℝ) * (1 + |forceRatio hl T z|) := by
        dsimp [forceRatio]
        rw [abs_div, abs_div, abs_of_pos hh₀, abs_of_pos (hp z)]
        have hInv : h₀⁻¹ ≤ (11 / 10 : ℝ) * (hl z)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ hh₀]
          have h1 : (1 : ℝ) ≤ hl z * (hl z)⁻¹ := (mul_inv_cancel₀ (hp z).ne').ge
          nlinarith [inv_pos.mpr (hp z)]
        have hDivLe : |T| / h₀ ≤ (11 / 10 : ℝ) * (|T| / hl z) := by
          calc
            |T| / h₀ = |T| * h₀⁻¹ := div_eq_mul_inv _ _
            _ ≤ |T| * ((11 / 10 : ℝ) * (hl z)⁻¹) := mul_le_mul_of_nonneg_left hInv (abs_nonneg T)
            _ = (11 / 10 : ℝ) * (|T| / hl z) := by rw [div_eq_mul_inv]; ring
        linarith
      have hSupZ : (1 + |forceRatio hl T z|) * (jetScale ν 10 (fun k => jet hl k z)) ^ ν ≤
          localJetSup hl T ν ν z₀ := by
        dsimp [localJetSup]
        exact le_csSup hBdd_sup ⟨z, hzIcc, rfl⟩
      have hMul : (1 + |T / h₀|) * (jetScale ν 10 (fun k => jet hl k z)) ^ ν ≤
          (11 / 10 : ℝ) * localJetSup hl T ν ν z₀ := by
        calc
          (1 + |T / h₀|) * (jetScale ν 10 (fun k => jet hl k z)) ^ ν
              ≤ ((11 / 10 : ℝ) * (1 + |forceRatio hl T z|)) *
                  (jetScale ν 10 (fun k => jet hl k z)) ^ ν :=
                mul_le_mul_of_nonneg_right hFR (Real.rpow_nonneg (jetScale_nonneg ν 10 _) _)
          _ = (11 / 10 : ℝ) * ((1 + |forceRatio hl T z|) *
                (jetScale ν 10 (fun k => jet hl k z)) ^ ν) := by ring
          _ ≤ (11 / 10 : ℝ) * localJetSup hl T ν ν z₀ :=
                mul_le_mul_of_nonneg_left hSupZ (by norm_num)
      have h1pos : 0 < 1 + |T / h₀| := by positivity
      have hDiv : (jetScale ν 10 (fun k => jet hl k z)) ^ ν ≤
          (11 / 10 : ℝ) * localJetSup hl T ν ν z₀ / (1 + |T / h₀|) :=
        (le_div_iff₀ h1pos).mpr (by rwa [mul_comm])
      have hPow := Real.rpow_le_rpow (Real.rpow_nonneg (jetScale_nonneg ν 10 _) _) hDiv (one_div_nonneg.mpr hν.le)
      rw [← Real.rpow_mul (jetScale_nonneg ν 10 _), mul_one_div_cancel hν.ne', Real.rpow_one] at hPow
      exact hPow
    have hSupLe : σ₀ ≤ ((11 / 10 : ℝ) * localJetSup hl T ν ν z₀ / (1 + |T / h₀|)) ^ (1 / ν) := by
      rw [hσ]
      exact csSup_le hNE fun _ ⟨z, hz, hy⟩ => hy ▸ hEach z hz
    have hPow := Real.rpow_le_rpow hσ_nn hSupLe hν.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν.ne', Real.rpow_one] at hPow
    have h1pos : 0 < 1 + |T / h₀| := by positivity
    rw [mul_comm]
    exact (le_div_iff₀ h1pos).mp hPow

private theorem exists_scaleProfile_1d_jets (k : ℕ) (hk : k ≤ 5) {ν α₅ : ℝ}
    (hν4 : 4 < ν) (hα0 : 0 < α₅) (hα1 : α₅ < 1) :
    ∀ {hl : ℝ → ℝ} {z₀ δ₀ : ℝ},
      0 ≤ δ₀ → δ₀ ≤ 1 / 100 → (∀ z, 0 < hl z) → ContDiff ℝ 6 hl →
      ContDiffOn ℝ 10 hl (Icc (z₀ - hl z₀) (z₀ + hl z₀)) →
      (∀ z ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀), jetScale ν 10 (fun m => jet hl m z) ≤ δ₀) →
      ∃ Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) (scaleProfile hl z₀ (hl z₀)) k,
        HolderBudget Jh α₅ 2 := by
  intro hl z₀ δ₀ hδ0 hδ1 hp hh6 hh10 hSc
  let h₀ := hl z₀
  let ht := scaleProfile hl z₀ h₀
  let σ₀ := sSup ((fun z => jetScale ν 10 (fun m => jet hl m z)) '' Ioo (z₀ - h₀) (z₀ + h₀))
  obtain ⟨⟨hσ0, hσ1⟩, hBounds, hDeriv⟩ :=
    scaleProfile_iteratedDerivWithin_le hν4 hδ0 hδ1 hp hh6 hh10 hSc rfl
  let B_arr : ℕ → ℝ := fun m => if m = 0 then 11 / 10 else 3 / 100
  have hCDk : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) ht (Icc (-1 : ℝ) 1) :=
    (contDiffOn_scaleProfile (hp z₀) hh10).of_le (by exact_mod_cast (by omega : k + 1 ≤ 10))
  have hBnn : ∀ m ≤ k + 1, 0 ≤ B_arr m := fun m _ => by
    dsimp [B_arr]; split_ifs <;> norm_num
  have hB : ∀ m ≤ k + 1, ∀ ζ ∈ Icc (-1 : ℝ) 1,
      |iteratedDerivWithin m ht (Icc (-1 : ℝ) 1) ζ| ≤ B_arr m := by
    intro m hm ζ hζ
    dsimp [B_arr]
    split_ifs with hm0
    · subst hm0
      rw [iteratedDerivWithin_zero, abs_of_pos (by linarith [(hBounds ζ hζ).1])]
      exact (hBounds ζ hζ).2
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hm10 : m ≤ 10 := by omega
      have h3 := hDeriv m hm1 hm10 ζ hζ
      have hMinPos : 0 ≤ min (m : ℝ) ν := le_min (by positivity) (by linarith)
      have hPow : σ₀ ^ min (m : ℝ) ν ≤ 1 / 100 := by
        calc
          σ₀ ^ min (m : ℝ) ν ≤ δ₀ ^ min (m : ℝ) ν :=
            Real.rpow_le_rpow hσ0 hσ1 hMinPos
          _ ≤ (1 / 100 : ℝ) ^ min (m : ℝ) ν :=
            Real.rpow_le_rpow (hσ0.trans hσ1) hδ1 hMinPos
          _ ≤ (1 / 100 : ℝ) ^ (1 : ℝ) := by
            have hMin1 : 1 ≤ min (m : ℝ) ν := le_min (by exact_mod_cast hm1) (by linarith)
            exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) (by norm_num) (by norm_num) hMin1
          _ = 1 / 100 := Real.rpow_one _
      linarith
  obtain ⟨J, hJ⟩ := exists_closedPatchJets_1d_Icc hα0 hα1.le hCDk hBnn hB
  refine ⟨J, holderBudget_mono hJ ?_⟩
  have hBound6 : k + 1 ≤ 6 := by omega
  have h1 : B_arr (k + 1) = 3 / 100 := by simp [B_arr]
  rw [h1]
  have h2 : ∑ m ∈ Finset.range (k + 1), B_arr m ≤ 11 / 10 + 5 * (3 / 100) := by
    have hSub : ∑ m ∈ Finset.range (k + 1), B_arr m ≤ ∑ m ∈ Finset.range 6, B_arr m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hBound6) fun m _ _ => by
        dsimp [B_arr]; split_ifs <;> norm_num
    have hEval6 : ∑ m ∈ Finset.range 6, B_arr m = 11 / 10 + 5 * (3 / 100) := by
      simp [B_arr, Finset.sum_range_succ]; norm_num
    linarith
  linarith

private theorem exists_jet_1d_budgets (k m : ℕ) (hk : k ≤ 5) (hkm : m + k + 1 ≤ 10) {ν α₅ : ℝ}
    (hν4 : 4 < ν) (hα0 : 0 < α₅) (hα1 : α₅ < 1) :
    ∃ Ba ≥ 0, ∀ {hl : ℝ → ℝ} {z₀ δ₀ : ℝ},
      0 ≤ δ₀ → δ₀ ≤ 1 / 100 → (∀ z, 0 < hl z) → ContDiff ℝ 6 hl →
      ContDiffOn ℝ 10 hl (Icc (z₀ - hl z₀) (z₀ + hl z₀)) →
      (∀ z ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀), jetScale ν 10 (fun r => jet hl r z) ≤ δ₀) →
      let σ₀ := sSup ((fun z => jetScale ν 10 (fun r => jet hl r z)) '' Ioo (z₀ - hl z₀) (z₀ + hl z₀))
      ∀ j (_hj1 : 1 ≤ j) (_hjm : j ≤ m),
        ∃ J : ClosedPatchJets (Ioo (-1 : ℝ) 1) (jet (scaleProfile hl z₀ (hl z₀)) j) k,
          HolderBudget J α₅ (Ba * σ₀ ^ min (j : ℝ) ν) := by
  have hPowExists : ∀ j : ℕ, ∃ C ≥ 0, ∀ {U : Set ℝ}, Convex ℝ U →
      ∀ {f : ℝ → ℝ} (Jf : ClosedPatchJets U f k), HolderBudget Jf α₅ 2 →
      ∃ J : ClosedPatchJets U (fun ζ => f ζ ^ (j - 1)) k, HolderBudget J α₅ C :=
    fun j => exists_closedPatchJets_pow (E := ℝ) k α₅ 2 hα0.le hα1.le zero_le_two (j - 1)
  choose C_pow hC_pow_nn hPowFn using hPowExists
  let C_powMax := (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ C_pow
  have hCpow_nn : 0 ≤ C_powMax := by
    have h0 := Finset.le_sup' C_pow (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    exact (hC_pow_nn 0).trans h0
  obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := ℝ) k
  let C_d : ℝ := 3 * ((k : ℝ) + 1 + 2)
  refine ⟨C_bil * C_powMax * C_d, by positivity, fun {hl z₀ δ₀} hδ0 hδ1 hp hh6 hh10 hSc => ?_⟩
  intro σ₀ j hj1 hjm
  let h₀ := hl z₀
  let ht := scaleProfile hl z₀ h₀
  obtain ⟨⟨hσ0, hσ1⟩, _hBounds, hDeriv⟩ :=
    scaleProfile_iteratedDerivWithin_le hν4 hδ0 hδ1 hp hh6 hh10 hSc rfl
  obtain ⟨Jh, hJh⟩ := exists_scaleProfile_1d_jets k hk hν4 hα0 hα1 hδ0 hδ1 hp hh6 hh10 hSc
  obtain ⟨Jp, hJp⟩ := hPowFn j (convex_Ioo (-1) 1) Jh hJh
  have hJpMax : HolderBudget Jp α₅ C_powMax :=
    holderBudget_mono hJp (Finset.le_sup' C_pow (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)))
  let dWithin : ℝ → ℝ := iteratedDerivWithin j ht (Icc (-1 : ℝ) 1)
  have hCD10 : ContDiffOn ℝ ((10 : ℕ) : WithTop ℕ∞) ht (Icc (-1 : ℝ) 1) :=
    contDiffOn_scaleProfile (hp z₀) hh10
  have hCDd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) dWithin (Icc (-1 : ℝ) 1) := by
    have hj10 : j ≤ 10 := by omega
    have hSub : ContDiffOn ℝ ((10 - j : ℕ) : WithTop ℕ∞) dWithin (Icc (-1 : ℝ) 1) :=
      contDiffOn_iteratedDerivWithin_of_contDiffOn (uniqueDiffOn_Icc (by norm_num)) hCD10 hj10
    exact hSub.of_le (by exact_mod_cast (by omega : k + 1 ≤ 10 - j))
  let s_j : ℝ := σ₀ ^ min (j : ℝ) ν
  have hsj_nn : 0 ≤ s_j := Real.rpow_nonneg hσ0 _
  let B_arr : ℕ → ℝ := fun _ => 3 * s_j
  have hBnn : ∀ r ≤ k + 1, 0 ≤ B_arr r := fun _ _ => by positivity
  have hBd : ∀ r ≤ k + 1, ∀ ζ ∈ Icc (-1 : ℝ) 1,
      |iteratedDerivWithin r dWithin (Icc (-1 : ℝ) 1) ζ| ≤ B_arr r := by
    intro r _hr ζ hζ
    have hEqIt : iteratedDerivWithin r dWithin (Icc (-1 : ℝ) 1) ζ =
        iteratedDerivWithin (r + j) ht (Icc (-1 : ℝ) 1) ζ := by
      have hFun : dWithin = (fun g => derivWithin g (Icc (-1 : ℝ) 1))^[j] ht := by
        ext y; exact iteratedDerivWithin_eq_iterate
      rw [iteratedDerivWithin_eq_iterate, iteratedDerivWithin_eq_iterate, hFun, ← Function.iterate_add_apply]
    rw [hEqIt]
    have hrj1 : 1 ≤ r + j := by omega
    have hrj10 : r + j ≤ 10 := by omega
    have hBound := hDeriv (r + j) hrj1 hrj10 ζ hζ
    have hExpLe : min (j : ℝ) ν ≤ min ((r + j : ℕ) : ℝ) ν :=
      le_min (le_trans (min_le_left _ _) (by exact_mod_cast (by omega : j ≤ r + j))) (min_le_right _ _)
    have hMinPos : 0 < min (j : ℝ) ν := lt_min (Nat.cast_pos.mpr hj1) (lt_trans zero_lt_four hν4)
    have hPowLe : σ₀ ^ min ((r + j : ℕ) : ℝ) ν ≤ s_j :=
      Real.rpow_le_rpow_of_exponent_ge' hσ0 (hσ1.trans (hδ1.trans (by norm_num)))
        hMinPos.le hExpLe
    dsimp [B_arr]
    linarith
  obtain ⟨JdW, hJdW⟩ := exists_closedPatchJets_1d_Icc hα0 hα1.le hCDd hBnn hBd
  have hEqd : EqOn dWithin (iteratedDeriv j ht) (Ioo (-1 : ℝ) 1) := fun ζ hζ =>
    iteratedDerivWithin_Icc_eq_iteratedDeriv j hζ
  let Jd : ClosedPatchJets (Ioo (-1 : ℝ) 1) (iteratedDeriv j ht) k := closedPatchJetsCongrOn JdW hEqd
  have hJd : HolderBudget Jd α₅ (C_d * s_j) := by
    refine holderBudget_mono (holderBudget_congrOn hEqd hJdW) ?_
    have hSum : (∑ _ ∈ Finset.range (k + 1), 3 * s_j) + 2 * (3 * s_j) = C_d * s_j := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, C_d]
      ring
    exact le_of_eq hSum
  let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hBnorm : ∀ u v : ℝ, ‖Bmul u v‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v => by
    simp [Bmul]
  obtain ⟨Jprod, hJprod⟩ := hBil Bmul 1 zero_le_one hBnorm (convex_Ioo (-1) 1) Jp Jd hα0.le hα1.le
    hJpMax hJd
  have hEqJet : EqOn (fun ζ => Bmul (ht ζ ^ (j - 1)) (iteratedDeriv j ht ζ)) (jet ht j) (Ioo (-1 : ℝ) 1) :=
    fun ζ _ => rfl
  refine ⟨closedPatchJetsCongrOn Jprod hEqJet, holderBudget_mono (holderBudget_congrOn hEqJet hJprod) ?_⟩
  exact le_of_eq (by dsimp [s_j]; ring)

private theorem exists_normalTail_1d_budgets (k : ℕ) (hk : k ≤ 4) {ν α₅ : ℝ}
    (hν4 : 4 < ν) (hν5 : ν < 5) (hα0 : 0 < α₅) (hα1 : α₅ < 1) :
    ∃ C_nf C_tail C_ctail C_tailD : ℝ, 0 ≤ C_nf ∧ 0 ≤ C_tail ∧ 0 ≤ C_ctail ∧ 0 ≤ C_tailD ∧
      ∀ {hl : ℝ → ℝ} {z₀ δ₀ : ℝ},
        0 ≤ δ₀ → δ₀ ≤ 1 / 100 → (∀ z, 0 < hl z) → ContDiff ℝ 6 hl →
        ContDiffOn ℝ 10 hl (Icc (z₀ - hl z₀) (z₀ + hl z₀)) →
        (∀ z ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀), jetScale ν 10 (fun r => jet hl r z) ≤ δ₀) →
        let σ₀ := sSup ((fun z => jetScale ν 10 (fun r => jet hl r z)) '' Ioo (z₀ - hl z₀) (z₀ + hl z₀))
        let ht := scaleProfile hl z₀ (hl z₀)
        (∃ Jnf : ClosedPatchJets (Ioo (-1 : ℝ) 1) (fun ζ => Prop01ExactNormalResidual.normalFactor (jet ht 1 ζ)) k,
          HolderBudget Jnf α₅ C_nf) ∧
        (∃ Jt : ClosedPatchJets (Ioo (-1 : ℝ) 1) (fun ζ => normalTail (jet ht 1 ζ)) k,
          HolderBudget Jt α₅ (C_tail * σ₀ ^ ν)) ∧
        (∃ Jct : ClosedPatchJets (Ioo (-1 : ℝ) 1) (fun ζ => normalCubeTail (jet ht 1 ζ)) k,
          HolderBudget Jct α₅ (C_ctail * σ₀ ^ ν)) ∧
        (∃ Jtd : ClosedPatchJets (Ioo (-1 : ℝ) 1) (fun ζ => normalTailD (jet ht 1 ζ) (jet ht 2 ζ)) k,
          HolderBudget Jtd α₅ (C_tailD * σ₀ ^ ν)) := by
  have _ := hν5
  have h2k10 : 2 + k + 1 ≤ 10 := by omega
  obtain ⟨Ba, hBa_nn, hJets⟩ := exists_jet_1d_budgets k 2 (by omega) h2k10 hν4 hα0 hα1
  obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := ℝ) k
  obtain ⟨C_mul, hC_mul, hMul⟩ := exists_closedPatchJets_of_product3 (E := ℝ) k hα0.le hα1.le
    (B₁ := max Ba 1) (B₂ := max Ba 1) (by positivity) (by positivity)
  have hBmul : ∀ u v : ℝ, ‖(ContinuousLinearMap.mul ℝ ℝ) u v‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v => by
    simp
  let Ba1 := max Ba 1
  have hBa1 : 0 ≤ Ba1 := by positivity
  let B_t := C_mul * Ba1 * Ba1
  have hBt_nn : 0 ≤ B_t := by positivity
  let B_1pt := 1 + B_t
  obtain ⟨B_sq, hB_sq_nn, hSqrt⟩ := exists_closedPatchJets_sqrt (E := ℝ) k α₅ 1 B_1pt hα0.le hα1.le zero_lt_one (by positivity)
  obtain ⟨B_nf, hB_nf_nn, hInvNf⟩ := exists_closedPatchJets_inv (E := ℝ) k α₅ 1 B_sq hα0.le hα1.le zero_lt_one hB_sq_nn
  obtain ⟨C_t2, hC_t2_nn, hPow2⟩ := exists_closedPatchJets_pow (E := ℝ) k α₅ B_t hα0.le hα1.le hBt_nn 2
  obtain ⟨C_t3, hC_t3_nn, hPow3⟩ := exists_closedPatchJets_pow (E := ℝ) k α₅ B_t hα0.le hα1.le hBt_nn 3
  obtain ⟨C_t4, hC_t4_nn, hPow4⟩ := exists_closedPatchJets_pow (E := ℝ) k α₅ B_t hα0.le hα1.le hBt_nn 4
  obtain ⟨C_1pt3, hC_1pt3_nn, hPow1pt3⟩ := exists_closedPatchJets_pow (E := ℝ) k α₅ B_1pt hα0.le hα1.le (by positivity) 3
  obtain ⟨C_nf3, hC_nf3_nn, hPowNf3⟩ := exists_closedPatchJets_pow (E := ℝ) k α₅ B_nf hα0.le hα1.le hB_nf_nn 3
  let B_P := 1 + (1 / 2 : ℝ) * B_t + (3 / 8 : ℝ) * C_t2
  let B_Q := 1 + (3 / 2 : ℝ) * B_t + (15 / 8 : ℝ) * C_t2
  let B_L := 1 + (3 / 2 : ℝ) * B_t
  let B_denT := C_bil * B_1pt * (B_nf + B_P)
  let B_denQ := C_bil * C_1pt3 * (C_nf3 + B_Q)
  let B_denD := C_bil * C_1pt3 * (B_L + C_nf3)
  obtain ⟨B_invDenT, hB_invDenT_nn, hInvDenT⟩ :=
    exists_closedPatchJets_inv (E := ℝ) k α₅ 1 B_denT hα0.le hα1.le zero_lt_one (by positivity)
  obtain ⟨B_invDenQ, hB_invDenQ_nn, hInvDenQ⟩ :=
    exists_closedPatchJets_inv (E := ℝ) k α₅ 1 B_denQ hα0.le hα1.le zero_lt_one (by positivity)
  obtain ⟨B_invDenD, hB_invDenD_nn, hInvDenD⟩ :=
    exists_closedPatchJets_inv (E := ℝ) k α₅ 1 B_denD hα0.le hα1.le zero_lt_one (by positivity)
  let B_numT := 5 / 8 + (15 / 64 : ℝ) * B_t + (9 / 64 : ℝ) * C_t2
  let B_numQ := 35 / 8 + (105 / 64 : ℝ) * B_t + (21 / 64 : ℝ) * C_t2 + (315 / 64 : ℝ) * C_t3 + (225 / 64 : ℝ) * C_t4
  let B_numD := 15 / 4 + (5 / 4 : ℝ) * B_t + (15 / 4 : ℝ) * C_t2 + (9 / 4 : ℝ) * C_t3
  let B_remT := C_bil * B_numT * B_invDenT
  let B_remQ := C_bil * B_numQ * B_invDenQ
  let B_remD := C_bil * B_numD * B_invDenD
  obtain ⟨C_p6, hC_p6_nn, hProd6⟩ :=
    exists_closedPatchJets_jetProd (E := ℝ) k 2 (ν := ν) (by linarith [hν4]) hα0.le hα1.le Ba hBa_nn [1, 1, 1, 1, 1, 1]
      (fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)
  obtain ⟨C_p52, hC_p52_nn, hProd52⟩ :=
    exists_closedPatchJets_jetProd (E := ℝ) k 2 (ν := ν) (by linarith [hν4]) hα0.le hα1.le Ba hBa_nn [1, 1, 1, 1, 1, 2]
      (fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)
  refine ⟨B_nf, C_bil * C_p6 * B_remT, C_bil * C_p6 * B_remQ, C_bil * C_p52 * B_remD,
    hB_nf_nn, by positivity, by positivity, by positivity,
    fun {hl z₀ δ₀} hδ0 hδ1 hp hh6 hh10 hSc => ?_⟩
  intro σ₀ ht
  obtain ⟨⟨hσ0, hσ1⟩, _hBounds, _hDeriv⟩ :=
    scaleProfile_iteratedDerivWithin_le hν4 hδ0 hδ1 hp hh6 hh10 hSc rfl
  have hJetsMap := hJets hδ0 hδ1 hp hh6 hh10 hSc
  let Ja_pair : ∀ j, 1 ≤ j → j ≤ 2 → ClosedPatchJets (Ioo (-1 : ℝ) 1) (jet ht j) k :=
    fun j hj1 hj2 => Classical.choose (hJetsMap j hj1 hj2)
  have hJa_pair : ∀ j (hj1 : 1 ≤ j) (hj2 : j ≤ 2),
      HolderBudget (Ja_pair j hj1 hj2) α₅ (Ba * σ₀ ^ min (j : ℝ) ν) :=
    fun j hj1 hj2 => Classical.choose_spec (hJetsMap j hj1 hj2)
  let Ja1 := Ja_pair 1 le_rfl (by norm_num)
  have hJa1 : HolderBudget Ja1 α₅ (Ba * σ₀ ^ min ((1 : ℕ) : ℝ) ν) := hJa_pair 1 le_rfl (by norm_num)
  have hσ_le1 : σ₀ ≤ 1 := hσ1.trans (hδ1.trans (by norm_num))
  have ha1_bd : HolderBudget Ja1 α₅ Ba1 := by
    refine holderBudget_mono hJa1 ?_
    have hMin : min (1 : ℝ) ν = 1 := min_eq_left (by linarith)
    rw [Nat.cast_one, hMin, Real.rpow_one]
    simpa only [mul_one] using mul_le_mul (le_max_left Ba 1) hσ_le1 hσ0 (by positivity)
  have hC6 : Continuous (jet ht 1) := by
    have hEq : jet ht 1 = deriv ht := by ext ζ; simp [jet, iteratedDeriv_one]
    rw [hEq]
    exact (contDiff_scaleProfile (k := 2) (hh6.of_le (by norm_num)) z₀ (hl z₀)).continuous_deriv (by norm_num)
  have ha1_pt : ∀ ζ ∈ Icc (-1 : ℝ) 1, |jet ht 1 ζ| ≤ 1 / 4 := by
    intro ζ hζ
    refine continuousOn_abs_le_on_closure_Ioo hC6.continuousOn (fun η hη => ?_) hζ
    have hz : z₀ + hl z₀ * η ∈ Ioo (z₀ - hl z₀) (z₀ + hl z₀) :=
      ⟨by nlinarith [hη.1, hp z₀], by nlinarith [hη.2, hp z₀]⟩
    rw [jet_scaleProfile isOpen_univ (hp z₀) le_rfl (hh6.of_le (by norm_num)).contDiffOn (mem_univ _),
      jet, pow_zero, one_mul, iteratedDeriv_one]
    exact (abs_deriv_le_of_jetScale (by linarith) (by norm_num) (hSc _ (Ioo_subset_Icc_self hz))).trans
      (hδ1.trans (by norm_num))
  have hConv : Convex ℝ (Ioo (-1 : ℝ) 1) := convex_Ioo (-1 : ℝ) 1
  have hOpen := isOpen_Ioo (a := (-1 : ℝ)) (b := 1)
  obtain ⟨Jt, hJt⟩ := hMul hConv Ja1 Ja1 ha1_bd ha1_bd
  have hJt_c : Continuous (fun ζ => jet ht 1 ζ * jet ht 1 ζ) := hC6.mul hC6
  let J1pt := closedPatchJetsAdd (closedPatchJetsConst hOpen (1 : ℝ) k) Jt
  have hJ1pt : HolderBudget J1pt α₅ B_1pt :=
    holderBudget_closedPatchJetsAdd (by simpa using holderBudget_closedPatchJetsConst hOpen (1 : ℝ) k (β := α₅)) hJt
  have h1pt_cont : Continuous (fun ζ => 1 + jet ht 1 ζ * jet ht 1 ζ) := continuous_const.add hJt_c
  have h1pt_ge : ∀ ζ ∈ closure (Ioo (-1 : ℝ) 1), (1 : ℝ) ≤ J1pt.value ζ := fun ζ hζ => by
    rw [closedPatchJets_value_eq_on_closure J1pt h1pt_cont.continuousOn hζ]
    linarith [mul_self_nonneg (jet ht 1 ζ)]
  obtain ⟨Jsq, hJsq⟩ := hSqrt hConv J1pt h1pt_ge hJ1pt
  have hSq_ge : ∀ ζ ∈ closure (Ioo (-1 : ℝ) 1), (1 : ℝ) ≤ Jsq.value ζ := fun ζ hζ => by
    have hEq : Real.sqrt (1 + jet ht 1 ζ * jet ht 1 ζ) = Real.sqrt (1 + jet ht 1 ζ ^ 2) := by ring_nf
    rw [closedPatchJets_value_eq_on_closure Jsq (h1pt_cont.sqrt.continuousOn) hζ, hEq]
    exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (jet ht 1 ζ)])
  obtain ⟨Jnf0, hJnf0⟩ := hInvNf hConv Jsq hSq_ge hJsq
  have hEqNf : EqOn (fun ζ => (Real.sqrt (1 + jet ht 1 ζ * jet ht 1 ζ))⁻¹)
      (fun ζ => Prop01ExactNormalResidual.normalFactor (jet ht 1 ζ)) (Ioo (-1 : ℝ) 1) := fun ζ _ => by
    simp [Prop01ExactNormalResidual.normalFactor, pow_two]
  let Jnf := closedPatchJetsCongrOn Jnf0 hEqNf
  have hJnf : HolderBudget Jnf α₅ B_nf := holderBudget_congrOn hEqNf hJnf0
  have hNf_cont : Continuous (fun ζ => Prop01ExactNormalResidual.normalFactor (jet ht 1 ζ)) :=
    (Real.continuous_sqrt.comp (continuous_const.add (hC6.pow 2))).inv₀ fun ζ => by
      dsimp [Function.comp_def, Pi.add_apply, Pi.pow_apply]
      exact (Real.sqrt_pos.mpr (by linarith only [sq_nonneg (jet ht 1 ζ)])).ne'
  let scCLM (c : ℝ) : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hScNorm : ∀ c : ℝ, ‖scCLM c‖ ≤ |c| := fun c => by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun v => ?_
    simp [scCLM, Real.norm_eq_abs]
  let scJ {f : ℝ → ℝ} (c : ℝ) (J : ClosedPatchJets (Ioo (-1 : ℝ) 1) f k) {B : ℝ} (hB : HolderBudget J α₅ B) :
      { J' : ClosedPatchJets (Ioo (-1 : ℝ) 1) (fun ζ => c * f ζ) k // HolderBudget J' α₅ (|c| * B) } :=
    ⟨closedPatchJetsCongrOn (closedPatchJetsCompCLM (scCLM c) J) (fun _ _ => rfl),
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM (scCLM c) hB)
        (mul_le_mul_of_nonneg_right (hScNorm c) (holderBudget_nonneg hB))⟩
  obtain ⟨Jt2, hJt2⟩ := hPow2 hConv Jt hJt
  obtain ⟨Jt3, hJt3⟩ := hPow3 hConv Jt hJt
  obtain ⟨Jt4, hJt4⟩ := hPow4 hConv Jt hJt
  obtain ⟨J1pt3, hJ1pt3⟩ := hPow1pt3 hConv J1pt hJ1pt
  obtain ⟨Jnf3, hJnf3⟩ := hPowNf3 hConv Jnf hJnf
  have h1pt3_cont : Continuous (fun ζ => (1 + jet ht 1 ζ * jet ht 1 ζ) ^ 3) := h1pt_cont.pow 3
  have hNf3_cont : Continuous (fun ζ => Prop01ExactNormalResidual.normalFactor (jet ht 1 ζ) ^ 3) := hNf_cont.pow 3
  have hClos : closure (Ioo (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
  have hLowerNf : ∀ ζ ∈ Icc (-1 : ℝ) 1, (4 / 5 : ℝ) ≤ Prop01ExactNormalResidual.normalFactor (jet ht 1 ζ) := fun ζ hζ => by
    have ha := ha1_pt ζ hζ
    have haSq : jet ht 1 ζ ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.mp ha]
    dsimp [Prop01ExactNormalResidual.normalFactor]
    have hSq : Real.sqrt (1 + jet ht 1 ζ ^ 2) ≤ 5 / 4 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by linarith⟩
    rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    linarith
  have hLowerNf3 : ∀ ζ ∈ Icc (-1 : ℝ) 1, (1 / 2 : ℝ) ≤ Prop01ExactNormalResidual.normalFactor (jet ht 1 ζ) ^ 3 := fun ζ hζ => by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) (hLowerNf ζ hζ) 3
    linarith
  have hTail : ∃ Jt_out : ClosedPatchJets (Ioo (-1 : ℝ) 1) (fun ζ => normalTail (jet ht 1 ζ)) k,
      HolderBudget Jt_out α₅ (C_bil * C_p6 * B_remT * σ₀ ^ ν) := by
    let P1 := scJ (-1 / 2 : ℝ) Jt hJt
    let P2 := scJ (3 / 8 : ℝ) Jt2 hJt2
    let JP := closedPatchJetsAdd (closedPatchJetsAdd (closedPatchJetsConst hOpen (1 : ℝ) k) P1.1) P2.1
    have hJP : HolderBudget JP α₅ B_P := by
      have hSum := holderBudget_closedPatchJetsAdd
        (holderBudget_closedPatchJetsAdd (by simpa using holderBudget_closedPatchJetsConst hOpen (1 : ℝ) k (β := α₅)) P1.2) P2.2
      refine holderBudget_mono hSum (le_of_eq ?_)
      simp only [B_P, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num]
      ring
    obtain ⟨JdenProd, hJdenProd⟩ := hBil (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv
      J1pt (closedPatchJetsAdd Jnf JP) hα0.le hα1.le hJ1pt (holderBudget_closedPatchJetsAdd hJnf hJP)
    have hPcont : Continuous (fun ζ => 1 + (-1 / 2 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) +
        (3 / 8 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) ^ 2) :=
      (continuous_const.add (continuous_const.mul hJt_c)).add (continuous_const.mul (hJt_c.pow 2))
    have hDenGe : ∀ ζ ∈ closure (Ioo (-1 : ℝ) 1), (1 : ℝ) ≤ JdenProd.value ζ := fun ζ hζ => by
      have hContDen : Continuous (fun ζ => (1 + jet ht 1 ζ * jet ht 1 ζ) *
          (Prop01ExactNormalResidual.normalFactor (jet ht 1 ζ) + (1 + (-1 / 2 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) +
            (3 / 8 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) ^ 2))) :=
        h1pt_cont.mul (hNf_cont.add hPcont)
      rw [closedPatchJets_value_eq_on_closure JdenProd hContDen.continuousOn hζ]
      rw [hClos] at hζ
      have h1 : 1 ≤ 1 + jet ht 1 ζ * jet ht 1 ζ := by linarith only [mul_self_nonneg (jet ht 1 ζ)]
      have haSq : jet ht 1 ζ * jet ht 1 ζ ≤ 1 / 16 := by
        calc
          jet ht 1 ζ * jet ht 1 ζ = |jet ht 1 ζ| ^ 2 := by rw [← sq, sq_abs]
          _ ≤ (1 / 4 : ℝ) ^ 2 := by gcongr; exact ha1_pt ζ hζ
          _ = 1 / 16 := by norm_num
      have hPval : (1 / 2 : ℝ) ≤ 1 + (-1 / 2 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) +
          (3 / 8 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) ^ 2 := by
        linarith only [haSq, sq_nonneg (jet ht 1 ζ * jet ht 1 ζ)]
      have hSumGe : 1 ≤ Prop01ExactNormalResidual.normalFactor (jet ht 1 ζ) + (1 + (-1 / 2 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) +
          (3 / 8 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) ^ 2) := by linarith only [hLowerNf ζ hζ, hPval]
      exact one_le_mul_of_one_le_of_one_le h1 hSumGe
    obtain ⟨JinvDen, hJinvDen⟩ := hInvDenT hConv JdenProd hDenGe
      (holderBudget_mono hJdenProd (by simp only [B_denT, mul_one]; exact le_rfl))
    let N1 := scJ (15 / 64 : ℝ) Jt hJt
    let N2 := scJ (-9 / 64 : ℝ) Jt2 hJt2
    let JN := closedPatchJetsAdd (closedPatchJetsAdd (closedPatchJetsConst hOpen (-5 / 8 : ℝ) k) N1.1) N2.1
    have hJN : HolderBudget JN α₅ B_numT := by
      have hSum := holderBudget_closedPatchJetsAdd
        (holderBudget_closedPatchJetsAdd (by simpa [Real.norm_eq_abs] using holderBudget_closedPatchJetsConst hOpen (-5 / 8 : ℝ) k (β := α₅)) N1.2) N2.2
      refine holderBudget_mono hSum (le_of_eq ?_)
      simp only [B_numT, show |(15 / 64 : ℝ)| = 15 / 64 by norm_num, show |(-9 / 64 : ℝ)| = 9 / 64 by norm_num]
      ring
    obtain ⟨Jrem, hJrem⟩ := hBil (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv JN JinvDen
      hα0.le hα1.le hJN hJinvDen
    obtain ⟨Jp6, hJp6⟩ := hProd6 hOpen hConv Ja_pair hσ0 hσ_le1 hJa_pair
    have hExp6 : (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (j : ℕ) => min (j : ℝ) ν).sum ≥ ν := by
      refine min_le_sum_map hν4 hν5 [1, 1, 1, 1, 1, 1] (fun j hj => by simp at hj; omega) (by norm_num)
    have hJp6' : HolderBudget Jp6 α₅ (C_p6 * σ₀ ^ ν) :=
      holderBudget_mono hJp6 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' hσ0 hσ_le1 (by linarith) hExp6) hC_p6_nn)
    obtain ⟨Jfinal, hJfinal⟩ := hBil (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv Jp6 Jrem
      hα0.le hα1.le hJp6' (holderBudget_mono hJrem (by simp only [mul_one]; exact le_rfl))
    let Jout : ClosedPatchJets (Ioo (-1 : ℝ) 1) (fun ζ => normalTail (jet ht 1 ζ)) k :=
      closedPatchJetsCongrOn Jfinal fun ζ _ => by
        rw [normalTail_eq_rationalized (jet ht 1 ζ)]
        simp only [ContinuousLinearMap.mul_apply', normalPolynomial, List.map, List.prod_cons, List.prod_nil, mul_one]
        ring
    exact ⟨Jout, holderBudget_mono (holderBudget_congrOn _ hJfinal) (by dsimp [B_remT]; ring_nf; exact le_rfl)⟩
  have hCubeTail : ∃ Jct_out : ClosedPatchJets (Ioo (-1 : ℝ) 1) (fun ζ => normalCubeTail (jet ht 1 ζ)) k,
      HolderBudget Jct_out α₅ (C_bil * C_p6 * B_remQ * σ₀ ^ ν) := by
    let Q1 := scJ (-3 / 2 : ℝ) Jt hJt
    let Q2 := scJ (15 / 8 : ℝ) Jt2 hJt2
    let JQ := closedPatchJetsAdd (closedPatchJetsAdd (closedPatchJetsConst hOpen (1 : ℝ) k) Q1.1) Q2.1
    have hJQ : HolderBudget JQ α₅ B_Q := by
      have hSum := holderBudget_closedPatchJetsAdd
        (holderBudget_closedPatchJetsAdd (by simpa using holderBudget_closedPatchJetsConst hOpen (1 : ℝ) k (β := α₅)) Q1.2) Q2.2
      refine holderBudget_mono hSum (le_of_eq ?_)
      simp only [B_Q, show |(-3 / 2 : ℝ)| = 3 / 2 by norm_num, show |(15 / 8 : ℝ)| = 15 / 8 by norm_num]
      ring
    obtain ⟨JdenProd, hJdenProd⟩ := hBil (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv
      J1pt3 (closedPatchJetsAdd Jnf3 JQ) hα0.le hα1.le hJ1pt3 (holderBudget_closedPatchJetsAdd hJnf3 hJQ)
    have hQcont : Continuous (fun ζ => 1 + (-3 / 2 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) +
        (15 / 8 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) ^ 2) :=
      (continuous_const.add (continuous_const.mul hJt_c)).add (continuous_const.mul (hJt_c.pow 2))
    have hDenGe : ∀ ζ ∈ closure (Ioo (-1 : ℝ) 1), (1 : ℝ) ≤ JdenProd.value ζ := fun ζ hζ => by
      have hContDen : Continuous (fun ζ => (1 + jet ht 1 ζ * jet ht 1 ζ) ^ 3 *
          (Prop01ExactNormalResidual.normalFactor (jet ht 1 ζ) ^ 3 + (1 + (-3 / 2 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) +
            (15 / 8 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) ^ 2))) :=
        h1pt3_cont.mul (hNf3_cont.add hQcont)
      rw [closedPatchJets_value_eq_on_closure JdenProd hContDen.continuousOn hζ]
      rw [hClos] at hζ
      have h1 : 1 ≤ (1 + jet ht 1 ζ * jet ht 1 ζ) ^ 3 :=
        one_le_pow₀ (by linarith only [mul_self_nonneg (jet ht 1 ζ)])
      have haSq : jet ht 1 ζ * jet ht 1 ζ ≤ 1 / 16 := by
        calc
          jet ht 1 ζ * jet ht 1 ζ = |jet ht 1 ζ| ^ 2 := by rw [← sq, sq_abs]
          _ ≤ (1 / 4 : ℝ) ^ 2 := by gcongr; exact ha1_pt ζ hζ
          _ = 1 / 16 := by norm_num
      have hQval : (7 / 8 : ℝ) ≤ 1 + (-3 / 2 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) +
          (15 / 8 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) ^ 2 := by
        linarith only [haSq, sq_nonneg (jet ht 1 ζ * jet ht 1 ζ)]
      have hSumGe : 1 ≤ Prop01ExactNormalResidual.normalFactor (jet ht 1 ζ) ^ 3 + (1 + (-3 / 2 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) +
          (15 / 8 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) ^ 2) := by linarith only [hLowerNf3 ζ hζ, hQval]
      exact one_le_mul_of_one_le_of_one_le h1 hSumGe
    obtain ⟨JinvDen, hJinvDen⟩ := hInvDenQ hConv JdenProd hDenGe
      (holderBudget_mono hJdenProd (by simp only [B_denQ, mul_one]; exact le_rfl))
    let N1 := scJ (-105 / 64 : ℝ) Jt hJt
    let N2 := scJ (21 / 64 : ℝ) Jt2 hJt2
    let N3 := scJ (-315 / 64 : ℝ) Jt3 hJt3
    let N4 := scJ (-225 / 64 : ℝ) Jt4 hJt4
    let JN := closedPatchJetsAdd
      (closedPatchJetsAdd
        (closedPatchJetsAdd (closedPatchJetsAdd (closedPatchJetsConst hOpen (-35 / 8 : ℝ) k) N1.1) N2.1) N3.1) N4.1
    have hJN : HolderBudget JN α₅ B_numQ := by
      have hSum := holderBudget_closedPatchJetsAdd
        (holderBudget_closedPatchJetsAdd
          (holderBudget_closedPatchJetsAdd
            (holderBudget_closedPatchJetsAdd
              (by simpa [Real.norm_eq_abs] using holderBudget_closedPatchJetsConst hOpen (-35 / 8 : ℝ) k (β := α₅))
              N1.2) N2.2) N3.2) N4.2
      refine holderBudget_mono hSum (le_of_eq ?_)
      simp only [B_numQ, show |(-105 / 64 : ℝ)| = 105 / 64 by norm_num,
        show |(21 / 64 : ℝ)| = 21 / 64 by norm_num,
        show |(-315 / 64 : ℝ)| = 315 / 64 by norm_num, show |(-225 / 64 : ℝ)| = 225 / 64 by norm_num]
      ring
    obtain ⟨Jrem, hJrem⟩ := hBil (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv JN JinvDen
      hα0.le hα1.le hJN hJinvDen
    obtain ⟨Jp6, hJp6⟩ := hProd6 hOpen hConv Ja_pair hσ0 hσ_le1 hJa_pair
    have hExp6 : (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (j : ℕ) => min (j : ℝ) ν).sum ≥ ν := by
      refine min_le_sum_map hν4 hν5 [1, 1, 1, 1, 1, 1] (fun j hj => by simp at hj; omega) (by norm_num)
    have hJp6' : HolderBudget Jp6 α₅ (C_p6 * σ₀ ^ ν) :=
      holderBudget_mono hJp6 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' hσ0 hσ_le1 (by linarith) hExp6) hC_p6_nn)
    obtain ⟨Jfinal, hJfinal⟩ := hBil (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv Jp6 Jrem
      hα0.le hα1.le hJp6' (holderBudget_mono hJrem (by simp only [mul_one]; exact le_rfl))
    let Jout : ClosedPatchJets (Ioo (-1 : ℝ) 1) (fun ζ => normalCubeTail (jet ht 1 ζ)) k :=
      closedPatchJetsCongrOn Jfinal fun ζ _ => by
        rw [normalCubeTail_eq_rationalized (jet ht 1 ζ)]
        simp only [ContinuousLinearMap.mul_apply', normalCubePolynomial, List.map, List.prod_cons, List.prod_nil, mul_one]
        ring
    exact ⟨Jout, holderBudget_mono (holderBudget_congrOn _ hJfinal) (by dsimp [B_remQ]; ring_nf; exact le_rfl)⟩
  have hTailD : ∃ Jtd_out : ClosedPatchJets (Ioo (-1 : ℝ) 1) (fun ζ => normalTailD (jet ht 1 ζ) (jet ht 2 ζ)) k,
      HolderBudget Jtd_out α₅ (C_bil * C_p52 * B_remD * σ₀ ^ ν) := by
    let L1 := scJ (-3 / 2 : ℝ) Jt hJt
    let JL := closedPatchJetsAdd (closedPatchJetsConst hOpen (1 : ℝ) k) L1.1
    have hJL : HolderBudget JL α₅ B_L := by
      have hSum := holderBudget_closedPatchJetsAdd
        (by simpa using holderBudget_closedPatchJetsConst hOpen (1 : ℝ) k (β := α₅)) L1.2
      refine holderBudget_mono hSum (le_of_eq ?_)
      simp only [B_L, show |(-3 / 2 : ℝ)| = 3 / 2 by norm_num]
      ring
    obtain ⟨JdenProd, hJdenProd⟩ := hBil (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv
      J1pt3 (closedPatchJetsAdd JL Jnf3) hα0.le hα1.le hJ1pt3 (holderBudget_closedPatchJetsAdd hJL hJnf3)
    have hLcont : Continuous (fun ζ => 1 + (-3 / 2 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ)) :=
      continuous_const.add (continuous_const.mul hJt_c)
    have hDenGe : ∀ ζ ∈ closure (Ioo (-1 : ℝ) 1), (1 : ℝ) ≤ JdenProd.value ζ := fun ζ hζ => by
      have hContDen : Continuous (fun ζ => (1 + jet ht 1 ζ * jet ht 1 ζ) ^ 3 *
          ((1 + (-3 / 2 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ)) + Prop01ExactNormalResidual.normalFactor (jet ht 1 ζ) ^ 3)) :=
        h1pt3_cont.mul (hLcont.add hNf3_cont)
      rw [closedPatchJets_value_eq_on_closure JdenProd hContDen.continuousOn hζ]
      rw [hClos] at hζ
      have h1 : 1 ≤ (1 + jet ht 1 ζ * jet ht 1 ζ) ^ 3 :=
        one_le_pow₀ (by linarith only [mul_self_nonneg (jet ht 1 ζ)])
      have haSq : jet ht 1 ζ * jet ht 1 ζ ≤ 1 / 16 := by
        calc
          jet ht 1 ζ * jet ht 1 ζ = |jet ht 1 ζ| ^ 2 := by rw [← sq, sq_abs]
          _ ≤ (1 / 4 : ℝ) ^ 2 := by gcongr; exact ha1_pt ζ hζ
          _ = 1 / 16 := by norm_num
      have hLval : (7 / 8 : ℝ) ≤ 1 + (-3 / 2 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ) := by
        linarith only [haSq]
      have hSumGe : 1 ≤ (1 + (-3 / 2 : ℝ) * (jet ht 1 ζ * jet ht 1 ζ)) +
          Prop01ExactNormalResidual.normalFactor (jet ht 1 ζ) ^ 3 := by
        linarith only [hLowerNf3 ζ hζ, hLval]
      exact one_le_mul_of_one_le_of_one_le h1 hSumGe
    obtain ⟨JinvDen, hJinvDen⟩ := hInvDenD hConv JdenProd hDenGe
      (holderBudget_mono hJdenProd (by simp only [B_denD, mul_one]; exact le_rfl))
    let N1 := scJ (-5 / 4 : ℝ) Jt hJt
    let N2 := scJ (15 / 4 : ℝ) Jt2 hJt2
    let N3 := scJ (9 / 4 : ℝ) Jt3 hJt3
    let JN := closedPatchJetsAdd
      (closedPatchJetsAdd (closedPatchJetsAdd (closedPatchJetsConst hOpen (-15 / 4 : ℝ) k) N1.1) N2.1) N3.1
    have hJN : HolderBudget JN α₅ B_numD := by
      have hSum := holderBudget_closedPatchJetsAdd
        (holderBudget_closedPatchJetsAdd
          (holderBudget_closedPatchJetsAdd
            (by simpa [Real.norm_eq_abs] using holderBudget_closedPatchJetsConst hOpen (-15 / 4 : ℝ) k (β := α₅))
            N1.2) N2.2) N3.2
      refine holderBudget_mono hSum (le_of_eq ?_)
      simp only [B_numD, show |(-5 / 4 : ℝ)| = 5 / 4 by norm_num,
        show |(15 / 4 : ℝ)| = 15 / 4 by norm_num, show |(9 / 4 : ℝ)| = 9 / 4 by norm_num]
      ring
    obtain ⟨Jrem, hJrem⟩ := hBil (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv JN JinvDen
      hα0.le hα1.le hJN hJinvDen
    obtain ⟨Jp52, hJp52⟩ := hProd52 hOpen hConv Ja_pair hσ0 hσ_le1 hJa_pair
    have hExp52 : (([1, 1, 1, 1, 1, 2] : List ℕ).map fun (j : ℕ) => min (j : ℝ) ν).sum ≥ ν := by
      refine min_le_sum_map hν4 hν5 [1, 1, 1, 1, 1, 2] (fun j hj => by simp at hj; omega) (by norm_num)
    have hJp52' : HolderBudget Jp52 α₅ (C_p52 * σ₀ ^ ν) :=
      holderBudget_mono hJp52 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' hσ0 hσ_le1 (by linarith) hExp52) hC_p52_nn)
    obtain ⟨Jfinal, hJfinal⟩ := hBil (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv Jp52 Jrem
      hα0.le hα1.le hJp52' (holderBudget_mono hJrem (by simp only [mul_one]; exact le_rfl))
    let Jout : ClosedPatchJets (Ioo (-1 : ℝ) 1) (fun ζ => normalTailD (jet ht 1 ζ) (jet ht 2 ζ)) k :=
      closedPatchJetsCongrOn Jfinal fun ζ hζ => by
        rw [normalTailD_eq_rationalized (jet ht 1 ζ) (jet ht 2 ζ)
          ((ha1_pt ζ (Ioo_subset_Icc_self hζ)).trans (by norm_num))]
        simp only [ContinuousLinearMap.mul_apply', List.map, List.prod_cons, List.prod_nil, mul_one]
        ring
    exact ⟨Jout, holderBudget_mono (holderBudget_congrOn _ hJfinal) (by dsimp [B_remD]; ring_nf; exact le_rfl)⟩
  exact ⟨⟨Jnf, hJnf⟩, hTail, hCubeTail, hTailD⟩

end LocalJetBudgets

section PatchHolderData

/-- Convex open coordinate box containing `unitSlab ht 1` when `ht ≤ 11 / 10`. -/
private def slabBox : Set Cartesian :=
  {y : Cartesian | |y 2| < 1 ∧ |y 0| < 2 ∧ |y 1| < 2}

private theorem isOpen_slabBox : IsOpen slabBox := by
  unfold slabBox
  exact (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 2).continuous) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 0).continuous) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 1).continuous) continuous_const))

private theorem convex_slabBox : Convex ℝ slabBox := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      |a * x 2 + b * y 2| ≤ |a * x 2| + |b * y 2| := abs_add_le _ _
      _ = a * |x 2| + b * |y 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy.1
        · have h1 : a * |x 2| < a * 1 := mul_lt_mul_of_pos_left hx.1 ha'
          have h2 : b * |y 2| ≤ b * 1 := mul_le_mul_of_nonneg_left hy.1.le hb
          linarith
      _ = 1 := by linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 2 + b * 2 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy.2.1
        · have h1 : a * |x 0| < a * 2 := mul_lt_mul_of_pos_left hx.2.1 ha'
          have h2 : b * |y 0| ≤ b * 2 := mul_le_mul_of_nonneg_left hy.2.1.le hb
          linarith
      _ = 2 := by linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 2 + b * 2 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy.2.2
        · have h1 : a * |x 1| < a * 2 := mul_lt_mul_of_pos_left hx.2.2 ha'
          have h2 : b * |y 1| ≤ b * 2 := mul_le_mul_of_nonneg_left hy.2.2.le hb
          linarith
      _ = 2 := by linarith

private theorem closure_slabBox_subset :
    closure slabBox ⊆ {y : Cartesian | |y 2| ≤ 1 ∧ |y 0| ≤ 2 ∧ |y 1| ≤ 2} := by
  refine IsClosed.closure_subset_iff ?_ |>.mpr fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
  exact (isClosed_le (continuous_abs.comp (EuclideanSpace.proj 2).continuous) continuous_const).inter
    ((isClosed_le (continuous_abs.comp (EuclideanSpace.proj 0).continuous) continuous_const).inter
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj 1).continuous) continuous_const))

private theorem unitSlab_subset_slabBox {ht : ℝ → ℝ}
    (hBound : ∀ ζ ∈ Ioo (-1 : ℝ) 1, ht ζ ≤ 11 / 10) :
    unitSlab ht 1 ⊆ slabBox := by
  intro y hy
  have hy2 : |y 2| < 1 := hy.1
  have hyT : ‖transversePart y‖ < ht (y 2) := hy.2
  have hL : ht (y 2) ≤ 11 / 10 := hBound (y 2) (abs_lt.mp hy2)
  have h0 : |y 0| < 2 := by
    have ha : |y 0| ≤ ‖transversePart y‖ := by
      simpa [transversePart] using PiLp.norm_apply_le (transversePart y) 0
    linarith
  have h1 : |y 1| < 2 := by
    have ha : |y 1| ≤ ‖transversePart y‖ := by
      simpa [transversePart] using PiLp.norm_apply_le (transversePart y) 1
    linarith
  exact ⟨hy2, h0, h1⟩

private theorem convex_lateralParameters : Convex ℝ lateralParameters := by
  intro x hx y hy a b ha hb hab
  change |((a • x + b • y : Transverse) 1)| < 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
    _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * 1 + b * 1 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simp only [zero_mul, zero_add, one_mul]; exact hy
      · have h1 : a * |x 1| < a * 1 := mul_lt_mul_of_pos_left hx ha'
        have h2 : b * |y 1| ≤ b * 1 := mul_le_mul_of_nonneg_left hy.le hb
        linarith
    _ = 1 := by linarith

private theorem closure_lateralParameters_subset :
    closure lateralParameters ⊆ {w : Transverse | |w 1| ≤ 1} := by
  have hCl : IsClosed {w : Transverse | |w 1| ≤ 1} :=
    isClosed_le (continuous_abs.comp (EuclideanSpace.proj 1).continuous) continuous_const
  exact hCl.closure_subset_iff.mpr fun w (hw : |w 1| < 1) => hw.le

private theorem polarTraction_scaleProfile_eq {ht : ℝ → ℝ} (hp : ∀ z, 0 < ht z) (Tt : ℝ)
    (w : Transverse) :
    polarTraction ht (fun y => -comparisonWallTraction ht Tt y) w =
      !₂[-(inverseSlope ht (w 1) / ht (w 1) * wallResidual C5 (Tt / ht (w 1)) (fun j => jet ht j (w 1))),
        0,
        -(inverseSlope ht (w 1) / ht (w 1) * wallAxialResidual (Tt / ht (w 1)) (fun j => jet ht j (w 1)))] := by
  let θ : Real.Angle := (w 0 : Real.Angle)
  let z := w 1
  have hz_ne : ht z ≠ 0 := (hp z).ne'
  have hWall : wallPoint ht θ z = !₂[ht z * θ.cos, ht z * θ.sin, z] := wallPoint_eq ht θ z
  let ι := inverseSlope ht z
  let wR := ι / ht z ^ 2 * wallResidual C5 (Tt / ht z) (fun j => jet ht j z)
  let wZ := ι / ht z * wallAxialResidual (Tt / ht z) (fun j => jet ht j z)
  have hWT : comparisonWallTraction ht Tt (wallPoint ht θ z) =
      !₂[wR * (ht z * θ.cos), wR * (ht z * θ.sin), wZ] := by
    simp [comparisonWallTraction, hWall, ι, wR, wZ]
  change (rotation (-θ)) (-comparisonWallTraction ht Tt (wallPoint ht θ z)) = _
  rw [hWT, rotation_apply]
  have hTrig : θ.cos ^ 2 + θ.sin ^ 2 = 1 := Real.Angle.cos_sq_add_sin_sq θ
  have hWrH : wR * ht z = ι / ht z * wallResidual C5 (Tt / ht z) (fun j => jet ht j z) := by
    dsimp [wR]; field_simp [hz_ne]
  ext i
  fin_cases i
  · simp only [PiLp.neg_apply, Real.Angle.cos_neg, Real.Angle.sin_neg]
    simp
    calc
      -(θ.cos * (wR * (ht z * θ.cos))) - θ.sin * (wR * (ht z * θ.sin))
          = -(wR * ht z) * (θ.cos ^ 2 + θ.sin ^ 2) := by ring
      _ = -(ι / ht z * wallResidual C5 (Tt / ht z) (fun j => jet ht j z)) := by rw [hTrig, mul_one, hWrH]
  · simp [Real.Angle.cos_neg, Real.Angle.sin_neg]
    ring
  · simp
    rfl

private theorem exists_rescaled_comparison_box_holderData {ν α₅ : ℝ}
    (hν4 : 4 < ν) (hν5 : ν < 5) (hα0 : 0 < α₅) (hα1 : α₅ < 1) :
    ∃ C_force ≥ 0, ∀ {hl : ℝ → ℝ} {T z₀ δ₀ : ℝ},
      0 < δ₀ → δ₀ ≤ 1 / 100 →
      (∀ z, 0 < hl z) → ContDiff ℝ 6 hl → ContDiffOn ℝ 10 hl (Icc (z₀ - hl z₀) (z₀ + hl z₀)) →
      (∀ z ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀), jetScale ν 10 (fun k => jet hl k z) ≤ δ₀) →
      let h₀ := hl z₀
      let ht := scaleProfile hl z₀ h₀
      let Tt := T / h₀
      let Ft := fun y => -comparisonBodyForce ht Tt y
      (∃ Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) ht 5, HolderBudget Jh α₅ 2) ∧
      ForceBound (unitSlab ht 1) α₅ Ft (C_force * localJetSup hl T ν ν z₀) 4 := by
  obtain ⟨Ba3, hBa3_nn, hJets3⟩ := exists_jet_1d_budgets 3 6 (by norm_num) (by norm_num) hν4 hα0 hα1
  obtain ⟨Binv3_raw, hBinv3_raw, hInv3⟩ :=
    exists_closedPatchJets_inv (E := ℝ) 3 α₅ (9 / 10) 2 hα0.le hα1.le (by norm_num) zero_le_two
  obtain ⟨_C_nf3, C_tail3, _C_ctail3, C_tailD3, _hCnf3, hCt3, _hCct3, hCtd3, hNT3⟩ :=
    exists_normalTail_1d_budgets 3 (by norm_num) hν4 hν5 hα0 hα1
  obtain ⟨C_lift3, hC_lift3, hLift3⟩ :=
    exists_closedPatchJets_comp (E := Cartesian) (V := ℝ) 3 α₅ 2 hα0.le hα1.le zero_le_two
  obtain ⟨C_bil3, hC_bil3, hBil3⟩ := exists_closedPatchJets_bilinear (E := Cartesian) 3
  obtain ⟨C_mul3, hC_mul3, hMul3⟩ := exists_closedPatchJets_of_product3 (E := Cartesian) 3
    hα0.le hα1.le (B₁ := 3) (B₂ := 3) (by norm_num) (by norm_num)
  let B_xsq := C_mul3 * 3 * 3
  let B_r2 := B_xsq + B_xsq
  let B_invh3 := C_lift3 * Binv3_raw
  obtain ⟨C_invh3_2, hC_invh3_2, hInvh3_2⟩ :=
    exists_closedPatchJets_pow (E := Cartesian) 3 α₅ B_invh3 hα0.le hα1.le (by positivity) 2
  obtain ⟨C_invh3_3, hC_invh3_3, hInvh3_3⟩ :=
    exists_closedPatchJets_pow (E := Cartesian) 3 α₅ B_invh3 hα0.le hα1.le (by positivity) 3
  let B_ρ3 := C_bil3 * B_r2 * C_invh3_2
  let Ba3_lift := C_lift3 * Ba3
  obtain ⟨C_rm3, hC_rm3, hPolyRm3⟩ :=
    exists_closedPatchJets_evalEvenSq_of_bounds (E := Cartesian) 3 6 hν4 hν5 hα0.le hα1.le
      B_ρ3 B_invh3 Ba3_lift (by positivity) (by positivity) (by positivity)
      radMomEvenPoly radMomEvenPoly_props
  obtain ⟨C_ax3, hC_ax3, hPolyAx3⟩ :=
    exists_closedPatchJets_evalEvenSq_of_bounds (E := Cartesian) 3 5 hν4 hν5 hα0.le hα1.le
      B_ρ3 B_invh3 Ba3_lift (by positivity) (by positivity) (by positivity)
      axMomPoly axMomPoly_props
  let C_nt3_lift := C_lift3 * C_tail3
  let C_ntd3_lift := C_lift3 * C_tailD3
  let B_a1_tail := C_bil3 * Ba3_lift * C_nt3_lift
  let B_fZ_raw := C_ax3 + 2 * (C_ntd3_lift + B_a1_tail)
  let C_fR_comp := C_bil3 * C_invh3_3 * C_rm3
  let C_fR_x := C_bil3 * C_fR_comp * 3
  let C_fZ_comp := C_bil3 * C_invh3_2 * B_fZ_raw
  let C_force := 11 / 10 * (C_fR_x + C_fR_x + C_fZ_comp)
  have hC_force_nn : 0 ≤ C_force := by positivity
  refine ⟨C_force, hC_force_nn, fun {hl T z₀ δ₀} hδ0 hδ1 hp hh6 hh10 hSc => ?_⟩
  intro h₀ ht Tt Ft
  let σ₀ := sSup ((fun z => jetScale ν 10 (fun m => jet hl m z)) '' Ioo (z₀ - h₀) (z₀ + h₀))
  obtain ⟨⟨hσ0, hσ1⟩, hBounds, _hDeriv⟩ :=
    scaleProfile_iteratedDerivWithin_le hν4 hδ0.le hδ1 hp hh6 hh10 hSc rfl
  have hσ_le1 : σ₀ ≤ 1 := hσ1.trans (hδ1.trans (by norm_num))
  have hRatio_phys : ∀ z ∈ Icc (z₀ - h₀) (z₀ + h₀),
      (9 / 10 : ℝ) * h₀ ≤ hl z ∧ hl z ≤ (11 / 10 : ℝ) * h₀ := fun z hz => by
    have hh₀ : 0 < h₀ := hp z₀
    have hZeta : (z - z₀) / h₀ ∈ Icc (-1 : ℝ) 1 := ⟨by
      rw [le_div_iff₀ hh₀]; linarith [hz.1], by rw [div_le_iff₀ hh₀]; linarith [hz.2]⟩
    have hEq : hl (z₀ + h₀ * ((z - z₀) / h₀)) = hl z := by congr 1; field_simp [hh₀.ne']; ring
    have hB := hBounds ((z - z₀) / h₀) hZeta
    dsimp [ht, scaleProfile] at hB
    rw [hEq, le_div_iff₀ hh₀, div_le_iff₀ hh₀] at hB
    exact hB
  have hDecouple : (1 + |Tt|) * σ₀ ^ ν ≤ (11 / 10 : ℝ) * localJetSup hl T ν ν z₀ :=
    exists_localJet_scale_decoupling (by linarith) hδ0.le hp hh6.continuous hSc hRatio_phys rfl
  have hJh5 : ∃ Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) ht 5, HolderBudget Jh α₅ 2 :=
    exists_scaleProfile_1d_jets 5 le_rfl hν4 hα0 hα1 hδ0.le hδ1 hp hh6 hh10 hSc
  have hht_cont : Continuous ht := continuous_scaleProfile hh6.continuous z₀ h₀
  have hClosIoo : closure (Ioo (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
  have hBmul : ∀ u v : ℝ, ‖(ContinuousLinearMap.mul ℝ ℝ) u v‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v => by
    simp
  have hForce : ForceBound (unitSlab ht 1) α₅ Ft (C_force * localJetSup hl T ν ν z₀) 4 := by
    change HolderData (unitSlab ht 1) Ft 3 α₅ (C_force * localJetSup hl T ν ν z₀)
    obtain ⟨Jh3, hJh3⟩ := exists_scaleProfile_1d_jets 3 (by norm_num) hν4 hα0 hα1 hδ0.le hδ1 hp hh6 hh10 hSc
    have hGe3 : ∀ ζ ∈ closure (Ioo (-1 : ℝ) 1), (9 / 10 : ℝ) ≤ Jh3.value ζ := fun ζ hζ => by
      rw [closedPatchJets_value_eq_on_closure Jh3 hht_cont.continuousOn hζ]
      rw [hClosIoo] at hζ
      exact (hBounds ζ hζ).1
    obtain ⟨Jinv3_1d, hJinv3_1d⟩ := hInv3 (convex_Ioo (-1) 1) Jh3 hGe3 hJh3
    have hJets3Map := hJets3 hδ0.le hδ1 hp hh6 hh10 hSc
    obtain ⟨_Jnf3, Jnt3_1d, _Jct3_1d, Jntd3_1d⟩ := hNT3 hδ0.le hδ1 hp hh6 hh10 hSc
    obtain ⟨Jtail3_1d, hJtail3_1d⟩ := Jnt3_1d
    obtain ⟨JtailD3_1d, hJtailD3_1d⟩ := Jntd3_1d
    let Jp2 : ClosedPatchJets slabBox (EuclideanSpace.proj (𝕜 := ℝ) 2) 3 :=
      closedPatchJetsOfCLM isOpen_slabBox (EuclideanSpace.proj (𝕜 := ℝ) 2) 2
    have hJp2Norm : ‖(EuclideanSpace.proj (𝕜 := ℝ) 2 : Cartesian →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simpa [one_mul] using PiLp.norm_apply_le v 2
    have hJp2Bd : ∀ y ∈ closure slabBox, ‖(EuclideanSpace.proj (𝕜 := ℝ) 2 : Cartesian →L[ℝ] ℝ) y‖ ≤ 1 :=
      fun y hy => by simpa [Real.norm_eq_abs] using (closure_slabBox_subset hy).1
    have hJp2 : HolderBudget Jp2 α₅ 2 :=
      holderBudget_mono (holderBudget_closedPatchJetsOfCLM isOpen_slabBox _ 2 zero_le_one hJp2Bd)
        (by linarith)
    have hMaps2 : MapsTo (EuclideanSpace.proj (𝕜 := ℝ) 2 : Cartesian → ℝ) slabBox (Ioo (-1 : ℝ) 1) :=
      fun y hy => abs_lt.mp hy.1
    have liftToBox : ∀ {g : ℝ → ℝ} (Jg : ClosedPatchJets (Ioo (-1 : ℝ) 1) g 3) {Bg : ℝ},
        HolderBudget Jg α₅ Bg →
        ∃ J : ClosedPatchJets slabBox (fun y => g (y 2)) 3, HolderBudget J α₅ (C_lift3 * Bg) := by
      intro g Jg Bg hBg
      obtain ⟨J, hJ⟩ := hLift3 convex_slabBox hMaps2 Jp2 Jg hJp2 hBg
      exact ⟨J, hJ⟩
    obtain ⟨Jinvh, hJinvh⟩ := liftToBox Jinv3_1d hJinv3_1d
    obtain ⟨Jinvh2, hJinvh2⟩ := hInvh3_2 convex_slabBox Jinvh hJinvh
    obtain ⟨Jinvh3, hJinvh3⟩ := hInvh3_3 convex_slabBox Jinvh hJinvh
    have makeCoord : ∀ i : Fin 3, (∀ y ∈ closure slabBox, |y i| ≤ 2) →
        ∃ J : ClosedPatchJets slabBox (fun y : Cartesian => y i) 3, HolderBudget J α₅ 3 := by
      intro i hi
      let Jc := closedPatchJetsOfCLM isOpen_slabBox (EuclideanSpace.proj (𝕜 := ℝ) i) 2
      have hNorm : ‖(EuclideanSpace.proj (𝕜 := ℝ) i : Cartesian →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simpa [one_mul] using PiLp.norm_apply_le v i
      have hBd : ∀ y ∈ closure slabBox, ‖(EuclideanSpace.proj (𝕜 := ℝ) i : Cartesian →L[ℝ] ℝ) y‖ ≤ 2 :=
        fun y hy => by simpa [Real.norm_eq_abs] using hi y hy
      exact ⟨Jc, holderBudget_mono (holderBudget_closedPatchJetsOfCLM isOpen_slabBox _ 2 zero_le_two hBd)
        (by linarith)⟩
    obtain ⟨Jx0, hJx0⟩ := makeCoord 0 fun y hy => (closure_slabBox_subset hy).2.1
    obtain ⟨Jx1, hJx1⟩ := makeCoord 1 fun y hy => (closure_slabBox_subset hy).2.2
    obtain ⟨Jx0sq, hJx0sq⟩ := hMul3 convex_slabBox Jx0 Jx0 hJx0 hJx0
    obtain ⟨Jx1sq, hJx1sq⟩ := hMul3 convex_slabBox Jx1 Jx1 hJx1 hJx1
    let Jr2 := closedPatchJetsAdd Jx0sq Jx1sq
    have hJr2 : HolderBudget Jr2 α₅ B_r2 := holderBudget_closedPatchJetsAdd hJx0sq hJx1sq
    obtain ⟨Jρ, hJρ⟩ := hBil3 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul convex_slabBox
      Jr2 Jinvh2 hα0.le hα1.le hJr2 hJinvh2
    have hEqρ : EqOn (fun y => (ContinuousLinearMap.mul ℝ ℝ) (y 0 * y 0 + y 1 * y 1) ((ht (y 2))⁻¹ ^ 2))
        (ρSq ht) slabBox := fun y _ => by
      dsimp [ρSq, rSq]
      rw [div_eq_mul_inv, inv_pow, sq, sq, sq]
    let Jρ' := closedPatchJetsCongrOn Jρ hEqρ
    have hJρ' : HolderBudget Jρ' α₅ B_ρ3 := holderBudget_mono (holderBudget_congrOn hEqρ hJρ) (by ring_nf; exact le_rfl)
    let Jj1d : ∀ j, 1 ≤ j → j ≤ 6 → ClosedPatchJets (Ioo (-1 : ℝ) 1) (jet ht j) 3 :=
      fun j hj1 hjm => Classical.choose (hJets3Map j hj1 hjm)
    have hJj1d : ∀ j (hj1 : 1 ≤ j) (hjm : j ≤ 6),
        HolderBudget (Jj1d j hj1 hjm) α₅ (Ba3 * σ₀ ^ min (j : ℝ) ν) :=
      fun j hj1 hjm => Classical.choose_spec (hJets3Map j hj1 hjm)
    let Ja_box : ∀ j, 1 ≤ j → j ≤ 6 → ClosedPatchJets slabBox (fun y => jet ht j (y 2)) 3 :=
      fun j hj1 hjm => Classical.choose (liftToBox (Jj1d j hj1 hjm) (hJj1d j hj1 hjm))
    have hJa_box : ∀ j (hj1 : 1 ≤ j) (hjm : j ≤ 6),
        HolderBudget (Ja_box j hj1 hjm) α₅ (Ba3_lift * σ₀ ^ min (j : ℝ) ν) := fun j hj1 hjm =>
      holderBudget_mono (Classical.choose_spec (liftToBox (Jj1d j hj1 hjm) (hJj1d j hj1 hjm)))
        (le_of_eq (by dsimp [Ba3_lift]; ring))
    obtain ⟨Jrm, hJrm⟩ := hPolyRm3 isOpen_slabBox convex_slabBox Jρ' Jinvh Ja_box hσ0 hσ_le1
      hJρ' hJinvh hJa_box Tt
    obtain ⟨Jax, hJax⟩ := hPolyAx3 isOpen_slabBox convex_slabBox Jρ' Jinvh
      (fun j h1 h5 => Ja_box j h1 (by omega)) hσ0 hσ_le1 hJρ' hJinvh
      (fun j h1 h5 => hJa_box j h1 (by omega)) Tt
    obtain ⟨Jtail, hJtail⟩ := liftToBox Jtail3_1d hJtail3_1d
    obtain ⟨JtailD, hJtailD⟩ := liftToBox JtailD3_1d hJtailD3_1d
    have hJa1_box : HolderBudget (Ja_box 1 le_rfl (by norm_num)) α₅ Ba3_lift := by
      refine holderBudget_mono (hJa_box 1 le_rfl (by norm_num)) ?_
      have hMin : min (1 : ℝ) ν = 1 := min_eq_left (by linarith)
      rw [Nat.cast_one, hMin, Real.rpow_one]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hσ_le1 (by positivity : 0 ≤ Ba3_lift)
    obtain ⟨Ja1_tail, hJa1_tail⟩ := hBil3 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul convex_slabBox
      (Ja_box 1 le_rfl (by norm_num)) Jtail hα0.le hα1.le hJa1_box hJtail
    let negCLM : ℝ →L[ℝ] ℝ := (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let sc2CLM : ℝ →L[ℝ] ℝ := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    have hNegNorm : ‖negCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simp [negCLM, Real.norm_eq_abs]
    have hSc2Norm : ‖sc2CLM‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v => by
      simp [sc2CLM, Real.norm_eq_abs]
    let Ja1t_neg := closedPatchJetsCompCLM negCLM Ja1_tail
    have hJa1t_neg : HolderBudget Ja1t_neg α₅ (B_a1_tail * (1 + |Tt|) * σ₀ ^ ν) := by
      refine holderBudget_mono (holderBudget_closedPatchJetsCompCLM negCLM hJa1_tail) ?_
      have hB : 0 ≤ B_a1_tail := by positivity
      have h1 : ‖negCLM‖ * (C_bil3 * 1 * Ba3_lift * (C_lift3 * (C_tail3 * σ₀ ^ ν))) ≤ B_a1_tail * σ₀ ^ ν := by
        calc
          ‖negCLM‖ * (C_bil3 * 1 * Ba3_lift * (C_lift3 * (C_tail3 * σ₀ ^ ν)))
              ≤ 1 * (C_bil3 * 1 * Ba3_lift * (C_lift3 * (C_tail3 * σ₀ ^ ν))) :=
                mul_le_mul_of_nonneg_right hNegNorm (by positivity)
          _ = B_a1_tail * σ₀ ^ ν := by dsimp [B_a1_tail, C_nt3_lift]; ring
      calc
        ‖negCLM‖ * (C_bil3 * 1 * Ba3_lift * (C_lift3 * (C_tail3 * σ₀ ^ ν)))
            ≤ B_a1_tail * σ₀ ^ ν := h1
        _ = B_a1_tail * 1 * σ₀ ^ ν := by ring
        _ ≤ B_a1_tail * (1 + |Tt|) * σ₀ ^ ν :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg Tt]) hB)
            (Real.rpow_nonneg hσ0 ν)
    let Jtd_diff := closedPatchJetsAdd JtailD Ja1t_neg
    have hJtd_diff : HolderBudget Jtd_diff α₅ ((C_ntd3_lift + B_a1_tail) * (1 + |Tt|) * σ₀ ^ ν) := by
      have h1 : HolderBudget JtailD α₅ (C_ntd3_lift * (1 + |Tt|) * σ₀ ^ ν) := by
        refine holderBudget_mono hJtailD ?_
        have hNN : 0 ≤ C_ntd3_lift := by positivity
        calc
          C_lift3 * (C_tailD3 * σ₀ ^ ν) = C_ntd3_lift * 1 * σ₀ ^ ν := by dsimp [C_ntd3_lift]; ring
          _ ≤ C_ntd3_lift * (1 + |Tt|) * σ₀ ^ ν :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg Tt]) hNN)
              (Real.rpow_nonneg hσ0 ν)
      refine holderBudget_mono (holderBudget_closedPatchJetsAdd h1 hJa1t_neg) (le_of_eq (by ring))
    let JfZ_raw := closedPatchJetsAdd Jax (closedPatchJetsCompCLM sc2CLM Jtd_diff)
    have hJfZ_raw : HolderBudget JfZ_raw α₅ (B_fZ_raw * (1 + |Tt|) * σ₀ ^ ν) := by
      have h2 := holderBudget_mono (holderBudget_closedPatchJetsCompCLM sc2CLM hJtd_diff)
        (mul_le_mul_of_nonneg_right hSc2Norm (by positivity))
      refine holderBudget_mono (holderBudget_closedPatchJetsAdd hJax h2) (le_of_eq ?_)
      dsimp [B_fZ_raw]; ring
    obtain ⟨JfR_comp, hJfR_comp⟩ := hBil3 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul convex_slabBox
      Jinvh3 Jrm hα0.le hα1.le hJinvh3 hJrm
    obtain ⟨JfR0, hJfR0⟩ := hBil3 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul convex_slabBox
      JfR_comp Jx0 hα0.le hα1.le hJfR_comp hJx0
    obtain ⟨JfR1, hJfR1⟩ := hBil3 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul convex_slabBox
      JfR_comp Jx1 hα0.le hα1.le hJfR_comp hJx1
    obtain ⟨JfZ_comp, hJfZ_comp⟩ := hBil3 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul convex_slabBox
      Jinvh2 JfZ_raw hα0.le hα1.le hJinvh2 hJfZ_raw
    let smulBasis (i : Fin 3) : ℝ →L[ℝ] Cartesian :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single i (1 : ℝ))
    have hSmulNorm : ∀ i : Fin 3, ‖smulBasis i‖ ≤ 1 := fun i => by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
      simp [smulBasis, norm_smul, PiLp.norm_single]
    let Jv0 := closedPatchJetsCompCLM (smulBasis 0) JfR0
    let Jv1 := closedPatchJetsCompCLM (smulBasis 1) JfR1
    let Jv2 := closedPatchJetsCompCLM (smulBasis 2) JfZ_comp
    let Jsum := closedPatchJetsAdd (closedPatchJetsAdd Jv0 Jv1) Jv2
    have hJv0 : HolderBudget Jv0 α₅ (C_fR_x * (1 + |Tt|) * σ₀ ^ ν) :=
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM (smulBasis 0) hJfR0)
        ((mul_le_mul_of_nonneg_right (hSmulNorm 0) (by positivity)).trans (le_of_eq (by dsimp [C_fR_x, C_fR_comp]; ring)))
    have hJv1 : HolderBudget Jv1 α₅ (C_fR_x * (1 + |Tt|) * σ₀ ^ ν) :=
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM (smulBasis 1) hJfR1)
        ((mul_le_mul_of_nonneg_right (hSmulNorm 1) (by positivity)).trans (le_of_eq (by dsimp [C_fR_x, C_fR_comp]; ring)))
    have hJv2 : HolderBudget Jv2 α₅ (C_fZ_comp * (1 + |Tt|) * σ₀ ^ ν) :=
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM (smulBasis 2) hJfZ_comp)
        ((mul_le_mul_of_nonneg_right (hSmulNorm 2) (by positivity)).trans (le_of_eq (by dsimp [C_fZ_comp]; ring)))
    have hJsum : HolderBudget Jsum α₅ ((C_fR_x + C_fR_x + C_fZ_comp) * (1 + |Tt|) * σ₀ ^ ν) :=
      holderBudget_mono (holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJv0 hJv1) hJv2)
        (le_of_eq (by ring))
    let Jbox : ClosedPatchJets slabBox Ft 3 := closedPatchJetsCongrOn Jsum fun y _ => by
      have hrSq_nn : 0 ≤ ρSq ht y := div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      have hAxEv := evalEvenSq_eq_evaluate_sqrt (C5_even_parity.2.2.2.2.2.2.2.2.2.2.2.1)
        hrSq_nn (Tt * (ht (y 2))⁻¹) (fun j => jet ht j (y 2))
      dsimp only [Ft, comparisonBodyForce]
      ext i
      fin_cases i
      · simp [smulBasis, div_eq_mul_inv, Tt, ht, h₀]
      · simp [smulBasis, div_eq_mul_inv, Tt, ht, h₀]
      · simp [smulBasis, sc2CLM, negCLM]
        dsimp only [axialResidual, axMomPoly] at hAxEv ⊢
        rw [div_eq_mul_inv, ← hAxEv]
        dsimp only [Tt, ht, h₀]
        ring
    have hJbox : HolderBudget Jbox α₅ (C_force * localJetSup hl T ν ν z₀) := by
      refine holderBudget_mono (holderBudget_congrOn _ hJsum) ?_
      calc
        (C_fR_x + C_fR_x + C_fZ_comp) * (1 + |Tt|) * σ₀ ^ ν
            = (C_fR_x + C_fR_x + C_fZ_comp) * ((1 + |Tt|) * σ₀ ^ ν) := by ring
        _ ≤ (C_fR_x + C_fR_x + C_fZ_comp) * (11 / 10 * localJetSup hl T ν ν z₀) :=
            mul_le_mul_of_nonneg_left hDecouple (by positivity)
        _ = C_force * localJetSup hl T ν ν z₀ := by dsimp [C_force]; ring
    have hSub : unitSlab ht 1 ⊆ slabBox := unitSlab_subset_slabBox fun ζ hζ =>
      (hBounds ζ (Ioo_subset_Icc_self hζ)).2
    have hOpenUnit : IsOpen (unitSlab ht 1) := isOpen_unitSlab fun z _ => hht_cont.continuousAt
    exact ⟨Jbox.restrict hOpenUnit hSub, holderBudget_restrict hOpenUnit hSub hJbox⟩
  exact ⟨hJh5, hForce⟩

private theorem exists_rescaled_comparison_lat_holderData {ν α₅ : ℝ}
    (hν4 : 4 < ν) (hν5 : ν < 5) (hα0 : 0 < α₅) (hα1 : α₅ < 1) :
    ∃ C_lat ≥ 0, ∀ {hl : ℝ → ℝ} {T z₀ δ₀ : ℝ},
      0 < δ₀ → δ₀ ≤ 1 / 100 →
      (∀ z, 0 < hl z) → ContDiff ℝ 6 hl → ContDiffOn ℝ 10 hl (Icc (z₀ - hl z₀) (z₀ + hl z₀)) →
      (∀ z ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀), jetScale ν 10 (fun k => jet hl k z) ≤ δ₀) →
      let h₀ := hl z₀
      let ht := scaleProfile hl z₀ h₀
      let Tt := T / h₀
      let gt := fun y => -comparisonWallTraction ht Tt y
      HolderData lateralParameters (polarTraction ht gt) 4 α₅ (C_lat * localJetSup hl T ν ν z₀) := by
  obtain ⟨Ba4, hBa4_nn, hJets4⟩ := exists_jet_1d_budgets 4 5 (by norm_num) (by norm_num) hν4 hα0 hα1
  obtain ⟨Binv4_raw, hBinv4_raw, hInv4⟩ :=
    exists_closedPatchJets_inv (E := ℝ) 4 α₅ (9 / 10) 2 hα0.le hα1.le (by norm_num) zero_le_two
  obtain ⟨C_nf4, C_tail4, C_ctail4, _C_tailD4, hCnf4, hCt4, hCct4, _hCtd4, hNT4⟩ :=
    exists_normalTail_1d_budgets 4 (by norm_num) hν4 hν5 hα0 hα1
  obtain ⟨C_lift4, hC_lift4, hLift4⟩ :=
    exists_closedPatchJets_comp (E := Transverse) (V := ℝ) 4 α₅ 2 hα0.le hα1.le zero_le_two
  obtain ⟨C_bil4, hC_bil4, hBil4⟩ := exists_closedPatchJets_bilinear (E := ℝ) 4
  let B_ρ4 : ℝ := 1
  obtain ⟨C_rt4, hC_rt4, hPolyRt4⟩ :=
    exists_closedPatchJets_evalEvenSq_of_bounds (E := ℝ) 4 5 hν4 hν5 hα0.le hα1.le
      B_ρ4 Binv4_raw Ba4 zero_le_one hBinv4_raw hBa4_nn
      (radialTraction C5) radialTraction_C5_props
  obtain ⟨C_at4, hC_at4, hPolyAt4⟩ :=
    exists_closedPatchJets_evalEvenSq_of_bounds (E := ℝ) 4 5 hν4 hν5 hα0.le hα1.le
      B_ρ4 Binv4_raw Ba4 zero_le_one hBinv4_raw hBa4_nn
      axialTractionPoly axialTractionPoly_props
  let B_wr := C_rt4 + C_tail4 + C_bil4 * Ba4 * C_ctail4
  let B_wz := C_at4 + C_bil4 * Ba4 * C_tail4 + C_bil4 * (C_bil4 * Ba4 * Ba4) * C_ctail4
  let B_pref4 := C_bil4 * C_nf4 * Binv4_raw
  have hBwr_nn : 0 ≤ B_wr := by positivity
  have hBwz_nn : 0 ≤ B_wz := by positivity
  have hBpref4_nn : 0 ≤ B_pref4 := by positivity
  let C_lat := 11 / 10 * (C_lift4 * (C_bil4 * B_pref4 * B_wr + C_bil4 * B_pref4 * B_wz))
  have hClat_nn : 0 ≤ C_lat := mul_nonneg (by norm_num) (mul_nonneg hC_lift4
    (add_nonneg (mul_nonneg (mul_nonneg hC_bil4 hBpref4_nn) hBwr_nn)
      (mul_nonneg (mul_nonneg hC_bil4 hBpref4_nn) hBwz_nn)))
  refine ⟨C_lat, hClat_nn, fun {hl T z₀ δ₀} hδ0 hδ1 hp hh6 hh10 hSc => ?_⟩
  intro h₀ ht Tt gt
  let σ₀ := sSup ((fun z => jetScale ν 10 (fun m => jet hl m z)) '' Ioo (z₀ - h₀) (z₀ + h₀))
  obtain ⟨⟨hσ0, hσ1⟩, hBounds, _hDeriv⟩ :=
    scaleProfile_iteratedDerivWithin_le hν4 hδ0.le hδ1 hp hh6 hh10 hSc rfl
  have hσ_le1 : σ₀ ≤ 1 := hσ1.trans (hδ1.trans (by norm_num))
  have hRatio_phys : ∀ z ∈ Icc (z₀ - h₀) (z₀ + h₀),
      (9 / 10 : ℝ) * h₀ ≤ hl z ∧ hl z ≤ (11 / 10 : ℝ) * h₀ := fun z hz => by
    have hh₀ : 0 < h₀ := hp z₀
    have hZeta : (z - z₀) / h₀ ∈ Icc (-1 : ℝ) 1 := ⟨by
      rw [le_div_iff₀ hh₀]; linarith [hz.1], by rw [div_le_iff₀ hh₀]; linarith [hz.2]⟩
    have hEq : hl (z₀ + h₀ * ((z - z₀) / h₀)) = hl z := by congr 1; field_simp [hh₀.ne']; ring
    have hB := hBounds ((z - z₀) / h₀) hZeta
    dsimp [ht, scaleProfile] at hB
    rw [hEq, le_div_iff₀ hh₀, div_le_iff₀ hh₀] at hB
    exact hB
  have hDecouple : (1 + |Tt|) * σ₀ ^ ν ≤ (11 / 10 : ℝ) * localJetSup hl T ν ν z₀ :=
    exists_localJet_scale_decoupling (by linarith) hδ0.le hp hh6.continuous hSc hRatio_phys rfl
  have hht_cont : Continuous ht := continuous_scaleProfile hh6.continuous z₀ h₀
  have hht_pos : ∀ ζ, 0 < ht ζ := scaleProfile_pos hp (hp z₀)
  have hClosIoo : closure (Ioo (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
  have hBmul : ∀ u v : ℝ, ‖(ContinuousLinearMap.mul ℝ ℝ) u v‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v => by
    simp
  obtain ⟨Jh4, hJh4⟩ := exists_scaleProfile_1d_jets 4 (by norm_num) hν4 hα0 hα1 hδ0.le hδ1 hp hh6 hh10 hSc
  have hGe4 : ∀ ζ ∈ closure (Ioo (-1 : ℝ) 1), (9 / 10 : ℝ) ≤ Jh4.value ζ := fun ζ hζ => by
    rw [closedPatchJets_value_eq_on_closure Jh4 hht_cont.continuousOn hζ]
    rw [hClosIoo] at hζ
    exact (hBounds ζ hζ).1
  obtain ⟨Jinv4, hJinv4⟩ := hInv4 (convex_Ioo (-1) 1) Jh4 hGe4 hJh4
  have hJets4Map := hJets4 hδ0.le hδ1 hp hh6 hh10 hSc
  let Ja4 : ∀ j, 1 ≤ j → j ≤ 5 → ClosedPatchJets (Ioo (-1 : ℝ) 1) (jet ht j) 4 :=
    fun j hj1 hj5 => Classical.choose (hJets4Map j hj1 hj5)
  have hJa4 : ∀ j (hj1 : 1 ≤ j) (hj5 : j ≤ 5),
      HolderBudget (Ja4 j hj1 hj5) α₅ (Ba4 * σ₀ ^ min (j : ℝ) ν) :=
    fun j hj1 hj5 => Classical.choose_spec (hJets4Map j hj1 hj5)
  obtain ⟨⟨Jnf4, hJnf4⟩, ⟨Jtail4, hJtail4⟩, ⟨Jctail4, hJctail4⟩, _⟩ :=
    hNT4 hδ0.le hδ1 hp hh6 hh10 hSc
  have hConv1d : Convex ℝ (Ioo (-1 : ℝ) 1) := convex_Ioo (-1 : ℝ) 1
  have hOpen1d := isOpen_Ioo (a := (-1 : ℝ)) (b := 1)
  let J1 := closedPatchJetsConst hOpen1d (1 : ℝ) 4
  have hJ1 : HolderBudget J1 α₅ 1 := by
    simpa using holderBudget_closedPatchJetsConst hOpen1d (1 : ℝ) 4 (β := α₅)
  obtain ⟨Jrt4, hJrt4⟩ := hPolyRt4 hOpen1d hConv1d J1 Jinv4 Ja4 hσ0 hσ_le1 hJ1 hJinv4 hJa4 Tt
  obtain ⟨Jat4, hJat4⟩ := hPolyAt4 hOpen1d hConv1d J1 Jinv4 Ja4 hσ0 hσ_le1 hJ1 hJinv4 hJa4 Tt
  have hJa4_1 : HolderBudget (Ja4 1 le_rfl (by norm_num)) α₅ Ba4 := by
    refine holderBudget_mono (hJa4 1 le_rfl (by norm_num)) ?_
    have hMin : min (1 : ℝ) ν = 1 := min_eq_left (by linarith)
    rw [Nat.cast_one, hMin, Real.rpow_one]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hσ_le1 hBa4_nn
  have hJa4_2 : HolderBudget (Ja4 2 (by norm_num) (by norm_num)) α₅ Ba4 := by
    refine holderBudget_mono (hJa4 2 (by norm_num) (by norm_num)) ?_
    have hMin : min (2 : ℝ) ν = 2 := min_eq_left (by linarith)
    rw [Nat.cast_ofNat, hMin]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.rpow_le_one hσ0 hσ_le1 (by norm_num)) hBa4_nn
  obtain ⟨Ja12, hJa12⟩ := hBil4 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv1d
    (Ja4 1 le_rfl (by norm_num)) (Ja4 2 (by norm_num) (by norm_num)) hα0.le hα1.le hJa4_1 hJa4_2
  obtain ⟨Ja2ct, hJa2ct⟩ := hBil4 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv1d
    (Ja4 2 (by norm_num) (by norm_num)) Jctail4 hα0.le hα1.le hJa4_2 hJctail4
  obtain ⟨Ja1t, hJa1t⟩ := hBil4 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv1d
    (Ja4 1 le_rfl (by norm_num)) Jtail4 hα0.le hα1.le hJa4_1 hJtail4
  obtain ⟨Ja12ct, hJa12ct⟩ := hBil4 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv1d
    Ja12 Jctail4 hα0.le hα1.le hJa12 hJctail4
  let negCLM : ℝ →L[ℝ] ℝ := (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hNegNorm : ‖negCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp [negCLM, Real.norm_eq_abs]
  have hJtail4' : HolderBudget (closedPatchJetsCompCLM negCLM Jtail4) α₅ (C_tail4 * (1 + |Tt|) * σ₀ ^ ν) := by
    have h1 := holderBudget_mono (holderBudget_closedPatchJetsCompCLM negCLM hJtail4)
      (mul_le_mul_of_nonneg_right hNegNorm (mul_nonneg hCt4 (Real.rpow_nonneg hσ0 ν)))
    refine holderBudget_mono h1 ?_
    calc
      1 * (C_tail4 * σ₀ ^ ν) = C_tail4 * 1 * σ₀ ^ ν := by ring
      _ ≤ C_tail4 * (1 + |Tt|) * σ₀ ^ ν :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg Tt]) hCt4)
          (Real.rpow_nonneg hσ0 ν)
  have hJa2ct' : HolderBudget (closedPatchJetsCompCLM negCLM Ja2ct) α₅
      (C_bil4 * Ba4 * C_ctail4 * (1 + |Tt|) * σ₀ ^ ν) := by
    have hC : 0 ≤ C_bil4 * Ba4 * C_ctail4 := mul_nonneg (mul_nonneg hC_bil4 hBa4_nn) hCct4
    have h1 := holderBudget_mono (holderBudget_closedPatchJetsCompCLM negCLM hJa2ct)
      (mul_le_mul_of_nonneg_right hNegNorm (mul_nonneg hC (Real.rpow_nonneg hσ0 ν) |>.trans_eq (by ring)))
    refine holderBudget_mono h1 ?_
    calc
      1 * (C_bil4 * 1 * Ba4 * (C_ctail4 * σ₀ ^ ν))
          = (C_bil4 * Ba4 * C_ctail4) * 1 * σ₀ ^ ν := by ring
      _ ≤ (C_bil4 * Ba4 * C_ctail4) * (1 + |Tt|) * σ₀ ^ ν :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg Tt]) hC)
          (Real.rpow_nonneg hσ0 ν)
  let Jwr := closedPatchJetsAdd (closedPatchJetsAdd Jrt4 (closedPatchJetsCompCLM negCLM Jtail4))
    (closedPatchJetsCompCLM negCLM Ja2ct)
  have hJwr : HolderBudget Jwr α₅ (B_wr * (1 + |Tt|) * σ₀ ^ ν) :=
    holderBudget_mono (holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJrt4 hJtail4') hJa2ct')
      (le_of_eq (by dsimp [B_wr]; ring))
  have hJa1t' : HolderBudget Ja1t α₅ (C_bil4 * Ba4 * C_tail4 * (1 + |Tt|) * σ₀ ^ ν) := by
    refine holderBudget_mono hJa1t ?_
    have hC : 0 ≤ C_bil4 * Ba4 * C_tail4 := mul_nonneg (mul_nonneg hC_bil4 hBa4_nn) hCt4
    calc
      C_bil4 * 1 * Ba4 * (C_tail4 * σ₀ ^ ν)
          = (C_bil4 * Ba4 * C_tail4) * 1 * σ₀ ^ ν := by ring
      _ ≤ (C_bil4 * Ba4 * C_tail4) * (1 + |Tt|) * σ₀ ^ ν :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg Tt]) hC)
          (Real.rpow_nonneg hσ0 ν)
  have hJa12ct' : HolderBudget Ja12ct α₅ (C_bil4 * (C_bil4 * Ba4 * Ba4) * C_ctail4 * (1 + |Tt|) * σ₀ ^ ν) := by
    refine holderBudget_mono hJa12ct ?_
    have hC : 0 ≤ C_bil4 * (C_bil4 * Ba4 * Ba4) * C_ctail4 :=
      mul_nonneg (mul_nonneg hC_bil4 (mul_nonneg (mul_nonneg hC_bil4 hBa4_nn) hBa4_nn)) hCct4
    calc
      C_bil4 * 1 * (C_bil4 * 1 * Ba4 * Ba4) * (C_ctail4 * σ₀ ^ ν)
          = (C_bil4 * (C_bil4 * Ba4 * Ba4) * C_ctail4) * 1 * σ₀ ^ ν := by ring
      _ ≤ (C_bil4 * (C_bil4 * Ba4 * Ba4) * C_ctail4) * (1 + |Tt|) * σ₀ ^ ν :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg Tt]) hC)
          (Real.rpow_nonneg hσ0 ν)
  let Jwz := closedPatchJetsAdd (closedPatchJetsAdd Jat4 Ja1t) Ja12ct
  have hJwz : HolderBudget Jwz α₅ (B_wz * (1 + |Tt|) * σ₀ ^ ν) :=
    holderBudget_mono (holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJat4 hJa1t') hJa12ct')
      (le_of_eq (by dsimp [B_wz]; ring))
  obtain ⟨Jpref, hJpref⟩ := hBil4 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv1d
    Jnf4 Jinv4 hα0.le hα1.le hJnf4 hJinv4
  have hJpref' : HolderBudget Jpref α₅ B_pref4 := holderBudget_mono hJpref (le_of_eq (by dsimp [B_pref4]; ring))
  obtain ⟨JtrR, hJtrR⟩ := hBil4 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv1d
    Jpref Jwr hα0.le hα1.le hJpref' hJwr
  obtain ⟨JtrZ, hJtrZ⟩ := hBil4 (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hBmul hConv1d
    Jpref Jwz hα0.le hα1.le hJpref' hJwz
  let smulNegBasis (i : Fin 3) : ℝ →L[ℝ] Cartesian :=
    (-1 : ℝ) • ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single i (1 : ℝ))
  have hSnNorm : ∀ i : Fin 3, ‖smulNegBasis i‖ ≤ 1 := fun i => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
    simp [smulNegBasis, norm_smul, PiLp.norm_single]
  let JvecR := closedPatchJetsCompCLM (smulNegBasis 0) JtrR
  let JvecZ := closedPatchJetsCompCLM (smulNegBasis 2) JtrZ
  let Jprof1d := closedPatchJetsAdd JvecR JvecZ
  have hScaleNN : 0 ≤ (1 + |Tt|) * σ₀ ^ ν := mul_nonneg (add_nonneg zero_le_one (abs_nonneg Tt)) (Real.rpow_nonneg hσ0 ν)
  have hBtrR_nn : 0 ≤ C_bil4 * 1 * B_pref4 * (B_wr * (1 + |Tt|) * σ₀ ^ ν) := by
    have h1 : 0 ≤ C_bil4 * 1 * B_pref4 := mul_nonneg (mul_nonneg hC_bil4 zero_le_one) hBpref4_nn
    simpa [mul_assoc] using mul_nonneg h1 (mul_nonneg hBwr_nn hScaleNN)
  have hBtrZ_nn : 0 ≤ C_bil4 * 1 * B_pref4 * (B_wz * (1 + |Tt|) * σ₀ ^ ν) := by
    have h1 : 0 ≤ C_bil4 * 1 * B_pref4 := mul_nonneg (mul_nonneg hC_bil4 zero_le_one) hBpref4_nn
    simpa [mul_assoc] using mul_nonneg h1 (mul_nonneg hBwz_nn hScaleNN)
  have hJprof1d : HolderBudget Jprof1d α₅
      ((C_bil4 * B_pref4 * B_wr + C_bil4 * B_pref4 * B_wz) * (1 + |Tt|) * σ₀ ^ ν) := by
    have hR := holderBudget_mono (holderBudget_closedPatchJetsCompCLM (smulNegBasis 0) hJtrR)
      ((mul_le_mul_of_nonneg_right (hSnNorm 0) hBtrR_nn).trans (le_of_eq (one_mul _)))
    have hZ := holderBudget_mono (holderBudget_closedPatchJetsCompCLM (smulNegBasis 2) hJtrZ)
      ((mul_le_mul_of_nonneg_right (hSnNorm 2) hBtrZ_nn).trans (le_of_eq (one_mul _)))
    exact holderBudget_mono (holderBudget_closedPatchJetsAdd hR hZ) (le_of_eq (by ring))
  have hOpenLat : IsOpen lateralParameters := by
    change IsOpen {w : Transverse | |w 1| < 1}
    exact isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous) continuous_const
  let Jw1 : ClosedPatchJets lateralParameters (EuclideanSpace.proj (𝕜 := ℝ) 1) 4 :=
    closedPatchJetsOfCLM hOpenLat (EuclideanSpace.proj (𝕜 := ℝ) 1) 3
  have hJw1Norm : ‖(EuclideanSpace.proj (𝕜 := ℝ) 1 : Transverse →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa [one_mul] using PiLp.norm_apply_le v 1
  have hJw1Bd : ∀ w ∈ closure lateralParameters,
      ‖(EuclideanSpace.proj (𝕜 := ℝ) 1 : Transverse →L[ℝ] ℝ) w‖ ≤ 1 :=
    fun w hw => by simpa [Real.norm_eq_abs] using closure_lateralParameters_subset hw
  have hJw1 : HolderBudget Jw1 α₅ 2 :=
    holderBudget_mono (holderBudget_closedPatchJetsOfCLM hOpenLat _ 3 zero_le_one hJw1Bd)
      (by linarith [hJw1Norm])
  have hMapsLat : MapsTo (EuclideanSpace.proj (𝕜 := ℝ) 1 : Transverse → ℝ) lateralParameters (Ioo (-1 : ℝ) 1) :=
    fun _ hw => abs_lt.mp hw
  obtain ⟨Jcomp, hJcomp⟩ := hLift4 convex_lateralParameters hMapsLat Jw1 Jprof1d hJw1 hJprof1d
  let Jlat : ClosedPatchJets lateralParameters (polarTraction ht gt) 4 :=
    closedPatchJetsCongrOn Jcomp fun w _ => by
      rw [polarTraction_scaleProfile_eq hht_pos Tt w]
      ext i
      fin_cases i
      · simp [smulNegBasis, negCLM, inverseSlope, Prop01ExactNormalResidual.normalFactor, jet, iteratedDeriv_one,
          div_eq_mul_inv, wallResidual, evaluate_one_eq_evalEvenSq, Tt, ht, h₀,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
        try ring
      · simp [smulNegBasis]
      · simp [smulNegBasis, negCLM, inverseSlope, Prop01ExactNormalResidual.normalFactor, jet, iteratedDeriv_one,
          div_eq_mul_inv, wallAxialResidual, evaluate_one_eq_evalEvenSq, Tt, ht, h₀,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
        try ring
  refine ⟨Jlat, holderBudget_mono (holderBudget_congrOn _ hJcomp) ?_⟩
  have hCoeff_nn : 0 ≤ C_lift4 * (C_bil4 * B_pref4 * B_wr + C_bil4 * B_pref4 * B_wz) :=
    mul_nonneg hC_lift4 (add_nonneg (mul_nonneg (mul_nonneg hC_bil4 hBpref4_nn) hBwr_nn)
      (mul_nonneg (mul_nonneg hC_bil4 hBpref4_nn) hBwz_nn))
  calc
    C_lift4 * ((C_bil4 * B_pref4 * B_wr + C_bil4 * B_pref4 * B_wz) * (1 + |Tt|) * σ₀ ^ ν)
        = (C_lift4 * (C_bil4 * B_pref4 * B_wr + C_bil4 * B_pref4 * B_wz)) * ((1 + |Tt|) * σ₀ ^ ν) := by ring
    _ ≤ (C_lift4 * (C_bil4 * B_pref4 * B_wr + C_bil4 * B_pref4 * B_wz)) * (11 / 10 * localJetSup hl T ν ν z₀) :=
        mul_le_mul_of_nonneg_left hDecouple hCoeff_nn
    _ = C_lat * localJetSup hl T ν ν z₀ := by dsimp [C_lat]; ring

theorem exists_rescaled_comparison_holderData {ν α₅ : ℝ}
    (hν4 : 4 < ν) (hν5 : ν < 5) (hα0 : 0 < α₅) (hα1 : α₅ < 1) :
    ∃ C > 0, ∀ {hl : ℝ → ℝ} {T z₀ δ₀ : ℝ},
      0 < δ₀ → δ₀ ≤ 1 / 100 →
      (∀ z, 0 < hl z) → ContDiff ℝ 6 hl → ContDiffOn ℝ 10 hl (Icc (z₀ - hl z₀) (z₀ + hl z₀)) →
      (∀ z ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀), jetScale ν 10 (fun k => jet hl k z) ≤ δ₀) →
      let h₀ := hl z₀
      let ht := scaleProfile hl z₀ h₀
      let Tt := T / h₀
      let Ft := fun y => -comparisonBodyForce ht Tt y
      let gt := fun y => -comparisonWallTraction ht Tt y
      (∃ Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) ht 5, HolderBudget Jh α₅ 2) ∧
      ForceBound (unitSlab ht 1) α₅ Ft (C * localJetSup hl T ν ν z₀) 4 ∧
      HolderData lateralParameters (polarTraction ht gt) 4 α₅ (C * localJetSup hl T ν ν z₀) := by
  obtain ⟨C_force, hCf, hBox⟩ := exists_rescaled_comparison_box_holderData hν4 hν5 hα0 hα1
  obtain ⟨C_lat, hCl, hLat⟩ := exists_rescaled_comparison_lat_holderData hν4 hν5 hα0 hα1
  refine ⟨max C_force C_lat + 1, by positivity, fun {hl T z₀ δ₀} hδ0 hδ1 hp hh6 hh10 hSc => ?_⟩
  intro h₀ ht Tt Ft gt
  obtain ⟨hJh5, ⟨Jf, hJf⟩⟩ := hBox hδ0 hδ1 hp hh6 hh10 hSc
  obtain ⟨Jg, hJg⟩ := hLat hδ0 hδ1 hp hh6 hh10 hSc
  have hSupNN : 0 ≤ localJetSup hl T ν ν z₀ := by
    have hDecouple : (1 + |Tt|) *
        (sSup ((fun z => jetScale ν 10 (fun m => jet hl m z)) '' Ioo (z₀ - h₀) (z₀ + h₀))) ^ ν ≤
        (11 / 10 : ℝ) * localJetSup hl T ν ν z₀ := by
      have hh₀ : 0 < h₀ := hp z₀
      have hRatio_phys : ∀ z ∈ Icc (z₀ - h₀) (z₀ + h₀),
          (9 / 10 : ℝ) * h₀ ≤ hl z ∧ hl z ≤ (11 / 10 : ℝ) * h₀ := fun z hz => by
        have hZeta : (z - z₀) / h₀ ∈ Icc (-1 : ℝ) 1 := ⟨by
          rw [le_div_iff₀ hh₀]; linarith [hz.1], by rw [div_le_iff₀ hh₀]; linarith [hz.2]⟩
        obtain ⟨_, hBounds, _⟩ := scaleProfile_iteratedDerivWithin_le hν4 hδ0.le hδ1 hp hh6 hh10 hSc rfl
        have hEq : hl (z₀ + h₀ * ((z - z₀) / h₀)) = hl z := by congr 1; field_simp [hh₀.ne']; ring
        have hB := hBounds ((z - z₀) / h₀) hZeta
        dsimp [scaleProfile] at hB
        rw [hEq, le_div_iff₀ hh₀, div_le_iff₀ hh₀] at hB
        exact hB
      exact exists_localJet_scale_decoupling (by linarith) hδ0.le hp hh6.continuous hSc hRatio_phys rfl
    have hNonneg : 0 ≤ (1 + |Tt|) *
        (sSup ((fun z => jetScale ν 10 (fun m => jet hl m z)) '' Ioo (z₀ - h₀) (z₀ + h₀))) ^ ν := by
      obtain ⟨⟨hσ0, _⟩, _, _⟩ := scaleProfile_iteratedDerivWithin_le hν4 hδ0.le hδ1 hp hh6 hh10 hSc rfl
      exact mul_nonneg (add_nonneg zero_le_one (abs_nonneg _)) (Real.rpow_nonneg hσ0 _)
    linarith
  refine ⟨hJh5, ⟨Jf, holderBudget_mono hJf ?_⟩, ⟨Jg, holderBudget_mono hJg ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (by linarith [le_max_left C_force C_lat]) hSupNN
  · exact mul_le_mul_of_nonneg_right (by linarith [le_max_right C_force C_lat]) hSupNN

end PatchHolderData

end

end DropFormation.Manuscript.S05.Prop01ComparisonResiduals
