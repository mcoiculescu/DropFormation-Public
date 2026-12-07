import DropFormation.Manuscript.AppC.Lemma04CommutatorHolder
import DropFormation.Manuscript.S05.WindowTerminalDerivative
import DropFormation.Manuscript.S06.Prop01HolderCalculus
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Fixed cutoff bounds in the moving-window equation

The spatial cutoff is the same function that defines the state and its
terminal derivative. Its compact support gives a real Schwartz lift and
fixed derivative bounds. The time cutoff distinguishes windows that start
at the initial time from full backward windows.
-/

namespace DropFormation.Manuscript.S05.WindowCutoffWeights

open Filter Set
open scoped BigOperators ContDiff SchwartzMap Topology
open AppC.Lemma04CommutatorExtension (norm_sub_le_holder_of_bound_and_lipschitz)
open AppC.Lemma06Cutoff (contDiff_windowCutoff windowCutoff_mem_Icc)
open S06.Prop01HolderCalculus (HolderBound)
open WindowTerminalDerivative (spatialCutoff spatialCutoff_eq_one spatialCutoff_eq_zero)

theorem contDiff_spatialCutoff : ContDiff ℝ ∞ spatialCutoff := contDiff_windowCutoff (8 / 3)

theorem spatialCutoff_mem_Icc (x : ℝ) : spatialCutoff x ∈ Icc (0 : ℝ) 1 :=
  windowCutoff_mem_Icc (8 / 3) x

theorem spatialCutoff_tsupport_subset : tsupport spatialCutoff ⊆ Icc (-2 : ℝ) 2 := by
  change closure (Function.support spatialCutoff) ⊆ Icc (-2 : ℝ) 2
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hOutside
  have hRadius : 2 ≤ |x| := le_of_not_ge (fun h => hOutside (abs_le.mp h))
  exact (Function.mem_support.mp hx) (spatialCutoff_eq_zero hRadius)

theorem spatialCutoff_hasCompactSupport : HasCompactSupport spatialCutoff :=
  isCompact_Icc.of_isClosed_subset isClosed_closure spatialCutoff_tsupport_subset

/-- The real Schwartz cutoff used in the cylinder commutator. -/
noncomputable def spatialCutoffSchwartz : 𝓢(ℝ, ℝ) :=
  spatialCutoff_hasCompactSupport.toSchwartzMap contDiff_spatialCutoff

@[simp]
theorem spatialCutoffSchwartz_coe : (spatialCutoffSchwartz : ℝ → ℝ) = spatialCutoff := rfl

/-- One fixed bound for the cutoff derivatives through order three. -/
noncomputable def spatialCutoffJetBound : ℝ :=
  1 + ∑ j ∈ Finset.range 4, SchwartzMap.seminorm ℝ 0 j spatialCutoffSchwartz

private theorem spatialCutoff_jet_le_seminorm (j : ℕ) (x : ℝ) :
    |iteratedDeriv j spatialCutoff x| ≤ SchwartzMap.seminorm ℝ 0 j spatialCutoffSchwartz := by
  simpa only [pow_zero, one_mul, Real.norm_eq_abs, spatialCutoffSchwartz_coe] using
    SchwartzMap.le_seminorm' ℝ 0 j spatialCutoffSchwartz x

private theorem spatialCutoff_seminorm_nonneg (j : ℕ) :
    0 ≤ SchwartzMap.seminorm ℝ 0 j spatialCutoffSchwartz :=
  (abs_nonneg _).trans (spatialCutoff_jet_le_seminorm j 0)

theorem one_le_spatialCutoffJetBound : 1 ≤ spatialCutoffJetBound :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => spatialCutoff_seminorm_nonneg j)

theorem abs_iteratedDeriv_spatialCutoff_le {j : ℕ} (hj : j ≤ 3) (x : ℝ) :
    |iteratedDeriv j spatialCutoff x| ≤ spatialCutoffJetBound := by
  have hMem : j ∈ Finset.range 4 := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (spatialCutoff_jet_le_seminorm j x).trans <|
    (Finset.single_le_sum (fun i _ => spatialCutoff_seminorm_nonneg i) hMem).trans
      (le_add_of_nonneg_left zero_le_one)

theorem abs_deriv_spatialCutoff_le (x : ℝ) : |deriv spatialCutoff x| ≤ spatialCutoffJetBound := by
  simpa only [iteratedDeriv_one] using abs_iteratedDeriv_spatialCutoff_le (j := 1) (by decide) x

/-- The spatial cutoff is bounded in the global Hölder norm, uniformly
over the exponents of the moving-window estimates. -/
theorem spatialCutoff_holderBound {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    HolderBound univ σ (2 * spatialCutoffJetBound) (2 * spatialCutoffJetBound) spatialCutoff := by
  have hC : 0 ≤ spatialCutoffJetBound := zero_le_one.trans one_le_spatialCutoffJetBound
  have hC₂ : 0 ≤ 2 * spatialCutoffJetBound := mul_nonneg (by norm_num) hC
  have hDouble : spatialCutoffJetBound ≤ 2 * spatialCutoffJetBound := by linarith only [hC]
  have hLip (x y : ℝ) : |spatialCutoff x - spatialCutoff y| ≤ spatialCutoffJetBound * |x - y| := by
    have hd : Differentiable ℝ spatialCutoff := contDiff_spatialCutoff.differentiable (by simp)
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ)) (f := spatialCutoff)
        (fun z _ => hd z) (fun z _ => by simpa only [Real.norm_eq_abs] using abs_deriv_spatialCutoff_le z)
        convex_univ (mem_univ y) (mem_univ x)
  have hSup (x : ℝ) : |spatialCutoff x| ≤ spatialCutoffJetBound := by
    simpa only [iteratedDeriv_zero] using abs_iteratedDeriv_spatialCutoff_le (j := 0) (by decide) x
  refine ⟨hC₂, hC₂, fun x _ => (hSup x).trans hDouble, ?_⟩
  intro x _ y _
  have hSupComplex (z : ℝ) : ‖(spatialCutoff z : ℂ)‖ ≤ spatialCutoffJetBound := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hSup z
  have hLipComplex (a b : ℝ) :
      ‖(spatialCutoff a : ℂ) - (spatialCutoff b : ℂ)‖ ≤ spatialCutoffJetBound * |a - b| := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hLip a b
  have hH := norm_sub_le_holder_of_bound_and_lipschitz hσ₀.le hσ₁.le hC hSupComplex hLipComplex y x
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, max_eq_right hDouble] using hH

/-- The time cutoff is constant on a window that starts at the initial
time. On a full backward window it switches on near the final time. -/
noncomputable def timeCutoff (t₀ h₀ s : ℝ) : ℝ :=
  if t₀ < h₀ then 1 else spatialCutoff (4 * s)

theorem timeCutoff_eq_one_early {t₀ h₀ : ℝ} (hEarly : t₀ < h₀) :
    timeCutoff t₀ h₀ = fun _ => 1 := by
  funext s
  simp [timeCutoff, hEarly]

theorem timeCutoff_eq_scaled_late {t₀ h₀ : ℝ} (hLate : h₀ ≤ t₀) :
    timeCutoff t₀ h₀ = fun s => spatialCutoff (4 * s) := by
  funext s
  simp [timeCutoff, not_lt_of_ge hLate]

theorem contDiff_timeCutoff (t₀ h₀ : ℝ) : ContDiff ℝ ∞ (timeCutoff t₀ h₀) := by
  by_cases hEarly : t₀ < h₀
  · rw [timeCutoff_eq_one_early hEarly]
    exact contDiff_const
  · rw [timeCutoff_eq_scaled_late (le_of_not_gt hEarly)]
    exact contDiff_spatialCutoff.comp (contDiff_const.mul contDiff_id)

theorem abs_timeCutoff_le_one (t₀ h₀ s : ℝ) : |timeCutoff t₀ h₀ s| ≤ 1 := by
  by_cases hEarly : t₀ < h₀
  · rw [timeCutoff_eq_one_early hEarly, abs_one]
  · rw [timeCutoff_eq_scaled_late (le_of_not_gt hEarly),
      abs_of_nonneg (spatialCutoff_mem_Icc (4 * s)).1]
    exact (spatialCutoff_mem_Icc (4 * s)).2

theorem deriv_timeCutoff_early {t₀ h₀ : ℝ} (hEarly : t₀ < h₀) (s : ℝ) :
    deriv (timeCutoff t₀ h₀) s = 0 := by rw [timeCutoff_eq_one_early hEarly, deriv_const]

theorem deriv_timeCutoff_late {t₀ h₀ : ℝ} (hLate : h₀ ≤ t₀) (s : ℝ) :
    deriv (timeCutoff t₀ h₀) s = 4 * deriv spatialCutoff (4 * s) := by
  rw [timeCutoff_eq_scaled_late hLate]
  have hφ : ContDiff ℝ (1 : ℕ) spatialCutoff := contDiff_windowCutoff (8 / 3)
  simpa only [iteratedDeriv_one, pow_one] using congrFun (iteratedDeriv_comp_const_mul hφ (4 : ℝ)) s

theorem abs_deriv_timeCutoff_le (t₀ h₀ s : ℝ) :
    |deriv (timeCutoff t₀ h₀) s| ≤ 4 * spatialCutoffJetBound := by
  by_cases hEarly : t₀ < h₀
  · rw [deriv_timeCutoff_early hEarly, abs_zero]
    exact mul_nonneg (by norm_num) (zero_le_one.trans one_le_spatialCutoffJetBound)
  · rw [deriv_timeCutoff_late (le_of_not_gt hEarly), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left (abs_deriv_spatialCutoff_le (4 * s)) (by norm_num)

theorem timeCutoff_eq_one_near_zero {t₀ h₀ s : ℝ} (hs : |s| ≤ 1 / 3) :
    timeCutoff t₀ h₀ s = 1 := by
  by_cases hEarly : t₀ < h₀
  · rw [timeCutoff_eq_one_early hEarly]
  · rw [timeCutoff_eq_scaled_late (le_of_not_gt hEarly)]
    apply spatialCutoff_eq_one
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith only [hs]

theorem timeCutoff_eq_zero_near_initial_late {t₀ h₀ s : ℝ} (hLate : h₀ ≤ t₀)
    (hs : 1 / 2 ≤ |s|) : timeCutoff t₀ h₀ s = 0 := by
  rw [timeCutoff_eq_scaled_late hLate]
  apply spatialCutoff_eq_zero
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  linarith only [hs]

theorem timeCutoff_eventuallyEq_one (t₀ h₀ : ℝ) :
    timeCutoff t₀ h₀ =ᶠ[𝓝 (0 : ℝ)] (fun _ => 1) := by
  have hNear : {s : ℝ | |s| < 1 / 3} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 3)
  refine Filter.mem_of_superset hNear fun s hs => ?_
  have hs' : |s| < 1 / 3 := hs
  exact timeCutoff_eq_one_near_zero hs'.le

theorem timeCutoff_eventuallyEq_zero_late {t₀ h₀ : ℝ} (hLate : h₀ ≤ t₀) :
    timeCutoff t₀ h₀ =ᶠ[𝓝 (-1 : ℝ)] (fun _ => 0) := by
  have hNear : {s : ℝ | 1 / 2 < |s|} ∈ 𝓝 (-1 : ℝ) :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds (by norm_num : (1 / 2 : ℝ) < |(-1 : ℝ)|)
  refine Filter.mem_of_superset hNear fun s hs => ?_
  have hs' : 1 / 2 < |s| := hs
  exact timeCutoff_eq_zero_near_initial_late hLate hs'.le

@[simp]
theorem timeCutoff_at_zero (t₀ h₀ : ℝ) : timeCutoff t₀ h₀ 0 = 1 :=
  timeCutoff_eq_one_near_zero (by norm_num)

theorem timeCutoff_at_neg_one_late {t₀ h₀ : ℝ} (hLate : h₀ ≤ t₀) :
    timeCutoff t₀ h₀ (-1) = 0 := timeCutoff_eq_zero_near_initial_late hLate (by norm_num)

end DropFormation.Manuscript.S05.WindowCutoffWeights
