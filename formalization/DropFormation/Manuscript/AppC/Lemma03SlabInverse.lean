import DropFormation.Manuscript.AppA.Lemma01DivergenceInverse
import DropFormation.Manuscript.AppA.Lemma01H1Bound
import DropFormation.Manuscript.AppB.ScreenedPressureSlab

/-!
# Uniform mean-zero divergence lifts on the physical slabs

The closed A.1 lift has zero trace on the entire slab. Its axial support
gives the full Sobolev bound by the slab Poincaré inequality.
-/

namespace DropFormation.Manuscript.AppC.Lemma03SlabInverse

open MeasureTheory Metric Set
open AppA.Lemma01DivergenceInverse AppA.Lemma01MeanZeroInverse AppA.Lemma01LiftExtension
open AppA.Lemma01LpRestriction (restrictionLp)
open AppA.Lemma01ZeroTraceGraph
open AppA.Lemma01Poincare (cartesian_slab_poincare)
open AppA.Lemma01H1Bound (norm_axialDerivative_sq_le)
open AppB.ScreenedPressureSlab

theorem norm_zeroTrace_value_le_gradient {U : Set Cartesian} {a b : ℝ} (hab : a ≤ b)
    (hSlab : U ⊆ {x : Cartesian | x 2 ∈ Icc a b}) (w : zeroTraceGraph U) :
    ‖(w : SobolevJet).fst‖ ≤ (b - a) * ‖(w : SobolevJet).snd‖ := by
  let S := {u : SobolevJet | ‖u.fst‖ ≤ (b - a) * ‖u.snd‖}
  have hClosed : IsClosed S := isClosed_le (WithLp.fstL 2 ℝ _ _).continuous.norm
    (continuous_const.mul (WithLp.sndL 2 ℝ _ _).continuous.norm)
  have hRange : (LinearMap.range (testJetLinear U) : Set SobolevJet) ⊆ S := by
    rintro _ ⟨u, rfl⟩
    let v : Cartesian → Cartesian := u
    let hu := u.property.1
    let huK := u.property.2.1
    let W := testJet v hu huK
    have hGrad := testJet_snd_norm_sq v hu huK
    have hFull := testJet_norm_sq v hu huK
    have hV₂ := memLp_testField hu huK
    have hG₂ := memLp_testGradient hu huK
    have hIntV := (memLp_two_iff_integrable_sq_norm hV₂.aestronglyMeasurable).mp hV₂
    have hIntG := (memLp_two_iff_integrable_sq_norm hG₂.aestronglyMeasurable).mp hG₂
    change ‖W‖ ^ 2 = _ at hFull
    rw [WithLp.prod_norm_sq_eq_of_L2, hGrad, integral_add hIntV hIntG] at hFull
    have hValue : ‖W.fst‖ ^ 2 = ∫ y : Cartesian, ‖v y‖ ^ 2 := add_right_cancel hFull
    have hWill : tsupport v ⊆ {x : Cartesian | x 2 ∈ Icc a b} := u.property.2.2.trans hSlab
    have hP := cartesian_slab_poincare hu huK hab hWill
    let d (x : Cartesian) := fderiv ℝ v x (EuclideanSpace.single 2 1)
    have hD : Continuous d := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hd₂ : MemLp d 2 volume := hD.memLp_of_hasCompactSupport (huK.fderiv_apply ℝ _)
    have hIntD := (memLp_two_iff_integrable_sq_norm hd₂.aestronglyMeasurable).mp hd₂
    have hDNorm : (∫ x, ‖d x‖ ^ 2) ≤ ∫ x, ‖gradientEntries v x‖ ^ 2 :=
      integral_mono hIntD hIntG (norm_axialDerivative_sq_le v)
    change ‖W.fst‖ ≤ (b - a) * ‖W.snd‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg _))).mp
    rw [mul_pow, hValue, hGrad]
    exact hP.trans (mul_le_mul_of_nonneg_left hDNorm (sq_nonneg _))
  exact closure_minimal hRange hClosed w.property

theorem exists_uniform_meanZeroSlabLift :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {h : ℝ → ℝ}, ContDiff ℝ 1 h →
      (∀ z ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2), 9 / 10 ≤ h z ∧ h z ≤ 11 / 10 ∧ |deriv h z| ≤ 1 / 40) →
      let U := unitSlab h (1 / 2)
      ∃ hUb : Bornology.IsBounded U, ∃ B : meanZeroL2 U hUb →L[ℝ] zeroTraceGraph U,
        (∀ q, restrictionLp U (divergenceClass U (B q)) = (q : Lp ℝ 2 (volume.restrict U))) ∧
        ∀ q, ‖(B q : SobolevJet).fst‖ + ‖(B q : SobolevJet).snd‖ ≤ K * ‖q‖ := by
  obtain ⟨C, hC, hLift⟩ := exists_meanZeroDivergenceLift
  refine ⟨2 * Real.sqrt (C * 16 ^ 5), by positivity, ?_⟩
  intro h hh hBounds
  let U := unitSlab h (1 / 2)
  have hOpen : IsOpen U := isOpen_unitSlab fun _ _ => hh.continuous.continuousAt
  have hUb : Bornology.IsBounded U := isBounded_unitSlab (by norm_num) fun z hz => (hBounds z hz).2.1
  have hQuarter : closedBall (0 : Cartesian) (1 / 4) ⊆ U :=
    closedBall_subset_unitSlab (by norm_num) fun z hz => (hBounds z hz).1
  have hNE : U.Nonempty := ⟨0, hQuarter (mem_closedBall_self (by norm_num))⟩
  obtain ⟨B, _, hDiv, hGrad⟩ := hLift hOpen hUb hNE 0 (show (0 : ℝ) < 1 / 4 by norm_num)
    (fun x hx => starConvex_unitSlab_of_deriv (by norm_num) (by norm_num)
      (fun z hz => (hBounds z hz).1) (fun z _ => hh.differentiable_one z)
      (fun z hz => (hBounds z hz).2.2) (ball_subset_closedBall hx))
  have hR₂ : U ⊆ closedBall (0 : Cartesian) 2 := by
    intro x hx
    have hz : |x 2| ≤ (1 / 2 : ℝ) := hx.1.le
    have hr : ‖transversePart x‖ ≤ (11 / 10 : ℝ) := hx.2.le.trans (hBounds _ (abs_lt.mp hx.1)).2.1
    have hEq : ‖x‖ ^ 2 = ‖transversePart x‖ ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_three, Fin.sum_univ_two, transversePart]
    have hr₂ := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 11 / 10)).mpr hr
    have hz₂ := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hz
    rw [sq_abs] at hz₂
    rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 2), hEq]
    linarith only [hr₂, hz₂]
  have hRatio : diam U / (1 / 4 : ℝ) ≤ 16 := by
    have hDiam := diam_le_of_subset_closedBall (by norm_num : (0 : ℝ) ≤ 2) hR₂
    rw [div_le_iff₀ (by norm_num)]
    norm_num at hDiam ⊢
    exact hDiam
  have hK : Real.sqrt (C * (diam U / (1 / 4 : ℝ)) ^ 5) ≤ Real.sqrt (C * 16 ^ 5) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg diam_nonneg (by norm_num)) hRatio 5) hC)
  refine ⟨hUb, B, hDiv, ?_⟩
  intro q
  have hF := norm_zeroTrace_value_le_gradient (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)
    (fun _ hx => abs_le.mp (show _ ≤ (1 / 2 : ℝ) from hx.1.le)) (B q)
  norm_num at hF
  have hA : ‖(B q : SobolevJet).snd‖ ≤ Real.sqrt (C * 16 ^ 5) * ‖q‖ :=
    (hGrad q).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  linarith only [hF, hA]

end DropFormation.Manuscript.AppC.Lemma03SlabInverse
