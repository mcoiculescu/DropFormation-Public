import DropFormation.Manuscript.AppD.Lemma02LineProducts
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow

/-!
# The reciprocal radius in the fixed-force closure

Inverting the multiplication operator of a small perturbation and applying
it to the constant one produces the reciprocal radius in the velocity space.
-/

namespace DropFormation.Manuscript.AppD.Lemma02LineReciprocal

open Filter Metric Set Lemma02LineProducts
open scoped BigOperators ContDiff Topology

noncomputable section

private def velocityOne (α : ℝ) : LineHolderProfile 1 α :=
  LineHolderProfile.ofBounds (f := fun _ => 1) (B := fun _ => 1) (H := 0)
    contDiff_const le_rfl (fun j _ _ => by rw [iteratedDeriv_const]; split <;> norm_num)
    (fun _ _ => by norm_num [iteratedDeriv_const])

@[simp] private theorem velocityOne_onReal (α x : ℝ) : (velocityOne α).onReal x = 1 := rfl

/-- The radius multiplies velocities through a continuous linear endomorphism. -/
private def radiusOperator {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (w : LineHolderProfile 2 α) :
    LineHolderProfile 1 α →L[ℝ] LineHolderProfile 1 α :=
  1 + mulVelocityCLM hα₀ hα₁ w

private theorem isUnit_radiusOperator {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineHolderProfile 2 α} (hw : ‖w‖ < 1 / 48) :
    IsUnit (radiusOperator hα₀ hα₁ w) := by
  have hb : ‖mulVelocityCLM hα₀ hα₁ w‖ ≤ 48 * ‖w‖ :=
    ((mulVelocityCLM hα₀ hα₁).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (norm_mulVelocityCLM_le hα₀ hα₁) (norm_nonneg _))
  have hLt : ‖-mulVelocityCLM hα₀ hα₁ w‖ < 1 := by
    rw [norm_neg]
    linarith only [hb, hw]
  simpa only [radiusOperator, sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hLt

private theorem radius_value_pos {α : ℝ} {w : LineHolderProfile 2 α}
    (hw : ‖w‖ < 1 / 48) (x : ℝ) : 0 < 1 + w.onReal x := by
  have hW := (le_abs_self (-w.onReal x)).trans (by simpa only [abs_neg] using w.abs_apply_le x)
  linarith only [hw, hW]

private theorem inverseRadius_onReal {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineHolderProfile 2 α} (hw : ‖w‖ < 1 / 48) (u : LineHolderProfile 1 α) (x : ℝ) :
    (Ring.inverse (radiusOperator hα₀ hα₁ w) u).onReal x = (1 + w.onReal x)⁻¹ * u.onReal x := by
  let a := radiusOperator hα₀ hα₁ w
  let v := Ring.inverse a u
  have hInv := Ring.mul_inverse_cancel a (isUnit_radiusOperator hα₀ hα₁ hw)
  have hApply := congrArg (fun T : LineHolderProfile 1 α →L[ℝ] LineHolderProfile 1 α => T u) hInv
  change a v = u at hApply
  have hEval := congrArg (fun z : LineHolderProfile 1 α => z.onReal x) hApply
  have hMul : (1 + w.onReal x) * v.onReal x = u.onReal x := by
    simpa only [a, radiusOperator, add_apply, one_apply_eq_self,
      LineHolderProfile.add_onReal, Pi.add_apply, mulVelocityCLM_onReal, add_mul, one_mul] using hEval
  change v.onReal x = _
  rw [← div_eq_inv_mul]
  exact (eq_div_iff (radius_value_pos hw x).ne').mpr ((mul_comm _ _).trans hMul)

/-- The reciprocal of (1+w), represented in (C^{1+α}) on the line. -/
def reciprocalVelocity {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (w : LineHolderProfile 2 α) :
    LineHolderProfile 1 α :=
  Ring.inverse (radiusOperator hα₀ hα₁ w) (velocityOne α)

theorem reciprocalVelocity_onReal {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineHolderProfile 2 α} (hw : ‖w‖ < 1 / 48) (x : ℝ) :
    (reciprocalVelocity hα₀ hα₁ w).onReal x = (1 + w.onReal x)⁻¹ := by
  simpa only [reciprocalVelocity, velocityOne_onReal, mul_one] using
    inverseRadius_onReal hα₀ hα₁ hw (velocityOne α) x

theorem analyticAt_reciprocalVelocity {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineHolderProfile 2 α} (hw : ‖w‖ < 1 / 48) :
    AnalyticAt ℝ (reciprocalVelocity hα₀ hα₁) w := by
  have hUnit := isUnit_radiusOperator hα₀ hα₁ hw
  have hInverse : AnalyticAt ℝ Ring.inverse (radiusOperator hα₀ hα₁ w) := by
    simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜 := ℝ) hUnit.unit)
  have hRadius : AnalyticAt ℝ (radiusOperator hα₀ hα₁) w :=
    analyticAt_const.add ((mulVelocityCLM hα₀ hα₁).analyticAt w)
  let ev := ContinuousLinearMap.apply ℝ (LineHolderProfile 1 α) (velocityOne α)
  exact (ev.analyticAt _).comp (hInverse.comp hRadius)

/-- The reciprocal part of the closure is analytic for supported perturbations. -/
theorem analyticAt_supportedReciprocal {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineSupportedHolderProfile 2 α (M + 1)} (hw : ‖w‖ < 1 / 48) :
    AnalyticAt ℝ (fun v : LineSupportedHolderProfile 2 α (M + 1) =>
      reciprocalVelocity hα₀ hα₁ v.val) w := by
  let coe := (lineSupportedHolderSubmodule 2 α (M + 1)).subtypeL
  exact (analyticAt_reciprocalVelocity hα₀ hα₁ (w := w.val) hw).comp (coe.analyticAt w)

private theorem reciprocalVelocity_eventuallyEq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineHolderProfile 2 α} (hw : ‖w‖ < 1 / 48) (x : ℝ) :
    (fun z : LineHolderProfile 2 α => (reciprocalVelocity hα₀ hα₁ z).onReal x) =ᶠ[𝓝 w]
      (fun z => (1 + z.onReal x)⁻¹) := by
  have hNbhd : ball (0 : LineHolderProfile 2 α) (1 / 48) ∈ 𝓝 w :=
    isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_zero_right] using hw)
  filter_upwards [hNbhd] with z hz
  exact reciprocalVelocity_onReal hα₀ hα₁ (by simpa only [mem_ball, dist_zero_right] using hz) x

/-- The derivative of the reciprocal term has the exact scalar multiplier. -/
theorem fderiv_reciprocalVelocity_onReal {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineHolderProfile 2 α} (hw : ‖w‖ < 1 / 48) (v : LineHolderProfile 2 α) (x : ℝ) :
    (fderiv ℝ (reciprocalVelocity hα₀ hα₁) w v).onReal x =
      -v.onReal x / (1 + w.onReal x) ^ (2 : ℕ) := by
  let ev : LineHolderProfile 2 α →L[ℝ] ℝ := LineHolderProfile.eval x
  let evOut : LineHolderProfile 1 α →L[ℝ] ℝ := LineHolderProfile.eval x
  have hNe := (radius_value_pos hw x).ne'
  have hEq := reciprocalVelocity_eventuallyEq hα₀ hα₁ hw x
  have hScalar := (hasFDerivAt_inv hNe).comp w (ev.hasFDerivAt.const_add 1)
  have hOut := evOut.hasFDerivAt.comp w
    ((analyticAt_reciprocalVelocity hα₀ hα₁ hw).differentiableAt.hasFDerivAt)
  have hMaps := hOut.fderiv.symm.trans (hScalar.congr_of_eventuallyEq hEq).fderiv
  have hPoint := DFunLike.congr_fun hMaps v
  change (fderiv ℝ (reciprocalVelocity hα₀ hα₁) w v).onReal x = _ at hPoint
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, ev, LineHolderProfile.eval_apply] at hPoint
  rw [hPoint]
  ring

/-- Each reciprocal shape derivative is a scalar coefficient times the
product of the directions at the evaluation point. -/
theorem iteratedFDeriv_reciprocalVelocity_onReal {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineHolderProfile 2 α} (hw : ‖w‖ < 1 / 48) (n : ℕ)
    (v : Fin n → LineHolderProfile 2 α) (x : ℝ) :
    (iteratedFDeriv ℝ n (reciprocalVelocity hα₀ hα₁) w v).onReal x =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) * (1 + w.onReal x) ^ (-1 - (n : ℤ)) *
        ∏ i, (v i).onReal x := by
  let ev : LineHolderProfile 2 α →L[ℝ] ℝ := LineHolderProfile.eval x
  let evOut : LineHolderProfile 1 α →L[ℝ] ℝ := LineHolderProfile.eval x
  let g : ℝ → ℝ := fun z => (1 + z)⁻¹
  let s : Set ℝ := {z | 1 + z ≠ 0}
  have hs : IsOpen s := isOpen_ne_fun (continuous_const.add continuous_id) continuous_const
  have hReg : ContDiffOn ℝ n g s := by
    intro z hz
    have hAffine : AnalyticAt ℝ (fun y : ℝ => 1 + y) z := analyticAt_const.add analyticAt_id
    have hg : AnalyticAt ℝ g z := hAffine.inv (show (1 : ℝ) + z ≠ 0 from hz)
    exact hg.contDiffAt.contDiffWithinAt
  have hmem : ev w ∈ s := (radius_value_pos hw x).ne'
  have hsm : IsOpen (ev ⁻¹' s) := hs.preimage ev.continuous
  have hChain := ev.iteratedFDerivWithin_comp_right hReg hs.uniqueDiffOn hsm.uniqueDiffOn (x := w) hmem
    (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hsm hmem, iteratedFDerivWithin_of_isOpen _ hs hmem] at hChain
  have hEval : iteratedFDeriv ℝ n (evOut ∘ reciprocalVelocity hα₀ hα₁) w =
      evOut.compContinuousMultilinearMap (iteratedFDeriv ℝ n (reciprocalVelocity hα₀ hα₁) w) :=
    evOut.iteratedFDeriv_comp_left
      ((analyticAt_reciprocalVelocity hα₀ hα₁ hw).contDiffAt : ContDiffAt ℝ n _ w) le_rfl
  have hAgree : (evOut ∘ reciprocalVelocity hα₀ hα₁) =ᶠ[𝓝 w] g ∘ ev :=
    reciprocalVelocity_eventuallyEq hα₀ hα₁ hw x
  calc
    _ = iteratedFDeriv ℝ n (evOut ∘ reciprocalVelocity hα₀ hα₁) w v :=
      (DFunLike.congr_fun hEval v).symm
    _ = iteratedFDeriv ℝ n (g ∘ ev) w v := by rw [(hAgree.iteratedFDeriv ℝ n).eq_of_nhds]
    _ = iteratedFDeriv ℝ n g (ev w) (fun i => ev (v i)) := DFunLike.congr_fun hChain v
    _ = _ := by
      change iteratedFDeriv ℝ n (fun z : ℝ => (1 + z)⁻¹) (ev w) (fun i => ev (v i)) = _
      rw [iteratedFDeriv_comp_add_left (f := fun a : ℝ => a⁻¹) n 1 (ev w)]
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
      have hInv : iteratedDeriv n (fun a : ℝ => a⁻¹) (1 + ev w) =
          (-1 : ℝ) ^ n * (n.factorial : ℝ) * (1 + ev w) ^ (-1 - (n : ℤ)) := by
        simpa only [iteratedDerivWithin_univ, one_div] using
          (iteratedDerivWithin_one_div (𝕜 := ℝ) n isOpen_univ) (mem_univ (1 + ev w))
      rw [hInv]
      simp only [smul_eq_mul, ev, LineHolderProfile.eval_apply]
      ring

/-- Restricting the perturbations and their directions to the window
preserves each derivative of the reciprocal. -/
theorem iteratedFDeriv_supportedReciprocal {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineSupportedHolderProfile 2 α (M + 1)} (hw : ‖w‖ < 1 / 48) (n : ℕ) :
    iteratedFDeriv ℝ n (fun z : LineSupportedHolderProfile 2 α (M + 1) =>
      reciprocalVelocity hα₀ hα₁ z.val) w =
    (iteratedFDeriv ℝ n (reciprocalVelocity hα₀ hα₁) w.val).compContinuousLinearMap
      (fun _ : Fin n => (lineSupportedHolderSubmodule 2 α (M + 1)).subtypeL) := by
  let R := reciprocalVelocity hα₀ hα₁
  let incl := (lineSupportedHolderSubmodule 2 α (M + 1)).subtypeL
  let s := ball (0 : LineHolderProfile 2 α) (1 / 48)
  have hs : IsOpen s := isOpen_ball
  have hsPre : IsOpen (incl ⁻¹' s) := hs.preimage incl.continuous
  have hmem : incl w ∈ s := by
    rw [mem_ball, dist_zero_right]
    change ‖w.val‖ < 1 / 48
    rwa [LineSupportedHolderProfile.norm_val]
  have hSmooth : ContDiffOn ℝ n R s := by
    intro z hz
    have hz' : ‖z‖ < 1 / 48 := by simpa only [s, mem_ball, dist_zero_right] using hz
    exact (analyticAt_reciprocalVelocity hα₀ hα₁ hz').contDiffAt.contDiffWithinAt
  have hChain := incl.iteratedFDerivWithin_comp_right hSmooth hs.uniqueDiffOn hsPre.uniqueDiffOn
    (x := w) hmem (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hsPre hmem, iteratedFDerivWithin_of_isOpen _ hs hmem] at hChain
  exact hChain

theorem iteratedFDeriv_supportedReciprocal_onReal {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineSupportedHolderProfile 2 α (M + 1)} (hw : ‖w‖ < 1 / 48) (n : ℕ)
    (v : Fin n → LineSupportedHolderProfile 2 α (M + 1)) (x : ℝ) :
    (iteratedFDeriv ℝ n (fun z : LineSupportedHolderProfile 2 α (M + 1) =>
      reciprocalVelocity hα₀ hα₁ z.val) w v).onReal x =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) * (1 + w.onReal x) ^ (-1 - (n : ℤ)) *
        ∏ i, (v i).onReal x := by
  rw [iteratedFDeriv_supportedReciprocal hα₀ hα₁ hw]
  exact iteratedFDeriv_reciprocalVelocity_onReal hα₀ hα₁ (w := w.val) hw n
    (fun i => (v i).val) x

private theorem norm_inverseRadiusOperator_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineHolderProfile 2 α} (hw : ‖w‖ ≤ 1 / 96) :
    ‖Ring.inverse (radiusOperator hα₀ hα₁ w)‖ ≤ 2 := by
  let T := mulVelocityCLM hα₀ hα₁ w
  let A := Ring.inverse (radiusOperator hα₀ hα₁ w)
  have hT : ‖T‖ ≤ 1 / 2 := calc
    _ ≤ 48 * ‖w‖ := ((mulVelocityCLM hα₀ hα₁).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (norm_mulVelocityCLM_le hα₀ hα₁) (norm_nonneg _))
    _ ≤ _ := by linarith only [hw]
  have hInv := Ring.mul_inverse_cancel (radiusOperator hα₀ hα₁ w)
    (isUnit_radiusOperator hα₀ hα₁ (hw.trans_lt (by norm_num)))
  change (1 + T) * A = 1 at hInv
  rw [add_mul, one_mul] at hInv
  have hId : A = 1 - T * A := eq_sub_of_add_eq hInv
  have hOne : ‖(1 : LineHolderProfile 1 α →L[ℝ] LineHolderProfile 1 α)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hNorm : ‖A‖ ≤ 1 + (1 / 2) * ‖A‖ := calc
    _ = ‖1 - T * A‖ := congrArg norm hId
    _ ≤ ‖(1 : LineHolderProfile 1 α →L[ℝ] LineHolderProfile 1 α)‖ + ‖T * A‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hOne ((norm_mul_le T A).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _)))
  change ‖A‖ ≤ 2
  linarith only [hNorm]

private theorem inverseRadius_pow_onReal {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineHolderProfile 2 α} (hw : ‖w‖ < 1 / 48) (u : LineHolderProfile 1 α) (x : ℝ) (j : ℕ) :
    ((Ring.inverse (radiusOperator hα₀ hα₁ w) ^ j) u).onReal x =
      ((1 + w.onReal x)⁻¹) ^ j * u.onReal x := by
  induction j with
  | zero => simp only [pow_zero, one_apply_eq_self, one_mul]
  | succ j ih =>
    simp only [pow_succ', mul_apply_eq_comp, inverseRadius_onReal hα₀ hα₁ hw, ih,
      mul_assoc]

private def applyDirections {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    {n : ℕ} → (Fin n → LineHolderProfile 2 α) → LineHolderProfile 1 α → LineHolderProfile 1 α
  | 0, _, u => u
  | n + 1, v, u => mulVelocityCLM hα₀ hα₁ (v 0)
      (applyDirections hα₀ hα₁ (fun i : Fin n => v i.succ) u)

private theorem applyDirections_onReal {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {n : ℕ} (v : Fin n → LineHolderProfile 2 α) (u : LineHolderProfile 1 α) (x : ℝ) :
    (applyDirections hα₀ hα₁ v u).onReal x = (∏ i, (v i).onReal x) * u.onReal x := by
  induction n with
  | zero => simp only [applyDirections, Fin.prod_univ_zero, one_mul]
  | succ n ih =>
    simp only [applyDirections, mulVelocityCLM_onReal, ih, Fin.prod_univ_succ, mul_assoc]

private theorem norm_applyDirections_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {n : ℕ} (v : Fin n → LineHolderProfile 2 α) (u : LineHolderProfile 1 α) :
    ‖applyDirections hα₀ hα₁ v u‖ ≤ (48 : ℝ) ^ n * (∏ i, ‖v i‖) * ‖u‖ := by
  induction n with
  | zero => simp only [applyDirections, pow_zero, Fin.prod_univ_zero, one_mul, le_rfl]
  | succ n ih =>
    let tail := applyDirections hα₀ hα₁ (fun i : Fin n => v i.succ) u
    have hFirst : ‖mulVelocityCLM hα₀ hα₁ (v 0)‖ ≤ 48 * ‖v 0‖ :=
      ((mulVelocityCLM hα₀ hα₁).le_opNorm (v 0)).trans
        (mul_le_mul_of_nonneg_right (norm_mulVelocityCLM_le hα₀ hα₁) (norm_nonneg _))
    change ‖mulVelocityCLM hα₀ hα₁ (v 0) tail‖ ≤ _
    calc
      _ ≤ (48 * ‖v 0‖) * ‖tail‖ := ((mulVelocityCLM hα₀ hα₁ (v 0)).le_opNorm tail).trans
        (mul_le_mul_of_nonneg_right hFirst (norm_nonneg _))
      _ ≤ (48 * ‖v 0‖) * ((48 : ℝ) ^ n * (∏ i : Fin n, ‖v i.succ‖) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (ih (fun i => v i.succ)) (by positivity)
      _ = _ := by rw [pow_succ, Fin.prod_univ_succ]; ring

/-- The reciprocal term has uniform (C^{1+α}) shape derivative bounds on
the smaller perturbation ball. -/
theorem norm_iteratedFDeriv_reciprocalVelocity_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineHolderProfile 2 α} (hw : ‖w‖ ≤ 1 / 96) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (reciprocalVelocity hα₀ hα₁) w‖ ≤
      (n.factorial : ℝ) * 48 ^ n * 2 ^ (n + 2) := by
  let A := Ring.inverse (radiusOperator hα₀ hα₁ w)
  let u := (A ^ (n + 1)) (velocityOne α)
  have hSmall : ‖w‖ < 1 / 48 := hw.trans_lt (by norm_num)
  have hOne : ‖velocityOne α‖ ≤ 2 := by
    unfold velocityOne
    exact (LineHolderProfile.norm_ofBounds_le _ _ _ _).trans_eq
      (by norm_num [Finset.sum_const, nsmul_eq_mul])
  have hPow : ‖A ^ (n + 1)‖ ≤ 2 ^ (n + 1) :=
    (norm_pow_le' A (by omega)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inverseRadiusOperator_le hα₀ hα₁ hw) _)
  have hu : ‖u‖ ≤ 2 ^ (n + 2) := calc
    _ ≤ ‖A ^ (n + 1)‖ * ‖velocityOne α‖ := (A ^ (n + 1)).le_opNorm (velocityOne α)
    _ ≤ 2 ^ (n + 1) * 2 := mul_le_mul hPow hOne (norm_nonneg _) (by positivity)
    _ = _ := (pow_succ _ _).symm
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hPoint : iteratedFDeriv ℝ n (reciprocalVelocity hα₀ hα₁) w v =
      ((-1 : ℝ) ^ n * (n.factorial : ℝ)) • applyDirections hα₀ hα₁ v u := by
    apply Subtype.ext
    funext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change (iteratedFDeriv ℝ n (reciprocalVelocity hα₀ hα₁) w v).onReal x =
      (((-1 : ℝ) ^ n * (n.factorial : ℝ)) • applyDirections hα₀ hα₁ v u).onReal x
    rw [iteratedFDeriv_reciprocalVelocity_onReal hα₀ hα₁ hSmall, LineHolderProfile.smul_onReal,
      Pi.smul_apply, smul_eq_mul, applyDirections_onReal]
    have huVal : u.onReal x = (1 + w.onReal x) ^ (-1 - (n : ℤ)) := by
      rw [show (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      simp only [u, A, inverseRadius_pow_onReal hα₀ hα₁ hSmall, velocityOne_onReal, mul_one, inv_pow]
    rw [huVal]
    ring
  rw [hPoint, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
  calc
    _ ≤ (n.factorial : ℝ) * (48 ^ n * (∏ i, ‖v i‖) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (norm_applyDirections_le hα₀ hα₁ v u) (by positivity)
    _ ≤ (n.factorial : ℝ) * (48 ^ n * (∏ i, ‖v i‖) * 2 ^ (n + 2)) := by gcongr
    _ = _ := by ring

theorem norm_iteratedFDeriv_supportedReciprocal_le {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : LineSupportedHolderProfile 2 α (M + 1)} (hw : ‖w‖ ≤ 1 / 96) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z : LineSupportedHolderProfile 2 α (M + 1) =>
      reciprocalVelocity hα₀ hα₁ z.val) w‖ ≤ (n.factorial : ℝ) * 48 ^ n * 2 ^ (n + 2) := by
  have hSmall : ‖w‖ < 1 / 48 := hw.trans_lt (by norm_num)
  rw [iteratedFDeriv_supportedReciprocal hα₀ hα₁ hSmall]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  let D := iteratedFDeriv ℝ n (reciprocalVelocity hα₀ hα₁) w.val
  change ‖D (fun i => (v i).val)‖ ≤ (n.factorial : ℝ) * 48 ^ n * 2 ^ (n + 2) * (∏ i, ‖v i‖)
  have hD : ‖D‖ ≤ (n.factorial : ℝ) * 48 ^ n * 2 ^ (n + 2) :=
    norm_iteratedFDeriv_reciprocalVelocity_le hα₀ hα₁ (w := w.val) hw n
  exact (D.le_opNorm (fun i => (v i).val)).trans
    (mul_le_mul_of_nonneg_right hD (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- A reciprocal derivative vanishes where any one of its directions vanishes. -/
theorem iteratedFDeriv_reciprocalVelocity_zero_of_direction_zero {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {w : LineHolderProfile 2 α} (hw : ‖w‖ < 1 / 48)
    {n : ℕ} (v : Fin n → LineHolderProfile 2 α) (x : ℝ) (i : Fin n) (hi : (v i).onReal x = 0) :
    (iteratedFDeriv ℝ n (reciprocalVelocity hα₀ hα₁) w v).onReal x = 0 := by
  rw [iteratedFDeriv_reciprocalVelocity_onReal hα₀ hα₁ hw,
    Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]

end

end DropFormation.Manuscript.AppD.Lemma02LineReciprocal
