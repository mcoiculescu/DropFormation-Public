import DropFormation.Manuscript.AppC.Lemma03
import DropFormation.Manuscript.AppC.Lemma04
import DropFormation.Manuscript.AppC.Prop01AnalyticOperator
import DropFormation.Manuscript.AppC.Prop01CompactPrimitive
import DropFormation.Manuscript.AppC.Prop01Realization
import DropFormation.Manuscript.AppC.Prop01RemoteComparison
import DropFormation.Manuscript.AppC.Prop01RemoteGraphVelocity
import DropFormation.Manuscript.AppC.Prop01Rescaling
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Commutator and remote localization estimates for `unitVelocityOp` (Prop C.1(b),(c))

Implements clauses (5) and (6) of `Prop01Rescaling.UnitProp01At` for the analytic
unit-cylinder velocity operator `Prop01AnalyticOperator.unitVelocityOp` composed with
the isometric window embedding `embedWindowPerturbation`:

1. `embedWindowPerturbation`: isometric inclusion
   `LineSupportedHolderProfile 2 σ M →L[ℝ] WindowPerturbation σ M`
   preserving `.onReal` on `[-M, M] ⊆ [-(M + 1), M + 1]`.
2. `unitVelocityOp_remote_bound`: remote localization estimate (clause (6) of
   `UnitProp01At`), proved via `Prop01RemoteGraphVelocity.exists_remoteGraphVelocityEstimate_of_comparison`,
   `Prop01RemoteComparison.remoteComparison_of_fixedForce`, and `Prop01Realization.unitDisturbance_realizes_fixedForce`.
3. `unitVelocityOp_commutator_bound`: commutator bound for `D𝒱(1 + w) - A_{1,e}` on
   `w ∈ C^{3+σ}` and `f ∈ C^{2+σ}` (clause (5) of `UnitProp01At`), proved via
   `Prop01CompactPrimitive`, smooth mollification, translation equivariance on `[-(M+1), M+1]`,
   and the `fderiv` cylinder-derivative input.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DropFormation.Manuscript.AppC.Prop01CommutatorAndRemote

open ContinuousLinearMap Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

open AppD.Lemma02LineProducts (oneProfile toVelocityCLM toVelocityCLM_onReal norm_toVelocityCLM_le)
open Lemma02Stress (strainDensity)
open Lemma03WindowBridge (stretchingVelocity_eq_stretchGradient)
open Lemma04AngularKernelBounds (cylinderAngularSymbol)
open Lemma04DyadicMultiplier (lineMultiplier)
open Lemma04HolderInput (realProfileLInf)
open Lemma06Kinematics (reducedGraphVelocity sectionAxialMean)
open Prop01AnalyticOperator
open Prop01CompactPrimitive
open Prop01CylinderHolder
open Prop01GraphBoundary
open Prop01GraphChange
open Prop01GraphWeakStress (stressOfWeakGradient)
open Prop01HolderRestriction (restrictLineHolder)
open Prop01LinearInverse
open Prop01LinearizedTraction (radialUnit)
open Prop01Perturbation (perturbationRadius)
open Prop01Realization
open Prop01RemoteComparison
open Prop01RemoteGraphVelocity
open Prop01RemoteShapePolynomial
open Prop01Rescaling
open WindowSetting

noncomputable section

section EmbedAndBasic

/-- Isometric embedding of `[-M, M]`-supported `C^{2,σ}` perturbations into
`WindowPerturbation σ M := LineSupportedHolderProfile 2 σ (M + 1)`. -/
def embedWindowPerturbation {σ M : ℝ} (_hσ₀ : 0 ≤ σ) (_hσ₁ : σ ≤ 1) (_hM : 0 ≤ M) :
    LineSupportedHolderProfile 2 σ M →L[ℝ] WindowPerturbation σ M :=
  LinearMap.mkContinuous
    { toFun := fun w => ⟨w.val, fun z hz => w.property z fun hMem =>
        hz ⟨by linarith only [hMem.1], by linarith only [hMem.2]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun w => by
      change ‖w.val‖ ≤ 1 * ‖w.val‖
      rw [one_mul])

@[simp]
theorem embedWindowPerturbation_val {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M)
    (w : LineSupportedHolderProfile 2 σ M) :
    (embedWindowPerturbation hσ₀ hσ₁ hM w).val = w.val := rfl

@[simp]
theorem embedWindowPerturbation_onReal {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M)
    (w : LineSupportedHolderProfile 2 σ M) :
    (embedWindowPerturbation hσ₀ hσ₁ hM w).onReal = w.onReal := rfl

@[simp]
theorem norm_embedWindowPerturbation_apply {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M)
    (w : LineSupportedHolderProfile 2 σ M) :
    ‖embedWindowPerturbation hσ₀ hσ₁ hM w‖ = ‖w‖ := rfl

theorem norm_embedWindowPerturbation_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M) :
    ‖embedWindowPerturbation (σ := σ) (M := M) hσ₀ hσ₁ hM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous embedding `LineHolderProfile 1 σ →L[ℝ] LineHolderProfile 0 σ`. -/
private def toZeroHolderCLM {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    LineHolderProfile 1 σ →L[ℝ] LineHolderProfile 0 σ :=
  LinearMap.mkContinuous
    { toFun := fun f => LineHolderProfile.ofBounds (f.contDiff.of_le (by norm_num))
        (B := fun _ => ‖f‖) (by positivity : 0 ≤ 2 * ‖f‖)
        (fun j hj x => by
          obtain rfl : j = 0 := Nat.le_zero.mp hj
          simpa only [iteratedDeriv_zero] using f.abs_apply_le x)
        (fun x y => by
          by_cases hxy : |x - y| ≤ 1
          · have hD : Differentiable ℝ f.onReal := f.contDiff.differentiable one_ne_zero
            have hLip := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := f.onReal)
              (fun z _ => hD z) (fun z _ => by
                simpa only [Real.norm_eq_abs, iteratedDeriv_one] using
                  f.abs_iteratedDeriv_le (j := 1) le_rfl z)
              convex_univ (mem_univ y) (mem_univ x)
            have hpow : |x - y| ≤ |x - y| ^ σ := by
              by_cases h0 : x = y
              · subst h0
                rcases eq_or_lt_of_le hσ₀ with rfl | hσpos
                · simp
                · simp [Real.zero_rpow hσpos.ne']
              · have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr h0)
                simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hxy hσ₁
            calc
              |iteratedDeriv 0 f.onReal x - iteratedDeriv 0 f.onReal y|
                  = |f.onReal x - f.onReal y| := rfl
              _ ≤ ‖f‖ * |x - y| := by simpa only [Real.norm_eq_abs] using hLip
              _ ≤ ‖f‖ * |x - y| ^ σ := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
              _ ≤ (2 * ‖f‖) * |x - y| ^ σ :=
                mul_le_mul_of_nonneg_right (by linarith [norm_nonneg f])
                  (Real.rpow_nonneg (abs_nonneg _) _)
          · have hpow : 1 ≤ |x - y| ^ σ :=
              Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hσ₀
            calc
              |iteratedDeriv 0 f.onReal x - iteratedDeriv 0 f.onReal y|
                  = |f.onReal x - f.onReal y| := rfl
              _ ≤ |f.onReal x| + |f.onReal y| := abs_sub _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.abs_apply_le x) (f.abs_apply_le y)
              _ = (2 * ‖f‖) * 1 := by ring
              _ ≤ (2 * ‖f‖) * |x - y| ^ σ := mul_le_mul_of_nonneg_left hpow (by positivity))
      map_add' := fun f g => lineHolder_eq_of_onReal rfl
      map_smul' := fun r f => lineHolder_eq_of_onReal rfl }
    3
    (fun f => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (LineHolderProfile.norm_ofBounds_le _ _ _ _).trans_eq (by
        simp; ring))

@[simp]
private theorem toZeroHolderCLM_onReal {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (f : LineHolderProfile 1 σ) :
    (toZeroHolderCLM hσ₀ hσ₁ f).onReal = f.onReal := rfl

private theorem norm_toZeroHolderCLM_apply_le {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (f : LineHolderProfile 1 σ) :
    ‖toZeroHolderCLM hσ₀ hσ₁ f‖ ≤ 3 * ‖f‖ :=
  (toZeroHolderCLM hσ₀ hσ₁).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg _))

/-- Differentiating a `C^{1+σ}` profile gives a `C^{0+σ}` profile of norm at most `‖f‖`. -/
private def derivOneToZeroCLM {σ : ℝ} : LineHolderProfile 1 σ →L[ℝ] LineHolderProfile 0 σ :=
  LinearMap.mkContinuous
    { toFun := fun f => LineHolderProfile.ofBounds
        (contDiff_zero.mpr ((f.contDiff.continuous_iteratedDeriv 1 (by simp)).congr
          (congrFun iteratedDeriv_one)))
        (B := fun _ => ‖f‖) (norm_nonneg f)
        (fun j hj x => by
          obtain rfl : j = 0 := Nat.le_zero.mp hj
          simpa only [iteratedDeriv_zero, iteratedDeriv_one] using
            f.abs_iteratedDeriv_le (j := 1) le_rfl x)
        (fun x y => by
          simpa only [iteratedDeriv_zero, iteratedDeriv_one] using f.abs_topJet_sub_le x y)
      map_add' := fun f g => lineHolder_eq_of_onReal (funext fun x => by
        change deriv (fun z => f.onReal z + g.onReal z) x = deriv f.onReal x + deriv g.onReal x
        exact deriv_add (f.contDiff.differentiable one_ne_zero x)
          (g.contDiff.differentiable one_ne_zero x))
      map_smul' := fun r f => lineHolder_eq_of_onReal (funext fun x => by
        change deriv (fun z => r * f.onReal z) x = r * deriv f.onReal x
        exact deriv_const_mul r (f.contDiff.differentiable one_ne_zero x)) }
    2
    (fun f => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (LineHolderProfile.norm_ofBounds_le _ _ _ _).trans_eq (by
        simp; ring))

@[simp]
private theorem derivOneToZeroCLM_onReal {σ : ℝ} (f : LineHolderProfile 1 σ) (x : ℝ) :
    (derivOneToZeroCLM f).onReal x = deriv f.onReal x := by
  change deriv f.onReal x = deriv f.onReal x
  rfl

private theorem norm_derivOneToZeroCLM_apply_le {σ : ℝ} (f : LineHolderProfile 1 σ) :
    ‖derivOneToZeroCLM f‖ ≤ 2 * ‖f‖ :=
  derivOneToZeroCLM.le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg _))

/-- Helper: `‖u‖_{0+σ}` from uniform `|u x| ≤ B` and `|u x - u y| ≤ H * |x - y|^σ`. -/
private theorem lineHolder0_norm_le_of_bounds {σ B H : ℝ} (hH : 0 ≤ H)
    (u : LineHolderProfile 0 σ)
    (hB : ∀ x, |u.onReal x| ≤ B) (hInc : ∀ x y, |u.onReal x - u.onReal y| ≤ H * |x - y| ^ σ) :
    ‖u‖ ≤ B + H := by
  have heq : u = LineHolderProfile.ofBounds u.contDiff (B := fun _ => B) hH
      (fun j hj x => by obtain rfl : j = 0 := Nat.le_zero.mp hj; simpa only [iteratedDeriv_zero] using hB x)
      (fun x y => by simpa only [iteratedDeriv_zero] using hInc x y) := lineHolder_eq_of_onReal rfl
  rw [heq]
  exact (LineHolderProfile.norm_ofBounds_le _ _ _ _).trans_eq (by simp)

end EmbedAndBasic

section SolOpNormAndZero

private lemma radialUnit_zero_apply (i : Fin 3) :
    radialUnit 0 i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [radialUnit]

private lemma wallLoad_unit_one_eq_zero (e θ z : ℝ) :
    wallLoad 1 e (fun _ => (1 : ℝ)) θ z = 0 := by
  have hκ : graphCurvature (fun _ => (1 : ℝ)) z = 1 := by
    simp [graphCurvature, normalFactor]
  have hN : normalFactor (fun _ => (1 : ℝ)) z = 1 := by simp [normalFactor]
  have hWn : wallNormal (fun _ => (1 : ℝ)) θ z = radialUnit θ := by
    ext i
    fin_cases i <;> simp [wallNormal, normalFactor, radialUnit]
  have hSt : stretchStress 1 e (radialUnit θ) = -radialUnit θ := by
    ext i
    fin_cases i <;> simp [stretchStress, axialProjection_apply, axialVector, radialUnit]
  rw [wallLoad, hN, mul_one, div_one, hκ, hWn, hSt]
  simp

private lemma inverseDifferential_unit_one (x : Cartesian) :
    inverseDifferential 1 (fun _ => (1 : ℝ)) x = ContinuousLinearMap.id ℝ Cartesian := by
  apply ContinuousLinearMap.ext
  intro v
  ext i
  fin_cases i <;> simp [inverseDifferential]

private lemma stressOfWeakGradient_unit_one (A : Cartesian → Cartesian →L[ℝ] Cartesian)
    (q : Cartesian → ℝ) (x : Cartesian) :
    stressOfWeakGradient 1 (fun _ => (1 : ℝ)) A q x = stress 1 (q x) (A x) := by
  simp only [stressOfWeakGradient, div_one, one_pow, one_smul,
    inverseDifferential_unit_one, ContinuousLinearMap.comp_id, ContinuousLinearMap.adjoint_id]

private lemma cylinderHolder_eq_zero_of_eq_zero_on_tube {σ : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : CylinderHolder σ E)
    (hZero : ∀ x ∈ cylinderTube, f.toCartesian x = 0) : f = 0 := by
  apply CylinderHolder.ext
  intro xc
  change f xc = 0
  have hLim : ∀ ε > 0, ‖f xc‖ < ε := fun ε hε => by
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (f.continuous_toFun.continuousAt (x := xc)) ε hε
    have hCl : xc.1 ∈ closure cylinderTube := xc.2
    obtain ⟨y, hyTube, hyDist⟩ := Metric.mem_closure_iff.mp hCl δ hδpos
    have hyCl : y ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hyTube
    have hfy : f ⟨y, hyCl⟩ = 0 := by
      have h1 := hZero y hyTube
      rw [f.toCartesian_apply_mem hyCl] at h1
      exact h1
    have hdist : dist (⟨y, hyCl⟩ : ↥cylinderClosure) xc < δ := by
      simpa only [Subtype.dist_eq, dist_comm] using hyDist
    have hfx := hδ hdist
    change dist (f ⟨y, hyCl⟩) (f xc) < ε at hfx
    rw [hfy, dist_zero_left] at hfx
    exact hfx
  by_contra hne
  have hpos : 0 < ‖f xc‖ := norm_pos_iff.mpr hne
  exact (hLim _ hpos).false

/-- At `w = 0`, `solOp` vanishes identically. -/
private theorem solOp_zero_eq {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (e : ℝ) :
    solOp hσ₀ hσ₁ (by linarith) L e 0 = 0 := by
  have h0ball : (0 : WindowPerturbation σ M) ∈
      Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) :=
    Metric.mem_ball_self (mul_pos (rOpConst_pos L.C) (Real.rpow_pos_of_pos (by linarith) _))
  obtain ⟨hDiv, hStr, hWall, _⟩ := solOp_realization_data hσ₀ hσ₁ hM L (1 + 3 * e) h0ball
  have he : backgroundStrain 1 (1 + 3 * e) = e := by
    dsimp [backgroundStrain]; ring
  rw [he] at hDiv hStr hWall
  set y := solOp hσ₀ hσ₁ (by linarith) L e 0
  have hOneFn : (fun z : ℝ => 1 + (0 : WindowPerturbation σ M).onReal z) = fun _ => 1 := by
    ext z; change 1 + (0 : LineHolderProfile 2 σ).onReal z = 1; simp
  rw [hOneFn] at hDiv hStr hWall
  have hy1 : y.toProd.1 = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    refine cylinderHolder_eq_zero_of_eq_zero_on_tube (y.toProd.1 : CylinderHolder σ (Cartesian →L[ℝ] Cartesian))
      fun x hx => ?_
    have hxc := hStr x (subset_cylinderClosure_of_mem_tube hx)
    rw [stressOfWeakGradient_unit_one] at hxc
    exact add_eq_left.mp hxc
  have hy21 : y.toProd.2.1 = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    refine cylinderHolder_eq_zero_of_eq_zero_on_tube (y.toProd.2.1 : CylinderHolder σ ℝ) fun x hx => ?_
    have hd1 := hDiv x hx
    rw [inverseDifferential_unit_one, ContinuousLinearMap.comp_id] at hd1
    have hd2 := L.grad_div y.toProd x hx
    rw [hd1] at hd2
    exact hd2.symm
  have hWall0 : ∀ z, cylinderWallVector y.toProd.2.2.1.onReal y.toProd.2.2.2.val.onReal
      (wallParam unitCylH 0 z) = 0 := fun z =>
    (hWall 0 z).trans (wallLoad_unit_one_eq_zero e 0 z)
  have hy221 : y.toProd.2.2.1 = 0 := by
    apply Subtype.ext; apply lineHolder_eq_of_onReal; funext z
    have h0 := congrArg (fun v : Cartesian => v 0) (hWall0 z)
    rw [cylinderWallVector_wallParam] at h0
    change y.toProd.2.2.1.onReal z = 0
    simpa [radialUnit, axialVector] using h0
  have hy222 : y.toProd.2.2.2 = 0 := by
    apply Subtype.ext; apply Subtype.ext; apply lineHolder_eq_of_onReal; funext z
    have h2 := congrArg (fun v : Cartesian => v 2) (hWall0 z)
    rw [cylinderWallVector_wallParam] at h2
    change y.toProd.2.2.2.val.onReal z = 0
    simpa [radialUnit, axialVector] using h2
  apply O2Data.ext
  exact Prod.ext hy1 (Prod.ext hy21 (Prod.ext hy221 hy222))

private theorem unitVelocityOp_zero_eq {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ) :
    unitVelocityOp hσ₀ hσ₁ (by linarith) L T 0 =
      -((backgroundStrain 1 T / 2) • toVelocityCLM hσ₀ hσ₁ (oneProfile σ)) := by
  dsimp only [unitVelocityOp]
  rw [solOp_zero_eq hσ₀ hσ₁ hM L (backgroundStrain 1 T)]
  simp only [map_zero, sub_zero, zero_sub, add_zero]

private theorem norm_unitVelocityOp_zero_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ) :
    ‖unitVelocityOp hσ₀ hσ₁ (by linarith) L T 0‖ ≤
      ((1 + |T|) / 3) * (6 * ‖oneProfile σ‖) := by
  rw [unitVelocityOp_zero_eq hσ₀ hσ₁ hM L T, norm_neg, norm_smul, Real.norm_eq_abs]
  have he : |backgroundStrain 1 T / 2| ≤ (1 + |T|) / 3 := by
    rw [backgroundStrain, one_pow, mul_one, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri : |T - 1| ≤ |T| + 1 := (abs_sub_le T 0 1).trans (by simp)
    linarith [abs_nonneg T]
  have hOp : ‖toVelocityCLM hσ₀ hσ₁ (oneProfile σ)‖ ≤ 6 * ‖oneProfile σ‖ :=
    ((toVelocityCLM hσ₀ hσ₁).le_opNorm (oneProfile σ)).trans
      (mul_le_mul_of_nonneg_right (norm_toVelocityCLM_le hσ₀ hσ₁) (norm_nonneg _))
  exact mul_le_mul he hOp (norm_nonneg _) (by positivity)

private lemma rpow_neg_three_halves_le_one {M : ℝ} (hM : 1 ≤ M) :
    (1 + M) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
  rw [Real.rpow_neg (by linarith)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))

private lemma lineHolder_abs_sub_le_two_mul {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {g : ℝ → ℝ} {B : ℝ} (hg : ContDiff ℝ 1 g) (hB : 0 ≤ B)
    (h0 : ∀ x, |g x| ≤ B) (h1 : ∀ x, |deriv g x| ≤ B) (x y : ℝ) :
    |g x - g y| ≤ (2 * B) * |x - y| ^ σ := by
  by_cases hxy : |x - y| ≤ 1
  · have hLip := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := g)
      (fun z _ => hg.differentiable one_ne_zero z)
      (fun z _ => by simpa only [Real.norm_eq_abs] using h1 z)
      convex_univ (mem_univ y) (mem_univ x)
    by_cases h0eq : x = y
    · subst h0eq; simp; positivity
    · have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr h0eq)
      have hpow : |x - y| ≤ |x - y| ^ σ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hxy hσ₁
      calc
        |g x - g y| ≤ B * |x - y| := by simpa only [Real.norm_eq_abs] using hLip
        _ ≤ B * |x - y| ^ σ := mul_le_mul_of_nonneg_left hpow hB
        _ ≤ (2 * B) * |x - y| ^ σ :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
  · have hpow : 1 ≤ |x - y| ^ σ := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hσ₀
    calc
      |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      _ ≤ B + B := add_le_add (h0 x) (h0 y)
      _ = (2 * B) * 1 := by ring
      _ ≤ (2 * B) * |x - y| ^ σ := mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem norm_unitVelocityOp_apply_le {σ M : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hB₁ : ∀ w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M),
      ‖iteratedFDeriv ℝ 1 (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) w‖ ≤
        C₁ * (1 + |T|) * (max 1 L.C) ^ 2 * (1 + M) ^ (3 : ℝ))
    {w : WindowPerturbation σ M}
    (hw : ‖w‖ < perturbationRadius (rOpConst L.C) M) :
    ‖unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T w‖ ≤
      (2 * ‖oneProfile σ‖ + C₁) * (1 + |T|) * (max 1 L.C) ^ 2 * (1 + M) ^ (3 : ℝ) := by
  let V := unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T
  have hAnalytic := (unitVelocityOp_analytic_and_bound hσ₀ hσ₁ hM L T).1
  have hMVT : ‖V w - V 0‖ ≤
      (C₁ * (1 + |T|) * (max 1 L.C) ^ 2 * (1 + M) ^ (3 : ℝ)) * ‖w - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (s := Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M))
      (fun u hu => (hAnalytic u hu).differentiableAt)
      (fun u hu => by
        have hb := hB₁ u hu
        rwa [norm_iteratedFDeriv_one] at hb)
      (convex_ball 0 _)
      (Metric.mem_ball_self (mul_pos (rOpConst_pos L.C) (Real.rpow_pos_of_pos (by linarith) _)))
      (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw))
  have hV0 := norm_unitVelocityOp_zero_le hσ₀.le hσ₁.le hM L T
  have h1L : (1 : ℝ) ≤ (max 1 L.C) ^ 2 := one_le_pow₀ (le_max_left 1 L.C)
  have h1M3 : (1 : ℝ) ≤ (1 + M) ^ (3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hw1 : ‖w - 0‖ ≤ 1 := by
    rw [sub_zero]
    exact (hw.trans (perturbationRadius_rOpConst_le_lt L.C M hM)).le.trans (by norm_num)
  have hTri : ‖V w‖ ≤ ‖V 0‖ + ‖V w - V 0‖ := by
    have := norm_add_le (V 0) (V w - V 0)
    simpa only [add_sub_cancel] using this
  have h0_le : ((1 + |T|) / 3) * (6 * ‖oneProfile σ‖) ≤
      (2 * ‖oneProfile σ‖) * (1 + |T|) * (max 1 L.C) ^ 2 * (1 + M) ^ (3 : ℝ) := by
    have hEq0 : ((1 + |T|) / 3) * (6 * ‖oneProfile σ‖) = (2 * ‖oneProfile σ‖) * (1 + |T|) := by ring
    rw [hEq0]
    have h12 : (1 : ℝ) ≤ (max 1 L.C) ^ 2 * (1 + M) ^ (3 : ℝ) := one_le_mul_of_one_le_of_one_le h1L h1M3
    calc
      (2 * ‖oneProfile σ‖) * (1 + |T|)
          = (2 * ‖oneProfile σ‖) * (1 + |T|) * 1 := (mul_one _).symm
      _ ≤ (2 * ‖oneProfile σ‖) * (1 + |T|) * ((max 1 L.C) ^ 2 * (1 + M) ^ (3 : ℝ)) :=
            mul_le_mul_of_nonneg_left h12 (by positivity)
      _ = _ := by ring
  calc
    ‖V w‖ ≤ ((1 + |T|) / 3) * (6 * ‖oneProfile σ‖) +
          (C₁ * (1 + |T|) * (max 1 L.C) ^ 2 * (1 + M) ^ (3 : ℝ)) * 1 :=
        hTri.trans (add_le_add hV0 (hMVT.trans (mul_le_mul_of_nonneg_left hw1 (by positivity))))
    _ ≤ (2 * ‖oneProfile σ‖) * (1 + |T|) * (max 1 L.C) ^ 2 * (1 + M) ^ (3 : ℝ) +
          C₁ * (1 + |T|) * (max 1 L.C) ^ 2 * (1 + M) ^ (3 : ℝ) := by linarith
    _ = (2 * ‖oneProfile σ‖ + C₁) * (1 + |T|) * (max 1 L.C) ^ 2 * (1 + M) ^ (3 : ℝ) := by ring

end SolOpNormAndZero

section RemoteEstimate

/-- Radius constant sufficient for rescaling `WindowPerturbation σ M` to
`WindowPerturbation σ (2 * M + 1)` across `R ∈ [1/2, 2]` while keeping `‖w‖ ≤ 1 / 56`. -/
def remoteRadiusConst (C_L : ℝ) : ℝ :=
  min (rOpConst C_L / 160) (1 / (40 * 56))

theorem remoteRadiusConst_pos (C_L : ℝ) : 0 < remoteRadiusConst C_L :=
  lt_min (div_pos (rOpConst_pos C_L) (by norm_num)) (by norm_num)

theorem remoteRadiusConst_le_rOpConst (C_L : ℝ) : remoteRadiusConst C_L ≤ rOpConst C_L :=
  (min_le_left _ _).trans (div_le_self (rOpConst_pos C_L).le (by norm_num))

theorem remoteRadiusConst_le_56 (C_L : ℝ) : remoteRadiusConst C_L ≤ 1 / 56 :=
  (min_le_right _ _).trans (by norm_num)

private def embedDoubleWindow {σ M : ℝ} :
    LineSupportedHolderProfile 2 σ (2 * (M + 1)) →L[ℝ] WindowPerturbation σ (2 * M + 1) :=
  LinearMap.mkContinuous
    { toFun := fun w => ⟨w.val, fun z hz => w.property z fun hMem =>
        hz ⟨by linarith only [hMem.1], by linarith only [hMem.2]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun w => by change ‖w.val‖ ≤ 1 * ‖w.val‖; rw [one_mul])

@[simp]
private theorem embedDoubleWindow_onReal {σ M : ℝ}
    (w : LineSupportedHolderProfile 2 σ (2 * (M + 1))) (z : ℝ) :
    (embedDoubleWindow w).onReal z = w.onReal z := rfl

private lemma norm_embedDoubleWindow_le {σ M : ℝ} :
    ‖(embedDoubleWindow : LineSupportedHolderProfile 2 σ (2 * (M + 1)) →L[ℝ]
      WindowPerturbation σ (2 * M + 1))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma norm_perturbation_lt_rOpConst_and_56 {σ c₀ C_L M : ℝ}
    (hc₀_le : c₀ ≤ remoteRadiusConst C_L) (hM : 1 ≤ M)
    {w : WindowPerturbation σ M} (hw : ‖w‖ < perturbationRadius c₀ M) :
    ‖w‖ < perturbationRadius (rOpConst C_L) M ∧ ‖w‖ ≤ 1 / 56 := by
  refine ⟨hw.trans_le ?_, ?_⟩
  · rw [perturbationRadius, perturbationRadius]
    exact mul_le_mul_of_nonneg_right (hc₀_le.trans (remoteRadiusConst_le_rOpConst C_L))
      (Real.rpow_nonneg (by linarith) _)
  · refine hw.le.trans ?_
    rw [perturbationRadius]
    calc
      c₀ * (1 + M) ^ (-(3 / 2 : ℝ))
          ≤ (1 / 56 : ℝ) * 1 := mul_le_mul (hc₀_le.trans (remoteRadiusConst_le_56 C_L))
              (rpow_neg_three_halves_le_one hM) (Real.rpow_nonneg (by linarith) _) (by norm_num)
      _ = 1 / 56 := mul_one _

private lemma scale_perturbationRadius_lt {σ c₀ C_L M R : ℝ}
    (hc₀_le : c₀ ≤ remoteRadiusConst C_L) (hM : 1 ≤ M) (hR : R ∈ Icc (1 / 2 : ℝ) 2)
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) {w : WindowPerturbation σ M}
    (hw : ‖w‖ < perturbationRadius c₀ M) :
    let w₁ := embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le hR w)
    ‖w₁‖ < perturbationRadius (rOpConst C_L) (2 * M + 1) ∧ ‖w₁‖ ≤ 1 / 56 := by
  intro w₁
  have h1 : ‖w₁‖ ≤ 40 * ‖w‖ := norm_scalePerturbationCLM_apply_le hσ₀.le hσ₁.le hR w
  have h1M : 0 < 1 + M := by linarith
  have h4pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc
      (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have h2rpow : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) h4pow
  have hDouble : (1 + (2 * M + 1)) ^ (-(3 / 2 : ℝ)) =
      (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + M) ^ (-(3 / 2 : ℝ)) := by
    rw [show 1 + (2 * M + 1) = 2 * (1 + M) by ring, Real.mul_rpow (by norm_num) h1M.le]
  have hC1 : 40 * c₀ ≤ (1 / 4 : ℝ) * rOpConst C_L := by
    have := hc₀_le.trans (min_le_left _ _)
    linarith
  have hC2 : 40 * c₀ ≤ 1 / 56 := by
    have := hc₀_le.trans (min_le_right _ _)
    linarith
  constructor
  · rw [perturbationRadius, hDouble]
    calc
      ‖w₁‖ ≤ 40 * ‖w‖ := h1
      _ < 40 * perturbationRadius c₀ M := by gcongr
      _ = (40 * c₀) * (1 + M) ^ (-(3 / 2 : ℝ)) := by rw [perturbationRadius]; ring
      _ ≤ ((1 / 4 : ℝ) * rOpConst C_L) * (1 + M) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ ≤ ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * rOpConst C_L) * (1 + M) ^ (-(3 / 2 : ℝ)) := by
            gcongr; exact (rOpConst_pos C_L).le
      _ = rOpConst C_L * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + M) ^ (-(3 / 2 : ℝ))) := by ring
  · have hMpow := rpow_neg_three_halves_le_one hM
    calc
      ‖w₁‖ ≤ 40 * ‖w‖ := h1
      _ ≤ 40 * perturbationRadius c₀ M := by gcongr
      _ = (40 * c₀) * (1 + M) ^ (-(3 / 2 : ℝ)) := by rw [perturbationRadius]; ring
      _ ≤ (1 / 56 : ℝ) * 1 := mul_le_mul hC2 hMpow (Real.rpow_nonneg h1M.le _) (by norm_num)
      _ = 1 / 56 := mul_one _

private lemma iteratedFDeriv_eq_of_eqOn_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x c : E} {r : ℝ}
    (hEq : Set.EqOn f g (Metric.ball c r)) (hx : x ∈ Metric.ball c r) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  rw [← iteratedFDerivWithin_of_isOpen n Metric.isOpen_ball hx,
    iteratedFDerivWithin_congr hEq hx,
    iteratedFDerivWithin_of_isOpen n Metric.isOpen_ball hx]

private lemma stretchGradient_smul_eq {R T : ℝ} (hR : R ≠ 0) (y : Cartesian) :
    stretchGradient ((T - R) / (3 * R ^ 2)) (R • y) =
      stretchGradient ((T / R - 1) / (3 * 1 ^ 2)) y := by
  ext i
  rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  simp only [stretchGradient, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    axialProjection_apply, axialVector, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp <;> field_simp [hR]

private noncomputable def rescaledGraphVelocityFamily {σ c₀ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {C_L : ℝ} (hc₀_le : c₀ ≤ remoteRadiusConst C_L)
    (L_fam : ∀ {M : ℝ}, 1 ≤ M → { L : LinearCylinderInverse σ M // L.C = C_L }) :
    GraphVelocityFamily σ c₀ where
  disturbance M R T w x :=
    if h : 1 ≤ M ∧ R ∈ Icc (1 / 2 : ℝ) 2 then
      if _hR1 : R = 1 then
        unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1]) (L_fam h.1).1 T w x
      else
        let w₁ := embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le h.2 w)
        unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1])
          (L_fam (by linarith only [h.1] : 1 ≤ 2 * M + 1)).1 (T / R) w₁ (R⁻¹ • x)
    else
      -(stretchGradient ((T - R) / (3 * R ^ 2)) x)
  velocity M R T w :=
    if h : 1 ≤ M ∧ R ∈ Icc (1 / 2 : ℝ) 2 then
      if _hR1 : R = 1 then
        unitVelocityOp hσ₀.le hσ₁.le (by linarith only [h.1]) (L_fam h.1).1 T w
      else
        let w₁ := embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le h.2 w)
        unscaleVelocityCLM hσ₀.le hσ₁.le h.2
          (unitVelocityOp hσ₀.le hσ₁.le (by linarith only [h.1])
            (L_fam (by linarith only [h.1] : 1 ≤ 2 * M + 1)).1 (T / R) w₁)
    else 0
  velocity_onReal M R T w hw := by
    by_cases h : 1 ≤ M ∧ R ∈ Icc (1 / 2 : ℝ) 2
    · by_cases hR1 : R = 1
      · subst hR1
        have h1mem : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
        have hT1 : 1 ≤ M ∧ (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := ⟨h.1, h1mem⟩
        have hD1 : (fun x =>
            if h : 1 ≤ M ∧ (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 then
              if _hR1 : (1 : ℝ) = 1 then
                unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1]) (L_fam h.1).1 T w x
              else
                let w₁ := embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le h.2 w)
                unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1])
                  (L_fam (by linarith only [h.1] : 1 ≤ 2 * M + 1)).1 (T / 1) w₁ ((1 : ℝ)⁻¹ • x)
            else -(stretchGradient ((T - 1) / (3 * 1 ^ 2)) x)) =
            unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1]) (L_fam h.1).1 T w := by
          funext x
          split_ifs <;> first | rfl | (exfalso; exact ‹¬ (1 : ℝ) = 1› rfl)
        have hV1 : (if h : 1 ≤ M ∧ (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 then
            if _hR1 : (1 : ℝ) = 1 then
              unitVelocityOp hσ₀.le hσ₁.le (by linarith only [h.1]) (L_fam h.1).1 T w
            else
              let w₁ := embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le h.2 w)
              unscaleVelocityCLM hσ₀.le hσ₁.le h.2
                (unitVelocityOp hσ₀.le hσ₁.le (by linarith only [h.1])
                  (L_fam (by linarith only [h.1] : 1 ≤ 2 * M + 1)).1 (T / 1) w₁)
            else 0) =
            unitVelocityOp hσ₀.le hσ₁.le (by linarith only [h.1]) (L_fam h.1).1 T w := by
          split_ifs <;> first | rfl | (exfalso; exact ‹¬ (1 : ℝ) = 1› rfl)
        rw [hD1, hV1]
        have hw1_0 := norm_perturbation_lt_rOpConst_and_56 hc₀_le h.1 hw
        have hw1 : ‖w‖ < perturbationRadius (rOpConst (L_fam h.1).1.C) M := by
          rw [(L_fam h.1).2]; exact hw1_0.1
        obtain ⟨_p, _hp, hReal⟩ := unitDisturbance_realizes_fixedForce hσ₀.le hσ₁.le h.1
          (L_fam h.1).1 T (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw1)) hw1_0.2
        exact hReal.2.2
      · have hM₂ : 1 ≤ 2 * M + 1 := by linarith only [h.1]
        set L₂ := (L_fam hM₂).1
        set w₁ := embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le h.2 w)
        have hDR : (fun x =>
            if h : 1 ≤ M ∧ R ∈ Icc (1 / 2 : ℝ) 2 then
              if _hR1 : R = 1 then
                unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1]) (L_fam h.1).1 T w x
              else
                let w₁ := embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le h.2 w)
                unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1])
                  (L_fam (by linarith only [h.1] : 1 ≤ 2 * M + 1)).1 (T / R) w₁ (R⁻¹ • x)
            else -(stretchGradient ((T - R) / (3 * R ^ 2)) x)) =
            fun x => unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1]) L₂ (T / R) w₁ (R⁻¹ • x) := by
          funext x
          split_ifs
          have hL : (L_fam (by linarith only [h.1] : 1 ≤ 2 * M + 1)).1 = L₂ :=
            congrArg Subtype.val (congrArg L_fam (Subsingleton.elim _ _))
          rw [hL]
        have hVR : (if h : 1 ≤ M ∧ R ∈ Icc (1 / 2 : ℝ) 2 then
            if _hR1 : R = 1 then
              unitVelocityOp hσ₀.le hσ₁.le (by linarith only [h.1]) (L_fam h.1).1 T w
            else
              let w₁ := embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le h.2 w)
              unscaleVelocityCLM hσ₀.le hσ₁.le h.2
                (unitVelocityOp hσ₀.le hσ₁.le (by linarith only [h.1])
                  (L_fam (by linarith only [h.1] : 1 ≤ 2 * M + 1)).1 (T / R) w₁)
            else 0) =
            unscaleVelocityCLM hσ₀.le hσ₁.le h.2
              (unitVelocityOp hσ₀.le hσ₁.le (by linarith only [h.1]) L₂ (T / R) w₁) := by
          split_ifs
          have hL : (L_fam (by linarith only [h.1] : 1 ≤ 2 * M + 1)).1 = L₂ :=
            congrArg Subtype.val (congrArg L_fam (Subsingleton.elim _ _))
          rw [hL]
        rw [hDR, hVR]
        have hw1_0 := scale_perturbationRadius_lt hc₀_le h.1 h.2 hσ₀ hσ₁ hw
        have hw1_lt : ‖w₁‖ < perturbationRadius (rOpConst L₂.C) (2 * M + 1) := by
          rw [(L_fam hM₂).2]; exact hw1_0.1
        obtain ⟨_p, _hp, hReal⟩ := unitDisturbance_realizes_fixedForce hσ₀.le hσ₁.le hM₂ L₂ (T / R)
          (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw1_lt)) hw1_0.2
        have hRpos : 0 < R := by linarith only [h.2.1]
        obtain ⟨_, hw56⟩ := norm_perturbation_lt_rOpConst_and_56 hc₀_le h.1 hw
        have hwBand : ∀ z, 0 < windowGraph R w z := fun z => by
          have habs := abs_le.mp ((w.val.abs_apply_le z).trans hw56)
          change 0 < R + w.onReal z
          change -(1 / 56 : ℝ) ≤ w.onReal z ∧ w.onReal z ≤ 1 / 56 at habs
          linarith only [h.2.1, habs.1]
        funext z
        rw [unscaleVelocityCLM_onReal]
        have hAt := congrFun hReal.2.2 (z / R)
        rw [hAt]
        dsimp only [graphVelocityAtFixedForce]
        have hScale := reducedGraphVelocity_scale hRpos
          (show Differentiable ℝ (windowGraph R w) from
            (contDiff_const.add w.val.contDiff).differentiable (by norm_num))
          hwBand
          (fun x => stretchGradient ((T - R) / (3 * R ^ 2)) x +
            unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1]) L₂ (T / R) w₁ (R⁻¹ • x))
          (z / R)
        have hWinEq : (fun t => windowGraph R w (R * t) / R) = windowGraph 1 w₁ := by
          funext t
          change (R + w.onReal (R * t)) / R = 1 + R⁻¹ * w.onReal (R * t)
          field_simp [hRpos.ne']
        have hStrEq : (fun y : Cartesian =>
            stretchGradient ((T - R) / (3 * R ^ 2)) (R • y) +
              unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1]) L₂ (T / R) w₁ (R⁻¹ • (R • y))) =
            fun y : Cartesian =>
              stretchGradient ((T / R - 1) / (3 * 1 ^ 2)) y +
                unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1]) L₂ (T / R) w₁ y := by
          funext y
          rw [inv_smul_smul₀ hRpos.ne', stretchGradient_smul_eq hRpos.ne' y]
        rw [show R * (z / R) = z from mul_div_cancel₀ _ hRpos.ne'] at hScale
        dsimp only at hScale
        rw [hWinEq, hStrEq] at hScale
        exact hScale
    · have hD0 : (fun x =>
          if h : 1 ≤ M ∧ R ∈ Icc (1 / 2 : ℝ) 2 then
            if _hR1 : R = 1 then
              unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1]) (L_fam h.1).1 T w x
            else
              let w₁ := embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le h.2 w)
              unitDisturbance hσ₀.le hσ₁.le (by linarith only [h.1])
                (L_fam (by linarith only [h.1] : 1 ≤ 2 * M + 1)).1 (T / R) w₁ (R⁻¹ • x)
          else -(stretchGradient ((T - R) / (3 * R ^ 2)) x)) =
          fun x => -(stretchGradient ((T - R) / (3 * R ^ 2)) x) := by
        funext x
        split_ifs
        rfl
      have hV0 : (if h : 1 ≤ M ∧ R ∈ Icc (1 / 2 : ℝ) 2 then
          if _hR1 : R = 1 then
            unitVelocityOp hσ₀.le hσ₁.le (by linarith only [h.1]) (L_fam h.1).1 T w
          else
            let w₁ := embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le h.2 w)
            unscaleVelocityCLM hσ₀.le hσ₁.le h.2
              (unitVelocityOp hσ₀.le hσ₁.le (by linarith only [h.1])
                (L_fam (by linarith only [h.1] : 1 ≤ 2 * M + 1)).1 (T / R) w₁)
          else 0) = 0 := by
        split_ifs
        rfl
      rw [hD0, hV0]
      funext z
      change (0 : ℝ) = reducedGraphVelocity (windowGraph R w)
        (fun x => stretchGradient ((T - R) / (3 * R ^ 2)) x +
          -(stretchGradient ((T - R) / (3 * R ^ 2)) x)) z
      have hZ : ∀ x, stretchGradient ((T - R) / (3 * R ^ 2)) x +
          -(stretchGradient ((T - R) / (3 * R ^ 2)) x) = 0 := fun x => add_neg_cancel _
      simp [reducedGraphVelocity, sectionAxialMean, Prop01RadialTrace.radialMean, hZ]

/-- **Clause (6) of `Prop01Rescaling.UnitProp01At`**: remote localization estimate in `C^σ(I_{d/2})`
for `unitVelocityOp ... L T ∘ embedWindowPerturbation` with constants depending only on
`K, σ, k, C_L, c₀`. -/
theorem unitVelocityOp_remote_bound
    (hB1 : AppB.Lemma01Statement.statement)
    {K σ : ℝ} {k : ℕ} (hK : 0 ≤ K) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {C_L c₀ : ℝ} (_hCL : 0 ≤ C_L) (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ remoteRadiusConst C_L)
    (L_fam : ∀ {M : ℝ}, 1 ≤ M → { L : LinearCylinderInverse σ M // L.C = C_L }) :
    ∃ Cstar > (0 : ℝ), ∃ pstar : ℝ, 0 ≤ pstar ∧ ∃ cstar > (0 : ℝ),
      ∀ (M : ℝ) (hM : 1 ≤ M) (T : ℝ), |T| ≤ K →
        let L := (L_fam hM).1
        let V : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ :=
          fun w => unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T
            (embedWindowPerturbation hσ₀.le hσ₁.le (by linarith) w)
        ∀ (w : LineSupportedHolderProfile 2 σ M), ‖w‖ ≤ perturbationRadius c₀ M / 4 →
          ∀ (a d : ℝ) (hd : 0 ≤ d), ∀ m : ℕ, 1 ≤ m → m ≤ k + 2 →
            ∀ f : Fin m → LineSupportedHolderProfile 2 σ M,
              (∃ i, ∀ z ∈ Icc (a - d) (a + d), (f i).onReal z = 0) →
              ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith only [hd])
                  hσ₀.le hσ₁.le ((iteratedFDeriv ℝ m V w) f)‖ ≤
                (Cstar * (1 + M) ^ pstar) * Real.exp (-cstar * d) * ∏ i, ‖f i‖ := by
  let Vfam := rescaledGraphVelocityFamily hσ₀ hσ₁ hc₀_le L_fam
  have hc₀_50 : c₀ ≤ 1 / 50 := hc₀_le.trans ((remoteRadiusConst_le_56 C_L).trans (by norm_num))
  have hFixed : ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ T : ℝ, |T| ≤ K →
      ∀ w ∈ Metric.closedBall (0 : WindowPerturbation σ M) (perturbationRadius c₀ M / 2),
        ∃ p : Cartesian → ℝ,
          IsRegularFixedForceSolution R T (windowGraph R w)
            (fun x => stretchGradient ((T - R) / (3 * R ^ 2)) x + Vfam.disturbance M R T w x) p := by
    intro M hM R hR T _hT w hw
    have hw_lt : ‖w‖ < perturbationRadius c₀ M := by
      have hle : ‖w‖ ≤ perturbationRadius c₀ M / 2 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hw; exact hw
      have hrp : 0 < perturbationRadius c₀ M := mul_pos hc₀ (Real.rpow_pos_of_pos (by linarith) _)
      linarith
    by_cases hR1 : R = 1
    · subst hR1
      have hw1_0 := norm_perturbation_lt_rOpConst_and_56 hc₀_le hM hw_lt
      have hw1 : ‖w‖ < perturbationRadius (rOpConst (L_fam hM).1.C) M := by
        rw [(L_fam hM).2]; exact hw1_0.1
      obtain ⟨p, hp, _⟩ := unitVelocityOp_realizes_fixedForce hσ₀.le hσ₁.le hM (L_fam hM).1 T
        (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw1)) hw1_0.2
      refine ⟨p, ?_⟩
      have h1mem : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
      have hDist : Vfam.disturbance M 1 T w =
          unitDisturbance hσ₀.le hσ₁.le (by linarith) (L_fam hM).1 T w := by
        funext x
        dsimp only [Vfam, rescaledGraphVelocityFamily]
        split_ifs <;> first
          | rfl
          | (exfalso; exact ‹¬ (1 : ℝ) = 1› rfl)
          | (exfalso; exact ‹¬ (1 ≤ M ∧ (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2)› ⟨hM, h1mem⟩)
      rw [hDist]
      have huEq : (fun x => stretchGradient ((T - 1) / (3 * 1 ^ 2)) x +
            unitDisturbance hσ₀.le hσ₁.le (by linarith) (L_fam hM).1 T w x) =
          fun x => stretchingVelocity (backgroundStrain 1 T) x +
            unitDisturbance hσ₀.le hσ₁.le (by linarith) (L_fam hM).1 T w x := by
        funext x
        refine congrArg (· + unitDisturbance hσ₀.le hσ₁.le (by linarith) (L_fam hM).1 T w x) ?_
        exact (stretchingVelocity_eq_stretchGradient (backgroundStrain 1 T) x).symm
      rw [huEq]
      exact hp
    · have hM₂ : 1 ≤ 2 * M + 1 := by linarith
      set L₂ := (L_fam hM₂).1
      set w₁ := embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le hR w)
      have hw1_0 := scale_perturbationRadius_lt hc₀_le hM hR hσ₀ hσ₁ hw_lt
      have hw1_lt : ‖w₁‖ < perturbationRadius (rOpConst L₂.C) (2 * M + 1) := by
        rw [(L_fam hM₂).2]; exact hw1_0.1
      obtain ⟨p₁, hp₁, _⟩ := unitVelocityOp_realizes_fixedForce hσ₀.le hσ₁.le hM₂ L₂ (T / R)
        (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw1_lt)) hw1_0.2
      have hPos₁ : ∀ ζ : ℝ, 0 < 1 + R⁻¹ * w.onReal (R * ζ) := fun ζ => by
        have habs := abs_le.mp ((w₁.val.abs_apply_le ζ).trans hw1_0.2)
        change 0 < 1 + w₁.onReal ζ
        change -(1 / 56 : ℝ) ≤ w₁.onReal ζ ∧ w₁.onReal ζ ≤ 1 / 56 at habs
        linarith only [habs.1]
      have hResc := isRegularFixedForceSolution_rescale hR w hPos₁ hp₁
      refine ⟨fun x => R⁻¹ * p₁ (R⁻¹ • x), ?_⟩
      have hDist : Vfam.disturbance M R T w = fun x =>
          unitDisturbance hσ₀.le hσ₁.le (by linarith) L₂ (T / R) w₁ (R⁻¹ • x) := by
        funext x
        dsimp only [Vfam, rescaledGraphVelocityFamily]
        split_ifs
        · next hCond =>
          have hL : (L_fam (by linarith only [hCond.1] : 1 ≤ 2 * M + 1)).1 = L₂ :=
            congrArg Subtype.val (congrArg L_fam (Subsingleton.elim _ _))
          rw [hL]
        · exact False.elim (‹¬ (1 ≤ M ∧ R ∈ Icc (1 / 2 : ℝ) 2)› ⟨hM, hR⟩)
      rw [hDist]
      have hRpos : 0 < R := by linarith only [hR.1]
      have huEq : (fun x => stretchGradient ((T - R) / (3 * R ^ 2)) x +
            unitDisturbance hσ₀.le hσ₁.le (by linarith) L₂ (T / R) w₁ (R⁻¹ • x)) =
          fun x => stretchingVelocity (backgroundStrain 1 (T / R)) (R⁻¹ • x) +
            unitDisturbance hσ₀.le hσ₁.le (by linarith) L₂ (T / R) w₁ (R⁻¹ • x) := by
        funext x
        refine congrArg (· + unitDisturbance hσ₀.le hσ₁.le (by linarith) L₂ (T / R) w₁ (R⁻¹ • x)) ?_
        have hEq := stretchGradient_smul_eq (T := T) hRpos.ne' (R⁻¹ • x)
        rw [smul_inv_smul₀ hRpos.ne'] at hEq
        rw [hEq]
        exact (stretchingVelocity_eq_stretchGradient (backgroundStrain 1 (T / R)) (R⁻¹ • x)).symm
      rw [huEq]
      exact hResc
  obtain ⟨C₁, hC₁, hB₁⟩ := unitVelocityOp_uniform_deriv_bound 1 le_rfl
  let p_tot : ℝ := (3 / 2 : ℝ) * ((k : ℝ) + 4)
  have hp_tot : 0 ≤ p_tot := by dsimp [p_tot]; positivity
  let C_vel : ℝ := 8 * ((2 * ‖oneProfile σ‖ + C₁) * (1 + 2 * K) * (max 1 C_L) ^ 2 * (2 : ℝ) ^ 3)
  have hVelBound : ∃ C₀ ≥ (0 : ℝ), ∃ p₀ ≥ (0 : ℝ),
      ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ T : ℝ, |T| ≤ K →
        ∀ w ∈ Metric.closedBall (0 : WindowPerturbation σ M) (perturbationRadius c₀ M / 2),
          ‖Vfam.velocity M R T w‖ ≤ C₀ * (1 + M) ^ p₀ := by
    refine ⟨C_vel, by positivity, 3, by norm_num, fun M hM R hR T hT w hw => ?_⟩
    have hw_lt : ‖w‖ < perturbationRadius c₀ M := by
      have hle : ‖w‖ ≤ perturbationRadius c₀ M / 2 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hw; exact hw
      have hrp : 0 < perturbationRadius c₀ M := mul_pos hc₀ (Real.rpow_pos_of_pos (by linarith) _)
      linarith
    have hT2K : |T / R| ≤ 2 * K := by
      rw [abs_div, abs_of_pos (by linarith only [hR.1] : 0 < R)]
      rw [div_le_iff₀ (by linarith only [hR.1])]
      calc
        |T| ≤ K := hT
        _ = (2 * K) * (1 / 2) := by ring
        _ ≤ (2 * K) * R := mul_le_mul_of_nonneg_left hR.1 (by positivity)
    by_cases hR1 : R = 1
    · subst hR1
      have h1mem : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
      have hV1 : Vfam.velocity M 1 T w =
          unitVelocityOp hσ₀.le hσ₁.le (by linarith) (L_fam hM).1 T w := by
        dsimp only [Vfam, rescaledGraphVelocityFamily]
        split_ifs <;> first
          | rfl
          | (exfalso; exact ‹¬ (1 : ℝ) = 1› rfl)
          | (exfalso; exact ‹¬ (1 ≤ M ∧ (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2)› ⟨hM, h1mem⟩)
      rw [hV1]
      have hw1_0 := norm_perturbation_lt_rOpConst_and_56 hc₀_le hM hw_lt
      have hw1 : ‖w‖ < perturbationRadius (rOpConst (L_fam hM).1.C) M := by
        rw [(L_fam hM).2]; exact hw1_0.1
      have hBd := norm_unitVelocityOp_apply_le hσ₀ hσ₁ hM (L_fam hM).1 T hC₁
        (fun u hu => by
          have := hB₁ hσ₀ hσ₁ hM (L_fam hM).1 T u hu
          simpa only [show ((1 : ℕ) + 1 : ℕ) = 2 by rfl,
            show (3 / 2 : ℝ) * (((1 : ℕ) : ℝ) + 1) = 3 by norm_num] using this)
        hw1
      rw [(L_fam hM).2] at hBd
      refine hBd.trans ?_
      have hT_le : 1 + |T| ≤ 1 + 2 * K := by linarith
      have h18 : (1 : ℝ) ≤ 8 * (2 : ℝ) ^ 3 := by norm_num
      have h1M3 : (0 : ℝ) ≤ (1 + M) ^ (3 : ℝ) := Real.rpow_nonneg (by linarith) _
      calc
        (2 * ‖oneProfile σ‖ + C₁) * (1 + |T|) * (max 1 C_L) ^ 2 * (1 + M) ^ (3 : ℝ)
            ≤ (2 * ‖oneProfile σ‖ + C₁) * (1 + 2 * K) * (max 1 C_L) ^ 2 * (1 + M) ^ (3 : ℝ) := by gcongr
        _ ≤ (8 * ((2 * ‖oneProfile σ‖ + C₁) * (1 + 2 * K) * (max 1 C_L) ^ 2 * (2 : ℝ) ^ 3)) *
              (1 + M) ^ (3 : ℝ) := by
                have : (2 * ‖oneProfile σ‖ + C₁) * (1 + 2 * K) * (max 1 C_L) ^ 2 * (1 + M) ^ (3 : ℝ) =
                    1 * ((2 * ‖oneProfile σ‖ + C₁) * (1 + 2 * K) * (max 1 C_L) ^ 2 * (1 + M) ^ (3 : ℝ)) :=
                  (one_mul _).symm
                rw [this]
                have hRhs : 8 * ((2 * ‖oneProfile σ‖ + C₁) * (1 + 2 * K) * (max 1 C_L) ^ 2 * (2 : ℝ) ^ 3) *
                    (1 + M) ^ (3 : ℝ) =
                    (8 * (2 : ℝ) ^ 3) * ((2 * ‖oneProfile σ‖ + C₁) * (1 + 2 * K) *
                      (max 1 C_L) ^ 2 * (1 + M) ^ (3 : ℝ)) := by ring
                rw [hRhs]
                exact mul_le_mul_of_nonneg_right h18 (by positivity)
        _ = C_vel * (1 + M) ^ (3 : ℝ) := rfl
    · have hVR : Vfam.velocity M R T w =
          unscaleVelocityCLM hσ₀.le hσ₁.le hR
            (unitVelocityOp hσ₀.le hσ₁.le (by linarith) (L_fam (show 1 ≤ 2 * M + 1 by linarith)).1 (T / R)
              (embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le hR w))) := by
        dsimp only [Vfam, rescaledGraphVelocityFamily]
        split_ifs
        · next hCond =>
          have hL : (L_fam (by linarith only [hCond.1] : 1 ≤ 2 * M + 1)).1 =
              (L_fam (show 1 ≤ 2 * M + 1 by linarith)).1 :=
            congrArg Subtype.val (congrArg L_fam (Subsingleton.elim _ _))
          rw [hL]
        · exact False.elim (‹¬ (1 ≤ M ∧ R ∈ Icc (1 / 2 : ℝ) 2)› ⟨hM, hR⟩)
      rw [hVR]
      have hM₂ : 1 ≤ 2 * M + 1 := by linarith
      set L₂ := (L_fam hM₂).1
      set w₁ := embedDoubleWindow (scalePerturbationCLM hσ₀.le hσ₁.le hR w)
      have hw1_0 := scale_perturbationRadius_lt hc₀_le hM hR hσ₀ hσ₁ hw_lt
      have hw1_lt : ‖w₁‖ < perturbationRadius (rOpConst L₂.C) (2 * M + 1) := by
        rw [(L_fam hM₂).2]; exact hw1_0.1
      have hU := norm_unscaleVelocityCLM_apply_le hσ₀.le hσ₁.le hR
        (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L₂ (T / R) w₁)
      have hBd := norm_unitVelocityOp_apply_le hσ₀ hσ₁ hM₂ L₂ (T / R) hC₁
        (fun u hu => by
          have := hB₁ hσ₀ hσ₁ hM₂ L₂ (T / R) u hu
          simpa only [show ((1 : ℕ) + 1 : ℕ) = 2 by rfl,
            show (3 / 2 : ℝ) * (((1 : ℕ) : ℝ) + 1) = 3 by norm_num] using this)
        hw1_lt
      rw [(L_fam hM₂).2] at hBd
      have h1M3 : (1 + (2 * M + 1)) ^ (3 : ℝ) = (2 : ℝ) ^ (3 : ℝ) * (1 + M) ^ (3 : ℝ) := by
        rw [show 1 + (2 * M + 1) = 2 * (1 + M) by ring, Real.mul_rpow (by norm_num) (by linarith)]
      have hBd' : ‖unitVelocityOp hσ₀.le hσ₁.le (by linarith) L₂ (T / R) w₁‖ ≤
          ((2 * ‖oneProfile σ‖ + C₁) * (1 + 2 * K) * (max 1 C_L) ^ 2 * (2 : ℝ) ^ 3) * (1 + M) ^ (3 : ℝ) := by
        calc
          _ ≤ (2 * ‖oneProfile σ‖ + C₁) * (1 + |T / R|) * (max 1 C_L) ^ 2 * (1 + (2 * M + 1)) ^ (3 : ℝ) := hBd
          _ ≤ (2 * ‖oneProfile σ‖ + C₁) * (1 + 2 * K) * (max 1 C_L) ^ 2 * (1 + (2 * M + 1)) ^ (3 : ℝ) := by gcongr
          _ = ((2 * ‖oneProfile σ‖ + C₁) * (1 + 2 * K) * (max 1 C_L) ^ 2 * (2 : ℝ) ^ 3) * (1 + M) ^ (3 : ℝ) := by
                rw [h1M3, show (2 : ℝ) ^ (3 : ℝ) = (2 : ℝ) ^ 3 by norm_num]; ring
      exact hU.trans ((mul_le_mul_of_nonneg_left hBd' (by norm_num)).trans_eq (by dsimp [C_vel]; ring))
  obtain ⟨C_cmp, hC_cmp, p_cmp, hp_cmp, c_cmp, hc_cmp, hCompare⟩ :=
    remoteComparison_of_fixedForce hK hσ₀ hσ₁ hc₀ hc₀_50 hB1 Vfam hFixed hVelBound
  -- Choose a uniform Cauchy constant across `1 ≤ m ≤ k + 2` (using `m + 1 ∈ [2, k + 3]`)
  have hEachM : ∀ j : Fin (k + 4), ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ {M : ℝ} (hM : 1 ≤ M) (L : LinearCylinderInverse σ M) (T : ℝ)
        (w : WindowPerturbation σ M), w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) →
        ‖iteratedFDeriv ℝ ((j : ℕ) + 1) (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) w‖ ≤
          C_j * (1 + |T|) * (max 1 L.C) ^ ((j : ℕ) + 2) * (1 + M) ^ ((3 / 2 : ℝ) * ((j : ℕ) + 2)) := by
    intro j
    obtain ⟨C_j, hCj0, hCj⟩ := unitVelocityOp_uniform_deriv_bound ((j : ℕ) + 1) (Nat.succ_le_succ (Nat.zero_le _))
    exact ⟨C_j, hCj0, fun {M} hM L T w hw => by
      have hB := hCj hσ₀ hσ₁ hM L T w hw
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hB⟩
  choose Cj hCj0 hCj using hEachM
  let C_sum : ℝ := ∑ j : Fin (k + 4), Cj j
  have hC_sum : 0 ≤ C_sum := Finset.sum_nonneg fun j _ => hCj0 j
  let C_cauchy : ℝ :=
    8 * (40 : ℝ) ^ (k + 3) * C_sum * (1 + 2 * K) * (max 1 C_L) ^ (k + 4) *
      (2 : ℝ) ^ ((3 / 2 : ℝ) * ((k : ℝ) + 4))
  let C_all : ℝ := max C_cmp C_cauchy
  let p_all : ℝ := max p_cmp p_tot
  have hC_all : 0 ≤ C_all := le_trans hC_cmp.le (le_max_left _ _)
  have hp_all : 0 ≤ p_all := le_trans hp_cmp (le_max_left _ _)
  have hSmooth : ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ T : ℝ, |T| ≤ K →
      ContDiffOn ℝ (k + 3 : ℕ) (Vfam.velocity M R T) (Metric.ball 0 (perturbationRadius c₀ M)) := by
    intro M hM R hR T _hT
    by_cases hR1 : R = 1
    · subst hR1
      have hEq : Set.EqOn (Vfam.velocity M 1 T)
          (unitVelocityOp hσ₀.le hσ₁.le (by linarith) (L_fam hM).1 T)
          (Metric.ball 0 (perturbationRadius c₀ M)) := fun w _ => by
        dsimp only [Vfam, rescaledGraphVelocityFamily]
        split_ifs <;> first
          | rfl
          | (exfalso; exact ‹¬ (1 : ℝ) = 1› rfl)
          | (exfalso; exact ‹¬ (1 ≤ M ∧ (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2)› ⟨hM, hR⟩)
      have hAn := (unitVelocityOp_analytic_and_bound hσ₀ hσ₁ hM (L_fam hM).1 T).1
      have hSub : Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius c₀ M) ⊆
          Metric.ball 0 (perturbationRadius (rOpConst (L_fam hM).1.C) M) := fun w hw => by
        rw [Metric.mem_ball, dist_zero_right] at hw ⊢
        rw [(L_fam hM).2]
        exact (norm_perturbation_lt_rOpConst_and_56 hc₀_le hM hw).1
      exact ((hAn.mono hSub).contDiffOn Metric.isOpen_ball.uniqueDiffOn).of_le le_top |>.congr hEq
    · have hM₂ : 1 ≤ 2 * M + 1 := by linarith
      set L₂ := (L_fam hM₂).1
      let S := embedDoubleWindow.comp (scalePerturbationCLM (M := M + 1) hσ₀.le hσ₁.le hR)
      let U := unscaleVelocityCLM hσ₀.le hσ₁.le hR
      let V₂ := unitVelocityOp hσ₀.le hσ₁.le (by linarith) L₂ (T / R)
      have hEq : Set.EqOn (Vfam.velocity M R T) (U ∘ V₂ ∘ S)
          (Metric.ball 0 (perturbationRadius c₀ M)) := fun w _ => by
        dsimp only [Vfam, rescaledGraphVelocityFamily]
        split_ifs
        · next hCond =>
          have hL : (L_fam (by linarith only [hCond.1] : 1 ≤ 2 * M + 1)).1 = L₂ :=
            congrArg Subtype.val (congrArg L_fam (Subsingleton.elim _ _))
          change unscaleVelocityCLM hσ₀.le hσ₁.le hCond.2
              (unitVelocityOp hσ₀.le hσ₁.le (by linarith only [hCond.1])
                (L_fam (by linarith only [hCond.1] : 1 ≤ 2 * M + 1)).1 (T / R) _) =
            U (V₂ (S w))
          rw [hL]; rfl
        · exact False.elim (‹¬ (1 ≤ M ∧ R ∈ Icc (1 / 2 : ℝ) 2)› ⟨hM, hR⟩)
      have hAn₂ := (unitVelocityOp_analytic_and_bound hσ₀ hσ₁ hM₂ L₂ (T / R)).1
      have hMaps : MapsTo S (Metric.ball 0 (perturbationRadius c₀ M))
          (Metric.ball 0 (perturbationRadius (rOpConst L₂.C) (2 * M + 1))) := fun w hw => by
        rw [Metric.mem_ball, dist_zero_right] at hw ⊢
        rw [(L_fam hM₂).2]
        exact (scale_perturbationRadius_lt hc₀_le hM hR hσ₀ hσ₁ hw).1
      have hCD₂ : ContDiffOn ℝ (k + 3 : ℕ) V₂
          (Metric.ball 0 (perturbationRadius (rOpConst L₂.C) (2 * M + 1))) :=
        (hAn₂.contDiffOn Metric.isOpen_ball.uniqueDiffOn).of_le le_top
      have hComp : ContDiffOn ℝ (k + 3 : ℕ) (U ∘ V₂ ∘ S) (Metric.ball 0 (perturbationRadius c₀ M)) :=
        ((U.contDiff.comp_contDiffOn hCD₂).comp (S.contDiff.contDiffOn) hMaps)
      exact hComp.congr hEq
  have hCauchy : ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ T : ℝ, |T| ≤ K →
      ∀ m : ℕ, 1 ≤ m → m ≤ k + 2 → ∀ w ∈ Metric.closedBall 0 (perturbationRadius c₀ M / 2),
      ‖iteratedFDeriv ℝ (m + 1) (Vfam.velocity M R T) w‖ ≤ C_all * (1 + M) ^ p_all := by
    intro M hM R hR T hT m hm hm' w hw
    have hw_lt : ‖w‖ < perturbationRadius c₀ M := by
      have hle : ‖w‖ ≤ perturbationRadius c₀ M / 2 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hw; exact hw
      have hrp : 0 < perturbationRadius c₀ M := mul_pos hc₀ (Real.rpow_pos_of_pos (by linarith) _)
      linarith
    have hwBall : w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius c₀ M) :=
      Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw_lt)
    have hm_le_exp : m + 1 ≤ k + 3 := by omega
    have h1M : 1 ≤ 1 + M := by linarith
    have h1L : 1 ≤ max 1 C_L := le_max_left _ _
    let j : Fin (k + 4) := ⟨m, by omega⟩
    have hj_val : (j : ℕ) = m := rfl
    have hj_eq : (j : ℕ) + 1 = m + 1 := rfl
    have hCj_le : Cj j ≤ C_sum := Finset.single_le_sum (fun r _ => hCj0 r) (Finset.mem_univ j)
    have hExp_pow : (3 / 2 : ℝ) * ((m : ℝ) + 2) ≤ p_tot := by
      dsimp [p_tot]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast (by omega : m + 2 ≤ k + 4)
    have hT2K : |T / R| ≤ 2 * K := by
      rw [abs_div, abs_of_pos (by linarith only [hR.1] : 0 < R)]
      rw [div_le_iff₀ (by linarith only [hR.1])]
      calc
        |T| ≤ K := hT
        _ = (2 * K) * (1 / 2) := by ring
        _ ≤ (2 * K) * R := mul_le_mul_of_nonneg_left hR.1 (by positivity)
    have hCore : ‖iteratedFDeriv ℝ (m + 1) (Vfam.velocity M R T) w‖ ≤ C_cauchy * (1 + M) ^ p_tot := by
      by_cases hR1 : R = 1
      · subst hR1
        set L₁ := (L_fam hM).1
        have hEqOn : Set.EqOn (Vfam.velocity M 1 T)
            (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L₁ T)
            (Metric.ball 0 (perturbationRadius c₀ M)) := fun u _ => by
          dsimp only [Vfam, rescaledGraphVelocityFamily]
          split_ifs <;> first
            | rfl
            | (exfalso; exact ‹¬ (1 : ℝ) = 1› rfl)
            | (exfalso; exact ‹¬ (1 ≤ M ∧ (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2)› ⟨hM, hR⟩)
        rw [iteratedFDeriv_eq_of_eqOn_ball hEqOn hwBall (m + 1)]
        obtain ⟨hw1_0, _⟩ := norm_perturbation_lt_rOpConst_and_56 hc₀_le hM hw_lt
        have hw1 : ‖w‖ < perturbationRadius (rOpConst L₁.C) M := by
          rw [(L_fam hM).2]; exact hw1_0
        have hBd := hCj j hM L₁ T w (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw1))
        rw [hj_val, (L_fam hM).2] at hBd
        have hPowL : (max 1 C_L) ^ (m + 2) ≤ (max 1 C_L) ^ (k + 4) :=
          pow_le_pow_right₀ h1L (by omega)
        have hPowM : (1 + M) ^ ((3 / 2 : ℝ) * ((m : ℝ) + 2)) ≤ (1 + M) ^ p_tot :=
          Real.rpow_le_rpow_of_exponent_le h1M hExp_pow
        have hT1 : 1 + |T| ≤ 1 + 2 * K := by linarith only [hT, hK]
        have h1pre : (1 : ℝ) ≤ 8 * (40 : ℝ) ^ (k + 3) * (2 : ℝ) ^ ((3 / 2 : ℝ) * ((k : ℝ) + 4)) := by
          have h1_8 : (1 : ℝ) ≤ 8 := by norm_num
          have h1_40 : (1 : ℝ) ≤ (40 : ℝ) ^ (k + 3) := one_le_pow₀ (by norm_num)
          have h1_2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * ((k : ℝ) + 4)) :=
            Real.one_le_rpow (by norm_num) (by positivity)
          nlinarith only [h1_8, h1_40, h1_2, one_le_mul_of_one_le_of_one_le h1_8 h1_40]
        calc
          _ ≤ Cj j * (1 + |T|) * (max 1 C_L) ^ (m + 2) * (1 + M) ^ ((3 / 2 : ℝ) * ((m : ℝ) + 2)) := hBd
          _ ≤ C_sum * (1 + 2 * K) * (max 1 C_L) ^ (k + 4) * (1 + M) ^ p_tot := by gcongr
          _ ≤ (8 * (40 : ℝ) ^ (k + 3) * (2 : ℝ) ^ ((3 / 2 : ℝ) * ((k : ℝ) + 4))) *
                (C_sum * (1 + 2 * K) * (max 1 C_L) ^ (k + 4) * (1 + M) ^ p_tot) :=
                le_mul_of_one_le_left (by positivity) h1pre
          _ = C_cauchy * (1 + M) ^ p_tot := by dsimp [C_cauchy]; ring
      · have hM₂ : 1 ≤ 2 * M + 1 := by linarith
        set L₂ := (L_fam hM₂).1
        let S : WindowPerturbation σ M →L[ℝ] WindowPerturbation σ (2 * M + 1) :=
          embedDoubleWindow.comp (scalePerturbationCLM (M := M + 1) hσ₀.le hσ₁.le hR)
        let U := unscaleVelocityCLM hσ₀.le hσ₁.le hR
        let V₂ := unitVelocityOp hσ₀.le hσ₁.le (by linarith) L₂ (T / R)
        have hEqOn : Set.EqOn (Vfam.velocity M R T) (U ∘ V₂ ∘ S)
            (Metric.ball 0 (perturbationRadius c₀ M)) := fun u _ => by
          dsimp only [Vfam, rescaledGraphVelocityFamily]
          split_ifs
          · next hCond =>
            have hL : (L_fam (by linarith only [hCond.1] : 1 ≤ 2 * M + 1)).1 = L₂ :=
              congrArg Subtype.val (congrArg L_fam (Subsingleton.elim _ _))
            change unscaleVelocityCLM hσ₀.le hσ₁.le hCond.2
                (unitVelocityOp hσ₀.le hσ₁.le (by linarith only [hCond.1])
                  (L_fam (by linarith only [hCond.1] : 1 ≤ 2 * M + 1)).1 (T / R) _) =
              U (V₂ (S u))
            rw [hL]; rfl
          · exact False.elim (‹¬ (1 ≤ M ∧ R ∈ Icc (1 / 2 : ℝ) 2)› ⟨hM, hR⟩)
        rw [iteratedFDeriv_eq_of_eqOn_ball hEqOn hwBall (m + 1)]
        have hw1_0 := scale_perturbationRadius_lt hc₀_le hM hR hσ₀ hσ₁ hw_lt
        have hw1_lt : ‖S w‖ < perturbationRadius (rOpConst L₂.C) (2 * M + 1) := by
          rw [(L_fam hM₂).2]; exact hw1_0.1
        have hAn₂ : AnalyticAt ℝ V₂ (S w) :=
          (unitVelocityOp_analytic_and_bound hσ₀ hσ₁ hM₂ L₂ (T / R)).1 (S w)
            (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw1_lt))
        have hForm : ∀ f : Fin (m + 1) → WindowPerturbation σ M,
            iteratedFDeriv ℝ (m + 1) (U ∘ V₂ ∘ S) w f =
              U ((iteratedFDeriv ℝ (m + 1) V₂ (S w)) (fun i => S (f i))) := fun f =>
          iteratedFDeriv_unscale_comp_scale U S V₂ w hAn₂ (m + 1) f
        have hS_norm : ‖S‖ ≤ 40 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u =>
          (norm_scalePerturbationCLM_apply_le hσ₀.le hσ₁.le hR u)
        have hU_norm : ‖U‖ ≤ 8 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u =>
          norm_unscaleVelocityCLM_apply_le hσ₀.le hσ₁.le hR u
        have hBd := hCj j hM₂ L₂ (T / R) (S w) (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw1_lt))
        rw [hj_val, (L_fam hM₂).2] at hBd
        have hOp : ‖iteratedFDeriv ℝ (m + 1) (U ∘ V₂ ∘ S) w‖ ≤
            8 * ‖iteratedFDeriv ℝ (m + 1) V₂ (S w)‖ * (40 : ℝ) ^ (m + 1) := by
          refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun f => ?_
          rw [hForm f]
          have h1 := (norm_unscaleVelocityCLM_apply_le hσ₀.le hσ₁.le hR
              ((iteratedFDeriv ℝ (m + 1) V₂ (S w)) (fun i => S (f i)))).trans
            (mul_le_mul_of_nonneg_left
              (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (m + 1) V₂ (S w))
                (fun i => S (f i))) (by norm_num))
          have hProd : ∏ i : Fin (m + 1), ‖S (f i)‖ ≤ (40 : ℝ) ^ (m + 1) * ∏ i : Fin (m + 1), ‖f i‖ := by
            calc
              ∏ i : Fin (m + 1), ‖S (f i)‖ ≤ ∏ i : Fin (m + 1), (40 * ‖f i‖) :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
                  norm_scalePerturbationCLM_apply_le hσ₀.le hσ₁.le hR (f i)
              _ = (40 : ℝ) ^ (m + 1) * ∏ i : Fin (m + 1), ‖f i‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          refine h1.trans ?_
          calc
            8 * (‖iteratedFDeriv ℝ (m + 1) V₂ (S w)‖ * ∏ i : Fin (m + 1), ‖S (f i)‖)
                ≤ 8 * (‖iteratedFDeriv ℝ (m + 1) V₂ (S w)‖ *
                    ((40 : ℝ) ^ (m + 1) * ∏ i : Fin (m + 1), ‖f i‖)) := by gcongr
            _ = (8 * ‖iteratedFDeriv ℝ (m + 1) V₂ (S w)‖ * (40 : ℝ) ^ (m + 1)) *
                  ∏ i : Fin (m + 1), ‖f i‖ := by ring
        have hPow40 : (40 : ℝ) ^ (m + 1) ≤ (40 : ℝ) ^ (k + 3) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hPowL : (max 1 C_L) ^ (m + 2) ≤ (max 1 C_L) ^ (k + 4) :=
          pow_le_pow_right₀ h1L (by omega)
        have hDouble : (1 + (2 * M + 1)) ^ ((3 / 2 : ℝ) * ((m : ℝ) + 2)) =
            (2 : ℝ) ^ ((3 / 2 : ℝ) * ((m : ℝ) + 2)) * (1 + M) ^ ((3 / 2 : ℝ) * ((m : ℝ) + 2)) := by
          rw [show 1 + (2 * M + 1) = 2 * (1 + M) by ring, Real.mul_rpow (by norm_num) (by linarith)]
        have hPow2 : (2 : ℝ) ^ ((3 / 2 : ℝ) * ((m : ℝ) + 2)) ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * ((k : ℝ) + 4)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast (by omega : m + 2 ≤ k + 4)
        have hPowM : (1 + M) ^ ((3 / 2 : ℝ) * ((m : ℝ) + 2)) ≤ (1 + M) ^ p_tot :=
          Real.rpow_le_rpow_of_exponent_le h1M hExp_pow
        refine hOp.trans ?_
        have hBd' : ‖iteratedFDeriv ℝ (m + 1) V₂ (S w)‖ ≤
            C_sum * (1 + 2 * K) * (max 1 C_L) ^ (k + 4) *
              (2 : ℝ) ^ ((3 / 2 : ℝ) * ((k : ℝ) + 4)) * (1 + M) ^ p_tot := by
          refine hBd.trans ?_
          rw [hDouble]
          have hT1 : 1 + |T / R| ≤ 1 + 2 * K := by linarith
          calc
            Cj j * (1 + |T / R|) * (max 1 C_L) ^ (m + 2) *
                ((2 : ℝ) ^ ((3 / 2 : ℝ) * ((m : ℝ) + 2)) * (1 + M) ^ ((3 / 2 : ℝ) * ((m : ℝ) + 2)))
                ≤ C_sum * (1 + 2 * K) * (max 1 C_L) ^ (k + 4) *
                    ((2 : ℝ) ^ ((3 / 2 : ℝ) * ((k : ℝ) + 4)) * (1 + M) ^ p_tot) := by gcongr
            _ = C_sum * (1 + 2 * K) * (max 1 C_L) ^ (k + 4) *
                  (2 : ℝ) ^ ((3 / 2 : ℝ) * ((k : ℝ) + 4)) * (1 + M) ^ p_tot := by ring
        calc
          8 * ‖iteratedFDeriv ℝ (m + 1) V₂ (S w)‖ * (40 : ℝ) ^ (m + 1)
              ≤ 8 * (C_sum * (1 + 2 * K) * (max 1 C_L) ^ (k + 4) *
                  (2 : ℝ) ^ ((3 / 2 : ℝ) * ((k : ℝ) + 4)) * (1 + M) ^ p_tot) * (40 : ℝ) ^ (k + 3) := by
                gcongr
          _ = C_cauchy * (1 + M) ^ p_tot := by dsimp [C_cauchy]; ring
    refine hCore.trans (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le h1M (le_max_right _ _)) (by positivity) hC_all)
  obtain ⟨C', hC', c', hc', hRemote⟩ :=
    exists_remoteGraphVelocityEstimate_of_comparison hσ₀ hσ₁ hc₀ hC_all hc_cmp k Vfam
      hSmooth hCauchy (fun M hM R hR T hT a d hd f hf g hg hEq =>
        (hCompare M hM R hR T hT a d hd f hf g hg hEq).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))
            (Real.rpow_nonneg (by linarith) _) hC_all) (Real.exp_nonneg _)))
  refine ⟨C', hC', p_all + remoteWidthExponent k,
    add_nonneg hp_all (by unfold remoteWidthExponent; positivity), c', hc', ?_⟩
  intro M hM T hT L V w hw a d hd m hm hm' f hf
  let emb := embedWindowPerturbation (M := M) hσ₀.le hσ₁.le (by linarith)
  have hw' : ‖emb w‖ ≤ perturbationRadius c₀ M / 4 := by
    rw [norm_embedWindowPerturbation_apply]; exact hw
  have h1 : 1 ∈ Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hrp : 0 < perturbationRadius c₀ M := mul_pos hc₀ (Real.rpow_pos_of_pos (by linarith) _)
  have hw_lt : ‖emb w‖ < perturbationRadius c₀ M := by linarith
  have hEqV : Set.EqOn (Vfam.velocity M 1 T)
      (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T)
      (Metric.ball 0 (perturbationRadius c₀ M)) := fun u _ => by
    dsimp only [Vfam, rescaledGraphVelocityFamily]
    split_ifs <;> first
      | rfl
      | (exfalso; exact ‹¬ (1 : ℝ) = 1› rfl)
      | (exfalso; exact ‹¬ (1 ≤ M ∧ (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2)› ⟨hM, h1⟩)
  have hAn : AnalyticAt ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) (emb w) := by
    have hw1 : ‖emb w‖ < perturbationRadius (rOpConst (L_fam hM).1.C) M := by
      rw [(L_fam hM).2]; exact (norm_perturbation_lt_rOpConst_and_56 hc₀_le hM hw_lt).1
    exact (unitVelocityOp_analytic_and_bound hσ₀ hσ₁ hM L T).1 (emb w)
      (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw1))
  have hChain : iteratedFDeriv ℝ m V w f =
      iteratedFDeriv ℝ m (Vfam.velocity M 1 T) (emb w) (fun i => emb (f i)) := by
    have hV : V = unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T ∘ emb := rfl
    rw [hV, iteratedFDeriv_comp_clm_of_analyticAt emb _ m w hAn,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_eq_of_eqOn_ball hEqV
        (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw_lt)) m]
  rw [hChain]
  have hf' : ∃ i, ∀ z ∈ Icc (a - d) (a + d), (emb (f i)).onReal z = 0 := by
    obtain ⟨i, hi⟩ := hf
    exact ⟨i, fun z hz => by simpa [emb] using hi z hz⟩
  have hRes := hRemote M hM 1 h1 T hT a d hd m hm hm' (emb w) hw' (fun i => emb (f i)) hf'
  have hProd : (∏ i, ‖emb (f i)‖) = ∏ i, ‖f i‖ :=
    Finset.prod_congr rfl fun i _ => norm_embedWindowPerturbation_apply _ _ _ (f i)
  rwa [hProd] at hRes

end RemoteEstimate

section SmoothMollify

private noncomputable def mollifyBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def mollifyCutoff : ℝ → ℝ :=
  mollifyBump.normed volume

private lemma mollifyCutoff_nonneg (x : ℝ) : 0 ≤ mollifyCutoff x :=
  mollifyBump.nonneg_normed x

private lemma contDiff_mollifyCutoff : ContDiff ℝ ∞ mollifyCutoff :=
  mollifyBump.contDiff_normed

private lemma integral_mollifyCutoff : (∫ x, mollifyCutoff x) = 1 :=
  mollifyBump.integral_normed

private lemma tsupport_mollifyCutoff_subset : tsupport mollifyCutoff ⊆ Ioo (-1 : ℝ) 1 := by
  rw [show tsupport mollifyCutoff = Metric.closedBall (0 : ℝ) (1 / 2) from
    mollifyBump.tsupport_normed_eq]
  intro x hx
  have hAbs : |x| ≤ 1 / 2 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  have hBounds := abs_le.mp hAbs
  exact ⟨by linarith, by linarith⟩

private noncomputable def mollifyKernel (δ x : ℝ) : ℝ :=
  δ⁻¹ * mollifyCutoff (x / δ)

private lemma mollifyKernel_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ mollifyKernel δ x :=
  mul_nonneg (inv_nonneg.mpr hδ.le) (mollifyCutoff_nonneg _)

private lemma contDiff_mollifyKernel (δ : ℝ) : ContDiff ℝ ∞ (mollifyKernel δ) :=
  contDiff_const.mul (contDiff_mollifyCutoff.comp (contDiff_id.div_const δ))

private lemma tsupport_mollifyKernel_subset {δ : ℝ} (hδ : 0 < δ) :
    tsupport (mollifyKernel δ) ⊆ Ioo (-δ) δ := by
  have hClosed : IsClosed (Metric.closedBall (0 : ℝ) (δ / 2)) := Metric.isClosed_closedBall
  have hSub : Function.support (mollifyKernel δ) ⊆ Metric.closedBall (0 : ℝ) (δ / 2) := by
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx
    have hφ : mollifyCutoff (x / δ) ≠ 0 := fun h => hx (by simp [mollifyKernel, h])
    have hxC : x / δ ∈ tsupport mollifyCutoff := subset_tsupport mollifyCutoff hφ
    rw [show tsupport mollifyCutoff = Metric.closedBall (0 : ℝ) (1 / 2) from
      mollifyBump.tsupport_normed_eq] at hxC
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxC ⊢
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ] at hxC
    linarith
  intro x hx
  have hxC := hClosed.closure_subset_iff.mpr hSub hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxC
  have hBounds := abs_le.mp hxC
  exact ⟨by linarith, by linarith⟩

private lemma mollifyKernel_eq_zero_of_not_mem {δ x : ℝ} (hδ : 0 < δ) (hx : x ∉ Icc (-δ) δ) :
    mollifyKernel δ x = 0 := by
  by_contra hne
  have hxS := tsupport_mollifyKernel_subset hδ (subset_tsupport _ hne)
  exact hx ⟨hxS.1.le, hxS.2.le⟩

private lemma integral_mollifyKernel {δ : ℝ} (hδ : 0 < δ) :
    (∫ x, mollifyKernel δ x) = 1 := by
  have h1 : mollifyKernel δ = fun x => δ⁻¹ * mollifyCutoff (x / δ) := rfl
  rw [h1, MeasureTheory.integral_const_mul, Measure.integral_comp_div, integral_mollifyCutoff]
  simp [abs_of_pos hδ, hδ.ne']

private lemma mollifyKernel_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (mollifyKernel δ) := by
  refine (contDiff_mollifyKernel δ).continuous.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ)) fun x hx => ?_
  have hxS := tsupport_mollifyKernel_subset hδ (subset_tsupport _ hx)
  exact ⟨hxS.1.le, hxS.2.le⟩

private noncomputable def mollifyReal (δ : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y, mollifyKernel δ y * f (z - y)

private lemma mollifyReal_eq_intervalIntegral_bump {δ : ℝ} (hδ : 0 < δ) (f : ℝ → ℝ) (z : ℝ) :
    mollifyReal δ f z = ∫ y in (-δ)..δ, mollifyKernel δ y * f (z - y) := by
  rw [intervalIntegral.integral_of_le (by linarith), mollifyReal]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Ioc (-δ) δ
  · simp [hy]
  · simp only [Set.indicator_of_notMem hy]
    by_cases hyE : y = -δ
    · subst hyE
      have hNot : -δ ∉ Ioo (-δ) δ := fun h => lt_irrefl _ h.1
      have hZ : mollifyKernel δ (-δ) = 0 := by
        by_contra hne
        exact hNot (tsupport_mollifyKernel_subset hδ (subset_tsupport _ hne))
      simp [hZ]
    · have hNot : y ∉ Icc (-δ) δ := fun h => hy ⟨lt_of_le_of_ne h.1 (Ne.symm hyE), h.2⟩
      simp [mollifyKernel_eq_zero_of_not_mem hδ hNot]

private lemma mollifyReal_eq_intervalIntegral_supp {δ R : ℝ} (_hδ : 0 < δ) (hR : 0 ≤ R)
    {f : ℝ → ℝ} (hSupp : tsupport f ⊆ Icc (-R) R) (z : ℝ) :
    mollifyReal δ f z = ∫ s in (-(R + 1))..(R + 1), mollifyKernel δ (z - s) * f s := by
  have hSwap : mollifyReal δ f z = ∫ s, mollifyKernel δ (z - s) * f s := by
    simpa only [mollifyReal, sub_sub_cancel] using
      (MeasureTheory.integral_sub_left_eq_self (fun y => mollifyKernel δ y * f (z - y)) volume z).symm
  rw [hSwap, intervalIntegral.integral_of_le (by linarith)]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ Ioc (-(R + 1)) (R + 1)
  · rw [Set.indicator_of_mem hs]
  · simp only [Set.indicator_of_notMem hs]
    have hNot : s ∉ Icc (-R) R := fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩
    have hZ : f s = 0 := image_eq_zero_of_notMem_tsupport (fun h => hNot (hSupp h))
    simp [hZ]

private lemma contDiff_intervalIntegral_kernel {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ n : ℕ, ∀ {K : ℝ → ℝ}, ContDiff ℝ ∞ K →
      ContDiff ℝ n (fun z => ∫ s in a..b, K (z - s) * f s) ∧
        ∀ z, iteratedDeriv n (fun z => ∫ s in a..b, K (z - s) * f s) z =
          ∫ s in a..b, iteratedDeriv n K (z - s) * f s := by
  intro n
  induction n with
  | zero =>
    intro K hK
    refine ⟨?_, fun z => by simp⟩
    rw [Nat.cast_zero, contDiff_zero]
    have hJoint : Continuous (fun p : ℝ × ℝ => K (p.1 - p.2) * f p.2) :=
      (hK.continuous.comp (continuous_fst.sub continuous_snd)).mul (hf.comp continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJoint a b
  | succ n ih =>
    intro K hK
    have hK' : ContDiff ℝ ∞ (deriv K) := (contDiff_infty_iff_deriv.mp hK).2
    obtain ⟨hCDn, hItn⟩ := ih hK'
    have hDerivAll : ∀ z₀ : ℝ,
        HasDerivAt (fun z => ∫ s in a..b, K (z - s) * f s)
          (∫ s in a..b, deriv K (z₀ - s) * f s) z₀ := by
      intro z₀
      have hJoint : Continuous (fun p : ℝ × ℝ => deriv K (p.1 - p.2) * f p.2) :=
        (hK'.continuous.comp (continuous_fst.sub continuous_snd)).mul (hf.comp continuous_snd)
      have hComp : IsCompact (Icc (z₀ - 1) (z₀ + 1) ×ˢ Icc a b) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨C, hC⟩ := hComp.exists_bound_of_continuousOn hJoint.continuousOn
      have hContF : ∀ z : ℝ, Continuous (fun s => K (z - s) * f s) := fun z =>
        (hK.continuous.comp (continuous_const.sub continuous_id)).mul hf
      have hContF' : Continuous (fun s => deriv K (z₀ - s) * f s) :=
        (hK'.continuous.comp (continuous_const.sub continuous_id)).mul hf
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (a := a) (b := b) (μ := volume) (s := Metric.ball z₀ 1)
        (bound := fun _ => C)
        (F := fun z s => K (z - s) * f s)
        (F' := fun z s => deriv K (z - s) * f s)
        (Metric.ball_mem_nhds z₀ zero_lt_one)
        (Filter.Eventually.of_forall fun z => (hContF z).aestronglyMeasurable)
        ((hContF z₀).intervalIntegrable _ _)
        hContF'.aestronglyMeasurable ?_
        intervalIntegrable_const ?_).2
      · exact Filter.Eventually.of_forall fun s hs z hz => by
          rw [uIoc_of_le hab] at hs
          rw [Metric.mem_ball, Real.dist_eq] at hz
          have hAbs := abs_le.mp hz.le
          exact hC (z, s) ⟨⟨by linarith, by linarith⟩, Ioc_subset_Icc_self hs⟩
      · exact Filter.Eventually.of_forall fun s _ z _ => by
          have hDiff : HasDerivAt (fun t => K (t - s)) (deriv K (z - s)) z := by
            have h1 := ((hK.differentiable (by simp)).differentiableAt (x := z - s)).hasDerivAt
            simpa only [Function.comp_def, id_eq, mul_one] using
              h1.comp z ((hasDerivAt_id z).sub_const s)
          exact hDiff.mul_const (f s)
    have hDiff : Differentiable ℝ (fun z => ∫ s in a..b, K (z - s) * f s) :=
      fun z => (hDerivAll z).differentiableAt
    have hDerivEq : deriv (fun z => ∫ s in a..b, K (z - s) * f s) =
        fun z => ∫ s in a..b, deriv K (z - s) * f s :=
      funext fun z => (hDerivAll z).deriv
    refine ⟨by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨hDiff, fun h => False.elim (by simp at h), by rw [hDerivEq]; exact hCDn⟩, fun z => ?_⟩
    · rw [iteratedDeriv_succ', hDerivEq, hItn z]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [iteratedDeriv_succ']

private lemma contDiff_mollifyReal_of_supported {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    {f : ℝ → ℝ} (hf : Continuous f) (hSupp : tsupport f ⊆ Icc (-R) R) (n : ℕ) :
    ContDiff ℝ n (mollifyReal δ f) := by
  have hEq : mollifyReal δ f =
      fun z => ∫ s in (-(R + 1))..(R + 1), mollifyKernel δ (z - s) * f s :=
    funext (mollifyReal_eq_intervalIntegral_supp hδ hR hSupp)
  rw [hEq]
  exact (contDiff_intervalIntegral_kernel (by linarith) hf n (contDiff_mollifyKernel δ)).1

private lemma tsupport_mollifyReal_subset {δ R : ℝ} (hδ : 0 < δ) (_hR : 0 ≤ R)
    {f : ℝ → ℝ} (hSupp : tsupport f ⊆ Icc (-R) R) :
    tsupport (mollifyReal δ f) ⊆ Icc (-(R + δ)) (R + δ) := by
  refine closure_minimal (fun z hz => ?_) isClosed_Icc
  simp only [Function.mem_support, ne_eq] at hz
  by_contra hNot
  apply hz
  rw [mollifyReal_eq_intervalIntegral_bump hδ]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun y hy => ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_le (by linarith)] at hy
  have hySub : z - y ∉ Icc (-R) R := fun hzy =>
    hNot ⟨by linarith [hzy.1, hy.1], by linarith [hzy.2, hy.2]⟩
  have hfZ : f (z - y) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hySub (hSupp h))
  simp [hfZ]

private lemma iteratedDeriv_mollifyReal_of_bounded {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ k f) (hBd : ∃ C, ∀ j ≤ k, ∀ x, |iteratedDeriv j f x| ≤ C) :
    ∀ j ≤ k, ∀ z, iteratedDeriv j (mollifyReal δ f) z = mollifyReal δ (iteratedDeriv j f) z := by
  obtain ⟨C, hC⟩ := hBd
  have hAux : ∀ j ≤ k,
      (ContDiff ℝ 0 (mollifyReal δ (iteratedDeriv j f)) ∧
        (j < k → ∀ z, HasDerivAt (fun t => mollifyReal δ (iteratedDeriv j f) t)
          (mollifyReal δ (iteratedDeriv (j + 1) f) z) z)) := by
    intro j hj
    have hContj : Continuous (iteratedDeriv j f) :=
      hf.continuous_iteratedDeriv j (by exact_mod_cast hj)
    refine ⟨?_, fun hjlt z₀ => ?_⟩
    · rw [contDiff_zero]
      have hEq : mollifyReal δ (iteratedDeriv j f) =
          fun z => ∫ y in (-δ)..δ, mollifyKernel δ y * iteratedDeriv j f (z - y) :=
        funext (mollifyReal_eq_intervalIntegral_bump hδ _)
      rw [hEq]
      have hJoint : Continuous (fun p : ℝ × ℝ => mollifyKernel δ p.2 * iteratedDeriv j f (p.1 - p.2)) :=
        ((contDiff_mollifyKernel δ).continuous.comp continuous_snd).mul
          (hContj.comp (continuous_fst.sub continuous_snd))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJoint (-δ) δ
    · have hContj1 : Continuous (iteratedDeriv (j + 1) f) :=
        hf.continuous_iteratedDeriv (j + 1) (by exact_mod_cast hjlt)
      have hDiffj : Differentiable ℝ (iteratedDeriv j f) :=
        hf.differentiable_iteratedDeriv j (by exact_mod_cast hjlt)
      have hComp : IsCompact (Icc (-δ) δ) := isCompact_Icc
      obtain ⟨Ck, hCk⟩ := hComp.exists_bound_of_continuousOn
        (contDiff_mollifyKernel δ).continuous.continuousOn
      have hEq : mollifyReal δ (iteratedDeriv j f) =
          fun z => ∫ y in (-δ)..δ, mollifyKernel δ y * iteratedDeriv j f (z - y) :=
        funext (mollifyReal_eq_intervalIntegral_bump hδ _)
      rw [hEq, mollifyReal_eq_intervalIntegral_bump hδ]
      have hContF : ∀ z : ℝ, Continuous (fun y => mollifyKernel δ y * iteratedDeriv j f (z - y)) :=
        fun z => (contDiff_mollifyKernel δ).continuous.mul
          (hContj.comp (continuous_const.sub continuous_id))
      have hContF' : Continuous (fun y => mollifyKernel δ y * iteratedDeriv (j + 1) f (z₀ - y)) :=
        (contDiff_mollifyKernel δ).continuous.mul
          (hContj1.comp (continuous_const.sub continuous_id))
      have hCk0 : 0 ≤ Ck := (norm_nonneg _).trans (hCk (-δ) ⟨by linarith, by linarith⟩)
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (a := -δ) (b := δ) (μ := volume) (s := Metric.ball z₀ 1)
        (bound := fun _ => Ck * C)
        (F := fun z y => mollifyKernel δ y * iteratedDeriv j f (z - y))
        (F' := fun z y => mollifyKernel δ y * iteratedDeriv (j + 1) f (z - y))
        (Metric.ball_mem_nhds z₀ zero_lt_one)
        (Filter.Eventually.of_forall fun z => (hContF z).aestronglyMeasurable)
        ((hContF z₀).intervalIntegrable _ _)
        hContF'.aestronglyMeasurable ?_
        intervalIntegrable_const ?_).2
      · exact Filter.Eventually.of_forall fun y hy z _ => by
          rw [uIoc_of_le (by linarith)] at hy
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hCk y (Ioc_subset_Icc_self hy)) (hC (j + 1) hjlt (z - y))
            (abs_nonneg _) hCk0
      · exact Filter.Eventually.of_forall fun y _ z _ => by
          have h1 : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f (z - y)) (z - y) := by
            rw [iteratedDeriv_succ]
            exact (hDiffj.differentiableAt (x := z - y)).hasDerivAt
          have h2 : HasDerivAt (fun t => iteratedDeriv j f (t - y))
              (iteratedDeriv (j + 1) f (z - y)) z := by
            simpa only [Function.comp_def, id_eq, mul_one] using
              h1.comp z ((hasDerivAt_id z).sub_const y)
          exact h2.const_mul (mollifyKernel δ y)
  intro j hj
  induction j with
  | zero => intro z; simp
  | succ j ih =>
    intro z
    have hj_le : j ≤ k := Nat.le_of_succ_le hj
    have hEq : iteratedDeriv j (mollifyReal δ f) = mollifyReal δ (iteratedDeriv j f) :=
      funext (ih hj_le)
    rw [iteratedDeriv_succ, hEq, ((hAux j hj_le).2 hj z).deriv]

private lemma lineJetESup_mollifyReal_le {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ k f) (hBd : ∃ C, ∀ j ≤ k, ∀ x, |iteratedDeriv j f x| ≤ C)
    {j : ℕ} (hj : j ≤ k) (hTop : lineJetESup j f ≠ ⊤) :
    lineJetESup j (mollifyReal δ f) ≤ lineJetESup j f := by
  refine iSup_le fun x => ?_
  rw [iteratedDeriv_mollifyReal_of_bounded hδ hf hBd j hj x, mollifyReal]
  have hSub : ∀ y, |mollifyKernel δ y * iteratedDeriv j f (x - y)| ≤
      mollifyKernel δ y * (lineJetESup j f).toReal := fun y => by
    rw [abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
    refine mul_le_mul_of_nonneg_left ?_ (mollifyKernel_nonneg hδ y)
    have hLe : ENNReal.ofReal |iteratedDeriv j f (x - y)| ≤ lineJetESup j f :=
      le_iSup (fun z : ℝ => ENNReal.ofReal |iteratedDeriv j f z|) (x - y)
    exact ENNReal.ofReal_le_iff_le_toReal hTop |>.mp hLe
  have hInt : Integrable (fun y => mollifyKernel δ y * iteratedDeriv j f (x - y)) := by
    obtain ⟨C, hC⟩ := hBd
    refine (mollifyKernel_integrable hδ).mul_const C |>.mono' ?_ ?_
    · exact ((contDiff_mollifyKernel δ).continuous.mul
        ((hf.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
        exact mul_le_mul_of_nonneg_left (hC j hj (x - y)) (mollifyKernel_nonneg hδ y)
  have hBInt : Integrable (fun y => mollifyKernel δ y * (lineJetESup j f).toReal) :=
    (mollifyKernel_integrable hδ).mul_const _
  have hAbs := (MeasureTheory.norm_integral_le_integral_norm
    (fun y => mollifyKernel δ y * iteratedDeriv j f (x - y))).trans
    (MeasureTheory.integral_mono hInt.norm hBInt hSub)
  rw [MeasureTheory.integral_mul_const, integral_mollifyKernel hδ, one_mul] at hAbs
  rw [Real.norm_eq_abs] at hAbs
  exact ENNReal.ofReal_le_of_le_toReal hAbs

private lemma lineHolderIncrementESup_mollifyReal_le {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    {σ : ℝ} (_hσ₀ : 0 ≤ σ) {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hBd : ∃ C, ∀ j ≤ k, ∀ x, |iteratedDeriv j f x| ≤ C)
    (hTop : lineHolderIncrementESup k σ f ≠ ⊤) :
    lineHolderIncrementESup k σ (mollifyReal δ f) ≤ lineHolderIncrementESup k σ f := by
  refine iSup_le fun x => iSup_le fun z => ?_
  by_cases hxz : x = z
  · subst hxz; simp
  · rw [ite_eq_right hxz,
      iteratedDeriv_mollifyReal_of_bounded hδ hf hBd k le_rfl x,
      iteratedDeriv_mollifyReal_of_bounded hδ hf hBd k le_rfl z,
      mollifyReal, mollifyReal]
    have hpow : 0 < |x - z| ^ σ := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxz)) _
    obtain ⟨C, hC⟩ := hBd
    have hInt : ∀ t : ℝ, Integrable (fun y => mollifyKernel δ y * iteratedDeriv k f (t - y)) := fun t => by
      refine (mollifyKernel_integrable hδ).mul_const C |>.mono' ?_ ?_
      · exact ((contDiff_mollifyKernel δ).continuous.mul
          ((hf.continuous_iteratedDeriv k le_rfl).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
          exact mul_le_mul_of_nonneg_left (hC k le_rfl (t - y)) (mollifyKernel_nonneg hδ y)
    rw [← MeasureTheory.integral_sub (hInt x) (hInt z)]
    have hDiffEq : (fun y => mollifyKernel δ y * iteratedDeriv k f (x - y) -
          mollifyKernel δ y * iteratedDeriv k f (z - y)) =
        fun y => mollifyKernel δ y * (iteratedDeriv k f (x - y) - iteratedDeriv k f (z - y)) := by
      ext y; ring
    rw [hDiffEq]
    have hSub : ∀ y, ‖mollifyKernel δ y * (iteratedDeriv k f (x - y) - iteratedDeriv k f (z - y))‖ ≤
        mollifyKernel δ y * ((lineHolderIncrementESup k σ f).toReal * |x - z| ^ σ) := fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
      refine mul_le_mul_of_nonneg_left ?_ (mollifyKernel_nonneg hδ y)
      have hne : x - y ≠ z - y := fun h => hxz (by linarith)
      have hLe : ENNReal.ofReal (|iteratedDeriv k f (x - y) - iteratedDeriv k f (z - y)| /
          |(x - y) - (z - y)| ^ σ) ≤ lineHolderIncrementESup k σ f := by
        refine le_trans ?_ (le_iSup (fun a : ℝ => ⨆ b : ℝ, if a = b then 0 else
          ENNReal.ofReal (|iteratedDeriv k f a - iteratedDeriv k f b| / |a - b| ^ σ)) (x - y))
        have h2 := le_iSup (fun b : ℝ => if x - y = b then (0 : ℝ≥0∞) else
          ENNReal.ofReal (|iteratedDeriv k f (x - y) - iteratedDeriv k f b| / |(x - y) - b| ^ σ)) (z - y)
        rwa [ite_eq_right hne] at h2
      rw [show (x - y) - (z - y) = x - z by ring] at hLe
      have hR := (ENNReal.ofReal_le_iff_le_toReal hTop).mp hLe
      exact (div_le_iff₀ hpow).mp hR
    have hIntSub : Integrable (fun y => mollifyKernel δ y *
        (iteratedDeriv k f (x - y) - iteratedDeriv k f (z - y))) :=
      ((hInt x).sub (hInt z)).congr (Filter.Eventually.of_forall fun y => by dsimp; ring)
    have hAbs := (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hIntSub.norm ((mollifyKernel_integrable hδ).mul_const _) hSub)
    rw [MeasureTheory.integral_mul_const, integral_mollifyKernel hδ, one_mul, Real.norm_eq_abs] at hAbs
    exact ENNReal.ofReal_le_of_le_toReal ((div_le_iff₀ hpow).mpr hAbs)

private lemma contDiff_mollifyReal_of_bounded {δ : ℝ} (hδ : 0 < δ) :
    ∀ {m k : ℕ}, m ≤ k → ∀ {f : ℝ → ℝ}, ContDiff ℝ k f →
      (∃ C, ∀ j ≤ k, ∀ x, |iteratedDeriv j f x| ≤ C) → ContDiff ℝ m (mollifyReal δ f) := by
  intro m
  induction m with
  | zero =>
    intro k _ f hf _
    rw [Nat.cast_zero, contDiff_zero]
    have hEq2 : mollifyReal δ f =
        fun z => ∫ y in (-δ)..δ, mollifyKernel δ y * f (z - y) :=
      funext (mollifyReal_eq_intervalIntegral_bump hδ f)
    rw [hEq2]
    have hJoint : Continuous (fun p : ℝ × ℝ => mollifyKernel δ p.2 * f (p.1 - p.2)) :=
      ((contDiff_mollifyKernel δ).continuous.comp continuous_snd).mul
        (hf.continuous.comp (continuous_fst.sub continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJoint (-δ) δ
  | succ m ih =>
    intro k hmk f hf hBd
    rcases hBd with ⟨C, hC⟩
    have hK1 : 1 ≤ k := by omega
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hf' : ContDiff ℝ (k' : ℕ) (deriv f) := by
      rw [Nat.cast_succ, contDiff_succ_iff_deriv] at hf
      exact hf.2.2
    have hBd' : ∃ C', ∀ j ≤ k', ∀ x, |iteratedDeriv j (deriv f) x| ≤ C' :=
      ⟨C, fun j hj x => by rw [← iteratedDeriv_succ']; exact hC (j + 1) (by omega) x⟩
    have hDerivAll : ∀ z₀ : ℝ, HasDerivAt (mollifyReal δ f) (mollifyReal δ (deriv f) z₀) z₀ := by
      intro z₀
      have hCont0 := hf.continuous
      have hDiff0 := hf.differentiable (by exact_mod_cast (Nat.succ_ne_zero k'))
      obtain ⟨Ck, hCk⟩ := (isCompact_Icc (a := -δ) (b := δ)).exists_bound_of_continuousOn
        (contDiff_mollifyKernel δ).continuous.continuousOn
      have hCk0 : 0 ≤ Ck := (norm_nonneg _).trans (hCk (-δ) ⟨by linarith, by linarith⟩)
      have hEq : mollifyReal δ f = fun z => ∫ y in (-δ)..δ, mollifyKernel δ y * f (z - y) :=
        funext (mollifyReal_eq_intervalIntegral_bump hδ f)
      rw [hEq, mollifyReal_eq_intervalIntegral_bump hδ]
      have hContF : ∀ z : ℝ, Continuous (fun y => mollifyKernel δ y * f (z - y)) :=
        fun z => (contDiff_mollifyKernel δ).continuous.mul
          (hCont0.comp (continuous_const.sub continuous_id))
      have hContF' : Continuous (fun y => mollifyKernel δ y * deriv f (z₀ - y)) :=
        (contDiff_mollifyKernel δ).continuous.mul
          (hf'.continuous.comp (continuous_const.sub continuous_id))
      exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (a := -δ) (b := δ) (μ := volume) (s := Metric.ball z₀ 1)
        (bound := fun _ => Ck * C)
        (F := fun z y => mollifyKernel δ y * f (z - y))
        (F' := fun z y => mollifyKernel δ y * deriv f (z - y))
        (Metric.ball_mem_nhds z₀ zero_lt_one)
        (Filter.Eventually.of_forall fun z => (hContF z).aestronglyMeasurable)
        ((hContF z₀).intervalIntegrable _ _)
        hContF'.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y hy z _ => by
          rw [uIoc_of_le (by linarith)] at hy
          rw [Real.norm_eq_abs, abs_mul, ← iteratedDeriv_one]
          exact mul_le_mul (hCk y (Ioc_subset_Icc_self hy)) (hC 1 hK1 (z - y))
            (abs_nonneg _) hCk0)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun y _ z _ => by
          have h1 := (hDiff0.differentiableAt (x := z - y)).hasDerivAt
          have h2 : HasDerivAt (fun t => f (t - y)) (deriv f (z - y)) z := by
            simpa only [Function.comp_def, id_eq, mul_one] using
              h1.comp z ((hasDerivAt_id z).sub_const y)
          exact h2.const_mul (mollifyKernel δ y))).2
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun z => (hDerivAll z).differentiableAt, fun h => False.elim (by simp at h), ?_⟩
    rw [show deriv (mollifyReal δ f) = mollifyReal δ (deriv f) from
      funext fun z => (hDerivAll z).deriv]
    exact ih (by omega) hf' hBd'

private noncomputable def mollifyLineHolder {k : ℕ} {σ : ℝ} (hσ₀ : 0 ≤ σ) (_hσ₁ : σ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (f : LineHolderProfile k σ) : LineHolderProfile k σ :=
  let hBd : ∃ C, ∀ j ≤ k, ∀ x, |iteratedDeriv j f.onReal x| ≤ C :=
    ⟨‖f‖, fun j hj x => f.abs_iteratedDeriv_le hj x⟩
  let hCD : ContDiff ℝ k (mollifyReal δ f.onReal) :=
    contDiff_mollifyReal_of_bounded hδ le_rfl f.contDiff hBd
  LineHolderProfile.ofBounds hCD (norm_nonneg f)
    (fun j hj z => by
      have h1 : ENNReal.ofReal |iteratedDeriv j (mollifyReal δ f.onReal) z| ≤
          lineJetESup j (mollifyReal δ f.onReal) :=
        le_iSup (fun t : ℝ => ENNReal.ofReal |iteratedDeriv j (mollifyReal δ f.onReal) t|) z
      have h2 := h1.trans (lineJetESup_mollifyReal_le hδ f.contDiff hBd hj
        (by
          have hNe := f.enorm_ne_top
          unfold lineHolderENorm at hNe
          exact ENNReal.sum_ne_top.mp (ENNReal.add_ne_top.mp hNe).1 j
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
      have h3 : lineJetESup j f.onReal ≤ ENNReal.ofReal ‖f‖ :=
        iSup_le fun x => ENNReal.ofReal_le_ofReal (f.abs_iteratedDeriv_le hj x)
      exact ENNReal.ofReal_le_ofReal_iff (norm_nonneg f) |>.mp (h2.trans h3))
    (fun x y => by
      have hNe := (ENNReal.add_ne_top.mp f.enorm_ne_top).2
      have hInc := lineHolderIncrementESup_mollifyReal_le hδ hσ₀ f.contDiff hBd hNe
      by_cases hxy : x = y
      · subst hxy; simp only [sub_self, abs_zero]
        exact mul_nonneg (norm_nonneg f) (Real.rpow_nonneg le_rfl _)
      · have hpow : 0 < |x - y| ^ σ := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _
        have h1 : ENNReal.ofReal (|iteratedDeriv k (mollifyReal δ f.onReal) x -
            iteratedDeriv k (mollifyReal δ f.onReal) y| / |x - y| ^ σ) ≤
            lineHolderIncrementESup k σ (mollifyReal δ f.onReal) := by
          refine le_trans ?_ (le_iSup (fun a : ℝ => ⨆ b : ℝ, if a = b then (0 : ℝ≥0∞) else
            ENNReal.ofReal (|iteratedDeriv k (mollifyReal δ f.onReal) a -
              iteratedDeriv k (mollifyReal δ f.onReal) b| / |a - b| ^ σ)) x)
          have h2 := le_iSup (fun b : ℝ => if x = b then (0 : ℝ≥0∞) else
            ENNReal.ofReal (|iteratedDeriv k (mollifyReal δ f.onReal) x -
              iteratedDeriv k (mollifyReal δ f.onReal) b| / |x - b| ^ σ)) y
          rwa [ite_eq_right hxy] at h2
        have h3 : lineHolderIncrementESup k σ f.onReal ≤ ENNReal.ofReal ‖f‖ := by
          refine iSup_le fun a => iSup_le fun b => ?_
          by_cases hab : a = b
          · subst hab; simp
          · rw [ite_eq_right hab]
            have hp : 0 < |a - b| ^ σ := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) _
            exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).mpr (f.abs_topJet_sub_le a b))
        have hR := ENNReal.ofReal_le_ofReal_iff (norm_nonneg f) |>.mp (h1.trans (hInc.trans h3))
        exact (div_le_iff₀ hpow).mp hR)

private lemma mollifyLineHolder_onReal {k : ℕ} {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (f : LineHolderProfile k σ) :
    (mollifyLineHolder hσ₀ hσ₁ hδ f).onReal = mollifyReal δ f.onReal :=
  rfl

private lemma norm_mollifyLineHolder_le {k : ℕ} {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (f : LineHolderProfile k σ) :
    ‖mollifyLineHolder hσ₀ hσ₁ hδ f‖ ≤ ‖f‖ := by
  have hBd : ∃ C, ∀ j ≤ k, ∀ x, |iteratedDeriv j f.onReal x| ≤ C :=
    ⟨‖f‖, fun j hj x => f.abs_iteratedDeriv_le hj x⟩
  rw [LineHolderProfile.norm_eq, LineHolderProfile.norm_eq, mollifyLineHolder_onReal]
  refine ENNReal.toReal_mono f.enorm_ne_top ?_
  have hNe := f.enorm_ne_top
  unfold lineHolderENorm at hNe ⊢
  obtain ⟨hSumNe, hIncNe⟩ := ENNReal.add_ne_top.mp hNe
  refine add_le_add ?_ (lineHolderIncrementESup_mollifyReal_le hδ hσ₀ f.contDiff hBd hIncNe)
  refine Finset.sum_le_sum fun j hj => ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact lineJetESup_mollifyReal_le hδ f.contDiff hBd hj_le (ENNReal.sum_ne_top.mp hSumNe j hj)

private noncomputable def mollifySupportedHolder {k : ℕ} {σ R : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hR : 0 ≤ R) {δ : ℝ} (hδ : 0 < δ)
    (f : LineSupportedHolderProfile k σ R) : LineSupportedHolderProfile k σ (R + δ) :=
  ⟨mollifyLineHolder hσ₀ hσ₁ hδ f.val, fun z hz => by
    rw [mollifyLineHolder_onReal]
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hz (tsupport_mollifyReal_subset hδ hR f.tsupport_subset h)⟩

private lemma mollifySupportedHolder_onReal {k : ℕ} {σ R : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hR : 0 ≤ R) {δ : ℝ} (hδ : 0 < δ)
    (f : LineSupportedHolderProfile k σ R) :
    (mollifySupportedHolder hσ₀ hσ₁ hR hδ f).onReal = mollifyReal δ f.onReal :=
  mollifyLineHolder_onReal hσ₀ hσ₁ hδ f.val

private lemma norm_mollifySupportedHolder_le {k : ℕ} {σ R : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hR : 0 ≤ R) {δ : ℝ} (hδ : 0 < δ)
    (f : LineSupportedHolderProfile k σ R) :
    ‖mollifySupportedHolder hσ₀ hσ₁ hR hδ f‖ ≤ ‖f‖ :=
  norm_mollifyLineHolder_le hσ₀ hσ₁ hδ f.val

private lemma contDiff_mollifySupportedHolder {k : ℕ} {σ R : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hR : 0 ≤ R) {δ : ℝ} (hδ : 0 < δ)
    (f : LineSupportedHolderProfile k σ R) (n : ℕ) :
    ContDiff ℝ n (mollifySupportedHolder hσ₀ hσ₁ hR hδ f).onReal := by
  rw [mollifySupportedHolder_onReal]
  exact contDiff_mollifyReal_of_supported hδ hR f.val.contDiff.continuous f.tsupport_subset n

private lemma exists_jet_bound_mollifySupportedHolder {k : ℕ} {σ R : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hR : 0 ≤ R) {δ : ℝ} (hδ : 0 < δ)
    (f : LineSupportedHolderProfile k σ R) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ N, ∀ z : ℝ,
      |iteratedDeriv j (mollifySupportedHolder hσ₀ hσ₁ hR hδ f).onReal z| ≤ C := by
  let g := (mollifySupportedHolder hσ₀ hσ₁ hR hδ f).onReal
  have hCD : ∀ n : ℕ, ContDiff ℝ n g := contDiff_mollifySupportedHolder hσ₀ hσ₁ hR hδ f
  have hSupp : tsupport g ⊆ Icc (-(R + δ)) (R + δ) := by
    change tsupport (mollifySupportedHolder hσ₀ hσ₁ hR hδ f).onReal ⊆ _
    rw [mollifySupportedHolder_onReal]
    exact tsupport_mollifyReal_subset hδ hR f.tsupport_subset
  have hEach : ∀ j : Fin (N + 1), ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ z : ℝ, |iteratedDeriv (j : ℕ) g z| ≤ Cj := by
    intro j
    have hCont := (hCD (j : ℕ)).continuous_iteratedDeriv (j : ℕ) le_rfl
    obtain ⟨Cj, hCj⟩ := (isCompact_Icc (a := -(R + δ + 1)) (b := R + δ + 1)).exists_bound_of_continuousOn
      hCont.continuousOn
    refine ⟨max 0 Cj, le_max_left _ _, fun z => ?_⟩
    by_cases hz : z ∈ Icc (-(R + δ + 1)) (R + δ + 1)
    · exact (hCj z hz).trans (le_max_right _ _)
    · have hNh : (Icc (-(R + δ)) (R + δ))ᶜ ∈ 𝓝 z :=
        isClosed_Icc.isOpen_compl.mem_nhds fun hMem =>
          hz ⟨by linarith [hMem.1], by linarith [hMem.2]⟩
      have hEv : g =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem hNh fun y hy =>
        image_eq_zero_of_notMem_tsupport fun h => hy (hSupp h)
      have hIt : iteratedDeriv (j : ℕ) g z = 0 := by
        rw [hEv.iteratedDeriv_eq]
        simp [Pi.zero_def]
      rw [hIt, abs_zero]
      exact le_max_left _ _
  choose Cj hCj0 hCj using hEach
  refine ⟨∑ j : Fin (N + 1), Cj j, Finset.sum_nonneg fun j _ => hCj0 j, fun j hj z => ?_⟩
  let jf : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hCj jf z).trans (Finset.single_le_sum (fun r _ => hCj0 r) (Finset.mem_univ jf))

private lemma norm_mollifyLineHolder_two_sub_three_le {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (f : LineHolderProfile 2 σ) (f₃ : LineHolderProfile 3 σ)
    (hf : f.onReal = f₃.onReal) :
    ‖mollifyLineHolder hσ₀ hσ₁ hδ f - f‖ ≤ 5 * δ ^ (1 - σ) * ‖f₃‖ := by
  have hBd : ∃ C, ∀ j ≤ 2, ∀ x, |iteratedDeriv j f.onReal x| ≤ C :=
    ⟨‖f‖, fun j hj x => f.abs_iteratedDeriv_le hj x⟩
  have hDiffCD : ContDiff ℝ 2 (mollifyLineHolder hσ₀ hσ₁ hδ f - f).onReal :=
    (mollifyLineHolder hσ₀ hσ₁ hδ f - f).contDiff
  have hEq : (mollifyLineHolder hσ₀ hσ₁ hδ f - f).onReal =
      fun z => mollifyReal δ f₃.onReal z - f₃.onReal z := by
    ext z
    change (mollifyLineHolder hσ₀ hσ₁ hδ f).onReal z - f.onReal z = _
    rw [mollifyLineHolder_onReal, hf]
  have hMvt : ∀ {j : ℕ} (hj : j ≤ 2) (z y : ℝ),
      |iteratedDeriv j f₃.onReal (z - y) - iteratedDeriv j f₃.onReal z| ≤ ‖f₃‖ * |y| := by
    intro j hj z y
    have hDiff : Differentiable ℝ (iteratedDeriv j f₃.onReal) :=
      f₃.contDiff.differentiable_iteratedDeriv j (by exact_mod_cast (Nat.lt_succ_of_le hj))
    have hBound : ∀ x, ‖deriv (iteratedDeriv j f₃.onReal) x‖ ≤ ‖f₃‖ := fun x => by
      rw [← iteratedDeriv_succ (n := j), Real.norm_eq_abs]
      exact f₃.abs_iteratedDeriv_le (Nat.succ_le_of_lt (Nat.lt_succ_of_le hj)) x
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hDiff.differentiableAt)
      (fun x _ => hBound x) convex_univ (Set.mem_univ (z - y)) (Set.mem_univ z)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show z - (z - y) = y by ring, abs_sub_comm] at hLip
    exact hLip
  have hCD2_m : ContDiff ℝ 2 (mollifyReal δ f₃.onReal) := by
    rw [← hf, ← mollifyLineHolder_onReal hσ₀ hσ₁ hδ f]
    exact (mollifyLineHolder hσ₀ hσ₁ hδ f).contDiff
  have hJet : ∀ j ≤ 2, ∀ z,
      |iteratedDeriv j (mollifyLineHolder hσ₀ hσ₁ hδ f - f).onReal z| ≤
        (δ ^ (1 - σ) * ‖f₃‖) := by
    intro j hj z
    rw [hEq]
    have hIt : iteratedDeriv j (fun t => mollifyReal δ f₃.onReal t - f₃.onReal t) z =
        iteratedDeriv j (mollifyReal δ f₃.onReal) z - iteratedDeriv j f₃.onReal z := by
      change iteratedDeriv j (mollifyReal δ f₃.onReal - f₃.onReal) z = _
      rw [iteratedDeriv_sub]
      · exact hCD2_m.contDiffAt.of_le (by exact_mod_cast hj)
      · exact (f₃.contDiff.contDiffAt).of_le (by exact_mod_cast (hj.trans (by norm_num : 2 ≤ 3)))
    rw [hIt, ← hf, iteratedDeriv_mollifyReal_of_bounded hδ f.contDiff hBd j hj z, hf, mollifyReal]
    have hInt1 : Integrable (fun y => mollifyKernel δ y * iteratedDeriv j f₃.onReal (z - y)) := by
      refine (mollifyKernel_integrable hδ).mul_const ‖f₃‖ |>.mono' ?_ ?_
      · exact ((contDiff_mollifyKernel δ).continuous.mul
          ((f₃.contDiff.continuous_iteratedDeriv j (by exact_mod_cast (hj.trans (by norm_num : 2 ≤ 3)))).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
          exact mul_le_mul_of_nonneg_left
            (f₃.abs_iteratedDeriv_le (hj.trans (by norm_num)) (z - y))
            (mollifyKernel_nonneg hδ y)
    have hInt2 : Integrable (fun y => mollifyKernel δ y * iteratedDeriv j f₃.onReal z) :=
      (mollifyKernel_integrable hδ).mul_const _
    have hZ : iteratedDeriv j f₃.onReal z = ∫ y, mollifyKernel δ y * iteratedDeriv j f₃.onReal z := by
      rw [MeasureTheory.integral_mul_const, integral_mollifyKernel hδ, one_mul]
    rw [hZ, ← MeasureTheory.integral_sub hInt1 hInt2]
    have hSubEq : (fun y => mollifyKernel δ y * iteratedDeriv j f₃.onReal (z - y) -
          mollifyKernel δ y * iteratedDeriv j f₃.onReal z) =
        fun y => mollifyKernel δ y * (iteratedDeriv j f₃.onReal (z - y) - iteratedDeriv j f₃.onReal z) := by
      ext y; ring
    rw [hSubEq]
    have hSubInt : Integrable (fun y => mollifyKernel δ y *
        (iteratedDeriv j f₃.onReal (z - y) - iteratedDeriv j f₃.onReal z)) :=
      (hInt1.sub hInt2).congr (Filter.Eventually.of_forall fun y => by dsimp; ring)
    have hPt : ∀ y, ‖mollifyKernel δ y *
          (iteratedDeriv j f₃.onReal (z - y) - iteratedDeriv j f₃.onReal z)‖ ≤
        mollifyKernel δ y * (δ * ‖f₃‖) := fun y => by
      by_cases hy : y ∈ Icc (-δ) δ
      · have hyAbs : |y| ≤ δ := abs_le.mpr hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
        refine mul_le_mul_of_nonneg_left ?_ (mollifyKernel_nonneg hδ y)
        exact (hMvt hj z y).trans (by
          calc
            ‖f₃‖ * |y| ≤ ‖f₃‖ * δ := mul_le_mul_of_nonneg_left hyAbs (norm_nonneg _)
            _ = δ * ‖f₃‖ := mul_comm _ _)
      · rw [mollifyKernel_eq_zero_of_not_mem hδ hy, zero_mul, zero_mul, norm_zero]
    have hAbs := (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hSubInt.norm ((mollifyKernel_integrable hδ).mul_const _) hPt)
    rw [MeasureTheory.integral_mul_const, integral_mollifyKernel hδ, one_mul, Real.norm_eq_abs] at hAbs
    have hDelta : δ ≤ δ ^ (1 - σ) := by
      conv_lhs => rw [← Real.rpow_one δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by linarith)
    exact hAbs.trans (mul_le_mul_of_nonneg_right hDelta (norm_nonneg _))
  have hInc : ∀ x x' : ℝ,
      |iteratedDeriv 2 (mollifyLineHolder hσ₀ hσ₁ hδ f - f).onReal x -
          iteratedDeriv 2 (mollifyLineHolder hσ₀ hσ₁ hδ f - f).onReal x'| ≤
        (2 * δ ^ (1 - σ) * ‖f₃‖) * |x - x'| ^ σ := by
    intro x x'
    by_cases hxx' : x = x'
    · subst hxx'; simp only [sub_self, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    have hBound1 : |iteratedDeriv 2 (mollifyLineHolder hσ₀ hσ₁ hδ f - f).onReal x -
        iteratedDeriv 2 (mollifyLineHolder hσ₀ hσ₁ hδ f - f).onReal x'| ≤
        2 * (δ * ‖f₃‖) := by
      have hD : ∀ z, |iteratedDeriv 2 (mollifyLineHolder hσ₀ hσ₁ hδ f - f).onReal z| ≤ δ * ‖f₃‖ := by
        intro z
        rw [hEq]
        have hIt : iteratedDeriv 2 (fun t => mollifyReal δ f₃.onReal t - f₃.onReal t) z =
            iteratedDeriv 2 (mollifyReal δ f₃.onReal) z - iteratedDeriv 2 f₃.onReal z := by
          change iteratedDeriv 2 (mollifyReal δ f₃.onReal - f₃.onReal) z = _
          rw [iteratedDeriv_sub]
          · exact hCD2_m.contDiffAt.of_le (by norm_num)
          · exact (f₃.contDiff.contDiffAt).of_le (by norm_num)
        rw [hIt, ← hf, iteratedDeriv_mollifyReal_of_bounded hδ f.contDiff hBd 2 le_rfl z, hf, mollifyReal]
        have hInt1 : Integrable (fun y => mollifyKernel δ y * iteratedDeriv 2 f₃.onReal (z - y)) := by
          refine (mollifyKernel_integrable hδ).mul_const ‖f₃‖ |>.mono' ?_ ?_
          · exact ((contDiff_mollifyKernel δ).continuous.mul
              ((f₃.contDiff.continuous_iteratedDeriv 2 (by norm_num)).comp
                (continuous_const.sub continuous_id))).aestronglyMeasurable
          · exact Filter.Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
              exact mul_le_mul_of_nonneg_left
                (f₃.abs_iteratedDeriv_le (by norm_num) (z - y)) (mollifyKernel_nonneg hδ y)
        have hZ : iteratedDeriv 2 f₃.onReal z =
            ∫ y, mollifyKernel δ y * iteratedDeriv 2 f₃.onReal z := by
          rw [MeasureTheory.integral_mul_const, integral_mollifyKernel hδ, one_mul]
        rw [hZ, ← MeasureTheory.integral_sub hInt1 ((mollifyKernel_integrable hδ).mul_const _)]
        have hSubEq : (fun y => mollifyKernel δ y * iteratedDeriv 2 f₃.onReal (z - y) -
              mollifyKernel δ y * iteratedDeriv 2 f₃.onReal z) =
            fun y => mollifyKernel δ y * (iteratedDeriv 2 f₃.onReal (z - y) - iteratedDeriv 2 f₃.onReal z) := by
          ext y; ring
        rw [hSubEq]
        have hSubInt : Integrable (fun y => mollifyKernel δ y *
            (iteratedDeriv 2 f₃.onReal (z - y) - iteratedDeriv 2 f₃.onReal z)) :=
          (hInt1.sub ((mollifyKernel_integrable hδ).mul_const _)).congr
            (Filter.Eventually.of_forall fun y => by dsimp; ring)
        have hPt : ∀ y, ‖mollifyKernel δ y *
              (iteratedDeriv 2 f₃.onReal (z - y) - iteratedDeriv 2 f₃.onReal z)‖ ≤
            mollifyKernel δ y * (δ * ‖f₃‖) := fun y => by
          by_cases hy : y ∈ Icc (-δ) δ
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
            refine mul_le_mul_of_nonneg_left ((hMvt (by norm_num) z y).trans ?_)
              (mollifyKernel_nonneg hδ y)
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (abs_le.mpr hy) (norm_nonneg _)
          · rw [mollifyKernel_eq_zero_of_not_mem hδ hy, zero_mul, zero_mul, norm_zero]
        have hAbs := (MeasureTheory.norm_integral_le_integral_norm _).trans
          (MeasureTheory.integral_mono hSubInt.norm ((mollifyKernel_integrable hδ).mul_const _) hPt)
        rw [MeasureTheory.integral_mul_const, integral_mollifyKernel hδ, one_mul, Real.norm_eq_abs] at hAbs
        exact hAbs
      exact (abs_sub _ _).trans (by linarith [hD x, hD x'])
    have hBound2 : |iteratedDeriv 2 (mollifyLineHolder hσ₀ hσ₁ hδ f - f).onReal x -
        iteratedDeriv 2 (mollifyLineHolder hσ₀ hσ₁ hδ f - f).onReal x'| ≤
        2 * ‖f₃‖ * |x - x'| := by
      have hIt : ∀ z, iteratedDeriv 2 (mollifyLineHolder hσ₀ hσ₁ hδ f - f).onReal z =
          mollifyReal δ (iteratedDeriv 2 f₃.onReal) z - iteratedDeriv 2 f₃.onReal z := fun z => by
        rw [hEq]
        change iteratedDeriv 2 (mollifyReal δ f₃.onReal - f₃.onReal) z = _
        rw [iteratedDeriv_sub]
        · rw [← hf, iteratedDeriv_mollifyReal_of_bounded hδ f.contDiff hBd 2 le_rfl z, hf]
        · exact hCD2_m.contDiffAt.of_le (by norm_num)
        · exact (f₃.contDiff.contDiffAt).of_le (by norm_num)
      rw [hIt x, hIt x']
      have h1 : |mollifyReal δ (iteratedDeriv 2 f₃.onReal) x -
          mollifyReal δ (iteratedDeriv 2 f₃.onReal) x'| ≤ ‖f₃‖ * |x - x'| := by
        rw [mollifyReal, mollifyReal]
        have hInt : ∀ t, Integrable (fun y => mollifyKernel δ y * iteratedDeriv 2 f₃.onReal (t - y)) := fun t => by
          refine (mollifyKernel_integrable hδ).mul_const ‖f₃‖ |>.mono' ?_ ?_
          · exact ((contDiff_mollifyKernel δ).continuous.mul
              ((f₃.contDiff.continuous_iteratedDeriv 2 (by norm_num)).comp
                (continuous_const.sub continuous_id))).aestronglyMeasurable
          · exact Filter.Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
              exact mul_le_mul_of_nonneg_left
                (f₃.abs_iteratedDeriv_le (by norm_num) (t - y)) (mollifyKernel_nonneg hδ y)
        rw [← MeasureTheory.integral_sub (hInt x) (hInt x')]
        have hSubEq : (fun y => mollifyKernel δ y * iteratedDeriv 2 f₃.onReal (x - y) -
              mollifyKernel δ y * iteratedDeriv 2 f₃.onReal (x' - y)) =
            fun y => mollifyKernel δ y *
              (iteratedDeriv 2 f₃.onReal (x - y) - iteratedDeriv 2 f₃.onReal (x' - y)) := by
          ext y; ring
        rw [hSubEq]
        have hSubInt : Integrable (fun y => mollifyKernel δ y *
            (iteratedDeriv 2 f₃.onReal (x - y) - iteratedDeriv 2 f₃.onReal (x' - y))) :=
          ((hInt x).sub (hInt x')).congr (Filter.Eventually.of_forall fun y => by dsimp; ring)
        have hPt : ∀ y, ‖mollifyKernel δ y *
              (iteratedDeriv 2 f₃.onReal (x - y) - iteratedDeriv 2 f₃.onReal (x' - y))‖ ≤
            mollifyKernel δ y * (‖f₃‖ * |x - x'|) := fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
          refine mul_le_mul_of_nonneg_left ?_ (mollifyKernel_nonneg hδ y)
          have hStep := hMvt (by norm_num : 2 ≤ 2) (x' - y) (x' - x)
          rw [show (x' - y) - (x' - x) = x - y by ring, show |x' - x| = |x - x'| by rw [abs_sub_comm]] at hStep
          exact hStep
        have hAbs := (MeasureTheory.norm_integral_le_integral_norm _).trans
          (MeasureTheory.integral_mono hSubInt.norm ((mollifyKernel_integrable hδ).mul_const _) hPt)
        rw [MeasureTheory.integral_mul_const, integral_mollifyKernel hδ, one_mul, Real.norm_eq_abs] at hAbs
        exact hAbs
      have h2 : |iteratedDeriv 2 f₃.onReal x - iteratedDeriv 2 f₃.onReal x'| ≤ ‖f₃‖ * |x - x'| := by
        have hStep := hMvt (by norm_num : 2 ≤ 2) x' (x' - x)
        rw [show x' - (x' - x) = x by ring, show |x' - x| = |x - x'| by rw [abs_sub_comm]] at hStep
        exact hStep
      have hTri : |(mollifyReal δ (iteratedDeriv 2 f₃.onReal) x - iteratedDeriv 2 f₃.onReal x) -
            (mollifyReal δ (iteratedDeriv 2 f₃.onReal) x' - iteratedDeriv 2 f₃.onReal x')| ≤
          |mollifyReal δ (iteratedDeriv 2 f₃.onReal) x - mollifyReal δ (iteratedDeriv 2 f₃.onReal) x'| +
            |iteratedDeriv 2 f₃.onReal x - iteratedDeriv 2 f₃.onReal x'| := by
        rw [show (mollifyReal δ (iteratedDeriv 2 f₃.onReal) x - iteratedDeriv 2 f₃.onReal x) -
            (mollifyReal δ (iteratedDeriv 2 f₃.onReal) x' - iteratedDeriv 2 f₃.onReal x') =
          (mollifyReal δ (iteratedDeriv 2 f₃.onReal) x - mollifyReal δ (iteratedDeriv 2 f₃.onReal) x') -
            (iteratedDeriv 2 f₃.onReal x - iteratedDeriv 2 f₃.onReal x') by ring]
        exact abs_sub _ _
      exact hTri.trans (by linarith)
    by_cases hCase : δ ≤ |x - x'|
    · have hPow : δ ^ σ ≤ |x - x'| ^ σ := Real.rpow_le_rpow hδ.le hCase hσ₀
      have hDiv : δ = δ ^ (1 - σ) * δ ^ σ := by
        rw [← Real.rpow_add hδ, sub_add_cancel, Real.rpow_one]
      calc
        _ ≤ 2 * (δ * ‖f₃‖) := hBound1
        _ = (2 * δ ^ (1 - σ) * ‖f₃‖) * δ ^ σ := by (conv_lhs => rw [hDiv]); ring
        _ ≤ (2 * δ ^ (1 - σ) * ‖f₃‖) * |x - x'| ^ σ := by gcongr
    · push Not at hCase
      have hAbsPos : 0 < |x - x'| := abs_pos.mpr (sub_ne_zero.mpr hxx')
      have hPow : |x - x'| ^ (1 - σ) ≤ δ ^ (1 - σ) :=
        Real.rpow_le_rpow hAbsPos.le hCase.le (by linarith)
      have hDiv : |x - x'| = |x - x'| ^ (1 - σ) * |x - x'| ^ σ := by
        rw [← Real.rpow_add hAbsPos, sub_add_cancel, Real.rpow_one]
      calc
        _ ≤ 2 * ‖f₃‖ * |x - x'| := hBound2
        _ = (2 * |x - x'| ^ (1 - σ) * ‖f₃‖) * |x - x'| ^ σ := by (conv_lhs => rw [hDiv]); ring
        _ ≤ (2 * δ ^ (1 - σ) * ‖f₃‖) * |x - x'| ^ σ := by gcongr
  have hEqOfBounds : mollifyLineHolder hσ₀ hσ₁ hδ f - f =
      LineHolderProfile.ofBounds hDiffCD (B := fun _ => δ ^ (1 - σ) * ‖f₃‖)
        (by positivity) hJet hInc := lineHolder_eq_of_onReal rfl
  rw [hEqOfBounds]
  refine (LineHolderProfile.norm_ofBounds_le hDiffCD (B := fun _ => δ ^ (1 - σ) * ‖f₃‖)
    (by positivity) hJet hInc).trans_eq ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring

private lemma c2_mollifyLineHolder_two_sub_le {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (_hδ₁ : δ ≤ 1) (g : LineHolderProfile 2 σ) :
    (∀ z, |mollifyReal δ g.onReal z - g.onReal z| ≤ δ * ‖g‖) ∧
    (∀ z, |deriv (mollifyReal δ g.onReal - g.onReal) z| ≤ δ * ‖g‖) ∧
    (∀ z, |iteratedDeriv 2 (mollifyReal δ g.onReal - g.onReal) z| ≤ δ ^ σ * ‖g‖) := by
  have hBd : ∃ C, ∀ j ≤ 2, ∀ x, |iteratedDeriv j g.onReal x| ≤ C :=
    ⟨‖g‖, fun j hj x => g.abs_iteratedDeriv_le hj x⟩
  have hMvt : ∀ {j : ℕ} (hj : j ≤ 1) (z y : ℝ),
      |iteratedDeriv j g.onReal (z - y) - iteratedDeriv j g.onReal z| ≤ ‖g‖ * |y| := by
    intro j hj z y
    have hDiff : Differentiable ℝ (iteratedDeriv j g.onReal) :=
      g.contDiff.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < 2))
    have hBound : ∀ x, ‖deriv (iteratedDeriv j g.onReal) x‖ ≤ ‖g‖ := fun x => by
      rw [← iteratedDeriv_succ, Real.norm_eq_abs]
      exact g.abs_iteratedDeriv_le (Nat.succ_le_of_lt (Nat.lt_succ_of_le hj)) x
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hDiff.differentiableAt)
      (fun x _ => hBound x) convex_univ (Set.mem_univ (z - y)) (Set.mem_univ z)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show z - (z - y) = y by ring, abs_sub_comm] at hLip
    exact hLip
  have hCD2_g : ContDiff ℝ 2 (mollifyReal δ g.onReal) := by
    rw [← mollifyLineHolder_onReal hσ₀ hσ₁ hδ g]
    exact (mollifyLineHolder hσ₀ hσ₁ hδ g).contDiff
  have hGen : ∀ {j : ℕ} (hj : j ≤ 2) {B : ℝ},
      (∀ z y, y ∈ Icc (-δ) δ → |iteratedDeriv j g.onReal (z - y) - iteratedDeriv j g.onReal z| ≤ B) →
      ∀ z, |iteratedDeriv j (mollifyReal δ g.onReal - g.onReal) z| ≤ B := by
    intro j hj B hB z
    have hIt : iteratedDeriv j (mollifyReal δ g.onReal - g.onReal) z =
        iteratedDeriv j (mollifyReal δ g.onReal) z - iteratedDeriv j g.onReal z := by
      rw [iteratedDeriv_sub]
      · exact hCD2_g.contDiffAt.of_le (by exact_mod_cast hj)
      · exact (g.contDiff.contDiffAt).of_le (by exact_mod_cast hj)
    rw [hIt, iteratedDeriv_mollifyReal_of_bounded hδ g.contDiff hBd j hj z, mollifyReal]
    have hInt1 : Integrable (fun y => mollifyKernel δ y * iteratedDeriv j g.onReal (z - y)) := by
      refine (mollifyKernel_integrable hδ).mul_const ‖g‖ |>.mono' ?_ ?_
      · exact ((contDiff_mollifyKernel δ).continuous.mul
          ((g.contDiff.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
          exact mul_le_mul_of_nonneg_left (g.abs_iteratedDeriv_le hj (z - y))
            (mollifyKernel_nonneg hδ y)
    have hZ : iteratedDeriv j g.onReal z =
        ∫ y, mollifyKernel δ y * iteratedDeriv j g.onReal z := by
      rw [MeasureTheory.integral_mul_const, integral_mollifyKernel hδ, one_mul]
    rw [hZ, ← MeasureTheory.integral_sub hInt1 ((mollifyKernel_integrable hδ).mul_const _)]
    have hSubEq : (fun y => mollifyKernel δ y * iteratedDeriv j g.onReal (z - y) -
          mollifyKernel δ y * iteratedDeriv j g.onReal z) =
        fun y => mollifyKernel δ y * (iteratedDeriv j g.onReal (z - y) - iteratedDeriv j g.onReal z) := by
      ext y; ring
    rw [hSubEq]
    have hSubInt : Integrable (fun y => mollifyKernel δ y *
        (iteratedDeriv j g.onReal (z - y) - iteratedDeriv j g.onReal z)) :=
      (hInt1.sub ((mollifyKernel_integrable hδ).mul_const _)).congr
        (Filter.Eventually.of_forall fun y => by dsimp; ring)
    have hPt : ∀ y, ‖mollifyKernel δ y *
          (iteratedDeriv j g.onReal (z - y) - iteratedDeriv j g.onReal z)‖ ≤
        mollifyKernel δ y * B := fun y => by
      by_cases hy : y ∈ Icc (-δ) δ
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
        exact mul_le_mul_of_nonneg_left (hB z y hy) (mollifyKernel_nonneg hδ y)
      · rw [mollifyKernel_eq_zero_of_not_mem hδ hy, zero_mul, zero_mul, norm_zero]
    have hAbs := (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hSubInt.norm ((mollifyKernel_integrable hδ).mul_const _) hPt)
    rw [MeasureTheory.integral_mul_const, integral_mollifyKernel hδ, one_mul, Real.norm_eq_abs] at hAbs
    exact hAbs
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have hG0 := hGen (j := 0) (by norm_num) (fun z y hy =>
      (hMvt (by norm_num) z y).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (abs_le.mpr hy) (norm_nonneg _))) z
    simpa only [iteratedDeriv_zero, Pi.sub_apply] using hG0
  · have hG1 := hGen (j := 1) (by norm_num) (fun z y hy =>
      (hMvt (by norm_num) z y).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (abs_le.mpr hy) (norm_nonneg _))) z
    simpa only [iteratedDeriv_one] using hG1
  · refine hGen (j := 2) le_rfl (fun z y hy => ?_) z
    have hStep := g.abs_topJet_sub_le (z - y) z
    rw [show (z - y) - z = -y by ring, abs_neg] at hStep
    exact hStep.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hy) hσ₀)
        (norm_nonneg _))

private def translateReal (t : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  f (z - t)

private lemma iteratedDeriv_translateReal (j : ℕ) (t : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    iteratedDeriv j (translateReal t f) z = iteratedDeriv j f (z - t) := by
  have hEq : translateReal t f = fun x => f (x + (-t)) := by
    ext x; simp [translateReal, sub_eq_add_neg]
  rw [hEq, iteratedDeriv_comp_add_const, sub_eq_add_neg]

private noncomputable def translateLineHolder {k : ℕ} {σ : ℝ} (_hσ₀ : 0 ≤ σ) (_hσ₁ : σ ≤ 1)
    (t : ℝ) (f : LineHolderProfile k σ) : LineHolderProfile k σ :=
  let hCD : ContDiff ℝ k (translateReal t f.onReal) :=
    f.contDiff.comp (contDiff_id.sub contDiff_const)
  LineHolderProfile.ofBounds hCD (norm_nonneg f)
    (fun j hj z => by
      rw [iteratedDeriv_translateReal]
      exact f.abs_iteratedDeriv_le hj (z - t))
    (fun x y => by
      rw [iteratedDeriv_translateReal, iteratedDeriv_translateReal,
        show x - y = (x - t) - (y - t) by ring]
      exact f.abs_topJet_sub_le (x - t) (y - t))

private lemma translateLineHolder_onReal {k : ℕ} {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (t : ℝ) (f : LineHolderProfile k σ) :
    (translateLineHolder hσ₀ hσ₁ t f).onReal = translateReal t f.onReal :=
  rfl

private lemma norm_translateLineHolder {k : ℕ} {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (t : ℝ) (f : LineHolderProfile k σ) :
    ‖translateLineHolder hσ₀ hσ₁ t f‖ = ‖f‖ := by
  rw [LineHolderProfile.norm_eq, LineHolderProfile.norm_eq, translateLineHolder_onReal]
  refine congrArg ENNReal.toReal ?_
  unfold lineHolderENorm
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold lineJetESup
    refine le_antisymm ?_ ?_
    · refine iSup_le fun x => ?_
      rw [iteratedDeriv_translateReal]
      exact le_iSup (fun y : ℝ => ENNReal.ofReal |iteratedDeriv j f.onReal y|) (x - t)
    · refine iSup_le fun y => ?_
      have h1 := le_iSup (fun x : ℝ => ENNReal.ofReal |iteratedDeriv j (translateReal t f.onReal) x|) (y + t)
      rwa [iteratedDeriv_translateReal, add_sub_cancel_right] at h1
  · unfold lineHolderIncrementESup
    refine le_antisymm ?_ ?_
    · refine iSup_le fun x => iSup_le fun y => ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [ite_eq_right hxy, iteratedDeriv_translateReal, iteratedDeriv_translateReal]
        have hne : x - t ≠ y - t := fun h => hxy (by linarith)
        have h1 := le_iSup (fun a : ℝ => ⨆ b : ℝ, if a = b then (0 : ℝ≥0∞) else
          ENNReal.ofReal (|iteratedDeriv k f.onReal a - iteratedDeriv k f.onReal b| / |a - b| ^ σ)) (x - t)
        have h2 := le_iSup (fun b : ℝ => if x - t = b then (0 : ℝ≥0∞) else
          ENNReal.ofReal (|iteratedDeriv k f.onReal (x - t) - iteratedDeriv k f.onReal b| /
            |(x - t) - b| ^ σ)) (y - t)
        rw [ite_eq_right hne, show (x - t) - (y - t) = x - y by ring] at h2
        exact h2.trans h1
    · refine iSup_le fun a => iSup_le fun b => ?_
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right hab]
        have hne : a + t ≠ b + t := fun h => hab (by linarith)
        have h1 := le_iSup (fun x : ℝ => ⨆ y : ℝ, if x = y then (0 : ℝ≥0∞) else
          ENNReal.ofReal (|iteratedDeriv k (translateReal t f.onReal) x -
            iteratedDeriv k (translateReal t f.onReal) y| / |x - y| ^ σ)) (a + t)
        have h2 := le_iSup (fun y : ℝ => if a + t = y then (0 : ℝ≥0∞) else
          ENNReal.ofReal (|iteratedDeriv k (translateReal t f.onReal) (a + t) -
            iteratedDeriv k (translateReal t f.onReal) y| / |(a + t) - y| ^ σ)) (b + t)
        have h12 := h2.trans h1
        rw [ite_eq_right hne, iteratedDeriv_translateReal, iteratedDeriv_translateReal,
          add_sub_cancel_right, add_sub_cancel_right, show (a + t) - (b + t) = a - b by ring] at h12
        exact h12

private noncomputable def translateWindow {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {t : ℝ} (ht : R + |t| ≤ M + 1) (f : LineSupportedHolderProfile 2 σ R) :
    WindowPerturbation σ M :=
  ⟨translateLineHolder hσ₀ hσ₁ t f.val, fun z hz => by
    change f.onReal (z - t) = 0
    refine f.zero_of_not_mem fun hMem => hz ?_
    have hAbs := abs_le.mpr hMem
    have htB := abs_le.mp (le_trans le_rfl (by linarith only [ht] : |t| ≤ M + 1 - R))
    exact ⟨by linarith [hMem.1, htB.1], by linarith [hMem.2, htB.2]⟩⟩

@[simp]
private lemma translateWindow_onReal {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {t : ℝ} (ht : R + |t| ≤ M + 1) (f : LineSupportedHolderProfile 2 σ R) (z : ℝ) :
    (translateWindow hσ₀ hσ₁ ht f).onReal z = f.onReal (z - t) := rfl

private lemma norm_translateWindow {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {t : ℝ} (ht : R + |t| ≤ M + 1) (f : LineSupportedHolderProfile 2 σ R) :
    ‖translateWindow hσ₀ hσ₁ ht f‖ = ‖f‖ :=
  norm_translateLineHolder hσ₀ hσ₁ t f.val

private noncomputable def derivWindow {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hRM : R ≤ M + 1) (g : LineSupportedHolderProfile 2 σ R)
    (hg4 : ContDiff ℝ 4 g.onReal)
    (hBd4 : ∃ C : ℝ, ∀ j ≤ 4, ∀ z : ℝ, |iteratedDeriv j g.onReal z| ≤ C) :
    WindowPerturbation σ M :=
  let C := hBd4.choose
  have hC : ∀ j ≤ 4, ∀ z : ℝ, |iteratedDeriv j g.onReal z| ≤ C := hBd4.choose_spec
  have hCnn : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by norm_num) 0)
  let hCD : ContDiff ℝ 2 (deriv g.onReal) :=
    (contDiff_succ_iff_deriv.mp (hg4.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))).2.2
  let hBound : ∀ j ≤ 2, ∀ z : ℝ, |iteratedDeriv j (deriv g.onReal) z| ≤ C := fun j hj z => by
    rw [← iteratedDeriv_succ']
    exact hC (j + 1) (Nat.succ_le_succ (hj.trans (by norm_num))) z
  let hInc : ∀ x y : ℝ,
      |iteratedDeriv 2 (deriv g.onReal) x - iteratedDeriv 2 (deriv g.onReal) y| ≤
        (2 * C) * |x - y| ^ σ := fun x y => by
    by_cases hxy : x = y
    · subst hxy; simp only [sub_self, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    have h1 : |iteratedDeriv 2 (deriv g.onReal) x - iteratedDeriv 2 (deriv g.onReal) y| ≤ 2 * C := by
      have hx := hBound 2 le_rfl x
      have hy := hBound 2 le_rfl y
      exact (abs_sub _ _).trans (by linarith)
    have h2 : |iteratedDeriv 2 (deriv g.onReal) x - iteratedDeriv 2 (deriv g.onReal) y| ≤
        C * |x - y| := by
      have hEq3 : iteratedDeriv 2 (deriv g.onReal) = iteratedDeriv 3 g.onReal := by
        ext z; rw [← iteratedDeriv_succ']
      rw [hEq3]
      have hDiff3 : Differentiable ℝ (iteratedDeriv 3 g.onReal) :=
        hg4.differentiable_iteratedDeriv 3 (by norm_num)
      have hB3 : ∀ z, ‖deriv (iteratedDeriv 3 g.onReal) z‖ ≤ C := fun z => by
        rw [← iteratedDeriv_succ (n := 3), Real.norm_eq_abs]
        exact hC 4 le_rfl z
      simpa only [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hDiff3.differentiableAt)
          (fun z _ => hB3 z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    by_cases hCase : 1 ≤ |x - y|
    · have hPow : 1 ≤ |x - y| ^ σ := Real.one_le_rpow hCase hσ₀
      calc
        _ ≤ 2 * C := h1
        _ = (2 * C) * 1 := (mul_one _).symm
        _ ≤ (2 * C) * |x - y| ^ σ := mul_le_mul_of_nonneg_left hPow (by positivity)
    · push Not at hCase
      have hAbsPos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
      have hPow : |x - y| ≤ |x - y| ^ σ := by
        conv_lhs => rw [← Real.rpow_one |x - y|]
        exact Real.rpow_le_rpow_of_exponent_ge hAbsPos hCase.le hσ₁
      calc
        _ ≤ C * |x - y| := h2
        _ ≤ C * |x - y| ^ σ := mul_le_mul_of_nonneg_left hPow hCnn
        _ ≤ (2 * C) * |x - y| ^ σ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hAbsPos.le _)
  ⟨LineHolderProfile.ofBounds hCD (by positivity) hBound hInc, fun z hz => by
    change (LineHolderProfile.ofBounds hCD (by positivity) hBound hInc).onReal z = 0
    rw [LineHolderProfile.ofBounds_onReal]
    have hNh : (Icc (-R) R)ᶜ ∈ 𝓝 z :=
      isClosed_Icc.isOpen_compl.mem_nhds fun hMem =>
        hz ⟨by linarith [hMem.1, hRM], by linarith [hMem.2, hRM]⟩
    have hEv : g.onReal =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem hNh fun y hy =>
      g.zero_of_not_mem hy
    rw [hEv.deriv_eq]
    change deriv (fun _ => (0 : ℝ)) z = 0
    simp⟩

@[simp]
private lemma derivWindow_onReal {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hRM : R ≤ M + 1) (g : LineSupportedHolderProfile 2 σ R)
    (hg4 : ContDiff ℝ 4 g.onReal)
    (hBd4 : ∃ C : ℝ, ∀ j ≤ 4, ∀ z : ℝ, |iteratedDeriv j g.onReal z| ≤ C) (z : ℝ) :
    (derivWindow hσ₀ hσ₁ hRM g hg4 hBd4).onReal z = deriv g.onReal z :=
  rfl

private noncomputable def translateWindowPath {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hRM : R + 1 / 4 ≤ M + 1) (g : LineSupportedHolderProfile 2 σ R) (t : ℝ) :
    WindowPerturbation σ M :=
  if ht : |t| ≤ 1 / 4 then
    translateWindow hσ₀ hσ₁ (by linarith only [hRM, ht] : R + |t| ≤ M + 1) g
  else 0

private lemma translateWindowPath_eq {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hRM : R + 1 / 4 ≤ M + 1) (g : LineSupportedHolderProfile 2 σ R)
    {t : ℝ} (ht : |t| ≤ 1 / 4) :
    translateWindowPath hσ₀ hσ₁ hRM g t =
      translateWindow hσ₀ hσ₁ (by linarith only [hRM, ht] : R + |t| ≤ M + 1) g := by
  dsimp only [translateWindowPath]
  split_ifs
  · rfl
  · exact False.elim (‹¬ |t| ≤ 1 / 4› ht)

private lemma hasDerivAt_translateWindowPath {σ M R : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hRM : R + 1 / 4 ≤ M + 1) (g : LineSupportedHolderProfile 2 σ R)
    (hg4 : ContDiff ℝ 4 g.onReal)
    (hBd4 : ∃ C : ℝ, ∀ j ≤ 4, ∀ z : ℝ, |iteratedDeriv j g.onReal z| ≤ C) :
    HasDerivAt (translateWindowPath hσ₀.le hσ₁.le hRM g)
      (-(derivWindow hσ₀.le hσ₁.le (by linarith only [hRM]) g hg4 hBd4)) 0 := by
  obtain ⟨C, hC⟩ := hBd4
  have hCnn : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by norm_num) 0)
  let K := max C 1
  have hK : 1 ≤ K := le_max_right _ _
  have hCK : ∀ j ≤ 4, ∀ z : ℝ, |iteratedDeriv j g.onReal z| ≤ K := fun j hj z =>
    (hC j hj z).trans (le_max_left _ _)
  let dW : WindowPerturbation σ M := derivWindow hσ₀.le hσ₁.le (by linarith only [hRM]) g hg4 ⟨C, hC⟩
  let φ := translateWindowPath hσ₀.le hσ₁.le hRM g
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  let r₀ : ℝ := min (1 / 4 : ℝ) ((ε / (6 * K)) ^ (1 / (1 - σ)))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨r₀, hr₀, fun {h} hh0 hh => ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  have hh_lt : |h| < r₀ := hh
  have hh_abs : |h| ≤ 1 / 4 := hh_lt.le.trans (min_le_left _ _)
  have hh_le1 : |h| ≤ 1 := hh_abs.trans (by norm_num)
  have h0_abs : |(0 : ℝ)| ≤ 1 / 4 := by norm_num
  have hHpos : 0 < |h| := abs_pos.mpr hh0
  rw [dist_eq_norm, zero_add]
  have hSlopeNorm : ‖h⁻¹ • (φ h - φ 0) - (-dW)‖ ≤ 5 * K * |h| ^ (1 - σ) := by
    let err : LineHolderProfile 2 σ := (h⁻¹ • (φ h - φ 0) - (-dW)).val
    change ‖err‖ ≤ 5 * K * |h| ^ (1 - σ)
    have herr_onReal : err.onReal =
        fun z => h⁻¹ * (g.onReal (z - h) - g.onReal z) + deriv g.onReal z := by
      ext z
      change h⁻¹ * ((φ h).onReal z - (φ 0).onReal z) - (-(dW.onReal z)) = _
      rw [show φ h = translateWindow hσ₀.le hσ₁.le (by linarith only [hRM, hh_abs]) g from
          translateWindowPath_eq hσ₀.le hσ₁.le hRM g hh_abs,
        show φ 0 = translateWindow hσ₀.le hσ₁.le (by simp; linarith only [hRM]) g from
          translateWindowPath_eq hσ₀.le hσ₁.le hRM g h0_abs]
      simp [translateWindow_onReal, dW, derivWindow_onReal, sub_zero, sub_neg_eq_add]
    have hMvt : ∀ {j : ℕ} (hj : j ≤ 2) (z : ℝ),
        |iteratedDeriv j err.onReal z| ≤ K * |h| := by
      intro j hj z
      have hIt : iteratedDeriv j err.onReal z =
          h⁻¹ * (iteratedDeriv j g.onReal (z - h) - iteratedDeriv j g.onReal z) +
            iteratedDeriv (j + 1) g.onReal z := by
        rw [herr_onReal]
        have hTransCD : ContDiff ℝ 2 (fun t => g.onReal (t - h)) :=
          g.val.contDiff.comp (contDiff_id.sub contDiff_const)
        have hSubCD : ContDiff ℝ 2 (fun t => g.onReal (t - h) - g.onReal t) :=
          hTransCD.sub g.val.contDiff
        have h1 : ContDiff ℝ 2 (fun t => h⁻¹ * (g.onReal (t - h) - g.onReal t)) :=
          contDiff_const.mul hSubCD
        have h2 : ContDiff ℝ 2 (deriv g.onReal) :=
          (contDiff_succ_iff_deriv.mp (hg4.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))).2.2
        change iteratedDeriv j ((fun t => h⁻¹ * (g.onReal (t - h) - g.onReal t)) + deriv g.onReal) z = _
        rw [iteratedDeriv_add (h1.contDiffAt.of_le (by exact_mod_cast hj))
          (h2.contDiffAt.of_le (by exact_mod_cast hj))]
        have hgCD : ContDiff ℝ 2 g.onReal := g.val.contDiff
        have hMulC : iteratedDeriv j (fun t => h⁻¹ * (g.onReal (t - h) - g.onReal t)) z =
            h⁻¹ * (iteratedDeriv j g.onReal (z - h) - iteratedDeriv j g.onReal z) := by
          rw [iteratedDeriv_const_mul h⁻¹ (hSubCD.contDiffAt.of_le (by exact_mod_cast hj))]
          congr 1
          change iteratedDeriv j ((fun t => g.onReal (t - h)) - g.onReal) z = _
          rw [iteratedDeriv_sub (hTransCD.contDiffAt.of_le (by exact_mod_cast hj))
            (hgCD.contDiffAt.of_le (by exact_mod_cast hj)),
            show iteratedDeriv j (fun t => g.onReal (t - h)) z = iteratedDeriv j g.onReal (z - h) from
              iteratedDeriv_translateReal j h g.onReal z]
        rw [hMulC, ← iteratedDeriv_succ']
      rw [hIt]
      let ψ : ℝ → ℝ := fun s =>
        iteratedDeriv j g.onReal (z - s) + s * iteratedDeriv (j + 1) g.onReal z
      have hψDiff : ∀ s : ℝ, HasDerivAt ψ
          (-iteratedDeriv (j + 1) g.onReal (z - s) + iteratedDeriv (j + 1) g.onReal z) s := fun s => by
        have hD1 : HasDerivAt (fun t => iteratedDeriv j g.onReal (z - t))
            (-iteratedDeriv (j + 1) g.onReal (z - s)) s := by
          have hgD := (hg4.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < 4))).differentiableAt
            (x := z - s) |>.hasDerivAt
          have hSub : HasDerivAt (fun t => z - t) (-1) s := (hasDerivAt_id s).const_sub z
          simpa only [Function.comp_def, id_eq, ← iteratedDeriv_succ, mul_neg_one] using hgD.comp s hSub
        have hD2 : HasDerivAt (fun t => t * iteratedDeriv (j + 1) g.onReal z)
            (iteratedDeriv (j + 1) g.onReal z) s := by
          simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const _
        exact hD1.add hD2
      have hψBound : ∀ s ∈ uIcc (0 : ℝ) h,
          ‖-iteratedDeriv (j + 1) g.onReal (z - s) + iteratedDeriv (j + 1) g.onReal z‖ ≤
            K * |h| := fun s hs => by
        have hDiff1 : Differentiable ℝ (iteratedDeriv (j + 1) g.onReal) :=
          hg4.differentiable_iteratedDeriv (j + 1) (by exact_mod_cast (by omega : j + 1 < 4))
        have hB1 : ∀ y, ‖deriv (iteratedDeriv (j + 1) g.onReal) y‖ ≤ K := fun y => by
          rw [← iteratedDeriv_succ, Real.norm_eq_abs]
          exact hCK (j + 2) (by omega) y
        have hLip := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => hDiff1.differentiableAt)
          (fun y _ => hB1 y) convex_univ (Set.mem_univ z) (Set.mem_univ (z - s))
        rw [Real.norm_eq_abs, Real.norm_eq_abs, show (z - s) - z = -s by ring, abs_neg] at hLip
        rw [Real.norm_eq_abs, show -iteratedDeriv (j + 1) g.onReal (z - s) +
            iteratedDeriv (j + 1) g.onReal z =
            -(iteratedDeriv (j + 1) g.onReal (z - s) - iteratedDeriv (j + 1) g.onReal z) by ring,
          abs_neg]
        have hsAbs : |s| ≤ |h| := by
          rcases hs with ⟨hs1, hs2⟩
          rw [abs_le]
          exact ⟨by linarith only [hs1, le_min (neg_nonpos.mpr (abs_nonneg h)) (neg_abs_le h)],
            by linarith only [hs2, max_le (abs_nonneg h) (le_abs_self h)]⟩
        exact hLip.trans (mul_le_mul_of_nonneg_left hsAbs (by positivity))
      have hMvtψ := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s _ => (hψDiff s).differentiableAt)
        (fun s hs => by
          rw [(hψDiff s).deriv]
          exact hψBound s hs)
        (convex_uIcc 0 h) Set.left_mem_uIcc Set.right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hMvtψ
      have hEqψ : ψ h - ψ 0 = (iteratedDeriv j g.onReal (z - h) - iteratedDeriv j g.onReal z) +
          h * iteratedDeriv (j + 1) g.onReal z := by
        dsimp [ψ]; ring
      have hMul : h⁻¹ * (iteratedDeriv j g.onReal (z - h) - iteratedDeriv j g.onReal z) +
          iteratedDeriv (j + 1) g.onReal z = h⁻¹ * (ψ h - ψ 0) := by
        rw [hEqψ, mul_add, ← mul_assoc, inv_mul_cancel₀ hh0, one_mul]
      rw [hMul, abs_mul, abs_inv]
      calc
        |h|⁻¹ * |ψ h - ψ 0| ≤ |h|⁻¹ * (K * |h| * |h|) := mul_le_mul_of_nonneg_left hMvtψ (by positivity)
        _ = K * |h| := by field_simp [hHpos.ne']
    have hInc : ∀ x y : ℝ,
        |iteratedDeriv 2 err.onReal x - iteratedDeriv 2 err.onReal y| ≤
          (2 * K * |h| ^ (1 - σ)) * |x - y| ^ σ := fun x y => by
      by_cases hxy : x = y
      · subst hxy; simp only [sub_self, abs_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
      have h1 : |iteratedDeriv 2 err.onReal x - iteratedDeriv 2 err.onReal y| ≤ 2 * (K * |h|) :=
        (abs_sub _ _).trans (by linarith [hMvt (j := 2) (by norm_num) x, hMvt (j := 2) (by norm_num) y])
      have h2 : |iteratedDeriv 2 err.onReal x - iteratedDeriv 2 err.onReal y| ≤ (2 * K) * |x - y| := by
        have hEq2 : iteratedDeriv 2 err.onReal =
            fun z => h⁻¹ * (iteratedDeriv 2 g.onReal (z - h) - iteratedDeriv 2 g.onReal z) +
              iteratedDeriv 3 g.onReal z := by
          ext z
          rw [herr_onReal]
          have hgCD2 : ContDiff ℝ 2 g.onReal := g.val.contDiff
          have hTransCD2 : ContDiff ℝ 2 (fun t => g.onReal (t - h)) :=
            g.val.contDiff.comp (contDiff_id.sub contDiff_const)
          have hSubCD2 : ContDiff ℝ 2 (fun t => g.onReal (t - h) - g.onReal t) :=
            hTransCD2.sub g.val.contDiff
          have h1c : ContDiff ℝ 2 (fun t => h⁻¹ * (g.onReal (t - h) - g.onReal t)) :=
            contDiff_const.mul hSubCD2
          have h2c : ContDiff ℝ 2 (deriv g.onReal) :=
            (contDiff_succ_iff_deriv.mp (hg4.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))).2.2
          change iteratedDeriv 2 ((fun t => h⁻¹ * (g.onReal (t - h) - g.onReal t)) + deriv g.onReal) z = _
          rw [iteratedDeriv_add h1c.contDiffAt h2c.contDiffAt]
          have hMul2 : iteratedDeriv 2 (fun t => h⁻¹ * (g.onReal (t - h) - g.onReal t)) z =
              h⁻¹ * (iteratedDeriv 2 g.onReal (z - h) - iteratedDeriv 2 g.onReal z) := by
            rw [iteratedDeriv_const_mul h⁻¹ hSubCD2.contDiffAt]
            congr 1
            change iteratedDeriv 2 ((fun t => g.onReal (t - h)) - g.onReal) z = _
            rw [iteratedDeriv_sub hTransCD2.contDiffAt hgCD2.contDiffAt,
              show iteratedDeriv 2 (fun t => g.onReal (t - h)) z = iteratedDeriv 2 g.onReal (z - h) from
                iteratedDeriv_translateReal 2 h g.onReal z]
          rw [hMul2, ← iteratedDeriv_succ']
        have hDiff2 : ∀ z, HasDerivAt (iteratedDeriv 2 err.onReal)
            (h⁻¹ * (iteratedDeriv 3 g.onReal (z - h) - iteratedDeriv 3 g.onReal z) +
              iteratedDeriv 4 g.onReal z) z := fun z => by
          rw [hEq2]
          have hD3 : HasDerivAt (fun t => iteratedDeriv 2 g.onReal (t - h))
              (iteratedDeriv 3 g.onReal (z - h)) z := by
            have hgD := (hg4.differentiable_iteratedDeriv 2 (by norm_num)).differentiableAt (x := z - h) |>.hasDerivAt
            rw [← iteratedDeriv_succ (n := 2)] at hgD
            simpa only [Function.comp_def, id_eq, mul_one] using hgD.comp z ((hasDerivAt_id z).sub_const h)
          have hD30 : HasDerivAt (iteratedDeriv 2 g.onReal) (iteratedDeriv 3 g.onReal z) z := by
            have hgD := (hg4.differentiable_iteratedDeriv 2 (by norm_num)).differentiableAt (x := z) |>.hasDerivAt
            rwa [← iteratedDeriv_succ (n := 2)] at hgD
          have hD4 : HasDerivAt (iteratedDeriv 3 g.onReal) (iteratedDeriv 4 g.onReal z) z := by
            have hgD := (hg4.differentiable_iteratedDeriv 3 (by norm_num)).differentiableAt (x := z) |>.hasDerivAt
            rwa [← iteratedDeriv_succ (n := 3)] at hgD
          exact (((hD3.sub hD30).const_mul h⁻¹).add hD4)
        have hB2 : ∀ z, ‖deriv (iteratedDeriv 2 err.onReal) z‖ ≤ 2 * K := fun z => by
          rw [(hDiff2 z).deriv, Real.norm_eq_abs]
          have hLip3 : |iteratedDeriv 3 g.onReal (z - h) - iteratedDeriv 3 g.onReal z| ≤ K * |h| := by
            have hD3 := hg4.differentiable_iteratedDeriv 3 (by norm_num)
            have hB4 : ∀ t, ‖deriv (iteratedDeriv 3 g.onReal) t‖ ≤ K := fun t => by
              rw [← iteratedDeriv_succ, Real.norm_eq_abs]; exact hCK 4 le_rfl t
            simpa only [Real.norm_eq_abs, show (z - h) - z = -h by ring, abs_neg] using
              Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => hD3.differentiableAt)
                (fun t _ => hB4 t) convex_univ (Set.mem_univ z) (Set.mem_univ (z - h))
          calc
            |h⁻¹ * (iteratedDeriv 3 g.onReal (z - h) - iteratedDeriv 3 g.onReal z) +
                iteratedDeriv 4 g.onReal z|
                ≤ |h|⁻¹ * |iteratedDeriv 3 g.onReal (z - h) - iteratedDeriv 3 g.onReal z| +
                  |iteratedDeriv 4 g.onReal z| := (abs_add_le _ _).trans (by rw [abs_mul, abs_inv])
            _ ≤ |h|⁻¹ * (K * |h|) + K := add_le_add
                  (mul_le_mul_of_nonneg_left hLip3 (by positivity)) (hCK 4 le_rfl z)
            _ = 2 * K := by field_simp [hHpos.ne']; ring
        simpa only [Real.norm_eq_abs] using
          Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => (hDiff2 z).differentiableAt)
            (fun z _ => hB2 z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
      by_cases hCase : |h| ≤ |x - y|
      · have hPow : |h| ^ σ ≤ |x - y| ^ σ := Real.rpow_le_rpow hHpos.le hCase hσ₀.le
        have hDiv : |h| = |h| ^ (1 - σ) * |h| ^ σ := by
          rw [← Real.rpow_add hHpos, sub_add_cancel, Real.rpow_one]
        calc
          _ ≤ 2 * (K * |h|) := h1
          _ = (2 * K * |h| ^ (1 - σ)) * |h| ^ σ := by (conv_lhs => rw [hDiv]); ring
          _ ≤ (2 * K * |h| ^ (1 - σ)) * |x - y| ^ σ := by gcongr
      · push Not at hCase
        have hAbsPos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
        have hPow : |x - y| ^ (1 - σ) ≤ |h| ^ (1 - σ) :=
          Real.rpow_le_rpow hAbsPos.le hCase.le h1σ.le
        have hDiv : |x - y| = |x - y| ^ (1 - σ) * |x - y| ^ σ := by
          rw [← Real.rpow_add hAbsPos, sub_add_cancel, Real.rpow_one]
        calc
          _ ≤ (2 * K) * |x - y| := h2
          _ = (2 * K * |x - y| ^ (1 - σ)) * |x - y| ^ σ := by (conv_lhs => rw [hDiv]); ring
          _ ≤ (2 * K * |h| ^ (1 - σ)) * |x - y| ^ σ := by gcongr
    have hJet' : ∀ j ≤ 2, ∀ z : ℝ, |iteratedDeriv j err.onReal z| ≤ K * |h| ^ (1 - σ) := fun j hj z => by
      have hPow : |h| ≤ |h| ^ (1 - σ) := by
        conv_lhs => rw [← Real.rpow_one |h|]
        exact Real.rpow_le_rpow_of_exponent_ge hHpos hh_le1 (by linarith [hσ₀.le])
      exact (hMvt hj z).trans (mul_le_mul_of_nonneg_left hPow (by positivity))
    have hEqOfBounds : err = LineHolderProfile.ofBounds err.contDiff
        (B := fun _ => K * |h| ^ (1 - σ)) (H := 2 * K * |h| ^ (1 - σ))
        (by positivity) hJet' hInc := lineHolder_eq_of_onReal rfl
    rw [hEqOfBounds]
    refine (LineHolderProfile.norm_ofBounds_le err.contDiff
      (B := fun _ => K * |h| ^ (1 - σ)) (H := 2 * K * |h| ^ (1 - σ))
      (by positivity) hJet' hInc).trans_eq ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
  have hSmall : 5 * K * |h| ^ (1 - σ) < ε := by
    have hPowLt : |h| ^ (1 - σ) < ((ε / (6 * K)) ^ (1 / (1 - σ))) ^ (1 - σ) :=
      Real.rpow_lt_rpow hHpos.le (hh_lt.trans_le (min_le_right _ _)) h1σ
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1σ.ne', Real.rpow_one] at hPowLt
    calc
      5 * K * |h| ^ (1 - σ) < 5 * K * (ε / (6 * K)) := by gcongr
      _ = (5 / 6 : ℝ) * ε := by field_simp [show K ≠ 0 by linarith]
      _ < ε := by linarith
  exact hSlopeNorm.trans_lt hSmall

end SmoothMollify

section TranslationEquivariance

private def axialVec : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

@[simp]
private lemma axialVec_zero : axialVec 0 = 0 := by simp [axialVec]

@[simp]
private lemma axialVec_one : axialVec 1 = 0 := by simp [axialVec]

@[simp]
private lemma axialVec_two : axialVec 2 = 1 := by simp [axialVec]

private def shiftAx (t : ℝ) (x : Cartesian) : Cartesian := x - t • axialVec

@[simp]
private lemma shiftAx_zero (t : ℝ) (x : Cartesian) : shiftAx t x 0 = x 0 := by
  simp [shiftAx, axialVec]

@[simp]
private lemma shiftAx_one (t : ℝ) (x : Cartesian) : shiftAx t x 1 = x 1 := by
  simp [shiftAx, axialVec]

@[simp]
private lemma shiftAx_two (t : ℝ) (x : Cartesian) : shiftAx t x 2 = x 2 - t := by
  simp [shiftAx, axialVec]

private lemma continuous_shiftAx (t : ℝ) : Continuous (shiftAx t) :=
  continuous_id.sub continuous_const

private lemma shiftAx_add_neg (t : ℝ) (x : Cartesian) :
    shiftAx t (x + t • axialVec) = x := by
  ext i; fin_cases i <;> simp [shiftAx]

private lemma shiftAx_inv (t : ℝ) (y : Cartesian) :
    shiftAx t y + t • axialVec = y := by
  ext i; fin_cases i <;> simp [shiftAx]

private lemma shiftAx_mem_graphTube_iff (t : ℝ) {h h_t : ℝ → ℝ}
    (hh : ∀ z, h_t z = h (z - t)) (x : Cartesian) :
    shiftAx t x ∈ graphTube h ↔ x ∈ graphTube h_t := by
  have hT : (WithLp.toLp 2 ![shiftAx t x 0, shiftAx t x 1] : Transverse) =
      WithLp.toLp 2 ![x 0, x 1] := by
    ext i; fin_cases i <;> simp
  change ‖(WithLp.toLp 2 ![shiftAx t x 0, shiftAx t x 1] : Transverse)‖ < h (shiftAx t x 2) ↔
    ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h_t (x 2)
  rw [hT, shiftAx_two, hh]

private lemma shiftAx_mem_rampSlab_iff (t a b : ℝ) {h h_t : ℝ → ℝ}
    (hh : ∀ z, h_t z = h (z - t)) (x : Cartesian) :
    shiftAx t x ∈ Lemma02RampCancellation.rampSlab h (Icc (a - t) (b - t)) ↔
      x ∈ Lemma02RampCancellation.rampSlab h_t (Icc a b) := by
  have hT : (WithLp.toLp 2 ![shiftAx t x 0, shiftAx t x 1] : Transverse) =
      WithLp.toLp 2 ![x 0, x 1] := by
    ext i; fin_cases i <;> simp
  change (shiftAx t x 2 ∈ Icc (a - t) (b - t) ∧
      ‖(WithLp.toLp 2 ![shiftAx t x 0, shiftAx t x 1] : Transverse)‖ < h (shiftAx t x 2)) ↔
    (x 2 ∈ Icc a b ∧ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h_t (x 2))
  rw [hT, shiftAx_two, hh]
  constructor
  · rintro ⟨⟨ha, hb⟩, hlt⟩
    exact ⟨⟨by linarith, by linarith⟩, hlt⟩
  · rintro ⟨⟨ha, hb⟩, hlt⟩
    exact ⟨⟨by linarith, by linarith⟩, hlt⟩

private lemma measurePreserving_shiftAx_volume (t : ℝ) :
    MeasurePreserving (shiftAx t) volume volume :=
  measurePreserving_sub_right volume (t • axialVec)

private lemma measurePreserving_shiftAx_restrict (t : ℝ) {s s' : Set Cartesian}
    (hs : MeasurableSet s) (_hs' : MeasurableSet s')
    (hpre : shiftAx t ⁻¹' s = s') :
    MeasurePreserving (shiftAx t) (volume.restrict s') (volume.restrict s) := by
  refine ⟨(continuous_shiftAx t).measurable, ?_⟩
  have hMP := measurePreserving_shiftAx_volume t
  ext A hA
  rw [Measure.map_apply (continuous_shiftAx t).measurable hA,
    Measure.restrict_apply ((continuous_shiftAx t).measurable hA), Measure.restrict_apply hA]
  have hMap := hMP.measure_preimage (hA.inter hs).nullMeasurableSet
  rw [Set.preimage_inter, hpre] at hMap
  exact hMap

private lemma measure_rampSlab_lt_top {h : ℝ → ℝ} {a b : ℝ}
    (hUp : ∀ z, h z ≤ 11 / 10) :
    volume (Lemma02RampCancellation.rampSlab h (Icc a b)) < ⊤ := by
  let R : ℝ := 2 + max |a| |b|
  have hSub : Lemma02RampCancellation.rampSlab h (Icc a b) ⊆ Metric.closedBall (0 : Cartesian) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hTrans : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 11 / 10 :=
      hx.2.trans_le (hUp (x 2))
    have hx2 : |x 2| ≤ max |a| |b| := by
      rcases hx.1 with ⟨ha, hb⟩
      exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
        by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    have hxNormSq : ‖x‖ ^ 2 =
        ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 + |x 2| ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_two]
      simp [sq_abs]
    have hSq : ‖x‖ ^ 2 ≤ R ^ 2 := by
      rw [hxNormSq]
      have h0 : 0 ≤ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := norm_nonneg _
      have h1 : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ h0 (by linarith) 2
      have h2 : |x 2| ^ 2 ≤ (max |a| |b|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hx2 2
      have hCross : 0 ≤ 2 * 2 * max |a| |b| := by positivity
      calc
        ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 + |x 2| ^ 2 ≤ 2 ^ 2 + (max |a| |b|) ^ 2 :=
          add_le_add h1 h2
        _ ≤ (2 + max |a| |b|) ^ 2 := by linarith
    exact le_of_sq_le_sq hSq (by positivity)
  exact (measure_mono hSub).trans_lt measure_closedBall_lt_top

private lemma rotateCartesian_axialVec (φ : ℝ) : rotateCartesian φ axialVec = axialVec := by
  ext i; fin_cases i <;> simp [rotateCartesian, axialVec]

private lemma rotateCartesian_shiftAx (φ t : ℝ) (x : Cartesian) :
    shiftAx t (rotateCartesian φ x) = rotateCartesian φ (shiftAx t x) := by
  ext i; fin_cases i <;> simp [shiftAx, rotateCartesian, axialVec]

private lemma rotateCartesian_add_vec (φ : ℝ) (x y : Cartesian) :
    rotateCartesian φ (x + y) = rotateCartesian φ x + rotateCartesian φ y := by
  ext i; fin_cases i <;> simp [rotateCartesian] <;> ring

private lemma isCapillarySolution_shift {T t : ℝ} {h h_t : ℝ → ℝ}
    (hh : ∀ z, h_t z = h (z - t))
    (hc1 : ContDiff ℝ 1 h) (hc1_t : ContDiff ℝ 1 h_t)
    (hPos : ∀ z, 0 < h z)
    (hUp_t : ∀ z, h_t z ≤ 11 / 10)
    {u₁ : Cartesian → Cartesian} {A₁ : Cartesian → Cartesian →L[ℝ] Cartesian}
    {p₁ : Cartesian → ℝ} (hCap₁ : IsCapillarySolution 1 T h u₁ A₁ p₁)
    (hCont₁ : ContinuousOn u₁ (closure (graphTube h))) :
    ∃ c : ℝ,
      IsCapillarySolution 1 T h_t
        (fun x => u₁ (shiftAx t x) + c • axialVec)
        (fun x => A₁ (shiftAx t x))
        (fun x => p₁ (shiftAx t x)) ∧
      ContinuousOn (fun x => u₁ (shiftAx t x) + c • axialVec) (closure (graphTube h_t)) := by
  obtain ⟨m₁, hm₁Cont, hm₁0, hm₁AE⟩ := hCap₁.centralMean
  let c : ℝ := -m₁ (-t)
  have hPreTube : shiftAx t ⁻¹' graphTube h = graphTube h_t := by
    ext x; exact shiftAx_mem_graphTube_iff t hh x
  have hClosMap : MapsTo (shiftAx t) (closure (graphTube h_t)) (closure (graphTube h)) := by
    intro x hx
    have hSub : closure (graphTube h_t) ⊆ shiftAx t ⁻¹' closure (graphTube h) := by
      rw [← hPreTube]
      exact (continuous_shiftAx t).closure_preimage_subset (graphTube h)
    exact hSub hx
  refine ⟨c, ?_, ?_⟩
  · let u₂ : Cartesian → Cartesian := fun x => u₁ (shiftAx t x) + c • axialVec
    let A₂ : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => A₁ (shiftAx t x)
    let p₂ : Cartesian → ℝ := fun x => p₁ (shiftAx t x)
    have hMPTube : MeasurePreserving (shiftAx t) (volume.restrict (graphTube h_t))
        (volume.restrict (graphTube h)) :=
      measurePreserving_shiftAx_restrict t (isOpen_graphTube hc1.continuous).measurableSet
        (isOpen_graphTube hc1_t.continuous).measurableSet hPreTube
    refine {
      straight := by
        obtain ⟨N, hN⟩ := hCap₁.straight
        refine ⟨N + |t|, fun z hz => ?_⟩
        rw [hh]
        refine hN (z - t) ?_
        have hTri : |z| - |t| ≤ |z - t| := by
          have := abs_add_le (z - t) t
          rw [sub_add_cancel] at this
          linarith
        linarith
      weakGradient := by
        intro e ψ hψ hψc hψSupp
        obtain ⟨R, hR⟩ := hψc.isCompact.exists_bound_of_continuousOn
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.continuousOn)
        let R₀ := max 1 R
        let U := Lemma02RampCancellation.rampSlab h_t (Icc (-R₀) R₀)
        let U₀ := Lemma02RampCancellation.rampSlab h (Icc (-R₀ - t) (R₀ - t))
        have hψU : tsupport ψ ⊆ U := by
          intro x hx
          have hAx : x 2 ∈ Icc (-R₀) R₀ := by
            have hxB : |x 2| ≤ R₀ := (hR x hx).trans (le_max_right _ _)
            exact abs_le.mp hxB
          have hTube : x ∈ graphTube h_t := hψSupp hx
          exact ⟨hAx, hTube⟩
        have hU_meas : MeasurableSet U :=
          Lemma02RampCancellation.measurableSet_rampSlab hc1_t.continuous.measurable
            measurableSet_Icc
        have hU₀_meas : MeasurableSet U₀ :=
          Lemma02RampCancellation.measurableSet_rampSlab hc1.continuous.measurable
            measurableSet_Icc
        have hPreU : shiftAx t ⁻¹' U₀ = U := by
          ext x
          exact shiftAx_mem_rampSlab_iff t (-R₀) R₀ hh x
        have hMPU : MeasurePreserving (shiftAx t) (volume.restrict U) (volume.restrict U₀) :=
          measurePreserving_shiftAx_restrict t hU₀_meas hU_meas hPreU
        have hLocU₀ := hCap₁.locallyH1 (-R₀ - t) (R₀ - t)
        have huMem : MemLp (fun x => u₁ (shiftAx t x)) 2 (volume.restrict U) :=
          hLocU₀.1.comp_measurePreserving hMPU
        have hAMem : MemLp A₂ 2 (volume.restrict U) :=
          hLocU₀.2.comp_measurePreserving hMPU
        have hFinU : IsFiniteMeasure (volume.restrict U) :=
          ⟨by simpa only [Measure.restrict_apply_univ] using measure_rampSlab_lt_top hUp_t⟩
        have hConstMem : MemLp (fun _ : Cartesian => c • axialVec) 2 (volume.restrict U) :=
          memLp_const (c • axialVec)
        have hZeroMem : MemLp (fun _ : Cartesian => (0 : Cartesian →L[ℝ] Cartesian)) 2
            (volume.restrict U) :=
          memLp_const 0
        have hShiftWeak : AppA.Lemma03LocalMollify.WeakDerivative volume U
            (fun x => u₁ (shiftAx t x)) A₂ := by
          intro e₀ φ hφ hφc hφU
          let φt : Cartesian → ℝ := fun y => φ (y + t • axialVec)
          have hφtCD : ContDiff ℝ (⊤ : ℕ∞) φt :=
            hφ.comp ((contDiff_id.add contDiff_const).of_le le_top)
          have hφtComp : HasCompactSupport φt := by
            let eAdd := Homeomorph.addRight (t • axialVec)
            change HasCompactSupport (φ ∘ eAdd)
            exact hφc.comp_homeomorph eAdd
          have hφtSupp : tsupport φt ⊆ graphTube h := by
            have hSubSup : Function.support φt = shiftAx t '' Function.support φ := by
              ext y
              simp only [Function.mem_support, ne_eq, Set.mem_image, φt]
              constructor
              · intro hy
                exact ⟨y + t • axialVec, hy, shiftAx_add_neg t y⟩
              · rintro ⟨x, hx, rfl⟩
                rwa [shiftAx_inv]
            have hEqCl : tsupport φt = shiftAx t '' tsupport φ := by
              change closure (Function.support φt) = shiftAx t '' closure (Function.support φ)
              rw [hSubSup]
              exact (Homeomorph.subRight (t • axialVec)).image_closure (Function.support φ) |>.symm
            rw [hEqCl]
            rintro _ ⟨x, hx, rfl⟩
            exact (shiftAx_mem_graphTube_iff t hh x).mpr (hφU hx).2
          have hFderiv : ∀ y, fderiv ℝ φt y e₀ = fderiv ℝ φ (y + t • axialVec) e₀ := fun y => by
            have h1 := hφ.differentiable (by simp) (y + t • axialVec) |>.hasFDerivAt
            have h2 : HasFDerivAt (fun x : Cartesian => x + t • axialVec) (ContinuousLinearMap.id ℝ Cartesian) y :=
              (hasFDerivAt_id y).add_const _
            have hC := (h1.comp y h2).fderiv
            have hC' : fderiv ℝ φt y = fderiv ℝ φ (y + t • axialVec) := by
              simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hC
            rw [hC']
          have hBase := hCap₁.weakGradient e₀ φt hφtCD hφtComp hφtSupp
          have hShEmb : MeasurableEmbedding (shiftAx t) :=
            (Homeomorph.subRight (t • axialVec)).measurableEmbedding
          have hChL : (∫ x in U, fderiv ℝ φ x e₀ • u₁ (shiftAx t x)) =
              ∫ y in graphTube h, fderiv ℝ φt y e₀ • u₁ y := by
            have hL1 : (∫ x in U, fderiv ℝ φ x e₀ • u₁ (shiftAx t x)) =
                ∫ x in graphTube h_t, fderiv ℝ φ x e₀ • u₁ (shiftAx t x) := by
              rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                have hxNot : x ∉ tsupport φ := fun hm => hx (hφU hm)
                rw [fderiv_of_notMem_tsupport ℝ hxNot, zero_apply, zero_smul])]
              exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                have hxNot : x ∉ tsupport φ := fun hm => hx (hφU hm).2
                rw [fderiv_of_notMem_tsupport ℝ hxNot, zero_apply, zero_smul])).symm
            rw [hL1]
            have hEqF : (fun x => fderiv ℝ φ x e₀ • u₁ (shiftAx t x)) =
                fun x => (fun y => fderiv ℝ φt y e₀ • u₁ y) (shiftAx t x) := by
              ext x
              dsimp only
              rw [hFderiv, shiftAx_inv]
            rw [hEqF]
            exact hMPTube.integral_comp hShEmb
              (fun y => fderiv ℝ φt y e₀ • u₁ y)
          have hChR : (∫ x in U, φ x • A₂ x e₀) = ∫ y in graphTube h, φt y • A₁ y e₀ := by
            have hR1 : (∫ x in U, φ x • A₂ x e₀) = ∫ x in graphTube h_t, φ x • A₂ x e₀ := by
              rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                have hxNot : x ∉ tsupport φ := fun hm => hx (hφU hm)
                rw [image_eq_zero_of_notMem_tsupport hxNot, zero_smul])]
              exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                have hxNot : x ∉ tsupport φ := fun hm => hx (hφU hm).2
                rw [image_eq_zero_of_notMem_tsupport hxNot, zero_smul])).symm
            rw [hR1]
            have hEqF : (fun x => φ x • A₂ x e₀) =
                fun x => (fun y => φt y • A₁ y e₀) (shiftAx t x) := by
              ext x
              dsimp only [φt, A₂]
              rw [shiftAx_inv]
            rw [hEqF]
            exact hMPTube.integral_comp hShEmb
              (fun y => φt y • A₁ y e₀)
          rw [hChL, hChR]
          exact hBase
        have hConstWeak : AppA.Lemma03LocalMollify.WeakDerivative volume U
            (fun _ : Cartesian => c • axialVec) 0 := by
          have hFd : (fun _ : Cartesian => (0 : Cartesian →L[ℝ] Cartesian)) =
              fderiv ℝ (fun _ : Cartesian => c • axialVec) := by
            ext x v; simp
          change AppA.Lemma03LocalMollify.WeakDerivative volume U
            (fun _ : Cartesian => c • axialVec) (fun _ : Cartesian => 0)
          rw [hFd]
          exact AppA.Lemma03WeakClosure.weakDerivative_fderiv contDiff_const
        have hSumWeak := AppA.Lemma03PhysicalH1.weakDerivative_add hShiftWeak hConstWeak
          huMem hConstMem hAMem hZeroMem
        have hId : AppA.Lemma03LocalMollify.WeakDerivative volume U u₂ A₂ :=
          AppA.Lemma03PhysicalH1.weakDerivative_congr hSumWeak
            (ae_of_all _ fun _ => rfl) (ae_of_all _ fun x => by simp [A₂])
        have hRes := hId e ψ hψ hψc hψU
        have hEq1 : (∫ x in graphTube h_t, fderiv ℝ ψ x e • u₂ x) =
            ∫ x in U, fderiv ℝ ψ x e • u₂ x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
            have hxNot : x ∉ tsupport ψ := fun hm => hx (hψSupp hm)
            rw [fderiv_of_notMem_tsupport ℝ hxNot, zero_apply, zero_smul])]
          exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
            have hxNot : x ∉ tsupport ψ := fun hm => hx (hψU hm)
            rw [fderiv_of_notMem_tsupport ℝ hxNot, zero_apply, zero_smul])).symm
        have hEq2 : (∫ x in graphTube h_t, ψ x • A₂ x e) = ∫ x in U, ψ x • A₂ x e := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
            have hxNot : x ∉ tsupport ψ := fun hm => hx (hψSupp hm)
            rw [image_eq_zero_of_notMem_tsupport hxNot, zero_smul])]
          exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
            have hxNot : x ∉ tsupport ψ := fun hm => hx (hψU hm)
            rw [image_eq_zero_of_notMem_tsupport hxNot, zero_smul])).symm
        rw [hEq1, hEq2]
        exact hRes
      locallyH1 := fun a b => by
        let S_t := Lemma02RampCancellation.rampSlab h_t (Icc a b)
        let S := Lemma02RampCancellation.rampSlab h (Icc (a - t) (b - t))
        have hS_t_meas : MeasurableSet S_t :=
          Lemma02RampCancellation.measurableSet_rampSlab hc1_t.continuous.measurable measurableSet_Icc
        have hS_meas : MeasurableSet S :=
          Lemma02RampCancellation.measurableSet_rampSlab hc1.continuous.measurable measurableSet_Icc
        have hPreS : shiftAx t ⁻¹' S = S_t := by
          ext x; exact shiftAx_mem_rampSlab_iff t a b hh x
        have hMPS : MeasurePreserving (shiftAx t) (volume.restrict S_t) (volume.restrict S) :=
          measurePreserving_shiftAx_restrict t hS_meas hS_t_meas hPreS
        have hLoc := hCap₁.locallyH1 (a - t) (b - t)
        have huS : MemLp (fun x => u₁ (shiftAx t x)) 2 (volume.restrict S_t) :=
          hLoc.1.comp_measurePreserving hMPS
        have hAS : MemLp A₂ 2 (volume.restrict S_t) :=
          hLoc.2.comp_measurePreserving hMPS
        have hFinS : IsFiniteMeasure (volume.restrict S_t) :=
          ⟨by simpa only [Measure.restrict_apply_univ] using measure_rampSlab_lt_top hUp_t⟩
        exact ⟨huS.add (memLp_const _), hAS⟩
      strainL2 := hCap₁.strainL2.comp_measurePreserving hMPTube
      pressureL2 := hCap₁.pressureL2.comp_measurePreserving hMPTube
      divergenceFree := hMPTube.quasiMeasurePreserving.ae hCap₁.divergenceFree
      axisymmetric := fun φ => by
        filter_upwards [hMPTube.quasiMeasurePreserving.ae (hCap₁.axisymmetric φ)] with x hx
        have hRotAx : rotateCartesian φ (c • axialVec) = c • axialVec := by
          ext i; fin_cases i <;> simp [rotateCartesian, axialVec]
        rw [rotateCartesian_shiftAx, hx, rotateCartesian_add_vec, hRotAx]
      swirlFree := by
        filter_upwards [hMPTube.quasiMeasurePreserving.ae hCap₁.swirlFree] with x hx
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axialVec_zero, axialVec_one,
          mul_zero, add_zero]
        simpa [shiftAx_zero, shiftAx_one] using hx
      weakTraction := fun φ hφ => by
        let φt : Cartesian → Cartesian := fun y => φ (y + t • axialVec)
        have hφt : IsTubeTest φt := by
          refine ⟨hφ.1.comp (contDiff_id.add contDiff_const), ?_⟩
          obtain ⟨N, hN⟩ := hφ.2
          refine ⟨N + |t|, fun y hy => ?_⟩
          apply hN
          have hy2 : (y + t • axialVec) 2 = y 2 + t := by simp [axialVec]
          rw [hy2]
          have hTri : |y 2| - |t| ≤ |y 2 + t| := by
            have := abs_add_le (y 2 + t) (-t)
            rw [add_neg_cancel_right, abs_neg] at this
            linarith
          linarith
        have hFderiv : ∀ y, fderiv ℝ φt y = fderiv ℝ φ (y + t • axialVec) := fun y => by
          have h1 := hφ.1.differentiable (by norm_num) (y + t • axialVec) |>.hasFDerivAt
          have h2 : HasFDerivAt (fun x : Cartesian => x + t • axialVec)
              (ContinuousLinearMap.id ℝ Cartesian) y := (hasFDerivAt_id y).add_const _
          simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using (h1.comp y h2).fderiv
        have hShEmb : MeasurableEmbedding (shiftAx t) :=
          (Homeomorph.subRight (t • axialVec)).measurableEmbedding
        have hLHS : (∫ x in graphTube h_t,
              Lemma02Stress.frobeniusPairing (stress 1 (p₂ x) (A₂ x)) (fderiv ℝ φ x)) =
            ∫ y in graphTube h,
              Lemma02Stress.frobeniusPairing (stress 1 (p₁ y) (A₁ y)) (fderiv ℝ φt y) := by
          have hEq : (fun x => Lemma02Stress.frobeniusPairing (stress 1 (p₂ x) (A₂ x)) (fderiv ℝ φ x)) =
              fun x => (fun y => Lemma02Stress.frobeniusPairing (stress 1 (p₁ y) (A₁ y)) (fderiv ℝ φt y))
                (shiftAx t x) := by
            ext x
            dsimp only [p₂, A₂]
            rw [hFderiv, shiftAx_inv]
          rw [hEq]
          exact hMPTube.integral_comp hShEmb
            (fun y => Lemma02Stress.frobeniusPairing (stress 1 (p₁ y) (A₁ y)) (fderiv ℝ φt y))
        have hRHS : capillaryWallPairing h_t φ = capillaryWallPairing h φt := by
          have hDeriv_t : ∀ z, deriv h_t z = deriv h (z - t) := fun z => by
            have hEqF : h_t = fun ζ => h (ζ + (-t)) := funext fun ζ => by rw [hh, sub_eq_add_neg]
            rw [hEqF]
            have hd := (hc1.differentiable (by norm_num) (z + (-t))).hasDerivAt.comp z
              ((hasDerivAt_id z).add_const (-t))
            simpa only [Function.comp_def, id_eq, mul_one, sub_eq_add_neg] using hd.deriv
          have hDeriv2_t : ∀ z, deriv (deriv h_t) z = deriv (deriv h) (z - t) := fun z => by
            have hEqF : deriv h_t = fun ζ => deriv h (ζ + (-t)) := funext fun ζ => by
              rw [hDeriv_t, sub_eq_add_neg]
            rw [hEqF]
            have hSub := deriv_comp_add_const (f := deriv h) (-t) z
            simpa only [sub_eq_add_neg] using hSub
          unfold capillaryWallPairing
          have hIntEq : (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi),
                graphCurvature h_t z * ⟪wallNormal h_t θ z, φ (wallParam h_t θ z)⟫_ℝ *
                  (h_t z * normalFactor h_t z)) =
              fun z => (fun ζ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
                graphCurvature h ζ * ⟪wallNormal h θ ζ, φt (wallParam h θ ζ)⟫_ℝ *
                  (h ζ * normalFactor h ζ)) (z - t) := by
            ext z
            refine intervalIntegral.integral_congr fun θ _ => ?_
            have hNF : normalFactor h_t z = normalFactor h (z - t) := by
              simp [normalFactor, hDeriv_t]
            have hGC : graphCurvature h_t z = graphCurvature h (z - t) := by
              simp [graphCurvature, hh, hNF, hDeriv2_t]
            have hWN : wallNormal h_t θ z = wallNormal h θ (z - t) := by
              ext i; fin_cases i <;> simp [wallNormal, hNF, hDeriv_t]
            have hWP : wallParam h_t θ z = wallParam h θ (z - t) + t • axialVec := by
              ext i; fin_cases i <;> simp [wallParam, hh, axialVec]
            rw [hGC, hWN, hWP, hNF, hh]
          rw [hIntEq]
          exact MeasureTheory.integral_sub_right_eq_self
            (fun ζ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
              graphCurvature h ζ * ⟪wallNormal h θ ζ, φt (wallParam h θ ζ)⟫_ℝ *
                (h ζ * normalFactor h ζ)) t
        rw [hLHS, hRHS]
        exact hCap₁.weakTraction φt hφt
      centralMean := by
        refine ⟨fun z => m₁ (z - t) + c, (hm₁Cont.comp (continuous_id.sub continuous_const)).add continuous_const,
          by simp [c], ?_⟩
        have hShiftAE : ∀ᵐ z, sectionMean h u₁ (z - t) = m₁ (z - t) := by
          have hMP1 : MeasurePreserving (fun z : ℝ => z - t) volume volume :=
            measurePreserving_sub_right volume t
          exact hMP1.quasiMeasurePreserving.ae hm₁AE
        filter_upwards [hShiftAE] with z hz
        have hzPos : 0 < h (z - t) := hPos (z - t)
        have hBallSub : ∀ y ∈ Metric.closedBall (0 : Transverse) (h (z - t)),
            S02.Prop01Balance.sectionPoint y (z - t) ∈ closure (graphTube h) := by
          intro y hy
          rw [Metric.mem_closedBall, dist_zero_right] at hy
          rw [Metric.mem_closure_iff]
          intro ε hε
          let θ : ℝ := min (1 / 2 : ℝ) (ε / (2 * (‖y‖ + 1)))
          have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
          have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
          let y' : Transverse := (1 - θ) • y
          have hy'Tube : S02.Prop01Balance.sectionPoint y' (z - t) ∈ graphTube h := by
            have hT : (WithLp.toLp 2 ![S02.Prop01Balance.sectionPoint y' (z - t) 0,
                  S02.Prop01Balance.sectionPoint y' (z - t) 1] : Transverse) = y' := by
              ext i; fin_cases i <;> simp [S02.Prop01Balance.sectionPoint]
            change ‖(WithLp.toLp 2 ![S02.Prop01Balance.sectionPoint y' (z - t) 0,
                  S02.Prop01Balance.sectionPoint y' (z - t) 1] : Transverse)‖ <
                h (S02.Prop01Balance.sectionPoint y' (z - t) 2)
            rw [hT]
            have h2 : S02.Prop01Balance.sectionPoint y' (z - t) 2 = z - t := rfl
            rw [h2, norm_smul, Real.norm_of_nonneg (by linarith)]
            calc
              (1 - θ) * ‖y‖ ≤ (1 - θ) * h (z - t) := by gcongr
              _ < 1 * h (z - t) := by gcongr; linarith
              _ = h (z - t) := one_mul _
          refine ⟨S02.Prop01Balance.sectionPoint y' (z - t), hy'Tube, ?_⟩
          have hDist : dist (S02.Prop01Balance.sectionPoint y (z - t))
              (S02.Prop01Balance.sectionPoint y' (z - t)) = θ * ‖y‖ := by
            rw [dist_eq_norm]
            have hDiff : S02.Prop01Balance.sectionPoint y (z - t) -
                  S02.Prop01Balance.sectionPoint y' (z - t) =
                WithLp.toLp 2 ![θ * y 0, θ * y 1, 0] := by
              ext i; fin_cases i <;> simp [S02.Prop01Balance.sectionPoint, y'] <;> ring
            have hEqSq : ‖WithLp.toLp 2 ![θ * y 0, θ * y 1, (0 : ℝ)]‖ ^ 2 = (θ * ‖y‖) ^ 2 := by
              have hSq1 : ‖WithLp.toLp 2 ![θ * y 0, θ * y 1, (0 : ℝ)]‖ ^ 2 =
                  (θ * y 0) ^ 2 + (θ * y 1) ^ 2 := by
                rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
                simp
              rw [hSq1, show (θ * ‖y‖) ^ 2 = θ ^ 2 * ‖y‖ ^ 2 by ring,
                EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
              simp only [Fin.isValue]
              ring
            rw [hDiff, ← Real.sqrt_sq (norm_nonneg _), hEqSq,
              Real.sqrt_sq (mul_nonneg hθ0.le (norm_nonneg _))]
          rw [hDist]
          calc
            θ * ‖y‖ ≤ (ε / (2 * (‖y‖ + 1))) * (‖y‖ + 1) := by
              gcongr
              · exact min_le_right _ _
              · linarith
            _ = ε / 2 := by field_simp [show ‖y‖ + 1 ≠ 0 by positivity]
            _ < ε := half_lt_self hε
        have hContSec : ContinuousOn (fun y : Transverse => u₁ (S02.Prop01Balance.sectionPoint y (z - t)) 2)
            (Metric.closedBall 0 (h (z - t))) := by
          have hMapCont : Continuous (fun y : Transverse => S02.Prop01Balance.sectionPoint y (z - t)) := by
            apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
            apply continuous_pi
            intro i
            fin_cases i
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
            · exact continuous_const
          exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
            (hCont₁.comp hMapCont.continuousOn hBallSub))
        have hInt1 : IntegrableOn (fun y : Transverse => u₁ (S02.Prop01Balance.sectionPoint y (z - t)) 2)
            (Metric.ball 0 (h (z - t))) :=
          (hContSec.integrableOn_compact (isCompact_closedBall 0 (h (z - t)))).mono_set
            Metric.ball_subset_closedBall
        have hInt2 : IntegrableOn (fun _ : Transverse => c) (Metric.ball 0 (h (z - t))) :=
          (integrableOn_const (hs := measure_ball_lt_top.ne))
        have hEqU2 : ∀ y : Transverse, u₂ (S02.Prop01Balance.sectionPoint y z) 2 =
            u₁ (S02.Prop01Balance.sectionPoint y (z - t)) 2 + c := fun y => by
          have hS : shiftAx t (S02.Prop01Balance.sectionPoint y z) =
              S02.Prop01Balance.sectionPoint y (z - t) := by
            ext i; fin_cases i <;> simp [S02.Prop01Balance.sectionPoint]
          dsimp only [u₂]
          rw [hS, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axialVec_two, mul_one]
        have hIntC : (∫ y in Metric.ball (0 : Transverse) (h (z - t)), c) =
            Real.pi * h (z - t) ^ 2 * c := by
          rw [S02.Prop01Slab.integral_radialEuclideanDisc (fun _ => c) hzPos.le,
            show (fun r : ℝ => r * c) = (fun r => c * r) from funext fun r => mul_comm r c,
            intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
          ring
        dsimp only [sectionMean]
        rw [hh]
        have hFunEq : (fun y : Transverse => u₂ (S02.Prop01Balance.sectionPoint y z) 2) =
            fun y => u₁ (S02.Prop01Balance.sectionPoint y (z - t)) 2 + c := funext hEqU2
        rw [hFunEq, integral_add hInt1 hInt2, add_div, hIntC]
        have hDen : Real.pi * h (z - t) ^ 2 ≠ 0 :=
          mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ hzPos.ne')
        rw [mul_div_cancel_left₀ c hDen]
        exact congrArg (· + c) hz
    }
  · exact (hCont₁.comp (continuous_shiftAx t).continuousOn hClosMap).add continuousOn_const

private lemma windowGraph_bounds_of_norm_le_local {σ M : ℝ} {w : WindowPerturbation σ M}
    (hw : ‖w‖ ≤ 1 / 56) :
    let h := windowGraph 1 w
    ContDiff ℝ 2 h ∧
    (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) ∧
    (∀ z, |deriv h z| ≤ 1 / 40) ∧
    (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) ∧
    (∀ z, z ∉ Icc (-(M + 1)) (M + 1) → h z = 1) := by
  intro h
  have hCont : ContDiff ℝ 2 h := contDiff_const.add w.val.contDiff
  have hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10 := fun z => by
    have h0 : |w.val.onReal z| ≤ 1 / 56 := (w.val.abs_apply_le z).trans hw
    obtain ⟨hl, hu⟩ := abs_le.mp h0
    dsimp only [h, windowGraph]
    change 9 / 10 ≤ 1 + w.val.onReal z ∧ 1 + w.val.onReal z ≤ 11 / 10
    exact ⟨by linarith, by linarith⟩
  have hDerivEq : deriv h = deriv w.val.onReal := by
    ext z
    exact ((w.val.contDiff.differentiable (by norm_num) z).hasDerivAt.const_add 1).deriv
  have hSlope : ∀ z, |deriv h z| ≤ 1 / 40 := fun z => by
    rw [hDerivEq, ← iteratedDeriv_one]
    exact ((w.val.abs_iteratedDeriv_le (j := 1) (by norm_num) z).trans hw).trans (by norm_num)
  have hCurv : ∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40 := fun z => by
    rw [hDerivEq, show deriv (deriv w.val.onReal) z = iteratedDeriv 2 w.val.onReal z by
      rw [iteratedDeriv_succ, iteratedDeriv_one], abs_mul]
    have h2 : |iteratedDeriv 2 w.val.onReal z| ≤ 1 / 56 :=
      (w.val.abs_iteratedDeriv_le (j := 2) (by norm_num) z).trans hw
    have hUp : |h z| ≤ 11 / 10 := abs_le.mpr ⟨by linarith [(hRad z).1], (hRad z).2⟩
    calc
      |h z| * |iteratedDeriv 2 w.val.onReal z| ≤ (11 / 10) * (1 / 56) :=
        mul_le_mul hUp h2 (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 40 := by norm_num
  have hFlat : ∀ z, z ∉ Icc (-(M + 1)) (M + 1) → h z = 1 := fun z hz => by
    dsimp only [h, windowGraph]
    rw [w.zero_of_not_mem hz, add_zero]
  exact ⟨hCont, hRad, hSlope, hCurv, hFlat⟩

private lemma continuousOn_eqOn_closure_of_ae_eq {h : ℝ → ℝ} (hc : Continuous h)
    {u v : Cartesian → Cartesian} (hu : ContinuousOn u (closure (graphTube h)))
    (hv : ContinuousOn v (closure (graphTube h)))
    (hae : u =ᵐ[volume.restrict (graphTube h)] v) :
    Set.EqOn u v (closure (graphTube h)) := by
  have hOpen : IsOpen (graphTube h) := isOpen_graphTube hc
  have hEqOpen : Set.EqOn u v (graphTube h) := by
    intro x hx
    by_contra hNe
    have hDistPos : 0 < dist (u x) (v x) := dist_pos.mpr hNe
    have hMemTube : graphTube h ∈ 𝓝 x := IsOpen.mem_nhds hOpen hx
    have hClosNhds : closure (graphTube h) ∈ 𝓝 x :=
      Filter.mem_of_superset hMemTube subset_closure
    have huAt : ContinuousAt u x := (hu x (subset_closure hx)).continuousAt hClosNhds
    have hvAt : ContinuousAt v x := (hv x (subset_closure hx)).continuousAt hClosNhds
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ graphTube h ∧ u y ≠ v y := by
      refine Filter.Eventually.and hMemTube ?_
      have hSub : ∀ᶠ y in 𝓝 x, dist (u y) (v y) > dist (u x) (v x) / 2 :=
        ((huAt.dist hvAt).eventually (lt_mem_nhds (half_lt_self hDistPos)))
      exact hSub.mono fun y hy => dist_pos.mp (lt_trans (half_pos hDistPos) hy)
    obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff_ball.mp hNear
    have hBallZero : volume (Metric.ball x r) = 0 := by
      have hTubeNull : volume.restrict (graphTube h) {y | u y ≠ v y} = 0 := hae
      rw [Measure.restrict_apply' hOpen.measurableSet] at hTubeNull
      exact measure_mono_null (fun y hy => show y ∈ {y | u y ≠ v y} ∩ graphTube h from
        ⟨(hr y hy).2, (hr y hy).1⟩) hTubeNull
    exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr0)).ne' hBallZero
  intro x hx
  obtain ⟨y, hyTube, hyTend⟩ := mem_closure_iff_seq_limit.mp hx
  have huT : Tendsto (u ∘ y) atTop (𝓝 (u x)) :=
    (hu x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hyTend, Filter.Eventually.of_forall fun n =>
      subset_closure (hyTube n)⟩)
  have hvT : Tendsto (v ∘ y) atTop (𝓝 (v x)) :=
    (hv x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hyTend, Filter.Eventually.of_forall fun n =>
      subset_closure (hyTube n)⟩)
  have hEqFun : u ∘ y = v ∘ y := funext fun n => hEqOpen (hyTube n)
  rw [hEqFun] at huT
  exact tendsto_nhds_unique huT hvT

private lemma meridianPoint_mem_graphTube_closure {h : ℝ → ℝ} (hPos : ∀ z, 0 < h z)
    {r z : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ h z) :
    meridianPoint r z ∈ closure (graphTube h) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let θ : ℝ := min (1 / 2 : ℝ) (ε / (2 * (r + 1)))
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let r' : ℝ := (1 - θ) * r
  have hr'Mem : meridianPoint r' z ∈ graphTube h := by
    have hT : (WithLp.toLp 2 ![meridianPoint r' z 0, meridianPoint r' z 1] : Transverse) =
        WithLp.toLp 2 ![r', 0] := by
      ext i; fin_cases i <;> simp [meridianPoint]
    have hNormEq : ‖(WithLp.toLp 2 ![r', (0 : ℝ)] : Transverse)‖ = r' := by
      have hSq : ‖(WithLp.toLp 2 ![r', (0 : ℝ)] : Transverse)‖ ^ 2 = r' ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp
      rw [← Real.sqrt_sq (norm_nonneg _), hSq, Real.sqrt_sq (mul_nonneg (by linarith) hr0)]
    change ‖(WithLp.toLp 2 ![meridianPoint r' z 0, meridianPoint r' z 1] : Transverse)‖ <
      h (meridianPoint r' z 2)
    rw [hT, hNormEq]
    have h2 : meridianPoint r' z 2 = z := rfl
    rw [h2]
    have hzPos : 0 < h z := hPos z
    calc
      (1 - θ) * r ≤ (1 - θ) * h z := by gcongr
      _ < 1 * h z := by gcongr; linarith
      _ = h z := one_mul _
  refine ⟨meridianPoint r' z, hr'Mem, ?_⟩
  have hDist : dist (meridianPoint r z) (meridianPoint r' z) = θ * r := by
    rw [dist_eq_norm]
    have hSub : meridianPoint r z - meridianPoint r' z = WithLp.toLp 2 ![θ * r, 0, 0] := by
      ext i
      fin_cases i
      · simp [meridianPoint, r']; ring
      · simp [meridianPoint]
      · simp [meridianPoint]
    have hSq : ‖WithLp.toLp 2 ![θ * r, (0 : ℝ), 0]‖ ^ 2 = (θ * r) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp
    rw [hSub, ← Real.sqrt_sq (norm_nonneg _), hSq, Real.sqrt_sq (mul_nonneg hθ0.le hr0)]
  rw [hDist]
  calc
    θ * r ≤ (ε / (2 * (r + 1))) * (r + 1) := by
      gcongr
      · exact min_le_right _ _
      · linarith
    _ = ε / 2 := by field_simp [show r + 1 ≠ 0 by positivity]
    _ < ε := half_lt_self hε

private noncomputable def embedToWindow {σ M R : ℝ} (_hσ₀ : 0 ≤ σ) (_hσ₁ : σ ≤ 1)
    (hRM : R ≤ M + 1) : LineSupportedHolderProfile 2 σ R →L[ℝ] WindowPerturbation σ M :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.val, fun z hz => u.zero_of_not_mem fun hMem =>
        hz ⟨by linarith [hMem.1, hRM], by linarith [hMem.2, hRM]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun u => by
      change ‖u.val‖ ≤ 1 * ‖u.val‖
      rw [one_mul])

@[simp]
private lemma embedToWindow_onReal {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hRM : R ≤ M + 1) (u : LineSupportedHolderProfile 2 σ R) (z : ℝ) :
    (embedToWindow hσ₀ hσ₁ hRM u).onReal z = u.onReal z := rfl

private lemma norm_embedToWindow {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hRM : R ≤ M + 1) (u : LineSupportedHolderProfile 2 σ R) :
    ‖embedToWindow hσ₀ hσ₁ hRM u‖ = ‖u‖ := rfl

private lemma unitVelocityOp_translate {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ)
    {t : ℝ} (ht : R + |t| ≤ M + 1)
    {u : LineSupportedHolderProfile 2 σ R}
    (huBall : embedToWindow hσ₀ hσ₁ (by linarith [abs_nonneg t] : R ≤ M + 1) u ∈
      Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M))
    (huSmall : ‖u‖ ≤ 1 / 56) (z : ℝ) :
    (unitVelocityOp hσ₀ hσ₁ (by linarith) L T (translateWindow hσ₀ hσ₁ ht u)).onReal z =
      (unitVelocityOp hσ₀ hσ₁ (by linarith) L T
        (embedToWindow hσ₀ hσ₁ (by linarith [abs_nonneg t] : R ≤ M + 1) u)).onReal (z - t) := by
  let uE : WindowPerturbation σ M :=
    embedToWindow hσ₀ hσ₁ (by linarith [abs_nonneg t] : R ≤ M + 1) u
  let uT : WindowPerturbation σ M := translateWindow hσ₀ hσ₁ ht u
  have huTBall : uT ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) := by
    rw [Metric.mem_ball, dist_zero_right] at huBall ⊢
    rwa [norm_translateWindow]
  have huTSmall : ‖uT‖ ≤ 1 / 56 := by rwa [norm_translateWindow]
  have huESmall : ‖uE‖ ≤ 1 / 56 := by rwa [norm_embedToWindow]
  obtain ⟨p₁, hFix₁, hVel₁⟩ :=
    unitVelocityOp_realizes_fixedForce hσ₀ hσ₁ hM L T huBall huESmall
  obtain ⟨pT, hFixT, hVelT⟩ :=
    unitVelocityOp_realizes_fixedForce hσ₀ hσ₁ hM L T huTBall huTSmall
  let h := windowGraph 1 uE
  let h_t := windowGraph 1 uT
  have hhEq : ∀ ζ, h_t ζ = h (ζ - t) := fun ζ => by
    dsimp only [h_t, h, windowGraph]
    simp [uT, uE, embedToWindow_onReal]
  obtain ⟨hc2, hRad, _, _, _⟩ := windowGraph_bounds_of_norm_le_local huESmall
  obtain ⟨hc2_t, hRad_t, hSlope_t, hCurv_t, hFlat_t⟩ := windowGraph_bounds_of_norm_le_local huTSmall
  have hPos : ∀ ζ, 0 < h ζ := fun ζ => by linarith [(hRad ζ).1]
  have hPos_t : ∀ ζ, 0 < h_t ζ := fun ζ => by linarith [(hRad_t ζ).1]
  obtain ⟨A₁, hFixed₁, hCont₁⟩ := hFix₁
  obtain ⟨AT, hFixedT, hContT⟩ := hFixT
  obtain ⟨c, hCapShift, hContShift⟩ := isCapillarySolution_shift hhEq
    (hc2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
    (hc2_t.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) hPos (fun ζ => (hRad_t ζ).2)
    hFixed₁.toIsCapillarySolution hCont₁
  obtain ⟨_, _, hC3⟩ := AppC.Lemma03.result
  obtain ⟨u₀, A₀, p₀, _, hUniq, _⟩ :=
    hC3 (M + 1) T h_t (by linarith) hc2_t hRad_t hSlope_t hCurv_t hFlat_t
  obtain ⟨hAE_T, _, _⟩ := hUniq _ AT pT hFixedT.toIsCapillarySolution
  obtain ⟨hAE_S, _, _⟩ := hUniq _ _ _ hCapShift
  have hAE_Eq : (fun x => stretchingVelocity (backgroundStrain 1 T) x +
        unitDisturbance hσ₀ hσ₁ (by linarith) L T uT x) =ᵐ[volume.restrict (graphTube h_t)]
      (fun x => (stretchingVelocity (backgroundStrain 1 T) (shiftAx t x) +
        unitDisturbance hσ₀ hσ₁ (by linarith) L T uE (shiftAx t x)) + c • axialVec) :=
    hAE_T.trans hAE_S.symm
  have hEqClos := continuousOn_eqOn_closure_of_ae_eq
    (hc2_t.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).continuous
    hContT hContShift hAE_Eq
  let Uₜ : Cartesian → Cartesian := fun x =>
    stretchingVelocity (backgroundStrain 1 T) x + unitDisturbance hσ₀ hσ₁ (by linarith) L T uT x
  let U₁ : Cartesian → Cartesian := fun x =>
    stretchingVelocity (backgroundStrain 1 T) x + unitDisturbance hσ₀ hσ₁ (by linarith) L T uE x
  have hWallEq : Uₜ (meridianPoint (h_t z) z) =
      U₁ (meridianPoint (h (z - t)) (z - t)) + c • axialVec := by
    have hMem : meridianPoint (h_t z) z ∈ closure (graphTube h_t) :=
      meridianPoint_mem_graphTube_closure hPos_t (hPos_t z).le le_rfl
    have hPt := hEqClos hMem
    have hSh : shiftAx t (meridianPoint (h_t z) z) = meridianPoint (h (z - t)) (z - t) := by
      ext i; fin_cases i <;> simp [meridianPoint, hhEq]
    simpa only [hSh] using hPt
  have hMeanEq : sectionAxialMean h_t Uₜ z = sectionAxialMean h U₁ (z - t) + c := by
    dsimp only [sectionAxialMean, Prop01RadialTrace.radialMean]
    have hInt1 : IntervalIntegrable (fun r => r * U₁ (meridianPoint r (z - t)) 2) volume 0 (h_t z) := by
      rw [hhEq]
      have hContR : ContinuousOn (fun r => r * U₁ (meridianPoint r (z - t)) 2) (Icc 0 (h (z - t))) := by
        refine continuous_id.continuousOn.mul ?_
        have hMCont : Continuous (fun r : ℝ => meridianPoint r (z - t)) := by
          apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          apply continuous_pi
          intro i; fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
          (hCont₁.comp hMCont.continuousOn fun r hr =>
            meridianPoint_mem_graphTube_closure hPos hr.1 hr.2)
      exact hContR.intervalIntegrable_of_Icc (hPos (z - t)).le
    have hInt2 : IntervalIntegrable (fun r : ℝ => r * c) volume 0 (h_t z) :=
      (continuous_id.mul continuous_const).intervalIntegrable _ _
    have hCong : (∫ r in (0 : ℝ)..h_t z, r * Uₜ (meridianPoint r z) 2) =
        ∫ r in (0 : ℝ)..h_t z, (r * U₁ (meridianPoint r (z - t)) 2 + r * c) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le (hPos_t z).le] at hr
      have hMem : meridianPoint r z ∈ closure (graphTube h_t) :=
        meridianPoint_mem_graphTube_closure hPos_t hr.1 hr.2
      have hPt := hEqClos hMem
      have hSh : shiftAx t (meridianPoint r z) = meridianPoint r (z - t) := by
        ext i; fin_cases i <;> simp [meridianPoint]
      dsimp only [Uₜ, U₁] at hPt ⊢
      rw [hPt, hSh, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axialVec_two, mul_one]
      ring
    have hIntC : (∫ r in (0 : ℝ)..h_t z, r * c) = c * (h_t z ^ 2 / 2) := by
      rw [show (fun r : ℝ => r * c) = fun r => c * r from funext fun r => mul_comm r c,
        intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    rw [hCong, intervalIntegral.integral_add hInt1 hInt2, hIntC, mul_add, hhEq z]
    have hZne : h (z - t) ≠ 0 := (hPos (z - t)).ne'
    have hCterm : 2 / h (z - t) ^ 2 * (c * (h (z - t) ^ 2 / 2)) = c := by
      field_simp [hZne]
    rw [hCterm]
  have hDerivEq : deriv h_t z = deriv h (z - t) := by
    have hEqF : h_t = fun ζ => h (ζ + (-t)) := funext fun ζ => by rw [hhEq, sub_eq_add_neg]
    rw [hEqF]
    have hd := (hc2.differentiable (by norm_num) (z + (-t))).hasDerivAt.comp z
      ((hasDerivAt_id z).add_const (-t))
    simpa only [Function.comp_def, id_eq, mul_one, sub_eq_add_neg] using hd.deriv
  rw [hVelT, hVel₁]
  change reducedGraphVelocity h_t Uₜ z = reducedGraphVelocity h U₁ (z - t)
  dsimp only [reducedGraphVelocity]
  rw [hWallEq, hMeanEq, hDerivEq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axialVec_zero, axialVec_two, mul_zero,
    add_zero, mul_one]
  ring

private noncomputable def evalLineCLM (k : ℕ) (σ : ℝ) (z : ℝ) : LineHolderProfile k σ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f.onReal z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun f => by
      change |f.onReal z| ≤ 1 * ‖f‖
      rw [one_mul]
      exact f.abs_apply_le z)

@[simp]
private lemma evalLineCLM_apply {k : ℕ} {σ : ℝ} (z : ℝ) (f : LineHolderProfile k σ) :
    evalLineCLM k σ z f = f.onReal z := rfl

private lemma smooth_fderiv_deriv_identity {σ M R : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hM : 1 ≤ M) (hRM : R + 1 / 4 ≤ M + 1)
    (L : LinearCylinderInverse σ M) (T : ℝ)
    {u G : LineSupportedHolderProfile 2 σ R}
    (hu4 : ContDiff ℝ 4 u.onReal)
    (hBu4 : ∃ C : ℝ, ∀ j ≤ 4, ∀ z : ℝ, |iteratedDeriv j u.onReal z| ≤ C)
    (hG4 : ContDiff ℝ 4 G.onReal)
    (hBG4 : ∃ C : ℝ, ∀ j ≤ 4, ∀ z : ℝ, |iteratedDeriv j G.onReal z| ≤ C)
    (huBall : embedToWindow hσ₀.le hσ₁.le (by linarith only [hRM] : R ≤ M + 1) u ∈
      Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M))
    (huSmall : ‖u‖ < 1 / 56) (z : ℝ) :
    let V := unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T
    let uE := embedToWindow hσ₀.le hσ₁.le (by linarith only [hRM] : R ≤ M + 1) u
    let GE := embedToWindow hσ₀.le hσ₁.le (by linarith only [hRM] : R ≤ M + 1) G
    let u' := derivWindow hσ₀.le hσ₁.le (by linarith only [hRM]) u hu4 hBu4
    let G' := derivWindow hσ₀.le hσ₁.le (by linarith only [hRM]) G hG4 hBG4
    (fderiv ℝ V uE G').onReal z =
      deriv (fderiv ℝ V uE GE).onReal z -
        (iteratedFDeriv ℝ 2 V uE ![u', GE]).onReal z := by
  intro V uE GE u' G'
  let uPath := translateWindowPath hσ₀.le hσ₁.le hRM u
  let GPath := translateWindowPath hσ₀.le hσ₁.le hRM G
  have hu0 : uPath 0 = uE := by
    have h0 : |(0 : ℝ)| ≤ 1 / 4 := by norm_num
    rw [show uPath 0 = translateWindow hσ₀.le hσ₁.le (by simp; linarith only [hRM]) u from
      translateWindowPath_eq hσ₀.le hσ₁.le hRM u h0]
    refine Subtype.ext (lineHolder_eq_of_onReal (funext fun ζ => ?_))
    change u.onReal (ζ - 0) = uE.onReal ζ
    simp [uE, embedToWindow_onReal]
  have hG0 : GPath 0 = GE := by
    have h0 : |(0 : ℝ)| ≤ 1 / 4 := by norm_num
    rw [show GPath 0 = translateWindow hσ₀.le hσ₁.le (by simp; linarith only [hRM]) G from
      translateWindowPath_eq hσ₀.le hσ₁.le hRM G h0]
    refine Subtype.ext (lineHolder_eq_of_onReal (funext fun ζ => ?_))
    change G.onReal (ζ - 0) = GE.onReal ζ
    simp [GE, embedToWindow_onReal]
  have hAnalOn := (unitVelocityOp_analytic_and_deriv_bound hσ₀ hσ₁ hM L T).1
  have hV_An : AnalyticAt ℝ V uE := hAnalOn uE huBall
  have hFderiv_An : AnalyticAt ℝ (fderiv ℝ V) uE := hV_An.fderiv
  have hV_An_t : ∀ {t : ℝ}, |t| ≤ 1 / 4 → AnalyticAt ℝ V (uPath t) := fun {t} ht => by
    apply hAnalOn
    rw [Metric.mem_ball, dist_zero_right] at huBall ⊢
    dsimp only [uPath]
    rw [translateWindowPath_eq hσ₀.le hσ₁.le hRM u ht, norm_translateWindow]
    simpa only [norm_embedToWindow] using huBall
  have hShiftFderiv : ∀ {t : ℝ}, |t| ≤ 1 / 4 → ∀ ζ : ℝ,
      (fderiv ℝ V (uPath t) (GPath t)).onReal ζ =
        (fderiv ℝ V uE GE).onReal (ζ - t) := by
    intro t ht ζ
    have huBall_norm : ‖u‖ < perturbationRadius (rOpConst L.C) M := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_embedToWindow] using huBall
    have hLHS : HasDerivAt (fun s : ℝ => evalLineCLM 1 σ ζ (V (uPath t + s • GPath t)))
        ((fderiv ℝ V (uPath t) (GPath t)).onReal ζ) 0 := by
      have hV_diff : HasFDerivAt V (fderiv ℝ V (uPath t)) (uPath t + (0 : ℝ) • GPath t) := by
        simpa only [zero_smul, add_zero] using ((hV_An_t ht).differentiableAt).hasFDerivAt
      have hLine : HasDerivAt (fun s : ℝ => uPath t + s • GPath t) (GPath t) 0 := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (GPath t)).const_add (uPath t)
      have hComp := hV_diff.comp_hasDerivAt (0 : ℝ) hLine
      simpa only [Function.comp_def, zero_smul, add_zero, evalLineCLM_apply] using
        (evalLineCLM 1 σ ζ).hasFDerivAt.comp_hasDerivAt 0 hComp
    have hRHS : HasDerivAt (fun s : ℝ => evalLineCLM 1 σ (ζ - t) (V (uE + s • GE)))
        ((fderiv ℝ V uE GE).onReal (ζ - t)) 0 := by
      have hV_diff : HasFDerivAt V (fderiv ℝ V uE) (uE + (0 : ℝ) • GE) := by
        simpa only [zero_smul, add_zero] using (hV_An.differentiableAt).hasFDerivAt
      have hLine : HasDerivAt (fun s : ℝ => uE + s • GE) GE 0 := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const GE).const_add uE
      have hComp := hV_diff.comp_hasDerivAt (0 : ℝ) hLine
      simpa only [Function.comp_def, zero_smul, add_zero, evalLineCLM_apply] using
        (evalLineCLM 1 σ (ζ - t)).hasFDerivAt.comp_hasDerivAt 0 hComp
    have hEv : (fun s : ℝ => evalLineCLM 1 σ ζ (V (uPath t + s • GPath t))) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ => evalLineCLM 1 σ (ζ - t) (V (uE + s • GE)) := by
      let δs : ℝ := min ((perturbationRadius (rOpConst L.C) M - ‖u‖) / (2 * (‖G‖ + 1)))
        ((1 / 56 - ‖u‖) / (2 * (‖G‖ + 1)))
      have hδs : 0 < δs := lt_min
        (div_pos (sub_pos.mpr huBall_norm) (by positivity))
        (div_pos (sub_pos.mpr huSmall) (by positivity))
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδs) fun s hs => ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      have hAbsS : |s| < δs := hs
      let w : LineSupportedHolderProfile 2 σ R := u + s • G
      have hGp : ‖G‖ + 1 ≠ 0 := by positivity
      have hNormSG : |s| * ‖G‖ < min (perturbationRadius (rOpConst L.C) M - ‖u‖) (1 / 56 - ‖u‖) := by
        have h1 : |s| * ‖G‖ ≤ δs * (‖G‖ + 1) := by
          gcongr
          linarith only [norm_nonneg G]
        have h2 : δs * (‖G‖ + 1) ≤ (perturbationRadius (rOpConst L.C) M - ‖u‖) / 2 := by
          calc
            δs * (‖G‖ + 1) ≤ ((perturbationRadius (rOpConst L.C) M - ‖u‖) / (2 * (‖G‖ + 1))) * (‖G‖ + 1) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
            _ = (perturbationRadius (rOpConst L.C) M - ‖u‖) / 2 := by
              rw [← div_div, div_mul_cancel₀ _ hGp]
        have h3 : δs * (‖G‖ + 1) ≤ (1 / 56 - ‖u‖) / 2 := by
          calc
            δs * (‖G‖ + 1) ≤ ((1 / 56 - ‖u‖) / (2 * (‖G‖ + 1))) * (‖G‖ + 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ = (1 / 56 - ‖u‖) / 2 := by
              rw [← div_div, div_mul_cancel₀ _ hGp]
        have h4 : |s| * ‖G‖ < perturbationRadius (rOpConst L.C) M - ‖u‖ := by
          have := h1.trans h2
          linarith only [this, sub_pos.mpr huBall_norm]
        have h5 : |s| * ‖G‖ < 1 / 56 - ‖u‖ := by
          have := h1.trans h3
          linarith only [this, sub_pos.mpr huSmall]
        exact lt_min h4 h5
      have hwNorm : ‖w‖ ≤ ‖u‖ + |s| * ‖G‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
      have hwBall : embedToWindow hσ₀.le hσ₁.le (by linarith only [hRM] : R ≤ M + 1) w ∈
          Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) := by
        rw [Metric.mem_ball, dist_zero_right, norm_embedToWindow]
        linarith only [hwNorm, lt_of_lt_of_le hNormSG (min_le_left _ _)]
      have hwSmall : ‖w‖ ≤ 1 / 56 := by
        linarith only [hwNorm, lt_of_lt_of_le hNormSG (min_le_right _ _)]
      have hL_eq : uPath t + s • GPath t =
          translateWindow hσ₀.le hσ₁.le (by linarith only [hRM, ht] : R + |t| ≤ M + 1) w := by
        dsimp only [uPath, GPath]
        rw [translateWindowPath_eq hσ₀.le hσ₁.le hRM u ht,
          translateWindowPath_eq hσ₀.le hσ₁.le hRM G ht]
        refine Subtype.ext (lineHolder_eq_of_onReal (funext fun x => ?_))
        change u.onReal (x - t) + s * G.onReal (x - t) = (u + s • G).onReal (x - t)
        rfl
      have hR_eq : uE + s • GE =
          embedToWindow hσ₀.le hσ₁.le (by linarith only [hRM] : R ≤ M + 1) w := by
        refine Subtype.ext (lineHolder_eq_of_onReal (funext fun x => ?_))
        change u.onReal x + s * G.onReal x = (u + s • G).onReal x
        rfl
      simp only [evalLineCLM_apply]
      rw [hL_eq, hR_eq]
      exact unitVelocityOp_translate hσ₀.le hσ₁.le hM L T (by linarith only [hRM, ht])
        hwBall hwSmall ζ
    exact (hLHS.unique (hRHS.congr_of_eventuallyEq hEv))
  have hDerivL : HasDerivAt (fun t : ℝ => evalLineCLM 1 σ z (fderiv ℝ V (uPath t) (GPath t)))
      (-(iteratedFDeriv ℝ 2 V uE ![u', GE]).onReal z - (fderiv ℝ V uE G').onReal z) 0 := by
    have huD : HasDerivAt uPath (-u') 0 :=
      hasDerivAt_translateWindowPath hσ₀ hσ₁ hRM u hu4 hBu4
    have hGD : HasDerivAt GPath (-G') 0 :=
      hasDerivAt_translateWindowPath hσ₀ hσ₁ hRM G hG4 hBG4
    have hFdD : HasDerivAt (fun t => fderiv ℝ V (uPath t))
        ((fderiv ℝ (fderiv ℝ V) uE) (-u')) 0 := by
      have hAt := hFderiv_An.differentiableAt.hasFDerivAt
      rw [← hu0] at hAt
      simpa only [Function.comp_def, hu0] using hAt.comp_hasDerivAt 0 huD
    have hClmD : HasDerivAt (fun t => fderiv ℝ V (uPath t) (GPath t))
        (((fderiv ℝ (fderiv ℝ V) uE) (-u')) GE + fderiv ℝ V uE (-G')) 0 := by
      simpa only [hu0, hG0] using hFdD.clm_apply hGD
    have hVal : (((fderiv ℝ (fderiv ℝ V) uE) (-u')) GE + fderiv ℝ V uE (-G')).onReal z =
        -(iteratedFDeriv ℝ 2 V uE ![u', GE]).onReal z - (fderiv ℝ V uE G').onReal z := by
      have h2 : (fderiv ℝ (fderiv ℝ V) uE (-u')) GE = -(iteratedFDeriv ℝ 2 V uE ![u', GE]) := by
        rw [map_neg, neg_apply, iteratedFDeriv_two_apply]
        rfl
      rw [h2, map_neg]
      change -(iteratedFDeriv ℝ 2 V uE ![u', GE]).onReal z + -(fderiv ℝ V uE G').onReal z = _
      ring
    rw [← hVal]
    exact (evalLineCLM 1 σ z).hasFDerivAt.comp_hasDerivAt 0 hClmD
  have hDerivR : HasDerivAt (fun t : ℝ => (fderiv ℝ V uE GE).onReal (z - t))
      (-deriv (fderiv ℝ V uE GE).onReal z) 0 := by
    have hfD : HasDerivAt (fderiv ℝ V uE GE).onReal (deriv (fderiv ℝ V uE GE).onReal (z - 0)) (z - 0) :=
      ((fderiv ℝ V uE GE).contDiff.differentiable (by norm_num) (z - 0)).hasDerivAt
    have hSub : HasDerivAt (fun t : ℝ => z - t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub z
    simpa only [Function.comp_def, sub_zero, mul_neg_one] using hfD.comp (0 : ℝ) hSub
  have hEvT : (fun t : ℝ => evalLineCLM 1 σ z (fderiv ℝ V (uPath t) (GPath t))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => (fderiv ℝ V uE GE).onReal (z - t) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)) fun t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact hShiftFderiv ht.le z
  have hEqDeriv := hDerivL.unique (hDerivR.congr_of_eventuallyEq hEvT)
  linarith

end TranslationEquivariance

section NormSolOpAndPointwiseContinuity

noncomputable def commRadiusConst (C_L : ℝ) : ℝ :=
  min (rOpConst C_L) (1 / (2000 * max 1 C_L + 100))

lemma commRadiusConst_pos (C_L : ℝ) : 0 < commRadiusConst C_L :=
  lt_min (rOpConst_pos C_L) (by positivity)

lemma commRadiusConst_le_rOpConst (C_L : ℝ) : commRadiusConst C_L ≤ rOpConst C_L :=
  min_le_left _ _

lemma perturbationRadius_commRadiusConst_le_rOp (C_L : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    perturbationRadius (commRadiusConst C_L) M ≤ perturbationRadius (rOpConst C_L) M := by
  unfold perturbationRadius
  exact mul_le_mul_of_nonneg_right (commRadiusConst_le_rOpConst C_L) (Real.rpow_nonneg (by positivity) _)

lemma perturbationRadius_commRadiusConst_lt_small {C_L M : ℝ} (hM : 1 ≤ M) :
    perturbationRadius (commRadiusConst C_L) M < 1 / 56 := by
  have h1 : commRadiusConst C_L ≤ 1 / 100 :=
    (min_le_right _ _).trans (by
      rw [one_div_le_one_div (by linarith [le_max_left (1 : ℝ) C_L]) (by norm_num)]
      linarith [le_max_left (1 : ℝ) C_L])
  have hInv : (1 + M) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
  calc
    perturbationRadius (commRadiusConst C_L) M
        ≤ (1 / 100) * 1 := mul_le_mul h1 hInv (Real.rpow_nonneg (by linarith) _) (by norm_num)
    _ < 1 / 56 := by norm_num

private lemma line_holder_inc_of_jet1 {σ B : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg0 : ∀ z, |g z| ≤ B) (hg1 : ∀ z, |deriv g z| ≤ B)
    (x y : ℝ) : |g x - g y| ≤ 2 * B * |x - y| ^ σ := by
  by_cases hxy : |x - y| ≤ 1
  · have hMvt : |g x - g y| ≤ B * |x - y| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z _ => (hg.differentiable one_ne_zero z))
        (fun z _ => by simpa only [Real.norm_eq_abs] using hg1 z)
        convex_univ (Set.mem_univ y) (Set.mem_univ x)
    have hPow : |x - y| ≤ |x - y| ^ σ := by
      by_cases h0 : x = y
      · subst h0; simp only [sub_self, abs_zero]
        exact Real.rpow_nonneg le_rfl _
      · exact Real.self_le_rpow_of_le_one (abs_nonneg _) hxy hσ₁
    calc
      |g x - g y| ≤ B * |x - y| := hMvt
      _ ≤ B * |x - y| ^ σ := mul_le_mul_of_nonneg_left hPow hB
      _ ≤ (2 * B) * |x - y| ^ σ :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
  · have hPow : 1 ≤ |x - y| ^ σ := Real.one_le_rpow (lt_of_not_ge hxy).le hσ₀
    calc
      |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      _ ≤ 2 * B := by linarith [hg0 x, hg0 y]
      _ = (2 * B) * 1 := (mul_one _).symm
      _ ≤ (2 * B) * |x - y| ^ σ := mul_le_mul_of_nonneg_left hPow (by positivity)

private lemma norm_cartesian_le_sum_abs {v : Cartesian} {a₀ a₁ a₂ : ℝ}
    (h0 : |v 0| ≤ a₀) (h1 : |v 1| ≤ a₁) (h2 : |v 2| ≤ a₂) :
    ‖v‖ ≤ a₀ + a₁ + a₂ := by
  have hSq : ‖v‖ ^ 2 ≤ (a₀ + a₁ + a₂) ^ 2 := by
    have ha₀ : 0 ≤ a₀ := (abs_nonneg _).trans h0
    have ha₁ : 0 ≤ a₁ := (abs_nonneg _).trans h1
    have ha₂ : 0 ≤ a₂ := (abs_nonneg _).trans h2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have s0 : v 0 ^ 2 ≤ a₀ ^ 2 := sq_le_sq' (abs_le.mp h0).1 (abs_le.mp h0).2
    have s1 : v 1 ^ 2 ≤ a₁ ^ 2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    have s2 : v 2 ^ 2 ≤ a₂ ^ 2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
    nlinarith
  have hnn : 0 ≤ a₀ + a₁ + a₂ := by
    linarith [(abs_nonneg _).trans h0, (abs_nonneg _).trans h1, (abs_nonneg _).trans h2]
  exact le_of_sq_le_sq hSq hnn

private lemma cyl_coord_bounds {x : Cartesian} (hx : x ∈ cylinderClosure) :
    |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  have hxT := (mem_cylinderClosure_iff x).mp hx
  have h0 : |x 0| ≤ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) (0 : Fin 2)
  have h1 : |x 1| ≤ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) (1 : Fin 2)
  exact ⟨h0.trans hxT, h1.trans hxT⟩

private lemma cyl_coord_inc_transverse {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {x y : Cartesian} (hx : x ∈ cylinderClosure) (hy : y ∈ cylinderClosure)
    {i : Fin 3} (hi : i = 0 ∨ i = 1) :
    |x i - y i| ≤ 2 * dist x y ^ σ := by
  have hDiff : |x i - y i| ≤ dist x y := by
    rw [← Real.norm_eq_abs, ← PiLp.sub_apply, dist_eq_norm]
    exact PiLp.norm_apply_le (x - y) i
  by_cases hd : dist x y ≤ 1
  · have h1 := hDiff.trans (Real.self_le_rpow_of_le_one dist_nonneg hd hσ₁)
    exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _) (by norm_num))
  · have hB2 : |x i - y i| ≤ 2 := by
      rcases hi with rfl | rfl
      · exact (abs_sub _ _).trans (by linarith [(cyl_coord_bounds hx).1, (cyl_coord_bounds hy).1])
      · exact (abs_sub _ _).trans (by linarith [(cyl_coord_bounds hx).2, (cyl_coord_bounds hy).2])
    have h1 := Real.one_le_rpow (lt_of_not_ge hd).le hσ₀
    exact hB2.trans (le_mul_of_one_le_right (by norm_num) h1)

private lemma norm_invDiff_sub_id_bounds {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (hw : ‖w‖ ≤ 1 / 56) :
    let h := fun z => 1 + w.onReal z
    (∀ x ∈ cylinderClosure, ‖inverseDifferential 1 h x - ContinuousLinearMap.id ℝ Cartesian‖ ≤ 8 * ‖w‖) ∧
    (∀ x ∈ cylinderClosure, ∀ y ∈ cylinderClosure,
      ‖(inverseDifferential 1 h x - ContinuousLinearMap.id ℝ Cartesian) -
        (inverseDifferential 1 h y - ContinuousLinearMap.id ℝ Cartesian)‖ ≤
        28 * ‖w‖ * dist x y ^ σ) := by
  intro h
  have hW_abs : ∀ z, |w.onReal z| ≤ ‖w‖ := fun z => w.val.abs_apply_le z
  have hW1_abs : ∀ z, |deriv w.onReal z| ≤ ‖w‖ := fun z => by
    rw [← iteratedDeriv_one]
    exact w.val.abs_iteratedDeriv_le (j := 1) (by norm_num) z
  have hW2_abs : ∀ z, |deriv (deriv w.onReal) z| ≤ ‖w‖ := fun z => by
    rw [show deriv (deriv w.onReal) z = iteratedDeriv 2 w.onReal z by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact w.val.abs_iteratedDeriv_le (j := 2) (by norm_num) z
  have hLo : ∀ z, (55 / 56 : ℝ) ≤ h z := fun z => by
    have := abs_le.mp ((hW_abs z).trans hw)
    dsimp only [h]; linarith
  have hDeriv_h : ∀ z, deriv h z = deriv w.onReal z := fun z =>
    ((w.val.contDiff.differentiable (by norm_num) z).hasDerivAt.const_add 1).deriv
  have hW_inc : ∀ a b : ℝ, |w.onReal a - w.onReal b| ≤ 2 * ‖w‖ * |a - b| ^ σ := fun a b =>
    line_holder_inc_of_jet1 hσ₀ hσ₁ (norm_nonneg w) (w.val.contDiff.of_le (by norm_num))
      hW_abs hW1_abs a b
  have hW1_inc : ∀ a b : ℝ, |deriv w.onReal a - deriv w.onReal b| ≤ 2 * ‖w‖ * |a - b| ^ σ := fun a b =>
    line_holder_inc_of_jet1 hσ₀ hσ₁ (norm_nonneg w)
      ((contDiff_succ_iff_deriv.mp (w.val.contDiff.of_le (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))).2.2.of_le (by norm_num))
      hW1_abs hW2_abs a b
  let α : ℝ → ℝ := fun z => 1 / h z - 1
  let β : ℝ → ℝ := fun z => -(deriv h z / h z)
  have hα0 : ∀ z, |α z| ≤ 2 * ‖w‖ := fun z => by
    have hzPos : 0 < h z := by linarith [hLo z]
    have hne : 1 + w.onReal z ≠ 0 := by dsimp [h] at hzPos; linarith
    have hEq : α z = -w.onReal z / h z := by
      dsimp [α, h]; field_simp [hne]; ring
    rw [hEq, abs_div, abs_neg, abs_of_pos hzPos, div_le_iff₀ hzPos]
    calc
      |w.onReal z| ≤ ‖w‖ := hW_abs z
      _ ≤ 2 * ‖w‖ * (55 / 56) := by linarith [norm_nonneg w]
      _ ≤ 2 * ‖w‖ * h z := by gcongr; exact hLo z
  have hβ0 : ∀ z, |β z| ≤ 2 * ‖w‖ := fun z => by
    have hzPos : 0 < h z := by linarith [hLo z]
    have hAbs : |β z| = |deriv w.onReal z| / h z := by
      dsimp [β]; rw [abs_neg, abs_div, hDeriv_h, abs_of_pos hzPos]
    rw [hAbs, div_le_iff₀ hzPos]
    calc
      |deriv w.onReal z| ≤ ‖w‖ := hW1_abs z
      _ ≤ 2 * ‖w‖ * (55 / 56) := by linarith [norm_nonneg w]
      _ ≤ 2 * ‖w‖ * h z := by gcongr; exact hLo z
  have hα_inc : ∀ a b : ℝ, |α a - α b| ≤ 4 * ‖w‖ * |a - b| ^ σ := fun a b => by
    have haP : 0 < h a := by linarith [hLo a]
    have hbP : 0 < h b := by linarith [hLo b]
    have haNe : 1 + w.onReal a ≠ 0 := by dsimp [h] at haP; linarith
    have hbNe : 1 + w.onReal b ≠ 0 := by dsimp [h] at hbP; linarith
    have hEq : α a - α b = (w.onReal b - w.onReal a) / (h a * h b) := by
      dsimp [α, h]; field_simp [haNe, hbNe]; ring
    rw [hEq, abs_div, abs_of_pos (mul_pos haP hbP), div_le_iff₀ (mul_pos haP hbP)]
    have hProd : (55 / 56 : ℝ) * (55 / 56) ≤ h a * h b :=
      mul_le_mul (hLo a) (hLo b) (by norm_num) (by linarith [hLo a])
    calc
      |w.onReal b - w.onReal a| ≤ 2 * ‖w‖ * |b - a| ^ σ := hW_inc b a
      _ = 2 * ‖w‖ * |a - b| ^ σ := by rw [abs_sub_comm]
      _ ≤ 4 * ‖w‖ * |a - b| ^ σ * ((55 / 56) * (55 / 56)) := by
          have hnn : 0 ≤ ‖w‖ * |a - b| ^ σ := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
          linarith
      _ ≤ 4 * ‖w‖ * |a - b| ^ σ * (h a * h b) := by gcongr
  have hβ_inc : ∀ a b : ℝ, |β a - β b| ≤ 6 * ‖w‖ * |a - b| ^ σ := fun a b => by
    have haP : 0 < h a := by linarith [hLo a]
    have hbP : 0 < h b := by linarith [hLo b]
    have haNe : 1 + w.onReal a ≠ 0 := by dsimp [h] at haP; linarith
    have hbNe : 1 + w.onReal b ≠ 0 := by dsimp [h] at hbP; linarith
    have hEq : β a - β b =
        ((deriv w.onReal b - deriv w.onReal a) * h a +
          deriv w.onReal a * (w.onReal a - w.onReal b)) / (h a * h b) := by
      dsimp [β]
      rw [hDeriv_h, hDeriv_h]
      dsimp only [h]
      field_simp [haNe, hbNe]
      ring
    have haUp : h a ≤ 57 / 56 := by
      have := abs_le.mp ((hW_abs a).trans hw)
      dsimp [h]; linarith
    have hProd : (55 / 56 : ℝ) * (55 / 56) ≤ h a * h b :=
      mul_le_mul (hLo a) (hLo b) (by norm_num) (by linarith [hLo a])
    rw [hEq, abs_div, abs_of_pos (mul_pos haP hbP), div_le_iff₀ (mul_pos haP hbP)]
    have hNum : |(deriv w.onReal b - deriv w.onReal a) * h a +
        deriv w.onReal a * (w.onReal a - w.onReal b)| ≤ 3 * ‖w‖ * |a - b| ^ σ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos haP]
      have t1 : |deriv w.onReal b - deriv w.onReal a| * h a ≤
          (2 * ‖w‖ * |a - b| ^ σ) * (57 / 56) := by
        refine mul_le_mul ?_ haUp (by positivity) (by positivity)
        simpa only [abs_sub_comm] using hW1_inc b a
      have t2 : |deriv w.onReal a| * |w.onReal a - w.onReal b| ≤
          (1 / 56) * (2 * ‖w‖ * |a - b| ^ σ) :=
        mul_le_mul ((hW1_abs a).trans hw) (hW_inc a b) (abs_nonneg _) (by positivity)
      linarith [mul_nonneg (norm_nonneg w) (Real.rpow_nonneg (abs_nonneg (a - b)) σ)]
    calc
      _ ≤ 3 * ‖w‖ * |a - b| ^ σ := hNum
      _ ≤ 6 * ‖w‖ * |a - b| ^ σ * ((55 / 56) * (55 / 56)) := by
          have hnn : 0 ≤ ‖w‖ * |a - b| ^ σ := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
          linarith
      _ ≤ 6 * ‖w‖ * |a - b| ^ σ * (h a * h b) := by gcongr
  have hDiffOp : ∀ x v : Cartesian, ∀ i : Fin 3,
      ((inverseDifferential 1 h x - ContinuousLinearMap.id ℝ Cartesian) v) i =
        match i with
        | 0 => α (x 2) * v 0 + (β (x 2) * x 0) * v 2
        | 1 => α (x 2) * v 1 + (β (x 2) * x 1) * v 2
        | 2 => 0 := by
    intro x v i
    fin_cases i <;> simp [inverseDifferential, α, β] <;> ring
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : ∀ i : Fin 3, |v i| ≤ ‖v‖ := fun i => by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have h0 : |((inverseDifferential 1 h x - ContinuousLinearMap.id ℝ Cartesian) v) 0| ≤
        4 * ‖w‖ * ‖v‖ := by
      rw [hDiffOp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      have t1 : |α (x 2)| * |v 0| ≤ (2 * ‖w‖) * ‖v‖ :=
        mul_le_mul (hα0 _) (hv 0) (abs_nonneg _) (by positivity)
      have t2 : |β (x 2)| * |x 0| * |v 2| ≤ (2 * ‖w‖) * 1 * ‖v‖ :=
        mul_le_mul (mul_le_mul (hβ0 _) (cyl_coord_bounds hx).1 (abs_nonneg _) (by positivity))
          (hv 2) (abs_nonneg _) (by positivity)
      linarith
    have h1 : |((inverseDifferential 1 h x - ContinuousLinearMap.id ℝ Cartesian) v) 1| ≤
        4 * ‖w‖ * ‖v‖ := by
      rw [hDiffOp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      have t1 : |α (x 2)| * |v 1| ≤ (2 * ‖w‖) * ‖v‖ :=
        mul_le_mul (hα0 _) (hv 1) (abs_nonneg _) (by positivity)
      have t2 : |β (x 2)| * |x 1| * |v 2| ≤ (2 * ‖w‖) * 1 * ‖v‖ :=
        mul_le_mul (mul_le_mul (hβ0 _) (cyl_coord_bounds hx).2 (abs_nonneg _) (by positivity))
          (hv 2) (abs_nonneg _) (by positivity)
      linarith
    have h2 : |((inverseDifferential 1 h x - ContinuousLinearMap.id ℝ Cartesian) v) 2| ≤ 0 := by
      rw [hDiffOp, abs_zero]
    exact (norm_cartesian_le_sum_abs h0 h1 h2).trans_eq (by ring)
  · have hDist2 : |x 2 - y 2| ^ σ ≤ dist x y ^ σ := by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hσ₀
      rw [← Real.norm_eq_abs, ← PiLp.sub_apply, dist_eq_norm]
      exact PiLp.norm_apply_le (x - y) 2
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : ∀ i : Fin 3, |v i| ≤ ‖v‖ := fun i => by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hProdInc : ∀ i : Fin 3, i = 0 ∨ i = 1 →
        |β (x 2) * x i - β (y 2) * y i| ≤ 10 * ‖w‖ * dist x y ^ σ := fun i hi => by
      have hEq : β (x 2) * x i - β (y 2) * y i =
          (β (x 2) - β (y 2)) * x i + β (y 2) * (x i - y i) := by ring
      rw [hEq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hx_le : |x i| ≤ 1 := by
        rcases hi with rfl | rfl
        · exact (cyl_coord_bounds hx).1
        · exact (cyl_coord_bounds hx).2
      have t1 : |β (x 2) - β (y 2)| * |x i| ≤ (6 * ‖w‖ * dist x y ^ σ) * 1 :=
        mul_le_mul ((hβ_inc _ _).trans (mul_le_mul_of_nonneg_left hDist2 (by positivity)))
          hx_le (abs_nonneg _) (by positivity)
      have t2 : |β (y 2)| * |x i - y i| ≤ (2 * ‖w‖) * (2 * dist x y ^ σ) :=
        mul_le_mul (hβ0 _) (cyl_coord_inc_transverse hσ₀ hσ₁ hx hy hi) (abs_nonneg _) (by positivity)
      linarith
    have h0 : |(((inverseDifferential 1 h x - ContinuousLinearMap.id ℝ Cartesian) -
        (inverseDifferential 1 h y - ContinuousLinearMap.id ℝ Cartesian)) v) 0| ≤
        14 * ‖w‖ * dist x y ^ σ * ‖v‖ := by
      rw [FunLike.coe_sub, Pi.sub_apply, PiLp.sub_apply, hDiffOp, hDiffOp]
      have hEq : (α (x 2) * v 0 + β (x 2) * x 0 * v 2) -
          (α (y 2) * v 0 + β (y 2) * y 0 * v 2) =
          (α (x 2) - α (y 2)) * v 0 + (β (x 2) * x 0 - β (y 2) * y 0) * v 2 := by ring
      rw [hEq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 : |α (x 2) - α (y 2)| * |v 0| ≤ (4 * ‖w‖ * dist x y ^ σ) * ‖v‖ :=
        mul_le_mul ((hα_inc _ _).trans (mul_le_mul_of_nonneg_left hDist2 (by positivity)))
          (hv 0) (abs_nonneg _) (by positivity)
      have t2 : |β (x 2) * x 0 - β (y 2) * y 0| * |v 2| ≤ (10 * ‖w‖ * dist x y ^ σ) * ‖v‖ :=
        mul_le_mul (hProdInc 0 (Or.inl rfl)) (hv 2) (abs_nonneg _) (by positivity)
      linarith
    have h1 : |(((inverseDifferential 1 h x - ContinuousLinearMap.id ℝ Cartesian) -
        (inverseDifferential 1 h y - ContinuousLinearMap.id ℝ Cartesian)) v) 1| ≤
        14 * ‖w‖ * dist x y ^ σ * ‖v‖ := by
      rw [FunLike.coe_sub, Pi.sub_apply, PiLp.sub_apply, hDiffOp, hDiffOp]
      have hEq : (α (x 2) * v 1 + β (x 2) * x 1 * v 2) -
          (α (y 2) * v 1 + β (y 2) * y 1 * v 2) =
          (α (x 2) - α (y 2)) * v 1 + (β (x 2) * x 1 - β (y 2) * y 1) * v 2 := by ring
      rw [hEq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 : |α (x 2) - α (y 2)| * |v 1| ≤ (4 * ‖w‖ * dist x y ^ σ) * ‖v‖ :=
        mul_le_mul ((hα_inc _ _).trans (mul_le_mul_of_nonneg_left hDist2 (by positivity)))
          (hv 1) (abs_nonneg _) (by positivity)
      have t2 : |β (x 2) * x 1 - β (y 2) * y 1| * |v 2| ≤ (10 * ‖w‖ * dist x y ^ σ) * ‖v‖ :=
        mul_le_mul (hProdInc 1 (Or.inr rfl)) (hv 2) (abs_nonneg _) (by positivity)
      linarith
    have h2 : |(((inverseDifferential 1 h x - ContinuousLinearMap.id ℝ Cartesian) -
        (inverseDifferential 1 h y - ContinuousLinearMap.id ℝ Cartesian)) v) 2| ≤ 0 := by
      rw [FunLike.coe_sub, Pi.sub_apply, PiLp.sub_apply, hDiffOp, hDiffOp,
        sub_self, abs_zero]
    exact (norm_cartesian_le_sum_abs h0 h1 h2).trans_eq (by ring)

private lemma norm_strain_le (A : Cartesian →L[ℝ] Cartesian) : ‖strain A‖ ≤ ‖A‖ := by
  have hEq : strain A = (1 / 2 : ℝ) • (A + A.adjoint) := rfl
  rw [hEq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hAdd := norm_add_le A A.adjoint
  rw [ContinuousLinearMap.adjoint.norm_map] at hAdd
  linarith

private lemma norm_stress_le (p : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    ‖stress 1 p A‖ ≤ 2 * ‖A‖ + |p| := by
  have hEq : stress 1 p A = (2 : ℝ) • strain A - p • ContinuousLinearMap.id ℝ Cartesian := by
    ext v i; simp [stress, strain]; ring
  rw [hEq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul, Real.norm_eq_abs]
  have hId : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hSt : ‖strain A‖ ≤ ‖A‖ := norm_strain_le A
  nlinarith [abs_nonneg p]

private lemma stress_one_sub (p₁ p₂ : ℝ) (A₁ A₂ : Cartesian →L[ℝ] Cartesian) :
    stress 1 p₁ A₁ - stress 1 p₂ A₂ =
      (2 : ℝ) • strain (A₁ - A₂) - (p₁ - p₂) • ContinuousLinearMap.id ℝ Cartesian := by
  ext v i; simp [stress, strain]; ring

private lemma abs_divergenceOf_le (A : Cartesian →L[ℝ] Cartesian) :
    |divergenceOf A| ≤ 3 * ‖A‖ := by
  unfold divergenceOf
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hTerm : ∀ i : Fin 3, |A (EuclideanSpace.single i 1) i| ≤ ‖A‖ := fun i => by
    have h1 : |A (EuclideanSpace.single i 1) i| ≤ ‖A (EuclideanSpace.single i 1)‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (A (EuclideanSpace.single i 1)) i
    have h2 : ‖A (EuclideanSpace.single i 1)‖ ≤ ‖A‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ :=
      A.le_opNorm _
    have hE : ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ = 1 := by
      simp only [PiLp.norm_single, norm_one]
    rw [hE, mul_one] at h2
    exact h1.trans h2
  calc
    ∑ i : Fin 3, |A (EuclideanSpace.single i 1) i| ≤ ∑ _i : Fin 3, ‖A‖ :=
      Finset.sum_le_sum fun i _ => hTerm i
    _ = 3 * ‖A‖ := by simp

private lemma cylTensor_residual_split {σ M : ℝ} (w : WindowPerturbation σ M)
    (G_cyl : CylinderHolder σ (Cartesian →L[ℝ] Cartesian)) (q_cyl : CylinderHolder σ ℝ)
    (z : ↥cylinderClosure) :
    let h := fun z => 1 + w.onReal z
    let J := inverseDifferential 1 h
    let B := fun x => J x - ContinuousLinearMap.id ℝ Cartesian
    let S₁ := stress 1 (q_cyl z) ((G_cyl z).comp (J z.1))
    let S₀ := stress 1 (q_cyl z) (G_cyl z)
    stressOfWeakGradient 1 h G_cyl.toCartesian q_cyl.toCartesian z.1 -
        stress 1 (q_cyl.toCartesian z.1) (G_cyl.toCartesian z.1) =
      (h (z.1 2) ^ 2 - 1) • (S₁.comp (J z.1).adjoint) + S₁.comp (B z.1).adjoint +
        (S₁ - S₀) := by
  simp only [stressOfWeakGradient, div_one, CylinderHolder.toCartesian_apply_mem _ z.2]
  ext v i
  simp [sub_eq_add_neg, add_smul, ContinuousLinearMap.comp_add, ContinuousLinearMap.adjoint_id]

private lemma norm_cylTensor_residual_sup {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (hwSmall : ‖w‖ ≤ 1 / 56)
    (G_cyl : CylinderHolder σ (Cartesian →L[ℝ] Cartesian)) (q_cyl : CylinderHolder σ ℝ)
    (Φ : CylinderHolder σ (Cartesian →L[ℝ] Cartesian))
    (hSolStress : ∀ x ∈ cylinderClosure,
      stress 1 (q_cyl.toCartesian x) (G_cyl.toCartesian x) + Φ.toCartesian x =
        stressOfWeakGradient 1 (fun z => 1 + w.onReal z) G_cyl.toCartesian q_cyl.toCartesian x)
    (x : ↥cylinderClosure) :
    ‖Φ x‖ ≤ 100 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) := by
  let h : ℝ → ℝ := fun z => 1 + w.onReal z
  have hW_abs : ∀ z, |w.onReal z| ≤ ‖w‖ := fun z => w.val.abs_apply_le z
  obtain ⟨hB_sup, _⟩ := norm_invDiff_sub_id_bounds hσ₀ hσ₁ w hwSmall
  let J : Cartesian → Cartesian →L[ℝ] Cartesian := inverseDifferential 1 h
  let B : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => J x - ContinuousLinearMap.id ℝ Cartesian
  have hJ_sup : ∀ x ∈ cylinderClosure, ‖J x‖ ≤ 2 := fun x hx => by
    have hEq : J x = ContinuousLinearMap.id ℝ Cartesian + B x := (add_sub_cancel _ _).symm
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    have hId : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith [hB_sup x hx]
  let a : ℝ → ℝ := fun z => h z ^ 2 - 1
  have ha0 : ∀ z, |a z| ≤ 3 * ‖w‖ := fun z => by
    have hEq : a z = w.onReal z * (2 + w.onReal z) := by dsimp [a, h]; ring
    rw [hEq, abs_mul]
    have h2 : |2 + w.onReal z| ≤ 3 := by
      have := abs_le.mp ((hW_abs z).trans hwSmall)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul (hW_abs z) h2 (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  let S₁ := stress 1 (q_cyl x) ((G_cyl x).comp (J x.1))
  let S₀ := stress 1 (q_cyl x) (G_cyl x)
  have hS₁_norm : ‖S₁‖ ≤ 4 * (‖G_cyl‖ + ‖q_cyl‖) := by
    refine (norm_stress_le (q_cyl x) _).trans ?_
    have hGJ : ‖(G_cyl x).comp (J x.1)‖ ≤ 2 * ‖G_cyl‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (G_cyl.norm_apply_le x) (hJ_sup x.1 x.2) (norm_nonneg _) (norm_nonneg _)) |>.trans_eq (by ring)
    have hq : |q_cyl x| ≤ ‖q_cyl‖ := by
      simpa only [Real.norm_eq_abs] using q_cyl.norm_apply_le x
    linarith [norm_nonneg G_cyl, norm_nonneg q_cyl]
  have hEq := hSolStress x.1 x.2
  have hVal : Φ x = stressOfWeakGradient 1 h G_cyl.toCartesian q_cyl.toCartesian x.1 -
      stress 1 (q_cyl.toCartesian x.1) (G_cyl.toCartesian x.1) := by
    have := eq_sub_of_add_eq' hEq
    simpa only [CylinderHolder.toCartesian_apply_mem _ x.2] using this
  rw [hVal, cylTensor_residual_split w G_cyl q_cyl x]
  have p1 : ‖a (x.1 2) • (S₁.comp (J x.1).adjoint)‖ ≤ 24 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hJA : ‖(J x.1).adjoint‖ ≤ 2 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hJ_sup x.1 x.2
    have hSJ : ‖S₁.comp (J x.1).adjoint‖ ≤ 8 * (‖G_cyl‖ + ‖q_cyl‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hS₁_norm hJA (norm_nonneg _) (by positivity)) |>.trans_eq (by ring)
    exact (mul_le_mul (ha0 _) hSJ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have p2 : ‖S₁.comp (B x.1).adjoint‖ ≤ 32 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) := by
    have hBA : ‖(B x.1).adjoint‖ ≤ 8 * ‖w‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hB_sup x.1 x.2
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hS₁_norm hBA (norm_nonneg _) (by positivity)) |>.trans_eq (by ring)
  have p3 : ‖S₁ - S₀‖ ≤ 16 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) := by
    have hEqS : S₁ - S₀ = (2 : ℝ) • strain ((G_cyl x).comp (B x.1)) := by
      dsimp [S₁, S₀]
      rw [stress_one_sub, sub_self, show (0 : ℝ) • ContinuousLinearMap.id ℝ Cartesian = 0 by ext v; simp,
        sub_zero]
      have hSubB : (G_cyl x).comp (J x.1) - G_cyl x = (G_cyl x).comp (B x.1) := by
        ext v i; simp [B, sub_apply, comp_apply]
      rw [hSubB]
    rw [hEqS, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hCB : ‖(G_cyl x).comp (B x.1)‖ ≤ ‖G_cyl‖ * (8 * ‖w‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (G_cyl.norm_apply_le x) (hB_sup x.1 x.2) (norm_nonneg _) (norm_nonneg _))
    have := (norm_strain_le _).trans hCB
    have hWq : 0 ≤ ‖w‖ * ‖q_cyl‖ := mul_nonneg (norm_nonneg w) (norm_nonneg q_cyl)
    linarith
  have hnn : 0 ≤ ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) := by positivity
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add p1 p2)) p3)).trans
    (by linarith)

private lemma cylTensor_S1_diff {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (hwSmall : ‖w‖ ≤ 1 / 56)
    (G_cyl : CylinderHolder σ (Cartesian →L[ℝ] Cartesian)) (q_cyl : CylinderHolder σ ℝ)
    (x y' : ↥cylinderClosure) :
    let J := inverseDifferential 1 (fun z => 1 + w.onReal z)
    ‖stress 1 (q_cyl x) ((G_cyl x).comp (J x.1)) -
        stress 1 (q_cyl y') ((G_cyl y').comp (J y'.1))‖ ≤
      6 * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ := by
  intro J
  obtain ⟨hB_sup, hB_inc⟩ := norm_invDiff_sub_id_bounds hσ₀ hσ₁ w hwSmall
  let B : Cartesian → Cartesian →L[ℝ] Cartesian := fun z => J z - ContinuousLinearMap.id ℝ Cartesian
  have hJ_sup : ∀ z ∈ cylinderClosure, ‖J z‖ ≤ 2 := fun z hz => by
    rw [show J z = ContinuousLinearMap.id ℝ Cartesian + B z from (add_sub_cancel _ _).symm]
    refine (norm_add_le _ _).trans ?_
    have hId : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith [hB_sup z hz]
  have hJ_inc : ∀ z₁ ∈ cylinderClosure, ∀ z₂ ∈ cylinderClosure,
      ‖J z₁ - J z₂‖ ≤ 28 * ‖w‖ * dist z₁ z₂ ^ σ := fun z₁ hz₁ z₂ hz₂ => by
    rw [show J z₁ - J z₂ = B z₁ - B z₂ by simp [B]]
    exact hB_inc z₁ hz₁ z₂ hz₂
  have hEq : stress 1 (q_cyl x) ((G_cyl x).comp (J x.1)) -
        stress 1 (q_cyl y') ((G_cyl y').comp (J y'.1)) =
      (2 : ℝ) • strain ((G_cyl x - G_cyl y').comp (J x.1) + (G_cyl y').comp (J x.1 - J y'.1)) -
        (q_cyl x - q_cyl y') • ContinuousLinearMap.id ℝ Cartesian := by
    rw [stress_one_sub]
    have hM : (G_cyl x).comp (J x.1) - (G_cyl y').comp (J y'.1) =
        (G_cyl x - G_cyl y').comp (J x.1) + (G_cyl y').comp (J x.1 - J y'.1) := by
      ext v i; simp [sub_apply, comp_apply]
    rw [hM]
  rw [hEq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul, Real.norm_eq_abs]
  have h1 : ‖(G_cyl x - G_cyl y').comp (J x.1)‖ ≤ 2 * ‖G_cyl‖ * dist x.1 y'.1 ^ σ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (G_cyl.norm_sub_le_holder x y') (hJ_sup x.1 x.2)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have h2 : ‖(G_cyl y').comp (J x.1 - J y'.1)‖ ≤ 1 * ‖G_cyl‖ * dist x.1 y'.1 ^ σ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hJ : ‖J x.1 - J y'.1‖ ≤ 1 * dist x.1 y'.1 ^ σ := by
      have := hJ_inc x.1 x.2 y'.1 y'.2
      have hw1 : 28 * ‖w‖ ≤ 1 := by linarith
      exact this.trans (mul_le_mul_of_nonneg_right hw1 (Real.rpow_nonneg dist_nonneg _))
    exact (mul_le_mul (G_cyl.norm_apply_le y') hJ (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  have hSt : 2 * ‖strain ((G_cyl x - G_cyl y').comp (J x.1) + (G_cyl y').comp (J x.1 - J y'.1))‖ ≤
      6 * ‖G_cyl‖ * dist x.1 y'.1 ^ σ := by
    have := (norm_strain_le _).trans ((norm_add_le _ _).trans (add_le_add h1 h2))
    linarith
  have hq : |q_cyl x - q_cyl y'| * ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤
      ‖q_cyl‖ * dist x.1 y'.1 ^ σ := by
    have hqi : |q_cyl x - q_cyl y'| ≤ ‖q_cyl‖ * dist x.1 y'.1 ^ σ := by
      simpa only [Real.norm_eq_abs] using q_cyl.norm_sub_le_holder x y'
    have hId : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (mul_le_mul hqi hId (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hQd : 0 ≤ ‖q_cyl‖ * dist x.1 y'.1 ^ σ :=
    mul_nonneg (norm_nonneg q_cyl) (Real.rpow_nonneg dist_nonneg _)
  linarith

private lemma cylTensor_P1 {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (hwSmall : ‖w‖ ≤ 1 / 56)
    (G_cyl : CylinderHolder σ (Cartesian →L[ℝ] Cartesian)) (q_cyl : CylinderHolder σ ℝ)
    (x y' : ↥cylinderClosure) :
    let h := fun z => 1 + w.onReal z
    let J := inverseDifferential 1 h
    let a := fun z => h z ^ 2 - 1
    let S₁ := fun z : ↥cylinderClosure => stress 1 (q_cyl z) ((G_cyl z).comp (J z.1))
    ‖a (x.1 2) • ((S₁ x).comp (J x.1).adjoint) -
        a (y'.1 2) • ((S₁ y').comp (J y'.1).adjoint)‖ ≤
      200 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ := by
  intro h J a S₁
  have hW_abs : ∀ z, |w.onReal z| ≤ ‖w‖ := fun z => w.val.abs_apply_le z
  have hW1_abs : ∀ z, |deriv w.onReal z| ≤ ‖w‖ := fun z => by
    rw [← iteratedDeriv_one]; exact w.val.abs_iteratedDeriv_le (j := 1) (by norm_num) z
  have hW_inc : ∀ c d : ℝ, |w.onReal c - w.onReal d| ≤ 2 * ‖w‖ * |c - d| ^ σ := fun c d =>
    line_holder_inc_of_jet1 hσ₀ hσ₁ (norm_nonneg w) (w.val.contDiff.of_le (by norm_num))
      hW_abs hW1_abs c d
  obtain ⟨hB_sup, hB_inc⟩ := norm_invDiff_sub_id_bounds hσ₀ hσ₁ w hwSmall
  let B : Cartesian → Cartesian →L[ℝ] Cartesian := fun z => J z - ContinuousLinearMap.id ℝ Cartesian
  have hJ_sup : ∀ z ∈ cylinderClosure, ‖J z‖ ≤ 2 := fun z hz => by
    rw [show J z = ContinuousLinearMap.id ℝ Cartesian + B z from (add_sub_cancel _ _).symm]
    refine (norm_add_le _ _).trans ?_
    have hId : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith [hB_sup z hz]
  have hJ_inc : ∀ z₁ ∈ cylinderClosure, ∀ z₂ ∈ cylinderClosure,
      ‖J z₁ - J z₂‖ ≤ 28 * ‖w‖ * dist z₁ z₂ ^ σ := fun z₁ hz₁ z₂ hz₂ => by
    rw [show J z₁ - J z₂ = B z₁ - B z₂ by simp [B]]
    exact hB_inc z₁ hz₁ z₂ hz₂
  have ha0 : ∀ z, |a z| ≤ 3 * ‖w‖ := fun z => by
    have hEq : a z = w.onReal z * (2 + w.onReal z) := by dsimp [a, h]; ring
    rw [hEq, abs_mul]
    have h2 : |2 + w.onReal z| ≤ 3 := by
      have := abs_le.mp ((hW_abs z).trans hwSmall)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul (hW_abs z) h2 (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  have ha_inc : ∀ z₁ z₂ : ℝ, |a z₁ - a z₂| ≤ 6 * ‖w‖ * |z₁ - z₂| ^ σ := fun z₁ z₂ => by
    have hEq : a z₁ - a z₂ = (w.onReal z₁ - w.onReal z₂) * (2 + w.onReal z₁ + w.onReal z₂) := by
      dsimp [a, h]; ring
    rw [hEq, abs_mul]
    have h12 : |2 + w.onReal z₁ + w.onReal z₂| ≤ 3 := by
      have h1 := abs_le.mp ((hW_abs z₁).trans hwSmall)
      have h2 := abs_le.mp ((hW_abs z₂).trans hwSmall)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |w.onReal z₁ - w.onReal z₂| * |2 + w.onReal z₁ + w.onReal z₂|
          ≤ (2 * ‖w‖ * |z₁ - z₂| ^ σ) * 3 :=
        mul_le_mul (hW_inc z₁ z₂) h12 (abs_nonneg _) (by positivity)
      _ = 6 * ‖w‖ * |z₁ - z₂| ^ σ := by ring
  have hS₁_norm : ∀ z : ↥cylinderClosure, ‖S₁ z‖ ≤ 4 * (‖G_cyl‖ + ‖q_cyl‖) := fun z => by
    refine (norm_stress_le (q_cyl z) _).trans ?_
    have hGJ : ‖(G_cyl z).comp (J z.1)‖ ≤ 2 * ‖G_cyl‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (G_cyl.norm_apply_le z) (hJ_sup z.1 z.2) (norm_nonneg _) (norm_nonneg _)) |>.trans_eq (by ring)
    have hq : |q_cyl z| ≤ ‖q_cyl‖ := by
      simpa only [Real.norm_eq_abs] using q_cyl.norm_apply_le z
    linarith [norm_nonneg G_cyl, norm_nonneg q_cyl]
  have hS₁_diff : ‖S₁ x - S₁ y'‖ ≤ 6 * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ :=
    cylTensor_S1_diff hσ₀ hσ₁ w hwSmall G_cyl q_cyl x y'
  have hDist2 : |x.1 2 - y'.1 2| ^ σ ≤ dist x.1 y'.1 ^ σ := by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hσ₀
    rw [← Real.norm_eq_abs, ← PiLp.sub_apply, dist_eq_norm]
    exact PiLp.norm_apply_le (x.1 - y'.1) 2
  have hEq : a (x.1 2) • ((S₁ x).comp (J x.1).adjoint) -
        a (y'.1 2) • ((S₁ y').comp (J y'.1).adjoint) =
      (a (x.1 2) - a (y'.1 2)) • ((S₁ x).comp (J x.1).adjoint) +
        a (y'.1 2) • (((S₁ x - S₁ y').comp (J x.1).adjoint) +
          ((S₁ y').comp (J x.1 - J y'.1).adjoint)) := by
    simp only [sub_smul, smul_add, smul_sub, ContinuousLinearMap.sub_comp,
      map_sub ContinuousLinearMap.adjoint, ContinuousLinearMap.comp_sub]
    abel
  rw [hEq]
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖(a (x.1 2) - a (y'.1 2)) • ((S₁ x).comp (J x.1).adjoint)‖ ≤
      48 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hJA : ‖(J x.1).adjoint‖ ≤ 2 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hJ_sup x.1 x.2
    have hSJ : ‖(S₁ x).comp (J x.1).adjoint‖ ≤ 8 * (‖G_cyl‖ + ‖q_cyl‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hS₁_norm x) hJA (norm_nonneg _) (by positivity)) |>.trans_eq (by ring)
    have hA : |a (x.1 2) - a (y'.1 2)| ≤ 6 * ‖w‖ * dist x.1 y'.1 ^ σ :=
      (ha_inc _ _).trans (mul_le_mul_of_nonneg_left hDist2 (by positivity))
    exact (mul_le_mul hA hSJ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have t2 : ‖a (y'.1 2) • (((S₁ x - S₁ y').comp (J x.1).adjoint) +
        ((S₁ y').comp (J x.1 - J y'.1).adjoint))‖ ≤
      152 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hJA : ‖(J x.1).adjoint‖ ≤ 2 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hJ_sup x.1 x.2
    have hJdiff : ‖(J x.1 - J y'.1).adjoint‖ ≤ 1 * dist x.1 y'.1 ^ σ := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      have := hJ_inc x.1 x.2 y'.1 y'.2
      have hw1 : 28 * ‖w‖ ≤ 1 := by linarith
      exact this.trans (mul_le_mul_of_nonneg_right hw1 (Real.rpow_nonneg dist_nonneg _))
    have hK1 : ‖(S₁ x - S₁ y').comp (J x.1).adjoint‖ ≤
        12 * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hS₁_diff hJA (norm_nonneg _) (by positivity)) |>.trans_eq (by ring)
    have hK2 : ‖(S₁ y').comp (J x.1 - J y'.1).adjoint‖ ≤
        4 * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hS₁_norm y') hJdiff (norm_nonneg _) (by positivity)) |>.trans_eq (by ring)
    have hSum := (norm_add_le _ _).trans (add_le_add hK1 hK2)
    have hMul := mul_le_mul (ha0 (y'.1 2)) hSum (norm_nonneg _) (by positivity)
    have hnn : 0 ≤ ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ := by positivity
    linarith
  linarith

private lemma norm_cylTensor_residual_inc {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (hwSmall : ‖w‖ ≤ 1 / 56)
    (G_cyl : CylinderHolder σ (Cartesian →L[ℝ] Cartesian)) (q_cyl : CylinderHolder σ ℝ)
    (Φ : CylinderHolder σ (Cartesian →L[ℝ] Cartesian))
    (hSolStress : ∀ x ∈ cylinderClosure,
      stress 1 (q_cyl.toCartesian x) (G_cyl.toCartesian x) + Φ.toCartesian x =
        stressOfWeakGradient 1 (fun z => 1 + w.onReal z) G_cyl.toCartesian q_cyl.toCartesian x)
    (x y' : ↥cylinderClosure) :
    ‖Φ x - Φ y'‖ ≤ 800 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ := by
  let h : ℝ → ℝ := fun z => 1 + w.onReal z
  have hW_abs : ∀ z, |w.onReal z| ≤ ‖w‖ := fun z => w.val.abs_apply_le z
  have hW1_abs : ∀ z, |deriv w.onReal z| ≤ ‖w‖ := fun z => by
    rw [← iteratedDeriv_one]; exact w.val.abs_iteratedDeriv_le (j := 1) (by norm_num) z
  have hW_inc : ∀ a b : ℝ, |w.onReal a - w.onReal b| ≤ 2 * ‖w‖ * |a - b| ^ σ := fun a b =>
    line_holder_inc_of_jet1 hσ₀ hσ₁ (norm_nonneg w) (w.val.contDiff.of_le (by norm_num))
      hW_abs hW1_abs a b
  obtain ⟨hB_sup, hB_inc⟩ := norm_invDiff_sub_id_bounds hσ₀ hσ₁ w hwSmall
  let J : Cartesian → Cartesian →L[ℝ] Cartesian := inverseDifferential 1 h
  let B : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => J x - ContinuousLinearMap.id ℝ Cartesian
  have hJ_sup : ∀ x ∈ cylinderClosure, ‖J x‖ ≤ 2 := fun x hx => by
    have hEq : J x = ContinuousLinearMap.id ℝ Cartesian + B x := (add_sub_cancel _ _).symm
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    have hId : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith [hB_sup x hx]
  have hJ_inc : ∀ x ∈ cylinderClosure, ∀ y' ∈ cylinderClosure,
      ‖J x - J y'‖ ≤ 28 * ‖w‖ * dist x y' ^ σ := fun x hx y' hy' => by
    have hEq : J x - J y' = B x - B y' := by simp [B]
    rw [hEq]
    exact hB_inc x hx y' hy'
  let a : ℝ → ℝ := fun z => h z ^ 2 - 1
  have ha0 : ∀ z, |a z| ≤ 3 * ‖w‖ := fun z => by
    have hEq : a z = w.onReal z * (2 + w.onReal z) := by dsimp [a, h]; ring
    rw [hEq, abs_mul]
    have h2 : |2 + w.onReal z| ≤ 3 := by
      have := abs_le.mp ((hW_abs z).trans hwSmall)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul (hW_abs z) h2 (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  have ha_inc : ∀ z₁ z₂ : ℝ, |a z₁ - a z₂| ≤ 6 * ‖w‖ * |z₁ - z₂| ^ σ := fun z₁ z₂ => by
    have hEq : a z₁ - a z₂ = (w.onReal z₁ - w.onReal z₂) * (2 + w.onReal z₁ + w.onReal z₂) := by
      dsimp [a, h]; ring
    rw [hEq, abs_mul]
    have h12 : |2 + w.onReal z₁ + w.onReal z₂| ≤ 3 := by
      have h1 := abs_le.mp ((hW_abs z₁).trans hwSmall)
      have h2 := abs_le.mp ((hW_abs z₂).trans hwSmall)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |w.onReal z₁ - w.onReal z₂| * |2 + w.onReal z₁ + w.onReal z₂|
          ≤ (2 * ‖w‖ * |z₁ - z₂| ^ σ) * 3 :=
        mul_le_mul (hW_inc z₁ z₂) h12 (abs_nonneg _) (by positivity)
      _ = 6 * ‖w‖ * |z₁ - z₂| ^ σ := by ring
  let S₁ : ↥cylinderClosure → Cartesian →L[ℝ] Cartesian := fun z =>
    stress 1 (q_cyl z) ((G_cyl z).comp (J z.1))
  let S₀ : ↥cylinderClosure → Cartesian →L[ℝ] Cartesian := fun z =>
    stress 1 (q_cyl z) (G_cyl z)
  have hS₁_norm : ∀ z : ↥cylinderClosure, ‖S₁ z‖ ≤ 4 * (‖G_cyl‖ + ‖q_cyl‖) := fun z => by
    refine (norm_stress_le (q_cyl z) _).trans ?_
    have hGJ : ‖(G_cyl z).comp (J z.1)‖ ≤ 2 * ‖G_cyl‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (G_cyl.norm_apply_le z) (hJ_sup z.1 z.2) (norm_nonneg _) (norm_nonneg _)) |>.trans_eq (by ring)
    have hq : |q_cyl z| ≤ ‖q_cyl‖ := by
      simpa only [Real.norm_eq_abs] using q_cyl.norm_apply_le z
    linarith [norm_nonneg G_cyl, norm_nonneg q_cyl]
  have hValX : Φ x = stressOfWeakGradient 1 h G_cyl.toCartesian q_cyl.toCartesian x.1 -
      stress 1 (q_cyl.toCartesian x.1) (G_cyl.toCartesian x.1) := by
    have := eq_sub_of_add_eq' (hSolStress x.1 x.2)
    simpa only [CylinderHolder.toCartesian_apply_mem _ x.2] using this
  have hValY : Φ y' = stressOfWeakGradient 1 h G_cyl.toCartesian q_cyl.toCartesian y'.1 -
      stress 1 (q_cyl.toCartesian y'.1) (G_cyl.toCartesian y'.1) := by
    have := eq_sub_of_add_eq' (hSolStress y'.1 y'.2)
    simpa only [CylinderHolder.toCartesian_apply_mem _ y'.2] using this
  have hS₁_diff : ‖S₁ x - S₁ y'‖ ≤ 6 * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ :=
    cylTensor_S1_diff hσ₀ hσ₁ w hwSmall G_cyl q_cyl x y'
  rw [hValX, hValY, cylTensor_residual_split w G_cyl q_cyl x, cylTensor_residual_split w G_cyl q_cyl y']
  have hP1 : ‖a (x.1 2) • ((S₁ x).comp (J x.1).adjoint) -
        a (y'.1 2) • ((S₁ y').comp (J y'.1).adjoint)‖ ≤
      200 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ :=
    cylTensor_P1 hσ₀ hσ₁ w hwSmall G_cyl q_cyl x y'
  have hP2 : ‖(S₁ x).comp (B x.1).adjoint - (S₁ y').comp (B y'.1).adjoint‖ ≤
      200 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ := by
    have hEq : (S₁ x).comp (B x.1).adjoint - (S₁ y').comp (B y'.1).adjoint =
        (S₁ x - S₁ y').comp (B x.1).adjoint + (S₁ y').comp (B x.1 - B y'.1).adjoint := by
      simp only [ContinuousLinearMap.sub_comp, map_sub ContinuousLinearMap.adjoint,
        ContinuousLinearMap.comp_sub]
      abel
    rw [hEq]
    have hBA : ‖(B x.1).adjoint‖ ≤ 8 * ‖w‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hB_sup x.1 x.2
    have hBdiff : ‖(B x.1 - B y'.1).adjoint‖ ≤ 28 * ‖w‖ * dist x.1 y'.1 ^ σ := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hB_inc x.1 x.2 y'.1 y'.2
    have t1 : ‖(S₁ x - S₁ y').comp (B x.1).adjoint‖ ≤
        48 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hS₁_diff hBA (norm_nonneg _) (by positivity)) |>.trans_eq (by ring)
    have t2 : ‖(S₁ y').comp (B x.1 - B y'.1).adjoint‖ ≤
        112 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hS₁_norm y') hBdiff (norm_nonneg _) (by positivity)) |>.trans_eq (by ring)
    have hnn : 0 ≤ ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ := by positivity
    exact ((norm_add_le _ _).trans (add_le_add t1 t2)).trans (by linarith)
  have hP3 : ‖(S₁ x - S₀ x) - (S₁ y' - S₀ y')‖ ≤
      100 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ := by
    have hEqZ : ∀ z : ↥cylinderClosure, S₁ z - S₀ z = (2 : ℝ) • strain ((G_cyl z).comp (B z.1)) := fun z => by
      dsimp [S₁, S₀]
      rw [stress_one_sub, sub_self, show (0 : ℝ) • ContinuousLinearMap.id ℝ Cartesian = 0 by ext v; simp,
        sub_zero]
      have hSubB : (G_cyl z).comp (J z.1) - G_cyl z = (G_cyl z).comp (B z.1) := by
        ext v i; simp [B, sub_apply, comp_apply]
      rw [hSubB]
    rw [hEqZ x, hEqZ y']
    have hEqDiff : (2 : ℝ) • strain ((G_cyl x).comp (B x.1)) - (2 : ℝ) • strain ((G_cyl y').comp (B y'.1)) =
        (2 : ℝ) • strain ((G_cyl x - G_cyl y').comp (B x.1) + (G_cyl y').comp (B x.1 - B y'.1)) := by
      rw [← smul_sub (2 : ℝ) (strain ((G_cyl x).comp (B x.1))) (strain ((G_cyl y').comp (B y'.1)))]
      congr 1
      have hStSub : ∀ A₁ A₂ : Cartesian →L[ℝ] Cartesian, strain A₁ - strain A₂ = strain (A₁ - A₂) :=
        fun A₁ A₂ => by ext v i; simp [strain, sub_apply]; ring
      rw [hStSub]
      congr 1
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      abel
    rw [hEqDiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have t1 : ‖(G_cyl x - G_cyl y').comp (B x.1)‖ ≤
        8 * ‖w‖ * ‖G_cyl‖ * dist x.1 y'.1 ^ σ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (G_cyl.norm_sub_le_holder x y') (hB_sup x.1 x.2) (norm_nonneg _) (by positivity)) |>.trans_eq (by ring)
    have t2 : ‖(G_cyl y').comp (B x.1 - B y'.1)‖ ≤
        28 * ‖w‖ * ‖G_cyl‖ * dist x.1 y'.1 ^ σ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (G_cyl.norm_apply_le y') (hB_inc x.1 x.2 y'.1 y'.2) (norm_nonneg _) (norm_nonneg _)) |>.trans_eq (by ring)
    have hSt := (norm_strain_le _).trans ((norm_add_le _ _).trans (add_le_add t1 t2))
    have hnn1 : 0 ≤ ‖w‖ * ‖G_cyl‖ * dist x.1 y'.1 ^ σ := by positivity
    have hnn2 : 0 ≤ ‖w‖ * ‖q_cyl‖ * dist x.1 y'.1 ^ σ := by positivity
    linarith
  have hSubTri : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : Cartesian →L[ℝ] Cartesian,
      ‖(a₁ + b₁ + c₁) - (a₂ + b₂ + c₂)‖ ≤ ‖a₁ - a₂‖ + ‖b₁ - b₂‖ + ‖c₁ - c₂‖ := fun a₁ a₂ b₁ b₂ c₁ c₂ => by
    rw [show (a₁ + b₁ + c₁) - (a₂ + b₂ + c₂) = (a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂) by abel]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (hSubTri _ _ _ _ _ _).trans ((add_le_add (add_le_add hP1 hP2) hP3).trans ?_)
  have hnn : 0 ≤ ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) * dist x.1 y'.1 ^ σ := by positivity
  linarith

private lemma norm_cylTensor_residual_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (hwSmall : ‖w‖ ≤ 1 / 56)
    (G_cyl : CylinderHolder σ (Cartesian →L[ℝ] Cartesian)) (q_cyl : CylinderHolder σ ℝ)
    (Φ : CylinderHolder σ (Cartesian →L[ℝ] Cartesian))
    (hSolStress : ∀ x ∈ cylinderClosure,
      stress 1 (q_cyl.toCartesian x) (G_cyl.toCartesian x) + Φ.toCartesian x =
        stressOfWeakGradient 1 (fun z => 1 + w.onReal z) G_cyl.toCartesian q_cyl.toCartesian x) :
    ‖Φ‖ ≤ 900 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) := by
  have hΦ_sup := norm_cylTensor_residual_sup hσ₀ hσ₁ w hwSmall G_cyl q_cyl Φ hSolStress
  have hΦ_inc := norm_cylTensor_residual_inc hσ₀ hσ₁ w hwSmall G_cyl q_cyl Φ hSolStress
  have hContΦ : Continuous Φ :=
    (Φ.continuousOn_toCartesian.comp_continuous continuous_subtype_val fun x => x.2).congr
      fun x => CylinderHolder.toCartesian_apply_mem Φ x.2
  exact le_of_eq_of_le (congrArg norm (CylinderHolder.ext fun _ => rfl))
    ((CylinderHolder.norm_ofBounds_le hContΦ (100 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖))
      (800 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖)) (by positivity) (by positivity) hΦ_sup hΦ_inc).trans_eq
      (by ring))

private lemma norm_cylDiv_residual_le {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : WindowPerturbation σ M) (hwSmall : ‖w‖ ≤ 1 / 56)
    (G_cyl : CylinderHolder σ (Cartesian →L[ℝ] Cartesian)) (Q : CylinderHolder σ ℝ)
    (hGradDiv : ∀ x ∈ graphTube unitCylH, divergenceOf (G_cyl.toCartesian x) = Q.toCartesian x)
    (hSolDiv : ∀ x ∈ graphTube unitCylH,
      divergenceOf ((G_cyl.toCartesian x).comp (inverseDifferential 1 (fun z => 1 + w.onReal z) x)) = 0) :
    ‖Q‖ ≤ 132 * ‖w‖ * ‖G_cyl‖ := by
  let h : ℝ → ℝ := fun z => 1 + w.onReal z
  have hW_abs : ∀ z, |w.onReal z| ≤ ‖w‖ := fun z => w.val.abs_apply_le z
  have hLo : ∀ z, (55 / 56 : ℝ) ≤ h z := fun z => by
    have := abs_le.mp ((hW_abs z).trans hwSmall); dsimp [h]; linarith
  obtain ⟨hB_sup, hB_inc⟩ := norm_invDiff_sub_id_bounds hσ₀ hσ₁ w hwSmall
  let J : Cartesian → Cartesian →L[ℝ] Cartesian := inverseDifferential 1 h
  let B : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => J x - ContinuousLinearMap.id ℝ Cartesian
  have hC1 : ContDiff ℝ 1 h := contDiff_const.add (w.val.contDiff.of_le (by norm_num))
  have hContInv : Continuous J := by
    let E : Fin 3 → Fin 3 → Cartesian →L[ℝ] Cartesian := fun i j =>
      ContinuousLinearMap.smulRight (EuclideanSpace.proj j) (EuclideanSpace.single i (1 : ℝ))
    have hEqInv : J = fun x =>
        (1 / h (x 2)) • E 0 0 + (-(deriv h (x 2) / h (x 2)) * x 0) • E 0 2 +
        (1 / h (x 2)) • E 1 1 + (-(deriv h (x 2) / h (x 2)) * x 1) • E 1 2 + E 2 2 := by
      ext x v i
      fin_cases i
      · simp [J, inverseDifferential, E, ContinuousLinearMap.smulRight_apply]
      · simp [J, inverseDifferential, E, ContinuousLinearMap.smulRight_apply]
      · simp [J, inverseDifferential, E, ContinuousLinearMap.smulRight_apply]
    rw [hEqInv]
    have hZ : Continuous (fun x : Cartesian => x 2) := (EuclideanSpace.proj 2).continuous
    have hX0 : Continuous (fun x : Cartesian => x 0) := (EuclideanSpace.proj 0).continuous
    have hX1 : Continuous (fun x : Cartesian => x 1) := (EuclideanSpace.proj 1).continuous
    have hhC : Continuous (fun x : Cartesian => h (x 2)) := hC1.continuous.comp hZ
    have hdC : Continuous (fun x : Cartesian => deriv h (x 2)) :=
      (hC1.continuous_deriv (by norm_num)).comp hZ
    have hhNe : ∀ x : Cartesian, h (x 2) ≠ 0 := fun x => by linarith [hLo (x 2)]
    refine (((((continuous_const.div hhC hhNe).smul continuous_const).add
      ((((hdC.div hhC hhNe).neg).mul hX0).smul continuous_const)).add
      ((continuous_const.div hhC hhNe).smul continuous_const)).add
      ((((hdC.div hhC hhNe).neg).mul hX1).smul continuous_const)).add continuous_const
  have hContB : Continuous B := hContInv.sub continuous_const
  have hDivCont : Continuous (divergenceOf : (Cartesian →L[ℝ] Cartesian) → ℝ) := by
    unfold divergenceOf
    refine continuous_finsetSum _ fun i _ => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp
      (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ))).continuous
  have hQ_eq : ∀ x : ↥cylinderClosure, Q x = divergenceOf (-((G_cyl x).comp (B x.1))) := by
    have hOnTube : ∀ x ∈ graphTube unitCylH,
        Q.toCartesian x = divergenceOf (-((G_cyl.toCartesian x).comp (B x))) := fun x hx => by
      have h1 := hGradDiv x hx
      have h2 := hSolDiv x hx
      have hSub : -((G_cyl.toCartesian x).comp (B x)) =
          G_cyl.toCartesian x - (G_cyl.toCartesian x).comp (J x) := by
        ext v i; simp [B, J, sub_apply, comp_apply]
      have hDivLin : ∀ A₁ A₂ : Cartesian →L[ℝ] Cartesian,
          divergenceOf (A₁ - A₂) = divergenceOf A₁ - divergenceOf A₂ := fun A₁ A₂ => by
        unfold divergenceOf; simp [Finset.sum_sub_distrib]
      rw [hSub, hDivLin, ← h1, h2, sub_zero]
    have hContL : ContinuousOn Q.toCartesian cylinderClosure := Q.continuousOn_toCartesian
    have hContR : ContinuousOn (fun x => divergenceOf (-((G_cyl.toCartesian x).comp (B x))))
        cylinderClosure := by
      have hComp : ContinuousOn (fun x => (G_cyl.toCartesian x).comp (B x)) cylinderClosure :=
        (G_cyl.continuousOn_toCartesian).clm_comp hContB.continuousOn
      exact hDivCont.comp_continuousOn hComp.neg
    intro x
    let seq : ℕ → Cartesian := fun k =>
      WithLp.toLp 2 ![(1 - 1 / ((k : ℝ) + 2)) * x.1 0, (1 - 1 / ((k : ℝ) + 2)) * x.1 1, x.1 2]
    have hSeqMem : ∀ k : ℕ, seq k ∈ graphTube unitCylH := fun k => by
      have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hc0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
        linarith [show 1 / ((k : ℝ) + 2) < 1 by rw [div_lt_one hkpos]; linarith]
      change ‖(WithLp.toLp 2 ![(seq k) 0, (seq k) 1] : Transverse)‖ < unitCylH ((seq k) 2)
      have ht : (WithLp.toLp 2 ![(seq k) 0, (seq k) 1] : Transverse) =
          (1 - 1 / ((k : ℝ) + 2)) • (WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse) := by
        ext i; fin_cases i <;> simp [seq]
      rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, unitCylH]
      have hxTr : ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ ≤ 1 :=
        (mem_cylinderClosure_iff x.1).mp x.2
      have hkPos2 : 0 < 1 / ((k : ℝ) + 2) := by positivity
      calc
        (1 - 1 / ((k : ℝ) + 2)) * ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖
            ≤ (1 - 1 / ((k : ℝ) + 2)) * 1 := mul_le_mul_of_nonneg_left hxTr hc0.le
        _ < 1 := by linarith
    have hSeqCl : ∀ k : ℕ, seq k ∈ cylinderClosure := fun k =>
      subset_cylinderClosure_of_mem_tube (hSeqMem k)
    have hSeqTend : Filter.Tendsto seq Filter.atTop (nhds x.1) := by
      have hCoefs : Filter.Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 1) := by
        have hInv : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub hInv
      have hPi : Filter.Tendsto
          (fun k : ℕ => (![(1 - 1 / ((k : ℝ) + 2)) * x.1 0,
            (1 - 1 / ((k : ℝ) + 2)) * x.1 1, x.1 2] : Fin 3 → ℝ))
          Filter.atTop (nhds (![x.1 0, x.1 1, x.1 2])) := by
        rw [tendsto_pi_nhds]
        intro i
        fin_cases i
        · simpa using hCoefs.mul_const (x.1 0)
        · simpa using hCoefs.mul_const (x.1 1)
        · exact tendsto_const_nhds
      have hToLp := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp hPi
      simpa only [Function.comp_def, show (WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2] : Cartesian) = x.1 by
        ext i; fin_cases i <;> rfl] using hToLp
    have hTendWithin : Filter.Tendsto seq Filter.atTop (nhdsWithin x.1 cylinderClosure) :=
      tendsto_nhdsWithin_iff.mpr ⟨hSeqTend, Filter.Eventually.of_forall hSeqCl⟩
    have hL := (hContL x.1 x.2).tendsto.comp hTendWithin
    have hR := (hContR x.1 x.2).tendsto.comp hTendWithin
    have hEqSeq : ∀ k : ℕ, Q.toCartesian (seq k) =
        divergenceOf (-((G_cyl.toCartesian (seq k)).comp (B (seq k)))) := fun k =>
      hOnTube (seq k) (hSeqMem k)
    have hLimEq := tendsto_nhds_unique (hL.congr fun k => hEqSeq k) hR
    simpa only [CylinderHolder.toCartesian_apply_mem _ x.2] using hLimEq
  have hQ_sup : ∀ x : ↥cylinderClosure, |Q x| ≤ 24 * ‖w‖ * ‖G_cyl‖ := fun x => by
    rw [hQ_eq x]
    refine (abs_divergenceOf_le _).trans ?_
    rw [norm_neg]
    have hGB := (ContinuousLinearMap.opNorm_comp_le (G_cyl x) (B x.1)).trans
      (mul_le_mul (G_cyl.norm_apply_le x) (hB_sup x.1 x.2) (norm_nonneg _) (norm_nonneg _))
    linarith
  have hQ_inc : ∀ x y' : ↥cylinderClosure, |Q x - Q y'| ≤
      108 * ‖w‖ * ‖G_cyl‖ * dist x.1 y'.1 ^ σ := fun x y' => by
    rw [hQ_eq x, hQ_eq y']
    have hDivSub : divergenceOf (-((G_cyl x).comp (B x.1))) -
          divergenceOf (-((G_cyl y').comp (B y'.1))) =
        divergenceOf ((G_cyl y').comp (B y'.1) - (G_cyl x).comp (B x.1)) := by
      unfold divergenceOf; simp [Finset.sum_sub_distrib]; ring
    rw [hDivSub]
    refine (abs_divergenceOf_le _).trans ?_
    have hSplit : (G_cyl y').comp (B y'.1) - (G_cyl x).comp (B x.1) =
        (G_cyl y' - G_cyl x).comp (B y'.1) + (G_cyl x).comp (B y'.1 - B x.1) := by
      ext v i; simp [sub_apply, comp_apply]
    rw [hSplit]
    have t1 : ‖(G_cyl y' - G_cyl x).comp (B y'.1)‖ ≤
        8 * ‖w‖ * ‖G_cyl‖ * dist x.1 y'.1 ^ σ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hSub : ‖G_cyl y' - G_cyl x‖ ≤ ‖G_cyl‖ * dist x.1 y'.1 ^ σ := by
        rw [norm_sub_rev]; exact G_cyl.norm_sub_le_holder x y'
      exact (mul_le_mul hSub (hB_sup y'.1 y'.2) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have t2 : ‖(G_cyl x).comp (B y'.1 - B x.1)‖ ≤
        28 * ‖w‖ * ‖G_cyl‖ * dist x.1 y'.1 ^ σ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hBsub : ‖B y'.1 - B x.1‖ ≤ 28 * ‖w‖ * dist x.1 y'.1 ^ σ := by
        rw [norm_sub_rev]; exact hB_inc x.1 x.2 y'.1 y'.2
      exact (mul_le_mul (G_cyl.norm_apply_le x) hBsub (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    have := (norm_add_le _ _).trans (add_le_add t1 t2)
    linarith
  have hContQ : Continuous Q :=
    (Q.continuousOn_toCartesian.comp_continuous continuous_subtype_val fun x => x.2).congr
      fun x => CylinderHolder.toCartesian_apply_mem Q x.2
  exact le_of_eq_of_le (congrArg norm (CylinderHolder.ext fun _ => rfl))
    ((CylinderHolder.norm_ofBounds_le hContQ (24 * ‖w‖ * ‖G_cyl‖)
      (108 * ‖w‖ * ‖G_cyl‖) (by positivity) (by positivity) hQ_sup hQ_inc).trans_eq (by ring))

private lemma norm_solOp_le_of_ball {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ) {w : WindowPerturbation σ M}
    (hwBall : w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (commRadiusConst L.C) M)) :
    ‖(solOp hσ₀ hσ₁ (by linarith) L (backgroundStrain 1 T) w).toProd‖ ≤
      200 * (1 + |T|) := by
  let e := backgroundStrain 1 T
  let h : ℝ → ℝ := fun z => 1 + w.onReal z
  let y := (solOp hσ₀ hσ₁ (by linarith) L e w).toProd
  change ‖y‖ ≤ 200 * (1 + |T|)
  have hwBall_rOp : w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) :=
    Metric.ball_subset_ball (perturbationRadius_commRadiusConst_le_rOp L.C (by linarith)) hwBall
  have hwLt : ‖w‖ < perturbationRadius (commRadiusConst L.C) M := by
    simpa only [Metric.mem_ball, dist_zero_right] using hwBall
  have hwSmall : ‖w‖ ≤ 1 / 56 := hwLt.le.trans (perturbationRadius_commRadiusConst_lt_small hM).le
  obtain ⟨hSolDiv, hSolStress, hSolWall, _⟩ := solOp_realization_data hσ₀ hσ₁ hM L T hwBall_rOp
  let G_cyl := L.linGrad y
  let q_cyl := L.linPress y
  have hOpLe : ‖G_cyl‖ + ‖q_cyl‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by
    have hOp := L.op_bound
    have hN1 : ‖L.linGrad‖ + ‖L.linPress‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) :=
      (by linarith [norm_nonneg L.linWallTrace, norm_nonneg L.linAxialWallDefect] :
        ‖L.linGrad‖ + ‖L.linPress‖ ≤
          ‖L.linGrad‖ + ‖L.linPress‖ + ‖L.linWallTrace‖ + ‖L.linAxialWallDefect‖).trans L.op_bound
    calc
      ‖G_cyl‖ + ‖q_cyl‖ ≤ ‖L.linGrad‖ * ‖y‖ + ‖L.linPress‖ * ‖y‖ :=
        add_le_add (L.linGrad.le_opNorm y) (L.linPress.le_opNorm y)
      _ = (‖L.linGrad‖ + ‖L.linPress‖) * ‖y‖ := by ring
      _ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := mul_le_mul_of_nonneg_right hN1 (norm_nonneg y)
  have hW_abs : ∀ z, |w.onReal z| ≤ ‖w‖ := fun z => w.val.abs_apply_le z
  have hW1_abs : ∀ z, |deriv w.onReal z| ≤ ‖w‖ := fun z => by
    rw [← iteratedDeriv_one]; exact w.val.abs_iteratedDeriv_le (j := 1) (by norm_num) z
  have hW2_abs : ∀ z, |deriv (deriv w.onReal) z| ≤ ‖w‖ := fun z => by
    rw [show deriv (deriv w.onReal) z = iteratedDeriv 2 w.onReal z by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact w.val.abs_iteratedDeriv_le (j := 2) (by norm_num) z
  have hW_inc : ∀ a b : ℝ, |w.onReal a - w.onReal b| ≤ 2 * ‖w‖ * |a - b| ^ σ := fun a b =>
    line_holder_inc_of_jet1 hσ₀ hσ₁ (norm_nonneg w) (w.val.contDiff.of_le (by norm_num))
      hW_abs hW1_abs a b
  have hW1_inc : ∀ a b : ℝ, |deriv w.onReal a - deriv w.onReal b| ≤ 2 * ‖w‖ * |a - b| ^ σ := fun a b =>
    line_holder_inc_of_jet1 hσ₀ hσ₁ (norm_nonneg w)
      ((contDiff_succ_iff_deriv.mp (w.val.contDiff.of_le (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))).2.2.of_le (by norm_num))
      hW1_abs hW2_abs a b
  have hW2_inc : ∀ a b : ℝ, |deriv (deriv w.onReal) a - deriv (deriv w.onReal) b| ≤
      ‖w‖ * |a - b| ^ σ := fun a b => by
    rw [show deriv (deriv w.onReal) a = iteratedDeriv 2 w.onReal a by
        rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv w.onReal) b = iteratedDeriv 2 w.onReal b by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact w.val.abs_topJet_sub_le a b
  have hLo : ∀ z, (55 / 56 : ℝ) ≤ h z := fun z => by
    have := abs_le.mp ((hW_abs z).trans hwSmall); dsimp [h]; linarith
  have hUp : ∀ z, h z ≤ 57 / 56 := fun z => by
    have := abs_le.mp ((hW_abs z).trans hwSmall); dsimp [h]; linarith
  have hDeriv_h : ∀ z, deriv h z = deriv w.onReal z := fun z =>
    ((w.val.contDiff.differentiable (by norm_num) z).hasDerivAt.const_add 1).deriv
  have hDeriv2_h : ∀ z, deriv (deriv h) z = deriv (deriv w.onReal) z := fun z => by
    rw [show deriv h = deriv w.onReal from funext hDeriv_h]
  obtain ⟨hB_sup, hB_inc⟩ := norm_invDiff_sub_id_bounds hσ₀ hσ₁ w hwSmall
  let J : Cartesian → Cartesian →L[ℝ] Cartesian := inverseDifferential 1 h
  let B : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => J x - ContinuousLinearMap.id ℝ Cartesian
  have hJ_sup : ∀ x ∈ cylinderClosure, ‖J x‖ ≤ 2 := fun x hx => by
    have hEq : J x = ContinuousLinearMap.id ℝ Cartesian + B x := (add_sub_cancel _ _).symm
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    have hId : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith [hB_sup x hx]
  have hJ_inc : ∀ x ∈ cylinderClosure, ∀ y' ∈ cylinderClosure,
      ‖J x - J y'‖ ≤ 28 * ‖w‖ * dist x y' ^ σ := fun x hx y' hy' => by
    have hEq : J x - J y' = B x - B y' := by simp [B]
    rw [hEq]
    exact hB_inc x hx y' hy'
  have hSmallC : 1000 * ‖w‖ * L.C * (1 + M) ^ (3 / 2 : ℝ) ≤ 1 / 2 := by
    have hMax : L.C ≤ max 1 L.C := le_max_right _ _
    have hC1 : commRadiusConst L.C ≤ 1 / (2000 * max 1 L.C + 100) := min_le_right _ _
    have hDen : 0 < 2000 * max 1 L.C + 100 := by positivity
    have hProd : (1 + M) ^ (-(3 / 2 : ℝ)) * (1 + M) ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
    calc
      1000 * ‖w‖ * L.C * (1 + M) ^ (3 / 2 : ℝ)
          ≤ 1000 * (perturbationRadius (commRadiusConst L.C) M) * max 1 L.C * (1 + M) ^ (3 / 2 : ℝ) := by
            have hPR_nn : 0 ≤ perturbationRadius (commRadiusConst L.C) M :=
              mul_nonneg (commRadiusConst_pos L.C).le (Real.rpow_nonneg (by linarith) _)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hwLt.le (by norm_num))
                (le_max_right _ _) L.C_nonneg (by positivity))
              (Real.rpow_nonneg (by linarith) _)
      _ = 1000 * commRadiusConst L.C * max 1 L.C *
            ((1 + M) ^ (-(3 / 2 : ℝ)) * (1 + M) ^ (3 / 2 : ℝ)) := by
          rw [perturbationRadius]; ring
      _ = 1000 * commRadiusConst L.C * max 1 L.C := by rw [hProd, mul_one]
      _ ≤ 1000 * (1 / (2000 * max 1 L.C + 100)) * max 1 L.C := by gcongr
      _ = (1000 * max 1 L.C) / (2000 * max 1 L.C + 100) := by ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hDen (by norm_num)]
          linarith [le_max_left (1 : ℝ) L.C]
  have hY1 : ‖y.1‖ ≤ (1 / 2) * ‖y‖ := by
    let Φ := (y.1 : CylinderSupportedHolder σ M (Cartesian →L[ℝ] Cartesian)).val
    have hΦ_norm : ‖Φ‖ ≤ 900 * ‖w‖ * (‖G_cyl‖ + ‖q_cyl‖) :=
      norm_cylTensor_residual_le hσ₀ hσ₁ w hwSmall G_cyl q_cyl Φ hSolStress
    change ‖Φ‖ ≤ (1 / 2) * ‖y‖
    have h1 : ‖Φ‖ ≤ 900 * ‖w‖ * (L.C * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖) :=
      hΦ_norm.trans (mul_le_mul_of_nonneg_left hOpLe (by positivity))
    have h2 : 900 * ‖w‖ * (L.C * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖) =
        (900 * ‖w‖ * L.C * (1 + M) ^ (3 / 2 : ℝ)) * ‖y‖ := by ring
    have hnn : 0 ≤ ‖w‖ * L.C * (1 + M) ^ (3 / 2 : ℝ) := by
      have := L.C_nonneg; positivity
    calc
      ‖Φ‖ ≤ (900 * ‖w‖ * L.C * (1 + M) ^ (3 / 2 : ℝ)) * ‖y‖ := h1.trans_eq h2
      _ ≤ (1000 * ‖w‖ * L.C * (1 + M) ^ (3 / 2 : ℝ)) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
      _ ≤ (1 / 2) * ‖y‖ := mul_le_mul_of_nonneg_right hSmallC (norm_nonneg y)
  have hY21 : ‖y.2.1‖ ≤ (1 / 2) * ‖y‖ := by
    let Q := (y.2.1 : CylinderSupportedHolder σ M ℝ).val
    have hQ_norm : ‖Q‖ ≤ 132 * ‖w‖ * ‖G_cyl‖ :=
      norm_cylDiv_residual_le hσ₀ hσ₁ w hwSmall G_cyl Q (L.grad_div y) hSolDiv
    change ‖Q‖ ≤ (1 / 2) * ‖y‖
    have hGcLe : ‖G_cyl‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by
      linarith [norm_nonneg q_cyl]
    have h1 : ‖Q‖ ≤ 132 * ‖w‖ * (L.C * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖) :=
      hQ_norm.trans (mul_le_mul_of_nonneg_left hGcLe (by positivity))
    have h2 : 132 * ‖w‖ * (L.C * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖) =
        (132 * ‖w‖ * L.C * (1 + M) ^ (3 / 2 : ℝ)) * ‖y‖ := by ring
    have hnn : 0 ≤ ‖w‖ * L.C * (1 + M) ^ (3 / 2 : ℝ) := by
      have := L.C_nonneg; positivity
    calc
      ‖Q‖ ≤ (132 * ‖w‖ * L.C * (1 + M) ^ (3 / 2 : ℝ)) * ‖y‖ := h1.trans_eq h2
      _ ≤ (1000 * ‖w‖ * L.C * (1 + M) ^ (3 / 2 : ℝ)) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
      _ ≤ (1 / 2) * ‖y‖ := mul_le_mul_of_nonneg_right hSmallC (norm_nonneg y)
  have hN_bounds : ∀ z : ℝ, 1 ≤ normalFactor h z ∧ normalFactor h z ≤ 2 := fun z => by
    have h1 : (1 : ℝ) ≤ 1 + deriv h z ^ 2 := by linarith [sq_nonneg (deriv h z)]
    have h2 : 1 + deriv h z ^ 2 ≤ 4 := by
      have := abs_le.mp ((hDeriv_h z ▸ hW1_abs z).trans hwSmall)
      nlinarith only [this.1, this.2]
    exact ⟨Real.one_le_sqrt.mpr h1,
      (Real.sqrt_le_sqrt h2).trans_eq (by norm_num)⟩
  have hN_inc : ∀ z₁ z₂ : ℝ, |normalFactor h z₁ - normalFactor h z₂| ≤
      |z₁ - z₂| ^ σ := fun z₁ z₂ => by
    have hN1 := hN_bounds z₁
    have hN2 := hN_bounds z₂
    have hSum : 2 ≤ normalFactor h z₁ + normalFactor h z₂ := by linarith
    have hDiffSq : normalFactor h z₁ ^ 2 - normalFactor h z₂ ^ 2 =
        (deriv h z₁ - deriv h z₂) * (deriv h z₁ + deriv h z₂) := by
      unfold normalFactor
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hEq : normalFactor h z₁ - normalFactor h z₂ =
        (deriv h z₁ - deriv h z₂) * (deriv h z₁ + deriv h z₂) /
          (normalFactor h z₁ + normalFactor h z₂) := by
      have hMul : (normalFactor h z₁ - normalFactor h z₂) * (normalFactor h z₁ + normalFactor h z₂) =
          normalFactor h z₁ ^ 2 - normalFactor h z₂ ^ 2 := by ring
      rw [eq_div_iff (by linarith), hMul, hDiffSq]
    rw [hEq, abs_div, abs_mul, abs_of_pos (by linarith : 0 < normalFactor h z₁ + normalFactor h z₂)]
    have hd1 : |deriv h z₁ - deriv h z₂| ≤ 2 * (1 / 56) * |z₁ - z₂| ^ σ := by
      have h0 : |deriv h z₁ - deriv h z₂| ≤ 2 * ‖w‖ * |z₁ - z₂| ^ σ := by
        simpa only [hDeriv_h] using hW1_inc z₁ z₂
      exact h0.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))
    have hd2 : |deriv h z₁ + deriv h z₂| ≤ 2 * (1 / 56) := by
      have a1 := (hDeriv_h z₁ ▸ hW1_abs z₁).trans hwSmall
      have a2 := (hDeriv_h z₂ ▸ hW1_abs z₂).trans hwSmall
      exact (abs_add_le _ _).trans (by linarith)
    have hNumLe := mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity)
    calc
      |deriv h z₁ - deriv h z₂| * |deriv h z₁ + deriv h z₂| / (normalFactor h z₁ + normalFactor h z₂)
          ≤ (2 * (1 / 56) * |z₁ - z₂| ^ σ * (2 * (1 / 56))) / 2 :=
            div_le_div₀ (by positivity) hNumLe (by norm_num) hSum
      _ ≤ 1 * |z₁ - z₂| ^ σ := by
            have := Real.rpow_nonneg (abs_nonneg (z₁ - z₂)) σ
            linarith
      _ = |z₁ - z₂| ^ σ := one_mul _
  have hK_sup : ∀ z : ℝ, |graphCurvature h z| ≤ 3 := fun z => by
    unfold graphCurvature
    have hN := hN_bounds z
    have hLo_z := hLo z
    have hProd : (1 / 2 : ℝ) ≤ h z * normalFactor h z := by nlinarith only [hLo_z, hN.1]
    have h1 : |1 / (h z * normalFactor h z)| ≤ 2 := by
      rw [abs_div, abs_one, abs_of_pos (by linarith : 0 < h z * normalFactor h z)]
      exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) hProd).trans_eq (by norm_num)
    have h2 : |deriv (deriv h) z / normalFactor h z ^ 3| ≤ 1 := by
      rw [abs_div, abs_pow, abs_of_pos (zero_lt_one.trans_le hN.1)]
      have hd2 : |deriv (deriv h) z| ≤ 1 := by
        simpa only [hDeriv2_h] using (hW2_abs z).trans (by linarith)
      have hp3 : (1 : ℝ) ≤ normalFactor h z ^ 3 := one_le_pow₀ hN.1
      exact (div_le_one (pow_pos (zero_lt_one.trans_le hN.1) 3)).mpr (hd2.trans hp3)
    exact (abs_sub _ _).trans (by linarith)
  have hK_inc : ∀ z₁ z₂ : ℝ, |graphCurvature h z₁ - graphCurvature h z₂| ≤
      10 * |z₁ - z₂| ^ σ := fun z₁ z₂ => by
    have hN1 := hN_bounds z₁
    have hN2 := hN_bounds z₂
    have hLo1 := hLo z₁
    have hLo2 := hLo z₂
    have hUp1 := hUp z₁
    have hUp2 := hUp z₂
    have hh_inc : |h z₁ - h z₂| ≤ (2 / 56) * |z₁ - z₂| ^ σ := by
      have : |h z₁ - h z₂| = |w.onReal z₁ - w.onReal z₂| := by dsimp [h]; ring_nf
      rw [this]
      exact (hW_inc z₁ z₂).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))
    have h1 : |1 / (h z₁ * normalFactor h z₁) - 1 / (h z₂ * normalFactor h z₂)| ≤
        9 * |z₁ - z₂| ^ σ := by
      have hP1 : (1 / 2 : ℝ) ≤ h z₁ * normalFactor h z₁ := by nlinarith only [hLo1, hN1.1]
      have hP2 : (1 / 2 : ℝ) ≤ h z₂ * normalFactor h z₂ := by nlinarith only [hLo2, hN2.1]
      have hDen : (1 / 4 : ℝ) ≤ (h z₁ * normalFactor h z₁) * (h z₂ * normalFactor h z₂) := by
        nlinarith only [hP1, hP2]
      have hEq : 1 / (h z₁ * normalFactor h z₁) - 1 / (h z₂ * normalFactor h z₂) =
          ((h z₂ - h z₁) * normalFactor h z₂ + h z₁ * (normalFactor h z₂ - normalFactor h z₁)) /
            ((h z₁ * normalFactor h z₁) * (h z₂ * normalFactor h z₂)) := by
        have hne1 : h z₁ * normalFactor h z₁ ≠ 0 := by linarith only [hP1]
        have hne2 : h z₂ * normalFactor h z₂ ≠ 0 := by linarith only [hP2]
        rw [div_sub_div _ _ hne1 hne2]
        congr 1
        ring
      rw [hEq, abs_div, abs_of_pos (by linarith only [hDen] : 0 < (h z₁ * normalFactor h z₁) * (h z₂ * normalFactor h z₂))]
      have hNum : |(h z₂ - h z₁) * normalFactor h z₂ + h z₁ * (normalFactor h z₂ - normalFactor h z₁)| ≤
          ((2 / 56) * 2 + 2 * 1) * |z₁ - z₂| ^ σ := by
        have t1 : |(h z₂ - h z₁) * normalFactor h z₂| ≤ (2 / 56) * |z₁ - z₂| ^ σ * 2 := by
          rw [abs_mul, abs_sub_comm, abs_of_pos (zero_lt_one.trans_le hN2.1)]
          exact mul_le_mul hh_inc hN2.2 (by linarith [hN2.1]) (by positivity)
        have t2 : |h z₁ * (normalFactor h z₂ - normalFactor h z₁)| ≤ 2 * |z₁ - z₂| ^ σ := by
          rw [abs_mul, abs_sub_comm, abs_of_pos (by linarith only [hLo1] : 0 < h z₁)]
          exact mul_le_mul (by linarith only [hUp1]) (hN_inc z₁ z₂) (abs_nonneg _) (by norm_num)
        have hPow : 0 ≤ |z₁ - z₂| ^ σ := Real.rpow_nonneg (abs_nonneg _) _
        exact (abs_add_le _ _).trans (by linarith)
      have hDiv : |(h z₂ - h z₁) * normalFactor h z₂ + h z₁ * (normalFactor h z₂ - normalFactor h z₁)| /
            ((h z₁ * normalFactor h z₁) * (h z₂ * normalFactor h z₂)) ≤
          (((2 / 56) * 2 + 2 * 1) * |z₁ - z₂| ^ σ) / (1 / 4) :=
        div_le_div₀ (by positivity) hNum (by norm_num) hDen
      have hPow : 0 ≤ |z₁ - z₂| ^ σ := Real.rpow_nonneg (abs_nonneg _) _
      linarith
    have h2 : |deriv (deriv h) z₁ / normalFactor h z₁ ^ 3 -
          deriv (deriv h) z₂ / normalFactor h z₂ ^ 3| ≤ 1 * |z₁ - z₂| ^ σ := by
      have hEq : deriv (deriv h) z₁ / normalFactor h z₁ ^ 3 -
            deriv (deriv h) z₂ / normalFactor h z₂ ^ 3 =
          (deriv (deriv h) z₁ - deriv (deriv h) z₂) / normalFactor h z₁ ^ 3 +
            deriv (deriv h) z₂ * (normalFactor h z₂ - normalFactor h z₁) *
              (normalFactor h z₂ ^ 2 + normalFactor h z₂ * normalFactor h z₁ + normalFactor h z₁ ^ 2) /
              (normalFactor h z₁ ^ 3 * normalFactor h z₂ ^ 3) := by
        have hne1 : normalFactor h z₁ ≠ 0 := by linarith only [hN1.1]
        have hne2 : normalFactor h z₂ ≠ 0 := by linarith only [hN2.1]
        field_simp [hne1, hne2]
        ring
      rw [hEq]
      have t1 : |(deriv (deriv h) z₁ - deriv (deriv h) z₂) / normalFactor h z₁ ^ 3| ≤
          (1 / 56) * |z₁ - z₂| ^ σ := by
        rw [abs_div, abs_pow, abs_of_pos (zero_lt_one.trans_le hN1.1)]
        have hp : 1 ≤ normalFactor h z₁ ^ 3 := one_le_pow₀ hN1.1
        have hd : |deriv (deriv h) z₁ - deriv (deriv h) z₂| ≤ (1 / 56) * |z₁ - z₂| ^ σ := by
          have h0 : |deriv (deriv h) z₁ - deriv (deriv h) z₂| ≤ ‖w‖ * |z₁ - z₂| ^ σ := by
            simpa only [hDeriv2_h] using hW2_inc z₁ z₂
          exact h0.trans (mul_le_mul_of_nonneg_right hwSmall (Real.rpow_nonneg (abs_nonneg _) _))
        exact (div_le_self (abs_nonneg _) hp).trans hd
      have t2 : |deriv (deriv h) z₂ * (normalFactor h z₂ - normalFactor h z₁) *
            (normalFactor h z₂ ^ 2 + normalFactor h z₂ * normalFactor h z₁ + normalFactor h z₁ ^ 2) /
            (normalFactor h z₁ ^ 3 * normalFactor h z₂ ^ 3)| ≤ (12 / 56) * |z₁ - z₂| ^ σ := by
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
          abs_of_pos (zero_lt_one.trans_le hN1.1), abs_of_pos (zero_lt_one.trans_le hN2.1)]
        have hp : (1 : ℝ) ≤ normalFactor h z₁ ^ 3 * normalFactor h z₂ ^ 3 := by
          nlinarith only [one_le_pow₀ hN1.1 (n := 3), one_le_pow₀ hN2.1 (n := 3)]
        have hd2 : |deriv (deriv h) z₂| ≤ 1 / 56 := by
          simpa only [hDeriv2_h] using (hW2_abs z₂).trans hwSmall
        have hPoly : |normalFactor h z₂ ^ 2 + normalFactor h z₂ * normalFactor h z₁ + normalFactor h z₁ ^ 2| ≤ 12 := by
          have hPos : 0 ≤ normalFactor h z₂ ^ 2 + normalFactor h z₂ * normalFactor h z₁ + normalFactor h z₁ ^ 2 := by
            nlinarith only [hN1.1, hN2.1]
          rw [abs_of_nonneg hPos]
          nlinarith only [hN1.1, hN1.2, hN2.1, hN2.2]
        have hNdiff : |normalFactor h z₂ - normalFactor h z₁| ≤ |z₁ - z₂| ^ σ := by
          rw [abs_sub_comm]; exact hN_inc z₁ z₂
        refine (div_le_self (by positivity) hp).trans ?_
        calc
          |deriv (deriv h) z₂| * |normalFactor h z₂ - normalFactor h z₁| *
              |normalFactor h z₂ ^ 2 + normalFactor h z₂ * normalFactor h z₁ + normalFactor h z₁ ^ 2|
              ≤ (1 / 56) * |z₁ - z₂| ^ σ * 12 := by gcongr
          _ = (12 / 56) * |z₁ - z₂| ^ σ := by ring
      refine (abs_add_le _ _).trans ?_
      have := Real.rpow_nonneg (abs_nonneg (z₁ - z₂)) σ
      linarith
    have hSub : graphCurvature h z₁ - graphCurvature h z₂ =
        (1 / (h z₁ * normalFactor h z₁) - 1 / (h z₂ * normalFactor h z₂)) -
          (deriv (deriv h) z₁ / normalFactor h z₁ ^ 3 - deriv (deriv h) z₂ / normalFactor h z₂ ^ 3) := by
      unfold graphCurvature; ring
    rw [hSub]
    exact (abs_sub _ _).trans (by linarith)
  have hY221 : ‖y.2.2.1‖ ≤ 200 * (1 + |T|) := by
    have hGr_eq : ∀ z : ℝ, y.2.2.1.onReal z = h z * (1 - graphCurvature h z) := fun z => by
      have hw0 := congrArg (fun v : Cartesian => v 0) (hSolWall 0 z)
      rw [Prop01LinearInverse.cylinderWallVector_wallParam] at hw0
      have hL0 : (y.2.2.1.onReal z • Prop01LinearizedTraction.radialUnit 0 +
          y.2.2.2.val.onReal z • Prop01GraphBoundary.axialVector) 0 = y.2.2.1.onReal z := by
        simp [Prop01LinearizedTraction.radialUnit, Prop01GraphBoundary.axialVector]
      have hR0 : (wallLoad 1 e h 0 z) 0 = h z * (1 - graphCurvature h z) := by
        have hNne : normalFactor h z ≠ 0 := (zero_lt_one.trans_le (hN_bounds z).1).ne'
        rw [wallLoad, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul,
          Prop01GraphBoundary.stretchStress_transverse 1 e (Prop01GraphBoundary.wallNormal h 0 z)
            (i := 0) (by decide)]
        simp only [Prop01GraphBoundary.wallNormal, Real.cos_zero]
        change (h z * normalFactor h z / 1) *
          (-graphCurvature h z * (1 / normalFactor h z) -
            -(1 / 1) * (1 / normalFactor h z)) = h z * (1 - graphCurvature h z)
        field_simp [hNne]
        ring
      linarith
    have hGr_sup : ∀ z : ℝ, |y.2.2.1.onReal z| ≤ 5 := fun z => by
      rw [hGr_eq z, abs_mul]
      have hh0 : |h z| ≤ 5 / 4 := by
        rw [abs_of_pos (by linarith [hLo z])]; linarith [hUp z]
      have hk : |1 - graphCurvature h z| ≤ 4 := by
        have hk0 := abs_le.mp (hK_sup z)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_mul hh0 hk (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hGr_inc : ∀ z₁ z₂ : ℝ, |y.2.2.1.onReal z₁ - y.2.2.1.onReal z₂| ≤
        21 * |z₁ - z₂| ^ σ := fun z₁ z₂ => by
      rw [hGr_eq z₁, hGr_eq z₂]
      have hEq : h z₁ * (1 - graphCurvature h z₁) - h z₂ * (1 - graphCurvature h z₂) =
          (h z₁ - h z₂) * (1 - graphCurvature h z₁) + h z₂ * (graphCurvature h z₂ - graphCurvature h z₁) := by
        ring
      rw [hEq]
      have t1 : |(h z₁ - h z₂) * (1 - graphCurvature h z₁)| ≤ (8 / 56) * |z₁ - z₂| ^ σ := by
        rw [abs_mul]
        have hh : |h z₁ - h z₂| ≤ (2 / 56) * |z₁ - z₂| ^ σ := by
          rw [show h z₁ - h z₂ = w.onReal z₁ - w.onReal z₂ by dsimp [h]; ring]
          exact (hW_inc z₁ z₂).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))
        have hk : |1 - graphCurvature h z₁| ≤ 4 := by
          have hk0 := abs_le.mp (hK_sup z₁)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact (mul_le_mul hh hk (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have t2 : |h z₂ * (graphCurvature h z₂ - graphCurvature h z₁)| ≤ 20 * |z₁ - z₂| ^ σ := by
        rw [abs_mul, abs_of_pos (by linarith [hLo z₂]), abs_sub_comm]
        exact (mul_le_mul (by linarith [hUp z₂] : h z₂ ≤ 2) (hK_inc z₁ z₂)
          (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      refine (abs_add_le _ _).trans ?_
      have := Real.rpow_nonneg (abs_nonneg (z₁ - z₂)) σ
      linarith
    have hN0 : ‖y.2.2.1.val‖ ≤ 5 + 21 :=
      lineHolder0_norm_le_of_bounds (by norm_num) y.2.2.1.val hGr_sup hGr_inc
    change ‖y.2.2.1.val‖ ≤ 200 * (1 + |T|)
    linarith [abs_nonneg T]
  have hY222 : ‖y.2.2.2‖ ≤ 200 * (1 + |T|) := by
    have hGz_eq : ∀ z : ℝ, y.2.2.2.val.onReal z = axialDensity 1 e h z := fun z => by
      have hw2 := congrArg (fun v : Cartesian => v 2) (hSolWall 0 z)
      rw [Prop01LinearInverse.cylinderWallVector_wallParam] at hw2
      have hL2 : (y.2.2.1.onReal z • Prop01LinearizedTraction.radialUnit 0 +
          y.2.2.2.val.onReal z • Prop01GraphBoundary.axialVector) 2 = y.2.2.2.val.onReal z := by
        simp [Prop01LinearizedTraction.radialUnit, Prop01GraphBoundary.axialVector]
      have hR2 : (wallLoad 1 e h 0 z) 2 = axialDensity 1 e h z := by
        simpa only [one_mul] using Prop01GraphBoundary.wallLoad_axial one_ne_zero e h 0 z
      linarith
    let hh' : ℝ → ℝ := fun z => h z * deriv h z
    have hHH'_sup : ∀ z : ℝ, |hh' z| ≤ 1 := fun z => by
      dsimp [hh']; rw [abs_mul, abs_of_pos (by linarith [hLo z])]
      have hd1 : |deriv h z| ≤ 1 / 56 := (hDeriv_h z ▸ hW1_abs z).trans hwSmall
      nlinarith only [hLo z, hUp z, hd1, abs_nonneg (deriv h z)]
    have hHH'_inc : ∀ z₁ z₂ : ℝ, |hh' z₁ - hh' z₂| ≤ 1 * |z₁ - z₂| ^ σ := fun z₁ z₂ => by
      dsimp [hh']
      have hEq : h z₁ * deriv h z₁ - h z₂ * deriv h z₂ =
          (h z₁ - h z₂) * deriv h z₁ + h z₂ * (deriv h z₁ - deriv h z₂) := by ring
      rw [hEq]
      have t1 : |(h z₁ - h z₂) * deriv h z₁| ≤ (2 / 56) * |z₁ - z₂| ^ σ := by
        rw [abs_mul]
        have hh : |h z₁ - h z₂| ≤ (2 / 56) * |z₁ - z₂| ^ σ := by
          rw [show h z₁ - h z₂ = w.onReal z₁ - w.onReal z₂ by dsimp [h]; ring]
          exact (hW_inc z₁ z₂).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))
        have hd1 : |deriv h z₁| ≤ 1 := ((hDeriv_h z₁ ▸ hW1_abs z₁).trans hwSmall).trans (by norm_num)
        exact (mul_le_mul hh hd1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have t2 : |h z₂ * (deriv h z₁ - deriv h z₂)| ≤ (4 / 56) * |z₁ - z₂| ^ σ := by
        rw [abs_mul, abs_of_pos (by linarith [hLo z₂])]
        have hd1 : |deriv h z₁ - deriv h z₂| ≤ (2 / 56) * |z₁ - z₂| ^ σ := by
          have h0 : |deriv h z₁ - deriv h z₂| ≤ 2 * ‖w‖ * |z₁ - z₂| ^ σ := by
            simpa only [hDeriv_h] using hW1_inc z₁ z₂
          exact h0.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))
        exact (mul_le_mul (by linarith [hUp z₂] : h z₂ ≤ 2) hd1 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      refine (abs_add_le _ _).trans ?_
      have := Real.rpow_nonneg (abs_nonneg (z₁ - z₂)) σ; linarith
    have heBound : |3 * e - 1| ≤ |T| + 2 := by
      have heEq : 3 * e - 1 = T - 2 := by
        dsimp [e, backgroundStrain]; ring
      rw [heEq]
      exact (abs_sub _ _).trans (by norm_num)
    have hGz_sup : ∀ z : ℝ, |y.2.2.2.val.onReal z| ≤ 5 * (1 + |T|) := fun z => by
      rw [hGz_eq z, axialDensity, div_one, abs_mul]
      have hk : |graphCurvature h z + (3 * e - 1)| ≤ 5 * (1 + |T|) :=
        (abs_add_le _ _).trans (by linarith [hK_sup z, heBound, abs_nonneg T])
      exact (mul_le_mul (hHH'_sup z) hk (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hGz_inc : ∀ z₁ z₂ : ℝ, |y.2.2.2.val.onReal z₁ - y.2.2.2.val.onReal z₂| ≤
        15 * (1 + |T|) * |z₁ - z₂| ^ σ := fun z₁ z₂ => by
      rw [hGz_eq z₁, hGz_eq z₂, axialDensity, axialDensity, div_one]
      have hEq : hh' z₁ * (graphCurvature h z₁ + (3 * e - 1)) -
            hh' z₂ * (graphCurvature h z₂ + (3 * e - 1)) =
          (hh' z₁ - hh' z₂) * (graphCurvature h z₁ + (3 * e - 1)) +
            hh' z₂ * (graphCurvature h z₁ - graphCurvature h z₂) := by
        dsimp [hh']; ring
      rw [hEq]
      have t1 : |(hh' z₁ - hh' z₂) * (graphCurvature h z₁ + (3 * e - 1))| ≤
          5 * (1 + |T|) * |z₁ - z₂| ^ σ := by
        rw [abs_mul]
        have hk : |graphCurvature h z₁ + (3 * e - 1)| ≤ 5 * (1 + |T|) :=
          (abs_add_le _ _).trans (by linarith [hK_sup z₁, heBound, abs_nonneg T])
        exact (mul_le_mul (hHH'_inc z₁ z₂) hk (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have t2 : |hh' z₂ * (graphCurvature h z₁ - graphCurvature h z₂)| ≤ 10 * |z₁ - z₂| ^ σ := by
        rw [abs_mul]
        exact (mul_le_mul (hHH'_sup z₂) (hK_inc z₁ z₂) (abs_nonneg _) zero_le_one).trans_eq (by ring)
      refine (abs_add_le _ _).trans ?_
      have := Real.rpow_nonneg (abs_nonneg (z₁ - z₂)) σ
      nlinarith [abs_nonneg T]
    have hN0 : ‖y.2.2.2.val.val‖ ≤ 5 * (1 + |T|) + 15 * (1 + |T|) :=
      lineHolder0_norm_le_of_bounds (by positivity) y.2.2.2.val.val hGz_sup hGz_inc
    change ‖y.2.2.2.val.val‖ ≤ 200 * (1 + |T|)
    linarith [abs_nonneg T]
  have hYnorm : ‖y‖ = max ‖y.1‖ (max ‖y.2.1‖ (max ‖y.2.2.1‖ ‖y.2.2.2‖)) := rfl
  rcases le_or_gt ‖y‖ (200 * (1 + |T|)) with hle | hgt
  · exact hle
  · exfalso
    have hM1 : ‖y.1‖ < ‖y‖ := hY1.trans_lt (by linarith [norm_nonneg y, abs_nonneg T])
    have hM2 : ‖y.2.1‖ < ‖y‖ := hY21.trans_lt (by linarith [norm_nonneg y, abs_nonneg T])
    have hM3 : ‖y.2.2.1‖ < ‖y‖ := hY221.trans_lt hgt
    have hM4 : ‖y.2.2.2‖ < ‖y‖ := hY222.trans_lt hgt
    have : max ‖y.1‖ (max ‖y.2.1‖ (max ‖y.2.2.1‖ ‖y.2.2.2‖)) < ‖y‖ :=
      max_lt hM1 (max_lt hM2 (max_lt hM3 hM4))
    linarith

private lemma linVel_lipschitz_on_cylinderClosure {σ M : ℝ}
    (L : LinearCylinderInverse σ M) (y : Prop01O2DataSpace σ M)
    {x₁ x₂ : Cartesian} (hx₁ : x₁ ∈ cylinderClosure) (hx₂ : x₂ ∈ cylinderClosure) :
    ‖L.linVel y x₁ - L.linVel y x₂‖ ≤ ‖L.linGrad y‖ * ‖x₁ - x₂‖ := by
  have hTube : ∀ {a b : Cartesian}, a ∈ graphTube unitCylH → b ∈ graphTube unitCylH →
      ‖L.linVel y a - L.linVel y b‖ ≤ ‖L.linGrad y‖ * ‖a - b‖ := fun {a b} ha hb => by
    let γ : ℝ → Cartesian := fun t => (1 - t) • b + t • a
    have hγMem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ graphTube unitCylH := fun t ht => by
      change ‖(WithLp.toLp 2 ![(γ t) 0, (γ t) 1] : Transverse)‖ < unitCylH ((γ t) 2)
      rw [unitCylH]
      have hTr : (WithLp.toLp 2 ![(γ t) 0, (γ t) 1] : Transverse) =
          (1 - t) • (WithLp.toLp 2 ![b 0, b 1] : Transverse) +
            t • (WithLp.toLp 2 ![a 0, a 1] : Transverse) := by
        ext i; fin_cases i <;> simp [γ]
      have haT : ‖(WithLp.toLp 2 ![a 0, a 1] : Transverse)‖ < 1 := by
        change ‖(WithLp.toLp 2 ![a 0, a 1] : Transverse)‖ < unitCylH (a 2) at ha
        rw [unitCylH] at ha; exact ha
      have hbT : ‖(WithLp.toLp 2 ![b 0, b 1] : Transverse)‖ < 1 := by
        change ‖(WithLp.toLp 2 ![b 0, b 1] : Transverse)‖ < unitCylH (b 2) at hb
        rw [unitCylH] at hb; exact hb
      rw [hTr]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.norm_of_nonneg ht.1]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hbT
      · have h1t : (1 - t) * ‖(WithLp.toLp 2 ![b 0, b 1] : Transverse)‖ ≤ (1 - t) * 1 :=
          mul_le_mul_of_nonneg_left hbT.le (sub_nonneg.mpr ht.2)
        have h2t : t * ‖(WithLp.toLp 2 ![a 0, a 1] : Transverse)‖ < t * 1 :=
          mul_lt_mul_of_pos_left haT ht0
        linarith
    have hDer : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => L.linVel y (γ s))
          ((L.linGrad y).toCartesian (γ t) (a - b)) t := fun t ht => by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) • b) ((-1 : ℝ) • b) t :=
        ((hasDerivAt_id t).const_sub 1).smul_const b
      have h2 : HasDerivAt (fun s : ℝ => s • a) ((1 : ℝ) • a) t :=
        (hasDerivAt_id t).smul_const a
      have hγD : HasDerivAt γ (a - b) t := by
        have hAdd := h1.add h2
        rw [show (-1 : ℝ) • b + (1 : ℝ) • a = a - b by ext i; simp; ring] at hAdd
        exact hAdd
      exact (L.vel_hasFDerivAt y (γ t) (hγMem t ht)).comp_hasDerivAt t hγD
    have hBd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(L.linGrad y).toCartesian (γ t) (a - b)‖ ≤ ‖L.linGrad y‖ * ‖a - b‖ := fun t ht => by
      have hCl := subset_cylinderClosure_of_mem_tube (hγMem t ht)
      rw [CylinderHolder.toCartesian_apply_mem _ hCl]
      exact ((L.linGrad y ⟨γ t, hCl⟩).le_opNorm (a - b)).trans
        (mul_le_mul_of_nonneg_right ((L.linGrad y).norm_apply_le ⟨γ t, hCl⟩) (norm_nonneg _))
    have hMvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hDer t ht).differentiableAt)
      (fun t ht => by rw [(hDer t ht).deriv]; exact hBd t ht)
      (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hγ0 : γ 0 = b := by ext i; simp [γ]
    have hγ1 : γ 1 = a := by ext i; simp [γ]
    simpa only [hγ0, hγ1, sub_zero, norm_one, mul_one] using hMvt
  let seq : Cartesian → ℕ → Cartesian := fun x k =>
    WithLp.toLp 2 ![(1 - 1 / ((k : ℝ) + 2)) * x 0, (1 - 1 / ((k : ℝ) + 2)) * x 1, x 2]
  have hSeqMem : ∀ {x : Cartesian}, x ∈ cylinderClosure → ∀ k : ℕ,
      seq x k ∈ graphTube unitCylH := fun {x} hx k => by
    have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hc0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
      linarith [show 1 / ((k : ℝ) + 2) < 1 by rw [div_lt_one hkpos]; linarith]
    have hkPos2 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    change ‖(WithLp.toLp 2 ![(seq x k) 0, (seq x k) 1] : Transverse)‖ < unitCylH ((seq x k) 2)
    have ht : (WithLp.toLp 2 ![(seq x k) 0, (seq x k) 1] : Transverse) =
        (1 - 1 / ((k : ℝ) + 2)) • (WithLp.toLp 2 ![x 0, x 1] : Transverse) := by
      ext i; fin_cases i <;> simp [seq]
    rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, unitCylH]
    have hxTr : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ 1 := (mem_cylinderClosure_iff x).mp hx
    calc
      (1 - 1 / ((k : ℝ) + 2)) * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖
          ≤ (1 - 1 / ((k : ℝ) + 2)) * 1 := mul_le_mul_of_nonneg_left hxTr hc0.le
      _ < 1 := by linarith
  have hSeqTend : ∀ x : Cartesian, Filter.Tendsto (seq x) Filter.atTop (nhds x) := fun x => by
    have hCoefs : Filter.Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 1) := by
      have hInv : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub hInv
    have hPi : Filter.Tendsto
        (fun k : ℕ => (![(1 - 1 / ((k : ℝ) + 2)) * x 0,
          (1 - 1 / ((k : ℝ) + 2)) * x 1, x 2] : Fin 3 → ℝ))
        Filter.atTop (nhds (![x 0, x 1, x 2])) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simpa using hCoefs.mul_const (x 0)
      · simpa using hCoefs.mul_const (x 1)
      · exact tendsto_const_nhds
    have hToLp := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp hPi
    simpa only [Function.comp_def, show (WithLp.toLp 2 ![x 0, x 1, x 2] : Cartesian) = x by
      ext i; fin_cases i <;> rfl] using hToLp
  have hTendWithin : ∀ {x : Cartesian} (hx : x ∈ cylinderClosure),
      Filter.Tendsto (seq x) Filter.atTop (nhdsWithin x cylinderClosure) := fun {x} hx =>
    tendsto_nhdsWithin_iff.mpr ⟨hSeqTend x,
      Filter.Eventually.of_forall fun k => subset_cylinderClosure_of_mem_tube (hSeqMem hx k)⟩
  have hV1 := (L.vel_continuousOn y x₁ hx₁).tendsto.comp (hTendWithin hx₁)
  have hV2 := (L.vel_continuousOn y x₂ hx₂).tendsto.comp (hTendWithin hx₂)
  have hLHS : Filter.Tendsto (fun k => ‖L.linVel y (seq x₁ k) - L.linVel y (seq x₂ k)‖)
      Filter.atTop (nhds ‖L.linVel y x₁ - L.linVel y x₂‖) :=
    (hV1.sub hV2).norm
  have hRHS : Filter.Tendsto (fun k => ‖L.linGrad y‖ * ‖seq x₁ k - seq x₂ k‖)
      Filter.atTop (nhds (‖L.linGrad y‖ * ‖x₁ - x₂‖)) :=
    ((hSeqTend x₁).sub (hSeqTend x₂)).norm.const_mul ‖L.linGrad y‖
  exact le_of_tendsto_of_tendsto' hLHS hRHS fun k =>
    hTube (hSeqMem hx₁ k) (hSeqMem hx₂ k)

private lemma meridianPoint_mem_cylClosure_one_zero : meridianPoint 1 0 ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff]
  have hEq : (WithLp.toLp 2 ![meridianPoint 1 0 0, meridianPoint 1 0 1] : Transverse) =
      EuclideanSpace.single 0 (1 : ℝ) := by
    ext i; fin_cases i <;> rfl
  rw [hEq, PiLp.norm_single, norm_one]

private lemma linVel_meridian_bound {σ M : ℝ}
    (L : LinearCylinderInverse σ M) (y : Prop01O2DataSpace σ M) :
    ‖L.linVel y (meridianPoint 1 0)‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) * ‖y‖ := by
  let x₀ := meridianPoint 1 0
  have hx₀ : x₀ ∈ cylinderClosure := meridianPoint_mem_cylClosure_one_zero
  have hSw := L.vel_swirlFree y x₀ hx₀
  have hv1 : L.linVel y x₀ 1 = 0 := by
    have hx₀0 : x₀ 0 = 1 := rfl
    have hx₀1 : x₀ 1 = 0 := rfl
    rw [hx₀0, hx₀1] at hSw
    linarith
  have hv0 : |L.linVel y x₀ 0| ≤ ‖L.linWallTrace‖ * ‖y‖ := by
    rw [← L.wallTrace_onReal y 0]
    exact (L.linWallTrace y).abs_apply_le 0 |>.trans (L.linWallTrace.le_opNorm y)
  have hv2 : |L.linVel y x₀ 2| ≤ ‖L.linAxialWallDefect‖ * ‖y‖ := by
    have hAx := L.axialWallDefect_onReal y 0
    rw [L.vel_sectionAxialMean_zero y, sub_zero] at hAx
    rw [← hAx]
    exact (L.linAxialWallDefect y).abs_apply_le 0 |>.trans (L.linAxialWallDefect.le_opNorm y)
  have hSum : ‖L.linVel y x₀‖ ≤ (‖L.linWallTrace‖ + ‖L.linAxialWallDefect‖) * ‖y‖ :=
    (norm_cartesian_le_sum_abs hv0 (by rw [hv1, abs_zero]) hv2).trans_eq (by ring)
  have hC : ‖L.linWallTrace‖ + ‖L.linAxialWallDefect‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) :=
    (by linarith [norm_nonneg L.linGrad, norm_nonneg L.linPress] :
      ‖L.linWallTrace‖ + ‖L.linAxialWallDefect‖ ≤
        ‖L.linGrad‖ + ‖L.linPress‖ + ‖L.linWallTrace‖ + ‖L.linAxialWallDefect‖).trans L.op_bound
  exact hSum.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg y))

private lemma arzela_ascoli_cylinder_subseq {σ M : ℝ} (hσ₀ : 0 < σ) (_hσ₁ : σ ≤ 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) {B : ℝ} (hB : 0 ≤ B)
    (y : ℕ → Prop01O2DataSpace σ M) (hy : ∀ n, ‖y n‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (vLim : Cartesian → Cartesian)
      (GLim : Cartesian → Cartesian →L[ℝ] Cartesian) (qLim : Cartesian → ℝ),
      StrictMono φ ∧
      ContinuousOn vLim cylinderClosure ∧
      ContinuousOn GLim cylinderClosure ∧
      ContinuousOn qLim cylinderClosure ∧
      (∀ x ∈ cylinderClosure,
        Filter.Tendsto (fun k => L.linVel (y (φ k)) x) Filter.atTop (nhds (vLim x)) ∧
        Filter.Tendsto (fun k => (L.linGrad (y (φ k))).toCartesian x) Filter.atTop (nhds (GLim x)) ∧
        Filter.Tendsto (fun k => (L.linPress (y (φ k))).toCartesian x) Filter.atTop (nhds (qLim x))) ∧
      (∀ N : ℕ, ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ cylinderClosure, |x 2| ≤ (N : ℝ) →
        dist (L.linVel (y (φ k)) x) (vLim x) < ε ∧
        dist ((L.linGrad (y (φ k))).toCartesian x) (GLim x) < ε ∧
        dist ((L.linPress (y (φ k))).toCartesian x) (qLim x) < ε) := by
  classical
  let E := Cartesian × (Cartesian →L[ℝ] Cartesian) × ℝ
  let K : ℕ → Set Cartesian := fun N => {x : Cartesian | x ∈ cylinderClosure ∧ |x 2| ≤ (N : ℝ)}
  have hK_compact : ∀ N : ℕ, IsCompact (K N) := fun N => by
    have hClosed : IsClosed (K N) :=
      isClosed_cylinderClosure.inter
        (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (2 : Fin 3)).continuous)
          continuous_const)
    have hSub : K N ⊆ Metric.closedBall (0 : Cartesian) (2 + (N : ℝ)) := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h01 := cyl_coord_bounds hx.1
      exact norm_cartesian_le_sum_abs h01.1 h01.2 hx.2 |>.trans_eq (by ring)
    exact (isCompact_closedBall (0 : Cartesian) (2 + (N : ℝ))).of_isClosed_subset hClosed hSub
  let C_op : ℝ := L.C * (1 + M) ^ (3 / 2 : ℝ) * B
  have hC_op_nn : 0 ≤ C_op := by have := L.C_nonneg; positivity
  have hGrad_le : ∀ n, ‖L.linGrad (y n)‖ ≤ C_op := fun n => by
    have hLC := L.C_nonneg
    have hG : ‖L.linGrad‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) :=
      (by linarith [norm_nonneg L.linPress, norm_nonneg L.linWallTrace,
        norm_nonneg L.linAxialWallDefect] :
        ‖L.linGrad‖ ≤ ‖L.linGrad‖ + ‖L.linPress‖ + ‖L.linWallTrace‖ +
          ‖L.linAxialWallDefect‖).trans L.op_bound
    exact (L.linGrad.le_opNorm (y n)).trans (mul_le_mul hG (hy n) (norm_nonneg _) (by positivity))
  have hPress_le : ∀ n, ‖L.linPress (y n)‖ ≤ C_op := fun n => by
    have hLC := L.C_nonneg
    have hP : ‖L.linPress‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) :=
      (by linarith [norm_nonneg L.linGrad, norm_nonneg L.linWallTrace,
        norm_nonneg L.linAxialWallDefect] :
        ‖L.linPress‖ ≤ ‖L.linGrad‖ + ‖L.linPress‖ + ‖L.linWallTrace‖ +
          ‖L.linAxialWallDefect‖).trans L.op_bound
    exact (L.linPress.le_opNorm (y n)).trans (mul_le_mul hP (hy n) (norm_nonneg _) (by positivity))
  have hVel_le : ∀ (N n : ℕ) {x : Cartesian}, x ∈ K N →
      ‖L.linVel (y n) x‖ ≤ (4 + (N : ℝ)) * C_op := fun N n {x} hx => by
    have hx₀ : meridianPoint 1 0 ∈ cylinderClosure := meridianPoint_mem_cylClosure_one_zero
    have hDiff := linVel_lipschitz_on_cylinderClosure L (y n) hx.1 hx₀
    have hMer : ‖L.linVel (y n) (meridianPoint 1 0)‖ ≤ C_op :=
      (linVel_meridian_bound L (y n)).trans
        (mul_le_mul_of_nonneg_left (hy n) (by have := L.C_nonneg; positivity))
    have hDist : ‖x - meridianPoint 1 0‖ ≤ 3 + (N : ℝ) := by
      have h01 := cyl_coord_bounds hx.1
      have h0 : |x 0 - meridianPoint 1 0 0| ≤ 2 := by
        have hx0 := abs_le.mp h01.1
        change |x 0 - 1| ≤ 2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : |x 1 - meridianPoint 1 0 1| ≤ 1 := by
        change |x 1 - 0| ≤ 1; simpa using h01.2
      have h2 : |x 2 - meridianPoint 1 0 2| ≤ (N : ℝ) := by
        change |x 2 - 0| ≤ (N : ℝ); simpa using hx.2
      exact (norm_cartesian_le_sum_abs h0 h1 h2).trans_eq (by ring)
    calc
      ‖L.linVel (y n) x‖ ≤ ‖L.linVel (y n) x - L.linVel (y n) (meridianPoint 1 0)‖ +
          ‖L.linVel (y n) (meridianPoint 1 0)‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖L.linGrad (y n)‖ * ‖x - meridianPoint 1 0‖ + C_op := add_le_add hDiff hMer
      _ ≤ C_op * (3 + (N : ℝ)) + C_op := by
          gcongr
          exact hGrad_le n
      _ = (4 + (N : ℝ)) * C_op := by ring
  let F : ℕ → Cartesian → E := fun n x =>
    (L.linVel (y n) x, (L.linGrad (y n)).toCartesian x, (L.linPress (y n)).toCartesian x)
  have hF_cont : ∀ n, ContinuousOn (F n) cylinderClosure := fun n =>
    (L.vel_continuousOn (y n)).prodMk
      ((L.linGrad (y n)).continuousOn_toCartesian.prodMk (L.linPress (y n)).continuousOn_toCartesian)
  have hF_inc : ∀ n {x₁ x₂ : Cartesian}, x₁ ∈ cylinderClosure → x₂ ∈ cylinderClosure →
      dist (F n x₁) (F n x₂) ≤ C_op * (dist x₁ x₂ + dist x₁ x₂ ^ σ) := fun n {x₁ x₂} hx₁ hx₂ => by
    rw [Prod.dist_eq, Prod.dist_eq]
    have d1 : dist (L.linVel (y n) x₁) (L.linVel (y n) x₂) ≤
        C_op * (dist x₁ x₂ + dist x₁ x₂ ^ σ) := by
      rw [dist_eq_norm, dist_eq_norm x₁ x₂]
      refine (linVel_lipschitz_on_cylinderClosure L (y n) hx₁ hx₂).trans ?_
      calc
        ‖L.linGrad (y n)‖ * ‖x₁ - x₂‖ ≤ C_op * ‖x₁ - x₂‖ :=
          mul_le_mul_of_nonneg_right (hGrad_le n) (norm_nonneg _)
        _ ≤ C_op * (‖x₁ - x₂‖ + ‖x₁ - x₂‖ ^ σ) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)) hC_op_nn
    have d2 : dist ((L.linGrad (y n)).toCartesian x₁) ((L.linGrad (y n)).toCartesian x₂) ≤
        C_op * (dist x₁ x₂ + dist x₁ x₂ ^ σ) := by
      rw [CylinderHolder.toCartesian_apply_mem _ hx₁, CylinderHolder.toCartesian_apply_mem _ hx₂,
        dist_eq_norm]
      have hSub := (L.linGrad (y n)).norm_sub_le_holder ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      calc
        ‖L.linGrad (y n) ⟨x₁, hx₁⟩ - L.linGrad (y n) ⟨x₂, hx₂⟩‖
            ≤ ‖L.linGrad (y n)‖ * dist x₁ x₂ ^ σ := hSub
        _ ≤ C_op * dist x₁ x₂ ^ σ :=
          mul_le_mul_of_nonneg_right (hGrad_le n) (Real.rpow_nonneg dist_nonneg _)
        _ ≤ C_op * (dist x₁ x₂ + dist x₁ x₂ ^ σ) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dist_nonneg) hC_op_nn
    have d3 : dist ((L.linPress (y n)).toCartesian x₁) ((L.linPress (y n)).toCartesian x₂) ≤
        C_op * (dist x₁ x₂ + dist x₁ x₂ ^ σ) := by
      rw [CylinderHolder.toCartesian_apply_mem _ hx₁, CylinderHolder.toCartesian_apply_mem _ hx₂,
        dist_eq_norm]
      have hSub := (L.linPress (y n)).norm_sub_le_holder ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      calc
        ‖L.linPress (y n) ⟨x₁, hx₁⟩ - L.linPress (y n) ⟨x₂, hx₂⟩‖
            ≤ ‖L.linPress (y n)‖ * dist x₁ x₂ ^ σ := hSub
        _ ≤ C_op * dist x₁ x₂ ^ σ :=
          mul_le_mul_of_nonneg_right (hPress_le n) (Real.rpow_nonneg dist_nonneg _)
        _ ≤ C_op * (dist x₁ x₂ + dist x₁ x₂ ^ σ) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dist_nonneg) hC_op_nn
    exact max_le d1 (max_le d2 d3)
  let f : ∀ (N : ℕ), ℕ → BoundedContinuousFunction ↥(K N) E := fun N n =>
    let _ : CompactSpace ↥(K N) := isCompact_iff_compactSpace.mp (hK_compact N)
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => F n x.1, (hF_cont n).comp_continuous continuous_subtype_val fun x => x.2.1⟩
  have hArzela : ∀ (N : ℕ) (ψ : ℕ → ℕ),
      ∃ (g : BoundedContinuousFunction ↥(K N) E) (s : ℕ → ℕ),
        StrictMono s ∧ Filter.Tendsto (fun k => f N (ψ (s k))) Filter.atTop (nhds g) := fun N ψ => by
    let _ : CompactSpace ↥(K N) := isCompact_iff_compactSpace.mp (hK_compact N)
    let R : ℝ := max 1 ((4 + (N : ℝ)) * C_op)
    have hEProper : ProperSpace E := FiniteDimensional.proper ℝ E
    have hs : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall (0 : E) R
    have hIn : ∀ g : BoundedContinuousFunction ↥(K N) E, ∀ x : ↥(K N),
        g ∈ Set.range (f N) → g x ∈ Metric.closedBall (0 : E) R := by
      rintro g x ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖F n x.1‖ ≤ R
      rw [Prod.norm_def, Prod.norm_def]
      have b1 : ‖L.linVel (y n) x.1‖ ≤ R := (hVel_le N n x.2).trans (le_max_right _ _)
      have b2 : ‖(L.linGrad (y n)).toCartesian x.1‖ ≤ R := by
        rw [CylinderHolder.toCartesian_apply_mem _ x.2.1]
        refine ((L.linGrad (y n)).norm_apply_le ⟨x.1, x.2.1⟩).trans ((hGrad_le n).trans ?_)
        have : (1 : ℝ) ≤ 4 + (N : ℝ) := by linarith
        exact (le_mul_of_one_le_left hC_op_nn this).trans (le_max_right _ _)
      have b3 : ‖(L.linPress (y n)).toCartesian x.1‖ ≤ R := by
        rw [CylinderHolder.toCartesian_apply_mem _ x.2.1]
        refine ((L.linPress (y n)).norm_apply_le ⟨x.1, x.2.1⟩).trans ((hPress_le n).trans ?_)
        have : (1 : ℝ) ≤ 4 + (N : ℝ) := by linarith
        exact (le_mul_of_one_le_left hC_op_nn this).trans (le_max_right _ _)
      exact max_le b1 (max_le b2 b3)
    have hEqui : Equicontinuous (fun (g : ↥(Set.range (f N))) => (g.1 : ↥(K N) → E)) := by
      let b : ℝ → ℝ := fun d => C_op * (d + d ^ σ)
      have hbLim : Filter.Tendsto b (𝓝 0) (𝓝 0) := by
        have hContB : Continuous b :=
          continuous_const.mul (continuous_id.add (continuous_id.rpow_const fun _ => Or.inr hσ₀.le))
        simpa [b, Real.zero_rpow hσ₀.ne'] using (hContB.continuousAt (x := 0)).tendsto
      refine Metric.equicontinuous_of_continuity_modulus b hbLim _ fun x₁ x₂ ⟨g, n, hg⟩ => ?_
      subst hg
      exact hF_inc n x₁.2.1 x₂.2.1
    have hCompRange : IsCompact (closure (Set.range (f N))) :=
      BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 R) hs (Set.range (f N)) hIn hEqui
    obtain ⟨g, _, s, hsMono, hsTend⟩ := hCompRange.tendsto_subseq fun k =>
      subset_closure (Set.mem_range_self (ψ k))
    exact ⟨g, s, hsMono, hsTend⟩
  let step : ℕ → (ℕ → ℕ) → (ℕ → ℕ) := fun N ψ =>
    Classical.choose (Classical.choose_spec (hArzela N ψ))
  have hStep : ∀ N ψ, StrictMono (step N ψ) ∧
      ∃ g, Filter.Tendsto (fun k => f N (ψ (step N ψ k))) Filter.atTop (nhds g) := fun N ψ => by
    obtain ⟨hs, ht⟩ := Classical.choose_spec (Classical.choose_spec (hArzela N ψ))
    exact ⟨hs, _, ht⟩
  let ψSeq : ℕ → ℕ → ℕ := Nat.rec id (fun N ψ => ψ ∘ step N ψ)
  have hψMono : ∀ N, StrictMono (ψSeq N) := by
    intro N
    induction N with
    | zero => exact strictMono_id
    | succ N ih => exact ih.comp (hStep N (ψSeq N)).1
  let shiftSeq : ∀ (N d : ℕ), ℕ → ℕ := fun N d =>
    Nat.rec id (fun d prev => prev ∘ step (N + d) (ψSeq (N + d))) d
  have hShiftMono : ∀ N d, StrictMono (shiftSeq N d) := fun N d => by
    induction d with
    | zero => exact strictMono_id
    | succ d ih => exact ih.comp (hStep (N + d) (ψSeq (N + d))).1
  have hShiftEq : ∀ N d k, ψSeq (N + d) k = ψSeq N (shiftSeq N d k) := fun N d k => by
    induction d generalizing k with
    | zero => rfl
    | succ d ih =>
        change ψSeq (N + d) (step (N + d) (ψSeq (N + d)) k) =
          ψSeq N (shiftSeq N d (step (N + d) (ψSeq (N + d)) k))
        exact ih _
  let φ : ℕ → ℕ := fun k => ψSeq k k
  have hφMono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    change ψSeq k k < ψSeq (k + 1) (k + 1)
    change ψSeq k k < ψSeq k (step k (ψSeq k) (k + 1))
    refine hψMono k ?_
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) ((hStep k (ψSeq k)).1.id_le (k + 1))
  have hφTend : ∀ N, ∃ g : BoundedContinuousFunction ↥(K N) E,
      Filter.Tendsto (fun k => f N (φ k)) Filter.atTop (nhds g) := fun N => by
    obtain ⟨g, hg⟩ := (hStep N (ψSeq N)).2
    refine ⟨g, ?_⟩
    rw [← Filter.tendsto_add_atTop_iff_nat (N + 1)]
    have hSub : Filter.Tendsto (fun k : ℕ => shiftSeq (N + 1) k (N + 1 + k))
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono
        (fun k => (Nat.le_add_left k (N + 1)).trans ((hShiftMono (N + 1) k).id_le (N + 1 + k)))
        Filter.tendsto_id
    have hEqFun : (fun k : ℕ => f N (φ (k + (N + 1)))) =
        fun k : ℕ => f N (ψSeq (N + 1) (shiftSeq (N + 1) k (N + 1 + k))) := by
      ext1 k
      congr 1
      change ψSeq (k + (N + 1)) (k + (N + 1)) = _
      rw [Nat.add_comm k (N + 1)]
      exact hShiftEq (N + 1) k (N + 1 + k)
    rw [hEqFun]
    exact hg.comp hSub
  let gLim : ∀ N, BoundedContinuousFunction ↥(K N) E := fun N =>
    Classical.choose (hφTend N)
  have hgLimTend : ∀ N, Filter.Tendsto (fun k => f N (φ k)) Filter.atTop (nhds (gLim N)) := fun N =>
    Classical.choose_spec (hφTend N)
  let FLim : Cartesian → E := fun x =>
    if hx : x ∈ cylinderClosure then (gLim (Nat.ceil |x 2|)) ⟨x, hx, Nat.le_ceil _⟩ else 0
  have hEvalTend : ∀ (N : ℕ) {x : Cartesian} (hx : x ∈ K N),
      Filter.Tendsto (fun k => F (φ k) x) Filter.atTop (nhds (gLim N ⟨x, hx⟩)) := fun N {x} hx => by
    rw [tendsto_iff_dist_tendsto_zero]
    have hDist0 := tendsto_iff_dist_tendsto_zero.mp (hgLimTend N)
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hDist0
    exact BoundedContinuousFunction.dist_coe_le_dist (f := f N (φ k)) (g := gLim N) ⟨x, hx⟩
  have hFLim_eq : ∀ (N : ℕ) {x : Cartesian} (hx : x ∈ K N),
      FLim x = gLim N ⟨x, hx⟩ := fun N {x} hx => by
    have hL : Filter.Tendsto (fun k => F (φ k) x) Filter.atTop (nhds (FLim x)) := by
      have hxC : x ∈ K (Nat.ceil |x 2|) := ⟨hx.1, Nat.le_ceil _⟩
      have hEv := hEvalTend (Nat.ceil |x 2|) hxC
      rwa [show (gLim (Nat.ceil |x 2|) ⟨x, hxC⟩) = FLim x from by
        dsimp [FLim]; split_ifs with hMem; rfl; exact absurd hx.1 hMem] at hEv
    exact tendsto_nhds_unique hL (hEvalTend N hx)
  have hFLim_cont : ContinuousOn FLim cylinderClosure := fun x hx => by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let N : ℕ := Nat.ceil |x 2| + 1
    have hLt : |x 2| < (N : ℝ) := by
      have h1 : |x 2| ≤ (Nat.ceil |x 2| : ℝ) := Nat.le_ceil _
      push_cast [N]
      linarith
    have hxKN : x ∈ K N := ⟨hx, hLt.le⟩
    obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := Metric.continuousAt_iff.mp (gLim N).continuous.continuousAt ε hε
    refine ⟨min δ₁ ((N : ℝ) - |x 2|), lt_min hδ₁Pos (by linarith), fun y' hy' hy'd => ?_⟩
    have hy'2 : |y' 2| < (N : ℝ) := by
      have hDiff : |y' 2 - x 2| < (N : ℝ) - |x 2| := by
        have h1 : |y' 2 - x 2| ≤ dist y' x := by
          rw [← Real.norm_eq_abs, ← PiLp.sub_apply, dist_eq_norm]
          exact PiLp.norm_apply_le (y' - x) 2
        exact h1.trans_lt (hy'd.trans_le (min_le_right _ _))
      have hTri := abs_sub_abs_le_abs_sub (y' 2) (x 2)
      linarith
    have hy'KN : y' ∈ K N := ⟨hy', hy'2.le⟩
    rw [hFLim_eq N hxKN, hFLim_eq N hy'KN]
    exact hδ₁ (hy'd.trans_le (min_le_left _ _))
  refine ⟨φ, (fun x => (FLim x).1), (fun x => (FLim x).2.1), (fun x => (FLim x).2.2),
    hφMono, continuous_fst.comp_continuousOn hFLim_cont,
    (continuous_fst.comp continuous_snd).comp_continuousOn hFLim_cont,
    (continuous_snd.comp continuous_snd).comp_continuousOn hFLim_cont,
    ?_, ?_⟩
  · intro x hx
    let N := Nat.ceil |x 2|
    have hxN : x ∈ K N := ⟨hx, Nat.le_ceil _⟩
    have hTend : Filter.Tendsto (fun k => F (φ k) x) Filter.atTop (nhds (FLim x)) := by
      rw [hFLim_eq N hxN]
      exact hEvalTend N hxN
    exact ⟨continuous_fst.continuousAt.tendsto.comp hTend,
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hTend,
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hTend⟩
  · intro N ε hε
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (hgLimTend N) ε hε
    refine ⟨K₀, fun k hk x hx hxN => ?_⟩
    have hxKN : x ∈ K N := ⟨hx, hxN⟩
    have hDist : dist (F (φ k) x) (FLim x) < ε := by
      rw [hFLim_eq N hxKN]
      have h1 : dist (f N (φ k) ⟨x, hxKN⟩) (gLim N ⟨x, hxKN⟩) ≤ dist (f N (φ k)) (gLim N) :=
        BoundedContinuousFunction.dist_coe_le_dist (f := f N (φ k)) (g := gLim N) ⟨x, hxKN⟩
      exact h1.trans_lt (hK₀ k hk)
    rw [Prod.dist_eq, Prod.dist_eq] at hDist
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hDist,
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hDist,
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hDist⟩

private lemma tendsto_uniform_on_Icc_of_holder {σ L₀ : ℝ} (hσ₀ : 0 < σ) (hL₀ : 0 ≤ L₀)
    {g : ℕ → ℝ → ℝ} {g₀ : ℝ → ℝ}
    (hPt : ∀ z : ℝ, Filter.Tendsto (fun n => g n z) Filter.atTop (nhds (g₀ z)))
    (hInc : ∀ n (z₁ z₂ : ℝ), |g n z₁ - g n z₂| ≤ L₀ * |z₁ - z₂| ^ σ)
    (N : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ z ∈ Set.Icc (-N) N, |g k z - g₀ z| < ε := by
  have hInc₀ : ∀ z₁ z₂ : ℝ, |g₀ z₁ - g₀ z₂| ≤ L₀ * |z₁ - z₂| ^ σ := fun z₁ z₂ =>
    le_of_tendsto_of_tendsto' ((hPt z₁).sub (hPt z₂)).abs tendsto_const_nhds fun n => hInc n z₁ z₂
  let C₁ : ℝ := L₀ + 1
  have hC₁ : 0 < C₁ := by positivity
  let δ : ℝ := (ε / (3 * C₁)) ^ (1 / σ)
  have hδPos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδPow : C₁ * δ ^ σ = ε / 3 := by
    dsimp [δ]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hσ₀.ne', Real.rpow_one]
    field_simp [hC₁.ne']
  obtain ⟨t, -, htCover⟩ := (isCompact_Icc (a := -N) (b := N)).elim_nhds_subcover (fun z => Metric.ball z δ)
    (fun z _ => Metric.ball_mem_nhds z hδPos)
  have hFin : ∀ c ∈ t, ∃ K_c : ℕ, ∀ k ≥ K_c, |g k c - g₀ c| < ε / 3 := fun c _ => by
    have hT := Metric.tendsto_atTop.mp (hPt c) (ε / 3) (by positivity)
    simpa only [Real.dist_eq] using hT
  choose K_c hKc using hFin
  let K : ℕ := t.attach.sup fun c => K_c c.1 c.2
  refine ⟨K, fun k hk z hz => ?_⟩
  obtain ⟨c, hct, hzc⟩ := Set.mem_iUnion₂.mp (htCover hz)
  have hdz : |z - c| < δ := by
    rw [Metric.mem_ball, Real.dist_eq] at hzc
    exact hzc
  have hdzPow : L₀ * |z - c| ^ σ < ε / 3 := by
    calc
      L₀ * |z - c| ^ σ ≤ C₁ * |z - c| ^ σ :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
      _ < C₁ * δ ^ σ := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg _) hdz hσ₀) hC₁
      _ = ε / 3 := hδPow
  have hkC : K_c c hct ≤ k :=
    (Finset.le_sup (f := fun x : {x // x ∈ t} => K_c x.1 x.2) (Finset.mem_attach t ⟨c, hct⟩)).trans hk
  have t1 : |g k z - g k c| < ε / 3 := (hInc k z c).trans_lt hdzPow
  have t2 : |g k c - g₀ c| < ε / 3 := hKc c hct k hkC
  have t3 : |g₀ c - g₀ z| < ε / 3 := (hInc₀ c z).trans_lt (by simpa only [abs_sub_comm] using hdzPow)
  have hTri : |g k z - g₀ z| ≤ |g k z - g k c| + |g k c - g₀ c| + |g₀ c - g₀ z| := by
    calc
      |g k z - g₀ z| = |((g k z - g k c) + (g k c - g₀ c)) + (g₀ c - g₀ z)| := by ring_nf
      _ ≤ |(g k z - g k c) + (g k c - g₀ c)| + |g₀ c - g₀ z| := abs_add_le _ _
      _ ≤ |g k z - g k c| + |g k c - g₀ c| + |g₀ c - g₀ z| := add_le_add (abs_add_le _ _) le_rfl
  linarith

private lemma memLp_of_continuousOn_rampSlab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → ℝ} (hc : Continuous h) (hRad : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    {f : Cartesian → E} (hf : ContinuousOn f (closure (graphTube h))) (a b : ℝ) :
    MemLp f 2 (volume.restrict (Lemma02RampCancellation.rampSlab h (Set.Icc a b))) := by
  let S := Lemma02RampCancellation.rampSlab h (Set.Icc a b)
  have hMeasS : MeasurableSet S :=
    Lemma02RampCancellation.measurableSet_rampSlab hc.measurable measurableSet_Icc
  have hSubB : S ⊆ Metric.closedBall (0 : Cartesian) (max |a| |b| + 11 / 5) := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h2 : |x 2| ≤ max |a| |b| :=
      abs_le.mpr ⟨by linarith [hx.1.1, neg_abs_le a, le_max_left |a| |b|],
        by linarith [hx.1.2, le_abs_self b, le_max_right |a| |b|]⟩
    have hTr : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ 11 / 10 := by
      have ht : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (x 2) := hx.2
      exact ht.le.trans (hRad (x 2)).2
    have h0 : |x 0| ≤ 11 / 10 := by
      have hp := PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) (0 : Fin 2)
      rw [Real.norm_eq_abs] at hp
      exact (le_of_eq_of_le rfl hp).trans hTr
    have h1 : |x 1| ≤ 11 / 10 := by
      have hp := PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) (1 : Fin 2)
      rw [Real.norm_eq_abs] at hp
      exact (le_of_eq_of_le rfl hp).trans hTr
    exact (norm_cartesian_le_sum_abs h0 h1 h2).trans_eq (by ring)
  have hBdd : Bornology.IsBounded S := Metric.isBounded_closedBall.subset hSubB
  have hFin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hBdd.measure_lt_top⟩
  have hComp : IsCompact (closure S) := hBdd.isCompact_closure
  have hSubCl : closure S ⊆ closure (graphTube h) := closure_mono fun _ hx => hx.2
  obtain ⟨C, hC⟩ := hComp.exists_bound_of_continuousOn (hf.mono hSubCl)
  have hAESM : AEStronglyMeasurable f (volume.restrict S) :=
    (hf.mono (fun _ hx => subset_closure hx.2)).aestronglyMeasurable hMeasS
  refine MemLp.of_bound hAESM C ?_
  filter_upwards [ae_restrict_mem hMeasS] with x hx
  exact hC x (subset_closure hx)

private lemma norm_le_nine_mul_norm_columns (A : Cartesian →L[ℝ] Cartesian) :
    ‖A‖ ≤ 9 * ‖AppC.Lemma03StrainHilbert.columns A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : ∀ j : Fin 3, |v j| ≤ ‖v‖ := fun j => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v j
  have hCol : ∀ i j : Fin 3, |AppC.Lemma03StrainHilbert.columns A (i, j)| ≤
      ‖AppC.Lemma03StrainHilbert.columns A‖ := fun i j => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ (i, j)
  have hComp : ∀ i : Fin 3, |A v i| ≤ 3 * ‖AppC.Lemma03StrainHilbert.columns A‖ * ‖v‖ := fun i => by
    have hvEq : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      fin_cases k <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
    have hAv : A v i = ∑ j : Fin 3, v j * AppC.Lemma03StrainHilbert.columns A (i, j) := by
      conv_lhs => rw [hvEq, map_sum]
      simp only [Fin.sum_univ_three, PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
        AppC.Lemma03StrainHilbert.columns_apply]
    rw [hAv]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j : Fin 3, |v j * AppC.Lemma03StrainHilbert.columns A (i, j)|
          = ∑ j : Fin 3, |v j| * |AppC.Lemma03StrainHilbert.columns A (i, j)| := by
            simp only [abs_mul]
      _ ≤ ∑ _j : Fin 3, ‖v‖ * ‖AppC.Lemma03StrainHilbert.columns A‖ :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul (hv j) (hCol i j) (abs_nonneg _) (norm_nonneg _)
      _ = 3 * ‖AppC.Lemma03StrainHilbert.columns A‖ * ‖v‖ := by simp; ring
  exact (norm_cartesian_le_sum_abs (hComp 0) (hComp 1) (hComp 2)).trans_eq (by ring)

private lemma linGrad_columns_memLp {σ M : ℝ}
    (L : LinearCylinderInverse σ M) (y : Prop01O2DataSpace σ M) :
    MemLp (fun x => AppC.Lemma03StrainHilbert.columns ((L.linGrad y).toCartesian x))
      2 (volume.restrict (graphTube unitCylH)) := by
  let Ω := graphTube unitCylH
  let A := (L.linGrad y).toCartesian
  let f : Cartesian → ℝ := Ω.indicator (fun x => strainDensity (A x))
  let g : Cartesian → ℝ := fun x => Lemma02Stress.gradientDensity (A x)
  have hΩ : MeasurableSet Ω := (isOpen_graphTube continuous_const).measurableSet
  have hStrainMem : MemLp (fun x => AppC.Lemma03StrainHilbert.columns (strain (A x))) 2
      (volume.restrict Ω) :=
    AppC.Lemma03StrainHilbert.columns.comp_memLp' (L.grad_strainL2 y)
  have hStrainIntOn : IntegrableOn (fun x => strainDensity (A x)) Ω := by
    have hSq := (memLp_two_iff_integrable_sq_norm hStrainMem.aestronglyMeasurable).1 hStrainMem
    refine hSq.congr (ae_of_all _ fun x => ?_)
    change ‖AppC.Lemma03StrainHilbert.columns (strain (A x))‖ ^ 2 = strainDensity (A x)
    exact AppC.Lemma03StrainHilbert.norm_columns_strain_sq (A x)
  have hf : Integrable f volume := (integrable_indicator_iff hΩ).2 hStrainIntOn
  have hf₀ : ∀ x, 0 ≤ f x := fun x => by
    by_cases hx : x ∈ Ω
    · simp only [f, Set.indicator_of_mem hx]; exact Lemma02Stress.strainDensity_nonneg _
    · simp [f, Set.indicator_of_notMem hx]
  have hg₀ : ∀ x, 0 ≤ g x := fun x => by
    change 0 ≤ Lemma02Stress.gradientDensity (A x)
    rw [← AppC.Lemma03StrainHilbert.norm_columns_sq]
    exact sq_nonneg _
  obtain ⟨B, hB, hKorn⟩ := Lemma02RadiusSlab.exists_uniform_physical_radiusSlab_Korn_bounds
  have hUnitCont : Continuous unitCylH := continuous_const
  have hUnitDiff : ContDiff ℝ 2 unitCylH := contDiff_const
  have hUnitRad : ∀ z, (9 / 10 : ℝ) ≤ unitCylH z ∧ unitCylH z ≤ 11 / 10 := fun _ => by
    norm_num [unitCylH]
  have hUnitSlope : ∀ z, |deriv unitCylH z| ≤ 1 / 40 := fun z => by
    change |deriv (fun _ : ℝ => (1 : ℝ)) z| ≤ 1 / 40
    rw [deriv_const]; norm_num
  have hUnitCurv : ∀ z, |unitCylH z * deriv (deriv unitCylH) z| ≤ 1 / 40 := fun z => by
    have hd : deriv unitCylH = fun _ : ℝ => (0 : ℝ) := funext fun y => by
      change deriv (fun _ : ℝ => (1 : ℝ)) y = 0; exact deriv_const y 1
    rw [hd, deriv_const]; change |(1 : ℝ) * 0| ≤ 1 / 40; norm_num
  have hSlab : ∀ c : ℝ,
      IntegrableOn g (Lemma02EnergyGeometry.radiusSlab unitCylH c) ∧
      (∫ x in Lemma02EnergyGeometry.radiusSlab unitCylH c, g x) ≤
        B * (∫ x in Lemma02EnergyGeometry.radiusSlab unitCylH c, f x) := fun c => by
    let S := Lemma02EnergyGeometry.radiusSlab unitCylH c
    have hSub : S ⊆ Lemma02RampCancellation.rampSlab unitCylH (Set.Icc (c - 1) (c + 1)) := fun _ hx =>
      ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2⟩
    have hLoc := L.vel_locallyH1 y (c - 1) (c + 1)
    have hvMem : MemLp (L.linVel y) 2 (volume.restrict S) :=
      hLoc.1.mono_measure (Measure.restrict_mono_set volume hSub)
    have hAMem : MemLp A 2 (volume.restrict S) :=
      hLoc.2.mono_measure (Measure.restrict_mono_set volume hSub)
    have hMeasS : MeasurableSet S :=
      Lemma02RampCancellation.measurableSet_rampSlab hUnitCont.measurable measurableSet_Ioo
    have hS_sub : S ⊆ Ω := fun _ hx => hx.2
    have hWeakS : AppA.Lemma03LocalMollify.WeakDerivative volume S (L.linVel y) A :=
      Lemma06PatchTransfer.weakDerivative_mono hS_sub hMeasS hΩ (L.grad_weakDerivative y)
    have hRot : ∀ θ : ℝ, ∀ᵐ x ∂volume.restrict S,
        L.linVel y (rotateCartesian θ x) = rotateCartesian θ (L.linVel y x) := fun θ => by
      filter_upwards [ae_restrict_mem hMeasS] with x hx
      exact L.vel_rotation y θ x (subset_cylinderClosure_of_mem_tube hx.2)
    have hSwirl : ∀ᵐ x ∂volume.restrict S, -x 1 * L.linVel y x 0 + x 0 * L.linVel y x 1 = 0 := by
      filter_upwards [ae_restrict_mem hMeasS] with x hx
      exact L.vel_swirlFree y x (subset_cylinderClosure_of_mem_tube hx.2)
    obtain ⟨_, _, _, hIntG, hLeG⟩ := hKorn unitCylH c hUnitDiff hUnitRad hUnitSlope hUnitCurv
      (L.linVel y) A hvMem hAMem hWeakS hRot hSwirl
    have hFeq : (∫ x in S, f x) = ∫ x in S, strainDensity (A x) :=
      setIntegral_congr_fun hMeasS fun x hx => Set.indicator_of_mem (show x ∈ Ω from hx.2)
        (fun y => strainDensity (A y))
    exact ⟨hIntG, hLeG.trans_eq (congrArg (B * ·) hFeq.symm)⟩
  have hGlob := (Lemma03SlabMean.global_gradient_sq_le_from_slabs hUnitCont.measurable
    (fun z => (hUnitRad z).1) (fun z => (hUnitRad z).2) 0 hf hf₀ hg₀ hB
    (fun j => (hSlab (0 + (j : ℝ) / 2)).1) (fun j => (hSlab (0 + (j : ℝ) / 2)).2)).1
  have hRampEq : Lemma02RampCancellation.rampSlab unitCylH Set.univ = Ω :=
    Set.ext fun _ => ⟨fun hx => hx.2, fun hx => ⟨Set.mem_univ _, hx⟩⟩
  rw [hRampEq] at hGlob
  have hAESM : AEStronglyMeasurable (fun x => AppC.Lemma03StrainHilbert.columns (A x))
      (volume.restrict Ω) :=
    (AppC.Lemma03StrainHilbert.columns.continuous.comp_continuousOn
      ((L.linGrad y).continuousOn_toCartesian.mono
        (fun _ hx => subset_cylinderClosure_of_mem_tube hx))).aestronglyMeasurable hΩ
  refine (memLp_two_iff_integrable_sq_norm hAESM).2 ?_
  refine hGlob.congr (ae_of_all _ fun x => ?_)
  exact (AppC.Lemma03StrainHilbert.norm_columns_sq (A x)).symm

private lemma memLp_two_of_lintegral_rpow_le {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Cartesian} {f : Cartesian → E} (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hLe : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal C ^ (2 : ℝ)) :
    MemLp f 2 μ := by
  refine ⟨hf, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  have hTop : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      (ENNReal.ofReal C ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow hLe (by norm_num)
  have hFin : (ENNReal.ofReal C ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  exact hTop.trans_lt hFin

private lemma lintegral_rpow_two_le_of_eLpNorm_le {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Cartesian} {f : Cartesian → E}
    {C : ℝ} (hLe : eLpNorm f 2 μ ≤ ENNReal.ofReal C) :
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal C ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top] at hLe
  simp only [ENNReal.toReal_ofNat] at hLe
  have hPow := ENNReal.rpow_le_rpow hLe (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hPow
  exact hPow

private lemma memLp_cylinder_limit_of_fatou {σ M : ℝ} (hM : 0 ≤ M)
    (L : LinearCylinderInverse σ M) {B : ℝ} (_hB : 0 ≤ B)
    {y : ℕ → Prop01O2DataSpace σ M} (hy : ∀ n, ‖y n‖ ≤ B)
    {φ : ℕ → ℕ}
    {GLim : Cartesian → Cartesian →L[ℝ] Cartesian} {qLim : Cartesian → ℝ}
    (hG_cont : ContinuousOn GLim cylinderClosure) (hq_cont : ContinuousOn qLim cylinderClosure)
    (hG_tend : ∀ x ∈ cylinderClosure,
      Filter.Tendsto (fun k => (L.linGrad (y (φ k))).toCartesian x) Filter.atTop (nhds (GLim x)))
    (hq_tend : ∀ x ∈ cylinderClosure,
      Filter.Tendsto (fun k => (L.linPress (y (φ k))).toCartesian x) Filter.atTop (nhds (qLim x))) :
    MemLp GLim 2 (volume.restrict (graphTube unitCylH)) ∧
      MemLp (fun x => strain (GLim x)) 2 (volume.restrict (graphTube unitCylH)) ∧
      MemLp qLim 2 (volume.restrict (graphTube unitCylH)) := by
  let μ := volume.restrict (graphTube unitCylH)
  have hTubeMeas : MeasurableSet (graphTube unitCylH) :=
    (isOpen_graphTube continuous_const).measurableSet
  have hSubCl : graphTube unitCylH ⊆ cylinderClosure := fun _ hx =>
    subset_cylinderClosure_of_mem_tube hx
  let C_bd : ℝ := L.C * (1 + M) ^ (3 / 2 : ℝ) * B
  have hMnn : 0 ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) := by
    have := L.C_nonneg
    exact mul_nonneg this (Real.rpow_nonneg (by linarith) _)
  have hBound_k : ∀ k,
      (eLpNorm (fun x => AppC.Lemma03StrainHilbert.columns ((L.linGrad (y (φ k))).toCartesian x))
        2 μ).toReal +
      (eLpNorm (L.linPress (y (φ k))).toCartesian 2 μ).toReal ≤ C_bd := fun k =>
    (L.grad_strain_l2_bound (y (φ k))).trans (mul_le_mul_of_nonneg_left (hy (φ k)) hMnn)
  have hCols_mem : MemLp (fun x => AppC.Lemma03StrainHilbert.columns (GLim x)) 2 μ := by
    have hAESM : AEStronglyMeasurable (fun x => AppC.Lemma03StrainHilbert.columns (GLim x)) μ :=
      (AppC.Lemma03StrainHilbert.columns.continuous.comp_continuousOn
        (hG_cont.mono hSubCl)).aestronglyMeasurable hTubeMeas
    refine memLp_two_of_lintegral_rpow_le (C := C_bd) hAESM ?_
    have hFnMeas : ∀ k, AEMeasurable
        (fun x => ‖AppC.Lemma03StrainHilbert.columns ((L.linGrad (y (φ k))).toCartesian x)‖ₑ ^
          (2 : ℝ)) μ := fun k =>
      ((AppC.Lemma03StrainHilbert.columns.continuous.comp_continuousOn
        ((L.linGrad (y (φ k))).continuousOn_toCartesian.mono hSubCl)).aestronglyMeasurable
          hTubeMeas).enorm.pow_const 2
    have hAE_eq : (fun x => ‖AppC.Lemma03StrainHilbert.columns (GLim x)‖ₑ ^ (2 : ℝ)) =ᵐ[μ]
        fun x => Filter.liminf (fun k =>
          ‖AppC.Lemma03StrainHilbert.columns ((L.linGrad (y (φ k))).toCartesian x)‖ₑ ^ (2 : ℝ))
          Filter.atTop := by
      filter_upwards [ae_restrict_mem hTubeMeas] with x hx
      have hEn : Filter.Tendsto (fun k =>
          ‖AppC.Lemma03StrainHilbert.columns ((L.linGrad (y (φ k))).toCartesian x)‖ₑ ^ (2 : ℕ))
          Filter.atTop (nhds (‖AppC.Lemma03StrainHilbert.columns (GLim x)‖ₑ ^ (2 : ℕ))) :=
        ((ENNReal.continuous_pow 2).tendsto _).comp
          ((AppC.Lemma03StrainHilbert.columns.continuous.continuousAt.tendsto.comp
            (hG_tend x (hSubCl hx))).enorm)
      simpa only [ENNReal.rpow_two] using hEn.liminf_eq.symm
    rw [lintegral_congr_ae hAE_eq]
    refine (lintegral_liminf_le' hFnMeas).trans (Filter.liminf_le_of_frequently_le'
      (Filter.Frequently.of_forall fun k => ?_))
    have hFin : eLpNorm (fun x => AppC.Lemma03StrainHilbert.columns
        ((L.linGrad (y (φ k))).toCartesian x)) 2 μ ≠ ⊤ :=
      (linGrad_columns_memLp L (y (φ k))).eLpNorm_ne_top
    have hNn : 0 ≤ (eLpNorm (L.linPress (y (φ k))).toCartesian 2 μ).toReal := ENNReal.toReal_nonneg
    have hLe : eLpNorm (fun x => AppC.Lemma03StrainHilbert.columns
        ((L.linGrad (y (φ k))).toCartesian x)) 2 μ ≤ ENNReal.ofReal C_bd := by
      rw [← ENNReal.ofReal_toReal hFin]
      exact ENNReal.ofReal_le_ofReal (by linarith [hBound_k k, hNn])
    exact lintegral_rpow_two_le_of_eLpNorm_le hLe
  have hG_mem : MemLp GLim 2 μ := by
    have hAESM : AEStronglyMeasurable GLim μ := (hG_cont.mono hSubCl).aestronglyMeasurable hTubeMeas
    exact MemLp.mono' (hCols_mem.norm.const_mul (9 : ℝ)) hAESM
      (ae_of_all _ fun x => norm_le_nine_mul_norm_columns (GLim x))
  have hStrain_mem : MemLp (fun x => strain (GLim x)) 2 μ := by
    have hAdj : Continuous (fun A : (Cartesian →L[ℝ] Cartesian) => ContinuousLinearMap.adjoint A) :=
      LinearIsometryEquiv.continuous ContinuousLinearMap.adjoint
    have hContStrain : Continuous (strain : (Cartesian →L[ℝ] Cartesian) → (Cartesian →L[ℝ] Cartesian)) :=
      (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.add hAdj)
    have hAESM : AEStronglyMeasurable (fun x => strain (GLim x)) μ :=
      (hContStrain.comp_continuousOn (hG_cont.mono hSubCl)).aestronglyMeasurable hTubeMeas
    refine MemLp.mono hG_mem hAESM (ae_of_all _ fun x => ?_)
    have hAdjNorm : ‖ContinuousLinearMap.adjoint (GLim x)‖ = ‖GLim x‖ :=
      (ContinuousLinearMap.adjoint : (Cartesian →L[ℝ] Cartesian) ≃ₗᵢ[ℝ]
        (Cartesian →L[ℝ] Cartesian)).norm_map (GLim x)
    calc
      ‖strain (GLim x)‖ = ‖(1 / 2 : ℝ) • (GLim x + ContinuousLinearMap.adjoint (GLim x))‖ := rfl
      _ = (1 / 2 : ℝ) * ‖GLim x + ContinuousLinearMap.adjoint (GLim x)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (‖GLim x‖ + ‖ContinuousLinearMap.adjoint (GLim x)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖GLim x‖ := by rw [hAdjNorm]; ring
  have hq_mem : MemLp qLim 2 μ := by
    have hAESM : AEStronglyMeasurable qLim μ := (hq_cont.mono hSubCl).aestronglyMeasurable hTubeMeas
    refine memLp_two_of_lintegral_rpow_le (C := C_bd) hAESM ?_
    have hFnMeas : ∀ k, AEMeasurable
        (fun x => ‖(L.linPress (y (φ k))).toCartesian x‖ₑ ^ (2 : ℝ)) μ := fun k =>
      (((L.linPress (y (φ k))).continuousOn_toCartesian.mono hSubCl).aestronglyMeasurable
        hTubeMeas).enorm.pow_const 2
    have hAE_eq : (fun x => ‖qLim x‖ₑ ^ (2 : ℝ)) =ᵐ[μ]
        fun x => Filter.liminf (fun k =>
          ‖(L.linPress (y (φ k))).toCartesian x‖ₑ ^ (2 : ℝ)) Filter.atTop := by
      filter_upwards [ae_restrict_mem hTubeMeas] with x hx
      have hEn : Filter.Tendsto (fun k =>
          ‖(L.linPress (y (φ k))).toCartesian x‖ₑ ^ (2 : ℕ))
          Filter.atTop (nhds (‖qLim x‖ₑ ^ (2 : ℕ))) :=
        ((ENNReal.continuous_pow 2).tendsto _).comp ((hq_tend x (hSubCl hx)).enorm)
      simpa only [ENNReal.rpow_two] using hEn.liminf_eq.symm
    rw [lintegral_congr_ae hAE_eq]
    refine (lintegral_liminf_le' hFnMeas).trans (Filter.liminf_le_of_frequently_le'
      (Filter.Frequently.of_forall fun k => ?_))
    have hFin : eLpNorm (L.linPress (y (φ k))).toCartesian 2 μ ≠ ⊤ :=
      (L.press_L2 (y (φ k))).eLpNorm_ne_top
    have hNn : 0 ≤ (eLpNorm (fun x => AppC.Lemma03StrainHilbert.columns
        ((L.linGrad (y (φ k))).toCartesian x)) 2 μ).toReal := ENNReal.toReal_nonneg
    have hLe : eLpNorm (L.linPress (y (φ k))).toCartesian 2 μ ≤ ENNReal.ofReal C_bd := by
      rw [← ENNReal.ofReal_toReal hFin]
      exact ENNReal.ofReal_le_ofReal (by linarith [hBound_k k, hNn])
    exact lintegral_rpow_two_le_of_eLpNorm_le hLe
  exact ⟨hG_mem, hStrain_mem, hq_mem⟩

private lemma inverseDifferential_eq_sum (h : ℝ → ℝ) (x : Cartesian) :
    inverseDifferential 1 h x =
      (1 / h (x 2)) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 0)
        (EuclideanSpace.single 0 (1 : ℝ)) +
      (-(deriv h (x 2) / h (x 2)) * x 0) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 2)
        (EuclideanSpace.single 0 (1 : ℝ)) +
      (1 / h (x 2)) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 1)
        (EuclideanSpace.single 1 (1 : ℝ)) +
      (-(deriv h (x 2) / h (x 2)) * x 1) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 2)
        (EuclideanSpace.single 1 (1 : ℝ)) +
      ContinuousLinearMap.smulRight (EuclideanSpace.proj 2) (EuclideanSpace.single 2 (1 : ℝ)) := by
  ext v i
  fin_cases i <;> simp [inverseDifferential, ContinuousLinearMap.smulRight_apply]

private lemma inverseDifferential_tendsto {h : ℕ → ℝ → ℝ} {h₀ : ℝ → ℝ}
    (h₀Pos : ∀ z, h₀ z ≠ 0)
    (ht0 : ∀ z, Filter.Tendsto (fun k => h k z) Filter.atTop (nhds (h₀ z)))
    (ht1 : ∀ z, Filter.Tendsto (fun k => deriv (h k) z) Filter.atTop (nhds (deriv h₀ z)))
    (x : Cartesian) :
    Filter.Tendsto (fun k => inverseDifferential 1 (h k) x) Filter.atTop
      (nhds (inverseDifferential 1 h₀ x)) := by
  simp_rw [inverseDifferential_eq_sum]
  have hh0 : Filter.Tendsto (fun k => 1 / h k (x 2)) Filter.atTop (nhds (1 / h₀ (x 2))) :=
    tendsto_const_nhds.div (ht0 (x 2)) (h₀Pos (x 2))
  have hd0 : Filter.Tendsto (fun k => -(deriv (h k) (x 2) / h k (x 2)) * x 0) Filter.atTop
      (nhds (-(deriv h₀ (x 2) / h₀ (x 2)) * x 0)) :=
    (((ht1 (x 2)).div (ht0 (x 2)) (h₀Pos (x 2))).neg).mul_const (x 0)
  have hd1 : Filter.Tendsto (fun k => -(deriv (h k) (x 2) / h k (x 2)) * x 1) Filter.atTop
      (nhds (-(deriv h₀ (x 2) / h₀ (x 2)) * x 1)) :=
    (((ht1 (x 2)).div (ht0 (x 2)) (h₀Pos (x 2))).neg).mul_const (x 1)
  exact ((((hh0.smul_const _).add (hd0.smul_const _)).add (hh0.smul_const _)).add
    (hd1.smul_const _)).add tendsto_const_nhds

private lemma norm_strain_le_opNorm (A : Cartesian →L[ℝ] Cartesian) : ‖strain A‖ ≤ ‖A‖ := by
  have hAdj : ‖ContinuousLinearMap.adjoint A‖ = ‖A‖ :=
    (ContinuousLinearMap.adjoint : (Cartesian →L[ℝ] Cartesian) ≃ₗᵢ[ℝ]
      (Cartesian →L[ℝ] Cartesian)).norm_map A
  calc
    ‖strain A‖ = ‖(1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A)‖ := rfl
    _ = (1 / 2 : ℝ) * ‖A + ContinuousLinearMap.adjoint A‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (‖A‖ + ‖ContinuousLinearMap.adjoint A‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖A‖ := by rw [hAdj]; ring

private lemma stressOfWeakGradient_tendsto {h : ℕ → ℝ → ℝ} {h₀ : ℝ → ℝ}
    (h₀Pos : ∀ z, h₀ z ≠ 0)
    (ht0 : ∀ z, Filter.Tendsto (fun k => h k z) Filter.atTop (nhds (h₀ z)))
    (ht1 : ∀ z, Filter.Tendsto (fun k => deriv (h k) z) Filter.atTop (nhds (deriv h₀ z)))
    {G : ℕ → Cartesian → Cartesian →L[ℝ] Cartesian} {GLim : Cartesian → Cartesian →L[ℝ] Cartesian}
    {q : ℕ → Cartesian → ℝ} {qLim : Cartesian → ℝ}
    (x : Cartesian)
    (hGx : Filter.Tendsto (fun k => G k x) Filter.atTop (nhds (GLim x)))
    (hqx : Filter.Tendsto (fun k => q k x) Filter.atTop (nhds (qLim x))) :
    Filter.Tendsto (fun k => stressOfWeakGradient 1 (h k) (G k) (q k) x) Filter.atTop
      (nhds (stressOfWeakGradient 1 h₀ GLim qLim x)) := by
  unfold stressOfWeakGradient
  have hInv : Filter.Tendsto (fun k => inverseDifferential 1 (h k) x) Filter.atTop
      (nhds (inverseDifferential 1 h₀ x)) :=
    inverseDifferential_tendsto h₀Pos ht0 ht1 x
  have hAdj : Filter.Tendsto (fun k => (inverseDifferential 1 (h k) x).adjoint) Filter.atTop
      (nhds (inverseDifferential 1 h₀ x).adjoint) :=
    (ContinuousLinearMap.adjoint : (Cartesian →L[ℝ] Cartesian) ≃ₗᵢ[ℝ]
      (Cartesian →L[ℝ] Cartesian)).continuous.continuousAt.tendsto.comp hInv
  have hComp : Filter.Tendsto (fun k => (G k x).comp (inverseDifferential 1 (h k) x)) Filter.atTop
      (nhds ((GLim x).comp (inverseDifferential 1 h₀ x))) :=
    (continuous_fst.clm_comp continuous_snd).continuousAt.tendsto.comp (hGx.prodMk_nhds hInv)
  have hStrain : Filter.Tendsto
      (fun k => strain ((G k x).comp (inverseDifferential 1 (h k) x))) Filter.atTop
      (nhds (strain ((GLim x).comp (inverseDifferential 1 h₀ x)))) := by
    have hAdjC : Continuous (fun A : Cartesian →L[ℝ] Cartesian => ContinuousLinearMap.adjoint A) :=
      LinearIsometryEquiv.continuous ContinuousLinearMap.adjoint
    have hCS : Continuous (strain : (Cartesian →L[ℝ] Cartesian) → (Cartesian →L[ℝ] Cartesian)) :=
      (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.add hAdjC)
    exact hCS.continuousAt.tendsto.comp hComp
  have hStress : Filter.Tendsto
      (fun k => stress 1 (q k x) ((G k x).comp (inverseDifferential 1 (h k) x))) Filter.atTop
      (nhds (stress 1 (qLim x) ((GLim x).comp (inverseDifferential 1 h₀ x)))) := by
    simp only [stress]
    exact ((hqx.neg).smul_const (ContinuousLinearMap.id ℝ Cartesian)).add
      (hStrain.const_smul (2 * 1 : ℝ))
  have hCoef : Filter.Tendsto (fun k => (h k (x 2) / 1) ^ 2) Filter.atTop
      (nhds ((h₀ (x 2) / 1) ^ 2)) :=
    ((ht0 (x 2)).div_const 1).pow 2
  exact hCoef.smul ((continuous_fst.clm_comp continuous_snd).continuousAt.tendsto.comp
    (hStress.prodMk_nhds hAdj))

private lemma norm_stressOfWeakGradient_le (h : ℝ → ℝ)
    (G : Cartesian → Cartesian →L[ℝ] Cartesian) (q : Cartesian → ℝ) (x : Cartesian)
    {C_G C_q : ℝ} (hh : |h (x 2)| ≤ 2) (hJ : ‖inverseDifferential 1 h x‖ ≤ 2)
    (hG : ‖G x‖ ≤ C_G) (hq : |q x| ≤ C_q) (hCG : 0 ≤ C_G) (hCq : 0 ≤ C_q) :
    ‖stressOfWeakGradient 1 h G q x‖ ≤ 8 * C_q + 32 * C_G := by
  unfold stressOfWeakGradient
  have hAdj : ‖(inverseDifferential 1 h x).adjoint‖ = ‖inverseDifferential 1 h x‖ :=
    (ContinuousLinearMap.adjoint : (Cartesian →L[ℝ] Cartesian) ≃ₗᵢ[ℝ]
      (Cartesian →L[ℝ] Cartesian)).norm_map _
  have hSt : ‖stress 1 (q x) ((G x).comp (inverseDifferential 1 h x))‖ ≤ C_q + 4 * C_G := by
    rw [stress]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(-q x) • ContinuousLinearMap.id ℝ Cartesian‖ ≤ C_q := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans hq
    have h2 : ‖(2 * 1 : ℝ) • strain ((G x).comp (inverseDifferential 1 h x))‖ ≤ 4 * C_G := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hS := norm_strain_le_opNorm ((G x).comp (inverseDifferential 1 h x))
      have hC := ContinuousLinearMap.opNorm_comp_le (G x) (inverseDifferential 1 h x)
      calc
        2 * 1 * ‖strain ((G x).comp (inverseDifferential 1 h x))‖
            ≤ 2 * (‖G x‖ * ‖inverseDifferential 1 h x‖) := by nlinarith
        _ ≤ 2 * (C_G * 2) := by gcongr
        _ = 4 * C_G := by ring
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_pow, div_one]
  calc
    |h (x 2)| ^ 2 *
        ‖(stress 1 (q x) ((G x).comp (inverseDifferential 1 h x))).comp
          (inverseDifferential 1 h x).adjoint‖
        ≤ 2 ^ 2 * (‖stress 1 (q x) ((G x).comp (inverseDifferential 1 h x))‖ *
            ‖(inverseDifferential 1 h x).adjoint‖) := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 4 * ((C_q + 4 * C_G) * 2) := by
          rw [hAdj]
          gcongr
          norm_num
    _ = 8 * C_q + 32 * C_G := by ring

private lemma wallLoad_tendsto_and_bound {h : ℕ → ℝ → ℝ} {h₀ : ℝ → ℝ}
    (hLo : ∀ k z, (55 / 56 : ℝ) ≤ h k z) (hUp : ∀ k z, h k z ≤ 57 / 56)
    (hD1 : ∀ k z, |deriv (h k) z| ≤ 1 / 56)
    (hD2 : ∀ k z, |deriv (deriv (h k)) z| ≤ 1 / 56)
    (hLo₀ : ∀ z, (55 / 56 : ℝ) ≤ h₀ z)
    (ht0 : ∀ z, Filter.Tendsto (fun k => h k z) Filter.atTop (nhds (h₀ z)))
    (ht1 : ∀ z, Filter.Tendsto (fun k => deriv (h k) z) Filter.atTop (nhds (deriv h₀ z)))
    (ht2 : ∀ z, Filter.Tendsto (fun k => deriv (deriv (h k)) z) Filter.atTop
      (nhds (deriv (deriv h₀) z)))
    (e θ z : ℝ) :
    Filter.Tendsto (fun k => wallLoad 1 e (h k) θ z) Filter.atTop (nhds (wallLoad 1 e h₀ θ z)) ∧
      ∀ k, ‖wallLoad 1 e (h k) θ z‖ ≤ 200 * (1 + |e|) := by
  have hNF_pos : ∀ f : ℝ → ℝ, ∀ z, 1 ≤ normalFactor f z := fun f z => by
    unfold normalFactor
    rw [Real.one_le_sqrt]
    linarith [sq_nonneg (deriv f z)]
  have hNF_bd : ∀ k z, 1 ≤ normalFactor (h k) z ∧ normalFactor (h k) z ≤ 2 := fun k z => by
    refine ⟨hNF_pos (h k) z, ?_⟩
    unfold normalFactor
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hd : deriv (h k) z ^ 2 ≤ (1 / 56) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (deriv (h k) z), hD1 k z]) (hD1 k z)
    linarith
  have hNF_t : Filter.Tendsto (fun k => normalFactor (h k) z) Filter.atTop
      (nhds (normalFactor h₀ z)) := by
    unfold normalFactor
    exact (tendsto_const_nhds.add ((ht1 z).pow 2)).sqrt
  have hGC_t : Filter.Tendsto (fun k => graphCurvature (h k) z) Filter.atTop
      (nhds (graphCurvature h₀ z)) := by
    unfold graphCurvature
    have hp1 := (tendsto_const_nhds (x := (1 : ℝ))).div ((ht0 z).mul hNF_t)
      (mul_ne_zero (by linarith [hLo₀ z]) (by linarith [hNF_pos h₀ z]))
    have hp2 := (ht2 z).div (hNF_t.pow 3) (pow_ne_zero 3 (by linarith [hNF_pos h₀ z]))
    exact hp1.sub hp2
  have hWN_t : Filter.Tendsto (fun k => wallNormal (h k) θ z) Filter.atTop
      (nhds (wallNormal h₀ θ z)) := by
    unfold wallNormal
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i => ?_)
    fin_cases i
    · exact (tendsto_const_nhds (x := Real.cos θ)).div hNF_t (by linarith [hNF_pos h₀ z])
    · exact (tendsto_const_nhds (x := Real.sin θ)).div hNF_t (by linarith [hNF_pos h₀ z])
    · exact (ht1 z).neg.div hNF_t (by linarith [hNF_pos h₀ z])
  constructor
  · unfold wallLoad
    have hD_t : Filter.Tendsto (fun k => h k z * normalFactor (h k) z / 1) Filter.atTop
        (nhds (h₀ z * normalFactor h₀ z / 1)) := ((ht0 z).mul hNF_t).div_const 1
    have hT1 := (hGC_t.neg).smul hWN_t
    have hT2 := (stretchStress 1 e).continuous.continuousAt.tendsto.comp hWN_t
    exact hD_t.smul (hT1.sub hT2)
  · intro k
    unfold wallLoad
    have hNFk_ge : (1 : ℝ) ≤ normalFactor (h k) z := (hNF_bd k z).1
    have hNFk_pos : 0 < normalFactor (h k) z := zero_lt_one.trans_le hNFk_ge
    have hD_le : |h k z * normalFactor (h k) z / 1| ≤ 3 := by
      rw [div_one, abs_mul, abs_of_pos (by linarith [hLo k z]), abs_of_pos hNFk_pos]
      nlinarith [hLo k z, hUp k z, hNFk_ge, (hNF_bd k z).2]
    have h0_wn : |wallNormal (h k) θ z 0| ≤ 1 := by
      change |Real.cos θ / normalFactor (h k) z| ≤ 1
      rw [abs_div, abs_of_pos hNFk_pos]
      exact div_le_one_of_le₀ ((Real.abs_cos_le_one θ).trans hNFk_ge) hNFk_pos.le
    have h1_wn : |wallNormal (h k) θ z 1| ≤ 1 := by
      change |Real.sin θ / normalFactor (h k) z| ≤ 1
      rw [abs_div, abs_of_pos hNFk_pos]
      exact div_le_one_of_le₀ ((Real.abs_sin_le_one θ).trans hNFk_ge) hNFk_pos.le
    have h2_wn : |wallNormal (h k) θ z 2| ≤ 1 := by
      change |-deriv (h k) z / normalFactor (h k) z| ≤ 1
      rw [abs_div, abs_neg, abs_of_pos hNFk_pos]
      exact div_le_one_of_le₀ ((hD1 k z).trans (by linarith [hNFk_ge])) hNFk_pos.le
    have hWN_le : ‖wallNormal (h k) θ z‖ ≤ 3 :=
      (norm_cartesian_le_sum_abs h0_wn h1_wn h2_wn).trans_eq (by ring)
    have hGC_le : |graphCurvature (h k) z| ≤ 3 := by
      unfold graphCurvature
      have hDenPos : 0 < h k z * normalFactor (h k) z := mul_pos (by linarith [hLo k z]) hNFk_pos
      have t1 : |1 / (h k z * normalFactor (h k) z)| ≤ 2 := by
        rw [abs_div, abs_one, abs_of_pos hDenPos, div_le_iff₀ hDenPos]
        nlinarith [hLo k z, hNFk_ge]
      have t2 : |deriv (deriv (h k)) z / normalFactor (h k) z ^ 3| ≤ 1 := by
        rw [abs_div, abs_pow, abs_of_pos hNFk_pos]
        exact div_le_one_of_le₀
          ((hD2 k z).trans (by linarith [one_le_pow₀ hNFk_ge (n := 3)])) (by positivity)
      exact (abs_sub _ _).trans (by linarith)
    have hSt_le : ‖stretchStress 1 e (wallNormal (h k) θ z)‖ ≤ 3 * (1 + 3 * |e|) := by
      have h0 : |stretchStress 1 e (wallNormal (h k) θ z) 0| ≤ 1 := by
        rw [stretchStress_transverse 1 e _ (by decide), abs_mul, abs_neg, div_one, abs_one, one_mul]
        exact h0_wn
      have h1 : |stretchStress 1 e (wallNormal (h k) θ z) 1| ≤ 1 := by
        rw [stretchStress_transverse 1 e _ (by decide), abs_mul, abs_neg, div_one, abs_one, one_mul]
        exact h1_wn
      have h2 : |stretchStress 1 e (wallNormal (h k) θ z) 2| ≤ 1 + 3 * |e| := by
        rw [stretchStress_axial 1 e _, abs_mul, div_one]
        have hC : |-(1 : ℝ) + 3 * e| ≤ 1 + 3 * |e| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
        exact (mul_le_mul hC h2_wn (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have := norm_cartesian_le_sum_abs h0 h1 h2
      linarith [abs_nonneg e]
    rw [norm_smul, Real.norm_eq_abs]
    have hInner : ‖(-graphCurvature (h k) z) • wallNormal (h k) θ z -
        stretchStress 1 e (wallNormal (h k) θ z)‖ ≤ 9 + 3 * (1 + 3 * |e|) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      nlinarith [hGC_le, hWN_le, hSt_le, abs_nonneg (graphCurvature (h k) z),
        norm_nonneg (wallNormal (h k) θ z)]
    calc
      |h k z * normalFactor (h k) z / 1| *
          ‖(-graphCurvature (h k) z) • wallNormal (h k) θ z -
            stretchStress 1 e (wallNormal (h k) θ z)‖
          ≤ 3 * (9 + 3 * (1 + 3 * |e|)) := by gcongr
      _ ≤ 200 * (1 + |e|) := by nlinarith [abs_nonneg e]

private lemma abs_frobeniusPairing_le (S A : Cartesian →L[ℝ] Cartesian) :
    |Lemma02Stress.frobeniusPairing S A| ≤ 3 * ‖S‖ * ‖A‖ := by
  unfold Lemma02Stress.frobeniusPairing
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i : Fin 3, |⟪S (EuclideanSpace.single i 1), A (EuclideanSpace.single i 1)⟫_ℝ|
        ≤ ∑ _i : Fin 3, ‖S‖ * ‖A‖ := Finset.sum_le_sum fun i _ => by
          refine (abs_real_inner_le_norm _ _).trans ?_
          have he : ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ = 1 := by
            rw [PiLp.norm_single, norm_one]
          have h1 : ‖S (EuclideanSpace.single i 1)‖ ≤ ‖S‖ :=
            (S.le_opNorm _).trans_eq (by rw [he, mul_one])
          have h2 : ‖A (EuclideanSpace.single i 1)‖ ≤ ‖A‖ :=
            (A.le_opNorm _).trans_eq (by rw [he, mul_one])
          exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
    _ = 3 * ‖S‖ * ‖A‖ := by simp; ring

private lemma continuous_frobeniusPairing :
    Continuous (fun p : (Cartesian →L[ℝ] Cartesian) × (Cartesian →L[ℝ] Cartesian) =>
      Lemma02Stress.frobeniusPairing p.1 p.2) := by
  unfold Lemma02Stress.frobeniusPairing
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  exact ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i 1)).continuous.comp
    continuous_fst).inner
    ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i 1)).continuous.comp
      continuous_snd)

private lemma frobeniusPairing_tendsto_left
    {S : ℕ → Cartesian →L[ℝ] Cartesian} {S₀ : Cartesian →L[ℝ] Cartesian}
    (hS : Filter.Tendsto S Filter.atTop (nhds S₀)) (B : Cartesian →L[ℝ] Cartesian) :
    Filter.Tendsto (fun k => Lemma02Stress.frobeniusPairing (S k) B) Filter.atTop
      (nhds (Lemma02Stress.frobeniusPairing S₀ B)) := by
  unfold Lemma02Stress.frobeniusPairing
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hi := ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i 1)).continuous.tendsto
    S₀).comp hS
  exact hi.inner tendsto_const_nhds

private lemma angleHaar_integral_eq_interval_local (f : Real.Angle → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ : Real.Angle)) =
      (2 * Real.pi) * ∫ θ : Real.Angle, f θ ∂AppB.Lemma01OrthogonalAction.angleHaar := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  let g : AddCircle (2 * Real.pi) → ℝ := f
  have hPre : (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), g (θ : AddCircle (2 * Real.pi))) =
      ∫ b : AddCircle (2 * Real.pi), g b := by
    simpa only [zero_add] using AddCircle.integral_preimage (2 * Real.pi) 0 g
  change (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), g (θ : AddCircle (2 * Real.pi))) = _
  rw [hPre, AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi), integral_smul_measure,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
  rfl

private lemma cylinder_limit_data_bounds {σ M : ℝ} (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) {B_y : ℝ} (hB_y : 0 ≤ B_y)
    {y : ℕ → Prop01O2DataSpace σ M} (hy_bd : ∀ n, ‖y n‖ ≤ B_y) :
    let C_op : ℝ := L.C * (1 + M) ^ (3 / 2 : ℝ) * B_y
    0 ≤ C_op ∧
      (∀ n x, x ∈ cylinderClosure → ‖(L.linGrad (y n)).toCartesian x‖ ≤ C_op) ∧
      (∀ n x, x ∈ cylinderClosure → |(L.linPress (y n)).toCartesian x| ≤ C_op) ∧
      (∀ (N : ℕ) n x, x ∈ cylinderClosure → |x 2| ≤ (N : ℝ) →
        ‖L.linVel (y n) x‖ ≤ (4 + (N : ℝ)) * C_op) := by
  dsimp only
  let C_op : ℝ := L.C * (1 + M) ^ (3 / 2 : ℝ) * B_y
  have hC_op : 0 ≤ C_op := by have := L.C_nonneg; positivity
  have hGrad : ∀ n x, x ∈ cylinderClosure → ‖(L.linGrad (y n)).toCartesian x‖ ≤ C_op :=
    fun n x hx => by
      have hG : ‖L.linGrad‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) :=
        (by linarith [norm_nonneg L.linPress, norm_nonneg L.linWallTrace,
          norm_nonneg L.linAxialWallDefect] :
          ‖L.linGrad‖ ≤ ‖L.linGrad‖ + ‖L.linPress‖ + ‖L.linWallTrace‖ +
            ‖L.linAxialWallDefect‖).trans L.op_bound
      have hGn : ‖L.linGrad (y n)‖ ≤ C_op :=
        (L.linGrad.le_opNorm (y n)).trans (mul_le_mul hG (hy_bd n) (norm_nonneg _)
          (by have := L.C_nonneg; positivity))
      rw [CylinderHolder.toCartesian_apply_mem _ hx]
      exact ((L.linGrad (y n)).norm_apply_le ⟨x, hx⟩).trans hGn
  have hPress : ∀ n x, x ∈ cylinderClosure → |(L.linPress (y n)).toCartesian x| ≤ C_op :=
    fun n x hx => by
      have hP : ‖L.linPress‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) :=
        (by linarith [norm_nonneg L.linGrad, norm_nonneg L.linWallTrace,
          norm_nonneg L.linAxialWallDefect] :
          ‖L.linPress‖ ≤ ‖L.linGrad‖ + ‖L.linPress‖ + ‖L.linWallTrace‖ +
            ‖L.linAxialWallDefect‖).trans L.op_bound
      have hPn : ‖L.linPress (y n)‖ ≤ C_op :=
        (L.linPress.le_opNorm (y n)).trans (mul_le_mul hP (hy_bd n) (norm_nonneg _)
          (by have := L.C_nonneg; positivity))
      rw [CylinderHolder.toCartesian_apply_mem _ hx]
      exact ((L.linPress (y n)).norm_apply_le ⟨x, hx⟩).trans hPn
  have hVel : ∀ (N : ℕ) n x, x ∈ cylinderClosure → |x 2| ≤ (N : ℝ) →
      ‖L.linVel (y n) x‖ ≤ (4 + (N : ℝ)) * C_op := fun N n x hx hxz => by
    have hx₀ : meridianPoint 1 0 ∈ cylinderClosure := meridianPoint_mem_cylClosure_one_zero
    have hDiff := linVel_lipschitz_on_cylinderClosure L (y n) hx hx₀
    have hMer : ‖L.linVel (y n) (meridianPoint 1 0)‖ ≤ C_op :=
      (linVel_meridian_bound L (y n)).trans
        (mul_le_mul_of_nonneg_left (hy_bd n) (by have := L.C_nonneg; positivity))
    have hG_n : ‖L.linGrad (y n)‖ ≤ C_op := by
      have hG : ‖L.linGrad‖ ≤ L.C * (1 + M) ^ (3 / 2 : ℝ) :=
        (by linarith [norm_nonneg L.linPress, norm_nonneg L.linWallTrace,
          norm_nonneg L.linAxialWallDefect] :
          ‖L.linGrad‖ ≤ ‖L.linGrad‖ + ‖L.linPress‖ + ‖L.linWallTrace‖ +
            ‖L.linAxialWallDefect‖).trans L.op_bound
      exact (L.linGrad.le_opNorm (y n)).trans (mul_le_mul hG (hy_bd n) (norm_nonneg _)
        (by have := L.C_nonneg; positivity))
    have hDist : ‖x - meridianPoint 1 0‖ ≤ 3 + (N : ℝ) := by
      have h01 := cyl_coord_bounds hx
      have h0 : |x 0 - meridianPoint 1 0 0| ≤ 2 := by
        have hx0 := abs_le.mp h01.1; change |x 0 - 1| ≤ 2; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : |x 1 - meridianPoint 1 0 1| ≤ 1 := by change |x 1 - 0| ≤ 1; simpa using h01.2
      have h2 : |x 2 - meridianPoint 1 0 2| ≤ (N : ℝ) := by change |x 2 - 0| ≤ (N : ℝ); simpa using hxz
      exact (norm_cartesian_le_sum_abs h0 h1 h2).trans_eq (by ring)
    have hMul : ‖L.linGrad (y n)‖ * ‖x - meridianPoint 1 0‖ ≤ C_op * (3 + (N : ℝ)) :=
      mul_le_mul hG_n hDist (norm_nonneg _) hC_op
    have hTri : ‖L.linVel (y n) x‖ ≤ ‖L.linVel (y n) x - L.linVel (y n) (meridianPoint 1 0)‖ +
        ‖L.linVel (y n) (meridianPoint 1 0)‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (L.linVel (y n) x - L.linVel (y n) (meridianPoint 1 0)) (L.linVel (y n) (meridianPoint 1 0))
    linarith
  exact ⟨hC_op, hGrad, hPress, hVel⟩

private lemma cylinder_limit_weakGradient_of_bounds {σ M : ℝ}
    (L : LinearCylinderInverse σ M) {C_op : ℝ} (_hC_op : 0 ≤ C_op)
    {y : ℕ → Prop01O2DataSpace σ M}
    (hGrad_le : ∀ n x, x ∈ cylinderClosure → ‖(L.linGrad (y n)).toCartesian x‖ ≤ C_op)
    (hVel_le : ∀ (N : ℕ) n x, x ∈ cylinderClosure → |x 2| ≤ (N : ℝ) →
      ‖L.linVel (y n) x‖ ≤ (4 + (N : ℝ)) * C_op)
    {φ : ℕ → ℕ}
    {vLim : Cartesian → Cartesian} {GLim : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hv_tend : ∀ x ∈ cylinderClosure,
      Filter.Tendsto (fun k => L.linVel (y (φ k)) x) Filter.atTop (nhds (vLim x)))
    (hG_tend : ∀ x ∈ cylinderClosure,
      Filter.Tendsto (fun k => (L.linGrad (y (φ k))).toCartesian x) Filter.atTop (nhds (GLim x))) :
    AppA.Lemma03LocalMollify.WeakDerivative volume (graphTube unitCylH) vLim GLim := by
  have hTubeMeas : MeasurableSet (graphTube unitCylH) :=
    (isOpen_graphTube continuous_const).measurableSet
  have hSubCl : graphTube unitCylH ⊆ cylinderClosure := fun _ hx =>
    subset_cylinderClosure_of_mem_tube hx
  intro dir ψ hψ hψc hψSupp
  obtain ⟨R, hR⟩ := hψc.isCompact.exists_bound_of_continuousOn
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.continuousOn)
  let N : ℕ := Nat.ceil (max R 0) + 1
  let S := Lemma02RampCancellation.rampSlab unitCylH (Set.Icc (-(N : ℝ)) N)
  have hSMeas : MeasurableSet S :=
    Lemma02RampCancellation.measurableSet_rampSlab continuous_const.measurable measurableSet_Icc
  have hS_sub : S ⊆ graphTube unitCylH := fun _ hx => hx.2
  have hS_cl : S ⊆ cylinderClosure := fun _ hx => hSubCl hx.2
  have hRN : R < (N : ℝ) := by
    have h1 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) = (Nat.ceil (max R 0) : ℝ) + 1 := by norm_cast
    linarith [le_max_left R 0]
  have hZeroOut : ∀ x, x ∉ S → x ∈ graphTube unitCylH →
      ψ x = 0 ∧ fderiv ℝ ψ x = 0 := fun x hxS hxT => by
    have hxN : (N : ℝ) < |x 2| := by
      by_contra hLe
      push Not at hLe
      exact hxS ⟨abs_le.mp hLe, hxT⟩
    have hxNot : x ∉ tsupport ψ := fun ht => by
      have hBd := (hR x ht).trans_lt hRN
      rw [Real.norm_eq_abs] at hBd
      change |x 2| < (N : ℝ) at hBd
      linarith
    have hEv : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxNot
    exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; simp⟩
  have hBddS : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : Cartesian)) (r := 2 + (N : ℝ))).subset
      (fun x hx => ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    have h01 := cyl_coord_bounds (hS_cl hx)
    have h2 : |x 2| ≤ (N : ℝ) := abs_le.mpr hx.1
    exact (norm_cartesian_le_sum_abs h01.1 h01.2 h2).trans_eq (by ring)
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBddS.measure_lt_top⟩
  have hCompS : IsCompact (closure S) := hBddS.isCompact_closure
  have hPsiCont : Continuous ψ := hψ.continuous
  have hDerCont : Continuous (fun x => fderiv ℝ ψ x dir) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨C_ψ, hC_ψ⟩ := hCompS.exists_bound_of_continuousOn hPsiCont.continuousOn
  obtain ⟨C_d, hC_d⟩ := hCompS.exists_bound_of_continuousOn hDerCont.continuousOn
  have h0S : (0 : Cartesian) ∈ S := ⟨⟨by simp, by simp⟩, by
    change ‖(WithLp.toLp 2 ![(0 : ℝ), 0] : Transverse)‖ < unitCylH 0
    rw [unitCylH, show (WithLp.toLp 2 ![(0 : ℝ), 0] : Transverse) = 0 from by
      ext i; fin_cases i <;> rfl, norm_zero]
    exact zero_lt_one⟩
  have hCψ_nn : 0 ≤ C_ψ := (norm_nonneg (ψ 0)).trans (hC_ψ 0 (subset_closure h0S))
  have hCd_nn : 0 ≤ C_d := (norm_nonneg (fderiv ℝ ψ 0 dir)).trans (hC_d 0 (subset_closure h0S))
  let F_L : ℕ → Cartesian → Cartesian := fun k x => fderiv ℝ ψ x dir • L.linVel (y (φ k)) x
  let F_R : ℕ → Cartesian → Cartesian := fun k x => ψ x • (L.linGrad (y (φ k))).toCartesian x dir
  let f_L : Cartesian → Cartesian := fun x => fderiv ℝ ψ x dir • vLim x
  let f_R : Cartesian → Cartesian := fun x => ψ x • GLim x dir
  have hLHS_eq : ∀ k, (∫ x in graphTube unitCylH, F_L k x) = ∫ x in S, F_L k x := fun k => by
    rw [← integral_indicator hTubeMeas, ← integral_indicator hSMeas]
    congr 1; ext x
    by_cases hxS : x ∈ S
    · simp [Set.indicator_of_mem hxS, Set.indicator_of_mem (hS_sub hxS)]
    · by_cases hxT : x ∈ graphTube unitCylH
      · simp [F_L, Set.indicator_of_notMem hxS, Set.indicator_of_mem hxT, (hZeroOut x hxS hxT).2]
      · simp [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxT]
  have hRHS_eq : ∀ k, (∫ x in graphTube unitCylH, F_R k x) = ∫ x in S, F_R k x := fun k => by
    rw [← integral_indicator hTubeMeas, ← integral_indicator hSMeas]
    congr 1; ext x
    by_cases hxS : x ∈ S
    · simp [Set.indicator_of_mem hxS, Set.indicator_of_mem (hS_sub hxS)]
    · by_cases hxT : x ∈ graphTube unitCylH
      · simp [F_R, Set.indicator_of_notMem hxS, Set.indicator_of_mem hxT, (hZeroOut x hxS hxT).1]
      · simp [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxT]
  have hLimL_eq : (∫ x in graphTube unitCylH, f_L x) = ∫ x in S, f_L x := by
    rw [← integral_indicator hTubeMeas, ← integral_indicator hSMeas]
    congr 1; ext x
    by_cases hxS : x ∈ S
    · simp [Set.indicator_of_mem hxS, Set.indicator_of_mem (hS_sub hxS)]
    · by_cases hxT : x ∈ graphTube unitCylH
      · simp [f_L, Set.indicator_of_notMem hxS, Set.indicator_of_mem hxT, (hZeroOut x hxS hxT).2]
      · simp [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxT]
  have hLimR_eq : (∫ x in graphTube unitCylH, f_R x) = ∫ x in S, f_R x := by
    rw [← integral_indicator hTubeMeas, ← integral_indicator hSMeas]
    congr 1; ext x
    by_cases hxS : x ∈ S
    · simp [Set.indicator_of_mem hxS, Set.indicator_of_mem (hS_sub hxS)]
    · by_cases hxT : x ∈ graphTube unitCylH
      · simp [f_R, Set.indicator_of_notMem hxS, Set.indicator_of_mem hxT, (hZeroOut x hxS hxT).1]
      · simp [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxT]
  have hTendL : Filter.Tendsto (fun k => ∫ x in S, F_L k x) Filter.atTop (nhds (∫ x in S, f_L x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C_d * ((4 + (N : ℝ)) * C_op))
      (fun k => (hDerCont.continuousOn.smul
        ((L.vel_continuousOn (y (φ k))).mono hS_cl)).aestronglyMeasurable hSMeas)
      (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem hSMeas] with x hx
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hC_d x (subset_closure hx))
        (hVel_le N (φ k) x (hS_cl hx) (abs_le.mpr hx.1)) (norm_nonneg _) hCd_nn
    · filter_upwards [ae_restrict_mem hSMeas] with x hx
      exact tendsto_const_nhds.smul (hv_tend x (hS_cl hx))
  have hTendR : Filter.Tendsto (fun k => ∫ x in S, F_R k x) Filter.atTop (nhds (∫ x in S, f_R x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C_ψ * (C_op * ‖dir‖))
      (fun k => (hPsiCont.continuousOn.smul
        (((L.linGrad (y (φ k))).continuousOn_toCartesian.mono hS_cl).clm_apply
          continuousOn_const)).aestronglyMeasurable hSMeas)
      (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem hSMeas] with x hx
      rw [norm_smul, Real.norm_eq_abs]
      have hGdir : ‖(L.linGrad (y (φ k))).toCartesian x dir‖ ≤ C_op * ‖dir‖ :=
        ((L.linGrad (y (φ k))).toCartesian x).le_opNorm dir |>.trans
          (mul_le_mul_of_nonneg_right (hGrad_le (φ k) x (hS_cl hx)) (norm_nonneg dir))
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hC_ψ x (subset_closure hx))
        hGdir (norm_nonneg _) hCψ_nn
    · filter_upwards [ae_restrict_mem hSMeas] with x hx
      exact tendsto_const_nhds.smul ((ContinuousLinearMap.apply ℝ Cartesian dir).continuous.continuousAt.tendsto.comp
        (hG_tend x (hS_cl hx)))
  have hEq_k : ∀ k, (∫ x in S, F_L k x) = -(∫ x in S, F_R k x) := fun k => by
    rw [← hLHS_eq k, ← hRHS_eq k]
    exact L.grad_weakDerivative (y (φ k)) dir ψ hψ hψc hψSupp
  have hLimEq : (∫ x in S, f_L x) = -(∫ x in S, f_R x) :=
    tendsto_nhds_unique (by simpa only [hEq_k] using hTendL) hTendR.neg
  rw [hLimL_eq, hLimR_eq]
  exact hLimEq

private lemma cylinder_limit_weakTraction_of_bounds {σ M : ℝ}
    (L : LinearCylinderInverse σ M) (e : ℝ) {C_op : ℝ} (hC_op : 0 ≤ C_op)
    {y : ℕ → Prop01O2DataSpace σ M}
    (hGrad_le : ∀ n x, x ∈ cylinderClosure → ‖(L.linGrad (y n)).toCartesian x‖ ≤ C_op)
    (hPress_le : ∀ n x, x ∈ cylinderClosure → |(L.linPress (y n)).toCartesian x| ≤ C_op)
    {φ : ℕ → ℕ}
    {h : ℕ → ℝ → ℝ} {h₀ : ℝ → ℝ}
    (hw_c2 : ∀ k, ContDiff ℝ 2 (h k))
    (hLo : ∀ k z, (55 / 56 : ℝ) ≤ h k z) (hUp : ∀ k z, h k z ≤ 57 / 56)
    (hD1 : ∀ k z, |deriv (h k) z| ≤ 1 / 56)
    (hD2 : ∀ k z, |deriv (deriv (h k)) z| ≤ 1 / 56)
    (hLo₀ : ∀ z, (55 / 56 : ℝ) ≤ h₀ z)
    (ht0 : ∀ z, Filter.Tendsto (fun k => h k z) Filter.atTop (nhds (h₀ z)))
    (ht1 : ∀ z, Filter.Tendsto (fun k => deriv (h k) z) Filter.atTop (nhds (deriv h₀ z)))
    (ht2 : ∀ z, Filter.Tendsto (fun k => deriv (deriv (h k)) z) Filter.atTop
      (nhds (deriv (deriv h₀) z)))
    (hInv_bd : ∀ k x, x ∈ cylinderClosure → ‖inverseDifferential 1 (h k) x‖ ≤ 2)
    (hSolStress_k : ∀ k x, x ∈ cylinderClosure →
      stress 1 ((L.linPress (y (φ k))).toCartesian x) ((L.linGrad (y (φ k))).toCartesian x) +
          ((y (φ k)).1 : CylinderSupportedHolder σ M _).val.toCartesian x =
        stressOfWeakGradient 1 (h k) (L.linGrad (y (φ k))).toCartesian
          (L.linPress (y (φ k))).toCartesian x)
    (hSolWall_k : ∀ k θ z,
      cylinderWallVector (y (φ k)).2.2.1.onReal (y (φ k)).2.2.2.val.onReal
          (wallParam unitCylH θ z) =
        wallLoad 1 e (h k) θ z)
    {GLim : Cartesian → Cartesian →L[ℝ] Cartesian} {qLim : Cartesian → ℝ}
    (hG_tend : ∀ x ∈ cylinderClosure,
      Filter.Tendsto (fun k => (L.linGrad (y (φ k))).toCartesian x) Filter.atTop (nhds (GLim x)))
    (hq_tend : ∀ x ∈ cylinderClosure,
      Filter.Tendsto (fun k => (L.linPress (y (φ k))).toCartesian x) Filter.atTop (nhds (qLim x))) :
    ∀ ψ : Cartesian → Cartesian, IsTubeTest ψ →
      (∫ x in graphTube unitCylH,
        Lemma02Stress.frobeniusPairing
          (stressOfWeakGradient 1 h₀ GLim qLim x) (fderiv ℝ ψ x)) =
      ∫ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪wallLoad 1 e h₀ θ z, ψ (wallParam unitCylH θ z)⟫_ℝ := by
  have hTubeMeas : MeasurableSet (graphTube unitCylH) :=
    (isOpen_graphTube continuous_const).measurableSet
  have hSubCl : graphTube unitCylH ⊆ cylinderClosure := fun _ hx =>
    subset_cylinderClosure_of_mem_tube hx
  intro ψ hψ
  obtain ⟨N₀, hN₀⟩ := hψ.2
  let N : ℕ := Nat.ceil (max N₀ 0) + 1
  have hN₀N : N₀ < (N : ℝ) := by
    have h1 : max N₀ 0 ≤ (Nat.ceil (max N₀ 0) : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) = (Nat.ceil (max N₀ 0) : ℝ) + 1 := by norm_cast
    linarith [le_max_left N₀ 0]
  let S := Lemma02RampCancellation.rampSlab unitCylH (Set.Icc (-(N : ℝ)) N)
  have hSMeas : MeasurableSet S :=
    Lemma02RampCancellation.measurableSet_rampSlab continuous_const.measurable measurableSet_Icc
  have hS_sub : S ⊆ graphTube unitCylH := fun _ hx => hx.2
  have hS_cl : S ⊆ cylinderClosure := fun _ hx => hSubCl hx.2
  have hZeroOut : ∀ x : Cartesian, (N : ℝ) ≤ |x 2| → ψ x = 0 ∧ fderiv ℝ ψ x = 0 :=
    fun x hxN => by
      have hxNot : N₀ < |x 2| := hN₀N.trans_le hxN
      have hOpen : IsOpen {y : Cartesian | N₀ < |y 2|} :=
        isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj 2).continuous)
      have hEv : ψ =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hOpen.mem_nhds hxNot)
        fun y hy => hN₀ y (le_of_lt hy)
      exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; simp⟩
  have hZeroNotS : ∀ x, x ∉ S → x ∈ graphTube unitCylH → fderiv ℝ ψ x = 0 := fun x hxS hxT => by
    have hxN : (N : ℝ) ≤ |x 2| := by
      by_contra hLt
      push Not at hLt
      exact hxS ⟨abs_le.mp hLt.le, hxT⟩
    exact (hZeroOut x hxN).2
  have hBddS : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : Cartesian)) (r := 2 + (N : ℝ))).subset
      (fun x hx => ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    have h01 := cyl_coord_bounds (hS_cl hx)
    have h2 : |x 2| ≤ (N : ℝ) := abs_le.mpr hx.1
    exact (norm_cartesian_le_sum_abs h01.1 h01.2 h2).trans_eq (by ring)
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBddS.measure_lt_top⟩
  have hCompS : IsCompact (closure S) := hBddS.isCompact_closure
  have hPsiCont : Continuous ψ := hψ.1.continuous
  have hFderivCont : Continuous (fderiv ℝ ψ) := hψ.1.continuous_fderiv one_ne_zero
  obtain ⟨C_fd, hC_fd⟩ := hCompS.exists_bound_of_continuousOn hFderivCont.continuousOn
  have h0S : (0 : Cartesian) ∈ S := ⟨⟨by simp, by simp⟩, by
    change ‖(WithLp.toLp 2 ![(0 : ℝ), 0] : Transverse)‖ < unitCylH 0
    rw [unitCylH, show (WithLp.toLp 2 ![(0 : ℝ), 0] : Transverse) = 0 from by
      ext i; fin_cases i <;> rfl, norm_zero]
    exact zero_lt_one⟩
  have hCfd_nn : 0 ≤ C_fd := (norm_nonneg (fderiv ℝ ψ 0)).trans (hC_fd 0 (subset_closure h0S))
  have hIccBdd : Bornology.IsBounded (Set.Icc (-(N : ℝ)) N) := Metric.isBounded_Icc _ _
  have : IsFiniteMeasure (volume.restrict (Set.Icc (-(N : ℝ)) N)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hIccBdd.measure_lt_top⟩
  let K_wall : Set Cartesian := {x : Cartesian | x ∈ cylinderClosure ∧ |x 2| ≤ (N : ℝ)}
  have hKw_comp : IsCompact K_wall := by
    have hClosed : IsClosed K_wall :=
      isClosed_cylinderClosure.inter
        (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (2 : Fin 3)).continuous)
          continuous_const)
    refine (isCompact_closedBall (0 : Cartesian) (2 + (N : ℝ))).of_isClosed_subset hClosed
      (fun x hx => ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    have h01 := cyl_coord_bounds hx.1
    exact (norm_cartesian_le_sum_abs h01.1 h01.2 hx.2).trans_eq (by ring)
  obtain ⟨C_ψw, hC_ψw⟩ := hKw_comp.exists_bound_of_continuousOn hPsiCont.continuousOn
  have h0K : (0 : Cartesian) ∈ K_wall := ⟨by
    rw [mem_cylinderClosure_iff]
    change ‖(WithLp.toLp 2 ![(0 : ℝ), 0] : Transverse)‖ ≤ 1
    rw [show (WithLp.toLp 2 ![(0 : ℝ), 0] : Transverse) = 0 from by
      ext i; fin_cases i <;> rfl, norm_zero]
    exact zero_le_one, by simp⟩
  have hCψw_nn : 0 ≤ C_ψw := (norm_nonneg (ψ 0)).trans (hC_ψw 0 h0K)
  have hh_bd : ∀ k (x : Cartesian), |h k (x 2)| ≤ 2 := fun k x => by
    rw [abs_of_pos (by linarith [hLo k (x 2)])]; linarith [hUp k (x 2)]
  let F_L : ℕ → Cartesian → ℝ := fun k x =>
    Lemma02Stress.frobeniusPairing
      (stressOfWeakGradient 1 (h k) (L.linGrad (y (φ k))).toCartesian
        (L.linPress (y (φ k))).toCartesian x)
      (fderiv ℝ ψ x)
  let f_L : Cartesian → ℝ := fun x =>
    Lemma02Stress.frobeniusPairing (stressOfWeakGradient 1 h₀ GLim qLim x) (fderiv ℝ ψ x)
  have hLHS_k : ∀ k, (∫ x in graphTube unitCylH, F_L k x) = ∫ x in S, F_L k x := fun k => by
    rw [← integral_indicator hTubeMeas, ← integral_indicator hSMeas]
    congr 1; ext x
    by_cases hxS : x ∈ S
    · simp [Set.indicator_of_mem hxS, Set.indicator_of_mem (hS_sub hxS)]
    · by_cases hxT : x ∈ graphTube unitCylH
      · have hz := hZeroNotS x hxS hxT
        simp [F_L, Set.indicator_of_notMem hxS, Set.indicator_of_mem hxT, hz,
          Lemma02Stress.frobeniusPairing]
      · simp [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxT]
  have hLHS_lim : (∫ x in graphTube unitCylH, f_L x) = ∫ x in S, f_L x := by
    rw [← integral_indicator hTubeMeas, ← integral_indicator hSMeas]
    congr 1; ext x
    by_cases hxS : x ∈ S
    · simp [Set.indicator_of_mem hxS, Set.indicator_of_mem (hS_sub hxS)]
    · by_cases hxT : x ∈ graphTube unitCylH
      · have hz := hZeroNotS x hxS hxT
        simp [f_L, Set.indicator_of_notMem hxS, Set.indicator_of_mem hxT, hz,
          Lemma02Stress.frobeniusPairing]
      · simp [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxT]
  have hContInv_k : ∀ k, Continuous (inverseDifferential 1 (h k)) := fun k => by
    have hFunEq : inverseDifferential 1 (h k) = fun x =>
        (1 / h k (x 2)) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 0)
          (EuclideanSpace.single 0 (1 : ℝ)) +
        (-(deriv (h k) (x 2) / h k (x 2)) * x 0) • ContinuousLinearMap.smulRight
          (EuclideanSpace.proj 2) (EuclideanSpace.single 0 (1 : ℝ)) +
        (1 / h k (x 2)) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 1)
          (EuclideanSpace.single 1 (1 : ℝ)) +
        (-(deriv (h k) (x 2) / h k (x 2)) * x 1) • ContinuousLinearMap.smulRight
          (EuclideanSpace.proj 2) (EuclideanSpace.single 1 (1 : ℝ)) +
        ContinuousLinearMap.smulRight (EuclideanSpace.proj 2) (EuclideanSpace.single 2 (1 : ℝ)) :=
      funext (inverseDifferential_eq_sum (h k))
    rw [hFunEq]
    have hC1 : ContDiff ℝ 1 (h k) := (hw_c2 k).of_le (by norm_num)
    have hZ : Continuous (fun x : Cartesian => x 2) := (EuclideanSpace.proj 2).continuous
    have hX0 : Continuous (fun x : Cartesian => x 0) := (EuclideanSpace.proj 0).continuous
    have hX1 : Continuous (fun x : Cartesian => x 1) := (EuclideanSpace.proj 1).continuous
    have hhC : Continuous (fun x : Cartesian => h k (x 2)) := hC1.continuous.comp hZ
    have hdC : Continuous (fun x : Cartesian => deriv (h k) (x 2)) :=
      (hC1.continuous_deriv le_rfl).comp hZ
    have hhNe : ∀ x : Cartesian, h k (x 2) ≠ 0 := fun x => by linarith [hLo k (x 2)]
    refine (((((continuous_const.div hhC hhNe).smul continuous_const).add
      ((((hdC.div hhC hhNe).neg).mul hX0).smul continuous_const)).add
      ((continuous_const.div hhC hhNe).smul continuous_const)).add
      ((((hdC.div hhC hhNe).neg).mul hX1).smul continuous_const)).add continuous_const
  have hStressContOn : ∀ k, ContinuousOn
      (stressOfWeakGradient 1 (h k) (L.linGrad (y (φ k))).toCartesian
        (L.linPress (y (φ k))).toCartesian) S := fun k => by
    have hInv : ContinuousOn (inverseDifferential 1 (h k)) S := (hContInv_k k).continuousOn
    have hAdjC : Continuous (fun A : Cartesian →L[ℝ] Cartesian => ContinuousLinearMap.adjoint A) :=
      LinearIsometryEquiv.continuous ContinuousLinearMap.adjoint
    have hAdjOn : ContinuousOn (fun x => (inverseDifferential 1 (h k) x).adjoint) S :=
      hAdjC.comp_continuousOn hInv
    have hCompOn : ContinuousOn (fun x =>
        ((L.linGrad (y (φ k))).toCartesian x).comp (inverseDifferential 1 (h k) x)) S :=
      ((L.linGrad (y (φ k))).continuousOn_toCartesian.mono hS_cl).clm_comp hInv
    have hCS : Continuous (strain : (Cartesian →L[ℝ] Cartesian) → (Cartesian →L[ℝ] Cartesian)) :=
      (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.add hAdjC)
    have hStOn : ContinuousOn (fun x => stress 1 ((L.linPress (y (φ k))).toCartesian x)
        (((L.linGrad (y (φ k))).toCartesian x).comp (inverseDifferential 1 (h k) x))) S := by
      simp only [stress]
      exact ((((L.linPress (y (φ k))).continuousOn_toCartesian.mono hS_cl).neg).smul
        continuousOn_const).add ((hCS.comp_continuousOn hCompOn).const_smul (2 * 1 : ℝ))
    have hhOn : ContinuousOn (fun x : Cartesian => (h k (x 2) / 1) ^ 2) S :=
      ((((hw_c2 k).continuous.comp (EuclideanSpace.proj 2).continuous).div_const 1).pow 2).continuousOn
    exact hhOn.smul (hStOn.clm_comp hAdjOn)
  have hTendL : Filter.Tendsto (fun k => ∫ x in S, F_L k x) Filter.atTop (nhds (∫ x in S, f_L x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => 3 * (8 * C_op + 32 * C_op) * C_fd)
      (fun k => (continuous_frobeniusPairing.comp_continuousOn
        ((hStressContOn k).prodMk hFderivCont.continuousOn)).aestronglyMeasurable hSMeas)
      (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem hSMeas] with x hx
      rw [Real.norm_eq_abs]
      have hStBd := norm_stressOfWeakGradient_le (h k) (L.linGrad (y (φ k))).toCartesian
        (L.linPress (y (φ k))).toCartesian x (hh_bd k x) (hInv_bd k x (hS_cl hx))
        (hGrad_le (φ k) x (hS_cl hx)) (hPress_le (φ k) x (hS_cl hx)) hC_op hC_op
      have hFdBd := hC_fd x (subset_closure hx)
      refine (abs_frobeniusPairing_le _ _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hStBd (by norm_num)) hFdBd
        (norm_nonneg _) (by positivity)
    · filter_upwards [ae_restrict_mem hSMeas] with x hx
      have hSt := stressOfWeakGradient_tendsto (fun z => by linarith [hLo₀ z]) ht0 ht1 x
        (hG_tend x (hS_cl hx)) (hq_tend x (hS_cl hx))
      exact frobeniusPairing_tendsto_left hSt (fderiv ℝ ψ x)
  let F_R : ℕ → ℝ → ℝ := fun k z => ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ⟪wallLoad 1 e (h k) θ z, ψ (wallParam unitCylH θ z)⟫_ℝ
  let f_R : ℝ → ℝ := fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ⟪wallLoad 1 e h₀ θ z, ψ (wallParam unitCylH θ z)⟫_ℝ
  have hRHS_eq_k : ∀ k, (∫ x in S, F_L k x) = ∫ z in Set.Icc (-(N : ℝ)) N, F_R k z := fun k => by
    rw [← hLHS_k k]
    have hLHS_weak : (∫ x in graphTube unitCylH, F_L k x) =
        ∫ x in graphTube unitCylH, Lemma02Stress.frobeniusPairing
          (stress 1 ((L.linPress (y (φ k))).toCartesian x) ((L.linGrad (y (φ k))).toCartesian x) +
            ((y (φ k)).1 : CylinderSupportedHolder σ M _).val.toCartesian x)
          (fderiv ℝ ψ x) := by
      refine setIntegral_congr_fun hTubeMeas fun x hx => ?_
      exact congrArg (fun M => Lemma02Stress.frobeniusPairing M (fderiv ℝ ψ x))
        (hSolStress_k k x (hSubCl hx)).symm
    rw [hLHS_weak, L.weak_tubeTest (y (φ k)) ψ hψ]
    have hZ_eq : (fun z : ℝ => (2 * Real.pi) * ∫ θ : Real.Angle,
        ⟪cylinderWallVector (y (φ k)).2.2.1.onReal (y (φ k)).2.2.2.val.onReal
          (AppB.Lemma01PolarAverage.wallPoint unitCylH θ z),
          ψ (AppB.Lemma01PolarAverage.wallPoint unitCylH θ z)⟫_ℝ
          ∂AppB.Lemma01OrthogonalAction.angleHaar) = F_R k := funext fun z => by
      rw [← angleHaar_integral_eq_interval_local]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hWP : AppB.Lemma01PolarAverage.wallPoint unitCylH (θ : Real.Angle) z =
          wallParam unitCylH θ z := by
        ext i; fin_cases i <;> simp [AppB.Lemma01PolarAverage.wallPoint_eq, wallParam]
      rw [hWP, hSolWall_k k θ z]
    rw [hZ_eq, ← integral_indicator measurableSet_Icc]
    congr 1; ext z
    by_cases hz : z ∈ Set.Icc (-(N : ℝ)) N
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have hzN : (N : ℝ) ≤ |z| := by
        by_contra hLt; push Not at hLt; exact hz (abs_le.mp hLt.le)
      have hZero_z : ∀ θ : ℝ, ⟪wallLoad 1 e (h k) θ z, ψ (wallParam unitCylH θ z)⟫_ℝ = 0 := fun θ => by
        have h2 : (N : ℝ) ≤ |(wallParam unitCylH θ z) 2| := by simpa [wallParam] using hzN
        rw [(hZeroOut (wallParam unitCylH θ z) h2).1, inner_zero_right]
      simp [F_R, hZero_z]
  have hRHS_lim_eq : (∫ z : ℝ, f_R z) = ∫ z in Set.Icc (-(N : ℝ)) N, f_R z := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1; ext z
    by_cases hz : z ∈ Set.Icc (-(N : ℝ)) N
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have hzN : (N : ℝ) ≤ |z| := by
        by_contra hLt; push Not at hLt; exact hz (abs_le.mp hLt.le)
      have hZero_z : ∀ θ : ℝ, ⟪wallLoad 1 e h₀ θ z, ψ (wallParam unitCylH θ z)⟫_ℝ = 0 := fun θ => by
        have h2 : (N : ℝ) ≤ |(wallParam unitCylH θ z) 2| := by simpa [wallParam] using hzN
        rw [(hZeroOut (wallParam unitCylH θ z) h2).1, inner_zero_right]
      simp [f_R, hZero_z]
  have hWP_mem : ∀ θ z, z ∈ Set.Icc (-(N : ℝ)) N → wallParam unitCylH θ z ∈ K_wall :=
    fun θ z hz => by
      refine ⟨?_, ?_⟩
      · rw [mem_cylinderClosure_iff]
        have hTr : (WithLp.toLp 2 ![wallParam unitCylH θ z 0, wallParam unitCylH θ z 1] : Transverse) =
            WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
          ext i; fin_cases i <;> simp [wallParam, unitCylH]
        rw [hTr, ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [Real.cos_sq_add_sin_sq θ]
      · simpa [wallParam] using abs_le.mpr hz
  have hZ_cont_k : ∀ k, Continuous (F_R k) := fun k => by
    have hC1 : ContDiff ℝ 1 (h k) := (hw_c2 k).of_le (by norm_num)
    have hNF_c : Continuous (normalFactor (h k)) :=
      (continuous_const.add (hC1.continuous_deriv le_rfl |>.pow 2)).sqrt
    have hNF_ne : ∀ z, normalFactor (h k) z ≠ 0 := fun z => by
      unfold normalFactor; exact (Real.sqrt_pos.mpr (by linarith [sq_nonneg (deriv (h k) z)])).ne'
    have hh_ne : ∀ z, h k z ≠ 0 := fun z => by linarith [hLo k z]
    have hGC_c : Continuous (graphCurvature (h k)) := by
      unfold graphCurvature
      have hd2 : Continuous (deriv (deriv (h k))) :=
        ((hw_c2 k).continuous_iteratedDeriv 2 (by norm_num)).congr (fun z => by
          rw [iteratedDeriv_succ, iteratedDeriv_one])
      exact (continuous_const.div (hC1.continuous.mul hNF_c)
        (fun z => mul_ne_zero (hh_ne z) (hNF_ne z))).sub
        (hd2.div (hNF_c.pow 3) (fun z => pow_ne_zero 3 (hNF_ne z)))
    have hJoint : Continuous (fun p : ℝ × ℝ =>
        ⟪wallLoad 1 e (h k) p.2 p.1, ψ (wallParam unitCylH p.2 p.1)⟫_ℝ) := by
      have hWN : Continuous (fun p : ℝ × ℝ => wallNormal (h k) p.2 p.1) := by
        unfold wallNormal
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact (Real.continuous_cos.comp continuous_snd).div (hNF_c.comp continuous_fst)
            (fun p => hNF_ne p.1)
        · exact (Real.continuous_sin.comp continuous_snd).div (hNF_c.comp continuous_fst)
            (fun p => hNF_ne p.1)
        · exact ((hC1.continuous_deriv le_rfl).comp continuous_fst).neg.div
            (hNF_c.comp continuous_fst) (fun p => hNF_ne p.1)
      have hWL : Continuous (fun p : ℝ × ℝ => wallLoad 1 e (h k) p.2 p.1) := by
        unfold wallLoad
        exact (((hC1.continuous.comp continuous_fst).mul (hNF_c.comp continuous_fst)).div_const
          1).smul (((hGC_c.comp continuous_fst).neg.smul hWN).sub
          ((stretchStress 1 e).continuous.comp hWN))
      have hWP : Continuous (fun p : ℝ × ℝ => wallParam unitCylH p.2 p.1) := by
        unfold wallParam
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_const.mul (Real.continuous_cos.comp continuous_snd)
        · exact continuous_const.mul (Real.continuous_sin.comp continuous_snd)
        · exact continuous_fst
      exact hWL.inner (hPsiCont.comp hWP)
    have hPar := continuous_parametric_integral_of_continuous (μ := volume)
      (s := Set.Icc (0 : ℝ) (2 * Real.pi))
      (f := fun z θ => ⟪wallLoad 1 e (h k) θ z, ψ (wallParam unitCylH θ z)⟫_ℝ)
      hJoint isCompact_Icc
    have hEq : F_R k = fun z => ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
        ⟪wallLoad 1 e (h k) θ z, ψ (wallParam unitCylH θ z)⟫_ℝ := funext fun z => by
      dsimp [F_R]
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simpa only [hEq] using hPar
  have hWL_c : ∀ k z, Continuous (fun θ => ⟪wallLoad 1 e (h k) θ z, ψ (wallParam unitCylH θ z)⟫_ℝ) :=
    fun k z => by
      have hWN : Continuous (fun θ => wallNormal (h k) θ z) := by
        unfold wallNormal
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact Real.continuous_cos.div_const _
        · exact Real.continuous_sin.div_const _
        · exact continuous_const
      have hWL : Continuous (fun θ => wallLoad 1 e (h k) θ z) := by
        unfold wallLoad
        exact (continuous_const (y := h k z * normalFactor (h k) z / 1)).smul
          (((continuous_const (y := -graphCurvature (h k) z)).smul hWN).sub
            ((stretchStress 1 e).continuous.comp hWN))
      have hWP : Continuous (fun θ => wallParam unitCylH θ z) := by
        unfold wallParam
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_const.mul Real.continuous_cos
        · exact continuous_const.mul Real.continuous_sin
        · exact continuous_const
      exact hWL.inner (hPsiCont.comp hWP)
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (Metric.isBounded_Ioc _ _).measure_lt_top⟩
  have hTendZ : ∀ z ∈ Set.Icc (-(N : ℝ)) N,
      Filter.Tendsto (fun k => F_R k z) Filter.atTop (nhds (f_R z)) := fun z hz => by
    dsimp only [F_R, f_R]
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine tendsto_integral_of_dominated_convergence
      (fun _ => 200 * (1 + |e|) * C_ψw)
      (fun k => (hWL_c k z).aestronglyMeasurable.restrict)
      (integrable_const _)
      (fun k => Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs]
        have hWL_bd := (wallLoad_tendsto_and_bound hLo hUp hD1 hD2 hLo₀ ht0 ht1 ht2 e θ z).2 k
        have hPsi_bd := hC_ψw (wallParam unitCylH θ z) (hWP_mem θ z hz)
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hWL_bd hPsi_bd (norm_nonneg _)
          (by positivity)))
      (Filter.Eventually.of_forall fun θ => by
        have hWL_t := (wallLoad_tendsto_and_bound hLo hUp hD1 hD2 hLo₀ ht0 ht1 ht2 e θ z).1
        exact (hWL_t.inner tendsto_const_nhds))
  have hTendR : Filter.Tendsto (fun k => ∫ z in Set.Icc (-(N : ℝ)) N, F_R k z) Filter.atTop
      (nhds (∫ z in Set.Icc (-(N : ℝ)) N, f_R z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (2 * Real.pi) * (200 * (1 + |e|) * C_ψw))
      (fun k => (hZ_cont_k k).aestronglyMeasurable.restrict)
      (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      rw [Real.norm_eq_abs]
      have hInt := @intervalIntegral.abs_integral_le_integral_abs
        (fun θ => ⟪wallLoad 1 e (h k) θ z, ψ (wallParam unitCylH θ z)⟫_ℝ)
        0 (2 * Real.pi) volume Real.two_pi_pos.le
      have hLe : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          |⟪wallLoad 1 e (h k) θ z, ψ (wallParam unitCylH θ z)⟫_ℝ|) ≤
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), 200 * (1 + |e|) * C_ψw := by
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
          ((hWL_c k z).abs.intervalIntegrable _ _) intervalIntegrable_const fun θ _ => ?_
        have hWL_bd := (wallLoad_tendsto_and_bound hLo hUp hD1 hD2 hLo₀ ht0 ht1 ht2 e θ z).2 k
        have hPsi_bd := hC_ψw (wallParam unitCylH θ z) (hWP_mem θ z hz)
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hWL_bd hPsi_bd (norm_nonneg _)
          (by positivity))
      refine hInt.trans (hLe.trans_eq ?_)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      exact hTendZ z hz
  have hLimEq : (∫ x in S, f_L x) = ∫ z in Set.Icc (-(N : ℝ)) N, f_R z :=
    tendsto_nhds_unique (by simpa only [hRHS_eq_k] using hTendL) hTendR
  rw [hLHS_lim, hRHS_lim_eq]
  exact hLimEq

private lemma cylinder_limit_weakGradient_and_traction {σ M : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ)
    {w : ℕ → WindowPerturbation σ M} {w₀ : WindowPerturbation σ M}
    (hwBall : ∀ n, w n ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (commRadiusConst L.C) M))
    (hw₀Ball : w₀ ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (commRadiusConst L.C) M))
    (hw_tend0 : ∀ z : ℝ, Filter.Tendsto (fun n => (w n).onReal z) Filter.atTop (nhds (w₀.onReal z)))
    (hw_tend1 : ∀ z : ℝ, Filter.Tendsto (fun n => deriv (w n).onReal z) Filter.atTop (nhds (deriv w₀.onReal z)))
    (hw_tend2 : ∀ z : ℝ, Filter.Tendsto (fun n => deriv (deriv (w n).onReal) z) Filter.atTop
      (nhds (deriv (deriv w₀.onReal) z)))
    {φ : ℕ → ℕ} (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop)
    {vLim : Cartesian → Cartesian} {GLim : Cartesian → Cartesian →L[ℝ] Cartesian} {qLim : Cartesian → ℝ}
    (hv_tend : ∀ x ∈ cylinderClosure,
      Filter.Tendsto (fun k => L.linVel ((solOp hσ₀.le hσ₁.le (by linarith) L (backgroundStrain 1 T)
        (w (φ k))).toProd) x) Filter.atTop (nhds (vLim x)))
    (hG_tend : ∀ x ∈ cylinderClosure,
      Filter.Tendsto (fun k => (L.linGrad ((solOp hσ₀.le hσ₁.le (by linarith) L (backgroundStrain 1 T)
        (w (φ k))).toProd)).toCartesian x) Filter.atTop (nhds (GLim x)))
    (hq_tend : ∀ x ∈ cylinderClosure,
      Filter.Tendsto (fun k => (L.linPress ((solOp hσ₀.le hσ₁.le (by linarith) L (backgroundStrain 1 T)
        (w (φ k))).toProd)).toCartesian x) Filter.atTop (nhds (qLim x))) :
    AppA.Lemma03LocalMollify.WeakDerivative volume (graphTube unitCylH) vLim GLim ∧
      ∀ ψ : Cartesian → Cartesian, IsTubeTest ψ →
        (∫ x in graphTube unitCylH,
          Lemma02Stress.frobeniusPairing
            (stressOfWeakGradient 1 (fun z => 1 + w₀.onReal z) GLim qLim x) (fderiv ℝ ψ x)) =
        ∫ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ⟪wallLoad 1 (backgroundStrain 1 T) (fun z => 1 + w₀.onReal z) θ z,
            ψ (wallParam unitCylH θ z)⟫_ℝ := by
  let e : ℝ := backgroundStrain 1 T
  let y : ℕ → Prop01O2DataSpace σ M := fun n =>
    (solOp hσ₀.le hσ₁.le (by linarith) L e (w n)).toProd
  let h : ℕ → ℝ → ℝ := fun k z => 1 + (w (φ k)).onReal z
  let h₀ : ℝ → ℝ := fun z => 1 + w₀.onReal z
  have hy_bd : ∀ n, ‖y n‖ ≤ 200 * (1 + |T|) := fun n =>
    norm_solOp_le_of_ball hσ₀.le hσ₁.le hM L T (hwBall n)
  obtain ⟨hC_op, hGrad_le, hPress_le, hVel_le⟩ :=
    cylinder_limit_data_bounds hM L (by positivity : (0 : ℝ) ≤ 200 * (1 + |T|)) hy_bd
  have hwSmall : ∀ n, ‖w n‖ ≤ 1 / 56 := fun n => by
    have hwLt : ‖w n‖ < perturbationRadius (commRadiusConst L.C) M := by
      simpa only [Metric.mem_ball, dist_zero_right] using hwBall n
    exact hwLt.le.trans (perturbationRadius_commRadiusConst_lt_small hM).le
  have hw₀Small : ‖w₀‖ ≤ 1 / 56 := by
    have hwLt : ‖w₀‖ < perturbationRadius (commRadiusConst L.C) M := by
      simpa only [Metric.mem_ball, dist_zero_right] using hw₀Ball
    exact hwLt.le.trans (perturbationRadius_commRadiusConst_lt_small hM).le
  have hw_c2 : ∀ k, ContDiff ℝ 2 (h k) := fun k => contDiff_const.add (w (φ k)).val.contDiff
  have hLo : ∀ k z, (55 / 56 : ℝ) ≤ h k z := fun k z => by
    have h0 := abs_le.mp (((w (φ k)).val.abs_apply_le z).trans (hwSmall (φ k)))
    change -(1 / 56) ≤ (w (φ k)).onReal z ∧ (w (φ k)).onReal z ≤ 1 / 56 at h0
    dsimp [h]; linarith
  have hUp : ∀ k z, h k z ≤ 57 / 56 := fun k z => by
    have h0 := abs_le.mp (((w (φ k)).val.abs_apply_le z).trans (hwSmall (φ k)))
    change -(1 / 56) ≤ (w (φ k)).onReal z ∧ (w (φ k)).onReal z ≤ 1 / 56 at h0
    dsimp [h]; linarith
  have hDeriv_k : ∀ k z, deriv (h k) z = deriv (w (φ k)).onReal z := fun k z =>
    (((w (φ k)).val.contDiff.differentiable (by norm_num) z).hasDerivAt.const_add 1).deriv
  have hDeriv2_k : ∀ k z, deriv (deriv (h k)) z = deriv (deriv (w (φ k)).onReal) z := fun k z => by
    rw [show deriv (h k) = deriv (w (φ k)).onReal from funext (hDeriv_k k)]
  have hDeriv_0 : ∀ z, deriv h₀ z = deriv w₀.onReal z := fun z =>
    ((w₀.val.contDiff.differentiable (by norm_num) z).hasDerivAt.const_add 1).deriv
  have hDeriv2_0 : ∀ z, deriv (deriv h₀) z = deriv (deriv w₀.onReal) z := fun z => by
    rw [show deriv h₀ = deriv w₀.onReal from funext hDeriv_0]
  have hD1 : ∀ k z, |deriv (h k) z| ≤ 1 / 56 := fun k z => by
    rw [hDeriv_k, ← iteratedDeriv_one]
    exact ((w (φ k)).val.abs_iteratedDeriv_le (j := 1) (by norm_num) z).trans (hwSmall (φ k))
  have hD2 : ∀ k z, |deriv (deriv (h k)) z| ≤ 1 / 56 := fun k z => by
    rw [hDeriv2_k, show deriv (deriv (w (φ k)).onReal) z = iteratedDeriv 2 (w (φ k)).onReal z by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact ((w (φ k)).val.abs_iteratedDeriv_le (j := 2) (by norm_num) z).trans (hwSmall (φ k))
  have hLo₀ : ∀ z, (55 / 56 : ℝ) ≤ h₀ z := fun z => by
    have h0 := abs_le.mp ((w₀.val.abs_apply_le z).trans hw₀Small)
    change -(1 / 56) ≤ w₀.onReal z ∧ w₀.onReal z ≤ 1 / 56 at h0
    dsimp [h₀]; linarith
  have ht0 : ∀ z, Filter.Tendsto (fun k => h k z) Filter.atTop (nhds (h₀ z)) := fun z =>
    ((hw_tend0 z).comp hφ).const_add 1
  have ht1 : ∀ z, Filter.Tendsto (fun k => deriv (h k) z) Filter.atTop (nhds (deriv h₀ z)) := fun z => by
    simp_rw [hDeriv_k, hDeriv_0]
    exact (hw_tend1 z).comp hφ
  have ht2 : ∀ z, Filter.Tendsto (fun k => deriv (deriv (h k)) z) Filter.atTop
      (nhds (deriv (deriv h₀) z)) := fun z => by
    simp_rw [hDeriv2_k, hDeriv2_0]
    exact (hw_tend2 z).comp hφ
  have hInv_bd : ∀ k x, x ∈ cylinderClosure → ‖inverseDifferential 1 (h k) x‖ ≤ 2 :=
    fun k x hx => by
      obtain ⟨hB, _⟩ := norm_invDiff_sub_id_bounds hσ₀.le hσ₁.le (w (φ k)) (hwSmall (φ k))
      have hEq : inverseDifferential 1 (h k) x =
          ContinuousLinearMap.id ℝ Cartesian +
            (inverseDifferential 1 (h k) x - ContinuousLinearMap.id ℝ Cartesian) :=
        (add_sub_cancel _ _).symm
      rw [hEq]
      refine (norm_add_le _ _).trans ?_
      linarith [ContinuousLinearMap.norm_id_le (E := Cartesian) (𝕜 := ℝ), hB x hx, hwSmall (φ k)]
  have hData : ∀ k,
      (∀ x ∈ cylinderClosure,
        stress 1 ((L.linPress (y (φ k))).toCartesian x) ((L.linGrad (y (φ k))).toCartesian x) +
            ((y (φ k)).1 : CylinderSupportedHolder σ M _).val.toCartesian x =
          stressOfWeakGradient 1 (h k) (L.linGrad (y (φ k))).toCartesian
            (L.linPress (y (φ k))).toCartesian x) ∧
      (∀ θ z,
        cylinderWallVector (y (φ k)).2.2.1.onReal (y (φ k)).2.2.2.val.onReal
            (wallParam unitCylH θ z) =
          wallLoad 1 e (h k) θ z) := fun k => by
    have hwBall_rOp : w (φ k) ∈ Metric.ball (0 : WindowPerturbation σ M)
        (perturbationRadius (rOpConst L.C) M) :=
      Metric.ball_subset_ball (perturbationRadius_commRadiusConst_le_rOp L.C (by linarith))
        (hwBall (φ k))
    obtain ⟨_, hSolStress, hSolWall, _⟩ := solOp_realization_data hσ₀.le hσ₁.le hM L T hwBall_rOp
    exact ⟨hSolStress, hSolWall⟩
  refine ⟨cylinder_limit_weakGradient_of_bounds L hC_op hGrad_le hVel_le hv_tend hG_tend,
    cylinder_limit_weakTraction_of_bounds L e hC_op hGrad_le hPress_le hw_c2 hLo hUp hD1 hD2
      hLo₀ ht0 ht1 ht2 hInv_bd (fun k => (hData k).1) (fun k => (hData k).2) hG_tend hq_tend⟩

private lemma inverseDifferential_inv_eq_differential {h : ℝ → ℝ}
    (hc : ContDiff ℝ 1 h) (hPos : ∀ z, 0 < h z) (y : Cartesian) :
    let h_inv : ℝ → ℝ := fun z => 1 / h z
    differential 1 h_inv y =
      inverseDifferential 1 h (graphChart one_pos hc.continuous hPos |>.symm y) := by
  intro h_inv
  let Θ := graphChart one_pos hc.continuous hPos
  have hInv : ∀ y : Cartesian, Θ.symm y = radialMap h_inv y := fun y => by
    ext i; fin_cases i <;> simp [Θ, graphChart, radialMap, h_inv]
  have hDerivInv : ∀ z, deriv h_inv z = -(deriv h z) / h z ^ 2 := fun z => by
    have hEqInv : h_inv = h⁻¹ := funext fun _ => one_div _
    rw [hEqInv]
    exact ((hc.differentiable one_ne_zero z).hasDerivAt.inv (hPos z).ne').deriv
  ext v i
  fin_cases i
  · change (1 / h (y 2) / 1) * v 0 + (deriv h_inv (y 2) / 1) * y 0 * v 2 =
      (1 / h ((Θ.symm y) 2)) * v 0 + (-(deriv h ((Θ.symm y) 2) / h ((Θ.symm y) 2)) * (Θ.symm y) 0) * v 2
    have hy0 : (Θ.symm y) 0 = y 0 / h (y 2) := by simp [hInv, radialMap, h_inv]; ring
    have hy2 : (Θ.symm y) 2 = y 2 := rfl
    rw [hy0, hy2, hDerivInv (y 2)]
    field_simp [(hPos (y 2)).ne']
  · change (1 / h (y 2) / 1) * v 1 + (deriv h_inv (y 2) / 1) * y 1 * v 2 =
      (1 / h ((Θ.symm y) 2)) * v 1 + (-(deriv h ((Θ.symm y) 2) / h ((Θ.symm y) 2)) * (Θ.symm y) 1) * v 2
    have hy1 : (Θ.symm y) 1 = y 1 / h (y 2) := by simp [hInv, radialMap, h_inv]; ring
    have hy2 : (Θ.symm y) 2 = y 2 := rfl
    rw [hy1, hy2, hDerivInv (y 2)]
    field_simp [(hPos (y 2)).ne']
  · simp [differential, inverseDifferential]

private lemma capillary_weakGradient_of_cylinder
    {h₀ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 h₀) (hPos : ∀ z, 0 < h₀ z)
    (hRad : ∀ z, (9 / 10 : ℝ) ≤ h₀ z ∧ h₀ z ≤ 11 / 10)
    (e : ℝ) {vLim : Cartesian → Cartesian} {GLim : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hv_cont : ContinuousOn vLim cylinderClosure) (hG_cont : ContinuousOn GLim cylinderClosure)
    (hv_weak : AppA.Lemma03LocalMollify.WeakDerivative volume (graphTube unitCylH) vLim GLim) :
    let Θ := graphChart one_pos hc2.continuous hPos
    let uLim : Cartesian → Cartesian := fun y => stretchingVelocity e y + vLim (Θ.symm y)
    let ALim : Cartesian → Cartesian →L[ℝ] Cartesian := fun y =>
      stretchingGradient e + (GLim (Θ.symm y)).comp (inverseDifferential 1 h₀ (Θ.symm y))
    AppA.Lemma03LocalMollify.WeakDerivative volume (graphTube h₀) uLim ALim := by
  dsimp only
  let Θ := graphChart one_pos hc2.continuous hPos
  let u_dist : Cartesian → Cartesian := fun y => vLim (Θ.symm y)
  let A_dist : Cartesian → Cartesian →L[ℝ] Cartesian := fun y =>
    (GLim (Θ.symm y)).comp (inverseDifferential 1 h₀ (Θ.symm y))
  have hStretchWeak : AppA.Lemma03LocalMollify.WeakDerivative volume (graphTube h₀)
      (stretchingVelocity e) (fun _ => stretchingGradient e) := by
    have hFunEq : stretchingVelocity e = fun y => stretchingGradient e y := funext fun y => by
      ext i; fin_cases i <;> simp [stretchingVelocity, stretchingGradient_apply, stretchingRate]
    have hFderivEq : fderiv ℝ (stretchingVelocity e) = fun _ => stretchingGradient e := funext fun y => by
      rw [hFunEq]; exact (stretchingGradient e).hasFDerivAt.fderiv
    rw [← hFderivEq]
    refine AppA.Lemma03WeakClosure.weakDerivative_fderiv ?_
    rw [hFunEq]
    exact (stretchingGradient e).contDiff
  have hDistWeak : AppA.Lemma03LocalMollify.WeakDerivative volume (graphTube h₀) u_dist A_dist := by
    let h_inv : ℝ → ℝ := fun z => 1 / h₀ z
    have hc2_inv : ContDiff ℝ 2 h_inv :=
      contDiff_const.div hc2 (fun z => (hPos z).ne')
    have hPos_inv : ∀ z, 0 < h_inv z := fun z => one_div_pos.mpr (hPos z)
    let Θ_inv := graphChart one_pos hc2_inv.continuous hPos_inv
    have hΘ_eq : ∀ y : Cartesian, Θ_inv y = Θ.symm y := fun y => by
      ext i; fin_cases i <;> simp [Θ_inv, Θ, graphChart, radialMap, h_inv]
    intro dir ψ hψ hψc hψSupp
    obtain ⟨R, hR⟩ := hψc.isCompact.exists_bound_of_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.continuousOn)
    let N : ℝ := max R 0 + 1
    let U := Lemma02RampCancellation.rampSlab unitCylH (Set.Ioo (-N) N)
    let Ω := Lemma02RampCancellation.rampSlab h₀ (Set.Ioo (-N) N)
    have hOpenU : IsOpen U :=
      IsOpen.inter (isOpen_Ioo.preimage (EuclideanSpace.proj 2).continuous)
        (isOpen_graphTube continuous_const)
    have hOpenΩ : IsOpen Ω :=
      IsOpen.inter (isOpen_Ioo.preimage (EuclideanSpace.proj 2).continuous)
        (isOpen_graphTube hc2.continuous)
    have hU_sub : U ⊆ graphTube unitCylH := fun _ hx => hx.2
    have hΩ_sub : Ω ⊆ graphTube h₀ := fun _ hx => hx.2
    have hPreEq : Θ_inv ⁻¹' U = Ω := by
      ext y
      simp only [Set.mem_preimage, U, Ω, Lemma02RampCancellation.rampSlab]
      have h2 : (Θ_inv y) 2 = y 2 := rfl
      have hTube : Θ_inv y ∈ graphTube unitCylH ↔ y ∈ graphTube h₀ := by
        rw [hΘ_eq]
        exact (graphChart_image_cylinder one_pos hc2.continuous hPos).symm ▸
          ⟨fun hy => ⟨Θ.symm y, hy, Θ.apply_symm_apply y⟩,
           fun ⟨x, hx, hEq⟩ => Θ.injective (hEq.trans (Θ.apply_symm_apply y).symm) ▸ hx⟩
      exact and_congr (by rw [h2]) hTube
    have hWeakU : AppA.Lemma03LocalMollify.WeakDerivative volume U vLim GLim :=
      Lemma06PatchTransfer.weakDerivative_mono hU_sub hOpenU.measurableSet
        (isOpen_graphTube continuous_const).measurableSet hv_weak
    have hU_subIcc : U ⊆ Lemma02RampCancellation.rampSlab unitCylH (Set.Icc (-N) N) :=
      fun _ hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2⟩
    have hv_cl : ContinuousOn vLim (closure (graphTube unitCylH)) := by
      have hSubCl : closure (graphTube unitCylH) ⊆ cylinderClosure :=
        isClosed_cylinderClosure.closure_subset_iff.mpr fun _ hx =>
          subset_cylinderClosure_of_mem_tube hx
      exact hv_cont.mono hSubCl
    have hG_cl : ContinuousOn GLim (closure (graphTube unitCylH)) := by
      have hSubCl : closure (graphTube unitCylH) ⊆ cylinderClosure :=
        isClosed_cylinderClosure.closure_subset_iff.mpr fun _ hx =>
          subset_cylinderClosure_of_mem_tube hx
      exact hG_cont.mono hSubCl
    have hUnitRad : ∀ z, (9 / 10 : ℝ) ≤ unitCylH z ∧ unitCylH z ≤ 11 / 10 := fun _ => by
      norm_num [unitCylH]
    have hv_L2 : MemLp vLim 2 (volume.restrict U) :=
      (memLp_of_continuousOn_rampSlab continuous_const hUnitRad hv_cl (-N) N).mono_measure
        (Measure.restrict_mono_set volume hU_subIcc)
    have hG_L2 : MemLp GLim 2 (volume.restrict U) :=
      (memLp_of_continuousOn_rampSlab continuous_const hUnitRad hG_cl (-N) N).mono_measure
        (Measure.restrict_mono_set volume hU_subIcc)
    have hPull := Prop01GraphWeakPullback.weakDerivative_graphPullback one_pos hc2_inv hPos_inv
      hOpenU hWeakU hv_L2 hG_L2
    change AppA.Lemma03LocalMollify.WeakDerivative volume (Θ_inv ⁻¹' U) (vLim ∘ Θ_inv)
      (Prop01GraphWeakPullback.pulledWeakDerivative one_pos hc2_inv.continuous hPos_inv GLim) at hPull
    rw [hPreEq] at hPull
    have hPull_eq : ∀ y, Prop01GraphWeakPullback.pulledWeakDerivative one_pos hc2_inv.continuous
        hPos_inv GLim y = A_dist y := fun y => by
      dsimp only [Prop01GraphWeakPullback.pulledWeakDerivative, A_dist]
      rw [hΘ_eq, inverseDifferential_inv_eq_differential (hc2.of_le (by norm_num)) hPos y]
    have hψΩ : tsupport ψ ⊆ Ω := fun y hy => by
      have hBd := hR y hy
      rw [Real.norm_eq_abs] at hBd
      change |y 2| ≤ R at hBd
      have hN : |y 2| < N := hBd.trans_lt (by linarith [le_max_left R 0])
      exact ⟨abs_lt.mp hN, hψSupp hy⟩
    have hEqΩ := hPull dir ψ hψ hψc hψΩ
    have hLHS : (∫ y in Ω, fderiv ℝ ψ y dir • (vLim ∘ Θ_inv) y) =
        ∫ y in Ω, fderiv ℝ ψ y dir • u_dist y :=
      setIntegral_congr_fun hOpenΩ.measurableSet fun y _ => by
        dsimp only [Function.comp_apply, u_dist]; rw [hΘ_eq]
    have hRHS : (∫ y in Ω, ψ y • Prop01GraphWeakPullback.pulledWeakDerivative
          one_pos hc2_inv.continuous hPos_inv GLim y dir) =
        ∫ y in Ω, ψ y • A_dist y dir :=
      setIntegral_congr_fun hOpenΩ.measurableSet fun y _ => by rw [hPull_eq]
    rw [hLHS, hRHS] at hEqΩ
    have hTubeMeas : MeasurableSet (graphTube h₀) := (isOpen_graphTube hc2.continuous).measurableSet
    have hZero : ∀ y, y ∉ Ω → y ∈ graphTube h₀ → ψ y = 0 ∧ fderiv ℝ ψ y = 0 := fun y hyΩ hyT => by
      have hyNot : y ∉ tsupport ψ := fun ht => hyΩ (hψΩ ht)
      have hEv : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyNot
      exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; simp⟩
    have hL_eq : (∫ y in graphTube h₀, fderiv ℝ ψ y dir • u_dist y) =
        ∫ y in Ω, fderiv ℝ ψ y dir • u_dist y := by
      rw [← integral_indicator hTubeMeas, ← integral_indicator hOpenΩ.measurableSet]
      congr 1; ext y
      by_cases hyΩ : y ∈ Ω
      · simp [Set.indicator_of_mem hyΩ, Set.indicator_of_mem (hΩ_sub hyΩ)]
      · by_cases hyT : y ∈ graphTube h₀
        · simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_mem hyT, (hZero y hyΩ hyT).2]
        · simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_notMem hyT]
    have hR_eq : (∫ y in graphTube h₀, ψ y • A_dist y dir) =
        ∫ y in Ω, ψ y • A_dist y dir := by
      rw [← integral_indicator hTubeMeas, ← integral_indicator hOpenΩ.measurableSet]
      congr 1; ext y
      by_cases hyΩ : y ∈ Ω
      · simp [Set.indicator_of_mem hyΩ, Set.indicator_of_mem (hΩ_sub hyΩ)]
      · by_cases hyT : y ∈ graphTube h₀
        · simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_mem hyT, (hZero y hyΩ hyT).1]
        · simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_notMem hyT]
    rw [hL_eq, hR_eq]
    exact hEqΩ
  intro dir ψ hψ hψc hψSupp
  obtain ⟨R, hR⟩ := hψc.isCompact.exists_bound_of_continuousOn
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.continuousOn)
  let N : ℝ := max R 0 + 1
  let Ω := Lemma02RampCancellation.rampSlab h₀ (Set.Icc (-N) N)
  have hΩMeas : MeasurableSet Ω :=
    Lemma02RampCancellation.measurableSet_rampSlab hc2.continuous.measurable measurableSet_Icc
  have hTubeMeas : MeasurableSet (graphTube h₀) := (isOpen_graphTube hc2.continuous).measurableSet
  have hψΩ : tsupport ψ ⊆ Ω := fun y hy => by
    have hBd := hR y hy
    rw [Real.norm_eq_abs] at hBd
    change |y 2| ≤ R at hBd
    exact ⟨abs_le.mp (hBd.trans (by linarith [le_max_left R 0])), hψSupp hy⟩
  have hZero : ∀ y, y ∉ Ω → y ∈ graphTube h₀ → ψ y = 0 ∧ fderiv ℝ ψ y = 0 := fun y hyΩ hyT => by
    have hyNot : y ∉ tsupport ψ := fun ht => hyΩ (hψΩ ht)
    have hEv : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyNot
    exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; simp⟩
  have hΩ_sub : Ω ⊆ graphTube h₀ := fun _ hx => hx.2
  have hS_cont : ContinuousOn (stretchingVelocity e) (closure (graphTube h₀)) :=
    (stretchingGradient e).continuous.continuousOn.congr (fun y _ => by
      ext i; fin_cases i <;> simp [stretchingVelocity, stretchingGradient_apply, stretchingRate])
  have hΘ_cl : Set.MapsTo Θ.symm (closure (graphTube h₀)) cylinderClosure := fun y hy => by
    have hSub : closure (graphTube h₀) ⊆ Θ.symm ⁻¹' closure (graphTube unitCylH) := by
      have hPre : Θ.symm ⁻¹' graphTube unitCylH = graphTube h₀ := by
        have hImg := graphChart_image_cylinder one_pos hc2.continuous hPos
        ext z
        rw [← hImg]
        exact ⟨fun hz => ⟨Θ.symm z, hz, Θ.apply_symm_apply z⟩,
          fun ⟨x, hx, hEq⟩ => by
            have hzx : x = Θ.symm z := Θ.injective (hEq.trans (Θ.apply_symm_apply z).symm)
            change Θ.symm z ∈ graphTube unitCylH
            rwa [← hzx]⟩
      rw [← hPre]
      exact Θ.symm.continuous.closure_preimage_subset _
    have hClCyl : closure (graphTube unitCylH) ⊆ cylinderClosure :=
      isClosed_cylinderClosure.closure_subset_iff.mpr fun _ hx =>
        subset_cylinderClosure_of_mem_tube hx
    exact hClCyl (hSub hy)
  have hu_dist_cont : ContinuousOn u_dist (closure (graphTube h₀)) :=
    hv_cont.comp Θ.symm.continuous.continuousOn hΘ_cl
  have hInv_cont : Continuous (inverseDifferential 1 h₀) := by
    have hFunEq : inverseDifferential 1 h₀ = fun x =>
        (1 / h₀ (x 2)) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 0)
          (EuclideanSpace.single 0 (1 : ℝ)) +
        (-(deriv h₀ (x 2) / h₀ (x 2)) * x 0) • ContinuousLinearMap.smulRight
          (EuclideanSpace.proj 2) (EuclideanSpace.single 0 (1 : ℝ)) +
        (1 / h₀ (x 2)) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 1)
          (EuclideanSpace.single 1 (1 : ℝ)) +
        (-(deriv h₀ (x 2) / h₀ (x 2)) * x 1) • ContinuousLinearMap.smulRight
          (EuclideanSpace.proj 2) (EuclideanSpace.single 1 (1 : ℝ)) +
        ContinuousLinearMap.smulRight (EuclideanSpace.proj 2) (EuclideanSpace.single 2 (1 : ℝ)) :=
      funext (inverseDifferential_eq_sum h₀)
    rw [hFunEq]
    have hZ : Continuous (fun x : Cartesian => x 2) := (EuclideanSpace.proj 2).continuous
    have hX0 : Continuous (fun x : Cartesian => x 0) := (EuclideanSpace.proj 0).continuous
    have hX1 : Continuous (fun x : Cartesian => x 1) := (EuclideanSpace.proj 1).continuous
    have hhC : Continuous (fun x : Cartesian => h₀ (x 2)) := hc2.continuous.comp hZ
    have hdC : Continuous (fun x : Cartesian => deriv h₀ (x 2)) :=
      ((hc2.of_le (by norm_num)).continuous_deriv le_rfl).comp hZ
    have hhNe : ∀ x : Cartesian, h₀ (x 2) ≠ 0 := fun x => (hPos (x 2)).ne'
    refine (((((continuous_const.div hhC hhNe).smul continuous_const).add
      ((((hdC.div hhC hhNe).neg).mul hX0).smul continuous_const)).add
      ((continuous_const.div hhC hhNe).smul continuous_const)).add
      ((((hdC.div hhC hhNe).neg).mul hX1).smul continuous_const)).add continuous_const
  have hA_dist_cont : ContinuousOn A_dist (closure (graphTube h₀)) :=
    (hG_cont.comp Θ.symm.continuous.continuousOn hΘ_cl).clm_comp
      (hInv_cont.continuousOn.comp Θ.symm.continuous.continuousOn fun _ _ => Set.mem_univ _)
  have hS_L2 : MemLp (stretchingVelocity e) 2 (volume.restrict Ω) :=
    memLp_of_continuousOn_rampSlab hc2.continuous hRad hS_cont (-N) N
  have hu_L2 : MemLp u_dist 2 (volume.restrict Ω) :=
    memLp_of_continuousOn_rampSlab hc2.continuous hRad hu_dist_cont (-N) N
  have hSG_L2 : MemLp (fun _ : Cartesian => stretchingGradient e dir) 2 (volume.restrict Ω) :=
    memLp_of_continuousOn_rampSlab hc2.continuous hRad continuousOn_const (-N) N
  have hA_L2 : MemLp (fun y => A_dist y dir) 2 (volume.restrict Ω) :=
    memLp_of_continuousOn_rampSlab hc2.continuous hRad
      (hA_dist_cont.clm_apply continuousOn_const) (-N) N
  have hPsi_L2 : MemLp ψ 2 (volume.restrict Ω) :=
    memLp_of_continuousOn_rampSlab hc2.continuous hRad hψ.continuous.continuousOn (-N) N
  have hDer_L2 : MemLp (fun y => fderiv ℝ ψ y dir) 2 (volume.restrict Ω) :=
    memLp_of_continuousOn_rampSlab hc2.continuous hRad
      ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn (-N) N
  have hRestr_L : ∀ {f : Cartesian → Cartesian},
      (∫ y in graphTube h₀, fderiv ℝ ψ y dir • f y) = ∫ y in Ω, fderiv ℝ ψ y dir • f y :=
    fun {f} => by
      rw [← integral_indicator hTubeMeas, ← integral_indicator hΩMeas]
      congr 1; ext y
      by_cases hyΩ : y ∈ Ω
      · simp [Set.indicator_of_mem hyΩ, Set.indicator_of_mem (hΩ_sub hyΩ)]
      · by_cases hyT : y ∈ graphTube h₀
        · simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_mem hyT, (hZero y hyΩ hyT).2]
        · simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_notMem hyT]
  have hRestr_R : ∀ {g : Cartesian → Cartesian →L[ℝ] Cartesian},
      (∫ y in graphTube h₀, ψ y • g y dir) = ∫ y in Ω, ψ y • g y dir :=
    fun {g} => by
      rw [← integral_indicator hTubeMeas, ← integral_indicator hΩMeas]
      congr 1; ext y
      by_cases hyΩ : y ∈ Ω
      · simp [Set.indicator_of_mem hyΩ, Set.indicator_of_mem (hΩ_sub hyΩ)]
      · by_cases hyT : y ∈ graphTube h₀
        · simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_mem hyT, (hZero y hyΩ hyT).1]
        · simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_notMem hyT]
  have hInt1L : IntegrableOn (fun y => fderiv ℝ ψ y dir • stretchingVelocity e y) Ω :=
    memLp_one_iff_integrable.mp (hS_L2.smul hDer_L2)
  have hInt2L : IntegrableOn (fun y => fderiv ℝ ψ y dir • u_dist y) Ω :=
    memLp_one_iff_integrable.mp (hu_L2.smul hDer_L2)
  have hInt1R : IntegrableOn (fun y => ψ y • stretchingGradient e dir) Ω :=
    memLp_one_iff_integrable.mp (hSG_L2.smul hPsi_L2)
  have hInt2R : IntegrableOn (fun y => ψ y • A_dist y dir) Ω :=
    memLp_one_iff_integrable.mp (hA_L2.smul hPsi_L2)
  have h1 := hStretchWeak dir ψ hψ hψc hψSupp
  have h2 := hDistWeak dir ψ hψ hψc hψSupp
  rw [hRestr_L, hRestr_R] at h1 h2
  rw [hRestr_L, hRestr_R]
  have hAddL : (∫ y in Ω, fderiv ℝ ψ y dir • (stretchingVelocity e y + u_dist y)) =
      (∫ y in Ω, fderiv ℝ ψ y dir • stretchingVelocity e y) +
        ∫ y in Ω, fderiv ℝ ψ y dir • u_dist y := by
    simp_rw [smul_add]; exact integral_add hInt1L hInt2L
  have hAddR : (∫ y in Ω, ψ y • (stretchingGradient e + A_dist y) dir) =
      (∫ y in Ω, ψ y • stretchingGradient e dir) +
        ∫ y in Ω, ψ y • A_dist y dir := by
    simp_rw [add_apply, smul_add]; exact integral_add hInt1R hInt2R
  rw [hAddL, hAddR, h1, h2]
  rw [neg_add]

private lemma wall_inner_alg (s n v : Cartesian) (R k : ℝ) :
    ⟪s, v⟫_ℝ * R + ⟪(R / 1) • ((-k) • n - s), v⟫_ℝ = -(k * ⟪n, v⟫_ℝ * R) := by
  rw [div_one, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  ring

private lemma capillary_wall_pairing_eq
    {h₀ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 h₀) (hPos : ∀ z, 0 < h₀ z)
    (e : ℝ) (φ : Cartesian → Cartesian) (hφ : IsTubeTest φ) :
    (∫ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪stretchStress 1 e (wallNormal h₀ θ z), φ (wallParam h₀ θ z)⟫_ℝ * (h₀ z * normalFactor h₀ z)) +
      (∫ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪wallLoad 1 e h₀ θ z, φ (wallParam h₀ θ z)⟫_ℝ) =
      -capillaryWallPairing h₀ φ := by
  have hC1 : ContDiff ℝ 1 h₀ := hc2.of_le (by norm_num)
  obtain ⟨N₀, hN₀⟩ := hφ.2
  let N : ℝ := max N₀ 0 + 1
  have hN₀N : N₀ < N := by linarith [le_max_left N₀ 0]
  have hZeroOut : ∀ x : Cartesian, N ≤ |x 2| → φ x = 0 := fun x hxN =>
    hN₀ x (hN₀N.trans_le hxN).le
  let g1 : ℝ → ℝ := fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ⟪stretchStress 1 e (wallNormal h₀ θ z), φ (wallParam h₀ θ z)⟫_ℝ * (h₀ z * normalFactor h₀ z)
  let g2 : ℝ → ℝ := fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ⟪wallLoad 1 e h₀ θ z, φ (wallParam h₀ θ z)⟫_ℝ
  have hNF_c : Continuous (normalFactor h₀) :=
    (continuous_const.add (hC1.continuous_deriv le_rfl |>.pow 2)).sqrt
  have hNF_ne : ∀ z, normalFactor h₀ z ≠ 0 := fun z => (normalFactor_pos h₀ z).ne'
  have hGC_c : Continuous (graphCurvature h₀) := by
    unfold graphCurvature
    have hd2 : Continuous (deriv (deriv h₀)) :=
      (hc2.continuous_iteratedDeriv 2 (by norm_num)).congr (fun z => by
        rw [iteratedDeriv_succ, iteratedDeriv_one])
    exact (continuous_const.div (hc2.continuous.mul hNF_c)
      (fun z => mul_ne_zero (hPos z).ne' (hNF_ne z))).sub
      (hd2.div (hNF_c.pow 3) (fun z => pow_ne_zero 3 (hNF_ne z)))
  have hWN_c : Continuous (fun p : ℝ × ℝ => wallNormal h₀ p.2 p.1) := by
    unfold wallNormal
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (Real.continuous_cos.comp continuous_snd).div (hNF_c.comp continuous_fst)
        (fun p => hNF_ne p.1)
    · exact (Real.continuous_sin.comp continuous_snd).div (hNF_c.comp continuous_fst)
        (fun p => hNF_ne p.1)
    · exact ((hC1.continuous_deriv le_rfl).comp continuous_fst).neg.div
        (hNF_c.comp continuous_fst) (fun p => hNF_ne p.1)
  have hWP_c : Continuous (fun p : ℝ × ℝ => wallParam h₀ p.2 p.1) := by
    unfold wallParam
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (hc2.continuous.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
    · exact (hc2.continuous.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
    · exact continuous_fst
  have hJ1 : Continuous (fun p : ℝ × ℝ =>
      ⟪stretchStress 1 e (wallNormal h₀ p.2 p.1), φ (wallParam h₀ p.2 p.1)⟫_ℝ *
        (h₀ p.1 * normalFactor h₀ p.1)) :=
    (((stretchStress 1 e).continuous.comp hWN_c).inner (hφ.1.continuous.comp hWP_c)).mul
      ((hc2.continuous.comp continuous_fst).mul (hNF_c.comp continuous_fst))
  have hJ2 : Continuous (fun p : ℝ × ℝ => ⟪wallLoad 1 e h₀ p.2 p.1, φ (wallParam h₀ p.2 p.1)⟫_ℝ) := by
    have hWL : Continuous (fun p : ℝ × ℝ => wallLoad 1 e h₀ p.2 p.1) := by
      unfold wallLoad
      exact (((hc2.continuous.comp continuous_fst).mul (hNF_c.comp continuous_fst)).div_const
        1).smul (((hGC_c.comp continuous_fst).neg.smul hWN_c).sub
        ((stretchStress 1 e).continuous.comp hWN_c))
    exact hWL.inner (hφ.1.continuous.comp hWP_c)
  have hg1_cont : Continuous g1 := by
    have hP := continuous_parametric_integral_of_continuous (μ := volume)
      (s := Set.Icc (0 : ℝ) (2 * Real.pi))
      (f := fun z θ => ⟪stretchStress 1 e (wallNormal h₀ θ z), φ (wallParam h₀ θ z)⟫_ℝ *
        (h₀ z * normalFactor h₀ z)) hJ1 isCompact_Icc
    have hEq : g1 = fun z => ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
        ⟪stretchStress 1 e (wallNormal h₀ θ z), φ (wallParam h₀ θ z)⟫_ℝ *
          (h₀ z * normalFactor h₀ z) := funext fun z => by
      dsimp [g1]
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simpa only [hEq] using hP
  have hg2_cont : Continuous g2 := by
    have hP := continuous_parametric_integral_of_continuous (μ := volume)
      (s := Set.Icc (0 : ℝ) (2 * Real.pi))
      (f := fun z θ => ⟪wallLoad 1 e h₀ θ z, φ (wallParam h₀ θ z)⟫_ℝ) hJ2 isCompact_Icc
    have hEq : g2 = fun z => ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
        ⟪wallLoad 1 e h₀ θ z, φ (wallParam h₀ θ z)⟫_ℝ := funext fun z => by
      dsimp [g2]
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simpa only [hEq] using hP
  have hg1_int : Integrable g1 := by
    refine hg1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -N) (b := N)) fun z hz => ?_)
    by_contra hNot
    have hzN : N ≤ |z| := by by_contra hLt; push Not at hLt; exact hNot (abs_le.mp hLt.le)
    have hZ0 : g1 z = 0 := by
      have hInn : ∀ θ : ℝ, ⟪stretchStress 1 e (wallNormal h₀ θ z), φ (wallParam h₀ θ z)⟫_ℝ *
          (h₀ z * normalFactor h₀ z) = 0 := fun θ => by
        have h2 : N ≤ |(wallParam h₀ θ z) 2| := by simpa [wallParam] using hzN
        rw [hZeroOut (wallParam h₀ θ z) h2, inner_zero_right, zero_mul]
      dsimp only [g1]
      simp_rw [hInn]
      exact intervalIntegral.integral_zero
    exact hz hZ0
  have hg2_int : Integrable g2 := by
    refine hg2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -N) (b := N)) fun z hz => ?_)
    by_contra hNot
    have hzN : N ≤ |z| := by by_contra hLt; push Not at hLt; exact hNot (abs_le.mp hLt.le)
    have hZ0 : g2 z = 0 := by
      have hInn : ∀ θ : ℝ, ⟪wallLoad 1 e h₀ θ z, φ (wallParam h₀ θ z)⟫_ℝ = 0 := fun θ => by
        have h2 : N ≤ |(wallParam h₀ θ z) 2| := by simpa [wallParam] using hzN
        rw [hZeroOut (wallParam h₀ θ z) h2, inner_zero_right]
      dsimp only [g2]
      simp_rw [hInn]
      exact intervalIntegral.integral_zero
    exact hz hZ0
  change (∫ z, g1 z) + (∫ z, g2 z) = -capillaryWallPairing h₀ φ
  unfold capillaryWallPairing
  rw [← integral_add hg1_int hg2_int, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [g1, g2]
  have hθ1 : IntervalIntegrable (fun θ =>
      ⟪stretchStress 1 e (wallNormal h₀ θ z), φ (wallParam h₀ θ z)⟫_ℝ *
        (h₀ z * normalFactor h₀ z)) volume 0 (2 * Real.pi) :=
    (hJ1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hθ2 : IntervalIntegrable (fun θ =>
      ⟪wallLoad 1 e h₀ θ z, φ (wallParam h₀ θ z)⟫_ℝ) volume 0 (2 * Real.pi) :=
    (hJ2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hθ1 hθ2, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  dsimp only [wallLoad]
  exact wall_inner_alg (stretchStress 1 e (wallNormal h₀ θ z)) (wallNormal h₀ θ z)
    (φ (wallParam h₀ θ z)) (h₀ z * normalFactor h₀ z) (graphCurvature h₀ z)

private lemma capillary_weakTraction_of_cylinder
    {h₀ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 h₀) (hPos : ∀ z, 0 < h₀ z)
    (hRad : ∀ z, (9 / 10 : ℝ) ≤ h₀ z ∧ h₀ z ≤ 11 / 10)
    (T : ℝ) {GLim : Cartesian → Cartesian →L[ℝ] Cartesian} {qLim : Cartesian → ℝ}
    (hG_cont : ContinuousOn GLim cylinderClosure) (hq_cont : ContinuousOn qLim cylinderClosure)
    (hv_trac : ∀ ψ : Cartesian → Cartesian, IsTubeTest ψ →
      (∫ x in graphTube unitCylH,
        Lemma02Stress.frobeniusPairing
          (stressOfWeakGradient 1 h₀ GLim qLim x) (fderiv ℝ ψ x)) =
      ∫ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪wallLoad 1 (backgroundStrain 1 T) h₀ θ z, ψ (wallParam unitCylH θ z)⟫_ℝ) :
    let e := backgroundStrain 1 T
    let Θ := graphChart one_pos hc2.continuous hPos
    let ALim : Cartesian → Cartesian →L[ℝ] Cartesian := fun y =>
      stretchingGradient e + (GLim (Θ.symm y)).comp (inverseDifferential 1 h₀ (Θ.symm y))
    let pLim : Cartesian → ℝ := fun y => stretchingPressure 1 e + qLim (Θ.symm y)
    ∀ φ : Cartesian → Cartesian, IsTubeTest φ →
      (∫ y in graphTube h₀, Lemma02Stress.frobeniusPairing (stress 1 (pLim y) (ALim y)) (fderiv ℝ φ y)) =
        -capillaryWallPairing h₀ φ := by
  dsimp only
  let e := backgroundStrain 1 T
  let Θ := graphChart one_pos hc2.continuous hPos
  let A_dist : Cartesian → Cartesian →L[ℝ] Cartesian := fun y =>
    (GLim (Θ.symm y)).comp (inverseDifferential 1 h₀ (Θ.symm y))
  let p_dist : Cartesian → ℝ := fun y => qLim (Θ.symm y)
  have hC1 : ContDiff ℝ 1 h₀ := hc2.of_le (by norm_num)
  intro φ hφ
  obtain ⟨N₀, hN₀⟩ := hφ.2
  let N : ℝ := max N₀ 0 + 1
  have hN₀N : N₀ < N := by linarith [le_max_left N₀ 0]
  have hZeroOut : ∀ x : Cartesian, N ≤ |x 2| → φ x = 0 ∧ fderiv ℝ φ x = 0 := fun x hxN => by
    have hxNot : N₀ < |x 2| := hN₀N.trans_le hxN
    have hOpen : IsOpen {y : Cartesian | N₀ < |y 2|} :=
      isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj 2).continuous)
    have hEv : φ =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hOpen.mem_nhds hxNot)
      fun y hy => hN₀ y (le_of_lt hy)
    exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; simp⟩
  let φ₀ : Cartesian → Cartesian := φ ∘ Θ
  have hφ₀ : IsTubeTest φ₀ := by
    refine ⟨hφ.1.comp (graphChart_contDiff one_pos hC1 hPos), ?_⟩
    exact ⟨N₀, fun x hx => hN₀ (Θ x) (by simpa [show (Θ x) 2 = x 2 from rfl] using hx)⟩
  have hStressSplit : ∀ y, stress 1 (stretchingPressure 1 e + p_dist y) (stretchingGradient e + A_dist y) =
      stretchStress 1 e + stress 1 (p_dist y) (A_dist y) := fun y => by
    have hAdd : ∀ p₁ p₂ A₁ A₂, stress 1 (p₁ + p₂) (A₁ + A₂) = stress 1 p₁ A₁ + stress 1 p₂ A₂ := by
      intro p₁ p₂ A₁ A₂
      ext v i
      simp only [stress, strain, add_apply, smul_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, map_add]
      ring
    rw [hAdd]
    have hBg : stress 1 (stretchingPressure 1 e) (stretchingGradient e) = stretchStress 1 e := by
      simpa only [stretchingPressure, div_one, Lemma03WindowBridge.stretchingGradient_eq_stretchGradient] using
        (stretchStress_eq_stress 1 e).symm
    rw [hBg]
  let Ω_N := Lemma02RampCancellation.rampSlab h₀ (Set.Icc (-N) N)
  have hΩN_meas : MeasurableSet Ω_N :=
    Lemma02RampCancellation.measurableSet_rampSlab hc2.continuous.measurable measurableSet_Icc
  have hTubeMeas : MeasurableSet (graphTube h₀) := (isOpen_graphTube hc2.continuous).measurableSet
  have hCylMeas : MeasurableSet (graphTube unitCylH) :=
    (isOpen_graphTube continuous_const).measurableSet
  have hΩN_sub : Ω_N ⊆ graphTube h₀ := fun _ hx => hx.2
  have hΘ_cl : Set.MapsTo Θ.symm (closure (graphTube h₀)) cylinderClosure := fun y hy => by
    have hPre : Θ.symm ⁻¹' graphTube unitCylH = graphTube h₀ := by
      have hImg := graphChart_image_cylinder one_pos hc2.continuous hPos
      ext z
      rw [← hImg]
      exact ⟨fun hz => ⟨Θ.symm z, hz, Θ.apply_symm_apply z⟩,
        fun ⟨x, hx, hEq⟩ => by
          have hzx : x = Θ.symm z := Θ.injective (hEq.trans (Θ.apply_symm_apply z).symm)
          change Θ.symm z ∈ graphTube unitCylH
          rwa [← hzx]⟩
    have hSub : closure (graphTube h₀) ⊆ Θ.symm ⁻¹' closure (graphTube unitCylH) :=
      hPre ▸ Θ.symm.continuous.closure_preimage_subset _
    have hClCyl : closure (graphTube unitCylH) ⊆ cylinderClosure :=
      isClosed_cylinderClosure.closure_subset_iff.mpr fun _ hx =>
        subset_cylinderClosure_of_mem_tube hx
    exact hClCyl (hSub hy)
  have hInv_cont : Continuous (inverseDifferential 1 h₀) := by
    have hFunEq : inverseDifferential 1 h₀ = fun x =>
        (1 / h₀ (x 2)) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 0)
          (EuclideanSpace.single 0 (1 : ℝ)) +
        (-(deriv h₀ (x 2) / h₀ (x 2)) * x 0) • ContinuousLinearMap.smulRight
          (EuclideanSpace.proj 2) (EuclideanSpace.single 0 (1 : ℝ)) +
        (1 / h₀ (x 2)) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 1)
          (EuclideanSpace.single 1 (1 : ℝ)) +
        (-(deriv h₀ (x 2) / h₀ (x 2)) * x 1) • ContinuousLinearMap.smulRight
          (EuclideanSpace.proj 2) (EuclideanSpace.single 1 (1 : ℝ)) +
        ContinuousLinearMap.smulRight (EuclideanSpace.proj 2) (EuclideanSpace.single 2 (1 : ℝ)) :=
      funext (inverseDifferential_eq_sum h₀)
    rw [hFunEq]
    have hZ : Continuous (fun x : Cartesian => x 2) := (EuclideanSpace.proj 2).continuous
    have hX0 : Continuous (fun x : Cartesian => x 0) := (EuclideanSpace.proj 0).continuous
    have hX1 : Continuous (fun x : Cartesian => x 1) := (EuclideanSpace.proj 1).continuous
    have hhC : Continuous (fun x : Cartesian => h₀ (x 2)) := hc2.continuous.comp hZ
    have hdC : Continuous (fun x : Cartesian => deriv h₀ (x 2)) :=
      (hC1.continuous_deriv le_rfl).comp hZ
    have hhNe : ∀ x : Cartesian, h₀ (x 2) ≠ 0 := fun x => (hPos (x 2)).ne'
    refine (((((continuous_const.div hhC hhNe).smul continuous_const).add
      ((((hdC.div hhC hhNe).neg).mul hX0).smul continuous_const)).add
      ((continuous_const.div hhC hhNe).smul continuous_const)).add
      ((((hdC.div hhC hhNe).neg).mul hX1).smul continuous_const)).add continuous_const
  have hAdjC : Continuous (fun A : Cartesian →L[ℝ] Cartesian => ContinuousLinearMap.adjoint A) :=
    LinearIsometryEquiv.continuous ContinuousLinearMap.adjoint
  have hCS : Continuous (strain : (Cartesian →L[ℝ] Cartesian) → (Cartesian →L[ℝ] Cartesian)) :=
    (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.add hAdjC)
  have hA_cont : ContinuousOn A_dist (closure (graphTube h₀)) :=
    (hG_cont.comp Θ.symm.continuous.continuousOn hΘ_cl).clm_comp
      (hInv_cont.continuousOn.comp Θ.symm.continuous.continuousOn fun _ _ => Set.mem_univ _)
  have hp_cont : ContinuousOn p_dist (closure (graphTube h₀)) :=
    hq_cont.comp Θ.symm.continuous.continuousOn hΘ_cl
  have hS_dist_cont : ContinuousOn (fun y => stress 1 (p_dist y) (A_dist y)) (closure (graphTube h₀)) := by
    simp only [stress]
    exact ((hp_cont.neg).smul continuousOn_const).add ((hCS.comp_continuousOn hA_cont).const_smul (2 * 1 : ℝ))
  have hFd_cont : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv one_ne_zero
  have hInt1 : IntegrableOn (fun y => Lemma02Stress.frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ y))
      (graphTube h₀) := by
    have hOn : IntegrableOn (fun y => Lemma02Stress.frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ y)) Ω_N := by
      have hBdd : Bornology.IsBounded Ω_N := by
        refine (Metric.isBounded_closedBall (x := (0 : Cartesian)) (r := 3 + N)).subset fun y hy => ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        have h2 : |y 2| ≤ N := abs_le.mpr hy.1
        have hTr : ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ ≤ 11 / 10 :=
          (hy.2 : ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ < h₀ (y 2)).le.trans (hRad (y 2)).2
        have h0 : |y 0| ≤ 11 / 10 := by
          have hp := PiLp.norm_apply_le (WithLp.toLp 2 ![y 0, y 1] : Transverse) (0 : Fin 2)
          rw [Real.norm_eq_abs] at hp; exact (le_of_eq_of_le rfl hp).trans hTr
        have h1 : |y 1| ≤ 11 / 10 := by
          have hp := PiLp.norm_apply_le (WithLp.toLp 2 ![y 0, y 1] : Transverse) (1 : Fin 2)
          rw [Real.norm_eq_abs] at hp; exact (le_of_eq_of_le rfl hp).trans hTr
        exact (norm_cartesian_le_sum_abs h0 h1 h2).trans (by linarith)
      have : IsFiniteMeasure (volume.restrict Ω_N) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hBdd.measure_lt_top⟩
      exact (memLp_of_continuousOn_rampSlab hc2.continuous hRad
        (continuous_frobeniusPairing.comp_continuousOn
          (continuousOn_const.prodMk hFd_cont.continuousOn)) (-N) N).integrable (by norm_num)
    rw [← integrable_indicator_iff hTubeMeas]
    have hEqInd : (graphTube h₀).indicator
          (fun y => Lemma02Stress.frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ y)) =
        Ω_N.indicator (fun y => Lemma02Stress.frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ y)) := by
      ext y
      by_cases hyΩ : y ∈ Ω_N
      · simp [Set.indicator_of_mem hyΩ, Set.indicator_of_mem (hΩN_sub hyΩ)]
      · by_cases hyT : y ∈ graphTube h₀
        · have hyN : N ≤ |y 2| := by
            by_contra hLt; push Not at hLt; exact hyΩ ⟨abs_le.mp hLt.le, hyT⟩
          simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_mem hyT, (hZeroOut y hyN).2,
            Lemma02Stress.frobeniusPairing]
        · simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_notMem hyT]
    rw [hEqInd]
    exact (integrable_indicator_iff hΩN_meas).2 hOn
  have hInt2 : IntegrableOn (fun y => Lemma02Stress.frobeniusPairing (stress 1 (p_dist y) (A_dist y)) (fderiv ℝ φ y))
      (graphTube h₀) := by
    have hOn : IntegrableOn (fun y => Lemma02Stress.frobeniusPairing (stress 1 (p_dist y) (A_dist y)) (fderiv ℝ φ y))
        Ω_N := by
      have hBdd : Bornology.IsBounded Ω_N := by
        refine (Metric.isBounded_closedBall (x := (0 : Cartesian)) (r := 3 + N)).subset fun y hy => ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        have h2 : |y 2| ≤ N := abs_le.mpr hy.1
        have hTr : ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ ≤ 11 / 10 :=
          (hy.2 : ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ < h₀ (y 2)).le.trans (hRad (y 2)).2
        have h0 : |y 0| ≤ 11 / 10 := by
          have hp := PiLp.norm_apply_le (WithLp.toLp 2 ![y 0, y 1] : Transverse) (0 : Fin 2)
          rw [Real.norm_eq_abs] at hp; exact (le_of_eq_of_le rfl hp).trans hTr
        have h1 : |y 1| ≤ 11 / 10 := by
          have hp := PiLp.norm_apply_le (WithLp.toLp 2 ![y 0, y 1] : Transverse) (1 : Fin 2)
          rw [Real.norm_eq_abs] at hp; exact (le_of_eq_of_le rfl hp).trans hTr
        exact (norm_cartesian_le_sum_abs h0 h1 h2).trans (by linarith)
      have : IsFiniteMeasure (volume.restrict Ω_N) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hBdd.measure_lt_top⟩
      exact (memLp_of_continuousOn_rampSlab hc2.continuous hRad
        (continuous_frobeniusPairing.comp_continuousOn
          (hS_dist_cont.prodMk hFd_cont.continuousOn)) (-N) N).integrable (by norm_num)
    rw [← integrable_indicator_iff hTubeMeas]
    have hEqInd : (graphTube h₀).indicator
          (fun y => Lemma02Stress.frobeniusPairing (stress 1 (p_dist y) (A_dist y)) (fderiv ℝ φ y)) =
        Ω_N.indicator
          (fun y => Lemma02Stress.frobeniusPairing (stress 1 (p_dist y) (A_dist y)) (fderiv ℝ φ y)) := by
      ext y
      by_cases hyΩ : y ∈ Ω_N
      · simp [Set.indicator_of_mem hyΩ, Set.indicator_of_mem (hΩN_sub hyΩ)]
      · by_cases hyT : y ∈ graphTube h₀
        · have hyN : N ≤ |y 2| := by
            by_contra hLt; push Not at hLt; exact hyΩ ⟨abs_le.mp hLt.le, hyT⟩
          simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_mem hyT, (hZeroOut y hyN).2,
            Lemma02Stress.frobeniusPairing]
        · simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_notMem hyT]
    rw [hEqInd]
    exact (integrable_indicator_iff hΩN_meas).2 hOn
  have hFrobAdd : ∀ y, Lemma02Stress.frobeniusPairing (stress 1 (stretchingPressure 1 e + p_dist y)
        (stretchingGradient e + A_dist y)) (fderiv ℝ φ y) =
      Lemma02Stress.frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ y) +
        Lemma02Stress.frobeniusPairing (stress 1 (p_dist y) (A_dist y)) (fderiv ℝ φ y) := fun y => by
    rw [hStressSplit y]
    simp only [Lemma02Stress.frobeniusPairing, add_apply, inner_add_left,
      Finset.sum_add_distrib]
  rw [setIntegral_congr_fun hTubeMeas fun y _ => hFrobAdd y]
  rw [integral_add hInt1 hInt2]
  have hBgInt := Lemma03WindowBridge.integral_stretchStress_tubeTest e hC1 hPos hφ
  have hImg : Θ '' graphTube unitCylH = graphTube h₀ :=
    graphChart_image_cylinder one_pos hc2.continuous hPos
  have hPullStress : (∫ y in graphTube h₀, Lemma02Stress.frobeniusPairing
        (stress 1 (p_dist y) (A_dist y)) (fderiv ℝ φ y)) =
      ∫ x in graphTube unitCylH, Lemma02Stress.frobeniusPairing
        (stressOfWeakGradient 1 h₀ GLim qLim x) (fderiv ℝ φ₀ x) := by
    have hPB := Prop01GraphWeakStress.integral_weakStress_pullback one_pos hC1 hPos hCylMeas
      A_dist (fderiv ℝ φ) p_dist
    dsimp only at hPB
    rw [hImg] at hPB
    rw [hPB]
    refine setIntegral_congr_fun hCylMeas fun x _ => ?_
    have hPA_fun : Prop01GraphWeakPullback.pulledWeakDerivative one_pos hC1.continuous hPos A_dist =
        GLim := funext fun z => by
      dsimp only [Prop01GraphWeakPullback.pulledWeakDerivative, A_dist]
      have hSymm : Θ.symm (graphChart one_pos hC1.continuous hPos z) = z := Θ.symm_apply_apply z
      rw [hSymm, ContinuousLinearMap.comp_assoc,
        inverse_comp_differential one_ne_zero (hPos (z 2)).ne', ContinuousLinearMap.comp_id]
    have hPφ : Prop01GraphWeakPullback.pulledWeakDerivative one_pos hC1.continuous hPos
        (fderiv ℝ φ) x = fderiv ℝ φ₀ x := by
      dsimp only [Prop01GraphWeakPullback.pulledWeakDerivative, φ₀]
      have h1 := (hφ.1.differentiable one_ne_zero (Θ x)).hasFDerivAt
      have h2 := hasFDerivAt_graphChart one_pos hC1.continuous hPos (hC1.differentiable one_ne_zero (x 2))
      exact (h1.comp x h2).fderiv.symm
    have hpΘ_fun : p_dist ∘ ⇑(graphChart one_pos hC1.continuous hPos) = qLim :=
      funext fun z => by
        dsimp only [Function.comp_apply, p_dist]
        rw [show Θ.symm (graphChart one_pos hC1.continuous hPos z) = z from Θ.symm_apply_apply z]
    rw [hPA_fun, hPφ, hpΘ_fun]
  rw [hBgInt, hPullStress, hv_trac φ₀ hφ₀]
  have hWallEq : (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪wallLoad 1 e h₀ θ z, φ₀ (wallParam unitCylH θ z)⟫_ℝ) =
      fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪wallLoad 1 e h₀ θ z, φ (wallParam h₀ θ z)⟫_ℝ := funext fun z =>
    intervalIntegral.integral_congr fun θ _ => by
      dsimp only [φ₀, Function.comp_apply]
      rw [Prop01GraphWallTransport.graphChart_wallParam one_pos hc2.continuous hPos θ z]
  rw [hWallEq]
  exact capillary_wall_pairing_eq hc2 hPos e φ hφ

private lemma continuous_ball_integral {g : ℝ × Transverse → ℝ}
    (hg : ContinuousOn g (Set.univ ×ˢ Metric.closedBall (0 : Transverse) 1)) :
    Continuous (fun z : ℝ => (∫ y in Metric.ball (0 : Transverse) 1, g (z, y)) / Real.pi) := by
  refine continuous_iff_seqContinuous.mpr fun z z₀ hz => ?_
  change Filter.Tendsto (fun n => (∫ y in Metric.ball (0 : Transverse) 1, g (z n, y)) / Real.pi)
    Filter.atTop (𝓝 ((∫ y in Metric.ball (0 : Transverse) 1, g (z₀, y)) / Real.pi))
  refine Filter.Tendsto.div_const ?_ Real.pi
  have hFinB : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Transverse) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hz 1 one_pos
  let R : ℝ := max (|z₀| + 1)
    ((Finset.range (K₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun i => |z i|)
  have hR : ∀ n, z n ∈ Metric.closedBall (0 : ℝ) R := fun n => by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_cases hn : K₀ ≤ n
    · have h1 := hK₀ n hn
      rw [Real.dist_eq] at h1
      have htri : |z n| ≤ |z₀| + 1 := by linarith [abs_sub_abs_le_abs_sub (z n) z₀]
      exact htri.trans (le_max_left _ _)
    · push Not at hn
      have hmem : n ∈ Finset.range (K₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hn)
      exact (Finset.le_sup' (fun i => |z i|) hmem).trans (le_max_right _ _)
  let K : Set (ℝ × Transverse) :=
    Metric.closedBall (0 : ℝ) R ×ˢ Metric.closedBall (0 : Transverse) 1
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : ℝ) R).prod (isCompact_closedBall (0 : Transverse) 1)
  have hK_sub : K ⊆ Set.univ ×ˢ Metric.closedBall (0 : Transverse) 1 :=
    Set.prod_mono (Set.subset_univ _) Set.Subset.rfl
  have hImg_bdd : Bornology.IsBounded ((fun p : ℝ × Transverse => ‖g p‖) '' K) :=
    (hK_cpt.image_of_continuousOn (hg.mono hK_sub).norm).isBounded
  obtain ⟨C, hC⟩ := hImg_bdd.exists_norm_le
  let C₀ := max C 0
  have hF_slice : ∀ ζ : ℝ, ContinuousOn (fun y : Transverse => g (ζ, y)) (Metric.ball 0 1) := fun ζ =>
    (hg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨trivial, Metric.ball_subset_closedBall hy⟩).mono Set.Subset.rfl
  refine tendsto_integral_of_dominated_convergence (fun _ => C₀)
    (fun n => (hF_slice (z n)).aestronglyMeasurable measurableSet_ball)
    (integrable_const C₀) ?_ ?_
  · intro n
    refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
    have hpK : ((z n, y) : ℝ × Transverse) ∈ K := ⟨hR n, Metric.ball_subset_closedBall hy⟩
    have hle := hC _ ⟨(z n, y), hpK, rfl⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_left _ _)
  · refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
    have hPair : Filter.Tendsto (fun n => ((z n, y) : ℝ × Transverse)) Filter.atTop
        (nhdsWithin (z₀, y) (Set.univ ×ˢ Metric.closedBall (0 : Transverse) 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hz.prodMk_nhds tendsto_const_nhds)
        (Filter.Eventually.of_forall fun n => ⟨trivial, Metric.ball_subset_closedBall hy⟩)
    exact (hg (z₀, y) ⟨trivial, Metric.ball_subset_closedBall hy⟩).tendsto.comp hPair

private lemma capillary_centralMean_of_cylinder
    {h₀ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 h₀) (hPos : ∀ z, 0 < h₀ z)
    (e : ℝ) {vLim : Cartesian → Cartesian}
    (hv_cont : ContinuousOn vLim cylinderClosure)
    (hv_mean0 : sectionMean unitCylH vLim 0 = 0) :
    let Θ := graphChart one_pos hc2.continuous hPos
    let uLim : Cartesian → Cartesian := fun y => stretchingVelocity e y + vLim (Θ.symm y)
    ∃ m : ℝ → ℝ, Continuous m ∧ m 0 = 0 ∧ ∀ᵐ z, sectionMean h₀ uLim z = m z := by
  dsimp only
  let Θ := graphChart one_pos hc2.continuous hPos
  let uLim : Cartesian → Cartesian := fun y => stretchingVelocity e y + vLim (Θ.symm y)
  have hSymmPt : ∀ (z : ℝ) (y : Transverse),
      Θ.symm (S02.Prop01Balance.sectionPoint (h₀ z • y) z) =
        S02.Prop01Balance.sectionPoint y z := fun z y => by
    ext i
    fin_cases i
    · change (h₀ z / 1)⁻¹ * (h₀ z * y 0) = y 0
      rw [div_one]
      field_simp [(hPos z).ne']
    · change (h₀ z / 1)⁻¹ * (h₀ z * y 1) = y 1
      rw [div_one]
      field_simp [(hPos z).ne']
    · rfl
  have hSecEq : ∀ z : ℝ, sectionMean h₀ uLim z =
      (∫ y in Metric.ball (0 : Transverse) 1,
        uLim (S02.Prop01Balance.sectionPoint (h₀ z • y) z) 2) / Real.pi := fun z => by
    dsimp only [sectionMean]
    let g : Transverse → ℝ := (Metric.ball (0 : Transverse) 1).indicator
      (fun y => uLim (S02.Prop01Balance.sectionPoint (h₀ z • y) z) 2)
    have hInd : (fun x : Transverse => g ((h₀ z)⁻¹ • x)) =
        (Metric.ball (0 : Transverse) (h₀ z)).indicator (fun x => uLim (S02.Prop01Balance.sectionPoint x z) 2) := by
      ext x
      have hxBall : (h₀ z)⁻¹ • x ∈ Metric.ball (0 : Transverse) 1 ↔
          x ∈ Metric.ball (0 : Transverse) (h₀ z) := by
        rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hPos z).le),
          inv_mul_lt_iff₀ (hPos z), mul_one]
      by_cases hx : x ∈ Metric.ball (0 : Transverse) (h₀ z)
      · have hx1 := hxBall.mpr hx
        simp only [g, Set.indicator_of_mem hx1, Set.indicator_of_mem hx, smul_inv_smul₀ (hPos z).ne']
      · have hx1 : (h₀ z)⁻¹ • x ∉ Metric.ball (0 : Transverse) 1 := fun h => hx (hxBall.mp h)
        simp only [g, Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx]
    have hSc := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (μ := volume) g (hPos z).le
    rw [hInd] at hSc
    have hFin : Module.finrank ℝ Transverse = 2 := finrank_euclideanSpace_fin
    rw [hFin, smul_eq_mul, integral_indicator measurableSet_ball,
      integral_indicator measurableSet_ball] at hSc
    rw [hSc]
    have hzne : h₀ z ≠ 0 := (hPos z).ne'
    have hPine : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hzne, hPine]
  have hThetaCl : ∀ z : ℝ, ∀ y ∈ Metric.closedBall (0 : Transverse) 1,
      S02.Prop01Balance.sectionPoint y z ∈ cylinderClosure := fun z y hy => by
    rw [mem_cylinderClosure_iff]
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hEqTr : (WithLp.toLp 2 ![S02.Prop01Balance.sectionPoint y z 0,
        S02.Prop01Balance.sectionPoint y z 1] : Transverse) = y := by
      ext i; fin_cases i <;> rfl
    exact hEqTr.symm ▸ hy
  have hSP_cont : Continuous (fun p : ℝ × Transverse => S02.Prop01Balance.sectionPoint p.2 p.1) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp continuous_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp continuous_snd
    · exact continuous_fst
  have hV_contOn : ContinuousOn (fun p : ℝ × Transverse =>
      vLim (S02.Prop01Balance.sectionPoint p.2 p.1) 2) (Set.univ ×ˢ Metric.closedBall 0 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
      (hv_cont.comp hSP_cont.continuousOn fun p hp => hThetaCl p.1 p.2 hp.2)
  have hU_eq : ∀ z : ℝ, ∀ y : Transverse,
      uLim (S02.Prop01Balance.sectionPoint (h₀ z • y) z) 2 =
        stretchingGradient e (S02.Prop01Balance.sectionPoint (h₀ z • y) z) 2 +
          vLim (S02.Prop01Balance.sectionPoint y z) 2 := fun z y => by
    dsimp only [uLim, stretchingVelocity]
    rw [PiLp.add_apply, hSymmPt]
  have hS_cont : Continuous (fun p : ℝ × Transverse =>
      stretchingGradient e (S02.Prop01Balance.sectionPoint (h₀ p.1 • p.2) p.1) 2) := by
    refine (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp
      ((stretchingGradient e).continuous.comp ?_)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (hc2.continuous.comp continuous_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp continuous_snd)
    · exact (hc2.continuous.comp continuous_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp continuous_snd)
    · exact continuous_fst
  have hF_contOn : ContinuousOn (fun p : ℝ × Transverse =>
      uLim (S02.Prop01Balance.sectionPoint (h₀ p.1 • p.2) p.1) 2)
      (Set.univ ×ˢ Metric.closedBall 0 1) := by
    have hFunEq : (fun p : ℝ × Transverse =>
          uLim (S02.Prop01Balance.sectionPoint (h₀ p.1 • p.2) p.1) 2) =
        fun p => stretchingGradient e (S02.Prop01Balance.sectionPoint (h₀ p.1 • p.2) p.1) 2 +
          vLim (S02.Prop01Balance.sectionPoint p.2 p.1) 2 :=
      funext fun p => hU_eq p.1 p.2
    rw [hFunEq]
    exact hS_cont.continuousOn.add hV_contOn
  refine ⟨fun z => (∫ y in Metric.ball (0 : Transverse) 1,
      uLim (S02.Prop01Balance.sectionPoint (h₀ z • y) z) 2) / Real.pi,
    continuous_ball_integral hF_contOn, ?_, Filter.Eventually.of_forall hSecEq⟩
  · dsimp only
    have hEq0 : ∀ y ∈ Metric.ball (0 : Transverse) 1,
        uLim (S02.Prop01Balance.sectionPoint (h₀ 0 • y) 0) 2 =
          vLim (S02.Prop01Balance.sectionPoint y 0) 2 := fun y _ => by
      dsimp only [uLim]
      rw [hSymmPt]
      have hS0 : stretchingVelocity e (S02.Prop01Balance.sectionPoint (h₀ 0 • y) 0) 2 = 0 := by
        simp [stretchingVelocity, stretchingGradient_apply, stretchingRate, S02.Prop01Balance.sectionPoint]
      rw [PiLp.add_apply, hS0, zero_add]
    rw [setIntegral_congr_fun measurableSet_ball hEq0]
    have hMean0 : (∫ y in Metric.ball (0 : Transverse) (unitCylH 0),
        vLim (S02.Prop01Balance.sectionPoint y 0) 2) / (Real.pi * unitCylH 0 ^ 2) = 0 := hv_mean0
    rw [unitCylH, one_pow, mul_one] at hMean0
    exact (div_eq_zero_iff.mp hMean0).elim (fun h => by rw [h, zero_div])
      (fun h => absurd h Real.pi_ne_zero)

private lemma radialMean_stretching_add_local {h : ℝ → ℝ} (hPos : ∀ z, 0 < h z) (e z : ℝ)
    {v : Cartesian → Cartesian} (hv : ContinuousOn v cylinderClosure) :
    (2 / (h z) ^ 2) * ∫ r in (0 : ℝ)..(h z),
      r * (stretchingVelocity e (meridianPoint r z) + v (meridianPoint ((h z)⁻¹ * r) z)) 2 =
    e * z + sectionAxialMean unitCylH v z := by
  have hzPos : 0 < h z := hPos z
  have hzNe : h z ≠ 0 := hzPos.ne'
  have hArg : (fun r => r * (stretchingVelocity e (meridianPoint r z) +
        v (meridianPoint ((h z)⁻¹ * r) z)) 2) =
      fun r => (e * z) * r + r * v (meridianPoint ((h z)⁻¹ * r) z) 2 := funext fun r => by
    rw [PiLp.add_apply]
    have hS : stretchingVelocity e (meridianPoint r z) 2 = e * z := by
      simp [stretchingVelocity, stretchingGradient_apply, stretchingRate, meridianPoint]
    rw [hS]; ring
  rw [hArg]
  have hMCont : Continuous (fun r : ℝ => meridianPoint ((h z)⁻¹ * r) z) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> [exact (continuous_const.mul continuous_id); exact continuous_const; exact continuous_const]
  have hVCont : ContinuousOn (fun r => r * v (meridianPoint ((h z)⁻¹ * r) z) 2) (Set.Icc 0 (h z)) :=
    continuous_id.continuousOn.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
      (hv.comp hMCont.continuousOn fun r hr => by
        rw [mem_cylinderClosure_iff]
        have hTr : ‖(WithLp.toLp 2 ![meridianPoint ((h z)⁻¹ * r) z 0,
            meridianPoint ((h z)⁻¹ * r) z 1] : Transverse)‖ = |(h z)⁻¹ * r| := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq,
            Fin.sum_univ_two]
          change ((h z)⁻¹ * r) ^ 2 + (0 : ℝ) ^ 2 = |(h z)⁻¹ * r| ^ 2
          rw [sq_abs, zero_pow two_ne_zero, add_zero]
        rw [hTr, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hzPos.le) hr.1),
          inv_mul_le_one₀ hzPos]
        exact hr.2))
  have hInt1 : IntervalIntegrable (fun r => (e * z) * r) volume 0 (h z) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hInt2 : IntervalIntegrable (fun r => r * v (meridianPoint ((h z)⁻¹ * r) z) 2) volume 0 (h z) :=
    hVCont.intervalIntegrable_of_Icc hzPos.le
  rw [intervalIntegral.integral_add hInt1 hInt2, mul_add]
  have hT1 : (2 / (h z) ^ 2) * ∫ r in (0 : ℝ)..(h z), (e * z) * r = e * z := by
    rw [intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    field_simp [hzNe]
  have hT2 : (2 / (h z) ^ 2) * ∫ r in (0 : ℝ)..(h z), r * v (meridianPoint ((h z)⁻¹ * r) z) 2 =
      sectionAxialMean unitCylH v z := by
    have hComp := intervalIntegral.integral_comp_mul_left
      (fun s => (h z * s) * v (meridianPoint s z) 2) (inv_ne_zero hzNe) (a := (0 : ℝ)) (b := h z)
    simp only [mul_zero, inv_mul_cancel₀ hzNe, smul_eq_mul, inv_inv] at hComp
    have hEqL : (fun r => (h z * ((h z)⁻¹ * r)) * v (meridianPoint ((h z)⁻¹ * r) z) 2) =
        fun r => r * v (meridianPoint ((h z)⁻¹ * r) z) 2 := funext fun r => by
      rw [mul_inv_cancel_left₀ hzNe]
    rw [hEqL] at hComp
    have hMul : (∫ r in (0 : ℝ)..(h z), r * v (meridianPoint ((h z)⁻¹ * r) z) 2) =
        (h z) ^ 2 * ∫ s in (0 : ℝ)..1, s * v (meridianPoint s z) 2 := by
      rw [hComp]
      have hFact : (fun s => (h z * s) * v (meridianPoint s z) 2) =
          fun s => h z * (s * v (meridianPoint s z) 2) := funext fun s => by ring
      rw [hFact, intervalIntegral.integral_const_mul]
      ring
    rw [hMul]
    dsimp only [sectionAxialMean, unitCylH, Prop01RadialTrace.radialMean]
    field_simp [hzNe]
  rw [hT1, hT2]

private lemma capillary_of_cylinder_limit {σ M : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ)
    {w : ℕ → WindowPerturbation σ M} {w₀ : WindowPerturbation σ M}
    (hwBall : ∀ n, w n ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (commRadiusConst L.C) M))
    (hw₀Ball : w₀ ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (commRadiusConst L.C) M))
    (hw_tend0 : ∀ z : ℝ, Filter.Tendsto (fun n => (w n).onReal z) Filter.atTop (nhds (w₀.onReal z)))
    (hw_tend1 : ∀ z : ℝ, Filter.Tendsto (fun n => deriv (w n).onReal z) Filter.atTop (nhds (deriv w₀.onReal z)))
    (hw_tend2 : ∀ z : ℝ, Filter.Tendsto (fun n => deriv (deriv (w n).onReal) z) Filter.atTop
      (nhds (deriv (deriv w₀.onReal) z)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {vLim : Cartesian → Cartesian} {GLim : Cartesian → Cartesian →L[ℝ] Cartesian} {qLim : Cartesian → ℝ}
    (hv_cont : ContinuousOn vLim cylinderClosure)
    (hG_cont : ContinuousOn GLim cylinderClosure)
    (hq_cont : ContinuousOn qLim cylinderClosure)
    (hv_tend : ∀ x ∈ cylinderClosure,
      Filter.Tendsto (fun k => L.linVel ((solOp hσ₀.le hσ₁.le (by linarith) L (backgroundStrain 1 T)
        (w (φ k))).toProd) x) Filter.atTop (nhds (vLim x)))
    (hG_tend : ∀ x ∈ cylinderClosure,
      Filter.Tendsto (fun k => (L.linGrad ((solOp hσ₀.le hσ₁.le (by linarith) L (backgroundStrain 1 T)
        (w (φ k))).toProd)).toCartesian x) Filter.atTop (nhds (GLim x)))
    (hq_tend : ∀ x ∈ cylinderClosure,
      Filter.Tendsto (fun k => (L.linPress ((solOp hσ₀.le hσ₁.le (by linarith) L (backgroundStrain 1 T)
        (w (φ k))).toProd)).toCartesian x) Filter.atTop (nhds (qLim x))) :
    ∀ (hc : Continuous (windowGraph 1 w₀)) (hPos : ∀ z, 0 < windowGraph 1 w₀ z),
    let Θ := graphChart one_pos hc hPos
    let uLim : Cartesian → Cartesian := fun x =>
      stretchingVelocity (backgroundStrain 1 T) x + vLim (Θ.symm x)
    ∃ A p, IsCapillarySolution 1 T (windowGraph 1 w₀) uLim A p ∧
      ContinuousOn uLim (closure (graphTube (windowGraph 1 w₀))) := by
  classical
  intro hc hPos
  dsimp only
  let h₀ := windowGraph 1 w₀
  let e := backgroundStrain 1 T
  let Θ := graphChart one_pos hc hPos
  let uLim : Cartesian → Cartesian := fun x => stretchingVelocity e x + vLim (Θ.symm x)
  let ALim : Cartesian → Cartesian →L[ℝ] Cartesian := fun x =>
    stretchingGradient e + (GLim (Θ.symm x)).comp (inverseDifferential 1 h₀ (Θ.symm x))
  let pLim : Cartesian → ℝ := fun x => stretchingPressure 1 e + qLim (Θ.symm x)
  let y : ℕ → Prop01O2DataSpace σ M := fun n =>
    (solOp hσ₀.le hσ₁.le (by linarith) L e (w n)).toProd
  have hw₀Small : ‖w₀‖ ≤ 1 / 56 := by
    have hlt : ‖w₀‖ < perturbationRadius (commRadiusConst L.C) M := by
      simpa only [Metric.mem_ball, dist_zero_right] using hw₀Ball
    exact hlt.le.trans (perturbationRadius_commRadiusConst_lt_small hM).le
  obtain ⟨hc2, hRad, _, _, hFlat⟩ := windowGraph_bounds_of_norm_le_local hw₀Small
  have hc1 : ContDiff ℝ 1 h₀ := hc2.of_le (by norm_num)
  have hy_bd : ∀ n, ‖y n‖ ≤ 200 * (1 + |T|) := fun n =>
    norm_solOp_le_of_ball hσ₀.le hσ₁.le hM L T (hwBall n)
  obtain ⟨hv_weak, hv_trac⟩ := cylinder_limit_weakGradient_and_traction hσ₀ hσ₁ hM L T
    hwBall hw₀Ball hw_tend0 hw_tend1 hw_tend2 hφ.tendsto_atTop hv_tend hG_tend hq_tend
  have hWeakGrad : AppA.Lemma03LocalMollify.WeakDerivative volume (graphTube h₀) uLim ALim :=
    capillary_weakGradient_of_cylinder hc2 hPos hRad e hv_cont hG_cont hv_weak
  have hWeakTrac : ∀ ψ : Cartesian → Cartesian, IsTubeTest ψ →
      (∫ x in graphTube h₀, Lemma02Stress.frobeniusPairing (stress 1 (pLim x) (ALim x)) (fderiv ℝ ψ x)) =
        -capillaryWallPairing h₀ ψ :=
    capillary_weakTraction_of_cylinder hc2 hPos hRad T hG_cont hq_cont hv_trac
  have hSymmTube : ∀ z : Cartesian, Θ.symm z ∈ graphTube unitCylH ↔ z ∈ graphTube h₀ := fun z => by
    have hImg := graphChart_image_cylinder one_pos hc hPos
    change Θ.symm z ∈ graphTube unitCylH ↔ z ∈ graphTube h₀
    rw [← hImg]
    exact ⟨fun hz => ⟨Θ.symm z, hz, Θ.apply_symm_apply z⟩,
      fun ⟨x, hx, hEq⟩ => by
        have hzx : x = Θ.symm z := Θ.injective (hEq.trans (Θ.apply_symm_apply z).symm)
        rwa [← hzx]⟩
  have hΘ_cl : Set.MapsTo Θ.symm (closure (graphTube h₀)) cylinderClosure := fun x hx => by
    have hPre : Θ.symm ⁻¹' graphTube unitCylH = graphTube h₀ := Set.ext hSymmTube
    have hSub : closure (graphTube h₀) ⊆ Θ.symm ⁻¹' closure (graphTube unitCylH) :=
      hPre ▸ Θ.symm.continuous.closure_preimage_subset _
    have hClCyl : closure (graphTube unitCylH) ⊆ cylinderClosure :=
      isClosed_cylinderClosure.closure_subset_iff.mpr fun _ hy =>
        subset_cylinderClosure_of_mem_tube hy
    exact hClCyl (hSub hx)
  have hu_cont : ContinuousOn uLim (closure (graphTube h₀)) :=
    ((stretchingGradient e).continuous.continuousOn.congr (fun x _ => by
      ext i; fin_cases i <;> simp [stretchingVelocity, stretchingGradient_apply, stretchingRate])).add
      (hv_cont.comp Θ.symm.continuous.continuousOn hΘ_cl)
  have hInv_cont : Continuous (inverseDifferential 1 h₀) := by
    have hFunEq : inverseDifferential 1 h₀ = fun x =>
        (1 / h₀ (x 2)) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 0)
          (EuclideanSpace.single 0 (1 : ℝ)) +
        (-(deriv h₀ (x 2) / h₀ (x 2)) * x 0) • ContinuousLinearMap.smulRight
          (EuclideanSpace.proj 2) (EuclideanSpace.single 0 (1 : ℝ)) +
        (1 / h₀ (x 2)) • ContinuousLinearMap.smulRight (EuclideanSpace.proj 1)
          (EuclideanSpace.single 1 (1 : ℝ)) +
        (-(deriv h₀ (x 2) / h₀ (x 2)) * x 1) • ContinuousLinearMap.smulRight
          (EuclideanSpace.proj 2) (EuclideanSpace.single 1 (1 : ℝ)) +
        ContinuousLinearMap.smulRight (EuclideanSpace.proj 2) (EuclideanSpace.single 2 (1 : ℝ)) :=
      funext (inverseDifferential_eq_sum h₀)
    rw [hFunEq]
    have hZ : Continuous (fun x : Cartesian => x 2) := (EuclideanSpace.proj 2).continuous
    have hhC : Continuous (fun x : Cartesian => h₀ (x 2)) := hc.comp hZ
    have hdC : Continuous (fun x : Cartesian => deriv h₀ (x 2)) :=
      (hc1.continuous_deriv le_rfl).comp hZ
    have hhNe : ∀ x : Cartesian, h₀ (x 2) ≠ 0 := fun x => (hPos (x 2)).ne'
    refine (((((continuous_const.div hhC hhNe).smul continuous_const).add
      ((((hdC.div hhC hhNe).neg).mul (EuclideanSpace.proj 0).continuous).smul continuous_const)).add
      ((continuous_const.div hhC hhNe).smul continuous_const)).add
      ((((hdC.div hhC hhNe).neg).mul (EuclideanSpace.proj 1).continuous).smul continuous_const)).add
      continuous_const
  have hA_cont : ContinuousOn ALim (closure (graphTube h₀)) :=
    continuousOn_const.add ((hG_cont.comp Θ.symm.continuous.continuousOn hΘ_cl).clm_comp
      (hInv_cont.continuousOn.comp Θ.symm.continuous.continuousOn fun _ _ => Set.mem_univ _))
  have hLocallyH1 : ∀ a b : ℝ,
      MemLp uLim 2 (volume.restrict (Lemma02RampCancellation.rampSlab h₀ (Set.Icc a b))) ∧
      MemLp ALim 2 (volume.restrict (Lemma02RampCancellation.rampSlab h₀ (Set.Icc a b))) :=
    fun a b => ⟨memLp_of_continuousOn_rampSlab hc hRad hu_cont a b,
      memLp_of_continuousOn_rampSlab hc hRad hA_cont a b⟩
  obtain ⟨hG_L2, _, hq_L2⟩ := memLp_cylinder_limit_of_fatou (by linarith) L
    (by positivity : (0 : ℝ) ≤ 200 * (1 + |T|)) hy_bd hG_cont hq_cont hG_tend hq_tend
  have hCylMeas : MeasurableSet (graphTube unitCylH) :=
    (isOpen_graphTube continuous_const).measurableSet
  have hTubeMeas : MeasurableSet (graphTube h₀) := (isOpen_graphTube hc).measurableSet
  have hSubCl : graphTube unitCylH ⊆ cylinderClosure := fun _ hx =>
    subset_cylinderClosure_of_mem_tube hx
  let h_inv : ℝ → ℝ := fun z => 1 / h₀ z
  have hc1_inv : ContDiff ℝ 1 h_inv := contDiff_const.div hc1 (fun z => (hPos z).ne')
  have hPos_inv : ∀ z, 0 < h_inv z := fun z => one_div_pos.mpr (hPos z)
  let Θ_inv := graphChart one_pos hc1_inv.continuous hPos_inv
  have hΘ_inv_eq : ∀ z : Cartesian, Θ_inv z = Θ.symm z := fun z => by
    ext i; fin_cases i <;> simp [Θ_inv, Θ, graphChart, radialMap, h_inv, h₀]
  have hPre_inv : Θ_inv ⁻¹' graphTube unitCylH = graphTube h₀ := by
    ext z
    change Θ_inv z ∈ graphTube unitCylH ↔ z ∈ graphTube h₀
    rw [hΘ_inv_eq, hSymmTube]
  have hC_inv : ∀ z ∈ graphTube unitCylH, (1 / h_inv (z 2)) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := fun z _ => by
    have h1 : 1 / h_inv (z 2) = h₀ (z 2) := by simp [h_inv]
    rw [h1]
    exact pow_le_pow_left₀ (by linarith [(hRad (z 2)).1]) (hRad (z 2)).2 2
  have hPullG : MemLp (fun x => GLim (Θ.symm x)) 2 (volume.restrict (graphTube h₀)) := by
    let G_cut := (graphTube unitCylH).piecewise GLim 0
    have hG_meas : Measurable G_cut :=
      (hG_cont.mono hSubCl).measurable_piecewise continuousOn_const hCylMeas
    have hG_mem : MemLp G_cut 2 (volume.restrict (graphTube unitCylH)) :=
      hG_L2.ae_eq (ae_restrict_of_forall_mem hCylMeas fun z hz => (Set.piecewise_eq_of_mem _ _ _ hz).symm)
    have hPB := (Prop01GraphL2.memLp_graphPullback one_pos hc1_inv hPos_inv hCylMeas hG_meas hG_mem hC_inv).1
    rw [hPre_inv] at hPB
    refine hPB.ae_eq (ae_restrict_of_forall_mem hTubeMeas fun z hz => ?_)
    have hzT : Θ_inv z ∈ graphTube unitCylH := by
      rw [hΘ_inv_eq]; exact (hSymmTube z).mpr hz
    dsimp only [Function.comp_apply, G_cut]
    rw [Set.piecewise_eq_of_mem _ _ _ hzT, hΘ_inv_eq]
  have hPressureL2 : MemLp (fun x => pLim x - stretchingPressure 1 e) 2 (volume.restrict (graphTube h₀)) := by
    let q_cut := (graphTube unitCylH).piecewise qLim 0
    have hq_meas : Measurable q_cut :=
      (hq_cont.mono hSubCl).measurable_piecewise continuousOn_const hCylMeas
    have hq_mem : MemLp q_cut 2 (volume.restrict (graphTube unitCylH)) :=
      hq_L2.ae_eq (ae_restrict_of_forall_mem hCylMeas fun z hz => (Set.piecewise_eq_of_mem _ _ _ hz).symm)
    have hPB := (Prop01GraphL2.memLp_graphPullback one_pos hc1_inv hPos_inv hCylMeas hq_meas hq_mem hC_inv).1
    rw [hPre_inv] at hPB
    refine hPB.ae_eq (ae_restrict_of_forall_mem hTubeMeas fun z hz => ?_)
    have hzT : Θ_inv z ∈ graphTube unitCylH := by
      rw [hΘ_inv_eq]; exact (hSymmTube z).mpr hz
    dsimp only [Function.comp_apply, q_cut, pLim]
    rw [Set.piecewise_eq_of_mem _ _ _ hzT, hΘ_inv_eq, add_sub_cancel_left]
  have hStrainL2 : MemLp (fun x => strain (ALim x - stretchingGradient e)) 2
      (volume.restrict (graphTube h₀)) := by
    have hSub : (fun x => strain (ALim x - stretchingGradient e)) =
        fun x => strain ((GLim (Θ.symm x)).comp (inverseDifferential 1 h₀ (Θ.symm x))) := funext fun x => by
      dsimp only [ALim]; rw [add_sub_cancel_left]
    rw [hSub]
    have hAdjC : Continuous (fun A : Cartesian →L[ℝ] Cartesian => ContinuousLinearMap.adjoint A) :=
      LinearIsometryEquiv.continuous ContinuousLinearMap.adjoint
    have hCS : Continuous (strain : (Cartesian →L[ℝ] Cartesian) → (Cartesian →L[ℝ] Cartesian)) :=
      (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.add hAdjC)
    have hAESM : AEStronglyMeasurable (fun x => strain ((GLim (Θ.symm x)).comp
        (inverseDifferential 1 h₀ (Θ.symm x)))) (volume.restrict (graphTube h₀)) :=
      (hCS.comp_continuousOn (((hG_cont.comp Θ.symm.continuous.continuousOn hΘ_cl).clm_comp
        (hInv_cont.continuousOn.comp Θ.symm.continuous.continuousOn fun _ _ => Set.mem_univ _)).mono
          subset_closure)).aestronglyMeasurable hTubeMeas
    refine (hPullG.norm.const_smul (2 : ℝ)).of_le hAESM ?_
    refine ae_restrict_of_forall_mem hTubeMeas fun x hx => ?_
    obtain ⟨hB, _⟩ := norm_invDiff_sub_id_bounds hσ₀.le hσ₁.le w₀ hw₀Small
    have hInvBd : ‖inverseDifferential 1 h₀ (Θ.symm x)‖ ≤ 2 := by
      have hxCl := hΘ_cl (subset_closure hx)
      rw [show inverseDifferential 1 h₀ (Θ.symm x) = ContinuousLinearMap.id ℝ Cartesian +
          (inverseDifferential 1 h₀ (Θ.symm x) - ContinuousLinearMap.id ℝ Cartesian) from
        (add_sub_cancel _ _).symm]
      refine (norm_add_le _ _).trans ?_
      have hB0 : ‖inverseDifferential 1 h₀ (Θ.symm x) - ContinuousLinearMap.id ℝ Cartesian‖ ≤
          8 * ‖w₀‖ := hB (Θ.symm x) hxCl
      linarith [ContinuousLinearMap.norm_id_le (E := Cartesian) (𝕜 := ℝ), hB0, hw₀Small]
    have h1 := (norm_strain_le_opNorm ((GLim (Θ.symm x)).comp
        (inverseDifferential 1 h₀ (Θ.symm x)))).trans
      ((ContinuousLinearMap.opNorm_comp_le (GLim (Θ.symm x))
        (inverseDifferential 1 h₀ (Θ.symm x))).trans
        (mul_le_mul_of_nonneg_left hInvBd (norm_nonneg _)))
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (norm_nonneg _)]
    exact h1.trans_eq (mul_comm _ _)
  have hDivFree : ∀ᵐ x ∂volume.restrict (graphTube h₀), divergenceOf (ALim x) = 0 := by
    refine ae_restrict_of_forall_mem hTubeMeas fun z hz => ?_
    let x := Θ.symm z
    have hxT : x ∈ graphTube unitCylH := (hSymmTube z).mpr hz
    have hxCl : x ∈ cylinderClosure := hSubCl hxT
    have hDivLim : divergenceOf ((GLim x).comp (inverseDifferential 1 h₀ x)) = 0 := by
      have hDivK : ∀ k : ℕ,
          divergenceOf (((L.linGrad (y (φ k))).toCartesian x).comp
            (inverseDifferential 1 (windowGraph 1 (w (φ k))) x)) = 0 := fun k => by
        have hwBall_rOp : w (φ k) ∈ Metric.ball (0 : WindowPerturbation σ M)
            (perturbationRadius (rOpConst L.C) M) :=
          Metric.ball_subset_ball (perturbationRadius_commRadiusConst_le_rOp L.C (by linarith))
            (hwBall (φ k))
        obtain ⟨hSolDiv, _, _, _⟩ := solOp_realization_data hσ₀.le hσ₁.le hM L T hwBall_rOp
        exact hSolDiv x hxT
      have hDeriv_k : ∀ k ζ, deriv (fun x => (1 : ℝ) + ((fun n => (w n).onReal x) ∘ φ) k) ζ =
          deriv (w (φ k)).onReal ζ := fun k ζ =>
        (((w (φ k)).val.contDiff.differentiable (by norm_num) ζ).hasDerivAt.const_add 1).deriv
      have hDeriv_0 : ∀ ζ, deriv h₀ ζ = deriv w₀.onReal ζ := fun ζ =>
        ((w₀.val.contDiff.differentiable (by norm_num) ζ).hasDerivAt.const_add 1).deriv
      have hInvTend : Filter.Tendsto (fun k => inverseDifferential 1 (windowGraph 1 (w (φ k))) x)
          Filter.atTop (nhds (inverseDifferential 1 h₀ x)) :=
        inverseDifferential_tendsto (fun ζ => (hPos ζ).ne')
          (fun ζ => ((hw_tend0 ζ).comp hφ.tendsto_atTop).const_add 1)
          (fun ζ => by
            rw [show (fun k => deriv (fun x => (1 : ℝ) + ((fun n => (w n).onReal x) ∘ φ) k) ζ) =
                fun k => deriv (w (φ k)).onReal ζ from funext fun k => hDeriv_k k ζ, hDeriv_0 ζ]
            exact (hw_tend1 ζ).comp hφ.tendsto_atTop) x
      have hCompTend : Filter.Tendsto (fun k =>
          ((L.linGrad (y (φ k))).toCartesian x).comp (inverseDifferential 1 (windowGraph 1 (w (φ k))) x))
          Filter.atTop (nhds ((GLim x).comp (inverseDifferential 1 h₀ x))) :=
        ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).continuous₂.continuousAt.tendsto).comp
          ((hG_tend x hxCl).prodMk_nhds hInvTend)
      have hDivCont : Continuous (divergenceOf : (Cartesian →L[ℝ] Cartesian) → ℝ) := by
        unfold divergenceOf
        exact continuous_finsetSum _ fun i _ =>
          (EuclideanSpace.proj i).continuous.comp
            (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ))).continuous
      have hDivConst : Filter.Tendsto (fun k => divergenceOf (((L.linGrad (y (φ k))).toCartesian x).comp
          (inverseDifferential 1 (windowGraph 1 (w (φ k))) x))) Filter.atTop (nhds 0) := by
        simp_rw [hDivK]; exact tendsto_const_nhds
      exact tendsto_nhds_unique ((hDivCont.tendsto _).comp hCompTend) hDivConst
    have hDivAdd : divergenceOf (ALim z) =
        divergenceOf (stretchingGradient e) + divergenceOf ((GLim x).comp (inverseDifferential 1 h₀ x)) := by
      change divergenceOf (stretchingGradient e + (GLim x).comp (inverseDifferential 1 h₀ x)) = _
      simp only [divergenceOf, add_apply, PiLp.add_apply, Finset.sum_add_distrib]
    have hDivSG : divergenceOf (stretchingGradient e) = 0 := by
      unfold divergenceOf
      simp [Fin.sum_univ_three, stretchingGradient_apply, stretchingRate]
      ring
    rw [hDivAdd, hDivSG, hDivLim, add_zero]
  have hContRot : ∀ φ_rot : ℝ, Continuous (rotateCartesian φ_rot) := fun φ_rot => by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (continuous_const.mul (EuclideanSpace.proj 0).continuous).sub
        (continuous_const.mul (EuclideanSpace.proj 1).continuous)
    · exact (continuous_const.mul (EuclideanSpace.proj 0).continuous).add
        (continuous_const.mul (EuclideanSpace.proj 1).continuous)
    · exact (EuclideanSpace.proj 2).continuous
  have hv_rot : ∀ (φ_rot : ℝ), ∀ x ∈ cylinderClosure,
      vLim (rotateCartesian φ_rot x) = rotateCartesian φ_rot (vLim x) := fun φ_rot x hx => by
    have hxRot : rotateCartesian φ_rot x ∈ cylinderClosure := by
      rw [mem_cylinderClosure_iff] at hx ⊢
      have hEq : ‖(WithLp.toLp 2 ![(rotateCartesian φ_rot x) 0, (rotateCartesian φ_rot x) 1] : Transverse)‖ =
          ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_two, rotateCartesian]
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq φ_rot
      exact hEq.symm ▸ hx
    have hRotK : ∀ k, L.linVel (y (φ k)) (rotateCartesian φ_rot x) =
        rotateCartesian φ_rot (L.linVel (y (φ k)) x) := fun k =>
      L.vel_rotation (y (φ k)) φ_rot x hx
    have hTendL := hv_tend (rotateCartesian φ_rot x) hxRot
    have hTendR : Filter.Tendsto (fun k => rotateCartesian φ_rot (L.linVel (y (φ k)) x))
        Filter.atTop (nhds (rotateCartesian φ_rot (vLim x))) :=
      (hContRot φ_rot).tendsto _ |>.comp (hv_tend x hx)
    exact tendsto_nhds_unique hTendL (by simpa only [← hRotK] using hTendR)
  have hAxis : ∀ φ_rot : ℝ, ∀ᵐ x ∂volume.restrict (graphTube h₀),
      uLim (rotateCartesian φ_rot x) = rotateCartesian φ_rot (uLim x) := fun φ_rot => by
    refine ae_restrict_of_forall_mem hTubeMeas fun z hz => ?_
    have hzCl := hΘ_cl (subset_closure hz)
    have hRotSymm : Θ.symm (rotateCartesian φ_rot z) = rotateCartesian φ_rot (Θ.symm z) := by
      ext i; fin_cases i <;> simp [Θ, graphChart, rotateCartesian] <;> ring
    have hRotSt : stretchingVelocity e (rotateCartesian φ_rot z) =
        rotateCartesian φ_rot (stretchingVelocity e z) := by
      ext i; fin_cases i <;>
        simp [stretchingVelocity, stretchingGradient_apply, stretchingRate, rotateCartesian] <;> ring
    have hRotAdd : ∀ a b : Cartesian, rotateCartesian φ_rot (a + b) =
        rotateCartesian φ_rot a + rotateCartesian φ_rot b := fun a b => by
      ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
    dsimp only [uLim]
    rw [hRotSt, hRotSymm, hv_rot φ_rot (Θ.symm z) hzCl, hRotAdd]
  have hSwirl : ∀ᵐ x ∂volume.restrict (graphTube h₀), -x 1 * uLim x 0 + x 0 * uLim x 1 = 0 := by
    refine ae_restrict_of_forall_mem hTubeMeas fun z hz => ?_
    have hzCl := hΘ_cl (subset_closure hz)
    have hv_sw : -(Θ.symm z) 1 * vLim (Θ.symm z) 0 + (Θ.symm z) 0 * vLim (Θ.symm z) 1 = 0 := by
      have hSwK : ∀ k, -(Θ.symm z) 1 * L.linVel (y (φ k)) (Θ.symm z) 0 +
          (Θ.symm z) 0 * L.linVel (y (φ k)) (Θ.symm z) 1 = 0 := fun k =>
        L.vel_swirlFree (y (φ k)) (Θ.symm z) hzCl
      have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.tendsto _ |>.comp
        (hv_tend (Θ.symm z) hzCl)
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous.tendsto _ |>.comp
        (hv_tend (Θ.symm z) hzCl)
      have hSwConst : Filter.Tendsto (fun k => -(Θ.symm z) 1 * L.linVel (y (φ k)) (Θ.symm z) 0 +
          (Θ.symm z) 0 * L.linVel (y (φ k)) (Θ.symm z) 1) Filter.atTop (nhds 0) := by
        simp_rw [hSwK]; exact tendsto_const_nhds
      exact tendsto_nhds_unique ((tendsto_const_nhds.mul h0).add (tendsto_const_nhds.mul h1)) hSwConst
    have hS0 : (Θ.symm z) 0 = (h₀ (z 2))⁻¹ * z 0 := by
      change (windowGraph 1 w₀ (z 2) / 1)⁻¹ * z 0 = (h₀ (z 2))⁻¹ * z 0
      rw [div_one]
    have hS1 : (Θ.symm z) 1 = (h₀ (z 2))⁻¹ * z 1 := by
      change (windowGraph 1 w₀ (z 2) / 1)⁻¹ * z 1 = (h₀ (z 2))⁻¹ * z 1
      rw [div_one]
    rw [hS0, hS1] at hv_sw
    have hSwD : -z 1 * vLim (Θ.symm z) 0 + z 0 * vLim (Θ.symm z) 1 = 0 := by
      have hMul := congrArg (fun t => h₀ (z 2) * t) hv_sw
      have hp : h₀ (z 2) ≠ 0 := (hPos (z 2)).ne'
      simp only [mul_zero] at hMul
      calc
        -z 1 * vLim (Θ.symm z) 0 + z 0 * vLim (Θ.symm z) 1
            = h₀ (z 2) * (-((h₀ (z 2))⁻¹ * z 1) * vLim (Θ.symm z) 0 +
                ((h₀ (z 2))⁻¹ * z 0) * vLim (Θ.symm z) 1) := by field_simp [hp]
        _ = 0 := hMul
    have hSwSt : -z 1 * stretchingVelocity e z 0 + z 0 * stretchingVelocity e z 1 = 0 := by
      simp [stretchingVelocity, stretchingGradient_apply, stretchingRate]; ring
    dsimp only [uLim]
    simp only [PiLp.add_apply]
    linarith [hSwSt, hSwD]
  have hv_mean0 : sectionMean unitCylH vLim 0 = 0 := by
    have hMeanK : ∀ k : ℕ, sectionMean unitCylH (L.linVel (y (φ k))) 0 = 0 := fun k => by
      have hAxOn : CartesianAxisymmetricOn
          (Lemma02RampCancellation.rampSlab unitCylH Set.univ) (L.linVel (y (φ k))) := fun x hx φ_rot =>
        L.vel_rotation (y (φ k)) φ_rot x (hSubCl hx.2)
      have hDisc := Lemma06Kinematics.sectionAxialMean_eq_disc (Set.mem_univ (0 : ℝ)) zero_lt_one hAxOn
      dsimp only [sectionMean]
      rw [← hDisc]
      exact L.vel_sectionAxialMean_zero (y (φ k))
    obtain ⟨hC_op, _, _, hVel_le⟩ :=
      cylinder_limit_data_bounds hM L (by positivity : (0 : ℝ) ≤ 200 * (1 + |T|)) hy_bd
    let C_op := L.C * (1 + M) ^ (3 / 2 : ℝ) * (200 * (1 + |T|))
    have hSP_cont : Continuous (fun r : Transverse => S02.Prop01Balance.sectionPoint r 0) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
      · exact continuous_const
    have hSP_cl : ∀ r ∈ Metric.ball (0 : Transverse) 1,
        S02.Prop01Balance.sectionPoint r 0 ∈ cylinderClosure := fun r hr => by
      rw [mem_cylinderClosure_iff]
      rw [Metric.mem_ball, dist_zero_right] at hr
      have hTr : (WithLp.toLp 2 ![S02.Prop01Balance.sectionPoint r 0 0,
          S02.Prop01Balance.sectionPoint r 0 1] : Transverse) = r := by
        ext i; fin_cases i <;> rfl
      exact hTr.symm ▸ hr.le
    have hFinB : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Transverse) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
    have hTendInt : Filter.Tendsto (fun k => ∫ r in Metric.ball (0 : Transverse) 1,
        L.linVel (y (φ k)) (S02.Prop01Balance.sectionPoint r 0) 2) Filter.atTop
        (nhds (∫ r in Metric.ball (0 : Transverse) 1,
          vLim (S02.Prop01Balance.sectionPoint r 0) 2)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 4 * C_op) ?_
        (integrable_const (4 * C_op)) ?_ ?_
      · intro k
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
          ((L.vel_continuousOn (y (φ k))).comp hSP_cont.continuousOn fun r hr =>
            hSP_cl r hr)).aestronglyMeasurable measurableSet_ball
      · intro k
        refine ae_restrict_of_forall_mem measurableSet_ball fun r hr => ?_
        have hBd := hVel_le 0 (φ k) (S02.Prop01Balance.sectionPoint r 0) (hSP_cl r hr) (by
          change |(0 : ℝ)| ≤ ((0 : ℕ) : ℝ); simp)
        have hComp : ‖L.linVel (y (φ k)) (S02.Prop01Balance.sectionPoint r 0) 2‖ ≤
            ‖L.linVel (y (φ k)) (S02.Prop01Balance.sectionPoint r 0)‖ :=
          PiLp.norm_apply_le _ 2
        refine hComp.trans (hBd.trans_eq ?_)
        norm_num [C_op]
      · refine ae_restrict_of_forall_mem measurableSet_ball fun r hr => ?_
        exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.tendsto _ |>.comp
          (hv_tend (S02.Prop01Balance.sectionPoint r 0) (hSP_cl r hr))
    have hTendMean : Filter.Tendsto (fun k => sectionMean unitCylH (L.linVel (y (φ k))) 0)
        Filter.atTop (nhds (sectionMean unitCylH vLim 0)) := by
      simpa only [sectionMean, unitCylH] using hTendInt.div_const (Real.pi * (1 : ℝ) ^ 2)
    exact tendsto_nhds_unique hTendMean (by simp_rw [hMeanK]; exact tendsto_const_nhds)
  have hCentralMean : ∃ m : ℝ → ℝ, Continuous m ∧ m 0 = 0 ∧ ∀ᵐ z, sectionMean h₀ uLim z = m z :=
    capillary_centralMean_of_cylinder hc2 hPos e hv_cont hv_mean0
  exact ⟨ALim, pLim,
    { straight := ⟨M + 2, fun z hz => hFlat z fun hm => by
        have hab : |z| ≤ M + 1 := abs_le.mpr hm
        linarith⟩
      weakGradient := hWeakGrad
      locallyH1 := hLocallyH1
      strainL2 := hStrainL2
      pressureL2 := hPressureL2
      divergenceFree := hDivFree
      axisymmetric := hAxis
      swirlFree := hSwirl
      weakTraction := hWeakTrac
      centralMean := hCentralMean }, hu_cont⟩

private lemma unitVelocityOp_tendsto_pointwise_of_C2 {σ M : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ)
    {w : ℕ → WindowPerturbation σ M} {w₀ : WindowPerturbation σ M}
    (hwBall : ∀ n, w n ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (commRadiusConst L.C) M))
    (hw₀Ball : w₀ ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (commRadiusConst L.C) M))
    (hw_tend0 : ∀ z : ℝ, Filter.Tendsto (fun n => (w n).onReal z) Filter.atTop (nhds (w₀.onReal z)))
    (hw_tend1 : ∀ z : ℝ, Filter.Tendsto (fun n => deriv (w n).onReal z) Filter.atTop (nhds (deriv w₀.onReal z)))
    (hw_tend2 : ∀ z : ℝ, Filter.Tendsto (fun n => deriv (deriv (w n).onReal) z) Filter.atTop
      (nhds (deriv (deriv w₀.onReal) z))) (z : ℝ) :
    Filter.Tendsto
      (fun n => (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T (w n)).onReal z)
      Filter.atTop
      (nhds ((unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T w₀).onReal z)) := by
  classical
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  let e : ℝ := backgroundStrain 1 T
  let w' : ℕ → WindowPerturbation σ M := fun n => w (ns n)
  let y' : ℕ → Prop01O2DataSpace σ M := fun n =>
    (solOp hσ₀.le hσ₁.le (by linarith) L e (w' n)).toProd
  have hw'Ball : ∀ n, w' n ∈ Metric.ball (0 : WindowPerturbation σ M)
      (perturbationRadius (commRadiusConst L.C) M) := fun n => hwBall (ns n)
  have hy'_bd : ∀ n, ‖y' n‖ ≤ 200 * (1 + |T|) := fun n =>
    norm_solOp_le_of_ball hσ₀.le hσ₁.le hM L T (hw'Ball n)
  obtain ⟨φ, vLim, GLim, qLim, hφ, hv_cont, hG_cont, hq_cont, hLim, _⟩ :=
    arzela_ascoli_cylinder_subseq hσ₀ hσ₁.le hM L (by positivity) y' hy'_bd
  refine ⟨φ, ?_⟩
  have hw₀Small : ‖w₀‖ ≤ 1 / 56 := by
    have hlt : ‖w₀‖ < perturbationRadius (commRadiusConst L.C) M := by
      simpa only [Metric.mem_ball, dist_zero_right] using hw₀Ball
    exact hlt.le.trans (perturbationRadius_commRadiusConst_lt_small hM).le
  let h₀ := windowGraph 1 w₀
  obtain ⟨hc2₀, hRad₀, hSlope₀, hCurv₀, hFlat₀⟩ := windowGraph_bounds_of_norm_le_local hw₀Small
  have hPos₀ : ∀ ζ, 0 < h₀ ζ := fun ζ => by linarith [(hRad₀ ζ).1]
  let Θ₀ := graphChart one_pos hc2₀.continuous hPos₀
  let uLim : Cartesian → Cartesian := fun x => stretchingVelocity e x + vLim (Θ₀.symm x)
  obtain ⟨ALim, pLim, hCapLim, huLim_cont⟩ := capillary_of_cylinder_limit hσ₀ hσ₁ hM L T
    hw'Ball hw₀Ball (fun ζ => (hw_tend0 ζ).comp hns) (fun ζ => (hw_tend1 ζ).comp hns)
    (fun ζ => (hw_tend2 ζ).comp hns) hφ hv_cont hG_cont hq_cont
    (fun x hx => (hLim x hx).1) (fun x hx => (hLim x hx).2.1) (fun x hx => (hLim x hx).2.2)
    hc2₀.continuous hPos₀
  have hw₀_rOp : w₀ ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) :=
    Metric.ball_subset_ball (perturbationRadius_commRadiusConst_le_rOp L.C (by linarith)) hw₀Ball
  obtain ⟨p₀, hFix₀, hVel₀⟩ := unitVelocityOp_realizes_fixedForce hσ₀.le hσ₁.le hM L T hw₀_rOp hw₀Small
  obtain ⟨A₀, hFixed₀, hu₀_cont⟩ := hFix₀
  obtain ⟨_, _, hC3⟩ := AppC.Lemma03.result
  obtain ⟨u_ref, A_ref, p_ref, _, hUniq, _⟩ :=
    hC3 (M + 1) T h₀ (by linarith) hc2₀ hRad₀ hSlope₀ hCurv₀ hFlat₀
  have hAE_lim : uLim =ᵐ[volume.restrict (graphTube h₀)] u_ref := (hUniq _ ALim pLim hCapLim).1
  have hAE_0 : (fun x => stretchingVelocity e x + unitDisturbance hσ₀.le hσ₁.le (by linarith) L T w₀ x) =ᵐ[
      volume.restrict (graphTube h₀)] u_ref := (hUniq _ A₀ p₀ hFixed₀.toIsCapillarySolution).1
  have hClosEq := continuousOn_eqOn_closure_of_ae_eq hc2₀.continuous huLim_cont hu₀_cont
    (hAE_lim.trans hAE_0.symm)
  have hRed₀ : (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T w₀).onReal z =
      reducedGraphVelocity h₀ uLim z := by
    rw [hVel₀]
    have hmEq : meridianPoint (h₀ z) z ∈ closure (graphTube h₀) :=
      meridianPoint_mem_graphTube_closure hPos₀ (hPos₀ z).le le_rfl
    have hSecEq : sectionAxialMean h₀ uLim z =
        sectionAxialMean h₀ (fun x => stretchingVelocity e x +
          unitDisturbance hσ₀.le hσ₁.le (by linarith) L T w₀ x) z := by
      dsimp only [sectionAxialMean, Prop01RadialTrace.radialMean]
      refine congrArg ((2 / (h₀ z) ^ 2) * ·) (intervalIntegral.integral_congr fun r hr => ?_)
      rw [uIcc_of_le (hPos₀ z).le] at hr
      have hPt := hClosEq (meridianPoint_mem_graphTube_closure hPos₀ hr.1 hr.2)
      dsimp only [uLim, e] at hPt ⊢
      rw [hPt]
    dsimp only [reducedGraphVelocity, e]
    have hmPt := hClosEq hmEq
    dsimp only [e] at hmPt
    rw [← hmPt, ← hSecEq]
  have hSymm₀_wall : Θ₀.symm (meridianPoint (h₀ z) z) = meridianPoint 1 z := by
    ext i; fin_cases i <;> simp [Θ₀, graphChart, meridianPoint, h₀]; exact inv_mul_cancel₀ (hPos₀ z).ne'
  have huLim0 : uLim (meridianPoint (h₀ z) z) 0 = -(e / 2) * h₀ z + vLim (meridianPoint 1 z) 0 := by
    dsimp only [uLim]
    rw [PiLp.add_apply, hSymm₀_wall, stretchingVelocity, stretchingGradient_apply]
    simp [stretchingRate, meridianPoint]
  have huLim2 : uLim (meridianPoint (h₀ z) z) 2 = e * z + vLim (meridianPoint 1 z) 2 := by
    dsimp only [uLim]
    rw [PiLp.add_apply, hSymm₀_wall, stretchingVelocity, stretchingGradient_apply]
    simp [stretchingRate, meridianPoint]
  have huLim_mean : sectionAxialMean h₀ uLim z = e * z + sectionAxialMean unitCylH vLim z := by
    dsimp only [sectionAxialMean, Prop01RadialTrace.radialMean]
    have hArg : (fun r => uLim (meridianPoint r z) 2) =
        fun r => (stretchingVelocity e (meridianPoint r z) + vLim (meridianPoint ((h₀ z)⁻¹ * r) z)) 2 := by
      ext r; dsimp only [uLim]
      have hSm : Θ₀.symm (meridianPoint r z) = meridianPoint ((h₀ z)⁻¹ * r) z := by
        ext i; fin_cases i <;> simp [Θ₀, graphChart, meridianPoint, h₀]
      rw [hSm]
    rw [show (fun r => r * uLim (meridianPoint r z) 2) =
        fun r => r * (stretchingVelocity e (meridianPoint r z) +
          vLim (meridianPoint ((h₀ z)⁻¹ * r) z)) 2 from funext fun r => congrArg (r * ·) (congrFun hArg r)]
    exact radialMean_stretching_add_local hPos₀ e z hv_cont
  have hV_k : ∀ k : ℕ,
      (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T (w' (φ k))).onReal z =
        (-(e / 2) * windowGraph 1 (w' (φ k)) z + L.linVel (y' (φ k)) (meridianPoint 1 z) 0) -
          deriv (windowGraph 1 (w' (φ k))) z *
            (L.linVel (y' (φ k)) (meridianPoint 1 z) 2 - sectionAxialMean unitCylH (L.linVel (y' (φ k))) z) := by
    intro k
    have hwkSmall : ‖w' (φ k)‖ ≤ 1 / 56 := by
      have hlt : ‖w' (φ k)‖ < perturbationRadius (commRadiusConst L.C) M := by
        simpa only [Metric.mem_ball, dist_zero_right] using hw'Ball (φ k)
      exact hlt.le.trans (perturbationRadius_commRadiusConst_lt_small hM).le
    have hwk_rOp : w' (φ k) ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) :=
      Metric.ball_subset_ball (perturbationRadius_commRadiusConst_le_rOp L.C (by linarith)) (hw'Ball (φ k))
    obtain ⟨pk, hFixk, hVelk⟩ :=
      unitVelocityOp_realizes_fixedForce hσ₀.le hσ₁.le hM L T hwk_rOp hwkSmall
    rw [hVelk]
    let hk := windowGraph 1 (w' (φ k))
    obtain ⟨hc2k, hRadk, _, _, _⟩ := windowGraph_bounds_of_norm_le_local hwkSmall
    have hPosk : ∀ ζ, 0 < hk ζ := fun ζ => by linarith [(hRadk ζ).1]
    let Θk := graphChart one_pos hc2k.continuous hPosk
    have hd_eq : ∀ x, unitDisturbance hσ₀.le hσ₁.le (by linarith) L T (w' (φ k)) x =
        L.linVel (y' (φ k)) (Θk.symm x) := fun x => by
      dsimp only [unitDisturbance]
      split_ifs with hC
      · rfl
      · exact absurd ⟨hc2k.continuous, hPosk⟩ hC
    have hSymmk_wall : Θk.symm (meridianPoint (hk z) z) = meridianPoint 1 z := by
      ext i; fin_cases i <;> simp [Θk, graphChart, meridianPoint, hk]
      exact inv_mul_cancel₀ (hPosk z).ne'
    have huk0 : (stretchingVelocity e (meridianPoint (hk z) z) +
          unitDisturbance hσ₀.le hσ₁.le (by linarith) L T (w' (φ k)) (meridianPoint (hk z) z)) 0 =
        -(e / 2) * hk z + L.linVel (y' (φ k)) (meridianPoint 1 z) 0 := by
      rw [PiLp.add_apply, hd_eq, hSymmk_wall, stretchingVelocity, stretchingGradient_apply]
      simp [stretchingRate, meridianPoint]
    have huk2 : (stretchingVelocity e (meridianPoint (hk z) z) +
          unitDisturbance hσ₀.le hσ₁.le (by linarith) L T (w' (φ k)) (meridianPoint (hk z) z)) 2 =
        e * z + L.linVel (y' (φ k)) (meridianPoint 1 z) 2 := by
      rw [PiLp.add_apply, hd_eq, hSymmk_wall, stretchingVelocity, stretchingGradient_apply]
      simp [stretchingRate, meridianPoint]
    have huk_mean : sectionAxialMean hk (fun x => stretchingVelocity e x +
          unitDisturbance hσ₀.le hσ₁.le (by linarith) L T (w' (φ k)) x) z =
        e * z + sectionAxialMean unitCylH (L.linVel (y' (φ k))) z := by
      dsimp only [sectionAxialMean, Prop01RadialTrace.radialMean]
      have hArg : (fun r => (stretchingVelocity e (meridianPoint r z) +
            unitDisturbance hσ₀.le hσ₁.le (by linarith) L T (w' (φ k)) (meridianPoint r z)) 2) =
          fun r => (stretchingVelocity e (meridianPoint r z) +
            L.linVel (y' (φ k)) (meridianPoint ((hk z)⁻¹ * r) z)) 2 := by
        ext r; rw [PiLp.add_apply, PiLp.add_apply, hd_eq]
        have hSm : Θk.symm (meridianPoint r z) = meridianPoint ((hk z)⁻¹ * r) z := by
          ext i; fin_cases i <;> simp [Θk, graphChart, meridianPoint, hk]
        rw [hSm]
      rw [show (fun r => r * (stretchingVelocity e (meridianPoint r z) +
            unitDisturbance hσ₀.le hσ₁.le (by linarith) L T (w' (φ k)) (meridianPoint r z)) 2) =
          fun r => r * (stretchingVelocity e (meridianPoint r z) +
            L.linVel (y' (φ k)) (meridianPoint ((hk z)⁻¹ * r) z)) 2 from
        funext fun r => congrArg (r * ·) (congrFun hArg r)]
      exact radialMean_stretching_add_local hPosk e z (L.vel_continuousOn (y' (φ k)))
    dsimp only [reducedGraphVelocity]
    rw [huk0, huk2, huk_mean]
    change (-(e / 2) * hk z + (L.linVel (y' (φ k)) (meridianPoint 1 z)) 0) -
        deriv hk z * (e * z + (L.linVel (y' (φ k)) (meridianPoint 1 z)) 2 -
          (e * z + sectionAxialMean unitCylH (L.linVel (y' (φ k))) z)) =
      (-(e / 2) * hk z + (L.linVel (y' (φ k)) (meridianPoint 1 z)) 0) -
        deriv hk z * ((L.linVel (y' (φ k)) (meridianPoint 1 z)) 2 -
          sectionAxialMean unitCylH (L.linVel (y' (φ k))) z)
    ring
  have hMerCl : ∀ r ∈ Set.Icc (0 : ℝ) 1, meridianPoint r z ∈ cylinderClosure := fun r hr => by
    rw [mem_cylinderClosure_iff]
    have hTr : ‖(WithLp.toLp 2 ![meridianPoint r z 0, meridianPoint r z 1] : Transverse)‖ = |r| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_two, meridianPoint, sq_abs]
    rw [hTr, abs_of_nonneg hr.1]
    exact hr.2
  have hMer1 : meridianPoint 1 z ∈ cylinderClosure := hMerCl 1 ⟨zero_le_one, le_rfl⟩
  have hV_wall0 : Filter.Tendsto (fun k => L.linVel (y' (φ k)) (meridianPoint 1 z) 0)
      Filter.atTop (nhds (vLim (meridianPoint 1 z) 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.tendsto _ |>.comp ((hLim _ hMer1).1)
  have hV_wall2 : Filter.Tendsto (fun k => L.linVel (y' (φ k)) (meridianPoint 1 z) 2)
      Filter.atTop (nhds (vLim (meridianPoint 1 z) 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.tendsto _ |>.comp ((hLim _ hMer1).1)
  obtain ⟨hC_op, _, _, hVel_le⟩ :=
    cylinder_limit_data_bounds hM L (by positivity : (0 : ℝ) ≤ 200 * (1 + |T|)) hy'_bd
  let Nz : ℕ := Nat.ceil |z|
  let B_z : ℝ := (4 + (Nz : ℝ)) * (L.C * (1 + M) ^ (3 / 2 : ℝ) * (200 * (1 + |T|)))
  have hTendMean : Filter.Tendsto (fun k => sectionAxialMean unitCylH (L.linVel (y' (φ k))) z)
      Filter.atTop (nhds (sectionAxialMean unitCylH vLim z)) := by
    simp_rw [sectionAxialMean, Prop01RadialTrace.radialMean, unitCylH, one_pow, div_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine Filter.Tendsto.const_mul 2 ?_
    have hFinIoc : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine tendsto_integral_of_dominated_convergence (fun _ => B_z) ?_
      (integrable_const B_z) ?_ ?_
    · intro k
      have hMCont : Continuous (fun r : ℝ => meridianPoint r z) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const]
      have hContR : ContinuousOn (fun r => r * L.linVel (y' (φ k)) (meridianPoint r z) 2)
          (Set.Ioc 0 1) :=
        continuous_id.continuousOn.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
          ((L.vel_continuousOn (y' (φ k))).comp hMCont.continuousOn fun r hr =>
            hMerCl r ⟨hr.1.le, hr.2⟩))
      exact hContR.aestronglyMeasurable measurableSet_Ioc
    · intro k
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
      have hMem := hMerCl r ⟨hr.1.le, hr.2⟩
      have hZ : |(meridianPoint r z) 2| ≤ (Nz : ℝ) := by
        change |z| ≤ (Nz : ℝ); exact Nat.le_ceil |z|
      have hBd := (PiLp.norm_apply_le (L.linVel (y' (φ k)) (meridianPoint r z)) 2).trans
        (hVel_le Nz (φ k) (meridianPoint r z) hMem hZ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
      exact (mul_le_mul_of_nonneg_left hBd hr.1.le).trans
        (mul_le_of_le_one_left (by positivity) hr.2)
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
      have hT := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.tendsto _ |>.comp
        ((hLim (meridianPoint r z) (hMerCl r ⟨hr.1.le, hr.2⟩)).1)
      exact tendsto_const_nhds.mul hT
  have hH_t : Filter.Tendsto (fun k => windowGraph 1 (w' (φ k)) z) Filter.atTop (nhds (h₀ z)) :=
    ((hw_tend0 z).comp hns |>.comp hφ.tendsto_atTop).const_add 1
  have hdH_t : Filter.Tendsto (fun k => deriv (windowGraph 1 (w' (φ k))) z) Filter.atTop
      (nhds (deriv h₀ z)) := by
    have hd_k : ∀ k, deriv (windowGraph 1 (w' (φ k))) z = deriv (w' (φ k)).onReal z := fun k =>
      (((w' (φ k)).val.contDiff.differentiable (by norm_num) z).hasDerivAt.const_add 1).deriv
    have hd_0 : deriv h₀ z = deriv w₀.onReal z :=
      ((w₀.val.contDiff.differentiable (by norm_num) z).hasDerivAt.const_add 1).deriv
    simp_rw [hd_k, hd_0]
    exact (hw_tend1 z).comp hns |>.comp hφ.tendsto_atTop
  have hRHS_lim : (-(e / 2) * h₀ z + vLim (meridianPoint 1 z) 0) -
        deriv h₀ z * (vLim (meridianPoint 1 z) 2 - sectionAxialMean unitCylH vLim z) =
      (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T w₀).onReal z := by
    rw [hRed₀]
    dsimp only [reducedGraphVelocity]
    rw [huLim0, huLim2, huLim_mean]
    ring
  rw [← hRHS_lim]
  have hComb := (((tendsto_const_nhds (x := -(e / 2))).mul hH_t).add hV_wall0).sub
    (hdH_t.mul (hV_wall2.sub hTendMean))
  have hEqFun : (fun k => (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T (w (ns (φ k)))).onReal z) =
      fun k => (-(e / 2) * windowGraph 1 (w' (φ k)) z + L.linVel (y' (φ k)) (meridianPoint 1 z) 0) -
        deriv (windowGraph 1 (w' (φ k))) z *
          (L.linVel (y' (φ k)) (meridianPoint 1 z) 2 - sectionAxialMean unitCylH (L.linVel (y' (φ k))) z) :=
    funext hV_k
  rw [hEqFun]
  exact hComb

end NormSolOpAndPointwiseContinuity

section CommutatorBound

private lemma holderIncrement_of_c1_le {σ B : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hVal : ∀ z, |g z| ≤ B) (hSlope : ∀ z, |deriv g z| ≤ B) (x y : ℝ) :
    |g x - g y| ≤ (2 * B) * |x - y| ^ σ := by
  by_cases hxy : |x - y| ≤ 1
  · have hLip := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hg z)
      (fun z _ => by rw [Real.norm_eq_abs]; exact hSlope z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hLip
    have hPow : |x - y| ≤ |x - y| ^ σ := by
      by_cases h0 : |x - y| = 0
      · rw [h0]; exact Real.rpow_nonneg le_rfl _
      · have hp : 0 < |x - y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
        calc
          |x - y| = |x - y| ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ |x - y| ^ σ := Real.rpow_le_rpow_of_exponent_ge hp hxy hσ₁
    calc
      |g x - g y| ≤ B * |x - y| := hLip
      _ ≤ B * |x - y| ^ σ := mul_le_mul_of_nonneg_left hPow hB
      _ ≤ (2 * B) * |x - y| ^ σ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
  · push Not at hxy
    have h1 : 1 ≤ |x - y| ^ σ := Real.one_le_rpow hxy.le hσ₀
    calc
      |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      _ ≤ B + B := add_le_add (hVal x) (hVal y)
      _ = 2 * B := by ring
      _ ≤ (2 * B) * |x - y| ^ σ := le_mul_of_one_le_right (by positivity) h1

/-- Continuous linear inclusion `LineHolderProfile 1 σ →L[ℝ] LineHolderProfile 0 σ` preserving `.onReal`. -/
noncomputable def lineHolder1To0 {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    LineHolderProfile 1 σ →L[ℝ] LineHolderProfile 0 σ :=
  let hB : ∀ f : LineHolderProfile 1 σ, ∀ j ≤ 0, ∀ z : ℝ,
      |iteratedDeriv j f.onReal z| ≤ ‖f‖ := fun f j hj z => by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    rw [iteratedDeriv_zero]; exact f.abs_apply_le z
  let hInc : ∀ f : LineHolderProfile 1 σ, ∀ x y : ℝ,
      |iteratedDeriv 0 f.onReal x - iteratedDeriv 0 f.onReal y| ≤ (2 * ‖f‖) * |x - y| ^ σ :=
    fun f x y => holderIncrement_of_c1_le hσ₀ hσ₁ (norm_nonneg f)
      (f.contDiff.differentiable (by norm_num)) f.abs_apply_le
      (fun z => by rw [← iteratedDeriv_one]; exact f.abs_iteratedDeriv_le (by norm_num) z) x y
  LinearMap.mkContinuous
    { toFun := fun f => LineHolderProfile.ofBounds (f.contDiff.of_le (by norm_num))
        (B := fun _ => ‖f‖) (H := 2 * ‖f‖) (by positivity) (hB f) (hInc f)
      map_add' := fun _ _ => lineHolder_eq_of_onReal rfl
      map_smul' := fun _ _ => lineHolder_eq_of_onReal rfl }
    3
    (fun f => by
      refine (LineHolderProfile.norm_ofBounds_le (f.contDiff.of_le (by norm_num))
        (B := fun _ => ‖f‖) (H := 2 * ‖f‖) (by positivity) (hB f) (hInc f)).trans_eq ?_
      rw [Finset.sum_range_one]; ring)

@[simp]
lemma lineHolder1To0_onReal {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (f : LineHolderProfile 1 σ) :
    (lineHolder1To0 hσ₀ hσ₁ f).onReal = f.onReal := rfl

lemma norm_lineHolder1To0_le {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (f : LineHolderProfile 1 σ) :
    ‖lineHolder1To0 hσ₀ hσ₁ f‖ ≤ 3 * ‖f‖ := by
  have hB : ∀ j ≤ 0, ∀ z : ℝ, |iteratedDeriv j f.onReal z| ≤ ‖f‖ := fun j hj z => by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    rw [iteratedDeriv_zero]; exact f.abs_apply_le z
  have hInc : ∀ x y : ℝ,
      |iteratedDeriv 0 f.onReal x - iteratedDeriv 0 f.onReal y| ≤ (2 * ‖f‖) * |x - y| ^ σ :=
    fun x y => holderIncrement_of_c1_le hσ₀ hσ₁ (norm_nonneg f)
      (f.contDiff.differentiable (by norm_num)) f.abs_apply_le
      (fun z => by rw [← iteratedDeriv_one]; exact f.abs_iteratedDeriv_le (by norm_num) z) x y
  change ‖LineHolderProfile.ofBounds (f.contDiff.of_le (by norm_num))
      (B := fun _ => ‖f‖) (H := 2 * ‖f‖) (by positivity) hB hInc‖ ≤ 3 * ‖f‖
  refine (LineHolderProfile.norm_ofBounds_le (f.contDiff.of_le (by norm_num))
    (B := fun _ => ‖f‖) (H := 2 * ‖f‖) (by positivity) hB hInc).trans_eq ?_
  rw [Finset.sum_range_one]; ring

private lemma norm_lineHolder0_deriv_le {σ : ℝ} (_hσ₀ : 0 ≤ σ) (_hσ₁ : σ ≤ 1)
    (Φ : LineHolderProfile 1 σ) :
    ∃ Φ' : LineHolderProfile 0 σ, Φ'.onReal = deriv Φ.onReal ∧ ‖Φ'‖ ≤ 2 * ‖Φ‖ := by
  have hCD : ContDiff ℝ 0 (deriv Φ.onReal) :=
    contDiff_zero.mpr (Φ.contDiff.continuous_deriv le_rfl)
  have hB : ∀ j ≤ 0, ∀ z : ℝ, |iteratedDeriv j (deriv Φ.onReal) z| ≤ ‖Φ‖ := fun j hj z => by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    rw [iteratedDeriv_zero, ← iteratedDeriv_one]
    exact Φ.abs_iteratedDeriv_le le_rfl z
  have hInc : ∀ x y : ℝ, |iteratedDeriv 0 (deriv Φ.onReal) x - iteratedDeriv 0 (deriv Φ.onReal) y| ≤
      ‖Φ‖ * |x - y| ^ σ := fun x y => by
    change |deriv Φ.onReal x - deriv Φ.onReal y| ≤ ‖Φ‖ * |x - y| ^ σ
    rw [← iteratedDeriv_one]
    exact Φ.abs_topJet_sub_le x y
  refine ⟨LineHolderProfile.ofBounds hCD (B := fun _ => ‖Φ‖) (H := ‖Φ‖) (norm_nonneg Φ) hB hInc,
    rfl, ?_⟩
  refine (LineHolderProfile.norm_ofBounds_le hCD (B := fun _ => ‖Φ‖) (H := ‖Φ‖) (norm_nonneg Φ)
    hB hInc).trans_eq ?_
  rw [Finset.sum_range_one]; ring

private lemma norm_lineHolder0_le_of_tendsto {σ : ℝ} (_hσ₀ : 0 ≤ σ)
    {D_seq : ℕ → LineHolderProfile 0 σ} {D : LineHolderProfile 0 σ} {B : ℝ} (hB : 0 ≤ B)
    (hBd : ∀ n, ‖D_seq n‖ ≤ B)
    (hTend : ∀ z : ℝ, Filter.Tendsto (fun n => (D_seq n).onReal z) Filter.atTop (nhds (D.onReal z))) :
    ‖D‖ ≤ B := by
  classical
  have hPt : ∀ z₀ x₀ y₀ : ℝ,
      ENNReal.ofReal |D.onReal z₀| +
        (if x₀ = y₀ then 0 else ENNReal.ofReal (|D.onReal x₀ - D.onReal y₀| / |x₀ - y₀| ^ σ)) ≤
        ENNReal.ofReal B := by
    intro z₀ x₀ y₀
    have hSeqLe : ∀ n : ℕ,
        ENNReal.ofReal |(D_seq n).onReal z₀| +
          (if x₀ = y₀ then 0 else
            ENNReal.ofReal (|(D_seq n).onReal x₀ - (D_seq n).onReal y₀| / |x₀ - y₀| ^ σ)) ≤
          ENNReal.ofReal B := fun n => by
      have hJet : ENNReal.ofReal |(D_seq n).onReal z₀| ≤ lineJetESup 0 (D_seq n).onReal :=
        le_iSup (fun z => ENNReal.ofReal |iteratedDeriv 0 (D_seq n).onReal z|) z₀
      have hInc : (if x₀ = y₀ then 0 else
            ENNReal.ofReal (|(D_seq n).onReal x₀ - (D_seq n).onReal y₀| / |x₀ - y₀| ^ σ)) ≤
          lineHolderIncrementESup 0 σ (D_seq n).onReal := by
        by_cases hxy : x₀ = y₀
        · simp [hxy]
        · unfold lineHolderIncrementESup
          exact le_iSup₂_of_le x₀ y₀ (by simp only [ite_eq_right hxy, iteratedDeriv_zero, le_refl])
      have hSum : lineJetESup 0 (D_seq n).onReal + lineHolderIncrementESup 0 σ (D_seq n).onReal =
          lineHolderENorm 0 σ (D_seq n).onReal := by
        unfold lineHolderENorm; rw [Finset.sum_range_one]
      have hNorm : lineHolderENorm 0 σ (D_seq n).onReal ≤ ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_toReal (D_seq n).enorm_ne_top, ← (D_seq n).norm_eq]
        exact ENNReal.ofReal_le_ofReal (hBd n)
      exact (add_le_add hJet hInc).trans (hSum.le.trans hNorm)
    have hT1 : Filter.Tendsto (fun n => ENNReal.ofReal |(D_seq n).onReal z₀|) Filter.atTop
        (nhds (ENNReal.ofReal |D.onReal z₀|)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_abs.tendsto _).comp (hTend z₀))
    have hT2 : Filter.Tendsto (fun n =>
          if x₀ = y₀ then (0 : ℝ≥0∞) else
            ENNReal.ofReal (|(D_seq n).onReal x₀ - (D_seq n).onReal y₀| / |x₀ - y₀| ^ σ)) Filter.atTop
        (nhds (if x₀ = y₀ then 0 else ENNReal.ofReal (|D.onReal x₀ - D.onReal y₀| / |x₀ - y₀| ^ σ))) := by
      by_cases hxy : x₀ = y₀
      · simp only [hxy, ↓reduceIte]; exact tendsto_const_nhds
      · simp only [hxy, ↓reduceIte]
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        exact (((continuous_abs.tendsto _).comp ((hTend x₀).sub (hTend y₀))).div_const _)
    exact le_of_tendsto (hT1.add hT2) (Filter.Eventually.of_forall hSeqLe)
  have hJetLe : ∀ x₀ y₀ : ℝ,
      lineJetESup 0 D.onReal +
        (if x₀ = y₀ then 0 else ENNReal.ofReal (|D.onReal x₀ - D.onReal y₀| / |x₀ - y₀| ^ σ)) ≤
        ENNReal.ofReal B := fun x₀ y₀ => by
    unfold lineJetESup
    rw [ENNReal.iSup_add]
    exact iSup_le fun z₀ => by simpa only [iteratedDeriv_zero] using hPt z₀ x₀ y₀
  have hBoth : lineJetESup 0 D.onReal + lineHolderIncrementESup 0 σ D.onReal ≤ ENNReal.ofReal B := by
    unfold lineHolderIncrementESup
    rw [ENNReal.add_iSup]
    refine iSup_le fun x₀ => ?_
    rw [ENNReal.add_iSup]
    exact iSup_le fun y₀ => by simpa only [iteratedDeriv_zero] using hJetLe x₀ y₀
  have hEN : lineHolderENorm 0 σ D.onReal ≤ ENNReal.ofReal B := by
    unfold lineHolderENorm
    rw [Finset.sum_range_one]
    exact hBoth
  rw [D.norm_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hEN).trans_eq (ENNReal.toReal_ofReal hB)

private lemma norm_window_le_five_mul_three {σ M : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (w : LineSupportedHolderProfile 2 σ M) (w₃ : LineHolderProfile 3 σ) (hw₃ : w₃.onReal = w.onReal) :
    ‖w‖ ≤ 5 * ‖w₃‖ := by
  have hB : ∀ j ≤ 2, ∀ z : ℝ, |iteratedDeriv j w.onReal z| ≤ ‖w₃‖ := fun j hj z => by
    rw [← hw₃]
    exact w₃.abs_iteratedDeriv_le (by omega) z
  have hInc : ∀ x y : ℝ, |iteratedDeriv 2 w.onReal x - iteratedDeriv 2 w.onReal y| ≤
      (2 * ‖w₃‖) * |x - y| ^ σ := fun x y => by
    rw [← hw₃]
    have hDiff : Differentiable ℝ (iteratedDeriv 2 w₃.onReal) :=
      w₃.contDiff.differentiable_iteratedDeriv 2 (by norm_num)
    exact holderIncrement_of_c1_le hσ₀ hσ₁ (norm_nonneg w₃) hDiff
      (fun z => w₃.abs_iteratedDeriv_le (by norm_num) z)
      (fun z => by rw [← iteratedDeriv_succ]; exact w₃.abs_iteratedDeriv_le (by norm_num) z) x y
  have hEq : w.val = LineHolderProfile.ofBounds w.val.contDiff (B := fun _ => ‖w₃‖)
      (H := 2 * ‖w₃‖) (by positivity) hB hInc := lineHolder_eq_of_onReal rfl
  change ‖w.val‖ ≤ 5 * ‖w₃‖
  rw [hEq]
  refine (LineHolderProfile.norm_ofBounds_le w.val.contDiff (B := fun _ => ‖w₃‖)
    (H := 2 * ‖w₃‖) (by positivity) hB hInc).trans_eq ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring

private lemma norm_deriv_mollify_three_le {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hR : 0 ≤ R)
    {δ : ℝ} (hδ : 0 < δ) (hRM : R + δ ≤ M + 1)
    (w : LineSupportedHolderProfile 2 σ R) (w₃ : LineHolderProfile 3 σ) (hw₃ : w₃.onReal = w.onReal) :
    let w_δ := mollifySupportedHolder hσ₀ hσ₁ hR hδ w
    let w'_δ := derivWindow hσ₀ hσ₁ hRM w_δ
      (contDiff_mollifySupportedHolder hσ₀ hσ₁ hR hδ w 4)
      ((exists_jet_bound_mollifySupportedHolder hσ₀ hσ₁ hR hδ w 4).imp fun _ h => h.2)
    ‖w'_δ‖ ≤ 4 * ‖w₃‖ := by
  intro w_δ w'_δ
  have hBw : ∃ C, ∀ j ≤ 3, ∀ z, |iteratedDeriv j w.onReal z| ≤ C :=
    ⟨‖w₃‖, fun j hj z => by rw [← hw₃]; exact w₃.abs_iteratedDeriv_le hj z⟩
  have hCD3 : ContDiff ℝ 3 w.onReal := by rw [← hw₃]; exact w₃.contDiff
  have hEqD : ∀ j ≤ 2, ∀ z : ℝ,
      iteratedDeriv j w'_δ.onReal z =
        ∫ y, mollifyKernel δ y * iteratedDeriv (j + 1) w₃.onReal (z - y) := fun j hj z => by
    change iteratedDeriv j (deriv (mollifyReal δ w.onReal)) z = _
    rw [← iteratedDeriv_succ', iteratedDeriv_mollifyReal_of_bounded hδ hCD3 hBw (j + 1)
      (Nat.succ_le_succ hj) z]
    dsimp only [mollifyReal]
    congr 1; ext y; rw [hw₃]
  have hInt : ∀ (j : ℕ) (hj : j ≤ 3) (z : ℝ),
      Integrable (fun y => mollifyKernel δ y * iteratedDeriv j w₃.onReal (z - y)) := fun j hj z => by
    refine ((mollifyKernel_integrable hδ).mul_const ‖w₃‖).mono' ?_ ?_
    · exact ((contDiff_mollifyKernel δ).continuous.mul
        ((w₃.contDiff.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
      exact mul_le_mul_of_nonneg_left (w₃.abs_iteratedDeriv_le hj (z - y))
        (mollifyKernel_nonneg hδ y)
  have hJet : ∀ j ≤ 2, ∀ z : ℝ, |iteratedDeriv j w'_δ.onReal z| ≤ ‖w₃‖ := fun j hj z => by
    rw [hEqD j hj z]
    have hPt : ∀ y, ‖mollifyKernel δ y * iteratedDeriv (j + 1) w₃.onReal (z - y)‖ ≤
        mollifyKernel δ y * ‖w₃‖ := fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ y)]
      exact mul_le_mul_of_nonneg_left (w₃.abs_iteratedDeriv_le (by omega) (z - y))
        (mollifyKernel_nonneg hδ y)
    have hAbs := (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono (hInt (j + 1) (by omega) z).norm
        ((mollifyKernel_integrable hδ).mul_const _) hPt)
    rw [MeasureTheory.integral_mul_const, integral_mollifyKernel hδ, one_mul, Real.norm_eq_abs] at hAbs
    exact hAbs
  have hInc : ∀ x y : ℝ, |iteratedDeriv 2 w'_δ.onReal x - iteratedDeriv 2 w'_δ.onReal y| ≤
      ‖w₃‖ * |x - y| ^ σ := fun x y => by
    rw [hEqD 2 le_rfl x, hEqD 2 le_rfl y,
      ← MeasureTheory.integral_sub (hInt 3 (by norm_num) x) (hInt 3 (by norm_num) y)]
    have hSubEq : (fun t => mollifyKernel δ t * iteratedDeriv 3 w₃.onReal (x - t) -
          mollifyKernel δ t * iteratedDeriv 3 w₃.onReal (y - t)) =
        fun t => mollifyKernel δ t *
          (iteratedDeriv 3 w₃.onReal (x - t) - iteratedDeriv 3 w₃.onReal (y - t)) := funext fun _ => by ring
    rw [hSubEq]
    have hSubInt : Integrable (fun t => mollifyKernel δ t *
        (iteratedDeriv 3 w₃.onReal (x - t) - iteratedDeriv 3 w₃.onReal (y - t))) :=
      ((hInt 3 (by norm_num) x).sub (hInt 3 (by norm_num) y)).congr
        (Filter.Eventually.of_forall fun t => by dsimp; ring)
    have hPt : ∀ t, ‖mollifyKernel δ t *
          (iteratedDeriv 3 w₃.onReal (x - t) - iteratedDeriv 3 w₃.onReal (y - t))‖ ≤
        mollifyKernel δ t * (‖w₃‖ * |x - y| ^ σ) := fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ t)]
      refine mul_le_mul_of_nonneg_left ?_ (mollifyKernel_nonneg hδ t)
      have hStep := w₃.abs_topJet_sub_le (x - t) (y - t)
      simpa only [show (x - t) - (y - t) = x - y by ring] using hStep
    have hAbs := (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hSubInt.norm ((mollifyKernel_integrable hδ).mul_const _) hPt)
    rw [MeasureTheory.integral_mul_const, integral_mollifyKernel hδ, one_mul, Real.norm_eq_abs] at hAbs
    exact hAbs
  have hEqOf : w'_δ.val = LineHolderProfile.ofBounds w'_δ.val.contDiff (B := fun _ => ‖w₃‖)
      (H := ‖w₃‖) (norm_nonneg w₃) hJet hInc := lineHolder_eq_of_onReal rfl
  change ‖w'_δ.val‖ ≤ 4 * ‖w₃‖
  rw [hEqOf]
  refine (LineHolderProfile.norm_ofBounds_le w'_δ.val.contDiff (B := fun _ => ‖w₃‖)
    (H := ‖w₃‖) (norm_nonneg w₃) hJet hInc).trans_eq ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring

private lemma compactPrimitive_split_profiles :
    ∃ C_cp > (0 : ℝ),
      ∀ {σ M : ℝ}, 0 ≤ σ → σ ≤ 1 → 1 ≤ M →
        ∀ (f : LineSupportedHolderProfile 2 σ M) (f₁ : LineHolderProfile 1 σ),
        f₁.onReal = f.onReal →
        ∃ G b : LineSupportedHolderProfile 2 σ M,
          (∀ z, f.onReal z = deriv G.onReal z + b.onReal z) ∧
          ‖G‖ ≤ C_cp * (1 + M) * ‖f₁‖ ∧
          ‖b‖ ≤ C_cp * (1 + M) * ‖f₁‖ := by
  obtain ⟨C₀, hC₀, hBound⟩ := exists_uniform_compactPrimitive_holder_bounds
  refine ⟨4 * (C₀ + 1), by positivity, ?_⟩
  intro σ M hσ₀ hσ₁ hM f f₁ hf₁
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hSupp : tsupport f.onReal ⊆ Set.Icc (-M) M := f.tsupport_subset
  have hCD1 : ContDiff ℝ 1 f.onReal := f.val.contDiff.of_le (by norm_num)
  have hV : ∀ x, |f.onReal x| ≤ ‖f₁‖ := fun x => by rw [← hf₁]; exact f₁.abs_apply_le x
  have hD : ∀ x, |deriv f.onReal x| ≤ ‖f₁‖ := fun x => by
    rw [← hf₁, ← iteratedDeriv_one]; exact f₁.abs_iteratedDeriv_le (by norm_num) x
  have hH : ∀ x y, |deriv f.onReal x - deriv f.onReal y| ≤ ‖f₁‖ * |x - y| ^ σ := fun x y => by
    rw [← hf₁, ← iteratedDeriv_one]
    exact f₁.abs_topJet_sub_le x y
  obtain ⟨hCD_G, hJetSum, hIncSum⟩ := hBound hM hσ₀ hσ₁ hCD1 hSupp hV hD hH
  have hCD_b : ContDiff ℝ 2 (massBump M f.onReal) :=
    (contDiff_massBump M f.onReal).of_le (by simp)
  let B_bd : ℝ := C₀ * (1 + M) * ‖f₁‖
  have hBnn : 0 ≤ B_bd := by positivity
  have hJetG : ∀ j ≤ 2, ∀ x, |iteratedDeriv j (compactPrimitive M f.onReal) x| ≤ B_bd :=
    fun j hj x => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hJetSum j hj x)
  have hJetb : ∀ j ≤ 2, ∀ x, |iteratedDeriv j (massBump M f.onReal) x| ≤ B_bd :=
    fun j hj x => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hJetSum j hj x)
  have hIncG : ∀ x y, |iteratedDeriv 2 (compactPrimitive M f.onReal) x -
      iteratedDeriv 2 (compactPrimitive M f.onReal) y| ≤ B_bd * |x - y| ^ σ :=
    fun x y => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hIncSum x y)
  have hIncb : ∀ x y, |iteratedDeriv 2 (massBump M f.onReal) x -
      iteratedDeriv 2 (massBump M f.onReal) y| ≤ B_bd * |x - y| ^ σ :=
    fun x y => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hIncSum x y)
  let G_lh := LineHolderProfile.ofBounds hCD_G (B := fun _ => B_bd) hBnn hJetG hIncG
  let b_lh := LineHolderProfile.ofBounds hCD_b (B := fun _ => B_bd) hBnn hJetb hIncb
  let G : LineSupportedHolderProfile 2 σ M := ⟨G_lh, fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hMem =>
      hz (tsupport_compactPrimitive_subset hMpos hCD1.continuous hSupp hMem)⟩
  let b : LineSupportedHolderProfile 2 σ M := ⟨b_lh, fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hMem =>
      hz (tsupport_massBump_subset hMpos f.onReal hMem)⟩
  refine ⟨G, b, fun z => compactPrimitive_decomposition M hCD1.continuous z, ?_, ?_⟩
  · change ‖G_lh‖ ≤ _
    refine (LineHolderProfile.norm_ofBounds_le hCD_G (B := fun _ => B_bd) hBnn hJetG hIncG).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h4 : 4 * B_bd ≤ 4 * (C₀ + 1) * (1 + M) * ‖f₁‖ := by
      dsimp only [B_bd]
      have : 0 ≤ (1 + M) * ‖f₁‖ := by positivity
      linarith
    linarith
  · change ‖b_lh‖ ≤ _
    refine (LineHolderProfile.norm_ofBounds_le hCD_b (B := fun _ => B_bd) hBnn hJetb hIncb).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h4 : 4 * B_bd ≤ 4 * (C₀ + 1) * (1 + M) * ‖f₁‖ := by
      dsimp only [B_bd]
      have : 0 ≤ (1 + M) * ‖f₁‖ := by positivity
      linarith
    linarith

private lemma norm_fderiv_unitVelocityOp_sub_zero_le {σ M : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ)
    {u : WindowPerturbation σ M}
    (hu : u ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M))
    (h : WindowPerturbation σ M) :
    let V₀ := unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T
    ‖(fderiv ℝ V₀ u) h - (fderiv ℝ V₀ 0) h‖ ≤
      unitVelocityDerivBound 2 * (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ (9 / 2 : ℝ) * ‖u‖ * ‖h‖ := by
  intro V₀
  let B₂ : ℝ := unitVelocityDerivBound 2 * (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ (9 / 2 : ℝ)
  have hB₂_nn : 0 ≤ B₂ := by
    have := unitVelocityDerivBound_nonneg 2
    positivity
  have hAnalOn := (unitVelocityOp_analytic_and_deriv_bound hσ₀ hσ₁ hM L T).1
  have huNorm : ‖u‖ < perturbationRadius (rOpConst L.C) M := by
    simpa only [Metric.mem_ball, dist_zero_right] using hu
  have hSegMem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      s • u ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) :=
    fun s hs => by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt huNorm
  let γ : ℝ → LineHolderProfile 1 σ := fun s => (fderiv ℝ V₀ (s • u)) h
  have hDeriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt γ ((iteratedFDeriv ℝ 2 V₀ (s • u)) ![u, h]) s := fun s hs => by
    have hFdAn : AnalyticAt ℝ (fderiv ℝ V₀) (s • u) := (hAnalOn (s • u) (hSegMem s hs)).fderiv
    have hLine : HasDerivAt (fun t : ℝ => t • u) u s := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const u
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ V₀ (t • u)) (fderiv ℝ (fderiv ℝ V₀) (s • u) u) s := by
      simpa only [Function.comp_def] using hFdAn.differentiableAt.hasFDerivAt.comp_hasDerivAt s hLine
    have h2 : HasDerivAt γ ((fderiv ℝ (fderiv ℝ V₀) (s • u) u) h) s := by
      have hClm := h1.clm_apply (hasDerivAt_const s h)
      rw [map_zero, add_zero] at hClm
      exact hClm
    rw [iteratedFDeriv_two_apply]
    exact h2
  have hBound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(iteratedFDeriv ℝ 2 V₀ (s • u)) ![u, h]‖ ≤ B₂ * ‖u‖ * ‖h‖ := fun s hs => by
    have hD2 := unitVelocityOp_deriv_bound_explicit hσ₀ hσ₁ hM L T (m := 2) (by norm_num) (hSegMem s hs)
    have hD2' : ‖iteratedFDeriv ℝ 2 V₀ (s • u)‖ ≤ B₂ := by
      convert hD2 using 2; norm_num
    have hProd : (∏ i : Fin 2, ‖![u, h] i‖) = ‖u‖ * ‖h‖ := by
      rw [Fin.prod_univ_two]; rfl
    calc
      ‖(iteratedFDeriv ℝ 2 V₀ (s • u)) ![u, h]‖
          ≤ ‖iteratedFDeriv ℝ 2 V₀ (s • u)‖ * ∏ i : Fin 2, ‖![u, h] i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ B₂ * (‖u‖ * ‖h‖) := mul_le_mul hD2' hProd.le (by positivity) hB₂_nn
      _ = B₂ * ‖u‖ * ‖h‖ := by ring
  have hMVT := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hDeriv s hs).differentiableAt)
    (fun s hs => by rw [(hDeriv s hs).deriv]; exact hBound s hs)
    (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
  simpa only [γ, one_smul, zero_smul, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hMVT

private lemma fderiv_unitVelocityOp_taylor_quotient_bound {σ M : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ)
    {u h : WindowPerturbation σ M}
    {t : ℝ} (ht : 0 < t)
    (hSeg : ∀ s ∈ Set.Icc (0 : ℝ) t,
      u + s • h ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M))
    (z : ℝ) :
    let V₀ := unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T
    let B₂ := unitVelocityDerivBound 2 * (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ (9 / 2 : ℝ)
    |((V₀ (u + t • h)).onReal z - (V₀ u).onReal z) / t - ((fderiv ℝ V₀ u) h).onReal z| ≤
      B₂ * ‖h‖ ^ 2 * t := by
  intro V₀ B₂
  have hB₂_nn : 0 ≤ B₂ := by
    have := unitVelocityDerivBound_nonneg 2
    positivity
  have hAnalOn := (unitVelocityOp_analytic_and_deriv_bound hσ₀ hσ₁ hM L T).1
  let γ : ℝ → LineHolderProfile 1 σ := fun s => fderiv ℝ V₀ (u + s • h) h
  have hDeriv1 : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt γ ((iteratedFDeriv ℝ 2 V₀ (u + s • h)) ![h, h]) s := fun s hs => by
    have hFdAn : AnalyticAt ℝ (fderiv ℝ V₀) (u + s • h) := (hAnalOn _ (hSeg s hs)).fderiv
    have hLine : HasDerivAt (fun ξ : ℝ => u + ξ • h) h s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const h).const_add u
    have h1 : HasDerivAt (fun ξ : ℝ => fderiv ℝ V₀ (u + ξ • h))
        (fderiv ℝ (fderiv ℝ V₀) (u + s • h) h) s := by
      simpa only [Function.comp_def] using hFdAn.differentiableAt.hasFDerivAt.comp_hasDerivAt s hLine
    have h2 : HasDerivAt γ ((fderiv ℝ (fderiv ℝ V₀) (u + s • h) h) h) s := by
      have hClm := h1.clm_apply (hasDerivAt_const s h)
      rw [map_zero, add_zero] at hClm
      exact hClm
    rw [iteratedFDeriv_two_apply]
    exact h2
  have hBound1 : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖(iteratedFDeriv ℝ 2 V₀ (u + s • h)) ![h, h]‖ ≤ B₂ * ‖h‖ ^ 2 := fun s hs => by
    have hD2 := unitVelocityOp_deriv_bound_explicit hσ₀ hσ₁ hM L T (m := 2) (by norm_num) (hSeg s hs)
    have hD2' : ‖iteratedFDeriv ℝ 2 V₀ (u + s • h)‖ ≤ B₂ := by
      convert hD2 using 2; norm_num
    have hProd : (∏ i : Fin 2, ‖![h, h] i‖) = ‖h‖ ^ 2 := by
      rw [Fin.prod_univ_two]; change ‖h‖ * ‖h‖ = _; ring
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul hD2' hProd.le (by positivity) hB₂_nn)
  have hDiff1 : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖γ s - γ 0‖ ≤ (B₂ * ‖h‖ ^ 2) * t := fun s hs => by
    have hMVT1 := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
      (fun ξ hξ => (hDeriv1 ξ hξ).differentiableAt)
      (fun ξ hξ => by rw [(hDeriv1 ξ hξ).deriv]; exact hBound1 ξ hξ)
      ⟨le_rfl, ht.le⟩ hs
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hMVT1
    exact hMVT1.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  let ψ : ℝ → LineHolderProfile 1 σ := fun s => V₀ (u + s • h) - V₀ u - s • γ 0
  have hDeriv2 : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt ψ (γ s - γ 0) s := fun s hs => by
    have hVAn : AnalyticAt ℝ V₀ (u + s • h) := hAnalOn _ (hSeg s hs)
    have hLine : HasDerivAt (fun ξ : ℝ => u + ξ • h) h s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const h).const_add u
    have hV : HasDerivAt (fun ξ : ℝ => V₀ (u + ξ • h)) (γ s) s := by
      simpa only [Function.comp_def] using hVAn.differentiableAt.hasFDerivAt.comp_hasDerivAt s hLine
    have hL : HasDerivAt (fun ξ : ℝ => ξ • γ 0) (γ 0) s := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const (γ 0)
    exact (hV.sub (hasDerivAt_const s (V₀ u))).sub hL |>.congr_deriv (by rw [sub_zero])
  have hMVT2 := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hDeriv2 s hs).differentiableAt)
    (fun s hs => by rw [(hDeriv2 s hs).deriv]; exact hDiff1 s hs)
    ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]; rw [zero_smul, add_zero, sub_self, zero_smul, sub_zero]
  rw [hψ0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_pos ht] at hMVT2
  have hEval := (LineHolderProfile.abs_apply_le (ψ t) z).trans hMVT2
  have hEqEval : (ψ t).onReal z =
      (V₀ (u + t • h)).onReal z - (V₀ u).onReal z - t * ((fderiv ℝ V₀ u) h).onReal z := by
    change (V₀ (u + t • h) - V₀ u - t • fderiv ℝ V₀ (u + 0 • h) h).onReal z = _
    rw [zero_smul, add_zero]
    rfl
  rw [hEqEval] at hEval
  have hDiv := div_le_div_of_nonneg_right hEval ht.le
  have hDiv2 : |((V₀ (u + t • h)).onReal z - (V₀ u).onReal z) / t - ((fderiv ℝ V₀ u) h).onReal z| ≤
      (B₂ * ‖h‖ ^ 2 * t * t) / t := by
    have hSimp : ((V₀ (u + t • h)).onReal z - (V₀ u).onReal z - t * ((fderiv ℝ V₀ u) h).onReal z) / t =
        ((V₀ (u + t • h)).onReal z - (V₀ u).onReal z) / t - ((fderiv ℝ V₀ u) h).onReal z := by
      rw [sub_div, mul_div_cancel_left₀ _ ht.ne']
    rw [← hSimp, abs_div, abs_of_pos ht]
    exact hDiv
  have hRhs : (B₂ * ‖h‖ ^ 2 * t * t) / t = B₂ * ‖h‖ ^ 2 * t := by
    rw [mul_div_assoc, div_self ht.ne', mul_one]
  exact hDiv2.trans_eq hRhs

private lemma tendsto_fderiv_unitVelocityOp_of_C2 {σ M : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ)
    {u : ℕ → WindowPerturbation σ M} {u₀ : WindowPerturbation σ M}
    {h : ℕ → WindowPerturbation σ M} {h₀ : WindowPerturbation σ M}
    (huBall : u₀ ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (commRadiusConst L.C) M))
    (hu_le : ∀ n, ‖u n‖ ≤ ‖u₀‖)
    (hh_le : ∃ B_h, ∀ n, ‖h n‖ ≤ B_h)
    (hu0 : ∀ z, Filter.Tendsto (fun n => (u n).onReal z) Filter.atTop (nhds (u₀.onReal z)))
    (hu1 : ∀ z, Filter.Tendsto (fun n => deriv (u n).onReal z) Filter.atTop (nhds (deriv u₀.onReal z)))
    (hu2 : ∀ z, Filter.Tendsto (fun n => deriv (deriv (u n).onReal) z) Filter.atTop
      (nhds (deriv (deriv u₀.onReal) z)))
    (hh0 : ∀ z, Filter.Tendsto (fun n => (h n).onReal z) Filter.atTop (nhds (h₀.onReal z)))
    (hh1 : ∀ z, Filter.Tendsto (fun n => deriv (h n).onReal z) Filter.atTop (nhds (deriv h₀.onReal z)))
    (hh2 : ∀ z, Filter.Tendsto (fun n => deriv (deriv (h n).onReal) z) Filter.atTop
      (nhds (deriv (deriv h₀.onReal) z))) (z : ℝ) :
    let V₀ := unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T
    Filter.Tendsto (fun n => ((fderiv ℝ V₀ (u n)) (h n)).onReal z)
      Filter.atTop (nhds (((fderiv ℝ V₀ u₀) h₀).onReal z)) := by
  intro V₀
  obtain ⟨B_h0, hB_h0⟩ := hh_le
  let B_h := max B_h0 (max ‖h₀‖ 1)
  have hBh_nn : 0 < B_h := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hh_bd : ∀ n, ‖h n‖ ≤ B_h := fun n => (hB_h0 n).trans (le_max_left _ _)
  have hh0_bd : ‖h₀‖ ≤ B_h := (le_max_left _ _).trans (le_max_right _ _)
  have hu0_norm : ‖u₀‖ < perturbationRadius (commRadiusConst L.C) M := by
    rw [Metric.mem_ball, dist_zero_right] at huBall
    exact huBall
  let rC := perturbationRadius (commRadiusConst L.C) M
  let B₂ := unitVelocityDerivBound 2 * (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ (9 / 2 : ℝ)
  have hB₂_nn : 0 ≤ B₂ := by
    have := unitVelocityDerivBound_nonneg 2
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let t := min ((rC - ‖u₀‖) / (2 * B_h)) (ε / (4 * (B₂ * B_h ^ 2 + 1)))
  have ht : 0 < t := lt_min (div_pos (sub_pos.mpr hu0_norm) (by positivity))
    (div_pos hε (by positivity))
  have ht_rC : t * B_h ≤ (rC - ‖u₀‖) / 2 := by
    calc
      t * B_h ≤ ((rC - ‖u₀‖) / (2 * B_h)) * B_h := mul_le_mul_of_nonneg_right (min_le_left _ _) hBh_nn.le
      _ = (rC - ‖u₀‖) / 2 := by
        rw [mul_comm (2 : ℝ) B_h, ← div_div, div_right_comm, div_mul_cancel₀ _ hBh_nn.ne']
  have hTail : B₂ * B_h ^ 2 * t < ε / 3 := by
    have ht_le : t ≤ ε / (4 * (B₂ * B_h ^ 2 + 1)) := min_le_right _ _
    have h1 : B₂ * B_h ^ 2 * t ≤ B₂ * B_h ^ 2 * (ε / (4 * (B₂ * B_h ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left ht_le (by positivity)
    have h2 : B₂ * B_h ^ 2 * (ε / (4 * (B₂ * B_h ^ 2 + 1))) ≤ ε / 4 := by
      have hp : 0 < B₂ * B_h ^ 2 + 1 := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hSeg_n : ∀ n, ∀ s ∈ Set.Icc (0 : ℝ) t,
      u n + s • h n ∈ Metric.ball (0 : WindowPerturbation σ M) rC := fun n s hs => by
    rw [Metric.mem_ball, dist_zero_right]
    have hsB : |s| * ‖h n‖ ≤ t * B_h := by
      rw [abs_of_nonneg hs.1]
      exact mul_le_mul hs.2 (hh_bd n) (norm_nonneg _) ht.le
    calc
      ‖u n + s • h n‖ ≤ ‖u n‖ + ‖s • h n‖ := norm_add_le _ _
      _ = ‖u n‖ + |s| * ‖h n‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖u₀‖ + t * B_h := add_le_add (hu_le n) hsB
      _ ≤ ‖u₀‖ + (rC - ‖u₀‖) / 2 := add_le_add_right ht_rC _
      _ < rC := by linarith
  have hSeg_0 : ∀ s ∈ Set.Icc (0 : ℝ) t,
      u₀ + s • h₀ ∈ Metric.ball (0 : WindowPerturbation σ M) rC := fun s hs => by
    rw [Metric.mem_ball, dist_zero_right]
    have hsB : |s| * ‖h₀‖ ≤ t * B_h := by
      rw [abs_of_nonneg hs.1]
      exact mul_le_mul hs.2 hh0_bd (norm_nonneg _) ht.le
    calc
      ‖u₀ + s • h₀‖ ≤ ‖u₀‖ + ‖s • h₀‖ := norm_add_le _ _
      _ = ‖u₀‖ + |s| * ‖h₀‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖u₀‖ + t * B_h := add_le_add_right hsB _
      _ ≤ ‖u₀‖ + (rC - ‖u₀‖) / 2 := add_le_add_right ht_rC _
      _ < rC := by linarith
  have hBall_rOp : ∀ {w : WindowPerturbation σ M},
      w ∈ Metric.ball (0 : WindowPerturbation σ M) rC →
      w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) :=
    fun hw => Metric.ball_subset_ball (perturbationRadius_commRadiusConst_le_rOp L.C (by linarith)) hw
  have hQ_n : ∀ n, |((V₀ (u n + t • h n)).onReal z - (V₀ (u n)).onReal z) / t -
      ((fderiv ℝ V₀ (u n)) (h n)).onReal z| < ε / 3 := fun n => by
    have hLe := fderiv_unitVelocityOp_taylor_quotient_bound hσ₀ hσ₁ hM L T ht
      (fun s hs => hBall_rOp (hSeg_n n s hs)) z
    have hB_le : B₂ * ‖h n‖ ^ 2 * t ≤ B₂ * B_h ^ 2 * t := by
      have hh := hh_bd n
      gcongr
    exact (hLe.trans hB_le).trans_lt hTail
  have hQ_0 : |((V₀ (u₀ + t • h₀)).onReal z - (V₀ u₀).onReal z) / t -
      ((fderiv ℝ V₀ u₀) h₀).onReal z| < ε / 3 := by
    have hLe := fderiv_unitVelocityOp_taylor_quotient_bound hσ₀ hσ₁ hM L T ht
      (fun s hs => hBall_rOp (hSeg_0 s hs)) z
    have hB_le : B₂ * ‖h₀‖ ^ 2 * t ≤ B₂ * B_h ^ 2 * t := by gcongr
    exact (hLe.trans hB_le).trans_lt hTail
  have huBall_n : ∀ n, u n ∈ Metric.ball (0 : WindowPerturbation σ M) rC := fun n => by
    have := hSeg_n n 0 ⟨le_rfl, ht.le⟩
    rwa [zero_smul, add_zero] at this
  have hT_base : Filter.Tendsto (fun n => (V₀ (u n)).onReal z) Filter.atTop (nhds ((V₀ u₀).onReal z)) :=
    unitVelocityOp_tendsto_pointwise_of_C2 hσ₀ hσ₁ hM L T huBall_n huBall hu0 hu1 hu2 z
  have hT_plus : Filter.Tendsto (fun n => (V₀ (u n + t • h n)).onReal z) Filter.atTop
      (nhds ((V₀ (u₀ + t • h₀)).onReal z)) := by
    refine unitVelocityOp_tendsto_pointwise_of_C2 hσ₀ hσ₁ hM L T
      (fun n => hSeg_n n t ⟨ht.le, le_rfl⟩) (hSeg_0 t ⟨ht.le, le_rfl⟩) ?_ ?_ ?_ z
    · intro ζ; exact (hu0 ζ).add ((tendsto_const_nhds (x := t)).mul (hh0 ζ))
    · intro ζ
      have hd_add : ∀ a b : WindowPerturbation σ M,
          deriv (a + t • b).onReal ζ = deriv a.onReal ζ + t * deriv b.onReal ζ := fun a b => by
        have hEqF : (a + t • b).onReal = a.onReal + t • b.onReal := rfl
        have haDiff : DifferentiableAt ℝ a.onReal ζ := a.val.contDiff.differentiable (by norm_num) ζ
        have hbDiff : DifferentiableAt ℝ b.onReal ζ := b.val.contDiff.differentiable (by norm_num) ζ
        rw [hEqF, deriv_add haDiff (hbDiff.const_smul t), deriv_const_smul _ hbDiff, smul_eq_mul]
      simp_rw [hd_add]
      exact (hu1 ζ).add ((tendsto_const_nhds (x := t)).mul (hh1 ζ))
    · intro ζ
      have hd2_add : ∀ a b : WindowPerturbation σ M,
          deriv (deriv (a + t • b).onReal) ζ =
            deriv (deriv a.onReal) ζ + t * deriv (deriv b.onReal) ζ := fun a b => by
        have hEqF : (a + t • b).onReal = a.onReal + t • b.onReal := rfl
        have haCD : ContDiffAt ℝ 2 a.onReal ζ := a.val.contDiff.contDiffAt
        have hbCD : ContDiffAt ℝ 2 b.onReal ζ := b.val.contDiff.contDiffAt
        have htbCD : ContDiffAt ℝ 2 (t • b.onReal) ζ := hbCD.const_smul t
        rw [← iteratedDeriv_one, ← iteratedDeriv_succ', hEqF,
          show (1 + 1 : ℕ) = 2 from rfl,
          iteratedDeriv_add haCD htbCD,
          iteratedDeriv_const_smul hbCD, iteratedDeriv_succ', iteratedDeriv_one,
          iteratedDeriv_succ', iteratedDeriv_one, smul_eq_mul]
      simp_rw [hd2_add]
      exact (hu2 ζ).add ((tendsto_const_nhds (x := t)).mul (hh2 ζ))
  have hQuot : Filter.Tendsto
      (fun n => ((V₀ (u n + t • h n)).onReal z - (V₀ (u n)).onReal z) / t) Filter.atTop
      (nhds (((V₀ (u₀ + t • h₀)).onReal z - (V₀ u₀).onReal z) / t)) :=
    (hT_plus.sub hT_base).div_const t
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hQuot (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  let qn := ((V₀ (u n + t • h n)).onReal z - (V₀ (u n)).onReal z) / t
  let q0 := ((V₀ (u₀ + t • h₀)).onReal z - (V₀ u₀).onReal z) / t
  let dn := ((fderiv ℝ V₀ (u n)) (h n)).onReal z
  let d0 := ((fderiv ℝ V₀ u₀) h₀).onReal z
  have h1 : |qn - dn| < ε / 3 := hQ_n n
  have h2 : |q0 - d0| < ε / 3 := hQ_0
  have h3' : |qn - q0| < ε / 3 := h3
  have hEq : dn - d0 = (-(qn - dn) + (qn - q0)) + (q0 - d0) := by ring
  change |dn - d0| < ε
  calc
    |dn - d0| = |(-(qn - dn) + (qn - q0)) + (q0 - d0)| := by rw [hEq]
    _ ≤ |-(qn - dn) + (qn - q0)| + |q0 - d0| := abs_add_le _ _
    _ ≤ (|-(qn - dn)| + |qn - q0|) + |q0 - d0| := add_le_add (abs_add_le _ _) le_rfl
    _ = |qn - dn| + |qn - q0| + |q0 - d0| := by rw [abs_neg]
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h3') h2
    _ = ε := by ring

private lemma mollifySupported_c2_tendsto {σ M : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 0 ≤ M)
    (g : LineSupportedHolderProfile 2 σ M) :
    let δ : ℕ → ℝ := fun n => 1 / (4 * ((n : ℝ) + 1))
    let gSeq : ℕ → WindowPerturbation σ M := fun n =>
      embedToWindow hσ₀.le hσ₁.le (by
        have hδ : 0 < δ n := by positivity
        have h1 : δ n ≤ 1 / 4 := by
          dsimp only [δ]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith)
        (mollifySupportedHolder hσ₀.le hσ₁.le hM (by positivity : 0 < δ n) g)
    let gE : WindowPerturbation σ M :=
      embedToWindow hσ₀.le hσ₁.le (by linarith : M ≤ M + 1) g
    (∀ n, ‖gSeq n‖ ≤ ‖gE‖) ∧
    (∀ z, Filter.Tendsto (fun n => (gSeq n).onReal z) Filter.atTop (nhds (gE.onReal z))) ∧
    (∀ z, Filter.Tendsto (fun n => deriv (gSeq n).onReal z) Filter.atTop (nhds (deriv gE.onReal z))) ∧
    (∀ z, Filter.Tendsto (fun n => deriv (deriv (gSeq n).onReal) z) Filter.atTop
      (nhds (deriv (deriv gE.onReal) z))) := by
  intro δ gSeq gE
  have hδPos : ∀ n, 0 < δ n := fun n => by positivity
  have hδLe : ∀ n, δ n ≤ 1 := fun n => by
    dsimp only [δ]
    rw [div_le_one (by positivity)]
    linarith
  have hOn : ∀ n, (gSeq n).onReal = mollifyReal (δ n) g.onReal := fun n => funext fun z => by
    dsimp only [gSeq]
    rw [embedToWindow_onReal, mollifySupportedHolder_onReal]
  have hgE_on : gE.onReal = g.onReal := funext (embedToWindow_onReal _ _ _ g)
  have hPow0 : Filter.Tendsto δ Filter.atTop (nhds (0 : ℝ)) := by
    have hMul : Filter.Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hComp := tendsto_inv_atTop_zero.comp hMul
    simpa only [δ, one_div, Function.comp_def] using hComp
  have hPowSigma : Filter.Tendsto (fun n => δ n ^ σ) Filter.atTop (nhds (0 : ℝ)) := by
    have hComp := (Real.continuousAt_rpow_const 0 σ (Or.inr hσ₀.le)).tendsto.comp hPow0
    simpa only [Function.comp_def, Real.zero_rpow hσ₀.ne'] using hComp
  refine ⟨fun n => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · dsimp only [gSeq, gE]
    rw [norm_embedToWindow, norm_embedToWindow]
    exact norm_mollifySupportedHolder_le hσ₀.le hσ₁.le hM (hδPos n) g
  · rw [hgE_on]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa only [zero_mul] using hPow0.mul_const ‖g.val‖))
    rw [hOn n, Real.norm_eq_abs]
    exact (c2_mollifyLineHolder_two_sub_le hσ₀.le hσ₁.le (hδPos n) (hδLe n) g.val).1 z
  · rw [hgE_on]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa only [zero_mul] using hPow0.mul_const ‖g.val‖))
    rw [hOn n, Real.norm_eq_abs]
    have hEqD : deriv (mollifyReal (δ n) g.onReal) z - deriv g.onReal z =
        deriv (mollifyReal (δ n) g.onReal - g.onReal) z := by
      have hM2 : ContDiff ℝ 2 (mollifyReal (δ n) g.onReal) := by
        rw [← hOn n]; exact (gSeq n).val.contDiff
      exact (deriv_sub (hM2.differentiable (by norm_num) z)
        (g.val.contDiff.differentiable (by norm_num) z)).symm
    rw [hEqD]
    exact (c2_mollifyLineHolder_two_sub_le hσ₀.le hσ₁.le (hδPos n) (hδLe n) g.val).2.1 z
  · rw [hgE_on]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa only [zero_mul] using hPowSigma.mul_const ‖g.val‖))
    rw [hOn n, Real.norm_eq_abs]
    have hM2 : ContDiff ℝ 2 (mollifyReal (δ n) g.onReal) := by
      rw [← hOn n]; exact (gSeq n).val.contDiff
    have hEqD2 : deriv (deriv (mollifyReal (δ n) g.onReal)) z - deriv (deriv g.onReal) z =
        iteratedDeriv 2 (mollifyReal (δ n) g.onReal - g.onReal) z := by
      have h2L : deriv (deriv (mollifyReal (δ n) g.onReal)) z =
          iteratedDeriv 2 (mollifyReal (δ n) g.onReal) z := by
        rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
      have h2R : deriv (deriv g.onReal) z = iteratedDeriv 2 g.onReal z := by
        rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
      rw [h2L, h2R]
      exact (iteratedDeriv_sub (hM2.contDiffAt) (g.val.contDiff.contDiffAt)).symm
    rw [hEqD2]
    exact (c2_mollifyLineHolder_two_sub_le hσ₀.le hσ₁.le (hδPos n) (hδLe n) g.val).2.2 z

/-- Explicit commutator bound for `fderiv ℝ (unitVelocityOp ∘ embedWindowPerturbation) w f -
fderiv ℝ (unitVelocityOp ∘ embedWindowPerturbation) 0 f` in `LineHolderProfile 0 σ`. -/
theorem unitVelocityOp_commutator_bound_explicit :
    ∃ (C_comm p_comm : ℝ), 0 < C_comm ∧ 0 ≤ p_comm ∧
      ∀ {σ M : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
        (L : LinearCylinderInverse σ M) (T : ℝ)
        (w : LineSupportedHolderProfile 2 σ M)
        (hw : embedWindowPerturbation hσ₀.le hσ₁.le (by linarith) w ∈
          Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (commRadiusConst L.C) M))
        (w₃ : LineHolderProfile 3 σ) (hw₃ : w₃.onReal = w.onReal)
        (f : LineSupportedHolderProfile 2 σ M) (f₁ : LineHolderProfile 1 σ) (hf₁ : f₁.onReal = f.onReal),
        let V : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ :=
          fun u => unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T
            (embedWindowPerturbation hσ₀.le hσ₁.le (by linarith) u)
        ‖lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V w) f) -
          lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V 0) f)‖ ≤
          C_comm * (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ p_comm * ‖w₃‖ * ‖f₁‖ := by
  obtain ⟨C_cp, hC_cp_pos, hSplit⟩ := compactPrimitive_split_profiles
  let C_2 := unitVelocityDerivBound 2
  have hC_2_nn : 0 ≤ C_2 := unitVelocityDerivBound_nonneg 2
  refine ⟨37 * C_cp * C_2 + 1, 11 / 2, by positivity, by norm_num, ?_⟩
  intro σ M hσ₀ hσ₁ hM L T w hw w₃ hw₃ f f₁ hf₁ V
  let E : LineSupportedHolderProfile 2 σ M →L[ℝ] WindowPerturbation σ M :=
    embedWindowPerturbation hσ₀.le hσ₁.le (by linarith)
  let V₀ : WindowPerturbation σ M → LineHolderProfile 1 σ :=
    unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T
  have hw_rOp : E w ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) :=
    Metric.ball_subset_ball (perturbationRadius_commRadiusConst_le_rOp L.C (by linarith)) hw
  have h0_rOp : (0 : WindowPerturbation σ M) ∈
      Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) :=
    Metric.mem_ball_self (mul_pos (rOpConst_pos L.C) (Real.rpow_pos_of_pos (by linarith) _))
  have hAnalOn := (unitVelocityOp_analytic_and_deriv_bound hσ₀ hσ₁ hM L T).1
  have hfderiv_eq : ∀ (u : LineSupportedHolderProfile 2 σ M) (g : LineSupportedHolderProfile 2 σ M),
      E u ∈ Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) →
      (fderiv ℝ V u) g = (fderiv ℝ V₀ (E u)) (E g) := fun u g hu => by
    have hV₀D : HasFDerivAt V₀ (fderiv ℝ V₀ (E u)) (E u) :=
      (hAnalOn (E u) hu).differentiableAt.hasFDerivAt
    have hComp : HasFDerivAt V ((fderiv ℝ V₀ (E u)).comp E) u :=
      hV₀D.comp u E.hasFDerivAt
    rw [hComp.fderiv]
    rfl
  obtain ⟨G, b, hDecomp, hG_bd, hb_bd⟩ := hSplit hσ₀.le hσ₁.le hM f f₁ hf₁
  let G' : LineSupportedHolderProfile 2 σ M := f - b
  have hG'_onReal : G'.onReal = deriv G.onReal := funext fun z => by
    change f.onReal z - b.onReal z = deriv G.onReal z
    linarith [hDecomp z]
  have hf_eq : f = G' + b := (sub_add_cancel f b).symm
  let B₂ : ℝ := C_2 * (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ (9 / 2 : ℝ)
  have hB₂_nn : 0 ≤ B₂ := by positivity
  have hW_bd : ‖E w‖ ≤ 5 * ‖w₃‖ := by
    change ‖embedWindowPerturbation hσ₀.le hσ₁.le (by linarith) w‖ ≤ 5 * ‖w₃‖
    rw [show ‖embedWindowPerturbation hσ₀.le hσ₁.le (by linarith) w‖ = ‖w‖ from rfl]
    exact norm_window_le_five_mul_three hσ₀.le hσ₁.le w w₃ hw₃
  have hMpow : (1 + M) ^ (9 / 2 : ℝ) * (1 + M) = (1 + M) ^ (11 / 2 : ℝ) := by
    calc
      (1 + M) ^ (9 / 2 : ℝ) * (1 + M)
          = (1 + M) ^ (9 / 2 : ℝ) * (1 + M) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (1 + M) ^ ((9 / 2 : ℝ) + 1) := (Real.rpow_add (by linarith) _ _).symm
      _ = (1 + M) ^ (11 / 2 : ℝ) := by norm_num
  have hb_piece : ‖lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V₀ (E w)) (E b) -
        (fderiv ℝ V₀ 0) (E b))‖ ≤
      (15 * C_cp * C_2) * (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ (11 / 2 : ℝ) * ‖w₃‖ * ‖f₁‖ := by
    have h1 := norm_lineHolder1To0_le hσ₀.le hσ₁.le ((fderiv ℝ V₀ (E w)) (E b) - (fderiv ℝ V₀ 0) (E b))
    have h2 := norm_fderiv_unitVelocityOp_sub_zero_le hσ₀ hσ₁ hM L T hw_rOp (E b)
    have hbE : ‖E b‖ ≤ C_cp * (1 + M) * ‖f₁‖ := by
      change ‖b‖ ≤ _; exact hb_bd
    have h3 : B₂ * ‖E w‖ * ‖E b‖ ≤
        (5 * C_cp * C_2) * (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ (11 / 2 : ℝ) * ‖w₃‖ * ‖f₁‖ := by
      calc
        B₂ * ‖E w‖ * ‖E b‖
            ≤ B₂ * (5 * ‖w₃‖) * (C_cp * (1 + M) * ‖f₁‖) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hW_bd hB₂_nn) hbE (norm_nonneg _)
                (by positivity)
        _ = (5 * C_cp * C_2) * (1 + |T|) * (max 1 L.C) ^ 3 *
              ((1 + M) ^ (9 / 2 : ℝ) * (1 + M)) * ‖w₃‖ * ‖f₁‖ := by dsimp only [B₂]; ring
        _ = _ := by rw [hMpow]
    linarith
  let δ : ℕ → ℝ := fun n => 1 / (4 * ((n : ℝ) + 1))
  have hδPos : ∀ n, 0 < δ n := fun n => by positivity
  have hδLe : ∀ n, δ n ≤ 1 / 4 := fun n => by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hRM : ∀ n, (M + δ n) + 1 / 4 ≤ M + 1 := fun n => by linarith [hδLe n]
  let w_δ : ∀ n, LineSupportedHolderProfile 2 σ (M + δ n) := fun n =>
    mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) w
  let G_δ : ∀ n, LineSupportedHolderProfile 2 σ (M + δ n) := fun n =>
    mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) G
  let w_δE : ℕ → WindowPerturbation σ M := fun n =>
    embedToWindow hσ₀.le hσ₁.le (by linarith [hRM n]) (w_δ n)
  let G_δE : ℕ → WindowPerturbation σ M := fun n =>
    embedToWindow hσ₀.le hσ₁.le (by linarith [hRM n]) (G_δ n)
  let w'_δ : ℕ → WindowPerturbation σ M := fun n =>
    derivWindow hσ₀.le hσ₁.le (by linarith [hRM n]) (w_δ n)
      (contDiff_mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) w 4)
      ((exists_jet_bound_mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) w 4).imp fun _ h => h.2)
  let G'_δ : ℕ → WindowPerturbation σ M := fun n =>
    derivWindow hσ₀.le hσ₁.le (by linarith [hRM n]) (G_δ n)
      (contDiff_mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) G 4)
      ((exists_jet_bound_mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) G 4).imp fun _ h => h.2)
  have hw_δBall : ∀ n, w_δE n ∈
      Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) := fun n => by
    rw [Metric.mem_ball, dist_zero_right]
    have hw_norm : ‖w_δE n‖ ≤ ‖E w‖ := by
      dsimp only [w_δE, w_δ, E]
      rw [norm_embedToWindow]
      exact norm_mollifySupportedHolder_le hσ₀.le hσ₁.le (by linarith) (hδPos n) w
    have hwLt : ‖E w‖ < perturbationRadius (rOpConst L.C) M := by
      simpa only [Metric.mem_ball, dist_zero_right] using hw_rOp
    exact hw_norm.trans_lt hwLt
  have hw_δSmall : ∀ n, ‖w_δ n‖ < 1 / 56 := fun n => by
    have h1 : ‖w_δ n‖ ≤ ‖w‖ := norm_mollifySupportedHolder_le hσ₀.le hσ₁.le (by linarith) (hδPos n) w
    have hwLt : ‖w‖ < perturbationRadius (commRadiusConst L.C) M := by
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact hw
    exact (h1.trans_lt hwLt).trans (perturbationRadius_commRadiusConst_lt_small hM)
  have hD_seq_bd : ∀ n, ‖lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V₀ (w_δE n)) (G'_δ n) -
        (fderiv ℝ V₀ 0) (G'_δ n))‖ ≤
      (22 * C_cp * C_2) * (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ (11 / 2 : ℝ) * ‖w₃‖ * ‖f₁‖ := by
    intro n
    have hId_w := fun z => smooth_fderiv_deriv_identity hσ₀ hσ₁ hM (hRM n) L T
      (contDiff_mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) w 4)
      ((exists_jet_bound_mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) w 4).imp fun _ h => h.2)
      (contDiff_mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) G 4)
      ((exists_jet_bound_mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) G 4).imp fun _ h => h.2)
      (by simpa only [w_δE] using hw_δBall n) (hw_δSmall n) z
    have h0_4 : ContDiff ℝ 4 (0 : LineSupportedHolderProfile 2 σ (M + δ n)).onReal := by
      change ContDiff ℝ 4 (0 : ℝ → ℝ); exact contDiff_const
    have hB0_4 : ∃ C, ∀ j ≤ 4, ∀ z : ℝ,
        |iteratedDeriv j (0 : LineSupportedHolderProfile 2 σ (M + δ n)).onReal z| ≤ C :=
      ⟨0, fun j _ z => by
        change |iteratedDeriv j (0 : ℝ → ℝ) z| ≤ 0
        simp⟩
    have h0E : embedToWindow hσ₀.le hσ₁.le (by linarith [hRM n] : M + δ n ≤ M + 1)
        (0 : LineSupportedHolderProfile 2 σ (M + δ n)) = 0 := by
      refine Subtype.ext (lineHolder_eq_of_onReal (funext fun x => ?_))
      change (embedToWindow hσ₀.le hσ₁.le (by linarith [hRM n] : M + δ n ≤ M + 1)
        (0 : LineSupportedHolderProfile 2 σ (M + δ n))).onReal x = _
      rw [embedToWindow_onReal]; rfl
    have hId_0 := fun z => smooth_fderiv_deriv_identity hσ₀ hσ₁ hM (hRM n) L T
      h0_4 hB0_4
      (contDiff_mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) G 4)
      ((exists_jet_bound_mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) G 4).imp fun _ h => h.2)
      (by rw [h0E]; exact h0_rOp) (by norm_num) z
    let Φ := (fderiv ℝ V₀ (w_δE n)) (G_δE n) - (fderiv ℝ V₀ 0) (G_δE n)
    let Ψ := (iteratedFDeriv ℝ 2 V₀ (w_δE n)) ![w'_δ n, G_δE n]
    obtain ⟨Φ', hΦ'on, hΦ'bd⟩ := norm_lineHolder0_deriv_le hσ₀.le hσ₁.le Φ
    have hLHS_eq : lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V₀ (w_δE n)) (G'_δ n) -
          (fderiv ℝ V₀ 0) (G'_δ n)) =
        Φ' - lineHolder1To0 hσ₀.le hσ₁.le Ψ := by
      refine lineHolder_eq_of_onReal (funext fun z => ?_)
      rw [lineHolder1To0_onReal]
      change ((fderiv ℝ V₀ (w_δE n)) (G'_δ n)).onReal z - ((fderiv ℝ V₀ 0) (G'_δ n)).onReal z =
        Φ'.onReal z - (lineHolder1To0 hσ₀.le hσ₁.le Ψ).onReal z
      rw [hΦ'on, lineHolder1To0_onReal]
      have hIw := hId_w z
      have hI0 := hId_0 z
      dsimp only at hIw hI0
      have h0d : derivWindow hσ₀.le hσ₁.le (show M + δ n ≤ M + 1 by linarith [hRM n])
          (0 : LineSupportedHolderProfile 2 σ (M + δ n)) h0_4 hB0_4 = 0 := by
        refine Subtype.ext (lineHolder_eq_of_onReal (funext fun x => ?_))
        change (derivWindow hσ₀.le hσ₁.le (show M + δ n ≤ M + 1 by linarith [hRM n])
          (0 : LineSupportedHolderProfile 2 σ (M + δ n)) h0_4 hB0_4).onReal x = _
        rw [derivWindow_onReal]
        change deriv (0 : ℝ → ℝ) x = 0
        simp
      rw [h0d, h0E, ContinuousMultilinearMap.map_coord_zero _ 0 rfl] at hI0
      change ((fderiv ℝ V₀ 0) (G'_δ n)).onReal z =
          deriv ((fderiv ℝ V₀ 0) (G_δE n)).onReal z - (0 : ℝ) at hI0
      rw [sub_zero] at hI0
      have hDerivSub : deriv Φ.onReal z =
          deriv ((fderiv ℝ V₀ (w_δE n)) (G_δE n)).onReal z -
            deriv ((fderiv ℝ V₀ 0) (G_δE n)).onReal z := by
        have hEqΦ : Φ.onReal = fun x =>
            ((fderiv ℝ V₀ (w_δE n)) (G_δE n)).onReal x - ((fderiv ℝ V₀ 0) (G_δE n)).onReal x := rfl
        rw [hEqΦ]
        exact deriv_sub (((fderiv ℝ V₀ (w_δE n)) (G_δE n)).contDiff.differentiable (by norm_num) z)
          (((fderiv ℝ V₀ 0) (G_δE n)).contDiff.differentiable (by norm_num) z)
      rw [hDerivSub, hIw, hI0]
      dsimp only [Ψ, w'_δ, w_δE, G_δE]
      ring
    rw [hLHS_eq]
    have hwδ_norm : ‖w_δE n‖ ≤ 5 * ‖w₃‖ := by
      have h1 : ‖w_δE n‖ ≤ ‖w‖ := by
        dsimp only [w_δE, w_δ]; rw [norm_embedToWindow]
        exact norm_mollifySupportedHolder_le hσ₀.le hσ₁.le (by linarith) (hδPos n) w
      exact h1.trans (norm_window_le_five_mul_three hσ₀.le hσ₁.le w w₃ hw₃)
    have hGδ_norm : ‖G_δE n‖ ≤ C_cp * (1 + M) * ‖f₁‖ := by
      have h1 : ‖G_δE n‖ ≤ ‖G‖ := by
        dsimp only [G_δE, G_δ]; rw [norm_embedToWindow]
        exact norm_mollifySupportedHolder_le hσ₀.le hσ₁.le (by linarith) (hδPos n) G
      exact h1.trans hG_bd
    have hw'δ_norm : ‖w'_δ n‖ ≤ 4 * ‖w₃‖ :=
      norm_deriv_mollify_three_le hσ₀.le hσ₁.le (by linarith) (hδPos n)
        (by linarith [hRM n]) w w₃ hw₃
    have hΦ_bd : ‖Φ‖ ≤ (5 * C_cp * C_2) * (1 + |T|) * (max 1 L.C) ^ 3 *
        (1 + M) ^ (11 / 2 : ℝ) * ‖w₃‖ * ‖f₁‖ := by
      have h1 := norm_fderiv_unitVelocityOp_sub_zero_le hσ₀ hσ₁ hM L T (hw_δBall n) (G_δE n)
      calc
        ‖Φ‖ ≤ B₂ * ‖w_δE n‖ * ‖G_δE n‖ := h1
        _ ≤ B₂ * (5 * ‖w₃‖) * (C_cp * (1 + M) * ‖f₁‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwδ_norm hB₂_nn) hGδ_norm (norm_nonneg _) (by positivity)
        _ = (5 * C_cp * C_2) * (1 + |T|) * (max 1 L.C) ^ 3 *
              ((1 + M) ^ (9 / 2 : ℝ) * (1 + M)) * ‖w₃‖ * ‖f₁‖ := by dsimp only [B₂]; ring
        _ = _ := by rw [hMpow]
    have hΨ_bd : ‖Ψ‖ ≤ (4 * C_cp * C_2) * (1 + |T|) * (max 1 L.C) ^ 3 *
        (1 + M) ^ (11 / 2 : ℝ) * ‖w₃‖ * ‖f₁‖ := by
      have hD2 := unitVelocityOp_deriv_bound_explicit hσ₀ hσ₁ hM L T (m := 2) (by norm_num) (hw_δBall n)
      have hD2' : ‖iteratedFDeriv ℝ 2 V₀ (w_δE n)‖ ≤ B₂ := by convert hD2 using 2; norm_num
      have hProd : (∏ i : Fin 2, ‖![w'_δ n, G_δE n] i‖) = ‖w'_δ n‖ * ‖G_δE n‖ := by
        rw [Fin.prod_univ_two]; rfl
      have h1 : ‖Ψ‖ ≤ B₂ * (‖w'_δ n‖ * ‖G_δE n‖) :=
        (ContinuousMultilinearMap.le_opNorm _ _).trans
          (mul_le_mul hD2' hProd.le (by positivity) hB₂_nn)
      calc
        ‖Ψ‖ ≤ B₂ * ((4 * ‖w₃‖) * (C_cp * (1 + M) * ‖f₁‖)) :=
          h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul hw'δ_norm hGδ_norm (norm_nonneg _) (by positivity))
            hB₂_nn)
        _ = (4 * C_cp * C_2) * (1 + |T|) * (max 1 L.C) ^ 3 *
              ((1 + M) ^ (9 / 2 : ℝ) * (1 + M)) * ‖w₃‖ * ‖f₁‖ := by dsimp only [B₂]; ring
        _ = _ := by rw [hMpow]
    have hTri := (norm_sub_le Φ' (lineHolder1To0 hσ₀.le hσ₁.le Ψ)).trans
      (add_le_add hΦ'bd ((norm_lineHolder1To0_le hσ₀.le hσ₁.le Ψ).trans
        (mul_le_mul_of_nonneg_left hΨ_bd (by norm_num))))
    linarith
  have hG'_on_moll : ∀ n, (G'_δ n).onReal = mollifyReal (δ n) G'.onReal := fun n => funext fun z => by
    dsimp only [G'_δ, G_δ]
    rw [derivWindow_onReal, mollifySupportedHolder_onReal]
    have hBG : ∃ C, ∀ j ≤ 1, ∀ x, |iteratedDeriv j G.onReal x| ≤ C :=
      ⟨‖G.val‖, fun j hj x => G.val.abs_iteratedDeriv_le (by omega) x⟩
    have hIt := iteratedDeriv_mollifyReal_of_bounded (hδPos n)
      (G.val.contDiff.of_le (by norm_num)) hBG 1 le_rfl z
    rw [← iteratedDeriv_one]
    change iteratedDeriv 1 (mollifyReal (δ n) G.val.onReal) z = _
    rw [hIt]
    dsimp only [mollifyReal]
    congr 1; ext y; rw [iteratedDeriv_one]; congr 1; exact congrFun hG'_onReal.symm (z - y)
  have hw_lim := mollifySupported_c2_tendsto hσ₀ hσ₁ (by linarith) w
  have hG'_lim := mollifySupported_c2_tendsto hσ₀ hσ₁ (by linarith) G'
  have hG'δ_eq : ∀ n, G'_δ n = embedToWindow hσ₀.le hσ₁.le (by linarith [hRM n])
      (mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) G') := fun n => by
    refine Subtype.ext (lineHolder_eq_of_onReal (funext fun z => ?_))
    change (G'_δ n).onReal z = (embedToWindow hσ₀.le hσ₁.le (by linarith [hRM n])
      (mollifySupportedHolder hσ₀.le hσ₁.le (by linarith) (hδPos n) G')).onReal z
    rw [hG'_on_moll n, embedToWindow_onReal, mollifySupportedHolder_onReal]
  have hTend_G' : ∀ z : ℝ, Filter.Tendsto
      (fun n => (lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V₀ (w_δE n)) (G'_δ n) -
        (fderiv ℝ V₀ 0) (G'_δ n))).onReal z) Filter.atTop
      (nhds ((lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V₀ (E w)) (E G') -
        (fderiv ℝ V₀ 0) (E G'))).onReal z)) := fun z => by
    simp only [lineHolder1To0_onReal]
    change Filter.Tendsto (fun n =>
        ((fderiv ℝ V₀ (w_δE n)) (G'_δ n)).onReal z - ((fderiv ℝ V₀ 0) (G'_δ n)).onReal z)
      Filter.atTop (nhds (((fderiv ℝ V₀ (E w)) (E G')).onReal z - ((fderiv ℝ V₀ 0) (E G')).onReal z))
    have hHw_le : ∀ n, ‖w_δE n‖ ≤ ‖E w‖ := fun n => hw_lim.1 n
    have hHG_le : ∃ B_h, ∀ n, ‖G'_δ n‖ ≤ B_h := ⟨‖E G'‖, fun n => by
      rw [hG'δ_eq n]; exact hG'_lim.1 n⟩
    have hG'0 : ∀ ζ, Filter.Tendsto (fun n => (G'_δ n).onReal ζ) Filter.atTop (nhds ((E G').onReal ζ)) :=
      fun ζ => by simp_rw [hG'δ_eq]; exact hG'_lim.2.1 ζ
    have hG'1 : ∀ ζ, Filter.Tendsto (fun n => deriv (G'_δ n).onReal ζ) Filter.atTop
        (nhds (deriv (E G').onReal ζ)) := fun ζ => by
      simp_rw [hG'δ_eq]; exact hG'_lim.2.2.1 ζ
    have hG'2 : ∀ ζ, Filter.Tendsto (fun n => deriv (deriv (G'_δ n).onReal) ζ) Filter.atTop
        (nhds (deriv (deriv (E G').onReal) ζ)) := fun ζ => by
      simp_rw [hG'δ_eq]; exact hG'_lim.2.2.2 ζ
    have hT1 := tendsto_fderiv_unitVelocityOp_of_C2 hσ₀ hσ₁ hM L T hw hHw_le hHG_le
      hw_lim.2.1 hw_lim.2.2.1 hw_lim.2.2.2 hG'0 hG'1 hG'2 z
    have hT2 := tendsto_fderiv_unitVelocityOp_of_C2 hσ₀ hσ₁ hM L T
      (Metric.mem_ball_self (mul_pos (commRadiusConst_pos L.C) (Real.rpow_pos_of_pos (by linarith) _)))
      (fun _ => le_rfl) hHG_le
      (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
      hG'0 hG'1 hG'2 z
    exact hT1.sub hT2
  have hG'_piece : ‖lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V₀ (E w)) (E G') -
        (fderiv ℝ V₀ 0) (E G'))‖ ≤
      (22 * C_cp * C_2) * (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ (11 / 2 : ℝ) * ‖w₃‖ * ‖f₁‖ :=
    norm_lineHolder0_le_of_tendsto hσ₀.le (by positivity) hD_seq_bd hTend_G'
  have hTotalEq : lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V w) f) -
        lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V 0) f) =
      lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V₀ (E w)) (E G') - (fderiv ℝ V₀ 0) (E G')) +
        lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V₀ (E w)) (E b) - (fderiv ℝ V₀ 0) (E b)) := by
    have hfE : E f = E G' + E b := by rw [← map_add, ← hf_eq]
    rw [hfderiv_eq w f hw_rOp, hfderiv_eq 0 f h0_rOp, map_zero E, hfE,
      map_add (fderiv ℝ V₀ (E w)), map_add (fderiv ℝ V₀ 0),
      map_add (lineHolder1To0 hσ₀.le hσ₁.le), map_add (lineHolder1To0 hσ₀.le hσ₁.le),
      map_sub (lineHolder1To0 hσ₀.le hσ₁.le), map_sub (lineHolder1To0 hσ₀.le hσ₁.le)]
    abel
  rw [hTotalEq]
  refine (norm_add_le _ _).trans ?_
  have hAdd := add_le_add hG'_piece hb_piece
  have hPowGe : (37 * C_cp * C_2) * (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ (11 / 2 : ℝ) * ‖w₃‖ * ‖f₁‖ ≤
      (37 * C_cp * C_2 + 1) * (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ (11 / 2 : ℝ) * ‖w₃‖ * ‖f₁‖ := by
    have hnn : 0 ≤ (1 + |T|) * (max 1 L.C) ^ 3 * (1 + M) ^ (11 / 2 : ℝ) * ‖w₃‖ * ‖f₁‖ := by positivity
    nlinarith
  linarith

/-- Uniform commutator bound for `unitVelocityOp ∘ embedWindowPerturbation` over `|T| ≤ K` and
a family of linear cylinder inverses with uniform `L.C = C_L`, matching Clause (5) of `UnitProp01At`. -/
theorem unitVelocityOp_commutator_bound
    {K σ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {C_L c₀ : ℝ} (_hCL : 0 ≤ C_L) (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ commRadiusConst C_L)
    (L_fam : ∀ {M : ℝ}, 1 ≤ M → { L : LinearCylinderInverse σ M // L.C = C_L }) :
    ∃ Cstar > (0 : ℝ), ∃ pstar : ℝ, 0 ≤ pstar ∧
      ∀ (M : ℝ) (hM : 1 ≤ M) (T : ℝ), |T| ≤ K →
        let L := (L_fam hM).1
        let V : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ :=
          fun w => unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T
            (embedWindowPerturbation hσ₀.le hσ₁.le (by linarith) w)
        ∀ (w : LineSupportedHolderProfile 2 σ M), ‖w‖ ≤ perturbationRadius c₀ M / 4 →
          ∀ w₃ : LineHolderProfile 3 σ, w₃.onReal = w.onReal →
            ∀ (f : LineSupportedHolderProfile 2 σ M) (f₁ : LineHolderProfile 1 σ),
              f₁.onReal = f.onReal →
              ‖lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V w) f) -
                lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V 0) f)‖ ≤
                (Cstar * (1 + M) ^ pstar) * ‖w₃‖ * ‖f₁‖ := by
  obtain ⟨C_comm, p_comm, hCc, hpc, hBound⟩ := unitVelocityOp_commutator_bound_explicit
  refine ⟨C_comm * (1 + K) * (max 1 C_L) ^ 3, by positivity, p_comm, hpc, ?_⟩
  intro M hM T hT L V w hw w₃ hw₃ f f₁ hf₁
  have hw_ball : embedWindowPerturbation hσ₀.le hσ₁.le (by linarith) w ∈
      Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (commRadiusConst L.C) M) := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖w‖ < perturbationRadius (commRadiusConst L.C) M
    have hrp : 0 < perturbationRadius c₀ M :=
      mul_pos hc₀ (Real.rpow_pos_of_pos (by linarith) _)
    have h1 : perturbationRadius c₀ M / 4 < perturbationRadius c₀ M := by linarith
    have h2 : perturbationRadius c₀ M ≤ perturbationRadius (commRadiusConst L.C) M := by
      unfold perturbationRadius
      rw [(L_fam hM).2]
      exact mul_le_mul_of_nonneg_right hc₀_le (Real.rpow_nonneg (by linarith) _)
    exact hw.trans_lt (h1.trans_le h2)
  have hEst := hBound hσ₀ hσ₁ hM L T w hw_ball w₃ hw₃ f f₁ hf₁
  have hC : C_comm * (1 + |T|) * (max 1 L.C) ^ 3 ≤ C_comm * (1 + K) * (max 1 C_L) ^ 3 := by
    rw [(L_fam hM).2]
    gcongr
  have hRest : 0 ≤ (1 + M) ^ p_comm * ‖w₃‖ * ‖f₁‖ := by positivity
  calc
    ‖lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V w) f) -
        lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V 0) f)‖
        ≤ (C_comm * (1 + |T|) * (max 1 L.C) ^ 3) * ((1 + M) ^ p_comm * ‖w₃‖ * ‖f₁‖) := by
          simpa only [mul_assoc] using hEst
    _ ≤ (C_comm * (1 + K) * (max 1 C_L) ^ 3) * ((1 + M) ^ p_comm * ‖w₃‖ * ‖f₁‖) :=
          mul_le_mul_of_nonneg_right hC hRest
    _ = (C_comm * (1 + K) * (max 1 C_L) ^ 3 * (1 + M) ^ p_comm) * ‖w₃‖ * ‖f₁‖ := by ring

end CommutatorBound

end

end DropFormation.Manuscript.AppC.Prop01CommutatorAndRemote
