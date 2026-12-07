import DropFormation.Manuscript.AppD.Lemma02LineReciprocal
import DropFormation.Manuscript.AppD.Lemma02CylinderHolderOperator
import DropFormation.Manuscript.AppC.Prop01RemoteGraphVelocity

/-!
# The analytic closure map at fixed force

The reciprocal is pointwise. Thus remote directions of the closure come
only from the Stokes velocity and its cylinder linearization is `6 A − θ I`.
-/

namespace DropFormation.Manuscript.AppD.Lemma02FixedForceClosure

open Filter Metric Set
open scoped BigOperators ContDiff Topology
open AppC.Prop01RemoteGraphVelocity (WindowPerturbation windowGraph)
open Lemma02LineProducts Lemma02LineReciprocal

noncomputable section

/-- The closure `G(b)` used at the fixed force of the single D.2 frame. -/
def closureShape {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (θ : ℝ)
    (V : WindowPerturbation α M → LineHolderProfile 1 α) (w : WindowPerturbation α M) :
    LineHolderProfile 1 α :=
  θ • reciprocalVelocity hα₀ hα₁ w.val - reciprocalVelocity hα₀ hα₁ (0 : LineHolderProfile 2 α) + (6 : ℝ) • V w

theorem closureShape_onReal {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (θ : ℝ)
    (V : WindowPerturbation α M → LineHolderProfile 1 α) {w : WindowPerturbation α M}
    (hw : ‖w‖ < 1 / 48) (x : ℝ) :
    (closureShape hα₀ hα₁ θ V w).onReal x = θ / windowGraph 1 w x - 1 + 6 * (V w).onReal x := by
  have h₀ : ‖(0 : LineHolderProfile 2 α)‖ < 1 / 48 := by norm_num
  have hSub (f g : LineHolderProfile 1 α) : (f - g).onReal x = f.onReal x - g.onReal x :=
    (LineHolderProfile.eval x).map_sub f g
  simp only [closureShape, LineHolderProfile.add_onReal, Pi.add_apply, hSub,
    LineHolderProfile.smul_onReal, Pi.smul_apply, smul_eq_mul,
    reciprocalVelocity_onReal hα₀ hα₁ (w := w.val) hw, reciprocalVelocity_onReal hα₀ hα₁ h₀,
    LineSupportedHolderProfile.onReal, LineHolderProfile.zero_onReal, Pi.zero_apply,
    add_zero, inv_one, windowGraph, div_eq_mul_inv]

theorem analyticAt_closureShape {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (θ : ℝ)
    {V : WindowPerturbation α M → LineHolderProfile 1 α} {w : WindowPerturbation α M}
    (hw : ‖w‖ < 1 / 48) (hV : AnalyticAt ℝ V w) :
    AnalyticAt ℝ (closureShape hα₀ hα₁ θ V) w :=
  (((analyticAt_supportedReciprocal hα₀ hα₁ hw).fun_const_smul (c := θ)).sub analyticAt_const).add
    (hV.fun_const_smul (c := (6 : ℝ)))

/-- A coordinate which vanishes at the observation point makes the
entire reciprocal derivative vanish at that point. -/
theorem iteratedFDeriv_supportedReciprocal_zero_of_vanishing {α M : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {w : WindowPerturbation α M}
    (hw : ‖w‖ < 1 / 48) {n : ℕ} (v : Fin n → WindowPerturbation α M)
    (x : ℝ) (i : Fin n) (hi : (v i).onReal x = 0) :
    (iteratedFDeriv ℝ n (fun z : WindowPerturbation α M => reciprocalVelocity hα₀ hα₁ z.val)
      w v).onReal x = 0 := by
  rw [iteratedFDeriv_supportedReciprocal_onReal hα₀ hα₁ hw n v x,
    Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]

/-- Every positive closure derivative consists of the reciprocal and the
fixed-force graph-velocity derivatives. -/
theorem iteratedFDeriv_closureShape_eq {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (θ : ℝ)
    {V : WindowPerturbation α M → LineHolderProfile 1 α} {w : WindowPerturbation α M} {n : ℕ}
    (hn : 0 < n) (hw : ‖w‖ < 1 / 48) (hV : ContDiffAt ℝ n V w) :
    iteratedFDeriv ℝ n (closureShape hα₀ hα₁ θ V) w = θ •
      iteratedFDeriv ℝ n (fun z : WindowPerturbation α M => reciprocalVelocity hα₀ hα₁ z.val) w +
      (6 : ℝ) • iteratedFDeriv ℝ n V w := by
  let r : WindowPerturbation α M → LineHolderProfile 1 α := fun z => reciprocalVelocity hα₀ hα₁ z.val
  let c : WindowPerturbation α M → LineHolderProfile 1 α := fun _ => reciprocalVelocity hα₀ hα₁ 0
  have hr : ContDiffAt ℝ n r w := (analyticAt_supportedReciprocal hα₀ hα₁ hw).contDiffAt
  have hc : ContDiffAt ℝ n c w := contDiffAt_const
  have hθr : ContDiffAt ℝ n (θ • r) w := hr.const_smul θ
  have h6V : ContDiffAt ℝ n ((6 : ℝ) • V) w := hV.const_smul (6 : ℝ)
  have hSub : ContDiffAt ℝ n (θ • r - c) w := hθr.sub hc
  change iteratedFDeriv ℝ n ((θ • r - c) + (6 : ℝ) • V) w = _
  rw [iteratedFDeriv_add_apply hSub h6V, iteratedFDeriv_sub_apply hθr hc,
    iteratedFDeriv_const_smul_apply hr, iteratedFDeriv_const_smul_apply hV]
  have hZero : iteratedFDeriv ℝ n c w = 0 := by
    simp only [c, iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply]
  rw [hZero, sub_zero]

theorem norm_iteratedFDeriv_closureShape_le {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (θ : ℝ)
    {V : WindowPerturbation α M → LineHolderProfile 1 α} {w : WindowPerturbation α M} {n : ℕ}
    (hn : 0 < n) (hw : ‖w‖ ≤ 1 / 96) (hV : ContDiffAt ℝ n V w) {A : ℝ}
    (hA : ‖iteratedFDeriv ℝ n V w‖ ≤ A) :
    ‖iteratedFDeriv ℝ n (closureShape hα₀ hα₁ θ V) w‖ ≤
      |θ| * ((n.factorial : ℝ) * 48 ^ n * 2 ^ (n + 2)) + 6 * A := by
  rw [iteratedFDeriv_closureShape_eq hα₀ hα₁ θ hn (hw.trans_lt (by norm_num)) hV]
  have hSum := norm_add_le
    (θ • iteratedFDeriv ℝ n (fun z : WindowPerturbation α M => reciprocalVelocity hα₀ hα₁ z.val) w)
    ((6 : ℝ) • iteratedFDeriv ℝ n V w)
  have hLeft : ‖θ • iteratedFDeriv ℝ n (fun z : WindowPerturbation α M =>
      reciprocalVelocity hα₀ hα₁ z.val) w‖ ≤
      |θ| * ((n.factorial : ℝ) * 48 ^ n * 2 ^ (n + 2)) := by
    refine ((iteratedFDeriv ℝ n (fun z : WindowPerturbation α M =>
        reciprocalVelocity hα₀ hα₁ z.val) w).opNorm_smul_le θ).trans ?_
    simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_supportedReciprocal_le hα₀ hα₁ hw n) (abs_nonneg _)
  have hRight : ‖(6 : ℝ) • iteratedFDeriv ℝ n V w‖ ≤ 6 * A := by
    refine ((iteratedFDeriv ℝ n V w).opNorm_smul_le (6 : ℝ)).trans ?_
    simpa only [Real.norm_eq_abs, show |(6 : ℝ)| = 6 by norm_num] using
      mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 6 by norm_num)
  exact hSum.trans (add_le_add hLeft hRight)

/-- At a point where one direction vanishes, the closure inherits the
remote estimate directly from C.1(c). -/
theorem iteratedFDeriv_closureShape_onReal_of_direction_zero {α M : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (θ : ℝ) {V : WindowPerturbation α M → LineHolderProfile 1 α}
    {w : WindowPerturbation α M} {n : ℕ} (hn : 0 < n) (hw : ‖w‖ < 1 / 48)
    (hV : ContDiffAt ℝ n V w) (v : Fin n → WindowPerturbation α M)
    (x : ℝ) (i : Fin n) (hi : (v i).onReal x = 0) :
    (iteratedFDeriv ℝ n (closureShape hα₀ hα₁ θ V) w v).onReal x =
      6 * (iteratedFDeriv ℝ n V w v).onReal x := by
  rw [iteratedFDeriv_closureShape_eq hα₀ hα₁ θ hn hw hV]
  simp only [add_apply, smul_apply,
    LineHolderProfile.add_onReal, LineHolderProfile.smul_onReal, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, iteratedFDeriv_supportedReciprocal_zero_of_vanishing hα₀ hα₁ hw v x i hi,
    mul_zero, zero_add]

/-- The cylinder identity that fixes the linearized closure. -/
theorem fderiv_closureShape_atCylinder_onReal {α M : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (θ : ℝ)
    (V : WindowPerturbation α M → LineHolderProfile 1 α)
    (A : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α)
    (hV : DifferentiableAt ℝ V (0 : WindowPerturbation α M))
    (hCylinder : ∀ v : WindowPerturbation α M, fderiv ℝ V 0 v = A v.val)
    (v : WindowPerturbation α M) (x : ℝ) :
    (fderiv ℝ (closureShape hα₀ hα₁ θ V) 0 v).onReal x = 6 * (A v.val).onReal x - θ * v.onReal x := by
  have h₀ : ‖(0 : LineHolderProfile 2 α)‖ < 1 / 48 := by norm_num
  let R := reciprocalVelocity hα₀ hα₁
  let coe := (lineSupportedHolderSubmodule 2 α (M + 1)).subtypeL
  have hR := ((analyticAt_reciprocalVelocity hα₀ hα₁ h₀).differentiableAt.hasFDerivAt).comp
    (0 : WindowPerturbation α M) coe.hasFDerivAt
  have hR' : HasFDerivAt (R ∘ coe) ((fderiv ℝ R 0).comp coe) (0 : WindowPerturbation α M) := by
    simpa only [map_zero] using hR
  have hd := ((hR'.const_smul θ).sub_const (R 0)).add (hV.hasFDerivAt.const_smul (6 : ℝ))
  have hEq := DFunLike.congr_fun hd.fderiv v
  change fderiv ℝ (closureShape hα₀ hα₁ θ V) 0 v = _ at hEq
  rw [hEq]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, LineHolderProfile.add_onReal, Pi.add_apply,
    LineHolderProfile.smul_onReal, Pi.smul_apply, smul_eq_mul, hCylinder v]
  change θ * (fderiv ℝ R 0 v.val).onReal x + 6 * (A v.val).onReal x = _
  rw [fderiv_reciprocalVelocity_onReal hα₀ hα₁ h₀, LineHolderProfile.zero_onReal,
    Pi.zero_apply, add_zero, one_pow, div_one]
  change θ * -v.onReal x + 6 * (A v.val).onReal x = _
  ring

end

end DropFormation.Manuscript.AppD.Lemma02FixedForceClosure
