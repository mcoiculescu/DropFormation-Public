import DropFormation.Manuscript.AppF.Lemma06Taylor
import DropFormation.Manuscript.AppF.Prop01ParametricJets
import DropFormation.Manuscript.S02.Prop01Slab
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Time continuity of the spatial derivatives of the Taylor factor

The unit integral commutes with spatial derivatives. This gives joint
continuity of the Taylor factor jets as its centre and height vary.
-/

namespace DropFormation.Manuscript.AppF.Lemma05TaylorTime

open MeasureTheory Set
open scoped ContDiff
open DropFormation.Manuscript.AppF.Lemma06Taylor (weightedQuadraticFactor)
open DropFormation.Manuscript.S02.Prop01Slab (hasDerivAt_unitIntegral)

private theorem continuous_unitIntegral {T : Type*}
    [TopologicalSpace T]
    {F : (T × ℝ) → ℝ → ℝ} (hF : Continuous (fun p : (T × ℝ) × ℝ => F p.1 p.2)) :
    Continuous (fun p : T × ℝ => ∫ v in (0 : ℝ)..1, F (p.1, v) p.2) := by
  let G (p : T × ℝ) (v : ℝ) := F (p.1, v) p.2
  have hG : Continuous (Function.uncurry G) :=
    hF.comp (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hG 0 1

/-- Integration over the fixed radial interval preserves the joint spatial
jets of the integrand. -/
theorem jointSpatialJets_unitIntegral {T : Type*}
    [TopologicalSpace T]
    {n : ℕ} {F : (T × ℝ) → ℝ → ℝ} (hF : JointSpatialJets n F) :
    JointSpatialJets n (fun t s => ∫ v in (0 : ℝ)..1, F (t, v) s) := by
  induction n generalizing F with
  | zero => exact JointSpatialJets.zero (continuous_unitIntegral hF.continuous)
  | succ n ih =>
    have hCont := continuous_unitIntegral hF.continuous
    have hDeriv (t : T) (s : ℝ) : HasDerivAt (fun x => ∫ v in (0 : ℝ)..1, F (t, v) x)
        (∫ v in (0 : ℝ)..1, deriv (F (t, v)) s) s := by
      refine hasDerivAt_unitIntegral (F := fun x v => F (t, v) x)
        (F' := fun x v => deriv (F (t, v)) x) s ?_ ?_ ?_
      · exact hF.continuous.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
      · exact hF.deriv.continuous.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
      · intro x v
        exact ((hF.slices (t, v)).differentiable (by simp) x).hasDerivAt
    apply JointSpatialJets.of_deriv hCont (fun t s => (hDeriv t s).differentiableAt)
    have hEq : (fun t => deriv (fun s => ∫ v in (0 : ℝ)..1, F (t, v) s)) =
        fun t s => ∫ v in (0 : ℝ)..1, deriv (F (t, v)) s :=
      funext fun t => funext fun s => (hDeriv t s).deriv
    rw [hEq]
    exact ih hF.deriv

/-- Every spatial derivative of the Taylor factor varies continuously
through the moving centre at the same order as the input derivative. -/
theorem jointSpatialJets_weightedQuadraticFactor {T : Type*}
    [TopologicalSpace T]
    {n : ℕ} {f : T → ℝ → ℝ} {center : T → ℝ} (hc : Continuous center)
    (hf : JointSpatialJets n f) :
    JointSpatialJets n (fun t => weightedQuadraticFactor (f t) (center t)) := by
  have hF : JointSpatialJets n (fun p : T × ℝ => f p.1) :=
    ⟨fun p => hf.slices p.1, fun j hj => (hf.joint j hj).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)⟩
  have hCentre : JointSpatialJets n (fun p : T × ℝ => fun _ => center p.1) :=
    .constant_in_space (hc.comp continuous_fst)
  have hParam : JointSpatialJets n (fun p : T × ℝ => fun _ => p.2) :=
    .constant_in_space continuous_snd
  have hWeight : JointSpatialJets n (fun p : T × ℝ => fun _ => 1 - p.2) :=
    .constant_in_space (continuous_const.sub continuous_snd)
  have hShift := hCentre.add (hParam.mul (JointSpatialJets.spatial_id.add hCentre.neg))
  change JointSpatialJets n (fun t s => ∫ v in (0 : ℝ)..1, (1 - v) * f t (center t + v * (s - center t)))
  simpa only [sub_eq_add_neg] using
    jointSpatialJets_unitIntegral (hWeight.mul (hF.comp hShift))

end DropFormation.Manuscript.AppF.Lemma05TaylorTime
