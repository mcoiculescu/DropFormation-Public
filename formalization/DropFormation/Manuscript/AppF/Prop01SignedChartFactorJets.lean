import DropFormation.Manuscript.AppF.Prop01SignedChartFactor
import DropFormation.Manuscript.AppF.Prop01ParametricJets
import DropFormation.Manuscript.S02.Prop01Slab
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Joint spatial jets of the normalized Taylor factor

One spatial derivative of the integral contributes one factor of the
integration variable. All the resulting compact interval integrals depend
continuously on the parameter and position.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01SignedChartFactor

open MeasureTheory
open S02.Prop01Slab (hasDerivAt_unitIntegral)
open Lemma06Taylor (weightedQuadraticFactor)

/-- The weighted average on the segment from the normalized center to the label. -/
def normalizedWeightedAverage (w f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, w v * f (v * x)

private theorem continuous_normalizedWeightedAverage
    {A : Type*} [TopologicalSpace A] {w : ℝ → ℝ} {f : A → ℝ → ℝ}
    (hw : Continuous w) (hf : Continuous (fun p : A × ℝ => f p.1 p.2)) :
    Continuous (fun p : A × ℝ => normalizedWeightedAverage w (f p.1) p.2) := by
  let F (p : A × ℝ) (v : ℝ) := w v * f p.1 (v * p.2)
  have hPath : Continuous (fun q : (A × ℝ) × ℝ => (q.1.1, q.2 * q.1.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_snd.comp continuous_fst))
  have hF : Continuous (Function.uncurry F) :=
    (hw.comp continuous_snd).mul (hf.comp hPath)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF 0 1

private theorem hasDerivAt_normalizedWeightedAverage {w f : ℝ → ℝ}
    (hw : Continuous w) (hf : ContDiff ℝ 1 f) (x : ℝ) :
    HasDerivAt (normalizedWeightedAverage w f)
      (normalizedWeightedAverage (fun v => w v * v) (deriv f) x) x := by
  refine hasDerivAt_unitIntegral
    (F := fun y v => w v * f (v * y))
    (F' := fun y v => (w v * v) * deriv f (v * y)) x ?_ ?_ ?_
  · exact (hw.comp continuous_snd).mul (hf.continuous.comp (continuous_snd.mul continuous_fst))
  · exact ((hw.comp continuous_snd).mul continuous_snd).mul
      (hf.continuous_deriv_one.comp (continuous_snd.mul continuous_fst))
  · intro y v
    have hInner : HasDerivAt (fun z : ℝ => v * z) v y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul v
    have hOuter : HasDerivAt f (deriv f (v * y)) (v * y) :=
      (hf.differentiable one_ne_zero _).hasDerivAt
    have hComp : HasDerivAt (fun z => f (v * z)) (deriv f (v * y) * v) y :=
      hOuter.comp y hInner
    have h := hComp.const_mul (w v)
    rw [show w v * (deriv f (v * y) * v) = (w v * v) * deriv f (v * y) by ring] at h
    exact h

/-- Weighted averaging preserves jointly continuous spatial derivatives of all finite orders. -/
theorem jointSpatialJets_normalizedWeightedAverage {A : Type*} [TopologicalSpace A]
    {n : ℕ} {w : ℝ → ℝ} {f : A → ℝ → ℝ} (hw : Continuous w)
    (hf : JointSpatialJets n f) :
    JointSpatialJets n (fun a => normalizedWeightedAverage w (f a)) := by
  induction n generalizing w f with
  | zero => exact JointSpatialJets.zero (continuous_normalizedWeightedAverage hw hf.continuous)
  | succ n ih =>
    have hD (a : A) (x : ℝ) : HasDerivAt (normalizedWeightedAverage w (f a))
        (normalizedWeightedAverage (fun v => w v * v) (deriv (f a)) x) x := by
      apply hasDerivAt_normalizedWeightedAverage hw
      exact (hf.slices a).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hEq : (fun a => deriv (normalizedWeightedAverage w (f a))) =
        (fun a => normalizedWeightedAverage (fun v => w v * v) (deriv (f a))) :=
      funext fun a => funext fun x => (hD a x).deriv
    apply JointSpatialJets.of_deriv (continuous_normalizedWeightedAverage hw hf.continuous)
      (fun a x => (hD a x).differentiableAt)
    rw [hEq]
    exact ih (hw.mul continuous_id) hf.deriv

/-- Two additional height derivatives give the joint jets of the split height factor. -/
theorem jointSpatialJets_normalizedHeightTaylorFactor {A : Type*} [TopologicalSpace A]
    {n : ℕ} {X : A → ℝ → ℝ} (hX : JointSpatialJets (n + 2) X) :
    JointSpatialJets n (fun a x => weightedQuadraticFactor (deriv (deriv (X a))) 0 x) := by
  have hX₂ : JointSpatialJets n (fun a => deriv (deriv (X a))) := hX.deriv.deriv
  have hWeight : Continuous (fun v : ℝ => 1 - v) := continuous_const.sub continuous_id
  have hEq : (fun a => normalizedWeightedAverage (fun v => 1 - v) (deriv (deriv (X a)))) =
      fun a x => weightedQuadraticFactor (deriv (deriv (X a))) 0 x := by
    funext a x
    simp only [normalizedWeightedAverage, weightedQuadraticFactor, sub_zero, zero_add]
  rw [← hEq]
  exact jointSpatialJets_normalizedWeightedAverage hWeight hX₂

/-- The squared height coordinate has the same order of joint spatial regularity as the height. -/
theorem jointSpatialJets_normalizedChartSquare {A : Type*} [TopologicalSpace A]
    {n : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets n X)
    (hHeight : ∀ a x, 1 ≤ X a x) :
    JointSpatialJets n (fun a => normalizedChartSquare δ (X a)) := by
  have hGap : JointSpatialJets n (fun a x => X a x - 1) := by
    simpa only [sub_eq_add_neg] using
      hX.add (JointSpatialJets.constant_in_space (u := fun _ : A => (-1 : ℝ)) continuous_const)
  have hBase : JointSpatialJets n (fun a x => X a x + (2 * δ - 1)) :=
    hX.add (JointSpatialJets.constant_in_space (u := fun _ : A => 2 * δ - 1) continuous_const)
  have hPositive (a : A) (x : ℝ) : 0 < X a x + (2 * δ - 1) := by
    linarith only [hHeight a x, hδ]
  exact hGap.mul (hBase.rpow_const hPositive (2 * δ - 1))

/-- The joint jets of the extended squared chart quotient lose only the
two derivatives used in the Taylor integral. In particular, six height
derivatives give four derivatives of the quotient. -/
theorem jointSpatialJets_normalizedChartSquareTaylorFactor {A : Type*} [TopologicalSpace A]
    {n : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets (n + 2) X)
    (hHeight : ∀ a x, 1 ≤ X a x) :
    JointSpatialJets n (fun a => normalizedChartSquareTaylorFactor δ (X a)) :=
  jointSpatialJets_normalizedHeightTaylorFactor (jointSpatialJets_normalizedChartSquare hδ hX hHeight)

/-- The quotient jets stay jointly continuous when evaluated on a linearly
parametrized moving interval. The endpoints need only be continuous. -/
theorem continuous_normalizedChartSquareTaylorFactor_jet_moving {A : Type*} [TopologicalSpace A]
    {n j : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets (n + 2) X)
    (hHeight : ∀ a x, 1 ≤ X a x) (hj : j ≤ n)
    {left right : A → ℝ} (hLeft : Continuous left) (hRight : Continuous right) :
    Continuous (fun p : A × ℝ => iteratedDeriv j (normalizedChartSquareTaylorFactor δ (X p.1))
      (left p.1 + p.2 * (right p.1 - left p.1))) := by
  have hPath : Continuous (fun p : A × ℝ => (p.1, left p.1 + p.2 * (right p.1 - left p.1))) :=
    continuous_fst.prodMk ((hLeft.comp continuous_fst).add
      (continuous_snd.mul ((hRight.sub hLeft).comp continuous_fst)))
  exact ((jointSpatialJets_normalizedChartSquareTaylorFactor hδ hX hHeight).joint j hj).comp hPath

end DropFormation.Manuscript.AppF.Prop01SignedChartFactor
