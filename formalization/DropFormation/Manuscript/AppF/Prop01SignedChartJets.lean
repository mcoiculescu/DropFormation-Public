import DropFormation.Manuscript.AppF.Prop01SignedChartFactorJets
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Joint spatial jets of the forward signed chart

The square root is taken only where the Taylor factor is positive. Spatial
jets there are the ordinary real derivatives, including at the endpoints of
a moving neck contained in the positive set.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01SignedChartFactor

open Filter Set
open scoped ContDiff Topology
open Lemma06ChartLimit (signedChart)

/-- Near a positive scalar, the identity agrees with a smooth function
whose values everywhere remain strictly positive. -/
private theorem exists_smooth_positive_germ {c : ℝ} (hc : 0 < c) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ u, 0 < g u) ∧ g =ᶠ[𝓝 c] id := by
  let b : ContDiffBump c := ⟨c / 4, c / 2, by positivity, by linarith only [hc]⟩
  let g (u : ℝ) := c + b u * (u - c)
  refine ⟨g, contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const)), ?_, ?_⟩
  · intro u
    by_cases hZero : b u = 0
    · simpa only [g, hZero, zero_mul, add_zero] using hc
    · have hBall : u ∈ Metric.ball c b.rOut := by
        rw [← b.support_eq]
        exact hZero
      have hDist : |u - c| < c / 2 := by
        simpa only [Metric.mem_ball, Real.dist_eq, b] using hBall
      have hu : 0 < u := by linarith only [(abs_lt.mp hDist).1, hc]
      have hB : 0 < b u := lt_of_le_of_ne b.nonneg (Ne.symm hZero)
      have hRest : 0 ≤ (1 - b u) * c := mul_nonneg (sub_nonneg.mpr b.le_one) hc.le
      calc
        0 < (1 - b u) * c + b u * u := add_pos_of_nonneg_of_pos hRest (mul_pos hB hu)
        _ = g u := by dsimp only [g]; ring
  · filter_upwards [b.eventuallyEq_one] with u hu
    change b u = 1 at hu
    change c + b u * (u - c) = u
    rw [hu]
    ring

/-- Joint spatial jets of a factor give joint jets of `x * sqrt (f a x)` at
all points of the open positive factor set. The parameter has only a topology. -/
private theorem continuousAt_iteratedDeriv_mul_sqrt {A : Type*} [TopologicalSpace A]
    {n j : ℕ} {f : A → ℝ → ℝ} (hf : JointSpatialJets n f) (hj : j ≤ n)
    {p : A × ℝ} (hp : 0 < f p.1 p.2) :
    ContinuousAt (fun q : A × ℝ => iteratedDeriv j (fun x => x * Real.sqrt (f q.1 x)) q.2) p := by
  obtain ⟨g, hg, hPositive, hGerm⟩ := exists_smooth_positive_germ hp
  have hScalar : JointSpatialJets n (fun (_ : A) x => g x) := by
    refine ⟨fun _ => hg.of_le (by simp), ?_⟩
    intro i _
    exact (hg.continuous_iteratedDeriv i (by simp)).comp continuous_snd
  let F (a : A) (x : ℝ) := x * (g (f a x)) ^ (1 / 2 : ℝ)
  have hF : JointSpatialJets n F :=
    JointSpatialJets.spatial_id.mul ((hScalar.comp hf).rpow_const (fun a x => hPositive (f a x)) (1 / 2))
  have hNear : ∀ᶠ q : A × ℝ in 𝓝 p, g (f q.1 q.2) = f q.1 q.2 :=
    (hf.continuous.tendsto p).eventually hGerm
  obtain ⟨U, hEqual, hOpen, hpU⟩ := eventually_nhds_iff.mp hNear
  apply (hF.joint j hj).continuousAt.congr
  filter_upwards [hOpen.mem_nhds hpU] with q hq
  have hSlice : Continuous (fun x : ℝ => (q.1, x)) := continuous_const.prodMk continuous_id
  have hGermSlice : F q.1 =ᶠ[𝓝 q.2] fun x => x * Real.sqrt (f q.1 x) := by
    filter_upwards [((hOpen.preimage hSlice).mem_nhds hq)] with x hx
    have hEq := hEqual (q.1, x) hx
    simp only [F, hEq, Real.sqrt_eq_rpow]
  exact Filter.EventuallyEq.iteratedDeriv_eq j hGermSlice

private theorem signedChart_family_eq {A : Type*} [TopologicalSpace A]
    {n : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets (n + 2) X)
    (hHeight : ∀ a x, 1 ≤ X a x) (hMin : ∀ a, X a 0 = 1) (hCritical : ∀ a, deriv (X a) 0 = 0) :
    (fun a ζ => signedChart δ 0 (X a ζ) ζ) =
      fun a ζ => ζ * Real.sqrt (normalizedChartSquareTaylorFactor δ (X a) ζ) := by
  have hX₂ := hX.of_le (show 2 ≤ n + 2 from Nat.le_add_left 2 n)
  funext a ζ
  exact signedChart_eq_mul_sqrt_normalizedChartSquareTaylorFactor hδ (hX₂.slices a)
    (hHeight a) (hMin a) (hCritical a) ζ

/-- Positivity holds on an open set in the parameter and normalized label. -/
theorem isOpen_normalizedChartSquareTaylorFactor_pos {A : Type*} [TopologicalSpace A]
    {n : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets (n + 2) X)
    (hHeight : ∀ a x, 1 ≤ X a x) :
    IsOpen {p : A × ℝ | 0 < normalizedChartSquareTaylorFactor δ (X p.1) p.2} :=
  isOpen_lt continuous_const (jointSpatialJets_normalizedChartSquareTaylorFactor hδ hX hHeight).continuous

/-- Spatial smoothness of the forward chart at a positive factor point.
The derivatives are taken in a neighborhood of the point in the full real line. -/
theorem contDiffAt_normalized_signedChart {A : Type*} [TopologicalSpace A]
    {n : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets (n + 2) X)
    (hHeight : ∀ a x, 1 ≤ X a x) (hMin : ∀ a, X a 0 = 1) (hCritical : ∀ a, deriv (X a) 0 = 0)
    {a : A} {x : ℝ} (hPos : 0 < normalizedChartSquareTaylorFactor δ (X a) x) :
    ContDiffAt ℝ n (fun ζ => signedChart δ 0 (X a ζ) ζ) x := by
  have hSlice := congrFun (signedChart_family_eq hδ hX hHeight hMin hCritical) a
  rw [hSlice]
  have hQ := jointSpatialJets_normalizedChartSquareTaylorFactor hδ hX hHeight
  exact contDiffAt_id.mul ((hQ.slices a).contDiffAt.sqrt hPos.ne')

/-- The normalized forward chart has jointly continuous spatial jets through
order `n` wherever the Taylor factor is positive. -/
theorem continuousOn_iteratedDeriv_normalized_signedChart {A : Type*} [TopologicalSpace A]
    {n j : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets (n + 2) X)
    (hHeight : ∀ a x, 1 ≤ X a x) (hMin : ∀ a, X a 0 = 1) (hCritical : ∀ a, deriv (X a) 0 = 0)
    (hj : j ≤ n) :
    ContinuousOn (fun p : A × ℝ => iteratedDeriv j (fun ζ => signedChart δ 0 (X p.1 ζ) ζ) p.2)
      {p : A × ℝ | 0 < normalizedChartSquareTaylorFactor δ (X p.1) p.2} := by
  have hQ := jointSpatialJets_normalizedChartSquareTaylorFactor hδ hX hHeight
  intro p hp
  have hEq : (fun q : A × ℝ => iteratedDeriv j (fun ζ => signedChart δ 0 (X q.1 ζ) ζ) q.2) =
      fun q => iteratedDeriv j (fun ζ => ζ * Real.sqrt (normalizedChartSquareTaylorFactor δ (X q.1) ζ)) q.2 := by
    funext q
    rw [congrFun (signedChart_family_eq hδ hX hHeight hMin hCritical) q.1]
  rw [hEq]
  exact (continuousAt_iteratedDeriv_mul_sqrt hQ hj hp).continuousWithinAt

/-- Joint continuity of the chart jets after linearly parametrizing the
closed moving interval by `[0,1]`. Both endpoints use ordinary jet values. -/
theorem continuousOn_iteratedDeriv_normalized_signedChart_moving {A : Type*} [TopologicalSpace A]
    {n j : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets (n + 2) X)
    (hHeight : ∀ a x, 1 ≤ X a x) (hMin : ∀ a, X a 0 = 1) (hCritical : ∀ a, deriv (X a) 0 = 0)
    (hj : j ≤ n) {left right : A → ℝ} (hLeft : Continuous left) (hRight : Continuous right)
    (hOrder : ∀ a, left a ≤ right a)
    (hPos : ∀ a x, x ∈ Icc (left a) (right a) → 0 < normalizedChartSquareTaylorFactor δ (X a) x) :
    ContinuousOn (fun p : A × ℝ => iteratedDeriv j (fun ζ => signedChart δ 0 (X p.1 ζ) ζ)
      (left p.1 + p.2 * (right p.1 - left p.1))) (univ ×ˢ Icc (0 : ℝ) 1) := by
  let path (p : A × ℝ) := (p.1, left p.1 + p.2 * (right p.1 - left p.1))
  have hPath : Continuous path := continuous_fst.prodMk ((hLeft.comp continuous_fst).add
    (continuous_snd.mul ((hRight.sub hLeft).comp continuous_fst)))
  apply (continuousOn_iteratedDeriv_normalized_signedChart hδ hX hHeight hMin hCritical hj).comp
    hPath.continuousOn
  intro p hp
  apply hPos p.1
  have hLen : 0 ≤ right p.1 - left p.1 := sub_nonneg.mpr (hOrder p.1)
  refine ⟨le_add_of_nonneg_right (mul_nonneg hp.2.1 hLen), ?_⟩
  have hUpper := mul_le_mul_of_nonneg_right hp.2.2 hLen
  linarith only [hUpper]

end DropFormation.Manuscript.AppF.Prop01SignedChartFactor
