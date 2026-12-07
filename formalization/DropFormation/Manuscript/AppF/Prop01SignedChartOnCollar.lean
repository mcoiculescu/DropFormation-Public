import DropFormation.Manuscript.AppF.Prop01SignedChartFactorJets
import DropFormation.Manuscript.AppF.Prop01LocalChartInverse

/-!
# Inverting the normalized signed chart on a fixed collar

A smooth cutoff extends the positive quadratic factor off the collar.
A second cutoff extends the positive slope on a smaller collar, yielding
an order isomorphism that agrees with the actual chart around the neck.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01SignedChartFactor

open Filter Set
open scoped Topology
open Lemma06ChartLimit (signedChart)

/-- A positive factor on the support of the cutoff gives a globally
regular forward chart agreeing with the signed chart on the closed inner collar. -/
theorem exists_normalized_signedChart_extension {A : Type*} [TopologicalSpace A]
    {n : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets (n + 2) X)
    (hHeight : ∀ a x, 1 ≤ X a x) (hMin : ∀ a, X a 0 = 1) (hCritical : ∀ a, deriv (X a) 0 = 0)
    (ψ : ContDiffBump (0 : ℝ))
    (hPositive : ∀ a x, |x| < ψ.rOut → 0 < normalizedChartSquareTaylorFactor δ (X a) x) :
    ∃ F : A → ℝ → ℝ, JointSpatialJets n F ∧
      ∀ a x, |x| ≤ ψ.rIn → F a x = signedChart δ 0 (X a x) x := by
  let Q (a : A) := normalizedChartSquareTaylorFactor δ (X a)
  let Qext (a : A) (x : ℝ) := (1 - ψ x) + ψ x * Q a x
  have hQ : JointSpatialJets n Q := jointSpatialJets_normalizedChartSquareTaylorFactor hδ hX hHeight
  have hSmooth : ContDiff ℝ n ψ := ψ.contDiff
  have hψ : JointSpatialJets n (fun (_ : A) x => ψ x) :=
    ⟨fun _ => hSmooth, fun j hj => (hSmooth.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp continuous_snd⟩
  have hOne : JointSpatialJets n (fun (_ : A) (_ : ℝ) => (1 : ℝ)) :=
    JointSpatialJets.constant_in_space continuous_const
  have hQext : JointSpatialJets n Qext := by
    simpa only [Qext, sub_eq_add_neg] using (hOne.add hψ.neg).add (hψ.mul hQ)
  have hQpos (a : A) (x : ℝ) : 0 < Qext a x := by
    by_cases hZero : ψ x = 0
    · simp only [Qext, hZero, sub_zero, zero_mul, add_zero, zero_lt_one]
    · have hx : |x| < ψ.rOut := by
        refine lt_of_not_ge (fun h => hZero (ψ.zero_of_le_dist ?_))
        simpa only [dist_zero_right, Real.norm_eq_abs] using h
      have hWeight : 0 < ψ x := lt_of_le_of_ne ψ.nonneg (Ne.symm hZero)
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ψ.le_one) (mul_pos hWeight (hPositive a x hx))
  refine ⟨fun a x => x * Real.sqrt (Qext a x), ?_, ?_⟩
  · simpa only [Real.sqrt_eq_rpow] using
      JointSpatialJets.spatial_id.mul (hQext.rpow_const hQpos (1 / 2))
  · intro a x hx
    have hBall : x ∈ Metric.closedBall (0 : ℝ) ψ.rIn := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx
    have hX₂ := hX.of_le (show 2 ≤ n + 2 from Nat.le_add_left 2 n)
    rw [signedChart_eq_mul_sqrt_normalizedChartSquareTaylorFactor hδ (hX₂.slices a)
      (hHeight a) (hMin a) (hCritical a)]
    simp only [Qext, Q, ψ.one_of_mem_closedBall hBall, sub_self, one_mul, zero_add]

/-- The true signed chart and its inverse on the closed inner collar are
restrictions of jointly regular order isomorphisms. The derivative bound
is required only inside the outer collar of the slope cutoff. -/
theorem exists_normalized_signedChart_orderIso {A : Type*} [TopologicalSpace A]
    {n : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets ((n + 1) + 2) X)
    (hHeight : ∀ a x, 1 ≤ X a x) (hMin : ∀ a, X a 0 = 1) (hCritical : ∀ a, deriv (X a) 0 = 0)
    (factorCutoff slopeCutoff : ContDiffBump (0 : ℝ))
    (hCollar : slopeCutoff.rOut ≤ factorCutoff.rIn)
    (hPositive : ∀ a x, |x| < factorCutoff.rOut → 0 < normalizedChartSquareTaylorFactor δ (X a) x)
    {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hSlope : ∀ a x, |x| < slopeCutoff.rOut → c ≤ deriv (fun ζ => signedChart δ 0 (X a ζ) ζ) x) :
    ∃ e : A → ℝ ≃o ℝ,
      JointSpatialJets (n + 1) (fun a x => e a x) ∧ JointSpatialJets (n + 1) (fun a x => (e a).symm x) ∧
      (∀ a x, |x| ≤ slopeCutoff.rIn → e a x = signedChart δ 0 (X a x) x) ∧
      (∀ a x, |x| ≤ slopeCutoff.rIn → (e a).symm (signedChart δ 0 (X a x) x) = x) := by
  obtain ⟨F, hF, hF_eq⟩ := exists_normalized_signedChart_extension hδ hX hHeight hMin hCritical
    factorCutoff hPositive
  have hDerivative (a : A) (x : ℝ) (hx : |x| < slopeCutoff.rOut) : c ≤ deriv (F a) x := by
    have hOpen : IsOpen {u : ℝ | |u| < factorCutoff.rIn} := isOpen_lt continuous_abs continuous_const
    have hMem : x ∈ {u : ℝ | |u| < factorCutoff.rIn} := hx.trans_le hCollar
    have hGerm : F a =ᶠ[𝓝 x] fun u => signedChart δ 0 (X a u) u := by
      filter_upwards [hOpen.mem_nhds hMem] with u hu
      exact hF_eq a u (le_of_lt hu)
    rw [hGerm.deriv_eq]
    exact hSlope a x hx
  obtain ⟨e, he, heInv, heF⟩ := hF.exists_orderIso_extension slopeCutoff hc hc₁ hDerivative
  have heChart (a : A) (x : ℝ) (hx : |x| ≤ slopeCutoff.rIn) :
      e a x = signedChart δ 0 (X a x) x :=
    (heF a x hx).trans (hF_eq a x (hx.trans (slopeCutoff.rIn_lt_rOut.le.trans hCollar)))
  refine ⟨e, he, heInv, heChart, ?_⟩
  intro a x hx
  rw [← heChart a x hx, OrderIso.symm_apply_apply]

/-- A positive factor and a uniform positive slope on an open collar
give the jointly regular inverse through the endpoints of a smaller collar. -/
theorem exists_normalized_signedChart_orderIso_of_radii {A : Type*} [TopologicalSpace A]
    {n : ℕ} {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets ((n + 1) + 2) X)
    (hHeight : ∀ a x, 1 ≤ X a x) (hMin : ∀ a, X a 0 = 1) (hCritical : ∀ a, deriv (X a) 0 = 0)
    {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hPositive : ∀ a x, |x| < R → 0 < normalizedChartSquareTaylorFactor δ (X a) x)
    {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hSlope : ∀ a x, |x| < R → c ≤ deriv (fun ζ => signedChart δ 0 (X a ζ) ζ) x) :
    ∃ e : A → ℝ ≃o ℝ,
      JointSpatialJets (n + 1) (fun a x => e a x) ∧ JointSpatialJets (n + 1) (fun a x => (e a).symm x) ∧
      (∀ a x, |x| ≤ r → e a x = signedChart δ 0 (X a x) x) ∧
      (∀ a x, |x| ≤ r → (e a).symm (signedChart δ 0 (X a x) x) = x) := by
  let m := (r + R) / 2
  have hrm : r < m := by dsimp only [m]; linarith only [hR]
  have hmR : m < R := by dsimp only [m]; linarith only [hR]
  let factorCutoff : ContDiffBump (0 : ℝ) := ⟨m, R, hr.trans hrm, hmR⟩
  let slopeCutoff : ContDiffBump (0 : ℝ) := ⟨r, m, hr, hrm⟩
  exact exists_normalized_signedChart_orderIso hδ hX hHeight hMin hCritical
    factorCutoff slopeCutoff le_rfl hPositive hc hc₁ (fun a x hx => hSlope a x (hx.trans hmR))

end DropFormation.Manuscript.AppF.Prop01SignedChartFactor
