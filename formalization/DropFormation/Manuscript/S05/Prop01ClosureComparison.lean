import DropFormation.Manuscript.AppF.Lemma04ClosureBounds
import Mathlib.Topology.Order.Compact

/-!
# The scalar closure estimate from the quintic comparison

The comparison error uses the screened strain and traction regularity estimates
in `el:closure-comparison`. The remaining term comes from the weight-four
polynomial produced by the comparison recurrence.
-/

namespace DropFormation.Manuscript.S05.Prop01ClosureComparison

open Filter Set
open scoped ContDiff Topology
open AppF.Lemma04ClosureBounds AppF.Lemma04NaturalPullback
open Prop01JetIdentities Prop01JetScale Prop01WeightedClosure Prop01WeightedEvaluation

/-- The difference between the physical and quintic comparison closures,
both divided by the radius. -/
noncomputable def normalizedComparisonError (h E : ℝ → ℝ) (T z : ℝ) : ℝ :=
  normalizedClosure h E z - Prop01ComparisonRecursion.evaluate 1 (forceRatio h T z)
    (fun j => jet h j z) (Prop01ComparisonRecursion.closure 5)

theorem normalizedComparisonError_eq_physical {h E E₅ : ℝ → ℝ} {z : ℝ} (T : ℝ)
    (hz : h z ≠ 0) (hE₅ : E₅ z = h z * Prop01ComparisonRecursion.evaluate 1 (forceRatio h T z)
      (fun j => jet h j z) (Prop01ComparisonRecursion.closure 5)) :
    normalizedComparisonError h E T z = (E z - E₅ z) / h z := by
  rw [normalizedComparisonError, normalizedClosure, sub_div, hE₅, mul_div_cancel_left₀ _ hz]

/-- The right side of `el:closure-comparison` before its constant. Here
`ν < 5`, so the power from the quintic residual is `ν`. -/
noncomputable def comparisonScale (h : ℝ → ℝ) (T μ ν z₀ : ℝ) : ℝ :=
  μ ^ (-1 / 2 : ℝ) * screenedJetSup h T μ ν z₀ + localJetSup h T ν ν z₀

/-- The open concentric half-slab of the closure comparison. -/
def halfSlab (h : ℝ → ℝ) (z₀ : ℝ) : Set ℝ :=
  Ioo (z₀ - h z₀ / 2) (z₀ + h z₀ / 2)

/-- The scalar regularity and weighted derivative bounds supplied by
`el:closure-comparison` on the concentric half-slab. -/
structure ComparisonEstimate (h E : ℝ → ℝ) (T μ ν α C z₀ : ℝ) : Prop where
  regularity : ContDiffOn ℝ 4 (normalizedComparisonError h E T) (halfSlab h z₀)
  pointwise : ∀ j ≤ 4, |iterateD h j (normalizedComparisonError h E T) z₀| ≤
    C * comparisonScale h T μ ν z₀
  increment : ∀ x ∈ halfSlab h z₀, ∀ y ∈ halfSlab h z₀,
    |iterateD h 4 (normalizedComparisonError h E T) x -
      iterateD h 4 (normalizedComparisonError h E T) y| ≤
        C * comparisonScale h T μ ν z₀ * (|x - y| / h z₀) ^ α

/-- The top Hölder conclusion of Proposition 5.1. At order four the
local exponent is `min (4 + 4) ν = ν`. -/
def RemainderHolder (h E : ℝ → ℝ) (T μ ν α C z₀ : ℝ) : Prop :=
  ∀ x ∈ halfSlab h z₀, ∀ y ∈ halfSlab h z₀,
    |iterateD h 4 (normalizedRemainder h E T) x - iterateD h 4 (normalizedRemainder h E T) y| ≤
      C * comparisonScale h T μ ν z₀ * (|x - y| / h z₀) ^ α

private theorem differentiableAt_heightDerivative {h : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hh : ContDiffOn ℝ 10 h U) {z : ℝ} (hz : z ∈ U)
    {k : ℕ} (hk : k ≤ 9) : DifferentiableAt ℝ (iteratedDeriv k h) z := by
  have hlt : (k : ℕ∞ω) < 10 := by
    exact_mod_cast Nat.lt_succ_of_le hk
  have hd := hh.differentiableOn_iteratedDerivWithin hlt hU.uniqueDiffOn
  apply ((hd z hz).differentiableAt (hU.mem_nhds hz)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz] with x hx using
    (iteratedDerivWithin_of_isOpen hU hx).symm

private theorem iterateD_remainder_eq {h E : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (T : ℝ) (hh : ContDiffOn ℝ 10 h U) (hpos : ∀ z ∈ U, h z ≠ 0)
    (hError : ContDiffOn ℝ 4 (normalizedComparisonError h E T) U) {j : ℕ} (hj : j ≤ 4) :
    EqOn (iterateD h j (normalizedRemainder h E T))
      (iterateD h j (normalizedComparisonError h E T) +
        iterateD h j (physicalEval h T correctionExpansion)) U := by
  induction j with
  | zero =>
      intro z _
      change normalizedClosure h E z - normalizedQuadratic h T z =
        normalizedComparisonError h E T z + physicalEval h T correctionExpansion z
      rw [normalizedComparisonError, comparison_closure_eq, ← normalizedQuadratic_eq_jet_formula]
      ring
  | succ j ih =>
      have hPrev := ih (by omega)
      intro z hz
      have hEvent : iterateD h j (normalizedRemainder h E T) =ᶠ[𝓝 z]
          (iterateD h j (normalizedComparisonError h E T) +
            iterateD h j (physicalEval h T correctionExpansion)) := by
        filter_upwards [hU.mem_nhds hz] with u hu using hPrev hu
      have hA := differentiableAt_iterateD hU (show j < 4 by omega)
        (hh.of_le (by norm_num)) hError hz
      have hB := (hasDerivAt_iterateD hU T (by decide) correctionExpansion_valid j hpos
        (fun u hu k hk => differentiableAt_heightDerivative hU hh hu (by omega)) hz).differentiableAt
      change h z * deriv (iterateD h j (normalizedRemainder h E T)) z =
        h z * deriv (iterateD h j (normalizedComparisonError h E T)) z +
        h z * deriv (iterateD h j (physicalEval h T correctionExpansion)) z
      rw [hEvent.deriv_eq, deriv_add hA hB, mul_add]

private theorem screenedJetSup_nonneg (h : ℝ → ℝ) (T μ ν z₀ : ℝ) :
    0 ≤ screenedJetSup h T μ ν z₀ := by
  let f := fun z : ℝ => Real.exp (-μ * AppF.Lemma03.naturalDistance h z₀ z / 4) *
    ((1 + |forceRatio h T z|) * jetScale ν 6 (fun k => jet h k z) ^ ν)
  change 0 ≤ sSup (range f)
  by_cases hb : BddAbove (range f)
  · have h0 : 0 ≤ f z₀ := mul_nonneg (Real.exp_nonneg _) <|
      mul_nonneg (by positivity) (Real.rpow_nonneg (jetScale_nonneg _ _ _) _)
    exact h0.trans (le_csSup hb ⟨z₀, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hb]

private theorem localJet_le_localJetSup {h : ℝ → ℝ} {T ν p z₀ : ℝ}
    (hh : ContinuousOn h (Icc (z₀ - h z₀) (z₀ + h z₀)))
    (hpos : ∀ z ∈ Icc (z₀ - h z₀) (z₀ + h z₀), h z ≠ 0)
    (hs : ∀ z ∈ Icc (z₀ - h z₀) (z₀ + h z₀), jetScale ν 10 (fun k => jet h k z) ≤ 1)
    (hp : 0 ≤ p) {z : ℝ} (hz : z ∈ Icc (z₀ - h z₀) (z₀ + h z₀)) :
    (1 + |forceRatio h T z|) * jetScale ν 10 (fun k => jet h k z) ^ p ≤
      localJetSup h T ν p z₀ := by
  let I := Icc (z₀ - h z₀) (z₀ + h z₀)
  let f := fun x : ℝ => 1 + |forceRatio h T x|
  let g := fun x : ℝ => f x * jetScale ν 10 (fun k => jet h k x) ^ p
  have hf : ContinuousOn f I := continuousOn_const.add (continuousOn_const.div hh hpos).abs
  obtain ⟨b, hb⟩ := isCompact_Icc.bddAbove_image hf
  have hg : BddAbove (g '' I) := by
    refine ⟨b, ?_⟩
    rintro a ⟨x, hx, rfl⟩
    have hPower := Real.rpow_le_one (jetScale_nonneg ν 10 _) (hs x hx) hp
    have hF : 0 ≤ f x := by dsimp [f]; positivity
    calc
      g x ≤ f x * 1 := mul_le_mul_of_nonneg_left hPower hF
      _ = f x := mul_one _
      _ ≤ b := hb ⟨x, hx, rfl⟩
  exact le_csSup hg ⟨z, hz, rfl⟩

private theorem localJetSup_mono_exponent {h : ℝ → ℝ} {T ν p q z₀ : ℝ}
    (hh₀ : 0 < h z₀) (hh : ContinuousOn h (Icc (z₀ - h z₀) (z₀ + h z₀)))
    (hpos : ∀ z ∈ Icc (z₀ - h z₀) (z₀ + h z₀), h z ≠ 0)
    (hs : ∀ z ∈ Icc (z₀ - h z₀) (z₀ + h z₀), jetScale ν 10 (fun k => jet h k z) ≤ 1)
    (hp : 0 ≤ p) (hpq : p ≤ q) : localJetSup h T ν q z₀ ≤ localJetSup h T ν p z₀ := by
  unfold localJetSup
  have hI : (Icc (z₀ - h z₀) (z₀ + h z₀)).Nonempty :=
    ⟨z₀, sub_le_self _ hh₀.le, le_add_of_nonneg_right hh₀.le⟩
  apply csSup_le (hI.image _)
  rintro y ⟨z, hz, rfl⟩
  have hPower := Real.rpow_le_rpow_of_exponent_ge'
    (jetScale_nonneg ν 10 _) (hs z hz) hp hpq
  have hForce : 0 ≤ 1 + |forceRatio h T z| := by positivity
  exact (mul_le_mul_of_nonneg_left hPower hForce).trans
    (localJet_le_localJetSup (T := T) hh hpos hs hp hz)

/-- The normalized comparison estimate and the exact quartic correction give
the pointwise and top Hölder conclusions of Proposition 5.1. -/
theorem remainder_estimates_of_comparison {h E : ℝ → ℝ} {T μ ν α C z₀ : ℝ}
    (hh₀ : 0 < h z₀) (hμ : 0 < μ) (hν₄ : 4 < ν) (hν₅ : ν < 5)
    (hα : 0 < α) (hα₁ : α < 1) (hC : 0 ≤ C)
    (hpos : ∀ z ∈ Icc (z₀ - h z₀) (z₀ + h z₀), 0 < h z)
    (hh : ContDiffOn ℝ 10 h (Icc (z₀ - h z₀) (z₀ + h z₀)))
    (hs : ∀ z ∈ Icc (z₀ - h z₀) (z₀ + h z₀),
      jetScale ν 10 (fun k => jet h k z) ≤ 1 / 2)
    (cmp : ComparisonEstimate h E T μ ν α C z₀) :
    RemainderPointwise h E T μ ν (C + 2 * correctionConstant) z₀ ∧
    RemainderHolder h E T μ ν α (C + 2 * correctionConstant) z₀ := by
  let U := Ioo (z₀ - h z₀) (z₀ + h z₀)
  have hU : IsOpen U := isOpen_Ioo
  have hSub : halfSlab h z₀ ⊆ U := by
    intro z hz
    exact ⟨by linarith only [hh₀, hz.1], by linarith only [hh₀, hz.2]⟩
  have hzHalf : z₀ ∈ halfSlab h z₀ :=
    ⟨sub_lt_self _ (half_pos hh₀), lt_add_of_pos_right _ (half_pos hh₀)⟩
  have hzI : z₀ ∈ Icc (z₀ - h z₀) (z₀ + h z₀) := Ioo_subset_Icc_self (hSub hzHalf)
  have hhU : ContDiffOn ℝ 10 h U := hh.mono Ioo_subset_Icc_self
  have hPosU (z : ℝ) (hz : z ∈ U) : h z ≠ 0 := (hpos z (Ioo_subset_Icc_self hz)).ne'
  have hPosI (z : ℝ) (hz : z ∈ Icc (z₀ - h z₀) (z₀ + h z₀)) : h z ≠ 0 := (hpos z hz).ne'
  have hsI (z : ℝ) (hz : z ∈ Icc (z₀ - h z₀) (z₀ + h z₀)) :
      jetScale ν 10 (fun k => jet h k z) ≤ 1 := (hs z hz).trans (by norm_num)
  have hν : 0 < ν := by linarith only [hν₄]
  have hScreen : 0 ≤ μ ^ (-1 / 2 : ℝ) * screenedJetSup h T μ ν z₀ :=
    mul_nonneg (Real.rpow_nonneg hμ.le _) (screenedJetSup_nonneg h T μ ν z₀)
  have hTwoCorr : 0 ≤ 2 * correctionConstant := mul_nonneg (by norm_num) correctionConstant_pos.le
  have hJetSup {p : ℝ} (hp : 0 ≤ p) {z : ℝ} (hz : z ∈ Icc (z₀ - h z₀) (z₀ + h z₀)) :
      (1 + |forceRatio h T z|) * jetScale ν 10 (fun k => jet h k z) ^ p ≤ localJetSup h T ν p z₀ :=
    localJet_le_localJetSup hh.continuousOn hPosI hsI hp hz
  have hB {p : ℝ} (hp : 0 ≤ p) : 0 ≤ localJetSup h T ν p z₀ :=
    (mul_nonneg (by positivity : 0 ≤ 1 + |forceRatio h T z₀|)
      (Real.rpow_nonneg (jetScale_nonneg ν 10 _) p)).trans (hJetSup hp hzI)
  have hHalfOpen : IsOpen (halfSlab h z₀) := isOpen_Ioo
  have hEq {j : ℕ} (hj : j ≤ 4) :=
    iterateD_remainder_eq hHalfOpen T (hhU.mono hSub) (fun z hz => hPosU z (hSub hz))
      cmp.regularity hj
  refine ⟨?_, ?_⟩
  · intro j hj
    let p := min ((4 + j : ℕ) : ℝ) ν
    let A := μ ^ (-1 / 2 : ℝ) * screenedJetSup h T μ ν z₀
    let B := localJetSup h T ν p z₀
    have hp : 0 ≤ p := le_min (Nat.cast_nonneg _) hν.le
    have hpν : p ≤ ν := min_le_right _ _
    have hLocal := localJetSup_mono_exponent (T := T) hh₀ hh.continuousOn hPosI hsI hp hpν
    have hCmpScale : comparisonScale h T μ ν z₀ ≤ A + B :=
      add_le_add (le_rfl : A ≤ A) hLocal
    have hComparison : |iterateD h j (normalizedComparisonError h E T) z₀| ≤ C * (A + B) :=
      (cmp.pointwise j hj).trans (mul_le_mul_of_nonneg_left hCmpScale hC)
    have hCorrection := abs_weighted_correction_le (T := T) hU hν (hj.trans (by decide : 4 ≤ 5))
      (hSub hzHalf) hPosU (fun z hz k hk => differentiableAt_heightDerivative hU hhU hz hk)
      (hsI z₀ hzI)
    have hCorrection' : |iterateD h j (physicalEval h T correctionExpansion) z₀| ≤
        (2 * correctionConstant) * (A + B) := by
      have hCoeff : correctionConstant ≤ 2 * correctionConstant := by
        linarith only [correctionConstant_pos]
      exact hCorrection.trans ((mul_le_mul_of_nonneg_left (hJetSup hp hzI) correctionConstant_pos.le).trans
        (mul_le_mul hCoeff (le_add_of_nonneg_left hScreen) (hB hp) hTwoCorr))
    rw [hEq hj hzHalf, Pi.add_apply]
    change |iterateD h j (normalizedComparisonError h E T) z₀ +
      iterateD h j (physicalEval h T correctionExpansion) z₀| ≤ (C + 2 * correctionConstant) * (A + B)
    exact (abs_add_le _ _).trans ((add_le_add hComparison hCorrection').trans (le_of_eq (by ring)))
  · intro x hx y hy
    let q := fun z => iterateD h 4 (normalizedComparisonError h E T) z
    let d := fun z => iterateD h 4 (physicalEval h T correctionExpansion) z
    let L := (|x - y| / h z₀) ^ α
    let B := localJetSup h T ν ν z₀
    have hL : 0 ≤ L := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hh₀.le) _
    have hCorrection : |d x - d y| ≤ 2 * correctionConstant * B * L :=
      abs_weighted_correction_increment hν₄ hν₅ hα hα₁ hh₀ rfl (hB hν.le)
        (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
        (fun z hz k hk => differentiableAt_heightDerivative hU hhU hz hk)
        (fun z hz => hs z (Ioo_subset_Icc_self hz))
        (fun z hz => hJetSup hν.le (Ioo_subset_Icc_self hz))
    have hBScale : B ≤ comparisonScale h T μ ν z₀ := le_add_of_nonneg_left hScreen
    rw [hEq (by decide : 4 ≤ 4) hx, hEq (by decide : 4 ≤ 4) hy]
    change |q x + d x - (q y + d y)| ≤ (C + 2 * correctionConstant) * comparisonScale h T μ ν z₀ * L
    calc
      _ = |(q x - q y) + (d x - d y)| := by congr 1; ring
      _ ≤ |q x - q y| + |d x - d y| := abs_add_le _ _
      _ ≤ C * comparisonScale h T μ ν z₀ * L + 2 * correctionConstant * B * L :=
        add_le_add (cmp.increment x hx y hy) hCorrection
      _ ≤ C * comparisonScale h T μ ν z₀ * L +
          2 * correctionConstant * comparisonScale h T μ ν z₀ * L :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBScale hTwoCorr) hL)
      _ = _ := by ring

end DropFormation.Manuscript.S05.Prop01ClosureComparison
