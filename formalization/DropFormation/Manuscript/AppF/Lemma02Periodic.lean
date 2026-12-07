import DropFormation.Manuscript.AppF.Lemma02ChartBridge
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Passing the F.2 envelope estimates to the circle

The two simple arcs are read as signed axial lifts. Their volume-label
lengths bound the shorter distance in the label circle.
-/

namespace DropFormation.Manuscript.AppF.Lemma02Periodic

open Set MeasureTheory Lemma03

noncomputable section

/-- The minimum of the two natural arc lengths on the axial circle. -/
def circleNaturalDistance {L : ℝ} (hL : 0 < L) (h : ℝ → ℝ) (x y : ℝ) : ℝ :=
  let z := x + toIcoMod hL 0 (y - x)
  min (naturalDistance h x z) (naturalDistance h x (z - L))

private theorem exists_natural_arc_lift {L : ℝ} (hL : 0 < L) (h : ℝ → ℝ) (x y : ℝ) :
    ∃ (z : ℝ) (n : ℤ), z + n • L = y ∧
      circleNaturalDistance hL h x y = naturalDistance h x z := by
  let z := x + toIcoMod hL 0 (y - x)
  let n := toIcoDiv hL 0 (y - x)
  have hLift : z + n • L = y := by
    dsimp only [z, n]
    rw [add_assoc, toIcoMod_add_toIcoDiv_zsmul]
    ring
  change ∃ (u : ℝ) (k : ℤ), u + k • L = y ∧
    min (naturalDistance h x z) (naturalDistance h x (z - L)) = naturalDistance h x u
  rcases le_total (naturalDistance h x z) (naturalDistance h x (z - L)) with h | h
  · exact ⟨z, n, hLift, min_eq_left h⟩
  · refine ⟨z - L, n + 1, ?_, min_eq_right h⟩
    rw [add_zsmul, one_zsmul, ← hLift]
    ring

theorem labelDistance_le_length {S : ℝ} {h label : ℝ → ℝ}
    (hh : Continuous h) (hLabel : ∀ z, HasDerivAt label (h z ^ 2) z) (x y : ℝ) :
    dist (label x : AddCircle S) (label y : AddCircle S) ≤ Lemma02.labelLength h x y := by
  have hInt : (∫ z in x..y, h z ^ 2) = label y - label x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hLabel z)
      ((hh.pow 2).intervalIntegrable x y)
  rw [Lemma02.labelLength, hInt, dist_comm, dist_eq_norm, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

theorem labelDistance_bounds {S : ℝ} {h label : ℝ → ℝ}
    (hh : Continuous h) (hLabel : ∀ z, HasDerivAt label (h z ^ 2) z) (x y : ℝ) :
    0 ≤ dist (label x : AddCircle S) (label y : AddCircle S) ∧
      dist (label x : AddCircle S) (label y : AddCircle S) ≤ Lemma02.labelLength h x y :=
  ⟨dist_nonneg, labelDistance_le_length hh hLabel x y⟩

/-- Periodicity lets the estimate on any lift be used on the shorter natural arc. -/
theorem circle_pair_bounds {L wSlope C κ α : ℝ} (hL : 0 < L) {h w a₄ : ℝ → ℝ}
    (hw : Function.Periodic w L) (ha₄ : Function.Periodic a₄ L)
    (hSlope : ∀ x y, |(w x)⁻¹ - (w y)⁻¹| ≤ wSlope * naturalDistance h x y)
    (hHolder : ∀ x y, naturalDistance h x y ≤ 2 →
      |a₄ x - a₄ y| ≤ C * (w x)^κ * (naturalDistance h x y)^α) :
    (∀ x y, |(w x)⁻¹ - (w y)⁻¹| ≤ wSlope * circleNaturalDistance hL h x y) ∧
    (∀ x y, circleNaturalDistance hL h x y ≤ 2 →
      |a₄ x - a₄ y| ≤ C * (w x)^κ * (circleNaturalDistance hL h x y)^α) := by
  have hChoose (x y : ℝ) : ∃ z, w z = w y ∧ a₄ z = a₄ y ∧
      circleNaturalDistance hL h x y = naturalDistance h x z := by
    obtain ⟨z, n, hLift, hd⟩ := exists_natural_arc_lift hL h x y
    have hwz : w z = w y := (hw.zsmul n z).symm.trans (congrArg w hLift)
    have haz : a₄ z = a₄ y := (ha₄.zsmul n z).symm.trans (congrArg a₄ hLift)
    exact ⟨z, hwz, haz, hd⟩
  constructor
  · intro x y
    obtain ⟨z, hwz, _, hd⟩ := hChoose x y
    rw [hd, ← hwz]
    exact hSlope x z
  · intro x y hd₂
    obtain ⟨z, _, haz, hd⟩ := hChoose x y
    rw [hd, ← haz]
    exact hHolder x z (hd ▸ hd₂)

private theorem periodic_iteratedDeriv {L : ℝ} {h : ℝ → ℝ}
    (hh : Function.Periodic h L) (j : ℕ) : Function.Periodic (iteratedDeriv j h) L := by
  intro z
  have hShift := iteratedDeriv_comp_add_const j h L
  rw [show (fun v => h (v + L)) = h from funext hh] at hShift
  exact (congrFun hShift z).symm

theorem circle_envelope_bounds {L A ω C α : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : Function.Periodic h L)
    (hSlope : ∀ x y, |(envelope A ω (h x))⁻¹ - (envelope A ω (h y))⁻¹| ≤
      ω * naturalDistance h x y)
    (hHolder : ∀ x y, naturalDistance h x y ≤ 2 → |jet h 4 x - jet h 4 y| ≤
      C * (envelope A ω (h x))^(4 + α) * (naturalDistance h x y)^α) :
    (∀ x y, |(envelope A ω (h x))⁻¹ - (envelope A ω (h y))⁻¹| ≤
      ω * circleNaturalDistance hL h x y) ∧
    (∀ x y, circleNaturalDistance hL h x y ≤ 2 → |jet h 4 x - jet h 4 y| ≤
      C * (envelope A ω (h x))^(4 + α) * (circleNaturalDistance hL h x y)^α) := by
  apply circle_pair_bounds hL _ _ hSlope hHolder
  · intro z
    exact congrArg (envelope A ω) (hh z)
  · intro z
    change h (z + L) ^ 3 * iteratedDeriv 4 h (z + L) = h z ^ 3 * iteratedDeriv 4 h z
    rw [hh z, periodic_iteratedDeriv hh 4 z]

/-- The screened estimate in F.2 with the shorter natural distance. -/
theorem screened_circle_envelope {L A ω μ r : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hPer : Function.Periodic h L) (hPos : ∀ z, 0 < h z)
    (hA : 0 ≤ A) (hω : 0 ≤ ω) (hμ : 20 * ω * A ≤ μ) (hr : 0 < r) (hr₅ : r ≤ 5)
    (hSlope : ∀ z, |deriv h z| ≤ envelope A ω (h z)) (x y : ℝ) :
    Real.exp (-μ * circleNaturalDistance hL h x y / 4) * (envelope A ω (h x)) ^ r ≤
      (envelope A ω (h y)) ^ r := by
  obtain ⟨z, n, hLift, hd⟩ := exists_natural_arc_lift hL h x y
  have hz : h z = h y := (hPer.zsmul n z).symm.trans (congrArg h hLift)
  rw [hd, ← hz]
  exact Lemma02ChartBridge.screened_envelope_weight hh hPos hA hω hμ hr hr₅ hSlope x z

end

end DropFormation.Manuscript.AppF.Lemma02Periodic
