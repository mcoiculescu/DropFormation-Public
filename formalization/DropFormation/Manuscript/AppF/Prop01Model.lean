import DropFormation.Definitions.PeriodicSobolevSmooth
import DropFormation.Manuscript.S02.Prop01Labels
import DropFormation.Manuscript.S03.ProfileRegularity
import DropFormation.Manuscript.AppF.Prop01Cutoff
import DropFormation.Manuscript.AppF.Prop01Periodize
import DropFormation.Manuscript.AppF.Prop01ProfileBounds
import DropFormation.Manuscript.AppF.Prop01ModelIntegral
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The model profile in Proposition F.1

The radius on the unit label circle determines the volume period and the
axial coordinate by integrating its inverse square. This construction
implements the model and the coordinate identities in (asm:model) of
the reference manuscript.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open MeasureTheory Set Filter
open scoped Topology

private instance unitPeriodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The inverse-square density on the real lift of the unit label circle. -/
def inverseSquare (G : C(AddCircle (1 : ℝ), ℝ)) (x : ℝ) : ℝ :=
  ((liftCircle 1 G x)⁻¹) ^ 2

theorem inverseSquare_pos (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) (x : ℝ) : 0 < inverseSquare G x :=
  pow_pos (inv_pos.mpr (hG (x : AddCircle (1 : ℝ)))) _

theorem inverseSquare_periodic (G : C(AddCircle (1 : ℝ), ℝ)) :
    Function.Periodic (inverseSquare G) 1 := by
  intro x
  unfold inverseSquare
  rw [liftCircle_periodic G x]

theorem continuous_inverseSquare (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) : Continuous (inverseSquare G) :=
  ((G.continuous.comp (AddCircle.continuous_mk' 1)).inv₀
    (fun x => (hG (x : AddCircle (1 : ℝ))).ne')).pow _

/-- The inverse-square integral in the centered fundamental interval. -/
def inverseSquareIntegral (G : C(AddCircle (1 : ℝ), ℝ)) : ℝ :=
  ∫ x in -(1 / 2 : ℝ)..(1 / 2 : ℝ), inverseSquare G x

theorem inverseSquareIntegral_eq_zero_one (G : C(AddCircle (1 : ℝ), ℝ)) :
    inverseSquareIntegral G = ∫ x in (0 : ℝ)..1, inverseSquare G x := by
  have h := (inverseSquare_periodic G).intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  norm_num at h
  exact h

theorem inverseSquareIntegral_pos (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) : 0 < inverseSquareIntegral G := by
  rw [inverseSquareIntegral_eq_zero_one]
  exact intervalIntegral.integral_pos zero_lt_one (continuous_inverseSquare G hG).continuousOn
    (fun x _ => (inverseSquare_pos G hG x).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, inverseSquare_pos G hG 0⟩

/-- The period of the volume coordinate for a prescribed Eulerian period `L`. -/
def volumePeriod (L : ℝ) (G : C(AddCircle (1 : ℝ), ℝ)) : ℝ :=
  L / inverseSquareIntegral G

theorem volumePeriod_pos {L : ℝ} (hL : 0 < L) (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) : 0 < volumePeriod L G :=
  div_pos hL (inverseSquareIntegral_pos G hG)

/-- The axial position as an order isomorphism of the real covering spaces. -/
def axialCoordinate {L : ℝ} (hL : 0 < L) (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) : ℝ ≃o ℝ :=
  (S02.Prop01Labels.volumeLabelIso
    (h := fun x _ => (liftCircle 1 G x)⁻¹) (Q := fun _ _ => 0)
    (z₀ := 0) (t₀ := 0) (t := 0) zero_lt_one
    ((G.continuous.comp (AddCircle.continuous_mk' 1)).inv₀
      (fun x => (hG (x : AddCircle (1 : ℝ))).ne'))
    (fun x => inv_pos.mpr (hG (x : AddCircle (1 : ℝ))))
    (fun x => congrArg Inv.inv (liftCircle_periodic G x))).trans
    (OrderIso.mulLeft₀ (volumePeriod L G) (volumePeriod_pos hL G hG))

theorem axialCoordinate_eq {L : ℝ} (hL : 0 < L) (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) (x : ℝ) :
    axialCoordinate hL G hG x = volumePeriod L G * ∫ y in 0..x, inverseSquare G y := by
  change volumePeriod L G * S02.Prop01Labels.volumeLabel
    (fun x _ => (liftCircle 1 G x)⁻¹) (fun _ _ => 0) 0 0 x 0 = _
  simp only [S02.Prop01Labels.volumeLabel, intervalIntegral.integral_same, mul_zero, sub_zero,
    inverseSquare]

theorem axialCoordinate_zero {L : ℝ} (hL : 0 < L) (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) : axialCoordinate hL G hG 0 = 0 := by
  rw [axialCoordinate_eq, intervalIntegral.integral_same, mul_zero]

/-- One period in the normalized volume label advances the graph by exactly `L`. -/
theorem axialCoordinate_add_one {L : ℝ} (hL : 0 < L) (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) (x : ℝ) :
    axialCoordinate hL G hG (x + 1) = axialCoordinate hL G hG x + L := by
  rw [axialCoordinate_eq, axialCoordinate_eq,
    (inverseSquare_periodic G).intervalIntegral_add_eq_add 0 x
      ((continuous_inverseSquare G hG).intervalIntegrable),
    zero_add, ← inverseSquareIntegral_eq_zero_one, mul_add]
  have hS : volumePeriod L G * inverseSquareIntegral G = L := by
    unfold volumePeriod
    exact div_mul_cancel₀ _ (inverseSquareIntegral_pos G hG).ne'
  rw [hS]

theorem hasDerivAt_axialCoordinate {L : ℝ} (hL : 0 < L)
    (G : C(AddCircle (1 : ℝ), ℝ)) (hG : ∀ x, 0 < G x) (x : ℝ) :
    HasDerivAt (axialCoordinate hL G hG) (volumePeriod L G * inverseSquare G x) x := by
  have hCont := continuous_inverseSquare G hG
  have hFTC := intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable 0 x)
    (hCont.stronglyMeasurableAtFilter volume (𝓝 x)) hCont.continuousAt
  have hFun : (axialCoordinate hL G hG : ℝ → ℝ) =
      fun y => volumePeriod L G * ∫ w in 0..y, inverseSquare G w :=
    funext (axialCoordinate_eq hL G hG)
  rw [hFun]
  exact hFTC.const_mul (volumePeriod L G)

theorem hasDerivAt_axialCoordinate_symm {L : ℝ} (hL : 0 < L)
    (G : C(AddCircle (1 : ℝ), ℝ)) (hG : ∀ x, 0 < G x) (z : ℝ) :
    HasDerivAt (axialCoordinate hL G hG).symm
      ((volumePeriod L G * inverseSquare G ((axialCoordinate hL G hG).symm z))⁻¹) z := by
  let e := axialCoordinate hL G hG
  exact (hasDerivAt_axialCoordinate hL G hG (e.symm z)).of_local_left_inverse
    e.symm.continuous.continuousAt
    (mul_pos (volumePeriod_pos hL G hG) (inverseSquare_pos G hG _)).ne'
    (Eventually.of_forall e.apply_symm_apply)

/-- The graph radius on the real axial lift. -/
def graphLift {L : ℝ} (hL : 0 < L) (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) (z : ℝ) : ℝ :=
  liftCircle 1 G ((axialCoordinate hL G hG).symm z)

theorem graphLift_axialCoordinate {L : ℝ} (hL : 0 < L) (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) (x : ℝ) :
    graphLift hL G hG (axialCoordinate hL G hG x) = liftCircle 1 G x := by
  unfold graphLift
  rw [OrderIso.symm_apply_apply]

theorem graphLift_periodic {L : ℝ} (hL : 0 < L) (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) : Function.Periodic (graphLift hL G hG) L := by
  intro z
  let e := axialCoordinate hL G hG
  have hShift : e.symm (z + L) = e.symm z + 1 := e.injective (by
    rw [e.apply_symm_apply, axialCoordinate_add_one, e.apply_symm_apply])
  unfold graphLift
  rw [hShift, liftCircle_periodic G]

theorem contDiff_axialCoordinate {L : ℝ} (hL : 0 < L)
    (G : C(AddCircle (1 : ℝ), ℝ)) (hG : ∀ x, 0 < G x)
    (hSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle 1 G)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (axialCoordinate hL G hG) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (hasDerivAt_axialCoordinate hL G hG x).differentiableAt, ?_⟩
  have hDeriv := funext fun x => (hasDerivAt_axialCoordinate hL G hG x).deriv
  rw [hDeriv]
  exact contDiff_const.mul
    ((hSmooth.inv (fun x => (hG (x : AddCircle (1 : ℝ))).ne')).pow _)

theorem contDiff_graphLift {L : ℝ} (hL : 0 < L)
    (G : C(AddCircle (1 : ℝ), ℝ)) (hG : ∀ x, 0 < G x)
    (hSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle 1 G)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (graphLift hL G hG) := by
  have hInverse := (axialCoordinate hL G hG).toHomeomorph.contDiff_symm_deriv
    (fun x => (mul_pos (volumePeriod_pos hL G hG) (inverseSquare_pos G hG x)).ne')
    (hasDerivAt_axialCoordinate hL G hG) (contDiff_axialCoordinate hL G hG hSmooth)
  exact hSmooth.comp hInverse

/-- The smooth periodic graph on its prescribed Eulerian circle. -/
def graph {L : ℝ} (hL : 0 < L) (G : C(AddCircle (1 : ℝ), ℝ)) (hG : ∀ x, 0 < G x)
    (hSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle 1 G)) : C(AddCircle L, ℝ) :=
  ⟨(graphLift_periodic hL G hG).lift,
    continuous_quot_lift _ (contDiff_graphLift hL G hG hSmooth).continuous⟩

@[simp] theorem liftCircle_graph {L : ℝ} (hL : 0 < L) (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) (hSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle 1 G)) :
    liftCircle L (graph hL G hG hSmooth) = graphLift hL G hG := rfl

/-- The physical graph volume between zero and `z` is precisely `S x(z)`. -/
theorem integral_graphLift_sq {L : ℝ} (hL : 0 < L)
    (G : C(AddCircle (1 : ℝ), ℝ)) (hG : ∀ x, 0 < G x) (z : ℝ) :
    (∫ y in 0..z, graphLift hL G hG y ^ 2) =
      volumePeriod L G * (axialCoordinate hL G hG).symm z := by
  let e := axialCoordinate hL G hG
  let S := volumePeriod L G
  have hDeriv (y : ℝ) : HasDerivAt (fun u => S * e.symm u) (graphLift hL G hG y ^ 2) y := by
    have h := (hasDerivAt_axialCoordinate_symm hL G hG y).const_mul S
    have hCancel : S * (S * inverseSquare G (e.symm y))⁻¹ = graphLift hL G hG y ^ 2 := by
      rw [inverseSquare, inv_pow, mul_inv_rev, inv_inv]
      change S * ((liftCircle 1 G (e.symm y)) ^ 2 * S⁻¹) =
        (liftCircle 1 G (e.symm y)) ^ 2
      rw [mul_left_comm, mul_inv_cancel₀ (volumePeriod_pos hL G hG).ne', mul_one]
    rwa [hCancel] at h
  have hCont : Continuous (graphLift hL G hG) :=
    (G.continuous.comp (AddCircle.continuous_mk' 1)).comp e.symm.continuous
  have hZero : e.symm 0 = 0 := by
    apply e.injective
    rw [e.apply_symm_apply, axialCoordinate_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hDeriv y)
    ((hCont.pow 2).intervalIntegrable 0 z)]
  change S * e.symm z - S * e.symm 0 = S * e.symm z
  rw [hZero, mul_zero, sub_zero]

theorem integral_graphLift_period_sq {L : ℝ} (hL : 0 < L)
    (G : C(AddCircle (1 : ℝ), ℝ)) (hG : ∀ x, 0 < G x) :
    (∫ z in 0..L, graphLift hL G hG z ^ 2) = volumePeriod L G := by
  rw [integral_graphLift_sq]
  have hOne : axialCoordinate hL G hG 1 = L := by
    simpa only [zero_add, axialCoordinate_zero] using axialCoordinate_add_one hL G hG 0
  have hInvOne : (axialCoordinate hL G hG).symm L = 1 := by
    simpa only [OrderIso.symm_apply_apply] using
      congrArg (fun y : ℝ => (axialCoordinate hL G hG).symm y) hOne.symm
  rw [hInvOne, mul_one]

/-- The model radius before periodization, with the manuscript's smooth cutoff. -/
def rawRadius (m δ : ℝ) (hδ : 2 < δ) (x : ℝ) : ℝ :=
  m * Similarity.profile δ hδ (initialCutoff |x| / m ^ δ)

theorem rawRadius_even (m δ : ℝ) (hδ : 2 < δ) :
    Function.Even (rawRadius m δ hδ) := by
  intro x
  simp only [rawRadius, abs_neg]

theorem rawRadius_inner (m δ : ℝ) (hδ : 2 < δ) {x : ℝ} (hx : |x| ≤ 1 / 8) :
    rawRadius m δ hδ x = m * Similarity.profile δ hδ (x / m ^ δ) := by
  rw [rawRadius, initialCutoff_eq_self hx]
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, neg_div, Similarity.profile_even]

theorem rawRadius_outer (m δ : ℝ) (hδ : 2 < δ) (x : ℝ) (hx : 1 / 4 ≤ |x|) :
    rawRadius m δ hδ x = rawRadius m δ hδ (1 / 4) := by
  simp only [rawRadius, initialCutoff_eq_const hx, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

theorem rawRadius_zero (m δ : ℝ) (hδ : 2 < δ) : rawRadius m δ hδ 0 = m := by
  rw [rawRadius_inner m δ hδ (by norm_num : |(0 : ℝ)| ≤ 1 / 8),
    zero_div, Similarity.profile_zero, mul_one]

theorem le_rawRadius {m : ℝ} (hm : 0 ≤ m) (δ : ℝ) (hδ : 2 < δ) (x : ℝ) :
    m ≤ rawRadius m δ hδ x := by
  simpa only [rawRadius, mul_one] using
    mul_le_mul_of_nonneg_left (Similarity.one_le_profile δ hδ _) hm

private theorem profile_gt_one (δ : ℝ) (hδ : 2 < δ) {y : ℝ} (hy : y ≠ 0) :
    1 < Similarity.profile δ hδ y := by
  refine lt_of_le_of_ne (Similarity.one_le_profile δ hδ y) fun h => hy ?_
  have hc := Similarity.heightCoordinate_profile δ hδ y
  rw [← h, Similarity.heightCoordinate_one] at hc
  exact abs_eq_zero.mp hc.symm

theorem lt_rawRadius {m : ℝ} (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ) {x : ℝ} (hx : x ≠ 0) :
    m < rawRadius m δ hδ x := by
  have hArg : 0 < initialCutoff |x| / m ^ δ :=
    div_pos (initialCutoff_pos (abs_pos.mpr hx)) (Real.rpow_pos_of_pos hm _)
  simpa only [rawRadius, mul_one] using
    mul_lt_mul_of_pos_left (profile_gt_one δ hδ hArg.ne') hm

private theorem contDiff_profile (δ : ℝ) (hδ : 2 < δ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (Similarity.profile δ hδ) :=
  contDiff_iff_contDiffAt.mpr fun x => (Similarity.analyticAt_profile δ hδ x).contDiffAt

theorem contDiff_rawRadius (m δ : ℝ) (hδ : 2 < δ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (rawRadius m δ hδ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hModel : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun y : ℝ => m * Similarity.profile δ hδ (y / m ^ δ)) :=
      contDiff_const.mul ((contDiff_profile δ hδ).comp (contDiff_id.div_const _))
    refine hModel.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with y hy
    apply rawRadius_inner
    simpa only [Real.dist_eq, sub_zero] using
      (le_of_lt (show dist y 0 < (1 / 8 : ℝ) from hy))
  · have hAbs : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun y : ℝ => |y|) x := contDiffAt_abs hx
    have hCut : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun y : ℝ => initialCutoff |y|) x :=
      contDiff_initialCutoff.contDiffAt.comp x hAbs
    exact contDiffAt_const.mul
      ((contDiff_profile δ hδ).contDiffAt.comp x (hCut.div_const _))

/-- The model radius on the unit circle of normalized volume labels. -/
def modelRadius (m δ : ℝ) (hδ : 2 < δ) : C(AddCircle (1 : ℝ), ℝ) :=
  continuousPeriodizeModel (rawRadius m δ hδ) (contDiff_rawRadius m δ hδ).continuous
    (rawRadius_outer m δ hδ)

theorem lift_modelRadius_eq (m δ : ℝ) (hδ : 2 < δ) {x : ℝ} (hx : |x| ≤ 3 / 4) :
    liftCircle 1 (modelRadius m δ hδ) x = rawRadius m δ hδ x := by
  exact periodizeModel_lift_eq (rawRadius_outer m δ hδ) hx

theorem contDiff_lift_modelRadius (m δ : ℝ) (hδ : 2 < δ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle 1 (modelRadius m δ hδ)) :=
  contDiff_lift_periodizeModel (contDiff_rawRadius m δ hδ) (rawRadius_outer m δ hδ)

theorem even_lift_modelRadius (m δ : ℝ) (hδ : 2 < δ) :
    Function.Even (liftCircle 1 (modelRadius m δ hδ)) :=
  even_lift_periodizeModel (rawRadius_even m δ hδ) (rawRadius_outer m δ hδ)

theorem modelRadius_le_iff {m : ℝ} (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ)
    (x : AddCircle (1 : ℝ)) : modelRadius m δ hδ x ≤ m ↔ x = 0 := by
  obtain ⟨y, hy, hToCircle, hValue⟩ := periodizeModel_exists_rep (rawRadius m δ hδ) x
  change modelRadius m δ hδ x = rawRadius m δ hδ y at hValue
  constructor
  · intro h
    have hZero : y = 0 := by
      by_contra hne
      rw [hValue] at h
      exact (not_le_of_gt (lt_rawRadius hm δ hδ hne)) h
    simpa only [hZero, AddCircle.coe_zero] using hToCircle.symm
  · rintro rfl
    change liftCircle 1 (modelRadius m δ hδ) 0 ≤ m
    rw [lift_modelRadius_eq m δ hδ (by norm_num : |(0 : ℝ)| ≤ 3 / 4),
      rawRadius_zero]

theorem le_modelRadius {m : ℝ} (hm : 0 ≤ m) (δ : ℝ) (hδ : 2 < δ)
    (x : AddCircle (1 : ℝ)) : m ≤ modelRadius m δ hδ x := by
  obtain ⟨y, _, _, hy⟩ := periodizeModel_exists_rep (rawRadius m δ hδ) x
  change modelRadius m δ hδ x = rawRadius m δ hδ y at hy
  rw [hy]
  exact le_rawRadius hm δ hδ y

theorem modelRadius_pos {m : ℝ} (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ)
    (x : AddCircle (1 : ℝ)) : 0 < modelRadius m δ hδ x :=
  hm.trans_le (le_modelRadius hm.le δ hδ x)

/-- The physical initial radius as a function of the unnormalized volume label. -/
def labelLift (S m δ : ℝ) (hδ : 2 < δ) (s : ℝ) : ℝ :=
  liftCircle 1 (modelRadius m δ hδ) (s / S)

/-- The neck scale in (asm:initialscales). -/
def neckScale (S m δ : ℝ) : ℝ := S * m ^ δ

theorem neckScale_pos {S m δ : ℝ} (hS : 0 < S) (hm : 0 < m) :
    0 < neckScale S m δ :=
  mul_pos hS (Real.rpow_pos_of_pos hm _)

theorem labelLift_inner (S m δ : ℝ) (hδ : 2 < δ) {s : ℝ} (hs : |s / S| ≤ 1 / 8) :
    labelLift S m δ hδ s = m * Similarity.profile δ hδ (s / neckScale S m δ) := by
  rw [labelLift, lift_modelRadius_eq m δ hδ (hs.trans (by norm_num)),
    rawRadius_inner m δ hδ hs, div_div, neckScale]

theorem labelLift_zero (S m δ : ℝ) (hδ : 2 < δ) : labelLift S m δ hδ 0 = m := by
  rw [labelLift_inner S m δ hδ (by norm_num : |0 / S| ≤ 1 / 8),
    zero_div, Similarity.profile_zero, mul_one]

theorem neckScale_ratio {S m δ : ℝ} (hS : 0 < S) (hm : 0 < m) :
    m ^ δ / neckScale S m δ = S⁻¹ := by
  unfold neckScale
  field_simp [(Real.rpow_pos_of_pos hm δ).ne', hS.ne']

theorem labelLift_curvature {S m δ : ℝ} (hS : 0 < S) (hδ : 2 < δ) :
    iteratedDeriv 2 (labelLift S m δ hδ) 0 =
      m * (neckScale S m δ)⁻¹ ^ 2 * iteratedDeriv 2 (Similarity.profile δ hδ) 0 := by
  let l := neckScale S m δ
  have hLocal : labelLift S m δ hδ =ᶠ[𝓝 (0 : ℝ)]
      fun s => m * Similarity.profile δ hδ (l⁻¹ * s) := by
    have hBound := Metric.ball_mem_nhds (0 : ℝ) (show 0 < S * (1 / 8 : ℝ) by positivity)
    filter_upwards [hBound] with s hs
    have hSmall : |s / S| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos hS, div_le_iff₀ hS, mul_comm]
      exact le_of_lt (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs)
    rw [labelLift_inner S m δ hδ hSmall, div_eq_mul_inv, mul_comm s]
  rw [hLocal.iteratedDeriv_eq 2, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul ((contDiff_profile δ hδ).of_le (by simp)) l⁻¹]
  simp only [mul_zero, mul_assoc, l]

theorem labelLift_curvature_pos {S m δ : ℝ} (hS : 0 < S) (hm : 0 < m) (hδ : 2 < δ) :
    0 < iteratedDeriv 2 (labelLift S m δ hδ) 0 := by
  rw [labelLift_curvature hS hδ]
  have hProf : 0 < iteratedDeriv 2 (Similarity.profile δ hδ) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, Similarity.profile_curvature]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  exact mul_pos (mul_pos hm (pow_pos (inv_pos.mpr (neckScale_pos hS hm)) _)) hProf

theorem neckScale_sq_eq_curvature_ratio {S m δ : ℝ}
    (hS : 0 < S) (hm : 0 < m) (hδ : 2 < δ) :
    neckScale S m δ ^ 2 =
      m * iteratedDeriv 2 (Similarity.profile δ hδ) 0 /
        iteratedDeriv 2 (labelLift S m δ hδ) 0 := by
  have hPos := labelLift_curvature_pos hS hm hδ
  apply (eq_div_iff hPos.ne').mpr
  rw [labelLift_curvature hS hδ]
  field_simp [(neckScale_pos hS hm (δ := δ)).ne']

/-- The model radius in the physical Eulerian coordinate. -/
def modelGraph {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ) :
    C(AddCircle L, ℝ) :=
  graph hL (modelRadius m δ hδ) (modelRadius_pos hm δ hδ) (contDiff_lift_modelRadius m δ hδ)

theorem contDiff_lift_modelGraph {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (modelGraph hL hm δ hδ)) := by
  rw [modelGraph, liftCircle_graph]
  exact contDiff_graphLift hL _ _ (contDiff_lift_modelRadius m δ hδ)

theorem modelGraph_pos {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ)
    (z : AddCircle L) : 0 < modelGraph hL hm δ hδ z := by
  induction z using Quotient.inductionOn with
  | _ z =>
    change 0 < liftCircle L (modelGraph hL hm δ hδ) z
    rw [modelGraph, liftCircle_graph, graphLift]
    exact modelRadius_pos hm δ hδ _

/-- The positive smooth model defines genuine periodic Sobolev data. -/
def modelSobolev {L m : ℝ} [Fact (0 < L)]
    (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ) (s : ℝ) : PeriodicSobolev L s :=
  PeriodicSobolev.ofSmooth s (modelGraph Fact.out hm δ hδ)
    (contDiff_lift_modelGraph Fact.out hm δ hδ)

theorem continuousProfile_modelSobolev {L m s : ℝ} [Fact (0 < L)]
    (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ) (hs : 1 ≤ s) :
    (modelSobolev hm δ hδ s : PeriodicSobolev L s).continuousProfile =
      modelGraph Fact.out hm δ hδ :=
  PeriodicSobolev.continuousProfile_ofSmooth hs _ (contDiff_lift_modelGraph Fact.out hm δ hδ)

/-- The centered inverse-square integral is the inverse-square integral on the unit circle. -/
theorem inverseSquareIntegral_eq_haar (G : C(AddCircle (1 : ℝ), ℝ)) :
    inverseSquareIntegral G =
      ∫ x, ((G x)⁻¹) ^ 2 ∂AddCircle.haarAddCircle := by
  exact integral_liftCircle_centered (fun x => ((G x)⁻¹) ^ 2)

theorem volumePeriod_div (L₁ ε : ℝ) (G : C(AddCircle (1 : ℝ), ℝ)) :
    volumePeriod (L₁ / ε) G = L₁ / (ε * inverseSquareIntegral G) := by
  rw [volumePeriod, div_div]

theorem axialCoordinate_neg {L : ℝ} (hL : 0 < L) (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) (heven : Function.Even (liftCircle 1 G)) (x : ℝ) :
    axialCoordinate hL G hG (-x) = -axialCoordinate hL G hG x := by
  have hEvenDensity : Function.Even (inverseSquare G) := by
    intro y
    simpa only [inverseSquare] using congrArg (fun r : ℝ => (r⁻¹) ^ 2) (heven y)
  have hChange : (∫ y in (0 : ℝ)..x, inverseSquare G y) =
      ∫ y in -x..(0 : ℝ), inverseSquare G y := by
    calc
      _ = ∫ y in (0 : ℝ)..x, inverseSquare G (-y) := by
        apply intervalIntegral.integral_congr
        intro y _
        exact (hEvenDensity y).symm
      _ = _ := by
        simpa only [neg_zero] using
          (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) (f := inverseSquare G))
  have hNeg : (∫ y in (0 : ℝ)..-x, inverseSquare G y) =
      -(∫ y in (0 : ℝ)..x, inverseSquare G y) := by
    rw [intervalIntegral.integral_symm (-x) 0, ← hChange]
  rw [axialCoordinate_eq, axialCoordinate_eq, hNeg, mul_neg]

theorem graphLift_even {L : ℝ} (hL : 0 < L) (G : C(AddCircle (1 : ℝ), ℝ))
    (hG : ∀ x, 0 < G x) (heven : Function.Even (liftCircle 1 G)) :
    Function.Even (graphLift hL G hG) := by
  intro z
  let e := axialCoordinate hL G hG
  have hInv : e.symm (-z) = -e.symm z := e.injective (by
    rw [e.apply_symm_apply, axialCoordinate_neg hL G hG heven, e.apply_symm_apply])
  change liftCircle 1 G (e.symm (-z)) = liftCircle 1 G (e.symm z)
  rw [hInv, heven]

theorem even_lift_modelGraph {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ) :
    Function.Even (liftCircle L (modelGraph hL hm δ hδ)) := by
  rw [modelGraph, liftCircle_graph]
  exact graphLift_even hL _ _ (even_lift_modelRadius m δ hδ)

theorem lift_modelGraph_of_label {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (δ : ℝ) (hδ : 2 < δ) (s : ℝ) :
    let G := modelRadius m δ hδ
    let S := volumePeriod L G
    liftCircle L (modelGraph hL hm δ hδ)
      (axialCoordinate hL G (modelRadius_pos hm δ hδ) (s / S)) = labelLift S m δ hδ s := by
  dsimp only
  rw [modelGraph, liftCircle_graph, graphLift_axialCoordinate]
  rfl

theorem modelGraph_zero {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ) :
    modelGraph hL hm δ hδ 0 = m := by
  simpa only [zero_div, axialCoordinate_zero, labelLift_zero, liftCircle, AddCircle.coe_zero] using
    lift_modelGraph_of_label hL hm δ hδ 0

theorem modelRadius_rpow_bounds (δ : ℝ) (hδ : 2 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ m : ℝ, 0 < m → ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
        c * (m ^ δ + |x|) ≤ (liftCircle 1 (modelRadius m δ hδ) x) ^ δ ∧
        (liftCircle 1 (modelRadius m δ hδ) x) ^ δ ≤ C * (m ^ δ + |x|) := by
  obtain ⟨c, C, hc, hC, hProfile⟩ := profile_rpow_comparable δ hδ
  refine ⟨c / 4, C, by positivity, hC, ?_⟩
  intro m hm x hx
  have hxAbs : |x| ≤ (1 / 2 : ℝ) := abs_le.mpr hx
  rw [lift_modelRadius_eq m δ hδ (hxAbs.trans (by norm_num)), rawRadius]
  have hNeck := hProfile (initialCutoff |x| / m ^ δ)
  exact scaled_profile_rpow_bounds (f := Similarity.profile δ hδ) hm hc.le hC.le
    (quarter_mul_le_initialCutoff hxAbs (abs_nonneg x)) (initialCutoff_le_self |x|)
    (zero_le_one.trans (Similarity.one_le_profile δ hδ _)) hNeck.1 hNeck.2

/-- The strict scale margins in (asm:initialscales), uniform in the two small parameters. -/
theorem model_inverse_neck_scale_bounds (δ : ℝ) (hδ : 2 < δ) {L₁ : ℝ} (hL₁ : 0 < L₁) :
    ∃ cLambda CLambda : ℝ, 0 < cLambda ∧ 0 < CLambda ∧
      ∀ {m ε : ℝ}, 0 < m → m ≤ 1 → 0 < ε →
        let S := volumePeriod (L₁ / ε) (modelRadius m δ hδ)
        cLambda * ε < m ^ δ / neckScale S m δ ∧
          m ^ δ / neckScale S m δ < CLambda * ε := by
  obtain ⟨c, C, hc, hC, hModel⟩ := modelRadius_rpow_bounds δ hδ
  obtain ⟨cLambda, CLambda, hLower, hUpper, hScale⟩ := model_inverse_scale_bounds hδ hc hC hL₁
  refine ⟨cLambda, CLambda, hLower, hUpper, ?_⟩
  intro m ε hm hm₁ hε
  dsimp only
  have hG := modelRadius_pos hm δ hδ
  have hSmooth := contDiff_lift_modelRadius m δ hδ
  rw [neckScale_ratio (volumePeriod_pos (div_pos hL₁ hε) _ hG) hm, volumePeriod_div]
  have h := hScale hm hm₁ hε hSmooth.continuous.continuousOn
    (fun x _ => hG (x : AddCircle (1 : ℝ)))
    (fun x hx => (hModel m hm x hx).1) (fun x hx => (hModel m hm x hx).2)
  simpa only [inverseSquareIntegral, inverseSquare, inv_pow] using h

/-- A uniform exterior height gap on the centered fundamental interval. -/
theorem exists_model_exterior_height (δ : ℝ) (hδ : 2 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ m : ℝ, 0 < m → ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), 1 / 16 ≤ |x| →
        c₀ < liftCircle 1 (modelRadius m δ hδ) x := by
  obtain ⟨c, C, hc, hC, hModel⟩ := modelRadius_rpow_bounds δ hδ
  let b := (c / 16) ^ (1 / δ)
  have hb : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have hbPow : b ^ δ = c / 16 := by
    dsimp only [b]
    rw [← Real.rpow_mul (by positivity : 0 ≤ c / 16), div_mul_cancel₀ _ (by linarith : δ ≠ 0),
      Real.rpow_one]
  refine ⟨min 1 (b / 2), lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro m hm x hx hf
  have hM : c / 16 ≤ (liftCircle 1 (modelRadius m δ hδ) x) ^ δ := by
    apply le_trans _ (hModel m hm x hx).1
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hm.le δ]) hc.le
  have hB : b ≤ liftCircle 1 (modelRadius m δ hδ) x := by
    by_contra! h
    have hPos := modelRadius_pos hm δ hδ (x : AddCircle (1 : ℝ))
    have hP := Real.rpow_lt_rpow hPos.le h (by linarith : 0 < δ)
    rw [hbPow] at hP
    exact hM.not_gt hP
  exact (min_le_right _ _).trans_lt ((half_lt_self hb).trans_le hB)

private theorem strictMonoOn_profile_nonneg (δ : ℝ) (hδ : 2 < δ) :
    StrictMonoOn (Similarity.profile δ hδ) (Ici 0) := by
  intro x hx y hy hxy
  apply lt_of_not_ge
  intro h
  have hCoordinate := (Similarity.strictMonoOn_heightCoordinate hδ).monotoneOn
    (Similarity.one_le_profile δ hδ y) (Similarity.one_le_profile δ hδ x) h
  rw [Similarity.heightCoordinate_profile, Similarity.heightCoordinate_profile,
    abs_of_nonneg hy, abs_of_nonneg hx] at hCoordinate
  exact hxy.not_ge hCoordinate

theorem monotoneOn_rawRadius_nonneg {m : ℝ} (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ) :
    MonotoneOn (rawRadius m δ hδ) (Ici 0) := by
  have hCutPos (u : ℝ) (hu : 0 ≤ u) : 0 ≤ initialCutoff u := by
    have h := monotone_initialCutoff hu
    rwa [initialCutoff_eq_self (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
  intro x hx y hy hxy
  simp only [rawRadius, abs_of_nonneg (show 0 ≤ x from hx), abs_of_nonneg (show 0 ≤ y from hy)]
  have hPow : 0 < m ^ δ := Real.rpow_pos_of_pos hm _
  exact mul_le_mul_of_nonneg_left ((strictMonoOn_profile_nonneg δ hδ).monotoneOn
    (div_nonneg (hCutPos x hx) hPow.le) (div_nonneg (hCutPos y hy) hPow.le)
    (div_le_div_of_nonneg_right (monotone_initialCutoff hxy) hPow.le)) hm.le

private theorem strictMonoOn_rawRadius_inner {m : ℝ} (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ) :
    StrictMonoOn (rawRadius m δ hδ) (Icc 0 (1 / 8)) := by
  intro x hx y hy hxy
  rw [rawRadius_inner m δ hδ (by simpa only [abs_of_nonneg hx.1] using hx.2),
    rawRadius_inner m δ hδ (by simpa only [abs_of_nonneg hy.1] using hy.2)]
  have hPow : 0 < m ^ δ := Real.rpow_pos_of_pos hm _
  exact mul_lt_mul_of_pos_left (strictMonoOn_profile_nonneg δ hδ
    (div_nonneg hx.1 hPow.le) (div_nonneg hy.1 hPow.le)
    (div_lt_div_of_pos_right hxy hPow)) hm

private theorem rawRadius_abs (m δ : ℝ) (hδ : 2 < δ) (x : ℝ) :
    rawRadius m δ hδ |x| = rawRadius m δ hδ x := by
  simp only [rawRadius, abs_abs]

theorem deriv_rawRadius_pos {m x : ℝ} (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ)
    (hx : 0 < x) (hx' : x < 1 / 8) : 0 < deriv (rawRadius m δ hδ) x := by
  let f := Similarity.profile δ hδ
  let p := m ^ δ
  have hp : 0 < p := Real.rpow_pos_of_pos hm _
  have hArg : 0 < x / p := div_pos hx hp
  have hHeight : 1 < f (x / p) := profile_gt_one δ hδ hArg.ne'
  have hProfile : 0 < deriv f (x / p) := by
    have h := Similarity.profile_deriv_mul_label δ hδ (x / p)
    change x / p * deriv f (x / p) =
      (f (x / p) - 1) * (f (x / p) + (2 * δ - 1)) / (δ * f (x / p)) at h
    have hRight : 0 <
        (f (x / p) - 1) * (f (x / p) + (2 * δ - 1)) / (δ * f (x / p)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    rw [← h] at hRight
    exact pos_of_mul_pos_right hRight hArg.le
  have hRange : ∀ᶠ y in 𝓝 x, |y| < (1 / 8 : ℝ) :=
    (continuous_abs.continuousAt.eventually_lt continuousAt_const (by
      rw [abs_of_pos hx]
      exact hx'))
  have hLocal : rawRadius m δ hδ =ᶠ[𝓝 x] (fun y => m * f (y / p)) :=
    hRange.mono fun y hy => rawRadius_inner m δ hδ hy.le
  have hF : HasDerivAt f (deriv f (x / p)) (x / p) :=
    (Similarity.analyticAt_profile δ hδ (x / p)).differentiableAt.hasDerivAt
  have hA : HasDerivAt (fun y : ℝ => y / p) (1 / p) x :=
    (hasDerivAt_id x).div_const p
  have hComp : HasDerivAt (f ∘ fun y : ℝ => y / p)
      (deriv f (x / p) * (1 / p)) x := hF.comp x hA
  have hD : HasDerivAt (fun y => m * f (y / p))
      (m * (deriv f (x / p) * (1 / p))) x := hComp.const_mul m
  rw [hLocal.deriv_eq, hD.deriv]
  exact mul_pos hm (mul_pos hProfile (one_div_pos.mpr hp))

/-- A level below the exterior height has one inner radial crossing with nonzero slope. -/
theorem exists_rawRadius_crossing {m c₀ : ℝ} (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ)
    (hBelow : m < c₀) (hAbove : c₀ < rawRadius m δ hδ (1 / 16)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 16 ∧ rawRadius m δ hδ r = c₀ ∧
      0 < deriv (rawRadius m δ hδ) r ∧
      ∀ x : ℝ, rawRadius m δ hδ x < c₀ ↔ |x| < r := by
  have h0 := rawRadius_zero m δ hδ
  have hOrder : (0 : ℝ) ≤ 1 / 16 := by norm_num
  obtain ⟨r, hr, hEq⟩ := intermediate_value_Icc hOrder
    (contDiff_rawRadius m δ hδ).continuous.continuousOn
    (show c₀ ∈ Icc (rawRadius m δ hδ 0) (rawRadius m δ hδ (1 / 16)) from
      ⟨by rw [h0]; exact hBelow.le, hAbove.le⟩)
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne hr.1 ?_
    intro h
    rw [← h, h0] at hEq
    exact hBelow.ne hEq
  have hrUpper : r < 1 / 16 := by
    refine lt_of_le_of_ne hr.2 ?_
    intro h
    rw [h] at hEq
    exact hAbove.ne hEq.symm
  refine ⟨r, hr0, hrUpper, hEq, deriv_rawRadius_pos hm δ hδ hr0 (hrUpper.trans (by norm_num)), ?_⟩
  intro x
  rw [← rawRadius_abs m δ hδ x, ← hEq]
  constructor
  · intro h
    by_contra! hNot
    exact h.not_ge (monotoneOn_rawRadius_nonneg hm δ hδ hr0.le (abs_nonneg x) hNot)
  · intro h
    have hrSmall : r ≤ 1 / 8 := hrUpper.le.trans (by norm_num)
    exact strictMonoOn_rawRadius_inner hm δ hδ ⟨abs_nonneg x, h.le.trans hrSmall⟩
      ⟨hr0.le, hrSmall⟩ h

/-- At a fixed level below the exterior gap, the model neck is a single centered arc. -/
theorem exists_model_neck (δ : ℝ) (hδ : 2 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ {m : ℝ}, 0 < m → m < c₀ →
      ∃ r : ℝ, 0 < r ∧ r < 1 / 16 ∧ liftCircle 1 (modelRadius m δ hδ) r = c₀ ∧
        0 < deriv (liftCircle 1 (modelRadius m δ hδ)) r ∧
        ∀ (S s : ℝ), |s / S| ≤ 1 / 2 → (labelLift S m δ hδ s < c₀ ↔ |s / S| < r) := by
  obtain ⟨c₀, hc₀, hc₁, hOutside⟩ := exists_model_exterior_height δ hδ
  refine ⟨c₀, hc₀, hc₁, ?_⟩
  intro m hm hBelow
  have hAbove : c₀ < rawRadius m δ hδ (1 / 16) := by
    rw [← lift_modelRadius_eq m δ hδ (by norm_num : |(1 / 16 : ℝ)| ≤ 3 / 4)]
    exact hOutside m hm _ (by norm_num : (1 / 16 : ℝ) ∈ Icc (-(1 / 2)) (1 / 2)) (by norm_num)
  obtain ⟨r, hr₀, hr, hEq, hSlope, hSublevel⟩ :=
    exists_rawRadius_crossing hm δ hδ hBelow hAbove
  have hrAbs : |r| < 3 / 4 := by rw [abs_of_pos hr₀]; exact hr.trans (by norm_num)
  have hAgree : liftCircle 1 (modelRadius m δ hδ) =ᶠ[𝓝 r] rawRadius m δ hδ :=
    (continuous_abs.continuousAt.eventually_lt continuousAt_const hrAbs).mono fun x hx =>
      lift_modelRadius_eq m δ hδ hx.le
  refine ⟨r, hr₀, hr, ?_, ?_, ?_⟩
  · rwa [lift_modelRadius_eq m δ hδ hrAbs.le]
  · rwa [hAgree.deriv_eq]
  · intro S s hs
    rw [labelLift, lift_modelRadius_eq m δ hδ (hs.trans (by norm_num))]
    exact hSublevel _

end DropFormation.Manuscript.AppF.Prop01Model
