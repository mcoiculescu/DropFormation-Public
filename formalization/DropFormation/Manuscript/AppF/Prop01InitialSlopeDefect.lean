import DropFormation.Manuscript.S04.Prop02
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The initial slope defect at the neck center

In Proposition F.1 the initial inverse chart has unit slope at the center.
The mean value bound for the slope gives a factor of the distance to the
center. After division by the weighted distance, the remaining exponent
is positive and the quotient extends continuously by zero.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open Filter Set Similarity
open scoped Topology
open DropFormation.Manuscript.S03.Prop01 (deltaZero)
open DropFormation.Manuscript.S04.Prop02 (Chart)

/-- The weighted slope defect, extended by zero at the center. -/
def slopeDefectQuotient (v : ℝ → ℝ) (θ y : ℝ) : ℝ :=
  if y = 0 then 0 else |v y - 1| / |y| ^ θ

@[simp] theorem slopeDefectQuotient_zero (v : ℝ → ℝ) (θ : ℝ) :
    slopeDefectQuotient v θ 0 = 0 := by
  simp [slopeDefectQuotient]

theorem slopeDefectQuotient_nonneg (v : ℝ → ℝ) (θ y : ℝ) :
    0 ≤ slopeDefectQuotient v θ y := by
  by_cases hy : y = 0
  · simpa only [hy, slopeDefectQuotient_zero] using (le_refl (0 : ℝ))
  · rw [slopeDefectQuotient, ite_eq_right hy]
    exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- The scale remaining after the weighted division is |y|^(1 - θ). -/
theorem slopeDefectQuotient_le_of_deriv_bound {v : ℝ → ℝ} {θ B L y : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hZero : v 0 = 1)
    (hDiff : ∀ z ∈ Icc (-L) L, DifferentiableAt ℝ v z)
    (hDerivative : ∀ z ∈ Icc (-L) L, |deriv v z| ≤ B)
    (hy : y ∈ Icc (-L) L) :
    slopeDefectQuotient v θ y ≤ B * |y| ^ (1 - θ) := by
  by_cases hyZero : y = 0
  · rw [hyZero, slopeDefectQuotient_zero]
    exact mul_nonneg hB (Real.rpow_nonneg (abs_nonneg _) _)
  · have hZeroMem : (0 : ℝ) ∈ Icc (-L) L := ⟨neg_nonpos.mpr hL, hL⟩
    have hDerivWithin : ∀ z ∈ Icc (-L) L,
        HasDerivWithinAt v (deriv v z) (Icc (-L) L) z :=
      fun z hz => (hDiff z hz).hasDerivAt.hasDerivWithinAt
    have hLip : |v y - 1| ≤ B * |y| := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDerivWithin
        (fun z hz => by simpa only [Real.norm_eq_abs] using hDerivative z hz)
        (convex_Icc (-L) L) hZeroMem hy
      simpa only [Real.norm_eq_abs, hZero, sub_zero] using h
    have hyPos : 0 < |y| := abs_pos.mpr hyZero
    rw [slopeDefectQuotient, ite_eq_right hyZero]
    calc
      _ ≤ (B * |y|) / |y| ^ θ :=
        div_le_div_of_nonneg_right hLip (Real.rpow_nonneg hyPos.le _)
      _ = B * |y| ^ (1 - θ) := by
        rw [mul_div_assoc, Real.rpow_sub hyPos, Real.rpow_one]

private theorem initialSlopeDefect_le_of_quotient_bound (C : Chart) (μ B : ℝ)
    (hL : 0 < C.Lh) (hB : 0 ≤ B) (hExponent : μ / responseRate deltaZero ≤ 1)
    (hQ : ∀ y ∈ Icc (-C.Lh) C.Lh, slopeDefectQuotient (C.slope 0) (μ / responseRate deltaZero) y ≤
      B * |y| ^ (1 - μ / responseRate deltaZero)) :
    BddAbove (C.initialSlopeDefectSet μ) ∧
      C.initialSlopeDefect μ ≤ B * C.Lh ^ (1 - μ / responseRate deltaZero) := by
  let bound := B * C.Lh ^ (1 - μ / responseRate deltaZero)
  have hMem : ∀ d ∈ C.initialSlopeDefectSet μ, d ≤ bound := by
    rintro d ⟨y, hy, hyZero, rfl⟩
    have hAt := hQ y hy
    rw [slopeDefectQuotient, ite_eq_right hyZero] at hAt
    exact hAt.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg y) (abs_le.mpr hy) (sub_nonneg.mpr hExponent)) hB)
  have hNonempty : (C.initialSlopeDefectSet μ).Nonempty :=
    ⟨_, C.Lh, ⟨by linarith, le_rfl⟩, hL.ne', rfl⟩
  exact ⟨⟨bound, hMem⟩, csSup_le hNonempty hMem⟩

/-- A bound on the derivative of the initial slope bounds
the exact supremum in the initial chart conditions. -/
theorem initialSlopeDefect_le_of_deriv_bound (C : Chart) (μ B : ℝ)
    (hL : 0 < C.Lh) (hB : 0 ≤ B) (hExponent : μ / responseRate deltaZero ≤ 1)
    (hZero : C.slope 0 0 = 1)
    (hDiff : ∀ y ∈ Icc (-C.Lh) C.Lh, DifferentiableAt ℝ (C.slope 0) y)
    (hDerivative : ∀ y ∈ Icc (-C.Lh) C.Lh, |deriv (C.slope 0) y| ≤ B) :
    BddAbove (C.initialSlopeDefectSet μ) ∧
      C.initialSlopeDefect μ ≤ B * C.Lh ^ (1 - μ / responseRate deltaZero) :=
  initialSlopeDefect_le_of_quotient_bound C μ B hL hB hExponent fun _ hy =>
    slopeDefectQuotient_le_of_deriv_bound hL.le hB hZero hDiff hDerivative hy

/-- The bound with the second derivative of the inverse chart. The slope
only has to agree with the inverse derivative on the signed neck. -/
theorem initialSlopeDefect_le_of_second_deriv_bound (C : Chart) (μ B : ℝ)
    (hL : 0 < C.Lh) (hB : 0 ≤ B) (hExponent : μ / responseRate deltaZero ≤ 1)
    (hZero : C.slope 0 0 = 1) (hS : ContDiff ℝ 2 (C.S 0))
    (hSlope : EqOn (C.slope 0) (deriv (C.S 0)) (Icc (-C.Lh) C.Lh))
    (hSecond : ∀ y ∈ Icc (-C.Lh) C.Lh, |deriv (deriv (C.S 0)) y| ≤ B) :
    BddAbove (C.initialSlopeDefectSet μ) ∧
      C.initialSlopeDefect μ ≤ B * C.Lh ^ (1 - μ / responseRate deltaZero) := by
  have hSZero : deriv (C.S 0) 0 = 1 :=
    (hSlope ⟨neg_nonpos.mpr hL.le, hL.le⟩).symm.trans hZero
  apply initialSlopeDefect_le_of_quotient_bound C μ B hL hB hExponent
  intro y hy
  have hAt := slopeDefectQuotient_le_of_deriv_bound (θ := μ / responseRate deltaZero) hL.le hB hSZero
    (fun z _ => hS.differentiable_deriv_two z) hSecond hy
  simpa only [slopeDefectQuotient, hSlope hy] using hAt

/-- The initial supremum is nonnegative as soon as it is bounded above
and the signed neck has positive radius. -/
theorem initialSlopeDefect_nonneg_of_bddAbove (C : Chart) (μ : ℝ)
    (hL : 0 < C.Lh) (hBound : BddAbove (C.initialSlopeDefectSet μ)) :
    0 ≤ C.initialSlopeDefect μ := by
  have hMem :
      |C.slope 0 C.Lh - 1| / |C.Lh| ^ (μ / responseRate deltaZero) ∈
        C.initialSlopeDefectSet μ :=
    ⟨C.Lh, ⟨by linarith, le_rfl⟩, hL.ne', rfl⟩
  exact (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)).trans
    (le_csSup hBound hMem)

/-- Including the extended value at zero does not change the supremum.
Rescaling the endpoint therefore puts the exact defect on [-1,1]. -/
theorem initialSlopeDefect_eq_sSup_rescaled (C : Chart) (μ : ℝ)
    (hL : 0 < C.Lh) (hBound : BddAbove (C.initialSlopeDefectSet μ)) :
    C.initialSlopeDefect μ =
      sSup ((fun u : Icc (-(1 : ℝ)) 1 =>
        slopeDefectQuotient (C.slope 0) (μ / responseRate deltaZero) (C.Lh * (u : ℝ))) ''
        (univ : Set (Icc (-(1 : ℝ)) 1))) := by
  have hImage : (fun u : Icc (-(1 : ℝ)) 1 =>
      slopeDefectQuotient (C.slope 0) (μ / responseRate deltaZero) (C.Lh * (u : ℝ))) ''
      (univ : Set (Icc (-(1 : ℝ)) 1)) = insert 0 (C.initialSlopeDefectSet μ) := by
    ext d
    rw [mem_insert_iff]
    constructor
    · rintro ⟨u, _, rfl⟩
      have hAbs : |(u : ℝ)| ≤ 1 := abs_le.mpr u.property
      have hyMem : C.Lh * (u : ℝ) ∈ Icc (-C.Lh) C.Lh := by
        apply abs_le.mp
        rw [abs_mul, abs_of_pos hL]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hAbs hL.le
      by_cases hyZero : C.Lh * (u : ℝ) = 0
      · exact Or.inl (by simp only [hyZero, slopeDefectQuotient_zero])
      · refine Or.inr ⟨_, hyMem, hyZero, ?_⟩
        change slopeDefectQuotient (C.slope 0) (μ / responseRate deltaZero) (C.Lh * (u : ℝ)) =
          |C.slope 0 (C.Lh * (u : ℝ)) - 1| / |C.Lh * (u : ℝ)| ^ (μ / responseRate deltaZero)
        rw [slopeDefectQuotient, ite_eq_right hyZero]
    · rintro (rfl | ⟨y, hy, hyZero, rfl⟩)
      · exact ⟨⟨0, by norm_num⟩, mem_univ _, by simp only [mul_zero, slopeDefectQuotient_zero]⟩
      · have hu : y / C.Lh ∈ Icc (-(1 : ℝ)) 1 := by
          apply abs_le.mp
          rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, one_mul]
          exact abs_le.mpr hy
        refine ⟨⟨y / C.Lh, hu⟩, mem_univ _, ?_⟩
        change slopeDefectQuotient (C.slope 0) (μ / responseRate deltaZero)
          (C.Lh * (y / C.Lh)) = _
        rw [← mul_div_assoc, mul_div_cancel_left₀ y hL.ne', slopeDefectQuotient, ite_eq_right hyZero]
  have hNonempty : (C.initialSlopeDefectSet μ).Nonempty :=
    ⟨_, C.Lh, ⟨by linarith, le_rfl⟩, hL.ne', rfl⟩
  have hNonneg : 0 ≤ sSup (C.initialSlopeDefectSet μ) :=
    initialSlopeDefect_nonneg_of_bddAbove C μ hL hBound
  change sSup (C.initialSlopeDefectSet μ) = _
  rw [hImage, csSup_insert hBound hNonempty, sup_eq_right.mpr hNonneg]

/-- Joint continuity of the rescaled quotient on the fixed interval
implies continuity of the exact initial supremum. -/
theorem continuous_initialSlopeDefect_of_rescaled_quotient
    {P : Type*} [TopologicalSpace P] (C : P → Chart) (μ : ℝ)
    (hL : ∀ p, 0 < (C p).Lh) (hBound : ∀ p, BddAbove ((C p).initialSlopeDefectSet μ))
    (hQ : Continuous (fun q : P × Icc (-(1 : ℝ)) 1 =>
      slopeDefectQuotient ((C q.1).slope 0) (μ / responseRate deltaZero)
        ((C q.1).Lh * (q.2 : ℝ)))) :
    Continuous (fun p => (C p).initialSlopeDefect μ) := by
  let Q (p : P) (u : Icc (-(1 : ℝ)) 1) :=
    slopeDefectQuotient ((C p).slope 0) (μ / responseRate deltaZero) ((C p).Lh * (u : ℝ))
  have hEq :
      (fun p => (C p).initialSlopeDefect μ) = fun p => sSup (Q p '' univ) :=
    funext fun p => initialSlopeDefect_eq_sSup_rescaled (C p) μ (hL p) (hBound p)
  rw [hEq]
  exact isCompact_univ.continuous_sSup (f := Q) hQ

/-- The extension by zero is continuous at the center, jointly with the
parameter under a common local second-derivative bound. -/
theorem continuousAt_slopeDefectQuotient_family_center
    {P : Type*} [TopologicalSpace P] {v : P → ℝ → ℝ} {p₀ : P} {θ B r : ℝ}
    (hθ : θ < 1) (hB : 0 ≤ B) (hr : 0 < r)
    (hLocal : ∀ᶠ p in 𝓝 p₀, v p 0 = 1 ∧
      ∀ y ∈ Icc (-r) r, DifferentiableAt ℝ (v p) y ∧ |deriv (v p) y| ≤ B) :
    ContinuousAt (fun q : P × ℝ => slopeDefectQuotient (v q.1) θ q.2) (p₀, 0) := by
  have hp : Tendsto (Prod.fst : P × ℝ → P) (𝓝 (p₀, (0 : ℝ))) (𝓝 p₀) :=
    continuous_fst.continuousAt
  have hy : Tendsto (Prod.snd : P × ℝ → ℝ) (𝓝 (p₀, (0 : ℝ))) (𝓝 0) :=
    continuous_snd.continuousAt
  have hNear : ∀ᶠ q : P × ℝ in 𝓝 (p₀, (0 : ℝ)), q.2 ∈ Icc (-r) r :=
    hy.eventually (Icc_mem_nhds (neg_lt_zero.mpr hr) hr)
  have hUpper : ∀ᶠ q : P × ℝ in 𝓝 (p₀, (0 : ℝ)),
      slopeDefectQuotient (v q.1) θ q.2 ≤ B * |q.2| ^ (1 - θ) := by
    filter_upwards [hp.eventually hLocal, hNear] with q hq hqNear
    exact slopeDefectQuotient_le_of_deriv_bound hr.le hB hq.1
      (fun y hy' => (hq.2 y hy').1) (fun y hy' => (hq.2 y hy').2) hqNear
  have hPower : Continuous (fun y : ℝ => B * |y| ^ (1 - θ)) :=
    continuous_const.mul ((Real.continuous_rpow_const (sub_nonneg.mpr hθ.le)).comp continuous_abs)
  have hLim : Tendsto (fun q : P × ℝ => B * |q.2| ^ (1 - θ))
      (𝓝 (p₀, (0 : ℝ))) (𝓝 0) := by
    have hAt : ContinuousAt (fun y : ℝ => B * |y| ^ (1 - θ)) 0 := hPower.continuousAt
    change Tendsto ((fun y : ℝ => B * |y| ^ (1 - θ)) ∘ (Prod.snd : P × ℝ → ℝ))
      (𝓝 (p₀, (0 : ℝ))) (𝓝 0)
    simpa only [abs_zero, Real.zero_rpow (sub_pos.mpr hθ).ne', mul_zero]
      using hAt.tendsto.comp hy
  change Tendsto _ (𝓝 (p₀, (0 : ℝ))) (𝓝 (slopeDefectQuotient (v p₀) θ 0))
  rw [slopeDefectQuotient_zero]
  exact squeeze_zero' (Eventually.of_forall fun q => slopeDefectQuotient_nonneg (v q.1) θ q.2)
    hUpper hLim

/-- Away from the center, joint continuity of the slope is enough. -/
theorem continuousAt_slopeDefectQuotient_family_of_ne
    {P : Type*} [TopologicalSpace P] {v : P → ℝ → ℝ} {p₀ : P} {θ y₀ : ℝ}
    (hy : y₀ ≠ 0) (hv : ContinuousAt (fun q : P × ℝ => v q.1 q.2) (p₀, y₀)) :
    ContinuousAt (fun q : P × ℝ => slopeDefectQuotient (v q.1) θ q.2) (p₀, y₀) := by
  have hyAbs : 0 < |y₀| := abs_pos.mpr hy
  have hAbs : ContinuousAt (fun q : P × ℝ => |q.2|) (p₀, y₀) :=
    (Continuous.comp' continuous_abs continuous_snd).continuousAt
  have hDen : ContinuousAt (fun q : P × ℝ => |q.2| ^ θ) (p₀, y₀) :=
    ContinuousAt.comp' (f := fun q : P × ℝ => |q.2|) (g := fun y : ℝ => y ^ θ)
      (x := (p₀, y₀)) (Real.continuousAt_rpow_const |y₀| θ (Or.inl hyAbs.ne')) hAbs
  have hQuot : ContinuousAt (fun q : P × ℝ => |v q.1 q.2 - 1| / |q.2| ^ θ) (p₀, y₀) :=
    (hv.sub continuousAt_const).abs.div hDen (Real.rpow_pos_of_pos hyAbs θ).ne'
  have hSnd : Tendsto (Prod.snd : P × ℝ → ℝ) (𝓝 (p₀, y₀)) (𝓝 y₀) :=
    continuous_snd.continuousAt
  have hEq : (fun q : P × ℝ => slopeDefectQuotient (v q.1) θ q.2) =ᶠ[𝓝 (p₀, y₀)]
      (fun q => |v q.1 q.2 - 1| / |q.2| ^ θ) :=
    (hSnd.eventually (eventually_ne_nhds hy)).mono fun q hq =>
      by simp only [slopeDefectQuotient, ite_eq_right hq]
  exact (continuousAt_congr hEq).mpr hQuot

/-- The small-data use of the bound. If the derivative bounds shrink to
zero and the neck radii converge, the exact initial defect tends to zero. -/
theorem tendsto_initialSlopeDefect_zero_of_deriv_bound
    {P : Type*} {l : Filter P} {C : P → Chart} {B : P → ℝ} {μ L : ℝ}
    (hExponent : μ / responseRate deltaZero ≤ 1)
    (hB : Tendsto B l (𝓝 0)) (hL : Tendsto (fun p => (C p).Lh) l (𝓝 L))
    (hLocal : ∀ᶠ p in l, 0 < (C p).Lh ∧ 0 ≤ B p ∧ (C p).slope 0 0 = 1 ∧
      ∀ y ∈ Icc (-(C p).Lh) (C p).Lh,
        DifferentiableAt ℝ ((C p).slope 0) y ∧ |deriv ((C p).slope 0) y| ≤ B p) :
    Tendsto (fun p => (C p).initialSlopeDefect μ) l (𝓝 0) := by
  have hEst : ∀ᶠ p in l, 0 ≤ (C p).initialSlopeDefect μ ∧
      (C p).initialSlopeDefect μ ≤ B p * (C p).Lh ^ (1 - μ / responseRate deltaZero) := by
    filter_upwards [hLocal] with p hp
    obtain ⟨hBound, hLe⟩ := initialSlopeDefect_le_of_deriv_bound (C p) μ (B p)
      hp.1 hp.2.1 hExponent hp.2.2.1 (fun y hy => (hp.2.2.2 y hy).1)
      (fun y hy => (hp.2.2.2 y hy).2)
    exact ⟨initialSlopeDefect_nonneg_of_bddAbove (C p) μ hp.1 hBound, hLe⟩
  have hPow : Tendsto (fun p => (C p).Lh ^ (1 - μ / responseRate deltaZero)) l
      (𝓝 (L ^ (1 - μ / responseRate deltaZero))) :=
    (Real.continuous_rpow_const (sub_nonneg.mpr hExponent)).continuousAt.tendsto.comp hL
  have hLim : Tendsto (fun p => B p * (C p).Lh ^ (1 - μ / responseRate deltaZero)) l (𝓝 0) := by
    simpa only [zero_mul] using hB.mul hPow
  exact squeeze_zero' (hEst.mono fun _ hp => hp.1) (hEst.mono fun _ hp => hp.2) hLim

end DropFormation.Manuscript.AppF
