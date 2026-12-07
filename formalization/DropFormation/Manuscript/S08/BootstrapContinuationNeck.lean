import DropFormation.Manuscript.S06.Prop01Tension
import DropFormation.Manuscript.S08.BootstrapContinuationChart
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The neck inequalities on the fixed parameter interval

The three groups of neck constraints in `boot:bounds-neck` are the
two-sided slope bounds, signed derivatives in the outer ranges, and the
third and fourth derivatives of the central chart. A maximum combines
the excesses on one compact parameter interval.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.BootstrapContinuationNeck

open Set BootstrapContinuationChart
open S06.Prop01Tension (labelBracket)

/-- The neck inequalities with the chosen weak or strict comparison. -/
def NeckBounds (cmp : ℝ → ℝ → Prop) (left right : ℝ → ℝ) (dS : ℝ × ℝ → ℝ)
    (Sjet Xjet : ℕ → ℝ × ℝ → ℝ) (V xStar cutoff radius t : ℝ) : Prop :=
  (∀ y ∈ Icc (left t) (right t),
    cmp (1 / 4) (dS (t, y)) ∧ cmp (dS (t, y)) 4) ∧
  (∀ j ∈ Icc (2 : ℕ) 4, ∀ y ∈ Icc (left t) (right t), cutoff ≤ |y| →
    cmp |Sjet j (t, y)| (2 * V * labelBracket y ^ (1 - (j : ℝ)))) ∧
  (∀ j ∈ Icc (3 : ℕ) 4, ∀ z ∈ Icc (-radius) radius, cmp |Xjet j (t, z)| (2 * xStar))

private def slopeExcess (dS : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  max (1 / 4 - dS p) (dS p - 4)

private def outerExcess (Sjet : ℕ → ℝ × ℝ → ℝ) (V : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  |Sjet j p| - 2 * V * labelBracket p.2 ^ (1 - (j : ℝ))

private def coreExcess (Xjet : ℕ → ℝ × ℝ → ℝ) (xStar : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  |Xjet j p| - 2 * xStar

private def fixedSlopeResidual (left right : ℝ → ℝ) (dS : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  slopeExcess dS (affineChart left right p)

private def fixedOuterResidual (left right : ℝ → ℝ) (Sjet : ℕ → ℝ × ℝ → ℝ)
    (V cutoff : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  max (outerExcess Sjet V j (affineChart left (fun _ => -cutoff) p))
    (outerExcess Sjet V j (affineChart (fun _ => cutoff) right p))

private def fixedCoreResidual (Xjet : ℕ → ℝ × ℝ → ℝ) (xStar radius : ℝ) (j : ℕ)
    (p : ℝ × ℝ) : ℝ :=
  coreExcess Xjet xStar j (affineChart (fun _ => -radius) (fun _ => radius) p)

/-- The largest excess over the neck bounds at a fixed time and parameter. -/
def neckResidual (left right : ℝ → ℝ) (dS : ℝ × ℝ → ℝ)
    (Sjet Xjet : ℕ → ℝ × ℝ → ℝ) (V xStar cutoff radius t u : ℝ) : ℝ :=
  max (fixedSlopeResidual left right dS (t, u))
    (max (max (fixedOuterResidual left right Sjet V cutoff 2 (t, u))
        (max (fixedOuterResidual left right Sjet V cutoff 3 (t, u))
          (fixedOuterResidual left right Sjet V cutoff 4 (t, u))))
      (max (fixedCoreResidual Xjet xStar radius 3 (t, u))
        (fixedCoreResidual Xjet xStar radius 4 (t, u))))

private theorem forall_two_to_four_iff {P : ℕ → Prop} :
    (∀ j ∈ Icc (2 : ℕ) 4, P j) ↔ P 2 ∧ P 3 ∧ P 4 := by
  constructor
  · intro h
    exact ⟨h 2 ⟨le_rfl, by decide⟩, h 3 ⟨by decide, by decide⟩, h 4 ⟨by decide, le_rfl⟩⟩
  · rintro ⟨h₂, h₃, h₄⟩ j hj
    have h₂j : 2 ≤ j := hj.1
    have hj₄ : j ≤ 4 := hj.2
    have h : j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases h with rfl | rfl | rfl
    · exact h₂
    · exact h₃
    · exact h₄

private theorem forall_three_to_four_iff {P : ℕ → Prop} :
    (∀ j ∈ Icc (3 : ℕ) 4, P j) ↔ P 3 ∧ P 4 := by
  constructor
  · intro h
    exact ⟨h 3 ⟨le_rfl, by decide⟩, h 4 ⟨by decide, le_rfl⟩⟩
  · rintro ⟨h₃, h₄⟩ j hj
    have h₃j : 3 ≤ j := hj.1
    have hj₄ : j ≤ 4 := hj.2
    have h : j = 3 ∨ j = 4 := by omega
    rcases h with rfl | rfl
    · exact h₃
    · exact h₄

private theorem forall_fixedSlopeResidual_iff
    {left right : ℝ → ℝ} {dS : ℝ × ℝ → ℝ} {t : ℝ} {P : ℝ → Prop}
    (hOrder : left t ≤ right t) :
    (∀ u ∈ Icc (0 : ℝ) 1, P (fixedSlopeResidual left right dS (t, u))) ↔
      ∀ y ∈ Icc (left t) (right t), P (slopeExcess dS (t, y)) :=
  (forall_affineLabel_iff hOrder (P := fun y => P (slopeExcess dS (t, y)))).symm

private theorem forall_fixedOuterResidual_iff
    {left right : ℝ → ℝ} {Sjet : ℕ → ℝ × ℝ → ℝ} {V cutoff t : ℝ} {j : ℕ} {P : ℝ → Prop}
    (hOrder : left t ≤ -cutoff ∧ -cutoff ≤ cutoff ∧ cutoff ≤ right t)
    (hMax : ∀ a b : ℝ, P (max a b) ↔ P a ∧ P b) :
    (∀ u ∈ Icc (0 : ℝ) 1, P (fixedOuterResidual left right Sjet V cutoff j (t, u))) ↔
      ∀ y ∈ Icc (left t) (right t), cutoff ≤ |y| → P (outerExcess Sjet V j (t, y)) := by
  let Q (y : ℝ) := P (outerExcess Sjet V j (t, y))
  have hCover := outer_signed_ranges hOrder.1 hOrder.2.1 hOrder.2.2
  have hLeft := forall_affineLabel_iff hOrder.1 (P := Q)
  have hRight := forall_affineLabel_iff hOrder.2.2 (P := Q)
  calc
    _ ↔ (∀ u ∈ Icc (0 : ℝ) 1, Q (affineLabel (left t) (-cutoff) u)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, Q (affineLabel cutoff (right t) u)) := by
      simp only [fixedOuterResidual, affineChart, hMax, forall_and, Q]
    _ ↔ (∀ y ∈ Icc (left t) (-cutoff), Q y) ∧ (∀ y ∈ Icc cutoff (right t), Q y) :=
      and_congr hLeft.symm hRight.symm
    _ ↔ _ := by
      constructor
      · rintro ⟨hL, hR⟩ y hy hAbs
        have hMem : y ∈ Icc (left t) (-cutoff) ∪ Icc cutoff (right t) := by
          rw [hCover]
          exact ⟨hy, hAbs⟩
        exact hMem.elim (hL y) (hR y)
      · intro h
        have h₀ (y : ℝ) (hy : y ∈ Icc (left t) (-cutoff) ∪ Icc cutoff (right t)) : Q y := by
          rw [hCover] at hy
          exact h y hy.1 hy.2
        exact ⟨fun y hy => h₀ y (Or.inl hy), fun y hy => h₀ y (Or.inr hy)⟩

private theorem forall_fixedCoreResidual_iff
    {Xjet : ℕ → ℝ × ℝ → ℝ} {xStar radius t : ℝ} {j : ℕ} {P : ℝ → Prop}
    (hRadius : 0 ≤ radius) :
    (∀ u ∈ Icc (0 : ℝ) 1, P (fixedCoreResidual Xjet xStar radius j (t, u))) ↔
      ∀ z ∈ Icc (-radius) radius, P (coreExcess Xjet xStar j (t, z)) :=
  (forall_affineLabel_iff ((neg_nonpos.mpr hRadius).trans hRadius)
    (P := fun z => P (coreExcess Xjet xStar j (t, z)))).symm

private theorem forall_neckResidual_iff
    {left right : ℝ → ℝ} {dS : ℝ × ℝ → ℝ} {Sjet Xjet : ℕ → ℝ × ℝ → ℝ}
    {V xStar cutoff radius t : ℝ} {P : ℝ → Prop}
    (hOrder : left t ≤ -cutoff ∧ -cutoff ≤ cutoff ∧ cutoff ≤ right t)
    (hRadius : 0 ≤ radius) (hMax : ∀ a b : ℝ, P (max a b) ↔ P a ∧ P b) :
    (∀ u ∈ Icc (0 : ℝ) 1, P (neckResidual left right dS Sjet Xjet V xStar cutoff radius t u)) ↔
      (∀ y ∈ Icc (left t) (right t), P (slopeExcess dS (t, y))) ∧
      (∀ j ∈ Icc (2 : ℕ) 4, ∀ y ∈ Icc (left t) (right t), cutoff ≤ |y| →
        P (outerExcess Sjet V j (t, y))) ∧
      (∀ j ∈ Icc (3 : ℕ) 4, ∀ z ∈ Icc (-radius) radius, P (coreExcess Xjet xStar j (t, z))) := by
  have hSpan : left t ≤ right t := hOrder.1.trans (hOrder.2.1.trans hOrder.2.2)
  simp only [neckResidual, hMax, forall_and, forall_two_to_four_iff, forall_three_to_four_iff,
    forall_fixedSlopeResidual_iff hSpan, forall_fixedOuterResidual_iff hOrder hMax,
    forall_fixedCoreResidual_iff hRadius]

/-- The weak fixed-parameter constraints give exactly the weak neck bounds. -/
theorem forall_neckResidual_le_zero_iff
    {left right : ℝ → ℝ} {dS : ℝ × ℝ → ℝ} {Sjet Xjet : ℕ → ℝ × ℝ → ℝ}
    {V xStar cutoff radius t : ℝ}
    (hOrder : left t ≤ -cutoff ∧ -cutoff ≤ cutoff ∧ cutoff ≤ right t)
    (hRadius : 0 ≤ radius) :
    (∀ u ∈ Icc (0 : ℝ) 1, neckResidual left right dS Sjet Xjet V xStar cutoff radius t u ≤ 0) ↔
      NeckBounds (· ≤ ·) left right dS Sjet Xjet V xStar cutoff radius t := by
  rw [forall_neckResidual_iff hOrder hRadius (P := fun r => r ≤ 0) (fun _ _ => max_le_iff)]
  simp only [NeckBounds, slopeExcess, outerExcess, coreExcess, max_le_iff, sub_nonpos]

/-- The strict fixed-parameter constraints give exactly the strict neck bounds. -/
theorem forall_neckResidual_lt_zero_iff
    {left right : ℝ → ℝ} {dS : ℝ × ℝ → ℝ} {Sjet Xjet : ℕ → ℝ × ℝ → ℝ}
    {V xStar cutoff radius t : ℝ}
    (hOrder : left t ≤ -cutoff ∧ -cutoff ≤ cutoff ∧ cutoff ≤ right t)
    (hRadius : 0 ≤ radius) :
    (∀ u ∈ Icc (0 : ℝ) 1, neckResidual left right dS Sjet Xjet V xStar cutoff radius t u < 0) ↔
      NeckBounds (· < ·) left right dS Sjet Xjet V xStar cutoff radius t := by
  rw [forall_neckResidual_iff hOrder hRadius (P := fun r => r < 0) (fun _ _ => max_lt_iff)]
  simp only [NeckBounds, slopeExcess, outerExcess, coreExcess, max_lt_iff, sub_neg]

private theorem continuousOn_max_of_continuousOn {D : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    ContinuousOn (fun p => max (f p) (g p)) D :=
  continuous_max.comp_continuousOn' (hf.prodMk hg)

private theorem continuous_labelBracket_rpow (q : ℝ) :
    Continuous (fun y : ℝ => labelBracket y ^ q) := by
  have h : Continuous labelBracket := Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  exact h.rpow_const fun y => Or.inl (Real.sqrt_pos_of_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg y))).ne'

/-- Continuity on the moving signed graph and fixed central chart yields
joint continuity of all neck excesses on the fixed product. -/
theorem continuousOn_neckResidual
    {times : Set ℝ} {left right : ℝ → ℝ} {dS : ℝ × ℝ → ℝ}
    {Sjet Xjet : ℕ → ℝ × ℝ → ℝ} {V xStar cutoff radius : ℝ}
    (hLeft : ContinuousOn left times) (hRight : ContinuousOn right times)
    (hOrder : ∀ t ∈ times, left t ≤ -cutoff ∧ -cutoff ≤ cutoff ∧ cutoff ≤ right t)
    (hRadius : 0 ≤ radius) (hS : ContinuousOn dS (chartGraph times left right))
    (hOuter : ∀ j ∈ Icc (2 : ℕ) 4, ContinuousOn (Sjet j) (chartGraph times left right))
    (hCore : ∀ j ∈ Icc (3 : ℕ) 4, ContinuousOn (Xjet j) (times ×ˢ Icc (-radius) radius)) :
    ContinuousOn (fun p : ℝ × ℝ => neckResidual left right dS Sjet Xjet V xStar
      cutoff radius p.1 p.2) (times ×ˢ Icc 0 1) := by
  have hSpan (t : ℝ) (ht : t ∈ times) : left t ≤ right t :=
    (hOrder t ht).1.trans ((hOrder t ht).2.1.trans (hOrder t ht).2.2)
  have hS₁ : ContinuousOn (slopeExcess dS) (chartGraph times left right) :=
    continuousOn_max_of_continuousOn (continuousOn_const.sub hS) (hS.sub continuousOn_const)
  have hSlope : ContinuousOn (fixedSlopeResidual left right dS) (times ×ˢ Icc 0 1) :=
    continuousOn_comp_affineChart hLeft hRight hSpan hS₁
  have hSigned (j : ℕ) (hj : j ∈ Icc (2 : ℕ) 4) :
      ContinuousOn (fixedOuterResidual left right Sjet V cutoff j) (times ×ˢ Icc 0 1) := by
    have hWeight : Continuous (fun p : ℝ × ℝ => 2 * V *
        labelBracket p.2 ^ (1 - (j : ℝ))) :=
      continuous_const.mul ((continuous_labelBracket_rpow _).comp continuous_snd)
    have hExcess : ContinuousOn (outerExcess Sjet V j) (chartGraph times left right) :=
      (hOuter j hj).abs.sub hWeight.continuousOn
    obtain ⟨hL, hR⟩ := continuousOn_comp_outer_affineCharts hLeft hRight hOrder hExcess
    exact continuousOn_max_of_continuousOn hL hR
  have hCentral (j : ℕ) (hj : j ∈ Icc (3 : ℕ) 4) :
      ContinuousOn (fixedCoreResidual Xjet xStar radius j) (times ×ˢ Icc 0 1) := by
    have hExcess : ContinuousOn (coreExcess Xjet xStar j)
        (chartGraph times (fun _ => -radius) (fun _ => radius)) :=
      (hCore j hj).abs.sub continuousOn_const
    exact continuousOn_comp_affineChart continuousOn_const continuousOn_const
      (fun _ _ => (neg_nonpos.mpr hRadius).trans hRadius) hExcess
  exact continuousOn_max_of_continuousOn hSlope
    (continuousOn_max_of_continuousOn
      (continuousOn_max_of_continuousOn (hSigned 2 ⟨le_rfl, by decide⟩)
        (continuousOn_max_of_continuousOn (hSigned 3 ⟨by decide, by decide⟩)
          (hSigned 4 ⟨by decide, le_rfl⟩)))
      (continuousOn_max_of_continuousOn (hCentral 3 ⟨le_rfl, by decide⟩)
        (hCentral 4 ⟨by decide, le_rfl⟩)))

/-- The common parameter set for all neck excesses is compact. -/
theorem isCompact_neck_parameters : IsCompact (Icc (0 : ℝ) 1) :=
  isCompact_Icc

end DropFormation.Manuscript.S08.BootstrapContinuationNeck
