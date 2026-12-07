import DropFormation.Manuscript.AppA.Lemma01CutCylinder
import DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationCylinder
import DropFormation.Manuscript.AppA.Lemma05CapCompact

/-!
Rellich compactness on the physical open cut of a positive periodic tube.
An axial translation centers the reference cylinder. The radial chart
then transports the compact value projection to the physical cut.
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02PeriodicCutCompact

open Lemma01CutCylinder Lemma01PeriodicGraph Lemma02FixedDomainCompact
open Lemma02FixedDomainCompactDilationCylinder Lemma02WeakH1Closed Lemma05CapCompact

set_option maxHeartbeats 650000 in
/-- The bounded physical cut of a positive C² periodic tube has compact
weak `H¹` value projection into `L²`. -/
theorem isCompactOperator_cutTube_velocityProjection {L : ℝ} (hL : 0 < L)
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (h₂ : ContDiff ℝ 2 (liftCircle L h)) :
    IsCompactOperator (velocityProjection (cutTube h)) := by
  let c : Cartesian := EuclideanSpace.single 2 (L / 2)
  let S : Cartesian ≃ₜ Cartesian := Homeomorph.addRight c
  let U := S ⁻¹' cutCylinder L 1
  have hCenter : c ∈ cutCylinder L 1 := by
    rw [cutCylinder_eq_cutTube_const]
    change ‖(periodicProjection L c).1‖ < 1 ∧ c 2 ∈ Ioo 0 L
    have hTransverse : (periodicProjection L c).1 = 0 := by
      ext i
      fin_cases i
      · change c 0 = 0
        exact PiLp.single_eq_of_ne 2 (by decide : (0 : Fin 3) ≠ 2) (L / 2)
      · change c 1 = 0
        exact PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 3) ≠ 2) (L / 2)
    exact ⟨by rw [hTransverse, norm_zero]; exact zero_lt_one,
      by simpa [c] using (show L / 2 ∈ Ioo 0 L from ⟨half_pos hL, half_lt_self hL⟩)⟩
  have hU0 : (0 : Cartesian) ∈ U := by
    change (0 : Cartesian) + c ∈ cutCylinder L 1
    simpa only [zero_add] using hCenter
  have hUo : IsOpen U := (isOpen_cutCylinder L 1).preimage S.continuous
  have hUb : Bornology.IsBounded U :=
    (((isBounded_cutCylinder hL (zero_lt_one : (0 : ℝ) < 1)).isCompact_closure.image
      S.symm.continuous).isBounded).subset fun x hx => ⟨S x, subset_closure hx, S.symm_apply_apply x⟩
  have hUc : Convex ℝ U :=
    Convex.affine_preimage (AffineEquiv.vaddConst ℝ c).toAffineMap (convex_cutCylinder L 1)
  have hCompact : IsCompactOperator (velocityProjection U) :=
    isCompactOperator_convex_valueProjection (F := Cartesian) hUo hUb hUc hU0
  let T := cutTubeChart (R := 1) zero_lt_one hc hp
  let F := S.trans T
  have hS : ContDiff ℝ 1 S := by
    change ContDiff ℝ 1 (fun x : Cartesian => x + c)
    exact contDiff_id.add contDiff_const
  have hSI : ContDiff ℝ 1 S.symm := by
    change ContDiff ℝ 1 (fun x : Cartesian => x + -c)
    exact contDiff_id.add contDiff_const
  have hT : ContDiff ℝ 1 T := (cutTubeChart_contDiff zero_lt_one hc hp h₂).of_le (by norm_num)
  have hTI : ContDiff ℝ 1 T.symm := cutTubeChart_symm_contDiff zero_lt_one hc hp (h₂.of_le (by norm_num))
  have hF : ContDiff ℝ 1 F := hT.comp hS
  have hFI : ContDiff ℝ 1 F.symm := hSI.comp hTI
  have hTPre : T ⁻¹' cutTube h = cutCylinder L 1 := by
    rw [← cutTubeChart_image_cutCylinder zero_lt_one hc hp]
    exact preimage_image_eq _ T.injective
  have hFPre : F ⁻¹' cutTube h = U := by
    change S ⁻¹' (T ⁻¹' cutTube h) = S ⁻¹' cutCylinder L 1
    rw [hTPre]
  exact isCompactOperator_chart_velocityProjection F hF hFI (isOpen_cutTube hc) hUo hFPre hUb hCompact

end DropFormation.Manuscript.AppA.Lemma02PeriodicCutCompact
