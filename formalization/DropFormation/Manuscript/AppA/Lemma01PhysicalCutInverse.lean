import DropFormation.Manuscript.AppA.Lemma01CutCylinder
import DropFormation.Manuscript.AppA.Lemma01DivergenceInverse
import DropFormation.Manuscript.AppA.Lemma01PiolaCommute

/-!
# The mean-zero divergence lift on the physical cut tube

Take the zero-trace right inverse on the straight cylinder and transport
it across the radial chart by the Piola transformation.
-/

namespace DropFormation.Manuscript.AppA.Lemma01PhysicalCutInverse

open Bornology MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01CutCylinder
open DropFormation.Manuscript.AppA.Lemma01DivergenceInverse
open DropFormation.Manuscript.AppA.Lemma01MeanZeroInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01Piola
open DropFormation.Manuscript.AppA.Lemma01PiolaCommute
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph

noncomputable section

theorem exists_physicalCutTube_meanZeroDivergenceLift {L : ℝ} (hL : 0 < L)
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (h₂ : ContDiff ℝ 2 (liftCircle L h)) :
    ∃ hBounded : IsBounded (cutTube h),
      ∃ B : meanZeroL2 (cutTube h) hBounded →L[ℝ] zeroTraceGraph (cutTube h),
        ∀ q, restrictedDivergence (cutTube h) (B q) = (q : Lp ℝ 2 (volume.restrict (cutTube h))) := by
  let U := cutCylinder L 1
  let F := cutTubeChart (R := 1) zero_lt_one hc hp
  have hU : IsOpen U := isOpen_cutCylinder L 1
  have hUb : IsBounded U := isBounded_cutCylinder hL zero_lt_one
  have hNE : U.Nonempty := nonempty_cutCylinder hL zero_lt_one
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  have hF : ContDiff ℝ 2 F := cutTubeChart_contDiff zero_lt_one hc hp h₂
  have hI : ContDiff ℝ 1 F.symm := cutTubeChart_symm_contDiff zero_lt_one hc hp
    (h₂.of_le (by norm_num))
  have hJ : Continuous (jacobian F) := (contDiff_jacobian F hF hI).continuous
  have hImageBound : IsBounded (F '' U) :=
    (hK.image F.continuous).isBounded.subset (image_mono subset_closure)
  obtain ⟨x, _, hMax⟩ := hK.exists_isMaxOn (hNE.mono subset_closure) hJ.continuousOn
  have hM : 0 ≤ jacobian F x := abs_nonneg _
  have hUpper (y : Cartesian) (hy : y ∈ U) : jacobian F y ≤ jacobian F x :=
    hMax (subset_closure hy)
  obtain ⟨B, hB⟩ := exists_convex_meanZeroDivergenceLift hU hUb hNE (convex_cutCylinder L 1)
  obtain ⟨B', hB'⟩ :=
    exists_cutDomain_meanZeroDivergenceLift F hF hI hU hUb hK hNE hImageBound hM hUpper B hB
  have hFinal : ∃ hBounded : IsBounded (F '' U),
      ∃ B : meanZeroL2 (F '' U) hBounded →L[ℝ] zeroTraceGraph (F '' U),
        ∀ q, restrictedDivergence (F '' U) (B q) = (q : Lp ℝ 2 (volume.restrict (F '' U))) :=
    ⟨hImageBound, B', hB'⟩
  have hImage : F '' U = cutTube h := cutTubeChart_image_cutCylinder zero_lt_one hc hp
  rw [hImage] at hFinal
  exact hFinal

end

end DropFormation.Manuscript.AppA.Lemma01PhysicalCutInverse
