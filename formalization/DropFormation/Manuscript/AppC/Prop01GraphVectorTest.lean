import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.AppA.Lemma02C1Test

/-!
# Vector test fields for weak graph derivatives

A compactly supported C¹ vector field tests the coordinate weak derivatives
through its divergence. This is the test used by the Piola identity.
-/

namespace DropFormation.Manuscript.AppC.Prop01GraphVectorTest

open ContinuousLinearMap MeasureTheory Set
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma02C1Test (weakDerivative_test_c1)

noncomputable section

private def axis (i : Fin 3) : Cartesian := EuclideanSpace.single i 1

/-- Integration by parts against a vector test with compact support in the open domain. -/
theorem weakDerivative_vectorTest_c1 {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {u : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume Ω u D) (hu : MemLp u 2 (volume.restrict Ω))
    (hD : MemLp D 2 (volume.restrict Ω)) {w : Cartesian → Cartesian}
    (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (hwΩ : tsupport w ⊆ Ω) :
    (∫ y in Ω, divergenceOf (fderiv ℝ w y) • u y) = -(∫ y in Ω, D y (w y)) := by
  let P (i : Fin 3) : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  let g (i : Fin 3) (y : Cartesian) : ℝ := w y i
  let d (i : Fin 3) (y : Cartesian) : ℝ := fderiv ℝ (g i) y (axis i)
  let V (i : Fin 3) (y : Cartesian) : Cartesian := D y (axis i)
  have hg (i : Fin 3) : ContDiff ℝ 1 (g i) := (P i).contDiff.comp hw
  have hgc (i : Fin 3) : HasCompactSupport (g i) := hwc.comp_left (g := P i) (map_zero (P i))
  have hgΩ (i : Fin 3) : tsupport (g i) ⊆ Ω := (tsupport_comp_subset (map_zero (P i)) w).trans hwΩ
  have hCoord (i : Fin 3) (y : Cartesian) : d i y = fderiv ℝ w y (axis i) i := by
    have hd := ((P i).hasFDerivAt).comp y ((hw.differentiable (by norm_num) y).hasFDerivAt)
    change HasFDerivAt (g i) ((P i).comp (fderiv ℝ w y)) y at hd
    exact congrArg (fun L : Cartesian →L[ℝ] ℝ => L (axis i)) hd.fderiv
  have hL2 (i : Fin 3) : MemLp (d i) 2 (volume.restrict Ω) :=
    (((hg i).continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hgc i).fderiv_apply ℝ (axis i))
  have hG2 (i : Fin 3) : MemLp (g i) 2 (volume.restrict Ω) :=
    (hg i).continuous.memLp_of_hasCompactSupport (hgc i)
  have hV2 (i : Fin 3) : MemLp (V i) 2 (volume.restrict Ω) :=
    (ContinuousLinearMap.apply ℝ Cartesian (axis i)).comp_memLp' hD
  have hLeftInt (i : Fin 3) : IntegrableOn (fun y => d i y • u y) Ω :=
    memLp_one_iff_integrable.mp (hu.smul (hL2 i))
  have hRightInt (i : Fin 3) : IntegrableOn (fun y => g i y • V i y) Ω :=
    memLp_one_iff_integrable.mp ((hV2 i).smul (hG2 i))
  have hRight (y : Cartesian) : D y (w y) = ∑ i : Fin 3, g i y • V i y := by
    have hwSum : (∑ i : Fin 3, g i y • axis i) = w y := by
      simpa only [g, axis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (w y)
    calc
      _ = D y (∑ i : Fin 3, g i y • axis i) := congrArg (D y) hwSum.symm
      _ = _ := by simp only [V, map_sum, map_smul]
  have hLeft (y : Cartesian) : divergenceOf (fderiv ℝ w y) • u y =
      ∑ i : Fin 3, d i y • u y := by
    simp only [hCoord, divergenceOf, axis, Finset.sum_smul]
  calc
    _ = ∫ y in Ω, ∑ i : Fin 3, d i y • u y := by
      apply setIntegral_congr_fun hΩ.measurableSet
      exact fun y _ => hLeft y
    _ = ∑ i : Fin 3, ∫ y in Ω, d i y • u y :=
      integral_finsetSum Finset.univ fun i _ => hLeftInt i
    _ = ∑ i : Fin 3, -(∫ y in Ω, g i y • V i y) := by
      apply Finset.sum_congr rfl
      intro i _
      exact weakDerivative_test_c1 hΩ hWeak hu hD (hg i) (hgc i) (hgΩ i) (axis i)
    _ = -(∫ y in Ω, ∑ i : Fin 3, g i y • V i y) := by
      rw [Finset.sum_neg_distrib, integral_finsetSum Finset.univ fun i _ => hRightInt i]
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun hΩ.measurableSet
      exact fun y _ => (hRight y).symm

end

end DropFormation.Manuscript.AppC.Prop01GraphVectorTest
