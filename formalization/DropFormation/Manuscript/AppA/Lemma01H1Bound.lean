import DropFormation.Manuscript.AppA.Lemma01Poincare
import DropFormation.Manuscript.AppA.Lemma01TruncationBound

/-!
# The Sobolev bound for the Bogovskiĭ truncations

The segment support remains in the star-shaped domain. The bounded axial
slab contains that support, so Poincaré bounds the undifferentiated field
in terms of the corresponding axial derivative. Summing the Cartesian
gradient entries gives the full Sobolev bound.
-/

namespace DropFormation.Manuscript.AppA.Lemma01H1Bound

open MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01DivergenceIdentity
open DropFormation.Manuscript.AppA.Lemma01Poincare
open DropFormation.Manuscript.AppA.Lemma01TruncationBound
open DropFormation.Manuscript.AppA.Lemma01TruncatedVector
open scoped ContDiff

noncomputable section

theorem norm_axialDerivative_sq_le (u : Cartesian → Cartesian) (x : Cartesian) :
    ‖fderiv ℝ u x (EuclideanSpace.single 2 1)‖ ^ 2 ≤ ‖gradientEntries u x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, norm_gradientEntries_sq, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
    (fun j _ ↦ sq_nonneg (fderiv ℝ u x (EuclideanSpace.single j 1) i))
    (Finset.mem_univ (2 : Fin 3))

/-- The gradient of every positive truncation has the squared scale bound
$C D^5$. Its field norm is controlled by the same gradient estimate and the
length of the axial slab. -/
theorem exists_truncatedBogovskii_H1_bound {bump : Cartesian → ℝ}
    (hω : ContDiff ℝ ∞ bump) (hωK : HasCompactSupport bump) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {q : Cartesian → ℝ}, ContDiff ℝ 1 q → HasCompactSupport q →
        ∀ {U : Set Cartesian}, MeasurableSet U → tsupport q ⊆ U →
          (∀ z ∈ tsupport bump, StarConvex ℝ z U) →
          ∀ {D : ℝ}, 1 ≤ D → U ⊆ Metric.closedBall 0 D →
            ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
              MemLp (truncatedBogovskii (Ioc ε 1) q bump) 2 volume ∧
              MemLp (gradientEntries (truncatedBogovskii (Ioc ε 1) q bump)) 2 volume ∧
              (∫ x : Cartesian, ‖gradientEntries (truncatedBogovskii (Ioc ε 1) q bump) x‖ ^ 2) ≤
                C * D ^ 5 * (∫ y : Cartesian, q y ^ 2) ∧
              (∫ x : Cartesian, ‖truncatedBogovskii (Ioc ε 1) q bump x‖ ^ 2) ≤
                (4 * D ^ 2) * (C * D ^ 5 * (∫ y : Cartesian, q y ^ 2)) := by
  obtain ⟨C, hC, hGrad⟩ := exists_truncatedBogovskii_gradient_L2 hω hωK
  refine ⟨C, hC, ?_⟩
  intro q hq hqK U hU hqSupp hStar D hD hBall ε hε hεhalf
  let u := truncatedBogovskii (Ioc ε 1) q bump
  have hSfin : volume (Ioc ε (1 : ℝ)) < ⊤ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have hu : ContDiff ℝ 1 u := contDiff_truncatedBogovskii measurableSet_Ioc hSfin hε
    (fun _ ht ↦ ht.1.le) hq (hω.of_le (by simp)) hqK hωK
  have huSeg : tsupport u ⊆ segmentSupport q bump :=
    tsupport_truncatedBogovskii_subset measurableSet_Ioc
      (fun _ ht ↦ ⟨hε.le.trans ht.1.le, ht.2⟩) (fun _ ht ↦ hε.trans ht.1) hqK hωK
  have huK : HasCompactSupport u :=
    (isCompact_segmentSupport hqK hωK).of_isClosed_subset isClosed_closure huSeg
  have huBall : tsupport u ⊆ Metric.closedBall 0 D :=
    huSeg.trans ((segmentSupport_subset hqSupp hStar).trans hBall)
  have hSlab : tsupport u ⊆ {x : Cartesian | x 2 ∈ Icc (-D) D} := by
    intro x hx
    have hNorm : ‖x‖ ≤ D := by simpa only [Metric.mem_closedBall, dist_zero_right] using huBall hx
    exact abs_le.mp ((by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x (2 : Fin 3) :
      |x 2| ≤ ‖x‖).trans hNorm)
  have hGradU := hGrad hq hqK hU ((subset_tsupport q).trans hqSupp) hD hBall hε hεhalf
  have hP := cartesian_slab_poincare hu huK (show -D ≤ D by linarith) hSlab
  let A := fun x : Cartesian ↦ fderiv ℝ u x (EuclideanSpace.single 2 1)
  have hContA : Continuous A := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hA : MemLp A 2 volume := hContA.memLp_of_hasCompactSupport (huK.fderiv_apply ℝ _)
  have hAG : (∫ x, ‖A x‖ ^ 2) ≤ ∫ x, ‖gradientEntries u x‖ ^ 2 :=
    integral_mono ((memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).1 hA)
      ((memLp_two_iff_integrable_sq_norm hGradU.1.aestronglyMeasurable).1 hGradU.1)
      (norm_axialDerivative_sq_le u)
  refine ⟨hu.continuous.memLp_of_hasCompactSupport huK, hGradU.1, hGradU.2, ?_⟩
  calc
    _ ≤ (D - -D) ^ 2 * ∫ x, ‖A x‖ ^ 2 := hP
    _ = (4 * D ^ 2) * ∫ x, ‖A x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hAG.trans hGradU.2) (by positivity)

end

end DropFormation.Manuscript.AppA.Lemma01H1Bound
