import DropFormation.Manuscript.AppA.Lemma01SegmentLimit
import DropFormation.Manuscript.AppA.Lemma01TruncatedVector

/-!
# The test limit of the truncated Bogovskiĭ field

The Cartesian component pairings converge to the corresponding summands
of the segment integral. A finite sum and the interchange of the source
and centre integrals give the vector pairing in Appendix A.1.
-/

namespace DropFormation.Manuscript.AppA.Lemma01TruncatedPairing

open Filter Function MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01DivergenceIdentity
open DropFormation.Manuscript.AppA.Lemma01SegmentLimit
open DropFormation.Manuscript.AppA.Lemma01TruncatedKernel
open DropFormation.Manuscript.AppA.Lemma01TruncatedVector
open scoped BigOperators InnerProductSpace Topology

noncomputable section

private def testCoordinate (v : Cartesian → Cartesian) (i : Fin 3) (x : Cartesian) : ℝ :=
  v x i

private theorem continuous_testCoordinate {v : Cartesian → Cartesian} (hv : Continuous v)
    (i : Fin 3) : Continuous (testCoordinate v i) :=
  (EuclideanSpace.proj i).continuous.comp hv

private theorem compactSupport_testCoordinate {v : Cartesian → Cartesian} (hv : HasCompactSupport v)
    (i : Fin 3) : HasCompactSupport (testCoordinate v i) :=
  hv.comp_left (g := EuclideanSpace.proj i) (map_zero _)

private theorem contDiff_coordinateWeight {q : Cartesian → ℝ} (hq : ContDiff ℝ 1 q)
    (i : Fin 3) : ContDiff ℝ 1 (coordinateProduct q i) :=
  (EuclideanSpace.proj i).contDiff.mul hq

private theorem compactSupport_coordinateWeight {q : Cartesian → ℝ} (hq : HasCompactSupport q)
    (i : Fin 3) : HasCompactSupport (coordinateProduct q i) := by
  change HasCompactSupport ((fun x : Cartesian ↦ x i) * q)
  exact hq.mul_left

private theorem real_inner_coordinates (x y : Cartesian) :
    ⟪x, y⟫_ℝ = ∑ i : Fin 3, x i * y i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

private def componentIntegrand (g φ ψ : Cartesian → ℝ) (t : ℝ)
    (p : Cartesian × Cartesian) : ℝ :=
  (g p.2 * φ p.1) * ψ (segmentPoint p.2 p.1 t)

private theorem integrable_componentIntegrand {g φ ψ : Cartesian → ℝ}
    (hg : Continuous g) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hgK : HasCompactSupport g) (hφK : HasCompactSupport φ) (t : ℝ) :
    Integrable (componentIntegrand g φ ψ t) ((volume : Measure Cartesian).prod volume) := by
  let K := tsupport φ ×ˢ tsupport g
  have hK : IsCompact K := hφK.prod hgK
  have hSeg : Continuous (fun p : Cartesian × Cartesian ↦ segmentPoint p.2 p.1 t) := by
    unfold segmentPoint
    fun_prop
  have hCont : Continuous (componentIntegrand g φ ψ t) :=
    ((hg.comp continuous_snd).mul (hφ.comp continuous_fst)).mul (hψ.comp hSeg)
  refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
    (hCont.continuousOn.integrableOn_compact hK)
  intro p hp
  by_contra hAway
  by_cases hφp : p.1 ∈ tsupport φ
  · have hgp : p.2 ∉ tsupport g := fun h ↦ hAway ⟨hφp, h⟩
    exact hp (by simp only [componentIntegrand, image_eq_zero_of_notMem_tsupport hgp, zero_mul])
  · exact hp (by simp only [componentIntegrand, image_eq_zero_of_notMem_tsupport hφp, mul_zero,
      zero_mul])

private theorem integral_componentIntegrand_eq_timeSegmentPairing {g φ ψ : Cartesian → ℝ}
    (hg : Continuous g) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hgK : HasCompactSupport g) (hφK : HasCompactSupport φ) (t : ℝ) :
    (∫ p, componentIntegrand g φ ψ t p ∂((volume : Measure Cartesian).prod volume)) =
      timeSegmentPairing g φ ψ t := by
  rw [integral_prod_symm _ (integrable_componentIntegrand hg hφ hψ hgK hφK t)]
  unfold timeSegmentPairing
  apply integral_congr_ae
  exact Eventually.of_forall fun y ↦ by
    simp only [componentIntegrand, mul_assoc, integral_const_mul]

private theorem continuous_timeSegmentPairing_of_compact {g φ ψ : Cartesian → ℝ}
    (hg : Continuous g) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hgK : HasCompactSupport g) (hφK : HasCompactSupport φ) (hψK : HasCompactSupport ψ) :
    Continuous (timeSegmentPairing g φ ψ) := by
  obtain ⟨C, hC⟩ := hψ.norm.bddAbove_range_of_hasCompactSupport hψK.norm
  exact continuous_timeSegmentPairing hg.measurable (hg.integrable_of_hasCompactSupport hgK)
    hφ.measurable (hφ.integrable_of_hasCompactSupport hφK) hψ
    (fun x ↦ hC (mem_range_self x))

/-- The original vector pairing is the sum of its scalar segment
components, with the centre factor preceding the source factor. -/
private theorem segmentPairing_eq_sum_components {q ω : Cartesian → ℝ} {v : Cartesian → Cartesian}
    (hq : ContDiff ℝ 1 q) (hω : ContDiff ℝ 1 ω) (hv : Continuous v)
    (hqK : HasCompactSupport q) (hωK : HasCompactSupport ω) (hvK : HasCompactSupport v) :
    segmentPairing q ω v = ∑ i : Fin 3,
      ((∫ t in (0 : ℝ)..1, timeSegmentPairing q (coordinateProduct ω i) (testCoordinate v i) t) -
        (∫ t in (0 : ℝ)..1, timeSegmentPairing (coordinateProduct q i) ω (testCoordinate v i) t)) := by
  let P := fun (i : Fin 3) ↦ timeSegmentPairing q (coordinateProduct ω i) (testCoordinate v i)
  let N := fun (i : Fin 3) ↦ timeSegmentPairing (coordinateProduct q i) ω (testCoordinate v i)
  have hPC (i : Fin 3) : Continuous (P i) :=
    continuous_timeSegmentPairing_of_compact hq.continuous
      (contDiff_coordinateWeight hω i).continuous (continuous_testCoordinate hv i)
      hqK (compactSupport_coordinateWeight hωK i) (compactSupport_testCoordinate hvK i)
  have hNC (i : Fin 3) : Continuous (N i) :=
    continuous_timeSegmentPairing_of_compact (contDiff_coordinateWeight hq i).continuous
      hω.continuous (continuous_testCoordinate hv i)
      (compactSupport_coordinateWeight hqK i) hωK (compactSupport_testCoordinate hvK i)
  have hTime (t : ℝ) :
      (∫ z : Cartesian, ∫ y : Cartesian, (q y * ω z) * ⟪z - y, v (segmentPoint y z t)⟫_ℝ) =
        ∑ i : Fin 3, (P i t - N i t) := by
    let μ : Measure (Cartesian × Cartesian) := (volume : Measure Cartesian).prod volume
    let F := fun p : Cartesian × Cartesian ↦
      (q p.2 * ω p.1) * ⟪p.1 - p.2, v (segmentPoint p.2 p.1 t)⟫_ℝ
    let FP := fun i : Fin 3 ↦ componentIntegrand q (coordinateProduct ω i) (testCoordinate v i) t
    let FN := fun i : Fin 3 ↦ componentIntegrand (coordinateProduct q i) ω (testCoordinate v i) t
    have hPI (i : Fin 3) : Integrable (FP i) μ :=
      integrable_componentIntegrand hq.continuous (contDiff_coordinateWeight hω i).continuous
        (continuous_testCoordinate hv i) hqK (compactSupport_coordinateWeight hωK i) t
    have hNI (i : Fin 3) : Integrable (FN i) μ :=
      integrable_componentIntegrand (contDiff_coordinateWeight hq i).continuous hω.continuous
        (continuous_testCoordinate hv i) (compactSupport_coordinateWeight hqK i) hωK t
    have hF : F = fun p ↦ ∑ i : Fin 3, (FP i p - FN i p) := by
      funext p
      simp only [F, FP, FN, componentIntegrand, coordinateProduct, testCoordinate,
        real_inner_coordinates, PiLp.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hFI : Integrable F μ := by
      rw [hF]
      exact integrable_finsetSum Finset.univ fun i _ ↦ (hPI i).sub (hNI i)
    calc
      _ = ∫ p, F p ∂μ := (integral_prod F hFI).symm
      _ = ∫ p, ∑ i : Fin 3, (FP i p - FN i p) ∂μ := by rw [hF]
      _ = ∑ i : Fin 3, (∫ p, (FP i p - FN i p) ∂μ) :=
        integral_finsetSum Finset.univ fun i _ ↦ (hPI i).sub (hNI i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_sub (hPI i) (hNI i)]
        exact congrArg₂ (· - ·)
          (integral_componentIntegrand_eq_timeSegmentPairing hq.continuous
            (contDiff_coordinateWeight hω i).continuous (continuous_testCoordinate hv i)
            hqK (compactSupport_coordinateWeight hωK i) t)
          (integral_componentIntegrand_eq_timeSegmentPairing
            (contDiff_coordinateWeight hq i).continuous hω.continuous (continuous_testCoordinate hv i)
            (compactSupport_coordinateWeight hqK i) hωK t)
  unfold segmentPairing
  simp_rw [hTime]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    ((hPC i).intervalIntegrable 0 1).sub ((hNC i).intervalIntegrable 0 1)]
  exact Finset.sum_congr rfl fun i _ ↦
    intervalIntegral.integral_sub ((hPC i).intervalIntegrable 0 1) ((hNC i).intervalIntegrable 0 1)

private theorem integrable_truncatedComponent_mul_compact_test {g φ ψ : Cartesian → ℝ}
    (hg : Continuous g) (hgK : HasCompactSupport g)
    (hφ : ContDiff ℝ 1 φ) (hφK : HasCompactSupport φ)
    (hψ : Continuous ψ) (hψK : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x ↦ truncatedComponent (Ioc ε 1) g φ x * ψ x) := by
  have hFin : volume (Ioc ε (1 : ℝ)) < ⊤ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have hC := (contDiff_and_fderiv_truncatedComponent measurableSet_Ioc hFin hε
    (fun _ ht ↦ ht.1.le) hg.measurable (hg.integrable_of_hasCompactSupport hgK) hφ hφK).1.continuous
  exact (hC.mul hψ).integrable_of_hasCompactSupport hψK.mul_left

/-- Positive truncations of the spatial vector field converge against a
compactly supported continuous test to the pinned segment pairing. -/
theorem tendsto_truncatedBogovskii_inner_test {q ω : Cartesian → ℝ}
    {v : Cartesian → Cartesian} (hq : ContDiff ℝ 1 q) (hω : ContDiff ℝ 1 ω)
    (hv : Continuous v) (hqK : HasCompactSupport q) (hωK : HasCompactSupport ω)
    (hvK : HasCompactSupport v) :
    Tendsto (fun ε ↦ ∫ x : Cartesian, ⟪truncatedBogovskii (Ioc ε 1) q ω x, v x⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 (segmentPairing q ω v)) := by
  let FP := fun (i : Fin 3) (ε : ℝ) (x : Cartesian) ↦
    truncatedComponent (Ioc ε 1) q (coordinateProduct ω i) x * testCoordinate v i x
  let FN := fun (i : Fin 3) (ε : ℝ) (x : Cartesian) ↦
    truncatedComponent (Ioc ε 1) (coordinateProduct q i) ω x * testCoordinate v i x
  let P := fun (i : Fin 3) ↦ ∫ t in (0 : ℝ)..1,
    timeSegmentPairing q (coordinateProduct ω i) (testCoordinate v i) t
  let N := fun (i : Fin 3) ↦ ∫ t in (0 : ℝ)..1,
    timeSegmentPairing (coordinateProduct q i) ω (testCoordinate v i) t
  have hP (i : Fin 3) : Tendsto (fun ε ↦ ∫ x, FP i ε x) (𝓝[>] (0 : ℝ)) (𝓝 (P i)) :=
    tendsto_truncatedComponent_mul_test hq.continuous.measurable
      (hq.continuous.integrable_of_hasCompactSupport hqK)
      (contDiff_coordinateWeight hω i).continuous.measurable
      ((contDiff_coordinateWeight hω i).continuous.integrable_of_hasCompactSupport
        (compactSupport_coordinateWeight hωK i))
      (continuous_testCoordinate hv i) (compactSupport_testCoordinate hvK i)
  have hN (i : Fin 3) : Tendsto (fun ε ↦ ∫ x, FN i ε x) (𝓝[>] (0 : ℝ)) (𝓝 (N i)) :=
    tendsto_truncatedComponent_mul_test (contDiff_coordinateWeight hq i).continuous.measurable
      ((contDiff_coordinateWeight hq i).continuous.integrable_of_hasCompactSupport
        (compactSupport_coordinateWeight hqK i))
      hω.continuous.measurable (hω.continuous.integrable_of_hasCompactSupport hωK)
      (continuous_testCoordinate hv i) (compactSupport_testCoordinate hvK i)
  rw [segmentPairing_eq_sum_components hq hω hv hqK hωK hvK]
  change Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : Fin 3, (P i - N i)))
  have hSum := tendsto_finsetSum Finset.univ fun (i : Fin 3) _ ↦ (hP i).sub (hN i)
  apply (tendsto_congr' ?_).2 hSum
  have hPositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  filter_upwards [hPositive] with ε hε
  have hPI (i : Fin 3) : Integrable (FP i ε) :=
    integrable_truncatedComponent_mul_compact_test hq.continuous hqK
      (contDiff_coordinateWeight hω i) (compactSupport_coordinateWeight hωK i)
      (continuous_testCoordinate hv i) (compactSupport_testCoordinate hvK i) hε
  have hNI (i : Fin 3) : Integrable (FN i ε) :=
    integrable_truncatedComponent_mul_compact_test (contDiff_coordinateWeight hq i).continuous
      (compactSupport_coordinateWeight hqK i) hω hωK
      (continuous_testCoordinate hv i) (compactSupport_testCoordinate hvK i) hε
  have hEq (x : Cartesian) :
      ⟪truncatedBogovskii (Ioc ε 1) q ω x, v x⟫_ℝ =
        ∑ i : Fin 3, (FP i ε x - FN i ε x) := by
    simp only [real_inner_coordinates, truncatedBogovskii_apply, sub_mul, FP, FN, testCoordinate]
  simp only [hEq]
  calc
    _ = ∑ i : Fin 3, ∫ x, (FP i ε x - FN i ε x) :=
      integral_finsetSum (f := fun i x ↦ FP i ε x - FN i ε x) Finset.univ
        (fun i _ ↦ (hPI i).sub (hNI i))
    _ = _ := Finset.sum_congr rfl fun i _ ↦ integral_sub (hPI i) (hNI i)

/-- On a gradient test, the limit gives the weak divergence equation with
the manuscript's normalization of the source and bump. -/
theorem tendsto_truncatedBogovskii_gradient_test {q ω φ : Cartesian → ℝ}
    (hq : ContDiff ℝ 1 q) (hω : ContDiff ℝ 1 ω) (hφ : ContDiff ℝ 1 φ)
    (hqK : HasCompactSupport q) (hωK : HasCompactSupport ω) (hφK : HasCompactSupport φ)
    (hmean : (∫ y : Cartesian, q y) = 0) (hnorm : (∫ z : Cartesian, ω z) = 1) :
    Tendsto (fun ε ↦ ∫ x : Cartesian, ⟪truncatedBogovskii (Ioc ε 1) q ω x, gradient φ x⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(∫ y : Cartesian, q y * φ y))) := by
  let R := (InnerProductSpace.toDual ℝ Cartesian).symm
  have hGrad : Continuous (gradient φ) := R.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hGradK : HasCompactSupport (gradient φ) :=
    (hφK.fderiv (𝕜 := ℝ)).comp_left (g := R) (map_zero R)
  rw [← segmentPairing_gradient hq.continuous hω.continuous hqK hωK hφ hmean hnorm]
  exact tendsto_truncatedBogovskii_inner_test hq hω hGrad hqK hωK hGradK

end

end DropFormation.Manuscript.AppA.Lemma01TruncatedPairing
