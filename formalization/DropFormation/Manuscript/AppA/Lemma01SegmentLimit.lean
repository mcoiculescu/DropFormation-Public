import DropFormation.Manuscript.AppA.Lemma01TruncatedKernel

/-!
# Scalar test limits of the truncated segment components

The compactly supported spatial tests give absolutely integrable
pairings. Their time integrands are continuous by dominated convergence,
so the lower truncation can tend to zero in the distributional pairing.
-/

namespace DropFormation.Manuscript.AppA.Lemma01SegmentLimit

open Filter Function MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01DivergenceIdentity
open DropFormation.Manuscript.AppA.Lemma01TruncatedKernel
open scoped Topology

noncomputable section

/-- One scalar contribution to the segment pairing at time $t$. -/
def timeSegmentPairing (g φ ψ : Cartesian → ℝ) (t : ℝ) : ℝ :=
  ∫ y : Cartesian, g y * (∫ z : Cartesian, φ z * ψ (segmentPoint y z t))

theorem continuous_timeSegmentPairing {g φ ψ : Cartesian → ℝ}
    (hg : Measurable g) (hg₁ : Integrable g) (hφ : Measurable φ) (hφ₁ : Integrable φ)
    (hψ : Continuous ψ) {C : ℝ} (hψB : ∀ x, ‖ψ x‖ ≤ C) :
    Continuous (timeSegmentPairing g φ ψ) := by
  let μ := (volume : Measure Cartesian).prod (volume : Measure Cartesian)
  let F := fun t (p : Cartesian × Cartesian) ↦
    (g p.1 * φ p.2) * ψ (segmentPoint p.1 p.2 t)
  let M := fun p : Cartesian × Cartesian ↦ C * (‖g p.1‖ * ‖φ p.2‖)
  have hMajor : Integrable M μ := (hg₁.norm.mul_prod hφ₁.norm).const_mul C
  have hMeas (t : ℝ) : Measurable (F t) := by
    have hSeg : Continuous (fun p : Cartesian × Cartesian ↦ segmentPoint p.1 p.2 t) := by
      unfold segmentPoint
      fun_prop
    exact ((hg.comp measurable_fst).mul (hφ.comp measurable_snd)).mul
      ((hψ.comp hSeg).measurable)
  have hBound (t : ℝ) (p : Cartesian × Cartesian) : ‖F t p‖ ≤ M p := by
    dsimp only [F, M]
    rw [norm_mul, norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hψB _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hInt (t : ℝ) : Integrable (F t) μ :=
    hMajor.mono' (hMeas t).aestronglyMeasurable (Eventually.of_forall (hBound t))
  have hCont₀ : Continuous (fun t ↦ ∫ p, F t p ∂μ) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    apply tendsto_integral_filter_of_dominated_convergence M
    · exact Eventually.of_forall fun s ↦ (hMeas s).aestronglyMeasurable
    · exact Eventually.of_forall fun s ↦ Eventually.of_forall (hBound s)
    · exact hMajor
    · refine Eventually.of_forall fun p ↦ ?_
      have hSeg : Continuous (segmentPoint p.1 p.2) :=
        continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_segmentPoint p.1 p.2 s).continuousAt
      have h : Continuous (fun s ↦ F s p) :=
        continuous_const.mul (hψ.comp hSeg)
      exact h.continuousAt
  have hEq : (fun t ↦ ∫ p, F t p ∂μ) = timeSegmentPairing g φ ψ := by
    funext t
    rw [integral_prod _ (hInt t)]
    apply integral_congr_ae
    exact Eventually.of_forall fun y ↦ by
      dsimp only [F]
      rw [← integral_const_mul]
      simp_rw [mul_assoc]
  exact hEq ▸ hCont₀

/-- Removing the positive lower cutoff recovers the scalar summand of the
original segment pairing. -/
theorem tendsto_truncatedComponent_mul_test {g φ ψ : Cartesian → ℝ}
    (hg : Measurable g) (hg₁ : Integrable g) (hφ : Measurable φ) (hφ₁ : Integrable φ)
    (hψ : Continuous ψ) (hψK : HasCompactSupport ψ) :
    Tendsto (fun ε ↦ ∫ x : Cartesian, truncatedComponent (Ioc ε 1) g φ x * ψ x)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, timeSegmentPairing g φ ψ t)) := by
  obtain ⟨C, hC⟩ := hψ.norm.bddAbove_range_of_hasCompactSupport hψK.norm
  have hψB (x : Cartesian) : ‖ψ x‖ ≤ C := hC (mem_range_self x)
  have hTime := continuous_timeSegmentPairing hg hg₁ hφ hφ₁ hψ hψB
  have hPositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  have hSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hEq : (fun ε ↦ ∫ x : Cartesian, truncatedComponent (Ioc ε 1) g φ x * ψ x)
      =ᶠ[𝓝[>] (0 : ℝ)] (fun ε ↦ ∫ t in ε..1, timeSegmentPairing g φ ψ t) := by
    filter_upwards [hPositive, hSmall] with ε hε hε₁
    rw [intervalIntegral.integral_of_le hε₁.le]
    have hFin : volume (Ioc ε (1 : ℝ)) < ⊤ :=
      (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
    exact integral_truncatedComponent_mul_test measurableSet_Ioc hFin
      (fun _ ht ↦ hε.trans ht.1) hg hg₁ hφ hφ₁ hψ.measurable hψB
  apply (tendsto_congr' hEq).2
  have hPrim : Continuous (fun ε ↦ ∫ t in (1 : ℝ)..ε, timeSegmentPairing g φ ψ t) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hTime.intervalIntegrable a b) 1
  have hNeg : Continuous (fun ε ↦ -(∫ t in (1 : ℝ)..ε, timeSegmentPairing g φ ψ t)) :=
    continuous_neg.comp hPrim
  have hCont : Continuous (fun ε ↦ ∫ t in ε..(1 : ℝ), timeSegmentPairing g φ ψ t) := by
    simpa only [intervalIntegral.integral_symm (1 : ℝ)] using hNeg
  exact hCont.continuousAt.continuousWithinAt

end

end DropFormation.Manuscript.AppA.Lemma01SegmentLimit
