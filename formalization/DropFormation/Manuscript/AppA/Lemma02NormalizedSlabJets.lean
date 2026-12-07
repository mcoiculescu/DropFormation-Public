import DropFormation.Manuscript.AppA.Lemma02ChartL2Inverse
import DropFormation.Manuscript.AppA.Lemma02RadialSlabBounds
import DropFormation.Manuscript.AppA.Lemma02RadialSymmetry
import DropFormation.Manuscript.AppA.Lemma02SlabFirstKorn

/-!
# Weak H¹ equivalence for normalized radial slab charts
-/

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02NormalizedSlabJets

open AppB.ScreenedPressureSlab AppC.Lemma02RadiusSlab AppC.Prop01GraphChange
open Lemma01Piola Lemma01PiolaDensity Lemma02ChartJets Lemma02ChartL2Inverse Lemma02RadialSlabBounds
  Lemma02RadialSymmetry Lemma02SlabFirstKorn Lemma02SlabSymmetry Lemma02WeakH1Closed Lemma03WeakUniqueness

/-- The profile assumptions retained by the compact closure of the chart family. -/
structure NormalizedSlabHeight where
  height : ℝ → ℝ
  contDiff : ContDiff ℝ 1 height
  pos : ∀ z, 0 < height z
  heightBounds : ∀ z ∈ Icc (-1) 1, (9 / 10 : ℝ) ≤ height z ∧ height z ≤ 11 / 10
  slopeBound : ∀ z ∈ Icc (-1) 1, |deriv height z| ≤ 1 / 40

namespace NormalizedSlabHeight

noncomputable section

def slab (p : NormalizedSlabHeight) : Set Cartesian := unitSlab p.height 1

theorem isOpen_slab (p : NormalizedSlabHeight) : IsOpen p.slab :=
  isOpen_unitSlab fun _ _ => p.contDiff.continuous.continuousAt

def chart (p : NormalizedSlabHeight) : Cartesian ≃ₜ Cartesian :=
  graphChart (by norm_num : 0 < (1 : ℝ)) p.contDiff.continuous p.pos

theorem contDiff_chart (p : NormalizedSlabHeight) : ContDiff ℝ 1 p.chart :=
  graphChart_contDiff (by norm_num : 0 < (1 : ℝ)) p.contDiff p.pos

theorem contDiff_chart_symm (p : NormalizedSlabHeight) : ContDiff ℝ 1 p.chart.symm :=
  graphChart_symm_contDiff (by norm_num : 0 < (1 : ℝ)) p.contDiff p.pos

theorem chart_preimage (p : NormalizedSlabHeight) : p.chart ⁻¹' p.slab = referenceSlab :=
  graphChart_preimage_unitSlab (by norm_num : 0 < (1 : ℝ)) p.contDiff.continuous p.pos

theorem chart_symm_preimage (p : NormalizedSlabHeight) : p.chart.symm ⁻¹' referenceSlab = p.slab := by
  rw [← p.chart_preimage, ← preimage_comp]
  simp only [show (p.chart ∘ p.chart.symm) = id from funext p.chart.apply_symm_apply, preimage_id]

theorem chart_derivative_and_jacobian (p : NormalizedSlabHeight) :
    (∀ x ∈ referenceSlab, ‖fderiv ℝ p.chart x‖ ≤ 2 ∧ jacobian p.chart x ≤ 2) ∧
    (∀ y ∈ p.slab, ‖fderiv ℝ p.chart.symm y‖ ≤ 2 ∧ jacobian p.chart.symm y ≤ 2) :=
  normalizedSlab_firstDerivative_bounds p.contDiff p.pos p.heightBounds p.slopeBound

/-- Weak H¹ pullback from the physical slab to the reference cylinder. -/
def pullback (p : NormalizedSlabHeight) : VelocityJets p.slab →L[ℝ] VelocityJets referenceSlab :=
  chartPullbackBetweenJets p.chart p.contDiff_chart p.contDiff_chart_symm p.isOpen_slab p.chart_preimage
    (fun x hx => (p.chart_derivative_and_jacobian.2 x hx).2) (by norm_num : (0 : ℝ) ≤ 2)
    (fun x hx => (p.chart_derivative_and_jacobian.1 x hx).1)

/-- Weak H¹ transport from the reference cylinder to the physical slab. -/
def pushforward (p : NormalizedSlabHeight) : VelocityJets referenceSlab →L[ℝ] VelocityJets p.slab :=
  chartPullbackBetweenJets p.chart.symm p.contDiff_chart_symm p.contDiff_chart isOpen_referenceSlab
    p.chart_symm_preimage (fun x hx => (p.chart_derivative_and_jacobian.1 x hx).2) (by norm_num : (0 : ℝ) ≤ 2)
    (fun y hy => (p.chart_derivative_and_jacobian.2 y hy).1)

theorem pushforward_pullback (p : NormalizedSlabHeight) (v : VelocityJets p.slab) :
    p.pushforward (p.pullback v) = v := by
  unfold pushforward pullback
  apply chartPullbackBetweenJets_symm_apply

theorem pullback_value_ae (p : NormalizedSlabHeight) (v : VelocityJets p.slab) :
    (p.pullback v).val.1 =ᵐ[volume.restrict referenceSlab] fun x => v.val.1 (p.chart x) :=
  coeFn_chartPullbackBetweenJets_value _ _ _ _ _ _ _ _ _

theorem pushforward_value_ae (p : NormalizedSlabHeight) (v : VelocityJets referenceSlab) :
    (p.pushforward v).val.1 =ᵐ[volume.restrict p.slab] fun x => v.val.1 (p.chart.symm x) :=
  coeFn_chartPullbackBetweenJets_value _ _ _ _ _ _ _ _ _

theorem pullback_pushforward (p : NormalizedSlabHeight) (v : VelocityJets referenceSlab) :
    p.pullback (p.pushforward v) = v := by
  apply weakH1Jets_value_injective isOpen_referenceSlab
  apply Lp.ext
  have hImage : p.chart '' referenceSlab = p.slab := by
    rw [← p.chart_preimage, Set.image_preimage_eq _ p.chart.surjective]
  have hQmp : Measure.QuasiMeasurePreserving p.chart (volume.restrict referenceSlab) (volume.restrict p.slab) := by
    rw [← hImage]
    exact quasiMeasurePreserving_chart p.chart p.contDiff_chart p.contDiff_chart_symm
      isOpen_referenceSlab.measurableSet
  have hv := hQmp.ae_eq_comp (p.pushforward_value_ae v)
  have hw := p.pullback_value_ae (p.pushforward v)
  filter_upwards [hv, hw] with x hx hx'
  change (p.pushforward v).val.1 (p.chart x) = v.val.1 (p.chart.symm (p.chart x)) at hx
  change (p.pullback (p.pushforward v)).val.1 x = v.val.1 x
  rw [hx', hx, p.chart.symm_apply_apply]

theorem symmetric_pullback_iff (p : NormalizedSlabHeight) (v : VelocityJets p.slab) :
    SlabSymmetric (fun _ => 1) 1 (p.pullback v).val.1 ↔ SlabSymmetric p.height 1 v.val.1 := by
  have hIff : SlabSymmetric (fun _ => 1) 1 (fun x => v.val.1 (p.chart x)) ↔
      SlabSymmetric p.height 1 v.val.1 :=
    slabSymmetric_graphChart_iff (by norm_num : 0 < (1 : ℝ)) p.contDiff p.pos
  constructor
  · intro hs
    exact hIff.mp (slabSymmetric_congr isOpen_referenceSlab.measurableSet (p.pullback_value_ae v) hs)
  · intro hs
    exact slabSymmetric_congr isOpen_referenceSlab.measurableSet (p.pullback_value_ae v).symm (hIff.mpr hs)

theorem symmetric_pushforward_iff (p : NormalizedSlabHeight) (v : VelocityJets referenceSlab) :
    SlabSymmetric p.height 1 (p.pushforward v).val.1 ↔ SlabSymmetric (fun _ => 1) 1 v.val.1 := by
  have h := symmetric_pullback_iff p (p.pushforward v)
  rw [pullback_pushforward] at h
  exact h.symm

private theorem sqrt_two_le_two : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  norm_num

theorem norm_pushforward_value_le (p : NormalizedSlabHeight) (v : VelocityJets referenceSlab) :
    ‖(p.pushforward v).val.1‖ ≤ 2 * ‖v.val.1‖ := by
  have hv : ‖(p.pushforward v).val.1‖ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * ‖v.val.1‖ := by
    unfold pushforward
    apply norm_chartPullbackBetweenJets_value_le
    norm_num
  exact hv.trans (mul_le_mul_of_nonneg_right sqrt_two_le_two (norm_nonneg _))

private theorem normalized_pullback_factor_le : max 1 2 * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 4 := by
  rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]
  linarith only [sqrt_two_le_two]

theorem norm_pushforward_sum_le (p : NormalizedSlabHeight) (v : VelocityJets referenceSlab) :
    ‖(p.pushforward v).val.1‖ + ‖(p.pushforward v).val.2‖ ≤ 8 * ‖v‖ := by
  have hv : ‖(p.pushforward v).val.1‖ + ‖(p.pushforward v).val.2‖ ≤
      (max 1 2 * (2 : ℝ) ^ (1 / 2 : ℝ)) * (‖v.val.1‖ + ‖v.val.2‖) := by
    unfold pushforward
    apply norm_chartPullbackBetweenJets_sum_le
    norm_num
  have hSum : ‖v.val.1‖ + ‖v.val.2‖ ≤ 2 * ‖v‖ := by
    change ‖v.val.1‖ + ‖v.val.2‖ ≤ 2 * max ‖v.val.1‖ ‖v.val.2‖
    simpa only [two_mul] using
      add_le_add (le_max_left ‖v.val.1‖ ‖v.val.2‖) (le_max_right ‖v.val.1‖ ‖v.val.2‖)
  calc
    _ ≤ _ := hv
    _ ≤ 4 * (‖v.val.1‖ + ‖v.val.2‖) := mul_le_mul_of_nonneg_right normalized_pullback_factor_le
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ 4 * (2 * ‖v‖) := mul_le_mul_of_nonneg_left hSum (by norm_num)
    _ = _ := by ring

theorem norm_le_pushforward_sum (p : NormalizedSlabHeight) (v : VelocityJets referenceSlab) :
    ‖v‖ ≤ 4 * (‖(p.pushforward v).val.1‖ + ‖(p.pushforward v).val.2‖) := by
  let w := p.pushforward v
  have hv : ‖(p.pullback w).val.1‖ + ‖(p.pullback w).val.2‖ ≤
      (max 1 2 * (2 : ℝ) ^ (1 / 2 : ℝ)) * (‖w.val.1‖ + ‖w.val.2‖) := by
    unfold pullback
    apply norm_chartPullbackBetweenJets_sum_le
    norm_num
  have hv' : ‖v.val.1‖ + ‖v.val.2‖ ≤ 4 * (‖w.val.1‖ + ‖w.val.2‖) := by
    simpa only [w, p.pullback_pushforward] using hv.trans
      (mul_le_mul_of_nonneg_right normalized_pullback_factor_le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  exact (max_le (le_add_of_nonneg_right (norm_nonneg v.val.2))
    (le_add_of_nonneg_left (norm_nonneg v.val.1))).trans hv'

end

end NormalizedSlabHeight

end DropFormation.Manuscript.AppA.Lemma02NormalizedSlabJets
