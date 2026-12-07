import DropFormation.Manuscript.AppA.Lemma02ChartL2Inverse
import DropFormation.Manuscript.AppA.Lemma02RadialSymmetry
import DropFormation.Manuscript.AppA.Lemma02SlabFirstKorn
import DropFormation.Manuscript.AppB.Lemma01KornChartCoefficients

/-!
# Weak Sobolev jets in radial slab coordinates

The ordinary radial chart transports the weak velocity and its derivative
with the chain rule. Its two directions preserve axisymmetry and absence of
swirl. The derivative and Jacobian bounds control the two Sobolev norms.
-/

namespace DropFormation.Manuscript.AppB.Lemma01KornChartJets

open Filter MeasureTheory Set
open AppA.Lemma01Piola AppA.Lemma02ChartJets AppA.Lemma02ChartL2Inverse
open AppA.Lemma02RadialSymmetry AppA.Lemma02SlabFirstKorn AppA.Lemma02SlabSymmetry
open AppA.Lemma02WeakH1Closed AppC.Lemma02RadiusSlab AppC.Prop01GraphChange ScreenedPressureSlab

/-- A positive profile with the bounds retained on the closed axial interval. -/
structure SlabHeight (K : ℝ) where
  height : ℝ → ℝ
  contDiff : ContDiff ℝ 1 height
  pos : ∀ z, 0 < height z
  heightBounds : ∀ z ∈ Icc (-1) 1, (9 / 10 : ℝ) ≤ height z ∧ height z ≤ 11 / 10
  slopeBound : ∀ z ∈ Icc (-1) 1, |deriv height z| ≤ K

namespace SlabHeight

noncomputable section

variable {K : ℝ}

def slab (p : SlabHeight K) : Set Cartesian := unitSlab p.height 1

theorem isOpen_slab (p : SlabHeight K) : IsOpen p.slab :=
  isOpen_unitSlab fun _ _ => p.contDiff.continuous.continuousAt

def chart (p : SlabHeight K) : Cartesian ≃ₜ Cartesian :=
  graphChart (by norm_num : 0 < (1 : ℝ)) p.contDiff.continuous p.pos

theorem contDiff_chart (p : SlabHeight K) : ContDiff ℝ 1 p.chart :=
  graphChart_contDiff (by norm_num : 0 < (1 : ℝ)) p.contDiff p.pos

theorem contDiff_chart_symm (p : SlabHeight K) : ContDiff ℝ 1 p.chart.symm :=
  graphChart_symm_contDiff (by norm_num : 0 < (1 : ℝ)) p.contDiff p.pos

theorem chart_preimage (p : SlabHeight K) : p.chart ⁻¹' p.slab = referenceSlab :=
  graphChart_preimage_unitSlab (by norm_num : 0 < (1 : ℝ)) p.contDiff.continuous p.pos

theorem chart_symm_preimage (p : SlabHeight K) : p.chart.symm ⁻¹' referenceSlab = p.slab := by
  rw [← p.chart_preimage, ← preimage_comp]
  simp only [show (p.chart ∘ p.chart.symm) = id from funext p.chart.apply_symm_apply, preimage_id]

theorem chart_mem_slab (p : SlabHeight K) {x : Cartesian} :
    p.chart x ∈ p.slab ↔ x ∈ referenceSlab := by
  change x ∈ p.chart ⁻¹' p.slab ↔ x ∈ referenceSlab
  rw [p.chart_preimage]

theorem chart_image (p : SlabHeight K) : p.chart '' referenceSlab = p.slab := by
  rw [← p.chart_preimage, image_preimage_eq _ p.chart.surjective]

/-- A common differential bound and the fixed Jacobian bounds in both directions. -/
structure ChartBounds (p : SlabHeight K) (R : ℝ) : Prop where
  one_le : 1 ≤ R
  forward : ∀ x ∈ referenceSlab, ‖fderiv ℝ p.chart x‖ ≤ R ∧ jacobian p.chart x ≤ 2
  backward : ∀ y ∈ p.slab, ‖fderiv ℝ p.chart.symm y‖ ≤ R ∧ jacobian p.chart.symm y ≤ 2

theorem ChartBounds.nonneg {p : SlabHeight K} {R : ℝ} (b : p.ChartBounds R) : 0 ≤ R :=
  zero_le_one.trans b.one_le

/-- The chart coefficients have one common bound throughout the profile family. -/
theorem chartBounds (p : SlabHeight K) : p.ChartBounds (2 + 3 * K) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (p.slopeBound 0 (by norm_num : (0 : ℝ) ∈ Icc (-1) 1))
  obtain ⟨hF, hI⟩ := Lemma01KornChartCoefficients.normalizedSlab_firstDerivative_bounds
    p.contDiff p.pos hK p.heightBounds p.slopeBound
  exact ⟨by linarith only [hK], hF, hI⟩

variable (p : SlabHeight K) {R : ℝ} (b : p.ChartBounds R)

/-- Ordinary weak pullback from the physical slab to the reference cylinder. -/
def pullback : VelocityJets p.slab →L[ℝ] VelocityJets referenceSlab :=
  chartPullbackBetweenJets p.chart p.contDiff_chart p.contDiff_chart_symm p.isOpen_slab p.chart_preimage
    (fun y hy => (b.backward y hy).2) b.nonneg (fun x hx => (b.forward x hx).1)

/-- Ordinary weak pushforward from the reference cylinder to the physical slab. -/
def pushforward : VelocityJets referenceSlab →L[ℝ] VelocityJets p.slab :=
  chartPullbackBetweenJets p.chart.symm p.contDiff_chart_symm p.contDiff_chart isOpen_referenceSlab
    p.chart_symm_preimage (fun x hx => (b.forward x hx).2) b.nonneg (fun y hy => (b.backward y hy).1)

theorem pushforward_pullback (v : VelocityJets p.slab) : p.pushforward b (p.pullback b v) = v := by
  unfold pushforward pullback
  apply chartPullbackBetweenJets_symm_apply

theorem pullback_pushforward (v : VelocityJets referenceSlab) : p.pullback b (p.pushforward b v) = v := by
  unfold pushforward pullback
  exact chartPullbackBetweenJets_symm_apply p.chart.symm p.contDiff_chart_symm p.contDiff_chart
    isOpen_referenceSlab p.isOpen_slab p.chart_symm_preimage p.chart_preimage
    (fun x hx => (b.forward x hx).2) b.nonneg (fun y hy => (b.backward y hy).1)
    (fun y hy => (b.backward y hy).2) b.nonneg (fun x hx => (b.forward x hx).1) v

theorem pullback_value_ae (v : VelocityJets p.slab) :
    (p.pullback b v).val.1 =ᵐ[volume.restrict referenceSlab] fun x => v.val.1 (p.chart x) :=
  coeFn_chartPullbackBetweenJets_value _ _ _ _ _ _ _ _ _

theorem pushforward_value_ae (v : VelocityJets referenceSlab) :
    (p.pushforward b v).val.1 =ᵐ[volume.restrict p.slab] fun x => v.val.1 (p.chart.symm x) :=
  coeFn_chartPullbackBetweenJets_value _ _ _ _ _ _ _ _ _

theorem pullback_gradient_ae (v : VelocityJets p.slab) :
    (p.pullback b v).val.2 =ᵐ[volume.restrict referenceSlab]
      fun x => (v.val.2 (p.chart x)).comp (fderiv ℝ p.chart x) :=
  coeFn_chartPullbackBetweenJets_gradient _ _ _ _ _ _ _ _ _

theorem pushforward_gradient_ae (v : VelocityJets referenceSlab) :
    (p.pushforward b v).val.2 =ᵐ[volume.restrict p.slab]
      fun y => (v.val.2 (p.chart.symm y)).comp (fderiv ℝ p.chart.symm y) :=
  coeFn_chartPullbackBetweenJets_gradient _ _ _ _ _ _ _ _ _

theorem symmetric_pullback_iff (v : VelocityJets p.slab) :
    SlabSymmetric (fun _ => 1) 1 (p.pullback b v).val.1 ↔ SlabSymmetric p.height 1 v.val.1 := by
  have hIff : SlabSymmetric (fun _ => 1) 1 (fun x => v.val.1 (p.chart x)) ↔
      SlabSymmetric p.height 1 v.val.1 :=
    slabSymmetric_graphChart_iff (by norm_num : 0 < (1 : ℝ)) p.contDiff p.pos
  constructor
  · intro hSym
    exact hIff.mp (slabSymmetric_congr isOpen_referenceSlab.measurableSet (p.pullback_value_ae b v) hSym)
  · intro hSym
    exact slabSymmetric_congr isOpen_referenceSlab.measurableSet (p.pullback_value_ae b v).symm (hIff.mpr hSym)

theorem symmetric_pushforward_iff (v : VelocityJets referenceSlab) :
    SlabSymmetric p.height 1 (p.pushforward b v).val.1 ↔ SlabSymmetric (fun _ => 1) 1 v.val.1 := by
  have h := p.symmetric_pullback_iff b (p.pushforward b v)
  rw [p.pullback_pushforward] at h
  exact h.symm

private theorem sqrt_two_le_two : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  norm_num

theorem norm_pullback_value_le (v : VelocityJets p.slab) :
    ‖(p.pullback b v).val.1‖ ≤ 2 * ‖v.val.1‖ := by
  have hv : ‖(p.pullback b v).val.1‖ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * ‖v.val.1‖ := by
    unfold pullback
    apply norm_chartPullbackBetweenJets_value_le
    norm_num
  exact hv.trans (mul_le_mul_of_nonneg_right sqrt_two_le_two (norm_nonneg _))

theorem norm_pushforward_value_le (v : VelocityJets referenceSlab) :
    ‖(p.pushforward b v).val.1‖ ≤ 2 * ‖v.val.1‖ := by
  have hv : ‖(p.pushforward b v).val.1‖ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * ‖v.val.1‖ := by
    unfold pushforward
    apply norm_chartPullbackBetweenJets_value_le
    norm_num
  exact hv.trans (mul_le_mul_of_nonneg_right sqrt_two_le_two (norm_nonneg _))

private theorem factor_le (hR : 1 ≤ R) : max 1 R * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * R := by
  rw [max_eq_right hR, mul_comm 2 R]
  exact mul_le_mul_of_nonneg_left sqrt_two_le_two (zero_le_one.trans hR)

theorem norm_pullback_sum_le_sum (v : VelocityJets p.slab) :
    ‖(p.pullback b v).val.1‖ + ‖(p.pullback b v).val.2‖ ≤
      2 * R * (‖v.val.1‖ + ‖v.val.2‖) := by
  have hv : ‖(p.pullback b v).val.1‖ + ‖(p.pullback b v).val.2‖ ≤
      (max 1 R * (2 : ℝ) ^ (1 / 2 : ℝ)) * (‖v.val.1‖ + ‖v.val.2‖) := by
    unfold pullback
    apply norm_chartPullbackBetweenJets_sum_le
    norm_num
  exact hv.trans (mul_le_mul_of_nonneg_right (factor_le b.one_le) (add_nonneg (norm_nonneg _) (norm_nonneg _)))

theorem norm_pushforward_sum_le_sum (v : VelocityJets referenceSlab) :
    ‖(p.pushforward b v).val.1‖ + ‖(p.pushforward b v).val.2‖ ≤
      2 * R * (‖v.val.1‖ + ‖v.val.2‖) := by
  have hv : ‖(p.pushforward b v).val.1‖ + ‖(p.pushforward b v).val.2‖ ≤
      (max 1 R * (2 : ℝ) ^ (1 / 2 : ℝ)) * (‖v.val.1‖ + ‖v.val.2‖) := by
    unfold pushforward
    apply norm_chartPullbackBetweenJets_sum_le
    norm_num
  exact hv.trans (mul_le_mul_of_nonneg_right (factor_le b.one_le) (add_nonneg (norm_nonneg _) (norm_nonneg _)))

private theorem sum_le_two_norm {U : Set Cartesian} (v : VelocityJets U) :
    ‖v.val.1‖ + ‖v.val.2‖ ≤ 2 * ‖v‖ := by
  change ‖v.val.1‖ + ‖v.val.2‖ ≤ 2 * max ‖v.val.1‖ ‖v.val.2‖
  simpa only [two_mul] using
    add_le_add (le_max_left ‖v.val.1‖ ‖v.val.2‖) (le_max_right ‖v.val.1‖ ‖v.val.2‖)

private theorem norm_le_sum {U : Set Cartesian} (v : VelocityJets U) :
    ‖v‖ ≤ ‖v.val.1‖ + ‖v.val.2‖ := by
  change max ‖v.val.1‖ ‖v.val.2‖ ≤ ‖v.val.1‖ + ‖v.val.2‖
  exact max_le (le_add_of_nonneg_right (norm_nonneg v.val.2))
    (le_add_of_nonneg_left (norm_nonneg v.val.1))

theorem norm_pushforward_sum_le (v : VelocityJets referenceSlab) :
    ‖(p.pushforward b v).val.1‖ + ‖(p.pushforward b v).val.2‖ ≤ 4 * R * ‖v‖ := by
  calc
    _ ≤ 2 * R * (‖v.val.1‖ + ‖v.val.2‖) := p.norm_pushforward_sum_le_sum b v
    _ ≤ 2 * R * (2 * ‖v‖) := mul_le_mul_of_nonneg_left (sum_le_two_norm v) (mul_nonneg (by norm_num) b.nonneg)
    _ = _ := by ring

theorem norm_pullback_sum_le (v : VelocityJets p.slab) :
    ‖(p.pullback b v).val.1‖ + ‖(p.pullback b v).val.2‖ ≤ 4 * R * ‖v‖ := by
  calc
    _ ≤ 2 * R * (‖v.val.1‖ + ‖v.val.2‖) := p.norm_pullback_sum_le_sum b v
    _ ≤ 2 * R * (2 * ‖v‖) := mul_le_mul_of_nonneg_left (sum_le_two_norm v) (mul_nonneg (by norm_num) b.nonneg)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem norm_le_pushforward_sum (v : VelocityJets referenceSlab) :
    ‖v‖ ≤ 2 * R * (‖(p.pushforward b v).val.1‖ + ‖(p.pushforward b v).val.2‖) := by
  calc
    ‖v‖ ≤ ‖v.val.1‖ + ‖v.val.2‖ := norm_le_sum v
    _ = ‖(p.pullback b (p.pushforward b v)).val.1‖ + ‖(p.pullback b (p.pushforward b v)).val.2‖ :=
      congrArg (fun u : VelocityJets referenceSlab => ‖u.val.1‖ + ‖u.val.2‖) (p.pullback_pushforward b v).symm
    _ ≤ _ := p.norm_pullback_sum_le_sum b (p.pushforward b v)

set_option maxHeartbeats 800000 in
theorem norm_le_pullback_sum (v : VelocityJets p.slab) :
    ‖v‖ ≤ 2 * R * (‖(p.pullback b v).val.1‖ + ‖(p.pullback b v).val.2‖) := by
  calc
    ‖v‖ ≤ ‖v.val.1‖ + ‖v.val.2‖ := norm_le_sum v
    _ = ‖(p.pushforward b (p.pullback b v)).val.1‖ + ‖(p.pushforward b (p.pullback b v)).val.2‖ :=
      congrArg (fun u : VelocityJets p.slab => ‖u.val.1‖ + ‖u.val.2‖) (p.pushforward_pullback b v).symm
    _ ≤ _ := p.norm_pushforward_sum_le_sum b (p.pullback b v)

end

end SlabHeight

end DropFormation.Manuscript.AppB.Lemma01KornChartJets
