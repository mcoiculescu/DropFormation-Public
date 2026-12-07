import DropFormation.Manuscript.AppC.Lemma06DilationTraction

/-!
# Dilation of tube bands and sectional force
-/

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma06DilationSections

open AppA.Lemma01Dilation AppB.ScreenedPressureSlab
open Lemma02DecayFromSlabs Lemma02RampCancellation Lemma06DilationTraction
open S02.Prop01Balance (sectionPoint)

private theorem mul_mem_Icc_div {R a b z : ℝ} (hR : 0 < R) :
    R * z ∈ Icc a b ↔ z ∈ Icc (a / R) (b / R) := by
  rw [mem_Icc, mem_Icc, div_le_iff₀ hR, le_div_iff₀ hR, mul_comm z R]

/-- Each transverse disc and the axial interval scale by the same radius. -/
theorem normalizedDomain_rampSlab_dilation {R a b : ℝ} (hR : 0 < R) (h : ℝ → ℝ) :
    normalizedDomain 0 R hR.ne' (rampSlab h (Icc a b)) =
      rampSlab (fun z => h (R * z) / R) (Icc (a / R) (b / R)) := by
  ext x
  have hTrans : transversePart (R • x) = R • transversePart x := by
    ext i
    fin_cases i <;> rfl
  have hEq (x : Cartesian) : dilation (0 : Cartesian) R hR.ne' x = R • x := by
    simp only [dilation_apply, add_zero]
  change ((dilation (0 : Cartesian) R hR.ne' x) 2 ∈ Icc a b ∧
    ‖transversePart (dilation (0 : Cartesian) R hR.ne' x)‖ < h ((dilation (0 : Cartesian) R hR.ne' x) 2)) ↔
      (x 2 ∈ Icc (a / R) (b / R) ∧ ‖transversePart x‖ < h (R * x 2) / R)
  rw [hEq, hTrans, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hR.le,
    mul_mem_Icc_div hR, lt_div_iff₀ hR, mul_comm R ‖transversePart x‖]

private theorem sectionPoint_dilation {R : ℝ} (hR : 0 < R) (y : Transverse) (z : ℝ) :
    dilation (0 : Cartesian) R hR.ne' (sectionPoint y z) = sectionPoint (R • y) (R * z) := by
  ext i
  fin_cases i <;> simp [dilation_apply, sectionPoint, PiLp.smul_apply, smul_eq_mul]

private theorem integral_dilate_disk {R r : ℝ} (hR : 0 < R) (f : Transverse → ℝ) :
    (∫ y in Metric.ball 0 (r / R), f (R • y)) = (R ^ 2)⁻¹ * ∫ y in Metric.ball 0 r, f y := by
  let S := Metric.ball (0 : Transverse) r
  let U := Metric.ball (0 : Transverse) (r / R)
  have hMem (y : Transverse) : R • y ∈ S ↔ y ∈ U := by
    change dist (R • y) 0 < r ↔ dist y 0 < r / R
    rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
      lt_div_iff₀ hR, mul_comm R ‖y‖]
  have hIndicator : U.indicator (fun y => f (R • y)) = fun y => S.indicator f (R • y) := by
    funext y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy, indicator_of_mem ((hMem y).2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun hz => hy ((hMem y).1 hz))]
  change (∫ y in U, f (R • y)) = _
  rw [← integral_indicator Metric.isOpen_ball.measurableSet, hIndicator,
    Measure.integral_comp_smul_of_nonneg volume (S.indicator f) R (hR := hR.le),
    finrank_euclideanSpace_fin, integral_indicator Metric.isOpen_ball.measurableSet, smul_eq_mul]

/-- The planar area factor is `R⁻²` while the scaled pressure and strain stress
each contribute `R`, so the normalized sectional force is the physical one
times `R⁻¹`. -/
theorem sectionalForce_radiusDilation {R : ℝ} (hR : 0 < R) (h : ℝ → ℝ)
    (p : Cartesian → ℝ) (A : Cartesian → Cartesian →L[ℝ] Cartesian) (z : ℝ) :
    let F := dilation (0 : Cartesian) R hR.ne'
    (∫ y in Metric.ball (0 : Transverse) (h (R * z) / R),
      stressColumn (fun x => R * p (F x)) (fun x => R • A (F x)) (sectionPoint y z) 2) =
      R⁻¹ * ∫ y in Metric.ball (0 : Transverse) (h (R * z)), stressColumn p A (sectionPoint y (R * z)) 2 := by
  intro F
  let f (y : Transverse) := stressColumn p A (sectionPoint y (R * z)) 2
  have hColumn (y : Transverse) :
      stressColumn (fun x => R * p (F x)) (fun x => R • A (F x)) (sectionPoint y z) 2 = R * f (R • y) := by
    rw [stressColumn, stress_radiusDilation, sectionPoint_dilation hR]
    rfl
  simp_rw [hColumn]
  rw [integral_const_mul, integral_dilate_disk hR f]
  change R * ((R ^ 2)⁻¹ * ∫ y in Metric.ball (0 : Transverse) (h (R * z)), f y) = _
  have hFactor : R * (R ^ 2)⁻¹ = R⁻¹ := by
    field_simp [hR.ne']
  rw [← mul_assoc, hFactor]

/-- Zero force transfers almost everywhere in the normalized axial interval. -/
theorem zeroSectionalForce_radiusDilation {R a b : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hForce : ∀ᵐ z ∂volume.restrict (Icc a b),
      (∫ y in Metric.ball (0 : Transverse) (h z), stressColumn p A (sectionPoint y z) 2) = 0) :
    let F := dilation (0 : Cartesian) R hR.ne'
    ∀ᵐ z ∂volume.restrict (Icc (a / R) (b / R)),
      (∫ y in Metric.ball (0 : Transverse) (h (R * z) / R),
        stressColumn (fun x => R * p (F x)) (fun x => R • A (F x)) (sectionPoint y z) 2) = 0 := by
  intro F
  rw [ae_restrict_iff' measurableSet_Icc] at hForce ⊢
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hR.ne').ae hForce] with z hz
  intro hJ
  have hZero := hz ((mul_mem_Icc_div hR).2 hJ)
  change (∫ y in Metric.ball (0 : Transverse) (h (R * z)), stressColumn p A (sectionPoint y (R * z)) 2) = 0 at hZero
  exact (sectionalForce_radiusDilation hR h p A z).trans (by rw [hZero, mul_zero])

end DropFormation.Manuscript.AppC.Lemma06DilationSections
