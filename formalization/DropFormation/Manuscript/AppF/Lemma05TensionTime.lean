import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.S02.Prop01
import Mathlib.Analysis.Normed.MulAction
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Continuity of tension in Lemma F.5

The axial force is evaluated on the section at zero. The stress integral
scales by the cross-sectional area, and the surface term depends only on
the radius and its axial derivative there.
-/

namespace DropFormation.Manuscript.AppF.Lemma05TensionTime

open Filter MeasureTheory Set
open scoped Pointwise Topology
open DropFormation.Manuscript.AppC.Prop01GraphChange (radialMap)
open DropFormation.Manuscript.S02.Prop01 (force tension)
open DropFormation.Manuscript.S02.Prop01Balance
  (axialForce axialSectionIntegral axialStressColumn sectionPoint)

/-- Pulling a section back to the unit disc gives the square of its radius
as the change-of-variables factor. -/
theorem axialSectionIntegral_eq_fixedCylinder_integral {L : ℝ} {h : AddCircle L → ℝ}
    (v : Cartesian → Cartesian) (z : ℝ) (hPos : 0 < liftCircle L h z) :
    axialSectionIntegral h v z = (liftCircle L h z) ^ 2 *
      ∫ x in Metric.ball (0 : Transverse) 1,
        v (radialMap (liftCircle L h) (sectionPoint x z)) 2 := by
  let a := liftCircle L h z
  let f (x : Transverse) := v (sectionPoint x z) 2
  have ha : 0 < a := hPos
  have hBall : a • Metric.ball (0 : Transverse) 1 = Metric.ball (0 : Transverse) a := by
    rw [← Set.image_smul, Metric.smul_image_ball ha.ne', smul_zero, Real.norm_eq_abs,
      abs_of_pos ha, mul_one]
  have hDilation : (∫ x in Metric.ball (0 : Transverse) 1, f (a • x)) =
      (a ^ 2)⁻¹ * ∫ x in Metric.ball (0 : Transverse) a, f x := by
    simpa only [hBall, finrank_euclideanSpace_fin, smul_eq_mul] using
      Measure.setIntegral_comp_smul_of_pos volume f (Metric.ball (0 : Transverse) 1) ha
  have hMap (x : Transverse) : sectionPoint (a • x) z =
      radialMap (liftCircle L h) (sectionPoint x z) := by
    ext i
    fin_cases i <;> rfl
  calc
    _ = a ^ 2 * (∫ x in Metric.ball (0 : Transverse) 1, f (a • x)) := by
      change (∫ x in Metric.ball (0 : Transverse) a, f x) = _
      rw [hDilation, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 ha.ne'), one_mul]
    _ = _ := by
      simp only [f, hMap]
      rfl

private theorem continuous_integral_on_fixedDisc {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] {F : T → Transverse → ℝ}
    (hF : ContinuousOn (fun q : T × Transverse => F q.1 q.2)
      (univ ×ˢ Metric.closedBall (0 : Transverse) 1)) :
    Continuous (fun t => ∫ x in Metric.ball (0 : Transverse) 1, F t x) := by
  let K := Metric.closedBall (0 : Transverse) 1
  let D := Metric.ball (0 : Transverse) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hD : D ⊆ K := Metric.ball_subset_closedBall
  have hDmeas : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hDfinite : volume D ≠ ⊤ :=
    ((measure_mono hD).trans_lt (lt_top_iff_ne_top.mpr hK.measure_ne_top)).ne
  have hSlice (t : T) : ContinuousOn (F t) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨mem_univ t, hx⟩)
  have hTime (x : Transverse) (hx : x ∈ K) : Continuous (fun t => F t x) :=
    hF.comp_continuous (continuous_id.prodMk continuous_const) (fun t => ⟨mem_univ t, hx⟩)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hTogether : Continuous (fun q : T × K => F q.1 q.2) :=
    hF.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun q => ⟨mem_univ q.1, q.2.property⟩)
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hSlice t₀).norm
  have hNear : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (univ : Set K), ‖F t x‖ < M + 1 := by
    apply (isCompact_univ : IsCompact (univ : Set K)).eventually_forall_of_forall_eventually
    intro x _
    have hx : ‖F t₀ x‖ ≤ M := hM (mem_image_of_mem _ x.property)
    exact (hTogether.norm.continuousAt (x := (t₀, x))).eventually_mem
      (Iio_mem_nhds (hx.trans_lt (lt_add_of_pos_right M zero_lt_one)))
  change ContinuousAt (fun t => ∫ x in D, F t x) t₀
  refine continuousAt_of_dominated (μ := volume.restrict D) (bound := fun _ => M + 1) ?_ ?_
    (integrableOn_const hDfinite) ?_
  · exact Eventually.of_forall fun t =>
      (((hSlice t).integrableOn_compact hK).mono_set hD).aestronglyMeasurable
  · filter_upwards [hNear] with t ht
    filter_upwards [ae_restrict_mem hDmeas] with x hx
    exact (ht ⟨x, hD hx⟩ (mem_univ _)).le
  · filter_upwards [ae_restrict_mem hDmeas] with x hx
    exact (hTime x (hD hx)).continuousAt

/-- Continuity of the actual tension on the time subtype follows from the
closed-disc stress pullback and the radius and slope at the zero section. -/
theorem continuous_tension {L η γ : ℝ} {times : Set ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    (hPos : ∀ t : times, 0 < liftCircle L (h t.1) 0)
    (hRadius : Continuous (fun t : times => liftCircle L (h t.1) 0))
    (hSlope : Continuous (fun t : times => deriv (liftCircle L (h t.1)) 0))
    (hStress : ContinuousOn (fun q : times × Transverse =>
      axialStressColumn η (h q.1.1) (u q.1.1) (p q.1.1)
        (radialMap (liftCircle L (h q.1.1)) (sectionPoint q.2 0)) 2)
      (univ ×ˢ Metric.closedBall (0 : Transverse) 1)) :
    Continuous (fun t : times => tension η γ h u p t.1) := by
  let R (t : times) := liftCircle L (h t.1) 0
  let A (t : times) := deriv (liftCircle L (h t.1)) 0
  let F (t : times) (x : Transverse) := axialStressColumn η (h t.1) (u t.1) (p t.1)
    (radialMap (liftCircle L (h t.1)) (sectionPoint x 0)) 2
  have hInt : Continuous (fun t => ∫ x in Metric.ball (0 : Transverse) 1, F t x) :=
    continuous_integral_on_fixedDisc hStress
  have hDen : Continuous (fun t : times => Real.sqrt (1 + A t ^ 2)) :=
    (continuous_const.add (hSlope.pow 2)).sqrt
  have hDenNe (t : times) : Real.sqrt (1 + A t ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne'
  have hBoundary : Continuous (fun t : times =>
      (2 * Real.pi * γ) * (R t / Real.sqrt (1 + A t ^ 2))) :=
    continuous_const.mul (hRadius.div hDen hDenNe)
  refine ((((hRadius.pow 2).mul hInt).add hBoundary).div_const Real.pi).congr ?_
  intro t
  simp only [tension, force, axialForce, axialSectionIntegral_eq_fixedCylinder_integral _ _ (hPos t),
    R, A, F, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]

end DropFormation.Manuscript.AppF.Lemma05TensionTime
