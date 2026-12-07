import DropFormation.Definitions.Stokes
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proposition 2.1, axial flux normalization

Fubini's theorem converts the volume integral of axial velocity over
one period to the integral of the disc section flux.
-/

namespace DropFormation.Manuscript.S02.Prop01Normalization

open MeasureTheory Set

private noncomputable def axialTransverse : Cartesian ≃ᵐ ℝ × Transverse :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem measurePreserving_axialTransverse : MeasurePreserving axialTransverse := by
  have hprod :
      MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact hprod.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

private theorem axialTransverse_fst (x : Cartesian) : (axialTransverse x).1 = x 2 := rfl

private theorem axialTransverse_snd (x : Cartesian) :
    (axialTransverse x).2 = WithLp.toLp 2 ![x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

private theorem axialTransverse_symm_axial (y : ℝ × Transverse) :
    axialTransverse.symm y 2 = y.1 := by
  rw [← axialTransverse_fst (axialTransverse.symm y), axialTransverse.apply_symm_apply]

private theorem periodicProjection_axialTransverse_symm (L : ℝ) (y : ℝ × Transverse) :
    periodicProjection L (axialTransverse.symm y) = (y.2, (y.1 : AddCircle L)) := by
  refine Prod.ext ?_ ?_
  · change WithLp.toLp 2 ![axialTransverse.symm y 0, axialTransverse.symm y 1] = y.2
    rw [← axialTransverse_snd, axialTransverse.apply_symm_apply]
  · change ((axialTransverse.symm y 2 : ℝ) : AddCircle L) = (y.1 : AddCircle L)
    rw [axialTransverse_symm_axial]

private theorem mem_fundamentalTube_axialTransverse_symm_iff {L : ℝ}
    (h : AddCircle L → ℝ) (z : ℝ) (x : Transverse) :
    axialTransverse.symm (z, x) ∈ fundamentalTube h ↔
      z ∈ Ico 0 L ∧ x ∈ Metric.ball 0 (liftCircle L h z) := by
  change
    (periodicProjection L (axialTransverse.symm (z, x)) ∈ tube h ∧
      axialTransverse.symm (z, x) 2 ∈ Ico 0 L) ↔ _
  rw [periodicProjection_axialTransverse_symm, axialTransverse_symm_axial, and_comm]
  simp only [tube, liftCircle, mem_ofPred_eq, Metric.mem_ball, dist_zero_right]

/-- Integrating the axial section flux over one period gives the volume integral. -/
theorem integral_sectionFlux_eq_integral_fundamentalTube {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : Continuous h) {u : Velocity L}
    (hu : ContinuousOn (liftField L u) (liftedClosedTube h)) :
    (∫ z in (0 : ℝ)..L,
      ∫ x : Transverse in Metric.ball 0 (liftCircle L h z),
        axialVelocity u (x, (z : AddCircle L))) =
      ∫ x in fundamentalTube h, liftField L u x 2 := by
  let f : Cartesian → ℝ := fun x => liftField L u x 2
  let g : Cartesian → ℝ := (fundamentalTube h).indicator f
  let G : ℝ × Transverse → ℝ := g ∘ axialTransverse.symm
  let Q : ℝ → ℝ := fun z =>
    ∫ x : Transverse in Metric.ball 0 (liftCircle L h z), axialVelocity u (x, (z : AddCircle L))
  have hcell := measurableSet_fundamentalTube hh
  have hg : Integrable g :=
    (integrable_indicator_iff hcell).2 (axialIntegrable_of_continuous hh hu)
  have hpres := measurePreserving_axialTransverse.symm axialTransverse
  have hG : Integrable G :=
    hpres.integrable_comp_of_integrable hg
  have hSlice (z : ℝ) :
      (∫ x : Transverse, G (z, x)) = (Ico 0 L).indicator Q z := by
    by_cases hz : z ∈ Ico 0 L
    · rw [indicator_of_mem hz, show Q z =
          ∫ x : Transverse in Metric.ball 0 (liftCircle L h z),
            axialVelocity u (x, (z : AddCircle L)) by rfl, ← integral_indicator
          Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change g (axialTransverse.symm (z, x)) = _
      by_cases hx : x ∈ Metric.ball 0 (liftCircle L h z)
      · have hzx := (mem_fundamentalTube_axialTransverse_symm_iff h z x).2 ⟨hz, hx⟩
        rw [show g = (fundamentalTube h).indicator f from rfl, indicator_of_mem hzx,
          indicator_of_mem hx]
        simp [f, liftField, axialVelocity, periodicProjection_axialTransverse_symm]
      · have hzx : axialTransverse.symm (z, x) ∉ fundamentalTube h :=
          fun hmem => hx ((mem_fundamentalTube_axialTransverse_symm_iff h z x).1 hmem).2
        rw [show g = (fundamentalTube h).indicator f from rfl, indicator_of_notMem hzx,
          indicator_of_notMem hx]
    · rw [indicator_of_notMem hz, ← integral_zero Transverse ℝ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hzx : axialTransverse.symm (z, x) ∉ fundamentalTube h :=
        fun hmem => hz ((mem_fundamentalTube_axialTransverse_symm_iff h z x).1 hmem).1
      exact indicator_of_notMem hzx f
  change (∫ z in (0 : ℝ)..L, Q z) = ∫ x in fundamentalTube h, f x
  calc
    _ = ∫ z, (Ico 0 L).indicator Q z := by
      rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
        intervalIntegral.integral_of_le (Fact.out : 0 < L).le]
    _ = ∫ z, ∫ x : Transverse, G (z, x) := by simp only [hSlice]
    _ = ∫ y, G y := (integral_prod G hG).symm
    _ = ∫ x, g x := hpres.integral_comp' g
    _ = ∫ x in fundamentalTube h, f x := integral_indicator hcell

/-- The volume normalization makes the axial section flux have zero mean. -/
theorem integral_sectionFlux_eq_zero {L η γ : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : Continuous h) {u : Velocity L} {p : Pressure L}
    (hs : ClassicalStokes η γ h u p) :
    (∫ z in (0 : ℝ)..L,
      ∫ x : Transverse in Metric.ball 0 (liftCircle L h z),
        axialVelocity u (x, (z : AddCircle L))) = 0 := by
  rw [integral_sectionFlux_eq_integral_fundamentalTube hh hs.velocityClosure.continuousOn,
    hs.axialNormalization]

end DropFormation.Manuscript.S02.Prop01Normalization
