import DropFormation.Manuscript.AppF.Lemma05StressPullback
import DropFormation.Manuscript.AppF.Lemma05TensionTime

/-!
# Stress continuity from the fixed-cylinder data

The closed-cylinder gradient is multiplied by the inverse graph
differential. The stress and section force are then evaluated from the
same physical fields as in Proposition 2.1.
-/

namespace DropFormation.Manuscript.AppF.Lemma05StressTime

open Function Set
open DropFormation.Manuscript.AppC.Prop01GraphChange
open DropFormation.Manuscript.AppF.Lemma05StressPullback
open DropFormation.Manuscript.AppF.Lemma05TensionTime (continuous_tension)
open DropFormation.Manuscript.S02.Prop01 (tension)
open DropFormation.Manuscript.S02.Prop01Balance (sectionPoint axialStressColumn)

private theorem continuous_inverseDifferential_at_section {L : ℝ} {times : Set ℝ}
    {h : ℝ → AddCircle L → ℝ} (hPos : ∀ t : times, 0 < liftCircle L (h t) 0)
    (hRadius : Continuous (fun t : times => liftCircle L (h t) 0))
    (hSlope : Continuous (fun t : times => deriv (liftCircle L (h t)) 0)) :
    Continuous (fun q : times × Transverse =>
      inverseDifferential 1 (liftCircle L (h q.1)) (sectionPoint q.2 0)) := by
  let a (t : times) := 1 / liftCircle L (h t) 0
  let b (t : times) := -(deriv (liftCircle L (h t)) 0 / liftCircle L (h t) 0)
  let axial := radialDifferential 0 0 0
  let transverse := radialDifferential 1 0 0 - axial
  let shear₀ := radialDifferential 0 1 (EuclideanSpace.single 0 1) - axial
  let shear₁ := radialDifferential 0 1 (EuclideanSpace.single 1 1) - axial
  let J (q : times × Transverse) := axial + a q.1 • transverse +
    (b q.1 * q.2 0) • shear₀ + (b q.1 * q.2 1) • shear₁
  have ha : Continuous a := continuous_const.div hRadius (fun t => (hPos t).ne')
  have hb : Continuous b := (hSlope.div hRadius (fun t => (hPos t).ne')).neg
  have h₀ : Continuous (fun q : times × Transverse => q.2 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_snd
  have h₁ : Continuous (fun q : times × Transverse => q.2 1) :=
    (EuclideanSpace.proj 1).continuous.comp continuous_snd
  have hJ : Continuous J :=
    ((continuous_const.add ((ha.comp continuous_fst).smul continuous_const)).add
      (((hb.comp continuous_fst).mul h₀).smul continuous_const)).add
        (((hb.comp continuous_fst).mul h₁).smul continuous_const)
  apply hJ.congr
  intro q
  apply ContinuousLinearMap.ext
  intro v
  ext i
  fin_cases i <;> simp [J, axial, transverse, shear₀, shear₁, a, b,
    inverseDifferential, sectionPoint]

/-- Continuity of the exact section force uses the fixed-cylinder pressure
and velocity gradient on the closed disc at the zero section. -/
theorem continuous_tension_of_fixedCylinder_data {L η γ : ℝ} {times : Set ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    (hPos : ∀ t ∈ times, ∀ z, 0 < h t z)
    (hh : ∀ t ∈ times, Continuous (h t))
    (hDiff : ∀ t ∈ times, Differentiable ℝ (liftCircle L (h t)))
    (hStokes : ∀ t ∈ times, ClassicalStokes η γ (h t) (u t) (p t))
    (hRadius : Continuous (fun t : times => liftCircle L (h t) 0))
    (hSlope : Continuous (fun t : times => deriv (liftCircle L (h t)) 0))
    (hPressure : ContinuousOn (fun q : times × Transverse =>
      liftField L (p q.1) (radialMap (liftCircle L (h q.1)) (sectionPoint q.2 0)))
      (univ ×ˢ Metric.closedBall (0 : Transverse) 1))
    (hGradient : ContinuousOn (fun q : times × Transverse =>
      fderivWithin ℝ (liftField L (u q.1) ∘ radialMap (liftCircle L (h q.1)))
        (liftedClosedTube (fun _ : AddCircle L => 1)) (sectionPoint q.2 0))
      (univ ×ˢ Metric.closedBall (0 : Transverse) 1)) :
    Continuous (fun t : times => tension η γ h u p t) := by
  have hR (t : times) : 0 < liftCircle L (h t) 0 := hPos t t.2 _
  have hJ := continuous_inverseDifferential_at_section hR hRadius hSlope
  have hPhysicalGradient := hGradient.clm_comp hJ.continuousOn
  let C := Cartesian →L[ℝ] Cartesian
  have hAdjoint : Continuous (fun A : C => ContinuousLinearMap.adjoint A) :=
    ContinuousLinearMap.adjoint.continuous
  have hStrain : Continuous (strain : C → C) := by
    change Continuous (fun A : C => (1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A))
    exact (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.add hAdjoint)
  have hStress : Continuous (fun q : ℝ × C => stress η q.1 q.2) := by
    unfold stress
    exact (continuous_fst.neg.smul (continuous_const (y := ContinuousLinearMap.id ℝ Cartesian))).add
      ((continuous_const (y := 2 * η)).smul (hStrain.comp' continuous_snd))
  have hOp := hStress.comp_continuousOn' (hPressure.prodMk hPhysicalGradient)
  have hVector := hOp.clm_apply (continuousOn_const (c := EuclideanSpace.single 2 1))
  have hComponent := (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn' hVector
  apply continuous_tension hR hRadius hSlope
  apply hComponent.congr
  intro q hq
  exact congrArg (fun v : Cartesian => v 2)
    (axialStressColumn_radialMap (hh q.1 q.1.2) (hPos q.1 q.1.2) (hDiff q.1 q.1.2)
      (hStokes q.1 q.1.2) (sectionPoint_mem_closedUnitTube 0 hq.2))

end DropFormation.Manuscript.AppF.Lemma05StressTime
