import DropFormation.Manuscript.AppF.Lemma05MeanVelocityFormula
import DropFormation.Manuscript.AppF.Lemma05TaylorTime

/-!
# Mean velocity jets from the fixed cylinder

The meridian trace of the pulled-back axial velocity is integrated over a
fixed radial interval. No spatial derivative is lost in the averaging.
-/

namespace DropFormation.Manuscript.AppF.Lemma05MeanVelocityJets

open Set MeasureTheory
open DropFormation.Manuscript.AppC.Prop01GraphChange (radialMap)
open DropFormation.Manuscript.S02.Prop01 (meanVelocity flux)
open DropFormation.Manuscript.AppF.Lemma05MeanVelocityFormula
open DropFormation.Manuscript.AppF.Lemma05TaylorTime (jointSpatialJets_unitIntegral)

theorem meanVelocity_jets {L : ℝ} {times : Set ℝ} {n : ℕ} {h : ℝ → AddCircle L → ℝ}
    {u : ℝ → Velocity L} (hPos : ∀ t ∈ times, ∀ z, 0 < h t z)
    (hAxis : ∀ t ∈ times, AxisymmetricOn (closure (tube (h t))) (u t))
    (hU : JointSpatialJets n (fun (p : times × Icc (0 : ℝ) 1) z =>
      liftField L (u p.1) (radialMap (liftCircle L (h p.1)) (meridianPoint p.2 z)) 2)) :
    JointSpatialJets n (fun (t : times) z =>
      meanVelocity (fun x τ => liftCircle L (h τ) x) (flux h u) z t) := by
  let I := Icc (0 : ℝ) 1
  let U (p : times × I) (z : ℝ) :=
    liftField L (u p.1) (radialMap (liftCircle L (h p.1)) (meridianPoint p.2 z)) 2
  let clamp (r : ℝ) : I := ⟨max 0 (min 1 r), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hClamp : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hClamp_eq (r : ℝ) (hr : r ∈ I) : (clamp r : ℝ) = r := by
    change max 0 (min 1 r) = r
    rw [min_eq_right hr.2, max_eq_right hr.1]
  let param (p : times × ℝ) := (p.1, clamp p.2)
  have hParam : Continuous param := continuous_fst.prodMk (hClamp.comp continuous_snd)
  have hTrace : JointSpatialJets n (fun p => U (param p)) :=
    ⟨fun p => hU.slices (param p), fun j hj => (hU.joint j hj).comp
      ((hParam.comp continuous_fst).prodMk continuous_snd)⟩
  have hWeight : JointSpatialJets n (fun p : times × ℝ => fun _ => 2 * p.2) :=
    .constant_in_space (continuous_const.mul continuous_snd)
  have hMean := jointSpatialJets_unitIntegral (hWeight.mul hTrace)
  have hEq : (fun (t : times) z => meanVelocity (fun x τ => liftCircle L (h τ) x) (flux h u) z t) =
      (fun (t : times) z => ∫ r in (0 : ℝ)..1, (2 * r) * U (param (t, r)) z) := by
    funext t z
    rw [meanVelocity_eq_fixedCylinder_integral z t (hPos t t.2 (z : AddCircle L)) (hAxis t t.2),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hrI : r ∈ I := by simpa only [I, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hr
    simp only [U, param, hClamp_eq r hrI, mul_assoc]
  rw [hEq]
  exact hMean

end DropFormation.Manuscript.AppF.Lemma05MeanVelocityJets
