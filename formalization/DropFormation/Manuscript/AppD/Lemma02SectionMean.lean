import DropFormation.Manuscript.AppC.Lemma06Kinematics
import DropFormation.Manuscript.AppF.Lemma05MeanVelocityFormula

/-!
# The normalized section mean and closure in the frozen frame
-/

namespace DropFormation.Manuscript.AppD.Lemma02SectionMean

open MeasureTheory Set
open S02.Prop01 (flux force meanVelocity sectionError tension)
open AppF.Lemma05MeanVelocityFormula (meanVelocity_eq_fixedCylinder_integral)
open AppC.Prop01GraphChange (radialMap)
open AppC.Prop01RadialTrace (radialMean)
open AppC.Lemma06Kinematics AppC.Lemma06MovingFrame

noncomputable section

private theorem radialMean_eq_unit {R : ℝ} (hR : R ≠ 0) (f : ℝ → ℝ) :
    radialMean R f = 2 * ∫ r in (0 : ℝ)..1, r * f (R * r) := by
  have hInt : (∫ r in (0 : ℝ)..R, r * f r) = R ^ (2 : ℕ) * ∫ r in (0 : ℝ)..1, r * f (R * r) := by
    calc
      _ = R * ∫ r in (0 : ℝ)..1, (R * r) * f (R * r) := by
        symm
        simpa only [smul_eq_mul, mul_zero, mul_one] using
          intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (fun r => r * f r) R
      _ = _ := by simp only [mul_assoc, intervalIntegral.integral_const_mul, pow_two]
  rw [radialMean, hInt]
  field_simp [hR]

/-- Dilation of the disc and subtraction of a constant axial velocity. -/
theorem radialMean_dilate_sub_const {ρ R c : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (ρ * R))) :
    radialMean R (fun r => f (ρ * r) - c) = radialMean (ρ * R) f - c := by
  rw [radialMean_eq_unit hR.ne', radialMean_eq_unit (mul_ne_zero hρ.ne' hR.ne')]
  have hF : ContinuousOn (fun r : ℝ => r * f ((ρ * R) * r)) (Icc (0 : ℝ) 1) := by
    refine continuous_id.continuousOn.mul (hf.comp (continuous_const.mul continuous_id).continuousOn ?_)
    intro r hr
    exact ⟨mul_nonneg (by positivity) hr.1, by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 (show 0 ≤ ρ * R by positivity)⟩
  have hC : IntervalIntegrable (fun r : ℝ => c * r) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hEq : (fun r : ℝ => r * (f (ρ * (R * r)) - c)) =
      fun r => r * f ((ρ * R) * r) - c * r := by
    funext r
    rw [mul_assoc, mul_sub, mul_comm r c]
  rw [hEq, intervalIntegral.integral_sub (hF.intervalIntegrable_of_Icc (by norm_num)) hC,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num
  ring

/-- The reduced mean velocity in the window differs from the physical
section mean by the axial translation used to define the frame. -/
theorem sectionAxialMean_movingVelocity_eq {L t₀ ρ s ζ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {Z V : ℝ → ℝ}
    (hρ : 0 < ρ) :
    let t := windowTime t₀ ρ s
    let z := Z t + ρ * ζ
    let R := liftCircle L (h t) z
    0 < R → AxisymmetricOn (closure (tube (h t))) (u t) →
    ContinuousOn (fun r => liftField L (u t) (meridianPoint r z) 2) (Icc 0 R) →
    sectionAxialMean (movingRadius h Z t₀ ρ s) (movingVelocity u Z V t₀ ρ s) ζ =
      meanVelocity (fun x τ => liftCircle L (h τ) x) (flux h u) z t - V t := by
  intro t z R hR hAxis hCont
  let f (r : ℝ) := liftField L (u t) (meridianPoint r z) 2
  have hVel (r : ℝ) : movingVelocity u Z V t₀ ρ s (meridianPoint r ζ) 2 = f (ρ * r) - V t := by
    have hScale : ρ • meridianPoint r ζ + EuclideanSpace.single 2 (Z t) = meridianPoint (ρ * r) z := by
      ext i
      fin_cases i <;> simp [meridianPoint, z, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, add_comm]
    simp only [movingVelocity, t, hScale, PiLp.sub_apply, PiLp.single_apply, ↓reduceIte, f]
  have hRadius : movingRadius h Z t₀ ρ s ζ = R / ρ := rfl
  have hScale : ρ * (R / ρ) = R := by rw [mul_comm, div_mul_cancel₀ _ hρ.ne']
  have hMean := meanVelocity_eq_fixedCylinder_integral z t hR hAxis
  have hMap (r : ℝ) : radialMap (liftCircle L (h t)) (meridianPoint r z) = meridianPoint (R * r) z := by
    ext i
    fin_cases i
    · rfl
    · change R * 0 = 0
      exact mul_zero _
    · rfl
  simp_rw [hMap] at hMean
  rw [sectionAxialMean, hRadius, show (fun r => movingVelocity u Z V t₀ ρ s (meridianPoint r ζ) 2) =
    (fun r => f (ρ * r) - V t) from funext hVel]
  rw [radialMean_dilate_sub_const hρ (div_pos hR hρ) (by rw [hScale]; exact hCont), hScale,
    radialMean_eq_unit hR.ne']
  exact congrArg (fun a : ℝ => a - V t) hMean.symm

/-- The exact physical normalized closure in the prescribed-force frame.
The two section-mean identities make the change of scale explicit. -/
theorem normalizedSectionError_eq_frame {L t z ρ x : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {b : ℝ → ℝ} {v : Cartesian → Cartesian} {W : ℝ}
    (hρ : 0 < ρ) (hH : 0 < liftCircle L (h t) z)
    (hRadius : b x = liftCircle L (h t) z / ρ)
    (hForce : force 1 1 h u p z t = force 1 1 h u p 0 t)
    (hMean : HasDerivAt (sectionAxialMean b v) (ρ * W) x)
    (hPhysical : W = deriv (fun y => meanVelocity (fun q τ => liftCircle L (h τ) q)
      (flux h u) y t) z)
    (hFlux : HasDerivAt (radialFlux b v) (-(b x * wallKinematicVelocity b v x)) x)
    (hReg : DifferentiableAt ℝ b x) :
    sectionError 1 1 h u p z t / liftCircle L (h t) z =
      (tension 1 1 h u p t / ρ) / b x - 1 + 6 * reducedGraphVelocity b v x := by
  have hb : 0 < b x := hRadius.symm ▸ div_pos hH hρ
  have hd := (hMean.deriv).symm.trans (hasDerivAt_sectionAxialMean_of_radialFlux hb hReg hFlux).deriv
  have hEq : ρ * W * b x = -(2 * reducedGraphVelocity b v x) :=
    (eq_div_iff hb.ne').mp (hd.trans (neg_div _ _).symm)
  have hW : liftCircle L (h t) z * W = -(2 * reducedGraphVelocity b v x) := by
    have hFactor : ρ * W * b x = liftCircle L (h t) z * W := by
      rw [hRadius]
      field_simp [hρ.ne']
    exact hFactor.symm.trans hEq
  rw [sectionError]
  simp only [one_mul, mul_one, hForce, ← hPhysical]
  change (tension 1 1 h u p t - liftCircle L (h t) z -
    3 * liftCircle L (h t) z ^ (2 : ℕ) * W) / liftCircle L (h t) z = _
  rw [hRadius, show (tension 1 1 h u p t / ρ) / (liftCircle L (h t) z / ρ) =
      tension 1 1 h u p t / liftCircle L (h t) z by field_simp [hρ.ne', hH.ne']]
  field_simp [hH.ne']
  linear_combination -(3 * liftCircle L (h t) z) * hW

end

end DropFormation.Manuscript.AppD.Lemma02SectionMean
