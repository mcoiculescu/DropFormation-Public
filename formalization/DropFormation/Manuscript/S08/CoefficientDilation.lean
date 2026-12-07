import DropFormation.Manuscript.S08.ParameterDilation

/-!
# Normalization of Stokes coefficients

Changing only the amplitudes of velocity and pressure normalizes the viscosity
and surface tension on the same tube. The spatial dilation then uses the
classical normalized-to-physical result of `ParameterDilation`.
-/

namespace DropFormation.Manuscript.S08.CoefficientDilation

open MeasureTheory Set
open scoped InnerProductSpace Pointwise
open ParameterDilation

/-- At fixed geometry, divide stress by surface tension and scale velocity
by the viscosity-to-tension ratio. -/
theorem classicalStokes_unitCoefficients {L η γ : ℝ} (hγ : γ ≠ 0)
    {h : AddCircle L → ℝ} (hc : Continuous h) (hf : ∀ z, 0 < h z)
    (hd : Differentiable ℝ (liftCircle L h))
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes η γ h u p) :
    ClassicalStokes 1 1 h ((η / γ) • u) (γ⁻¹ • p) := by
  let v := η / γ
  have hu : liftField L (v • u) = v • liftField L u := rfl
  have hp : liftField L (γ⁻¹ • p) = γ⁻¹ • liftField L p := rfl
  have hOpen := isOpen_liftedTube hc
  have hdiff : UniqueDiffOn ℝ (liftedTube h) := hOpen.uniqueDiffOn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact hs.velocityInterior.const_smul v
  · rw [hu]
    exact hs.velocityClosure.const_smul v
  · rw [hp]
    exact hs.pressureInterior.const_smul γ⁻¹
  · rw [hp]
    exact hs.pressureClosure.const_smul γ⁻¹
  · intro x hx θ
    change v • u (rotateTransverse θ x.1, x.2) = rotateCartesian θ (v • u x)
    rw [hs.axisymmetric x hx θ]
    ext i
    fin_cases i <;> simp [rotateCartesian, PiLp.smul_apply, smul_eq_mul] <;> ring
  · intro x hx
    change -(x.1 1) * (v • u x) 0 + x.1 0 * (v • u x) 1 = 0
    simp only [PiLp.smul_apply, smul_eq_mul]
    calc
      _ = v * (-(x.1 1) * u x 0 + x.1 0 * u x 1) := by ring
      _ = 0 := by rw [hs.swirlFree x hx, mul_zero]
  · intro x hx
    have hgradient : gradientWithin (γ⁻¹ • liftField L p) (liftedTube h) x =
        γ⁻¹ • gradientWithin (liftField L p) (liftedTube h) x := by
      simpa only [inv_one, one_smul, mul_one] using!
        gradientWithin_dilated (liftField L p) 1 γ⁻¹ (hdiff x hx)
    have hcoeff : (-1 : ℝ) * v = γ⁻¹ * (-η) := by
      simp only [v, div_eq_mul_inv]
      ring
    rw [hu, hp, InnerProductSpace.laplacianWithin_smul v (hs.velocityInterior x hx) hdiff hx,
      hgradient, smul_smul, hcoeff, ← smul_smul γ⁻¹ (-η), ← smul_add γ⁻¹,
      hs.momentum x hx, smul_zero]
  · intro x hx
    rw [hu, fderivWithin_const_smul_field v (hdiff x hx), divergenceOf_smul,
      hs.incompressible x hx, mul_zero]
  · intro x hx
    let n := outwardNormal h (periodicProjection L x).1 (x 2)
    let A := fderivWithin ℝ (liftField L u) (liftedClosedTube h) x
    have hcl : x ∈ liftedClosedTube h := frontier_subset_closure hx
    have hwall := uniqueDiffOn_liftedClosedTube hc hf hd x hcl
    have hcoeff : (2 * 1 : ℝ) * v = γ⁻¹ * (2 * η) := by
      simp only [v, div_eq_mul_inv]
      ring
    have hstress : stress 1 (γ⁻¹ * liftField L p x) (v • A) =
        γ⁻¹ • stress η (liftField L p x) A := by
      simp only [stress, strain_smul, smul_smul, smul_add, hcoeff, mul_neg]
    dsimp only
    rw [hu, hp, fderivWithin_const_smul_field v hwall]
    change stress 1 (γ⁻¹ * liftField L p x) (v • A) n = (-1 * curvature h (x 2)) • n
    rw [hstress, smul_apply]
    have ht := hs.traction x hx
    change stress η (liftField L p x) A n = (-γ * curvature h (x 2)) • n at ht
    rw [ht, smul_smul]
    congr 1
    calc
      _ = -(γ⁻¹ * γ) * curvature h (x 2) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hγ]
  · change (∫ x in fundamentalTube h, v • liftField L u x 2) = 0
    rw [integral_smul, hs.axialNormalization, smul_zero]

/-- A dilation from viscosity `η₀` and nonzero surface tension `γ₀` to
viscosity `η` and surface tension `σ * γ₀`. -/
theorem classicalStokes_scaled_between {a L η η₀ γ₀ : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hη : η ≠ 0) (hγ₀ : γ₀ ≠ 0) (σ : ℝ)
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (hd : Differentiable ℝ (liftCircle L h))
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes η₀ γ₀ h u p) :
    ClassicalStokes η (σ * γ₀) (scaledRadius ha hL h)
      (scaledVelocity ha hL (σ * (η₀ / η)) u) (scaledPressure ha hL σ p) := by
  have hst := classicalStokes_scaled (γ := σ * γ₀) ha hL hη hc hp hd
    (classicalStokes_unitCoefficients hγ₀ hc hp hd hs)
  have hVelocity : scaledVelocity ha hL ((σ * γ₀) / η) ((η₀ / γ₀) • u) =
      scaledVelocity ha hL (σ * (η₀ / η)) u := by
    funext x
    change ((σ * γ₀) / η) • ((η₀ / γ₀) • u (contractPoint ha hL x)) =
      (σ * (η₀ / η)) • u (contractPoint ha hL x)
    rw [smul_smul]
    congr 1
    simp only [div_eq_mul_inv]
    calc
      _ = (γ₀ * γ₀⁻¹) * (σ * (η₀ * η⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hγ₀, one_mul]
  have hPressure : scaledPressure ha hL (σ * γ₀) (γ₀⁻¹ • p) =
      scaledPressure ha hL σ p := by
    funext x
    change ((σ * γ₀) / a) * (γ₀⁻¹ * p (contractPoint ha hL x)) =
      (σ / a) * p (contractPoint ha hL x)
    simp only [div_eq_mul_inv]
    calc
      _ = (γ₀ * γ₀⁻¹) * ((σ * a⁻¹) * p (contractPoint ha hL x)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hγ₀, one_mul]
  rwa [hVelocity, hPressure] at hst

end DropFormation.Manuscript.S08.CoefficientDilation
