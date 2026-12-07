import DropFormation.Manuscript.AppA.Lemma05FlatVolumeAlgebra

/-!
# Orders of the whole-space Fourier blocks in Lemma A.5
-/

namespace DropFormation.Manuscript.AppA.Lemma05FlatVolumeAlgebra

noncomputable section

theorem radiusSq_smul (a : ℝ) (ξ : Frequency) :
    radiusSq (a • ξ) = (a : ℂ) ^ 2 * radiusSq ξ := by
  simp [radiusSq, norm_smul, Real.norm_eq_abs, mul_pow]

theorem dot_smul_frequency (a : ℝ) (ξ : Frequency) (v : Velocity) :
    dot (a • ξ) v = (a : ℂ) * dot ξ v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, Finset.mul_sum]

theorem fluxContract_smul_frequency (a : ℝ) (ξ : Frequency) (Φ : Flux) (j : Fin 3) :
    fluxContract (a • ξ) Φ j = (a : ℂ) * fluxContract ξ Φ j := by
  simp only [fluxContract, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
    Finset.mul_sum]

theorem project_smul_data (a : ℂ) (ξ : Frequency) (v : Velocity) (j : Fin 3) :
    project ξ (fun k => a * v k) j = a * project ξ v j := by
  rw [project, dot_mul, project]
  ring

theorem project_smul_frequency {a : ℝ} (ha : 0 < a) {ξ : Frequency} (hξ : ξ ≠ 0)
    (v : Velocity) (j : Fin 3) :
    project (a • ξ) v j = project ξ v j := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [project, radiusSq_smul, dot_smul_frequency, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  field_simp [haC, radiusSq_ne_zero hξ]

/-- Angular homogeneity of the three velocity and three pressure blocks. -/
theorem block_orders {η : ℝ} (hη : 0 < η) {a : ℝ} (ha : 0 < a)
    {ξ : Frequency} (hξ : ξ ≠ 0) (f : Velocity) (Φ : Flux) (d : ℂ) (j : Fin 3) :
    velocityForce η (a • ξ) f j = (a : ℂ) ^ (-2 : ℤ) * velocityForce η ξ f j ∧
    velocityFlux η (a • ξ) Φ j = (a : ℂ) ^ (-1 : ℤ) * velocityFlux η ξ Φ j ∧
    velocityDivergence (a • ξ) d j = (a : ℂ) ^ (-1 : ℤ) * velocityDivergence ξ d j ∧
    pressureForce (a • ξ) f = (a : ℂ) ^ (-1 : ℤ) * pressureForce ξ f ∧
    pressureFlux (a • ξ) Φ = pressureFlux ξ Φ ∧
    pressureDivergence η d = pressureDivergence η d := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hηC : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hQ := radiusSq_ne_zero hξ
  have hFlux : fluxContract (a • ξ) Φ = fun k => (a : ℂ) * fluxContract ξ Φ k :=
    funext (fluxContract_smul_frequency a ξ Φ)
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [velocityForce, project_smul_frequency ha hξ, radiusSq_smul, zpow_neg,
      zpow_ofNat]
    field_simp [haC, hηC, hQ]
  · simp only [velocityFlux, project_smul_frequency ha hξ, hFlux, project_smul_data,
      radiusSq_smul, zpow_neg, zpow_one]
    field_simp [haC, hηC, hQ]
  · simp only [velocityDivergence, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      radiusSq_smul, zpow_neg, zpow_one]
    field_simp [haC, hQ]
  · simp only [pressureForce, dot_smul_frequency, radiusSq_smul, zpow_neg, zpow_one]
    field_simp [haC, hQ]
  · simp only [pressureFlux, dot_smul_frequency, hFlux, dot_mul, radiusSq_smul]
    field_simp [haC, hQ]

end

end DropFormation.Manuscript.AppA.Lemma05FlatVolumeAlgebra
