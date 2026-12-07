import DropFormation.Manuscript.AppA.Lemma01Piola

/-!
# Transport of the scalar test in Lemma A.2

The scalar test of integral one is transported as a density. Its support
stays inside the image of the cut domain, and the product and chain rules
control its derivative by the inverse chart and the inverse Jacobian.
-/

open ContinuousLinearMap MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02TestDensity

open Lemma01Piola

/-- Transport of a scalar test by the inverse Jacobian. -/
noncomputable def pushTestDensity (F : Cartesian ≃ₜ Cartesian) (ψ : Cartesian → ℝ) :
    Cartesian → ℝ := pullDensity F.symm ψ

theorem tsupport_pushTestDensity_subset (F : Cartesian ≃ₜ Cartesian) (ψ : Cartesian → ℝ) :
    tsupport (pushTestDensity F ψ) ⊆ F '' tsupport ψ := by
  refine closure_minimal ?_ (F.isClosedMap _ isClosed_closure)
  intro y hy
  refine ⟨F.symm y, subset_tsupport ψ ?_, F.apply_symm_apply y⟩
  intro hz
  exact hy (by simp [pushTestDensity, pullDensity, hz])

theorem hasCompactSupport_pushTestDensity (F : Cartesian ≃ₜ Cartesian) {ψ : Cartesian → ℝ}
    (hψ : HasCompactSupport ψ) : HasCompactSupport (pushTestDensity F ψ) :=
  (hψ.image F.continuous).of_isClosed_subset isClosed_closure (tsupport_pushTestDensity_subset F ψ)

theorem integral_pushTestDensity (F : Cartesian ≃ₜ Cartesian) (hI : ContDiff ℝ 1 F.symm)
    {Ω : Set Cartesian} (hΩ : IsOpen Ω) (ψ : Cartesian → ℝ) :
    (∫ y in F '' Ω, pushTestDensity F ψ y) = ∫ x in Ω, ψ x := by
  have hImage : MeasurableSet (F '' Ω) := (F.isOpenMap Ω hΩ).measurableSet
  have hInv : F.symm '' (F '' Ω) = Ω := F.toEquiv.symm_image_image Ω
  simpa only [pushTestDensity, hInv] using integral_pullDensity F.symm hI hImage ψ

theorem contDiff_pushTestDensity_of_jacobian (F : Cartesian ≃ₜ Cartesian)
    (hI : ContDiff ℝ 1 F.symm) (hJ : ContDiff ℝ 1 (jacobian F.symm))
    {ψ : Cartesian → ℝ} (hψ : ContDiff ℝ 1 ψ) : ContDiff ℝ 1 (pushTestDensity F ψ) :=
  hJ.mul (hψ.comp hI)

theorem norm_fderiv_pushTestDensity_le (F : Cartesian ≃ₜ Cartesian) {ψ : Cartesian → ℝ}
    {y : Cartesian} (hI : DifferentiableAt ℝ F.symm y)
    (hJ : DifferentiableAt ℝ (jacobian F.symm) y) (hψ : DifferentiableAt ℝ ψ (F.symm y)) :
    ‖fderiv ℝ (pushTestDensity F ψ) y‖ ≤
      ‖jacobian F.symm y‖ * (‖fderiv ℝ ψ (F.symm y)‖ * ‖fderiv ℝ F.symm y‖) +
        ‖ψ (F.symm y)‖ * ‖fderiv ℝ (jacobian F.symm) y‖ := by
  have hD : HasFDerivAt (pushTestDensity F ψ)
      (jacobian F.symm y • (fderiv ℝ ψ (F.symm y)).comp (fderiv ℝ F.symm y) +
        ψ (F.symm y) • fderiv ℝ (jacobian F.symm) y) y :=
    hJ.hasFDerivAt.mul (hψ.hasFDerivAt.comp y hI.hasFDerivAt)
  rw [hD.fderiv]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _)) le_rfl

/-- Uniform pointwise test bounds from the reference test and inverse chart bounds. -/
theorem pushTestDensity_uniform_bounds (F : Cartesian ≃ₜ Cartesian) (hI : ContDiff ℝ 1 F.symm)
    (hJ : ContDiff ℝ 1 (jacobian F.symm)) {U : Set Cartesian} {ψ : Cartesian → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {J K I M N : ℝ} (hJ₀ : 0 ≤ J) (hN₀ : 0 ≤ N) (hM₀ : 0 ≤ M)
    (hValue : ∀ x ∈ U, ‖ψ x‖ ≤ M) (hDerivative : ∀ x ∈ U, ‖fderiv ℝ ψ x‖ ≤ N)
    (hJbound : ∀ y ∈ F '' U, ‖jacobian F.symm y‖ ≤ J)
    (hDJbound : ∀ y ∈ F '' U, ‖fderiv ℝ (jacobian F.symm) y‖ ≤ K)
    (hDIbound : ∀ y ∈ F '' U, ‖fderiv ℝ F.symm y‖ ≤ I) :
    ∀ y ∈ F '' U, ‖pushTestDensity F ψ y‖ ≤ J * M ∧
      ‖fderiv ℝ (pushTestDensity F ψ) y‖ ≤ J * (N * I) + M * K := by
  intro y hy
  have hx : F.symm y ∈ U := by
    rcases hy with ⟨x, hx, rfl⟩
    simpa only [Homeomorph.symm_apply_apply] using hx
  constructor
  · change ‖jacobian F.symm y * ψ (F.symm y)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hJbound y hy) (hValue _ hx) (norm_nonneg _) hJ₀
  · refine (norm_fderiv_pushTestDensity_le F (hI.differentiable (by norm_num) y)
      (hJ.differentiable (by norm_num) y) (hψ.differentiable (by norm_num) _)).trans ?_
    exact add_le_add
      (mul_le_mul (hJbound y hy)
        (mul_le_mul (hDerivative _ hx) (hDIbound y hy) (norm_nonneg _) hN₀)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hJ₀)
      (mul_le_mul (hValue _ hx) (hDJbound y hy) (norm_nonneg _) hM₀)

end DropFormation.Manuscript.AppA.Lemma02TestDensity
