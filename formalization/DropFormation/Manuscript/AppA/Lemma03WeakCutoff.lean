import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
Multiplication of a weak Sobolev pair by a smooth scalar cutoff in the
localization step of Lemma A.3.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03WeakCutoff

open Lemma03LocalMollify

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Full derivative of a field multiplied by a scalar cutoff. -/
noncomputable def cutoffDerivative (χ : G → ℝ) (u : G → F) (D : G → G →L[ℝ] F)
    (x : G) : G →L[ℝ] F :=
  χ x • D x + (fderiv ℝ χ x).smulRight (u x)

theorem cutoffDerivative_apply (χ : G → ℝ) (u : G → F) (D : G → G →L[ℝ] F) (x e : G) :
    cutoffDerivative χ u D x e = χ x • D x e + fderiv ℝ χ x e • u x := by
  simp [cutoffDerivative]

theorem fderiv_smul_eq_cutoffDerivative {χ : G → ℝ} {u : G → F} {x : G}
    (hχ : DifferentiableAt ℝ χ x) (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (fun y => χ y • u y) x = cutoffDerivative χ u (fderiv ℝ u) x :=
  fderiv_fun_smul hχ hu

theorem cutoffDerivative_sub (χ : G → ℝ) (u v : G → F) (D E : G → G →L[ℝ] F) :
    cutoffDerivative χ u D - cutoffDerivative χ v E = cutoffDerivative χ (u - v) (D - E) := by
  funext x
  ext e
  simp only [Pi.sub_apply, sub_apply, cutoffDerivative_apply, smul_sub]
  abel

theorem cutoffDerivative_eq_zero_of_notMem_tsupport {χ : G → ℝ} (u : G → F)
    (D : G → G →L[ℝ] F) {x : G} (h : x ∉ tsupport χ) : cutoffDerivative χ u D x = 0 := by
  ext e
  simp [cutoffDerivative_apply, image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h]

theorem cutoffDerivative_eq_of_eventuallyEq_one {χ : G → ℝ} (u : G → F)
    (D : G → G →L[ℝ] F) {x : G} (h : χ =ᶠ[𝓝 x] (fun _ => 1)) :
    cutoffDerivative χ u D x = D x := by
  ext e
  simp [cutoffDerivative_apply, h.eq_of_nhds, h.fderiv_eq]

variable [MeasurableSpace G] [OpensMeasurableSpace G]

/-- Multiplication by a smooth scalar function satisfies the distributional
product rule. The local integrability needed to split the test integrals
follows from the L² value and derivative data. -/
theorem weakDerivative_smul {μ : Measure G} [IsLocallyFiniteMeasure μ]
    {Ω : Set G} {χ : G → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {u : G → F} {D : G → G →L[ℝ] F} (h : WeakDerivative μ Ω u D)
    (hu : MemLp u 2 (μ.restrict Ω)) (hD : MemLp D 2 (μ.restrict Ω)) :
    WeakDerivative μ Ω (fun x => χ x • u x) (cutoffDerivative χ u D) := by
  intro e ψ hψ hψc hψΩ
  let ν := μ.restrict Ω
  have hU : LocallyIntegrable u ν := hu.locallyIntegrable (by norm_num)
  have hDE : LocallyIntegrable (fun x => D x e) ν :=
    ((ContinuousLinearMap.apply ℝ F e).comp_memLp' hD).locallyIntegrable (by norm_num)
  let A : G → F := fun x => (χ x * fderiv ℝ ψ x e) • u x
  let B : G → F := fun x => (ψ x * fderiv ℝ χ x e) • u x
  let C : G → F := fun x => (χ x * ψ x) • D x e
  have hψD : Continuous (fun x => fderiv ℝ ψ x e) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχD : Continuous (fun x => fderiv ℝ χ x e) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hA : Integrable A ν := hU.integrable_smul_left_of_hasCompactSupport
    (hχ.continuous.mul hψD) (hψc.fderiv_apply ℝ e).mul_left
  have hB : Integrable B ν := hU.integrable_smul_left_of_hasCompactSupport
    (hψ.continuous.mul hχD) hψc.mul_right
  have hC : Integrable C ν := hDE.integrable_smul_left_of_hasCompactSupport
    (hχ.continuous.mul hψ.continuous) hψc.mul_left
  have hw := h e (χ * ψ) (hχ.mul hψ) hψc.mul_left
    (tsupport_mul_subset_right.trans hψΩ)
  have hL : (fun x => fderiv ℝ (χ * ψ) x e • u x) = fun x => A x + B x := by
    funext x
    rw [fderiv_mul (hχ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      add_smul, A, B]
  change (∫ x, fderiv ℝ (χ * ψ) x e • u x ∂ν) = -(∫ x, C x ∂ν) at hw
  rw [hL, integral_add hA hB] at hw
  have h_L : (fun x => fderiv ℝ ψ x e • (χ x • u x)) = A := by
    funext x
    simp [A, smul_smul, mul_comm]
  have h_R : (fun x => ψ x • cutoffDerivative χ u D x e) = fun x => C x + B x := by
    funext x
    simp [C, B, cutoffDerivative_apply, smul_add, smul_smul, mul_comm]
  change (∫ x, fderiv ℝ ψ x e • (χ x • u x) ∂ν) =
    -(∫ x, ψ x • cutoffDerivative χ u D x e ∂ν)
  rw [h_L, h_R, integral_add hC hB]
  calc
    (∫ x, A x ∂ν) = (∫ x, A x ∂ν) + (∫ x, B x ∂ν) - (∫ x, B x ∂ν) := by
      rw [add_sub_cancel_right]
    _ = -((∫ x, C x ∂ν) + (∫ x, B x ∂ν)) := by
      rw [hw]
      abel

theorem eLpNorm_cutoffDerivative_le [SecondCountableTopology G] {μ : Measure G} {χ : G → ℝ}
    (hχ : ContDiff ℝ 1 χ) {u : G → F} {D : G → G →L[ℝ] F}
    (hu : AEStronglyMeasurable u μ) (hD : AEStronglyMeasurable D μ) :
    eLpNorm (cutoffDerivative χ u D) 2 μ ≤
      eLpNorm χ ∞ μ * eLpNorm D 2 μ + eLpNorm (fderiv ℝ χ) ∞ μ * eLpNorm u 2 μ := by
  let B : (G →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] (G →L[ℝ] F) :=
    ContinuousLinearMap.smulRightL ℝ G F
  have hχD := (hχ.continuous_fderiv (by simp)).aestronglyMeasurable (μ := μ)
  have h₂ : AEStronglyMeasurable (fun x => (fderiv ℝ χ x).smulRight (u x)) μ :=
    B.aestronglyMeasurable_comp₂ hχD hu
  have h₁ := hχ.continuous.aestronglyMeasurable.smul hD
  have hBound : eLpNorm (fun x => (fderiv ℝ χ x).smulRight (u x)) 2 μ ≤
      eLpNorm (fderiv ℝ χ) ∞ μ * eLpNorm u 2 μ := by
    simpa using
      (eLpNorm_le_eLpNorm_top_mul_eLpNorm 2 (fderiv ℝ χ) hu
        (fun (c : G →L[ℝ] ℝ) (v : F) => c.smulRight v) 1
        (ae_of_all μ fun x => by simp [ContinuousLinearMap.nnnorm_smulRight_apply]))
  exact (eLpNorm_add_le h₁ h₂ (by norm_num)).trans
    (add_le_add (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hD χ) hBound)

theorem memLp_cutoff_pair [SecondCountableTopology G] {μ : Measure G} {χ : G → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) {u : G → F} {D : G → G →L[ℝ] F}
    (hu : MemLp u 2 μ) (hD : MemLp D 2 μ) :
    MemLp (fun x => χ x • u x) 2 μ ∧ MemLp (cutoffDerivative χ u D) 2 μ := by
  let B : (G →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] (G →L[ℝ] F) :=
    ContinuousLinearMap.smulRightL ℝ G F
  have hχtop := hχ.continuous.memLp_top_of_hasCompactSupport hχc μ
  have hχDtop := (hχ.continuous_fderiv (by simp)).memLp_top_of_hasCompactSupport (hχc.fderiv ℝ) μ
  refine ⟨hu.smul hχtop, ?_⟩
  refine ⟨(hχtop.aestronglyMeasurable.smul hD.aestronglyMeasurable).add
    (B.aestronglyMeasurable_comp₂ hχDtop.aestronglyMeasurable hu.aestronglyMeasurable), ?_⟩
  exact (eLpNorm_cutoffDerivative_le hχ hu.aestronglyMeasurable hD.aestronglyMeasurable).trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hχtop.eLpNorm_lt_top hD.eLpNorm_lt_top,
      ENNReal.mul_lt_top hχDtop.eLpNorm_lt_top hu.eLpNorm_lt_top⟩)

end DropFormation.Manuscript.AppA.Lemma03WeakCutoff
