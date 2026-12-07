import DropFormation.Manuscript.AppA.Lemma03WeakClosure

/-!
The physical H¹ derivative jet is a submodule of the product of the two
L² spaces. Its defining weak derivative identity is independent of the
chosen almost-everywhere representatives.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma03PhysicalH1

open Lemma03LocalMollify

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem weakDerivative_congr {μ : Measure G} {Ω : Set G} {u u' : G → F}
    {D D' : G → G →L[ℝ] F} (h : WeakDerivative μ Ω u D)
    (hu : u =ᵐ[μ.restrict Ω] u') (hD : D =ᵐ[μ.restrict Ω] D') :
    WeakDerivative μ Ω u' D' := by
  intro e ψ hψ hc hs
  calc
    (∫ x in Ω, fderiv ℝ ψ x e • u' x ∂μ) = ∫ x in Ω, fderiv ℝ ψ x e • u x ∂μ :=
      integral_congr_ae (hu.symm.mono fun x hx => congrArg (fun v => fderiv ℝ ψ x e • v) hx)
    _ = -(∫ x in Ω, ψ x • D x e ∂μ) := h e ψ hψ hc hs
    _ = -(∫ x in Ω, ψ x • D' x e ∂μ) :=
      congrArg Neg.neg (integral_congr_ae (hD.mono fun x hx =>
        congrArg (fun A : G →L[ℝ] F => ψ x • A e) hx))

theorem weakDerivative_zero (μ : Measure G) (Ω : Set G) :
    WeakDerivative (F := F) μ Ω 0 0 := by
  intro e ψ hψ hc hs
  simp

variable [OpensMeasurableSpace G]

theorem weakDerivative_add {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {Ω : Set G}
    {u v : G → F} {D E : G → G →L[ℝ] F}
    (hU : WeakDerivative μ Ω u D) (hV : WeakDerivative μ Ω v E)
    (hu : MemLp u 2 (μ.restrict Ω)) (hv : MemLp v 2 (μ.restrict Ω))
    (hD : MemLp D 2 (μ.restrict Ω)) (hE : MemLp E 2 (μ.restrict Ω)) :
    WeakDerivative μ Ω (u + v) (D + E) := by
  intro e ψ hψ hc hs
  let ν := μ.restrict Ω
  have hPLp : MemLp ψ 2 ν := hψ.continuous.memLp_of_hasCompactSupport hc
  have hPDLp : MemLp (fun x => fderiv ℝ ψ x e) 2 ν :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ e)
  have hDe : MemLp (fun x => D x e) 2 ν := (ContinuousLinearMap.apply ℝ F e).comp_memLp' hD
  have hEe : MemLp (fun x => E x e) 2 ν := (ContinuousLinearMap.apply ℝ F e).comp_memLp' hE
  have hI₁ : Integrable (fun x => fderiv ℝ ψ x e • u x) ν :=
    memLp_one_iff_integrable.mp (hu.smul hPDLp)
  have hI₂ : Integrable (fun x => fderiv ℝ ψ x e • v x) ν :=
    memLp_one_iff_integrable.mp (hv.smul hPDLp)
  have hI₃ : Integrable (fun x => ψ x • D x e) ν := memLp_one_iff_integrable.mp (hDe.smul hPLp)
  have hI₄ : Integrable (fun x => ψ x • E x e) ν := memLp_one_iff_integrable.mp (hEe.smul hPLp)
  simp only [Pi.add_apply, add_apply, smul_add]
  rw [integral_add hI₁ hI₂, integral_add hI₃ hI₄, hU e ψ hψ hc hs, hV e ψ hψ hc hs, neg_add]

omit [OpensMeasurableSpace G] in
theorem weakDerivative_const_smul {μ : Measure G} {Ω : Set G}
    {u : G → F} {D : G → G →L[ℝ] F} (h : WeakDerivative μ Ω u D) (c : ℝ) :
    WeakDerivative μ Ω (c • u) (c • D) := by
  intro e ψ hψ hc hs
  simp only [Pi.smul_apply, smul_apply, smul_comm _ c]
  rw [integral_smul, integral_smul, h e ψ hψ hc hs, smul_neg]

variable (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (Ω : Set G)

/-- Weak H¹ as the submodule of the product of the value and full
derivative L² spaces satisfying the distribution test identity. -/
def weakH1Jets : Submodule ℝ (Lp F 2 (μ.restrict Ω) × Lp (G →L[ℝ] F) 2 (μ.restrict Ω)) where
  carrier := {j | WeakDerivative μ Ω j.1 j.2}
  zero_mem' := by
    have hu := Lp.coeFn_zero F 2 (μ.restrict Ω)
    have hD := Lp.coeFn_zero (G →L[ℝ] F) 2 (μ.restrict Ω)
    exact weakDerivative_congr (weakDerivative_zero μ Ω) hu.symm hD.symm
  add_mem' {j k} hj hk := by
    exact weakDerivative_congr
      (weakDerivative_add hj hk (Lp.memLp j.1) (Lp.memLp k.1) (Lp.memLp j.2) (Lp.memLp k.2))
      (Lp.coeFn_add j.1 k.1).symm (Lp.coeFn_add j.2 k.2).symm
  smul_mem' c j hj := by
    exact weakDerivative_congr (weakDerivative_const_smul hj c)
      (Lp.coeFn_smul c j.1).symm (Lp.coeFn_smul c j.2).symm

end DropFormation.Manuscript.AppA.Lemma03PhysicalH1
