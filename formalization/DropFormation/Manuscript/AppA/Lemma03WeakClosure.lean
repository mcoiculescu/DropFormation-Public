import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
Classical derivatives give the weak test identity. That identity passes to
strong L² limits of the value and the full derivative.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03WeakClosure

open Lemma03LocalMollify

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [MeasurableSpace G] [OpensMeasurableSpace G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A classical C¹ derivative satisfies the distribution test identity
on every open subdomain, using compact support of the tests. -/
theorem weakDerivative_fderiv [BorelSpace G] [FiniteDimensional ℝ G] {μ : Measure G}
    [μ.IsAddHaarMeasure] {Ω : Set G} {u : G → F} (hu : ContDiff ℝ 1 u) :
    WeakDerivative μ Ω u (fderiv ℝ u) := by
  intro e ψ hψ hψc hψΩ
  have hψE : Continuous (fun x => fderiv ℝ ψ x e) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have huE : Continuous (fun x => fderiv ℝ u x e) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hLeft : Integrable (fun x => fderiv ℝ ψ x e • u x) μ :=
    (hψE.smul hu.continuous).integrable_of_hasCompactSupport (hψc.fderiv_apply ℝ e).smul_right
  have hRight : Integrable (fun x => ψ x • fderiv ℝ u x e) μ :=
    (hψ.continuous.smul huE).integrable_of_hasCompactSupport hψc.smul_right
  have hValue : Integrable (fun x => ψ x • u x) μ :=
    (hψ.continuous.smul hu.continuous).integrable_of_hasCompactSupport hψc.smul_right
  have h₁ (x : G) (hx : x ∉ Ω) : fderiv ℝ ψ x e • u x = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hx (hψΩ hs))]
    simp
  have h₂ (x : G) (hx : x ∉ Ω) : ψ x • fderiv ℝ u x e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hψΩ hs)), zero_smul]
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hLeft hRight hValue
    (fun x _ => hψ.differentiable (by simp) x) (fun x _ => hu.differentiable_one x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  exact (neg_eq_iff_eq_neg.mpr h).symm

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [OpensMeasurableSpace G] in
private theorem tendsto_testIntegral {μ : Measure G} {ι : Type*} {l : Filter ι}
    {f : G → F} {v : ι → G → F} {ψ : G → ℝ} (hψ : MemLp ψ 2 μ)
    (hf : MemLp f 2 μ) (hv : ∀ i, MemLp (v i) 2 μ)
    (hLim : Tendsto (fun i => eLpNorm (v i - f) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ψ x • v i x ∂μ) l (𝓝 (∫ x, ψ x • f x ∂μ)) := by
  refine tendsto_integral_of_L1' _ (hψ.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun i => (memLp_one_iff_integrable.1 ((hv i).smul hψ))) ?_
  have h := ENNReal.Tendsto.const_mul (a := eLpNorm ψ 2 μ) hLim (Or.inr hψ.eLpNorm_ne_top)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) fun i => ?_
  have he : (fun x => ψ x • v i x) - ψ • f = ψ • (v i - f) := by
    funext x
    exact (smul_sub (ψ x) (v i x) (f x)).symm
  rw [he]
  exact eLpNorm_smul_le_mul_eLpNorm ((hv i).sub hf).aestronglyMeasurable hψ.aestronglyMeasurable

/-- Strong L² limits of weak derivative pairs satisfy the same weak
derivative identity. -/
theorem weakDerivative_of_tendsto_L2 {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {Ω : Set G} {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : G → F} {D : G → G →L[ℝ] F} {v : ι → G → F}
    {E : ι → G → G →L[ℝ] F}
    (hu : MemLp u 2 (μ.restrict Ω)) (hD : MemLp D 2 (μ.restrict Ω))
    (hv : ∀ i, MemLp (v i) 2 (μ.restrict Ω)) (hE : ∀ i, MemLp (E i) 2 (μ.restrict Ω))
    (hW : ∀ i, WeakDerivative μ Ω (v i) (E i))
    (hvlim : Tendsto (fun i => eLpNorm (v i - u) 2 (μ.restrict Ω)) l (𝓝 0))
    (hElim : Tendsto (fun i => eLpNorm (E i - D) 2 (μ.restrict Ω)) l (𝓝 0)) :
    WeakDerivative μ Ω u D := by
  intro e ψ hψ hψc hψΩ
  let ν := μ.restrict Ω
  have hψLp : MemLp ψ 2 ν := hψ.continuous.memLp_of_hasCompactSupport hψc
  have hψDLp : MemLp (fun x => fderiv ℝ ψ x e) 2 ν :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψc.fderiv_apply ℝ e)
  let d : G → F := fun x => D x e
  let k (i : ι) : G → F := fun x => E i x e
  have hd : MemLp d 2 ν := (ContinuousLinearMap.apply ℝ F e).comp_memLp' hD
  have hk (i : ι) : MemLp (k i) 2 ν := (ContinuousLinearMap.apply ℝ F e).comp_memLp' (hE i)
  have hPROJ (i : ι) : eLpNorm (k i - d) 2 ν ≤
      ENNReal.ofReal ‖e‖ * eLpNorm (E i - D) 2 ν := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
    change ‖(E i x - D x) e‖ ≤ ‖e‖ * ‖(E i - D) x‖
    rw [Pi.sub_apply, mul_comm]
    exact (E i x - D x).le_opNorm e
  have hNorm := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖e‖) hElim
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hNorm
  have hkLim : Tendsto (fun i => eLpNorm (k i - d) 2 ν) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hNorm (fun _ => zero_le) hPROJ
  have hLeft := tendsto_testIntegral hψDLp hu hv hvlim
  have hRight := tendsto_testIntegral hψLp hd hk hkLim
  exact tendsto_nhds_unique hLeft (hRight.neg.congr'
    (Eventually.of_forall fun i => (hW i e ψ hψ hψc hψΩ).symm))

end DropFormation.Manuscript.AppA.Lemma03WeakClosure
