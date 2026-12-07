import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Local mollification of the weak derivative in the density step of Lemma A.3.
The kernel-as-test-function argument follows Armstrong, Kuusi, and Loher,
`PDEFoundation/Sobolev/Trace/Density/LocalMollify.lean` in their Apache-2.0
`scottnarmstrong/EllipticRegularityLean` repository at commit
`1e29da02bcc6e3c2359a5b8e0559e76d02ec4002`. The proof here uses mathlib's
Fréchet derivative of the convolution and works for Banach-valued fields.
-/

open MeasureTheory Set
open scoped Convolution

namespace DropFormation.Manuscript.AppA.Lemma03LocalMollify

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace G]

/-- The distributional derivative identity in the direction `e` on `Ω`. -/
def WeakDirectionalDerivative (μ : Measure G) (Ω : Set G) (e : G) (u d : G → F) : Prop :=
  ∀ ψ : G → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    (∫ y in Ω, fderiv ℝ ψ y e • u y ∂μ) = -(∫ y in Ω, ψ y • d y ∂μ)

/-- The distributional derivative identity for the full derivative. -/
def WeakDerivative (μ : Measure G) (Ω : Set G) (u : G → F) (D : G → G →L[ℝ] F) : Prop :=
  ∀ e : G, WeakDirectionalDerivative μ Ω e u (fun y => D y e)

/-- Convolution with a scalar kernel. -/
noncomputable def mollify (μ : Measure G) (K : G → ℝ) (u : G → F) (x : G) : F :=
  ∫ y, K (x - y) • u y ∂μ

variable [BorelSpace G]
variable (μ : Measure G)

private noncomputable abbrev scalarBilinear : F →L[ℝ] ℝ →L[ℝ] F :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip

theorem contDiff_mollify {n : ℕ∞} {K : G → ℝ} {u : G → F}
    (hK : ContDiff ℝ n K) (hKc : HasCompactSupport K) (hu : LocallyIntegrable u μ) :
    ContDiff ℝ n (mollify μ K u) :=
  hKc.contDiff_convolution_right scalarBilinear hu hK

variable [SFinite μ] [μ.IsAddLeftInvariant]

/-- A centred convolution kernel tests the weak derivative when its
    translated support lies in the weak-derivative domain. -/
theorem fderiv_mollify_apply {Ω : Set G} {K : G → ℝ} {u d : G → F} {x e : G} {a : ℝ}
    (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hKc : HasCompactSupport K) (hu : LocallyIntegrable u μ)
    (hKa : tsupport K ⊆ Metric.closedBall 0 a) (hball : Metric.closedBall x a ⊆ Ω)
    (hWeak : WeakDirectionalDerivative μ Ω e u d) :
    fderiv ℝ (mollify μ K u) x e = mollify μ K d x := by
  let ψ : G → ℝ := fun y => K (x - y)
  have hTranslate : ContDiff ℝ (⊤ : ℕ∞) (fun y : G => x - y) :=
    (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : G => x)).sub contDiff_id
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hK.comp hTranslate
  have hψc : HasCompactSupport ψ := hKc.comp_homeomorph (Homeomorph.subLeft x)
  have hψs : tsupport ψ ⊆ Ω := by
    apply (closure_minimal ?_ Metric.isClosed_closedBall).trans hball
    intro y hy
    have hn := Metric.mem_closedBall.mp (hKa (subset_tsupport K hy))
    rw [dist_zero_right] at hn
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact hn
  have hψD (y : G) : fderiv ℝ ψ y e = -fderiv ℝ K (x - y) e := by
    have hs : HasFDerivAt (fun z : G => x - z) (-ContinuousLinearMap.id ℝ G) y :=
      (hasFDerivAt_id y).const_sub x
    have hKd : HasFDerivAt K (fderiv ℝ K (x - y)) (x - y) :=
      (hK.differentiable (by simp) (x - y)).hasFDerivAt
    have hc : HasFDerivAt ψ ((fderiv ℝ K (x - y)).comp (-ContinuousLinearMap.id ℝ G)) y :=
      hKd.comp y hs
    rw [hc.fderiv]
    simp
  have hw := hWeak ψ hψ hψc hψs
  have huZero : ∀ y, y ∉ Ω → fderiv ℝ ψ y e • u y = 0 := by
    intro y hy
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hy (hψs hs))]
    simp
  have hdZero : ∀ y, y ∉ Ω → ψ y • d y = 0 := by
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hy (hψs hs)), zero_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero huZero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hdZero] at hw
  simp only [hψD, neg_smul, integral_neg, neg_inj] at hw
  change fderiv ℝ (u ⋆[scalarBilinear, μ] K) x e = _
  have hK₁ : ContDiff ℝ 1 K := hK.of_le (by simp)
  rw [(hKc.hasFDerivAt_convolution_right scalarBilinear hu hK₁ x).fderiv,
    convolution_precompR_apply scalarBilinear hu (hKc.fderiv ℝ)
      (hK₁.continuous_fderiv (by simp))]
  exact hw

/-- The distributional derivative commutes with local mollification. -/
theorem fderiv_mollify_eq {Ω : Set G} {K : G → ℝ} {u : G → F} {D : G → G →L[ℝ] F}
    {x : G} {a : ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hKc : HasCompactSupport K)
    (hu : LocallyIntegrable u μ) (hD : LocallyIntegrable D μ)
    (hKa : tsupport K ⊆ Metric.closedBall 0 a) (hball : Metric.closedBall x a ⊆ Ω)
    (hWeak : WeakDerivative μ Ω u D) :
    fderiv ℝ (mollify μ K u) x = mollify μ K D x := by
  ext e
  rw [fderiv_mollify_apply μ hK hKc hu hKa hball (hWeak e)]
  have hInt : Integrable (fun y => K (x - y) • D y) μ :=
    hKc.convolutionExists_right scalarBilinear hD hK.continuous x
  exact (ContinuousLinearMap.integral_apply hInt e).symm

end DropFormation.Manuscript.AppA.Lemma03LocalMollify
