import DropFormation.Manuscript.AppE.Lemma01PairFrameLimit
import DropFormation.Manuscript.AppE.Lemma01PairKernelWeakTest

/-!
# Convergence of the frozen term at the two labels

The kernel is applied to the difference of the two symmetric frame
increments. Quadratic cancellation and the polynomial envelope give
dominated convergence at each fixed tension ratio. Affinity is used before
passing to the weak time limit of the actual tension coefficient.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairFrameConvolution

open Filter Set MeasureTheory
open scoped Topology
open Lemma01PairFrameLimit Lemma01PairKernelLimit Lemma01PairKernelSymbol Lemma01PairKernelWeakTest

noncomputable section

/-- The half factor is the one in the symmetric kernel formula. -/
def frameConvolution (θ : ℝ) (D : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ w, angularKernel θ w * D w

private theorem kernel_bound :
    ∃ β > 0, ∃ A ≥ 0, ∀ θ ∈ Icc (0 : ℝ) (3 / 2), ∀ w ≠ 0,
      |angularKernel θ w| ≤ A * |w|⁻¹ ^ (2 : ℕ) * Real.exp (-β * |w|) := by
  obtain ⟨β, hβ, A, hA, h⟩ := angularKernel_decay
  refine ⟨β, hβ, A, hA, fun θ hθ w hw => (h θ hθ w hw).trans_eq ?_⟩
  rw [div_eq_mul_inv, inv_pow]
  ring

theorem angularKernel_integrable_mul {θ M : ℝ} {p : ℕ} {D : ℝ → ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (hM : 0 ≤ M) (hD : Measurable D) (hzero : D 0 = 0)
    (hNear : ∀ w, |w| ≤ 1 → |D w| ≤ M * |w| ^ (2 : ℕ))
    (hFar : ∀ w, 1 ≤ |w| → |D w| ≤ M * (1 + |w| ^ p)) :
    Integrable (fun w => angularKernel θ w * D w) := by
  obtain ⟨β, hβ, A, hA, hK⟩ := kernel_bound
  exact (integrable_symmetricKernelEnvelope (A * M) β p hβ).mono'
    ((measurable_angularKernel θ).mul hD).aestronglyMeasurable
    (Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs] using kernel_mul_symmetricDifference_le hA hM hzero
        (hK θ hθ) hNear hFar w)

/-- The first convergence step fixes a basis kernel, so it requires no
strong convergence of the tension ratio. -/
theorem tendstoUniformlyOn_frameConvolution {X : Type*} {S : Set X}
    {θ M : ℝ} {p : ℕ} {D : ℕ → X → ℝ → ℝ} {d : X → ℝ → ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (hM : 0 ≤ M)
    (hDmeas : ∀ n x, x ∈ S → Measurable (D n x)) (hdmeas : ∀ x ∈ S, Measurable (d x))
    (hDzero : ∀ n x, x ∈ S → D n x 0 = 0) (hdzero : ∀ x ∈ S, d x 0 = 0)
    (hDnear : ∀ n x, x ∈ S → ∀ w, |w| ≤ 1 → |D n x w| ≤ M * |w| ^ (2 : ℕ))
    (hdnear : ∀ x ∈ S, ∀ w, |w| ≤ 1 → |d x w| ≤ M * |w| ^ (2 : ℕ))
    (hDfar : ∀ n x, x ∈ S → ∀ w, 1 ≤ |w| → |D n x w| ≤ M * (1 + |w| ^ p))
    (hdfar : ∀ x ∈ S, ∀ w, 1 ≤ |w| → |d x w| ≤ M * (1 + |w| ^ p))
    (hconv : ∀ w, TendstoUniformlyOn (fun n x => D n x w) (fun x => d x w) atTop S) :
    TendstoUniformlyOn (fun n x => frameConvolution θ (D n x))
      (fun x => frameConvolution θ (d x)) atTop S := by
  obtain ⟨β, hβ, A, hA, hK⟩ := kernel_bound
  have h := tendstoUniformlyOn_symmetricKernelIntegral hA hM hβ
    (measurable_angularKernel θ) (hK θ hθ) hDmeas hdmeas hDzero hdzero
    hDnear hdnear hDfar hdfar hconv
  have hhalf : UniformContinuous (fun u : ℝ => (1 / 2 : ℝ) * u) :=
    Real.uniformContinuous_const_mul (x := 1 / 2)
  exact hhalf.comp_tendstoUniformlyOn h

/-- Affine dependence on the physical tension ratio for the pair of frame
evaluations. The two basis integrals are the only integrability inputs. -/
theorem frameConvolution_affine (θ : ℝ) (D : ℝ → ℝ)
    (h₀ : Integrable (fun w => angularKernel 0 w * D w))
    (h₁ : Integrable (fun w => angularKernel 1 w * D w)) :
    frameConvolution θ D = frameConvolution 0 D + θ * (frameConvolution 1 D - frameConvolution 0 D) := by
  have hPoint (w : ℝ) : angularKernel θ w * D w = angularKernel 0 w * D w +
      θ * (angularKernel 1 w * D w - angularKernel 0 w * D w) := by
    rw [angularKernel_affine θ w]
    ring
  unfold frameConvolution
  have h10 : Integrable (fun w => angularKernel 1 w * D w - angularKernel 0 w * D w) := h₁.sub h₀
  have hθ10 : Integrable (fun w => θ * (angularKernel 1 w * D w - angularKernel 0 w * D w)) :=
    h10.const_mul θ
  rw [integral_congr_ae (Eventually.of_forall hPoint), integral_add h₀ hθ10,
    integral_const_mul, integral_sub h₁ h₀]
  ring

/-- Translating the ordinate of a profile does not change the symmetric
convolution, and the terminal jet scale factors out of it. -/
theorem frozenConvolution_center_div (θ r x : ℝ) (f : ℝ → ℂ) (a b : ℂ) :
    frozenConvolution θ r (fun y => (f y - a) / b) x = frozenConvolution θ r f x / b := by
  unfold frozenConvolution
  simp only [div_eq_mul_inv]
  rw [← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  simp only [symmetricIncrement, div_eq_mul_inv]
  ring

/-- The real frame formula agrees with the complex symmetric distribution
formula at each evaluation point. -/
theorem frameConvolution_eq_frozenConvolution (θ r x : ℝ) (f : ℝ → ℝ) :
    (frameConvolution θ (fun w => frameSymmetricDifference f x (r * w)) : ℂ) =
      frozenConvolution θ r (fun y => (f y : ℂ)) x := by
  unfold frameConvolution frozenConvolution
  rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  simp only [frameSymmetricDifference, symmetricIncrement]
  push_cast
  ring

/-- The two evaluation points in Lemma D.2 give one integral of their
frame difference. -/
theorem frameConvolution_pair_eq_difference {θ r x τ : ℝ} {f : ℝ → ℝ}
    (hI₀ : Integrable (fun w => angularKernel θ w * frameSymmetricDifference f x (r * w)))
    (hI₁ : Integrable (fun w => angularKernel θ w * frameSymmetricDifference f τ (r * w))) :
    (frameConvolution θ (fun w =>
      frameSymmetricDifference f x (r * w) - frameSymmetricDifference f τ (r * w)) : ℂ) =
      frozenConvolution θ r (fun y => (f y : ℂ)) x - frozenConvolution θ r (fun y => (f y : ℂ)) τ := by
  rw [← frameConvolution_eq_frozenConvolution θ r x f, ← frameConvolution_eq_frozenConvolution θ r τ f]
  rw [← Complex.ofReal_sub]
  refine congrArg Complex.ofReal ?_
  simp only [frameConvolution, mul_sub, integral_sub hI₀ hI₁]

/-- At the limiting spatial scale the two centers give one convolution
applied to the label increment, with the manuscript's real-to-complex cast. -/
theorem frameConvolution_eq_frozenConvolution_increment (θ r x d : ℝ) (f : ℝ → ℝ) :
    (frameConvolution θ (fun w =>
      frameSymmetricDifference f x (r * w) - frameSymmetricDifference f (x + d) (r * w)) : ℂ) =
      frozenConvolution θ r (fun y => (f y - f (y + d) : ℝ)) x := by
  unfold frameConvolution frozenConvolution
  rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  have hPlus : x + r * w + d = x + d + r * w := by ring
  have hMinus : x - r * w + d = x + d - r * w := by ring
  simp only [frameSymmetricDifference, symmetricIncrement, hPlus, hMinus]
  push_cast
  ring

end

end DropFormation.Manuscript.AppE.Lemma01PairFrameConvolution
