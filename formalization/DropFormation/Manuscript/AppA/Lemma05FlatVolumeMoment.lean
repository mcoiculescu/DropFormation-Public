import DropFormation.Manuscript.AppA.Lemma05FlatVolumeKernel
import Mathlib.Algebra.BigOperators.Fin

/-!
# Mixed moments of whole-space annular kernels in Lemma A.5

Each direction in the spatial monomial corresponds to a derivative of
the Schwartz symbol. Derivatives of a symbol whose support avoids the
origin vanish there, so its inverse Fourier kernel has zero mixed moments.
-/

open MeasureTheory Filter
open scoped BigOperators FourierTransform InnerProductSpace LineDeriv Topology

namespace DropFormation.Manuscript.AppA.Lemma05FlatVolumeMoment

noncomputable section

open Lemma05FlatVolumeKernel

/-- The homogeneous monomial associated with finitely many Cartesian directions. -/
def directionalMonomial {n : ℕ} (v : Fin n → Space) (x : Space) : ℝ :=
  ∏ i, inner ℝ x (v i)

private theorem directionalMonomial_smul {n : ℕ} (v : Fin n → Space)
    (a : ℝ) (x : Space) :
    directionalMonomial v (a • x) = a ^ n * directionalMonomial v x := by
  simp only [directionalMonomial, real_inner_smul_left, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Iteration of the inverse Fourier line derivative identity in arbitrary directions. -/
theorem inverse_iterated_mixed_direction (m : Symbol) {n : ℕ}
    (v : Fin n → Space) (x : Space) :
    (𝓕⁻ (∂^{v} m)) x = (-(2 * (Real.pi : ℂ) * Complex.I)) ^ n •
      (directionalMonomial v x • (𝓕⁻ m) x) := by
  induction n with
  | zero => simp [directionalMonomial]
  | succ n ih =>
    have htemp : (inner ℝ · (v 0)).HasTemperateGrowth := by fun_prop
    have hmonomial : directionalMonomial v x =
        inner ℝ x (v 0) * directionalMonomial (Fin.tail v) x := by
      unfold directionalMonomial
      exact Fin.prod_univ_succ (fun i => inner ℝ x (v i))
    rw [LineDeriv.iteratedLineDerivOp_succ_left, SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp]
    rw [ih (Fin.tail v), hmonomial, pow_succ]
    simp only [Complex.real_smul, Complex.ofReal_mul, smul_eq_mul]
    ring

/-- The mass of an inverse Schwartz kernel is the value of its symbol at zero. -/
private theorem integral_inverse_eq_at_zero (m : Symbol) :
    (∫ x : Space, (𝓕⁻ m) x) = m 0 := by
  have h : (𝓕 (𝓕⁻ m) : Symbol) (0 : Space) = m 0 :=
    congrArg (fun f : Symbol => f 0) (FourierTransform.fourier_fourierInv_eq m)
  rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at h
  simpa only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_smul] using h

/-- Every mixed moment of an inverse annular Schwartz kernel is integrable and vanishes. -/
theorem inverse_kernel_directionalMoment (m : Symbol)
    (hm : (0 : Space) ∉ tsupport (m : Space → ℂ))
    {n : ℕ} (v : Fin n → Space) :
    Integrable (fun x : Space => directionalMonomial v x • (𝓕⁻ m) x) volume ∧
      (∫ x : Space, directionalMonomial v x • (𝓕⁻ m) x) = 0 := by
  let K : Symbol := 𝓕⁻ (∂^{v} m)
  let P : Space → ℂ := fun x => directionalMonomial v x • (𝓕⁻ m) x
  let c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
  have hc : c ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hcn : c ^ n ≠ 0 := pow_ne_zero _ hc
  have hid (x : Space) : K x = c ^ n • P x :=
    inverse_iterated_mixed_direction m v x
  have hderiv : (∂^{v} m : Symbol) (0 : Space) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hm (SchwartzMap.tsupport_iteratedLineDerivOp_subset v m h)
  have hK : (∫ x : Space, K x) = 0 :=
    (integral_inverse_eq_at_zero (∂^{v} m)).trans hderiv
  constructor
  · refine (K.integrable.smul ((c ^ n)⁻¹)).congr ?_
    exact Eventually.of_forall fun x => by
      change (c ^ n)⁻¹ • K x = P x
      rw [hid, smul_smul, inv_mul_cancel₀ hcn, one_smul]
  · have hscaled : c ^ n • (∫ x : Space, P x) = 0 := by
      rw [← integral_smul]
      exact (integral_congr_ae (Eventually.of_forall fun x => (hid x).symm)).trans hK
    exact (smul_eq_zero.mp hscaled).resolve_left hcn

/-- The mixed-moment cancellation in the manuscript's angular Fourier convention. -/
theorem angular_kernel_directionalMoment (m : Symbol)
    (hm : (0 : Space) ∉ tsupport (m : Space → ℂ))
    {n : ℕ} (v : Fin n → Space) :
    Integrable (fun x : Space => directionalMonomial v x • angularInverse m x) volume ∧
      (∫ x : Space, directionalMonomial v x • angularInverse m x) = 0 := by
  let a : ℝ := (2 * Real.pi)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  let P : Space → ℂ := fun x => directionalMonomial v x • (𝓕⁻ m) x
  obtain ⟨hI, hzero⟩ := inverse_kernel_directionalMoment m hm v
  change Integrable P volume at hI
  change (∫ x : Space, P x) = 0 at hzero
  have hinvpow : ((2 * Real.pi) ^ (3 : ℕ))⁻¹ = a ^ (3 : ℕ) := by
    dsimp only [a]
    rw [inv_pow]
  have hid (x : Space) :
      directionalMonomial v x • angularInverse m x =
        (a ^ (3 : ℕ) * (a ^ n)⁻¹) • P (a • x) := by
    rw [angularInverse_eq_scaled_inverse, hinvpow, ← SchwartzMap.fourierInv_coe]
    change directionalMonomial v x • (a ^ (3 : ℕ) • (𝓕⁻ m) (a • x)) =
      (a ^ (3 : ℕ) * (a ^ n)⁻¹) • (directionalMonomial v (a • x) • (𝓕⁻ m) (a • x))
    rw [directionalMonomial_smul, smul_smul, smul_smul]
    congr 1
    rw [mul_assoc (a ^ (3 : ℕ)), ← mul_assoc ((a ^ n)⁻¹),
      inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_mul, mul_comm]
  constructor
  · refine ((hI.comp_smul ha.ne').smul (a ^ (3 : ℕ) * (a ^ n)⁻¹)).congr ?_
    exact Eventually.of_forall fun x => by simpa only [Pi.smul_apply] using (hid x).symm
  · simp_rw [hid]
    rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume P a (hR := ha.le), hzero]
    simp only [smul_zero]

/-- Products of arbitrarily chosen Cartesian coordinates give zero moments. -/
theorem angular_kernel_coordinateMoment (m : Symbol)
    (hm : (0 : Space) ∉ tsupport (m : Space → ℂ))
    {n : ℕ} (i : Fin n → Fin 3) :
    Integrable (fun x : Space => (∏ j, x (i j)) • angularInverse m x) volume ∧
      (∫ x : Space, (∏ j, x (i j)) • angularInverse m x) = 0 := by
  simpa only [directionalMonomial, EuclideanSpace.inner_single_right, one_mul,
    RCLike.conj_to_real] using
      angular_kernel_directionalMoment m hm (fun j => EuclideanSpace.single (i j) (1 : ℝ))

/-- A cutoff vanishing on a neighborhood of zero has all angular Cartesian moments zero. -/
theorem angular_kernel_coordinateMoment_of_eventuallyEq_zero (m : Symbol)
    (hm : (m : Space → ℂ) =ᶠ[𝓝 (0 : Space)] 0)
    {n : ℕ} (i : Fin n → Fin 3) :
    Integrable (fun x : Space => (∏ j, x (i j)) • angularInverse m x) volume ∧
      (∫ x : Space, (∏ j, x (i j)) • angularInverse m x) = 0 :=
  angular_kernel_coordinateMoment m (notMem_tsupport_iff_eventuallyEq.mpr hm) i

end

end DropFormation.Manuscript.AppA.Lemma05FlatVolumeMoment
