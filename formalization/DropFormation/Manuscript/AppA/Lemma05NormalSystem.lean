import DropFormation.Definitions.Geometry
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The normal linear system in Lemma A.5

Taking the scalar product of the momentum equation with the unnormalized
graph normal determines the pressure derivative. Substitution then determines
the second normal velocity derivative. The same formulas preserve local
square-integrability whenever the vertical component of the normal is one.
-/

namespace DropFormation.Manuscript.AppA.Lemma05NormalSystem

open Filter MeasureTheory
open scoped InnerProductSpace

/-- The two normal derivatives are determined by the differentiated divergence and momentum. -/
theorem solve_normal_system {η p s : ℝ} {N A K : Cartesian}
    (hη : η ≠ 0) (hN : N ≠ 0) (hDiv : ⟪N, A⟫_ℝ = s)
    (hMom : (-η * ‖N‖ ^ 2) • A + p • N = K) :
    p = ⟪N, K⟫_ℝ / ‖N‖ ^ 2 + η * s ∧
      A = (η * ‖N‖ ^ 2)⁻¹ • (p • N - K) := by
  have hNorm : 0 < ‖N‖ ^ 2 := pow_pos (norm_pos_iff.mpr hN) 2
  have hDot := congrArg (fun Y : Cartesian => ⟪N, Y⟫_ℝ) hMom
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hDiv] at hDot
  refine ⟨?_, ?_⟩
  · apply (sub_eq_iff_eq_add).mp
    apply (eq_div_iff hNorm.ne').mpr
    linarith only [hDot]
  · have hScale : η * ‖N‖ ^ 2 ≠ 0 := mul_ne_zero hη hNorm.ne'
    have hSmul : (η * ‖N‖ ^ 2) • A = p • N - K := by
      rw [show -η * ‖N‖ ^ 2 = -(η * ‖N‖ ^ 2) by ring, neg_smul] at hMom
      rw [← hMom]
      abel
    rw [← hSmul, smul_smul, inv_mul_cancel₀ hScale, one_smul]

theorem one_le_norm_of_vertical_eq_one {N : Cartesian} (hN : N 2 = 1) : 1 ≤ ‖N‖ := by
  simpa only [hN, norm_one] using (PiLp.norm_apply_le N (2 : Fin 3))

/-- The normal-system recovery preserves square-integrability on the measured patch. -/
theorem memLp_normal_derivatives {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {η : ℝ} {N A K : X → Cartesian} {p s : X → ℝ} (hη : η ≠ 0)
    (hN : AEStronglyMeasurable N μ) (hVertical : ∀ᵐ x ∂μ, N x 2 = 1)
    (hK : MemLp K 2 μ) (hs : MemLp s 2 μ)
    (hDiv : ∀ᵐ x ∂μ, ⟪N x, A x⟫_ℝ = s x)
    (hMom : ∀ᵐ x ∂μ, (-η * ‖N x‖ ^ 2) • A x + p x • N x = K x) :
    MemLp p 2 μ ∧ MemLp A 2 μ := by
  let r (x : X) : ℝ := (‖N x‖ ^ 2)⁻¹
  let B (x : X) : Cartesian := r x • N x
  have hr : AEStronglyMeasurable r μ := (hN.norm.pow 2).inv₀
  have hB : AEStronglyMeasurable B μ := hr.smul hN
  have hNormB : ∀ᵐ x ∂μ, ‖B x‖ ≤ 1 := by
    filter_upwards [hVertical] with x hx
    have hn := one_le_norm_of_vertical_eq_one hx
    have hPos : 0 < ‖N x‖ := zero_lt_one.trans_le hn
    have hr₀ : 0 ≤ r x := inv_nonneg.mpr (sq_nonneg ‖N x‖)
    rw [show B x = r x • N x from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₀]
    change (‖N x‖ ^ 2)⁻¹ * ‖N x‖ ≤ 1
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (pow_pos hPos 2)).mpr (by nlinarith only [hn, mul_nonneg hPos.le (sub_nonneg.mpr hn)])
  have hNormR : ∀ᵐ x ∂μ, ‖r x‖ ≤ 1 := by
    filter_upwards [hVertical] with x hx
    have hn := one_le_norm_of_vertical_eq_one hx
    have hSq : 1 ≤ ‖N x‖ ^ 2 := one_le_pow₀ hn
    have hr₀ : 0 ≤ r x := inv_nonneg.mpr (sq_nonneg ‖N x‖)
    rw [Real.norm_eq_abs, abs_of_nonneg hr₀]
    exact inv_le_one_of_one_le₀ hSq
  have hpRep : p =ᵐ[μ] fun x => ⟪B x, K x⟫_ℝ + η * s x := by
    filter_upwards [hVertical, hDiv, hMom] with x hx hdiv hmom
    have hn := one_le_norm_of_vertical_eq_one hx
    have hSolved := solve_normal_system hη (norm_pos_iff.mp (zero_lt_one.trans_le hn)) hdiv hmom
    simpa only [B, r, real_inner_smul_left, div_eq_inv_mul] using hSolved.1
  have hInner : MemLp (fun x => ⟪B x, K x⟫_ℝ) 2 μ :=
    hK.of_le (hB.inner hK.1) (hNormB.mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hx (norm_nonneg (K x))).trans_eq (one_mul _)))
  have hp : MemLp p 2 μ := by
    have h := hInner.add (hs.const_smul η)
    exact (memLp_congr_ae hpRep).2 h
  have hARep : A =ᵐ[μ] fun x => η⁻¹ • (p x • B x - r x • K x) := by
    filter_upwards [hVertical, hDiv, hMom] with x hx hdiv hmom
    have hn := one_le_norm_of_vertical_eq_one hx
    have hSolved := solve_normal_system hη (norm_pos_iff.mp (zero_lt_one.trans_le hn)) hdiv hmom
    rw [hSolved.2]
    simp only [B, smul_sub, smul_smul, mul_inv_rev]
    rw [show (‖N x‖ ^ 2)⁻¹ * η⁻¹ * p x = η⁻¹ * (p x * r x) by simp only [r]; ring,
      show (‖N x‖ ^ 2)⁻¹ * η⁻¹ = η⁻¹ * r x by simp only [r]; ring]
  have hpB : MemLp (fun x => p x • B x) 2 μ :=
    hp.of_le (hp.1.smul hB) (hNormB.mono fun x hx => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left hx (norm_nonneg (p x))).trans_eq (mul_one _))
  have hrK : MemLp (fun x => r x • K x) 2 μ :=
    hK.of_le (hr.smul hK.1) (hNormR.mono fun x hx => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right hx (norm_nonneg (K x))).trans_eq (one_mul _))
  refine ⟨hp, ?_⟩
  exact (memLp_congr_ae hARep).2 ((hpB.sub hrK).const_smul η⁻¹)

end DropFormation.Manuscript.AppA.Lemma05NormalSystem
