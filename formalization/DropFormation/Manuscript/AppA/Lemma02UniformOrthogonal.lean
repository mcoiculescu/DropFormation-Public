import DropFormation.Manuscript.AppA.Lemma02Orthogonal
import Mathlib.Tactic.Linarith

/-!
# Uniform Korn estimate on compact chart families

The fixed-domain orthogonal Korn estimate is stable under a sufficiently small
change of the strain operator. A finite subcover of the compact operator image
gives a uniform estimate. An axial mean can be included as a scalar component
when the normalization varies with the chart.
-/

open Set
open scoped BigOperators

namespace DropFormation.Manuscript.AppA.Lemma02UniformOrthogonal

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_le_of_close (A G : V →L[ℝ] E) {C : ℝ} (hC : 0 < C)
    (hA : ∀ v, ‖v‖ ≤ C * ‖A v‖) (hclose : ‖G - A‖ < C⁻¹ / 2) (v : V) :
    ‖v‖ ≤ (2 * C) * ‖G v‖ := by
  have hdiff : ‖(G - A) v‖ ≤ (C⁻¹ / 2) * ‖v‖ :=
    ((G - A).le_opNorm v).trans (mul_le_mul_of_nonneg_right hclose.le (norm_nonneg v))
  have hsplit : ‖A v‖ ≤ ‖G v‖ + ‖(G - A) v‖ := by
    calc
      ‖A v‖ = ‖G v - (G - A) v‖ := by rw [sub_apply, sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hbound : ‖v‖ ≤ C * (‖G v‖ + (C⁻¹ / 2) * ‖v‖) :=
    (hA v).trans (mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add le_rfl hdiff)) hC.le)
  have hhalf : C * (C⁻¹ / 2) = 1 / 2 := by
    rw [← mul_div_assoc, mul_inv_cancel₀ hC.ne']
  rw [mul_add, ← mul_assoc, hhalf, div_mul_eq_mul_div, one_mul] at hbound
  rw [mul_assoc]
  linarith

variable {W P : Type*} [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace P]

/-- Uniform Korn coercivity for a compact family of chart-dependent strain operators. -/
theorem exists_uniform_norm_le_strain {S : Set P} (hS : IsCompact S)
    (K : P → V →L[ℝ] E) (hK : ContinuousOn K S) (J : V →L[ℝ] W)
    (hcompact : IsCompactOperator J) {C : ℝ} (hC : 0 < C)
    (hKorn : ∀ h ∈ S, ∀ v, ‖v‖ ≤ C * (‖K h v‖ + ‖J v‖))
    (hrigid : ∀ h ∈ S, ∀ v, K h v = 0 → v = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ h ∈ S, ∀ v : V, ‖v‖ ≤ B * ‖K h v‖ := by
  classical
  let T : Set (V →L[ℝ] E) := K '' S
  have hT : IsCompact T := hS.image_of_continuousOn hK
  have hfixed (A : T) : ∃ B : ℝ, 0 < B ∧ ∀ v : V, ‖v‖ ≤ B * ‖(A : V →L[ℝ] E) v‖ := by
    obtain ⟨h, hh, hA⟩ := A.property
    rw [← hA]
    exact Lemma02Orthogonal.exists_norm_le_strain (K h) J hcompact hC (hKorn h hh) (hrigid h hh)
  choose B hBpos hB using hfixed
  let U : T → Set (V →L[ℝ] E) := fun A => Metric.ball A.val ((B A)⁻¹ / 2)
  have hcover : T ⊆ ⋃ A, U A := by
    intro A hA
    refine mem_iUnion.mpr ⟨⟨A, hA⟩, Metric.mem_ball_self ?_⟩
    exact half_pos (inv_pos.mpr (hBpos ⟨A, hA⟩))
  obtain ⟨F, hF⟩ := hT.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  have hterm (A : T) (_ : A ∈ F) : 0 ≤ 2 * B A := mul_nonneg zero_le_two (hBpos A).le
  have hsum : 0 ≤ ∑ A ∈ F, 2 * B A := Finset.sum_nonneg hterm
  refine ⟨1 + ∑ A ∈ F, 2 * B A, by linarith, ?_⟩
  intro h hh v
  obtain ⟨A, hAF, hAU⟩ := mem_iUnion₂.mp (hF (mem_image_of_mem K hh))
  have hclose : ‖K h - A.val‖ < (B A)⁻¹ / 2 := by
    simpa only [U, Metric.mem_ball, dist_eq_norm] using hAU
  have hB_le : 2 * B A ≤ 1 + ∑ A' ∈ F, 2 * B A' := by
    have hle := Finset.single_le_sum hterm hAF
    linarith
  exact (norm_le_of_close A.val (K h) (hBpos A) (hB A) hclose v).trans
    (mul_le_mul_of_nonneg_right hB_le (norm_nonneg _))

/-- The axial mean may vary with the chart. Its scalar component of the operator
vanishes on the mean-zero fields in the conclusion. -/
theorem exists_uniform_norm_le_strain_on_mean_zero {S : Set P} (hS : IsCompact S)
    (D : P → V →L[ℝ] E) (hD : ContinuousOn D S)
    (mean : P → V →L[ℝ] ℝ) (hmean : ContinuousOn mean S)
    (J : V →L[ℝ] W) (hcompact : IsCompactOperator J) {C : ℝ} (hC : 0 < C)
    (hKorn : ∀ h ∈ S, ∀ v, ‖v‖ ≤ C * (‖D h v‖ + ‖J v‖))
    (hrigid : ∀ h ∈ S, ∀ v, D h v = 0 → mean h v = 0 → v = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ h ∈ S, ∀ v : V, mean h v = 0 → ‖v‖ ≤ B * ‖D h v‖ := by
  let K : P → V →L[ℝ] E × ℝ := fun h => (D h).prod (mean h)
  have hK : ContinuousOn K S :=
    (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := V) (F := E) (G := ℝ) ℝ).continuous
      |>.comp_continuousOn (hD.prodMk hmean)
  have hKorn' (h : P) (hh : h ∈ S) (v : V) : ‖v‖ ≤ C * (‖K h v‖ + ‖J v‖) := by
    have hnorm : ‖D h v‖ ≤ ‖K h v‖ := le_max_left _ _
    exact (hKorn h hh v).trans (mul_le_mul_of_nonneg_left (add_le_add hnorm le_rfl) hC.le)
  have hrigid' (h : P) (hh : h ∈ S) (v : V) (hv : K h v = 0) : v = 0 := by
    have hpair : (D h v, mean h v) = (0, 0) := hv
    exact hrigid h hh v (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
  obtain ⟨B, hBpos, hB⟩ := exists_uniform_norm_le_strain hS K hK J hcompact hC hKorn' hrigid'
  refine ⟨B, hBpos, ?_⟩
  intro h hh v hv
  have hnorm : ‖K h v‖ = ‖D h v‖ := by
    change max ‖D h v‖ ‖mean h v‖ = ‖D h v‖
    rw [hv, norm_zero, max_eq_left (norm_nonneg _)]
  simpa only [hnorm] using hB h hh v

end DropFormation.Manuscript.AppA.Lemma02UniformOrthogonal
