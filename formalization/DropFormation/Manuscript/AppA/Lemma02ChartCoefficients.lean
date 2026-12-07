import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Pointwise coefficient operators on the reference L² spaces

A uniform bound on a matrix coefficient is an operator bound for its
pointwise action on L². The same estimate for differences gives continuity
of the strain and axial integral under uniform coefficient convergence.
-/

open ContinuousLinearMap Filter MeasureTheory
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma02ChartCoefficients

noncomputable section

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem norm_le_of_ae {B : ℝ} (hB : 0 ≤ B) {f : Lp F 2 μ} {g : Lp E 2 μ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ B * ‖g x‖) : ‖f‖ ≤ B * ‖g‖ := by
  have hLp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul h 2
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hB, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hLp

private theorem memLp_coefficient (T : X → E →L[ℝ] F) (hT : AEStronglyMeasurable T μ)
    {B : ℝ} (hbound : ∀ᵐ x ∂μ, ‖T x‖ ≤ B) (f : Lp E 2 μ) :
    MemLp (fun x => T x (f x)) 2 μ := by
  have he : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hMeas := he.comp_aestronglyMeasurable (hT.prodMk (Lp.aestronglyMeasurable f))
  apply (Lp.memLp f).of_le_mul hMeas
  exact hbound.mono fun x hx => ((T x).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- The L² operator obtained by applying a bounded measurable coefficient. -/
def coefficientLp (T : X → E →L[ℝ] F) (hT : AEStronglyMeasurable T μ)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ᵐ x ∂μ, ‖T x‖ ≤ B) : Lp E 2 μ →L[ℝ] Lp F 2 μ := by
  let Q := fun f => (memLp_coefficient T hT hbound f).toLp (fun x => T x (f x))
  have hQ (f : Lp E 2 μ) : Q f =ᵐ[μ] fun x => T x (f x) :=
    (memLp_coefficient T hT hbound f).coeFn_toLp
  let L : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ := {
    toFun := Q
    map_add' := fun f g => by
      apply Lp.ext
      filter_upwards [hQ (f + g), hQ f, hQ g, Lp.coeFn_add f g, Lp.coeFn_add (Q f) (Q g)] with x h₁ h₂ h₃ h₄ h₅
      simp only [Pi.add_apply] at h₄ h₅
      rw [h₁, h₄, map_add, h₅, h₂, h₃]
    map_smul' := fun c f => by
      change Q (c • f) = c • Q f
      apply Lp.ext
      filter_upwards [hQ (c • f), hQ f, Lp.coeFn_smul c f, Lp.coeFn_smul c (Q f)] with x h₁ h₂ h₃ h₄
      simp only [Pi.smul_apply] at h₃ h₄
      rw [h₁, h₃, map_smul, h₄, h₂] }
  refine L.mkContinuous B fun f => norm_le_of_ae hB ?_
  filter_upwards [hQ f, hbound] with x h₁ h₂
  change ‖Q f x‖ ≤ B * ‖f x‖
  rw [h₁]
  exact ((T x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

theorem coeFn_coefficientLp (T : X → E →L[ℝ] F) (hT : AEStronglyMeasurable T μ)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ᵐ x ∂μ, ‖T x‖ ≤ B) (f : Lp E 2 μ) :
    coefficientLp T hT hB hbound f =ᵐ[μ] fun x => T x (f x) :=
  (memLp_coefficient T hT hbound f).coeFn_toLp

theorem norm_coefficientLp_apply_le (T : X → E →L[ℝ] F) (hT : AEStronglyMeasurable T μ)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ᵐ x ∂μ, ‖T x‖ ≤ B) (f : Lp E 2 μ) :
    ‖coefficientLp T hT hB hbound f‖ ≤ B * ‖f‖ := by
  apply norm_le_of_ae hB
  filter_upwards [coeFn_coefficientLp T hT hB hbound f, hbound] with x h₁ h₂
  rw [h₁]
  exact ((T x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

theorem norm_coefficientLp_sub_le (T S : X → E →L[ℝ] F)
    (hT : AEStronglyMeasurable T μ) (hS : AEStronglyMeasurable S μ)
    {B C d : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hTb : ∀ᵐ x ∂μ, ‖T x‖ ≤ B) (hSb : ∀ᵐ x ∂μ, ‖S x‖ ≤ C)
    (hclose : ∀ᵐ x ∂μ, ‖T x - S x‖ ≤ d) :
    ‖coefficientLp T hT hB hTb - coefficientLp S hS hC hSb‖ ≤ d := by
  apply opNorm_le_bound _ hd
  intro f
  rw [sub_apply]
  apply norm_le_of_ae hd
  let Q := coefficientLp T hT hB hTb f
  let P := coefficientLp S hS hC hSb f
  filter_upwards [Lp.coeFn_sub Q P, coeFn_coefficientLp T hT hB hTb f,
    coeFn_coefficientLp S hS hC hSb f, hclose] with x h₁ h₂ h₃ h₄
  change ‖(Q - P : Lp F 2 μ) x‖ ≤ d * ‖f x‖
  rw [h₁, Pi.sub_apply, h₂, h₃, ← sub_apply]
  exact ((T x - S x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _))

/-- Uniform convergence of the coefficients on the domain gives convergence
in operator norm on L². -/
theorem continuousOn_coefficientLp {P : Type*} [TopologicalSpace P] {S : Set P}
    (T : P → X → E →L[ℝ] F) (hT : ∀ p, AEStronglyMeasurable (T p) μ)
    {B : P → ℝ} (hB : ∀ p, 0 ≤ B p) (hBound : ∀ p, ∀ᵐ x ∂μ, ‖T p x‖ ≤ B p)
    (hContinuous : ∀ p ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝[S] p,
      ∀ᵐ x ∂μ, ‖T q x - T p x‖ ≤ ε) :
    ContinuousOn (fun p => coefficientLp (T p) (hT p) (hB p) (hBound p)) S := by
  intro p hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hContinuous p hp (ε / 2) (half_pos hε)] with q hq
  rw [dist_eq_norm]
  exact (norm_coefficientLp_sub_le (T q) (T p) (hT q) (hT p) (hB q) (hB p)
    (half_pos hε).le (hBound q) (hBound p) hq).trans_lt (half_lt_self hε)

end

end DropFormation.Manuscript.AppA.Lemma02ChartCoefficients
