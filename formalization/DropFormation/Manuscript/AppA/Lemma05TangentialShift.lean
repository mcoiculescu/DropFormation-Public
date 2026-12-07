import DropFormation.Manuscript.AppA.Lemma05NormalShear
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Cutoff translations on a flat cap

A small translation multiplied by a smooth cutoff gives a diffeomorphism.
A horizontal direction fixes the normal coordinate. If the cutoff vanishes
off the chosen patch, the diffeomorphism preserves that patch as a set.
-/

namespace DropFormation.Manuscript.AppA.Lemma05TangentialShift

open Set Lemma05NormalShear
open scoped ContDiff NNReal

noncomputable def cutoffTranslation (ζ : Cartesian → ℝ) (i : Fin 3) (t : ℝ)
    (x : Cartesian) : Cartesian :=
  x + (t * ζ x) • axis i

@[simp] theorem cutoffTranslation_zero (ζ : Cartesian → ℝ) (i : Fin 3) (x : Cartesian) :
    cutoffTranslation ζ i 0 x = x := by
  simp [cutoffTranslation]

theorem cutoffTranslation_of_cutoff_zero {ζ : Cartesian → ℝ} (i : Fin 3) (t : ℝ)
    {x : Cartesian} (hx : ζ x = 0) : cutoffTranslation ζ i t x = x := by
  simp [cutoffTranslation, hx]

theorem cutoffTranslation_of_cutoff_one {ζ : Cartesian → ℝ} (i : Fin 3) (t : ℝ)
    {x : Cartesian} (hx : ζ x = 1) : cutoffTranslation ζ i t x = x + t • axis i := by
  simp [cutoffTranslation, hx]

theorem cutoffTranslation_normal_coordinate {ζ : Cartesian → ℝ} {i : Fin 3} (hi : i ≠ 2)
    (t : ℝ) (x : Cartesian) : cutoffTranslation ζ i t x 2 = x 2 := by
  simp [cutoffTranslation, PiLp.add_apply, PiLp.smul_apply, axis, Ne.symm hi]

theorem contDiff_cutoffTranslation_joint {n : ℕ∞ω} {ζ : Cartesian → ℝ}
    (hζ : ContDiff ℝ n ζ) (i : Fin 3) :
    ContDiff ℝ n (fun z : ℝ × Cartesian => cutoffTranslation ζ i z.1 z.2) :=
  contDiff_snd.add ((contDiff_fst.mul (hζ.comp contDiff_snd)).smul contDiff_const)

theorem contDiff_cutoffTranslation {n : ℕ∞ω} {ζ : Cartesian → ℝ}
    (hζ : ContDiff ℝ n ζ) (i : Fin 3) (t : ℝ) : ContDiff ℝ n (cutoffTranslation ζ i t) :=
  contDiff_id.add ((contDiff_const.mul hζ).smul contDiff_const)

theorem hasFDerivAt_cutoffTranslation {ζ : Cartesian → ℝ} {x : Cartesian}
    (hζ : DifferentiableAt ℝ ζ x) (i : Fin 3) (t : ℝ) :
    HasFDerivAt (cutoffTranslation ζ i t)
      (ContinuousLinearMap.id ℝ Cartesian + (t • fderiv ℝ ζ x).smulRight (axis i)) x :=
  (hasFDerivAt_id x).add ((hζ.hasFDerivAt.const_mul t).smul_const (axis i))

theorem hasDerivAt_cutoffTranslation (ζ : Cartesian → ℝ) (i : Fin 3) (t : ℝ) (x : Cartesian) :
    HasDerivAt (fun τ => cutoffTranslation ζ i τ x) (ζ x • axis i) t := by
  change HasDerivAt (fun τ => x + (τ * ζ x) • axis i) (ζ x • axis i) t
  have h : HasDerivAt (fun τ => (τ * ζ x) • axis i) (ζ x • axis i) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (ζ x)).smul_const (axis i)
  exact h.const_add x

theorem hasDerivAt_pullback_cutoffTranslation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ζ : Cartesian → ℝ} {g : Cartesian → F} {x : Cartesian} (hζ : ζ x = 1)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    HasDerivAt (fun t => g (cutoffTranslation ζ i t x)) (fderiv ℝ g x (axis i)) 0 := by
  have h := hasDerivAt_cutoffTranslation ζ i 0 x
  rw [hζ, one_smul] at h
  exact hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

private theorem norm_axis (i : Fin 3) : ‖axis i‖ = 1 := by
  change ‖(PiLp.single 2 i (1 : ℝ) : Cartesian)‖ = 1
  rw [PiLp.norm_single, norm_one]

private theorem cutoffPerturbation_lipschitz {ζ : Cartesian → ℝ} {K : ℝ≥0}
    (hζ : LipschitzWith K ζ) (i : Fin 3) (t : ℝ) :
    LipschitzWith (‖t‖₊ * K) (fun x => (t * ζ x) • axis i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← sub_smul, ← mul_sub, norm_smul, norm_mul, norm_axis, mul_one]
  change ‖t‖ * ‖ζ x - ζ y‖ ≤ (‖t‖ * (K : ℝ)) * dist x y
  rw [mul_assoc, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hζ.dist_le_mul x y) (norm_nonneg t)

private theorem cutoffTranslation_approximatesLinear {ζ : Cartesian → ℝ} {K : ℝ≥0}
    (hζ : LipschitzWith K ζ) (i : Fin 3) (t : ℝ) :
    ApproximatesLinearOn (cutoffTranslation ζ i t)
      (ContinuousLinearMap.id ℝ Cartesian) univ (‖t‖₊ * K) := by
  apply ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.2
  have h : cutoffTranslation ζ i t - ⇑(ContinuousLinearMap.id ℝ Cartesian) =
      fun x => (t * ζ x) • axis i := by
    funext x
    change x + (t * ζ x) • axis i - x = _
    exact add_sub_cancel_left x _
  rw [h, lipschitzOnWith_univ]
  exact cutoffPerturbation_lipschitz hζ i t

private noncomputable def approximatesIdentityHomeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] {f : E → E} {c : ℝ≥0}
    (h : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ E) univ c) (hc : c < 1) : E ≃ₜ E :=
  ApproximatesLinearOn.toHomeomorph (f' := ContinuousLinearEquiv.refl ℝ E) f h
    (Or.inr (by simpa only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnnorm_id, inv_one] using hc))

private theorem approximatesIdentityHomeomorph_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] {f : E → E} {c : ℝ≥0}
    (h : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ E) univ c) (hc : c < 1) (x : E) :
    approximatesIdentityHomeomorph h hc x = f x := rfl

/-- The global homeomorphism for a parameter smaller than the cutoff Lipschitz scale. -/
noncomputable def cutoffTranslationHomeomorph {ζ : Cartesian → ℝ} {K : ℝ≥0}
    (hζ : LipschitzWith K ζ) (i : Fin 3) {t : ℝ} (ht : ‖t‖₊ * K < 1) :
    Cartesian ≃ₜ Cartesian :=
  approximatesIdentityHomeomorph (cutoffTranslation_approximatesLinear hζ i t) ht

@[simp] theorem cutoffTranslationHomeomorph_apply {ζ : Cartesian → ℝ} {K : ℝ≥0}
    (hζ : LipschitzWith K ζ) (i : Fin 3) {t : ℝ} (ht : ‖t‖₊ * K < 1)
    (x : Cartesian) : cutoffTranslationHomeomorph hζ i ht x = cutoffTranslation ζ i t x :=
  approximatesIdentityHomeomorph_apply (cutoffTranslation_approximatesLinear hζ i t) ht x

private noncomputable def cutoffTranslationDerivativeEquiv {ζ : Cartesian → ℝ} {K : ℝ≥0}
    (hζ : LipschitzWith K ζ) {x : Cartesian} (hDx : DifferentiableAt ℝ ζ x)
    (i : Fin 3) {t : ℝ} (ht : ‖t‖₊ * K < 1) : Cartesian ≃L[ℝ] Cartesian :=
  ContinuousLinearEquiv.ofUnit (Units.add 1 ((t • fderiv ℝ ζ x).smulRight (axis i)) (by
    have hD := ((hDx.hasFDerivAt.const_mul t).smul_const (axis i)).le_of_lipschitz
      (cutoffPerturbation_lipschitz hζ i t)
    have hSmall : ((‖t‖₊ * K : ℝ≥0) : ℝ) < 1 := by exact_mod_cast ht
    simpa [ContinuousLinearMap.one_def] using hD.trans_lt hSmall))

private theorem cutoffTranslationDerivativeEquiv_toCLM {ζ : Cartesian → ℝ} {K : ℝ≥0}
    (hζ : LipschitzWith K ζ) {x : Cartesian} (hDx : DifferentiableAt ℝ ζ x)
    (i : Fin 3) {t : ℝ} (ht : ‖t‖₊ * K < 1) :
    (cutoffTranslationDerivativeEquiv hζ hDx i ht : Cartesian →L[ℝ] Cartesian) =
      ContinuousLinearMap.id ℝ Cartesian + (t • fderiv ℝ ζ x).smulRight (axis i) := rfl

theorem contDiff_cutoffTranslationHomeomorph_symm {n : ℕ∞ω} {ζ : Cartesian → ℝ}
    {K : ℝ≥0} (hζ : LipschitzWith K ζ) (hSmooth : ContDiff ℝ n ζ) (hn : n ≠ 0)
    (i : Fin 3) {t : ℝ} (ht : ‖t‖₊ * K < 1) :
    ContDiff ℝ n ((cutoffTranslationHomeomorph hζ i ht).symm : Cartesian → Cartesian) := by
  have hF : (cutoffTranslationHomeomorph hζ i ht : Cartesian → Cartesian) = cutoffTranslation ζ i t :=
    funext (cutoffTranslationHomeomorph_apply hζ i ht)
  apply (cutoffTranslationHomeomorph hζ i ht).contDiff_symm
    (f₀' := fun x => cutoffTranslationDerivativeEquiv hζ (hSmooth.differentiable hn x) i ht)
  · intro x
    rw [cutoffTranslationDerivativeEquiv_toCLM, hF]
    exact hasFDerivAt_cutoffTranslation (hSmooth.differentiable hn x) i t
  · rw [hF]
    exact contDiff_cutoffTranslation hSmooth i t

theorem cutoffTranslation_preimage_patch {ζ : Cartesian → ℝ} {K : ℝ≥0}
    (hζ : LipschitzWith K ζ) (i : Fin 3) {t : ℝ} (ht : ‖t‖₊ * K < 1)
    {Q : Set Cartesian} (hQ : ∀ x ∉ Q, ζ x = 0) :
    cutoffTranslation ζ i t ⁻¹' Q = Q := by
  let F := cutoffTranslationHomeomorph hζ i ht
  have hF (x : Cartesian) : F x = cutoffTranslation ζ i t x :=
    cutoffTranslationHomeomorph_apply hζ i ht x
  have hFix (x : Cartesian) (hx : x ∉ Q) : F x = x :=
    (hF x).trans (cutoffTranslation_of_cutoff_zero i t (hQ x hx))
  ext x
  change cutoffTranslation ζ i t x ∈ Q ↔ x ∈ Q
  rw [← hF x]
  constructor
  · intro hx
    by_contra hc
    exact hc (hFix x hc ▸ hx)
  · intro hx
    by_contra hc
    have he : F x = x := F.injective (hFix (F x) hc)
    rw [he] at hc
    exact hc hx

/-- A boundary cap is preserved when the cutoff vanishes outside it on the
upper half-space. The lower half-space is preserved by the normal coordinate. -/
theorem cutoffTranslation_preimage_boundaryCap {ζ : Cartesian → ℝ} {K : ℝ≥0}
    (hζ : LipschitzWith K ζ) {i : Fin 3} (hi : i ≠ 2) {t : ℝ} (ht : ‖t‖₊ * K < 1)
    {Q : Set Cartesian} (hQ : ∀ x ∈ Q, 0 < x 2) (hOutside : ∀ x, 0 < x 2 → x ∉ Q → ζ x = 0) :
    cutoffTranslation ζ i t ⁻¹' Q = Q := by
  let F := cutoffTranslationHomeomorph hζ i ht
  have hF (x : Cartesian) : F x = cutoffTranslation ζ i t x :=
    cutoffTranslationHomeomorph_apply hζ i ht x
  have hNormal (x : Cartesian) : F x 2 = x 2 :=
    (congrArg (fun y : Cartesian => y 2) (hF x)).trans (cutoffTranslation_normal_coordinate hi t x)
  have hFix (x : Cartesian) (hPos : 0 < x 2) (hx : x ∉ Q) : F x = x :=
    (hF x).trans (cutoffTranslation_of_cutoff_zero i t (hOutside x hPos hx))
  ext x
  change cutoffTranslation ζ i t x ∈ Q ↔ x ∈ Q
  rw [← hF x]
  constructor
  · intro hx
    by_contra hc
    have hxPos := hQ (F x) hx
    rw [hNormal x] at hxPos
    exact hc (hFix x hxPos hc ▸ hx)
  · intro hx
    by_contra hc
    have hxPos : 0 < F x 2 := by rw [hNormal x]; exact hQ x hx
    have he : F x = x := F.injective (hFix (F x) hxPos hc)
    rw [he] at hc
    exact hc hx

theorem exists_cutoffTranslation_radius {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hc : HasCompactSupport ζ) :
    ∃ K : ℝ≥0, LipschitzWith K ζ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| < ε → ‖t‖₊ * K < 1 := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hζ one_ne_zero
  have hKpos : 0 < (K : ℝ) + 1 := by positivity
  refine ⟨K, hK, ((K : ℝ) + 1)⁻¹, inv_pos.mpr hKpos, ?_⟩
  intro t ht
  have hSmall : |t| * ((K : ℝ) + 1) < 1 :=
    (lt_div_iff₀ hKpos).1 (by simpa only [one_div] using ht)
  have hTK : ‖t‖ * (K : ℝ) < 1 := by
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg t)) hSmall
  exact_mod_cast hTK

end DropFormation.Manuscript.AppA.Lemma05TangentialShift
