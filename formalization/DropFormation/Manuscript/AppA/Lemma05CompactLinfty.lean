import DropFormation.Manuscript.AppA.Lemma05TangentCoefficients
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Continuous cap coefficients as essentially bounded fields

Zero extension sends continuous coefficients on a compact cap into the
essential supremum space of the weak problem. Its operator norm bound
transfers parameter smoothness without changing the coefficients on the cap.
-/

open Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DropFormation.Manuscript.AppA.Lemma05CompactLinfty

open Lemma05NormalShear Lemma05TangentJacobian Lemma05TangentCoefficients

noncomputable section

variable {K : Set Cartesian} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Extend a continuous cap function by zero outside the cap. -/
def extendZero (f : C(K, H)) : Cartesian → H :=
  Function.extend (Subtype.val : K → Cartesian) f 0

omit [NormedSpace ℝ H] in
theorem extendZero_of_mem (f : C(K, H)) {x : Cartesian} (hx : x ∈ K) :
    extendZero f x = f ⟨x, hx⟩ :=
  Subtype.coe_injective.extend_apply f 0 ⟨x, hx⟩

omit [NormedSpace ℝ H] in
theorem extendZero_of_not_mem (f : C(K, H)) {x : Cartesian} (hx : x ∉ K) :
    extendZero f x = 0 :=
  Function.extend_apply' (f := (Subtype.val : K → Cartesian)) f (0 : Cartesian → H) x
    (fun ⟨y, hy⟩ => hx (hy ▸ y.property))

variable [CompactSpace K]

private theorem compactCap : IsCompact K :=
  isCompact_iff_compactSpace.mpr inferInstance

omit [NormedSpace ℝ H] in
private theorem norm_extendZero_le (f : C(K, H)) (x : Cartesian) :
    ‖extendZero f x‖ ≤ ‖f‖ := by
  by_cases hx : x ∈ K
  · rw [extendZero_of_mem f hx]
    exact ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩
  · rw [extendZero_of_not_mem f hx, norm_zero]
    exact norm_nonneg f

omit [NormedSpace ℝ H] in
private theorem memLp_extendZero (Q : Set Cartesian) (f : C(K, H)) :
    MemLp (extendZero f) ⊤ (volume.restrict Q) := by
  have hK : MeasurableSet K := (compactCap (K := K)).isClosed.measurableSet
  have hf : StronglyMeasurable (extendZero f) :=
    (MeasurableEmbedding.subtype_coe hK).stronglyMeasurable_extend
      f.continuous.stronglyMeasurable stronglyMeasurable_const
  exact memLp_top_of_bound hf.aestronglyMeasurable ‖f‖
    (Eventually.of_forall (norm_extendZero_le f))

private def continuousToLinftyLinear (Q : Set Cartesian) :
    C(K, H) →ₗ[ℝ] Lp H ⊤ (volume.restrict Q) where
  toFun f := (memLp_extendZero Q f).toLp (extendZero f)
  map_add' f g := by
    have hf := memLp_extendZero Q f
    have hg := memLp_extendZero Q g
    calc
      _ = (hf.add hg).toLp (extendZero f + extendZero g) :=
        MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by
          by_cases hx : x ∈ K
          · simp only [Pi.add_apply, extendZero_of_mem _ hx, ContinuousMap.add_apply]
          · simp only [Pi.add_apply, extendZero_of_not_mem _ hx, zero_add])
      _ = _ := hf.toLp_add hg
  map_smul' c f := by
    have hf := memLp_extendZero Q f
    calc
      _ = (hf.const_smul c).toLp (c • extendZero f) :=
        MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by
          by_cases hx : x ∈ K
          · simp only [Pi.smul_apply, extendZero_of_mem _ hx, ContinuousMap.smul_apply]
          · simp only [Pi.smul_apply, extendZero_of_not_mem _ hx, smul_zero])
      _ = _ := hf.toLp_const_smul c

private theorem continuousToLinftyLinear_bound (Q : Set Cartesian) (f : C(K, H)) :
    ‖continuousToLinftyLinear Q f‖ ≤ 1 * ‖f‖ := by
  change ‖(memLp_extendZero Q f).toLp (extendZero f)‖ ≤ 1 * ‖f‖
  rw [Lp.norm_toLp, eLpNorm_exponent_top, one_mul]
  calc
    _ ≤ (ENNReal.ofReal ‖f‖).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (norm_extendZero_le f)))
    _ = _ := ENNReal.toReal_ofReal (norm_nonneg f)

private def boundedToLinftyLinear (Q : Set Cartesian) :
    BoundedContinuousFunction K H →ₗ[ℝ] Lp H ⊤ (volume.restrict Q) where
  toFun f := continuousToLinftyLinear Q f.toContinuousMap
  map_add' f g := (continuousToLinftyLinear Q).map_add f.toContinuousMap g.toContinuousMap
  map_smul' c f := (continuousToLinftyLinear Q).map_smul c f.toContinuousMap

private def boundedToLinfty (Q : Set Cartesian) :
    BoundedContinuousFunction K H →L[ℝ] Lp H ⊤ (volume.restrict Q) :=
  (boundedToLinftyLinear Q).mkContinuous 1 fun f =>
    continuousToLinftyLinear_bound Q f.toContinuousMap

/-- The zero extension as a continuous linear map to the essential supremum space on `Q`. -/
def continuousToLinfty (Q : Set Cartesian) : C(K, H) →L[ℝ] Lp H ⊤ (volume.restrict Q) where
  toLinearMap := continuousToLinftyLinear Q
  cont := (boundedToLinfty Q).continuous.comp
    (ContinuousMap.isUniformInducing_equivBoundedOfCompact K H).isInducing.continuous

private theorem isBoundedLinearMap_continuousToLinfty (Q : Set Cartesian) :
    IsBoundedLinearMap ℝ (fun f : C(K, H) => continuousToLinfty Q f) where
  map_add := (continuousToLinfty Q).map_add
  map_smul := (continuousToLinfty Q).map_smul
  bound := ⟨1, zero_lt_one, fun f => by
    change ‖continuousToLinftyLinear Q f‖ ≤ 1 * ‖f‖
    exact continuousToLinftyLinear_bound Q f⟩

theorem continuousToLinfty_apply_norm_le (Q : Set Cartesian) (f : C(K, H)) :
    ‖continuousToLinfty Q f‖ ≤ ‖f‖ := by
  change ‖continuousToLinftyLinear Q f‖ ≤ ‖f‖
  simpa only [one_mul] using continuousToLinftyLinear_bound Q f

theorem continuousToLinfty_ae (Q : Set Cartesian) (f : C(K, H)) :
    (continuousToLinfty Q f : Cartesian → H) =ᵐ[volume.restrict Q] extendZero f :=
  (memLp_extendZero Q f).coeFn_toLp

/-- On the weak domain, the essential-supremum field evaluates to the cap coefficient. -/
theorem continuousToLinfty_ae_of_subset {Q : Set Cartesian} (hQ : Q ⊆ K) (f : C(K, H)) :
    ∀ᵐ x ∂(volume.restrict Q), ∃ hx : x ∈ K, continuousToLinfty Q f x = f ⟨x, hx⟩ := by
  have hK : ∀ᵐ x ∂(volume.restrict Q), x ∈ K :=
    ae_restrict_of_ae_restrict_of_subset hQ
      (ae_restrict_mem (compactCap (K := K)).isClosed.measurableSet)
  filter_upwards [continuousToLinfty_ae Q f, hK] with x hf hx
  exact ⟨hx, hf.trans (extendZero_of_mem f hx)⟩

/-- Restricting a coefficient family to the weak domain preserves its norm differentiability. -/
theorem contDiffAt_continuousToLinfty (Q : Set Cartesian) {c : ℝ → C(K, H)}
    {n : ℕ∞ω} {t₀ : ℝ} (hc : ContDiffAt ℝ n c t₀) :
    ContDiffAt ℝ n (fun t => continuousToLinfty Q (c t)) t₀ :=
  (isBoundedLinearMap_continuousToLinfty (K := K) (H := H) Q).contDiff.contDiffAt.comp t₀ hc

theorem contDiff_continuousToLinfty (Q : Set Cartesian) {c : ℝ → C(K, H)}
    {n : ℕ∞ω} (hc : ContDiff ℝ n c) :
    ContDiff ℝ n (fun t => continuousToLinfty Q (c t)) :=
  (isBoundedLinearMap_continuousToLinfty (K := K) (H := H) Q).contDiff.comp hc

/-- The inverse differential fields used by the charted weak gradient. -/
def cutoffInverseLinfty (Q : Set Cartesian) (i : Fin 3)
    (ℓ : C(K, Cartesian →L[ℝ] ℝ)) (t : ℝ) : Lp (Cartesian →L[ℝ] Cartesian) ⊤ (volume.restrict Q) :=
  continuousToLinfty Q (inverseJacobianOnCap i ℓ t)

/-- The determinant weights used by the charted weak form. -/
def cutoffDeterminantLinfty (Q : Set Cartesian) (i : Fin 3)
    (ℓ : C(K, Cartesian →L[ℝ] ℝ)) (t : ℝ) : Lp ℝ ⊤ (volume.restrict Q) :=
  continuousToLinfty Q (determinantOnCap i ℓ t)

theorem contDiffAt_cutoffInverseLinfty (Q : Set Cartesian) (i : Fin 3)
    (ℓ : C(K, Cartesian →L[ℝ] ℝ)) {t : ℝ} (ht : t ∈ cutoffParameters i ℓ) :
    ContDiffAt ℝ ∞ (cutoffInverseLinfty Q i ℓ) t :=
  contDiffAt_continuousToLinfty Q (contDiffAt_inverseJacobianOnCap i ℓ ht)

theorem contDiff_cutoffDeterminantLinfty (Q : Set Cartesian) (i : Fin 3)
    (ℓ : C(K, Cartesian →L[ℝ] ℝ)) :
    ContDiff ℝ ∞ (cutoffDeterminantLinfty Q i ℓ) :=
  contDiff_continuousToLinfty Q (contDiff_determinantOnCap i ℓ)

/-- The inverse coefficient represents the exact cutoff inverse differential on the weak domain. -/
theorem cutoffInverseLinfty_ae {Q : Set Cartesian} (hQ : Q ⊆ K) (i : Fin 3)
    {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) {t : ℝ}
    (ht : t ∈ cutoffParameters i (cutoffRowOnCap K hζ)) :
    cutoffInverseLinfty Q i (cutoffRowOnCap K hζ) t =ᵐ[volume.restrict Q]
      fun x => cutoffInverseDifferential i t (fderiv ℝ ζ x) := by
  filter_upwards [continuousToLinfty_ae_of_subset hQ
    (inverseJacobianOnCap i (cutoffRowOnCap K hζ) t)] with x hx
  obtain ⟨hxK, hx⟩ := hx
  exact hx.trans (inverseJacobianOnCap_apply i (cutoffRowOnCap K hζ) ht ⟨x, hxK⟩)

/-- The positive volume coefficient represents the absolute Jacobian on the weak domain. -/
theorem cutoffDeterminantLinfty_ae {Q : Set Cartesian} (hQ : Q ⊆ K) (i : Fin 3)
    {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) {t : ℝ}
    (ht : t ∈ cutoffParameters i (cutoffRowOnCap K hζ)) :
    cutoffDeterminantLinfty Q i (cutoffRowOnCap K hζ) t =ᵐ[volume.restrict Q]
      fun x => |(fderiv ℝ (fun y => y + (t * ζ y) • axis i) x).det| := by
  filter_upwards [continuousToLinfty_ae_of_subset hQ
    (determinantOnCap i (cutoffRowOnCap K hζ) t)] with x hx
  obtain ⟨hxK, hx⟩ := hx
  have hDet := determinantOnCap_eq_abs_det i (cutoffRowOnCap K hζ) ht ⟨x, hxK⟩
  rw [jacobianOnCap_eq_fderiv i hζ] at hDet
  exact hx.trans hDet

private theorem isBoundedBilinearMap_continuousMap_mul {A : Type*} [NormedRing A] [NormedSpace ℝ A]
    (hL : ∀ (c : ℝ) (a b : A), (c • a) * b = c • (a * b))
    (hR : ∀ (c : ℝ) (a b : A), a * (c • b) = c • (a * b)) :
    IsBoundedBilinearMap ℝ (fun p : C(K, A) × C(K, A) => p.1 * p.2) where
  add_left := add_mul
  smul_left c x y := by ext z; exact hL c (x z) (y z)
  add_right := mul_add
  smul_right c x y := by ext z; exact hR c (x z) (y z)
  bound := ⟨1, zero_lt_one, fun x y => by rw [one_mul]; exact norm_mul_le x y⟩

theorem contDiff_continuousMap_mul {A : Type*} [NormedRing A] [NormedSpace ℝ A]
    (hL : ∀ (c : ℝ) (a b : A), (c • a) * b = c • (a * b))
    (hR : ∀ (c : ℝ) (a b : A), a * (c • b) = c • (a * b))
    {f g : ℝ → C(K, A)} {n : ℕ∞ω} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun s => f s * g s) :=
  (isBoundedBilinearMap_continuousMap_mul (K := K) hL hR).contDiff.comp (hf.prodMk hg)

/-- A smooth second coordinate change composes with the inverse cutoff differential in sup norm. -/
theorem contDiffAt_composedInverseLinfty (Q : Set Cartesian) (i : Fin 3)
    (ℓ : C(K, Cartesian →L[ℝ] ℝ)) {B : ℝ → C(K, Cartesian →L[ℝ] Cartesian)} {t : ℝ}
    (ht : t ∈ cutoffParameters i ℓ) (hB : ContDiffAt ℝ ∞ B t) :
    ContDiffAt ℝ ∞ (fun s => continuousToLinfty Q (inverseJacobianOnCap i ℓ s * B s)) t :=
  contDiffAt_continuousToLinfty Q
    ((isBoundedBilinearMap_continuousMap_mul (K := K) (A := Cartesian →L[ℝ] Cartesian)
      (fun c a b => by ext v; simp)
      (fun c a b => by ext v; simp)).contDiff.contDiffAt.comp t
      ((contDiffAt_inverseJacobianOnCap i ℓ ht).prodMk hB))

/-- A smooth volume coefficient multiplies the cutoff volume factor in sup norm. -/
theorem contDiffAt_composedDeterminantLinfty (Q : Set Cartesian) (i : Fin 3)
    (ℓ : C(K, Cartesian →L[ℝ] ℝ)) {w : ℝ → C(K, ℝ)} {t : ℝ}
    (hw : ContDiffAt ℝ ∞ w t) :
    ContDiffAt ℝ ∞ (fun s => continuousToLinfty Q (determinantOnCap i ℓ s * w s)) t :=
  contDiffAt_continuousToLinfty Q
    ((isBoundedBilinearMap_continuousMap_mul (K := K) (A := ℝ)
      smul_mul_assoc mul_smul_comm).contDiff.contDiffAt.comp t
      ((contDiff_determinantOnCap i ℓ).contDiffAt.prodMk hw))

end
end DropFormation.Manuscript.AppA.Lemma05CompactLinfty
