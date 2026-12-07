import DropFormation.Manuscript.AppA.Lemma05NormalShear
import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppA.Lemma03GraphChart

/-!
# Weak first derivatives in a smooth graph shear

The physical tests are the pulled-back test and its product with the graph
slope in the selected direction. That slope is independent of the last
coordinate, so the derivative of the product along that coordinate has a
single term.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace DropFormation.Manuscript.AppA.Lemma05NormalShear

open Lemma03AffineTransport Lemma03GraphChart Lemma03LocalMollify

/-- The continuous graph shear and its inverse on Cartesian space. -/
noncomputable def shearHomeomorph {a : Transverse → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) : Cartesian ≃ₜ Cartesian where
  toFun := shear a
  invFun := unshear a
  left_inv := unshear_shear a
  right_inv := shear_unshear a
  continuous_toFun := (contDiff_shear ha).continuous
  continuous_invFun := (contDiff_unshear ha).continuous

/-- A graph shear preserves Cartesian volume, by the horizontal and vertical split. -/
theorem measurePreserving_shear {a : Transverse → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    MeasurePreserving (shear a) (volume : Measure Cartesian) volume := by
  let B := cartesianSplit (Fin.last 2)
  have hB := measurePreserving_cartesianSplit (Fin.last 2)
  let G := graphShear ha.continuous.measurable
  have hG := graphShear_measurePreserving (volume : Measure Transverse) ha.continuous.measurable
  have hFst (x : Cartesian) : (B x).1 = horizontal x := by
    ext i
    rw [cartesianSplit_fst_apply, horizontal_apply, Fin.succAbove_last]
  have hAxis : B (axis 2) = (0, 1) := by
    apply Prod.ext
    · rw [hFst, horizontal_axis_two]
    · simp [B, axis]
  have hEq : B.symm ∘ G ∘ B = shear a := by
    funext x
    apply B.injective
    change B (B.symm (G (B x))) = B (x + a (horizontal x) • axis 2)
    rw [B.apply_symm_apply, map_add, map_smul, hAxis]
    apply Prod.ext
    · change (B x).1 = (B x).1 + a (horizontal x) • (0 : Transverse)
      simp
    · change a (B x).1 + (B x).2 = (B x).2 + a (horizontal x) * 1
      rw [hFst]
      simp [add_comm]
  rw [← hEq]
  exact (hB.symm B.toHomeomorph.toMeasurableEquiv).comp (hG.comp hB)

private noncomputable def shearDerivative (a : Transverse → ℝ) (x : Cartesian) :
    Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.id ℝ Cartesian +
  ((fderiv ℝ a (horizontal x)).comp horizontal).smulRight (axis 2)

private theorem hasFDerivAt_shear_smooth {a : Transverse → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (x : Cartesian) : HasFDerivAt (shear a) (shearDerivative a x) x :=
  (hasFDerivAt_id x).add (((ha.differentiable (by simp) (horizontal x)).hasFDerivAt.comp
    x horizontal.hasFDerivAt).smul_const (axis 2))

/-- Transport of a weak derivative through a smooth graph shear. -/
theorem weakDerivative_shear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a : Transverse → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) {Ω : Set Cartesian}
    {u : Cartesian → F} {D : Cartesian → Cartesian →L[ℝ] F}
    (hWeak : WeakDerivative volume Ω u D) (hu : MemLp u 2 (volume.restrict Ω))
    (hD : MemLp D 2 (volume.restrict Ω)) :
    WeakDerivative volume (shear a ⁻¹' Ω) (u ∘ shear a)
      (fun x => (D (shear a x)).comp (fderiv ℝ (shear a) x)) := by
  intro e φ hφ hφc hφΩ
  let ψ := φ ∘ unshear a
  let q : Cartesian → ℝ := fun y => fderiv ℝ a (horizontal y) (horizontal e)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_unshear ha)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
    ((ha.fderiv_right (by simp)).clm_apply contDiff_const).comp horizontal.contDiff
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (shearHomeomorph ha).symm
  have hψΩ : tsupport ψ ⊆ Ω := by
    rw [show ψ = φ ∘ (shearHomeomorph ha).symm from rfl,
      tsupport_comp_eq_preimage φ (shearHomeomorph ha).symm]
    intro y hy
    have h := hφΩ hy
    change shear a (unshear a y) ∈ Ω at h
    simpa only [shear_unshear] using h
  have hemb : MeasurableEmbedding (shear a) := (shearHomeomorph ha).toMeasurableEquiv.measurableEmbedding
  have hm := (measurePreserving_shear ha).restrict_preimage_emb hemb Ω
  have hqVertical (y : Cartesian) : fderiv ℝ q y (axis 2) = 0 := by
    have hQ : ContDiff ℝ (⊤ : ℕ∞) (fun b : Transverse => fderiv ℝ a b (horizontal e)) :=
      (ha.fderiv_right (by simp)).clm_apply contDiff_const
    change fderiv ℝ ((fun b : Transverse => fderiv ℝ a b (horizontal e)) ∘ horizontal) y (axis 2) = 0
    rw [fderiv_comp y (hQ.differentiable (by simp) _) horizontal.differentiableAt,
      ContinuousLinearMap.comp_apply, horizontal.fderiv, horizontal_axis_two, map_zero]
  have hTest (x : Cartesian) : fderiv ℝ φ x e = fderiv ℝ ψ (shear a x) e +
      fderiv ℝ (q * ψ) (shear a x) (axis 2) := by
    have hComp : ψ ∘ shear a = φ := funext fun y => by simp [ψ, Function.comp_def]
    have hChain : fderiv ℝ φ x e = fderiv ℝ ψ (shear a x) (e + q x • axis 2) := by
      have hd := (hψ.differentiable (by simp) (shear a x)).hasFDerivAt.comp x
        (hasFDerivAt_shear_smooth ha x)
      rw [hComp] at hd
      exact congrArg (fun Dφ : Cartesian →L[ℝ] ℝ => Dφ e) hd.fderiv
    rw [hChain, fderiv_mul (hq.differentiable (by simp) _) (hψ.differentiable (by simp) _)]
    simp [hqVertical, q, map_add, map_smul]
  have hU := hu.locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hI (v : Cartesian → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvc : HasCompactSupport v)
      (w : Cartesian) : Integrable (fun y => fderiv ℝ v y w • u y) (volume.restrict Ω) :=
    hU.integrable_smul_left_of_hasCompactSupport
      ((hv.continuous_fderiv (by simp)).clm_apply continuous_const) (hvc.fderiv_apply ℝ w)
  have hDI (v : Cartesian → ℝ) (hv : Continuous v) (hvc : HasCompactSupport v) (w : Cartesian) :
      Integrable (fun y => v y • D y w) (volume.restrict Ω) := by
    have hLocD := ((ContinuousLinearMap.apply ℝ F w).comp_memLp' hD).locallyIntegrable (by norm_num)
    exact hLocD.integrable_smul_left_of_hasCompactSupport hv hvc
  have hWeak₀ := hWeak e ψ hψ hψc hψΩ
  have hWeak₁ := hWeak (axis 2) (q * ψ) (hq.mul hψ) hψc.mul_left
    (tsupport_mul_subset_right.trans hψΩ)
  let J : Cartesian → F := fun y => ψ y • D y (e + q y • axis 2)
  calc
    _ = ∫ x in shear a ⁻¹' Ω,
        (fun y => fderiv ℝ ψ y e • u y + fderiv ℝ (q * ψ) y (axis 2) • u y) (shear a x) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change fderiv ℝ φ x e • u (shear a x) = _
        rw [hTest, add_smul]
    _ = ∫ y in Ω, fderiv ℝ ψ y e • u y + fderiv ℝ (q * ψ) y (axis 2) • u y :=
      hm.integral_comp hemb (fun y => fderiv ℝ ψ y e • u y + fderiv ℝ (q * ψ) y (axis 2) • u y)
    _ = -(∫ y in Ω, J y) := by
      rw [integral_add (hI ψ hψ hψc e) (hI (q * ψ) (hq.mul hψ) hψc.mul_left (axis 2)),
        hWeak₀, hWeak₁, ← neg_add, ← integral_add (hDI ψ hψ.continuous hψc e)
          (hDI (q * ψ) (hq.continuous.mul hψ.continuous) hψc.mul_left (axis 2))]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by simp [J, mul_smul, smul_comm (ψ y) (q y), smul_add]
    _ = _ := by
      rw [← hm.integral_comp hemb J]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change J (shear a x) = φ x • D (shear a x) ((fderiv ℝ (shear a) x) e)
        rw [(hasFDerivAt_shear_smooth ha x).fderiv]
        change φ (unshear a (shear a x)) • D (shear a x) (e + q (shear a x) • axis 2) =
          φ x • D (shear a x) (e + q x • axis 2)
        simp [q]

end DropFormation.Manuscript.AppA.Lemma05NormalShear
