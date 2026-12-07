import DropFormation.Manuscript.AppA.Lemma05NormalWeakShear
import DropFormation.Manuscript.AppA.Lemma05NormalWeak
import DropFormation.Manuscript.AppC.Lemma02Stress

/-!
# The smooth graph normal in the distributional recovery system
-/

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma05NormalShear

open Lemma03LocalMollify Lemma05NormalWeak AppC.Lemma02Stress

private theorem smooth_slope {a : Transverse → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (slope a i) :=
  ((ha.fderiv_right (by simp)).clm_apply (contDiff_const (c := horizontal (axis i)))).comp
    horizontal.contDiff

/-- The coefficient field `(-∇a,1)` for the weak normal derivative recovery. -/
noncomputable def graphNormalField {a : Transverse → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) : NormalField where
  coeff := normal a
  smooth := (contDiff_const.sub ((smooth_slope ha 0).smul contDiff_const)).sub
    ((smooth_slope ha 1).smul contDiff_const)
  vertical := fun x => (normal_coordinates a x).2.2

/-- Normal differentiation commutes with the coefficient multipliers because the graph depends on the base. -/
theorem graphNormalField_verticalDerivative {a : Transverse → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (i : Fin 3) (x : Cartesian) :
    fderiv ℝ ((graphNormalField ha).coord i) x (axis 2) = 0 := by
  let g := (graphNormalField ha).coord i
  have hLine : HasDerivAt (fun t : ℝ => x + t • axis 2) (axis 2) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis 2)).const_add x
  have hDiff := ((graphNormalField ha).smooth_coord i).differentiable (by simp) x
  have hd : HasDerivAt (fun t : ℝ => g (x + t • axis 2)) (fderiv ℝ g x (axis 2)) 0 :=
    hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hConst : (fun t : ℝ => g (x + t • axis 2)) = fun _ : ℝ => g x := by
    funext t
    change normal a (x + t • axis 2) i = normal a x i
    simp only [normal, slope_vertical_line]
  rw [hConst] at hd
  simpa only [deriv_const] using hd.deriv.symm

/-- Differentiate the pulled-back divergence identity along the fixed normal coordinate. -/
theorem graphNormalField_differentiate_divergence {a : Transverse → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) {Ω : Opens Cartesian}
    {B : Fin 3 → (𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)} {dLow : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ}
    (hDiv : ∀ φ, ∑ i, B i ((graphNormalField ha).coordTest i φ) = dLow φ) :
    ∀ φ, ∑ i, normalDerivative (B i) ((graphNormalField ha).coordTest i φ) =
      normalDerivative dLow φ := by
  have hComm := ((graphNormalField ha).normalTestDerivative_commutes (Ω := Ω)
    (graphNormalField_verticalDerivative ha)).1
  intro φ
  simpa only [normalDerivative_apply, hComm, Finset.sum_neg_distrib] using
    congrArg Neg.neg (hDiv (normalTestDerivative φ))

private theorem divergenceOf_sheared_derivative {a : Transverse → ℝ} {x : Cartesian}
    (ha : DifferentiableAt ℝ a (horizontal x)) (D : Cartesian →L[ℝ] Cartesian) :
    let B := D.comp (fderiv ℝ (shear a) x)
    divergenceOf D = B (axis 0) 0 + B (axis 1) 1 + ⟪normal a x, B (axis 2)⟫_ℝ := by
  have h := divergence_shear (u := D) ha D.differentiableAt
  unfold coordinateDerivative at h
  simp only [fderiv_comp x D.differentiableAt (differentiableAt_shear ha), D.fderiv] at h
  exact h

/-- The weak graph pullback supplies the first-order divergence identity for the recovery system. -/
theorem weakDerivative_shear_and_divergence {a : Transverse → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Ω : Set Cartesian} {u : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    {d : Cartesian → ℝ} (hWeak : WeakDerivative volume Ω u D) (hu : MemLp u 2 (volume.restrict Ω))
    (hD : MemLp D 2 (volume.restrict Ω))
    (hdiv : ∀ᵐ y ∂(volume.restrict Ω), divergenceOf (D y) = d y) :
    let B (x : Cartesian) := (D (shear a x)).comp (fderiv ℝ (shear a) x)
    WeakDerivative volume (shear a ⁻¹' Ω) (u ∘ shear a) B ∧
      ∀ᵐ x ∂(volume.restrict (shear a ⁻¹' Ω)),
        B x (axis 0) 0 + B x (axis 1) 1 + ⟪normal a x, B x (axis 2)⟫_ℝ = d (shear a x) := by
  refine ⟨weakDerivative_shear ha hWeak hu hD, ?_⟩
  have hEmb : MeasurableEmbedding (shear a) := (shearHomeomorph ha).toMeasurableEquiv.measurableEmbedding
  have hMeasure := (measurePreserving_shear ha).restrict_preimage_emb hEmb Ω
  filter_upwards [hMeasure.quasiMeasurePreserving.ae hdiv] with x hx
  exact (divergenceOf_sheared_derivative (ha.differentiable (by simp) _) (D (shear a x))).symm.trans hx

/-- Change coordinates in the weak stress identity against tests supported in the interior. -/
theorem weakMomentum_shear {a : Transverse → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Ω : Set Cartesian} {S : Cartesian → Cartesian →L[ℝ] Cartesian} {f : Cartesian → Cartesian}
    (hWeak : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω →
      (∫ y in Ω, frobeniusPairing (S y) (fderiv ℝ ψ y)) = ∫ y in Ω, ⟪f y, ψ y⟫_ℝ)
    {φ : Cartesian → Cartesian} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ shear a ⁻¹' Ω) :
    (∫ x in shear a ⁻¹' Ω, frobeniusPairing (S (shear a x))
      ((fderiv ℝ φ x).comp (fderiv ℝ (unshear a) (shear a x)))) =
      ∫ x in shear a ⁻¹' Ω, ⟪f (shear a x), φ x⟫_ℝ := by
  let ψ := φ ∘ unshear a
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_unshear ha)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (shearHomeomorph ha).symm
  have hψΩ : tsupport ψ ⊆ Ω := by
    rw [show ψ = φ ∘ (shearHomeomorph ha).symm from rfl,
      tsupport_comp_eq_preimage φ (shearHomeomorph ha).symm]
    intro y hy
    have h := hφΩ hy
    change shear a (unshear a y) ∈ Ω at h
    simpa only [shear_unshear] using h
  have hEmb : MeasurableEmbedding (shear a) := (shearHomeomorph ha).toMeasurableEquiv.measurableEmbedding
  have hM := (measurePreserving_shear ha).restrict_preimage_emb hEmb Ω
  have hChain (x : Cartesian) : fderiv ℝ ψ (shear a x) =
      (fderiv ℝ φ x).comp (fderiv ℝ (unshear a) (shear a x)) := by
    change fderiv ℝ (φ ∘ unshear a) (shear a x) = _
    rw [fderiv_comp (shear a x) (hφ.differentiable (by simp) _)
      (hasFDerivAt_unshear (ha.differentiable (by simp) _)).differentiableAt, unshear_shear]
  calc
    _ = ∫ x in shear a ⁻¹' Ω, frobeniusPairing (S (shear a x)) (fderiv ℝ ψ (shear a x)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (frobeniusPairing (S (shear a x))) (hChain x).symm
    _ = ∫ y in Ω, frobeniusPairing (S y) (fderiv ℝ ψ y) :=
      hM.integral_comp hEmb (fun y => frobeniusPairing (S y) (fderiv ℝ ψ y))
    _ = ∫ y in Ω, ⟪f y, ψ y⟫_ℝ := hWeak ψ hψ hψc hψΩ
    _ = ∫ x in shear a ⁻¹' Ω, ⟪f (shear a x), ψ (shear a x)⟫_ℝ :=
      (hM.integral_comp hEmb (fun y => ⟪f y, ψ y⟫_ℝ)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp [ψ, Function.comp_def]

end DropFormation.Manuscript.AppA.Lemma05NormalShear
