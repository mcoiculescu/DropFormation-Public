import DropFormation.Manuscript.AppA.Lemma03WeakCutoff
import DropFormation.Manuscript.AppA.Lemma05ShiftedWeakForm
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Module

/-!
# Physical cutoff identities for Lemma A.5

The localized velocity and pressure have total stress equal to the original
stress multiplied by the cutoff. The weak momentum equation then gives the
force commutator and the boundary traction on the same wall measure.
-/

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma05CapCutoff

open ContinuousLinearMap AppC.Lemma02Stress
open Lemma03LocalMollify Lemma03WeakCutoff Lemma03PhysicalGradient

noncomputable section

abbrev StressTensor := Cartesian →L[ℝ] Cartesian

/-- The added flux that cancels the stress from the derivative of the cutoff. -/
def cutoffFlux (η : ℝ) (χ : Cartesian → ℝ) (u : Cartesian → Cartesian)
    (Φ : Cartesian → StressTensor) (x : Cartesian) : StressTensor :=
  χ x • Φ x - (2 * η) • strain ((fderiv ℝ χ x).smulRight (u x))

/-- The localized body force in the weak momentum equation. -/
def cutoffForce (χ : Cartesian → ℝ) (S : Cartesian → StressTensor)
    (f : Cartesian → Cartesian) (x : Cartesian) : Cartesian :=
  χ x • f x - S x (gradient χ x)

/-- The prescribed divergence of the localized velocity. -/
def cutoffDivergence (χ : Cartesian → ℝ) (u : Cartesian → Cartesian)
    (d : Cartesian → ℝ) (x : Cartesian) : ℝ :=
  χ x * d x + ⟪u x, gradient χ x⟫_ℝ

private theorem strain_smul_add (c : ℝ) (A B : StressTensor) :
    strain (c • A + B) = c • strain A + strain B := by
  have hs : (c • A).adjoint = c • A.adjoint :=
    map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℝ)) c A
  unfold strain
  rw [map_add, hs]
  module

/-- The total localized Cauchy stress is exactly the original stress multiplied by the cutoff. -/
theorem stress_cutoff (η : ℝ) (χ p : Cartesian → ℝ) (u : Cartesian → Cartesian)
    (D Φ : Cartesian → StressTensor) (x : Cartesian) :
    stress η (χ x * p x) (cutoffDerivative χ u D x) + cutoffFlux η χ u Φ x =
      χ x • (stress η (p x) (D x) + Φ x) := by
  unfold stress cutoffDerivative cutoffFlux
  rw [strain_smul_add]
  module

private theorem coordinateExpansion (v : Cartesian) :
    (∑ i : Fin 3, v i • EuclideanSpace.single i 1) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v

private theorem divergence_smulRight (ℓ : Cartesian →L[ℝ] ℝ) (v : Cartesian) :
    divergenceOf (ℓ.smulRight v) = ℓ v := by
  calc
    _ = ∑ i : Fin 3, v i * ℓ (EuclideanSpace.single i 1) := by
      simp only [divergenceOf, smulRight_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
    _ = ℓ (∑ i : Fin 3, v i • EuclideanSpace.single i 1) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := congrArg ℓ (coordinateExpansion v)

theorem divergence_cutoffDerivative (χ : Cartesian → ℝ) (u : Cartesian → Cartesian)
    (D : Cartesian → StressTensor) (x : Cartesian) :
    divergenceOf (cutoffDerivative χ u D x) =
      χ x * divergenceOf (D x) + ⟪u x, gradient χ x⟫_ℝ := by
  have hAdd (A B : StressTensor) : divergenceOf (A + B) = divergenceOf A + divergenceOf B := by
    simp only [divergenceOf, add_apply, PiLp.add_apply, Finset.sum_add_distrib]
  have hSmul (c : ℝ) (A : StressTensor) : divergenceOf (c • A) = c * divergenceOf A := by
    simp only [divergenceOf, smul_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.mul_sum]
  rw [cutoffDerivative, hAdd, hSmul, divergence_smulRight, ← inner_gradient_left, real_inner_comm]

/-- The weak product rule and a.e. divergence identity for the localized velocity. -/
theorem weakDerivative_cutoff_divergence {Ω : Set Cartesian} {χ d : Cartesian → ℝ}
    {u : Cartesian → Cartesian} {D : Cartesian → StressTensor}
    (hχ : ContDiff ℝ ∞ χ) (hWeak : WeakDerivative volume Ω u D)
    (hu : MemLp u 2 (volume.restrict Ω)) (hD : MemLp D 2 (volume.restrict Ω))
    (hdiv : ∀ᵐ x ∂(volume.restrict Ω), divergenceOf (D x) = d x) :
    WeakDerivative volume Ω (fun x => χ x • u x) (cutoffDerivative χ u D) ∧
      ∀ᵐ x ∂(volume.restrict Ω), divergenceOf (cutoffDerivative χ u D x) =
        cutoffDivergence χ u d x := by
  refine ⟨weakDerivative_smul hχ hWeak hu hD, ?_⟩
  filter_upwards [hdiv] with x hx
  rw [divergence_cutoffDerivative, hx, cutoffDivergence]

private theorem frobenius_add_right (S A B : StressTensor) :
    frobeniusPairing S (A + B) = frobeniusPairing S A + frobeniusPairing S B := by
  simp only [frobeniusPairing, add_apply, inner_add_right, Finset.sum_add_distrib]

private theorem frobenius_move_smul (c : ℝ) (S A : StressTensor) :
    frobeniusPairing S (c • A) = frobeniusPairing (c • S) A := by
  simp only [frobeniusPairing, smul_apply, real_inner_smul_right,
    real_inner_smul_left]

private theorem frobenius_cutoffRankOne (S : StressTensor) (χ : Cartesian → ℝ)
    (x v : Cartesian) :
    frobeniusPairing S ((fderiv ℝ χ x).smulRight v) = ⟪S (gradient χ x), v⟫_ℝ := by
  let e (i : Fin 3) : Cartesian := EuclideanSpace.single i 1
  have hCoord (i : Fin 3) : fderiv ℝ χ x (e i) = gradient χ x i := by
    rw [← inner_gradient_left]
    simpa only [e, EuclideanSpace.basisFun_apply] using
      EuclideanSpace.inner_basisFun_real (Fin 3) (gradient χ x) i
  change (∑ i : Fin 3, ⟪S (e i), (fderiv ℝ χ x (e i)) • v⟫_ℝ) = _
  calc
    _ = ⟪S (∑ i : Fin 3, gradient χ x i • e i), v⟫_ℝ := by
      simp only [hCoord, real_inner_smul_right, map_sum, map_smul, sum_inner, real_inner_smul_left]
    _ = _ := by rw [show (∑ i : Fin 3, gradient χ x i • e i) = gradient χ x from
      coordinateExpansion (gradient χ x)]

private theorem integrable_frobenius {μ : Measure Cartesian} {S E : Cartesian → StressTensor}
    (hS : MemLp S 2 μ) (hE : MemLp E 2 μ) :
    Integrable (fun x => frobeniusPairing (S x) (E x)) μ := by
  have h := (innerSL ℝ).memLp_of_bilin 1
    (cartesianFrobenius.toContinuousLinearMap.comp_memLp' hS)
    (cartesianFrobenius.toContinuousLinearMap.comp_memLp' hE)
  exact (memLp_one_iff_integrable.mp h).congr (Eventually.of_forall fun x =>
    Lemma05ShiftedWeakForm.frobeniusInner_eq_pairing (S x) (E x))

private theorem integrable_vectorInner {μ : Measure Cartesian} {f v : Cartesian → Cartesian}
    (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => ⟪f x, v x⟫_ℝ) μ :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hv)

/-- Weak traction momentum tested by smooth compactly supported fields in the patch. -/
def WeakTractionMomentum (Ω V : Set Cartesian) (wall : Measure Cartesian)
    (S : Cartesian → StressTensor) (f b : Cartesian → Cartesian) : Prop :=
  ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
    (∫ x in Ω, frobeniusPairing (S x) (fderiv ℝ ψ x)) =
      (∫ x in Ω, ⟪f x, ψ x⟫_ℝ) + ∫ x, ⟪b x, ψ x⟫_ℝ ∂wall

private theorem weakTractionMomentum_cutoff_algebra {ν wall : Measure Cartesian}
    (A B F T L1 L2 L3 L4 : Cartesian → ℝ)
    (hA : Integrable A ν) (hB : Integrable B ν) (hF : Integrable F ν)
    (h1 : L1 = A + B) (h2 : L2 = F) (h3 : L3 = T) (h4 : L4 = F - B)
    (h : (∫ x, L1 x ∂ν) = (∫ x, L2 x ∂ν) + ∫ x, L3 x ∂wall) :
    (∫ x, A x ∂ν) = (∫ x, L4 x ∂ν) + ∫ x, T x ∂wall := by
  rw [h1, h2, h3] at h
  simp only [Pi.add_apply] at h
  rw [integral_add hA hB] at h
  rw [h4]
  simp only [Pi.sub_apply]
  rw [integral_sub hF hB]
  linarith only [h]

private theorem hasCompactSupport_smulRight_of_hasCompactSupport
    (χ : Cartesian → ℝ) {ψ : Cartesian → Cartesian} (hψc : HasCompactSupport ψ) :
    HasCompactSupport (fun x => (fderiv ℝ χ x).smulRight (ψ x)) :=
  hψc.mono fun x hx => by
    by_contra h0
    apply hx
    simp only [Function.mem_support, ne_eq, not_not] at h0 ⊢
    ext i
    simp [h0]

private theorem hasCompactSupport_smul_fderiv_of_hasCompactSupport
    (χ : Cartesian → ℝ) {ψ : Cartesian → Cartesian} (hψc : HasCompactSupport ψ) :
    HasCompactSupport (fun x => χ x • fderiv ℝ ψ x) :=
  hψc.isCompact.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => by
      by_contra h0
      apply hx
      change χ x • fderiv ℝ ψ x = 0
      rw [fderiv_of_notMem_tsupport ℝ h0]
      ext v
      simp) (isClosed_tsupport ψ))

private theorem memLp_stress_of_continuous {Ω : Set Cartesian} {E : Cartesian → StressTensor}
    (hE : Continuous E) (hEc : HasCompactSupport E) :
    MemLp E 2 (volume.restrict Ω) := by
  have hFrob : MemLp (fun x => cartesianFrobenius (E x)) 2 (volume.restrict Ω) :=
    (cartesianFrobenius.continuous.comp hE).memLp_of_hasCompactSupport
      (hEc.comp_left (map_zero _))
  exact MemLp.ae_eq
    (Eventually.of_forall fun x => cartesianFrobenius.symm_apply_apply (E x))
    (cartesianFrobenius.symm.toContinuousLinearMap.comp_memLp' hFrob)

private theorem integrable_cutoff_A {Ω : Set Cartesian} {χ : Cartesian → ℝ}
    {S : Cartesian → StressTensor} {ψ : Cartesian → Cartesian}
    (hχ : ContDiff ℝ ∞ χ) (hS : MemLp S 2 (volume.restrict Ω))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => frobeniusPairing (χ x • S x) (fderiv ℝ ψ x)) (volume.restrict Ω) := by
  have hT : MemLp (fun x => χ x • fderiv ℝ ψ x) 2 (volume.restrict Ω) :=
    memLp_stress_of_continuous (hχ.smul (hψ.fderiv_right (by simp))).continuous
      (hasCompactSupport_smul_fderiv_of_hasCompactSupport χ hψc)
  exact (integrable_frobenius hS hT).congr
    (Eventually.of_forall fun x => frobenius_move_smul (χ x) (S x) (fderiv ℝ ψ x))

private theorem integrable_cutoff_B {Ω : Set Cartesian} {χ : Cartesian → ℝ}
    {S : Cartesian → StressTensor} {ψ : Cartesian → Cartesian}
    (hχ : ContDiff ℝ ∞ χ) (hS : MemLp S 2 (volume.restrict Ω))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => ⟪S x (gradient χ x), ψ x⟫_ℝ) (volume.restrict Ω) := by
  have hCross : MemLp (fun x => (fderiv ℝ χ x).smulRight (ψ x)) 2 (volume.restrict Ω) :=
    memLp_stress_of_continuous ((hχ.fderiv_right (by simp)).smulRight hψ).continuous
      (hasCompactSupport_smulRight_of_hasCompactSupport χ hψc)
  exact (integrable_frobenius hS hCross).congr
    (Eventually.of_forall fun x => frobenius_cutoffRankOne (S x) χ x (ψ x))

private theorem integrable_cutoff_F {Ω : Set Cartesian} {χ : Cartesian → ℝ}
    {f ψ : Cartesian → Cartesian}
    (hχ : ContDiff ℝ ∞ χ) (hf : MemLp f 2 (volume.restrict Ω))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => ⟪χ x • f x, ψ x⟫_ℝ) (volume.restrict Ω) := by
  have hψχ : MemLp (fun x => χ x • ψ x) 2 (volume.restrict Ω) :=
    (hχ.continuous.smul hψ.continuous).memLp_of_hasCompactSupport hψc.smul_left
  exact (integrable_vectorInner hf hψχ).congr
    (Eventually.of_forall fun x => by simp only [real_inner_smul_left, real_inner_smul_right])

private theorem integral_cutoff_left {Ω : Set Cartesian} {χ : Cartesian → ℝ}
    {S : Cartesian → StressTensor} {ψ : Cartesian → Cartesian}
    (hχ : ContDiff ℝ ∞ χ) (hS : MemLp S 2 (volume.restrict Ω))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (∫ x in Ω, frobeniusPairing (S x) (fderiv ℝ (fun y => χ y • ψ y) x)) =
      (∫ x in Ω, frobeniusPairing (χ x • S x) (fderiv ℝ ψ x)) +
        ∫ x in Ω, ⟪S x (gradient χ x), ψ x⟫_ℝ := by
  have hA := integrable_cutoff_A hχ hS hψ hψc
  have hB := integrable_cutoff_B hχ hS hψ hψc
  have hPoint (x : Cartesian) :
      frobeniusPairing (S x) (fderiv ℝ (fun y => χ y • ψ y) x) =
        frobeniusPairing (χ x • S x) (fderiv ℝ ψ x) + ⟪S x (gradient χ x), ψ x⟫_ℝ := by
    have hProd := fderiv_fun_smul (hχ.differentiable (by simp) x) (hψ.differentiable (by simp) x)
    simp only [hProd, frobenius_add_right, frobenius_move_smul, frobenius_cutoffRankOne]
  rw [integral_congr_ae (Eventually.of_forall hPoint), integral_add hA hB]

private theorem integral_cutoff_newForce {Ω : Set Cartesian} {χ : Cartesian → ℝ}
    {S : Cartesian → StressTensor} {f ψ : Cartesian → Cartesian}
    (hχ : ContDiff ℝ ∞ χ) (hS : MemLp S 2 (volume.restrict Ω))
    (hf : MemLp f 2 (volume.restrict Ω)) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (∫ x in Ω, ⟪cutoffForce χ S f x, ψ x⟫_ℝ) =
      (∫ x in Ω, ⟪χ x • f x, ψ x⟫_ℝ) - ∫ x in Ω, ⟪S x (gradient χ x), ψ x⟫_ℝ := by
  have hF := integrable_cutoff_F hχ hf hψ hψc
  have hB := integrable_cutoff_B hχ hS hψ hψc
  have hPoint (x : Cartesian) :
      ⟪cutoffForce χ S f x, ψ x⟫_ℝ = ⟪χ x • f x, ψ x⟫_ℝ - ⟪S x (gradient χ x), ψ x⟫_ℝ := by
    simp only [cutoffForce, inner_sub_left]
  rw [integral_congr_ae (Eventually.of_forall hPoint), integral_sub hF hB]

private theorem contDiff_smul_cartesian {χ : Cartesian → ℝ} {ψ : Cartesian → Cartesian}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun x => χ x • ψ x) :=
  hχ.smul hψ

private theorem cutoff_calc_step {Ω : Set Cartesian} {wall : Measure Cartesian}
    {χ : Cartesian → ℝ} {S : Cartesian → StressTensor} {f b ψ : Cartesian → Cartesian}
    (hχ : ContDiff ℝ ∞ χ) (hS : MemLp S 2 (volume.restrict Ω))
    (hf : MemLp f 2 (volume.restrict Ω)) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (h : (∫ x in Ω, frobeniusPairing (S x) (fderiv ℝ (fun x => χ x • ψ x) x)) =
      (∫ x in Ω, ⟪f x, χ x • ψ x⟫_ℝ) + ∫ x, ⟪b x, χ x • ψ x⟫_ℝ ∂wall) :
    (∫ x in Ω, frobeniusPairing (χ x • S x) (fderiv ℝ ψ x)) =
      (∫ x in Ω, ⟪cutoffForce χ S f x, ψ x⟫_ℝ) + ∫ x, ⟪χ x • b x, ψ x⟫_ℝ ∂wall := by
  have hL := integral_cutoff_left hχ hS hψ hψc
  have hR := integral_cutoff_newForce hχ hS hf hψ hψc
  have hForce : (∫ x in Ω, ⟪f x, χ x • ψ x⟫_ℝ) = ∫ x in Ω, ⟪χ x • f x, ψ x⟫_ℝ :=
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [real_inner_smul_left, real_inner_smul_right])
  have hTrac : (∫ x, ⟪b x, χ x • ψ x⟫_ℝ ∂wall) = ∫ x, ⟪χ x • b x, ψ x⟫_ℝ ∂wall :=
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [real_inner_smul_left, real_inner_smul_right])
  calc
    (∫ x in Ω, frobeniusPairing (χ x • S x) (fderiv ℝ ψ x))
        = (∫ x in Ω, frobeniusPairing (S x) (fderiv ℝ (fun y => χ y • ψ y) x)) -
            ∫ x in Ω, ⟪S x (gradient χ x), ψ x⟫_ℝ := eq_sub_of_add_eq hL.symm
    _ = ((∫ x in Ω, ⟪χ x • f x, ψ x⟫_ℝ) + ∫ x, ⟪χ x • b x, ψ x⟫_ℝ ∂wall) -
            ∫ x in Ω, ⟪S x (gradient χ x), ψ x⟫_ℝ := by rw [h, hForce, hTrac]
    _ = ((∫ x in Ω, ⟪χ x • f x, ψ x⟫_ℝ) - ∫ x in Ω, ⟪S x (gradient χ x), ψ x⟫_ℝ) +
            ∫ x, ⟪χ x • b x, ψ x⟫_ℝ ∂wall := add_sub_right_comm _ _ _
    _ = (∫ x in Ω, ⟪cutoffForce χ S f x, ψ x⟫_ℝ) + ∫ x, ⟪χ x • b x, ψ x⟫_ℝ ∂wall := by
        rw [← hR]

/-- Cutoff localization of the weak traction equation for any wall measure. -/
theorem weakTractionMomentum_cutoff {Ω V : Set Cartesian} {wall : Measure Cartesian}
    {χ : Cartesian → ℝ} {S : Cartesian → StressTensor} {f b : Cartesian → Cartesian}
    (hχ : ContDiff ℝ ∞ χ) (hS : MemLp S 2 (volume.restrict Ω))
    (hf : MemLp f 2 (volume.restrict Ω))
    (hWeak : WeakTractionMomentum Ω V wall S f b) :
    WeakTractionMomentum Ω V wall (fun x => χ x • S x) (cutoffForce χ S f)
      (fun x => χ x • b x) := by
  intro ψ hψ hψc hψV
  have hSub : tsupport (fun x => χ x • ψ x) ⊆ tsupport ψ :=
    closure_minimal (fun x hx => subset_closure fun h0 => hx (by
      show χ x • ψ x = 0
      rw [h0, smul_zero])) (isClosed_tsupport ψ)
  have hψχc : HasCompactSupport (fun x => χ x • ψ x) :=
    hψc.isCompact.of_isClosed_subset isClosed_closure hSub
  exact cutoff_calc_step hχ hS hf hψ hψc
    (hWeak (fun x => χ x • ψ x) (contDiff_smul_cartesian hχ hψ) hψχc (hSub.trans hψV))

/-- The localized physical stress built from the localized pressure, gradient and flux
satisfies the weak traction equation with the localized force and traction. -/
theorem weakTractionMomentum_physical_cutoff {Ω V : Set Cartesian} {wall : Measure Cartesian}
    {η : ℝ} {χ p : Cartesian → ℝ} {u f b : Cartesian → Cartesian}
    {D Φ : Cartesian → StressTensor}
    (hχ : ContDiff ℝ ∞ χ)
    (hS : MemLp (fun x => stress η (p x) (D x) + Φ x) 2 (volume.restrict Ω))
    (hf : MemLp f 2 (volume.restrict Ω))
    (hWeak : WeakTractionMomentum Ω V wall (fun x => stress η (p x) (D x) + Φ x) f b) :
    WeakTractionMomentum Ω V wall
      (fun x => stress η (χ x * p x) (cutoffDerivative χ u D x) + cutoffFlux η χ u Φ x)
      (cutoffForce χ (fun x => stress η (p x) (D x) + Φ x) f) (fun x => χ x • b x) := by
  rw [show (fun x => stress η (χ x * p x) (cutoffDerivative χ u D x) + cutoffFlux η χ u Φ x) =
      (fun x => χ x • (stress η (p x) (D x) + Φ x)) from funext (stress_cutoff η χ p u D Φ)]
  exact weakTractionMomentum_cutoff hχ hS hf hWeak

end
end DropFormation.Manuscript.AppA.Lemma05CapCutoff
