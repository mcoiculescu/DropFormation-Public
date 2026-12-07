import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import DropFormation.Definitions.Geometry
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
Weak derivative transport under a measure-preserving affine coordinate
change in the graph chart argument of Lemma A.3.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma03AffineTransport

open Lemma03LocalMollify

variable {E G F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The affine chart with linear part `B` and translation `b`. -/
def affineChart (B : E ≃L[ℝ] G) (b : G) : E ≃ₜ G :=
  B.toHomeomorph.trans (Homeomorph.addRight b)

@[simp] theorem affineChart_apply (B : E ≃L[ℝ] G) (b : G) (x : E) :
    affineChart B b x = B x + b := rfl

@[simp] theorem affineChart_symm_apply (B : E ≃L[ℝ] G) (b y : G) :
    (affineChart B b).symm y = B.symm (y - b) := by
  change B.symm (y + -b) = B.symm (y - b)
  rw [sub_eq_add_neg]

/-- The full derivative of a field transported to the affine coordinates. -/
def affinePullbackDerivative (B : E ≃L[ℝ] G) (b : G)
    (D : G → G →L[ℝ] F) (x : E) : E →L[ℝ] F :=
  (D (affineChart B b x)).comp B.toContinuousLinearMap

private theorem affineChart_hasFDerivAt (B : E ≃L[ℝ] G) (b : G) (x : E) :
    HasFDerivAt (affineChart B b) B.toContinuousLinearMap x :=
  B.toContinuousLinearMap.hasFDerivAt.add_const b

private theorem affineChart_symm_contDiff (B : E ≃L[ℝ] G) (b : G) :
    ContDiff ℝ (⊤ : ℕ∞) (affineChart B b).symm := by
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun y : G => y - b) := contDiff_id.sub contDiff_const
  have hInv : ((affineChart B b).symm : G → E) = B.symm ∘ (fun y : G => y - b) :=
    funext (affineChart_symm_apply B b)
  rw [hInv]
  exact B.symm.contDiff.comp hb

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure E} {ν : Measure G} {Ω : Set G}

omit [BorelSpace E] in
theorem measurePreserving_affineChart (B : E ≃L[ℝ] G) (b : G)
    [ν.IsAddRightInvariant] (hB : MeasurePreserving B μ ν) :
    MeasurePreserving (affineChart B b) μ ν :=
  (measurePreserving_add_right ν b).comp hB

/-- The weak chain rule for a measure-preserving affine chart only requires
the original distribution identity and measurability of the domain. -/
theorem weakDerivative_affinePullback (B : E ≃L[ℝ] G) (b : G)
    (hμ : MeasurePreserving (affineChart B b) μ ν) (hΩ : MeasurableSet Ω)
    {u : G → F} {D : G → G →L[ℝ] F} (hu : WeakDerivative ν Ω u D) :
    WeakDerivative μ ((affineChart B b) ⁻¹' Ω) (u ∘ affineChart B b)
      (affinePullbackDerivative B b D) := by
  intro e φ hφ hφc hφs
  let A := affineChart B b
  let ψ : G → ℝ := φ ∘ A.symm
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (affineChart_symm_contDiff B b)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph A.symm
  have hψs : tsupport ψ ⊆ Ω := by
    rw [show ψ = φ ∘ A.symm from rfl, tsupport_comp_eq_preimage φ A.symm]
    intro y hy
    have ht : A (A.symm y) ∈ Ω := hφs hy
    rwa [A.apply_symm_apply] at ht
  have hψ_A (x : E) : ψ (A x) = φ x := congrArg φ (A.symm_apply_apply x)
  have hId : ψ ∘ A = φ := funext hψ_A
  have hChain (x : E) : fderiv ℝ φ x e = fderiv ℝ ψ (A x) (B e) := by
    have hg := ((hψ.differentiable (by simp) (A x)).hasFDerivAt).comp x
      (affineChart_hasFDerivAt B b x)
    change HasFDerivAt (ψ ∘ A) _ x at hg
    rw [hId] at hg
    exact congrArg (fun L : E →L[ℝ] ℝ => L e) hg.fderiv
  have hμΩ : MeasurePreserving A (μ.restrict (A ⁻¹' Ω)) (ν.restrict Ω) :=
    hμ.restrict_preimage hΩ
  change (∫ x in A ⁻¹' Ω, fderiv ℝ φ x e • u (A x) ∂μ) =
    -(∫ x in A ⁻¹' Ω, φ x • (affinePullbackDerivative B b D x) e ∂μ)
  calc
    _ = ∫ x in A ⁻¹' Ω, fderiv ℝ ψ (A x) (B e) • u (A x) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => by rw [hChain x])
    _ = ∫ y in Ω, fderiv ℝ ψ y (B e) • u y ∂ν :=
      hμΩ.integral_comp A.measurableEmbedding (fun y => fderiv ℝ ψ y (B e) • u y)
    _ = -(∫ y in Ω, ψ y • D y (B e) ∂ν) := hu (B e) ψ hψ hψc hψs
    _ = -(∫ x in A ⁻¹' Ω, ψ (A x) • D (A x) (B e) ∂μ) := by
      rw [hμΩ.integral_comp A.measurableEmbedding (fun y => ψ y • D y (B e))]
    _ = _ := by
      simp only [hψ_A, affinePullbackDerivative, A, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]

omit [NormedSpace ℝ F] [BorelSpace E] [BorelSpace G] in
theorem memLp_affinePullback (B : E ≃L[ℝ] G) (b : G)
    (hμ : MeasurePreserving (affineChart B b) μ ν) (hΩ : MeasurableSet Ω)
    {u : G → F} {p : ℝ≥0∞} (hu : MemLp u p (ν.restrict Ω)) :
    MemLp (u ∘ affineChart B b) p (μ.restrict ((affineChart B b) ⁻¹' Ω)) :=
  hu.comp_measurePreserving (hμ.restrict_preimage hΩ)

omit [NormedSpace ℝ F] [BorelSpace E] [BorelSpace G] in
theorem eLpNorm_affinePullback (B : E ≃L[ℝ] G) (b : G)
    (hμ : MeasurePreserving (affineChart B b) μ ν) (hΩ : MeasurableSet Ω)
    {u : G → F} {p : ℝ≥0∞} (hu : AEStronglyMeasurable u (ν.restrict Ω)) :
    eLpNorm (u ∘ affineChart B b) p (μ.restrict ((affineChart B b) ⁻¹' Ω)) =
      eLpNorm u p (ν.restrict Ω) :=
  eLpNorm_comp_measurePreserving hu (hμ.restrict_preimage hΩ)

omit [BorelSpace E] [BorelSpace G] in
theorem memLp_affinePullbackDerivative (B : E ≃L[ℝ] G) (b : G)
    (hμ : MeasurePreserving (affineChart B b) μ ν) (hΩ : MeasurableSet Ω)
    {D : G → G →L[ℝ] F} {p : ℝ≥0∞} (hD : MemLp D p (ν.restrict Ω)) :
    MemLp (affinePullbackDerivative B b D) p (μ.restrict ((affineChart B b) ⁻¹' Ω)) :=
  (((ContinuousLinearMap.compL ℝ E G F).flip B.toContinuousLinearMap).comp_memLp'
    (memLp_affinePullback B b hμ hΩ hD))

omit [BorelSpace E] [BorelSpace G] in
theorem eLpNorm_affinePullbackDerivative_le (B : E ≃L[ℝ] G) (b : G)
    (hμ : MeasurePreserving (affineChart B b) μ ν) (hΩ : MeasurableSet Ω)
    {D : G → G →L[ℝ] F} {p : ℝ≥0∞} (hD : AEStronglyMeasurable D (ν.restrict Ω)) :
    eLpNorm (affinePullbackDerivative B b D) p (μ.restrict ((affineChart B b) ⁻¹' Ω)) ≤
      ENNReal.ofReal ‖B.toContinuousLinearMap‖ * eLpNorm D p (ν.restrict Ω) := by
  rw [← eLpNorm_affinePullback B b hμ hΩ hD]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) p
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (mul_comm _ _)

section CartesianSplit

private def splitCoordinatesLinear (i : Fin 3) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ) where
  toEquiv := (Fin.insertNthEquiv (fun _ : Fin 3 => ℝ) i).symm
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Put coordinate `i` last and use the remaining two coordinates as
the Euclidean base of the graph chart. -/
noncomputable def cartesianSplit (i : Fin 3) : Cartesian ≃L[ℝ] Transverse × ℝ :=
  (((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).trans (splitCoordinatesLinear i)).trans
    (((LinearEquiv.refl ℝ ℝ).prodCongr (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).trans
      (LinearEquiv.prodComm ℝ ℝ Transverse))).toContinuousLinearEquiv

@[simp] theorem cartesianSplit_snd (i : Fin 3) (x : Cartesian) :
    (cartesianSplit i x).2 = x i := rfl

@[simp] theorem cartesianSplit_fst_apply (i : Fin 3) (x : Cartesian) (j : Fin 2) :
    (cartesianSplit i x).1 j = x (i.succAbove j) := rfl

@[simp] theorem cartesianSplit_symm_apply (i : Fin 3) (x : Transverse × ℝ) :
    (cartesianSplit i).symm x = WithLp.toLp 2 (i.insertNth x.2 (WithLp.ofLp x.1)) :=
  rfl

theorem measurePreserving_cartesianSplit (i : Fin 3) :
    MeasurePreserving (cartesianSplit i) (volume : Measure Cartesian)
      ((volume : Measure Transverse).prod (volume : Measure ℝ)) := by
  have hprod :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure Transverse))).comp
    (hprod.comp ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).comp
      (PiLp.volume_preserving_ofLp (Fin 3))))

/-- The elementary Cartesian split chart has no volume factor, for any
choice of its last coordinate and any translation. -/
theorem measurePreserving_cartesianChart (i : Fin 3) (b : Cartesian) :
    MeasurePreserving (affineChart (cartesianSplit i).symm b)
      ((volume : Measure Transverse).prod (volume : Measure ℝ)) (volume : Measure Cartesian) :=
  measurePreserving_affineChart (cartesianSplit i).symm b
    ((measurePreserving_cartesianSplit i).symm (cartesianSplit i).toHomeomorph.toMeasurableEquiv)

end CartesianSplit

end DropFormation.Manuscript.AppA.Lemma03AffineTransport
