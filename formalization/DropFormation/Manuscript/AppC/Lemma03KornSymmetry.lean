import DropFormation.Manuscript.AppA.Lemma02SlabSymmetry
import DropFormation.Manuscript.AppB.Lemma01VectorAverage
import DropFormation.Manuscript.AppC.Lemma03DivergenceInvariance
import DropFormation.Manuscript.AppC.Lemma03GlobalKorn

/-!
# Symmetry of the weak velocities on the Korn slabs

An almost-everywhere equivariant field has a pointwise equivariant
representative obtained by averaging a measurable representative. Its
meridian reflection symmetry eliminates the azimuthal component.
-/

namespace DropFormation.Manuscript.AppC.Lemma03KornSymmetry

open Filter MeasureTheory Set
open AppA.Lemma02SlabSymmetry (SlabSymmetric)
open AppA.Lemma03EndExtension (weakDerivative_restrict)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppB.Lemma01OrthogonalAction AppB.Lemma01VectorAverage
open AppB.Lemma01VectorPairing (measurePreserving_unitSlab_restrict)
open AppB.ScreenedPressureSlab (unitSlab isOpen_unitSlab)
open Lemma02EnergyGeometry Lemma02RadiusSlab Lemma03DivergenceInvariance
open Lemma03Exhaustion Lemma03GlobalKorn Lemma03PhysicalStrainSpace Lemma03StrainRange
open Prop01GraphChange (graphTube)
open scoped ENNReal

noncomputable section

/-- The fixed class of the orthogonal action is represented by an actual orthogonal average. -/
theorem ae_eq_orthogonalAverage_of_equivariant {μ : Measure Cartesian} [SFinite μ]
    {u : Cartesian → Cartesian} (hu : AEStronglyMeasurable u μ)
    (hRotPres : ∀ θ : Real.Angle, MeasurePreserving (rotation θ) μ μ)
    (hRefPres : MeasurePreserving reflection μ μ)
    (hRot : ∀ θ : Real.Angle, ∀ᵐ x ∂μ, u (rotation θ x) = rotation θ (u x))
    (hRef : ∀ᵐ x ∂μ, u (reflection x) = reflection (u x)) :
    ∃ v : Cartesian → Cartesian, Measurable v ∧ u =ᵐ[μ] orthogonalAverage v := by
  let v := hu.mk u
  have hMeas : Measurable v := hu.stronglyMeasurable_mk.measurable
  have equivariance {A : Cartesian ≃ₗᵢ[ℝ] Cartesian} (hP : MeasurePreserving A μ μ)
      (hU : ∀ᵐ x ∂μ, u (A x) = A (u x)) : ∀ᵐ x ∂μ, v (A x) = A (v x) := by
    have hPull := hP.quasiMeasurePreserving.ae_eq_comp hu.ae_eq_mk
    filter_upwards [hu.ae_eq_mk, hPull, hU] with x hv hvA hx
    exact hvA.symm.trans (hx.trans (congrArg A hv))
  have hJoint : MeasurableSet {p : Real.Angle × Cartesian |
      v (rotation p.1 p.2) = rotation p.1 (v p.2)} :=
    measurableSet_eq_fun (hMeas.comp continuous_rotation_uncurry.measurable)
      (continuous_rotation_uncurry.measurable.comp (measurable_fst.prodMk (hMeas.comp measurable_snd)))
  have hAE : ∀ᵐ x ∂μ, ∀ᵐ θ ∂angleHaar, v (rotation θ x) = rotation θ (v x) :=
    (Measure.ae_ae_comm (μ := angleHaar) (ν := μ) hJoint).1
      (Eventually.of_forall fun θ => equivariance (hRotPres θ) (hRot θ))
  have hMean : rotationAverage v =ᵐ[μ] v := by
    filter_upwards [hAE] with x hx
    have hConst : (fun θ => vectorPull (rotation θ) v x) =ᵐ[angleHaar] fun _ => v x := by
      filter_upwards [hx] with θ hθ
      rw [vectorPull, hθ, LinearIsometryEquiv.symm_apply_apply]
    rw [rotationAverage, integral_congr_ae hConst, integral_const, probReal_univ, one_smul]
  have hMeanRef := hRefPres.quasiMeasurePreserving.ae_eq_comp hMean
  have hBoth : orthogonalAverage v =ᵐ[μ] v := by
    filter_upwards [hMean, hMeanRef, equivariance hRefPres hRef] with x hx hxRef hRefx
    dsimp only [Function.comp_apply] at hxRef
    rw [orthogonalAverage, hx, hxRef, hRefx, reflection_involution, ← two_smul ℝ, smul_smul]
    norm_num
  exact ⟨v, hMeas, hu.ae_eq_mk.trans hBoth.symm⟩

theorem ae_noSwirl_of_equivariant {μ : Measure Cartesian} [SFinite μ]
    {u : Cartesian → Cartesian} (hu : AEStronglyMeasurable u μ)
    (hRotPres : ∀ θ : Real.Angle, MeasurePreserving (rotation θ) μ μ)
    (hRefPres : MeasurePreserving reflection μ μ)
    (hRot : ∀ θ : Real.Angle, ∀ᵐ x ∂μ, u (rotation θ x) = rotation θ (u x))
    (hRef : ∀ᵐ x ∂μ, u (reflection x) = reflection (u x)) :
    ∀ᵐ x ∂μ, -x 1 * u x 0 + x 0 * u x 1 = 0 := by
  obtain ⟨v, _, hEq⟩ := ae_eq_orthogonalAverage_of_equivariant hu hRotPres hRefPres hRot hRef
  filter_upwards [hEq] with x hx
  rw [hx]
  exact orthogonalAverage_swirlFree v x

theorem energyRep_symmetric_on_centeredSlab {h : ℝ → ℝ} {hc : Continuous h}
    {hFinite : volume (unitSlab h 1) < ∞} (u : TubeRep h hc hFinite) (n : ℕ) :
    SlabSymmetric h ((n : ℝ) + 1) u.velocity := by
  let a := (n : ℝ) + 1
  let μ : Measure Cartesian := volume.restrict (unitSlab h a)
  have hS : MeasurableSet (unitSlab h a) := (isOpen_unitSlab fun _ _ => hc.continuousAt).measurableSet
  have hm : μ ≤ volume.restrict (graphTube h) := Measure.restrict_mono_set volume fun _ hx => hx.2
  obtain ⟨hRot, hRef⟩ := energyVelocity_ae_equivariant hc hFinite u
  have hU : MemLp u.velocity 2 μ := by
    have hCut := u.memVelocity n
    rw [centeredCut_graphTube] at hCut
    exact hCut
  have hRot' (θ : Real.Angle) : ∀ᵐ x ∂μ, u.velocity (rotation θ x) = rotation θ (u.velocity x) :=
    (hRot θ).filter_mono (ae_mono hm)
  refine ⟨fun θ => by simpa only [rotation_real] using hRot' (θ : Real.Angle), ?_⟩
  exact ae_noSwirl_of_equivariant hU.aestronglyMeasurable
    (fun θ => measurePreserving_unitSlab_restrict (rotation θ) hS (rotation_mem_unitSlab θ h a))
    (measurePreserving_unitSlab_restrict reflection hS (reflection_mem_unitSlab h a))
    hRot' (hRef.filter_mono (ae_mono hm))

/-- A represented velocity supplies the exact weak and no-swirl inputs on every radius slab. -/
theorem energyRep_radiusSlab_inputs {h : ℝ → ℝ} {hc : Continuous h}
    {hFinite : volume (unitSlab h 1) < ∞} (hUp : ∀ z, h z ≤ (11 / 10 : ℝ))
    (u : TubeRep h hc hFinite) (c : ℝ) :
    MemLp u.velocity 2 (volume.restrict (radiusSlab h c)) ∧
    MemLp u.gradient 2 (volume.restrict (radiusSlab h c)) ∧
    WeakDerivative volume (radiusSlab h c) u.velocity u.gradient ∧
    (∀ θ : ℝ, ∀ᵐ x ∂volume.restrict (radiusSlab h c),
      u.velocity (rotateCartesian θ x) = rotateCartesian θ (u.velocity x)) ∧
    (∀ᵐ x ∂volume.restrict (radiusSlab h c), -x 1 * u.velocity x 0 + x 0 * u.velocity x 1 = 0) := by
  obtain ⟨n, hn⟩ := radiusSlab_subset_centeredCut hUp c
  have hR := Measure.restrict_mono_set volume hn
  have hΩ : radiusSlab h c ⊆ graphTube h := fun _ hx => (hn hx).1
  have hSym := energyRep_symmetric_on_centeredSlab u n
  have hSub : radiusSlab h c ⊆ unitSlab h ((n : ℝ) + 1) := by
    rw [← centeredCut_graphTube]
    exact hn
  have hR' := ae_mono (Measure.restrict_mono_set volume hSub)
  exact ⟨(u.memVelocity n).mono_measure hR,
    (Lp.memLp u.gradient).mono_measure (Measure.restrict_mono_set volume hΩ),
    weakDerivative_restrict hn (u.weak n),
    fun θ => (hSym.1 θ).filter_mono hR', hSym.2.filter_mono hR'⟩

end

end DropFormation.Manuscript.AppC.Lemma03KornSymmetry
