import DropFormation.Manuscript.AppC.Lemma03SlabTranslate
import DropFormation.Manuscript.AppC.Lemma03SlabFullLift
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Transport of the unit slab divergence lift

Axial translation identifies the centered unit slab with its integer slab
up to a null end plane. Translation preserves the `L²` norms of the scalar
datum, velocity, and Cartesian gradient. It also commutes with the trace
of the gradient.
-/

namespace DropFormation.Manuscript.AppC.Lemma03TranslatedLift

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (ScalarLp GradientLp divergenceLp divergenceLp_ae)
open AppB.ScreenedPressureSlab (transversePart unitSlab)
open Lemma02RadiusSlab (axialShift)
open Lemma03SlabFullLift Lemma03SlabLiftGlue Lemma03SlabTranslate
open Prop01GraphChange (graphTube)
open scoped ContDiff ENNReal

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private def slabTranslation (i : ℤ) : Cartesian ≃ᵐ Cartesian :=
  MeasurableEquiv.addLeft (axialShift (slabCenter i))

def untranslateSlab (i : ℤ) (x : Cartesian) : Cartesian := (slabTranslation i).symm x

theorem untranslateSlab_apply (i : ℤ) (x : Cartesian) :
    untranslateSlab i x = -axialShift (slabCenter i) + x := rfl

@[simp] theorem translateSlab_untranslateSlab (i : ℤ) (x : Cartesian) :
    translateSlab i (untranslateSlab i x) = x :=
  (slabTranslation i).apply_symm_apply x

@[simp] theorem untranslateSlab_translateSlab (i : ℤ) (x : Cartesian) :
    untranslateSlab i (translateSlab i x) = x :=
  (slabTranslation i).symm_apply_apply x

theorem measurePreserving_untranslateSlab {h : ℝ → ℝ} (hh : Continuous h) (i : ℤ) :
    MeasurePreserving (untranslateSlab i) (volume.restrict (integerSlab (graphTube h) i))
      (volume.restrict (unitSlab (translatedHeight h i) (1 / 2))) :=
  MeasurePreserving.symm (slabTranslation i) (measurePreserving_translateSlab hh i)

theorem untranslateSlab_preimage (h : ℝ → ℝ) (i : ℤ) :
    untranslateSlab i ⁻¹' unitSlab (translatedHeight h i) (1 / 2) = openIntegerSlab h i := by
  rw [← translateSlab_preimage h i, ← preimage_comp]
  simp only [Function.comp_def, translateSlab_untranslateSlab, preimage_id']

theorem translateSlab_preimage_graphTube (h : ℝ → ℝ) (i : ℤ) :
    translateSlab i ⁻¹' graphTube h = graphTube (translatedHeight h i) := by
  ext x
  have hz : translateSlab i x 2 = slabCenter i + x 2 := by
    simp [translateSlab, axialShift, PiLp.add_apply, PiLp.smul_apply]
  have hr : transversePart (translateSlab i x) = transversePart x := by
    ext j
    fin_cases j <;> simp [transversePart, translateSlab, axialShift, PiLp.add_apply, PiLp.smul_apply]
  change ‖transversePart (translateSlab i x)‖ < h (translateSlab i x 2) ↔
    ‖transversePart x‖ < h (slabCenter i + x 2)
  rw [hz, hr]

variable {h : ℝ → ℝ}

local notation "U[" i "]" => unitSlab (translatedHeight h i) (1 / 2)
local notation "V[" i "]" => integerSlab (graphTube h) i

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def slabPullback (hh : Continuous h) (i : ℤ) :
    Lp E 2 (volume.restrict V[i]) →L[ℝ] Lp E 2 (volume.restrict U[i]) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (translateSlab i)
    (measurePreserving_translateSlab hh i)).toContinuousLinearMap

def slabPushforward (hh : Continuous h) (i : ℤ) :
    Lp E 2 (volume.restrict U[i]) →L[ℝ] Lp E 2 (volume.restrict V[i]) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (untranslateSlab i)
    (measurePreserving_untranslateSlab hh i)).toContinuousLinearMap

theorem slabPullback_ae (hh : Continuous h) (i : ℤ) (f : Lp E 2 (volume.restrict V[i])) :
    slabPullback hh i f =ᵐ[volume.restrict U[i]] f ∘ translateSlab i :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_translateSlab hh i)

theorem slabPushforward_ae (hh : Continuous h) (i : ℤ) (f : Lp E 2 (volume.restrict U[i])) :
    slabPushforward hh i f =ᵐ[volume.restrict V[i]] f ∘ untranslateSlab i :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_untranslateSlab hh i)

@[simp] theorem norm_slabPullback (hh : Continuous h) (i : ℤ)
    (f : Lp E 2 (volume.restrict V[i])) : ‖slabPullback hh i f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_translateSlab hh i)

@[simp] theorem norm_slabPushforward (hh : Continuous h) (i : ℤ)
    (f : Lp E 2 (volume.restrict U[i])) : ‖slabPushforward hh i f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_untranslateSlab hh i)

@[simp] theorem slabPushforward_slabPullback (hh : Continuous h) (i : ℤ)
    (f : Lp E 2 (volume.restrict V[i])) : slabPushforward hh i (slabPullback hh i f) = f := by
  apply Lp.ext
  have hf := (measurePreserving_untranslateSlab hh i).quasiMeasurePreserving.ae_eq_comp
    (slabPullback_ae hh i f)
  filter_upwards [slabPushforward_ae hh i (slabPullback hh i f), hf] with x h₁ h₂
  exact h₁.trans (h₂.trans (congrArg f (translateSlab_untranslateSlab i x)))

@[simp] theorem slabPullback_slabPushforward (hh : Continuous h) (i : ℤ)
    (f : Lp E 2 (volume.restrict U[i])) : slabPullback hh i (slabPushforward hh i f) = f := by
  apply Lp.ext
  have hf := (measurePreserving_translateSlab hh i).quasiMeasurePreserving.ae_eq_comp
    (slabPushforward_ae hh i f)
  filter_upwards [slabPullback_ae hh i (slabPushforward hh i f), hf] with x h₁ h₂
  exact h₁.trans (h₂.trans (congrArg f (untranslateSlab_translateSlab i x)))

end Pullback

private def pushSlabJet (hh : Continuous h) (i : ℤ) : SlabJet U[i] →L[ℝ] SlabJet V[i] :=
  ((slabPushforward hh i).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((slabPushforward hh i).comp (ContinuousLinearMap.snd ℝ _ _))

def translatedSlabLift (hh : Continuous h) (i : ℤ) (E : ScalarLp U[i] →L[ℝ] SlabJet U[i]) :
    ScalarLp V[i] →L[ℝ] SlabJet V[i] :=
  (pushSlabJet hh i).comp (E.comp (slabPullback hh i))

theorem translatedSlabLift_fst_ae (hh : Continuous h) (i : ℤ)
    (E : ScalarLp U[i] →L[ℝ] SlabJet U[i]) (q : ScalarLp V[i]) :
    (translatedSlabLift hh i E q).1 =ᵐ[volume.restrict V[i]]
      (E (slabPullback hh i q)).1 ∘ untranslateSlab i :=
  slabPushforward_ae hh i (E (slabPullback hh i q)).1

theorem translatedSlabLift_snd_ae (hh : Continuous h) (i : ℤ)
    (E : ScalarLp U[i] →L[ℝ] SlabJet U[i]) (q : ScalarLp V[i]) :
    (translatedSlabLift hh i E q).2 =ᵐ[volume.restrict V[i]]
      (E (slabPullback hh i q)).2 ∘ untranslateSlab i :=
  slabPushforward_ae hh i (E (slabPullback hh i q)).2

theorem norm_translatedSlabLift_le (hh : Continuous h) (i : ℤ)
    (E : ScalarLp U[i] →L[ℝ] SlabJet U[i]) : ‖translatedSlabLift hh i E‖ ≤ ‖E‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg E)
  intro q
  have hJet (w : SlabJet U[i]) : ‖pushSlabJet hh i w‖ = ‖w‖ := by
    change max ‖slabPushforward hh i w.1‖ ‖slabPushforward hh i w.2‖ = max ‖w.1‖ ‖w.2‖
    simp only [norm_slabPushforward]
  change ‖pushSlabJet hh i (E (slabPullback hh i q))‖ ≤ ‖E‖ * ‖q‖
  rw [hJet, ← norm_slabPullback hh i q]
  exact E.le_opNorm (slabPullback hh i q)

theorem slabDivergence_translatedSlabLift (hh : Continuous h) (i : ℤ)
    (E : ScalarLp U[i] →L[ℝ] SlabJet U[i])
    (hE : Function.RightInverse E (slabDivergence U[i])) :
    Function.RightInverse (translatedSlabLift hh i E) (slabDivergence V[i]) := by
  intro q
  let D := (E (slabPullback hh i q)).2
  have he : divergenceLp U[i] D = slabPullback hh i q := hE (slabPullback hh i q)
  have hDiv := (divergenceLp_ae U[i] D).symm
  rw [he] at hDiv
  have hShift := (measurePreserving_untranslateSlab hh i).quasiMeasurePreserving.ae_eq_comp hDiv
  have hDatum := (measurePreserving_untranslateSlab hh i).quasiMeasurePreserving.ae_eq_comp
    (slabPullback_ae hh i q)
  change divergenceLp V[i] (translatedSlabLift hh i E q).2 = q
  apply Lp.ext
  filter_upwards [divergenceLp_ae V[i] (translatedSlabLift hh i E q).2,
    translatedSlabLift_snd_ae hh i E q, hShift, hDatum] with x hTrace hGradient hLocal hq
  calc
    _ = divergenceOf (D (untranslateSlab i x)) := hTrace.trans (congrArg divergenceOf hGradient)
    _ = slabPullback hh i q (untranslateSlab i x) := hLocal
    _ = q x := hq.trans (congrArg q (translateSlab_untranslateSlab i x))

/-- The local weak identity may use tests supported in the entire tube. -/
theorem translatedSlabLift_test (hh : Continuous h) (i : ℤ)
    (E : ScalarLp U[i] →L[ℝ] SlabJet U[i]) (q : ScalarLp V[i])
    (hTest : ∀ (e : Cartesian) (ψ : Cartesian → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ graphTube (translatedHeight h i) →
      (∫ x in U[i], fderiv ℝ ψ x e • (E (slabPullback hh i q)).1 x) =
        -(∫ x in U[i], ψ x • (E (slabPullback hh i q)).2 x e))
    (e : Cartesian) (φ : Cartesian → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφK : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ graphTube h) :
    (∫ x in V[i], fderiv ℝ φ x e • (translatedSlabLift hh i E q).1 x) =
      -(∫ x in V[i], φ x • (translatedSlabLift hh i E q).2 x e) := by
  let ψ := φ ∘ translateSlab i
  let A := Homeomorph.addLeft (axialShift (slabCenter i))
  let u := (E (slabPullback hh i q)).1
  let D := (E (slabPullback hh i q)).2
  let w := translatedSlabLift hh i E q
  have hT : ContDiff ℝ (⊤ : ℕ∞) (translateSlab i) := contDiff_const.add contDiff_id
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp hT
  have hψK : HasCompactSupport ψ := hφK.comp_homeomorph A
  have hψΩ : tsupport ψ ⊆ graphTube (translatedHeight h i) := by
    have hs : tsupport ψ = translateSlab i ⁻¹' tsupport φ := tsupport_comp_eq_preimage φ A
    rw [hs, ← translateSlab_preimage_graphTube]
    exact preimage_mono hφΩ
  have hChain (x : Cartesian) : fderiv ℝ ψ x e = fderiv ℝ φ (translateSlab i x) e := by
    have hf : HasFDerivAt (translateSlab i) (ContinuousLinearMap.id ℝ Cartesian) x :=
      (hasFDerivAt_id x).const_add (axialShift (slabCenter i))
    have hComp := ((hφ.differentiable (by simp) (translateSlab i x)).hasFDerivAt).comp x hf
    change HasFDerivAt ψ _ x at hComp
    exact congrArg (fun L : Cartesian →L[ℝ] ℝ => L e) hComp.fderiv
  have hM := measurePreserving_translateSlab hh i
  have hEmb : MeasurableEmbedding (translateSlab i) := (slabTranslation i).measurableEmbedding
  have hu : (fun x => w.1 (translateSlab i x)) =ᵐ[volume.restrict U[i]] u := by
    filter_upwards [hM.quasiMeasurePreserving.ae_eq_comp (translatedSlabLift_fst_ae hh i E q)] with x hx
    change w.1 (translateSlab i x) = u (untranslateSlab i (translateSlab i x)) at hx
    exact hx.trans (congrArg u (untranslateSlab_translateSlab i x))
  have hD : (fun x => w.2 (translateSlab i x)) =ᵐ[volume.restrict U[i]] D := by
    filter_upwards [hM.quasiMeasurePreserving.ae_eq_comp (translatedSlabLift_snd_ae hh i E q)] with x hx
    change w.2 (translateSlab i x) = D (untranslateSlab i (translateSlab i x)) at hx
    exact hx.trans (congrArg D (untranslateSlab_translateSlab i x))
  calc
    _ = ∫ x in U[i], fderiv ℝ φ (translateSlab i x) e • w.1 (translateSlab i x) :=
      (hM.integral_comp hEmb (fun x => fderiv ℝ φ x e • w.1 x)).symm
    _ = ∫ x in U[i], fderiv ℝ ψ x e • u x := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hChain x, hx]
    _ = -(∫ x in U[i], ψ x • D x e) := hTest e ψ hψ hψK hψΩ
    _ = -(∫ x in U[i], φ (translateSlab i x) • w.2 (translateSlab i x) e) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hD] with x hx
      change φ (translateSlab i x) • D x e = φ (translateSlab i x) • w.2 (translateSlab i x) e
      rw [hx]
    _ = _ := congrArg Neg.neg (hM.integral_comp hEmb (fun x => φ x • w.2 x e))

end

end DropFormation.Manuscript.AppC.Lemma03TranslatedLift
