import DropFormation.Manuscript.AppC.Lemma03EndZeroTests
import DropFormation.Manuscript.AppC.Lemma03SlabFullLift
import DropFormation.Manuscript.AppC.Prop01GraphChange

/-!
# End-zero weak tests for the physical slab lift

The divergence lift consists of the zero-extended A.1 jet and a mean
correction supported away from the axial ends. Their sum satisfies the
slab integration identity for a test that crosses either end.
-/

namespace DropFormation.Manuscript.AppC.Lemma03FullLiftTests

open Filter MeasureTheory Set
open AppA.Lemma01MeanZeroInverse (meanZeroL2)
open AppA.Lemma01ZeroTraceGraph (zeroTraceGraph SobolevJet)
open AppA.Lemma02ZeroTrace (ScalarLp)
open AppB.ScreenedPressureSlab (unitSlab isOpen_unitSlab)
open Lemma03EndZeroTests Lemma03SlabFullLift Lemma03SlabMeanMode Lemma03ZeroTraceJet
open Prop01GraphChange (graphTube isOpen_graphTube)
open scoped ContDiff

noncomputable section

private theorem memLp_of_vanishes_outside_slab {E : Type*} [NormedAddCommGroup E]
    {Ω U : Set Cartesian} (hΩ : MeasurableSet Ω) (hU : MeasurableSet U) {f : Cartesian → E}
    (hf : MemLp f 2 (volume.restrict U)) (hOut : ∀ x ∈ Ω \ U, f x = 0) :
    MemLp f 2 (volume.restrict Ω) := by
  have hI : MemLp (U.indicator f) 2 volume := (memLp_indicator_iff_restrict hU).2 hf
  refine MemLp.ae_eq ?_ (hI.restrict Ω)
  filter_upwards [ae_restrict_mem hΩ] with x hx
  by_cases h : x ∈ U
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h, hOut x ⟨hx, h⟩]

theorem fullSlabLift_test {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hPos : ∀ z, 0 < h z)
    (hU : Bornology.IsBounded (unitSlab h (1 / 2)))
    (B : meanZeroL2 (unitSlab h (1 / 2)) hU →L[ℝ] zeroTraceGraph (unitSlab h (1 / 2)))
    (hV : MemLp (slabMeanMode h) 2 (volume.restrict (unitSlab h (1 / 2))))
    (hG : MemLp (fderiv ℝ (slabMeanMode h)) 2 (volume.restrict (unitSlab h (1 / 2))))
    (hMode : slabMass (unitSlab h (1 / 2)) hU
      (slabDivergence (unitSlab h (1 / 2)) (hV.toLp (slabMeanMode h), hG.toLp (fderiv ℝ (slabMeanMode h)))) = 1)
    (q : ScalarLp (unitSlab h (1 / 2))) (e : Cartesian) (φ : Cartesian → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφK : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ graphTube h) :
    let U := unitSlab h (1 / 2)
    let mode : SlabJet U := (hV.toLp (slabMeanMode h), hG.toLp (fderiv ℝ (slabMeanMode h)))
    let E := fullSlabLift hU B mode hMode
    (∫ x in U, fderiv ℝ φ x e • (E q).1 x) = -(∫ x in U, φ x • (E q).2 x e) := by
  let U := unitSlab h (1 / 2)
  let Ω := graphTube h
  let mode : SlabJet U := (hV.toLp (slabMeanMode h), hG.toLp (fderiv ℝ (slabMeanMode h)))
  let E := fullSlabLift hU B mode hMode
  let v := slabMeanMode h
  let w := B (correctedDatum hU mode hMode q)
  let m := slabMass U hU q
  have hUmeas : MeasurableSet U :=
    (isOpen_unitSlab (fun _ _ => hh.continuous.continuousAt)).measurableSet
  have hΩmeas : MeasurableSet Ω := (isOpen_graphTube hh.continuous).measurableSet
  have hSub : U ⊆ Ω := fun _ hx => hx.2
  have hOut (x : Cartesian) (hx : x ∈ Ω \ U) : v x = 0 ∧ fderiv ℝ v x = 0 := by
    apply slabMeanMode_endSupport
    intro hax
    apply hx.2
    refine ⟨abs_lt.mpr ⟨?_, ?_⟩, hx.1⟩
    · linarith only [hax.1]
    · linarith only [hax.2]
  have hv₂ : MemLp v 2 (volume.restrict Ω) :=
    memLp_of_vanishes_outside_slab hΩmeas hUmeas hV (fun x hx => (hOut x hx).1)
  have hD₂ : MemLp (fderiv ℝ v) 2 (volume.restrict Ω) :=
    memLp_of_vanishes_outside_slab hΩmeas hUmeas hG (fun x hx => (hOut x hx).2)
  have hTest := correctedSlabLift_test hΩmeas hUmeas hSub w m (contDiff_slabMeanMode hh hPos)
    hv₂ hD₂ hOut e hφ hφK hφΩ
  have hE : E q = restrictJet U w + m • mode := fullSlabLift_apply hU B mode hMode q
  have hValue : (E q).1 =ᵐ[volume.restrict U] fun x => (w : SobolevJet).fst x + m • v x := by
    rw [hE]
    change (restrictJet U w).1 + m • hV.toLp v =ᵐ[volume.restrict U] _
    filter_upwards [Lp.coeFn_add (restrictJet U w).1 (m • hV.toLp v),
      Lp.coeFn_smul m (hV.toLp v), restrictJet_fst_ae w, hV.coeFn_toLp] with x hAdd hSmul hRest hv
    exact hAdd.trans (congrArg₂ (· + ·) hRest (hSmul.trans (congrArg (m • ·) hv)))
  have hGrad : (E q).2 =ᵐ[volume.restrict U] fun x => physicalGradient w x + m • fderiv ℝ v x := by
    rw [hE]
    change (restrictJet U w).2 + m • hG.toLp (fderiv ℝ v) =ᵐ[volume.restrict U] _
    filter_upwards [Lp.coeFn_add (restrictJet U w).2 (m • hG.toLp (fderiv ℝ v)),
      Lp.coeFn_smul m (hG.toLp (fderiv ℝ v)), restrictJet_snd_ae w, hG.coeFn_toLp] with x hAdd hSmul hRest hD
    exact hAdd.trans (congrArg₂ (· + ·) hRest (hSmul.trans (congrArg (m • ·) hD)))
  change (∫ x in U, fderiv ℝ φ x e • (E q).1 x) = -(∫ x in U, φ x • (E q).2 x e)
  calc
    _ = ∫ x in U, fderiv ℝ φ x e • ((w : SobolevJet).fst x + m • v x) :=
      integral_congr_ae (hValue.mono fun x hx => congrArg (fderiv ℝ φ x e • ·) hx)
    _ = -(∫ x in U, φ x • (physicalGradient w x + m • fderiv ℝ v x) e) := hTest
    _ = _ := congrArg Neg.neg (integral_congr_ae (hGrad.mono fun x hx =>
      congrArg (fun A : Cartesian →L[ℝ] Cartesian => φ x • A e) hx)).symm

end

end DropFormation.Manuscript.AppC.Lemma03FullLiftTests
