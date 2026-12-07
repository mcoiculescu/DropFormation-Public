import DropFormation.Manuscript.AppA.Lemma01JetSupport
import DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import DropFormation.Manuscript.AppA.Lemma03WeakClosure

/-!
# Physical weak gradient of the zero-extended slab lift

The A.1 jet already lives in the global Euclidean volume. Passing to its
limit of compact test jets gives the full weak gradient, including for
tests that cross an axial seam.
-/

namespace DropFormation.Manuscript.AppC.Lemma03ZeroTraceJet

open Filter MeasureTheory Set
open AppA.Lemma01ZeroTraceGraph AppA.Lemma01JetSupport
open AppA.Lemma03PhysicalGradient AppA.Lemma03LocalMollify
open AppA.Lemma03PhysicalH1 (weakDerivative_congr)
open AppA.Lemma03WeakClosure (weakDerivative_fderiv weakDerivative_of_tendsto_L2)
open scoped Topology

noncomputable section

/-- Convert the A.1 matrix coordinates to the Cartesian weak gradient. -/
def physicalGradient : SobolevJet →L[ℝ] Lp (Cartesian →L[ℝ] Cartesian) 2 (volume : Measure Cartesian) :=
  (cartesianFrobenius.symm.toContinuousLinearMap.compLpL 2 volume).comp (WithLp.sndL 2 ℝ _ _)

theorem physicalGradient_ae (w : SobolevJet) :
    physicalGradient w =ᵐ[volume] fun x => cartesianFrobenius.symm (w.snd x) :=
  cartesianFrobenius.symm.toContinuousLinearMap.coeFn_compLpL w.snd

private theorem testJet_fst_ae_eq {Ω : Set Cartesian} (v : zeroTraceTestFields Ω) :
    (testJetLinear Ω v).fst =ᵐ[volume] (v : Cartesian → Cartesian) := by
  change (testJet (v : Cartesian → Cartesian) v.property.1 v.property.2.1).fst =ᵐ[volume] _
  rw [testJet_fst]
  exact (memLp_testField v.property.1 v.property.2.1).coeFn_toLp

private theorem testJet_gradient_ae_eq {Ω : Set Cartesian} (v : zeroTraceTestFields Ω) :
    physicalGradient (testJetLinear Ω v) =ᵐ[volume] fderiv ℝ (v : Cartesian → Cartesian) := by
  have hG : (testJetLinear Ω v).snd =ᵐ[volume] gradientEntries (v : Cartesian → Cartesian) := by
    change (testJet (v : Cartesian → Cartesian) v.property.1 v.property.2.1).snd =ᵐ[volume] _
    rw [testJet_snd]
    exact (memLp_testGradient v.property.1 v.property.2.1).coeFn_toLp
  refine (physicalGradient_ae _).trans ((hG.fun_comp cartesianFrobenius.symm).trans ?_)
  exact Eventually.of_forall fun x => by
    change cartesianFrobenius.symm (gradientEntries (v : Cartesian → Cartesian) x) =
      fderiv ℝ (v : Cartesian → Cartesian) x
    rw [← cartesianFrobenius_fderiv, cartesianFrobenius.symm_apply_apply]

/-- The completed zero-trace jet has a global weak derivative. -/
theorem weakDerivative_zeroTraceGraph {Ω : Set Cartesian} (w : zeroTraceGraph Ω) :
    WeakDerivative volume univ (w : SobolevJet).fst (physicalGradient w) := by
  let T := testJetLinear Ω
  obtain ⟨q, hq, hLim⟩ := mem_closure_iff_seq_limit.mp
    (show (w : SobolevJet) ∈ closure (LinearMap.range T : Set SobolevJet) from w.property)
  choose u hu using fun n => show ∃ v, T v = q n from hq n
  have hValueLim : Tendsto (fun n => (q n).fst) atTop (𝓝 (w : SobolevJet).fst) :=
    ((WithLp.fstL 2 ℝ _ _).continuous.tendsto _).comp hLim
  have hGradLim : Tendsto (fun n => physicalGradient (q n)) atTop (𝓝 (physicalGradient w)) :=
    (physicalGradient.continuous.tendsto _).comp hLim
  have hWeak (n : ℕ) : WeakDerivative volume univ (q n).fst (physicalGradient (q n)) := by
    rw [← hu n]
    apply weakDerivative_congr (weakDerivative_fderiv (μ := volume) (Ω := univ) (u n).property.1)
    · simpa only [Measure.restrict_univ] using (testJet_fst_ae_eq (u n)).symm
    · simpa only [Measure.restrict_univ] using (testJet_gradient_ae_eq (u n)).symm
  refine weakDerivative_of_tendsto_L2 (ι := ℕ) (l := atTop) ?_ ?_ (fun n => ?_) (fun n => ?_) hWeak ?_ ?_
  · simpa only [Measure.restrict_univ] using Lp.memLp (w : SobolevJet).fst
  · simpa only [Measure.restrict_univ] using Lp.memLp (physicalGradient w)
  · simpa only [Measure.restrict_univ] using Lp.memLp (q n).fst
  · simpa only [Measure.restrict_univ] using Lp.memLp (physicalGradient (q n))
  · simpa only [Measure.restrict_univ] using (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hValueLim
  · simpa only [Measure.restrict_univ] using (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hGradLim

theorem physicalGradient_ae_eq_zero_compl {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (w : zeroTraceGraph Ω) :
    physicalGradient w =ᵐ[volume.restrict Ωᶜ] (0 : Cartesian → Cartesian →L[ℝ] Cartesian) := by
  refine (physicalGradient_ae (w : SobolevJet)).restrict.trans
    ((zeroTraceGraph_snd_ae_eq_zero_compl hΩ w).fun_comp cartesianFrobenius.symm |>.trans ?_)
  exact Eventually.of_forall fun x => by
    change cartesianFrobenius.symm 0 = 0
    exact map_zero _

end

end DropFormation.Manuscript.AppC.Lemma03ZeroTraceJet
