import DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
import DropFormation.Manuscript.AppA.Lemma02WeakH1Closed

/-!
# Completeness of the periodic weak H¹ space

Each compactly supported test on the covering tube sees finitely many
periods. The local pullback is a bounded map of L² jets. Its weak
derivative identity therefore persists under convergence of the quotient
jets.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicH1Complete

open MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.AppA.Lemma02WeakH1Closed
open DropFormation.Manuscript.AppA.Lemma03EndExtension
open DropFormation.Manuscript.AppA.Lemma03LocalMollify
open DropFormation.Manuscript.AppA.Lemma03PhysicalH1
open scoped ENNReal

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

private def localLpLift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set Cartesian} {N : ℕ}
    (hμ : ((volume : Measure Cartesian).restrict K).map (periodicProjection L) ≤
      (N : ℝ≥0∞) • volume.restrict (tube h)) :
    Lp F 2 (volume.restrict (tube h)) →L[ℝ] Lp F 2 (volume.restrict K) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (periodicProjection L)
    ⟨(continuous_periodicProjection L).measurable, rfl⟩).toContinuousLinearMap.comp
      (Lp.LpToLpOfMeasureLeSMul (by simp) hμ)

private theorem localLpLift_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set Cartesian} {N : ℕ}
    (hμ : ((volume : Measure Cartesian).restrict K).map (periodicProjection L) ≤
      (N : ℝ≥0∞) • volume.restrict (tube h)) (u : Lp F 2 (volume.restrict (tube h))) :
    ⇑(localLpLift hμ u) =ᵐ[volume.restrict K] liftField L u := by
  let hP : MeasurePreserving (periodicProjection L) (volume.restrict K)
      ((volume.restrict K).map (periodicProjection L)) :=
    ⟨(continuous_periodicProjection L).measurable, rfl⟩
  let U : Lp F 2 ((volume.restrict K).map (periodicProjection L)) :=
    Lp.LpToLpOfMeasureLeSMul (by simp) hμ u
  exact (Lp.coeFn_compMeasurePreserving U hP).trans (hP.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hμ u))

set_option maxHeartbeats 700000 in
/-- Quotient Sobolev jets with a weak derivative across the axial seam
form a closed subspace of the product of the two quotient L² spaces. -/
theorem isClosed_periodicH1Graph (hc : Continuous h) :
    IsClosed (periodicH1Graph hc : Set (PeriodicSobolevJet h)) := by
  apply isClosed_of_closure_subset
  intro w hw
  change WeakDerivative volume (liftedTube h) (liftField L w.fst)
    (fun x ↦ gradientOperator (liftField L w.snd x))
  intro e ψ hψ hψK hψU
  let K := tsupport ψ
  obtain ⟨N, hμ⟩ := map_restrict_le_periodicVolume hc hψK hψU
  let V : PeriodicSobolevJet h →L[ℝ] Lp Cartesian 2 (volume.restrict K) :=
    (localLpLift hμ).comp (WithLp.fstL 2 ℝ _ _)
  let G : PeriodicSobolevJet h →L[ℝ] Lp (Cartesian →L[ℝ] Cartesian) 2 (volume.restrict K) :=
    ((gradientOperator.compLpL 2 (volume.restrict K)).comp (localLpLift hμ)).comp
      (WithLp.sndL 2 ℝ _ _)
  let T := V.prod G
  let localGraph := weakH1Jets (F := Cartesian) (volume : Measure Cartesian) K
  have hV (a : PeriodicSobolevJet h) :
      ⇑(V a) =ᵐ[volume.restrict K] liftField L a.fst := localLpLift_ae hμ a.fst
  have hG (a : PeriodicSobolevJet h) :
      ⇑(G a) =ᵐ[volume.restrict K] fun x ↦ gradientOperator (liftField L a.snd x) :=
    (gradientOperator.coeFn_compLpL (localLpLift hμ a.snd)).trans
      ((localLpLift_ae hμ a.snd).fun_comp gradientOperator)
  have hClosed : IsClosed (T ⁻¹' (localGraph : Set _)) :=
    (isClosed_weakH1Jets (F := Cartesian) (volume : Measure Cartesian) K).preimage T.continuous
  have hSubset : (periodicH1Graph hc : Set (PeriodicSobolevJet h)) ⊆
      T ⁻¹' (localGraph : Set _) := by
    intro a ha
    change WeakDerivative volume K (V a) (G a)
    exact weakDerivative_congr
      (weakDerivative_restrict hψU (periodicH1Graph_weakDerivative hc ⟨a, ha⟩))
      (hV a).symm (hG a).symm
  have hLocal : WeakDerivative volume K (V w) (G w) :=
    closure_minimal hSubset hClosed hw
  have hLift := weakDerivative_congr hLocal (hV w) (hG w)
  have hTest := hLift e ψ hψ hψK (Subset.rfl : tsupport ψ ⊆ K)
  let u := liftField L w.fst
  let D := fun x ↦ gradientOperator (liftField L w.snd x)
  have hValue (x : Cartesian) (hx : x ∉ K) : fderiv ℝ ψ x e • u x = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hx]
    simp
  have hDerivative (x : Cartesian) (hx : x ∉ K) : ψ x • D x e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hValue,
    setIntegral_eq_integral_of_forall_compl_eq_zero hDerivative] at hTest
  change (∫ x in liftedTube h, fderiv ℝ ψ x e • u x) =
    -(∫ x in liftedTube h, ψ x • D x e)
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hValue x fun hx' ↦ hx (hψU hx')),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ hDerivative x fun hx' ↦ hx (hψU hx'))]

instance completeSpace_periodicH1Graph (hc : Continuous h) : CompleteSpace (periodicH1Graph hc) :=
  (isClosed_periodicH1Graph hc).completeSpace_coe

end

end DropFormation.Manuscript.S07.Lemma02PeriodicH1Complete
