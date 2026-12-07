import DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
import DropFormation.Manuscript.AppA.Lemma01MeanZeroDensity

/-!
# The periodic axial translation and axial integral

The unit axial translation belongs to the physical H¹ graph. Its
gradient vanishes, and its axial integral is the tube volume.
-/

namespace DropFormation.Manuscript.AppA.Lemma01PeriodicAxialMode

open Function MeasureTheory Set
open Lemma01MeanZeroDensity Lemma01PeriodicGraph Lemma01PeriodicH1Graph
open Lemma01PeriodicMeanField Lemma01ZeroTraceGraph
open Lemma03LocalMollify Lemma03PhysicalH1 Lemma03WeakClosure

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

private abbrev tubeMeasure (h : AddCircle L → ℝ) : Measure (PeriodicSpace L) :=
  volume.restrict (tube h)

private def axialUnit : Cartesian := EuclideanSpace.single 2 1

private def axialTranslationJet (hc : Continuous h) : PeriodicSobolevJet h :=
  letI : IsFiniteMeasure (tubeMeasure h) := isFiniteMeasure_restrict_periodicTube hc
  WithLp.toLp 2 ((memLp_const axialUnit).toLp (fun _ ↦ axialUnit), 0)

private theorem axialTranslationJet_fst_ae (hc : Continuous h) :
    ⇑(axialTranslationJet hc).fst =ᵐ[tubeMeasure h] fun _ ↦ axialUnit := by
  let : IsFiniteMeasure (tubeMeasure h) := isFiniteMeasure_restrict_periodicTube hc
  have hU : MemLp (fun _ : PeriodicSpace L ↦ axialUnit) 2 (tubeMeasure h) := memLp_const _
  exact hU.coeFn_toLp

private theorem axialTranslationJet_weakDerivative (hc : Continuous h) :
    WeakDerivative volume (liftedTube h) (liftField L (axialTranslationJet hc).fst)
      (fun x ↦ gradientOperator (liftField L (axialTranslationJet hc).snd x)) := by
  intro e ψ hψ hψK hψU
  let K := tsupport ψ
  let u := liftField L (axialTranslationJet hc).fst
  let D := fun x ↦ gradientOperator (liftField L (axialTranslationJet hc).snd x)
  let hProjection := quasiMeasurePreserving_periodicProjection_compact hc hψK hψU
  have hU : u =ᵐ[volume.restrict K] fun _ ↦ axialUnit :=
    hProjection.ae_eq_comp (axialTranslationJet_fst_ae hc)
  have hG := hProjection.ae_eq_comp (Lp.coeFn_zero FrobeniusGradient 2 (tubeMeasure h))
  have hD : D =ᵐ[volume.restrict K] (fun _ ↦ 0) :=
    hG.mono fun _ hx ↦ (congrArg gradientOperator hx).trans (map_zero gradientOperator)
  have hConst := weakDerivative_fderiv (μ := volume) (Ω := K)
    (u := fun _ : Cartesian ↦ axialUnit) contDiff_const
  have hConstDerivative : fderiv ℝ (fun _ : Cartesian ↦ axialUnit) =
      fun _ : Cartesian ↦ (0 : Cartesian →L[ℝ] Cartesian) := by
    funext x
    exact fderiv_const_apply axialUnit
  rw [hConstDerivative] at hConst
  have hWeak := weakDerivative_congr hConst hU.symm hD.symm
  have hTest := hWeak e ψ hψ hψK (Subset.rfl : tsupport ψ ⊆ K)
  have hValue (x : Cartesian) (hx : x ∉ K) : fderiv ℝ ψ x e • u x = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hx]
    simp
  have hGradient (x : Cartesian) (hx : x ∉ K) : ψ x • D x e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hValue,
    setIntegral_eq_integral_of_forall_compl_eq_zero hGradient] at hTest
  change (∫ x in liftedTube h, fderiv ℝ ψ x e • u x) =
    -(∫ x in liftedTube h, ψ x • D x e)
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hValue x fun hx' ↦ hx (hψU hx')),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ hGradient x fun hx' ↦ hx (hψU hx'))]

/-- The unit axial translation in the periodic H¹ graph. -/
def periodicAxialTranslation (hc : Continuous h) : periodicH1Graph hc :=
  ⟨axialTranslationJet hc, axialTranslationJet_weakDerivative hc⟩

@[simp] theorem periodicAxialTranslation_snd (hc : Continuous h) :
    ((periodicAxialTranslation hc : periodicH1Graph hc) : PeriodicSobolevJet h).snd = 0 := rfl

/-- The unnormalized axial integral from the augmented traction problem. -/
def periodicAxialIntegral (hc : Continuous h) : periodicH1Graph hc →L[ℝ] ℝ :=
  letI : IsFiniteMeasure (tubeMeasure h) := isFiniteMeasure_restrict_periodicTube hc
  (l2IntegralCLM (tubeMeasure h)).comp (((EuclideanSpace.proj (2 : Fin 3)).compLpL 2
    (tubeMeasure h)).comp ((WithLp.fstL 2 ℝ _ _).comp (periodicH1Graph hc).subtypeL))

theorem periodicAxialIntegral_apply (hc : Continuous h) (w : periodicH1Graph hc) :
    periodicAxialIntegral hc w = ∫ x in tube h, (w : PeriodicSobolevJet h).fst x 2 := by
  let : IsFiniteMeasure (tubeMeasure h) := isFiniteMeasure_restrict_periodicTube hc
  let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  change l2IntegralCLM (tubeMeasure h)
    ((P.compLpL 2 (tubeMeasure h)) (w : PeriodicSobolevJet h).fst) = _
  rw [l2IntegralCLM_apply]
  exact integral_congr_ae (P.coeFn_compLpL (w : PeriodicSobolevJet h).fst)

theorem periodicAxialIntegral_periodicAxialTranslation (hc : Continuous h) :
    periodicAxialIntegral hc (periodicAxialTranslation hc) = (tubeMeasure h).real univ := by
  have hA : (fun x ↦ (axialTranslationJet hc).fst x 2) =ᵐ[tubeMeasure h] fun _ ↦ (1 : ℝ) :=
    (axialTranslationJet_fst_ae hc).mono fun x hx ↦ by
      change (axialTranslationJet hc).fst x = axialUnit at hx
      change (axialTranslationJet hc).fst x 2 = 1
      rw [hx]
      simp [axialUnit]
  rw [periodicAxialIntegral_apply]
  change (∫ x in tube h, (axialTranslationJet hc).fst x 2) = _
  rw [integral_congr_ae hA, integral_const, smul_eq_mul, mul_one]

end

end DropFormation.Manuscript.AppA.Lemma01PeriodicAxialMode
