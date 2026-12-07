import DropFormation.Manuscript.S07.Lemma02PeriodicWallPolar
import DropFormation.Manuscript.S07.Lemma02PeriodicWallMeasure
import DropFormation.Manuscript.AppA.Lemma02ChartCoefficients
import DropFormation.Manuscript.AppA.Lemma03FiberIntegral
import DropFormation.Manuscript.AppA.Lemma03WeakUniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# The physical one-period trace for Lemma 7.2

In radial coordinates the volume measure has the radial factor s ds.
Integrating the radial derivative of s squared times the velocity gives
the boundary value at s = 1. The bounded fiber integral from Lemma A.3
extends this formula to the periodic weak jet.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace DropFormation.Manuscript.S07.Lemma02PeriodicWallRadialTrace

open AppA.Lemma01PeriodicGraph AppA.Lemma01PeriodicH1Graph
open AppA.Lemma01PeriodicMeanField AppA.Lemma01Periodization AppA.Lemma01ZeroTraceGraph
open AppA.Lemma02ChartCoefficients
open AppA.Lemma03FiberIntegral AppA.Lemma03EndExtension AppA.Lemma03PhysicalH1 AppA.Lemma03LocalMollify
open AppA.Lemma03WeakClosure AppA.Lemma03WeakUniqueness
open AppC.Prop01GraphBoundary
open Lemma02PeriodicTractionLoad Lemma02PeriodicWallMeasure Lemma02PeriodicWallPolar

noncomputable section

/-- The transverse unit vector in a radial fiber. -/
def radialDirection (θ : ℝ) : Cartesian := wallParam (fun _ => 1) θ 0

private theorem radialDirection_continuous : Continuous radialDirection := by
  unfold radialDirection wallParam
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin
  · simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

variable {L : ℝ} {h : AddCircle L → ℝ}

private def radialCoefficient (h : AddCircle L → ℝ) (q : RadialParameter) :
    FrobeniusGradient →L[ℝ] Cartesian :=
  (q.2 * liftCircle L h q.1.2) •
    ((ContinuousLinearMap.apply ℝ Cartesian (radialDirection q.1.1)).comp gradientOperator)

private theorem radialCoefficient_continuous (hc : Continuous (liftCircle L h)) :
    Continuous (radialCoefficient h) := by
  let C := (ContinuousLinearMap.compL ℝ FrobeniusGradient
    (Cartesian →L[ℝ] Cartesian) Cartesian).flip gradientOperator
  have hEval : Continuous (fun q : RadialParameter =>
      ContinuousLinearMap.apply ℝ Cartesian (radialDirection q.1.1)) :=
    (ContinuousLinearMap.apply ℝ Cartesian).continuous.comp
      (radialDirection_continuous.comp (continuous_fst.comp continuous_fst))
  exact (continuous_snd.mul (hc.comp (continuous_snd.comp continuous_fst))).smul
    (C.continuous.comp hEval)

private theorem radialPoint_on_fiber (h : AddCircle L → ℝ) (p : ℝ × ℝ) (s : ℝ) :
    radialLift h (p, s) =
      s • (liftCircle L h p.2 • radialDirection p.1) + wallParam (fun _ => 0) p.1 p.2 := by
  ext i
  fin_cases i <;>
    simp [radialLift, wallParam, radialDirection, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;> ring

private theorem hasDerivAt_radialLift (h : AddCircle L → ℝ) (p : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => radialLift h (p, t))
      (liftCircle L h p.2 • radialDirection p.1) s := by
  simpa only [radialPoint_on_fiber, id_eq, one_smul] using
    (((hasDerivAt_id s).smul_const (liftCircle L h p.2 • radialDirection p.1)).add_const
      (wallParam (fun _ => 0) p.1 p.2))

/-- The radial endpoint formula for classical functions. -/
private theorem radial_fundamental_theorem {u : Cartesian → Cartesian}
    (hu : ContDiff ℝ 1 u) (p : ℝ × ℝ) :
    (∫ s, (2 : ℝ) • u (radialLift h (p, s)) +
        (s * liftCircle L h p.2) • fderiv ℝ u (radialLift h (p, s)) (radialDirection p.1)
        ∂unitRadialMeasure) =
      u (wallParam (liftCircle L h) p.1 p.2) := by
  let g : ℝ → Cartesian := fun s =>
    (2 : ℝ) • u (radialLift h (p, s)) +
      (s * liftCircle L h p.2) • fderiv ℝ u (radialLift h (p, s)) (radialDirection p.1)
  let v : ℝ → Cartesian := fun s => s ^ (2 : ℕ) • u (radialLift h (p, s))
  have hCurve : Continuous (fun s : ℝ => radialLift h (p, s)) :=
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_radialLift h p s).continuousAt)
  have hD : Continuous (fun s : ℝ =>
      fderiv ℝ u (radialLift h (p, s)) (radialDirection p.1)) :=
    ((hu.continuous_fderiv (by simp)).comp hCurve).clm_apply continuous_const
  have hU : Continuous (fun s : ℝ => u (radialLift h (p, s))) := hu.continuous.comp hCurve
  have hA : Continuous (fun s : ℝ => s * liftCircle L h p.2) :=
    continuous_id.mul_const _
  have hG : Continuous g := (hU.const_smul (2 : ℝ)).add (hA.smul hD)
  have hV (s : ℝ) : HasDerivAt v (s • g s) s := by
    have hInner := ((hu.differentiable_one _).hasFDerivAt).comp_hasDerivAt s
      (hasDerivAt_radialLift h p s)
    have hProduct := ((hasDerivAt_id s).pow (2 : ℕ)).smul hInner
    apply hProduct.congr_deriv
    simp [g, map_smul, smul_add, smul_smul]
    module
  have hAtOne : v 1 = u (wallParam (liftCircle L h) p.1 p.2) := by
    simp [v, radialLift]
  have hAtZero : v 0 = 0 := by simp [v]
  change (∫ s, g s ∂unitRadialMeasure) = _
  unfold unitRadialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.measurable_ofReal.aemeasurable :
      AEMeasurable ENNReal.ofReal (volume.restrict (Ioc (0 : ℝ) 1)))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ s in Ioc (0 : ℝ) 1, s • g s := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      rw [ENNReal.toReal_ofReal hs.1.le]
    _ = ∫ s in (0 : ℝ)..1, s • g s := (intervalIntegral.integral_of_le zero_le_one).symm
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hV s)
        ((continuous_id.smul hG).intervalIntegrable 0 1), hAtOne, hAtZero, sub_zero]

private instance unitRadialMeasure_finite : IsFiniteMeasure unitRadialMeasure := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hLe : unitRadialMeasure ≤ μ := by
    unfold unitRadialMeasure
    change μ.withDensity ENNReal.ofReal ≤ μ
    calc
      _ ≤ μ.withDensity 1 := by
        refine withDensity_mono ?_
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
        exact (ENNReal.ofReal_le_ofReal hs.2).trans_eq ENNReal.ofReal_one
      _ = _ := withDensity_one
  exact isFiniteMeasure_of_le μ hLe

private abbrev radialProductMeasure (h : AddCircle L → ℝ) : Measure RadialParameter :=
  (radialBaseMeasure h).prod unitRadialMeasure

private theorem ae_radialCoefficient_le (hc : Continuous (liftCircle L h))
    [SFinite (radialBaseMeasure h)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ q ∂radialProductMeasure h, ‖radialCoefficient h q‖ ≤ C := by
  let K : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc 0 L
  let S : Set RadialParameter := K ×ˢ Icc (0 : ℝ) 1
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (radialCoefficient_continuous hc).continuousOn
  have hθ : ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi)),
      θ ∈ Icc 0 (2 * Real.pi) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hθ => Ioc_subset_Icc_self hθ
  have hz : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ico 0 L), z ∈ Icc 0 L :=
    (ae_restrict_mem measurableSet_Ico).mono fun _ hz => Ico_subset_Icc_self hz
  have hBase : ∀ᵐ p ∂radialBaseMeasure h, p ∈ K := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    change ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod
      ((volume : Measure ℝ).restrict (Ico 0 L)), p ∈ K
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hθ,
      Measure.quasiMeasurePreserving_snd.ae hz] with p hpθ hpz
    exact ⟨hpθ, hpz⟩
  have hRadial : ∀ᵐ s ∂unitRadialMeasure, s ∈ Icc (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBase,
    Measure.quasiMeasurePreserving_snd.ae hRadial] with q hq₁ hq₂
  exact (hC q ⟨hq₁, hq₂⟩).trans (le_max_left _ _)

variable [Fact (0 < L)]

/-- The covering cell is bounded, so a continuous physical derivative has
finite L² norm there. -/
private theorem memLp_fundamental_continuous {E : Type*} [NormedAddCommGroup E]
    {f : Cartesian → E} (hf : Continuous f) (hc : Continuous h)
    (hh : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) :
    MemLp f 2 (volume.restrict (fundamentalTube h)) := by
  obtain ⟨B, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hh.continuousOn
  let M := max B 0 + L
  have hCell (x : Cartesian) (hx : x ∈ fundamentalTube h) :
      x ∈ Metric.closedBall (0 : Cartesian) M := by
    have hz : x 2 ∈ Ico (0 : ℝ) L := hx.2
    have hR := hB₀ (x 2) (Ico_subset_Icc_self hz)
    have hPos : 0 < liftCircle L h (x 2) := hp _
    have hTube := (mem_tube_iff hPos).1 hx.1
    have hV : x 0 ^ 2 + x 1 ^ 2 < liftCircle L h (x 2) ^ 2 := hTube
    have hH : liftCircle L h (x 2) ≤ max B 0 :=
      (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hR :
        |liftCircle L h (x 2)| ≤ B).trans (le_max_left _ _))
    have hL : 0 < L := Fact.out
    have hSq₁ := (sq_le_sq₀ hPos.le (le_max_right B 0)).2 hH
    have hSq₂ := (sq_le_sq₀ hz.1 hL.le).2 hz.2.le
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [M]; positivity : 0 ≤ M)).1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    dsimp [M]
    linarith only [hV.le, hSq₁, hSq₂, mul_nonneg (le_max_right B 0) hL.le,
      show (max B 0 + L) ^ 2 =
          (max B 0) ^ 2 + L ^ 2 + 2 * (max B 0 * L) by ring]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Cartesian) M).exists_bound_of_continuousOn
    hf.continuousOn
  let : IsFiniteMeasure (volume.restrict (tube h)) := isFiniteMeasure_restrict_periodicTube hc
  have hMP := measurePreserving_periodicProjection_tube hc
  let : IsFiniteMeasure ((volume : Measure Cartesian).restrict (fundamentalTube h)) := by
    refine ⟨?_⟩
    have hEq := hMP.measure_preimage (s := (Set.univ : Set (PeriodicSpace L)))
      MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ] at hEq
    rw [hEq]
    exact measure_lt_top _ _
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hc)] with x hx
  exact hC x (hCell x hx)

/-- The physical weak derivative equals the classical derivative on the
covering cell whenever the value class has a C¹ representative. -/
private theorem periodicGradient_ae_classical (hc : Continuous h)
    (hh : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (w : periodicH1Graph hc) {u : PeriodicSpace L → Cartesian}
    (hu : ContDiff ℝ 1 (liftField L u))
    (hRep : ⇑(w : PeriodicSobolevJet h).fst =ᵐ[volume.restrict (tube h)] u) :
    (fun x => gradientOperator (liftField L (w : PeriodicSobolevJet h).snd x))
      =ᵐ[volume.restrict (fundamentalTube h)] fderiv ℝ (liftField L u) := by
  let D : Cartesian → Cartesian →L[ℝ] Cartesian :=
    fun x => gradientOperator (liftField L (w : PeriodicSobolevJet h).snd x)
  let hMP := measurePreserving_periodicProjection_tube hc
  have hD : MemLp D 2 (volume.restrict (fundamentalTube h)) :=
    gradientOperator.comp_memLp' ((Lp.memLp (w : PeriodicSobolevJet h).snd).comp_measurePreserving hMP)
  have hR : liftField L (w : PeriodicSobolevJet h).fst
      =ᵐ[volume.restrict (fundamentalTube h)] liftField L u :=
    hMP.quasiMeasurePreserving.ae_eq_comp hRep
  have hClassical : MemLp (fderiv ℝ (liftField L u)) 2 (volume.restrict (fundamentalTube h)) :=
    memLp_fundamental_continuous (hu.continuous_fderiv (by simp)) hc hh hp
  have hWD := weakDerivative_restrict (inter_subset_left : cutTube h ⊆ liftedTube h)
    (periodicH1Graph_weakDerivative hc w)
  have hR' : liftField L (w : PeriodicSobolevJet h).fst
      =ᵐ[volume.restrict (cutTube h)] liftField L u := by
    rwa [restrict_cutTube_eq_fundamentalTube]
  have hWD' : WeakDerivative volume (cutTube h) (liftField L u) D :=
    weakDerivative_congr hWD hR' EventuallyEq.rfl
  rw [← restrict_cutTube_eq_fundamentalTube h] at hD hClassical ⊢
  exact weakDerivative_unique (isOpen_cutTube hc) hWD' (weakDerivative_fderiv hu) hD hClassical

private def pullRadialLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hMP : MeasurePreserving (radialPoint h) (radialProductMeasure h) (volume.restrict (tube h))) :
    Lp E 2 (volume.restrict (tube h)) →L[ℝ] Lp E 2 (radialProductMeasure h) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (radialPoint h) hMP).toContinuousLinearMap

private def radialIntegrand (hc : Continuous (liftCircle L h))
    (hMP : MeasurePreserving (radialPoint h) (radialProductMeasure h) (volume.restrict (tube h)))
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ᵐ q ∂radialProductMeasure h, ‖radialCoefficient h q‖ ≤ C) :
    PeriodicSobolevJet h →L[ℝ] Lp Cartesian 2 (radialProductMeasure h) :=
  (2 : ℝ) • ((pullRadialLp hMP).comp (WithLp.fstL 2 ℝ _ _)) +
    (coefficientLp (radialCoefficient h) (radialCoefficient_continuous hc).aestronglyMeasurable hC hB).comp
      ((pullRadialLp hMP).comp (WithLp.sndL 2 ℝ _ _))

/-- The radial derivative of the quadratically weighted velocity, measured
against the radial volume factor. -/
def radialJetValue (w : PeriodicSobolevJet h) (q : RadialParameter) : Cartesian :=
  (2 : ℝ) • w.fst (radialPoint h q) +
    (q.2 * liftCircle L h q.1.2) • gradientOperator (w.snd (radialPoint h q)) (radialDirection q.1.1)

/-- The integral formula for the physical wall trace of a weak jet. -/
def radialTraceValue (w : PeriodicSobolevJet h) (p : WallParameter) : Cartesian :=
  ∫ s, radialJetValue w (p, s) ∂unitRadialMeasure

private theorem radialIntegrand_ae (hc : Continuous (liftCircle L h))
    (hMP : MeasurePreserving (radialPoint h) (radialProductMeasure h) (volume.restrict (tube h)))
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ᵐ q ∂radialProductMeasure h, ‖radialCoefficient h q‖ ≤ C)
    (w : PeriodicSobolevJet h) :
    radialIntegrand hc hMP hC hB w =ᵐ[radialProductMeasure h] radialJetValue w := by
  let U := pullRadialLp hMP w.fst
  let D := pullRadialLp hMP w.snd
  let E := coefficientLp (radialCoefficient h) (radialCoefficient_continuous hc).aestronglyMeasurable hC hB
  have hU : U =ᵐ[radialProductMeasure h] w.fst ∘ radialPoint h :=
    Lp.coeFn_compMeasurePreserving w.fst hMP
  have hD : D =ᵐ[radialProductMeasure h] w.snd ∘ radialPoint h :=
    Lp.coeFn_compMeasurePreserving w.snd hMP
  have hE : E D =ᵐ[radialProductMeasure h] fun q => radialCoefficient h q (D q) :=
    coeFn_coefficientLp (radialCoefficient h)
      (radialCoefficient_continuous hc).aestronglyMeasurable hC hB D
  change ((2 : ℝ) • U + E D : Lp Cartesian 2 (radialProductMeasure h)) =ᵐ[_] _
  filter_upwards [hU, hD, hE, Lp.coeFn_add ((2 : ℝ) • U) (E D), Lp.coeFn_smul (2 : ℝ) U]
    with q hUq hDq hEq hAdd hSmul
  rw [hAdd, Pi.add_apply, hSmul, Pi.smul_apply, hUq, hEq, hDq]
  rfl

set_option maxHeartbeats 800000 in
/-- The bounded trace on the entire periodic weak H¹ graph. Its boundary
representative uses the physical, unnormalized wall measure. -/
theorem exists_periodicWallTrace (hc : Continuous h)
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z) :
    ∃ T : PeriodicWallTrace hc, ∀ w : periodicH1Graph hc,
      T.trace w =ᵐ[periodicWallMeasure h] radialTraceValue (w : PeriodicSobolevJet h) := by
  let : IsFiniteMeasure (radialBaseMeasure h) := isFiniteMeasure_radialBase hh.continuous
  let hMP := measurePreserving_radialPoint hc hh hp
  obtain ⟨C, hC, hB⟩ := ae_radialCoefficient_le hh.continuous
  obtain ⟨A, _, hWall⟩ := exists_periodicWallMeasure_le_radialBase hh hp
  let R := radialIntegrand hh.continuous hMP hC hB
  let F := fiberIntegral (F := Cartesian) (μ := radialBaseMeasure h) (ν := unitRadialMeasure)
  let I := Lp.LpToLpOfMeasureLeSMul (E := Cartesian) (p := 2) ENNReal.ofReal_ne_top hWall
  let Trace := I.comp (F.comp (R.comp (periodicH1Graph hc).subtypeL))
  have hAC := Measure.absolutelyContinuous_of_le_smul hWall
  have hTrace (w : periodicH1Graph hc) :
      Trace w =ᵐ[periodicWallMeasure h] radialTraceValue (w : PeriodicSobolevJet h) := by
    let x : PeriodicSobolevJet h := w
    have hIncl : Trace w =ᵐ[periodicWallMeasure h] F (R x) :=
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hWall (F (R x))
    refine hIncl.trans (hAC.ae_eq ?_)
    filter_upwards [fiberIntegral_ae (R x),
      Measure.ae_ae_of_ae_prod (radialIntegrand_ae hh.continuous hMP hC hB x)] with p hpEval hpJet
    exact hpEval.trans (integral_congr_ae hpJet)
  refine ⟨⟨Trace, ?_⟩, hTrace⟩
  intro w u hu hRep
  let x : PeriodicSobolevJet h := w
  have hRepRadial := hMP.quasiMeasurePreserving.ae_eq_comp hRep
  have hGrad := (measurePreserving_radialLift hh hp).quasiMeasurePreserving.ae_eq_comp
    (periodicGradient_ae_classical hc hh.continuous hp w hu hRep)
  have hIntegrand : radialJetValue x =ᵐ[radialProductMeasure h] fun q =>
      (2 : ℝ) • liftField L u (radialLift h q) +
        (q.2 * liftCircle L h q.1.2) •
          fderiv ℝ (liftField L u) (radialLift h q) (radialDirection q.1.1) := by
    filter_upwards [hRepRadial, hGrad] with q hV hD
    change x.fst (radialPoint h q) = u (radialPoint h q) at hV
    change gradientOperator (x.snd (radialPoint h q)) =
      fderiv ℝ (liftField L u) (radialLift h q) at hD
    rw [radialJetValue, hV, hD]
    rfl
  refine (hTrace w).trans (hAC.ae_eq ?_)
  filter_upwards [Measure.ae_ae_of_ae_prod hIntegrand] with p hpJet
  rw [radialTraceValue, integral_congr_ae hpJet, radial_fundamental_theorem hu]
  rfl

/-- The physical wall trace constructed in the radial coordinates. -/
def periodicWallTrace (hc : Continuous h)
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z) : PeriodicWallTrace hc :=
  Classical.choose (exists_periodicWallTrace hc hh hp)

theorem periodicWallTrace_ae (hc : Continuous h)
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z) (w : periodicH1Graph hc) :
    (periodicWallTrace hc hh hp).trace w =ᵐ[periodicWallMeasure h]
      radialTraceValue (w : PeriodicSobolevJet h) :=
  Classical.choose_spec (exists_periodicWallTrace hc hh hp) w

end

end DropFormation.Manuscript.S07.Lemma02PeriodicWallRadialTrace
