import DropFormation.Manuscript.AppA.Lemma01MeanZeroDensity
import DropFormation.Manuscript.AppA.Lemma01PiolaDensity
import DropFormation.Manuscript.AppA.Lemma01PeriodicInverse
import DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
import DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S02.Prop01Normalization
import DropFormation.Manuscript.S07.Lemma02ActualPeriodicWeakInverse
import DropFormation.Manuscript.S07.Lemma02ClassicalWeak
import DropFormation.Manuscript.S07.Lemma02HolderBridge

/-!
# Continuity of tension along `C([0, tb]; c^{3,α_*})` classical Stokes evolutions

Used in Lemma F.4 (`AppF.Lemma04`) to supply `Measurable T` without assuming
Lemma 7.2 (`S07.Lemma02Statement.statement`).

By `forceBalance`, `tension 1 1 h u π t` equals the period-averaged bulk axial
stress plus the capillary perimeter term. Extending `stress_ibp_on_fundamentalTube`
to `periodicH1Graph` by smooth periodic approximation and pulling `(u t, π t)`
back to `(u t₀, π t₀)` via the radial chart `graphChart`, Neumann absorption on
the fixed weak inverse (`exists_periodicWeakTractionInverse`) yields `H¹ × L²`
continuity and hence `ContinuousOn (tension 1 1 h u π) D`.
-/

namespace DropFormation.Manuscript.AppF.Lemma04TensionTime

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology
open DropFormation.Manuscript.S02.Prop01 (force tension)
open DropFormation.Manuscript.S02.Prop01Balance (axialForce axialSectionIntegral axialStressColumn sectionPoint)
open DropFormation.Manuscript.S02.Prop01Normalization
open DropFormation.Manuscript.AppA.Lemma01JetIdentity (gradientTrace gradientTrace_apply)
open DropFormation.Manuscript.AppA.Lemma01MeanZeroDensity (normalizedBallBump normalizedBallBump_spec l2IntegralCLM)
open DropFormation.Manuscript.AppA.Lemma01Piola (jacobian)
open DropFormation.Manuscript.AppA.Lemma01PiolaDensity (quasiMeasurePreserving_chart)
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.AppA.Lemma01PeriodicInverse
open DropFormation.Manuscript.AppA.Lemma01Periodization
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
  (FrobeniusGradient gradientEntries gradientEntries_apply)
open DropFormation.Manuscript.AppA.Lemma03EndExtension (weakDerivative_restrict)
open DropFormation.Manuscript.AppA.Lemma03LocalMollify
  (WeakDerivative WeakDirectionalDerivative mollify contDiff_mollify fderiv_mollify_eq)
open DropFormation.Manuscript.AppA.Lemma03MollifierConvergence (tendsto_eLpNorm_mollify_sub)
open DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
  (cartesianFrobenius cartesianFrobenius_sq_le_three_opNorm_sq)
open DropFormation.Manuscript.AppA.Lemma03PhysicalH1 (weakDerivative_congr)
open DropFormation.Manuscript.AppA.Lemma05Statement (l2Norm)
open DropFormation.Manuscript.AppC.Prop01GraphBoundary (normalFactor normalFactor_pos wallParam)
open DropFormation.Manuscript.AppC.Prop01GraphChange
  (graphChart graphChart_contDiff graphChart_symm_contDiff hasFDerivAt_graphChart
    differential inverseDifferential differential_comp_inverse inverse_comp_differential
    integral_graphChart radialDifferential radialMap)
open DropFormation.Manuscript.S07.Lemma02ActualPeriodicWeakInverse (exists_actualPeriodicWeakInverse)
open DropFormation.Manuscript.S07.Lemma02ClassicalWeak
  (stress_ibp_on_fundamentalTube integral_fundamentalTube_eq_cylMap cylMap
    velocityO2EquivariantOn_of_axisymmetric_swirlFree_closure_tube weakDerivative_of_contDiffOn)
open DropFormation.Manuscript.S07.Lemma02HolderBridge
  (l2Norm_fundamentalTube_eq_lp smoothPeriodic_mem_periodicH1Graph
    tubeWallPairing_eq_integral_periodicWallMeasure)
open DropFormation.Manuscript.S07.Lemma02PeriodicAveraging
open DropFormation.Manuscript.S07.Lemma02PeriodicEquivariantKorn
open DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalAveraging
open DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalFields
open DropFormation.Manuscript.S07.Lemma02PeriodicPhysicalWeakTraction
open DropFormation.Manuscript.S07.Lemma02PeriodicStrain
open DropFormation.Manuscript.S07.Lemma02PeriodicTractionLoad
open DropFormation.Manuscript.S07.Lemma02PeriodicWallMeasure
open DropFormation.Manuscript.S07.Lemma02PeriodicWallRadialTrace
open DropFormation.Manuscript.S07.Lemma02PeriodicWeakTraction

noncomputable section

section GeometryHelpers

private theorem isClosed_liftedClosedTube_of_continuous {L : ℝ} {h : AddCircle L → ℝ} :
    IsClosed (liftedClosedTube h) :=
  isClosed_closure.preimage (continuous_periodicProjection L)

private theorem norm_le_of_mem_fundamentalTube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {M : ℝ} (hM : ∀ z, ‖liftCircle L h z‖ ≤ M) {y : Cartesian} (hy : y ∈ fundamentalTube h) :
    ‖y‖ ≤ |M| + L := by
  have hL : (0 : ℝ) < L := Fact.out
  have hHy : ‖WithLp.toLp 2 ![y 0, y 1]‖ < liftCircle L h (y 2) := hy.1
  have h1 : |liftCircle L h (y 2)| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM (y 2)
  have hBnd : liftCircle L h (y 2) ≤ |M| := (le_abs_self _).trans (h1.trans (le_abs_self M))
  have hy01 : y 0 ^ 2 + y 1 ^ 2 ≤ |M| ^ 2 := by
    have hlt : ‖WithLp.toLp 2 ![y 0, y 1]‖ ≤ |M| := (hHy.trans_le hBnd).le
    have hsq := (sq_le_sq₀ (norm_nonneg _) (abs_nonneg M)).mpr hlt
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hsq
  have hy2 : |y 2| ≤ L := by rw [abs_of_nonneg hy.2.1]; exact hy.2.2.le
  have hTot : ‖y‖ ^ 2 ≤ (|M| + L) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h2sq : y 2 ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs (y 2)]
      exact (sq_le_sq₀ (abs_nonneg (y 2)) hL.le).2 hy2
    nlinarith [abs_nonneg M, hL.le]
  exact le_of_sq_le_sq hTot (by positivity)

private theorem isCompact_closure_fundamentalTube {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : Continuous h) :
    IsCompact (closure (fundamentalTube h)) := by
  have hL : (0 : ℝ) < L := Fact.out
  obtain ⟨M, hM⟩ := ((liftCircle_periodic h).isBounded_of_continuous hL.ne'
    (hh.comp continuous_quotient_mk')).exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
  refine (Metric.isBounded_iff_subset_ball 0).2 ⟨|M| + L + 1, fun x hx => ?_⟩
  have hxSub : fundamentalTube h ⊆ Metric.closedBall 0 (|M| + L) := fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_mem_fundamentalTube (fun z => hM _ (mem_range_self z)) hy
  have hxCl := closure_minimal hxSub Metric.isClosed_closedBall hx
  rw [Metric.mem_closedBall, dist_zero_right] at hxCl
  rw [Metric.mem_ball, dist_zero_right]
  linarith

private def axialShiftVec (L : ℝ) : Cartesian :=
  WithLp.toLp 2 ![0, 0, L]

private theorem periodicProjection_add_axialShiftVec {L : ℝ} (x : Cartesian) :
    periodicProjection L (x + axialShiftVec L) = periodicProjection L x := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp [periodicProjection, axialShiftVec]
  · change ((x 2 + L : ℝ) : AddCircle L) = (x 2 : AddCircle L)
    exact QuotientAddGroup.eq.mpr ⟨-1, by simp⟩

private theorem liftField_add_axialShiftVec {L : ℝ} {E : Type*} (f : PeriodicSpace L → E)
    (x : Cartesian) : liftField L f (x + axialShiftVec L) = liftField L f x := by
  simp only [liftField, Function.comp_apply, periodicProjection_add_axialShiftVec]

private noncomputable def periodicOfLift {L : ℝ} (F : Cartesian → Cartesian)
    (hPer : ∀ x, F (x + axialShiftVec L) = F x) : PeriodicSpace L → Cartesian :=
  fun q => Quotient.liftOn q.2 (fun z => F (WithLp.toLp 2 ![q.1 0, q.1 1, z]))
    (fun a b hab => by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
      have hDiff : ∀ n : ℤ, ∀ y : Cartesian, F (y + (n : ℝ) • axialShiftVec L) = F y := by
        intro n
        induction n using Int.induction_on with
        | zero => intro y; simp
        | succ n ih =>
          intro y
          have h1 : y + ((n + 1 : ℤ) : ℝ) • axialShiftVec L =
              (y + ((n : ℤ) : ℝ) • axialShiftVec L) + axialShiftVec L := by
            rw [Int.cast_add, Int.cast_one, add_smul, one_smul, add_assoc]
          rw [h1, hPer, ih]
        | pred n ih =>
          intro y
          have h1 : (y + ((-n - 1 : ℤ) : ℝ) • axialShiftVec L) + axialShiftVec L =
              y + ((-n : ℤ) : ℝ) • axialShiftVec L := by
            ext i; fin_cases i
            · simp [axialShiftVec]
            · simp [axialShiftVec]
            · simp [axialShiftVec]; ring
          rw [← ih y, ← h1, hPer]
      have hEq : WithLp.toLp 2 ![q.1 0, q.1 1, b] =
          WithLp.toLp 2 ![q.1 0, q.1 1, a] + (k : ℝ) • axialShiftVec L := by
        have hk' : (k : ℝ) * L = -a + b := by
          simpa only [zsmul_eq_mul] using hk
        ext i; fin_cases i
        · simp [axialShiftVec]
        · simp [axialShiftVec]
        · simp [axialShiftVec]; linarith
      rw [hEq, hDiff k])

private theorem liftField_periodicOfLift {L : ℝ} {F : Cartesian → Cartesian}
    (hPer : ∀ x, F (x + axialShiftVec L) = F x) (x : Cartesian) :
    liftField L (periodicOfLift F hPer) x = F x := by
  have h0 : liftField L (periodicOfLift F hPer) x =
      F (WithLp.toLp 2 ![x 0, x 1, x 2]) := rfl
  rw [h0]
  exact congrArg F (by ext i; fin_cases i <;> rfl)

end GeometryHelpers

section Fubini

private noncomputable def axialTransverseMap : Cartesian ≃ᵐ ℝ × Transverse :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem measurePreserving_axialTransverseMap : MeasurePreserving axialTransverseMap := by
  have hprod :
      MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact hprod.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

private theorem axialTransverseMap_fst (x : Cartesian) : (axialTransverseMap x).1 = x 2 := rfl

private theorem axialTransverseMap_snd (x : Cartesian) :
    (axialTransverseMap x).2 = WithLp.toLp 2 ![x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

private theorem axialTransverseMap_symm_eq (z : ℝ) (x : Transverse) :
    axialTransverseMap.symm (z, x) = sectionPoint x z := by
  have hFst : (axialTransverseMap.symm (z, x)) 2 = z := by
    rw [← axialTransverseMap_fst, axialTransverseMap.apply_symm_apply]
  have hSnd : WithLp.toLp 2 ![(axialTransverseMap.symm (z, x)) 0,
      (axialTransverseMap.symm (z, x)) 1] = x := by
    rw [← axialTransverseMap_snd, axialTransverseMap.apply_symm_apply]
  ext i
  fin_cases i
  · exact congrFun (congrArg WithLp.ofLp hSnd) 0
  · exact congrFun (congrArg WithLp.ofLp hSnd) 1
  · exact hFst

private theorem mem_fundamentalTube_axialTransverseMap_symm_iff {L : ℝ}
    (h : AddCircle L → ℝ) (z : ℝ) (x : Transverse) :
    axialTransverseMap.symm (z, x) ∈ fundamentalTube h ↔
      z ∈ Ico 0 L ∧ x ∈ Metric.ball 0 (liftCircle L h z) := by
  rw [axialTransverseMap_symm_eq]
  change (periodicProjection L (sectionPoint x z) ∈ tube h ∧
      (sectionPoint x z) 2 ∈ Ico 0 L) ↔ _
  have hProj : periodicProjection L (sectionPoint x z) = (x, (z : AddCircle L)) := by
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  have hTwo : (sectionPoint x z) 2 = z := rfl
  rw [hProj, hTwo, and_comm]
  simp only [tube, liftCircle, mem_ofPred_eq, Metric.mem_ball, dist_zero_right]

/-- Integrating any `axialSectionIntegral` over one axial period equals the bulk integral over
`fundamentalTube h`. -/
theorem integral_axialSectionIntegral_eq_fundamentalTube {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : Continuous h) {v : Cartesian → Cartesian}
    (hv : ContinuousOn v (liftedClosedTube h)) :
    (∫ z in (0 : ℝ)..L, axialSectionIntegral h v z) =
      ∫ x in fundamentalTube h, v x 2 := by
  let f : Cartesian → ℝ := fun x => v x 2
  let g : Cartesian → ℝ := (fundamentalTube h).indicator f
  let G : ℝ × Transverse → ℝ := g ∘ axialTransverseMap.symm
  let Q : ℝ → ℝ := fun z => axialSectionIntegral h v z
  have hL : (0 : ℝ) < L := Fact.out
  have hcell : MeasurableSet (fundamentalTube h) := measurableSet_fundamentalTube hh
  have hComp : IsCompact (closure (fundamentalTube h)) := isCompact_closure_fundamentalTube hh
  have hSubCl : fundamentalTube h ⊆ liftedClosedTube h := fun _ hx => subset_closure hx.1
  have hClosSub : closure (fundamentalTube h) ⊆ liftedClosedTube h :=
    closure_minimal hSubCl isClosed_liftedClosedTube_of_continuous
  have hfInt : IntegrableOn f (fundamentalTube h) := by
    have hfCont : ContinuousOn f (closure (fundamentalTube h)) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn (hv.mono hClosSub)
    exact (hfCont.integrableOn_compact hComp).mono_set subset_closure
  have hg : Integrable g := (integrable_indicator_iff hcell).2 hfInt
  have hpres := measurePreserving_axialTransverseMap.symm axialTransverseMap
  have hG : Integrable G := hpres.integrable_comp_of_integrable hg
  have hSlice (z : ℝ) : (∫ x : Transverse, G (z, x)) = (Ico 0 L).indicator Q z := by
    by_cases hz : z ∈ Ico 0 L
    · rw [indicator_of_mem hz, show Q z = ∫ x in Metric.ball (0 : Transverse) (liftCircle L h z),
          v (sectionPoint x z) 2 from rfl, ← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change g (axialTransverseMap.symm (z, x)) = _
      by_cases hx : x ∈ Metric.ball (0 : Transverse) (liftCircle L h z)
      · have hzx := (mem_fundamentalTube_axialTransverseMap_symm_iff h z x).2 ⟨hz, hx⟩
        rw [show g = (fundamentalTube h).indicator f from rfl, indicator_of_mem hzx,
          indicator_of_mem hx, axialTransverseMap_symm_eq]
      · have hzx : axialTransverseMap.symm (z, x) ∉ fundamentalTube h :=
          fun hmem => hx ((mem_fundamentalTube_axialTransverseMap_symm_iff h z x).1 hmem).2
        rw [show g = (fundamentalTube h).indicator f from rfl, indicator_of_notMem hzx,
          indicator_of_notMem hx]
    · rw [indicator_of_notMem hz, ← integral_zero Transverse ℝ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hzx : axialTransverseMap.symm (z, x) ∉ fundamentalTube h :=
        fun hmem => hz ((mem_fundamentalTube_axialTransverseMap_symm_iff h z x).1 hmem).1
      exact indicator_of_notMem hzx f
  change (∫ z in (0 : ℝ)..L, Q z) = ∫ x in fundamentalTube h, f x
  calc
    (∫ z in (0 : ℝ)..L, Q z) = ∫ z, (Ico 0 L).indicator Q z := by
      rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
        intervalIntegral.integral_of_le hL.le]
    _ = ∫ z, ∫ x : Transverse, G (z, x) := by simp only [hSlice]
    _ = ∫ y, G y := (integral_prod G hG).symm
    _ = ∫ x, g x := hpres.integral_comp' g
    _ = ∫ x in fundamentalTube h, f x := integral_indicator hcell

private theorem continuous_axialStressEval :
    Continuous (fun q : ℝ × (Cartesian →L[ℝ] Cartesian) =>
      stress 1 q.1 q.2 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) := by
  have hAd : Continuous (fun A : Cartesian →L[ℝ] Cartesian =>
      ContinuousLinearMap.adjoint A) := ContinuousLinearMap.adjoint.continuous
  have hStrain : Continuous (strain : (Cartesian →L[ℝ] Cartesian) →
      (Cartesian →L[ℝ] Cartesian)) := by
    change Continuous (fun A : Cartesian →L[ℝ] Cartesian =>
      (1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A))
    exact (continuous_const : Continuous fun _ : (Cartesian →L[ℝ] Cartesian) =>
      (1 / 2 : ℝ)).smul (continuous_id.add hAd)
  have hStressMap : Continuous (fun q : ℝ × (Cartesian →L[ℝ] Cartesian) =>
      stress 1 q.1 q.2) := by
    change Continuous (fun q : ℝ × (Cartesian →L[ℝ] Cartesian) =>
      (-q.1) • ContinuousLinearMap.id ℝ Cartesian + (2 * (1 : ℝ)) • strain q.2)
    exact ((continuous_fst.neg).smul continuous_const).add
      ((continuous_const : Continuous fun _ : ℝ × (Cartesian →L[ℝ] Cartesian) =>
        (2 * (1 : ℝ))).smul (hStrain.comp continuous_snd))
  exact ((ContinuousLinearMap.apply ℝ Cartesian
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).continuous).comp hStressMap

theorem tension_eq_integral_fundamentalTube {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p)
    (hForce : ∀ z : ℝ, HasDerivAt (fun x => axialForce 1 1 h u p x) 0 z) :
    tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 =
      (L * Real.pi)⁻¹ *
        ((∫ x in fundamentalTube h, axialStressColumn 1 h u p x 2) +
          (2 * Real.pi) *
            ∫ z in (0 : ℝ)..L, liftCircle L h z / normalFactor (liftCircle L h) z) := by
  have hL : (0 : ℝ) < L := Fact.out
  have hcL : Continuous (liftCircle L h) := hh.continuous
  have hc : Continuous h := continuous_coinduced_dom.mpr hcL
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc hp (hh.differentiable one_ne_zero)
  have hDuCont : ContinuousOn (fderivWithin ℝ (liftField L u) (liftedClosedTube h))
      (liftedClosedTube h) :=
    hs.velocityClosure.continuousOn_fderivWithin hUniqueCl le_rfl
  have hStressCont : ContinuousOn (axialStressColumn 1 h u p) (liftedClosedTube h) := by
    have hpCont : ContinuousOn (liftField L p) (liftedClosedTube h) := hs.pressureClosure
    have hAd : Continuous (ContinuousLinearMap.adjoint : (Cartesian →L[ℝ] Cartesian) → _) :=
      ContinuousLinearMap.adjoint.continuous
    have hStrainCont : ContinuousOn (fun x => strain (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x))
        (liftedClosedTube h) := by
      change ContinuousOn (fun x => (1 / 2 : ℝ) •
        (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x +
          ContinuousLinearMap.adjoint (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x)))
        (liftedClosedTube h)
      exact (continuousOn_const (c := (1 / 2 : ℝ))).smul (hDuCont.add (hAd.comp_continuousOn hDuCont))
    have hStressOp : ContinuousOn (fun x => stress 1 (liftField L p x)
        (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x)) (liftedClosedTube h) := by
      change ContinuousOn (fun x => (-liftField L p x) • ContinuousLinearMap.id ℝ Cartesian +
        (2 * (1 : ℝ)) • strain (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x))
        (liftedClosedTube h)
      exact ((hpCont.neg).smul (continuousOn_const (c := ContinuousLinearMap.id ℝ Cartesian))).add
        ((continuousOn_const (c := (2 * (1 : ℝ)))).smul hStrainCont)
    unfold axialStressColumn
    exact hStressOp.clm_apply (continuousOn_const (c := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  have hConst : ∀ z : ℝ, axialForce 1 1 h u p z = axialForce 1 1 h u p 0 := fun z =>
    is_const_of_deriv_eq_zero (fun x => (hForce x).differentiableAt)
      (fun x => (hForce x).deriv) z 0
  have hForceInt :
      (∫ z in (0 : ℝ)..L, axialForce 1 1 h u p z) = L * axialForce 1 1 h u p 0 := by
    rw [intervalIntegral.integral_congr (fun z _ => hConst z)]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hSecEq := integral_axialSectionIntegral_eq_fundamentalTube hc hStressCont
  have hPerimCont : Continuous (fun z : ℝ =>
      (2 * Real.pi * (1 : ℝ)) * (liftCircle L h z / normalFactor (liftCircle L h) z)) := by
    have hDen : Continuous (normalFactor (liftCircle L h)) :=
      (continuous_const.add ((hh.continuous_deriv le_rfl).pow 2)).sqrt
    exact continuous_const.mul (hcL.div hDen (fun z => (normalFactor_pos _ z).ne'))
  have hPerimInt : IntervalIntegrable (fun z : ℝ =>
      (2 * Real.pi * (1 : ℝ)) * (liftCircle L h z / normalFactor (liftCircle L h) z))
      volume 0 L :=
    hPerimCont.intervalIntegrable 0 L
  have hSecInt : IntervalIntegrable
      (axialSectionIntegral h (axialStressColumn 1 h u p)) volume 0 L := by
    have hDiffInt : IntervalIntegrable (fun z : ℝ =>
        axialForce 1 1 h u p z -
          (2 * Real.pi * (1 : ℝ)) * (liftCircle L h z / normalFactor (liftCircle L h) z))
        volume 0 L :=
      ((intervalIntegrable_const (c := axialForce 1 1 h u p 0)).congr
        (fun z _ => (hConst z).symm)).sub hPerimInt
    refine hDiffInt.congr (fun z _ => ?_)
    unfold axialForce normalFactor
    ring
  have hSplit :
      (∫ z in (0 : ℝ)..L, axialForce 1 1 h u p z) =
        (∫ z in (0 : ℝ)..L, axialSectionIntegral h (axialStressColumn 1 h u p) z) +
          ∫ z in (0 : ℝ)..L, (2 * Real.pi * (1 : ℝ)) *
            (liftCircle L h z / normalFactor (liftCircle L h) z) := by
    simpa only [axialForce, normalFactor] using intervalIntegral.integral_add hSecInt hPerimInt
  rw [hForceInt, hSecEq, intervalIntegral.integral_const_mul] at hSplit
  have hTens : tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 =
      axialForce 1 1 h u p 0 / Real.pi := rfl
  have hAF : axialForce 1 1 h u p 0 =
      Real.pi * tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 := by
    rw [hTens]
    field_simp [Real.pi_ne_zero]
  rw [hAF, mul_one] at hSplit
  field_simp [hL.ne', Real.pi_ne_zero]
  linarith only [hSplit]

end Fubini

section Density

private noncomputable def shrinkChart {lam : ℝ} (hlam : 0 < lam) : Cartesian ≃ₜ Cartesian :=
  graphChart (R := 1) zero_lt_one continuous_const (fun _ => hlam)

private theorem shrinkChart_apply {lam : ℝ} (hlam : 0 < lam) (x : Cartesian) :
    shrinkChart hlam x = radialMap (fun _ => lam) x := by
  ext i
  fin_cases i <;> simp [shrinkChart, graphChart, radialMap]

private def shrinkCLM (lam : ℝ) : Cartesian →L[ℝ] Cartesian :=
  radialDifferential lam 0 0

private theorem shrinkChart_eq_CLM {lam : ℝ} (hlam : 0 < lam) (x : Cartesian) :
    shrinkChart hlam x = shrinkCLM lam x := by
  ext i
  fin_cases i <;> simp [shrinkChart_apply, shrinkCLM, radialMap]

private theorem hasFDerivAt_shrinkChart {lam : ℝ} (hlam : 0 < lam) (x : Cartesian) :
    HasFDerivAt (shrinkChart hlam) (shrinkCLM lam) x := by
  have hEq : (shrinkChart hlam : Cartesian → Cartesian) = shrinkCLM lam :=
    funext (shrinkChart_eq_CLM hlam)
  rw [hEq]
  exact (shrinkCLM lam).hasFDerivAt

private theorem shrinkChart_symm_eq_inv {lam : ℝ} (hlam : 0 < lam) (x : Cartesian) :
    (shrinkChart hlam).symm x = shrinkCLM lam⁻¹ x := by
  ext i
  fin_cases i <;> simp [shrinkChart, graphChart, shrinkCLM, radialMap]

private theorem shrinkChart_contDiff {lam : ℝ} (hlam : 0 < lam) :
    ContDiff ℝ 1 (shrinkChart hlam) := by
  have hEq : (shrinkChart hlam : Cartesian → Cartesian) = shrinkCLM lam :=
    funext (shrinkChart_eq_CLM hlam)
  rw [hEq]
  exact (shrinkCLM lam).contDiff

private theorem shrinkChart_symm_contDiff {lam : ℝ} (hlam : 0 < lam) :
    ContDiff ℝ 1 (shrinkChart hlam).symm := by
  have hEq : ((shrinkChart hlam).symm : Cartesian → Cartesian) = shrinkCLM lam⁻¹ :=
    funext (shrinkChart_symm_eq_inv hlam)
  rw [hEq]
  exact (shrinkCLM lam⁻¹).contDiff

private theorem shrinkChart_mapsTo_liftedTube {L : ℝ} {h : AddCircle L → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    MapsTo (shrinkChart hlam) (liftedTube h) (liftedTube h) := by
  intro x hx
  change ‖WithLp.toLp 2 ![shrinkChart hlam x 0, shrinkChart hlam x 1]‖ < liftCircle L h (shrinkChart hlam x 2)
  have hx' : ‖WithLp.toLp 2 ![x 0, x 1]‖ < liftCircle L h (x 2) := hx
  have hNorm : WithLp.toLp 2 ![shrinkChart hlam x 0, shrinkChart hlam x 1] =
      lam • WithLp.toLp 2 ![x 0, x 1] := by
    ext i; fin_cases i <;> simp [shrinkChart_apply, radialMap]
  have hTwo : shrinkChart hlam x 2 = x 2 := by simp [shrinkChart_apply, radialMap]
  rw [hNorm, hTwo, norm_smul, Real.norm_of_nonneg hlam.le]
  calc
    lam * ‖WithLp.toLp 2 ![x 0, x 1]‖ ≤ 1 * ‖WithLp.toLp 2 ![x 0, x 1]‖ :=
      mul_le_mul_of_nonneg_right hlam1 (norm_nonneg _)
    _ = ‖WithLp.toLp 2 ![x 0, x 1]‖ := one_mul _
    _ < liftCircle L h (x 2) := hx'

private theorem shrinkChart_mapsTo_fundamentalTube {L : ℝ} {h : AddCircle L → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    MapsTo (shrinkChart hlam) (fundamentalTube h) (fundamentalTube h) := by
  intro x hx
  refine ⟨shrinkChart_mapsTo_liftedTube hlam hlam1 hx.1, ?_⟩
  simpa [shrinkChart_apply, radialMap] using hx.2

private theorem shrinkChart_image_expandedTube {L : ℝ} {h : AddCircle L → ℝ}
    {lam : ℝ} (hlam : 0 < lam) :
    shrinkChart hlam '' liftedTube (fun z => h z / lam) = liftedTube h := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖WithLp.toLp 2 ![x 0, x 1]‖ < liftCircle L h (x 2) / lam := hx
    change ‖WithLp.toLp 2 ![shrinkChart hlam x 0, shrinkChart hlam x 1]‖ <
      liftCircle L h (shrinkChart hlam x 2)
    have hNorm : WithLp.toLp 2 ![shrinkChart hlam x 0, shrinkChart hlam x 1] =
        lam • WithLp.toLp 2 ![x 0, x 1] := by
      ext i; fin_cases i <;> simp [shrinkChart_apply, radialMap]
    have hTwo : shrinkChart hlam x 2 = x 2 := by simp [shrinkChart_apply, radialMap]
    rw [hNorm, hTwo, norm_smul, Real.norm_of_nonneg hlam.le]
    exact (lt_div_iff₀' hlam).mp hx'
  · intro hy
    refine ⟨(shrinkChart hlam).symm y, ?_, (shrinkChart hlam).apply_symm_apply y⟩
    have hy' : ‖WithLp.toLp 2 ![y 0, y 1]‖ < liftCircle L h (y 2) := hy
    change ‖WithLp.toLp 2 ![(shrinkChart hlam).symm y 0, (shrinkChart hlam).symm y 1]‖ <
      liftCircle L h ((shrinkChart hlam).symm y 2) / lam
    have hNorm : WithLp.toLp 2 ![(shrinkChart hlam).symm y 0, (shrinkChart hlam).symm y 1] =
        lam⁻¹ • WithLp.toLp 2 ![y 0, y 1] := by
      ext i; fin_cases i <;> simp [shrinkChart_symm_eq_inv, shrinkCLM]
    have hTwo : (shrinkChart hlam).symm y 2 = y 2 := by
      simp [shrinkChart_symm_eq_inv, shrinkCLM]
    rw [hNorm, hTwo, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), inv_mul_eq_div]
    exact div_lt_div_of_pos_right hy' hlam

private theorem shrinkChart_image_expandedFundamentalTube {L : ℝ} {h : AddCircle L → ℝ}
    {lam : ℝ} (hlam : 0 < lam) :
    shrinkChart hlam '' fundamentalTube (fun z => h z / lam) = fundamentalTube h := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← shrinkChart_image_expandedTube (h := h) hlam]
      exact mem_image_of_mem _ hx.1
    · simpa [shrinkChart_apply, radialMap] using hx.2
  · intro hy
    refine ⟨(shrinkChart hlam).symm y, ⟨?_, ?_⟩, (shrinkChart hlam).apply_symm_apply y⟩
    · have hyIm : y ∈ shrinkChart hlam '' liftedTube (fun z => h z / lam) := by
        rw [shrinkChart_image_expandedTube hlam]
        exact hy.1
      rcases hyIm with ⟨x, hx, hxy⟩
      simpa [← hxy, (shrinkChart hlam).symm_apply_apply] using hx
    · simpa [shrinkChart_symm_eq_inv, shrinkCLM] using hy.2

private theorem integral_shrinkChart_preimage {lam : ℝ}
    {U : Set Cartesian} (hU : MeasurableSet U) (hlam : 0 < lam)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Cartesian → E) :
    (∫ z in shrinkChart hlam '' U, f z) = lam ^ 2 • ∫ x in U, f (shrinkChart hlam x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU
    (f' := fun _ => shrinkCLM lam) (fun x _ => (hasFDerivAt_shrinkChart hlam x).hasFDerivWithinAt)
    (shrinkChart hlam).injective.injOn f]
  have hDet : |(shrinkCLM lam).det| = lam ^ 2 := by
    change |(radialDifferential lam 0 0).det| = lam ^ 2
    rw [AppC.Prop01GraphChange.det_radialDifferential, abs_of_nonneg (sq_nonneg _)]
  simp_rw [hDet]
  exact integral_smul (lam ^ 2) _

private theorem memLp_shrink_fundamentalTube
    {lam : ℝ} (hlam : 0 < lam) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {U : Set Cartesian} (hU : MeasurableSet U)
    {g : Cartesian → G} (hg : MemLp g 2 (volume.restrict (shrinkChart hlam '' U))) :
    MemLp (fun y => g (shrinkChart hlam y)) 2 (volume.restrict U) ∧
      (∫ y in U, ‖g (shrinkChart hlam y)‖ ^ 2) =
        (lam ^ 2)⁻¹ * ∫ z in shrinkChart hlam '' U, ‖g z‖ ^ 2 := by
  let F := shrinkChart hlam
  have hF : ContDiff ℝ 1 F := by
    have hEq : (F : Cartesian → Cartesian) = shrinkCLM lam := funext (shrinkChart_eq_CLM hlam)
    rw [hEq]
    exact (shrinkCLM lam).contDiff
  have hI : ContDiff ℝ 1 F.symm := by
    have hEq : (F.symm : Cartesian → Cartesian) = shrinkCLM lam⁻¹ :=
      funext (shrinkChart_symm_eq_inv hlam)
    rw [hEq]
    exact (shrinkCLM lam⁻¹).contDiff
  have hQmp := quasiMeasurePreserving_chart F hF hI hU
  have hStrong : AEStronglyMeasurable (fun y => g (F y)) (volume.restrict U) :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving hQmp
  have hSqIm : IntegrableOn (fun z => ‖g z‖ ^ 2) (F '' U) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hPullInt : IntegrableOn (fun y => |(shrinkCLM lam).det| • ‖g (F y)‖ ^ 2) U :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU
      (fun x _ => (hasFDerivAt_shrinkChart hlam x).hasFDerivWithinAt)
      F.injective.injOn (fun z => ‖g z‖ ^ 2)).1 hSqIm
  have hDet : |(shrinkCLM lam).det| = lam ^ 2 := by
    change |(radialDifferential lam 0 0).det| = lam ^ 2
    rw [AppC.Prop01GraphChange.det_radialDifferential, abs_of_nonneg (sq_nonneg _)]
  have hLamSq : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  have hPullSq : IntegrableOn (fun y => ‖g (F y)‖ ^ 2) U := by
    have hEq : (fun y => ‖g (F y)‖ ^ 2) =
        fun y => (lam ^ 2)⁻¹ * (|(shrinkCLM lam).det| • ‖g (F y)‖ ^ 2) := by
      funext y
      rw [hDet, smul_eq_mul, inv_mul_cancel_left₀ hLamSq]
    rw [hEq]
    exact hPullInt.const_mul (lam ^ 2)⁻¹
  refine ⟨(memLp_two_iff_integrable_sq_norm hStrong).2 ?_, ?_⟩
  · simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hPullSq
  · have hEqInt := integral_shrinkChart_preimage hU hlam (fun z => ‖g z‖ ^ 2)
    rw [hEqInt, smul_eq_mul, inv_mul_cancel_left₀ hLamSq]

private theorem shrinkChart_periodic_add_axialShiftVec {L : ℝ} {lam : ℝ} (hlam : 0 < lam)
    (x : Cartesian) :
    shrinkChart hlam (x + axialShiftVec L) = shrinkChart hlam x + axialShiftVec L := by
  ext i
  fin_cases i <;> simp [shrinkChart_apply, radialMap, axialShiftVec]

private theorem weakDerivative_shrinkChart {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) {lam : ℝ} (hlam : 0 < lam) (v : periodicH1Graph hc) :
    let Ω := liftedTube (fun z => h z / lam)
    let u_lam := Ω.indicator (fun y => liftField L (v : PeriodicSobolevJet h).fst (shrinkChart hlam y))
    let D_lam : Cartesian → Cartesian →L[ℝ] Cartesian :=
      Ω.indicator (fun y => (gradientOperator
        (liftField L (v : PeriodicSobolevJet h).snd (shrinkChart hlam y))).comp (shrinkCLM lam))
    WeakDerivative volume Ω u_lam D_lam := by
  intro Ω u_lam D_lam e φ hφ hφc hφs
  have hΩopen : IsOpen Ω := isOpen_liftedTube (hc.div_const lam)
  have hΩmeas : MeasurableSet Ω := hΩopen.measurableSet
  let ψ : Cartesian → ℝ := φ ∘ (shrinkChart hlam).symm
  have hSymmCD : ContDiff ℝ (⊤ : ℕ∞) ((shrinkChart hlam).symm : Cartesian → Cartesian) := by
    have hEq : ((shrinkChart hlam).symm : Cartesian → Cartesian) = shrinkCLM lam⁻¹ :=
      funext (shrinkChart_symm_eq_inv hlam)
    rw [hEq]
    exact (shrinkCLM lam⁻¹).contDiff
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp hSymmCD
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (shrinkChart hlam).symm
  have hψs : tsupport ψ ⊆ liftedTube h := by
    rw [show ψ = φ ∘ (shrinkChart hlam).symm from rfl, tsupport_comp_eq_preimage φ (shrinkChart hlam).symm]
    intro y hy
    have hy' : (shrinkChart hlam).symm y ∈ Ω := hφs hy
    rw [← shrinkChart_image_expandedTube (h := h) hlam]
    exact ⟨(shrinkChart hlam).symm y, hy', (shrinkChart hlam).apply_symm_apply y⟩
  have hWeak := periodicH1Graph_weakDerivative hc v (shrinkCLM lam e) ψ hψ hψc hψs
  have hIm : shrinkChart hlam '' Ω = liftedTube h := shrinkChart_image_expandedTube hlam
  have hDeriv (x : Cartesian) :
      fderiv ℝ ψ (shrinkChart hlam x) (shrinkCLM lam e) = fderiv ℝ φ x e := by
    have hComp : ψ ∘ shrinkChart hlam = φ := by
      funext y; simp [ψ]
    have hD1 : HasFDerivAt ψ (fderiv ℝ ψ (shrinkChart hlam x)) (shrinkChart hlam x) :=
      (hψ.differentiable (by simp) _).hasFDerivAt
    have hD2 := hD1.comp x (hasFDerivAt_shrinkChart hlam x)
    rw [hComp] at hD2
    exact congrArg (fun A : Cartesian →L[ℝ] ℝ => A e) hD2.fderiv.symm
  have hLHS :
      (∫ y in liftedTube h, fderiv ℝ ψ y (shrinkCLM lam e) • liftField L (v : PeriodicSobolevJet h).fst y) =
        lam ^ 2 • ∫ x in Ω, fderiv ℝ φ x e • u_lam x := by
    rw [← hIm, integral_shrinkChart_preimage hΩmeas hlam]
    apply congrArg (lam ^ 2 • ·)
    refine setIntegral_congr_fun hΩmeas fun x hx => ?_
    simp [u_lam, hDeriv x, indicator_of_mem hx]
  have hRHS :
      (∫ y in liftedTube h, ψ y • gradientOperator (liftField L (v : PeriodicSobolevJet h).snd y)
          (shrinkCLM lam e)) =
        lam ^ 2 • ∫ x in Ω, φ x • D_lam x e := by
    rw [← hIm, integral_shrinkChart_preimage hΩmeas hlam]
    apply congrArg (lam ^ 2 • ·)
    refine setIntegral_congr_fun hΩmeas fun x hx => ?_
    rw [show ψ (shrinkChart hlam x) = φ x from congrArg φ ((shrinkChart hlam).symm_apply_apply x)]
    simp [D_lam, indicator_of_mem hx]
  rw [hLHS, hRHS, ← smul_neg] at hWeak
  exact smul_right_injective Cartesian (pow_ne_zero 2 hlam.ne') hWeak

private theorem liftField_shift_int {L : ℝ} {E : Type*} (f : PeriodicSpace L → E) (n : ℤ)
    (x : Cartesian) : liftField L f (x + (n : ℝ) • axialShiftVec L) = liftField L f x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : x + ((n + 1 : ℤ) : ℝ) • axialShiftVec L =
        (x + ((n : ℤ) : ℝ) • axialShiftVec L) + axialShiftVec L := by
      rw [Int.cast_add, Int.cast_one, add_smul, one_smul, add_assoc]
    rw [h1, liftField_add_axialShiftVec, ih]
  | pred n ih =>
    have h1 : (x + ((-n - 1 : ℤ) : ℝ) • axialShiftVec L) + axialShiftVec L =
        x + ((-n : ℤ) : ℝ) • axialShiftVec L := by
      ext i; fin_cases i
      · simp [axialShiftVec]
      · simp [axialShiftVec]
      · simp [axialShiftVec]; ring
    rw [← ih, ← h1, liftField_add_axialShiftVec]

private theorem memLp_shrink_on_compact {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) {lam : ℝ} (hlam : 0 < lam) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f_lp : Lp G 2 (volume.restrict (tube h)))
    {K : Set Cartesian} (hK : IsCompact K) :
    MemLp (fun x => (K ∩ liftedTube (fun z => h z / lam)).indicator
      (fun y => liftField L f_lp (shrinkChart hlam y)) x) 2 volume := by
  have hL : (0 : ℝ) < L := Fact.out
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  let n0 : ℕ := Nat.ceil (R / L) + 1
  have hn0 : R ≤ (n0 : ℝ) * L := by
    have h1 : R / L ≤ Nat.ceil (R / L) := Nat.le_ceil _
    have h2 : R / L ≤ n0 := h1.trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hL).mp h2
  let slice (k : ℤ) : Set Cartesian :=
    {y : Cartesian | y 2 ∈ Ico ((k : ℝ) * L) (((k : ℝ) + 1) * L)} ∩ liftedTube (fun z => h z / lam)
  have hCover : K ∩ liftedTube (fun z => h z / lam) ⊆
      ⋃ k ∈ Finset.Icc (-(n0 : ℤ)) (n0 : ℤ), slice k := by
    rintro x ⟨hxK, hxT⟩
    have hxNorm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hxK
    have hx2 : |x 2| ≤ R := (PiLp.norm_apply_le x 2).trans hxNorm.le
    let k : ℤ := ⌊x 2 / L⌋
    have hk_le : (k : ℝ) * L ≤ x 2 := by
      simpa only [mul_comm] using (le_div_iff₀ hL).mp (Int.floor_le (x 2 / L))
    have hk_lt : x 2 < ((k : ℝ) + 1) * L := by
      simpa only [mul_comm] using (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x 2 / L))
    have hkBnd : -(n0 : ℤ) ≤ k ∧ k ≤ (n0 : ℤ) := by
      have hk1 : -((n0 : ℝ)) ≤ x 2 / L := by
        rw [le_div_iff₀ hL]
        linarith only [(abs_le.mp hx2).1, hn0]
      have hk2 : x 2 / L ≤ (n0 : ℝ) := (div_le_iff₀ hL).mpr ((abs_le.mp hx2).2.trans hn0)
      constructor
      · exact Int.le_floor.mpr (by exact_mod_cast hk1)
      · exact Int.floor_le_iff.mpr (by exact_mod_cast
          (hk2.trans_lt (by linarith only [hL] : (n0 : ℝ) < (n0 : ℝ) + 1)))
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr hkBnd, ⟨⟨hk_le, hk_lt⟩, hxT⟩⟩
  have hBase : MemLp (fun x => (fundamentalTube (fun z => h z / lam)).indicator
      (fun y => liftField L f_lp (shrinkChart hlam y)) x) 2 volume := by
    have hPres := measurePreserving_periodicProjection_tube hc
    have hMemFund : MemLp (liftField L f_lp) 2 (volume.restrict (fundamentalTube h)) :=
      (Lp.memLp f_lp).comp_measurePreserving hPres
    have hMeas : MeasurableSet (fundamentalTube (fun z => h z / lam)) :=
      measurableSet_fundamentalTube (hc.div_const lam)
    rw [memLp_indicator_iff_restrict hMeas]
    rw [← shrinkChart_image_expandedFundamentalTube (h := h) hlam] at hMemFund
    exact (memLp_shrink_fundamentalTube hlam hMeas hMemFund).1
  have hPiece (k : ℤ) : MemLp (fun x => (slice k).indicator
      (fun y => liftField L f_lp (shrinkChart hlam y)) x) 2 volume := by
    let shift : Cartesian := (k : ℝ) • axialShiftVec L
    have hShiftSet : (fun y => y - shift) ⁻¹' fundamentalTube (fun z => h z / lam) = slice k := by
      ext y
      have hProj : periodicProjection L (y - shift) = periodicProjection L y := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, shift, axialShiftVec]
        · exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by
            change k • L = -(y 2 - (k : ℝ) * L) + y 2
            simp [zsmul_eq_mul]⟩)
      have hTwo : (y - shift) 2 = y 2 - (k : ℝ) * L := by
        simp [shift, axialShiftVec]
      change (periodicProjection L (y - shift) ∈ tube (fun z => h z / lam) ∧
          (y - shift) 2 ∈ Ico 0 L) ↔
        (y 2 ∈ Ico ((k : ℝ) * L) (((k : ℝ) + 1) * L) ∧
          periodicProjection L y ∈ tube (fun z => h z / lam))
      rw [hProj, hTwo, and_comm]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
    have hEqFun : (fun y => (slice k).indicator (fun z => liftField L f_lp (shrinkChart hlam z)) y) =
        fun y => (fundamentalTube (fun z => h z / lam)).indicator
          (fun z => liftField L f_lp (shrinkChart hlam z)) (y - shift) := by
      funext y
      by_cases hy : y - shift ∈ fundamentalTube (fun z => h z / lam)
      · have hyS : y ∈ slice k := by rw [← hShiftSet]; exact hy
        rw [indicator_of_mem hyS, indicator_of_mem hy]
        have hDiff : shrinkChart hlam y = shrinkChart hlam (y - shift) + shift := by
          ext i; fin_cases i <;> simp [shrinkChart_apply, radialMap, shift, axialShiftVec]
        rw [hDiff, liftField_shift_int]
      · have hyS : y ∉ slice k := by rw [← hShiftSet]; exact hy
        rw [indicator_of_notMem hyS, indicator_of_notMem hy]
    rw [hEqFun]
    exact hBase.comp_measurePreserving (measurePreserving_sub_right volume shift)
  have hSum : MemLp (fun x => ∑ k ∈ Finset.Icc (-(n0 : ℤ)) (n0 : ℤ),
      (slice k).indicator (fun y => liftField L f_lp (shrinkChart hlam y)) x) 2 volume :=
    MeasureTheory.memLp_finsetSum _ fun k _ => hPiece k
  refine (hSum.indicator (hK.measurableSet.inter (isOpen_liftedTube (hc.div_const lam)).measurableSet)).ae_eq ?_
  filter_upwards with x
  by_cases hx : x ∈ K ∩ liftedTube (fun z => h z / lam)
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    have hxUnion := hCover hx
    rcases mem_iUnion₂.mp hxUnion with ⟨k0, hk0, hxk0⟩
    rw [Finset.sum_eq_single k0]
    · exact indicator_of_mem hxk0 _
    · intro k _ hkNe
      apply indicator_of_notMem
      intro hxk
      have h1 := hxk0.1
      have h2 := hxk.1
      rcases lt_or_gt_of_ne hkNe with hlt | hgt
      · have hk1 : (k + 1 : ℤ) ≤ k0 := Int.add_one_le_iff.mpr hlt
        have : ((k : ℝ) + 1) * L ≤ (k0 : ℝ) * L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) hL.le
        linarith [h1.1, h2.2]
      · have hk1 : (k0 + 1 : ℤ) ≤ k := Int.add_one_le_iff.mpr hgt
        have : ((k0 : ℝ) + 1) * L ≤ (k : ℝ) * L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) hL.le
        linarith [h1.2, h2.1]
    · intro hAbs; exact absurd hk0 hAbs
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

private theorem locallyIntegrable_shrink {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) {lam : ℝ} (hlam : 0 < lam) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f_lp : Lp G 2 (volume.restrict (tube h))) :
    LocallyIntegrable (fun y => (liftedTube (fun z => h z / lam)).indicator
      (fun x => liftField L f_lp (shrinkChart hlam x)) y) volume := by
  intro x
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  have hMem := memLp_shrink_on_compact hc hlam f_lp (isCompact_closedBall x 1)
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x 1).measure_lt_top (μ := volume)⟩
  have hInt : IntegrableOn (fun y => (Metric.closedBall x 1 ∩ liftedTube (fun z => h z / lam)).indicator
      (fun w => liftField L f_lp (shrinkChart hlam w)) y) (Metric.closedBall x 1) volume :=
    (hMem.restrict (Metric.closedBall x 1)).integrable (by norm_num)
  refine hInt.congr_fun (fun y hy => ?_) measurableSet_closedBall
  dsimp only
  by_cases hyT : y ∈ liftedTube (fun z => h z / lam)
  · rw [indicator_of_mem (show y ∈ Metric.closedBall x 1 ∩ liftedTube (fun z => h z / lam) from ⟨hy, hyT⟩),
      indicator_of_mem hyT]
  · rw [indicator_of_notMem (show y ∉ Metric.closedBall x 1 ∩ liftedTube (fun z => h z / lam) from
        fun hMem => hyT hMem.2),
      indicator_of_notMem hyT]

private theorem eLpNorm_comp_shrinkChart_le {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) {lam : ℝ} (hlam : 1 / 2 ≤ lam) (hlam1 : lam ≤ 1)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Cartesian → G} (hg : MemLp g 2 (volume.restrict (fundamentalTube h))) :
    eLpNorm (fun x => g (shrinkChart (by linarith : 0 < lam) x)) 2
        (volume.restrict (fundamentalTube h)) ≤
      2 * eLpNorm g 2 (volume.restrict (fundamentalTube h)) := by
  have hlamPos : 0 < lam := by linarith
  have hMeas : MeasurableSet (fundamentalTube h) := measurableSet_fundamentalTube hc
  have hImSub : shrinkChart hlamPos '' fundamentalTube h ⊆ fundamentalTube h := by
    rintro y ⟨x, hx, rfl⟩
    exact shrinkChart_mapsTo_fundamentalTube hlamPos hlam1 hx
  have hgIm : MemLp g 2 (volume.restrict (shrinkChart hlamPos '' fundamentalTube h)) :=
    hg.mono_measure (Measure.restrict_mono hImSub le_rfl)
  obtain ⟨hPullMem, hIntEq⟩ := memLp_shrink_fundamentalTube hlamPos hMeas hgIm
  have hIntMono :
      (∫ z in shrinkChart hlamPos '' fundamentalTube h, ‖g z‖ ^ 2) ≤
        ∫ z in fundamentalTube h, ‖g z‖ ^ 2 :=
    setIntegral_mono_set
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg)
      (ae_of_all _ fun _ => sq_nonneg _) hImSub.eventuallyLE
  have hBoundSq :
      (∫ x in fundamentalTube h, ‖g (shrinkChart hlamPos x)‖ ^ 2) ≤
        4 * ∫ z in fundamentalTube h, ‖g z‖ ^ 2 := by
    rw [hIntEq]
    have hInv : (lam ^ 2)⁻¹ ≤ 4 := by
      have hSq : (1 / 4 : ℝ) ≤ lam ^ 2 := by nlinarith
      exact (inv_le_iff_one_le_mul₀ (by positivity)).2 (by linarith)
    exact mul_le_mul hInv hIntMono (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  have hTwoRpow (u : Cartesian → G) (hu : MemLp u 2 (volume.restrict (fundamentalTube h))) :
      eLpNorm u 2 (volume.restrict (fundamentalTube h)) =
        ENNReal.ofReal (Real.sqrt (∫ x in fundamentalTube h, ‖u x‖ ^ 2)) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) hu]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  rw [hTwoRpow _ hPullMem, hTwoRpow _ hg]
  have hSqrt : Real.sqrt (∫ x in fundamentalTube h, ‖g (shrinkChart hlamPos x)‖ ^ 2) ≤
      2 * Real.sqrt (∫ z in fundamentalTube h, ‖g z‖ ^ 2) := by
    calc
      _ ≤ Real.sqrt (4 * ∫ z in fundamentalTube h, ‖g z‖ ^ 2) := Real.sqrt_le_sqrt hBoundSq
      _ = Real.sqrt (2 ^ 2 * ∫ z in fundamentalTube h, ‖g z‖ ^ 2) := by norm_num
      _ = 2 * Real.sqrt (∫ z in fundamentalTube h, ‖g z‖ ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  calc
    ENNReal.ofReal (Real.sqrt (∫ x in fundamentalTube h, ‖g (shrinkChart hlamPos x)‖ ^ 2))
        ≤ ENNReal.ofReal (2 * Real.sqrt (∫ z in fundamentalTube h, ‖g z‖ ^ 2)) :=
      ENNReal.ofReal_le_ofReal hSqrt
    _ = 2 * ENNReal.ofReal (Real.sqrt (∫ z in fundamentalTube h, ‖g z‖ ^ 2)) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      norm_num

private theorem exists_shrink_eLpNorm_sub_lt {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Cartesian → G} (hf : MemLp f 2 (volume.restrict (fundamentalTube h)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ (lam : ℝ) (hlamPos : 0 < lam), lam ∈ Ico lam₀ 1 →
      eLpNorm (fun x => f (shrinkChart hlamPos x) - f x)
        2 (volume.restrict (fundamentalTube h)) < ENNReal.ofReal δ := by
  let μ : Measure Cartesian := volume.restrict (fundamentalTube h)
  have hComp : IsCompact (closure (fundamentalTube h)) := isCompact_closure_fundamentalTube hc
  obtain ⟨R, hR⟩ := hComp.isBounded.subset_ball 0
  have hVolFin : μ univ < ⊤ := by
    change (volume.restrict (fundamentalTube h)) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (subset_trans subset_closure (hR.trans Metric.ball_subset_closedBall)))
      ((isCompact_closedBall (0 : Cartesian) R).measure_lt_top (μ := volume))
  have : IsFiniteMeasure μ := ⟨hVolFin⟩
  obtain ⟨g, hgK, hgC, hgErr⟩ :=
    hf.exist_eLpNorm_sub_le (μ := μ) (by norm_num) (by norm_num) (by positivity : (0 : ℝ) < δ / 4)
  have hgCont : Continuous g := hgC.continuous
  have hgMem : MemLp g 2 μ := hgCont.memLp_of_hasCompactSupport hgK
  let volR : ℝ := Real.sqrt (μ.real univ) + 1
  have hvolR : 0 < volR := by positivity
  have hgUnif : UniformContinuous g := hgK.uniformContinuous_of_continuous hgCont
  obtain ⟨r, hr, hrUnif⟩ := Metric.uniformContinuous_iff.mp hgUnif (δ / (8 * volR)) (by positivity)
  let lam₀ : ℝ := max (3 / 4 : ℝ) (1 - r / (2 * max R 1))
  have hlam₀_mem : lam₀ ∈ Ioo (1 / 2 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) ?_⟩
    have : 0 < r / (2 * max R 1) := by positivity
    linarith
  refine ⟨lam₀, hlam₀_mem, fun lam hlamPos ⟨hlam_lo, hlam_lt⟩ => ?_⟩
  have hlam34 : 3 / 4 ≤ lam := (le_max_left (3 / 4 : ℝ) _).trans hlam_lo
  have hlamHalf : 1 / 2 ≤ lam := by linarith
  have hlam1 : lam ≤ 1 := hlam_lt.le
  have hStep1 : eLpNorm (fun x => f (shrinkChart hlamPos x) - g (shrinkChart hlamPos x)) 2 μ ≤
      2 * ENNReal.ofReal (δ / 4) :=
    (eLpNorm_comp_shrinkChart_le hc hlamHalf hlam1 (hf.sub hgMem)).trans
      (mul_le_mul_of_nonneg_left hgErr (by norm_num))
  have hGdiff (x : Cartesian) (hx : x ∈ fundamentalTube h) :
      ‖g (shrinkChart hlamPos x) - g x‖ ≤ δ / (8 * volR) := by
    have hxNorm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR (subset_closure hx)
    have hxTrans : ‖WithLp.toLp 2 ![x 0, x 1]‖ ≤ R := by
      have hSq : ‖WithLp.toLp 2 ![x 0, x 1]‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_three]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact (le_of_sq_le_sq hSq (norm_nonneg _)).trans hxNorm.le
    have hDist : dist (shrinkChart hlamPos x) x < r := by
      rw [dist_eq_norm]
      have hSub : shrinkChart hlamPos x - x =
          (lam - 1) • WithLp.toLp 2 ![x 0, x 1, 0] := by
        ext i; fin_cases i <;> simp [shrinkChart_apply, radialMap] <;> ring
      have hN : ‖WithLp.toLp 2 ![x 0, x 1, 0]‖ ≤ max R 1 := by
        have hEqN : ‖WithLp.toLp 2 ![x 0, x 1, 0]‖ = ‖WithLp.toLp 2 ![x 0, x 1]‖ := by
          apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
            Fin.sum_univ_three, Fin.sum_univ_two]
          simp
        rw [hEqN]
        exact hxTrans.trans (le_max_left _ _)
      rw [hSub, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr hlam1), neg_sub]
      have h1m : 1 - lam ≤ r / (2 * max R 1) := by
        have := le_trans (le_max_right (3 / 4 : ℝ) _) hlam_lo
        linarith
      calc
        (1 - lam) * ‖WithLp.toLp 2 ![x 0, x 1, 0]‖ ≤ (r / (2 * max R 1)) * max R 1 :=
          mul_le_mul h1m hN (norm_nonneg _) (by positivity)
        _ = r / 2 := by
          have hm : max R 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right R 1)).ne'
          field_simp [hm]
        _ < r := half_lt_self hr
    rw [← dist_eq_norm]
    exact (hrUnif hDist).le
  have hStep2 : eLpNorm (fun x => g (shrinkChart hlamPos x) - g x) 2 μ ≤
      ENNReal.ofReal (δ / 8) := by
    have hMeasG : AEStronglyMeasurable (fun x => g (shrinkChart hlamPos x) - g x) μ :=
      ((hgCont.comp (shrinkChart hlamPos).continuous).sub hgCont).aestronglyMeasurable
    have hAe : ∀ᵐ x ∂μ, ‖g (shrinkChart hlamPos x) - g x‖ ≤ δ / (8 * volR) :=
      (ae_restrict_iff' (measurableSet_fundamentalTube hc)).2 (Eventually.of_forall hGdiff)
    refine (eLpNorm_le_of_ae_bound hAe).trans ?_
    rw [ENNReal.toReal_ofNat, ← ENNReal.ofReal_toReal (measure_ne_top μ univ),
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change (μ.real univ) ^ (2 : ℝ)⁻¹ * (δ / (8 * volR)) ≤ δ / 8
    have hM : (μ.real univ) ^ (2 : ℝ)⁻¹ ≤ volR := by
      rw [← one_div, ← Real.sqrt_eq_rpow]
      linarith
    calc
      (μ.real univ) ^ (2 : ℝ)⁻¹ * (δ / (8 * volR)) ≤ volR * (δ / (8 * volR)) :=
        mul_le_mul_of_nonneg_right hM (by positivity)
      _ = δ / 8 := by
        field_simp [hvolR.ne']
  have hTri1 : eLpNorm (fun x => f (shrinkChart hlamPos x) - f x) 2 μ ≤
      eLpNorm (fun x => f (shrinkChart hlamPos x) - g (shrinkChart hlamPos x)) 2 μ +
        eLpNorm (fun x => g (shrinkChart hlamPos x) - f x) 2 μ := by
    have hImSub : shrinkChart hlamPos '' fundamentalTube h ⊆ fundamentalTube h := by
      rintro y ⟨x, hx, rfl⟩
      exact shrinkChart_mapsTo_fundamentalTube hlamPos hlam1 hx
    have h1' : AEStronglyMeasurable (fun x => f (shrinkChart hlamPos x) - g (shrinkChart hlamPos x)) μ :=
      ((hf.sub hgMem).mono_measure (Measure.restrict_mono hImSub le_rfl)).aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_chart (shrinkChart hlamPos) (shrinkChart_contDiff hlamPos)
          (shrinkChart_symm_contDiff hlamPos) (measurableSet_fundamentalTube hc))
    have h2' : AEStronglyMeasurable (fun x => g (shrinkChart hlamPos x) - f x) μ :=
      ((hgCont.comp (shrinkChart hlamPos).continuous).aestronglyMeasurable).sub hf.aestronglyMeasurable
    have hSumEq : (fun x => f (shrinkChart hlamPos x) - f x) =
        (fun x => f (shrinkChart hlamPos x) - g (shrinkChart hlamPos x)) +
          fun x => g (shrinkChart hlamPos x) - f x := by
      funext x; simp
    rw [hSumEq]
    exact eLpNorm_add_le h1' h2' (by norm_num)
  have hTri2 : eLpNorm (fun x => g (shrinkChart hlamPos x) - f x) 2 μ ≤
      eLpNorm (fun x => g (shrinkChart hlamPos x) - g x) 2 μ + eLpNorm (g - f) 2 μ := by
    have h1' : AEStronglyMeasurable (fun x => g (shrinkChart hlamPos x) - g x) μ :=
      ((hgCont.comp (shrinkChart hlamPos).continuous).sub hgCont).aestronglyMeasurable
    have h2' : AEStronglyMeasurable (g - f) μ := (hgMem.sub hf).aestronglyMeasurable
    have hSumEq : (fun x => g (shrinkChart hlamPos x) - f x) =
        (fun x => g (shrinkChart hlamPos x) - g x) + (g - f) := by
      funext x; simp
    rw [hSumEq]
    exact eLpNorm_add_le h1' h2' (by norm_num)
  have hSymErr : eLpNorm (g - f) 2 μ ≤ ENNReal.ofReal (δ / 4) := by
    simpa only [show g - f = -(f - g) from (neg_sub f g).symm, eLpNorm_neg] using hgErr
  calc
    eLpNorm (fun x => f (shrinkChart hlamPos x) - f x) 2 μ
        ≤ 2 * ENNReal.ofReal (δ / 4) + (ENNReal.ofReal (δ / 8) + ENNReal.ofReal (δ / 4)) :=
      hTri1.trans (add_le_add hStep1 (hTri2.trans (add_le_add hStep2 hSymErr)))
    _ = ENNReal.ofReal (7 * δ / 8) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    _ < ENNReal.ofReal δ :=
      ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr (by linarith)

private theorem closedBall_subset_expandedTube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh1 : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z) {lam hMin Md r : ℝ}
    (hlamPos : 0 < lam) (hlam_lt : lam < 1) (hMinPos : 0 < hMin)
    (hMinLe : ∀ z, hMin ≤ liftCircle L h z)
    (hMd : ∀ z, ‖deriv (liftCircle L h) z‖ ≤ Md)
    (hr0 : 0 < r) (hr : r ≤ min (1 / 2 : ℝ) (((lam⁻¹ - 1) * hMin) / (2 * (1 + (|Md| + 1) / lam))))
    {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
    Metric.closedBall x r ⊆ liftedTube (fun z => h z / lam) := by
  have hc : Continuous h := continuous_coinduced_dom.mpr hh1.continuous
  intro y hy
  have hDist : dist y x ≤ r := Metric.mem_closedBall.mp hy
  have hDistN : ‖y - x‖ ≤ r := dist_eq_norm y x ▸ hDist
  have hTransX : ‖WithLp.toLp 2 ![x 0, x 1]‖ ≤ liftCircle L h (x 2) := by
    have hle := (mem_liftedClosedTube_iff_definingFunction_le hc hp).mp hx
    change x 0 ^ 2 + x 1 ^ 2 - liftCircle L h (x 2) ^ 2 ≤ 0 at hle
    have hSq : ‖WithLp.toLp 2 ![x 0, x 1]‖ ^ 2 ≤ liftCircle L h (x 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    exact le_of_sq_le_sq hSq (hp _).le
  have hTransY : ‖WithLp.toLp 2 ![y 0, y 1]‖ ≤ ‖WithLp.toLp 2 ![x 0, x 1]‖ + r := by
    have hSub : WithLp.toLp 2 ![y 0, y 1] - WithLp.toLp 2 ![x 0, x 1] =
        WithLp.toLp 2 ![y 0 - x 0, y 1 - x 1] := by
      ext i; fin_cases i <;> rfl
    have hLe : ‖WithLp.toLp 2 ![y 0 - x 0, y 1 - x 1]‖ ≤ ‖y - x‖ := by
      have hSq : ‖WithLp.toLp 2 ![y 0 - x 0, y 1 - x 1]‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_three]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact le_of_sq_le_sq hSq (norm_nonneg _)
    calc
      ‖WithLp.toLp 2 ![y 0, y 1]‖ ≤ ‖WithLp.toLp 2 ![x 0, x 1]‖ +
          ‖WithLp.toLp 2 ![y 0, y 1] - WithLp.toLp 2 ![x 0, x 1]‖ := norm_le_norm_add_norm_sub' _ _
      _ = ‖WithLp.toLp 2 ![x 0, x 1]‖ + ‖WithLp.toLp 2 ![y 0 - x 0, y 1 - x 1]‖ := by rw [hSub]
      _ ≤ ‖WithLp.toLp 2 ![x 0, x 1]‖ + r := by linarith [hLe, hDistN]
  have hZ : |y 2 - x 2| ≤ r := (PiLp.norm_apply_le (y - x) 2).trans hDistN
  have hMV : |liftCircle L h (y 2) - liftCircle L h (x 2)| ≤ |Md| * |y 2 - x 2| := by
    have hLip := (convex_uIcc (x 2) (y 2)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hh1.differentiable one_ne_zero z)
      (fun z _ => (hMd z).trans (le_abs_self Md))
      left_mem_uIcc right_mem_uIcc
    simpa only [Real.norm_eq_abs] using hLip
  have hBoundH : liftCircle L h (x 2) / lam - liftCircle L h (y 2) / lam ≤ (|Md| / lam) * r := by
    have h1 : |liftCircle L h (x 2) / lam - liftCircle L h (y 2) / lam| ≤ (|Md| / lam) * r := by
      rw [← sub_div, abs_div, abs_of_pos hlamPos, abs_sub_comm]
      have hM := mul_le_mul_of_nonneg_right
        (hMV.trans (mul_le_mul_of_nonneg_left hZ (abs_nonneg _))) (inv_nonneg.mpr hlamPos.le)
      simpa only [div_eq_mul_inv] using hM.trans_eq (by ring)
    exact (le_abs_self _).trans h1
  have hGap : (1 + (|Md| + 1) / lam) * r < (lam⁻¹ - 1) * liftCircle L h (x 2) := by
    have h1 : (1 + (|Md| + 1) / lam) * r ≤ ((lam⁻¹ - 1) * hMin) / 2 := by
      have hr2 := hr.trans (min_le_right _ _)
      calc
        (1 + (|Md| + 1) / lam) * r ≤ (1 + (|Md| + 1) / lam) *
            (((lam⁻¹ - 1) * hMin) / (2 * (1 + (|Md| + 1) / lam))) :=
          mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = ((lam⁻¹ - 1) * hMin) / 2 := by
          have hDen : 1 + (|Md| + 1) / lam ≠ 0 := by positivity
          field_simp [hDen]
    have hInvNonneg : 0 ≤ lam⁻¹ - 1 := sub_nonneg.mpr ((one_lt_inv₀ hlamPos).mpr hlam_lt).le
    have h2 : 0 < (lam⁻¹ - 1) * hMin := mul_pos (sub_pos.mpr ((one_lt_inv₀ hlamPos).mpr hlam_lt)) hMinPos
    have h3 : (lam⁻¹ - 1) * hMin ≤ (lam⁻¹ - 1) * liftCircle L h (x 2) :=
      mul_le_mul_of_nonneg_left (hMinLe (x 2)) hInvNonneg
    linarith
  have hSlack : (1 + |Md| / lam) * r ≤ (1 + (|Md| + 1) / lam) * r := by
    have hLe : 1 + |Md| / lam ≤ 1 + (|Md| + 1) / lam :=
      add_le_add le_rfl (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)) hlamPos.le)
    exact mul_le_mul_of_nonneg_right hLe hr0.le
  change ‖WithLp.toLp 2 ![y 0, y 1]‖ < liftCircle L h (y 2) / lam
  have hEqInv : liftCircle L h (x 2) / lam - liftCircle L h (x 2) =
      (lam⁻¹ - 1) * liftCircle L h (x 2) := by ring
  linarith

private theorem cartesianFrobenius_gradientOperator (A : FrobeniusGradient) :
    cartesianFrobenius (gradientOperator A) = A := by
  let M : Cartesian →L[ℝ] Cartesian := cartesianFrobenius.symm A
  have hEnt : gradientEntries M 0 = A :=
    (AppA.Lemma03PhysicalGradient.cartesianFrobenius_fderiv M 0).symm.trans
      (by rw [M.fderiv]; exact cartesianFrobenius.apply_symm_apply A)
  calc
    cartesianFrobenius (gradientOperator A)
        = cartesianFrobenius (gradientOperator (gradientEntries M 0)) := by rw [hEnt]
    _ = cartesianFrobenius (fderiv ℝ M 0) := by
          rw [AppA.Lemma01PeriodicGraph.gradientOperator_gradientEntries]
    _ = cartesianFrobenius M := by rw [M.fderiv]
    _ = A := cartesianFrobenius.apply_symm_apply A

set_option maxHeartbeats 500000 in
/-- Smooth periodic vector fields (`ContDiff ℝ ⊤ (liftField L ψ)`) are dense in
`periodicH1Graph hc`. -/
theorem exists_smoothPeriodic_tendsto_periodicH1Graph {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh1 : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (v : periodicH1Graph (continuous_coinduced_dom.mpr hh1.continuous))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : PeriodicSpace L → Cartesian) (_hψ : ContDiff ℝ (⊤ : ℕ∞) (liftField L ψ))
      (vψ : periodicH1Graph (continuous_coinduced_dom.mpr hh1.continuous)),
      (⇑(vψ : PeriodicSobolevJet h).fst =ᵐ[volume.restrict (tube h)] ψ) ∧
      (∀ᵐ x ∂volume.restrict (fundamentalTube h),
        gradientOperator (liftField L (vψ : PeriodicSobolevJet h).snd x) =
          fderiv ℝ (liftField L ψ) x) ∧
      ‖vψ - v‖ < ε := by
  have hL : (0 : ℝ) < L := Fact.out
  have hcL : Continuous (liftCircle L h) := hh1.continuous
  have hc : Continuous h := continuous_coinduced_dom.mpr hcL
  have hPres := measurePreserving_periodicProjection_tube hc
  have hvFst : MemLp (liftField L (v : PeriodicSobolevJet h).fst) 2
      (volume.restrict (fundamentalTube h)) :=
    (Lp.memLp (v : PeriodicSobolevJet h).fst).comp_measurePreserving hPres
  let G : Cartesian → Cartesian →L[ℝ] Cartesian :=
    fun x => gradientOperator (liftField L (v : PeriodicSobolevJet h).snd x)
  have hvSnd : MemLp G 2 (volume.restrict (fundamentalTube h)) :=
    gradientOperator.comp_memLp' ((Lp.memLp (v : PeriodicSobolevJet h).snd).comp_measurePreserving hPres)
  have hErr1 : 0 < ε / 8 := by positivity
  have hErr2 : 0 < ε / 16 := by positivity
  obtain ⟨lam1, hlam1_mem, hShrink1⟩ := exists_shrink_eLpNorm_sub_lt hc hvFst hErr1
  obtain ⟨lam2, hlam2_mem, hShrink2⟩ := exists_shrink_eLpNorm_sub_lt hc hvSnd hErr2
  let Gnorm : ℝ := (eLpNorm G 2 (volume.restrict (fundamentalTube h))).toReal
  have hGnorm0 : 0 ≤ Gnorm := ENNReal.toReal_nonneg
  let lam3 : ℝ := max (max lam1 lam2) (1 - ε / (16 * (Gnorm + 1)))
  have hlam3_lt : lam3 < 1 :=
    max_lt (max_lt hlam1_mem.2 hlam2_mem.2) (by
      have : 0 < ε / (16 * (Gnorm + 1)) := by positivity
      linarith)
  let lam : ℝ := (lam3 + 1) / 2
  have h13 : lam1 ≤ lam3 := (le_max_left _ _).trans (le_max_left _ _)
  have h23 : lam2 ≤ lam3 := (le_max_right _ _).trans (le_max_left _ _)
  have h33 : 1 - ε / (16 * (Gnorm + 1)) ≤ lam3 := le_max_right _ _
  have hlam_lo1 : lam1 ≤ lam := by dsimp only [lam]; linarith
  have hlam_lo2 : lam2 ≤ lam := by dsimp only [lam]; linarith
  have hlam_lo3 : 1 - ε / (16 * (Gnorm + 1)) ≤ lam := by dsimp only [lam]; linarith
  have hlamHalf : 1 / 2 < lam := lt_of_lt_of_le hlam1_mem.1 hlam_lo1
  have hlamPos : 0 < lam := by linarith
  have hlam_lt : lam < 1 := by dsimp only [lam]; linarith
  let Ω := liftedTube (fun z => h z / lam)
  let u_lam : Cartesian → Cartesian :=
    Ω.indicator (fun y => liftField L (v : PeriodicSobolevJet h).fst (shrinkChart hlamPos y))
  let D_lam : Cartesian → Cartesian →L[ℝ] Cartesian :=
    Ω.indicator (fun y => (G (shrinkChart hlamPos y)).comp (shrinkCLM lam))
  have hWeakLam := weakDerivative_shrinkChart hc hlamPos v
  have hLocU : LocallyIntegrable u_lam volume := locallyIntegrable_shrink hc hlamPos _
  have hLocD : LocallyIntegrable D_lam volume := by
    intro x₀
    refine ⟨Metric.closedBall x₀ 1, Metric.closedBall_mem_nhds x₀ zero_lt_one, ?_⟩
    let Tcomp : FrobeniusGradient →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip (shrinkCLM lam) |>.comp
        gradientOperator
    have hMem := Tcomp.comp_memLp'
      (memLp_shrink_on_compact hc hlamPos (v : PeriodicSobolevJet h).snd (isCompact_closedBall x₀ 1))
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall x₀ 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x₀ 1).measure_lt_top (μ := volume)⟩
    have hInt : IntegrableOn (fun y => Tcomp ((Metric.closedBall x₀ 1 ∩ Ω).indicator
        (fun w => liftField L (v : PeriodicSobolevJet h).snd (shrinkChart hlamPos w)) y))
        (Metric.closedBall x₀ 1) volume :=
      (hMem.restrict (Metric.closedBall x₀ 1)).integrable (by norm_num)
    refine hInt.congr_fun (fun y hy => ?_) measurableSet_closedBall
    by_cases hyO : y ∈ Ω
    · simp [D_lam, Tcomp, G, hy, hyO, indicator_of_mem]
    · simp [D_lam, Tcomp, G, hy, hyO, indicator_of_notMem]
  obtain ⟨hMin, hMinPos, hMinLe⟩ : ∃ m > 0, ∀ z, m ≤ liftCircle L h z := by
    have hCompC : IsCompact (Icc 0 L) := isCompact_Icc
    obtain ⟨z0, _, hz0Min⟩ := hCompC.exists_isMinOn ⟨0, left_mem_Icc.mpr hL.le⟩ hcL.continuousOn
    refine ⟨liftCircle L h z0, hp _, fun z => ?_⟩
    obtain ⟨y, hyIco, hyEq⟩ := (liftCircle_periodic h).exists_mem_Ico hL z 0
    rw [zero_add] at hyIco
    exact (hz0Min (Ico_subset_Icc_self hyIco)).trans_eq hyEq.symm
  obtain ⟨Mh, hMh⟩ := ((liftCircle_periodic h).isBounded_of_continuous hL.ne' hcL).exists_norm_le
  have hPerDeriv : Function.Periodic (deriv (liftCircle L h)) L := by
    intro z
    have hEq : (fun y => liftCircle L h (y + L)) = liftCircle L h := funext (liftCircle_periodic h)
    have hD := congrArg (fun f : ℝ → ℝ => deriv f z) hEq
    simpa only [deriv_comp_add_const] using hD
  obtain ⟨Md, hMd⟩ := (hPerDeriv.isBounded_of_continuous hL.ne'
    (hh1.continuous_deriv le_rfl)).exists_norm_le
  let rGap : ℝ := min (1 / 2 : ℝ) (((lam⁻¹ - 1) * hMin) / (2 * (1 + (|Md| + 1) / lam)))
  have hrGap : 0 < rGap := by
    have hInv1 : 0 < lam⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hlamPos).mpr hlam_lt)
    exact lt_min (by norm_num) (div_pos (mul_pos hInv1 hMinPos) (by positivity))
  have hClosedBallSub (r : ℝ) (hr0 : 0 < r) (hr : r ≤ rGap) (x : Cartesian)
      (hx : x ∈ liftedClosedTube h) : Metric.closedBall x r ⊆ Ω :=
    closedBall_subset_expandedTube hh1 hp hlamPos hlam_lt hMinPos hMinLe
      (fun z => hMd _ (mem_range_self z)) hr0 hr hx
  let sliceBox : Set Cartesian := Metric.closedBall 0 (|Mh| + L + 2)
  have hSliceCompact : IsCompact sliceBox := isCompact_closedBall 0 _
  have hSliceU : MemLp (sliceBox.indicator u_lam) 2 volume := by
    have hEq : sliceBox.indicator u_lam = (sliceBox ∩ Ω).indicator
        (fun y => liftField L (v : PeriodicSobolevJet h).fst (shrinkChart hlamPos y)) := by
      funext y
      by_cases hy : y ∈ sliceBox <;> by_cases hyO : y ∈ Ω <;>
        simp [u_lam, hy, hyO, indicator_of_mem, indicator_of_notMem]
    rw [hEq]
    exact memLp_shrink_on_compact hc hlamPos (v : PeriodicSobolevJet h).fst hSliceCompact
  have hSliceD : MemLp (sliceBox.indicator D_lam) 2 volume := by
    let Tcomp : FrobeniusGradient →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip (shrinkCLM lam) |>.comp
        gradientOperator
    have hEq : sliceBox.indicator D_lam =
        fun y => Tcomp ((sliceBox ∩ Ω).indicator
          (fun x => liftField L (v : PeriodicSobolevJet h).snd (shrinkChart hlamPos x)) y) := by
      funext y
      by_cases hy : y ∈ sliceBox <;> by_cases hyO : y ∈ Ω <;>
        simp [D_lam, Tcomp, G, hy, hyO, indicator_of_mem, indicator_of_notMem]
    rw [hEq]
    exact Tcomp.comp_memLp' (memLp_shrink_on_compact hc hlamPos (v : PeriodicSobolevJet h).snd hSliceCompact)
  have hFTSubSlice (x : Cartesian) (hx : x ∈ fundamentalTube h) (y : Cartesian)
      (hy : y ∈ Metric.closedBall x (1 / 2 : ℝ)) : y ∈ sliceBox := by
    have hX : ‖x‖ ≤ |Mh| + L := norm_le_of_mem_fundamentalTube (fun z => hMh _ (mem_range_self z)) hx
    have hDist : ‖y - x‖ ≤ 1 / 2 := dist_eq_norm y x ▸ Metric.mem_closedBall.mp hy
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ |Mh| + L + 1 / 2 := add_le_add hX hDist
      _ ≤ |Mh| + L + 2 := by linarith
  let rn (n : ℕ) : ℝ := rGap / ((n : ℝ) + 1)
  have hrnPos (n : ℕ) : 0 < rn n := div_pos hrGap (by positivity)
  have hrnLe (n : ℕ) : rn n ≤ rGap := div_le_self hrGap.le (by linarith)
  let Kn (n : ℕ) : Cartesian → ℝ := normalizedBallBump 0 (hrnPos n)
  have hKsmall : Tendsto (fun n => Function.support (Kn n)) atTop (𝓝 (0 : Cartesian)).smallSets := by
    rw [tendsto_smallSets_iff]
    intro s hs
    obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨N, hN⟩ := exists_nat_gt (rGap / δ)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn x hx
    have hxBall : x ∈ Metric.ball (0 : Cartesian) (rn n) :=
      (normalizedBallBump_spec 0 (hrnPos n)).2.2.1 (subset_tsupport _ hx)
    have hLe : rn n ≤ δ := by
      have hn1 : rGap / δ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
      have hMul : rGap ≤ δ * ((n : ℝ) + 1) := (((div_lt_iff₀ hδ).mp hn1).le).trans_eq (mul_comm _ _)
      exact (div_le_iff₀ (by positivity)).2 hMul
    exact hBall ((Metric.mem_ball.mp hxBall).trans_le hLe)
  have hTendU := tendsto_eLpNorm_mollify_sub volume hSliceU
    (fun n => (normalizedBallBump_spec 0 (hrnPos n)).1.continuous)
    (fun n => (normalizedBallBump_spec 0 (hrnPos n)).2.1)
    (fun n => (normalizedBallBump_spec 0 (hrnPos n)).2.2.2.1)
    (fun n => (normalizedBallBump_spec 0 (hrnPos n)).2.2.2.2) hKsmall
  have hTendD := tendsto_eLpNorm_mollify_sub volume hSliceD
    (fun n => (normalizedBallBump_spec 0 (hrnPos n)).1.continuous)
    (fun n => (normalizedBallBump_spec 0 (hrnPos n)).2.1)
    (fun n => (normalizedBallBump_spec 0 (hrnPos n)).2.2.2.1)
    (fun n => (normalizedBallBump_spec 0 (hrnPos n)).2.2.2.2) hKsmall
  have hEvU := (ENNReal.tendsto_nhds_zero.mp hTendU) (ENNReal.ofReal (ε / 16)) (ENNReal.ofReal_pos.mpr hErr2)
  have hEvD := (ENNReal.tendsto_nhds_zero.mp hTendD) (ENNReal.ofReal (ε / 16)) (ENNReal.ofReal_pos.mpr hErr2)
  obtain ⟨N, hNU, hND⟩ := (hEvU.and hEvD).exists
  let r : ℝ := rn N
  let K : Cartesian → ℝ := Kn N
  have hrPos : 0 < r := hrnPos N
  have hrLe : r ≤ rGap := hrnLe N
  obtain ⟨hKc, hKsupp, hKtsupp, _, _⟩ := normalizedBallBump_spec 0 hrPos
  let u_sm : Cartesian → Cartesian := mollify volume K u_lam
  have hPerUlam : ∀ y : Cartesian, u_lam (y + axialShiftVec L) = u_lam y := by
    intro y
    have hΩShift : (y + axialShiftVec L ∈ Ω) ↔ (y ∈ Ω) := by
      change (periodicProjection L (y + axialShiftVec L) ∈ tube (fun z => h z / lam)) ↔
        (periodicProjection L y ∈ tube (fun z => h z / lam))
      rw [periodicProjection_add_axialShiftVec]
    by_cases hy : y ∈ Ω
    · have hyS := hΩShift.mpr hy
      dsimp only [u_lam]
      rw [indicator_of_mem hyS, indicator_of_mem hy,
        shrinkChart_periodic_add_axialShiftVec hlamPos y, liftField_add_axialShiftVec]
    · have hyS : y + axialShiftVec L ∉ Ω := fun h1 => hy (hΩShift.mp h1)
      dsimp only [u_lam]
      rw [indicator_of_notMem hyS, indicator_of_notMem hy]
  have hPerSm : ∀ x : Cartesian, u_sm (x + axialShiftVec L) = u_sm x := by
    intro x
    let gShift : Cartesian → Cartesian := fun y => K (x + axialShiftVec L - y) • u_lam y
    change (∫ y, gShift y) = ∫ y, K (x - y) • u_lam y
    rw [← MeasureTheory.integral_add_right_eq_self gShift (axialShiftVec L)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [gShift]
    rw [show x + axialShiftVec L - (y + axialShiftVec L) = x - y by abel, hPerUlam]
  let ψ : PeriodicSpace L → Cartesian := periodicOfLift u_sm hPerSm
  have hLiftΨ : liftField L ψ = u_sm := funext (liftField_periodicOfLift hPerSm)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (liftField L ψ) := by
    rw [hLiftΨ]
    exact contDiff_mollify volume hKc hKsupp hLocU
  obtain ⟨vψ, hvfst, hvsnd⟩ := smoothPeriodic_mem_periodicH1Graph hc hψ
  refine ⟨ψ, hψ, vψ, hvfst, hvsnd, ?_⟩
  have hMollU_eq (x : Cartesian) (hx : x ∈ fundamentalTube h) :
      u_sm x = mollify volume K (sliceBox.indicator u_lam) x := by
    change (∫ y, K (x - y) • u_lam y) = ∫ y, K (x - y) • (sliceBox.indicator u_lam) y
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hIn : x - y ∈ Metric.ball (0 : Cartesian) r
    · have hyBall : y ∈ Metric.closedBall x (1 / 2 : ℝ) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : ‖x - y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hIn
        rw [norm_sub_rev]
        exact h1.le.trans (hrLe.trans (min_le_left _ _))
      dsimp only
      rw [indicator_of_mem (hFTSubSlice x hx y hyBall)]
    · have hK0 : K (x - y) = 0 := image_eq_zero_of_notMem_tsupport (fun hMem => hIn (hKtsupp hMem))
      dsimp only
      ext w
      simp [hK0]
  have hDerivEq (x : Cartesian) (hx : x ∈ fundamentalTube h) :
      fderiv ℝ (liftField L ψ) x = mollify volume K (sliceBox.indicator D_lam) x := by
    rw [hLiftΨ]
    have hBall : Metric.closedBall x r ⊆ Ω := hClosedBallSub r hrPos hrLe x (subset_closure hx.1)
    have hKsub : tsupport K ⊆ Metric.closedBall 0 r := hKtsupp.trans Metric.ball_subset_closedBall
    have hFd := fderiv_mollify_eq volume hKc hKsupp hLocU hLocD hKsub hBall hWeakLam
    rw [hFd]
    change (∫ y, K (x - y) • D_lam y) = ∫ y, K (x - y) • (sliceBox.indicator D_lam) y
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hIn : x - y ∈ Metric.ball (0 : Cartesian) r
    · have hyBall : y ∈ Metric.closedBall x (1 / 2 : ℝ) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : ‖x - y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hIn
        rw [norm_sub_rev]
        exact h1.le.trans (hrLe.trans (min_le_left _ _))
      dsimp only
      rw [indicator_of_mem (hFTSubSlice x hx y hyBall)]
    · have hK0 : K (x - y) = 0 := image_eq_zero_of_notMem_tsupport (fun hMem => hIn (hKtsupp hMem))
      dsimp only
      ext w
      simp [hK0]
  have hU_on_FT : ∀ x ∈ fundamentalTube h,
      sliceBox.indicator u_lam x = liftField L (v : PeriodicSobolevJet h).fst (shrinkChart hlamPos x) := by
    intro x hx
    have hxBox : x ∈ sliceBox := hFTSubSlice x hx x (Metric.mem_closedBall_self (by norm_num))
    have hxOm : x ∈ Ω := hClosedBallSub r hrPos hrLe x (subset_closure hx.1) (Metric.mem_closedBall_self hrPos.le)
    simp [u_lam, hxBox, hxOm]
  have hD_on_FT : ∀ x ∈ fundamentalTube h,
      sliceBox.indicator D_lam x = (G (shrinkChart hlamPos x)).comp (shrinkCLM lam) := by
    intro x hx
    have hxBox : x ∈ sliceBox := hFTSubSlice x hx x (Metric.mem_closedBall_self (by norm_num))
    have hxOm : x ∈ Ω := hClosedBallSub r hrPos hrLe x (subset_closure hx.1) (Metric.mem_closedBall_self hrPos.le)
    simp [D_lam, hxBox, hxOm]
  -- Assemble the `L²` norm bounds on `fundamentalTube h`
  let μF := volume.restrict (fundamentalTube h)
  have hMeasFT : MeasurableSet (fundamentalTube h) := measurableSet_fundamentalTube hc
  have hU_moll_bound : eLpNorm (fun x => liftField L ψ x - liftField L (v : PeriodicSobolevJet h).fst x)
      2 μF < ENNReal.ofReal (ε / 4) := by
    have hAeEq : (fun x => liftField L ψ x - liftField L (v : PeriodicSobolevJet h).fst x) =ᵐ[μF]
        fun x => (mollify volume K (sliceBox.indicator u_lam) x - sliceBox.indicator u_lam x) +
          (liftField L (v : PeriodicSobolevJet h).fst (shrinkChart hlamPos x) -
            liftField L (v : PeriodicSobolevJet h).fst x) := by
      refine (ae_restrict_iff' hMeasFT).2 (Eventually.of_forall fun x hx => ?_)
      have h1 : liftField L ψ x = mollify volume K (sliceBox.indicator u_lam) x := by
        rw [hLiftΨ, hMollU_eq x hx]
      have h2 := hU_on_FT x hx
      calc
        liftField L ψ x - liftField L (v : PeriodicSobolevJet h).fst x
            = (mollify volume K (sliceBox.indicator u_lam) x - sliceBox.indicator u_lam x) +
              (sliceBox.indicator u_lam x - liftField L (v : PeriodicSobolevJet h).fst x) := by
          rw [h1]
          abel
        _ = (mollify volume K (sliceBox.indicator u_lam) x - sliceBox.indicator u_lam x) +
              (liftField L (v : PeriodicSobolevJet h).fst (shrinkChart hlamPos x) -
                liftField L (v : PeriodicSobolevJet h).fst x) := by
          congr 2
    have h1 : eLpNorm (fun x => mollify volume K (sliceBox.indicator u_lam) x -
        sliceBox.indicator u_lam x) 2 μF ≤ ENNReal.ofReal (ε / 16) :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hNU
    have h2 : eLpNorm (fun x => liftField L (v : PeriodicSobolevJet h).fst (shrinkChart hlamPos x) -
        liftField L (v : PeriodicSobolevJet h).fst x) 2 μF < ENNReal.ofReal (ε / 8) :=
      hShrink1 lam hlamPos ⟨hlam_lo1, hlam_lt⟩
    have hSum : eLpNorm (fun x => (mollify volume K (sliceBox.indicator u_lam) x -
          sliceBox.indicator u_lam x) +
        (liftField L (v : PeriodicSobolevJet h).fst (shrinkChart hlamPos x) -
          liftField L (v : PeriodicSobolevJet h).fst x)) 2 μF ≤
        eLpNorm (fun x => mollify volume K (sliceBox.indicator u_lam) x -
          sliceBox.indicator u_lam x) 2 μF +
        eLpNorm (fun x => liftField L (v : PeriodicSobolevJet h).fst (shrinkChart hlamPos x) -
          liftField L (v : PeriodicSobolevJet h).fst x) 2 μF := by
      refine eLpNorm_add_le ?_ ?_ (by norm_num)
      · exact ((contDiff_mollify volume hKc hKsupp (hSliceU.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable.sub
          hSliceU.aestronglyMeasurable).mono_measure Measure.restrict_le_self
      · have hImSub : shrinkChart hlamPos '' fundamentalTube h ⊆ fundamentalTube h := by
          rintro y ⟨x, hx, rfl⟩
          exact shrinkChart_mapsTo_fundamentalTube hlamPos hlam_lt.le hx
        have hQmp1 := (quasiMeasurePreserving_chart (shrinkChart hlamPos) (shrinkChart_contDiff hlamPos)
          (shrinkChart_symm_contDiff hlamPos) hMeasFT).mono
            Measure.AbsolutelyContinuous.rfl (Measure.restrict_mono hImSub le_rfl).absolutelyContinuous
        exact (hvFst.aestronglyMeasurable.comp_quasiMeasurePreserving hQmp1).sub hvFst.aestronglyMeasurable
    rw [eLpNorm_congr_ae hAeEq]
    refine hSum.trans_lt ((add_le_add h1 h2.le).trans_lt ?_)
    rw [← ENNReal.ofReal_add hErr2.le hErr1.le]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    linarith
  have hD_err_bound : eLpNorm (fun x => fderiv ℝ (liftField L ψ) x - G x) 2 μF <
      ENNReal.ofReal (ε / 4) := by
    have hAeEq : (fun x => fderiv ℝ (liftField L ψ) x - G x) =ᵐ[μF]
        fun x => (mollify volume K (sliceBox.indicator D_lam) x - sliceBox.indicator D_lam x) +
          (((G (shrinkChart hlamPos x) - G x).comp (shrinkCLM lam)) +
            (G x).comp (shrinkCLM lam - ContinuousLinearMap.id ℝ Cartesian)) := by
      refine (ae_restrict_iff' hMeasFT).2 (Eventually.of_forall fun x hx => ?_)
      have h1 := hDerivEq x hx
      have h2 := hD_on_FT x hx
      calc
        fderiv ℝ (liftField L ψ) x - G x
            = (mollify volume K (sliceBox.indicator D_lam) x - sliceBox.indicator D_lam x) +
              (sliceBox.indicator D_lam x - G x) := by
          rw [h1]
          exact (sub_add_sub_cancel _ _ _).symm
        _ = (mollify volume K (sliceBox.indicator D_lam) x - sliceBox.indicator D_lam x) +
              (((G (shrinkChart hlamPos x) - G x).comp (shrinkCLM lam)) +
                (G x).comp (shrinkCLM lam - ContinuousLinearMap.id ℝ Cartesian)) := by
          refine congrArg (mollify volume K (sliceBox.indicator D_lam) x - sliceBox.indicator D_lam x + ·) ?_
          rw [h2]
          ext w : 1
          simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.map_sub]
          abel
    have h1 : eLpNorm (fun x => mollify volume K (sliceBox.indicator D_lam) x -
        sliceBox.indicator D_lam x) 2 μF ≤ ENNReal.ofReal (ε / 16) :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hND
    have hShrinkOp : ∀ x : Cartesian,
        ‖(G (shrinkChart hlamPos x) - G x).comp (shrinkCLM lam)‖ ≤
          ‖G (shrinkChart hlamPos x) - G x‖ := by
      intro x
      have hNormCLM : ‖shrinkCLM lam‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro y
        have hSq : ‖shrinkCLM lam y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          have hEq : shrinkCLM lam y = WithLp.toLp 2 ![lam * y 0, lam * y 1, y 2] := by
            ext i; fin_cases i <;> simp [shrinkCLM]
          rw [hEq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          have hLhs : (∑ i : Fin 3, WithLp.toLp 2 ![lam * y 0, lam * y 1, y 2] i ^ 2) =
              (lam * y 0) ^ 2 + (lam * y 1) ^ 2 + y 2 ^ 2 := by
            simp [Fin.sum_univ_three]
          have hRhs : (∑ i : Fin 3, y i ^ 2) = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
            simp [Fin.sum_univ_three]
          rw [hLhs, hRhs]
          have hLsq : lam ^ 2 ≤ 1 := by nlinarith [hlamPos.le, hlam_lt.le]
          nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        simpa only [one_mul] using le_of_sq_le_sq hSq (norm_nonneg _)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hNormCLM)
    have hDiffNorm : ‖shrinkCLM lam - ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 - lam := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
      intro y
      have hSq : ‖(shrinkCLM lam - ContinuousLinearMap.id ℝ Cartesian) y‖ ^ 2 ≤
          ((1 - lam) * ‖y‖) ^ 2 := by
        have hEq : (shrinkCLM lam - ContinuousLinearMap.id ℝ Cartesian) y =
            WithLp.toLp 2 ![(lam - 1) * y 0, (lam - 1) * y 1, 0] := by
          change shrinkCLM lam y - y = _
          ext i
          fin_cases i
          · simp [shrinkCLM]; ring
          · simp [shrinkCLM]; ring
          · simp [shrinkCLM]
        rw [hEq, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        have hLhs : (∑ i : Fin 3, WithLp.toLp 2 ![(lam - 1) * y 0, (lam - 1) * y 1, 0] i ^ 2) =
            ((lam - 1) * y 0) ^ 2 + ((lam - 1) * y 1) ^ 2 := by
          simp [Fin.sum_univ_three]
        have hRhs : (∑ i : Fin 3, y i ^ 2) = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
          simp [Fin.sum_univ_three]
        rw [hLhs, hRhs]
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (1 - lam)]
      exact le_of_sq_le_sq hSq (mul_nonneg (by linarith) (norm_nonneg _))
    have h2 : eLpNorm (fun x => (G (shrinkChart hlamPos x) - G x).comp (shrinkCLM lam)) 2 μF ≤
        eLpNorm (fun x => G (shrinkChart hlamPos x) - G x) 2 μF :=
      eLpNorm_mono (fun x => hShrinkOp x)
    have h2' : eLpNorm (fun x => G (shrinkChart hlamPos x) - G x) 2 μF < ENNReal.ofReal (ε / 16) :=
      hShrink2 lam hlamPos ⟨hlam_lo2, hlam_lt⟩
    have h3 : eLpNorm (fun x => (G x).comp (shrinkCLM lam - ContinuousLinearMap.id ℝ Cartesian)) 2 μF ≤
        ENNReal.ofReal (ε / 16) := by
      have hPt (x : Cartesian) :
          ‖(G x).comp (shrinkCLM lam - ContinuousLinearMap.id ℝ Cartesian)‖ ≤
            (1 - lam) * ‖G x‖ := by
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left hDiffNorm (norm_nonneg (G x))).trans_eq (mul_comm _ _))
      have hLe : eLpNorm (fun x => (G x).comp (shrinkCLM lam - ContinuousLinearMap.id ℝ Cartesian)) 2 μF ≤
          ENNReal.ofReal (1 - lam) * eLpNorm G 2 μF := by
        calc
          _ ≤ eLpNorm (fun x => (1 - lam) • G x) 2 μF := by
            refine eLpNorm_mono (fun x => (hPt x).trans_eq ?_)
            rw [norm_smul, Real.norm_of_nonneg (by linarith)]
          _ = ENNReal.ofReal (1 - lam) * eLpNorm G 2 μF := by
            rw [show (fun x => (1 - lam) • G x) = (1 - lam) • G from rfl,
              eLpNorm_const_smul (1 - lam) G 2 μF]
            simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - lam)]
      refine hLe.trans ?_
      have hGne : eLpNorm G 2 μF ≠ ⊤ := hvSnd.eLpNorm_ne_top
      rw [← ENNReal.ofReal_toReal hGne, ← ENNReal.ofReal_mul (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      have h1m : 1 - lam ≤ ε / (16 * (Gnorm + 1)) := by linarith
      calc
        (1 - lam) * Gnorm ≤ (ε / (16 * (Gnorm + 1))) * Gnorm :=
          mul_le_mul_of_nonneg_right h1m hGnorm0
        _ ≤ (ε / (16 * (Gnorm + 1))) * (Gnorm + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 16 := by
          have hDen : Gnorm + 1 ≠ 0 := by positivity
          field_simp [hDen]
    have hM1 : AEStronglyMeasurable (fun x => mollify volume K (sliceBox.indicator D_lam) x -
        sliceBox.indicator D_lam x) μF :=
      ((contDiff_mollify volume hKc hKsupp (hSliceD.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable.sub
        hSliceD.aestronglyMeasurable).mono_measure Measure.restrict_le_self
    have hM2 : AEStronglyMeasurable (fun x => (G (shrinkChart hlamPos x) - G x).comp (shrinkCLM lam)) μF := by
      let compOp : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
        (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip (shrinkCLM lam)
      have hImSub : shrinkChart hlamPos '' fundamentalTube h ⊆ fundamentalTube h := by
        rintro y ⟨x, hx, rfl⟩
        exact shrinkChart_mapsTo_fundamentalTube hlamPos hlam_lt.le hx
      have hQmp1 := (quasiMeasurePreserving_chart (shrinkChart hlamPos) (shrinkChart_contDiff hlamPos)
        (shrinkChart_symm_contDiff hlamPos) hMeasFT).mono
          Measure.AbsolutelyContinuous.rfl (Measure.restrict_mono hImSub le_rfl).absolutelyContinuous
      have hGsh := hvSnd.aestronglyMeasurable.comp_quasiMeasurePreserving hQmp1
      exact compOp.continuous.comp_aestronglyMeasurable (hGsh.sub hvSnd.aestronglyMeasurable)
    have hM3 : AEStronglyMeasurable (fun x => (G x).comp (shrinkCLM lam - ContinuousLinearMap.id ℝ Cartesian)) μF := by
      let compOp : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
        (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip
          (shrinkCLM lam - ContinuousLinearMap.id ℝ Cartesian)
      exact compOp.continuous.comp_aestronglyMeasurable hvSnd.aestronglyMeasurable
    rw [eLpNorm_congr_ae hAeEq]
    refine (eLpNorm_add_le hM1 (hM2.add hM3) (by norm_num)).trans_lt ?_
    refine (add_le_add h1 ((eLpNorm_add_le hM2 hM3 (by norm_num)).trans
      (add_le_add (h2.trans h2'.le) h3))).trans_lt ?_
    rw [← ENNReal.ofReal_add hErr2.le hErr2.le, ← ENNReal.ofReal_add hErr2.le (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    linarith
  have hFstNorm : ‖(vψ : PeriodicSobolevJet h).fst - (v : PeriodicSobolevJet h).fst‖ < ε / 4 := by
    rw [← l2Norm_fundamentalTube_eq_lp hc]
    have hFstAe : liftField L (((vψ : PeriodicSobolevJet h).fst - (v : PeriodicSobolevJet h).fst))
        =ᵐ[μF] fun x => liftField L ψ x - liftField L (v : PeriodicSobolevJet h).fst x := by
      have hLiftSub : (⇑((vψ : PeriodicSobolevJet h).fst - (v : PeriodicSobolevJet h).fst))
          =ᵐ[volume.restrict (tube h)]
          fun q => ψ q - (v : PeriodicSobolevJet h).fst q := by
        filter_upwards [Lp.coeFn_sub (vψ : PeriodicSobolevJet h).fst (v : PeriodicSobolevJet h).fst,
          hvfst] with q hq hψq
        have hSub : ((vψ : PeriodicSobolevJet h).fst - (v : PeriodicSobolevJet h).fst) q =
            (vψ : PeriodicSobolevJet h).fst q - (v : PeriodicSobolevJet h).fst q := by
          simpa only [Pi.sub_apply] using hq
        change _ = ψ q - (v : PeriodicSobolevJet h).fst q
        rw [hSub, show (vψ : PeriodicSobolevJet h).fst q = ψ q from hψq]
      have hComp := hPres.quasiMeasurePreserving.ae_eq_comp hLiftSub
      filter_upwards [hComp] with x hx
      exact hx
    rw [l2Norm, eLpNorm_congr_ae hFstAe]
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hU_moll_bound).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hSndNorm : ‖(vψ : PeriodicSobolevJet h).snd - (v : PeriodicSobolevJet h).snd‖ <
      Real.sqrt 3 * (ε / 4) := by
    rw [← l2Norm_fundamentalTube_eq_lp hc]
    let Ddiff : Cartesian → Cartesian →L[ℝ] Cartesian :=
      fun x => fderiv ℝ (liftField L ψ) x - G x
    have hSndAe : liftField L (((vψ : PeriodicSobolevJet h).snd -
        (v : PeriodicSobolevJet h).snd)) =ᵐ[μF]
        fun x => cartesianFrobenius (Ddiff x) := by
      have hLiftSub := hPres.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_sub (vψ : PeriodicSobolevJet h).snd (v : PeriodicSobolevJet h).snd)
      filter_upwards [hLiftSub, hvsnd] with x hx hGrad
      have h1Eq : liftField L (vψ : PeriodicSobolevJet h).snd x =
          cartesianFrobenius (fderiv ℝ (liftField L ψ) x) := by
        rw [← hGrad, cartesianFrobenius_gradientOperator]
      have h2Eq : liftField L (v : PeriodicSobolevJet h).snd x = cartesianFrobenius (G x) := by
        dsimp only [G]
        exact (cartesianFrobenius_gradientOperator _).symm
      dsimp only [Function.comp_apply] at hx
      change ((vψ : PeriodicSobolevJet h).snd - (v : PeriodicSobolevJet h).snd)
          (periodicProjection L x) = _
      rw [hx]
      change liftField L (vψ : PeriodicSobolevJet h).snd x -
          liftField L (v : PeriodicSobolevJet h).snd x = cartesianFrobenius (Ddiff x)
      rw [h1Eq, h2Eq, ← map_sub]
    have hPt : ∀ x : Cartesian, ‖cartesianFrobenius (Ddiff x)‖ ≤ ‖(Real.sqrt 3) • Ddiff x‖ := by
      intro x
      have hSq := cartesianFrobenius_sq_le_three_opNorm_sq (Ddiff x)
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hSq' : ‖cartesianFrobenius (Ddiff x)‖ ^ 2 ≤ (Real.sqrt 3 * ‖Ddiff x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        exact hSq
      exact le_of_sq_le_sq hSq' (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hLpBound : eLpNorm (fun x => cartesianFrobenius (Ddiff x)) 2 μF <
        ENNReal.ofReal (Real.sqrt 3 * (ε / 4)) := by
      have h1 : eLpNorm (fun x => cartesianFrobenius (Ddiff x)) 2 μF ≤
          eLpNorm (fun x => Real.sqrt 3 • Ddiff x) 2 μF := eLpNorm_mono hPt
      have h2 : eLpNorm (fun x => Real.sqrt 3 • Ddiff x) 2 μF =
          ENNReal.ofReal (Real.sqrt 3) * eLpNorm Ddiff 2 μF := by
        rw [show (fun x => Real.sqrt 3 • Ddiff x) = Real.sqrt 3 • Ddiff from rfl,
          eLpNorm_const_smul (Real.sqrt 3) Ddiff 2 μF]
        simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine h1.trans_lt (h2 ▸ ?_)
      have hSqrtPos : 0 < ENNReal.ofReal (Real.sqrt 3) :=
        ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
      have hSqrtTop : ENNReal.ofReal (Real.sqrt 3) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm (ENNReal.ofReal (Real.sqrt 3)),
        mul_comm (ENNReal.ofReal (Real.sqrt 3))]
      exact ENNReal.mul_lt_mul_left hSqrtPos.ne' hSqrtTop hD_err_bound
    rw [l2Norm, eLpNorm_congr_ae hSndAe]
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hLpBound).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hTri : ‖vψ - v‖ ≤ ‖(vψ : PeriodicSobolevJet h).fst - (v : PeriodicSobolevJet h).fst‖ +
      ‖(vψ : PeriodicSobolevJet h).snd - (v : PeriodicSobolevJet h).snd‖ := by
    change ‖((vψ : PeriodicSobolevJet h) - (v : PeriodicSobolevJet h))‖ ≤ _
    have hN : ‖((vψ : PeriodicSobolevJet h) - (v : PeriodicSobolevJet h))‖ ^ 2 ≤
        (‖(vψ : PeriodicSobolevJet h).fst - (v : PeriodicSobolevJet h).fst‖ +
          ‖(vψ : PeriodicSobolevJet h).snd - (v : PeriodicSobolevJet h).snd‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(vψ : PeriodicSobolevJet h).fst - (v : PeriodicSobolevJet h).fst‖ ^ 2 +
          ‖(vψ : PeriodicSobolevJet h).snd - (v : PeriodicSobolevJet h).snd‖ ^ 2 ≤ _
      nlinarith [norm_nonneg ((vψ : PeriodicSobolevJet h).fst - (v : PeriodicSobolevJet h).fst),
        norm_nonneg ((vψ : PeriodicSobolevJet h).snd - (v : PeriodicSobolevJet h).snd)]
    exact le_of_sq_le_sq hN (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hSqrt3 : Real.sqrt 3 < 2 := by
    calc Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have hSumLt : ‖(vψ : PeriodicSobolevJet h).fst - (v : PeriodicSobolevJet h).fst‖ +
      ‖(vψ : PeriodicSobolevJet h).snd - (v : PeriodicSobolevJet h).snd‖ < ε := by
    nlinarith [hFstNorm, hSndNorm, hSqrt3]
  exact hTri.trans_lt hSumLt

end Density

