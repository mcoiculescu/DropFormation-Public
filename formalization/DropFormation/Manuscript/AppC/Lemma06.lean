import DropFormation.Manuscript.AppB.Lemma01
import DropFormation.Manuscript.AppC.Lemma06Statement
import DropFormation.Manuscript.AppC.Lemma06HigherRegularity
import DropFormation.Manuscript.AppC.Lemma06MovingEquation
import DropFormation.Manuscript.AppC.Lemma03

/-!
# Appendix C Lemma C.6 (Linearized window equation and remainder estimates)

Proves the full manuscript statement `DropFormation.Manuscript.AppC.Lemma06Statement.statement`
by combining:
1. `AppC.Lemma06MovingEquation.moving_frame_equation_of_inputs` (`\eqref{win:lin:remeq}`); and
2. `AppC.Lemma06HigherRegularity.slice_rem_of_inputs` (`\eqref{win:lin:rem}` on each time slice),
whose single-slice form `slice_rem_of_inputs : AppC.Lemma06SliceStatement.statement` is also
re-exported directly.
-/

namespace DropFormation.Manuscript.AppC.Lemma06

open Filter MeasureTheory Set
open scoped Pointwise
open AppC.Lemma06HigherRegularity
open AppC.Lemma06MovingEquation
open AppC.Lemma06SliceStatement
open AppC.Lemma06Statement
open AppC.WindowSetting
open AppF.Lemma03Statement
open AppF.Lemma03WindowEnergyForm
open S02.Prop01Balance (sectionFlux sectionFlux_eq_disc sectionPoint)
open S05.Theorem02FirstContact (graphTension graphWindowVelocity graphMeanVelocity)
open S05.Theorem02InductionQuantity (graphLift)
open S05.Theorem02WindowHypotheses (normalizedTimes normalizedTension physicalTime physicalTime_mem windowChart)

noncomputable section

private theorem dilate_sectionPoint_zero (ρ Z : ℝ) (x : Transverse) :
    ρ • sectionPoint x 0 + EuclideanSpace.single (2 : Fin 3) Z = sectionPoint (ρ • x) Z := by
  ext i
  fin_cases i <;> simp [sectionPoint, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]

private theorem continuous_sectionPoint (Z : ℝ) :
    Continuous (fun x : Transverse => sectionPoint x Z) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  · exact continuous_const

private theorem sectionPoint_mem_liftedClosedTube {L : ℝ} {h : AddCircle L → ℝ} {Z : ℝ}
    (hRadius : 0 < liftCircle L h Z) {x : Transverse}
    (hx : x ∈ Metric.closedBall 0 (liftCircle L h Z)) : sectionPoint x Z ∈ liftedClosedTube h := by
  have hMap : MapsTo (fun y : Transverse => (y, (Z : AddCircle L)))
      (Metric.ball 0 (liftCircle L h Z)) (tube h) := by
    intro y hy
    change ‖y‖ < liftCircle L h Z
    simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hClosure : x ∈ closure (Metric.ball 0 (liftCircle L h Z)) := by
    rwa [closure_ball _ hRadius.ne']
  have hProjection : periodicProjection L (sectionPoint x Z) = (x, (Z : AddCircle L)) := by
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl
  change periodicProjection L (sectionPoint x Z) ∈ closure (tube h)
  rw [hProjection]
  exact hMap.closure (continuous_id.prodMk continuous_const) hClosure

private theorem sectionMean_windowVelocity_zero_of_stokes
    {L : ℝ} [Fact (0 < L)] (S : Slice L) (Z ρ : ℝ) (hρ : 0 < ρ)
    (hRadius : 0 < liftCircle L S.h Z) :
    let c := S02.Prop01.meanVelocity (fun x _ => liftCircle L S.h x)
      (S02.Prop01.flux (fun _ => S.h) (fun _ => S.v)) Z 0
    sectionMean (radiusFrame (liftCircle L S.h) Z ρ) (windowVelocity S.v Z ρ c) 0 = 0 := by
  intro c
  let a := liftCircle L S.h Z
  let b := radiusFrame (liftCircle L S.h) Z ρ
  let u := windowVelocity S.v Z ρ c
  let f : Transverse → ℝ := fun y => liftField L S.v (sectionPoint y Z) 2
  have hb0 : b 0 = a / ρ := by
    simp only [b, radiusFrame, a, mul_zero, add_zero]
  have hSection : ContinuousOn f (Metric.closedBall 0 a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
      (S.stokes.velocityClosure.continuousOn.comp (continuous_sectionPoint Z).continuousOn
        (fun _ hx => sectionPoint_mem_liftedClosedTube hRadius hx))
  have hArea : volume.real (Metric.ball (0 : Transverse) a) = Real.pi * a ^ 2 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hRadius.le, ENNReal.toReal_ofReal Real.pi_pos.le,
      mul_comm]
  have hFinite : (volume : Measure Transverse) (Metric.ball 0 a) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have : IsFiniteMeasure ((volume : Measure Transverse).restrict (Metric.ball 0 a)) :=
    isFiniteMeasure_restrict.mpr hFinite.ne
  have hIntegrable : IntegrableOn f (Metric.ball 0 a) :=
    hSection.integrableOn_of_subset_isCompact (isCompact_closedBall _ _)
      Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall hFinite.ne
  have hC : c = (∫ y in Metric.ball 0 a, f y) / (Real.pi * a ^ 2) := by
    change sectionFlux S.h S.v Z / (Real.pi * a ^ 2) = _
    rw [sectionFlux_eq_disc]
    congr 1
    apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
    intro y _
    have hProj : periodicProjection L (sectionPoint y Z) = (y, (Z : AddCircle L)) := by
      apply Prod.ext
      · ext i
        fin_cases i <;> rfl
      · rfl
    change axialVelocity S.v (y, (Z : AddCircle L)) =
      axialVelocity S.v (periodicProjection L (sectionPoint y Z))
    rw [hProj]
  have hDenom : Real.pi * a ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ hRadius.ne')
  have hCancels : (∫ y in Metric.ball 0 a, f y - c) = 0 := by
    have hProduct : (Real.pi * a ^ 2) * c = ∫ y in Metric.ball 0 a, f y := by
      rw [hC, mul_comm (Real.pi * a ^ 2), div_mul_cancel₀ _ hDenom]
    rw [integral_sub hIntegrable (integrable_const c), setIntegral_const, smul_eq_mul,
      hArea, hProduct, sub_self]
  have hBall : ρ • Metric.ball (0 : Transverse) (b 0) = Metric.ball 0 a := by
    rw [smul_ball hρ.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hρ, hb0,
      mul_comm ρ, div_mul_cancel₀ _ hρ.ne']
  have hIntegral : (∫ x in Metric.ball 0 (b 0), u (sectionPoint x 0) 2) = 0 := by
    calc
      (∫ x in Metric.ball 0 (b 0), u (sectionPoint x 0) 2)
          = ∫ x in Metric.ball 0 (b 0), f (ρ • x) - c := by
            apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
            intro x _
            change ((liftField L S.v (ρ • sectionPoint x 0 + EuclideanSpace.single (2 : Fin 3) Z) -
              EuclideanSpace.single (2 : Fin 3) c : Cartesian) 2) = f (ρ • x) - c
            simp [dilate_sectionPoint_zero, PiLp.sub_apply, f]
      _ = (ρ ^ Module.finrank ℝ Transverse)⁻¹ • ∫ y in ρ • Metric.ball 0 (b 0), f y - c :=
            Measure.setIntegral_comp_smul_of_pos volume (fun y => f y - c) _ hρ
      _ = 0 := by rw [hBall, hCancels, smul_zero]
  unfold sectionMean
  rw [hIntegral, zero_div]

/-- Single-slice form of `\eqref{win:lin:rem}` in Lemma C.6. -/
theorem slice_rem_of_inputs (hB1 : AppB.Lemma01Statement.statement) :
    AppC.Lemma06SliceStatement.statement :=
  AppC.Lemma06HigherRegularity.slice_rem_of_inputs hB1

/-- Full statement of Appendix C Lemma C.6, proved from `AppB.Lemma01Statement.statement`
and `AppC.Lemma03.result` (plus `AppC.Lemma02.result` inside `Lemma06HigherRegularity`). -/
theorem of_inputs (hB1 : AppB.Lemma01Statement.statement) :
    AppC.Lemma06Statement.statement := by
  obtain ⟨δ_eq, hδ_eq, hEq⟩ := moving_frame_equation_of_inputs hB1 AppC.Lemma03.result
  obtain ⟨θ, hθ0, hθ1, δ_rem, hδ_rem, hSlice⟩ := slice_rem_of_inputs hB1
  refine ⟨θ, hθ0, hθ1, min δ_rem δ_eq, lt_min hδ_rem hδ_eq, ?_⟩
  refine ⟨?_, ?_⟩
  · intro L α tb h velocity pressure hα0 hα1 hStokes Z t₀ z₀ ε K KE M hWin hM hSmall s hs ζ hζ
    exact hEq L α tb h velocity pressure hα0 hα1 hStokes Z t₀ z₀ ε K KE M hWin hM
      (hSmall.trans (min_le_right _ _)) s hs ζ hζ
  · intro m σ Lb hm4 hm9 hσ0
    obtain ⟨C, hC0, hSliceBound⟩ := hSlice m σ Lb hm4 hm9 hσ0
    refine ⟨C, hC0, ?_⟩
    intro L α tb h velocity pressure hα0 hα1 hStokes Z t₀ z₀ ε K KE M hWin hM hSmall hσα
      s hs ρ_I hρI0 hρIBnd hbHolder
    have : Fact (0 < L) := ⟨hStokes.period_pos⟩
    let ρ₀ := graphLift h t₀ z₀
    have hρ₀ : 0 < ρ₀ := hStokes.graph_positive t₀ hWin.centre_time z₀
    let t := physicalTime t₀ ρ₀ s
    have htMem : t ∈ Icc 0 tb := by
      have hm := physicalTime_mem hρ₀ hs
      exact ⟨hm.1, hm.2.trans hWin.centre_time.2⟩
    let S : Slice L := {
      h := (h t).val
      v := velocity t
      p := pressure t
      smooth := (h t).property.1.of_le (by norm_num)
      pos := fun z => QuotientAddGroup.induction_on z fun x => hStokes.graph_positive t htMem x
      stokes := hStokes.stokes t htMem
    }
    let c := graphMeanVelocity h velocity t (Z s)
    have hMeanZero : sectionMean (radiusFrame (liftCircle L S.h) (Z s) ρ₀)
        (windowVelocity S.v (Z s) ρ₀ c) 0 = 0 :=
      sectionMean_windowVelocity_zero_of_stokes S (Z s) ρ₀ hρ₀
        (hStokes.graph_positive t htMem (Z s))
    have hWinSlice : SliceWindow S (Z s) ρ₀ c α ε K KE M := {
      alpha_pos := hα0
      alpha_lt_one := hα1
      scale_radius_pos := hρ₀
      scale_pos := hWin.scale_pos
      energy_nonneg := hWin.energy_nonneg
      mean_zero := hMeanZero
      radius_band := hWin.radius_band s hs
      derivatives := hWin.derivatives s hs
      fourth_modulus := hWin.fourth_modulus s hs
      tension_bound := hWin.tension_bound s hs
      strain := hWin.strain s hs
    }
    exact hSliceBound hStokes.period_pos S (Z s) ρ₀ c α ε K KE M hWinSlice hM
      (hSmall.trans (min_le_left _ _)) hσα ρ_I hρI0 hρIBnd hbHolder

/-- The single-slice estimate of Lemma C.6. -/
theorem slice_rem_result : Lemma06SliceStatement.statement :=
  slice_rem_of_inputs AppB.Lemma01.result

/-- Lemma C.6 on moving-window localization. -/
theorem result : Lemma06Statement.statement :=
  of_inputs AppB.Lemma01.result

end

end DropFormation.Manuscript.AppC.Lemma06
