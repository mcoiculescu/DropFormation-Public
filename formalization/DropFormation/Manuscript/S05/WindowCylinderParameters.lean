import DropFormation.Manuscript.AppC.Lemma05Dilation
import DropFormation.Manuscript.S05.Theorem02FirstContact

/-!
# Radius, strain, and dilation on the actual characteristic window

The reference cylinder at each time has the radius at the moving centre
and the normalized force of that same slice. Its bounded measurable strain
defines the dilation used in the cylinder evolution estimate.
-/

namespace DropFormation.Manuscript.S05

open MeasureTheory Set
open AppC.Lemma05Dilation
open Theorem02WindowHypotheses Theorem02FirstContact Theorem02InductionQuantity

noncomputable section

namespace Theorem02WindowHypotheses.WindowData

variable {h u : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {vbar : ℝ → ℝ → ℝ}
  {Z : ℝ → ℝ} {v : ℝ → Cartesian → Cartesian} {t₀ z₀ α A K KE BD M₂ M : ℝ}

local notation "ρ" => h t₀ z₀
local notation "J" => normalizedTimes t₀ ρ

/-- The instantaneous cylinder radius, extended by one outside the time window. -/
def cylinderRadius (_win : WindowData h u T vbar Z v t₀ z₀ α A K KE BD M₂ M) (τ : ℝ) : ℝ := by
  classical
  exact if τ ∈ J then windowChart h Z t₀ ρ τ 0 else 1

/-- The cylinder strain prescribed by the normalized axial force, extended by zero. -/
def cylinderStrain (win : WindowData h u T vbar Z v t₀ z₀ α A K KE BD M₂ M) (τ : ℝ) : ℝ := by
  classical
  exact if τ ∈ J then (normalizedTension T t₀ ρ τ - win.cylinderRadius τ) /
    (3 * (win.cylinderRadius τ) ^ 2) else 0

variable (win : WindowData h u T vbar Z v t₀ z₀ α A K KE BD M₂ M)

theorem cylinderRadius_on {τ : ℝ} (hτ : τ ∈ J) :
    win.cylinderRadius τ = windowChart h Z t₀ ρ τ 0 := by
  simp only [cylinderRadius, ite_eq_left hτ]

theorem cylinderStrain_on {τ : ℝ} (hτ : τ ∈ J) :
    win.cylinderStrain τ = (normalizedTension T t₀ ρ τ - windowChart h Z t₀ ρ τ 0) /
      (3 * (windowChart h Z t₀ ρ τ 0) ^ 2) := by
  simp only [cylinderStrain, ite_eq_left hτ, win.cylinderRadius_on hτ]

include win in
theorem continuousOn_trajectory : ContinuousOn Z J :=
  fun τ hτ => (win.trajectory τ hτ).continuousWithinAt

theorem cylinderRadius_mem (hM : 0 ≤ M) (τ : ℝ) :
    win.cylinderRadius τ ∈ Icc (1 / 2 : ℝ) 2 := by
  by_cases hτ : τ ∈ J
  · rw [win.cylinderRadius_on hτ]
    exact win.radius_band τ hτ 0 (by simpa only [abs_zero] using hM)
  · rw [cylinderRadius, ite_eq_right hτ]
    norm_num [mem_Icc]

theorem abs_cylinderStrain_le (hM : 0 ≤ M) (τ : ℝ) :
    |win.cylinderStrain τ| ≤ 2 * (K + 2) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans
    (win.tension_bound 0 (zero_mem_normalizedTimes win.time_nonneg win.radius_pos))
  by_cases hτ : τ ∈ J
  · let R := win.cylinderRadius τ
    have hR := win.cylinderRadius_mem hM τ
    change (1 / 2 : ℝ) ≤ R ∧ R ≤ 2 at hR
    have hR₀ : 0 < R := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hR.1
    have hDen : 0 < 3 * R ^ 2 := by positivity
    have hDen' : (1 / 2 : ℝ) ≤ 3 * R ^ 2 := by
      nlinarith only [hR.1, sq_nonneg (R - (1 / 2 : ℝ))]
    rw [cylinderStrain, ite_eq_left hτ]
    change |(normalizedTension T t₀ ρ τ - R) / (3 * R ^ 2)| ≤ _
    rw [abs_div, abs_of_pos hDen]
    apply (div_le_iff₀ hDen).2
    calc
      |normalizedTension T t₀ ρ τ - R| ≤ |normalizedTension T t₀ ρ τ| + R := by
        simpa only [Real.norm_eq_abs, abs_of_pos hR₀] using
          (norm_sub_le (normalizedTension T t₀ ρ τ) R)
      _ ≤ K + 2 := add_le_add (win.tension_bound τ hτ) hR.2
      _ = 2 * (K + 2) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDen' (by positivity)
  · rw [cylinderStrain, ite_eq_right hτ, abs_zero]
    positivity

theorem measurable_cylinderRadius
    (hCont : ContinuousOn (fun τ => windowChart h Z t₀ ρ τ 0) J) :
    Measurable win.cylinderRadius := by
  have hJ : MeasurableSet J := measurableSet_Icc
  have hMain : Measurable (fun τ : J => windowChart h Z t₀ ρ τ 0) :=
    hCont.domRestrict.measurable
  refine measurable_of_restrict_of_restrict_compl hJ ?_ ?_
  · have hEq : (J : Set ℝ).domRestrict win.cylinderRadius =
        (fun τ : J => windowChart h Z t₀ ρ τ 0) :=
      funext fun τ => win.cylinderRadius_on τ.property
    rw [hEq]
    exact hMain
  · have hEq : (Jᶜ : Set ℝ).domRestrict win.cylinderRadius =
        (fun _ : ↥(Jᶜ : Set ℝ) => (1 : ℝ)) :=
      funext fun τ => ite_eq_right τ.property
    rw [hEq]
    exact measurable_const

theorem measurable_cylinderStrain (hR : Measurable win.cylinderRadius) :
    Measurable win.cylinderStrain := by
  have hJ : MeasurableSet J := measurableSet_Icc
  have hR' : Measurable (fun τ : J => win.cylinderRadius τ) :=
    hR.comp measurable_subtype_coe
  have hDen : Measurable (fun τ : J => 3 * (win.cylinderRadius τ) ^ (2 : ℕ)) :=
    measurable_const.mul (hR'.pow_const 2)
  have hMain : Measurable (fun τ : J => (normalizedTension T t₀ ρ τ - win.cylinderRadius τ) /
      (3 * (win.cylinderRadius τ) ^ 2)) := (win.tension_measurable.sub hR').div hDen
  refine measurable_of_restrict_of_restrict_compl hJ ?_ ?_
  · have hEq : (J : Set ℝ).domRestrict win.cylinderStrain =
        (fun τ : J => (normalizedTension T t₀ ρ τ - win.cylinderRadius τ) /
          (3 * (win.cylinderRadius τ) ^ 2)) := funext fun τ => ite_eq_left τ.property
    rw [hEq]
    exact hMain
  · have hEq : (Jᶜ : Set ℝ).domRestrict win.cylinderStrain =
        (fun _ : ↥(Jᶜ : Set ℝ) => (0 : ℝ)) :=
      funext fun τ => ite_eq_right τ.property
    rw [hEq]
    exact measurable_const

theorem integrable_cylinderStrain (hM : 0 ≤ M) (hR : Measurable win.cylinderRadius) :
    Integrable win.cylinderStrain volume := by
  have hJ : MeasurableSet J := measurableSet_Icc
  have hConst : IntegrableOn (fun _ : ℝ => 2 * (K + 2)) J volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  refine (hConst.integrable_indicator hJ).mono'
    (win.measurable_cylinderStrain hR).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
  rw [Real.norm_eq_abs]
  by_cases hτ : τ ∈ J
  · rw [indicator_of_mem hτ]
    exact win.abs_cylinderStrain_le hM τ
  · simp only [indicator_of_notMem hτ, cylinderStrain, ite_eq_right hτ, abs_zero, le_rfl]

theorem continuous_cylinderDilation (hM : 0 ≤ M) (hR : Measurable win.cylinderRadius) :
    Continuous (dilation win.cylinderStrain) :=
  Real.continuous_exp.comp ((win.integrable_cylinderStrain hM hR).continuous_primitive 0)

theorem cylinderDilation_mem (hM : 0 ≤ M) {τ : ℝ} (hτ : τ ∈ J) :
    dilation win.cylinderStrain τ ∈ Icc (Real.exp (-(2 * (K + 2)))) (Real.exp (2 * (K + 2))) :=
  dilation_bounds (fun r _ => win.abs_cylinderStrain_le hM r)
    ⟨(neg_le_neg (min_le_left 1 (t₀ / ρ))).trans hτ.1, hτ.2⟩

end Theorem02WindowHypotheses.WindowData

namespace Theorem02FirstContact.WindowFamily

variable {L α A K KE BD M₂ : ℝ}

private theorem continuous_holderEvaluation :
    Continuous (fun p : HolderProfile L 10 α × ℝ => liftCircle L p.1.val p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hz : Continuous (liftCircle L p.1.val) := p.1.property.1.continuous
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hNear₁ := (continuous_fst.tendsto p).eventually (Metric.ball_mem_nhds p.1 (half_pos hδ))
  have hNear₂ := ((hz.comp continuous_snd).tendsto p).eventually
    (Metric.ball_mem_nhds (liftCircle L p.1.val p.2) (half_pos hδ))
  filter_upwards [hNear₁, hNear₂] with q hq₁ hq₂
  have hEval := (lipschitzWith_holderProfile_eval (L := L) (k := 10) (α := α)
    (q.2 : AddCircle L)).dist_le_mul q.1 p.1
  have hNearEval : dist (liftCircle L q.1.val q.2) (liftCircle L p.1.val q.2) < δ / 2 :=
    (by simpa only [liftCircle, NNReal.coe_one, one_mul] using hEval :
      dist (liftCircle L q.1.val q.2) (liftCircle L p.1.val q.2) ≤ dist q.1 p.1).trans_lt
      (Metric.mem_ball.mp hq₁)
  exact (dist_triangle _ (liftCircle L p.1.val q.2) _).trans_lt
    (by simpa only [Function.comp_apply, add_halves] using add_lt_add hNearEval (Metric.mem_ball.mp hq₂))

variable (F : WindowFamily L α A K KE BD M₂) {t₀ z₀ M : ℝ} {Z : ℝ → ℝ}

local notation "ρ" => graphLift F.h t₀ z₀
local notation "J" => normalizedTimes t₀ ρ

theorem continuousOn_windowRadius (ht₀ : t₀ ∈ Icc 0 F.tb)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M) :
    ContinuousOn (fun τ => windowChart (graphLift F.h) Z t₀ ρ τ 0) J := by
  have hTime : Continuous (physicalTime t₀ ρ) := by
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hPath : ContinuousOn (fun τ => (F.h (physicalTime t₀ ρ τ), Z τ)) J :=
    (F.graph_continuous.comp hTime.continuousOn (fun τ hτ => by
      have hMem := physicalTime_mem win.radius_pos hτ
      exact ⟨hMem.1, hMem.2.trans ht₀.2⟩)).prodMk win.continuousOn_trajectory
  have hEval : Continuous (fun p : HolderProfile L 10 α × ℝ => liftCircle L p.1.val p.2) :=
    continuous_holderEvaluation
  refine ((hEval.comp_continuousOn hPath).div_const ρ).congr ?_
  intro τ _
  simp only [windowChart, AppF.Lemma03.radiusFrame, mul_zero, add_zero, Function.comp_apply, graphLift]

/-- The actual radius, strain, and dilation are admissible coefficients for the cylinder propagator. -/
theorem cylinderParameters (ht₀ : t₀ ∈ Icc 0 F.tb) (hM : 0 ≤ M)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M) :
    Measurable win.cylinderRadius ∧ Measurable win.cylinderStrain ∧
      Measurable (dilation win.cylinderStrain) ∧
      ∀ τ ∈ J, win.cylinderRadius τ ∈ Icc (1 / 2 : ℝ) 2 ∧
        |win.cylinderStrain τ| ≤ 2 * (K + 2) ∧
        dilation win.cylinderStrain τ ∈ Icc (Real.exp (-(2 * (K + 2)))) (Real.exp (2 * (K + 2))) := by
  have hR := win.measurable_cylinderRadius (F.continuousOn_windowRadius ht₀ win)
  exact ⟨hR, win.measurable_cylinderStrain hR, (win.continuous_cylinderDilation hM hR).measurable,
    fun τ hτ => ⟨win.cylinderRadius_mem hM τ, win.abs_cylinderStrain_le hM τ,
      win.cylinderDilation_mem hM hτ⟩⟩

end Theorem02FirstContact.WindowFamily

end

end DropFormation.Manuscript.S05
