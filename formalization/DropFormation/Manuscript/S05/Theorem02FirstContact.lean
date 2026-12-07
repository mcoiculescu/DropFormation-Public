import DropFormation.Definitions.Evolution
import DropFormation.Manuscript.AppC.Lemma05BlockInterpolation
import DropFormation.Manuscript.AppE.Lemma01PairQuotient
import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S05.Theorem02InductionQuantity
import DropFormation.Manuscript.S05.Theorem02Recenter

/-!
# Closing the moving-window induction

The interpolation and localized tenth-derivative estimate enter with
their individual hypotheses and constants. The compact induction
quantity supplies the common bound on each time prefix, and continuity
rules out the first contact with the selected threshold.
-/

open Set
open scoped ContDiff

namespace DropFormation.Manuscript.S05.Theorem02FirstContact

open Theorem02HolderNorm Theorem02PrefixSup Theorem02WindowHypotheses
open Theorem02InductionQuantity
open AppC.Lemma05BlockInterpolation AppE.Lemma01PairQuotient

/-- The physical tension obtained from the instantaneous Stokes fields. -/
noncomputable def graphTension {L α : ℝ} (h : ℝ → HolderProfile L 10 α)
    (v : ℝ → Velocity L) (p : ℝ → Pressure L) : ℝ → ℝ :=
  S02.Prop01.tension 1 1 (fun t => (h t).val) v p

/-- The section mean of the physical axial velocity. -/
noncomputable def graphMeanVelocity {L α : ℝ} (h : ℝ → HolderProfile L 10 α)
    (v : ℝ → Velocity L) (t z : ℝ) : ℝ :=
  S02.Prop01.meanVelocity (fun x τ => graphLift h τ x)
    (S02.Prop01.flux (fun τ => (h τ).val) v) z t

/-- The physical velocity in radius coordinates, with the translation of
the section mean subtracted from the axial component. -/
noncomputable def graphWindowVelocity {L α : ℝ} (h : ℝ → HolderProfile L 10 α)
    (v : ℝ → Velocity L) (Z : ℝ → ℝ) (t₀ z₀ τ : ℝ) (x : Cartesian) : Cartesian :=
  let ρ := graphLift h t₀ z₀
  let t := physicalTime t₀ ρ τ
  liftField L (v t) (ρ • x + EuclideanSpace.single (2 : Fin 3) (Z τ)) -
    EuclideanSpace.single (2 : Fin 3) (graphMeanVelocity h v t (Z τ))

/-- The graph, fields, and the window hypotheses of Theorem 5.2. -/
structure WindowFamily (L α A K KE BD M₂ : ℝ) where
  tb : ℝ
  h : ℝ → HolderProfile L 10 α
  u : ℝ → ℝ → ℝ
  velocity : ℝ → Velocity L
  pressure : ℝ → Pressure L
  period_pos : 0 < L
  end_nonneg : 0 ≤ tb
  graph_continuous : ContinuousOn h (Icc 0 tb)
  graph_positive : ∀ t ∈ Icc 0 tb, ∀ z, 0 < graphLift h t z
  smooth_positive_time : IsSmoothPositiveTime (fun t => (h t).val) tb
  stokes : ∀ t ∈ Icc 0 tb, ClassicalStokes 1 1 (h t).val (velocity t) (pressure t)
  kinematic : KinematicOn (Icc 0 tb) (fun t => (h t).val) velocity
  scale_continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 tb ×ˢ univ)
  scale_positive : ∀ t ∈ Icc 0 tb, ∀ z, 0 < u t z
  scale_periodic : ∀ t ∈ Icc 0 tb, Function.Periodic (u t) L
  windows : ∀ t ∈ Icc 0 tb, ∀ z, ∃ (Z : ℝ → ℝ) (M : ℝ),
    WindowData (graphLift h) u (graphTension h velocity pressure) (graphMeanVelocity h velocity)
      Z (graphWindowVelocity h velocity Z t z) t z α A K KE BD M₂ M

namespace WindowFamily

variable {L α A K KE BD M₂ : ℝ}

/-- The uniform smallness condition on the moving-window scales. -/
def scalesAtMost (F : WindowFamily L α A K KE BD M₂) (ε₀ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 F.tb, ∀ z, F.u t z ≤ ε₀

/-- The fixed-centre norm of one radius-frame derivative. -/
noncomputable def jetNorm (F : WindowFamily L α A K KE BD M₂)
    (t z : ℝ) (j : ℕ) : ℝ :=
  holderNorm (α / 2) (iteratedDeriv j (centerChart (graphLift F.h) t z))

private theorem continuous_centreScore (F : WindowFamily L α A K KE BD M₂)
    (hα : 0 < α) (hα₁ : α < 1) :
    ContinuousOn (fun p : ℝ × CentreIndex L => centreScore F.h F.u p.1 p.2)
      (Icc 0 F.tb ×ˢ univ) :=
  continuousOn_centreScore hα hα₁ F.end_nonneg F.h F.u F.graph_continuous F.graph_positive
    F.scale_continuous F.scale_positive

theorem centerChart_contDiff (F : WindowFamily L α A K KE BD M₂) (t z : ℝ) :
    ContDiff ℝ 10 (centerChart (graphLift F.h) t z) := by
  exact (((F.h t).property.1.comp
    (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const (graphLift F.h t z))

private theorem chartScore_le_iff (F : WindowFamily L α A K KE BD M₂)
    {t z D : ℝ} {j : ℕ} (ht : t ∈ Icc 0 F.tb) :
    chartScore F.h F.u t z j ≤ D ↔ F.jetNorm t z j ≤ D * (F.u t z) ^ (4 + α) := by
  have hu := F.scale_positive t ht z
  unfold chartScore jetNorm
  rw [Real.rpow_neg hu.le, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hu _)]

/-- A bound on the induction quantity controls every high derivative
and its Hölder increment on a slice of an actual characteristic window. -/
theorem highDerivative_bounds (F : WindowFamily L α A K KE BD M₂)
    (hα : 0 < α) (hα₁ : α < 1) (hA : 0 ≤ A) {B : ℝ} (hB : 0 ≤ B)
    {T t₀ z₀ M τ : ℝ} {Z : ℝ → ℝ}
    (hT : T ∈ Icc 0 F.tb) (ht₀ : t₀ ∈ Icc 0 T)
    (hN : inductionQuantity F.h F.u T ≤ B)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M)
    (hτ : τ ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀)) :
    let b := windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) τ
    let D := (2 : ℝ) ^ (12 : ℕ) * (B * (A * F.u t₀ z₀) ^ (4 + α))
    ∀ j : ℕ, 5 ≤ j → j ≤ 10 →
      (∀ x ∈ Icc (-M) M, |iteratedDeriv j b x| ≤ D) ∧
      (∀ x ∈ Icc (-M) M, ∀ y ∈ Icc (-M) M,
        |iteratedDeriv j b x - iteratedDeriv j b y| ≤ D * |x - y| ^ (α / 2)) := by
  let : Fact (0 < L) := ⟨F.period_pos⟩
  let ρ := graphLift F.h t₀ z₀
  let t := physicalTime t₀ ρ τ
  have hTime := physicalTime_mem win.radius_pos hτ
  have ht : t ∈ Icc 0 T := ⟨hTime.1, hTime.2.trans ht₀.2⟩
  have htFull : t ∈ Icc 0 F.tb := ⟨ht.1, ht.2.trans hT.2⟩
  have hσ₀ : 0 ≤ α / 2 := by linarith only [hα]
  have hσ₁ : α / 2 ≤ 1 := by linarith only [hα₁]
  have hαGap : α / 2 < α := by linarith only [hα]
  exact Theorem02Recenter.highDerivative_bounds_of_unitCharts
    (h := graphLift F.h t) (u := F.u t) (z := Z τ) (ρ := ρ)
    (B := B) (A := A) (ε := F.u t₀ z₀) (κ := 4 + α) (σ := α / 2)
    (F.h t).property.1 win.radius_pos hσ₀ hσ₁ hB (by linarith only [hα])
    (mul_nonneg hA win.scale_pos.le)
    (fun x hx => win.radius_band τ hτ x (abs_le.mpr hx))
    (fun x hx => ⟨(F.scale_positive t htFull _).le, (win.scale_ratio τ hτ x (abs_le.mpr hx)).2⟩)
    (by
      intro x hx j hj₅ hj₁₀
      let z := Z τ + ρ * x
      have hs := chartScore_le_inductionQuantity F.h F.u
        (F.continuous_centreScore hα hα₁) hT ht (F.scale_periodic t htFull) hj₅ hj₁₀ (z := z)
      have hNorm := (F.chartScore_le_iff htFull).1 (hs.trans hN)
      constructor
      · intro s hs₀
        have hc : ContinuousOn (iteratedDeriv j (centerChart (graphLift F.h) t z)) UnitChart :=
          ((F.centerChart_contDiff t z).continuous_iteratedDeriv j
            (by exact_mod_cast hj₁₀)).continuousOn
        exact (abs_le_holderNorm (σ := α / 2) hc hs₀).trans hNorm
      · intro s hs₀ w hw
        obtain ⟨K', hK', hMod⟩ := exists_centerChart_holder_bound hα.le hα₁.le
          F.end_nonneg F.h F.graph_continuous F.graph_positive (by omega : 1 ≤ j) hj₁₀
        exact (abs_increment_le_holderNorm hαGap hK'
          (fun a _ b _ => hMod t htFull z a b) hs₀ hw).trans
          (mul_le_mul_of_nonneg_right hNorm (Real.rpow_nonneg (abs_nonneg _) _)))

/-- The scale smallness threshold can enforce a fixed lower bound on the
width of the physical window. -/
theorem window_width_of_smallness {h u : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {vbar : ℝ → ℝ → ℝ}
    {Z : ℝ → ℝ} {v : ℝ → Cartesian → Cartesian} {t z α A K KE BD M₂ M : ℝ}
    (data : WindowData h u T vbar Z v t z α A K KE BD M₂ M)
    {m : ℝ} (hm : 0 ≤ m) (hM₂ : 1 ≤ M₂) (hu : u t z ≤ Real.exp (-m)) : m ≤ M := by
  have hLog := Real.log_le_log data.scale_pos hu
  rw [Real.log_exp] at hLog
  have hLog' : m ≤ Real.log (1 / u t z) := by
    rw [one_div, Real.log_inv]
    linarith only [hLog]
  exact (hLog'.trans (le_mul_of_one_le_left (hm.trans hLog') hM₂)).trans
    data.width_lower

theorem two_le_window_width {h u : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {vbar : ℝ → ℝ → ℝ}
    {Z : ℝ → ℝ} {v : ℝ → Cartesian → Cartesian} {t z α A K KE BD M₂ M : ℝ}
    (data : WindowData h u T vbar Z v t z α A K KE BD M₂ M)
    (hM₂ : 1 ≤ M₂) (hu : u t z ≤ Real.exp (-2)) : 2 ≤ M :=
  window_width_of_smallness data (by norm_num) hM₂ hu

/-- The early face through order eleven directly bounds the initial
induction quantity. -/
theorem inductionQuantity_zero_le (F : WindowFamily L α A K KE BD M₂)
    (hα : 0 < α) (hα₁ : α < 1) (hBD : 0 ≤ BD) (hM₂ : 1 ≤ M₂)
    (hSmall : F.scalesAtMost (Real.exp (-2))) :
    inductionQuantity F.h F.u 0 ≤ 3 * BD := by
  let : Nonempty (Icc (0 : ℝ) L) := ⟨⟨0, le_rfl, F.period_pos.le⟩⟩
  apply prefixSup_zero_le
  intro p
  let z : ℝ := p.1.1
  let j : ℕ := 5 + p.2.val
  have hj₅ : 5 ≤ j := by dsimp [j]; omega
  have hj₁₀ : j ≤ 10 := by
    have := p.2.isLt
    dsimp [j]
    omega
  have h0 : (0 : ℝ) ∈ Icc 0 F.tb := ⟨le_rfl, F.end_nonneg⟩
  obtain ⟨Z, M, win⟩ := F.windows 0 h0 z
  have hM := two_le_window_width win hM₂ (hSmall 0 h0 z)
  have hM₁ : 1 ≤ M := by linarith only [hM]
  let b := centerChart (graphLift F.h) 0 z
  let D := BD * (F.u 0 z) ^ (4 + α)
  have hD : 0 ≤ D := mul_nonneg hBD (Real.rpow_nonneg win.scale_pos.le _)
  have hBounds (i : ℕ) (hi₅ : 5 ≤ i) (hi₁₁ : i ≤ 11) (x : ℝ) (hx : x ∈ UnitChart) :
      |iteratedDeriv i b x| ≤ D :=
    win.initial_chart_derivatives hM₁ hx i hi₅ hi₁₁
  have hDeriv (x : ℝ) (hx : x ∈ UnitChart) :
      HasDerivAt (iteratedDeriv j b) (iteratedDeriv (j + 1) b x) x := by
    have hDiff : DifferentiableAt ℝ (iteratedDeriv j b) x := by
      rcases lt_or_eq_of_le hj₁₀ with hLt | hEq
      · exact (F.centerChart_contDiff 0 z).differentiable_iteratedDeriv j
          (by exact_mod_cast hLt) x
      · rw [hEq]
        exact win.initial_tenth_differentiableAt_full
          ⟨by linarith only [hM, hx.1], by linarith only [hM, hx.2]⟩
    exact hDiff.hasDerivAt.congr_deriv (congrFun (iteratedDeriv_succ (n := j) (f := b)) x).symm
  have hNorm : F.jetNorm 0 z j ≤ 3 * D := holderNorm_le_of_derivative
    (div_nonneg hα.le (by norm_num)) (by linarith only [hα₁]) hD
    (hBounds j hj₅ (by omega)) hDeriv (hBounds (j + 1) (by omega) (by omega))
  change chartScore F.h F.u 0 z j ≤ 3 * BD
  apply (F.chartScore_le_iff h0).2
  exact hNorm.trans_eq (by dsimp [D]; ring)

/-- The intermediate derivative estimate produced by recentering,
Taylor localization and the line interpolation. -/
def IntermediateEstimates (F : WindowFamily L α A K KE BD M₂) (C B T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ z : ℝ, ∀ j : ℕ, 5 ≤ j → j ≤ 9 →
    F.jetNorm t z j ≤ C * (F.u t z) ^ (4 + α) * (1 + B) ^ (((j : ℝ) - 4) / 6)

/-- The tenth derivative estimate produced by the differentiated
moving-window equation and the localized Duhamel bound. -/
def TenthEstimate (F : WindowFamily L α A K KE BD M₂) (C B T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ z : ℝ,
    F.jetNorm t z 10 ≤ C * (F.u t z) ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))

private theorem inductionQuantity_improves (F : WindowFamily L α A K KE BD M₂)
    {CI CT B T : ℝ} (hT : T ∈ Icc 0 F.tb)
    (hCI : 0 ≤ CI) (hCT : 0 ≤ CT) (hBD : 0 ≤ BD) (hB : 0 ≤ B)
    (hI : F.IntermediateEstimates CI B T) (hTop : F.TenthEstimate CT B T) :
    inductionQuantity F.h F.u T ≤ (CI + CT) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ)) := by
  let : Nonempty (Icc (0 : ℝ) L) := ⟨⟨0, le_rfl, F.period_pos.le⟩⟩
  apply prefixSup_le hT.1
  intro t ht p
  let j : ℕ := 5 + p.2.val
  let z : ℝ := p.1.1
  let H := 1 + BD + (1 + B) ^ (5 / 6 : ℝ)
  have hj₅ : 5 ≤ j := by dsimp [j]; omega
  have hj₁₀ : j ≤ 10 := by
    have := p.2.isLt
    dsimp [j]
    omega
  have htFull : t ∈ Icc 0 F.tb := ⟨ht.1, ht.2.trans hT.2⟩
  have hu := F.scale_positive t htFull z
  have hPow₀ : 0 ≤ (1 + B) ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hH₀ : 0 ≤ H := add_nonneg (add_nonneg zero_le_one hBD) hPow₀
  change chartScore F.h F.u t z j ≤ (CI + CT) * H
  apply (F.chartScore_le_iff htFull).2
  rcases lt_or_eq_of_le hj₁₀ with hLow | hTopOrder
  · have hLow' : j ≤ 9 := by omega
    have hLowR : (j : ℝ) ≤ 9 := by exact_mod_cast hLow'
    have hPower : (1 + B) ^ (((j : ℝ) - 4) / 6) ≤ (1 + B) ^ (5 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hLowR])
    have hH : (1 + B) ^ (((j : ℝ) - 4) / 6) ≤ H :=
      hPower.trans (le_add_of_nonneg_left (by positivity))
    calc
      _ ≤ CI * (F.u t z) ^ (4 + α) * (1 + B) ^ (((j : ℝ) - 4) / 6) :=
        hI t ht z j hj₅ hLow'
      _ ≤ CI * (F.u t z) ^ (4 + α) * H :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg hCI (Real.rpow_nonneg hu.le _))
      _ = CI * H * (F.u t z) ^ (4 + α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCT) hH₀)
        (Real.rpow_nonneg hu.le _)
  · rw [hTopOrder]
    calc
      _ ≤ CT * (F.u t z) ^ (4 + α) * H := hTop t ht z
      _ = CT * H * (F.u t z) ^ (4 + α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCI) hH₀)
        (Real.rpow_nonneg hu.le _)

end WindowFamily

/-- The intermediate orders may be supplied uniformly after the induction
threshold has been fixed. -/
def HasWindowInterpolation (α A K BD M₂ CI : ℝ) : Prop :=
  ∀ KE ≥ 1, ∀ B ≥ 0, ∃ ε₀ > (0 : ℝ), ∀ (L : ℝ) (F : WindowFamily L α A K KE BD M₂),
    F.scalesAtMost ε₀ → ∀ T ∈ Icc 0 F.tb, inductionQuantity F.h F.u T ≤ B →
      F.IntermediateEstimates CI B T

/-- The top order may be supplied by the localized ninth differentiated
equation and its Duhamel estimate. -/
def HasWindowTenthEstimate (α A K BD M₂ CT : ℝ) : Prop :=
  ∀ KE ≥ 1, ∀ B ≥ 0, ∃ ε₀ > (0 : ℝ), ∀ (L : ℝ) (F : WindowFamily L α A K KE BD M₂),
    F.scalesAtMost ε₀ → ∀ T ∈ Icc 0 F.tb, inductionQuantity F.h F.u T ≤ B →
      F.TenthEstimate CT B T

/-- Given the interpolation and tenth-derivative suppliers, choose the
induction threshold before the smallness threshold. The output constant
is uniform in the strain constant `KE`. -/
theorem window_center_bounds_of_suppliers {α A K BD M₂ CI CT : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hBD : 1 ≤ BD) (hM₂ : 1 ≤ M₂)
    (hCI : 0 ≤ CI) (hCT : 0 ≤ CT)
    (middle : HasWindowInterpolation α A K BD M₂ CI)
    (tenth : HasWindowTenthEstimate α A K BD M₂ CT) :
    ∃ C > (0 : ℝ), ∀ KE ≥ 1, ∃ ε₀ > (0 : ℝ), ∀ (L : ℝ) (F : WindowFamily L α A K KE BD M₂),
      F.scalesAtMost ε₀ → ∀ t ∈ Icc 0 F.tb, ∀ z : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      |iteratedDeriv j (centerChart (graphLift F.h) t z) 0| =
        |AppF.Lemma03.jet (graphLift F.h t) j z| ∧
      |iteratedDeriv j (centerChart (graphLift F.h) t z) 0| ≤
        C * (F.u t z) ^ min (j : ℝ) (4 + α) := by
  have hBD₀ : 0 ≤ BD := zero_le_one.trans hBD
  obtain ⟨B, hBbase, hB, hImprove⟩ :=
    exists_movingWindow_threshold (add_nonneg hCI hCT) hBD₀ (3 * BD + 1)
  refine ⟨B, hB, ?_⟩
  intro KE hKE
  obtain ⟨εI, hεI, hI⟩ := middle KE hKE B hB.le
  obtain ⟨εT, hεT, hTop⟩ := tenth KE hKE B hB.le
  let ε₀ := min (Real.exp (-2)) (min εI εT)
  have hε₀ : 0 < ε₀ := lt_min (Real.exp_pos _) (lt_min hεI hεT)
  refine ⟨ε₀, hε₀, ?_⟩
  intro L F hSmall
  let : Fact (0 < L) := ⟨F.period_pos⟩
  have hEarly : F.scalesAtMost (Real.exp (-2)) := fun t ht z =>
    (hSmall t ht z).trans (min_le_left _ _)
  have hISmall : F.scalesAtMost εI := fun t ht z =>
    (hSmall t ht z).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTSmall : F.scalesAtMost εT := fun t ht z =>
    (hSmall t ht z).trans ((min_le_right _ _).trans (min_le_right _ _))
  let N := inductionQuantity F.h F.u
  have hN : ContinuousOn N (Icc 0 F.tb) :=
    continuousOn_inductionQuantity hα hα₁ F.end_nonneg F.h F.u
      F.graph_continuous F.graph_positive F.scale_continuous F.scale_positive
  have hInitial : N 0 < B :=
    (F.inductionQuantity_zero_le hα hα₁ hBD₀ hM₂ hEarly).trans_lt
      (lt_of_lt_of_le (by linarith) hBbase)
  have hAll (t : ℝ) (ht : t ∈ Icc 0 F.tb) : N t < B := by
    by_contra! hHit
    let f (t : ℝ) (_ : Fin 1) := N t
    have hCont : ContinuousOn (fun p : ℝ × Fin 1 => f p.1 p.2) (Icc 0 F.tb ×ˢ univ) :=
      hN.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    obtain ⟨tContact, htContact, _, hEq, _, _⟩ := AppE.Lemma01PairQuotient.exists_firstContact
      hCont (fun _ => hInitial) ⟨t, ht, 0, hHit⟩
    have htPrefix : tContact ∈ Icc 0 F.tb := ⟨htContact.1.le, htContact.2⟩
    change N tContact = B at hEq
    have hBetter := F.inductionQuantity_improves htPrefix hCI hCT hBD₀ hB.le
      (hI L F hISmall tContact htPrefix hEq.le) (hTop L F hTSmall tContact htPrefix hEq.le)
    exact (lt_of_le_of_lt hBetter (hImprove.trans (half_lt_self hB))).ne hEq
  intro t ht z j hj hj₁₀
  have hh : ContDiff ℝ j (graphLift F.h t) :=
    (F.h t).property.1.of_le (by exact_mod_cast hj₁₀)
  have hρ := F.graph_positive t ht z
  have hu := F.scale_positive t ht z
  refine ⟨congrArg abs (centerChart_derivative_eq_jet hh hρ hj), ?_⟩
  by_cases hLow : j ≤ 4
  · obtain ⟨Z, M, win⟩ := F.windows t ht z
    have hM := WindowFamily.two_le_window_width win hM₂ (hEarly t ht z)
    have hMin : min (j : ℝ) (4 + α) = (j : ℝ) := min_eq_left (by
      have : (j : ℝ) ≤ 4 := by exact_mod_cast hLow
      linarith)
    rw [hMin, Real.rpow_natCast]
    exact (win.derivatives_at_center (by linarith only [hM]) j hj hLow).trans
      (le_mul_of_one_le_left (pow_nonneg hu.le _) (by linarith))
  · have hScore := chartScore_le_inductionQuantity F.h F.u
      (F.continuous_centreScore hα hα₁) ht ⟨ht.1, le_rfl⟩
      (F.scale_periodic t ht) (z := z) (i := j) (by omega) hj₁₀
    have hNorm := (F.chartScore_le_iff ht).1 (hScore.trans (hAll t ht).le)
    have hc : ContinuousOn (iteratedDeriv j (centerChart (graphLift F.h) t z)) UnitChart :=
      ((F.centerChart_contDiff t z).continuous_iteratedDeriv j (by exact_mod_cast hj₁₀)).continuousOn
    have hPoint := abs_le_holderNorm (σ := α / 2) hc
      (show (0 : ℝ) ∈ UnitChart by norm_num [UnitChart])
    have hMin : min (j : ℝ) (4 + α) = 4 + α := min_eq_right (by
      have : (5 : ℝ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
      linarith)
    rw [hMin]
    exact hPoint.trans hNorm

end DropFormation.Manuscript.S05.Theorem02FirstContact
