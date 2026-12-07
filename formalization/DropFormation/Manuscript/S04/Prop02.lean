import DropFormation.Manuscript.S04.Lemma01
import DropFormation.Manuscript.S04.Prop02Asymptotics
import DropFormation.Manuscript.S04.Prop02Bootstrap
import DropFormation.Manuscript.S04.Prop02Closure
import DropFormation.Manuscript.S04.Prop02ExteriorNumerator
import DropFormation.Manuscript.S04.Prop02Edges
import DropFormation.Manuscript.S04.Prop02FlowODE
import DropFormation.Manuscript.S04.Prop02InverseLimit
import DropFormation.Manuscript.S04.Prop02PeriodTruncation
import DropFormation.Manuscript.S04.Prop02Variation
import DropFormation.Manuscript.S04.Prop02VolterraFlux
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Proposition 4.2

The physical period, fixed neck, and signed chart are kept in the same volume
label. The smallness threshold is quantified after the slope and forcing
exponents and before the data, and the tension threshold is chosen from the
profile constants alone.
-/

open Asymptotics Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace DropFormation.Manuscript.S04.Prop02

open Similarity
open DropFormation.Manuscript.S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_selected deltaZero_bounds)

private abbrev qInfinity : ℝ := qOfDelta deltaZero
private abbrev γ₀ : ℝ := responseRate deltaZero
private abbrev χ : ℝ := qInfinity - 1
private abbrev ν : ℝ := 3 / deltaZero - 1
private abbrev a : ℝ := 3 * deltaZero / 20
private abbrev f : ℝ → ℝ := profile deltaZero two_lt_deltaZero
private abbrev b : ℝ → ℝ := responseModulation deltaZero two_lt_deltaZero
private abbrev k : ℝ → ℝ := signedResponse deltaZero two_lt_deltaZero
private def j : ℝ := ∫ y : ℝ, momentIntegrand deltaZero two_lt_deltaZero 4 y

/-- The slopes and exponents are fixed independently of the data sizes and
initial chart radii. -/
structure Parameters (μ : ℝ) where
  a₁ : ℝ
  A₁ : ℝ
  α : ℝ
  θ : ℝ
  κ : ℝ
  κI : ℝ
  a₁_pos : 0 < a₁
  slopes_order : a₁ ≤ A₁
  alpha_low : μ / γ₀ < α
  alpha_high : α < 1
  theta_low : μ / γ₀ < θ
  theta_high : θ < ν
  forcing_decay : θ * γ₀ < κ
  integral_decay : μ ≤ κI

/-- The physical fields and the signed inverse chart. Time is logarithmic;
physical spatial arguments are volume labels on a fixed lift of one period. -/
structure Chart where
  H : ℝ → ℝ → ℝ
  E : ℝ → ℝ → ℝ
  T : ℝ → ℝ
  m : ℝ → ℝ
  l : ℝ → ℝ
  centre : ℝ → ℝ
  left : ℝ → ℝ
  right : ℝ → ℝ
  S : ℝ → ℝ → ℝ
  slope : ℝ → ℝ → ℝ
  M₀ : ℝ → ℝ
  M₁ : ℝ → ℝ
  W : ℝ → ℝ → ℝ
  periodStart : ℝ
  period : ℝ
  neckStart : ℝ
  neckEnd : ℝ
  Lh : ℝ
  Lb : ℝ
  c₀ : ℝ
  εM : ℝ
  εW : ℝ
  εI : ℝ

def Chart.periodSet (C : Chart) : Set ℝ := Icc C.periodStart (C.periodStart + C.period)

def Chart.neck (C : Chart) : Set ℝ := Icc C.neckStart C.neckEnd

def Chart.exterior (C : Chart) : Set ℝ := C.periodSet \ C.neck

def Chart.domain (C : Chart) (σ : ℝ) : Set ℝ := Icc (C.left σ) (C.right σ)

def Chart.coordinate (C : Chart) (σ y : ℝ) : ℝ := C.centre σ + C.l σ * C.S σ y

def Chart.tension (C : Chart) (σ : ℝ) : ℝ :=
  (C.T σ - C.E σ (C.centre σ)) / C.m σ - qInfinity

def Chart.normalizedHeight (C : Chart) (σ s : ℝ) : ℝ := C.H σ s / C.m σ

def Chart.forceMoment (C : Chart) (σ : ℝ) : ℝ :=
  C.m σ ^ 3 * ∫ s in C.periodSet, (C.E σ s - C.E σ (C.centre σ)) * (C.H σ s ^ (4 : ℕ))⁻¹

def Chart.signedVelocity (C : Chart) (σ y : ℝ) : ℝ :=
  (γ₀ + C.tension σ * (1 + b y)) * y

/-- The continuation defines the value of the ratio defect at the centre. -/
def Chart.ratioDefect (C : Chart) (σ y : ℝ) : ℝ :=
  if y = 0 then 0 else C.S σ y / y - 1

def Chart.initialSlopeDefectSet (C : Chart) (μ : ℝ) : Set ℝ :=
  {d | ∃ y ∈ Icc (-C.Lh) C.Lh, y ≠ 0 ∧ d = |C.slope 0 y - 1| / |y| ^ (μ / γ₀)}

def Chart.initialSlopeDefect (C : Chart) (μ : ℝ) : ℝ := sSup (C.initialSlopeDefectSet μ)

def Chart.smallness (C : Chart) (μ : ℝ) : ℝ :=
  C.initialSlopeDefect μ + C.εW + C.εI +
    C.period * (C.m 0) ^ 3 / (C.l 0 * C.c₀ ^ 3) + C.Lh ^ (μ / γ₀ - ν)

def Chart.endpointBudget (C : Chart) {μ : ℝ} (P : Parameters μ) : ℝ :=
  Prop02Edges.endpointForcingBudget P.a₁ P.A₁ C.εM C.εW P.κ P.θ γ₀ a C.Lb

/-- The time-independent lift and the actual initial chart bounds. -/
structure InitialHypotheses {μ : ℝ} (C : Chart) : Prop where
  period_pos : 0 < C.period
  neck_subset : C.neck ⊆ C.periodSet
  core_lower : Real.exp (a + 1) ≤ C.Lh
  initial_core : Icc (-C.Lh) C.Lh ⊆ C.domain 0
  initial_box : C.domain 0 ⊆ Icc (-C.Lb) C.Lb
  exterior_height_pos : 0 < C.c₀
  modulation_nonneg : 0 ≤ C.εM
  forcing_nonneg : 0 ≤ C.εW
  forcing_moment_nonneg : 0 ≤ C.εI
  finite_initial_defect : BddAbove (C.initialSlopeDefectSet μ)

/-- The chart, modulation equations, and forcing assumptions on the time
interval of Proposition 4.2. Each physical integral uses one fixed lift. -/
structure ChartHypotheses {μ : ℝ} (C : Chart) (P : Parameters μ) (times : Set ℝ) : Prop where
  zero_mem : 0 ∈ times
  nonnegative_time : times ⊆ Ici (0 : ℝ)
  time_prefix : ∀ σ ∈ times, Icc 0 σ ⊆ times
  mass_pos : ∀ σ ∈ times, 0 < C.m σ
  scale_pos : ∀ σ ∈ times, 0 < C.l σ
  mass_continuous : ContinuousOn C.m times
  scale_continuous : ContinuousOn C.l times
  centre_continuous : ContinuousOn C.centre times
  tension_continuous : ContinuousOn C.tension times
  left_continuous : ContinuousOn C.left times
  right_continuous : ContinuousOn C.right times
  M₀_continuous : ContinuousOn C.M₀ times
  M₁_continuous : ContinuousOn C.M₁ times
  left_negative : ∀ σ ∈ times, C.left σ < 0
  right_positive : ∀ σ ∈ times, 0 < C.right σ
  chart_centre : ∀ σ ∈ times, C.S σ 0 = 0
  chart_slope_centre : ∀ σ ∈ times, C.slope σ 0 = 1
  chart_slope : ∀ σ ∈ times, ∀ y ∈ C.domain σ, P.a₁ ≤ C.slope σ y ∧ C.slope σ y ≤ P.A₁
  chart_spatial_derivative : ∀ σ ∈ times, ∀ y ∈ C.domain σ,
    HasDerivAt (C.S σ) (C.slope σ y) y
  chart_slope_continuous : ∀ σ ∈ times, ContinuousOn (C.slope σ) (C.domain σ)
  chart_joint_continuous : ContinuousOn (fun z : ℝ × ℝ => C.S z.1 z.2)
    {z | z.1 ∈ times ∧ z.2 ∈ C.domain z.1}
  forcing_continuous : ContinuousOn (fun z : ℝ × ℝ => C.W z.1 z.2)
    {z | z.1 ∈ times ∧ z.2 ∈ C.domain z.1}
  slope_joint_continuous : ContinuousOn (fun z : ℝ × ℝ => C.slope z.1 z.2)
    {z | z.1 ∈ times ∧ z.2 ∈ C.domain z.1}
  chart_range : ∀ σ ∈ times, C.coordinate σ '' C.domain σ = C.neck
  chart_inverse : ∀ σ ∈ times, ∀ y ∈ C.domain σ,
    C.normalizedHeight σ (C.coordinate σ y) = f y
  chart_material : ∀ σ ∈ interior times, ∀ y ∈ C.domain σ,
    HasFDerivAt (fun z : ℝ × ℝ => C.S z.1 z.2)
      ((((γ₀ + C.tension σ) * C.S σ y - C.W σ y - C.signedVelocity σ y * C.slope σ y) : ℝ) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        C.slope σ y • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, y)
  left_differentiable : ∀ σ ∈ interior times, DifferentiableAt ℝ C.left σ
  right_differentiable : ∀ σ ∈ interior times, DifferentiableAt ℝ C.right σ
  chart_left_edge : ∀ σ ∈ times, C.coordinate σ (C.left σ) = C.neckStart
  chart_right_edge : ∀ σ ∈ times, C.coordinate σ (C.right σ) = C.neckEnd
  mass_law : ∀ σ ∈ interior times,
    HasDerivAt C.m ((-χ - C.tension σ) * C.m σ) σ
  scale_law : ∀ σ ∈ interior times,
    HasDerivAt C.l ((-γ₀ - C.tension σ - C.M₁ σ) * C.l σ) σ
  centre_law : ∀ σ ∈ interior times,
    HasDerivAt C.centre (-C.l σ * C.M₀ σ) σ
  height_on_neck_continuous : ∀ σ ∈ times, ContinuousOn (C.H σ) C.neck
  raw_height_measurable : ∀ σ ∈ times, AEMeasurable (C.H σ) (volume.restrict C.periodSet)
  raw_error_integrable : ∀ σ ∈ times,
    IntegrableOn (fun s => C.E σ s * (C.H σ s ^ (4 : ℕ))⁻¹) C.periodSet
  outside_height : ∀ σ ∈ times, ∀ s ∈ C.exterior, C.c₀ ≤ C.H σ s
  physical_period : ∀ σ ∈ times, C.T σ =
    (∫ s in C.periodSet, (C.H σ s + C.E σ s) * (C.H σ s ^ (4 : ℕ))⁻¹) /
      ∫ s in C.periodSet, (C.H σ s ^ (4 : ℕ))⁻¹
  modulation_bound : ∀ σ ∈ times,
    |C.M₀ σ| + |C.M₁ σ| ≤ C.εM * Real.exp (-P.κ * σ)
  forcing_moment_bound : ∀ σ ∈ times,
    |C.forceMoment σ| / C.l σ ≤ C.εI * Real.exp (-P.κI * σ)
  forcing_bound : ∀ σ ∈ times, ∀ y ∈ C.domain σ,
    |C.W σ y| ≤ C.εW * Real.exp (-P.κ * σ) * |y| *
      (min |y| 1) ^ P.α * (Real.sqrt (1 + y ^ 2)) ^ P.θ

/-- The half-line conclusions, with the physical scalar-time remainder
given by the mass tail. -/
def Chart.Limits (C : Chart) (κ : ℝ) : Prop :=
  IntegrableOn C.m (Ioi (0 : ℝ)) ∧ ∃ sStar lengthScale : ℝ, 0 < lengthScale ∧
    Tendsto (fun σ => C.m σ / Prop02Asymptotics.scalarTimeRemaining C.m σ) atTop (𝓝 χ) ∧
    Tendsto (fun σ => C.l σ / (Prop02Asymptotics.scalarTimeRemaining C.m σ) ^ deltaZero) atTop (𝓝 lengthScale) ∧
    (fun σ => C.centre σ - sStar) =O[atTop] (fun σ => C.l σ * Real.exp (-κ * σ)) ∧
    ∀ K : ℝ, 0 < K → TendstoUniformlyOn
      (fun σ y => C.normalizedHeight σ (C.centre σ + C.l σ * y)) f atTop (Icc (-K) K)

private theorem interior_at_prefix {times : Set ℝ} {σ r : ℝ}
    (hPrefix : Icc 0 σ ⊆ times) (hr : r ∈ Ioo (0 : ℝ) σ) : r ∈ interior times := by
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (Icc_mem_nhds hr.1 hr.2) hPrefix

private theorem ratioDefect_formula {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {σ : ℝ} (hσ : σ ∈ times) (y : ℝ) :
    C.S σ y = y * (1 + C.ratioDefect σ y) := by
  by_cases hy : y = 0
  · subst y
    simp [h.chart_centre σ hσ]
  · simp [Chart.ratioDefect, hy]
    field_simp [hy]

private theorem initialSlope_le {μ : ℝ} {C : Chart}
    (hI : InitialHypotheses (μ := μ) C) {y : ℝ}
    (hy : y ∈ Icc (-C.Lh) C.Lh) (hy₀ : y ≠ 0) :
    |C.slope 0 y - 1| ≤ C.initialSlopeDefect μ * |y| ^ (μ / γ₀) := by
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr hy₀) _)).mp
  apply le_csSup hI.finite_initial_defect
  exact ⟨y, hy, hy₀, rfl⟩

private theorem nonnegative_initialSlopeDefect {μ : ℝ} {C : Chart}
    (hI : InitialHypotheses (μ := μ) C) : 0 ≤ C.initialSlopeDefect μ := by
  have hLh : 0 < C.Lh := (Real.exp_pos _).trans_le hI.core_lower
  have hLhIcc : C.Lh ∈ Icc (-C.Lh) C.Lh := ⟨by linarith, le_rfl⟩
  exact (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)).trans
    (le_csSup hI.finite_initial_defect ⟨C.Lh, hLhIcc, hLh.ne', rfl⟩)

private theorem chart_material_on_path {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {σ : ℝ} (hσ : σ ∈ interior times)
    {X : ℝ → ℝ} {X' : ℝ} (hX : HasDerivAt X X' σ) (hXdom : X σ ∈ C.domain σ) :
    HasDerivAt (fun t => C.S t (X t))
      ((γ₀ + C.tension σ) * C.S σ (X σ) - C.W σ (X σ) +
        C.slope σ (X σ) * (X' - C.signedVelocity σ (X σ))) σ := by
  have hPath : HasDerivAt (fun t : ℝ => (t, X t)) (1, X') σ := (hasDerivAt_id σ).prodMk hX
  have hComp := (h.chart_material σ hσ (X σ) hXdom).comp_hasDerivAt_of_eq σ hPath rfl
  refine hComp.congr_deriv ?_
  change (((γ₀ + C.tension σ) * C.S σ (X σ) - C.W σ (X σ) -
    C.signedVelocity σ (X σ) * C.slope σ (X σ)) * 1 + C.slope σ (X σ) * X') = _
  ring

private theorem chart_along_transport {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {σ : ℝ} (hσ : σ ∈ interior times) {X : ℝ → ℝ}
    (hX : HasDerivAt X (C.signedVelocity σ (X σ)) σ) (hXdom : X σ ∈ C.domain σ) :
    HasDerivAt (fun t => C.S t (X t))
      ((γ₀ + C.tension σ) * C.S σ (X σ) - C.W σ (X σ)) σ := by
  simpa only [sub_self, mul_zero, add_zero] using chart_material_on_path h hσ hX hXdom

/-- The physical endpoint forcing in signed labels, including the modulation jets. -/
def Chart.endpointForcing (C : Chart) (σ y : ℝ) : ℝ :=
  (C.W σ y + C.M₀ σ + C.M₁ σ * C.S σ y) / C.slope σ y

private theorem continuous_prefix_extension {g : ℝ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hg : ContinuousOn g (Icc 0 σ)) :
    ∃ g' : ℝ → ℝ, Continuous g' ∧ EqOn g' g (Icc 0 σ) := by
  let clip (r : ℝ) := min (max 0 r) σ
  have hClip : Continuous clip := (continuous_const.max continuous_id).min continuous_const
  have hMap : MapsTo clip univ (Icc 0 σ) := fun r _ =>
    ⟨le_min (le_max_left _ _) hσ, min_le_right _ _⟩
  refine ⟨g ∘ clip, continuousOn_univ.mp (hg.comp hClip.continuousOn hMap), ?_⟩
  intro r hr
  change g (min (max 0 r) σ) = g r
  rw [max_eq_right hr.1, min_eq_left hr.2]

private theorem chart_endpoint_derivative {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {σ edge : ℝ} (hσ : σ ∈ interior times)
    {X : ℝ → ℝ} (hX : DifferentiableAt ℝ X σ) (hXdom : ∀ r ∈ times, X r ∈ C.domain r)
    (hFixed : ∀ r ∈ times, C.coordinate r (X r) = edge) :
    HasDerivAt X (C.signedVelocity σ (X σ) + C.endpointForcing σ (X σ)) σ := by
  have ht : σ ∈ times := interior_subset hσ
  have hl := h.scale_pos σ ht
  have hs : 0 < C.slope σ (X σ) := P.a₁_pos.trans_le (h.chart_slope σ ht (X σ) (hXdom σ ht)).1
  have hS := chart_material_on_path h hσ hX.hasDerivAt (hXdom σ ht)
  have hD := (h.centre_law σ hσ).add ((h.scale_law σ hσ).mul hS)
  have hFixedD : HasDerivAt (fun r => C.coordinate r (X r)) 0 σ := by
    apply (hasDerivAt_const σ edge).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hσ] with r hr
    exact hFixed r hr
  have hEq := hD.unique hFixedD
  have hLinear : C.slope σ (X σ) * (deriv X σ - C.signedVelocity σ (X σ)) =
      C.W σ (X σ) + C.M₀ σ + C.M₁ σ * C.S σ (X σ) := by
    apply mul_left_cancel₀ hl.ne'
    linear_combination hEq
  have hQuot : deriv X σ - C.signedVelocity σ (X σ) =
      (C.W σ (X σ) + C.M₀ σ + C.M₁ σ * C.S σ (X σ)) / C.slope σ (X σ) :=
    (eq_div_iff hs.ne').mpr ((mul_comm _ _).trans hLinear)
  refine (hX.hasDerivAt).congr_deriv ?_
  change deriv X σ = C.signedVelocity σ (X σ) + C.endpointForcing σ (X σ)
  unfold Chart.endpointForcing
  linarith only [hQuot]

private theorem endpointForcing_continuous {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {X : ℝ → ℝ} (hX : ContinuousOn X times)
    (hXdom : ∀ r ∈ times, X r ∈ C.domain r) :
    ContinuousOn (fun t => C.endpointForcing t (X t)) times := by
  have hPath : ContinuousOn (fun t : ℝ => (t, X t)) times := continuousOn_id.prodMk hX
  have hMap : MapsTo (fun t : ℝ => (t, X t)) times {z | z.1 ∈ times ∧ z.2 ∈ C.domain z.1} :=
    fun r hr => ⟨hr, hXdom r hr⟩
  have hW := h.forcing_continuous.comp hPath hMap
  have hS := h.chart_joint_continuous.comp hPath hMap
  have hSlope := h.slope_joint_continuous.comp hPath hMap
  exact ((hW.add h.M₀_continuous).add (h.M₁_continuous.mul hS)).div hSlope
    (fun t ht => (P.a₁_pos.trans_le (h.chart_slope t ht (X t) (hXdom t ht)).1).ne')

private theorem whole_chart_monotone {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {σ : ℝ} (hσ : σ ∈ times) :
    StrictMonoOn (C.coordinate σ) (C.domain σ) := by
  have hDx (y : ℝ) (hy : y ∈ C.domain σ) :
      HasDerivAt (C.coordinate σ) (C.l σ * C.slope σ y) y :=
    ((h.chart_spatial_derivative σ hσ y hy).const_mul (C.l σ)).const_add (C.centre σ)
  have hcont : ContinuousOn (C.coordinate σ) (C.domain σ) :=
    fun y hy => (hDx y hy).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
  intro y hy
  have hy' : y ∈ C.domain σ := interior_subset hy
  rw [(hDx y hy').deriv]
  exact mul_pos (h.scale_pos σ hσ) (P.a₁_pos.trans_le (h.chart_slope σ hσ y hy').1)

private theorem shape_abs_le_of_slope {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {σ y : ℝ} (hσ : σ ∈ times) (hy : y ∈ C.domain σ) :
    |C.S σ y| ≤ P.A₁ * |y| := by
  have hzero : 0 ∈ C.domain σ := ⟨(h.left_negative σ hσ).le, (h.right_positive σ hσ).le⟩
  exact Prop02Edges.abs_chart_le_of_slope (convex_Icc _ _) P.a₁_pos hzero hy
    (h.chart_centre σ hσ)
    (fun r hr => (h.chart_spatial_derivative σ hσ r hr).hasDerivWithinAt)
    (h.chart_slope σ hσ)

private theorem chart_initial_ratio_le {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) (hμ : 0 < μ)
    {y : ℝ} (hy : y ∈ Icc (-C.Lh) C.Lh) (hy₀ : y ≠ 0) :
    |C.S 0 y / y - 1| ≤ C.initialSlopeDefect μ * |y| ^ (μ / γ₀) := by
  have hLh : 0 < C.Lh := (Real.exp_pos _).trans_le hI.core_lower
  have h0 : 0 ∈ Icc (-C.Lh) C.Lh := ⟨by linarith, hLh.le⟩
  have hdom : uIcc 0 y ⊆ Icc (-C.Lh) C.Lh := uIcc_subset_Icc h0 hy
  exact Prop02Variation.initial_ratio_defect_le hy₀ (nonnegative_initialSlopeDefect hI)
    (div_nonneg hμ.le (responseRate_pos two_lt_deltaZero).le) (h.chart_centre 0 h.zero_mem)
    (h.chart_slope_centre 0 h.zero_mem)
    ((h.chart_slope_continuous 0 h.zero_mem).mono (hdom.trans hI.initial_core))
    (fun r hr => h.chart_spatial_derivative 0 h.zero_mem r (hI.initial_core (hdom hr)))
    (fun r hr hr₀ => initialSlope_le hI (hdom hr) hr₀)

private theorem gammaZero_pos : 0 < γ₀ := responseRate_pos two_lt_deltaZero

private theorem chi_eq : χ = 1 / (2 * (deltaZero - 1)) := by
  have hδ₁ : deltaZero - 1 ≠ 0 := by linarith [two_lt_deltaZero]
  unfold χ qInfinity qOfDelta
  field_simp [hδ₁]
  ring

private theorem gammaZero_eq : γ₀ = deltaZero * χ := rfl

private theorem chi_gt_quarter : 1 / 4 < χ := by
  rw [chi_eq]
  exact (lt_div_iff₀ (by linarith [two_lt_deltaZero] : 0 < 2 * (deltaZero - 1))).mpr
    (by linarith [deltaZero_selected.1])

private theorem nu_pos : 0 < ν := by
  unfold ν
  apply sub_pos.mpr
  exact (lt_div_iff₀ (by linarith [two_lt_deltaZero] : 0 < deltaZero)).mpr
    (by linarith [deltaZero_selected.1])

private theorem mu_lt_nu_gamma {μ : ℝ} (hμ : μ ≤ 1 / 100) : μ < ν * γ₀ := by
  have hδ : deltaZero < 5 / 2 := by linarith [deltaZero_bounds.2]
  have hχ : (1 : ℝ) / 4 < χ := chi_gt_quarter
  have hEq : ν * γ₀ = (3 - deltaZero) * χ := by
    rw [gammaZero_eq]
    unfold ν
    field_simp [show deltaZero ≠ 0 by linarith [two_lt_deltaZero]]
  rw [hEq]
  have h := mul_lt_mul_of_pos_left hχ (by linarith : 0 < 3 - deltaZero)
  linarith

private theorem theta_nonneg {μ : ℝ} (P : Parameters μ) (hμ : 0 < μ) : 0 ≤ P.θ :=
  (div_nonneg hμ.le gammaZero_pos.le).trans P.theta_low.le

private theorem forcing_rate_pos {μ : ℝ} (P : Parameters μ) (hμ : 0 < μ) : 0 < P.κ :=
  (mul_nonneg (theta_nonneg P hμ) gammaZero_pos.le).trans_lt P.forcing_decay

private theorem endpointBudget_nonneg {μ : ℝ} {C : Chart} (P : Parameters μ)
    (hI : InitialHypotheses (μ := μ) C) (hμ : 0 < μ) : 0 ≤ C.endpointBudget P := by
  have hA : 0 ≤ P.A₁ := P.a₁_pos.le.trans P.slopes_order
  have hLh : 0 < C.Lh := (Real.exp_pos _).trans_le hI.core_lower
  have hLb : 0 ≤ C.Lb := (hI.initial_box
    (hI.initial_core (show (0 : ℝ) ∈ Icc (-C.Lh) C.Lh from ⟨by linarith, hLh.le⟩))).2
  have hκ := forcing_rate_pos P hμ
  have hgap : 0 < P.κ - P.θ * γ₀ := sub_pos.mpr P.forcing_decay
  have h₁ : 0 ≤ C.εM * (1 + P.A₁) / P.κ :=
    div_nonneg (mul_nonneg hI.modulation_nonneg (by linarith)) hκ.le
  have h₂ : 0 ≤ (2 : ℝ) ^ (P.θ / 2) * C.εW * (Real.exp (a + 1) * C.Lb) ^ P.θ /
      (P.κ - P.θ * γ₀) :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hI.forcing_nonneg)
      (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) hLb) _)) hgap.le
  exact mul_nonneg (inv_nonneg.mpr P.a₁_pos.le) (add_nonneg h₁ h₂)

theorem signed_physical_edge_bounds {μ η σ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) (hμ : 0 < μ)
    (hη : η ≤ 3 * μ / 20) (hAw : C.endpointBudget P < 1) (hσ : σ ∈ times)
    (hp : ∀ t ∈ Icc (0 : ℝ) σ, |C.tension t| ≤ η * Real.exp (-μ * t))
    {X : ℝ → ℝ} {s : ℝ} (hXC : ContinuousOn X times)
    (hXD : ∀ t ∈ interior times, DifferentiableAt ℝ X t)
    (hXdom : ∀ t ∈ times, X t ∈ C.domain t)
    (hXfixed : ∀ t ∈ times, C.coordinate t (X t) = s)
    (hX₀ : C.Lh ≤ |X 0|) (hX₁ : |X 0| ≤ C.Lb) :
    ∀ t ∈ Icc (0 : ℝ) σ,
      Real.exp (γ₀ * t - a - C.endpointBudget P) * C.Lh ≤ |X t| ∧
      |X t| ≤ Real.exp (γ₀ * t + a + C.endpointBudget P) * C.Lb := by
  have hPre := h.time_prefix σ hσ
  have hEC := endpointForcing_continuous h hXC hXdom
  let W t := C.W t (X t)
  let S t := C.S t (X t)
  let S' t := C.slope t (X t)
  let Ex t := C.endpointForcing t (X t)
  have hA : 0 ≤ P.A₁ := P.a₁_pos.le.trans P.slopes_order
  apply Prop02Edges.physical_endpoint_bounds_of_forcing_on
    two_lt_deltaZero hμ hη hI.core_lower P.a₁_pos hA hI.modulation_nonneg hI.forcing_nonneg
    (theta_nonneg P hμ) P.forcing_decay (p := C.tension) (x := X) (w := Ex) (chart := S)
    (chartDeriv := S') (W := W) (M₀ := C.M₀) (M₁ := C.M₁) (T := σ)
    (h.tension_continuous.mono hPre) (hXC.mono hPre) (hEC.mono hPre) hX₀ hX₁ hp
  · intro r hr
    have hri := interior_at_prefix hPre hr
    exact chart_endpoint_derivative h hri (hXD r hri) hXdom hXfixed
  · exact fun _ _ => rfl
  · exact fun r hr => (h.chart_slope r (hPre hr) (X r) (hXdom r (hPre hr))).1
  · exact fun r hr => shape_abs_le_of_slope h (hPre hr) (hXdom r (hPre hr))
  · exact fun r hr => h.modulation_bound r (hPre hr)
  · intro r hr
    simpa only [W, Prop02PeriodTruncation.rpow_japaneseBracket_eq] using
      h.forcing_bound r (hPre hr) (X r) (hXdom r (hPre hr))
  · exact hAw

private theorem physical_edges_bounds {μ η σ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) (hμ : 0 < μ)
    (hη : η ≤ 3 * μ / 20) (hAw : C.endpointBudget P < 1) (hσ : σ ∈ times)
    (hp : ∀ t ∈ Icc (0 : ℝ) σ, |C.tension t| ≤ η * Real.exp (-μ * t)) :
    ∀ t ∈ Icc (0 : ℝ) σ,
      Real.exp (γ₀ * t - a - C.endpointBudget P) * C.Lh ≤ |C.left t| ∧
      Real.exp (γ₀ * t - a - C.endpointBudget P) * C.Lh ≤ |C.right t| := by
  have hLh : 0 < C.Lh := (Real.exp_pos _).trans_le hI.core_lower
  have hOrd : -C.Lh ≤ C.Lh := by linarith
  have hDomOrd (r : ℝ) (hr : r ∈ times) : C.left r ≤ C.right r :=
    (h.left_negative r hr).le.trans (h.right_positive r hr).le
  have hxL (r : ℝ) (hr : r ∈ times) : C.left r ∈ C.domain r := ⟨le_rfl, hDomOrd r hr⟩
  have hxR (r : ℝ) (hr : r ∈ times) : C.right r ∈ C.domain r := ⟨hDomOrd r hr, le_rfl⟩
  have hInitialL := (hI.initial_core ⟨le_rfl, hOrd⟩).1
  have hInitialR := (hI.initial_core ⟨hOrd, le_rfl⟩).2
  have hL₀ : C.Lh ≤ |C.left 0| := by
    rw [abs_of_neg (h.left_negative 0 h.zero_mem)]
    linarith
  have hR₀ : C.Lh ≤ |C.right 0| := by
    simpa only [abs_of_pos (h.right_positive 0 h.zero_mem)] using hInitialR
  have hL₁ := abs_le.mpr (hI.initial_box (hxL 0 h.zero_mem))
  have hR₁ := abs_le.mpr (hI.initial_box (hxR 0 h.zero_mem))
  have hl := signed_physical_edge_bounds hI h hμ hη hAw hσ hp h.left_continuous
    h.left_differentiable hxL h.chart_left_edge hL₀ hL₁
  have hr := signed_physical_edge_bounds hI h hμ hη hAw hσ hp h.right_continuous
    h.right_differentiable hxR h.chart_right_edge hR₀ hR₁
  exact fun t ht => ⟨(hl t ht).1, (hr t ht).1⟩

private def volterraConstant (μ : ℝ) : ℝ :=
  3 * (deltaZero - 1) * (((2 - μ / γ₀)⁻¹ + (μ / γ₀)⁻¹) / γ₀)

private def profileVariationConstant (μ : ℝ) : ℝ :=
  Real.exp (3 * (deltaZero - 1) / 20) * (deltaZero * volterraConstant μ * Real.exp (a * (μ / γ₀)) / μ)

private def forcingVariationConstant {μ : ℝ} (P : Parameters μ) : ℝ :=
  Real.exp (3 * (deltaZero - 1) / 20) * (Real.exp (a * (μ / γ₀)) +
    (Real.sqrt 2) ^ P.θ * (Real.exp (a * (μ / γ₀)) + Real.exp (a * P.θ)) / (P.κ - μ))

private def innerRadius (C : Chart) (σ : ℝ) : ℝ := Real.exp (γ₀ * σ - 3 * a - 1) * C.Lh

private theorem varTheta_lt_two {μ : ℝ} (P : Parameters μ) : μ / γ₀ < 2 := by
  have hν : ν < 2 := by
    unfold ν
    rw [sub_lt_iff_lt_add, show (2 : ℝ) + 1 = 3 by norm_num]
    apply (div_lt_iff₀ (by linarith [two_lt_deltaZero] : 0 < deltaZero)).mpr
    linarith [two_lt_deltaZero]
  exact P.theta_low.trans (P.theta_high.trans hν)

private theorem variation_constants_nonneg {μ : ℝ} (P : Parameters μ) (hμ : 0 < μ) :
    0 ≤ profileVariationConstant μ ∧ 0 ≤ forcingVariationConstant P := by
  have hϑ : 0 < μ / γ₀ := div_pos hμ gammaZero_pos
  have hϑ₂ : 0 < 2 - μ / γ₀ := sub_pos.mpr (varTheta_lt_two P)
  have hRate : μ < P.θ * γ₀ := (div_lt_iff₀ gammaZero_pos).mp P.theta_low
  have hκμ : 0 < P.κ - μ := sub_pos.mpr (hRate.trans P.forcing_decay)
  have hδ₁ : 0 ≤ deltaZero - 1 := by linarith [two_lt_deltaZero]
  have hδ₀ : 0 ≤ deltaZero := by linarith [two_lt_deltaZero]
  have hCb : 0 ≤ volterraConstant μ := mul_nonneg (mul_nonneg (by norm_num) hδ₁)
    (div_nonneg (add_nonneg (inv_nonneg.mpr hϑ₂.le) (inv_nonneg.mpr hϑ.le)) gammaZero_pos.le)
  constructor
  · exact mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (mul_nonneg (mul_nonneg hδ₀ hCb) (Real.exp_nonneg _)) hμ.le)
  · unfold forcingVariationConstant
    positivity

/-- Construct the expanding inner chart from the ordered signed flow, and
apply the actual material estimate to each nonzero trajectory in it. -/
private theorem inner_chart_variation {μ η σ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times)
    (hμ : 0 < μ) (hη₀ : 0 ≤ η) (hη : η ≤ 3 * μ / 20) (hAw : C.endpointBudget P < 1)
    (hσ : σ ∈ times) (hp : ∀ r ∈ Icc (0 : ℝ) σ, |C.tension r| ≤ η * Real.exp (-μ * r)) :
    ∃ p' : ℝ → ℝ, Continuous p' ∧ EqOn p' C.tension (Icc 0 σ) ∧
      ∃ A Z : ℝ, A ≤ -innerRadius C σ ∧ innerRadius C σ ≤ Z ∧ Icc A Z ⊆ C.domain σ ∧
        ∀ y ∈ Icc A Z,
          |C.ratioDefect σ y + Prop02Volterra.chartLinearResponse deltaZero two_lt_deltaZero p' σ y| ≤
            Real.exp (-μ * σ) * (profileVariationConstant μ * η ^ 2 * |y| ^ (μ / γ₀) +
              forcingVariationConstant P * (C.initialSlopeDefect μ + C.εW) *
                (Real.sqrt (1 + y ^ 2)) ^ P.θ) := by
  have hσ₀ : 0 ≤ σ := h.nonnegative_time hσ
  have hσmem : σ ∈ Icc (0 : ℝ) σ := ⟨hσ₀, le_rfl⟩
  have hPre := h.time_prefix σ hσ
  have hPhys := physical_edges_bounds hI h hμ hη hAw hσ hp
  obtain ⟨p', hp'C, hpEq⟩ := continuous_prefix_extension hσ₀ (h.tension_continuous.mono hPre)
  have hp' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) σ) : |p' r| ≤ η * Real.exp (-μ * r) := by
    rw [hpEq hr]
    exact hp r hr
  obtain ⟨X, hX, hImage⟩ := Prop02FlowODE.exists_transportFlow two_lt_deltaZero hσ₀ hp'C
  let R := Real.exp (-2 * a - C.endpointBudget P) * C.Lh
  have hLh : 0 < C.Lh := (Real.exp_pos _).trans_le hI.core_lower
  have hR : 0 < R := mul_pos (Real.exp_pos _) hLh
  have ha : 0 ≤ a := by unfold a; linarith [two_lt_deltaZero]
  have hRle : R ≤ C.Lh := by
    apply mul_le_of_le_one_left hLh.le
    apply Real.exp_le_one_iff.mpr
    linarith only [ha, endpointBudget_nonneg P hI hμ]
  have hBound (z t : ℝ) (ht : t ∈ Icc (0 : ℝ) σ) :
      Real.exp (γ₀ * t - a) * |z| ≤ |X z t| ∧
      |X z t| ≤ Real.exp (γ₀ * t + a) * |z| := by
    have hXBounds := Prop02Edges.transport_characteristic_bounds two_lt_deltaZero hμ hη le_rfl ht.1
      hp'C (hX z).1 (fun r hr => hp' r ⟨hr.1, hr.2.trans ht.2⟩)
      (fun r hr => (hX z).2.2 r ⟨hr.1, hr.2.trans ht.2⟩)
    simpa only [(hX z).2.1, sub_zero, a] using And.intro hXBounds.1 hXBounds.2.1
  have hZero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) σ) : X 0 t = 0 := by
    have hAbs := (hBound 0 t ht).2
    rw [abs_zero, mul_zero] at hAbs
    exact abs_eq_zero.mp (le_antisymm hAbs (abs_nonneg _))
  have hGeo (z t : ℝ) (hz : z ∈ Icc (-R) R) (ht : t ∈ Icc (0 : ℝ) σ) :=
    Prop02Edges.inner_flow_interval (γ := γ₀) (a := a) (r := t)
      hLh hAw.le (abs_le.mpr hz) (hBound z t ht).1 (hBound z t ht).2
  have hDom (z t : ℝ) (hz : z ∈ Icc (-R) R) (ht : t ∈ Icc (0 : ℝ) σ) :
      X z t ∈ C.domain t :=
    Prop02Edges.inner_flow_mem_chart (h.left_negative t (hPre ht)).le
      (h.right_positive t (hPre ht)).le (hPhys t ht).1 (hPhys t ht).2 (hGeo z t hz ht).1
  have hRord : -R ≤ R := by linarith
  have hLeft : X (-R) σ < 0 := by
    rw [← hZero σ hσmem]
    exact (hImage σ hσmem).1 (neg_lt_zero.mpr hR)
  have hRight : 0 < X R σ := by
    rw [← hZero σ hσmem]
    exact (hImage σ hσmem).1 hR
  have hEdgeL := (hGeo (-R) σ ⟨le_rfl, hRord⟩ hσmem).2 (by rw [abs_neg, abs_of_pos hR])
  have hEdgeR := (hGeo R σ ⟨hRord, le_rfl⟩ hσmem).2 (abs_of_pos hR)
  have hImg := (hImage σ hσmem).2.2 (-R) R
  refine ⟨p', hp'C, hpEq, X (-R) σ, X R σ, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_neg hLeft] at hEdgeL
    exact le_neg.mp hEdgeL
  · rwa [abs_of_pos hRight] at hEdgeR
  · rw [← hImg]
    rintro y ⟨z, hz, rfl⟩
    exact hDom z σ hz hσmem
  · intro y hy
    rw [← hImg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    by_cases hz₀ : z = 0
    · subst z
      dsimp only
      rw [hZero σ hσmem]
      have hB₀ : Prop02Volterra.chartLinearResponse deltaZero two_lt_deltaZero p' σ 0 = 0 := by
        simp [Prop02Volterra.chartLinearResponse, responseModulation, profile_zero]
      have hF₀ : C.ratioDefect σ 0 = 0 := by simp [Chart.ratioDefect]
      rw [hF₀, hB₀, add_zero, abs_zero]
      have hC := variation_constants_nonneg P hμ
      have hd := nonnegative_initialSlopeDefect hI
      have he := hI.forcing_nonneg
      exact mul_nonneg (Real.exp_nonneg _) (add_nonneg
        (mul_nonneg (mul_nonneg hC.1 (sq_nonneg _)) (Real.rpow_nonneg (le_refl (0 : ℝ)) _))
        (mul_nonneg (mul_nonneg hC.2 (add_nonneg hd he)) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)))
    have hzNe (r : ℝ) (hr : r ∈ Icc (0 : ℝ) σ) : X z r ≠ 0 := by
      intro H
      apply hz₀
      exact (hImage r hr).1.injective (H.trans (hZero r hr).symm)
    let path := X z
    let S (r : ℝ) := C.S r (path r)
    let W (r : ℝ) := C.W r (path r)
    have hPath : ContinuousOn (fun r : ℝ => (r, path r)) (Icc (0 : ℝ) σ) :=
      continuous_id.continuousOn.prodMk (hX z).1.continuousOn
    have hMap : MapsTo (fun r : ℝ => (r, path r)) (Icc (0 : ℝ) σ)
        {w | w.1 ∈ times ∧ w.2 ∈ C.domain w.1} :=
      fun r hr => ⟨hPre hr, hDom z r hz hr⟩
    have hSC : ContinuousOn S (Icc (0 : ℝ) σ) := h.chart_joint_continuous.comp hPath hMap
    have hWC : ContinuousOn W (Icc (0 : ℝ) σ) := h.forcing_continuous.comp hPath hMap
    have hXD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) σ) :
        HasDerivAt path (γ₀ * path r + p' r * path r * (1 + b (path r))) r := by
      refine ((hX z).2.2 r (Ioo_subset_Icc_self hr)).congr_deriv ?_
      unfold Prop02FlowODE.transportVelocity path
      ring
    have hSD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) σ) :
        HasDerivAt S ((γ₀ + p' r) * S r - W r) r := by
      have hr' : r ∈ Icc (0 : ℝ) σ := Ioo_subset_Icc_self hr
      have hDX : HasDerivAt path (C.signedVelocity r (path r)) r := by
        refine (hXD r hr).congr_deriv ?_
        rw [hpEq hr']
        unfold Chart.signedVelocity
        ring
      simpa only [hpEq hr'] using
        chart_along_transport h (interior_at_prefix hPre hr) hDX (hDom z r hz hr')
    have hBack (r : ℝ) (hr : r ∈ Icc (0 : ℝ) σ) :
        |path r| ≤ Real.exp a * Real.exp (-γ₀ * (σ - r)) * |path σ| :=
      (Prop02Edges.transport_characteristic_bounds two_lt_deltaZero hμ hη hr.1 hr.2 hp'C (hX z).1
        (fun t ht => hp' t ⟨hr.1.trans ht.1, ht.2⟩)
        (fun t ht => (hX z).2.2 t ⟨hr.1.trans ht.1, ht.2⟩)).2.2
    have hzNeck : z ∈ Icc (-C.Lh) C.Lh := ⟨(neg_le_neg hRle).trans hz.1, hz.2.trans hRle⟩
    have hInitial : |S 0 / path 0 - 1| ≤ C.initialSlopeDefect μ * |path 0| ^ (μ / γ₀) := by
      simpa only [S, path, (hX z).2.1] using chart_initial_ratio_le hI h hμ hzNeck hz₀
    have hVariation := Prop02Variation.variation_chartLinearResponse_bound
      two_lt_deltaZero hσ₀ hμ hη₀ hη (nonnegative_initialSlopeDefect hI) hI.forcing_nonneg
      (varTheta_lt_two P) P.alpha_low.le P.theta_low.le P.forcing_decay hp'C (hX z).1 hSC hWC
      hzNe hXD hSD hp' hBack hInitial (fun r hr => h.forcing_bound r (hPre hr) (path r) (hDom z r hz hr))
    simpa [S, path, Chart.ratioDefect, hzNe σ hσmem, profileVariationConstant,
      forcingVariationConstant, volterraConstant] using hVariation

private theorem normalizedHeight_neck_ge_one {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {σ s : ℝ} (hσ : σ ∈ times) (hs : s ∈ C.neck) :
    1 ≤ C.normalizedHeight σ s := by
  rw [← h.chart_range σ hσ] at hs
  rcases hs with ⟨y, hy, rfl⟩
  rw [h.chart_inverse σ hσ y hy]
  exact one_le_profile deltaZero two_lt_deltaZero y

private theorem height_period_lower {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {σ s : ℝ} (hσ : σ ∈ times) (hs : s ∈ C.periodSet) :
    min (C.m σ) C.c₀ ≤ C.H σ s := by
  by_cases hneck : s ∈ C.neck
  · apply (min_le_left _ _).trans
    have hNorm : 1 ≤ C.H σ s / C.m σ := normalizedHeight_neck_ge_one h hσ hneck
    simpa only [one_mul] using (le_div_iff₀ (h.mass_pos σ hσ)).mp hNorm
  · exact (min_le_right _ _).trans (h.outside_height σ hσ s ⟨hs, hneck⟩)

private theorem raw_height_pos {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times)
    {σ s : ℝ} (hσ : σ ∈ times) (hs : s ∈ C.periodSet) : 0 < C.H σ s :=
  (lt_min (h.mass_pos σ hσ) hI.exterior_height_pos).trans_le (height_period_lower h hσ hs)

private theorem raw_moment_integrable {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) {σ : ℝ}
    (hσ : σ ∈ times) (n : ℕ) : IntegrableOn (fun s => (C.H σ s ^ n)⁻¹) C.periodSet := by
  let d := min (C.m σ) C.c₀
  let measure := volume.restrict C.periodSet
  have hd : 0 < d := lt_min (h.mass_pos σ hσ) hI.exterior_height_pos
  have hInter : MeasurableSet C.periodSet := measurableSet_Icc
  have hMeas : AEMeasurable (fun s => (C.H σ s ^ n)⁻¹) measure := by
    have hh : AEMeasurable (C.H σ) measure := h.raw_height_measurable σ hσ
    fun_prop
  let _ : IsFiniteMeasure measure := by
    unfold measure Chart.periodSet
    infer_instance
  have hA : Integrable (fun _ : ℝ => (d ^ n)⁻¹) measure := integrable_const _
  refine hA.mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hInter] with s hs
  have hHs : 0 < C.H σ s := raw_height_pos hI h hσ hs
  have hPower : d ^ n ≤ C.H σ s ^ n := pow_le_pow_left₀ hd.le (height_period_lower h hσ hs) n
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hHs.le _))]
  exact (inv_le_inv₀ (pow_pos hHs _) (pow_pos hd _)).mpr hPower

private theorem raw_moment_pos {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) {σ : ℝ}
    (hσ : σ ∈ times) (n : ℕ) : 0 < ∫ s in C.periodSet, (C.H σ s ^ n)⁻¹ := by
  have hMeas : MeasurableSet C.periodSet := measurableSet_Icc
  have hDef : ∀ᵐ s ∂volume.restrict C.periodSet, 0 ≤ (C.H σ s ^ n)⁻¹ := by
    filter_upwards [ae_restrict_mem hMeas] with s hs
    exact inv_nonneg.mpr (pow_nonneg (raw_height_pos hI h hσ hs).le n)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hDef (raw_moment_integrable hI h hσ n)).mpr
  have hSupport : Function.support (fun s => (C.H σ s ^ n)⁻¹) ∩ C.periodSet = C.periodSet := by
    ext s
    constructor
    · exact fun hs => hs.2
    · intro hs
      exact ⟨(inv_pos.mpr (pow_pos (raw_height_pos hI h hσ hs) n)).ne', hs⟩
  rw [hSupport, Chart.periodSet, Real.volume_Icc, add_sub_cancel_left]
  exact ENNReal.ofReal_pos.mpr hI.period_pos

private def Chart.heightMoment (C : Chart) (σ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (C.normalizedHeight σ s ^ n)⁻¹

private def Chart.numeratorIntegrand (C : Chart) (σ s : ℝ) : ℝ :=
  C.heightMoment σ 3 s - qInfinity * C.heightMoment σ 4 s

private theorem heightMoment_integrable {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) {σ : ℝ}
    (hσ : σ ∈ times) (n : ℕ) : IntegrableOn (C.heightMoment σ n) C.periodSet := by
  refine ((raw_moment_integrable hI h hσ n).const_mul (C.m σ ^ n)).congr ?_
  exact Eventually.of_forall fun s => by
    unfold Chart.heightMoment Chart.normalizedHeight
    rw [div_pow, inv_div, div_eq_mul_inv]

private theorem numeratorIntegrable {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) {σ : ℝ}
    (hσ : σ ∈ times) : IntegrableOn (C.numeratorIntegrand σ) C.periodSet :=
  (heightMoment_integrable hI h hσ 3).sub ((heightMoment_integrable hI h hσ 4).const_mul _)

private theorem heightMoment_neck_continuous {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {σ : ℝ}
    (hσ : σ ∈ times) (n : ℕ) : ContinuousOn (C.heightMoment σ n) C.neck := by
  have hNormC : ContinuousOn (C.normalizedHeight σ) C.neck := (h.height_on_neck_continuous σ hσ).div_const _
  exact (hNormC.pow n).inv₀ (fun s hs => (pow_pos
    (zero_lt_one.trans_le (normalizedHeight_neck_ge_one h hσ hs)) n).ne')

private theorem physical_period_pullback {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) {σ : ℝ}
    (hσ : σ ∈ times) {G g : ℝ → ℝ} (hG : ContinuousOn G C.neck)
    (hPull : ∀ y ∈ C.domain σ, G (C.coordinate σ y) = g y)
    (hInt : IntegrableOn G C.periodSet) :
    (∫ s in C.periodSet, G s) = C.l σ * (∫ y in C.domain σ, g y * C.slope σ y) +
      ∫ s in C.exterior, G s := by
  have hChartOrd : C.left σ ≤ C.right σ :=
    (h.left_negative σ hσ).le.trans (h.right_positive σ hσ).le
  have hPeriodOrd : C.periodStart ≤ C.periodStart + C.period := le_add_of_nonneg_right hI.period_pos.le
  have hX (y : ℝ) (hy : y ∈ uIcc (C.left σ) (C.right σ)) :
      HasDerivWithinAt (C.coordinate σ) (C.l σ * C.slope σ y) (uIcc (C.left σ) (C.right σ)) y := by
    have hy' : y ∈ C.domain σ := by rwa [uIcc_of_le hChartOrd] at hy
    exact (((h.chart_spatial_derivative σ hσ y hy').const_mul (C.l σ)).const_add
      (C.centre σ)).hasDerivWithinAt
  have hSlope : ContinuousOn (C.slope σ) (uIcc (C.left σ) (C.right σ)) := by
    rw [uIcc_of_le hChartOrd]
    exact h.chart_slope_continuous σ hσ
  have hg : ContinuousOn G (C.coordinate σ '' uIcc (C.left σ) (C.right σ)) := by
    rw [uIcc_of_le hChartOrd]
    change ContinuousOn G (C.coordinate σ '' C.domain σ)
    rwa [h.chart_range σ hσ]
  have hRng : C.coordinate σ '' Icc (C.left σ) (C.right σ) ⊆ C.periodSet := by
    change C.coordinate σ '' C.domain σ ⊆ C.periodSet
    rw [h.chart_range σ hσ]
    exact hI.neck_subset
  have hEq := Prop02PeriodTruncation.physical_period_eq_chart_add_exterior hChartOrd hPeriodOrd
    (h.scale_pos σ hσ).ne' hX hSlope (whole_chart_monotone h hσ) hg
    (fun y hy => hPull y (by rwa [uIcc_of_le hChartOrd] at hy)) hRng hInt
  rw [intervalIntegral.integral_of_le hPeriodOrd, ← integral_Icc_eq_integral_Ioc] at hEq
  change (∫ s in C.periodSet, G s) = C.l σ * (∫ y in C.domain σ, g y * C.slope σ y) +
    ∫ s in C.periodSet \ (C.coordinate σ '' C.domain σ), G s at hEq
  rw [h.chart_range σ hσ] at hEq
  exact hEq

private theorem inner_denominator_le {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) {σ A Z : ℝ}
    (hσ : σ ∈ times) (hAZ : A ≤ Z) (hIcc : Icc A Z ⊆ C.domain σ) :
    C.l σ * (∫ y in A..Z, momentIntegrand deltaZero two_lt_deltaZero 4 y * C.slope σ y) ≤
      ∫ s in C.periodSet, C.heightMoment σ 4 s := by
  have hPeriodOrd : C.periodStart ≤ C.periodStart + C.period := le_add_of_nonneg_right hI.period_pos.le
  have hX (y : ℝ) (hy : y ∈ uIcc A Z) :
      HasDerivWithinAt (C.coordinate σ) (C.l σ * C.slope σ y) (uIcc A Z) y := by
    have hy' : y ∈ C.domain σ := hIcc (by rwa [uIcc_of_le hAZ] at hy)
    exact (((h.chart_spatial_derivative σ hσ y hy').const_mul (C.l σ)).const_add
      (C.centre σ)).hasDerivWithinAt
  have hd : C.coordinate σ '' uIcc A Z ⊆ C.neck := by
    rw [uIcc_of_le hAZ, ← h.chart_range σ hσ]
    exact image_mono hIcc
  have hS' : ContinuousOn (C.slope σ) (uIcc A Z) :=
    (h.chart_slope_continuous σ hσ).mono (by rw [uIcc_of_le hAZ]; exact hIcc)
  have hPull (y : ℝ) (hy : y ∈ uIcc A Z) :
      C.heightMoment σ 4 (C.coordinate σ y) = momentIntegrand deltaZero two_lt_deltaZero 4 y := by
    change (C.normalizedHeight σ (C.coordinate σ y) ^ (4 : ℕ))⁻¹ = (f y ^ (4 : ℕ))⁻¹
    rw [h.chart_inverse σ hσ y (hIcc (by rwa [uIcc_of_le hAZ] at hy))]
  have hDom : C.coordinate σ '' Icc A Z ⊆ C.periodSet := by
    rw [← uIcc_of_le hAZ]
    exact hd.trans hI.neck_subset
  have hzNonneg (s : ℝ) (hs : s ∈ C.periodSet) : 0 ≤ C.heightMoment σ 4 s := by
    have hp : 0 < C.normalizedHeight σ s := div_pos (raw_height_pos hI h hσ hs) (h.mass_pos σ hσ)
    exact inv_nonneg.mpr (pow_nonneg hp.le _)
  have hLe := Prop02PeriodTruncation.inner_chart_integral_le_physical_period hAZ hPeriodOrd
    (h.scale_pos σ hσ).ne' hX hS' ((whole_chart_monotone h hσ).mono hIcc)
    ((heightMoment_neck_continuous h hσ 4).mono hd) hPull hDom
    (heightMoment_integrable hI h hσ 4) hzNonneg
  rw [intervalIntegral.integral_of_le hAZ, ← integral_Icc_eq_integral_Ioc]
  rwa [intervalIntegral.integral_of_le hPeriodOrd, ← integral_Icc_eq_integral_Ioc] at hLe

private def edgeTailConstant {μ : ℝ} (G : ℝ) (P : Parameters μ) : ℝ :=
  2 * (G * (1 + P.A₁)) + G * (2 / ν)

private def neckTailConstant {μ : ℝ} (G : ℝ) (P : Parameters μ) : ℝ := G * P.A₁ * (2 / ν)

private def responseTailConstant (G μ : ℝ) : ℝ := G * volterraConstant μ * (2 / (ν - μ / γ₀))

private def quadraticPeriodConstant (G μ : ℝ) : ℝ :=
  G * profileVariationConstant μ * (2 + 2 / (ν - μ / γ₀))

private def forcingPeriodConstant {μ : ℝ} (G : ℝ) (P : Parameters μ) : ℝ :=
  G * forcingVariationConstant P * (Real.sqrt 2) ^ P.θ * (2 + 2 / (ν - P.θ))

private def linearPeriodConstant (G μ : ℝ) : ℝ := G * volterraConstant μ * (2 + 2 / (ν - μ / γ₀))

private def profilePeriodConstant (G μ : ℝ) : ℝ := quadraticPeriodConstant G μ + linearPeriodConstant G μ

private def dataPeriodConstant {μ : ℝ} (G : ℝ) (P : Parameters μ) : ℝ :=
  (edgeTailConstant G P + neckTailConstant G P) * Real.exp ((3 * a + 1) * ν) +
    responseTailConstant G μ * Real.exp ((3 * a + 1) * (ν - μ / γ₀)) +
    forcingPeriodConstant G P + Real.exp (4 / 5) + 1

private theorem continuous_interval_extension {g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hg : ContinuousOn g (Icc u v)) : ∃ g' : ℝ → ℝ, Continuous g' ∧ EqOn g' g (Icc u v) := by
  let clip (r : ℝ) := min (max u r) v
  have hClip : Continuous clip := (continuous_const.max continuous_id).min continuous_const
  have hMap : MapsTo clip univ (Icc u v) := fun r _ =>
    ⟨le_min (le_max_left _ _) huv, min_le_right _ _⟩
  refine ⟨g ∘ clip, continuousOn_univ.mp (hg.comp hClip.continuousOn hMap), ?_⟩
  intro r hr
  change g (min (max u r) v) = g r
  rw [max_eq_right hr.1, min_eq_left hr.2]

private theorem chart_ratio_abs_le {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {σ y : ℝ} (hσ : σ ∈ times) (hy : y ∈ C.domain σ) :
    |C.ratioDefect σ y| ≤ 1 + P.A₁ := by
  have hA : 0 ≤ P.A₁ := P.a₁_pos.le.trans P.slopes_order
  by_cases hy₀ : y = 0
  · subst y
    simp [Chart.ratioDefect, show 0 ≤ 1 + P.A₁ by linarith]
  · have hh : |C.S σ y / y| ≤ P.A₁ := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hy₀)]
      exact shape_abs_le_of_slope h hσ hy
    simp only [Chart.ratioDefect, ite_eq_right hy₀]
    calc
      _ ≤ |C.S σ y / y| + |(1 : ℝ)| := abs_sub _ _
      _ = 1 + |C.S σ y / y| := by rw [abs_one, add_comm]
      _ ≤ _ := add_le_add_right hh 1

private theorem response_point_bound {μ η σ : ℝ} {P : Parameters μ}
    (hμ : 0 < μ) (hη : 0 ≤ η) (hσ : 0 ≤ σ) {p' : ℝ → ℝ} (hp'C : Continuous p')
    (hp' : ∀ r ∈ Icc 0 σ, |p' r| ≤ η * Real.exp (-μ * r)) (y : ℝ) :
    |Prop02Volterra.chartLinearResponse deltaZero two_lt_deltaZero p' σ y| ≤
      (volterraConstant μ * η * Real.exp (-μ * σ)) * |y| ^ (μ / γ₀) := by
  have hB := Prop02Volterra.chartLinearResponse_and_deriv_le_time_rate
    two_lt_deltaZero hμ (varTheta_lt_two P) hσ hη hp'C hp' y
  exact ((le_add_of_nonneg_right (abs_nonneg _)).trans hB).trans_eq (by unfold volterraConstant; ring)

private theorem chart_inner_error {μ η σ M A Z : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) (hσ : σ ∈ times)
    (hμ : 0 < μ) (hη : 0 ≤ η) (hM : 0 ≤ M)
    {p' : ℝ → ℝ} (hp'C : Continuous p') (hp' : ∀ r ∈ Icc 0 σ, |p' r| ≤ η * Real.exp (-μ * r))
    (hA : A ≤ -innerRadius C σ) (hZ : innerRadius C σ ≤ Z) (hAZ : Icc A Z ⊆ C.domain σ)
    {g : ℝ → ℝ} (hg : ∀ y : ℝ, AnalyticAt ℝ g y)
    (hEnvelope : ∀ y : ℝ, |g y| + |y * deriv g y| ≤ M * (max 1 |y|) ^ (-1 - ν))
    (hVariation : ∀ y ∈ Icc A Z,
      |C.ratioDefect σ y + Prop02Volterra.chartLinearResponse deltaZero two_lt_deltaZero p' σ y| ≤
        Real.exp (-μ * σ) * (profileVariationConstant μ * η ^ 2 * |y| ^ (μ / γ₀) +
          forcingVariationConstant P * (C.initialSlopeDefect μ + C.εW) *
            (Real.sqrt (1 + y ^ 2)) ^ P.θ)) :
    let B := Prop02Volterra.chartLinearResponse deltaZero two_lt_deltaZero p' σ
    let Y := innerRadius C σ
    |(∫ y in A..Z, g y * C.slope σ y) - (∫ y : ℝ, g y) - (∫ y : ℝ, y * deriv g y * B y)| ≤
      edgeTailConstant M P * Y ^ (-ν) +
      responseTailConstant M μ * η * Real.exp (-μ * σ) * Y ^ (μ / γ₀ - ν) +
      Real.exp (-μ * σ) * (quadraticPeriodConstant M μ * η ^ 2 +
        forcingPeriodConstant M P * (C.initialSlopeDefect μ + C.εW)) := by
  let B := Prop02Volterra.chartLinearResponse deltaZero two_lt_deltaZero p' σ
  let Y := innerRadius C σ
  let ϑ := μ / γ₀
  let forceData := C.initialSlopeDefect μ + C.εW
  have hσ₀ : 0 ≤ σ := h.nonnegative_time hσ
  have hLh : 0 < C.Lh := (Real.exp_pos _).trans_le hI.core_lower
  have hY : 0 < Y := mul_pos (Real.exp_pos _) hLh
  have hAZ' : A ≤ Z := by linarith
  have hϑ₀ : 0 ≤ ϑ := div_nonneg hμ.le gammaZero_pos.le
  have hϑν : ϑ < ν := P.theta_low.trans P.theta_high
  have hA₁ : 0 ≤ 1 + P.A₁ := by linarith [P.a₁_pos, P.slopes_order]
  have hSC : ContinuousOn (C.S σ) (Icc A Z) :=
    fun y hy => (h.chart_spatial_derivative σ hσ y (hAZ hy)).continuousAt.continuousWithinAt
  obtain ⟨S₀, hS₀, hS₀eq⟩ := continuous_interval_extension hAZ' hSC
  let F₀ y := if y = 0 then 0 else S₀ y / y - 1
  have hFm : Measurable F₀ := by
    apply Measurable.ite (measurableSet_singleton 0) measurable_const
    exact (hS₀.measurable.div measurable_id).sub measurable_const
  have hF (y : ℝ) (hy : y ∈ Icc A Z) : F₀ y = C.ratioDefect σ y := by
    simp [F₀, Chart.ratioDefect, hS₀eq hy]
  have hGC : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt
  have hg'C : Continuous (deriv g) := continuous_iff_continuousAt.mpr fun y => (hg y).deriv.continuousAt
  have hBC : Continuous B := continuous_iff_continuousAt.mpr fun y =>
    (Prop02Volterra.hasDerivAt_chartLinearResponse two_lt_deltaZero hσ₀ hp'C y).continuousAt
  have hCb : 0 ≤ volterraConstant μ := by
    have hd : 0 ≤ deltaZero - 1 := by linarith [two_lt_deltaZero]
    have hϑ' : 0 < ϑ := div_pos hμ gammaZero_pos
    have h₂ : 0 < 2 - ϑ := sub_pos.mpr (varTheta_lt_two P)
    exact mul_nonneg (mul_nonneg (by norm_num) hd)
      (div_nonneg (add_nonneg (inv_nonneg.mpr h₂.le) (inv_nonneg.mpr hϑ'.le)) gammaZero_pos.le)
  have hConsts := variation_constants_nonneg P hμ
  have hData : 0 ≤ forceData := add_nonneg (nonnegative_initialSlopeDefect hI) hI.forcing_nonneg
  have hSlope : ContinuousOn (C.slope σ) (uIcc A Z) := by
    rw [uIcc_of_le hAZ']
    exact (h.chart_slope_continuous σ hσ).mono hAZ
  have hTrunc := Prop02PeriodTruncation.abs_chart_integral_sub_full_le
    (S := C.S σ) (S' := C.slope σ) (F := F₀) (B := B) (C := M)
    (A := 1 + P.A₁) (D := volterraConstant μ * η * Real.exp (-μ * σ))
    (P := Real.exp (-μ * σ) * (profileVariationConstant μ * η ^ 2))
    (Q := Real.exp (-μ * σ) * (forcingVariationConstant P * forceData))
    hA hZ hY nu_pos hϑ₀ hϑν (theta_nonneg P hμ) P.theta_high hM hA₁
    (mul_nonneg (mul_nonneg hCb hη) (Real.exp_nonneg _))
    (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hConsts.1 (sq_nonneg _)))
    (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hConsts.2 hData))
    (fun y _ => (hg y).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun y hy => (h.chart_spatial_derivative σ hσ y (hAZ (by rwa [uIcc_of_le hAZ'] at hy))).hasDerivWithinAt)
    (hg'C.intervalIntegrable _ _) hSlope.intervalIntegrable hGC.measurable hg'C.measurable hFm hBC.measurable
    (fun y hy => by rw [hF y (by rwa [uIcc_of_le hAZ'] at hy)]; exact ratioDefect_formula h hσ y)
    (fun y hy => by
      have hy' : y ∈ Icc A Z := by rwa [uIcc_of_le hAZ'] at hy
      rw [hF y hy']
      exact chart_ratio_abs_le h hσ (hAZ hy'))
    hEnvelope (response_point_bound (P := P) hμ hη hσ₀ hp'C hp')
    (fun y hy => by
      have hy' : y ∈ Icc A Z := by rwa [uIcc_of_le hAZ'] at hy
      rw [hF y hy']
      exact (hVariation y hy').trans_eq (by unfold forceData; ring))
  refine hTrunc.trans_eq ?_
  rw [show -(ν - ϑ) = ϑ - ν by ring]
  unfold edgeTailConstant responseTailConstant quadraticPeriodConstant forcingPeriodConstant forceData ϑ
  ring

private theorem smallness_components {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) :
    0 ≤ C.smallness μ ∧ C.initialSlopeDefect μ + C.εW ≤ C.smallness μ ∧
      C.εI ≤ C.smallness μ ∧ C.period * C.m 0 ^ 3 / (C.l 0 * C.c₀ ^ 3) ≤ C.smallness μ ∧
      C.Lh ^ (μ / γ₀ - ν) ≤ C.smallness μ := by
  have hm := h.mass_pos 0 h.zero_mem
  have hl := h.scale_pos 0 h.zero_mem
  have hS := hI.period_pos
  have hc := hI.exterior_height_pos
  have hL : 0 ≤ C.Lh := (Real.exp_nonneg _).trans hI.core_lower
  have h₀ := nonnegative_initialSlopeDefect hI
  have hW := hI.forcing_nonneg
  have hI₀ := hI.forcing_moment_nonneg
  have hM : 0 ≤ C.period * C.m 0 ^ 3 / (C.l 0 * C.c₀ ^ 3) := by positivity
  have hT := Real.rpow_nonneg hL (μ / γ₀ - ν)
  unfold Chart.smallness
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem initial_mass_lt_off_neck {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times)
    (hSmall : C.smallness μ < 2 * P.a₁) : C.m 0 < C.c₀ := by
  have hL : 1 ≤ C.Lh := (Real.one_le_exp (by unfold a; linarith [two_lt_deltaZero])).trans hI.core_lower
  have hL₀ : 0 ≤ C.Lh := zero_le_one.trans hL
  have hl := h.scale_pos 0 h.zero_mem
  have hm := h.mass_pos 0 h.zero_mem
  have hord : -C.Lh ≤ C.Lh := by linarith
  have hLeft : C.coordinate 0 (-C.Lh) ∈ C.periodSet := hI.neck_subset (by
    rw [← h.chart_range 0 h.zero_mem]
    exact ⟨-C.Lh, hI.initial_core ⟨le_rfl, hord⟩, rfl⟩)
  have hRight : C.coordinate 0 C.Lh ∈ C.periodSet := hI.neck_subset (by
    rw [← h.chart_range 0 h.zero_mem]
    exact ⟨C.Lh, hI.initial_core ⟨hord, le_rfl⟩, rfl⟩)
  have hCont : ContinuousOn (C.S 0) (Icc (-C.Lh) C.Lh) :=
    fun r hr => (h.chart_spatial_derivative 0 h.zero_mem r (hI.initial_core hr)).continuousAt.continuousWithinAt
  have hSpan := Prop02ExteriorNumerator.initial_chart_span_le hL₀ hCont
    (fun r hr => by
      have hr' := hI.initial_core (Ioo_subset_Icc_self hr)
      have hder := h.chart_spatial_derivative 0 h.zero_mem r hr'
      simpa only [hder.deriv] using hder)
    (fun r hr => by
      have hr' := hI.initial_core (Ioo_subset_Icc_self hr)
      rw [(h.chart_spatial_derivative 0 h.zero_mem r hr').deriv]
      exact (h.chart_slope 0 h.zero_mem r hr').1)
  have hSpanPhys : C.coordinate 0 C.Lh - C.coordinate 0 (-C.Lh) ≤ C.period := by
    have h₁ := hLeft.1
    have h₂ := hRight.2
    linarith only [h₁, h₂]
  have hSpanRatio : 2 * P.a₁ * C.Lh ≤ C.period / C.l 0 := by
    apply (le_div_iff₀ hl).mpr
    simp only [Chart.coordinate] at hSpanPhys
    nlinarith only [mul_le_mul_of_nonneg_right hSpan hl.le, hSpanPhys]
  exact Prop02ExteriorNumerator.initial_mass_lt_exteriorHeight hl hm hI.exterior_height_pos
    P.a₁_pos hL hSpanRatio ((smallness_components hI h).2.2.2.1.trans_lt hSmall)

private theorem log_mass_law {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {σ : ℝ} (hσ : σ ∈ interior times) :
    HasDerivAt (fun t => Real.log (C.m t)) (-χ - C.tension σ) σ := by
  have hm := h.mass_pos σ (interior_subset hσ)
  exact ((h.mass_law σ hσ).log hm.ne').congr_deriv (by field_simp [hm.ne'])

private theorem log_scale_law {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) {σ : ℝ} (hσ : σ ∈ interior times) :
    HasDerivAt (fun t => Real.log (C.l t)) (-γ₀ - C.tension σ - C.M₁ σ) σ := by
  have hl := h.scale_pos σ (interior_subset hσ)
  exact ((h.scale_law σ hσ).log hl.ne').congr_deriv (by field_simp [hl.ne'])

private theorem abs_integral_exp_decay_le {g : ℝ → ℝ} {σ C ρ : ℝ} (hσ : 0 ≤ σ)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hg : ContinuousOn g (Icc 0 σ))
    (hBound : ∀ r ∈ Icc 0 σ, |g r| ≤ C * Real.exp (-ρ * r)) :
    |∫ r in (0 : ℝ)..σ, g r| ≤ C / ρ := by
  let E r := C * Real.exp (-ρ * r)
  have hE : Continuous E := by unfold E; fun_prop
  have hEInt : IntegrableOn E (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hρ) 0).const_mul C
  have hEMono : ∫ r in (0 : ℝ)..σ, E r ≤ ∫ r in Ioi (0 : ℝ), E r := by
    rw [intervalIntegral.integral_of_le hσ]
    exact setIntegral_mono_set hEInt (Eventually.of_forall fun _ => mul_nonneg hC (Real.exp_nonneg _))
      (Eventually.of_forall Ioc_subset_Ioi_self)
  calc
    _ ≤ ∫ r in (0 : ℝ)..σ, |g r| := intervalIntegral.abs_integral_le_integral_abs hσ
    _ ≤ ∫ r in (0 : ℝ)..σ, E r := intervalIntegral.integral_mono_on hσ
      (hg.abs.intervalIntegrable_of_Icc hσ) (hE.intervalIntegrable _ _) hBound
    _ ≤ ∫ r in Ioi (0 : ℝ), E r := hEMono
    _ = _ := by
      unfold E
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hρ) 0,
        mul_zero, Real.exp_zero, div_neg]
      ring

private theorem exact_tension_period {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) {σ : ℝ} (hσ : σ ∈ times) :
    C.tension σ = ((∫ s in C.periodSet, C.numeratorIntegrand σ s) + C.forceMoment σ) /
      ∫ s in C.periodSet, C.heightMoment σ 4 s := by
  have ha : ∀ᵐ s ∂volume.restrict C.periodSet, 0 < C.H σ s :=
    (ae_restrict_mem (show MeasurableSet C.periodSet from measurableSet_Icc)).mono
      (fun _ hs => raw_height_pos hI h hσ hs)
  exact Prop02ExteriorNumerator.normalized_tension_ratio (h.mass_pos σ hσ) ha
    (raw_moment_integrable hI h hσ 3) (raw_moment_integrable hI h hσ 4)
    (h.raw_error_integrable σ hσ) (raw_moment_pos hI h hσ 4).ne' (h.physical_period σ hσ)

private theorem massCubed_div_length_decay {μ η σ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times)
    (hμ : 0 < μ) (hμU : μ ≤ 1 / 100) (hη₀ : 0 ≤ η) (hη : η ≤ 3 * μ / 20)
    (hεM : C.εM ≤ P.κ / 2) (hσ : σ ∈ times)
    (hp : ∀ r ∈ Icc (0 : ℝ) σ, |C.tension r| ≤ η * Real.exp (-μ * r)) :
    C.period * C.m σ ^ 3 / (C.l σ * C.c₀ ^ 3) ≤
      (C.period * C.m 0 ^ 3 / (C.l 0 * C.c₀ ^ 3)) * Real.exp (4 / 5) * Real.exp (-μ * σ) := by
  have hσ₀ : 0 ≤ σ := h.nonnegative_time hσ
  have hPre := h.time_prefix σ hσ
  have hκ := forcing_rate_pos P hμ
  have hPI := abs_integral_exp_decay_le hσ₀ hη₀ hμ (h.tension_continuous.mono hPre) hp
  have hPI' : |∫ r in (0 : ℝ)..σ, C.tension r| ≤ 3 / 20 :=
    hPI.trans ((div_le_iff₀ hμ).mpr (by linarith))
  have hMI := abs_integral_exp_decay_le hσ₀ hI.modulation_nonneg hκ (h.M₁_continuous.mono hPre)
    (fun r hr => (le_add_of_nonneg_left (abs_nonneg (C.M₀ r))).trans (h.modulation_bound r (hPre hr)))
  have hMI' : |∫ r in (0 : ℝ)..σ, C.M₁ r| ≤ 1 / 2 :=
    hMI.trans ((div_le_iff₀ hκ).mpr (by linarith))
  have hLaw := Prop02Asymptotics.mass_cubed_div_length (χ := χ) (δ := deltaZero) hσ₀
    (show deltaZero ≠ 0 by linarith [two_lt_deltaZero])
    (fun r hr => h.mass_pos r (hPre hr)) (fun r hr => h.scale_pos r (hPre hr))
    (h.mass_continuous.mono hPre) (h.scale_continuous.mono hPre)
    (fun r hr => log_mass_law h (interior_at_prefix hPre hr))
    (fun r hr => by simpa only [← gammaZero_eq] using log_scale_law h (interior_at_prefix hPre hr))
    ((h.tension_continuous.mono hPre).intervalIntegrable_of_Icc hσ₀)
    ((h.M₁_continuous.mono hPre).intervalIntegrable_of_Icc hσ₀)
  have hLaw' : C.m σ ^ 3 / C.l σ = (C.m 0 ^ 3 / C.l 0) * Real.exp
      (-(ν * γ₀) * σ - 2 * (∫ r in (0 : ℝ)..σ, C.tension r) + (∫ r in (0 : ℝ)..σ, C.M₁ r)) := by
    simpa only [gammaZero_eq, ν, neg_mul] using hLaw
  exact Prop02ExteriorNumerator.exterior_weight_decay hI.period_pos.le (h.mass_pos 0 h.zero_mem).le
    (h.scale_pos σ hσ) (h.scale_pos 0 h.zero_mem) hI.exterior_height_pos hσ₀ (mu_lt_nu_gamma hμU).le
    hPI' hMI' hLaw'

private theorem volterraConstant_nonneg {μ : ℝ} (P : Parameters μ) (hμ : 0 < μ) :
    0 ≤ volterraConstant μ := by
  have hϑ₂ : 0 < 2 - μ / γ₀ := sub_pos.mpr (varTheta_lt_two P)
  have hδ₁ : 0 ≤ deltaZero - 1 := by linarith [two_lt_deltaZero]
  exact mul_nonneg (mul_nonneg (by norm_num) hδ₁)
    (div_nonneg (add_nonneg (inv_nonneg.mpr hϑ₂.le) (inv_nonneg.mpr (div_nonneg hμ.le gammaZero_pos.le)))
      gammaZero_pos.le)

private theorem positive_period_coefficients {μ M : ℝ} (P : Parameters μ) (hμ : 0 < μ)
    (hM : 0 ≤ M) : 0 ≤ edgeTailConstant M P ∧ 0 ≤ neckTailConstant M P ∧
      0 ≤ responseTailConstant M μ ∧ 0 ≤ quadraticPeriodConstant M μ ∧
      0 ≤ forcingPeriodConstant M P ∧ 0 ≤ linearPeriodConstant M μ := by
  have hA : 0 ≤ P.A₁ := P.a₁_pos.le.trans P.slopes_order
  have hν := nu_pos
  have hϑν : 0 < ν - μ / γ₀ := sub_pos.mpr (P.theta_low.trans P.theta_high)
  have hθν : 0 < ν - P.θ := sub_pos.mpr P.theta_high
  have hCb := volterraConstant_nonneg P hμ
  obtain ⟨hC₀, hC⟩ := variation_constants_nonneg P hμ
  unfold edgeTailConstant neckTailConstant responseTailConstant quadraticPeriodConstant
    forcingPeriodConstant linearPeriodConstant
  exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩

private theorem expWeight_cancel (μ σ : ℝ) : Real.exp (μ * σ) * Real.exp (-μ * σ) = 1 := by
  rw [← Real.exp_add, show μ * σ + -μ * σ = 0 by ring, Real.exp_zero]

private theorem chart_neck_diff {μ σ A Z M : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (h : ChartHypotheses C P times) (hσ : σ ∈ times) (hM : 0 ≤ M)
    (hA : A ≤ -innerRadius C σ) (hZ : innerRadius C σ ≤ Z) (hY : 0 < innerRadius C σ)
    (hAZ : Icc A Z ⊆ C.domain σ) {g : ℝ → ℝ} (hg : Continuous g)
    (hEnvelope : ∀ y : ℝ, |g y| ≤ M * (max 1 |y|) ^ (-1 - ν)) :
    |(∫ y in C.domain σ, g y * C.slope σ y) - ∫ y in A..Z, g y * C.slope σ y| ≤
      neckTailConstant M P * (innerRadius C σ) ^ (-ν) := by
  have hOrd : C.left σ ≤ C.right σ := (h.left_negative σ hσ).le.trans (h.right_positive σ hσ).le
  obtain ⟨S', hS'C, hS'eq⟩ := continuous_interval_extension hOrd (h.chart_slope_continuous σ hσ)
  have hS'm := hS'C.measurable
  have hDom : MeasurableSet (C.domain σ) := measurableSet_Icc
  have hInner : Ioc A Z ⊆ C.domain σ := Ioc_subset_Icc_self.trans hAZ
  have hInt : IntegrableOn (fun y => g y * S' y) (C.domain σ) := by
    exact (hg.mul hS'C).continuousOn.integrableOn_compact isCompact_Icc
  have hS' (y : ℝ) (hy : y ∈ C.domain σ) : |S' y| ≤ P.A₁ := by
    rw [hS'eq hy, abs_of_pos (P.a₁_pos.trans_le (h.chart_slope σ hσ y hy).1)]
    exact (h.chart_slope σ hσ y hy).2
  have hDiff := Prop02PeriodTruncation.abs_neckIntegral_sub_inner_le hDom hInner hA hZ hY nu_pos hM
    (P.a₁_pos.le.trans P.slopes_order) hg.measurable hS'm hInt hEnvelope hS'
  have hWhole : (∫ y in C.domain σ, g y * S' y) = ∫ y in C.domain σ, g y * C.slope σ y :=
    setIntegral_congr_fun hDom (fun y hy => by rw [hS'eq hy])
  have hInnerEq : (∫ y in A..Z, g y * S' y) = ∫ y in A..Z, g y * C.slope σ y := by
    have hAZ' : A ≤ Z := by linarith
    exact intervalIntegral.integral_congr (fun y hy => by rw [hS'eq (hAZ (by rwa [uIcc_of_le hAZ'] at hy))])
  simpa only [hWhole, hInnerEq, neckTailConstant, mul_assoc] using hDiff

private theorem scaled_chart_error {μ M η σ Err : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) (hσ : σ ∈ times)
    (hμ : 0 < μ) (hμU : μ ≤ 1 / 100) (hM : 0 ≤ M) (hη₀ : 0 ≤ η) (hη : η ≤ 3 * μ / 20)
    (hErr : |Err| ≤ (edgeTailConstant M P + neckTailConstant M P) * (innerRadius C σ) ^ (-ν) +
      responseTailConstant M μ * η * Real.exp (-μ * σ) * (innerRadius C σ) ^ (μ / γ₀ - ν) +
      Real.exp (-μ * σ) * (quadraticPeriodConstant M μ * η ^ 2 +
        forcingPeriodConstant M P * (C.initialSlopeDefect μ + C.εW))) :
    Real.exp (μ * σ) * |Err| ≤ quadraticPeriodConstant M μ * η ^ 2 +
      ((edgeTailConstant M P + neckTailConstant M P) * Real.exp ((3 * a + 1) * ν) +
        responseTailConstant M μ * Real.exp ((3 * a + 1) * (ν - μ / γ₀)) + forcingPeriodConstant M P) *
          C.smallness μ := by
  let D := C.smallness μ
  let E := Real.exp (μ * σ)
  let Y := innerRadius C σ
  let L := C.Lh ^ (μ / γ₀ - ν)
  let c₀ := edgeTailConstant M P + neckTailConstant M P
  let c₁ := responseTailConstant M μ
  let c₂ := quadraticPeriodConstant M μ
  let c₃ := forcingPeriodConstant M P
  let c₄ := Real.exp ((3 * a + 1) * ν)
  let c₅ := Real.exp ((3 * a + 1) * (ν - μ / γ₀))
  have hη₁ : η ≤ 1 := by linarith
  have hϑ₀ : 0 ≤ μ / γ₀ := div_nonneg hμ.le gammaZero_pos.le
  have hϑν := P.theta_low.trans P.theta_high
  have hL : 1 ≤ C.Lh := (Real.one_le_exp (by unfold a; linarith [two_lt_deltaZero])).trans hI.core_lower
  have hTail := Prop02PeriodTruncation.expanding_radius_tail_bounds (c := 3 * a + 1)
    hϑ₀ hϑν gammaZero_pos.le ((mu_lt_nu_gamma hμU).le.trans_eq (mul_comm _ _)) (h.nonnegative_time hσ) hL
  have hYdef : Y = Real.exp (γ₀ * σ - (3 * a + 1)) * C.Lh := by unfold Y innerRadius; ring_nf
  have hT₀ : Y ^ (-ν) ≤ c₄ * Real.exp (-μ * σ) * L := by
    rw [hYdef]
    exact hTail.1
  have hT₁ : Y ^ (μ / γ₀ - ν) ≤ c₅ * L := by
    rw [hYdef]
    exact hTail.2
  have hD := smallness_components hI h
  have hLle : L ≤ D := hD.2.2.2.2
  have hForceLe : C.initialSlopeDefect μ + C.εW ≤ D := hD.2.1
  obtain ⟨hEdge, hNeck, hResp, hQuad, hForce, _⟩ := positive_period_coefficients P hμ hM
  have hc₀ : 0 ≤ c₀ := add_nonneg hEdge hNeck
  have hTscale : E * Y ^ (-ν) ≤ c₄ * D := by
    calc
      _ ≤ E * (c₄ * Real.exp (-μ * σ) * L) := mul_le_mul_of_nonneg_left hT₀ (Real.exp_nonneg _)
      _ = c₄ * (E * Real.exp (-μ * σ)) * L := by ring
      _ = c₄ * L := by rw [expWeight_cancel, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLle (Real.exp_nonneg _)
  have hResponse : c₁ * η * Y ^ (μ / γ₀ - ν) ≤ c₁ * (c₅ * D) := by
    calc
      _ ≤ c₁ * η * (c₅ * L) := mul_le_mul_of_nonneg_left hT₁ (mul_nonneg hResp hη₀)
      _ = η * (c₁ * (c₅ * L)) := by ring
      _ ≤ c₁ * (c₅ * L) := mul_le_of_le_one_left
        (mul_nonneg hResp (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hL) _))) hη₁
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLle (Real.exp_nonneg _)) hResp
  change E * |Err| ≤ c₂ * η ^ 2 + (c₀ * c₄ + c₁ * c₅ + c₃) * D
  calc
    _ ≤ E * _ := mul_le_mul_of_nonneg_left hErr (Real.exp_nonneg _)
    _ = c₀ * (E * Y ^ (-ν)) + (E * Real.exp (-μ * σ)) *
        (c₁ * η * Y ^ (μ / γ₀ - ν) + c₂ * η ^ 2 + c₃ * (C.initialSlopeDefect μ + C.εW)) := by
      change E * (c₀ * Y ^ (-ν) + c₁ * η * Real.exp (-μ * σ) * Y ^ (μ / γ₀ - ν) +
        Real.exp (-μ * σ) * (c₂ * η ^ 2 + c₃ * (C.initialSlopeDefect μ + C.εW))) = _
      ring
    _ ≤ _ := by
      rw [expWeight_cancel, one_mul]
      have h₀ := mul_le_mul_of_nonneg_left hTscale hc₀
      have h₁ := mul_le_mul_of_nonneg_left hForceLe hForce
      linarith only [h₀, hResponse, h₁]

set_option maxHeartbeats 800000 in
/-- The finite physical-period comparison on an inner signed interval. -/
private theorem period_errors_of_inner {μ η σ M A Z : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) (hσ : σ ∈ times)
    (hμ : 0 < μ) (hμU : μ ≤ 1 / 100) (hη₀ : 0 ≤ η) (hη : η ≤ 3 * μ / 20) (hM : 0 ≤ M)
    {p' : ℝ → ℝ} (hp'C : Continuous p') (hp' : ∀ r ∈ Icc 0 σ, |p' r| ≤ η * Real.exp (-μ * r))
    (hki : IntegrableOn (fun v => Real.exp (μ * v) * |k v|) (Ioi (0 : ℝ)))
    (hA : A ≤ -innerRadius C σ) (hZ : innerRadius C σ ≤ Z) (hAZ : Icc A Z ⊆ C.domain σ)
    (hProfile : ∀ y : ℝ,
      (|momentIntegrand deltaZero two_lt_deltaZero 4 y| +
        |y * deriv (momentIntegrand deltaZero two_lt_deltaZero 4) y| ≤ M * (max 1 |y|) ^ (-1 - ν)) ∧
      (|responsePotential deltaZero two_lt_deltaZero y| +
        |y * deriv (responsePotential deltaZero two_lt_deltaZero) y| ≤ M * (max 1 |y|) ^ (-1 - ν)))
    (hVariation : ∀ y ∈ Icc A Z,
      |C.ratioDefect σ y + Prop02Volterra.chartLinearResponse deltaZero two_lt_deltaZero p' σ y| ≤
        Real.exp (-μ * σ) * (profileVariationConstant μ * η ^ 2 * |y| ^ (μ / γ₀) +
          forcingVariationConstant P * (C.initialSlopeDefect μ + C.εW) *
            (Real.sqrt (1 + y ^ 2)) ^ P.θ))
    (hOutside : |∫ s in C.exterior, C.numeratorIntegrand σ s| / C.l σ ≤
      C.smallness μ * Real.exp (4 / 5) * Real.exp (-μ * σ)) :
    Real.exp (μ * σ) * |((∫ s in C.periodSet, C.numeratorIntegrand σ s) + C.forceMoment σ) / C.l σ| ≤
      j * weightedResponseGain k μ * η + profilePeriodConstant M μ * η ^ 2 +
        dataPeriodConstant M P * C.smallness μ ∧
    j - profilePeriodConstant M μ * η - dataPeriodConstant M P * C.smallness μ ≤
      (∫ s in C.periodSet, C.heightMoment σ 4 s) / C.l σ := by
  let B := Prop02Volterra.chartLinearResponse deltaZero two_lt_deltaZero p' σ
  let ψ := responsePotential deltaZero two_lt_deltaZero
  let g := momentIntegrand deltaZero two_lt_deltaZero 4
  let E := Real.exp (μ * σ)
  let D := C.smallness μ
  let Q := quadraticPeriodConstant M μ
  let L := linearPeriodConstant M μ
  let R := (edgeTailConstant M P + neckTailConstant M P) * Real.exp ((3 * a + 1) * ν) +
    responseTailConstant M μ * Real.exp ((3 * a + 1) * (ν - μ / γ₀)) + forcingPeriodConstant M P
  let N := ∫ y in C.domain σ, ψ y * C.slope σ y
  let I := ∫ y in A..Z, g y * C.slope σ y
  let LN := ∫ y : ℝ, y * deriv ψ y * B y
  let LD := ∫ y : ℝ, y * deriv g y * B y
  have hσ₀ : 0 ≤ σ := h.nonnegative_time hσ
  have hLh : 0 < C.Lh := (Real.exp_pos _).trans_le hI.core_lower
  have hY : 0 < innerRadius C σ := mul_pos (Real.exp_pos _) hLh
  have hAZ' : A ≤ Z := by linarith
  have hl := h.scale_pos σ hσ
  have hD := smallness_components hI h
  have hη₁ : η ≤ 1 := by linarith
  have hη₂ : η ^ 2 ≤ η := by nlinarith [mul_nonneg hη₀ (sub_nonneg.mpr hη₁)]
  obtain ⟨hEdge, hNeck, hResp, hQuad, hForce, hLin⟩ := positive_period_coefficients P hμ hM
  have hj₀ := Prop02PeriodTruncation.period_profile_unperturbed_moments two_lt_deltaZero deltaZero_selected
  have hj : 0 < j := hj₀.2
  have hNcut := chart_inner_error hI h hσ hμ hη₀ hM hp'C hp' hA hZ hAZ
    (Prop02PeriodTruncation.analyticAt_period_potential deltaZero two_lt_deltaZero)
    (fun y => (hProfile y).2) hVariation
  have hDcut := chart_inner_error hI h hσ hμ hη₀ hM hp'C hp' hA hZ hAZ
    (Prop02PeriodTruncation.analyticAt_period_moment deltaZero two_lt_deltaZero 4)
    (fun y => (hProfile y).1) hVariation
  have hψC : Continuous ψ := continuous_iff_continuousAt.mpr fun y =>
    (Prop02PeriodTruncation.analyticAt_period_potential deltaZero two_lt_deltaZero y).continuousAt
  have hNtail := chart_neck_diff h hσ hM hA hZ hY hAZ hψC
    (fun y => (le_add_of_nonneg_right (abs_nonneg _)).trans (hProfile y).2)
  have hNcombine : |N - LN| ≤ (edgeTailConstant M P + neckTailConstant M P) * (innerRadius C σ) ^ (-ν) +
      responseTailConstant M μ * η * Real.exp (-μ * σ) * (innerRadius C σ) ^ (μ / γ₀ - ν) +
      Real.exp (-μ * σ) * (Q * η ^ 2 + forcingPeriodConstant M P * (C.initialSlopeDefect μ + C.εW)) := by
    have hRaw : N - LN = (N - ∫ y in A..Z, ψ y * C.slope σ y) +
        ((∫ y in A..Z, ψ y * C.slope σ y) - LN) := by ring
    rw [hRaw]
    exact ((abs_add_le _ _).trans (add_le_add hNtail (by
      simpa only [ψ, B, LN, hj₀.1, sub_zero] using hNcut))).trans_eq (by ring)
  have hNscaled : E * |N - LN| ≤ Q * η ^ 2 + R * D :=
    scaled_chart_error hI h hσ hμ hμU hM hη₀ hη hNcombine
  have hDcombine : |I - j - LD| ≤ (edgeTailConstant M P + neckTailConstant M P) * (innerRadius C σ) ^ (-ν) +
      responseTailConstant M μ * η * Real.exp (-μ * σ) * (innerRadius C σ) ^ (μ / γ₀ - ν) +
      Real.exp (-μ * σ) * (Q * η ^ 2 + forcingPeriodConstant M P * (C.initialSlopeDefect μ + C.εW)) := by
    have hAdd : 0 ≤ neckTailConstant M P * (innerRadius C σ) ^ (-ν) :=
      mul_nonneg hNeck (Real.rpow_nonneg hY.le _)
    calc
      _ ≤ _ := hDcut
      _ ≤ _ := by
        have hExpand := mul_nonneg hNeck (Real.rpow_nonneg hY.le (-ν))
        linarith only [hExpand]
  have hDscaled : E * |I - j - LD| ≤ Q * η ^ 2 + R * D :=
    scaled_chart_error hI h hσ hμ hμU hM hη₀ hη hDcombine
  have hConv := Prop02Volterra.weighted_kernel_convolution_le (measurable_signedResponse two_lt_deltaZero)
    hp'C hσ₀ hη₀ hki hp'
  have hLN_eq : LN = j * ∫ r in (0 : ℝ)..σ, k (σ - r) * p' r :=
    Prop02Volterra.integral_responsePotentialFlux_mul_chartLinearResponse two_lt_deltaZero
      deltaZero_selected.1 hσ₀ hp'C
  have hLN : E * |LN| ≤ j * weightedResponseGain k μ * η := by
    rw [hLN_eq, abs_mul, abs_of_pos hj]
    calc
      _ = j * (E * |∫ r in (0 : ℝ)..σ, k (σ - r) * p' r|) := by ring
      _ ≤ j * (η * weightedResponseGain k μ) := mul_le_mul_of_nonneg_left hConv hj.le
      _ = _ := by ring
  have hCb := volterraConstant_nonneg P hμ
  have hBC : Continuous B := continuous_iff_continuousAt.mpr fun y =>
    (Prop02Volterra.hasDerivAt_chartLinearResponse two_lt_deltaZero hσ₀ hp'C y).continuousAt
  have hDenv (y : ℝ) := Prop02PeriodTruncation.abs_linear_response_le_capped_power
    (div_nonneg hμ.le gammaZero_pos.le) hM (mul_nonneg (mul_nonneg hCb hη₀) (Real.exp_nonneg _))
    (fun z => (le_add_of_nonneg_left (abs_nonneg _)).trans (hProfile z).1)
    (response_point_bound (P := P) hμ hη₀ hσ₀ hp'C hp') y
  have hDmeas : Measurable (fun y => y * deriv g y * B y) :=
    (measurable_id.mul (measurable_deriv _)).mul hBC.measurable
  have hDnorm := (Prop02PeriodTruncation.integrable_abs_integral_le_capped_power
    (sub_pos.mpr (P.theta_low.trans P.theta_high)) hDmeas hDenv).2
  have hLD : |LD| ≤ L * η := by
    apply hDnorm.trans
    change M * (volterraConstant μ * η * Real.exp (-μ * σ)) * (2 + 2 / (ν - μ / γ₀)) ≤ L * η
    calc
      _ = (L * η) * Real.exp (-μ * σ) := by unfold L linearPeriodConstant; ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hLin hη₀)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) hσ₀))
  have hNEq := physical_period_pullback hI h hσ (G := C.numeratorIntegrand σ) (g := ψ)
    ((heightMoment_neck_continuous h hσ 3).sub ((heightMoment_neck_continuous h hσ 4).const_mul qInfinity))
    (fun y hy => by
      change (C.normalizedHeight σ (C.coordinate σ y) ^ (3 : ℕ))⁻¹ -
          qInfinity * (C.normalizedHeight σ (C.coordinate σ y) ^ (4 : ℕ))⁻¹ = ψ y
      rw [h.chart_inverse σ hσ y hy]
      rfl) (numeratorIntegrable hI h hσ)
  have hNunit : ((∫ s in C.periodSet, C.numeratorIntegrand σ s) + C.forceMoment σ) / C.l σ =
      N + (∫ s in C.exterior, C.numeratorIntegrand σ s) / C.l σ + C.forceMoment σ / C.l σ := by
    rw [hNEq]
    change (C.l σ * N + (∫ s in C.exterior, C.numeratorIntegrand σ s) + C.forceMoment σ) / C.l σ = _
    field_simp [hl.ne']
  have hEext : E * |(∫ s in C.exterior, C.numeratorIntegrand σ s) / C.l σ| ≤ D * Real.exp (4 / 5) := by
    rw [abs_div, abs_of_pos hl]
    calc
      _ ≤ E * (D * Real.exp (4 / 5) * Real.exp (-μ * σ)) :=
        mul_le_mul_of_nonneg_left hOutside (Real.exp_nonneg _)
      _ = D * Real.exp (4 / 5) * (E * Real.exp (-μ * σ)) := by ring
      _ = _ := by rw [expWeight_cancel, mul_one]
  have hEforce : E * |C.forceMoment σ / C.l σ| ≤ D := by
    rw [abs_div, abs_of_pos hl]
    have hRate : -P.κI * σ ≤ -μ * σ :=
      mul_le_mul_of_nonneg_right (neg_le_neg P.integral_decay) hσ₀
    have hF := (h.forcing_moment_bound σ hσ).trans
      (mul_le_mul hD.2.2.1 (Real.exp_le_exp.mpr hRate) (Real.exp_nonneg _) hD.1)
    calc
      _ ≤ E * (D * Real.exp (-μ * σ)) := mul_le_mul_of_nonneg_left hF (Real.exp_nonneg _)
      _ = D * (E * Real.exp (-μ * σ)) := by ring
      _ = _ := by rw [expWeight_cancel, mul_one]
  constructor
  · rw [hNunit]
    have hAbsN : |N| ≤ |N - LN| + |LN| := by
      calc
        |N| = |(N - LN) + LN| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
    have hSum : |N + (∫ s in C.exterior, C.numeratorIntegrand σ s) / C.l σ + C.forceMoment σ / C.l σ| ≤
        |N - LN| + |LN| + |(∫ s in C.exterior, C.numeratorIntegrand σ s) / C.l σ| +
          |C.forceMoment σ / C.l σ| :=
      calc
        _ ≤ |N + (∫ s in C.exterior, C.numeratorIntegrand σ s) / C.l σ| +
            |C.forceMoment σ / C.l σ| := abs_add_le _ _
        _ ≤ (|N| + |(∫ s in C.exterior, C.numeratorIntegrand σ s) / C.l σ|) +
            |C.forceMoment σ / C.l σ| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add hAbsN le_rfl) le_rfl
    have hOut := mul_le_mul_of_nonneg_left hSum (Real.exp_nonneg (μ * σ))
    change E * _ ≤ j * weightedResponseGain k μ * η + (Q + L) * η ^ 2 +
      (R + Real.exp (4 / 5) + 1) * D
    linarith only [hOut, hNscaled, hLN, hEext, hEforce, mul_nonneg hLin (sq_nonneg η)]
  · have hInner := inner_denominator_le hI h hσ hAZ' hAZ
    have hInner' : I ≤ (∫ s in C.periodSet, C.heightMoment σ 4 s) / C.l σ :=
      (le_div_iff₀ hl).mpr (by rw [mul_comm I (C.l σ)]; exact hInner)
    have hEone : 1 ≤ E := Real.one_le_exp (mul_nonneg hμ.le hσ₀)
    have hDerr : |I - j - LD| ≤ Q * η ^ 2 + R * D :=
      (le_mul_of_one_le_left (abs_nonneg _) hEone).trans hDscaled
    have hC := mul_le_mul_of_nonneg_left hη₂ hQuad
    change j - (Q + L) * η - (R + Real.exp (4 / 5) + 1) * D ≤ _
    linarith only [hInner', hDerr, hLD, neg_abs_le (I - j - LD), neg_abs_le LD, hC,
      mul_nonneg (Real.exp_nonneg (4 / 5)) hD.1, hD.1]

private theorem raw_exterior_bound {μ σ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) (hσ : σ ∈ times)
    (hm : C.m σ ≤ C.c₀) :
    |∫ s in C.exterior, C.numeratorIntegrand σ s| / C.l σ ≤
      C.period * C.m σ ^ 3 / (C.l σ * C.c₀ ^ 3) := by
  have hmeas : MeasurableSet C.exterior := measurableSet_Icc.diff measurableSet_Icc
  have hsub : C.exterior ⊆ C.periodSet := sdiff_subset
  have hA : AEMeasurable (C.H σ) (volume.restrict C.exterior) :=
    (h.raw_height_measurable σ hσ).mono_measure (Measure.restrict_mono hsub le_rfl)
  exact (Prop02ExteriorNumerator.scaled_exterior_numerator_le two_lt_deltaZero hI.period_pos.le
    (h.mass_pos σ hσ) hm (h.scale_pos σ hσ) hmeas hsub hA (h.outside_height σ hσ)).2

private theorem forcingVariationConstant_ge_one {μ : ℝ} (P : Parameters μ) (hμ : 0 < μ) :
    1 ≤ forcingVariationConstant P := by
  have hϑ : 0 ≤ μ / γ₀ := div_nonneg hμ.le gammaZero_pos.le
  have ha : 0 ≤ a := by unfold a; linarith [two_lt_deltaZero]
  have hRate : μ < P.θ * γ₀ := (div_lt_iff₀ gammaZero_pos).mp P.theta_low
  have hκμ : 0 < P.κ - μ := sub_pos.mpr (hRate.trans P.forcing_decay)
  have hCost : 0 ≤ 3 * (deltaZero - 1) / 20 := by linarith [two_lt_deltaZero]
  have hAdd : 0 ≤ (Real.sqrt 2) ^ P.θ * (Real.exp (a * (μ / γ₀)) + Real.exp (a * P.θ)) /
      (P.κ - μ) := by positivity
  have hExp : 1 ≤ Real.exp (a * (μ / γ₀)) := Real.one_le_exp (mul_nonneg ha hϑ)
  have hLeft : 1 ≤ Real.exp (3 * (deltaZero - 1) / 20) := Real.one_le_exp hCost
  unfold forcingVariationConstant
  nlinarith only [hLeft, hExp, hAdd, mul_nonneg (sub_nonneg.mpr hLeft) (sub_nonneg.mpr hExp),
    mul_nonneg (Real.exp_nonneg (3 * (deltaZero - 1) / 20)) hAdd]

private theorem initial_period_errors {μ M : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times)
    (hμ : 0 < μ) (hμU : μ ≤ 1 / 100) (hM : 0 ≤ M)
    (hki : IntegrableOn (fun v => Real.exp (μ * v) * |k v|) (Ioi (0 : ℝ)))
    (hSmall : C.smallness μ < 2 * P.a₁)
    (hProfile : ∀ y : ℝ,
      (|momentIntegrand deltaZero two_lt_deltaZero 4 y| +
        |y * deriv (momentIntegrand deltaZero two_lt_deltaZero 4) y| ≤ M * (max 1 |y|) ^ (-1 - ν)) ∧
      (|responsePotential deltaZero two_lt_deltaZero y| +
        |y * deriv (responsePotential deltaZero two_lt_deltaZero) y| ≤ M * (max 1 |y|) ^ (-1 - ν))) :
    |((∫ s in C.periodSet, C.numeratorIntegrand 0 s) + C.forceMoment 0) / C.l 0| ≤
      dataPeriodConstant M P * C.smallness μ ∧
    j - dataPeriodConstant M P * C.smallness μ ≤ (∫ s in C.periodSet, C.heightMoment 0 4 s) / C.l 0 := by
  have hD := smallness_components hI h
  have hm := initial_mass_lt_off_neck hI h hSmall
  have hext := (raw_exterior_bound hI h h.zero_mem hm.le).trans hD.2.2.2.1
  have hExt : |∫ s in C.exterior, C.numeratorIntegrand 0 s| / C.l 0 ≤
      C.smallness μ * Real.exp (4 / 5) * Real.exp (-μ * 0) := by
    rw [mul_zero, Real.exp_zero, mul_one]
    exact hext.trans (le_mul_of_one_le_right hD.1 (Real.one_le_exp (by norm_num)))
  have hLh : 0 < C.Lh := (Real.exp_pos _).trans_le hI.core_lower
  have ha : 0 ≤ a := by unfold a; linarith [two_lt_deltaZero]
  have hY : innerRadius C 0 ≤ C.Lh := by
    unfold innerRadius
    apply mul_le_of_le_one_left hLh.le
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hCforcing := forcingVariationConstant_ge_one P hμ
  have hϑ : 0 ≤ μ / γ₀ := div_nonneg hμ.le gammaZero_pos.le
  have hTheta := theta_nonneg P hμ
  have hD₀ := nonnegative_initialSlopeDefect hI
  have hVar (y : ℝ) (hy : y ∈ Icc (-C.Lh) C.Lh) :
      |C.ratioDefect 0 y + Prop02Volterra.chartLinearResponse deltaZero two_lt_deltaZero (fun _ => 0) 0 y| ≤
        Real.exp (-μ * 0) * (profileVariationConstant μ * 0 ^ 2 * |y| ^ (μ / γ₀) +
          forcingVariationConstant P * (C.initialSlopeDefect μ + C.εW) * (Real.sqrt (1 + y ^ 2)) ^ P.θ) := by
    simp only [Prop02Volterra.chartLinearResponse_zero_time, add_zero, mul_zero, Real.exp_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, one_mul, zero_add]
    by_cases hy₀ : y = 0
    · subst y
      have hF0 : C.ratioDefect 0 0 = 0 := by simp [Chart.ratioDefect]
      rw [hF0, abs_zero]
      exact mul_nonneg (mul_nonneg (zero_le_one.trans hCforcing)
        (add_nonneg hD₀ hI.forcing_nonneg)) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    · have hRoot : |y| ≤ Real.sqrt (1 + y ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      have hRoot1 : 1 ≤ Real.sqrt (1 + y ^ 2) := by
        calc
          1 = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
      have hPow : |y| ^ (μ / γ₀) ≤ (Real.sqrt (1 + y ^ 2)) ^ P.θ :=
        (Real.rpow_le_rpow (abs_nonneg _) hRoot hϑ).trans
          (Real.rpow_le_rpow_of_exponent_le hRoot1 P.theta_low.le)
      have hBase : |C.ratioDefect 0 y| ≤ C.initialSlopeDefect μ * |y| ^ (μ / γ₀) := by
        simpa [Chart.ratioDefect, hy₀] using chart_initial_ratio_le hI h hμ hy hy₀
      calc
        _ ≤ _ := hBase
        _ ≤ C.initialSlopeDefect μ * (Real.sqrt (1 + y ^ 2)) ^ P.θ :=
          mul_le_mul_of_nonneg_left hPow hD₀
        _ ≤ (C.initialSlopeDefect μ + C.εW) * (Real.sqrt (1 + y ^ 2)) ^ P.θ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hI.forcing_nonneg)
            (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        _ ≤ _ := by
          have hCoeff := mul_le_mul_of_nonneg_right hCforcing (add_nonneg hD₀ hI.forcing_nonneg)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hCoeff
            (Real.rpow_nonneg (Real.sqrt_nonneg (1 + y ^ 2)) P.θ)
  have hE := period_errors_of_inner hI h h.zero_mem hμ hμU (le_refl (0 : ℝ)) (by positivity)
    hM (p' := fun _ => 0) continuous_const (fun r _ => by simp) hki (neg_le_neg hY) hY hI.initial_core
    hProfile hVar hExt
  simpa only [mul_zero, Real.exp_zero, one_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_mul, add_zero, zero_add, sub_zero] using hE

private theorem prefix_period_errors {μ η σ M : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) (hσ : σ ∈ times)
    (hμ : 0 < μ) (hμU : μ ≤ 1 / 100) (hη₀ : 0 ≤ η) (hη : η ≤ 3 * μ / 20) (hM : 0 ≤ M)
    (hεM : C.εM ≤ P.κ / 2) (hAw : C.endpointBudget P < 1) (hSmall : C.smallness μ < 2 * P.a₁)
    (hki : IntegrableOn (fun v => Real.exp (μ * v) * |k v|) (Ioi (0 : ℝ)))
    (hProfile : ∀ y : ℝ,
      (|momentIntegrand deltaZero two_lt_deltaZero 4 y| +
        |y * deriv (momentIntegrand deltaZero two_lt_deltaZero 4) y| ≤ M * (max 1 |y|) ^ (-1 - ν)) ∧
      (|responsePotential deltaZero two_lt_deltaZero y| +
        |y * deriv (responsePotential deltaZero two_lt_deltaZero) y| ≤ M * (max 1 |y|) ^ (-1 - ν)))
    (hp : ∀ r ∈ Icc 0 σ, |C.tension r| ≤ η * Real.exp (-μ * r)) :
    Real.exp (μ * σ) * |((∫ s in C.periodSet, C.numeratorIntegrand σ s) + C.forceMoment σ) / C.l σ| ≤
      j * weightedResponseGain k μ * η + profilePeriodConstant M μ * η ^ 2 +
        dataPeriodConstant M P * C.smallness μ ∧
    j - profilePeriodConstant M μ * η - dataPeriodConstant M P * C.smallness μ ≤
      (∫ s in C.periodSet, C.heightMoment σ 4 s) / C.l σ := by
  have hPre := h.time_prefix σ hσ
  have hm₀ := initial_mass_lt_off_neck hI h hSmall
  have hm := Prop02ExteriorNumerator.mass_le_initial_of_provisional_tension two_lt_deltaZero
    deltaZero_selected.1 hμ hμU hη (h.nonnegative_time hσ)
    (fun r hr => h.mass_pos r (hPre hr)) (h.mass_continuous.mono hPre)
    (fun r hr => log_mass_law h (interior_at_prefix hPre hr)) hp
  have hExt := (raw_exterior_bound hI h hσ (hm.trans hm₀.le)).trans
    ((massCubed_div_length_decay hI h hμ hμU hη₀ hη hεM hσ hp).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (smallness_components hI h).2.2.2.1
        (Real.exp_nonneg _)) (Real.exp_nonneg _)))
  obtain ⟨p', hp'C, hEq, A, Z, hA, hZ, hAZ, hVar⟩ := inner_chart_variation hI h hμ hη₀ hη hAw hσ hp
  exact period_errors_of_inner hI h hσ hμ hμU hη₀ hη hM hp'C
    (fun r hr => by rw [hEq hr]; exact hp r hr) hki hA hZ hAZ hProfile hVar hExt

private def Chart.periodNumerator (C : Chart) (σ : ℝ) : ℝ :=
  ((∫ s in C.periodSet, C.numeratorIntegrand σ s) + C.forceMoment σ) / C.l σ

private def Chart.periodDenominator (C : Chart) (σ : ℝ) : ℝ :=
  (∫ s in C.periodSet, C.heightMoment σ 4 s) / C.l σ

private theorem scaled_tension_period {μ : ℝ} {C : Chart} {P : Parameters μ} {times : Set ℝ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P times) {σ : ℝ} (hσ : σ ∈ times) :
    C.tension σ = C.periodNumerator σ / C.periodDenominator σ := by
  rw [exact_tension_period hI h hσ]
  unfold Chart.periodNumerator Chart.periodDenominator
  exact (div_div_div_cancel_right₀ (h.scale_pos σ hσ).ne' _ _).symm

private theorem limits_of_closed_tension {μ η : ℝ} {C : Chart} {P : Parameters μ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P (Ici (0 : ℝ)))
    (hμ : 0 < μ) (hη₀ : 0 ≤ η) (hη : η ≤ 3 * μ / 20) (hAw : C.endpointBudget P < 1)
    (hp : ∀ σ ≥ 0, |C.tension σ| ≤ η * Real.exp (-μ * σ)) : C.Limits P.κ := by
  have hχ : 0 < χ := (by norm_num : (0 : ℝ) < 1 / 4).trans chi_gt_quarter
  have hδ : 0 < deltaZero := by linarith [two_lt_deltaZero]
  have hκ := forcing_rate_pos P hμ
  have hInt (r : ℝ) (hr : 0 < r) : r ∈ interior (Ici (0 : ℝ)) := by
    rw [interior_Ici]
    exact hr
  have hAsym := Prop02Asymptotics.asymptotics_of_decay (δ := deltaZero) hχ hδ hμ hκ
    hI.modulation_nonneg h.mass_pos h.scale_pos h.mass_continuous h.scale_continuous h.centre_continuous
    h.tension_continuous h.M₀_continuous h.M₁_continuous
    (fun r hr => log_mass_law h (hInt r hr))
    (fun r hr => by simpa only [← gammaZero_eq] using log_scale_law h (hInt r hr))
    (fun r hr => by simpa only [neg_mul] using h.centre_law r (hInt r hr)) hp h.modulation_bound
  rcases hAsym with ⟨hm, hmLim, ⟨lengthScale, hLengthScale, hlLim⟩, sStar, _, hsLim⟩
  refine ⟨hm, sStar, lengthScale, hLengthScale, hmLim, hlLim, hsLim, ?_⟩
  have hGeom (σ : ℝ) (hσ : 0 ≤ σ) := inner_chart_variation hI h hμ hη₀ hη hAw hσ
    (fun r hr => hp r hr.1)
  choose p' hp'C hpEq A Z hA hZ hAZ hVar using hGeom
  let inner (σ : ℝ) : Set ℝ := if hσ : 0 ≤ σ then Icc (A σ hσ) (Z σ hσ) else ∅
  let B (σ : ℝ) : ℝ → ℝ := if hσ : 0 ≤ σ then
    Prop02Volterra.chartLinearResponse deltaZero two_lt_deltaZero (p' σ hσ) σ else fun _ => 0
  have hLh : 0 < C.Lh := (Real.exp_pos _).trans_le hI.core_lower
  have hExp (σ : ℝ) (hσ : 0 ≤ σ) : Icc (-(Real.exp (γ₀ * σ - (3 * a + 1)) * C.Lh))
      (Real.exp (γ₀ * σ - (3 * a + 1)) * C.Lh) ⊆ inner σ := by
    have hY : Real.exp (γ₀ * σ - (3 * a + 1)) * C.Lh = innerRadius C σ := by unfold innerRadius; ring_nf
    rw [hY]
    simpa [inner, hσ] using Icc_subset_Icc (hA σ hσ) (hZ σ hσ)
  have hBox (K : ℝ) (hK : 0 < K) : ∀ᶠ σ in atTop, Icc (-K) K ⊆ inner σ :=
    Prop02InverseLimit.eventually_box_subset_of_expansion gammaZero_pos hLh hExp hK
  have hInner (σ : ℝ) (hσ : 0 ≤ σ) : inner σ ⊆ C.domain σ := by
    simpa [inner, hσ] using hAZ σ hσ
  have hD (K : ℝ) (hK : 0 < K) : ∀ᶠ σ in atTop, Icc (-K) K ⊆ C.domain σ := by
    filter_upwards [hBox K hK, eventually_ge_atTop (0 : ℝ)] with σ hσbox hσ
    exact hσbox.trans (hInner σ hσ)
  have hRatioC (K : ℝ) (hK : 0 < K) : TendstoUniformlyOn C.S id atTop (Icc (-K) K) := by
    apply Prop02InverseLimit.chart_tendstoUniformlyOn_of_variation (D := inner)
      (F := C.ratioDefect) (B := B) (C₀ := profileVariationConstant μ * η ^ 2)
      (C₁ := forcingVariationConstant P * (C.initialSlopeDefect μ + C.εW))
      (C₂ := volterraConstant μ * η) hμ (div_nonneg hμ.le gammaZero_pos.le)
      (theta_nonneg P hμ) hBox h.chart_centre
    · intro σ hσ x _ hx
      simp [Chart.ratioDefect, hx]
    · intro σ hσ x hx _
      have hx' : x ∈ Icc (A σ hσ) (Z σ hσ) := by simpa [inner, hσ] using hx
      simpa [B, hσ] using hVar σ hσ x hx'
    · intro σ hσ x _ _
      have hResponse := response_point_bound (P := P) hμ hη₀ hσ (hp'C σ hσ)
        (fun r hr => by rw [hpEq σ hσ hr]; exact hp r hr.1) x
      have hResponse' : |Prop02Volterra.chartLinearResponse deltaZero two_lt_deltaZero (p' σ hσ) σ x| ≤
          Real.exp (-μ * σ) * (volterraConstant μ * η * |x| ^ (μ / γ₀)) := hResponse.trans_eq (by ring)
      simpa [B, hσ] using hResponse'
    · exact hK
  intro K hK
  refine Prop02InverseLimit.tendstoUniformlyOn_normalized_height two_lt_deltaZero P.a₁_pos hD
    (fun _ _ => convex_Icc _ _) ?_ ?_ hRatioC (fun σ hσ x hx => h.chart_inverse σ hσ x hx) hK
  · intro σ hσ y hy
    exact (h.chart_spatial_derivative σ hσ y hy).continuousAt.continuousWithinAt
  · intro σ hσ y hy
    rw [(h.chart_spatial_derivative σ hσ y (interior_subset hy)).deriv]
    exact (h.chart_slope σ hσ y (interior_subset hy)).1

/-- Proposition 4.2 for any fixed exponent supplied by Lemma 4.1. The first
threshold uses only the selected profile and that exponent. The data threshold
may also use the fixed slopes and forcing exponents. -/
theorem result (μ : ℝ) (hμ : 0 < μ) (hμU : μ ≤ 1 / 100)
    (hGain : weightedResponseGain k μ < 1)
    (hki : IntegrableOn (fun v => Real.exp (μ * v) * |k v|) (Ioi (0 : ℝ))) :
    ∃ η ∈ Ioc (0 : ℝ) (3 * μ / 20), ∀ P : Parameters μ, ∃ dStar > 0,
      ∀ (C : Chart) (times : Set ℝ), InitialHypotheses (μ := μ) C → ChartHypotheses C P times →
        C.εM ≤ P.κ / 2 → C.endpointBudget P < 1 → C.smallness μ < dStar →
        (∀ σ ∈ times, |C.tension σ| ≤ ((1 + weightedResponseGain k μ) / 2) * η * Real.exp (-μ * σ)) ∧
        (times = Ici (0 : ℝ) → C.Limits P.κ) := by
  obtain ⟨M, hM, hProfile⟩ := Prop02PeriodTruncation.period_profile_envelope deltaZero two_lt_deltaZero
  let gain := weightedResponseGain k μ
  let C₀ := profilePeriodConstant M μ
  have hj : 0 < j := (Prop02PeriodTruncation.period_profile_unperturbed_moments
    two_lt_deltaZero deltaZero_selected).2
  have hGain₀ : 0 ≤ gain := setIntegral_nonneg measurableSet_Ioi
    (fun v _ => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
  have hC₀ : 0 ≤ C₀ := by
    have hϑν : μ / γ₀ < ν := by
      have hRate := mu_lt_nu_gamma hμU
      exact (div_lt_iff₀ gammaZero_pos).mpr (by simpa only [mul_comm] using hRate)
    have hϑ₂ : μ / γ₀ < 2 := by
      have hν₂ : ν < 2 := by
        unfold ν
        apply (sub_lt_iff_lt_add).mpr
        apply (div_lt_iff₀ (by linarith [two_lt_deltaZero] : 0 < deltaZero)).mpr
        linarith [two_lt_deltaZero]
      exact hϑν.trans hν₂
    have hδ₁ : 0 ≤ deltaZero - 1 := by linarith [two_lt_deltaZero]
    have hδ₀ : 0 ≤ deltaZero := by linarith [two_lt_deltaZero]
    have hCb : 0 ≤ volterraConstant μ := mul_nonneg (mul_nonneg (by norm_num) hδ₁)
      (div_nonneg (add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hϑ₂.le))
        (inv_nonneg.mpr (div_nonneg hμ.le gammaZero_pos.le))) gammaZero_pos.le)
    have hCvar : 0 ≤ profileVariationConstant μ := mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (mul_nonneg (mul_nonneg hδ₀ hCb) (Real.exp_nonneg _)) hμ.le)
    have hTail : 0 ≤ 2 + 2 / (ν - μ / γ₀) :=
      add_nonneg (by norm_num) (div_nonneg (by norm_num) (sub_nonneg.mpr hϑν.le))
    exact add_nonneg (mul_nonneg (mul_nonneg hM.le hCvar) hTail)
      (mul_nonneg (mul_nonneg hM.le hCb) hTail)
  obtain ⟨η, hη, hThreshold⟩ := Prop02Bootstrap.exists_tension_bootstrap_parameters hμ hj hGain₀ hGain hC₀
  refine ⟨η, hη, fun P => ?_⟩
  let Cdata := dataPeriodConstant M P
  have hCdata : 0 ≤ Cdata := by
    obtain ⟨hEdge, hNeck, hResponse, _, hForce, _⟩ := positive_period_coefficients P hμ hM.le
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (add_nonneg hEdge hNeck) (Real.exp_nonneg _))
      (mul_nonneg hResponse (Real.exp_nonneg _))) hForce) (Real.exp_nonneg _)) zero_le_one
  obtain ⟨d, hd, hImprove⟩ := hThreshold Cdata hCdata
  let dStar := min d (2 * P.a₁)
  have hdStar : 0 < dStar := lt_min hd (mul_pos two_pos P.a₁_pos)
  refine ⟨dStar, hdStar, fun C times hI h hεM hAw hSmall => ?_⟩
  have hD := smallness_components hI h
  have hltD : C.smallness μ < d := hSmall.trans_le (min_le_left _ _)
  have hltM : C.smallness μ < 2 * P.a₁ := hSmall.trans_le (min_le_right _ _)
  obtain ⟨hLower, hQuot, hInitLower, hInitQuot⟩ := hImprove (C.smallness μ) ⟨hD.1, hltD⟩
  obtain ⟨hInitNum, hInitDen⟩ := initial_period_errors hI h hμ hμU hM.le hki hltM hProfile
  have hP := Prop02Closure.tension_bootstrap_of_period_ratio_on_prefix h.zero_mem h.nonnegative_time
    h.time_prefix h.tension_continuous hη.1 hGain hInitLower hLower hInitQuot hQuot
    (fun t ht => scaled_tension_period hI h ht) hInitNum hInitDen
    (fun t ht hPrior => prefix_period_errors hI h ht hμ hμU hη.1.le hη.2 hM.le hεM hAw hltM hki hProfile hPrior)
  refine ⟨hP, fun htimes => ?_⟩
  subst times
  have hEtaΘ : (1 + gain) / 2 * η ≤ η := by
    apply mul_le_of_le_one_left hη.1.le
    linarith only [hGain]
  exact limits_of_closed_tension hI h hμ hη.1.le hη.2 hAw
    (fun r hr => (hP r hr).trans (mul_le_mul_of_nonneg_right hEtaΘ (Real.exp_nonneg _)))

end DropFormation.Manuscript.S04.Prop02
