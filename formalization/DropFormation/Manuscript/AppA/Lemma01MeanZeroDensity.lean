import DropFormation.Definitions.Geometry
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Smooth mean-zero approximation in Appendix A.1. A fixed normalized bump
corrects the integral of each compactly supported smooth approximant.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma01MeanZeroDensity

noncomputable section

private def innerBallBump (c : Cartesian) {r : ℝ} (hr : 0 < r) : ContDiffBump c where
  rIn := r / 4
  rOut := r / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- A bump of integral one, supported inside the open ball of radius $r$. -/
def normalizedBallBump (c : Cartesian) {r : ℝ} (hr : 0 < r) : Cartesian → ℝ :=
  (innerBallBump c hr).normed volume

theorem normalizedBallBump_spec (c : Cartesian) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (normalizedBallBump c hr) ∧
      HasCompactSupport (normalizedBallBump c hr) ∧
      tsupport (normalizedBallBump c hr) ⊆ ball c r ∧
      (∀ x, 0 ≤ normalizedBallBump c hr x) ∧
      (∫ x, normalizedBallBump c hr x) = 1 := by
  let b := innerBallBump c hr
  refine ⟨b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.nonneg_normed, b.integral_normed⟩
  change tsupport (b.normed volume) ⊆ ball c r
  rw [b.tsupport_normed_eq]
  intro x hx
  exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (half_lt_self hr))

/-- The fixed nonnegative bump in the normalized unit ball in Appendix A.1. -/
def unitBallBump : Cartesian → ℝ :=
  normalizedBallBump 0 (r := 1) zero_lt_one

theorem unitBallBump_spec :
    ContDiff ℝ ∞ unitBallBump ∧ HasCompactSupport unitBallBump ∧
      tsupport unitBallBump ⊆ ball (0 : Cartesian) 1 ∧
      (∀ x, 0 ≤ unitBallBump x) ∧ (∫ x, unitBallBump x) = 1 :=
  normalizedBallBump_spec 0 zero_lt_one

/-- The absolute integral on a finite measure space is bounded by the $L^2$
norm and the square root of the total measure. -/
theorem abs_integral_le_sqrt_measure_mul_lpNorm
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    |∫ x, f x ∂μ| ≤ Real.sqrt (μ.real univ) * lpNorm f 2 μ := by
  have hf₂ : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  have h₁ : MemLp (fun _ : X ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have hCS : (∫ x, ‖f x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (μ.real univ) := by
    simpa only [norm_one, mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul,
      ← Real.sqrt_eq_rpow] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf₂ h₁
  have hNorm : lpNorm f 2 μ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two, one_div]
  rw [hNorm, mul_comm]
  exact (abs_integral_le_integral_abs (f := f)).trans hCS

/-- The integral as a bounded linear functional on a finite-measure
$L^2$ space. -/
def l2IntegralCLM {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : Lp ℝ 2 μ →L[ℝ] ℝ := by
  let A : Lp ℝ 2 μ →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, f x ∂μ
      map_add' := fun f g ↦ by
        calc
          _ = ∫ x, f x + g x ∂μ := integral_congr_ae (Lp.coeFn_add f g)
          _ = _ := integral_add ((Lp.memLp f).integrable (by norm_num))
            ((Lp.memLp g).integrable (by norm_num))
      map_smul' := fun c f ↦ by
        calc
          _ = ∫ x, c * f x ∂μ := integral_congr_ae (Lp.coeFn_smul c f)
          _ = _ := integral_const_mul c (⇑f) }
  refine A.mkContinuous (Real.sqrt (μ.real univ)) fun f ↦ ?_
  change |∫ x, f x ∂μ| ≤ Real.sqrt (μ.real univ) * ‖f‖
  rw [Lp.norm_def, toReal_eLpNorm (Lp.memLp f).aestronglyMeasurable]
  exact abs_integral_le_sqrt_measure_mul_lpNorm (Lp.memLp f)

@[simp] theorem l2IntegralCLM_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    l2IntegralCLM μ f = ∫ x, f x ∂μ := rfl

/-- Subtract the integral of the approximant times the normalized bump. -/
def correctMean {X : Type*} [MeasurableSpace X] (μ : Measure X) (b g : X → ℝ) : X → ℝ :=
  g - (∫ x, g x ∂μ) • b

theorem correctMean_integral_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {b g : X → ℝ}
    (hg : Integrable g μ) (hb : Integrable b μ) (hb₁ : (∫ x, b x ∂μ) = 1) :
    (∫ x, correctMean μ b g x ∂μ) = 0 := by
  change (∫ x, g x - (∫ y, g y ∂μ) * b x ∂μ) = 0
  rw [integral_sub hg (hb.const_mul _), integral_const_mul, hb₁, mul_one, sub_self]

theorem correctMean_smooth_compact
    {μ : Measure Cartesian} {Ω : Set Cartesian} {b g : Cartesian → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω)
    (hb : ContDiff ℝ ∞ b) (hbK : HasCompactSupport b) (hbΩ : tsupport b ⊆ Ω) :
    ContDiff ℝ ∞ (correctMean μ b g) ∧ HasCompactSupport (correctMean μ b g) ∧
      tsupport (correctMean μ b g) ⊆ Ω := by
  have hbSmooth : ContDiff ℝ ∞ ((∫ x, g x ∂μ) • b) := by
    change ContDiff ℝ ∞ (fun x ↦ (∫ y, g y ∂μ) • b x)
    exact hb.const_smul _
  refine ⟨hg.sub hbSmooth, hgK.sub hbK.smul_left, ?_⟩
  exact (tsupport_sub g ((∫ x, g x ∂μ) • b)).trans
    (union_subset hgΩ ((tsupport_smul_subset_right (fun _ : Cartesian ↦ ∫ x, g x ∂μ) b).trans hbΩ))

theorem lpNorm_sub_correctMean_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f b g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf₀ : (∫ x, f x ∂μ) = 0) :
    lpNorm (f - correctMean μ b g) 2 μ ≤
      (1 + Real.sqrt (μ.real univ) * lpNorm b 2 μ) * lpNorm (f - g) 2 μ := by
  let m := ∫ x, g x ∂μ
  have hm : |m| ≤ Real.sqrt (μ.real univ) * lpNorm (f - g) 2 μ := by
    have h := abs_integral_le_sqrt_measure_mul_lpNorm (hf.sub hg)
    change |∫ x, f x - g x ∂μ| ≤ _ at h
    rw [integral_sub (hf.integrable (by norm_num)) (hg.integrable (by norm_num)),
      hf₀, zero_sub, abs_neg] at h
    exact h
  have hEq : f - correctMean μ b g = (f - g) + m • b := by
    ext x
    simp only [correctMean, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m]
    ring
  rw [hEq]
  calc
    _ ≤ lpNorm (f - g) 2 μ + lpNorm (m • b) 2 μ :=
      lpNorm_add_le (hf.sub hg) (by norm_num)
    _ = lpNorm (f - g) 2 μ + |m| * lpNorm b 2 μ := by
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]
    _ ≤ lpNorm (f - g) 2 μ +
        (Real.sqrt (μ.real univ) * lpNorm (f - g) 2 μ) * lpNorm b 2 μ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hm lpNorm_nonneg)
    _ = _ := by ring

theorem tendsto_lpNorm_sub_correctMean
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {l : Filter ι} {f b : X → ℝ} {g : ι → X → ℝ}
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hf₀ : (∫ x, f x ∂μ) = 0)
    (hConv : Tendsto (fun i ↦ lpNorm (f - g i) 2 μ) l (𝓝 0)) :
    Tendsto (fun i ↦ lpNorm (f - correctMean μ b (g i)) 2 μ) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ lpNorm_nonneg) (fun i ↦ lpNorm_sub_correctMean_le (b := b) hf (hg i) hf₀)
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := 1 + Real.sqrt (μ.real univ) * lpNorm b 2 μ)).mul hConv

/-- A smooth cutoff between a compact set and its open neighborhood. -/
theorem exists_smooth_source_cutoff {K Ω : Set Cartesian}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ χ : Cartesian → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ EqOn χ 1 K := by
  rcases K.eq_empty_or_nonempty with hEmpty | hNe
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_, ?_⟩
    · simp
    · intro x
      exact ⟨le_rfl, zero_le_one⟩
    · simp [hEmpty]
  obtain ⟨V, hV, hVClosed, hKV, hVΩ⟩ := exists_compact_closed_between hK hΩ hKΩ
  obtain ⟨f, hfS, hf, hfRange⟩ :=
    IsOpen.exists_contDiff_support_eq (n := ⊤) (s := interior V) isOpen_interior
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hNe hf.continuous.continuousOn
  have hfa₀ : 0 ≤ f a := (hfRange (mem_range_self a)).1
  have hfaNe : f a ≠ 0 := by
    change a ∈ Function.support f
    rw [hfS]
    exact hKV ha
  have haPos : 0 < f a := lt_of_le_of_ne hfa₀ hfaNe.symm
  let β : ContDiffBump (0 : ℝ) :=
    ⟨f a / 2, f a, half_pos haPos, half_lt_self haPos⟩
  let χ := fun x : Cartesian ↦ 1 - β (f x)
  have hχV : tsupport χ ⊆ V := by
    refine closure_minimal ?_ hVClosed
    intro x hx
    by_contra hxV
    have hxF : x ∉ Function.support f := by
      rw [hfS]
      exact fun hx' ↦ hxV (interior_subset hx')
    have hf0 : f x = 0 := notMem_support.mp hxF
    have hβ0 : β (0 : ℝ) = 1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
    exact hx (by simp [χ, hf0, hβ0])
  refine ⟨χ, contDiff_const.sub (β.contDiff.comp hf),
    hV.of_isClosed_subset isClosed_closure hχV, hχV.trans hVΩ, ?_, ?_⟩
  · intro x
    exact ⟨sub_nonneg.mpr β.le_one, sub_le_self _ β.nonneg⟩
  · intro x hx
    have Hmin : f a ≤ f x := hmin hx
    have hZero : β (f x) = 0 := β.zero_of_le_dist (by
      change f a ≤ dist (f x) 0
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (haPos.le.trans Hmin)]
      exact Hmin)
    simp [χ, hZero]

/-- Compactly supported smooth functions are dense for the restricted
Lebesgue measure of a finite-volume open set. The support stays inside
the open set. -/
theorem exists_smooth_source_lpNorm_sub_lt {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hΩfin : (volume : Measure Cartesian) Ω ≠ ⊤)
    {f : Cartesian → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Cartesian → ℝ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ Ω ∧
      lpNorm (f - q) 2 (volume.restrict Ω) < ε := by
  let μ : Measure Cartesian := volume.restrict Ω
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ univ = volume Ω by simp [μ]]
    exact lt_top_iff_ne_top.mpr hΩfin⟩
  obtain ⟨g, hgK, hg, hgErr⟩ :=
    hf.exist_eLpNorm_sub_le (μ := μ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (half_pos hε)
  have hg₂ : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgK
  have hErr : lpNorm (f - g) 2 μ ≤ ε / 2 := by
    rw [← toReal_eLpNorm (hf.sub hg₂).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgErr).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  obtain ⟨M₀, hM₀⟩ := hg.continuous.norm.bddAbove_range_of_hasCompactSupport hgK.norm
  let M := max M₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hgM (x : Cartesian) : ‖g x‖ ≤ M := (hM₀ (mem_range_self x)).trans (le_max_left _ _)
  let η := ε / (4 * M)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨K, hKΩ, hK, hSmall⟩ :=
    hΩ.measurableSet.exists_isCompact_sdiff_lt (μ := volume) hΩfin
      (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hη)))
  obtain ⟨χ, hχ, hχK, hχΩ, hχRange, hχOne⟩ := exists_smooth_source_cutoff hK hΩ hKΩ
  let q := χ * g
  have hq : ContDiff ℝ ∞ q := hχ.mul hg
  have hqK : HasCompactSupport q := hχK.mul_right
  have hqΩ : tsupport q ⊆ Ω :=
    (show tsupport q ⊆ tsupport χ from tsupport_mul_subset_left).trans hχΩ
  have hq₂ : MemLp q 2 μ := hq.continuous.memLp_of_hasCompactSupport hqK
  let S := Ω \ K
  have hS : MeasurableSet S := hΩ.measurableSet.diff hK.measurableSet
  let v := S.indicator (fun _ : Cartesian ↦ M)
  have hv₂ : MemLp v 2 μ := (memLp_const (p := 2) (μ := μ) M).indicator hS
  have hAe : ∀ᵐ x ∂μ, ‖(g - q) x‖ ≤ v x := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    by_cases hxK : x ∈ K
    · have hχx : χ x = 1 := hχOne hxK
      have hxS : x ∉ S := fun hm ↦ hm.2 hxK
      simp [q, v, hxS, hχx]
    · have hxS : x ∈ S := ⟨hx, hxK⟩
      have hForm : (g - q) x = (1 - χ x) * g x := by
        simp only [q, Pi.sub_apply, Pi.mul_apply]
        ring
      rw [hForm, show v x = M from indicator_of_mem hxS _, norm_mul,
        Real.norm_of_nonneg (sub_nonneg.mpr (hχRange x).2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχRange x).1)).trans (hgM x)
  have hNorm : lpNorm (g - q) 2 μ ≤ lpNorm v 2 μ := by
    rw [← toReal_eLpNorm (hg₂.sub hq₂).aestronglyMeasurable,
      ← toReal_eLpNorm hv₂.aestronglyMeasurable]
    exact ENNReal.toReal_mono hv₂.eLpNorm_ne_top (eLpNorm_mono_ae_real hAe)
  have hVNorm : lpNorm v 2 μ = M * Real.sqrt ((μ S).toReal) := by
    rw [← toReal_eLpNorm hv₂.aestronglyMeasurable, show v = S.indicator (fun _ ↦ M) from rfl,
      eLpNorm_indicator_const hS (by norm_num) (by norm_num), ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
    simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg hM.le]
  have hVol : (μ S).toReal ≤ η ^ 2 := by
    rw [show μ S = volume S by
      change (volume.restrict Ω) S = _
      rw [Measure.restrict_apply hS, inter_eq_left.mpr (sdiff_subset : S ⊆ Ω)]]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSmall.le).trans_eq
      (ENNReal.toReal_ofReal (sq_nonneg _))
  have hCutoff : lpNorm (g - q) 2 μ ≤ ε / 4 := by
    calc
      _ ≤ lpNorm v 2 μ := hNorm
      _ = M * Real.sqrt ((μ S).toReal) := hVNorm
      _ ≤ M * η := mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hVol).trans_eq (Real.sqrt_sq hη.le)) hM.le
      _ = ε / 4 := by dsimp [η]; field_simp [hM.ne']
  have hSum : (f - q) = (f - g) + (g - q) := by abel
  refine ⟨q, hq, hqK, hqΩ, ?_⟩
  change lpNorm (f - q) 2 μ < ε
  rw [hSum]
  exact (lpNorm_add_le (hf.sub hg₂) (by norm_num)).trans_lt
    ((add_le_add hErr hCutoff).trans_lt (by linarith))

/-- The mean-zero version of smooth source density on an open bounded set. -/
theorem exists_smooth_meanZero_source_lpNorm_sub_lt {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {f : Cartesian → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hf₀ : (∫ x in Ω, f x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Cartesian → ℝ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ Ω ∧
      (∫ x in Ω, q x) = 0 ∧ lpNorm (f - q) 2 (volume.restrict Ω) < ε := by
  rcases Ω.eq_empty_or_nonempty with hEmpty | hNe
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_, ?_⟩
    · simp
    · simp
    · simpa [hEmpty] using hε
  let μ : Measure Cartesian := volume.restrict Ω
  have hVol : (volume : Measure Cartesian) Ω < ⊤ := hΩb.measure_lt_top
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hVol⟩
  obtain ⟨c, hc⟩ := hNe
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hΩ c hc
  let b := normalizedBallBump c hr
  obtain ⟨hb, hbK, hbBall, _, hbWhole⟩ := normalizedBallBump_spec c hr
  have hbΩ : tsupport b ⊆ Ω := hbBall.trans hBall
  have hb₁ : (∫ x, b x ∂μ) = 1 := by
    change (∫ x in Ω, b x) = 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hbΩ hx')))]
    exact hbWhole
  have hb₂ : MemLp b 2 μ := hb.continuous.memLp_of_hasCompactSupport hbK
  let C := 1 + Real.sqrt (μ.real univ) * lpNorm b 2 μ
  have hC : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)
  obtain ⟨g, hg, hgK, hgΩ, hgErr⟩ :=
    exists_smooth_source_lpNorm_sub_lt hΩ hVol.ne hf (div_pos hε hC)
  have hg₂ : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgK
  obtain ⟨hq, hqK, hqΩ⟩ := correctMean_smooth_compact (μ := μ) hg hgK hgΩ hb hbK hbΩ
  refine ⟨correctMean μ b g, hq, hqK, hqΩ, ?_, ?_⟩
  · exact correctMean_integral_zero (hg₂.integrable (by norm_num))
      (hb₂.integrable (by norm_num)) hb₁
  · change lpNorm (f - correctMean μ b g) 2 μ < ε
    calc
      _ ≤ C * lpNorm (f - g) 2 μ := lpNorm_sub_correctMean_le hf hg₂ hf₀
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hgErr hC
      _ = ε := by field_simp [hC.ne']

end

end DropFormation.Manuscript.AppA.Lemma01MeanZeroDensity
