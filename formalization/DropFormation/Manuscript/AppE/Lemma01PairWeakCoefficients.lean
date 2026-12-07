import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Weak limits of the time coefficients in Lemma E.1

On the finite history interval the coefficients are uniformly bounded.
Sequential Banach–Alaoglu, applied to the dual of real `L²`, allows simultaneous
extraction against the square-integrable time tests. Indicator tests preserve
the reaction inequality and the range of the tension ratio.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairWeakCoefficients

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section

private theorem exists_weaklyConvergentSubseq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {f : ℕ → E} {B : ℝ} (hB : ∀ n, ‖f n‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : E,
      ∀ v : E, Tendsto (fun n => ⟪f (φ n), v⟫_ℝ) atTop (𝓝 ⟪g, v⟫_ℝ) := by
  let F (n : ℕ) := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (f n))
  have hF (n : ℕ) : F n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) B := by
    change InnerProductSpace.toDual ℝ E (f n) ∈ Metric.closedBall (0 : StrongDual ℝ E) B
    rw [Metric.mem_closedBall, dist_zero_right, (InnerProductSpace.toDual ℝ E).norm_map]
    exact hB n
  obtain ⟨G, _, φ, hφ, hG⟩ := WeakDual.isSeqCompact_closedBall ℝ E (0 : StrongDual ℝ E) B hF
  refine ⟨φ, hφ, (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual G), fun v => ?_⟩
  have hEval := ((WeakDual.eval_continuous v).continuousAt (x := G)).tendsto.comp hG
  rw [InnerProductSpace.toDual_symm_apply]
  change Tendsto (fun n => ⟪f (φ n), v⟫_ℝ) atTop (𝓝 (G v))
  simpa only [Function.comp_def, F, StrongDual.toWeakDual_apply,
    InnerProductSpace.toDual_apply_apply] using hEval

/-- A coefficient constrained to a bounded interval has a subsequence converging on all `L²` tests,
with the same almost-everywhere interval constraint. -/
theorem exists_weakCoefficientLimit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [IsSeparable μ] {f : ℕ → X → ℝ} {a b : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hBounds : ∀ n, ∀ᵐ t ∂μ, f n t ∈ Icc a b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Lp ℝ 2 μ,
      (∀ᵐ t ∂μ, g t ∈ Icc a b) ∧ ∀ v : Lp ℝ 2 μ,
        Tendsto (fun n => ∫ t, f (φ n) t * v t ∂μ) atTop (𝓝 (∫ t, g t * v t ∂μ)) := by
  let B := max |a| |b|
  have hBound (n : ℕ) : ∀ᵐ t ∂μ, ‖f n t‖ ≤ B := (hBounds n).mono fun t ht => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans
      ((neg_abs_le a).trans ht.1), ht.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  have hLp (n : ℕ) : MemLp (f n) 2 μ := MemLp.of_bound (hf n) B (hBound n)
  let F (n : ℕ) := (hLp n).toLp (f n)
  have hFbound (n : ℕ) : ‖F n‖ ≤ (μ univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal B).toReal := by
    dsimp only [F]
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (measure_ne_top _ _)) ENNReal.ofReal_ne_top) (eLpNorm_le_of_ae_bound (hBound n))
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨φ, hφ, g, hg⟩ := exists_weaklyConvergentSubseq hFbound
  have hWeak (v : Lp ℝ 2 μ) :
      Tendsto (fun n => ∫ t, f (φ n) t * v t ∂μ) atTop (𝓝 (∫ t, g t * v t ∂μ)) := by
    have hEq (n : ℕ) : ⟪F (φ n), v⟫_ℝ = ∫ t, f (φ n) t * v t ∂μ := by
      rw [L2.inner_def]
      exact integral_congr_ae (((hLp (φ n)).coeFn_toLp).mono fun _ ht => by
        dsimp only [F]
        rw [ht, Real.inner_apply])
    have hEq' : ⟪g, v⟫_ℝ = ∫ t, g t * v t ∂μ := by simp only [L2.inner_def, Real.inner_apply]
    simpa only [hEq, hEq'] using hg v
  refine ⟨φ, hφ, g, ?_, hWeak⟩
  have hgInt : Integrable (g : X → ℝ) μ := (Lp.memLp g).integrable (by norm_num)
  have hfInt (n : ℕ) : Integrable (f n) μ := (hLp n).integrable (by norm_num)
  have hSet (s : Set X) (hs : MeasurableSet s) :
      Tendsto (fun n => ∫ t in s, f (φ n) t ∂μ) atTop (𝓝 (∫ t in s, g t ∂μ)) := by
    have hEq (q : Lp ℝ 2 μ) : ⟪q, indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)⟫_ℝ =
        ∫ t in s, q t ∂μ := by
      rw [real_inner_comm, L2.inner_indicatorConstLp_one (𝕜 := ℝ)]
    have hEq' (n : ℕ) : (∫ t in s, F (φ n) t ∂μ) = ∫ t in s, f (φ n) t ∂μ :=
      integral_congr_ae (ae_restrict_of_ae ((hLp (φ n)).coeFn_toLp))
    simpa only [hEq, hEq'] using hg (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ))
  have hLo : (fun _ => a) ≤ᵐ[μ] g := by
    apply ae_le_of_forall_setIntegral_le (integrable_const _) hgInt
    intro s hs _
    apply ge_of_tendsto' (hSet s hs)
    intro n
    exact integral_mono_ae (integrable_const _) (hfInt _).integrableOn
      (ae_restrict_of_ae ((hBounds (φ n)).mono fun _ ht => ht.1))
  have hHi : (g : X → ℝ) ≤ᵐ[μ] (fun _ => b) := by
    apply ae_le_of_forall_setIntegral_le hgInt (integrable_const _)
    intro s hs _
    apply le_of_tendsto' (hSet s hs)
    intro n
    exact integral_mono_ae (hfInt _).integrableOn (integrable_const _)
      (ae_restrict_of_ae ((hBounds (φ n)).mono fun _ ht => ht.2))
  exact hLo.and hHi

/-- The reaction and tension ratio have a common subsequence on the finite history. -/
theorem exists_weakPairCoefficientLimits {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [IsSeparable μ] {c θ : ℕ → X → ℝ} {C : ℝ}
    (hc : ∀ n, AEStronglyMeasurable (c n) μ) (hθ : ∀ n, AEStronglyMeasurable (θ n) μ)
    (hcBounds : ∀ n, ∀ᵐ t ∂μ, c n t ∈ Icc (-C) (-1))
    (hθBounds : ∀ n, ∀ᵐ t ∂μ, θ n t ∈ Icc (0 : ℝ) (3 / 2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C₀ Θ : Lp ℝ 2 μ,
      (∀ᵐ t ∂μ, C₀ t ∈ Icc (-C) (-1)) ∧ (∀ᵐ t ∂μ, Θ t ∈ Icc (0 : ℝ) (3 / 2)) ∧
      ∀ v : Lp ℝ 2 μ,
        Tendsto (fun n => ∫ t, c (φ n) t * v t ∂μ) atTop (𝓝 (∫ t, C₀ t * v t ∂μ)) ∧
        Tendsto (fun n => ∫ t, θ (φ n) t * v t ∂μ) atTop (𝓝 (∫ t, Θ t * v t ∂μ)) := by
  obtain ⟨φ, hφ, C₀, hC₀, hC⟩ := exists_weakCoefficientLimit hc hcBounds
  obtain ⟨ψ, hψ, Θ, hΘ, hT⟩ := exists_weakCoefficientLimit
    (fun n => hθ (φ n)) (fun n => hθBounds (φ n))
  exact ⟨φ ∘ ψ, hφ.comp hψ, C₀, Θ, hC₀, hΘ, fun v =>
    ⟨(hC v).comp hψ.tendsto_atTop, hT v⟩⟩

/-- Uniformly bounded weak coefficients can be paired against strongly converging tests. -/
theorem tendsto_inner_of_weak_strong {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℕ → E} {F G : E} {B : ℝ} (hB : ∀ n, ‖f n‖ ≤ B)
    (hWeak : Tendsto (fun n => ⟪f n, G⟫_ℝ) atTop (𝓝 ⟪F, G⟫_ℝ))
    (hStrong : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun n => ⟪f n, g n⟫_ℝ) atTop (𝓝 ⟪F, G⟫_ℝ) := by
  have hDiff : Tendsto (fun n => ⟪f n, g n - G⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hz : Tendsto (fun n => B * ‖g n - G‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using (hStrong.sub_const G).norm.const_mul B
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))) hz
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using hDiff.add hWeak

/-- Uniform convergence on the finite history interval implies strong convergence for its `L²` tests. -/
theorem tendsto_L2_of_eventually_ae_uniform_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : ℕ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᵐ x ∂μ, |f n x - g x| ≤ ε) :
    Tendsto f atTop (𝓝 g) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := μ univ ^ ((2 : ℝ≥0∞).toReal)⁻¹
  let C := M.toReal
  let η := ε / (C + 1)
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hC' : 0 < C + 1 := by positivity
  have hη : 0 < η := div_pos hε hC'
  have hM : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  filter_upwards [h η hη] with n hn
  rw [dist_eq_norm, Lp.norm_def]
  have hb : ∀ᵐ x ∂μ, ‖(f n - g) x‖ ≤ η := by
    filter_upwards [Lp.coeFn_sub (f n) g, hn] with x hx hnx
    simpa only [hx, Pi.sub_apply, Real.norm_eq_abs] using hnx
  have hNorm : (eLpNorm (f n - g : Lp ℝ 2 μ) 2 μ).toReal ≤ C * η := by
    have hbound := (ENNReal.toReal_mono (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top)
      (eLpNorm_le_of_ae_bound hb))
    simpa only [M, C, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le] using hbound
  exact hNorm.trans_lt (by
    calc
      _ < (C + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη
      _ = ε := mul_div_cancel₀ _ hC'.ne')

/-- Uniformly bounded coefficient sequences that converge on `L²` tests converge weakly-
star on the finite history interval. Bounded truncations of an integrable test are `L²`. -/
theorem tendsto_weakStar_of_tendsto_L2Tests {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ℕ → X → ℝ} {F g : X → ℝ} {B : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hF : AEStronglyMeasurable F μ)
    (hfB : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ B) (hFB : ∀ᵐ x ∂μ, ‖F x‖ ≤ B)
    (hg : Integrable g μ) (hgmeas : Measurable g)
    (hWeak : ∀ v : Lp ℝ 2 μ,
      Tendsto (fun n => ∫ x, f n x * v x ∂μ) atTop (𝓝 (∫ x, F x * v x ∂μ))) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, F x * g x ∂μ)) := by
  let cut (m : ℕ) (x : X) := if |g x| ≤ m then g x else 0
  have hCutMeas (m : ℕ) : Measurable (cut m) :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hgmeas) measurable_const)
      hgmeas measurable_const
  have hCutB (m : ℕ) (x : X) : ‖cut m x‖ ≤ m := by
    by_cases h : |g x| ≤ (m : ℝ)
    · simp only [cut, h, ↓reduceIte, Real.norm_eq_abs]
    · simp only [cut, h, ↓reduceIte, norm_zero, Nat.cast_nonneg]
  have hCut (m : ℕ) : MemLp (cut m) 2 μ :=
    MemLp.of_bound (hCutMeas m).aestronglyMeasurable m (Eventually.of_forall (hCutB m))
  have hCutNorm (m : ℕ) (x : X) : ‖cut m x‖ ≤ ‖g x‖ := by
    by_cases h : |g x| ≤ (m : ℝ)
    · simp only [cut, h, ↓reduceIte, le_rfl]
    · simp only [cut, h, ↓reduceIte, norm_zero, norm_nonneg]
  have hCutInt (m : ℕ) : Integrable (cut m) μ := hg.norm.mono' (hCutMeas m).aestronglyMeasurable
    (Eventually.of_forall (hCutNorm m))
  have hTail : Tendsto (fun m => ∫ x, ‖g x - cut m x‖ ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) X ℝ]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    · exact fun m => (hgmeas.sub (hCutMeas m)).norm.aestronglyMeasurable
    · exact hg.norm
    · intro m
      exact Eventually.of_forall fun x => by
        by_cases h : |g x| ≤ (m : ℝ)
        · simp only [cut, h, ↓reduceIte, sub_self, norm_zero, norm_nonneg]
        · simp only [cut, h, ↓reduceIte, sub_zero, norm_norm, le_rfl]
    · refine Eventually.of_forall fun x => ?_
      obtain ⟨M, hM⟩ := exists_nat_ge |g x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with m hm
      have hm' : |g x| ≤ (m : ℝ) := hM.trans (by exact_mod_cast hm)
      simp only [cut, hm', ↓reduceIte, sub_self, norm_zero]
  have hBoundPair (q : X → ℝ) (hq : AEStronglyMeasurable q μ) (hqB : ∀ᵐ x ∂μ, ‖q x‖ ≤ B)
      (v : X → ℝ) (hv : Integrable v μ) : Integrable (fun x => q x * v x) μ :=
    (hv.norm.const_mul B).mono' (hq.mul hv.aestronglyMeasurable) <| hqB.mono fun x hx => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hApprox (q : X → ℝ) (hq : AEStronglyMeasurable q μ) (hqB : ∀ᵐ x ∂μ, ‖q x‖ ≤ B) (m : ℕ) :
      dist (∫ x, q x * g x ∂μ) (∫ x, q x * cut m x ∂μ) ≤ B * ∫ x, ‖g x - cut m x‖ ∂μ := by
    have hDiff : (∫ x, q x * g x ∂μ) - (∫ x, q x * cut m x ∂μ) =
        ∫ x, q x * (g x - cut m x) ∂μ := by
      rw [← integral_sub (hBoundPair q hq hqB g hg) (hBoundPair q hq hqB (cut m) (hCutInt m))]
      simp only [mul_sub]
    rw [dist_eq_norm, hDiff, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (hBoundPair q hq hqB _ (hg.sub (hCutInt m))).norm ((hg.sub (hCutInt m)).norm.const_mul B) ?_)
    exact hqB.mono fun x hx => by
      dsimp only
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hScale : Tendsto (fun m => B * ∫ x, ‖g x - cut m x‖ ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using hTail.const_mul B
  obtain ⟨m, hm⟩ := ((Metric.tendsto_nhds.mp hScale) (ε / 3) (by positivity)).exists
  have hSmall : B * ∫ x, ‖g x - cut m x‖ ∂μ < ε / 3 := by
    rw [Real.dist_eq, sub_zero] at hm
    exact (le_abs_self _).trans_lt hm
  let v := (hCut m).toLp (cut m)
  have hEq (q : X → ℝ) : (∫ x, q x * v x ∂μ) = ∫ x, q x * cut m x ∂μ :=
    integral_congr_ae (((hCut m).coeFn_toLp).mono fun x hx => congrArg (q x * ·) hx)
  have hTest : Tendsto (fun n => ∫ x, f n x * cut m x ∂μ) atTop (𝓝 (∫ x, F x * cut m x ∂μ)) := by
    simpa only [hEq] using hWeak v
  filter_upwards [(Metric.tendsto_nhds.mp hTest) (ε / 3) (by positivity)] with n hn
  have h₁ := (hApprox (f n) (hf n) (hfB n) m).trans_lt hSmall
  have h₂ := (hApprox F hF hFB m).trans_lt hSmall
  exact ((dist_triangle _ (∫ x, f n x * cut m x ∂μ) _).trans
    (add_le_add le_rfl (dist_triangle _ (∫ x, F x * cut m x ∂μ) _))).trans_lt (by
      rw [dist_comm (∫ x, F x * cut m x ∂μ) (∫ x, F x * g x ∂μ)]
      linarith only [h₁, h₂, hn])

/-- An integrable test can be replaced by its measurable representative
when the weak coefficient limit is first known on `L²` tests. -/
theorem tendsto_weakStar_of_tendsto_L2Tests_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ℕ → X → ℝ} {F g : X → ℝ} {B : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hF : AEStronglyMeasurable F μ)
    (hfB : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ B) (hFB : ∀ᵐ x ∂μ, ‖F x‖ ≤ B)
    (hg : Integrable g μ)
    (hWeak : ∀ v : Lp ℝ 2 μ,
      Tendsto (fun n => ∫ x, f n x * v x ∂μ) atTop (𝓝 (∫ x, F x * v x ∂μ))) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, F x * g x ∂μ)) := by
  let g₀ := hg.aemeasurable.mk g
  have hEq : g =ᵐ[μ] g₀ := hg.aemeasurable.ae_eq_mk
  have hPair (q : X → ℝ) : (∫ x, q x * g x ∂μ) = ∫ x, q x * g₀ x ∂μ :=
    integral_congr_ae (hEq.mono fun x hx => by dsimp only; rw [hx])
  have h := tendsto_weakStar_of_tendsto_L2Tests hf hF hfB hFB (hg.congr hEq)
    hg.aemeasurable.measurable_mk hWeak
  simpa only [← hPair F] using h.congr (fun n => (hPair (f n)).symm)

/-- A uniformly bounded weak-star coefficient limit can be tested against strongly converging
integrable tests. -/
theorem tendsto_integral_mul_of_weakStar_strong {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a g : ℕ → X → ℝ} {A G : X → ℝ} {C : ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (haBound : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ C)
    (hg : ∀ᶠ n in atTop, Integrable (g n) μ) (hG : Integrable G μ)
    (hWeak : Tendsto (fun n => ∫ x, a n x * G x ∂μ) atTop (𝓝 (∫ x, A x * G x ∂μ)))
    (hStrong : Tendsto (fun n => ∫ x, ‖g n x - G x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a n x * g n x ∂μ) atTop (𝓝 (∫ x, A x * G x ∂μ)) := by
  have hMul (n : ℕ) (v : X → ℝ) (hv : Integrable v μ) : Integrable (fun x => a n x * v x) μ :=
    (hv.norm.const_mul C).mono' ((ha n).mul hv.aestronglyMeasurable) <|
      (haBound n).mono fun x hx => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hError : Tendsto (fun n => (∫ x, a n x * g n x ∂μ) - (∫ x, a n x * G x ∂μ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hScale : Tendsto (fun n => C * ∫ x, ‖g n x - G x‖ ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hStrong.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hScale
    filter_upwards [hg] with n hgn
    rw [← integral_sub (hMul n _ hgn) (hMul n _ hG), ← integral_const_mul]
    simp_rw [← mul_sub]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (hMul n _ (hgn.sub hG)).norm ((hgn.sub hG).norm.const_mul C) ?_)
    exact (haBound n).mono fun x hx => by
      dsimp only
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  simpa only [sub_add_cancel, zero_add] using hError.add hWeak

end

end DropFormation.Manuscript.AppE.Lemma01PairWeakCoefficients
