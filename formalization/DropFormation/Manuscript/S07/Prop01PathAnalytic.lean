import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Topology.ContinuousMap.Compact
import DropFormation.Definitions.LittleHolderEstimates
import DropFormation.Manuscript.S07.Prop01AxialDerivative

/-!
# Analytic post-composition on compact-domain continuous paths and smooth density

Provides:
1. Analyticity of pointwise post-composition `v ↦ (t ↦ F (v t))` on `C(K, E₁)` near a
   constant path `ContinuousMap.const K x₀` whenever `AnalyticAt ℝ F x₀`, together with
   its Fréchet derivative at `const K x₀`.
2. Density of `LittleHolder L 3 ν` (actually smooth profiles) in `LittleHolder L 2 ν`.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

namespace DropFormation.Manuscript.S07.Prop01PathAnalytic

section PathPostComp

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Post-composition of a continuous path by a continuous linear map as a continuous
linear map on `C(K, E₁)`. -/
def postCompCLM (L : E₁ →L[ℝ] E₂) : C(K, E₁) →L[ℝ] C(K, E₂) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun t => L (v t), L.continuous.comp v.continuous⟩
      map_add' := fun u v => by
        ext t
        simp
      map_smul' := fun c u => by
        ext t
        simp }
    ‖L‖
    (fun v => by
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg v))).2 fun t => ?_
      change ‖L (v t)‖ ≤ ‖L‖ * ‖v‖
      exact (L.le_opNorm (v t)).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm v t) (norm_nonneg L)))

@[simp]
theorem postCompCLM_apply (L : E₁ →L[ℝ] E₂) (v : C(K, E₁)) (t : K) :
    postCompCLM (K := K) L v t = L (v t) := rfl

/-- Pointwise post-composition on `C(K, E₁)`, returning `0` where continuity fails. -/
noncomputable def postCompNear (F : E₁ → E₂) (v : C(K, E₁)) : C(K, E₂) :=
  letI := Classical.propDecidable
  if h : Continuous (fun t => F (v t)) then ⟨fun t => F (v t), h⟩ else 0

private def liftSeriesTerm {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E₁) E₂) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => C(K, E₁)) C(K, E₂) :=
  MultilinearMap.mkContinuous
    { toFun := fun m =>
        ⟨fun t => p (fun i => m i t),
          p.cont.comp (continuous_pi fun i => (m i).continuous)⟩
      map_update_add' := fun m i u v => by
        ext t
        classical
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        have hfun : (fun j => Function.update m i (u + v) j t) =
            Function.update (fun j => m j t) i (u t + v t) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [hfun, p.map_update_add]
        simp only [Function.update_apply]
        congr 1
        · apply congrArg p
          ext j
          by_cases hj : j = i <;> simp [hj]
        · apply congrArg p
          ext j
          by_cases hj : j = i <;> simp [hj]
      map_update_smul' := fun m i c u => by
        ext t
        classical
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply]
        have hfun : (fun j => Function.update m i (c • u) j t) =
            Function.update (fun j => m j t) i (c • u t) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [hfun, p.map_update_smul]
        congr 2
        ext j
        by_cases hj : j = i <;> simp [hj] }
    ‖p‖
    (fun m => by
      refine (ContinuousMap.norm_le _
        (mul_nonneg (norm_nonneg p) (Finset.prod_nonneg fun i _ => norm_nonneg (m i)))).2
        fun t => ?_
      change ‖p (fun i => m i t)‖ ≤ ‖p‖ * ∏ i, ‖m i‖
      exact (p.le_opNorm (fun i => m i t)).trans
        (mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun i _ => norm_nonneg (m i t))
            (fun i _ => ContinuousMap.norm_coe_le_norm (m i) t))
          (norm_nonneg p)))

@[simp]
private theorem liftSeriesTerm_apply {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E₁) E₂)
    (m : Fin n → C(K, E₁)) (t : K) :
    liftSeriesTerm (K := K) p m t = p (fun i => m i t) := rfl

private theorem norm_liftSeriesTerm_le {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E₁) E₂) :
    ‖liftSeriesTerm (K := K) p‖ ≤ ‖p‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg p) _

private def liftSeries (p : FormalMultilinearSeries ℝ E₁ E₂) :
    FormalMultilinearSeries ℝ C(K, E₁) C(K, E₂) :=
  fun n => liftSeriesTerm (K := K) (p n)

theorem hasFPowerSeriesAt_postCompNear
    [CompleteSpace E₂]
    {F : E₁ → E₂} {x₀ : E₁} {p : FormalMultilinearSeries ℝ E₁ E₂}
    (hp : HasFPowerSeriesAt F p x₀) :
    HasFPowerSeriesAt (postCompNear (K := K) F) (liftSeries (K := K) p)
      (ContinuousMap.const K x₀) := by
  obtain ⟨r, hr⟩ := hp
  have hr_pos : 0 < r := hr.r_pos
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ : ∃ r₀ : ℝ≥0, 0 < r₀ ∧ (r₀ : ℝ≥0∞) < r := by
    have hrne : (0 : ℝ≥0∞) < min r 1 := lt_min hr_pos zero_lt_one
    obtain ⟨a, ha₀, ha₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrne
    refine ⟨a, ?_, ha₁.trans_le (min_le_left _ _)⟩
    exact_mod_cast ha₀
  refine ⟨(r₀ : ℝ≥0∞), ?_⟩
  have hr₀_le_rad : (r₀ : ℝ≥0∞) ≤ (liftSeries (K := K) p).radius := by
    refine FormalMultilinearSeries.le_radius_of_summable_nnnorm _ ?_
    have hp_sum : Summable (fun n => ‖p n‖₊ * r₀ ^ n) :=
      p.summable_nnnorm_mul_pow (hr₀_lt.trans_le hr.r_le)
    have hp_sumR : Summable (fun n => ‖p n‖ * (r₀ : ℝ) ^ n) := by
      simpa using NNReal.summable_coe.mpr hp_sum
    have hsumR : Summable (fun n => ‖liftSeries (K := K) p n‖ * (r₀ : ℝ) ^ n) :=
      hp_sumR.of_nonneg_of_le (fun _ => by positivity) fun n =>
        mul_le_mul_of_nonneg_right (norm_liftSeriesTerm_le (K := K) (p n)) (by positivity)
    exact NNReal.summable_coe.mp (by simpa using hsumR)
  refine ⟨hr₀_le_rad, ENNReal.coe_pos.mpr hr₀_pos, ?_⟩
  intro y hy
  have hy_norm : ‖y‖ < (r₀ : ℝ) := by
    rw [Metric.mem_eball, edist_zero_right] at hy
    have h1 : enorm y < ENNReal.ofReal (r₀ : ℝ) := by
      simpa [ENNReal.ofReal_coe_nnreal] using hy
    exact (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mp (by
      rwa [ofReal_norm])
  have hy_ball : ∀ t : K, y t ∈ Metric.eball (0 : E₁) r := fun t => by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_le_of_lt ?_ hr₀_lt
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal
      ((ContinuousMap.norm_coe_le_norm y t).trans hy_norm.le)).trans_eq
      ENNReal.ofReal_coe_nnreal
  have hcont_y : Continuous (fun t : K => F (x₀ + y t)) := by
    have hcontOn : ContinuousOn F (Metric.eball x₀ r) := hr.continuousOn
    refine hcontOn.comp_continuous (continuous_const.add y.continuous) fun t => ?_
    rw [Metric.mem_eball]
    simpa [edist_eq_enorm_sub] using hy_ball t
  have hsum : Summable (fun n => liftSeries (K := K) p n (fun _ => y)) := by
    refine Summable.of_norm_bounded (g := fun n => ‖p n‖ * ‖y‖ ^ n) ?_ fun n => ?_
    · have hsum_nn := p.summable_nnnorm_mul_pow (hr₀_lt.trans_le hr.r_le)
      have h1 : Summable (fun n => ‖p n‖ * (r₀ : ℝ) ^ n) := by
        simpa using (NNReal.summable_coe.mpr hsum_nn)
      exact h1.of_nonneg_of_le (fun _ => by positivity) fun n =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy_norm.le n) (norm_nonneg _)
    · exact ((liftSeries (K := K) p n).le_opNorm (fun _ => y)).trans (by
        simp only [Finset.prod_const, Finset.card_fin]
        exact mul_le_mul_of_nonneg_right (norm_liftSeriesTerm_le (K := K) (p n)) (by positivity))
  have hhasSum := hsum.hasSum
  have heq : (∑' n, liftSeries (K := K) p n (fun _ => y)) =
      postCompNear (K := K) F (ContinuousMap.const K x₀ + y) := by
    ext t
    have hpost : postCompNear (K := K) F (ContinuousMap.const K x₀ + y) t = F (x₀ + y t) := by
      unfold postCompNear
      simp [hcont_y]
    rw [hpost]
    have heval := ((ContinuousMap.evalCLM ℝ t).hasSum hhasSum).tsum_eq
    have hpt := (hr.hasSum (hy_ball t)).tsum_eq
    change (ContinuousMap.evalCLM ℝ t) (∑' n, liftSeries (K := K) p n (fun _ => y)) = F (x₀ + y t)
    rw [← heval, ← hpt]
    rfl
  rw [← heq]
  exact hhasSum

theorem analyticAt_postCompNear
    [CompleteSpace E₂]
    {F : E₁ → E₂} {x₀ : E₁} (hF : AnalyticAt ℝ F x₀) :
    AnalyticAt ℝ (postCompNear (K := K) F) (ContinuousMap.const K x₀) := by
  obtain ⟨p, hp⟩ := hF
  exact ⟨liftSeries (K := K) p, hasFPowerSeriesAt_postCompNear hp⟩

theorem fderiv_postCompNear_const
    [CompleteSpace E₂]
    {F : E₁ → E₂} {x₀ : E₁} (hF : AnalyticAt ℝ F x₀) :
    fderiv ℝ (postCompNear (K := K) F) (ContinuousMap.const K x₀) =
      postCompCLM (K := K) (fderiv ℝ F x₀) := by
  obtain ⟨p, hp⟩ := hF
  have hpC := hasFPowerSeriesAt_postCompNear (K := K) hp
  rw [hpC.hasFDerivAt.fderiv, hp.hasFDerivAt.fderiv]
  ext u t
  simp only [continuousMultilinearCurryFin1_apply,
    liftSeries, liftSeriesTerm_apply, postCompCLM_apply]
  congr 1

theorem exists_ball_postCompNear_eq
    {F : E₁ → E₂} {x₀ : E₁} (hF : AnalyticAt ℝ F x₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ v : C(K, E₁), ‖v - ContinuousMap.const K x₀‖ < δ →
        ∀ t : K, postCompNear (K := K) F v t = F (v t) := by
  obtain ⟨p, r, hr⟩ := hF
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ : ∃ r₀ : ℝ≥0, 0 < r₀ ∧ (r₀ : ℝ≥0∞) < r := by
    have hrne : (0 : ℝ≥0∞) < min r 1 := lt_min hr.r_pos zero_lt_one
    obtain ⟨a, ha₀, ha₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrne
    refine ⟨a, ?_, ha₁.trans_le (min_le_left _ _)⟩
    exact_mod_cast ha₀
  refine ⟨(r₀ : ℝ), hr₀_pos, fun v hv t => ?_⟩
  have hcont : Continuous (fun s : K => F (v s)) := by
    refine hr.continuousOn.comp_continuous v.continuous fun s => ?_
    rw [Metric.mem_eball, edist_eq_enorm_sub, ← ofReal_norm]
    refine lt_of_le_of_lt ?_ hr₀_lt
    exact (ENNReal.ofReal_le_ofReal
      (((ContinuousMap.norm_coe_le_norm (v - ContinuousMap.const K x₀) s).trans
        hv.le))).trans_eq ENNReal.ofReal_coe_nnreal
  unfold postCompNear
  simp [hcont]

end PathPostComp

section SmoothDensity

/-- Smooth profiles (`LittleHolder L 3 ν`) embed densely into `LittleHolder L 2 ν`
via `lowerAxialOrder`. -/
theorem exists_smooth_approx_littleHolder
    {L ν : ℝ} (hL : 0 < L) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (f : LittleHolder L 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : LittleHolder L 3 ν,
      ‖Prop01AxialDerivative.lowerAxialOrder (k := 2) hL hν₀ hν₁ g - f‖ < ε := by
  obtain ⟨q, hq_smooth, hq_dist⟩ :=
    (mem_closure_smoothHolderProfiles_iff f.val).mp f.property ε hε
  have hq3 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) (liftCircle L q.val) :=
    hq_smooth.of_le (by simp)
  let q3 : HolderProfile L 3 ν := HolderProfile.ofContDiffSucc hL hν₀ hν₁ hq3
  have hq3_smooth : q3 ∈ smoothHolderProfiles L 3 ν := hq_smooth
  let g : LittleHolder L 3 ν := ⟨q3, subset_closure hq3_smooth⟩
  refine ⟨g, ?_⟩
  rw [← dist_eq_norm]
  change (holderEDist L 2 ν (g.val.val) f.val.val).toReal < ε
  rw [holderEDist_comm]
  exact hq_dist

end SmoothDensity

end DropFormation.Manuscript.S07.Prop01PathAnalytic
