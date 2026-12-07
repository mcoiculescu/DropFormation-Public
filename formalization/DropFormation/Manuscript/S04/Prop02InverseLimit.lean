import DropFormation.Definitions.SimilarityProfile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Compact convergence of the signed chart in Proposition 4.2

The variation estimate makes the normalized inverse label chart converge to
identity on compact signed intervals. The lower slope bounds the error in
its inverse, and continuity of the similarity profile gives convergence of
the normalized height in the corresponding physical coordinates.
-/

namespace DropFormation.Manuscript.S04.Prop02InverseLimit

open Filter Set
open scoped Topology

/-- An exponentially expanding signed box contains each fixed compact
interval for all sufficiently large logarithmic times. -/
theorem eventually_box_subset_of_expansion {D : ℝ → Set ℝ} {γ c L : ℝ}
    (hγ : 0 < γ) (hL : 0 < L)
    (hExpansion : ∀ σ ≥ 0,
      Icc (-(Real.exp (γ * σ - c) * L)) (Real.exp (γ * σ - c) * L) ⊆ D σ)
    {K : ℝ} (hK : 0 < K) : ∀ᶠ σ in atTop, Icc (-K) K ⊆ D σ := by
  let T := (Real.log (K / L) + c) / γ
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop T] with σ hσ hT
  have hLog : Real.log (K / L) ≤ γ * σ - c := by
    have h := (div_le_iff₀ hγ).mp hT
    linarith only [h]
  have hR : K ≤ Real.exp (γ * σ - c) * L := by
    calc
      K = Real.exp (Real.log (K / L)) * L := by
        rw [Real.exp_log (div_pos hK hL), div_mul_cancel₀ _ hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hLog) hL.le
  exact (Icc_subset_Icc (neg_le_neg hR) hR).trans (hExpansion σ hσ)

/-- An exponentially decaying ratio defect, with spatial growth bounded on
compact intervals, gives local uniform convergence of the chart. -/
theorem chart_tendstoUniformlyOn_of_ratio_bound
    {D : ℝ → Set ℝ} {S : ℝ → ℝ → ℝ} {Q : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hD : ∀ K > 0, ∀ᶠ σ in atTop, Icc (-K) K ⊆ D σ)
    (hCenter : ∀ σ ≥ 0, S σ 0 = 0)
    (hQ : ∀ K > 0, ∃ C ≥ 0, ∀ x ∈ Icc (-K) K, Q x ≤ C)
    (hRatio : ∀ σ ≥ 0, ∀ x ∈ D σ, x ≠ 0 → |S σ x / x - 1| ≤ Real.exp (-μ * σ) * Q x)
    {K : ℝ} (hK : 0 < K) : TendstoUniformlyOn S id atTop (Icc (-K) K) := by
  obtain ⟨C, _, hCompact⟩ := hQ K hK
  have hExp : Tendsto (fun σ : ℝ => Real.exp (-μ * σ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hμ)).mpr tendsto_id)
  have hDecay : Tendsto (fun σ : ℝ => K * (Real.exp (-μ * σ) * C)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (hExp.mul_const C).const_mul K
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hD K hK, eventually_ge_atTop (0 : ℝ), hDecay.eventually_lt_const hε]
    with σ hBox hσ hSmall
  intro x hx
  by_cases hx₀ : x = 0
  · simp [hx₀, hCenter σ hσ, hε]
  have hAbs : |x| ≤ K := abs_le.mpr hx
  have hDefect : |S σ x / x - 1| ≤ Real.exp (-μ * σ) * C :=
    (hRatio σ hσ x (hBox hx) hx₀).trans
      (mul_le_mul_of_nonneg_left (hCompact x hx) (Real.exp_nonneg _))
  have hIdentity : x * (S σ x / x - 1) = S σ x - x := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hx₀]
  calc
    dist (id x) (S σ x) = |x| * |S σ x / x - 1| := by
      rw [id_eq, dist_comm, Real.dist_eq, ← hIdentity, abs_mul]
    _ ≤ K * (Real.exp (-μ * σ) * C) :=
      mul_le_mul hAbs hDefect (abs_nonneg _) hK.le
    _ < ε := hSmall

/-- The variation and linear-response estimates yield chart convergence on
any compact interval eventually contained in the transported signed domain. -/
theorem chart_tendstoUniformlyOn_of_variation
    {D : ℝ → Set ℝ} {S F B : ℝ → ℝ → ℝ} {μ ϑ θ C₀ C₁ C₂ : ℝ}
    (hμ : 0 < μ) (hϑ : 0 ≤ ϑ) (hθ : 0 ≤ θ)
    (hD : ∀ K > 0, ∀ᶠ σ in atTop, Icc (-K) K ⊆ D σ)
    (hCenter : ∀ σ ≥ 0, S σ 0 = 0)
    (hF : ∀ σ ≥ 0, ∀ x ∈ D σ, x ≠ 0 → F σ x = S σ x / x - 1)
    (hVariation : ∀ σ ≥ 0, ∀ x ∈ D σ, x ≠ 0 →
      |F σ x + B σ x| ≤ Real.exp (-μ * σ) *
        (C₀ * |x| ^ ϑ + C₁ * (Real.sqrt (1 + x ^ 2)) ^ θ))
    (hResponse : ∀ σ ≥ 0, ∀ x ∈ D σ, x ≠ 0 →
      |B σ x| ≤ Real.exp (-μ * σ) * (C₂ * |x| ^ ϑ))
    {K : ℝ} (hK : 0 < K) : TendstoUniformlyOn S id atTop (Icc (-K) K) := by
  let Q (x : ℝ) := C₀ * |x| ^ ϑ + C₁ * (Real.sqrt (1 + x ^ 2)) ^ θ + C₂ * |x| ^ ϑ
  have hQ : Continuous Q := by
    have hPower : Continuous (fun x : ℝ => |x| ^ ϑ) :=
      (Real.continuous_rpow_const hϑ).comp continuous_abs
    have hRoot : Continuous (fun x : ℝ => Real.sqrt (1 + x ^ 2)) := by fun_prop
    have hRadial : Continuous (fun x : ℝ => (Real.sqrt (1 + x ^ 2)) ^ θ) :=
      (Real.continuous_rpow_const hθ).comp hRoot
    exact ((hPower.const_mul C₀).add (hRadial.const_mul C₁)).add (hPower.const_mul C₂)
  refine chart_tendstoUniformlyOn_of_ratio_bound (Q := Q) hμ hD hCenter ?_ ?_ hK
  · intro R hR
    have hNonempty : (Icc (-R) R).Nonempty := ⟨0, by constructor <;> linarith⟩
    obtain ⟨x, _, hMax⟩ := isCompact_Icc.exists_isMaxOn hNonempty hQ.continuousOn
    exact ⟨max 0 (Q x), le_max_left .., fun y hy =>
      (isMaxOn_iff.mp hMax y hy).trans (le_max_right ..)⟩
  · intro σ hσ x hx hx₀
    rw [← hF σ hσ x hx hx₀]
    calc
      |F σ x| = |F σ x + B σ x - B σ x| := by rw [add_sub_cancel_right]
      _ ≤ |F σ x + B σ x| + |B σ x| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (F σ x + B σ x) (-B σ x)
      _ ≤ _ := by
        unfold Q
        rw [mul_add]
        exact add_le_add (hVariation σ hσ x hx hx₀) (hResponse σ hσ x hx hx₀)

private theorem chart_distance_lower {D : Set ℝ} {S : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hD : Convex ℝ D) (hS : ContinuousOn S D)
    (hSlope : ∀ x ∈ interior D, a ≤ deriv S x) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    a * dist x y ≤ dist (S x) (S y) := by
  have hDiff : DifferentiableOn ℝ S (interior D) := fun z hz =>
    (differentiableAt_of_deriv_ne_zero (ha.trans_le (hSlope z hz)).ne').differentiableWithinAt
  have hOrder (u v : ℝ) (hu : u ∈ D) (hv : v ∈ D) (huv : u ≤ v) :
      a * dist u v ≤ dist (S u) (S v) := by
    calc
      _ = a * (v - u) := by rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv)]
      _ ≤ S v - S u := hD.mul_sub_le_image_sub_of_le_deriv hS hDiff hSlope u hu v hv huv
      _ ≤ _ := by rw [dist_comm, Real.dist_eq]; exact le_abs_self _
  rcases le_total x y with hxy | hyx
  · exact hOrder x y hx hy hxy
  · rw [dist_comm x y, dist_comm (S x) (S y)]
    exact hOrder y x hy hx hyx

/-- For large times the image of any slightly larger signed interval covers
the desired compact interval of normalized physical labels. -/
theorem eventually_box_subset_chart_image {D : ℝ → Set ℝ} {S : ℝ → ℝ → ℝ}
    (hD : ∀ K > 0, ∀ᶠ σ in atTop, Icc (-K) K ⊆ D σ)
    (hSCont : ∀ σ ≥ 0, ContinuousOn (S σ) (D σ))
    (hS : ∀ K > 0, TendstoUniformlyOn S id atTop (Icc (-K) K))
    {K : ℝ} (hK : 0 < K) : ∀ᶠ σ in atTop, Icc (-K) K ⊆ S σ '' D σ := by
  let R : ℝ := K + 1
  have hR : 0 < R := by dsimp [R]; linarith
  have hEnds : -R ≤ R := by linarith
  have hClose := Metric.tendstoUniformlyOn_iff.mp (hS R hR) 1 one_pos
  filter_upwards [hD R hR, hClose, eventually_ge_atTop (0 : ℝ)] with σ hBox hσClose hσ
  intro y hy
  have hLeft : |(-R) - S σ (-R)| < 1 := by
    simpa only [id_eq, Real.dist_eq] using hσClose (-R) (left_mem_Icc.mpr hEnds)
  have hRight : |R - S σ R| < 1 := by
    simpa only [id_eq, Real.dist_eq] using hσClose R (right_mem_Icc.mpr hEnds)
  have hInside : y ∈ Icc (S σ (-R)) (S σ R) := by
    obtain ⟨hyL, hyR⟩ := hy
    constructor
    · linarith only [(abs_lt.mp hLeft).1, hyL, show R = K + 1 from rfl]
    · linarith only [(abs_lt.mp hRight).2, hyR, show R = K + 1 from rfl]
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hEnds ((hSCont σ hσ).mono hBox) hInside
  exact ⟨x, hBox hx, hxy⟩

/-- The chart slope bounds the error of the inverse on compact physical
intervals. Each inverse label is in the signed chart domain. -/
theorem eventually_inverse_chart_error_lt
    {D : ℝ → Set ℝ} {S : ℝ → ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hD : ∀ K > 0, ∀ᶠ σ in atTop, Icc (-K) K ⊆ D σ)
    (hConvex : ∀ σ ≥ 0, Convex ℝ (D σ))
    (hSCont : ∀ σ ≥ 0, ContinuousOn (S σ) (D σ))
    (hSlope : ∀ σ ≥ 0, ∀ x ∈ interior (D σ), a ≤ deriv (S σ) x)
    (hS : ∀ K > 0, TendstoUniformlyOn S id atTop (Icc (-K) K))
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ σ in atTop, ∀ y ∈ Icc (-K) K, ∃ x ∈ D σ, S σ x = y ∧ dist y x < ε := by
  have hImage := eventually_box_subset_chart_image hD hSCont hS hK
  have hClose := Metric.tendstoUniformlyOn_iff.mp (hS K hK) (a * ε) (mul_pos ha hε)
  filter_upwards [hImage, hD K hK, hClose, eventually_ge_atTop (0 : ℝ)]
    with σ hσImage hBox hσClose hσ
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hσImage hy
  have hLower := chart_distance_lower ha (hConvex σ hσ) (hSCont σ hσ) (hSlope σ hσ) (hBox hy) hx
  rw [hxy, dist_comm (S σ y) y] at hLower
  have hSmall : a * dist y x < a * ε := hLower.trans_lt (hσClose y hy)
  exact ⟨x, hx, hxy, lt_of_mul_lt_mul_left hSmall ha.le⟩

/-- Convergence of the normalized height in the physical label chart. -/
theorem tendstoUniformlyOn_normalized_height
    {δ : ℝ} (hδ : 2 < δ) {D : ℝ → Set ℝ} {S H : ℝ → ℝ → ℝ}
    {s_c l m : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hD : ∀ K > 0, ∀ᶠ σ in atTop, Icc (-K) K ⊆ D σ)
    (hConvex : ∀ σ ≥ 0, Convex ℝ (D σ))
    (hSCont : ∀ σ ≥ 0, ContinuousOn (S σ) (D σ))
    (hSlope : ∀ σ ≥ 0, ∀ x ∈ interior (D σ), a ≤ deriv (S σ) x)
    (hS : ∀ K > 0, TendstoUniformlyOn S id atTop (Icc (-K) K))
    (hHeight : ∀ σ ≥ 0, ∀ x ∈ D σ,
      H σ (s_c σ + l σ * S σ x) / m σ = Similarity.profile δ hδ x)
    {K : ℝ} (hK : 0 < K) :
    TendstoUniformlyOn (fun σ y => H σ (s_c σ + l σ * y) / m σ)
      (Similarity.profile δ hδ) atTop (Icc (-K) K) := by
  let R : ℝ := K + 1
  have hUniform : UniformContinuousOn (Similarity.profile δ hδ) (Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (Similarity.continuous_profile δ hδ).continuousOn
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨d, hd, hClose⟩ := Metric.uniformContinuousOn_iff.mp hUniform ε hε
  have hd' : 0 < min d 1 := lt_min hd one_pos
  filter_upwards [eventually_inverse_chart_error_lt ha hD hConvex hSCont hSlope hS hK hd',
    eventually_ge_atTop (0 : ℝ)] with σ hInverse hσ
  intro y hy
  obtain ⟨x, hx, hxy, hdist⟩ := hInverse y hy
  have hdist₁ : |y - x| < 1 := by
    simpa only [Real.dist_eq] using hdist.trans_le (min_le_right d 1)
  obtain ⟨hyL, hyR⟩ := hy
  have hyR' : y ∈ Icc (-R) R := by
    constructor <;> dsimp [R] <;> linarith only [hyL, hyR]
  have hxR : x ∈ Icc (-R) R := by
    constructor <;> dsimp [R] <;> linarith only [hyL, hyR, (abs_lt.mp hdist₁).1, (abs_lt.mp hdist₁).2]
  have hValue : H σ (s_c σ + l σ * y) / m σ = Similarity.profile δ hδ x :=
    hxy ▸ hHeight σ hσ x hx
  change dist (Similarity.profile δ hδ y) (H σ (s_c σ + l σ * y) / m σ) < ε
  rw [hValue]
  exact hClose y hyR' x hxR (hdist.trans_le (min_le_left _ _))

end DropFormation.Manuscript.S04.Prop02InverseLimit
