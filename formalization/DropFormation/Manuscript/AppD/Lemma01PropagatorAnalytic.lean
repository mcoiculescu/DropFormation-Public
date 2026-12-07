import DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Analyticity of the time-integrated phase in Lemma D.1

The radial symbols are holomorphic on a common strip. Bounded radii keep
their scaled arguments in a compact subset of that strip locally in
frequency. Integrable time coefficients then allow differentiation under
the integral. Restriction to the real axis gives the phase in the Fourier
evolution formula, including at zero.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace DropFormation.Manuscript.AppD.Lemma01PropagatorAnalytic

open DropFormation.Manuscript.AppC.Lemma04Strip
open DropFormation.Manuscript.AppD.Lemma01FrequencyBounds
open DropFormation.Manuscript.AppD.Lemma01PropagatorPhase

noncomputable section

theorem scaled_integral_analytic {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {b : T → ℂ} {r : T → ℝ} {R ε : ℝ} {f : ℂ → ℂ}
    (hb : Integrable b μ) (hr : AEMeasurable r μ)
    (hr_bound : ∀ᵐ t ∂μ, r t ∈ Icc (0 : ℝ) R) (hR : 0 ≤ R) (hε : 0 < ε)
    (hf : AnalyticOnNhd ℂ f {z : ℂ | |z.im| < ε}) (k : ℝ) :
    Integrable (fun t => b t * f ((r t : ℂ) * (k : ℂ))) μ ∧
      AnalyticAt ℂ (fun z => ∫ t, b t * f ((r t : ℂ) * z) ∂μ) (k : ℂ) := by
  let δ := ε / (R + 1)
  have hR1 : 0 < R + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hR1
  let D := Metric.ball (k : ℂ) δ
  let K := (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) ''
    (Icc (0 : ℝ) R ×ˢ Metric.closedBall (k : ℂ) δ)
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
  have hKstrip : K ⊆ {z : ℂ | |z.im| < ε} := by
    rintro _ ⟨⟨ρ, z⟩, ⟨hρ, hz⟩, rfl⟩
    have hdist : ‖z - (k : ℂ)‖ ≤ δ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have him : |z.im| ≤ δ := by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (z - (k : ℂ))).trans hdist
    change |((ρ : ℂ) * z).im| < ε
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
      abs_of_nonneg hρ.1]
    calc
      ρ * |z.im| ≤ ρ * δ := mul_le_mul_of_nonneg_left him hρ.1
      _ < (R + 1) * δ := mul_lt_mul_of_pos_right (hρ.2.trans_lt (lt_add_one R)) hδ
      _ = ε := by
        change (R + 1) * (ε / (R + 1)) = ε
        field_simp [hR1.ne']
  have scaled_mem_K (z : ℂ) (hz : z ∈ D) :
      ∀ᵐ t ∂μ, (r t : ℂ) * z ∈ K := by
    filter_upwards [hr_bound] with t ht
    exact ⟨(r t, z), ⟨ht, Metric.ball_subset_closedBall hz⟩, rfl⟩
  have scaled_meas (z : ℂ) : AEMeasurable (fun t => (r t : ℂ) * z) μ :=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable hr).mul_const z
  have comp_meas (g : ℂ → ℂ) (hg : ContinuousOn g K) (z : ℂ) (hz : z ∈ D) :
      AEMeasurable (fun t => g ((r t : ℂ) * z)) μ := by
    let X : T → ℂ := fun t => (r t : ℂ) * z
    have hX : AEMeasurable X μ := scaled_meas z
    have hmem : ∀ᵐ w ∂μ.map X, w ∈ K :=
      (ae_map_iff hX hK.isClosed.measurableSet).2 (scaled_mem_K z hz)
    have hm : AEMeasurable g ((μ.map X).restrict K) := hg.aemeasurable hK.isClosed.measurableSet
    rw [Measure.restrict_eq_self_of_ae_mem hmem] at hm
    exact hm.comp_aemeasurable' hX
  have hfc : ContinuousOn f K := hf.continuousOn.mono hKstrip
  have hfdc : ContinuousOn (deriv f) K := hf.deriv.continuousOn.mono hKstrip
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hfc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfdc
  have hj (z : ℂ) (hz : z ∈ D) : Integrable (fun t => b t * f ((r t : ℂ) * z)) μ := by
    refine (hb.norm.mul_const B).mono' (hb.aemeasurable.mul
      (comp_meas f hfc z hz)).aestronglyMeasurable ?_
    filter_upwards [scaled_mem_K z hz] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _ ht) (norm_nonneg _)
  have hd : DifferentiableOn ℂ (fun z => ∫ t, b t * f ((r t : ℂ) * z) ∂μ) D := by
    intro z hz
    have hnhds : D ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w t => b t * f ((r t : ℂ) * w))
      (F' := fun w t => b t * (deriv f ((r t : ℂ) * w) * (r t : ℂ)))
      (bound := fun t => ‖b t‖ * (C * R)) hnhds
      (Filter.mem_of_superset hnhds fun w hw => (hj w hw).aestronglyMeasurable)
      (hj z hz)
      ((hb.aemeasurable.mul ((comp_meas (deriv f) hfdc z hz).mul
        (Complex.continuous_ofReal.measurable.comp_aemeasurable hr))).aestronglyMeasurable)
      (by
        filter_upwards [hr_bound] with t ht
        intro w hw
        have hwK : (r t : ℂ) * w ∈ K :=
          ⟨(r t, w), ⟨ht, Metric.ball_subset_closedBall hw⟩, rfl⟩
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left
          (calc
            ‖deriv f ((r t : ℂ) * w)‖ * r t ≤ ‖deriv f ((r t : ℂ) * w)‖ * R :=
              mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
            _ ≤ C * R := mul_le_mul_of_nonneg_right (hC _ hwK) hR)
          (norm_nonneg _))
      (hb.norm.mul_const (C * R))
      (by
        filter_upwards [hr_bound] with t ht
        intro w hw
        have hwK : (r t : ℂ) * w ∈ K :=
          ⟨(r t, w), ⟨ht, Metric.ball_subset_closedBall hw⟩, rfl⟩
        have hs : HasDerivAt (fun v : ℂ => (r t : ℂ) * v) (r t : ℂ) w :=
          hasDerivAt_const_mul _
        exact (((hf _ (hKstrip hwK)).differentiableAt.hasDerivAt.comp w hs).const_mul (b t)))
    exact hderiv.2.differentiableAt.differentiableWithinAt
  exact ⟨hj (k : ℂ) (Metric.mem_ball_self hδ), hd.analyticAt (Metric.ball_mem_nhds _ hδ)⟩


variable {T : Type*} [MeasurableSpace T] {μ : Measure T}
  {a r θ : T → ℝ} {R : ℝ}

theorem analyticAt_integratedCylinderPhase (h : PhaseCoefficients μ a r θ R) (k : ℝ) :
    AnalyticAt ℝ (integratedCylinderPhase μ a r θ) k := by
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  let c : T → ℝ := fun t => 2 * (θ t - 1) * a t
  have hc : Integrable c μ := by
    refine (h.weight_integrable.norm.const_mul (2 : ℝ)).mono'
      (((h.tension_measurable.sub_const 1).const_mul 2).mul
        h.weight_integrable.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [h.tension_mem] with t ht
    have hθ : |θ t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [c, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hθ (by norm_num : (0 : ℝ) ≤ 2))
      (abs_nonneg _)
  let b₀ : T → ℂ := fun t => (a t : ℂ)
  let b₁ : T → ℂ := fun t => (c t : ℂ)
  have hb₀ : Integrable b₀ μ := h.weight_integrable.ofReal
  have hb₁ : Integrable b₁ μ := hc.ofReal
  have hr₀ : ∀ᵐ t ∂μ, r t ∈ Icc (0 : ℝ) R := (h.radius_pos.and h.radius_le).mono
    fun _ ht => ⟨ht.1.le, ht.2⟩
  have hΩint (x : ℝ) := scaled_integral_analytic hb₀ h.radius_measurable hr₀
    h.bound_nonneg hε hΩ x
  have hBeint (x : ℝ) := scaled_integral_analytic hb₁ h.radius_measurable hr₀
    h.bound_nonneg hε hBe x
  let F : ℂ → ℂ := fun z =>
    ((∫ t, b₀ t ∂μ) + (∫ t, b₁ t ∂μ)) -
      ((6 : ℝ) : ℂ) * (∫ t, b₀ t * extendedOmega ((r t : ℂ) * z) ∂μ) -
      (∫ t, b₁ t * extendedBe ((r t : ℂ) * z) ∂μ)
  have hF : AnalyticAt ℂ F (k : ℂ) := by
    exact (analyticAt_const.sub (analyticAt_const.mul (hΩint k).2)).sub (hBeint k).2
  have heq : (fun x : ℝ => (F (x : ℂ)).re) = integratedCylinderPhase μ a r θ := by
    funext x
    let U : T → ℂ := fun t => b₀ t * extendedOmega ((r t : ℂ) * (x : ℂ))
    let V : T → ℂ := fun t => b₁ t * extendedBe ((r t : ℂ) * (x : ℂ))
    let W : T → ℂ := fun t => ((6 : ℝ) : ℂ) * U t
    have hU : Integrable U μ := (hΩint x).1
    have hV : Integrable V μ := (hBeint x).1
    have hW : Integrable W μ := hU.const_mul _
    have hintegral : F (x : ℂ) = ∫ t, (b₀ + b₁ - W - V) t ∂μ := by
      change ((∫ t, b₀ t ∂μ) + (∫ t, b₁ t ∂μ)) -
        ((6 : ℝ) : ℂ) * (∫ t, U t ∂μ) - (∫ t, V t ∂μ) = _
      rw [integral_sub' ((hb₀.add hb₁).sub hW) hV, integral_sub' (hb₀.add hb₁) hW,
        integral_add' hb₀ hb₁]
      rw [show (∫ t, W t ∂μ) = ((6 : ℝ) : ℂ) * (∫ t, U t ∂μ) from integral_const_mul _ _]
    rw [hintegral]
    change RCLike.re (∫ t, (b₀ + b₁ - W - V) t ∂μ) = _
    rw [← integral_re (((hb₀.add hb₁).sub hW).sub hV)]
    unfold integratedCylinderPhase
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change (b₀ t + b₁ t - W t - V t).re = _
      simp only [b₀, b₁, W, U, V, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
        Complex.ofReal_re, ← Complex.ofReal_mul, c, extendedCylinderPsi]
      ring
  rw [← heq]
  exact hF.re_ofReal

theorem analyticAt_evolutionMultiplier (h : PhaseCoefficients μ a r θ R) (k : ℝ) :
    AnalyticAt ℝ (evolutionMultiplier μ a r θ) k :=
  (Complex.ofRealCLM.analyticAt _).comp
    (analyticAt_rexp.comp (analyticAt_integratedCylinderPhase h k).neg)

theorem contDiff_evolutionMultiplier (h : PhaseCoefficients μ a r θ R) (n : ℕ∞ω) :
    ContDiff ℝ n (evolutionMultiplier μ a r θ) :=
  contDiff_iff_contDiffAt.mpr fun k => (analyticAt_evolutionMultiplier h k).contDiffAt

theorem continuous_deriv₂_extendedCylinderPsi :
    Continuous (fun p : ℝ × ℝ => deriv (deriv (extendedCylinderPsi p.1)) p.2) := by
  let omega : ℝ → ℝ := fun x => (extendedOmega (x : ℂ)).re
  let Be : ℝ → ℝ := fun x => (extendedBe (x : ℂ)).re
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  have hω : ContDiff ℝ 2 omega :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (hΩ (x : ℂ) (by simpa using hε)).re_ofReal.contDiffAt
  have hBe₂ : ContDiff ℝ 2 Be :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (hBe (x : ℂ) (by simpa using hε)).re_ofReal.contDiffAt
  have hω' : ContDiff ℝ 1 (deriv omega) := hω.deriv'
  have hBe' : ContDiff ℝ 1 (deriv Be) := hBe₂.deriv'
  have hfirst (s x : ℝ) :
      deriv (extendedCylinderPsi s) x = -6 * deriv omega x - 2 * (s - 1) * deriv Be x := by
    have hωd := (hω.differentiable (by norm_num) x).hasDerivAt
    have hBed := (hBe₂.differentiable (by norm_num) x).hasDerivAt
    have hcap := (hasDerivAt_const x (1 : ℝ)).sub (hωd.const_mul (6 : ℝ))
    have hstr := ((hasDerivAt_const x (1 : ℝ)).sub hBed).const_mul (2 * (s - 1))
    calc
      _ = (0 - 6 * deriv omega x) + 2 * (s - 1) * (0 - deriv Be x) :=
        (hcap.add hstr).deriv
      _ = _ := by ring
  have hsecond (p : ℝ × ℝ) : deriv (deriv (extendedCylinderPsi p.1)) p.2 =
      -6 * deriv (deriv omega) p.2 - 2 * (p.1 - 1) * deriv (deriv Be) p.2 := by
    rw [show deriv (extendedCylinderPsi p.1) =
      (fun x => -6 * deriv omega x - 2 * (p.1 - 1) * deriv Be x) from funext (hfirst p.1)]
    exact (((hω'.differentiable_one p.2).hasDerivAt.const_mul (-6 : ℝ)).sub
      ((hBe'.differentiable_one p.2).hasDerivAt.const_mul (2 * (p.1 - 1)))).deriv
  rw [show (fun p : ℝ × ℝ => deriv (deriv (extendedCylinderPsi p.1)) p.2) =
      (fun p : ℝ × ℝ => -6 * deriv (deriv omega) p.2 - 2 * (p.1 - 1) * deriv (deriv Be) p.2)
      from funext hsecond]
  exact (continuous_const.mul (hω'.continuous_deriv_one.comp continuous_snd)).sub
    ((continuous_const.mul (continuous_fst.sub continuous_const)).mul
      (hBe'.continuous_deriv_one.comp continuous_snd))

theorem integratedCylinderPhase_deriv_hasDerivAt (h : PhaseCoefficients μ a r θ R) (k : ℝ) :
    Integrable (fun t => a t * (r t ^ 2 * deriv (deriv (extendedCylinderPsi (θ t))) (r t * k))) μ ∧
    HasDerivAt (deriv (integratedCylinderPhase μ a r θ))
      (∫ t, a t * (r t ^ 2 * deriv (deriv (extendedCylinderPsi (θ t))) (r t * k)) ∂μ) k := by
  let F : ℝ → T → ℝ := fun x t => a t * (r t * deriv (extendedCylinderPsi (θ t)) (r t * x))
  let F' : ℝ → T → ℝ := fun x t =>
    a t * (r t ^ 2 * deriv (deriv (extendedCylinderPsi (θ t))) (r t * x))
  let K := Icc (0 : ℝ) (3 / 2) ×ˢ Icc (-(R * (|k| + 1))) (R * (|k| + 1))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuous_deriv₂_extendedCylinderPsi.continuousOn
  rw [show deriv (integratedCylinderPhase μ a r θ) = (fun x => ∫ t, F x t ∂μ)
    from funext (fun x => (integratedCylinderPhase_hasDerivAt h x).2.deriv)]
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun t => ‖a t‖ * (R ^ 2 * max C 0))
    (Metric.ball_mem_nhds k (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun x => (integratedCylinderPhase_hasDerivAt h x).1.aestronglyMeasurable)
    (integratedCylinderPhase_hasDerivAt h k).1 ?_ ?_
    (h.weight_integrable.norm.mul_const (R ^ 2 * max C 0)) ?_
  · exact (h.weight_integrable.aemeasurable.mul ((h.radius_measurable.pow_const (2 : ℕ)).mul
      (continuous_deriv₂_extendedCylinderPsi.measurable.comp_aemeasurable
        (h.tension_measurable.prodMk (h.radius_measurable.mul_const k))))).aestronglyMeasurable
  · filter_upwards [h.radius_pos, h.radius_le, h.tension_mem] with t hrt hrR hθt
    intro x hx
    have hdist : |x - k| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
    have hxbound : |x| ≤ |k| + 1 := calc
      |x| = |(x - k) + k| := by rw [sub_add_cancel]
      _ ≤ |x - k| + |k| := abs_add_le _ _
      _ ≤ |k| + 1 := by linarith
    have hscaled : |r t * x| ≤ R * (|k| + 1) := by
      rw [abs_mul, abs_of_pos hrt]
      exact mul_le_mul hrR hxbound (abs_nonneg _) h.bound_nonneg
    have hpoint : (θ t, r t * x) ∈ K := ⟨hθt, abs_le.mp hscaled⟩
    have hKC : ‖deriv (deriv (extendedCylinderPsi (θ t))) (r t * x)‖ ≤ max C 0 :=
      (hC (θ t, r t * x) hpoint).trans (le_max_left C 0)
    have hr₂ : r t ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hrt.le h.bound_nonneg).mpr hrR
    simp only [F', norm_mul, Real.norm_of_nonneg (sq_nonneg (r t))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hr₂ hKC (norm_nonneg _) (sq_nonneg _)) (norm_nonneg _)
  · exact Eventually.of_forall fun t x _ => by
      have hψ := (analyticAt_extendedCylinderPsi (θ t) (r t * x)).deriv.differentiableAt.hasDerivAt
      have hd := ((hasDerivAt_id x).const_mul (r t))
      refine (((hψ.comp x hd).const_mul (r t)).const_mul (a t)).congr_deriv ?_
      simp only [F', mul_one]
      ring

theorem integratedCylinderPhase_secondDeriv_eq (h : PhaseCoefficients μ a r θ R) (k : ℝ) :
    deriv (deriv (integratedCylinderPhase μ a r θ)) k =
      ∫ t, a t * (r t ^ 2 * deriv (deriv (extendedCylinderPsi (θ t))) (r t * k)) ∂μ :=
  (integratedCylinderPhase_deriv_hasDerivAt h k).2.deriv

end

end DropFormation.Manuscript.AppD.Lemma01PropagatorAnalytic
