import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# The moving endpoint in Proposition 4.2

The short integral from the reference time to the current time has the
diagonal value of its integrand as derivative at the reference time.
-/

namespace DropFormation.Manuscript.S04.Prop02MovingEndpoint

open Filter MeasureTheory Set
open scoped Topology

theorem hasDerivAt_moving_endpoint {G : ℝ × ℝ → ℝ} {σ : ℝ}
    (hG : ContinuousAt G (σ, σ))
    (hInt : ∀ᶠ t in 𝓝 σ, IntervalIntegrable (fun r => G (t, r)) volume σ t) :
    HasDerivAt (fun t => ∫ r in σ..t, G (t, r)) (G (σ, σ)) σ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨d, hd, hNear⟩ := Metric.continuousAt_iff.mp hG ε hε
  filter_upwards [Metric.ball_mem_nhds σ hd, hInt] with t ht hIntt
  simp only [intervalIntegral.integral_same, sub_zero]
  rw [← intervalIntegral.integral_const, ← intervalIntegral.integral_sub hIntt intervalIntegrable_const,
    Real.norm_eq_abs (t - σ)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  have ht' : dist t σ < d := ht
  have hr' : dist r σ ≤ dist t σ := by
    rw [dist_comm r σ, dist_comm t σ]
    exact Real.dist_left_le_of_mem_uIcc (uIoc_subset_uIcc hr)
  have hPair : dist (t, r) (σ, σ) < d := by
    rw [Prod.dist_eq]
    exact max_lt ht' (hr'.trans_lt ht')
  rw [← dist_eq_norm]
  exact (hNear hPair).le

theorem hasDerivAt_moving_endpoint_of_continuous {G : ℝ × ℝ → ℝ} (hG : Continuous G) (σ : ℝ) :
    HasDerivAt (fun t => ∫ r in σ..t, G (t, r)) (G (σ, σ)) σ := by
  apply hasDerivAt_moving_endpoint hG.continuousAt
  exact Eventually.of_forall fun t =>
    (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable σ t

theorem hasDerivAt_moving_endpoint_of_pos {G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun t => ∫ r in σ..t, G (t, r)) (G (σ, σ)) σ := by
  have hOpen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  apply hasDerivAt_moving_endpoint (hG.continuousAt (hOpen.mem_nhds ⟨hσ, hσ⟩))
  filter_upwards [lt_mem_nhds hσ] with t ht
  have hMap : MapsTo (fun r => (t, r)) (uIcc σ t) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    fun r hr => ⟨ht, (lt_min hσ ht).trans_le hr.1⟩
  exact (hG.comp (continuous_const.prodMk continuous_id).continuousOn hMap).intervalIntegrable

end DropFormation.Manuscript.S04.Prop02MovingEndpoint
