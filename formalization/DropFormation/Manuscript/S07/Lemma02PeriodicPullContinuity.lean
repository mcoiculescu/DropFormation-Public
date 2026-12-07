import DropFormation.Manuscript.AppA.Lemma01PeriodicMeanField
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
The quotient rotations are strongly continuous in the physical `L²` spaces.
Joint continuity on a compact set containing the tube gives uniform convergence
for bounded continuous data. Contractivity and density transfer the estimate to
the physical equivalence classes.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicPullContinuity

open Function MeasureTheory Set
open scoped ENNReal

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

section CompactParameter

variable {G X E : Type*} [PseudoMetricSpace G] [CompactSpace G]
  [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]

set_option maxHeartbeats 1000000 in
/-- A contractive `L²` pull with jointly continuous spatial and target actions
has continuous orbits when the underlying finite measure is carried by a
compact set. -/
theorem continuous_lpPull_orbit {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {K : Set X} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (g : G → X → X) (hg : Continuous (fun p : G × X ↦ g p.1 p.2))
    (hgμ : ∀ t, MeasurePreserving (g t) μ μ)
    (H : G → E → E) (hH : Continuous (fun p : G × E ↦ H p.1 p.2))
    (T : G → Lp E 2 μ →L[ℝ] Lp E 2 μ) (hT : ∀ t v, ‖T t v‖ ≤ ‖v‖)
    (hRep : ∀ t v, T t v =ᵐ[μ] fun x ↦ H t (v (g t x))) (u : Lp E 2 μ) :
    Continuous (fun t ↦ T t u) := by
  let J := BoundedContinuousFunction.toLp (E := E) 2 μ ℝ
  have hDense : DenseRange J := BoundedContinuousFunction.toLp_denseRange E μ ℝ (by norm_num)
  have hBC : ∀ v : BoundedContinuousFunction X E, Continuous (fun t ↦ T t (J v)) := by
    intro v
    let F : G × X → E := fun p ↦ H p.1 (v (g p.1 p.2))
    have hF : Continuous F := hH.comp (continuous_fst.prodMk (v.continuous.comp hg))
    have hU := (isCompact_univ.prod hK).uniformContinuousOn_of_continuous hF.continuousOn
    have hClass (t : G) : T t (J v) =ᵐ[μ] fun x ↦ F (t, x) :=
      (hRep t (J v)).trans (((hgμ t).quasiMeasurePreserving.ae_eq_comp
        (BoundedContinuousFunction.coeFn_toLp 2 μ ℝ v)).fun_comp (H t))
    let C : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
    have hC : 0 ≤ C := Real.rpow_nonneg (NNReal.coe_nonneg _) _
    apply Metric.continuous_iff.2
    intro t ε hε
    let e : ℝ := (ε / 2) / (C + 1)
    have he : 0 < e := div_pos (half_pos hε) (by linarith)
    obtain ⟨δ, hδ, hUniform⟩ := Metric.uniformContinuousOn_iff.mp hU e he
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    rw [dist_eq_norm]
    have hAE : ∀ᵐ x ∂μ, ‖(T s (J v) - T t (J v)) x‖ ≤ e := by
      filter_upwards [hμ, hClass s, hClass t, Lp.coeFn_sub (T s (J v)) (T t (J v))] with
        x hx hsx htx hSub
      rw [hSub]
      change ‖T s (J v) x - T t (J v) x‖ ≤ e
      rw [hsx, htx, ← dist_eq_norm]
      exact (hUniform (s, x) ⟨mem_univ _, hx⟩ (t, x) ⟨mem_univ _, hx⟩
        (by simpa [Prod.dist_eq] using hs)).le
    refine (Lp.norm_le_of_ae_bound he.le hAE).trans_lt ?_
    change C * e < ε
    have hCe : (C + 1) * e = ε / 2 := by
      dsimp [e]
      field_simp
    nlinarith only [hCe, he.le, hε]
  have hDist (t : G) (v w : Lp E 2 μ) : dist (T t v) (T t w) ≤ dist v w := by
    simpa only [dist_eq_norm, map_sub] using hT t (v - w)
  apply Metric.continuous_iff.2
  intro t ε hε
  obtain ⟨v, hv⟩ := hDense.exists_dist_lt u (show 0 < ε / 3 by linarith)
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuous_iff.mp (hBC v) t (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have h0 := hDist s u (J v)
  have h1 := hClose s hs
  have h2 := hDist t (J v) u
  rw [dist_comm (J v) u] at h2
  linarith only [dist_triangle4 (T s u) (T s (J v)) (T t (J v)) (T t u), h0, h1, h2, hv]

end CompactParameter

open AppA.Lemma01PeriodicMeanField

set_option maxHeartbeats 900000 in
/-- Specialization to the entire physical quotient tube over one axial period. -/
theorem continuous_periodicLpPull_orbit {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) {G E : Type*} [PseudoMetricSpace G] [CompactSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    (g : G → PeriodicSpace L → PeriodicSpace L)
    (hg : Continuous (fun p : G × PeriodicSpace L ↦ g p.1 p.2))
    (hgμ : ∀ t, MeasurePreserving (g t) (volume.restrict (tube h)) (volume.restrict (tube h)))
    (H : G → E → E) (hH : Continuous (fun p : G × E ↦ H p.1 p.2))
    (T : G → Lp E 2 (volume.restrict (tube h)) →L[ℝ] Lp E 2 (volume.restrict (tube h)))
    (hT : ∀ t v, ‖T t v‖ ≤ ‖v‖)
    (hRep : ∀ t v, T t v =ᵐ[volume.restrict (tube h)] fun x ↦ H t (v (g t x)))
    (u : Lp E 2 (volume.restrict (tube h))) : Continuous (fun t ↦ T t u) := by
  let μ := volume.restrict (tube h)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict_periodicTube hc
  let : μ.WeaklyRegular := Measure.WeaklyRegular.restrict_of_measure_ne_top
    (isFiniteMeasure_restrict.mp (isFiniteMeasure_restrict_periodicTube hc))
  obtain ⟨M, hM⟩ := (isCompact_range hc).bddAbove
  let K : Set (PeriodicSpace L) := Metric.closedBall (0 : Transverse) M ×ˢ univ
  have hK : IsCompact K := (isCompact_closedBall (0 : Transverse) M).prod isCompact_univ
  have hμ : ∀ᵐ x ∂μ, x ∈ K := by
    filter_upwards [ae_restrict_mem (isOpen_tube hc).measurableSet] with x hx
    refine ⟨?_, mem_univ _⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (show ‖x.1‖ < h x.2 from hx).le.trans (hM (mem_range_self x.2))
  exact continuous_lpPull_orbit hK hμ g hg hgμ H hH T hT hRep u

end

end DropFormation.Manuscript.S07.Lemma02PeriodicPullContinuity
