import DropFormation.Manuscript.S08.BootstrapContinuationInverse
import DropFormation.Manuscript.S08.BootstrapContinuationScalar
import DropFormation.Manuscript.S08.ChartClockAgreement
import Mathlib.Topology.Order.ProjIcc

/-!
# The modulation budget on a reached clock interval

Before the bootstrap has closed, only a compact initial segment of its
logarithmic clock has been reached. The inverse of the physical minimum
clock gives the modulation coefficient on that segment.
-/

namespace DropFormation.Manuscript.AppF.Lemma05BootstrapClock

open Filter Function MeasureTheory Set
open scoped Interval Topology
open DropFormation.Manuscript.S08.BootstrapContinuation (lifespan)
open DropFormation.Manuscript.S08.BootstrapContinuationScalar
open DropFormation.Manuscript.S08.ChartClockAgreement (hasDerivWithinAt_graph_logarithmicTime)
open DropFormation.Manuscript.S08.TerminalMass (logarithmicTime)

/-- The physical clock reaches exactly a closed initial interval on a
compact positive prefix. -/
theorem clock_on_prefix {m : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hm : ContinuousOn m (Icc 0 b)) (hPos : ∀ t ∈ Icc 0 b, 0 < m t) :
    ContinuousOn (logarithmicTime m) (Icc 0 b) ∧
      StrictMonoOn (logarithmicTime m) (Icc 0 b) ∧
      logarithmicTime m '' Icc 0 b = Icc 0 (logarithmicTime m b) := by
  let clamp := projIcc 0 b hb
  let M (t : ℝ) := m (clamp t)
  have hM : Continuous M := hm.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc : Continuous clamp))
    (fun t => (clamp t).property)
  have hMPos (t : ℝ) : 0 < M t := hPos _ (clamp t).property
  have hM_eq (t : ℝ) (ht : t ∈ Icc 0 b) : M t = m t := by
    simp only [M, clamp, projIcc_of_mem hb ht]
  have hClock_eq : EqOn (logarithmicTime m) (logarithmicTime M) (Icc 0 b) := by
    intro t ht
    unfold logarithmicTime
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le ht.1] at hv
    change (6 * m v)⁻¹ = (6 * M v)⁻¹
    rw [hM_eq v ⟨hv.1, hv.2.trans ht.2⟩]
  have hSub : Icc (0 : ℝ) b ⊆ Ico 0 (b + 1) := fun _ ht =>
    ⟨ht.1, ht.2.trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
  have hDer (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivWithinAt (logarithmicTime m) ((6 * m t)⁻¹) (Icc 0 b) t := by
    have h := hasDerivWithinAt_graph_logarithmicTime hM.continuousOn (fun u _ => hMPos u) (hSub ht)
    have h' := (h.mono hSub).congr_of_mem hClock_eq ht
    simpa only [hM_eq t ht] using h'
  have hCont : ContinuousOn (logarithmicTime m) (Icc 0 b) :=
    fun t ht => (hDer t ht).continuousWithinAt
  have hMono : StrictMonoOn (logarithmicTime m) (Icc 0 b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hCont
      (fun t ht => (hDer t (interior_subset ht)).mono interior_subset)
      (fun t ht => inv_pos.mpr (mul_pos (by norm_num) (hPos t (interior_subset ht))))
  refine ⟨hCont, hMono, ?_⟩
  simpa only [logarithmicTime, intervalIntegral.integral_same] using
    hCont.image_Icc_of_monotoneOn hb hMono.monotoneOn

private theorem compactPrefix_subset {T : WithTop ℝ} {b : ℝ} (hb : b ∈ lifespan T) :
    Icc 0 b ⊆ lifespan T :=
  fun _ h => ⟨h.1, (WithTop.coe_le_coe.mpr h.2).trans_lt hb.2⟩

/-- The preterminal inverse for the exact integral clock. Its domain need
not extend to every nonnegative logarithmic time. -/
noncomputable def inverseMinimumClock (T : WithTop ℝ) (m : ℝ → ℝ) : ℝ → ℝ :=
  invFunOn (logarithmicTime m) (lifespan T)

theorem leftInvOn_inverseMinimumClock {T : WithTop ℝ} {m : ℝ → ℝ}
    (hm : ContinuousOn m (lifespan T)) (hPos : ∀ t ∈ lifespan T, 0 < m t) :
    LeftInvOn (inverseMinimumClock T m) (logarithmicTime m) (lifespan T) := by
  have hMono : StrictMonoOn (logarithmicTime m) (lifespan T) := by
    intro x hx y hy hxy
    have hK := compactPrefix_subset hy
    exact (clock_on_prefix hy.1 (hm.mono hK) (fun t ht => hPos t (hK ht))).2.1
      ⟨hx.1, hxy.le⟩ ⟨hy.1, le_rfl⟩ hxy
  exact hMono.injOn.leftInvOn_invFunOn

theorem inverseMinimumClock_on_prefix {T : WithTop ℝ} {m : ℝ → ℝ} {b : ℝ}
    (hb : b ∈ lifespan T) (hm : ContinuousOn m (lifespan T))
    (hPos : ∀ t ∈ lifespan T, 0 < m t) :
    ContinuousOn (inverseMinimumClock T m) (Icc 0 (logarithmicTime m b)) ∧
      MapsTo (inverseMinimumClock T m) (Icc 0 (logarithmicTime m b)) (Icc 0 b) := by
  let σ := logarithmicTime m
  let K := Icc (0 : ℝ) b
  have hK := compactPrefix_subset hb
  obtain ⟨hC, hMono, hImage⟩ := clock_on_prefix hb.1 (hm.mono hK) (fun t ht => hPos t (hK ht))
  have hPair : ContinuousOn (fun p : Unit × ℝ => σ p.2) ((univ : Set Unit) ×ˢ K) :=
    hC.comp' continuous_snd.continuousOn (fun _ h => h.2)
  have hInverse := S08.BootstrapContinuationInverse.continuousOn_invFunOn_signedChart
    (D := (univ : Set Unit)) (K := K) isCompact_univ isCompact_Icc hPair
    (fun _ _ => hMono.injOn)
  have hLeft := leftInvOn_inverseMinimumClock hm hPos
  rw [← hImage]
  have hClockInverse : ContinuousOn (invFunOn σ K) (σ '' K) :=
    hInverse.comp' (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => ⟨mem_univ (), h⟩)
  constructor
  · apply hClockInverse.congr
    rintro _ ⟨t, ht, rfl⟩
    exact (hLeft (hK ht)).trans (hMono.injOn.leftInvOn_invFunOn ht).symm
  · rintro _ ⟨t, ht, rfl⟩
    rwa [hLeft (hK ht)]

/-- The actual logarithmic modulation pulled back from a physical-time
coefficient, restricted by the reached clock interval when used. -/
noncomputable def modulationInLogTime (T : WithTop ℝ) (m M : ℝ → ℝ) : ℝ → ℝ :=
  M ∘ inverseMinimumClock T m

theorem modulationInLogTime_at_clock {T : WithTop ℝ} {m M : ℝ → ℝ}
    (hm : ContinuousOn m (lifespan T)) (hPos : ∀ t ∈ lifespan T, 0 < m t) {t : ℝ}
    (ht : t ∈ lifespan T) : modulationInLogTime T m M (logarithmicTime m t) = M t :=
  congrArg M (leftInvOn_inverseMinimumClock hm hPos ht)

/-- The scalar residual only uses the modulation integral inside the
reached clock interval. A clamped extension serves the continuity proof. -/
theorem continuousOn_scalarResidual_reached {X : Type*} [TopologicalSpace X]
    (ηp μ η₀ εM κT γ₀ a Λbar : ℝ) {D : Set ℝ} {K : Set X} {sMax : ℝ} (hsMax : 0 ≤ sMax)
    {σ p : ℝ → ℝ} {e : ℝ → X → ℝ} {Λhat M₁ : ℝ → ℝ}
    (hσ : ContinuousOn σ D) (hσRange : MapsTo σ D (Icc 0 sMax)) (hp : ContinuousOn p D)
    (he : ContinuousOn (fun z : ℝ × X => e z.1 z.2) (D ×ˢ K))
    (hΛhat : ContinuousOn Λhat D) (hM₁ : ContinuousOn M₁ (Icc 0 sMax)) :
    ContinuousOn (fun z : ℝ × X =>
      scalarResidual ηp μ η₀ εM κT γ₀ a Λbar σ p e Λhat M₁ z.1 z.2) (D ×ˢ K) := by
  let c := projIcc 0 sMax hsMax
  let g (r : ℝ) := M₁ (c r)
  have hg : Continuous g := hM₁.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc : Continuous c)) (fun r => (c r).2)
  have hPrim (u : ℝ) (hu : u ∈ Icc 0 sMax) :
      modulationIntegral M₁ u = modulationIntegral g u := by
    unfold modulationIntegral
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hu.1] at hr
    simp only [g, c, projIcc_of_mem hsMax (show r ∈ Icc 0 sMax from ⟨hr.1, hr.2.trans hu.2⟩)]
  refine (continuousOn_scalarResidual ηp μ η₀ εM κT γ₀ a Λbar hσ
    (fun _ ht => (hσRange ht).1) hp he hΛhat hg.continuousOn).congr (fun z hz => ?_)
  simp only [scalarResidual, hPrim _ (hσRange hz.1)]

end DropFormation.Manuscript.AppF.Lemma05BootstrapClock
