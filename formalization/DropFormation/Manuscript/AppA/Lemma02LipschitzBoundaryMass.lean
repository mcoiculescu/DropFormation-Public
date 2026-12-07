import DropFormation.Manuscript.AppA.Lemma02LipschitzFiber
import DropFormation.Manuscript.AppA.Lemma03WeakGraphTrace

/-!
The (L^2) mass in a thin boundary column is bounded by its width times
the (H^1) energy in a fixed thicker column. The graph enters only as
a continuous vertical translation. The proof differentiates the field
in the inward vertical coordinate.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma02LipschitzBoundaryMass

open Lemma02LipschitzFiber Lemma03GraphChart Lemma03LocalizedDensity Lemma03LocalMollify
open Lemma03WeakCutoff Lemma03WeakExtension Lemma03WeakGraphTrace

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The inward column with base (U) and width (R). -/
def boundaryColumn (g : X → ℝ) (U : Set X) (R : ℝ) : Set (X × ℝ) :=
  Prod.fst ⁻¹' U ∩ graphCollar g R

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] in
theorem boundaryColumn_mono {g : X → ℝ} {U : Set X} {δ R : ℝ} (hδR : δ ≤ R) :
    boundaryColumn g U δ ⊆ boundaryColumn g U R :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans hδR⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
theorem measurePreserving_boundaryColumn (μ : Measure X) [SFinite μ]
    {g : X → ℝ} (hg : Measurable g) (U : Set X) (R : ℝ) :
    MeasurePreserving (graphShear hg) ((μ.restrict U).prod (volume.restrict (Ioc 0 R)))
      ((μ.prod volume).restrict (boundaryColumn g U R)) := by
  simpa only [boundaryColumn, Measure.restrict_prod_eq_prod_univ, Set.prod_univ,
    Measure.restrict_restrict (measurableSet_graphCollar hg R), inter_comm (graphCollar g R)] using
    graphShear_collar_measurePreserving (μ.restrict U) hg R

set_option maxHeartbeats 1400000 in
omit [CompleteSpace F] in
/-- The one-dimensional estimate integrated over the base of a graph column. -/
theorem smooth_boundary_mass (μ : Measure X) [μ.IsAddHaarMeasure]
    {g : X → ℝ} (hg : Continuous g) (U : Set X) {δ R : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hδR : δ ≤ R / 2)
    {w : (X × ℝ) → F} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) :
    (∫ p in boundaryColumn g U δ, ‖w p‖ ^ 2 ∂μ.prod volume) ≤
      δ * ((2 / R + 1) * (∫ p in boundaryColumn g U R, ‖w p‖ ^ 2 ∂μ.prod volume) +
        (∫ p in boundaryColumn g U R, ‖fderiv ℝ w p‖ ^ 2 ∂μ.prod volume)) := by
  let φ := graphShear hg.measurable
  let v := w ∘ φ
  let D := fderiv ℝ w ∘ φ
  let d (p : X × ℝ) := D p (0, 1)
  let κ := μ.restrict U
  let τ (r : ℝ) := volume.restrict (Ioc 0 r)
  have hPres (r : ℝ) := measurePreserving_boundaryColumn μ hg.measurable U r
  have hvMem (r : ℝ) : MemLp v 2 (κ.prod (τ r)) :=
    ((hw.continuous.memLp_of_hasCompactSupport hwc).restrict _).comp_measurePreserving (hPres r)
  have hDC : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  have hDMem (r : ℝ) : MemLp D 2 (κ.prod (τ r)) :=
    ((hDC.memLp_of_hasCompactSupport (hwc.fderiv ℝ)).restrict _).comp_measurePreserving (hPres r)
  have hAv (r : ℝ) : Integrable (fun p => ‖v p‖ ^ 2) (κ.prod (τ r)) :=
    (memLp_two_iff_integrable_sq_norm (hvMem r).aestronglyMeasurable).1 (hvMem r)
  have hAD : Integrable (fun p => ‖D p‖ ^ 2) (κ.prod (τ R)) :=
    (memLp_two_iff_integrable_sq_norm (hDMem R).aestronglyMeasurable).1 (hDMem R)
  have hDeriv (x : X) (t : ℝ) : HasDerivAt (fun s => v (x, s)) (d (x, t)) t := by
    have hcurve : HasDerivAt (fun s : ℝ => (x, g x + s)) ((0, 1) : X × ℝ) t := by
      simpa only [zero_add, Pi.add_apply, id_eq] using
        (hasDerivAt_const t x).prodMk ((hasDerivAt_const t (g x)).add (hasDerivAt_id t))
    exact (hw.differentiable_one (φ (x, t))).hasFDerivAt.comp_hasDerivAt t hcurve
  have hCSlice (x : X) : Continuous (fun t : ℝ => D (x, t)) := by
    have hc : Continuous (fun t : ℝ => g x + t) := continuous_const_add (g x)
    exact hDC.comp (continuous_const.prodMk hc)
  have hPoint (x : X) :
      (∫ t, ‖v (x, t)‖ ^ 2 ∂τ δ) ≤
        δ * ((2 / R + 1) * (∫ t, ‖v (x, t)‖ ^ 2 ∂τ R) +
          (∫ t, ‖D (x, t)‖ ^ 2 ∂τ R)) := by
    have hd : Continuous (fun t : ℝ => d (x, t)) :=
      (ContinuousLinearMap.apply ℝ F ((0, 1) : X × ℝ)).continuous.comp (hCSlice x)
    have hN (t : ℝ) : ‖d (x, t)‖ ≤ ‖D (x, t)‖ := by
      simpa [d, Prod.norm_def] using (D (x, t)).le_opNorm ((0, 1) : X × ℝ)
    have hDr : (∫ t in 0..R, ‖d (x, t)‖ ^ 2) ≤ ∫ t in 0..R, ‖D (x, t)‖ ^ 2 := by
      exact intervalIntegral.integral_mono hR.le ((hd.norm.pow 2).intervalIntegrable 0 R)
        (((hCSlice x).norm.pow 2).intervalIntegrable 0 R)
        (fun t => pow_le_pow_left₀ (norm_nonneg _) (hN t) 2)
    have hBound := (fibre_mass_le hR hδ hδR (hDeriv x) hd).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hDr) hδ)
    simpa only [τ, intervalIntegral.integral_of_le hδ, intervalIntegral.integral_of_le hR.le] using hBound
  have hI (r : ℝ) : (∫ p, ‖v p‖ ^ 2 ∂κ.prod (τ r)) =
      ∫ p in boundaryColumn g U r, ‖w p‖ ^ 2 ∂μ.prod volume :=
    (hPres r).integral_comp' (fun p => ‖w p‖ ^ 2)
  have hID : (∫ p, ‖D p‖ ^ 2 ∂κ.prod (τ R)) =
      ∫ p in boundaryColumn g U R, ‖fderiv ℝ w p‖ ^ 2 ∂μ.prod volume :=
    (hPres R).integral_comp' (fun p => ‖fderiv ℝ w p‖ ^ 2)
  have hIR := (hAv R).integral_prod_left.const_mul (2 / R + 1)
  have hRight := (hIR.add hAD.integral_prod_left).const_mul δ
  calc
    _ = ∫ x, ∫ t, ‖v (x, t)‖ ^ 2 ∂τ δ ∂κ := by rw [← hI δ, integral_prod _ (hAv δ)]
    _ ≤ ∫ x, δ * ((2 / R + 1) * (∫ t, ‖v (x, t)‖ ^ 2 ∂τ R) +
        (∫ t, ‖D (x, t)‖ ^ 2 ∂τ R)) ∂κ :=
      integral_mono (hAv δ).integral_prod_left hRight hPoint
    _ = _ := by
      rw [integral_const_mul, integral_add hIR hAD.integral_prod_left, integral_const_mul,
        ← integral_prod _ (hAv R), ← integral_prod _ hAD, hI R, hID]

private noncomputable def approximationBudget (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))

private theorem tendsto_approximationBudget : Tendsto approximationBudget atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0)
  simpa [Function.comp_def, one_div] using
    (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat

private theorem tendsto_eLpNorm_of_error {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    {ν : Measure Z} {u : Z → E} {v : ℕ → Z → E} (hu : MemLp u 2 ν)
    (hv : ∀ n, MemLp (v n) 2 ν)
    (hErr : ∀ n, eLpNorm (v n - u) 2 ν ≤ approximationBudget n) :
    Tendsto (fun n => (eLpNorm (v n) 2 ν).toReal) atTop (𝓝 ((eLpNorm u 2 ν).toReal)) := by
  have h : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hu.toLp u)) := by
    apply tendsto_iff_edist_tendsto_0.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_approximationBudget
      (fun _ => zero_le) ?_
    intro n
    change edist ((hv n).toLp (v n)) (hu.toLp u) ≤ approximationBudget n
    rw [Lp.edist_toLp_toLp]
    exact hErr n
  simpa only [Function.comp_def, Lp.norm_toLp] using (continuous_norm.tendsto (hu.toLp u)).comp h

private theorem eLpNorm_sq_eq_integral {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    {ν : Measure Z} {u : Z → E} (hu : MemLp u 2 ν) :
    (eLpNorm u 2 ν).toReal ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂ν := by
  have h : (eLpNorm u 2 ν).toReal = Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂ν) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) hu]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  rw [h, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

set_option maxHeartbeats 1800000 in
/-- The thin-layer (L^2) estimate for an arbitrary weak (H^1) pair.
The closure of the thick column lies inside the ambient graph patch,
so a fixed smooth cutoff may be chosen equal to one on the column. -/
theorem weak_boundary_mass (μ : Measure X) [μ.IsAddHaarMeasure]
    {g : X → ℝ} (hg : Continuous g) {U : Set X} (hU : MeasurableSet U) {δ R : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hδR : δ ≤ R / 2)
    {P : Set (X × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hColumnCompact : IsCompact (closure (boundaryColumn g U R)))
    (hColumnInPatch : closure (boundaryColumn g U R) ⊆ P)
    {u : (X × ℝ) → F} {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hWeak : WeakDerivative (μ.prod volume) (graphPatch g P) u D)
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphPatch g P)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphPatch g P))) :
    let νδ := (μ.prod volume).restrict (boundaryColumn g U δ)
    let νR := (μ.prod volume).restrict (boundaryColumn g U R)
    (eLpNorm u 2 νδ).toReal ^ 2 ≤
      δ * ((2 / R + 1) * (eLpNorm u 2 νR).toReal ^ 2 + (eLpNorm D 2 νR).toReal ^ 2) := by
  dsimp only
  let ν : Measure (X × ℝ) := μ.prod volume
  let Ω := graphPatch g P
  let K := closure (boundaryColumn g U R)
  let νδ := ν.restrict (boundaryColumn g U δ)
  let νR := ν.restrict (boundaryColumn g U R)
  have hΩ : IsOpen Ω := (isOpen_lt (hg.comp continuous_fst) continuous_snd).inter hP
  have hΩb : Bornology.IsBounded Ω := hPb.subset inter_subset_right
  have hδR' : δ ≤ R := hδR.trans (by linarith only [hR])
  have hsubR : boundaryColumn g U R ⊆ Ω := fun p hp =>
    ⟨sub_pos.mp hp.2.1, hColumnInPatch (subset_closure hp)⟩
  have hsubδ : boundaryColumn g U δ ⊆ Ω := (boundaryColumn_mono hδR').trans hsubR
  have hKδ : boundaryColumn g U δ ⊆ K :=
    (boundaryColumn_mono hδR').trans subset_closure
  have hKR : boundaryColumn g U R ⊆ K := subset_closure
  have hMeas (r : ℝ) : MeasurableSet (boundaryColumn g U r) :=
    (hU.preimage measurable_fst).inter (measurableSet_graphCollar hg.measurable r)
  obtain ⟨χ, hχ, hχc, hχP, hχOne⟩ := exists_cutoff hColumnCompact hP hColumnInPatch
  let uχ : (X × ℝ) → F := fun p => χ p • u p
  let Dχ := cutoffDerivative χ u D
  have hWχ : WeakDerivative ν Ω uχ Dχ := weakDerivative_smul hχ hWeak hu hD
  obtain ⟨huχ, hDχ⟩ := memLp_cutoff_pair (hχ.of_le (by simp)) hχc hu hD
  have hCover : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ p ∈ closure Ω,
      p + s • ((0, 1) : X × ℝ) ∈ Ω ∪ (tsupport χ)ᶜ :=
    fun _ hs _ hp => graph_inward_cover hg hχP hs.1 hp
  have huχ0 : ∀ p ∈ Ω, p ∉ tsupport χ → uχ p = 0 := by
    intro p _ hp
    simp [uχ, image_eq_zero_of_notMem_tsupport hp]
  have hDχ0 : ∀ p ∈ Ω, p ∉ tsupport χ → Dχ p = 0 :=
    fun _ _ hp => cutoffDerivative_eq_zero_of_notMem_tsupport u D hp
  have hBudget (n : ℕ) : 0 < approximationBudget n := by
    change 0 < ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))
    exact ENNReal.ofReal_pos.mpr (by positivity)
  choose w hw hwc hwu hwD using fun n : ℕ =>
    exists_smooth_approximation ν hΩ hΩb (isClosed_tsupport χ) hWχ huχ hDχ huχ0 hDχ0
      ((0, 1) : X × ℝ) one_pos hCover (hBudget n) ENNReal.ofReal_ne_top
  have hw1 (n : ℕ) : ContDiff ℝ 1 (w n) := (hw n).of_le (by simp)
  have hVmem (r : ℝ) (n : ℕ) : MemLp (w n) 2 (ν.restrict (boundaryColumn g U r)) :=
    (hw n).continuous.memLp_of_hasCompactSupport (hwc n)
  have hGradmem (r : ℝ) (n : ℕ) : MemLp (fderiv ℝ (w n)) 2 (ν.restrict (boundaryColumn g U r)) :=
    ((hw1 n).continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hwc n).fderiv ℝ)
  have hValue (r : ℝ) (hKr : boundaryColumn g U r ⊆ K) :
      u =ᵐ[ν.restrict (boundaryColumn g U r)] uχ := by
    refine ae_restrict_of_forall_mem (hMeas r) fun p hp => ?_
    change u p = χ p • u p
    have hpOne : χ =ᶠ[𝓝 p] (fun _ => 1) := hχOne p (hKr hp)
    rw [hpOne.eq_of_nhds, one_smul]
  have hGradEq : D =ᵐ[νR] Dχ :=
    ae_restrict_of_forall_mem (hMeas R) fun p hp =>
      (cutoffDerivative_eq_of_eventuallyEq_one u D (hχOne p (hKR hp))).symm
  have hValueErr (r : ℝ) (hKr : boundaryColumn g U r ⊆ K)
      (hsubr : boundaryColumn g U r ⊆ Ω) (n : ℕ) :
      eLpNorm (w n - u) 2 (ν.restrict (boundaryColumn g U r)) ≤ approximationBudget n := by
    rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub (hValue r hKr))]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hsubr)).trans (hwu n).le
  have hGradErr (n : ℕ) :
      eLpNorm (fderiv ℝ (w n) - D) 2 νR ≤ approximationBudget n := by
    rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub hGradEq)]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hsubR)).trans (hwD n).le
  have hVδ := tendsto_eLpNorm_of_error (hu.mono_measure (Measure.restrict_mono_set _ hsubδ))
    (hVmem δ) (hValueErr δ hKδ hsubδ)
  have hVR := tendsto_eLpNorm_of_error (hu.mono_measure (Measure.restrict_mono_set _ hsubR))
    (hVmem R) (hValueErr R hKR hsubR)
  have hGR := tendsto_eLpNorm_of_error (hD.mono_measure (Measure.restrict_mono_set _ hsubR))
    (hGradmem R) hGradErr
  refine le_of_tendsto_of_tendsto' (hVδ.pow 2)
    (((hVR.pow 2).const_mul (2 / R + 1)).add (hGR.pow 2) |>.const_mul δ) (fun n => ?_)
  rw [eLpNorm_sq_eq_integral (hVmem δ n), eLpNorm_sq_eq_integral (hVmem R n),
    eLpNorm_sq_eq_integral (hGradmem R n)]
  exact smooth_boundary_mass μ hg U hR hδ hδR (hw1 n) (hwc n)

end DropFormation.Manuscript.AppA.Lemma02LipschitzBoundaryMass
