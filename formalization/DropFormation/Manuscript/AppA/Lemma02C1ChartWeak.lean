import DropFormation.Manuscript.AppA.Lemma02ChartMeasure
import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppA.Lemma03LocalizedDensity
import DropFormation.Manuscript.AppA.Lemma03WeakClosure
import DropFormation.Manuscript.AppA.Lemma03WeakCutoff

/-!
# Weak derivatives in C¹ charts

The argument localizes at the image of the test support, as in the graph shear
transport. Smooth approximation and the classical chain rule give the weak
identity by the inverse Jacobian and derivative bounds on the localized patch.
-/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma02C1ChartWeak

open Lemma01Piola Lemma02ChartMeasure Lemma03EndExtension Lemma03LocalMollify
  Lemma03LocalizedDensity Lemma03WeakClosure Lemma03WeakCutoff Lemma03WeakExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative field in reference coordinates is the ordinary pullback
composed with the derivative of the chart. -/
noncomputable def chartDerivative (F : Cartesian ≃ₜ Cartesian)
    (D : Cartesian → Cartesian →L[ℝ] E) (x : Cartesian) : Cartesian →L[ℝ] E :=
  (D (F x)).comp (fderiv ℝ F x)

private theorem chartDerivative_sub (F : Cartesian ≃ₜ Cartesian)
    (D A : Cartesian → Cartesian →L[ℝ] E) :
    chartDerivative F D - chartDerivative F A = chartDerivative F (D - A) := by
  funext x
  apply ContinuousLinearMap.ext
  intro e
  simp only [Pi.sub_apply, chartDerivative, _root_.sub_apply,
    ContinuousLinearMap.comp_apply]

/-- The chart derivative has an L² bound given by the derivative norm bound
and the square root of the inverse Jacobian bound. -/
theorem memLp_chartDerivative (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    {B C : ℝ} (hB : ∀ x ∈ F ⁻¹' Ω, ‖fderiv ℝ F x‖ ≤ B)
    (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) {D : Cartesian → Cartesian →L[ℝ] E}
    (hD : MemLp D 2 (volume.restrict Ω)) :
    MemLp (chartDerivative F D) 2 (volume.restrict (F ⁻¹' Ω)) ∧
      eLpNorm (chartDerivative F D) 2 (volume.restrict (F ⁻¹' Ω)) ≤
        (ENNReal.ofReal B * ENNReal.ofReal C ^ (1 / 2 : ℝ)) *
          eLpNorm D 2 (volume.restrict Ω) := by
  let σ := volume.restrict (F ⁻¹' Ω)
  obtain ⟨hPull, hNorm⟩ := memLp_comp_chart F hI hΩ hC hD
  let L := ContinuousLinearMap.compL ℝ Cartesian Cartesian E
  have hL : Continuous (fun p : (Cartesian →L[ℝ] E) × (Cartesian →L[ℝ] Cartesian) => L p.1 p.2) :=
    (L.continuous.comp continuous_fst).clm_apply continuous_snd
  have hComp : AEStronglyMeasurable (chartDerivative F D) σ :=
    hL.comp_aestronglyMeasurable (hPull.aestronglyMeasurable.prodMk
      (hF.continuous_fderiv one_ne_zero).aestronglyMeasurable)
  have hBound : ∀ᵐ x ∂σ, ‖chartDerivative F D x‖ ≤ B * ‖(D ∘ F) x‖ := by
    filter_upwards [ae_restrict_mem (hΩ.preimage F.continuous.measurable)] with x hx
    calc
      _ ≤ ‖D (F x)‖ * ‖fderiv ℝ F x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖D (F x)‖ * B := mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _)
      _ = _ := mul_comm _ _
  refine ⟨hPull.of_le_mul hComp hBound, ?_⟩
  rw [mul_assoc]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hBound 2).trans (mul_le_mul' le_rfl hNorm)

private noncomputable def rate (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))

private theorem rate_pos (n : ℕ) : 0 < rate n := ENNReal.ofReal_pos.mpr (by positivity)

private theorem rate_limit : Tendsto rate atTop (𝓝 0) := by
  unfold rate
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat

private theorem exists_chart_bounds (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω : Set Cartesian} (hΩ : Bornology.IsBounded Ω) :
    ∃ M : ℝ, (∀ x ∈ F ⁻¹' Ω, ‖fderiv ℝ F x‖ ≤ M) ∧
      (∀ y ∈ Ω, jacobian F.symm y ≤ M) := by
  let b := fun y => max ‖fderiv ℝ F (F.symm y)‖ (jacobian F.symm y)
  have hJ : Continuous (jacobian F.symm) :=
    (ContinuousLinearMap.continuous_det.comp (hI.continuous_fderiv one_ne_zero)).abs
  have hb : Continuous b :=
    ((hF.continuous_fderiv one_ne_zero).norm.comp F.symm.continuous).max hJ
  obtain ⟨M, hM⟩ := (hΩ.isCompact_closure.image hb).bddAbove
  refine ⟨M, ?_, fun y hy => (le_max_right _ _).trans (hM ⟨y, subset_closure hy, rfl⟩)⟩
  intro x hx
  have hx' : F x ∈ Ω := hx
  have h : b (F x) ≤ M := hM ⟨F x, subset_closure hx', rfl⟩
  exact (le_max_left _ _).trans (by simpa only [b, F.symm_apply_apply] using h)

variable [CompleteSpace E]

set_option maxHeartbeats 1200000 in
private theorem weakDerivative_chart_local (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω K : Set Cartesian} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : Cartesian → E} {D : Cartesian → Cartesian →L[ℝ] E}
    (hWeak : WeakDerivative volume Ω u D) (hu : MemLp u 2 (volume.restrict Ω))
    (hD : MemLp D 2 (volume.restrict Ω)) (hu₀ : ∀ x ∈ Ω, x ∉ K → u x = 0)
    (hD₀ : ∀ x ∈ Ω, x ∉ K → D x = 0) :
    WeakDerivative volume (F ⁻¹' Ω) (u ∘ F) (chartDerivative F D) := by
  let σ := volume.restrict (F ⁻¹' Ω)
  obtain ⟨M, hDeriv, hJac⟩ := exists_chart_bounds F hF hI hΩb
  have hcover : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ closure Ω, x + s • (0 : Cartesian) ∈ Ω ∪ Kᶜ := by
    intro s _ x _
    by_cases hx : x ∈ K
    · simpa using (Or.inl (hKΩ hx) : x ∈ Ω ∪ Kᶜ)
    · simpa using (Or.inr hx : x ∈ Ω ∪ Kᶜ)
  choose v hv hvC hvErr hDErr using fun n : ℕ =>
    exists_smooth_approximation volume hΩ hΩb hK.isClosed hWeak hu hD hu₀ hD₀
      (0 : Cartesian) one_pos hcover (rate_pos n) (ENNReal.ofReal_ne_top : rate n ≠ ∞)
  have hv₁ (n : ℕ) : ContDiff ℝ 1 (v n) := (hv n).of_le (by simp)
  have hvLp (n : ℕ) : MemLp (v n) 2 (volume.restrict Ω) :=
    (hv n).continuous.memLp_of_hasCompactSupport (hvC n)
  have hELp (n : ℕ) : MemLp (fderiv ℝ (v n)) 2 (volume.restrict Ω) :=
    ((hv₁ n).continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport ((hvC n).fderiv ℝ)
  let w (n : ℕ) := v n ∘ F
  let A (n : ℕ) := chartDerivative F (fderiv ℝ (v n))
  let A₀ := chartDerivative F D
  have hw (n : ℕ) : MemLp (w n) 2 σ := (memLp_comp_chart F hI hΩ.measurableSet hJac (hvLp n)).1
  have hA (n : ℕ) : MemLp (A n) 2 σ :=
    (memLp_chartDerivative F hF hI hΩ.measurableSet hDeriv hJac (hELp n)).1
  have hW (n : ℕ) : WeakDerivative volume (F ⁻¹' Ω) (w n) (A n) := by
    have hEq : fderiv ℝ (w n) = A n := funext fun x =>
      fderiv_comp x ((hv₁ n).differentiable one_ne_zero (F x)) (hF.differentiable one_ne_zero x)
    rw [← hEq]
    exact weakDerivative_fderiv ((hv₁ n).comp hF)
  let J : ℝ≥0∞ := ENNReal.ofReal M ^ (1 / 2 : ℝ)
  have hJtop : J ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hValueLe (n : ℕ) : eLpNorm (w n - u ∘ F) 2 σ ≤ J * rate n := by
    change eLpNorm ((v n - u) ∘ F) 2 σ ≤ _
    exact (memLp_comp_chart F hI hΩ.measurableSet hJac ((hvLp n).sub hu)).2.trans
      (mul_le_mul' le_rfl (hvErr n).le)
  have hDerivLe (n : ℕ) : eLpNorm (A n - A₀) 2 σ ≤ (ENNReal.ofReal M * J) * rate n := by
    change eLpNorm (chartDerivative F (fderiv ℝ (v n)) - chartDerivative F D) 2 σ ≤ _
    rw [chartDerivative_sub]
    exact (memLp_chartDerivative F hF hI hΩ.measurableSet hDeriv hJac ((hELp n).sub hD)).2.trans
      (mul_le_mul' le_rfl (hDErr n).le)
  have hMul (c : ℝ≥0∞) (hc : c ≠ ∞) : Tendsto (fun n => c * rate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := c) rate_limit (Or.inr hc)
  exact weakDerivative_of_tendsto_L2 (memLp_comp_chart F hI hΩ.measurableSet hJac hu).1
    (memLp_chartDerivative F hF hI hΩ.measurableSet hDeriv hJac hD).1 hw hA hW
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hMul J hJtop)
      (fun _ => zero_le) hValueLe)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hMul _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJtop)) (fun _ => zero_le) hDerivLe)

omit [CompleteSpace E] in
private theorem testIntegral_localize {K U V : Set Cartesian} (hKU : K ⊆ U) (hKV : K ⊆ V)
    {f w : Cartesian → E} (hEq : ∀ x, f x = w x) (hZero : ∀ x ∉ K, f x = 0) :
    (∫ x in U, f x) = ∫ x in V, w x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hZero x (fun h => hx (hKU h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      (hEq x).symm.trans (hZero x (fun h => hx (hKV h))))]
  exact integral_congr_ae (Eventually.of_forall hEq)

set_option maxHeartbeats 1200000 in
/-- The weak first derivative transforms by the C¹ chart differential. The chart
bounds needed for a single test follow from compactness of its localized patch. -/
theorem weakDerivative_chart (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {u : Cartesian → E} {D : Cartesian → Cartesian →L[ℝ] E}
    (hWeak : WeakDerivative volume Ω u D) (hu : MemLp u 2 (volume.restrict Ω))
    (hD : MemLp D 2 (volume.restrict Ω)) :
    WeakDerivative volume (F ⁻¹' Ω) (u ∘ F) (chartDerivative F D) := by
  intro e ψ hψ hψc hψΩ
  let K := F '' tsupport ψ
  have hK : IsCompact K := hψc.image F.continuous
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Cartesian)
  let P := Ω ∩ ball (0 : Cartesian) R
  have hP : IsOpen P := hΩ.inter isOpen_ball
  have hPb : Bornology.IsBounded P := isBounded_ball.subset inter_subset_right
  have hKP : K ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hψΩ hx, hR ⟨x, hx, rfl⟩⟩
  have hψP : tsupport ψ ⊆ F ⁻¹' P := fun x hx => hKP ⟨x, hx, rfl⟩
  obtain ⟨χ, hχ, hχc, hχP, hχK⟩ := exists_cutoff hK hP hKP
  let v : Cartesian → E := fun x => χ x • u x
  let A := cutoffDerivative χ u D
  have hMeas := Measure.restrict_mono_set volume (inter_subset_left : P ⊆ Ω)
  have huP := hu.mono_measure hMeas
  have hDP := hD.mono_measure hMeas
  have hWeakP : WeakDerivative volume P u D := weakDerivative_restrict inter_subset_left hWeak
  have hCut : WeakDerivative volume P v A := weakDerivative_smul hχ hWeakP huP hDP
  obtain ⟨hv, hA⟩ := memLp_cutoff_pair (hχ.of_le (by simp)) hχc huP hDP
  have hv₀ (x : Cartesian) (_ : x ∈ P) (hx : x ∉ tsupport χ) : v x = 0 := by
    simp [v, image_eq_zero_of_notMem_tsupport hx]
  have hA₀ (x : Cartesian) (_ : x ∈ P) (hx : x ∉ tsupport χ) : A x = 0 :=
    cutoffDerivative_eq_zero_of_notMem_tsupport u D hx
  have hLoc := weakDerivative_chart_local F hF hI hP hPb hχc hχP hCut hv hA hv₀ hA₀
    e ψ hψ hψc hψP
  have hZeroL (x : Cartesian) (hx : x ∉ tsupport ψ) : fderiv ℝ ψ x e • u (F x) = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hx, _root_.zero_apply, zero_smul]
  have hZeroR (x : Cartesian) (hx : x ∉ tsupport ψ) : ψ x • chartDerivative F D x e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hEqL (x : Cartesian) : fderiv ℝ ψ x e • u (F x) = fderiv ℝ ψ x e • v (F x) := by
    by_cases hx : x ∈ tsupport ψ
    · have hOne : χ =ᶠ[𝓝 (F x)] (fun _ => 1) := hχK _ ⟨x, hx, rfl⟩
      simp [v, hOne.eq_of_nhds]
    · rw [fderiv_of_notMem_tsupport ℝ hx, _root_.zero_apply, zero_smul, zero_smul]
  have hEqR (x : Cartesian) : ψ x • chartDerivative F D x e = ψ x • chartDerivative F A x e := by
    by_cases hx : x ∈ tsupport ψ
    · have hOne : χ =ᶠ[𝓝 (F x)] (fun _ => 1) := hχK _ ⟨x, hx, rfl⟩
      have hDA : A (F x) = D (F x) := cutoffDerivative_eq_of_eventuallyEq_one u D hOne
      simp only [chartDerivative, hDA]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
  change (∫ x in F ⁻¹' Ω, fderiv ℝ ψ x e • u (F x)) =
    -(∫ x in F ⁻¹' Ω, ψ x • chartDerivative F D x e)
  rw [testIntegral_localize hψΩ hψP hEqL hZeroL, testIntegral_localize hψΩ hψP hEqR hZeroR]
  exact hLoc

end DropFormation.Manuscript.AppA.Lemma02C1ChartWeak
