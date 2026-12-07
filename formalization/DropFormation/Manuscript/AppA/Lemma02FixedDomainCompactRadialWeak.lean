import DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationData
import DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactRadialSmooth
import DropFormation.Manuscript.AppA.Lemma03LocalizedDensity
import DropFormation.Manuscript.AppA.Lemma03WeakCutoff
import Mathlib.Analysis.Convex.Star
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The weak radial contrast for interior homothety

A cutoff equal to one near a compact family of radial segments permits
smooth approximation there. An increasing compact exhaustion then gives
the same estimate on the whole open star-convex domain.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactRadialWeak

open Lemma02FixedDomainCompactDilationData Lemma02FixedDomainCompactRadialSmooth
open Lemma03LocalMollify (WeakDerivative)
open Lemma03WeakCutoff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
/-- The weak radial estimate on a measurable set whose radial segments lie
in a compact subset of the weak derivative domain. -/
theorem eLpNorm_radial_sub_le_on_compact {Ω A K : Set Cartesian}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hA : MeasurableSet A)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hRad : ∀ x ∈ A, ‖x‖ ≤ R)
    (hSeg : ∀ s ∈ Icc r 1, ∀ x ∈ A, s • x ∈ K)
    {u : Cartesian → F} {D : Cartesian → Cartesian →L[ℝ] F}
    (hu : MemLp u 2 (volume.restrict Ω)) (hD : MemLp D 2 (volume.restrict Ω))
    (hWeak : WeakDerivative volume Ω u D) :
    eLpNorm (fun x => u x - u (r • x)) 2 (volume.restrict A) ≤
      ENNReal.ofReal ((1 - r) * R * r ^ (-(3 / 2 : ℝ))) * eLpNorm D 2 (volume.restrict Ω) := by
  let μ : Measure Cartesian := volume
  let ν := μ.restrict Ω
  let ρ := μ.restrict K
  let τ := μ.restrict A
  let a := r ^ (-(3 / 2 : ℝ))
  let c := (1 - r) * R * a
  let T : Cartesian → Cartesian := fun x => r • x
  have ha : 0 ≤ a := Real.rpow_nonneg hr.le _
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr₁) hR) ha
  have hAK : A ⊆ K := by
    intro x hx
    simpa only [one_smul] using hSeg 1 ⟨hr₁, le_rfl⟩ x hx
  have hAT : A ⊆ T ⁻¹' K := fun x hx => hSeg r ⟨le_rfl, hr₁⟩ x hx
  have hρν : ρ ≤ ν := μ.restrict_mono_set hKΩ
  have hτρ : τ ≤ ρ := μ.restrict_mono_set hAK
  have hτT : τ ≤ μ.restrict (T ⁻¹' K) := μ.restrict_mono_set hAT
  obtain ⟨χ, hχ, hχc, hχΩ, hχOne⟩ := Lemma03WeakExtension.exists_cutoff hK hΩ hKΩ
  let uχ : Cartesian → F := fun x => χ x • u x
  let Dχ := cutoffDerivative χ u D
  obtain ⟨huχ, hDχ⟩ := memLp_cutoff_pair (hχ.of_le (by simp)) hχc hu hD
  have hWeakχ : WeakDerivative μ Ω uχ Dχ := weakDerivative_smul hχ hWeak hu hD
  have huχZero (x : Cartesian) (_ : x ∈ Ω) (hx : x ∉ tsupport χ) : uχ x = 0 := by
    simp [uχ, image_eq_zero_of_notMem_tsupport hx]
  have hDχZero (x : Cartesian) (_ : x ∈ Ω) (hx : x ∉ tsupport χ) : Dχ x = 0 :=
    cutoffDerivative_eq_zero_of_notMem_tsupport u D hx
  have hCover : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ closure Ω, x + s • (0 : Cartesian) ∈ Ω ∪ (tsupport χ)ᶜ := by
    intro s hs x hx
    by_cases h : x + s • (0 : Cartesian) ∈ tsupport χ
    · exact Or.inl (hχΩ h)
    · exact Or.inr h
  have huχK : uχ =ᵐ[ρ] u := ae_restrict_of_forall_mem hK.isClosed.measurableSet fun x hx => by
    have hNear : χ =ᶠ[𝓝 x] (fun _ : Cartesian => (1 : ℝ)) := hχOne x hx
    have hOne : χ x = 1 := hNear.eq_of_nhds
    change χ x • u x = u x
    rw [hOne, one_smul]
  have hDχK : Dχ =ᵐ[ρ] D := ae_restrict_of_forall_mem hK.isClosed.measurableSet
    fun x hx => cutoffDerivative_eq_of_eventuallyEq_one u D (hχOne x hx)
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  let ε := (η : ℝ) / (c + 1 + a)
  have hDenom : 0 < c + 1 + a := by positivity
  have hε : 0 < ε := div_pos (by exact_mod_cast hη) hDenom
  obtain ⟨v, hv, hvc, hvU, hvD⟩ := Lemma03LocalizedDensity.exists_smooth_approximation μ
    hΩ hΩb (isClosed_tsupport χ) hWeakχ huχ hDχ huχZero hDχZero 0 zero_lt_one hCover
    (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top
  have hv₁ : ContDiff ℝ 1 v := hv.of_le (by simp)
  have hvMem : MemLp v 2 μ := hv.continuous.memLp_of_hasCompactSupport hvc
  have hvDMeas : AEStronglyMeasurable (fderiv ℝ v) ρ :=
    (hv₁.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hvErr : eLpNorm (v - u) 2 ρ ≤ ENNReal.ofReal ε := by
    rw [← eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub huχK)]
    exact (eLpNorm_mono_measure _ hρν).trans hvU.le
  have hvDErr : eLpNorm (fderiv ℝ v - D) 2 ρ ≤ ENNReal.ofReal ε := by
    rw [← eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hDχK)]
    exact (eLpNorm_mono_measure _ hρν).trans hvD.le
  have hvGrad : eLpNorm (fderiv ℝ v) 2 ρ ≤ eLpNorm D 2 ν + ENNReal.ofReal ε := by
    rw [show fderiv ℝ v = D + (fderiv ℝ v - D) by abel]
    have hDm := (hD.mono_measure hρν).aestronglyMeasurable
    exact (eLpNorm_add_le hDm (hvDMeas.sub hDm) (by norm_num)).trans
      (add_le_add (eLpNorm_mono_measure _ hρν) hvDErr)
  have hvDiff : eLpNorm (v - v ∘ T) 2 τ ≤ ENNReal.ofReal c *
      (eLpNorm D 2 ν + ENNReal.ofReal ε) :=
    (eLpNorm_radial_sub_le_of_contDiff hA hK.isClosed.measurableSet hR hr hr₁ hRad hSeg hv₁).trans
      (mul_le_mul' le_rfl hvGrad)
  have hErrMem : MemLp (v - u) 2 ρ := (hvMem.restrict K).sub (hu.mono_measure hρν)
  have hErrAt : eLpNorm (u - v) 2 τ ≤ ENNReal.ofReal ε := by
    rw [show u - v = -(v - u) by abel, eLpNorm_neg]
    exact (eLpNorm_mono_measure _ hτρ).trans hvErr
  have hErrT : eLpNorm ((v - u) ∘ T) 2 τ ≤ ENNReal.ofReal a * ENNReal.ofReal ε :=
    (eLpNorm_comp_homothety_le hr hK.isClosed.measurableSet hAT hErrMem).trans
      (mul_le_mul' le_rfl hvErr)
  have hErrTM : AEStronglyMeasurable ((v - u) ∘ T) τ :=
    ((memLp_comp_homothety hr hK.isClosed.measurableSet hErrMem).mono_measure hτT).aestronglyMeasurable
  have hErrM : AEStronglyMeasurable (u - v) τ :=
    ((hu.mono_measure (hτρ.trans hρν)).sub (hvMem.restrict A)).aestronglyMeasurable
  have hvDiffM : AEStronglyMeasurable (v - v ∘ T) τ :=
    hv.continuous.aestronglyMeasurable.sub
      (hv.continuous.comp (continuous_id.const_smul r)).aestronglyMeasurable
  have hAdd := (eLpNorm_add_le hErrM hErrTM (by norm_num)).trans (add_le_add hErrAt hErrT)
  have hTotal : u - u ∘ T = (v - v ∘ T) + ((u - v) + (v - u) ∘ T) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, comp_apply]
    abel
  have hBudget : ENNReal.ofReal c * ENNReal.ofReal ε +
      (ENNReal.ofReal ε + ENNReal.ofReal a * ENNReal.ofReal ε) = η := by
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_add hε.le (mul_nonneg ha hε.le),
      ← ENNReal.ofReal_add (mul_nonneg hc hε.le) (add_nonneg hε.le (mul_nonneg ha hε.le)),
      ← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [show c * ε + (ε + a * ε) = ε * (c + 1 + a) by ring]
    exact div_mul_cancel₀ _ hDenom.ne'
  change eLpNorm (u - u ∘ T) 2 τ ≤ ENNReal.ofReal c * eLpNorm D 2 ν + η
  rw [hTotal]
  calc
    _ ≤ eLpNorm (v - v ∘ T) 2 τ + eLpNorm ((u - v) + (v - u) ∘ T) 2 τ :=
      eLpNorm_add_le hvDiffM (hErrM.add hErrTM) (by norm_num)
    _ ≤ ENNReal.ofReal c * (eLpNorm D 2 ν + ENNReal.ofReal ε) +
          (ENNReal.ofReal ε + ENNReal.ofReal a * ENNReal.ofReal ε) := add_le_add hvDiff hAdd
    _ = _ := by rw [mul_add, add_assoc, hBudget]

/-- The exact weak radial contrast on a bounded open star-convex set in
three dimensions. -/
theorem eLpNorm_radial_sub_le {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hstar : StarConvex ℝ (0 : Cartesian) Ω) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hRad : ∀ x ∈ Ω, ‖x‖ ≤ R)
    {u : Cartesian → F} {D : Cartesian → Cartesian →L[ℝ] F}
    (hu : MemLp u 2 (volume.restrict Ω)) (hD : MemLp D 2 (volume.restrict Ω))
    (hWeak : WeakDerivative volume Ω u D) :
    eLpNorm (fun x => u x - u (r • x)) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal ((1 - r) * R * r ^ (-(3 / 2 : ℝ))) * eLpNorm D 2 (volume.restrict Ω) := by
  let μ : Measure Cartesian := volume
  have hΩb : Bornology.IsBounded Ω := Metric.isBounded_closedBall.subset fun x hx =>
    (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hRad x hx) :
      x ∈ Metric.closedBall (0 : Cartesian) R)
  obtain ⟨A, hAc, hAΩ, hAunion, hAmono⟩ := hΩ.exists_iUnion_isClosed
  have hAC (n : ℕ) : IsCompact (A n) :=
    (hΩb.subset (hAΩ n)).isCompact_closure.of_isClosed_subset (hAc n) subset_closure
  let K (n : ℕ) : Set Cartesian := (fun p : ℝ × Cartesian => p.1 • p.2) '' (Icc r 1 ×ˢ A n)
  have hKC (n : ℕ) : IsCompact (K n) :=
    (isCompact_Icc.prod (hAC n)).image (continuous_fst.smul continuous_snd)
  have hKΩ (n : ℕ) : K n ⊆ Ω := by
    rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    exact hstar.smul_mem (hAΩ n hx) (hr.le.trans hs.1) hs.2
  have hSeg (n : ℕ) (s : ℝ) (hs : s ∈ Icc r 1) (x : Cartesian) (hx : x ∈ A n) : s • x ∈ K n :=
    ⟨(s, x), ⟨hs, hx⟩, rfl⟩
  let f : Cartesian → ℝ≥0∞ := fun x => ‖u x - u (r • x)‖ₑ ^ (2 : ℝ)
  have hScaleSet : Ω ⊆ (fun x : Cartesian => r • x) ⁻¹' Ω :=
    fun _ hx => hstar.smul_mem hx hr.le hr₁
  have hScaled := (memLp_comp_homothety hr hΩ.measurableSet hu).mono_measure
    (μ.restrict_mono_set hScaleSet)
  have hf : AEMeasurable f (μ.restrict Ω) :=
    (hu.sub hScaled).aestronglyMeasurable.enorm.pow_const _
  let fn (n : ℕ) := (A n).indicator f
  have hfn (n : ℕ) : AEMeasurable (fn n) μ :=
    (aemeasurable_indicator_iff (hAc n).measurableSet).mpr (hf.mono_measure (μ.restrict_mono_set (hAΩ n)))
  have hSup : (fun x => ⨆ n, fn n x) = Ω.indicator f := by
    funext x
    by_cases hx : x ∈ Ω
    · have hx' : x ∈ ⋃ n, A n := by rwa [hAunion]
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
      rw [indicator_of_mem hx]
      refine le_antisymm (iSup_le fun m => ?_) (le_iSup_of_le n ?_)
      · by_cases hm : x ∈ A m <;> simp [fn, hm]
      · rw [show fn n x = f x from indicator_of_mem hn f]
    · have h0 (n : ℕ) : fn n x = 0 := indicator_of_notMem (fun hn => hx (hAΩ n hn)) f
      simp [h0, indicator_of_notMem hx]
  have hmono (x : Cartesian) : Monotone (fun n => fn n x) := by
    intro n m hnm
    by_cases hx : x ∈ A n
    · simp [fn, hx, hAmono hnm hx]
    · simp [fn, hx]
  apply (ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) (by norm_num)).mp
  rw [eLpNorm_two_rpow]
  change (∫⁻ x, f x ∂μ.restrict Ω) ≤ _
  calc
    _ = ⨆ n, ∫⁻ x, f x ∂μ.restrict (A n) := by
      rw [← lintegral_indicator hΩ.measurableSet, ← hSup, lintegral_iSup' hfn (ae_of_all μ hmono)]
      simp_rw [fn, lintegral_indicator (hAc _).measurableSet]
    _ ≤ _ := iSup_le fun n => by
      rw [← eLpNorm_two_rpow]
      exact ENNReal.rpow_le_rpow
        (eLpNorm_radial_sub_le_on_compact hΩ hΩb (hAc n).measurableSet (hKC n) (hKΩ n)
          hR hr hr₁ (fun x hx => hRad x (hAΩ n hx)) (hSeg n) hu hD hWeak) (by norm_num)

end DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactRadialWeak
