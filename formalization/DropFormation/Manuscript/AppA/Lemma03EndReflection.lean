import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Weak tests at a flat axial end in the density step of Lemma A.3. For an even
reflection, the test on the positive side is the mirrored sum in tangential
directions and the mirrored difference in the normal direction. The difference
vanishes at the plane and controls the derivative of the shrinking cutoff.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03EndReflection

open Lemma03LocalMollify

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def endCutoff (n : ℕ) (p : X × ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * p.2 - 1)

private theorem contDiff_endCutoff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (endCutoff (X := X) n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)

private theorem smoothTransition_deriv_of_gt {s : ℝ} (hs : 1 < s) :
    deriv Real.smoothTransition s = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 :=
    (show ∀ᶠ t in 𝓝 s, t ∈ Ioi (1 : ℝ) from Ioi_mem_nhds hs).mono
      fun _ ht => Real.smoothTransition.one_of_one_le (le_of_lt ht)
  rw [h.deriv_eq, deriv_const]

private theorem smoothTransition_deriv_of_lt {s : ℝ} (hs : s < 0) :
    deriv Real.smoothTransition s = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 :=
    (show ∀ᶠ t in 𝓝 s, t ∈ Iio (0 : ℝ) from Iio_mem_nhds hs).mono
      fun _ ht => Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
  rw [h.deriv_eq, deriv_const]

private theorem exists_bound_smoothTransition_deriv :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖deriv Real.smoothTransition s‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases h : s ∈ Icc (0 : ℝ) 1
  · exact (hC s h).trans (le_max_left _ _)
  · have h' : s < 0 ∨ 1 < s := by simpa only [mem_Icc, not_and_or, not_le] using h
    have hz : deriv Real.smoothTransition s = 0 :=
      h'.elim smoothTransition_deriv_of_lt smoothTransition_deriv_of_gt
    rw [hz, norm_zero]
    exact le_max_right _ _

private theorem fderiv_endCutoff (n : ℕ) (p e : X × ℝ) :
    fderiv ℝ (endCutoff n) p e =
      ((n : ℝ) + 1) * e.2 * deriv Real.smoothTransition (((n : ℝ) + 1) * p.2 - 1) := by
  let a : ℝ := (n : ℝ) + 1
  have hlin : HasFDerivAt (fun x : X × ℝ => a * x.2 - 1)
      (a • ContinuousLinearMap.snd ℝ X ℝ) p :=
    (((ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt).const_mul a).sub_const 1
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (a * p.2 - 1))
      (a * p.2 - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  change fderiv ℝ (Real.smoothTransition ∘ fun x : X × ℝ => a * x.2 - 1) p e = _
  rw [(hst.comp_hasFDerivAt p hlin).fderiv]
  change deriv Real.smoothTransition (a * p.2 - 1) * (a * e.2) = _
  dsimp only [a]
  ring

omit [NormedSpace ℝ X] in
private theorem endCutoff_eventually_one (p : X × ℝ) (hp : 0 < p.2) :
    ∀ᶠ n in atTop, endCutoff n =ᶠ[𝓝 p] fun _ => 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / p.2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hmul : 2 < ((n : ℝ) + 1) * p.2 := by
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    calc
      2 < (N : ℝ) * p.2 := (div_lt_iff₀ hp).1 hN
      _ ≤ ((n : ℝ) + 1) * p.2 := mul_le_mul_of_nonneg_right (by linarith) hp.le
  have hc : Continuous (fun q : X × ℝ => ((n : ℝ) + 1) * q.2) :=
    continuous_const.mul continuous_snd
  have hmem : ∀ᶠ q in 𝓝 p, 2 < ((n : ℝ) + 1) * q.2 :=
    (isOpen_lt continuous_const hc).eventually_mem hmul
  exact hmem.mono fun q hq => Real.smoothTransition.one_of_one_le (by linarith)

omit [NormedSpace ℝ X] in
private theorem tsupport_endCutoff_mul (n : ℕ) {A : Set (X × ℝ)} {ψ : X × ℝ → ℝ}
    (hψA : tsupport ψ ⊆ A) :
    tsupport (endCutoff n * ψ) ⊆ A ∩ {p : X × ℝ | 0 < p.2} := by
  refine subset_inter (tsupport_mul_subset_right.trans hψA) ?_
  have hcl : IsClosed {p : X × ℝ | 1 ≤ ((n : ℝ) + 1) * p.2} :=
    isClosed_le continuous_const (continuous_const.mul continuous_snd)
  refine (closure_minimal ?_ hcl).trans ?_
  · intro p hp
    change 1 ≤ ((n : ℝ) + 1) * p.2
    by_contra! h
    apply hp
    change endCutoff n p * ψ p = 0
    rw [endCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · intro p hp
    change 1 ≤ ((n : ℝ) + 1) * p.2 at hp
    change 0 < p.2
    by_contra! h
    have hz := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n : ℝ) + 1) h
    linarith

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace X] [BorelSpace X]

omit [NormedSpace ℝ X] in
private theorem tendsto_integral_cutoff_smul {Ω : Set (X × ℝ)} {μ : Measure (X × ℝ)}
    {u : X × ℝ → F} (hu : Integrable u (μ.restrict Ω)) (hΩ : MeasurableSet Ω)
    {a : ℕ → X × ℝ → ℝ} {b : X × ℝ → ℝ} (hcont : ∀ n, Continuous (a n))
    {C : ℝ} (hbound : ∀ n p, p ∈ Ω → ‖a n p‖ ≤ C)
    (hlim : ∀ p ∈ Ω, ∀ᶠ n in atTop, a n p = b p) :
    Tendsto (fun n => ∫ p in Ω, a n p • u p ∂μ) atTop (𝓝 (∫ p in Ω, b p • u p ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun p => C * ‖u p‖)
    (fun n => (hcont n).aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (hu.norm.const_mul C) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem hΩ] with p hp
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbound n p hp) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hΩ] with p hp
    exact tendsto_const_nhds.congr' ((hlim p hp).mono fun n hn => congrArg (· • u p) hn.symm)

/-- Tangential tests, and tests vanishing on the end plane, can reach the
flat end in the directional weak derivative identity. -/
theorem weakDirectionalDerivative_flatEnd_test {A : Set (X × ℝ)} {μ : Measure (X × ℝ)}
    {u d : X × ℝ → F} {e : X × ℝ} {ψ : X × ℝ → ℝ} (hA : MeasurableSet A)
    (hu : Integrable u (μ.restrict (A ∩ {p : X × ℝ | 0 < p.2})))
    (hd : Integrable d (μ.restrict (A ∩ {p : X × ℝ | 0 < p.2})))
    (hw : WeakDirectionalDerivative μ (A ∩ {p : X × ℝ | 0 < p.2}) e u d)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψA : tsupport ψ ⊆ A)
    (hEnd : e.2 = 0 ∨ ∀ x : X, ψ (x, 0) = 0) :
    (∫ p in A ∩ {p : X × ℝ | 0 < p.2}, fderiv ℝ ψ p e • u p ∂μ) =
      -(∫ p in A ∩ {p : X × ℝ | 0 < p.2}, ψ p • d p ∂μ) := by
  let Ω := A ∩ {p : X × ℝ | 0 < p.2}
  have hΩ : MeasurableSet Ω := hA.inter (measurableSet_lt measurable_const measurable_snd)
  let φ (n : ℕ) : X × ℝ → ℝ := endCutoff n * ψ
  have hφ (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ n) := (contDiff_endCutoff n).mul hψ
  have hweak (n : ℕ) := hw (φ n) (hφ n) (hψc.mul_left) (tsupport_endCutoff_mul n hψA)
  obtain ⟨C, hC⟩ := (hψc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨B, hB⟩ := hψc.exists_bound_of_continuous hψ.continuous
  obtain ⟨M, hM0, hM⟩ := exists_bound_smoothTransition_deriv
  have hfBound (p : X × ℝ) : ‖fderiv ℝ ψ p e‖ ≤ C * ‖e‖ :=
    ((fderiv ℝ ψ p).le_opNorm e).trans (mul_le_mul_of_nonneg_right (hC p) (norm_nonneg _))
  have hcutBound (n : ℕ) (p : X × ℝ) : ‖endCutoff n p‖ ≤ 1 := by
    unfold endCutoff
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hφEventually (p : X × ℝ) (hp : p ∈ Ω) : ∀ᶠ n in atTop, φ n =ᶠ[𝓝 p] ψ := by
    filter_upwards [endCutoff_eventually_one p hp.2] with n hn
    exact hn.mono fun q hq => by simp [φ, hq]
  have hcross (n : ℕ) (p : X × ℝ) (hp : p ∈ Ω) :
      ‖ψ p * fderiv ℝ (endCutoff n) p e‖ ≤ 2 * (C * ‖e.2‖ * M) := by
    have hp0 : 0 < p.2 := hp.2
    rcases hEnd with he | hzero
    · rw [fderiv_endCutoff, he, mul_zero, zero_mul, mul_zero, norm_zero]
      positivity
    · have hψp : ‖ψ p‖ ≤ C * p.2 := by
        have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun q _ => hψ.differentiable (by simp) q) (fun q _ => hC q)
          (mem_univ (p.1, (0 : ℝ))) (mem_univ p)
        simpa [hzero, Prod.norm_def, Real.norm_of_nonneg hp0.le, max_eq_right hp0.le] using h
      let a : ℝ := (n : ℝ) + 1
      have ha : 0 ≤ a := by dsimp [a]; positivity
      by_cases hlarge : 1 < a * p.2 - 1
      · rw [fderiv_endCutoff, smoothTransition_deriv_of_gt hlarge, mul_zero, mul_zero, norm_zero]
        positivity
      · have hsmall : a * p.2 ≤ 2 := by linarith
        rw [fderiv_endCutoff]
        change ‖ψ p * (a * e.2 * deriv Real.smoothTransition (a * p.2 - 1))‖ ≤ _
        calc
          _ = ‖ψ p‖ * (a * ‖e.2‖ * ‖deriv Real.smoothTransition (a * p.2 - 1)‖) := by
            simp only [norm_mul, Real.norm_of_nonneg ha]
          _ ≤ (C * p.2) * (a * ‖e.2‖ * M) := by
            exact mul_le_mul hψp (mul_le_mul_of_nonneg_left (hM _) (by positivity))
              (by positivity) (mul_nonneg hC0 hp0.le)
          _ = (a * p.2) * (C * ‖e.2‖ * M) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  have hφD (n : ℕ) (p : X × ℝ) (hp : p ∈ Ω) :
      ‖fderiv ℝ (φ n) p e‖ ≤ C * ‖e‖ + 2 * (C * ‖e.2‖ * M) := by
    change ‖fderiv ℝ (endCutoff n * ψ) p e‖ ≤ _
    rw [fderiv_mul ((contDiff_endCutoff n).differentiable (by simp) p)
      (hψ.differentiable (by simp) p)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hcross n p hp))
    rw [norm_mul]
    exact (mul_le_mul (hcutBound n p) (hfBound p) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hdl := tendsto_integral_cutoff_smul hu hΩ
    (a := fun n p => fderiv ℝ (φ n) p e) (b := fun p => fderiv ℝ ψ p e)
    (fun n => ((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const) hφD
    (fun p hp => (hφEventually p hp).mono fun n hn => by rw [hn.fderiv_eq])
  have hvl := tendsto_integral_cutoff_smul hd hΩ (a := φ) (b := ψ)
    (fun n => (hφ n).continuous) (fun n p _ => by
      change ‖endCutoff n p * ψ p‖ ≤ B
      rw [norm_mul]
      exact ((mul_le_mul_of_nonneg_right (hcutBound n p) (norm_nonneg _)).trans_eq (one_mul _)).trans (hB p))
    (fun p hp => (hφEventually p hp).mono fun _ hn => hn.eq_of_nhds)
  exact tendsto_nhds_unique hdl (hvl.neg.congr' (Eventually.of_forall fun n => (hweak n).symm))

/-- Reflection across the plane at the axial endpoint. -/
noncomputable def endReflection : (X × ℝ) →L[ℝ] (X × ℝ) :=
  (ContinuousLinearMap.fst ℝ X ℝ).prod (-ContinuousLinearMap.snd ℝ X ℝ)

omit [MeasurableSpace X] [BorelSpace X] in
@[simp] theorem endReflection_apply (p : X × ℝ) : endReflection p = (p.1, -p.2) := rfl

omit [MeasurableSpace X] [BorelSpace X] in
@[simp] private theorem endReflection_involution (p : X × ℝ) : endReflection (endReflection p) = p := by
  simp

private noncomputable def endReflectionHomeomorph : (X × ℝ) ≃ₜ (X × ℝ) where
  toFun := endReflection
  invFun := endReflection
  left_inv := endReflection_involution
  right_inv := endReflection_involution
  continuous_toFun := endReflection.continuous
  continuous_invFun := endReflection.continuous

/-- The positive open half of the enlarged chart. -/
def positiveHalf (A : Set (X × ℝ)) : Set (X × ℝ) := A ∩ {p | 0 < p.2}

private def negativeHalf (A : Set (X × ℝ)) : Set (X × ℝ) := A ∩ {p | p.2 < 0}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] in
private theorem measurableSet_positiveHalf {A : Set (X × ℝ)} (hA : MeasurableSet A) :
    MeasurableSet (positiveHalf A) := hA.inter (measurableSet_lt measurable_const measurable_snd)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] in
private theorem measurableSet_negativeHalf {A : Set (X × ℝ)} (hA : MeasurableSet A) :
    MeasurableSet (negativeHalf A) := hA.inter (measurableSet_lt measurable_snd measurable_const)

variable (μ : Measure X) [SFinite μ]

omit [BorelSpace X] in
private theorem measurePreserving_endReflection :
    MeasurePreserving (endReflection (X := X)) (μ.prod volume) (μ.prod volume) := by
  change MeasurePreserving (Prod.map id (fun t : ℝ => -t)) (μ.prod volume) (μ.prod volume)
  exact (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg (volume : Measure ℝ))

omit [BorelSpace X] in
private theorem measurePreserving_endReflection_halves {A : Set (X × ℝ)} (hA : MeasurableSet A)
    (hSym : ∀ p, endReflection p ∈ A ↔ p ∈ A) :
    MeasurePreserving (endReflection (X := X)) ((μ.prod volume).restrict (negativeHalf A))
      ((μ.prod volume).restrict (positiveHalf A)) := by
  have hpre : endReflection ⁻¹' positiveHalf A = negativeHalf A := by
    ext p
    change (endReflection p ∈ A ∧ 0 < (endReflection p).2) ↔ p ∈ A ∧ p.2 < 0
    rw [hSym p]
    simp
  simpa only [hpre] using (measurePreserving_endReflection μ).restrict_preimage
    (measurableSet_positiveHalf hA)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SFinite μ] in
private theorem restrict_eq_restrict_halves {A : Set (X × ℝ)} (hA : MeasurableSet A) :
    (μ.prod volume).restrict A = (μ.prod volume).restrict (positiveHalf A) +
      (μ.prod volume).restrict (negativeHalf A) := by
  have hdisj : Disjoint (positiveHalf A) (negativeHalf A) := by
    refine disjoint_left.2 fun p hp hn => ?_
    exact not_lt_of_ge (show 0 < p.2 from hp.2).le (show p.2 < 0 from hn.2)
  rw [← Measure.restrict_union hdisj (measurableSet_negativeHalf hA)]
  apply Measure.restrict_congr_set
  have hzero : ∀ᵐ p ∂μ.prod (volume : Measure ℝ), p.2 ≠ 0 := by
    rw [ae_iff]
    have hseam : {p : X × ℝ | ¬ p.2 ≠ 0} = (univ : Set X) ×ˢ ({0} : Set ℝ) := by
      ext p
      simp
    rw [hseam, Measure.prod_prod]
    simp
  filter_upwards [hzero] with p hp
  apply propext
  change p ∈ A ↔ (p ∈ A ∧ 0 < p.2) ∨ (p ∈ A ∧ p.2 < 0)
  exact ⟨fun hx => (lt_or_gt_of_ne hp).elim (fun hn => Or.inr ⟨hx, hn⟩)
    (fun hp' => Or.inl ⟨hx, hp'⟩), fun h => h.elim And.left And.left⟩

/-- Reflect the value evenly, with the identity used on the positive half. -/
noncomputable def evenEndValue (u : X × ℝ → F) (p : X × ℝ) : F :=
  if 0 ≤ p.2 then u p else u (endReflection p)

/-- Reflect the derivative by composing with reflection on the argument. -/
noncomputable def evenEndDerivative (D : X × ℝ → (X × ℝ) →L[ℝ] F) (p : X × ℝ) :
    (X × ℝ) →L[ℝ] F :=
  if 0 ≤ p.2 then D p else (D (endReflection p)).comp endReflection

omit [BorelSpace X] in
private theorem memLp_on_reflected_halves {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set (X × ℝ)} (hA : MeasurableSet A) (hSym : ∀ p, endReflection p ∈ A ↔ p ∈ A)
    {u v : X × ℝ → E} (T : E →L[ℝ] E)
    (hplus : ∀ p ∈ positiveHalf A, v p = u p)
    (hminus : ∀ p ∈ negativeHalf A, v p = T (u (endReflection p)))
    (hu : MemLp u 2 ((μ.prod volume).restrict (positiveHalf A))) :
    MemLp v 2 ((μ.prod volume).restrict A) := by
  have hvplus : MemLp v 2 ((μ.prod volume).restrict (positiveHalf A)) := by
    refine (memLp_congr_ae ?_).1 hu
    exact (ae_restrict_mem (measurableSet_positiveHalf hA)).mono fun p hp => (hplus p hp).symm
  have hvminus : MemLp v 2 ((μ.prod volume).restrict (negativeHalf A)) := by
    have hT := T.comp_memLp' (hu.comp_measurePreserving (measurePreserving_endReflection_halves μ hA hSym))
    refine (memLp_congr_ae ?_).1 hT
    exact (ae_restrict_mem (measurableSet_negativeHalf hA)).mono fun p hp => (hminus p hp).symm
  rw [restrict_eq_restrict_halves μ hA]
  refine ⟨hvplus.1.add_measure hvminus.1, ?_⟩
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)).2 ?_
  rw [lintegral_add_measure]
  exact ENNReal.add_lt_top.2
    ⟨(eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)).1 hvplus.2,
      (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)).1 hvminus.2⟩

omit [BorelSpace X] in
/-- Even reflection gives finite `L²` norms of both a field and its reflected
derivative candidate. -/
theorem memLp_evenEndPair {A : Set (X × ℝ)} (hA : MeasurableSet A)
    (hSym : ∀ p, endReflection p ∈ A ↔ p ∈ A) {u : X × ℝ → F}
    {D : X × ℝ → (X × ℝ) →L[ℝ] F}
    (hu : MemLp u 2 ((μ.prod volume).restrict (positiveHalf A)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (positiveHalf A))) :
    MemLp (evenEndValue u) 2 ((μ.prod volume).restrict A) ∧
      MemLp (evenEndDerivative D) 2 ((μ.prod volume).restrict A) := by
  refine ⟨memLp_on_reflected_halves μ hA hSym (ContinuousLinearMap.id ℝ F) ?_ ?_ hu,
    memLp_on_reflected_halves μ hA hSym
      ((ContinuousLinearMap.compL ℝ (X × ℝ) (X × ℝ) F).flip endReflection) ?_ ?_ hD⟩
  · intro p hp
    simp [evenEndValue, (show 0 < p.2 from hp.2).le]
  · intro p hp
    simp [evenEndValue, not_le_of_gt (show p.2 < 0 from hp.2)]
  · intro p hp
    simp [evenEndDerivative, (show 0 < p.2 from hp.2).le]
  · intro p hp
    simp [evenEndDerivative, not_le_of_gt (show p.2 < 0 from hp.2), ContinuousLinearMap.compL_apply]

private theorem integral_reflection_halves {A : Set (X × ℝ)} (hA : MeasurableSet A)
    (hSym : ∀ p, endReflection p ∈ A ↔ p ∈ A) {g : X × ℝ → F}
    (hg : Integrable g ((μ.prod volume).restrict A)) :
    (∫ p in A, g p ∂μ.prod volume) =
      ∫ p in positiveHalf A, g p + g (endReflection p) ∂μ.prod volume := by
  have hp : Integrable g ((μ.prod volume).restrict (positiveHalf A)) :=
    hg.mono_measure ((μ.prod volume).restrict_mono_set inter_subset_left)
  have hn : Integrable g ((μ.prod volume).restrict (negativeHalf A)) :=
    hg.mono_measure ((μ.prod volume).restrict_mono_set inter_subset_left)
  have hR : MeasurePreserving (endReflection (X := X)) ((μ.prod volume).restrict (positiveHalf A))
      ((μ.prod volume).restrict (negativeHalf A)) :=
    (measurePreserving_endReflection_halves μ hA hSym).symm endReflectionHomeomorph.toMeasurableEquiv
  rw [restrict_eq_restrict_halves μ hA, integral_add_measure hp hn,
    ← hR.integral_comp endReflectionHomeomorph.measurableEmbedding g]
  exact (integral_add hp (hR.integrable_comp_of_integrable hn)).symm

/-- On a finite-volume symmetric chart, even reflection of a weak Sobolev
field across the flat end has the reflected derivative. -/
theorem weakDerivative_evenEndPair {A : Set (X × ℝ)} (hA : MeasurableSet A)
    [IsFiniteMeasure ((μ.prod volume).restrict A)]
    (hSym : ∀ p, endReflection p ∈ A ↔ p ∈ A) {u : X × ℝ → F}
    {D : X × ℝ → (X × ℝ) →L[ℝ] F}
    (hu : MemLp u 2 ((μ.prod volume).restrict (positiveHalf A)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (positiveHalf A)))
    (hWeak : WeakDerivative (μ.prod volume) (positiveHalf A) u D) :
    WeakDerivative (μ.prod volume) A (evenEndValue u) (evenEndDerivative D) := by
  intro e ψ hψ hψc hψA
  let P := positiveHalf A
  let ν := μ.prod (volume : Measure ℝ)
  have hPA : P ⊆ A := inter_subset_left
  let : IsFiniteMeasure (ν.restrict P) := isFiniteMeasure_of_le _ (ν.restrict_mono_set hPA)
  have huInt : Integrable u (ν.restrict P) := hu.integrable (by norm_num)
  have hDInt (v : X × ℝ) : Integrable (fun p => D p v) (ν.restrict P) :=
    ((ContinuousLinearMap.apply ℝ F v).comp_memLp' hD).integrable (by norm_num)
  obtain ⟨hU, hJ⟩ := memLp_evenEndPair μ hA hSym hu hD
  obtain ⟨C, hC⟩ := (hψc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  obtain ⟨B, hB⟩ := hψc.exists_bound_of_continuous hψ.continuous
  have hLeftInt (v : X × ℝ) :
      Integrable (fun p => fderiv ℝ ψ p v • evenEndValue u p) (ν.restrict A) :=
    (hU.integrable (by norm_num)).bdd_smul (C * ‖v‖)
      (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
      (ae_of_all _ fun p => ((fderiv ℝ ψ p).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hC p) (norm_nonneg _)))
  have hRightInt (v : X × ℝ) :
      Integrable (fun p => ψ p • evenEndDerivative D p v) (ν.restrict A) :=
    (((ContinuousLinearMap.apply ℝ F v).comp_memLp' hJ).integrable (by norm_num)).bdd_smul B
      hψ.continuous.aestronglyMeasurable (ae_of_all _ hB)
  let ψR : X × ℝ → ℝ := ψ ∘ endReflection
  have hRdiff : ContDiff ℝ (⊤ : ℕ∞) (fun p : X × ℝ => endReflection p) :=
    (endReflection (X := X)).contDiff
  have hψR : ContDiff ℝ (⊤ : ℕ∞) ψR := hψ.comp hRdiff
  have hψRc : HasCompactSupport ψR := hψc.comp_homeomorph endReflectionHomeomorph
  have hψRA : tsupport ψR ⊆ A := by
    intro p hp
    have hp' := tsupport_comp_subset_preimage ψ endReflection.continuous hp
    exact (hSym p).1 (hψA hp')
  have hψRD (p v : X × ℝ) : fderiv ℝ ψR p v = fderiv ℝ ψ (endReflection p) (endReflection v) := by
    have hl := (hψ.differentiable (by simp) (endReflection p)).hasFDerivAt
    have hR : HasFDerivAt (fun x : X × ℝ => endReflection x) (endReflection (X := X)) p :=
      (endReflection (X := X)).hasFDerivAt
    exact congrArg (fun T : (X × ℝ) →L[ℝ] ℝ => T v) (hl.comp p hR).fderiv
  have hspecial (v : X × ℝ) (hv : v.2 = 0 ∨ v.1 = 0) :
      (∫ p in A, fderiv ℝ ψ p v • evenEndValue u p ∂ν) =
        -(∫ p in A, ψ p • evenEndDerivative D p v ∂ν) := by
    let χ : X × ℝ → ℝ := if v.2 = 0 then ψ + ψR else ψ - ψR
    have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := by
      dsimp [χ]
      split
      · exact hψ.add hψR
      · exact hψ.sub hψR
    have hχc : HasCompactSupport χ := by
      dsimp [χ]
      split
      · exact hψc.add hψRc
      · exact hψc.sub hψRc
    have hχA : tsupport χ ⊆ A := by
      dsimp [χ]
      split
      · exact (tsupport_add ψ ψR).trans (union_subset hψA hψRA)
      · exact (tsupport_sub ψ ψR).trans (union_subset hψA hψRA)
    have hχEnd : v.2 = 0 ∨ ∀ x : X, χ (x, 0) = 0 := by
      by_cases ht : v.2 = 0
      · exact Or.inl ht
      · exact Or.inr fun x => by simp [χ, ht, ψR]
    have hχD (p : X × ℝ) : fderiv ℝ χ p v = fderiv ℝ ψ p v + fderiv ℝ ψ (endReflection p) v := by
      by_cases ht : v.2 = 0
      · have hr : endReflection v = v := Prod.ext rfl (by simp [ht])
        simp only [χ, ht, ite_true]
        rw [fderiv_add (hψ.differentiable (by simp) p) (hψR.differentiable (by simp) p),
          add_apply, hψRD, hr]
      · have hvx := hv.resolve_left ht
        have hr : endReflection v = -v := Prod.ext (by simp [hvx]) rfl
        simp only [χ, ht, ite_false]
        rw [fderiv_sub (hψ.differentiable (by simp) p) (hψR.differentiable (by simp) p),
          sub_apply, hψRD, hr, map_neg, sub_neg_eq_add]
    have hχDpair (p : X × ℝ) : χ p • D p v =
        ψ p • D p v + ψ (endReflection p) • D p (endReflection v) := by
      by_cases ht : v.2 = 0
      · have hr : endReflection v = v := Prod.ext rfl (by simp [ht])
        simp only [χ, ht, ite_true, Pi.add_apply, ψR, comp_apply, hr, add_smul]
      · have hvx := hv.resolve_left ht
        have hr : endReflection v = -v := Prod.ext (by simp [hvx]) rfl
        rw [show χ = ψ - ψR by simp [χ, ht], Pi.sub_apply, sub_smul, hr, map_neg]
        simp [ψR, sub_eq_add_neg]
    have hL := integral_reflection_halves μ hA hSym (hLeftInt v)
    have hR := integral_reflection_halves μ hA hSym (hRightInt v)
    rw [hL, hR]
    have hLL : (∫ p in P, fderiv ℝ ψ p v • evenEndValue u p +
        fderiv ℝ ψ (endReflection p) v • evenEndValue u (endReflection p) ∂ν) =
        ∫ p in P, fderiv ℝ χ p v • u p ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_positiveHalf hA)] with p hp
      have hz : 0 < p.2 := hp.2
      simp [evenEndValue, hz.le, not_le_of_gt hz, hχD, add_smul]
    have hRR : (∫ p in P, ψ p • evenEndDerivative D p v +
        ψ (endReflection p) • evenEndDerivative D (endReflection p) v ∂ν) =
        ∫ p in P, χ p • D p v ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_positiveHalf hA)] with p hp
      have hz : 0 < p.2 := hp.2
      simp [evenEndDerivative, hz.le, not_le_of_gt hz, hχDpair]
    rw [hLL, hRR]
    exact weakDirectionalDerivative_flatEnd_test hA huInt (hDInt v) (hWeak v) hχ hχc hχA hχEnd
  let eT : X × ℝ := (e.1, 0)
  let eN : X × ℝ := (0, e.2)
  have heq : e = eT + eN := by ext <;> simp [eT, eN]
  have ht := hspecial eT (Or.inl rfl)
  have hn := hspecial eN (Or.inr rfl)
  rw [heq]
  simp only [map_add, add_smul, smul_add]
  rw [integral_add (hLeftInt eT) (hLeftInt eN), integral_add (hRightInt eT) (hRightInt eN), ht, hn, neg_add]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] in
private theorem sq_eLpNorm_two {E : Type*} [NormedAddCommGroup E] (g : X × ℝ → E)
    (ν : Measure (X × ℝ)) :
    eLpNorm g 2 ν ^ (2 : ℝ) = ∫⁻ p, ‖g p‖ₑ ^ (2 : ℝ) ∂ν := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (f := g)
    (μ := ν) (by norm_num))

omit [BorelSpace X] in
private theorem sq_eLpNorm_on_reflected_halves {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set (X × ℝ)} (hA : MeasurableSet A) (hSym : ∀ p, endReflection p ∈ A ↔ p ∈ A)
    {u v : X × ℝ → E} (T : E →L[ℝ] E) (hT : ∀ w, ‖T w‖ = ‖w‖)
    (hplus : ∀ p ∈ positiveHalf A, v p = u p)
    (hminus : ∀ p ∈ negativeHalf A, v p = T (u (endReflection p)))
    (hu : MemLp u 2 ((μ.prod volume).restrict (positiveHalf A))) :
    eLpNorm v 2 ((μ.prod volume).restrict A) ^ (2 : ℝ) =
      2 * eLpNorm u 2 ((μ.prod volume).restrict (positiveHalf A)) ^ (2 : ℝ) := by
  have hP : eLpNorm v 2 ((μ.prod volume).restrict (positiveHalf A)) =
      eLpNorm u 2 ((μ.prod volume).restrict (positiveHalf A)) :=
    eLpNorm_congr_ae <| (ae_restrict_mem (measurableSet_positiveHalf hA)).mono fun p hp => hplus p hp
  have hN : eLpNorm v 2 ((μ.prod volume).restrict (negativeHalf A)) =
      eLpNorm u 2 ((μ.prod volume).restrict (positiveHalf A)) := by
    rw [← eLpNorm_comp_measurePreserving hu.1 (measurePreserving_endReflection_halves μ hA hSym)]
    apply eLpNorm_congr_norm_ae
    exact (ae_restrict_mem (measurableSet_negativeHalf hA)).mono fun p hp => by
      rw [hminus p hp, hT, comp_apply]
  rw [sq_eLpNorm_two, restrict_eq_restrict_halves μ hA, lintegral_add_measure,
    ← sq_eLpNorm_two, ← sq_eLpNorm_two, hP, hN, two_mul]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem norm_comp_endReflection (A : (X × ℝ) →L[ℝ] F) :
    ‖A.comp (endReflection (X := X))‖ = ‖A‖ := by
  have hR : ‖(endReflection (X := X))‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    simp [Prod.norm_def]
  have hle (B : (X × ℝ) →L[ℝ] F) : ‖B.comp (endReflection (X := X))‖ ≤ ‖B‖ :=
    (B.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans_eq (mul_one _))
  have hcomp : (A.comp (endReflection (X := X))).comp endReflection = A := by
    apply ContinuousLinearMap.ext
    intro p
    change A (endReflection (endReflection p)) = A p
    rw [endReflection_involution]
  have hRev := hle (A.comp (endReflection (X := X)))
  rw [hcomp] at hRev
  exact le_antisymm (hle A) hRev

omit [BorelSpace X] in
/-- Even reflection doubles the squared `L²` norm of the field and of its
reflected derivative. -/
theorem sq_eLpNorm_evenEndPair {A : Set (X × ℝ)} (hA : MeasurableSet A)
    (hSym : ∀ p, endReflection p ∈ A ↔ p ∈ A) {u : X × ℝ → F}
    {D : X × ℝ → (X × ℝ) →L[ℝ] F}
    (hu : MemLp u 2 ((μ.prod volume).restrict (positiveHalf A)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (positiveHalf A))) :
    eLpNorm (evenEndValue u) 2 ((μ.prod volume).restrict A) ^ (2 : ℝ) =
        2 * eLpNorm u 2 ((μ.prod volume).restrict (positiveHalf A)) ^ (2 : ℝ) ∧
      eLpNorm (evenEndDerivative D) 2 ((μ.prod volume).restrict A) ^ (2 : ℝ) =
        2 * eLpNorm D 2 ((μ.prod volume).restrict (positiveHalf A)) ^ (2 : ℝ) := by
  refine ⟨sq_eLpNorm_on_reflected_halves μ hA hSym (ContinuousLinearMap.id ℝ F) (fun _ => rfl) ?_ ?_ hu,
    sq_eLpNorm_on_reflected_halves μ hA hSym
      ((ContinuousLinearMap.compL ℝ (X × ℝ) (X × ℝ) F).flip endReflection)
      (fun A => norm_comp_endReflection A) ?_ ?_ hD⟩
  · intro p hp
    simp [evenEndValue, (show 0 < p.2 from hp.2).le]
  · intro p hp
    simp [evenEndValue, not_le_of_gt (show p.2 < 0 from hp.2)]
  · intro p hp
    simp [evenEndDerivative, (show 0 < p.2 from hp.2).le]
  · intro p hp
    simp [evenEndDerivative, not_le_of_gt (show p.2 < 0 from hp.2), ContinuousLinearMap.compL_apply]

end DropFormation.Manuscript.AppA.Lemma03EndReflection
