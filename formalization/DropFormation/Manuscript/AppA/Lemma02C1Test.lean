import DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
import DropFormation.Definitions.Geometry
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Density of smooth tests for the transported scalar density in Lemma A.2

A compactly supported C¹ test inside the open cut domain can be mollified
without leaving that domain. Its weak pairing follows by closure in the
product of the L² spaces for the test and its derivative.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal InnerProductSpace Pointwise Topology

namespace DropFormation.Manuscript.AppA.Lemma02C1Test

open Lemma03LocalMollify Lemma03MollifierConvergence Lemma03Translation

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem fderiv_mollify_c1 {ψ K : Cartesian → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hK : Continuous K) (hKc : HasCompactSupport K) :
    fderiv ℝ (mollify volume K ψ) = mollify volume K (fderiv ℝ ψ) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hConv : mollify volume K ψ = K ⋆[L, volume] ψ :=
    funext fun _ => convolution_lsmul_swap.symm
  have hL : L.precompR Cartesian =
      ContinuousLinearMap.lsmul ℝ ℝ (E := Cartesian →L[ℝ] ℝ) := by
    ext c A
    rfl
  funext x
  rw [hConv, (hψc.hasFDerivAt_convolution_right L
    (hK.integrable_of_hasCompactSupport hKc).locallyIntegrable hψ x).fderiv, hL]
  exact convolution_lsmul_swap

private theorem tendsto_mollifier_translate_error {F : Type*} [NormedAddCommGroup F]
    {f : Cartesian → F} (hf : MemLp f 2 volume) :
    Tendsto (fun t : Cartesian => eLpNorm (fun x => f (x - t) - f x) 2 volume)
      (𝓝 0) (𝓝 0) := by
  have hNeg : Tendsto (fun t : Cartesian => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : Cartesian)
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (tendsto_eLpNorm_translate_sub volume (by norm_num) hf).comp hNeg

/-- A smooth compactly supported test approximates a C¹ test and its first derivative in L²,
with support still inside the same open set. -/
theorem exists_smooth_approximation_c1 {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {ψ : Cartesian → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : Cartesian → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
      eLpNorm (φ - ψ) 2 (volume.restrict Ω) ≤ ε ∧
      eLpNorm (fderiv ℝ φ - fderiv ℝ ψ) 2 (volume.restrict Ω) ≤ ε := by
  have hψ₂ : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψc
  have hD₂ : MemLp (fderiv ℝ ψ) 2 volume :=
    (hψ.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport (hψc.fderiv ℝ)
  obtain ⟨ρ, hρ, hMargin⟩ := hψc.exists_cthickening_subset_open hΩ hψΩ
  have hShake := (ENNReal.tendsto_nhds_zero.1 (tendsto_mollifier_translate_error hψ₂) ε hε).and
    (ENNReal.tendsto_nhds_zero.1 (tendsto_mollifier_translate_error hD₂) ε hε)
  obtain ⟨δ, hδ, hSmall⟩ := Metric.eventually_nhds_iff_ball.1 hShake
  let r := min ρ δ
  have hr : 0 < r := lt_min hρ hδ
  let bump : ContDiffBump (0 : Cartesian) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let K := bump.normed volume
  let φ := mollify volume K ψ
  have hKc : HasCompactSupport K := bump.hasCompactSupport_normed
  have hKball : support K ⊆ ball (0 : Cartesian) r := by
    simpa only [K, bump.support_normed_eq] using
      (Subset.rfl : ball (0 : Cartesian) r ⊆ ball 0 r)
  have hφ : ContDiff ℝ ∞ φ := contDiff_mollify volume bump.contDiff_normed hKc
    (hψ₂.locallyIntegrable (by norm_num))
  have hφc : HasCompactSupport φ :=
    hψc.convolution (ContinuousLinearMap.lsmul ℝ ℝ).flip hKc
  have hφΩ : tsupport φ ⊆ Ω := by
    apply (closure_minimal ?_ Metric.isClosed_cthickening).trans hMargin
    intro x hx
    have hsum : x ∈ support K + support ψ :=
      support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ).flip hx
    rcases Set.mem_add.mp hsum with ⟨y, hy, z, hz, rfl⟩
    apply mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport ψ hz)
    simpa only [dist_eq_norm, add_sub_cancel_right, sub_zero] using
      (mem_ball.1 (hKball hy)).le.trans (min_le_left ρ δ)
  have hKδ (x : Cartesian) (hx : x ∈ support K) : x ∈ ball 0 δ :=
    ball_subset_ball (min_le_right ρ δ) (hKball hx)
  have hDφ := fderiv_mollify_c1 hψ hψc bump.continuous_normed hKc
  refine ⟨φ, hφ, hφc, hφΩ,
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_,
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_⟩
  · exact eLpNorm_mollify_sub_le volume bump.continuous_normed hKc bump.nonneg_normed
      bump.integral_normed hψ₂ (fun x hx => (hSmall x (hKδ x hx)).1)
  · change eLpNorm (fderiv ℝ (mollify volume K ψ) - fderiv ℝ ψ) 2 volume ≤ ε
    rw [hDφ]
    exact eLpNorm_mollify_sub_le volume bump.continuous_normed hKc bump.nonneg_normed
      bump.integral_normed hD₂ (fun x hx => (hSmall x (hKδ x hx)).2)

private abbrev TestLp (Ω : Set Cartesian) :=
  Lp ℝ 2 (volume.restrict Ω) × Lp (Cartesian →L[ℝ] ℝ) 2 (volume.restrict Ω)

private def c1TestPair (Ω : Set Cartesian) {ψ : Cartesian → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) : TestLp Ω :=
  ((hψ.continuous.memLp_of_hasCompactSupport hψc).toLp ψ,
    ((hψ.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport (hψc.fderiv ℝ)).toLp (fderiv ℝ ψ))

private def smoothTestPairs (Ω : Set Cartesian) : Set (TestLp Ω) :=
  {p | ∃ (ψ : Cartesian → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ),
    tsupport ψ ⊆ Ω ∧ p = c1TestPair Ω (hψ.of_le (by simp)) hψc}

private theorem norm_sub_toLp_le {F : Type*} [NormedAddCommGroup F] {Ω : Set Cartesian}
    {f g : Cartesian → F} (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : eLpNorm (f - g) 2 (volume.restrict Ω) ≤ ENNReal.ofReal ε) :
    ‖hf.toLp f - hg.toLp g‖ ≤ ε := by
  rw [← MemLp.toLp_sub, Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hε)

private theorem c1TestPair_mem_closure {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {ψ : Cartesian → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) : c1TestPair Ω hψ hψc ∈ closure (smoothTestPairs Ω) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨φ, hφ, hφc, hφΩ, hErr, hDErr⟩ := exists_smooth_approximation_c1 hΩ hψ hψc hψΩ
    (ε := ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  let hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  refine ⟨c1TestPair Ω hφ₁ hφc, ⟨φ, hφ, hφc, hφΩ, rfl⟩, ?_⟩
  rw [dist_comm, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  refine (max_le ?_ ?_).trans_lt (half_lt_self hε)
  · exact norm_sub_toLp_le (hφ₁.continuous.memLp_of_hasCompactSupport hφc)
      (hψ.continuous.memLp_of_hasCompactSupport hψc) (half_pos hε).le hErr
  · exact norm_sub_toLp_le
      ((hφ₁.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport (hφc.fderiv ℝ))
      ((hψ.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport (hψc.fderiv ℝ))
      (half_pos hε).le hDErr

private theorem inner_eq_integral_of_ae {Ω : Set Cartesian}
    {a b : Lp ℝ 2 (volume.restrict Ω)} {f g : Cartesian → ℝ}
    (ha : a =ᵐ[volume.restrict Ω] f) (hb : b =ᵐ[volume.restrict Ω] g) :
    ⟪a, b⟫_ℝ = ∫ x in Ω, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha, hb] with x hx hy
  rw [hx, hy, Real.inner_apply]

/-- The scalar weak pairing extends to the C¹ density used after a C² chart change. -/
theorem weakScalarPairing_c1 {Ω : Set Cartesian} (hΩ : IsOpen Ω) {v d : Cartesian → ℝ}
    (hv : MemLp v 2 (volume.restrict Ω)) (hd : MemLp d 2 (volume.restrict Ω)) (e : Cartesian)
    (hWeak : ∀ φ : Cartesian → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, fderiv ℝ φ x e * v x) = -(∫ x in Ω, φ x * d x))
    {ψ : Cartesian → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) :
    (∫ x in Ω, fderiv ℝ ψ x e * v x) = -(∫ x in Ω, ψ x * d x) := by
  let P := ContinuousLinearMap.apply ℝ ℝ e
  let eval := P.compLpL 2 (volume.restrict Ω)
  let left := fun w : TestLp Ω => ⟪eval w.2, hv.toLp v⟫_ℝ
  let right := fun w : TestLp Ω => -⟪w.1, hd.toLp d⟫_ℝ
  have hLeft : Continuous left := (eval.continuous.comp continuous_snd).inner continuous_const
  have hRight : Continuous right := (continuous_fst.inner continuous_const).neg
  have hEval {φ : Cartesian → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
      eval (c1TestPair Ω hφ hφc).2 =ᵐ[volume.restrict Ω] fun x => fderiv ℝ φ x e := by
    let hD : MemLp (fderiv ℝ φ) 2 (volume.restrict Ω) :=
      (hφ.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport (hφc.fderiv ℝ)
    change eval (hD.toLp (fderiv ℝ φ)) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ φ x e
    filter_upwards [P.coeFn_compLpL (p := 2) (hD.toLp (fderiv ℝ φ)), hD.coeFn_toLp] with x hx hy
    exact hx.trans (congrArg P hy)
  have hReplay {φ : Cartesian → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
      (left (c1TestPair Ω hφ hφc) = right (c1TestPair Ω hφ hφc)) ↔
        (∫ x in Ω, fderiv ℝ φ x e * v x) = -(∫ x in Ω, φ x * d x) := by
    have hValue : (c1TestPair Ω hφ hφc).1 =ᵐ[volume.restrict Ω] φ :=
      (hφ.continuous.memLp_of_hasCompactSupport hφc).coeFn_toLp
    dsimp only [left, right]
    rw [inner_eq_integral_of_ae (hEval hφ hφc) hv.coeFn_toLp,
      inner_eq_integral_of_ae hValue hd.coeFn_toLp]
  have hTests : smoothTestPairs Ω ⊆ {w | left w = right w} := by
    rintro _ ⟨φ, hφ, hφc, hφΩ, rfl⟩
    exact (hReplay (hφ.of_le (by simp)) hφc).2 (hWeak φ hφ hφc hφΩ)
  exact (hReplay hψ hψc).1
    (closure_minimal hTests (isClosed_eq hLeft hRight) (c1TestPair_mem_closure hΩ hψ hψc hψΩ))

private theorem integral_smul_proj {Ω : Set Cartesian} {k : Cartesian → ℝ}
    {f : Cartesian → Cartesian} (hk : MemLp k 2 (volume.restrict Ω))
    (hf : MemLp f 2 (volume.restrict Ω)) (P : Cartesian →L[ℝ] ℝ) :
    P (∫ x in Ω, k x • f x) = ∫ x in Ω, k x * P (f x) := by
  have hInt : Integrable (fun x => k x • f x) (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp (hf.smul hk)
  rw [← P.integral_comp_comm hInt]
  simp only [map_smul, smul_eq_mul]

private theorem memLp_test_directional {Ω : Set Cartesian} {ψ : Cartesian → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (e : Cartesian) :
    MemLp (fun x => fderiv ℝ ψ x e) 2 (volume.restrict Ω) :=
  ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hψc.fderiv_apply ℝ e)

/-- Weak integration by parts holds against compactly supported C¹ tests on the cut domain. -/
theorem weakDerivative_test_c1 {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {v : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume Ω v A) (hv : MemLp v 2 (volume.restrict Ω))
    (hA : MemLp A 2 (volume.restrict Ω)) {ψ : Cartesian → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (e : Cartesian) :
    (∫ x in Ω, fderiv ℝ ψ x e • v x) = -(∫ x in Ω, ψ x • A x e) := by
  let d := fun x => A x e
  have hd : MemLp d 2 (volume.restrict Ω) :=
    (ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' hA
  ext i
  let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  change P (∫ x in Ω, fderiv ℝ ψ x e • v x) = P (-(∫ x in Ω, ψ x • d x))
  have hSmooth (φ : Cartesian → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφΩ : tsupport φ ⊆ Ω) :
      (∫ x in Ω, fderiv ℝ φ x e * P (v x)) = -(∫ x in Ω, φ x * P (d x)) := by
    have h := congrArg P (hWeak e φ hφ hφc hφΩ)
    change P (∫ x in Ω, fderiv ℝ φ x e • v x) = P (-(∫ x in Ω, φ x • d x)) at h
    rw [integral_smul_proj (memLp_test_directional (hφ.of_le (by simp)) hφc e) hv P,
      map_neg, integral_smul_proj (hφ.continuous.memLp_of_hasCompactSupport hφc) hd P] at h
    exact h
  rw [integral_smul_proj (memLp_test_directional hψ hψc e) hv P, map_neg,
    integral_smul_proj (hψ.continuous.memLp_of_hasCompactSupport hψc) hd P]
  exact weakScalarPairing_c1 hΩ (P.comp_memLp' hv) (P.comp_memLp' hd) e
    hSmooth hψ hψc hψΩ

end

end DropFormation.Manuscript.AppA.Lemma02C1Test
