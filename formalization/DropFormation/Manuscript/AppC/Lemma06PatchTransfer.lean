import DropFormation.Manuscript.AppA.Lemma01Dilation
import DropFormation.Manuscript.AppA.Lemma02SlabSymmetry
import DropFormation.Manuscript.AppA.Lemma03WeakClosure
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppB.ScreenedPressureSlab
import DropFormation.Manuscript.AppC.Lemma02Dilation
import DropFormation.Manuscript.AppC.Lemma02RampCancellation
import DropFormation.Manuscript.AppC.Lemma02Stress
import DropFormation.Manuscript.AppC.Lemma02TubeDecay
import DropFormation.Manuscript.AppC.Lemma06DilationTraction

/-!
# Patch transfer from the quarter-window difference to unit slabs

Given the localized Stokes difference `(d, D, q)` on the quarter-window
`rampSlab b (Ioo (-(M/4)) (M/4))` from `Lemma06WindowWeak.quarterWindow_strainEnergy_le`,
this file packages the translation-dilation transfer onto local unit slabs centered at
`c₀ ∈ [-(M/4 - 5), M/4 - 5]` with radial scale `R₀ = b c₀`, verifying:

1. `eqOn_closure_of_ae_eq_open`: continuous functions that agree a.e. on an open set
   agree pointwise everywhere on its closure;
2. `holderData_zero` / `forceBound_zero`: zero data satisfies `HolderData` / `ForceBound`;
3. `l2Norm_strain_dilation_le`: the unit-slab `L²` norm of `strain (R₀ • D ∘ F)` is
   bounded by `√2 * √(∫_Ω strainDensity D)`;
4. `slabWeakSolution_patch_of_quarterWindow`: the rescaled triple `(W₀, G₀, p₀)` solves
   `SlabWeakSolution h₀ W₀ G₀ p₀ 0 0 0 0` on `unitSlab h₀ 1`.
-/

namespace DropFormation.Manuscript.AppC.Lemma06PatchTransfer

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

open AppA.Lemma01Dilation
open AppA.Lemma02SlabSymmetry
open AppA.Lemma03LocalMollify
open AppA.Lemma03WeakClosure
open AppA.Lemma05Statement
open AppB.Lemma01OrthogonalAction
open AppB.Lemma01PolarAverage
open AppB.Lemma01Statement
open AppB.Lemma01WeakSymmetry
open AppB.ScreenedPressureSlab
open Lemma02Dilation
open Lemma02RampCancellation
open Lemma02Stress
open Lemma02TubeDecay
open Lemma06DilationTraction

noncomputable section

/-- Two functions that are continuous on `closure U` and equal almost everywhere on an open
set `U` agree pointwise everywhere on `closure U`. -/
theorem eqOn_closure_of_ae_eq_open {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [T2Space F]
    {μ : Measure E} [μ.IsOpenPosMeasure] {U : Set E} (hU : IsOpen U)
    {f g : E → F} (hf : ContinuousOn f (closure U)) (hg : ContinuousOn g (closure U))
    (hAe : f =ᵐ[μ.restrict U] g) : Set.EqOn f g (closure U) := by
  have hEqU : Set.EqOn f g U := by
    intro x hx
    by_contra hne
    obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, hxV₂, hDisj⟩ := t2_separation hne
    have hO₁ : IsOpen (U ∩ f ⁻¹' V₁) := (hf.mono subset_closure).isOpen_inter_preimage hU hV₁
    have hO₂ : IsOpen (U ∩ g ⁻¹' V₂) := (hg.mono subset_closure).isOpen_inter_preimage hU hV₂
    let W : Set E := (U ∩ f ⁻¹' V₁) ∩ (U ∩ g ⁻¹' V₂)
    have hWOpen : IsOpen W := hO₁.inter hO₂
    have hxW : x ∈ W := ⟨⟨hx, hxV₁⟩, ⟨hx, hxV₂⟩⟩
    have hWSubU : W ⊆ U := fun _ hy => hy.1.1
    have hWPos : 0 < μ W := hWOpen.measure_pos μ ⟨x, hxW⟩
    have hWNull : (μ.restrict U) W = 0 := by
      refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hAe)
      intro hEq
      have hyV₁ : f y ∈ V₁ := hy.1.2
      have hyV₂ : g y ∈ V₂ := hy.2.2
      rw [hEq] at hyV₁
      exact hDisj.le_bot ⟨hyV₁, hyV₂⟩
    rw [Measure.restrict_apply hWOpen.measurableSet, inter_eq_left.mpr hWSubU] at hWNull
    exact hWPos.ne' hWNull
  intro x hx
  have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hfT : Filter.Tendsto f (𝓝[U] x) (𝓝 (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x subset_closure)
  have hgT : Filter.Tendsto g (𝓝[U] x) (𝓝 (g x)) :=
    (hg x hx).mono_left (nhdsWithin_mono x subset_closure)
  have hEv : f =ᶠ[𝓝[U] x] g := eventually_nhdsWithin_of_forall hEqU
  exact tendsto_nhds_unique hfT (hgT.congr' hEv.symm)

/-- Restricting a weak derivative to a measurable subset preserves `WeakDerivative`. -/
theorem weakDerivative_mono {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace G]
    {μ : Measure G} {Ω₁ Ω₂ : Set G} (hSub : Ω₁ ⊆ Ω₂)
    (hMeas₁ : MeasurableSet Ω₁) (hMeas₂ : MeasurableSet Ω₂)
    {u : G → F} {D : G → G →L[ℝ] F} (h : WeakDerivative μ Ω₂ u D) :
    WeakDerivative μ Ω₁ u D := by
  intro e ψ hψ hSupp hTSupp
  have hEq := h e ψ hψ hSupp (hTSupp.trans hSub)
  have hZero : ∀ y ∉ Ω₁, ψ y = 0 ∧ fderiv ℝ ψ y = 0 := by
    intro y hy
    have hyT : y ∉ tsupport ψ := fun hmem => hy (hTSupp hmem)
    have hNear : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyT
    refine ⟨hNear.eq_of_nhds, ?_⟩
    rw [hNear.fderiv_eq]
    simp
  have hL : (∫ y in Ω₁, (fderiv ℝ ψ y) e • u y ∂μ) =
      ∫ y in Ω₂, (fderiv ℝ ψ y) e • u y ∂μ := by
    rw [← integral_indicator hMeas₁, ← integral_indicator hMeas₂]
    congr 1
    ext y
    by_cases hy₁ : y ∈ Ω₁
    · rw [indicator_of_mem hy₁, indicator_of_mem (hSub hy₁)]
    · rw [indicator_of_notMem hy₁]
      by_cases hy₂ : y ∈ Ω₂
      · rw [indicator_of_mem hy₂, (hZero y hy₁).2]
        simp
      · rw [indicator_of_notMem hy₂]
  have hR : (∫ y in Ω₁, ψ y • D y e ∂μ) =
      ∫ y in Ω₂, ψ y • D y e ∂μ := by
    rw [← integral_indicator hMeas₁, ← integral_indicator hMeas₂]
    congr 1
    ext y
    by_cases hy₁ : y ∈ Ω₁
    · rw [indicator_of_mem hy₁, indicator_of_mem (hSub hy₁)]
    · rw [indicator_of_notMem hy₁]
      by_cases hy₂ : y ∈ Ω₂
      · rw [indicator_of_mem hy₂, (hZero y hy₁).1]
        simp
      · rw [indicator_of_notMem hy₂]
  rw [hL, hR, hEq]

/-- Zero maps have zero `HolderData` of every order on any open set. -/
theorem holderData_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    (k : ℕ) (β : ℝ) : HolderData U (0 : E → F) k β 0 := by
  have hAgree : ∀ j ≤ k, Set.EqOn (fun _ : E => (0 : SpatialJet E F j))
      (iteratedFDerivWithin ℝ j (0 : E → F) U) U := by
    intro j _ x hx
    change (0 : SpatialJet E F j) = iteratedFDerivWithin ℝ j (fun _ : E => (0 : F)) U x
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((contDiff_const : ContDiff ℝ j (fun _ : E => (0 : F))).contDiffAt) hx]
    cases j with
    | zero =>
      ext m
      simp
    | succ n =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n) (0 : F)]
      rfl
  let J : ClosedPatchJets U (0 : E → F) k :=
    { isOpen := hU
      contDiffOn := contDiffOn_const
      jet := fun j _ => 0
      agree := hAgree
      continuous := fun _ _ => continuousOn_const }
  refine ⟨J, fun _ => 0, 0, ?_, by simp⟩
  refine ⟨fun _ _ => le_rfl, le_rfl, fun j _ x _ => by simp [J],
    fun x _ y _ _ => by simp [J]⟩

/-- Zero fields have zero `ForceBound` of every order on any open set. -/
theorem forceBound_zero {U : Set Cartesian} (hU : IsOpen U) (β : ℝ) :
    ∀ k : ℕ, ForceBound U β (0 : Cartesian → Cartesian) 0 k
  | 0 => ⟨le_rfl, aestronglyMeasurable_zero, Filter.Eventually.of_forall fun _ => by simp⟩
  | n + 1 => holderData_zero hU n β

private theorem eq_sum_coordVector (v : Cartesian) :
    v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- The operator norm squared of `strain A` is bounded by `strainDensity A`. -/
theorem norm_strain_sq_le_strainDensity (A : Cartesian →L[ℝ] Cartesian) :
    ‖strain A‖ ^ 2 ≤ strainDensity A := by
  have hSD : strainDensity A = ∑ j : Fin 3, ‖strain A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
    unfold strainDensity gradientDensity
    rfl
  have hNonneg : 0 ≤ Real.sqrt (strainDensity A) := Real.sqrt_nonneg _
  have hNorm : ‖strain A‖ ≤ Real.sqrt (strainDensity A) := by
    refine ContinuousLinearMap.opNorm_le_bound _ hNonneg fun v => ?_
    have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := eq_sum_coordVector v
    calc
      ‖strain A v‖ = ‖∑ j : Fin 3, v j • strain A (EuclideanSpace.single j (1 : ℝ))‖ := by
        conv_lhs => rw [hv]
        simp [map_sum, map_smul]
      _ ≤ ∑ j : Fin 3, |v j| * ‖strain A (EuclideanSpace.single j (1 : ℝ))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑ j : Fin 3, |v j| ^ 2) *
            Real.sqrt (∑ j : Fin 3, ‖strain A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (‖v‖ ^ 2) * Real.sqrt (strainDensity A) := by
        rw [EuclideanSpace.real_norm_sq_eq, hSD]
        simp only [sq_abs]
      _ = ‖v‖ * Real.sqrt (strainDensity A) := by
        rw [Real.sqrt_sq (norm_nonneg v)]
      _ = Real.sqrt (strainDensity A) * ‖v‖ := mul_comm _ _
  calc
    ‖strain A‖ ^ 2 ≤ (Real.sqrt (strainDensity A)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ = strainDensity A := by
      rw [hSD]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem strain_smul (r : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    strain (r • A) = r • strain A := by
  have hAdj : (r • A).adjoint = r • A.adjoint := by
    apply ContinuousLinearMap.ext
    intro v
    refine ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, smul_apply,
      real_inner_smul_right, smul_apply, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
  ext v i
  change (1 / 2 : ℝ) * ((r • A) v i + (r • A).adjoint v i) =
    r * ((1 / 2 : ℝ) * (A v i + A.adjoint v i))
  rw [hAdj]
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem strainDensity_nonneg (A : Cartesian →L[ℝ] Cartesian) :
    0 ≤ strainDensity A := by
  unfold strainDensity gradientDensity
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The `L²` norm of the rescaled strain difference on a unit slab patch `U₀ ⊆ F⁻¹' Ω`
is bounded by `√2 * √(∫_Ω strainDensity D)`. -/
theorem l2Norm_strain_dilation_le {U₀ Ω : Set Cartesian} {c : Cartesian} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hR₀_half : (1 / 2 : ℝ) ≤ R₀)
    (_hU₀Meas : MeasurableSet U₀) (hΩMeas : MeasurableSet Ω)
    (hSub : U₀ ⊆ normalizedDomain c R₀ hR₀.ne' Ω)
    {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hStrainInt : IntegrableOn (fun x => strainDensity (D x)) Ω) :
    let F := dilation c R₀ hR₀.ne'
    l2Norm U₀ (fun y => strain (R₀ • D (F y))) ≤
      Real.sqrt 2 * Real.sqrt (∫ x in Ω, strainDensity (D x)) := by
  intro F
  let Ω' : Set Cartesian := normalizedDomain c R₀ hR₀.ne' Ω
  let f : Cartesian → ℝ := Ω.indicator (fun x => strainDensity (D x))
  have hfInt : Integrable f volume := hStrainInt.integrable_indicator hΩMeas
  have hfPullInt : Integrable (fun y => R₀ ^ 2 * f (F y)) volume := by
    have hShift : Integrable (fun x => f (x + c)) volume := hfInt.comp_add_right c
    have hDil : Integrable (fun y => f (R₀ • y + c)) volume := hShift.comp_smul hR₀.ne'
    exact hDil.const_mul (R₀ ^ 2)
  have hfIndEq (y : Cartesian) :
      f (F y) = Ω'.indicator (fun z => strainDensity (D (F z))) y := by
    by_cases hy : y ∈ Ω'
    · have hFy : F y ∈ Ω := hy
      simp only [f, Ω', indicator_of_mem hFy, indicator_of_mem hy]
    · have hFy : F y ∉ Ω := hy
      simp only [f, Ω', indicator_of_notMem hFy, indicator_of_notMem hy]
  have hNonnegPull : ∀ y : Cartesian, 0 ≤ R₀ ^ 2 * f (F y) := fun y =>
    mul_nonneg (sq_nonneg R₀) (by
      by_cases hy : F y ∈ Ω
      · simp only [f, indicator_of_mem hy]
        exact strainDensity_nonneg _
      · simp only [f, indicator_of_notMem hy, le_rfl])
  have hΩ'Meas : MeasurableSet Ω' := F.continuous.measurable hΩMeas
  have hLInt : (∫⁻ y in U₀, ‖strain (R₀ • D (F y))‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (∫ y : Cartesian, R₀ ^ 2 * f (F y)) := by
    have hPt (y : Cartesian) :
        ‖strain (R₀ • D (F y))‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (R₀ ^ 2 * strainDensity (D (F y))) := by
      have hSq : ‖strain (R₀ • D (F y))‖ ^ 2 ≤ R₀ ^ 2 * strainDensity (D (F y)) := by
        rw [strain_smul, norm_smul, Real.norm_of_nonneg hR₀.le, mul_pow]
        exact mul_le_mul_of_nonneg_left (norm_strain_sq_le_strainDensity (D (F y))) (sq_nonneg _)
      calc
        ‖strain (R₀ • D (F y))‖ₑ ^ (2 : ℝ)
          = (‖strain (R₀ • D (F y))‖₊ : ℝ≥0∞) ^ (2 : ℕ) := by
              rw [enorm_eq_nnnorm, ENNReal.rpow_two]
        _ = ENNReal.ofReal (‖strain (R₀ • D (F y))‖ ^ 2) := by
              rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnnorm]
        _ ≤ ENNReal.ofReal (R₀ ^ 2 * strainDensity (D (F y))) :=
              ENNReal.ofReal_le_ofReal hSq
    calc
      (∫⁻ y in U₀, ‖strain (R₀ • D (F y))‖ₑ ^ (2 : ℝ))
        ≤ ∫⁻ y in U₀, ENNReal.ofReal (R₀ ^ 2 * strainDensity (D (F y))) :=
            lintegral_mono fun y => hPt y
      _ ≤ ∫⁻ y in Ω', ENNReal.ofReal (R₀ ^ 2 * strainDensity (D (F y))) :=
            lintegral_mono_set hSub
      _ = ∫⁻ y, Ω'.indicator (fun z => ENNReal.ofReal (R₀ ^ 2 * strainDensity (D (F z)))) y := by
            rw [← lintegral_indicator hΩ'Meas]
      _ = ∫⁻ y, ENNReal.ofReal (R₀ ^ 2 * f (F y)) := by
            congr 1; ext y
            by_cases hy : y ∈ Ω'
            · simp only [indicator_of_mem hy, hfIndEq y]
            · simp only [indicator_of_notMem hy, hfIndEq y, mul_zero, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal (∫ y : Cartesian, R₀ ^ 2 * f (F y)) :=
            (ofReal_integral_eq_lintegral_ofReal hfPullInt
              (Filter.Eventually.of_forall hNonnegPull)).symm
  have hIntVal : (∫ y : Cartesian, R₀ ^ 2 * f (F y)) ≤
      2 * ∫ x in Ω, strainDensity (D x) := by
    have hComp : (∫ y : Cartesian, f (F y)) = (R₀ ^ 3)⁻¹ * ∫ x : Cartesian, f x :=
      integral_comp_dilation c hR₀ f
    have hNonnegΩ : 0 ≤ ∫ x in Ω, strainDensity (D x) :=
      setIntegral_nonneg hΩMeas fun x _ => strainDensity_nonneg _
    have hRinv : R₀⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR₀_half
      simpa using this
    calc
      (∫ y : Cartesian, R₀ ^ 2 * f (F y)) = R₀ ^ 2 * ∫ y : Cartesian, f (F y) :=
        integral_const_mul _ _
      _ = R₀ ^ 2 * ((R₀ ^ 3)⁻¹ * ∫ x : Cartesian, f x) := by rw [hComp]
      _ = R₀⁻¹ * ∫ x in Ω, strainDensity (D x) := by
        rw [← integral_indicator hΩMeas]
        have hEqScal : R₀ ^ 2 * (R₀ ^ 3)⁻¹ = R₀⁻¹ := by field_simp [hR₀.ne']
        rw [← mul_assoc, hEqScal]
      _ ≤ 2 * ∫ x in Ω, strainDensity (D x) :=
        mul_le_mul_of_nonneg_right hRinv hNonnegΩ
  have hLInt2 : (∫⁻ y in U₀, ‖strain (R₀ • D (F y))‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (2 * ∫ x in Ω, strainDensity (D x)) :=
    hLInt.trans (ENNReal.ofReal_le_ofReal hIntVal)
  have hToReal : (∫⁻ y in U₀, ‖strain (R₀ • D (F y))‖ₑ ^ (2 : ℝ)).toReal ≤
      2 * ∫ x in Ω, strainDensity (D x) := by
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (by norm_num) (setIntegral_nonneg hΩMeas fun x _ => strainDensity_nonneg (D x)))
      hLInt2
  rw [l2Norm, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (setIntegral_nonneg hΩMeas fun x _ => strainDensity_nonneg (D x))]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg hToReal (by norm_num)

/-- Transfers the localized Stokes difference `(d, D, q)` on `Ω = rampSlab b (Ioo (-(M/4)) (M/4))`
to a `SlabWeakSolution` on the local rescaled unit slab `unitSlab h₀ 1`. -/
theorem slabWeakSolution_patch_of_quarterWindow
    {b : ℝ → ℝ} {M c₀ R₀ : ℝ}
    (hBCont : Continuous b)
    (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 2) (hc₀ : |c₀| ≤ M / 4 - 5)
    (hh₀Cont : ∀ z ∈ Ioo (-1 : ℝ) 1, ContinuousAt (fun t => b (c₀ + R₀ * t) / R₀) z)
    {d : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    {q : Cartesian → ℝ}
    (hWeak : WeakDerivative volume (rampSlab b (Ioo (-(M / 4)) (M / 4))) d D)
    (hdL2 : MemLp d 2 (volume.restrict (rampSlab b (Ioo (-(M / 4)) (M / 4)))))
    (hDL2 : MemLp D 2 (volume.restrict (rampSlab b (Ioo (-(M / 4)) (M / 4)))))
    (hqL2 : MemLp q 2 (volume.restrict (rampSlab b (Ioo (-(M / 4)) (M / 4)))))
    (hdRot : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (rampSlab b (Ioo (-(M / 4)) (M / 4))),
      d (rotateCartesian φ x) = rotateCartesian φ (d x))
    (hdSwirl : ∀ᵐ x ∂volume.restrict (rampSlab b (Ioo (-(M / 4)) (M / 4))),
      -x 1 * d x 0 + x 0 * d x 1 = 0)
    (hDiv : ∀ᵐ x ∂volume.restrict (rampSlab b (Ioo (-(M / 4)) (M / 4))),
      divergenceOf (D x) = 0)
    (hqRot : ∀ θA : Real.Angle,
      (fun x => q (rotation θA x)) =ᵐ[volume.restrict (rampSlab b (Ioo (-(M / 4)) (M / 4)))] q)
    (hEndWeak : EndSupportedWeakTraction (rampSlab b (Ioo (-(M / 4)) (M / 4)))
      (-(M / 4)) (M / 4) q D) :
    let h₀ : ℝ → ℝ := fun z => b (c₀ + R₀ * z) / R₀
    let c : Cartesian := WithLp.toLp 2 ![0, 0, c₀]
    let F := dilation c R₀ hR₀.ne'
    let W₀ : Cartesian → Cartesian := fun y => d (F y)
    let G₀ : Cartesian → Tensor := fun y => R₀ • D (F y)
    let p₀ : Cartesian → ℝ := fun y => R₀ * q (F y)
    SlabWeakSolution h₀ W₀ G₀ p₀ 0 0 0 0 := by
  intro h₀ c F W₀ G₀ p₀
  let Ω : Set Cartesian := rampSlab b (Ioo (-(M / 4)) (M / 4))
  let U₀ : Set Cartesian := unitSlab h₀ 1
  let Ω' : Set Cartesian := normalizedDomain c R₀ hR₀.ne' Ω
  have hΩOpen : IsOpen Ω := by
    have hAxi : Continuous (fun x : Cartesian => x 2) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    have hTrans : Continuous transversePart :=
      continuous_fst.comp (continuous_periodicProjection 1)
    exact (isOpen_Ioo.preimage hAxi).inter (isOpen_lt hTrans.norm (hBCont.comp hAxi))
  have hΩMeas : MeasurableSet Ω := hΩOpen.measurableSet
  have hU₀Open : IsOpen U₀ := isOpen_unitSlab hh₀Cont
  have hU₀Meas : MeasurableSet U₀ := hU₀Open.measurableSet
  have hΩ'Meas : MeasurableSet Ω' := F.continuous.measurable hΩMeas
  have hF_coord (y : Cartesian) :
      (F y) 0 = R₀ * y 0 ∧ (F y) 1 = R₀ * y 1 ∧ (F y) 2 = c₀ + R₀ * y 2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp [F, dilation_apply, c]
      try ring
  have hF_trans (y : Cartesian) :
      ‖transversePart (F y)‖ = R₀ * ‖transversePart y‖ := by
    have hEq : transversePart (F y) = R₀ • transversePart y := by
      ext i; fin_cases i
      · exact (hF_coord y).1
      · exact (hF_coord y).2.1
    rw [hEq, norm_smul, Real.norm_of_nonneg hR₀.le]
  have hSub : U₀ ⊆ Ω' := by
    intro y hy
    change |y 2| < 1 ∧ ‖transversePart y‖ < h₀ (y 2) at hy
    have hy2 : -(M / 4) < (F y) 2 ∧ (F y) 2 < M / 4 := by
      rw [(hF_coord y).2.2]
      have hyAbs := abs_lt.mp hy.1
      have hcAbs := abs_le.mp hc₀
      have hMul : |R₀ * y 2| < 2 := by
        rw [abs_mul, abs_of_pos hR₀]
        nlinarith [hyAbs.1, hyAbs.2, hR₀_le]
      have hMul2 := abs_lt.mp hMul
      constructor <;> linarith [hcAbs.1, hcAbs.2, hMul2.1, hMul2.2]
    have hyTr : ‖!₂[(F y) 0, (F y) 1]‖ < b ((F y) 2) := by
      change ‖transversePart (F y)‖ < b ((F y) 2)
      rw [hF_trans y, (hF_coord y).2.2]
      exact (lt_div_iff₀' hR₀).mp hy.2
    exact ⟨hy2, hyTr⟩
  have hQMP : Measure.QuasiMeasurePreserving F (volume.restrict Ω') (volume.restrict Ω) :=
    dilation_quasiMeasurePreserving c hR₀ hΩMeas
  have hRestMono : volume.restrict U₀ ≤ volume.restrict Ω' :=
    Measure.restrict_mono hSub le_rfl
  have hF_rot (φ : ℝ) (y : Cartesian) : F (rotateCartesian φ y) = rotateCartesian φ (F y) := by
    ext i
    fin_cases i <;>
    · simp [F, dilation_apply, c, rotateCartesian]
      try ring
  have hF_rotAng (θA : Real.Angle) (y : Cartesian) :
      F (rotation θA y) = rotation θA (F y) := by
    induction θA using Real.Angle.induction_on with
    | _ φ => exact hF_rot φ y
  have hW_L2 : MemLp W₀ 2 (volume.restrict U₀) :=
    (memLp_comp_dilation c hR₀ hΩMeas hdL2).mono_measure hRestMono
  have hG_L2 : MemLp G₀ 2 (volume.restrict U₀) :=
    ((memLp_comp_dilation c hR₀ hΩMeas hDL2).const_smul R₀).mono_measure hRestMono
  have hp_L2 : MemLp p₀ 2 (volume.restrict U₀) :=
    ((memLp_comp_dilation c hR₀ hΩMeas hqL2).const_smul R₀).mono_measure hRestMono
  have hW_weak : WeakDerivative volume U₀ W₀ G₀ :=
    weakDerivative_mono hSub hU₀Meas hΩ'Meas (weakDerivative_dilation c hR₀ hΩMeas hWeak)
  have hSymm : SlabSymmetric h₀ 1 W₀ := by
    constructor
    · intro φ
      have hEv := ae_restrict_of_ae_restrict_of_subset hSub (hQMP.ae_eq_comp (hdRot φ))
      filter_upwards [hEv] with y hy
      change d (F (rotateCartesian φ y)) = rotateCartesian φ (d (F y))
      rw [hF_rot φ y]
      exact hy
    · have hEv := ae_restrict_of_ae_restrict_of_subset hSub (hQMP.ae_eq_comp hdSwirl)
      filter_upwards [hEv] with y hy
      change -(F y) 1 * d (F y) 0 + (F y) 0 * d (F y) 1 = 0 at hy
      rw [(hF_coord y).1, (hF_coord y).2.1] at hy
      have hMulZero : R₀ * (-y 1 * W₀ y 0 + y 0 * W₀ y 1) = 0 := by
        simpa [W₀] using (by linarith only [hy] : R₀ * (-y 1 * d (F y) 0 + y 0 * d (F y) 1) = 0)
      exact (mul_eq_zero.mp hMulZero).resolve_left hR₀.ne'
  have hp_ax : ∀ θA : Real.Angle,
      (fun y => p₀ (rotation θA y)) =ᵐ[volume.restrict U₀] p₀ := by
    intro θA
    have hEv := ae_restrict_of_ae_restrict_of_subset hSub (hQMP.ae_eq_comp (hqRot θA))
    filter_upwards [hEv] with y hy
    change R₀ * q (F (rotation θA y)) = R₀ * q (F y)
    rw [hF_rotAng θA y]
    exact congrArg (R₀ * ·) hy
  have hDiv0 : ∀ᵐ y ∂volume.restrict U₀, divergenceOf (G₀ y) = 0 := by
    have hEv : ∀ᵐ y ∂volume.restrict Ω', divergenceOf (D (F y)) = 0 :=
      hQMP.ae_eq_comp hDiv
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hEv] with y hy
    change divergenceOf (R₀ • D (F y)) = 0
    have hLin : divergenceOf (R₀ • D (F y)) = R₀ * divergenceOf (D (F y)) := by
      simp [divergenceOf, Finset.mul_sum]
    rw [hLin, hy, mul_zero]
  have hMom : ∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → EndSupportedTest v →
      CartesianAxisymmetricOn U₀ v →
      (∀ y ∈ U₀, -y 1 * v y 0 + y 0 * v y 1 = 0) →
      ∫ y in U₀, frobeniusPairing (stress 1 (p₀ y) (G₀ y) + 0) (fderiv ℝ v y) =
        (∫ y in U₀, ⟪(0 : Cartesian), v y⟫_ℝ) +
          lateralPairing h₀ 1 v fun θ z => (0 : Cartesian → Cartesian) (wallPoint h₀ θ z) := by
    intro v hv1 hEnd _ _
    simp only [add_zero, inner_zero_left, integral_zero, zero_add]
    have hLat0 : lateralPairing h₀ 1 v
        (fun θ z => (0 : Cartesian → Cartesian) (wallPoint h₀ θ z)) = 0 := by
      simp [lateralPairing]
    rw [hLat0]
    obtain ⟨K, hK, hKSub, hVSupp⟩ := hEnd
    let φ : Cartesian → Cartesian := rescaleField c R₀ hR₀.ne' v
    have hφ1 : ContDiff ℝ 1 φ := contDiff_rescaleField c R₀ hR₀.ne' hv1
    have hφWeak : WeakDerivative volume Ω φ (fderiv ℝ φ) := weakDerivative_fderiv hφ1
    have hΩFin : volume Ω < ⊤ := by
      have hCompIcc : IsCompact (Icc (-(M / 4)) (M / 4)) := isCompact_Icc
      obtain ⟨Bmax, hBmax⟩ := hCompIcc.exists_bound_of_continuousOn hBCont.continuousOn
      have hBdΩ : Ω ⊆ Metric.closedBall (0 : Cartesian) (|M / 4| + max Bmax 0 + 1) := by
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right]
        have hx2Abs : |x 2| ≤ M / 4 := abs_le.mpr ⟨hx.1.1.le, hx.1.2.le⟩
        have hx2Win : x 2 ∈ Icc (-(M / 4)) (M / 4) := ⟨hx.1.1.le, hx.1.2.le⟩
        have hxTr : ‖!₂[x 0, x 1]‖ ≤ max Bmax 0 :=
          hx.2.le.trans (((le_abs_self _).trans (hBmax (x 2) hx2Win)).trans (le_max_left _ _))
        have hNormSq : ‖x‖ ^ 2 = ‖!₂[x 0, x 1]‖ ^ 2 + (x 2) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          simp [Fin.sum_univ_three, Fin.sum_univ_two]
        have hNormSqLe : ‖x‖ ^ 2 ≤ (|M / 4| + max Bmax 0 + 1) ^ 2 := by
          have h1 : ‖!₂[x 0, x 1]‖ ^ 2 ≤ (max Bmax 0) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hxTr 2
          have h2 : (x 2) ^ 2 ≤ |M / 4| ^ 2 := by
            rw [← sq_abs (x 2)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hx2Abs.trans (le_abs_self _)) 2
          nlinarith [abs_nonneg (M / 4), le_max_right Bmax 0]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hNormSqLe
      exact lt_of_le_of_lt (measure_mono hBdΩ)
        (isCompact_closedBall (0 : Cartesian) _).measure_lt_top
    have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩFin.ne
    have hBoundedΩ : Bornology.IsBounded (closure Ω) := by
      obtain ⟨Bmax, hBmax⟩ := isCompact_Icc.exists_bound_of_continuousOn hBCont.continuousOn
      have hBdΩ : Ω ⊆ Metric.closedBall (0 : Cartesian) (|M / 4| + max Bmax 0 + 1) := by
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right]
        have hx2Abs : |x 2| ≤ M / 4 := abs_le.mpr ⟨hx.1.1.le, hx.1.2.le⟩
        have hxTr : ‖!₂[x 0, x 1]‖ ≤ max Bmax 0 :=
          hx.2.le.trans (((le_abs_self _).trans
            (hBmax (x 2) ⟨hx.1.1.le, hx.1.2.le⟩)).trans (le_max_left _ _))
        have hNormSq : ‖x‖ ^ 2 = ‖!₂[x 0, x 1]‖ ^ 2 + (x 2) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          simp [Fin.sum_univ_three, Fin.sum_univ_two]
        have hNormSqLe : ‖x‖ ^ 2 ≤ (|M / 4| + max Bmax 0 + 1) ^ 2 := by
          have h1 : ‖!₂[x 0, x 1]‖ ^ 2 ≤ (max Bmax 0) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hxTr 2
          have h2 : (x 2) ^ 2 ≤ |M / 4| ^ 2 := by
            rw [← sq_abs (x 2)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hx2Abs.trans (le_abs_self _)) 2
          nlinarith [abs_nonneg (M / 4), le_max_right Bmax 0]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hNormSqLe
      exact (Metric.isBounded_closedBall.subset (closure_minimal hBdΩ Metric.isClosed_closedBall))
    have hCompΩ : IsCompact (closure Ω) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hBoundedΩ
    have hφL2 : MemLp φ 2 (volume.restrict Ω) := by
      obtain ⟨Cφ, hCφ⟩ := hCompΩ.exists_bound_of_continuousOn hφ1.continuous.continuousOn
      exact MemLp.of_bound hφ1.continuous.aestronglyMeasurable Cφ
        ((ae_restrict_mem hΩMeas).mono fun x hx => hCφ x (subset_closure hx))
    have hDφL2 : MemLp (fderiv ℝ φ) 2 (volume.restrict Ω) := by
      have hContDφ : Continuous (fderiv ℝ φ) := (contDiff_one_iff_fderiv.mp hφ1).2
      obtain ⟨CDφ, hCDφ⟩ := hCompΩ.exists_bound_of_continuousOn hContDφ.continuousOn
      exact MemLp.of_bound hContDφ.aestronglyMeasurable CDφ
        ((ae_restrict_mem hΩMeas).mono fun x hx => hCDφ x (subset_closure hx))
    let K' : Set ℝ := (fun t : ℝ => c₀ + R₀ * t) '' K
    have hK' : IsCompact K' :=
      hK.image (continuous_const.add (continuous_const.mul continuous_id))
    have hK'Sub : K' ⊆ Ioo (-(M / 4)) (M / 4) := by
      rintro _ ⟨t, ht, rfl⟩
      have htAbs := abs_lt.mpr (hKSub ht)
      have hcAbs := abs_le.mp hc₀
      have hMul : |R₀ * t| < 2 := by
        rw [abs_mul, abs_of_pos hR₀]
        nlinarith [htAbs, hR₀_le, abs_nonneg t]
      have hMul2 := abs_lt.mp hMul
      constructor <;> linarith [hcAbs.1, hcAbs.2, hMul2.1, hMul2.2]
    have hφSupp : ∀ x : Cartesian, x 2 ∉ K' → φ x = 0 ∧ fderiv ℝ φ x = 0 := by
      intro x hxK'
      have hxNotK : (F.symm x) 2 ∉ K := by
        intro hy
        apply hxK'
        refine ⟨(F.symm x) 2, hy, ?_⟩
        have hEq := (hF_coord (F.symm x)).2.2
        rw [F.apply_symm_apply x] at hEq
        exact hEq.symm
      obtain ⟨hV₀, hDV₀⟩ := hVSupp (F.symm x) hxNotK
      have hφx : φ x = 0 := by
        change R₀ • v (F.symm x) = 0
        rw [hV₀, smul_zero]
      have hDφx : fderiv ℝ φ x = 0 := by
        rw [(hasFDerivAt_rescaleField c R₀ hR₀.ne' (hv1.differentiable (by simp) _)).fderiv, hDV₀]
      exact ⟨hφx, hDφx⟩
    have hTest := hEndWeak φ (fderiv ℝ φ) hφWeak hφL2 hDφL2 ⟨K', hK', hK'Sub, hφSupp⟩
    have hDφ_eq (y : Cartesian) : fderiv ℝ φ (F y) = fderiv ℝ v y := by
      rw [(hasFDerivAt_rescaleField c R₀ hR₀.ne' (hv1.differentiable (by simp) _)).fderiv,
        F.symm_apply_apply]
    let integrand : Cartesian → ℝ := fun x =>
      frobeniusPairing (stress 1 (q x) (D x)) (fderiv ℝ φ x)
    have hSupportU₀ : ∀ x ∈ Ω, x ∉ F '' U₀ → integrand x = 0 := by
      intro x hxΩ hxNotIm
      have hxNotK : (F.symm x) 2 ∉ K := by
        intro hyK
        apply hxNotIm
        refine ⟨F.symm x, ?_, F.apply_symm_apply x⟩
        have hy2 : |(F.symm x) 2| < 1 := abs_lt.mpr (hKSub hyK)
        have hTransSymm : ‖transversePart (F.symm x)‖ < h₀ ((F.symm x) 2) := by
          have hFF := hF_trans (F.symm x)
          rw [F.apply_symm_apply x] at hFF
          have hxTr : ‖transversePart x‖ < b (x 2) := hxΩ.2
          have hx2Eq : x 2 = c₀ + R₀ * (F.symm x) 2 := by
            have := (hF_coord (F.symm x)).2.2
            rw [F.apply_symm_apply x] at this
            exact this
          change ‖transversePart (F.symm x)‖ < b (c₀ + R₀ * (F.symm x) 2) / R₀
          rw [lt_div_iff₀' hR₀, ← hFF, ← hx2Eq]
          exact hxTr
        exact ⟨hy2, hTransSymm⟩
      have hxNotK' : x 2 ∉ K' := by
        rintro ⟨t, htK, htEq⟩
        apply hxNotK
        have hEq := (hF_coord (F.symm x)).2.2
        rw [F.apply_symm_apply x, ← htEq] at hEq
        have htSymm : (F.symm x) 2 = t :=
          mul_left_cancel₀ hR₀.ne' (by linarith only [hEq] : R₀ * (F.symm x) 2 = R₀ * t)
        rwa [htSymm]
      have hDφ0 : fderiv ℝ φ x = 0 := (hφSupp x hxNotK').2
      simp [integrand, hDφ0, frobeniusPairing]
    have hIndEq : ∀ y : Cartesian,
        U₀.indicator (fun z => integrand (F z)) y = Ω.indicator integrand (F y) := by
      intro y
      by_cases hyU : y ∈ U₀
      · have hFyΩ : F y ∈ Ω := hSub hyU
        simp only [indicator_of_mem hyU, indicator_of_mem hFyΩ]
      · simp only [indicator_of_notMem hyU]
        by_cases hFyΩ : F y ∈ Ω
        · rw [indicator_of_mem hFyΩ]
          refine (hSupportU₀ (F y) hFyΩ ?_).symm
          rintro ⟨y', hy'U, hy'Eq⟩
          exact hyU (F.injective hy'Eq ▸ hy'U)
        · rw [indicator_of_notMem hFyΩ]
    have hIntU₀ : (∫ y in U₀, integrand (F y)) = (R₀ ^ 3)⁻¹ * ∫ x in Ω, integrand x := by
      rw [← integral_indicator hU₀Meas, ← integral_indicator hΩMeas]
      simp_rw [hIndEq]
      exact integral_comp_dilation c hR₀ (Ω.indicator integrand)
    have hPair (y : Cartesian) :
        frobeniusPairing (stress 1 (p₀ y) (G₀ y)) (fderiv ℝ v y) = R₀ * integrand (F y) := by
      have hStr : stress 1 (R₀ * q (F y)) (R₀ • D (F y)) = R₀ • stress 1 (q (F y)) (D (F y)) :=
        stress_radiusDilation R₀ (q (F y)) (D (F y))
      change frobeniusPairing (stress 1 (R₀ * q (F y)) (R₀ • D (F y))) (fderiv ℝ v y) = _
      rw [hStr, ← hDφ_eq y]
      simp only [integrand, frobeniusPairing, smul_apply,
        real_inner_smul_left, Finset.mul_sum]
    calc
      (∫ y in U₀, frobeniusPairing (stress 1 (p₀ y) (G₀ y)) (fderiv ℝ v y))
        = ∫ y in U₀, R₀ * integrand (F y) := by
            congr 1; ext y; exact hPair y
      _ = R₀ * ∫ y in U₀, integrand (F y) := integral_const_mul _ _
      _ = R₀ * ((R₀ ^ 3)⁻¹ * ∫ x in Ω, integrand x) := by rw [hIntU₀]
      _ = 0 := by
            have hZero : (∫ x in Ω, integrand x) = 0 := hTest
            rw [hZero, mul_zero, mul_zero]
  exact ⟨hW_L2, hG_L2, hp_L2, hW_weak, hSymm, hp_ax, hDiv0, hMom⟩

end

end DropFormation.Manuscript.AppC.Lemma06PatchTransfer
