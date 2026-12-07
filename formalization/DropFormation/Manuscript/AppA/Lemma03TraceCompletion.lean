import DropFormation.Manuscript.AppA.Lemma03FlatTrace
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Extend

/-!
The closure step of the flat-collar trace argument. We complete the graph
of the full first derivative in the product of the two L² spaces. The
comparison of this completion with the weak Sobolev space and the changes
of chart are separate steps.
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma03TraceCompletion

variable {X F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A value and a candidate full spatial derivative on the tangent plane
    times the normal line. -/
abbrev FieldJet (X F : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ((X × ℝ) → F) × ((X × ℝ) → ((X × ℝ) →L[ℝ] F))

/-- The smooth cutoff fields and their actual first derivatives. The
    vanishing condition is on the inner face, not the trace face. -/
def regularFields (L : ℝ) : Submodule ℝ (FieldJet X F) where
  carrier := {j | Continuous j.1 ∧ Continuous j.2 ∧
    HasCompactSupport j.1 ∧ HasCompactSupport j.2 ∧
    (∀ x, j.1 (x, L) = 0) ∧ ∀ p, HasFDerivAt j.1 (j.2 p) p}
  zero_mem' := by
    refine ⟨continuous_const, continuous_const, HasCompactSupport.zero,
      HasCompactSupport.zero, fun _ => rfl, ?_⟩
    intro p
    exact hasFDerivAt_const 0 p
  add_mem' := by
    intro u v hu hv
    rcases hu with ⟨hu, huD, hus, huDs, huEnd, huDiff⟩
    rcases hv with ⟨hv, hvD, hvs, hvDs, hvEnd, hvDiff⟩
    refine ⟨hu.add hv, huD.add hvD, hus.add hvs, huDs.add hvDs, ?_, ?_⟩
    · intro x
      change u.1 (x, L) + v.1 (x, L) = 0
      simp [huEnd, hvEnd]
    · intro p
      exact (huDiff p).add (hvDiff p)
  smul_mem' := by
    intro c u hu
    rcases hu with ⟨hu, huD, hus, huDs, huEnd, huDiff⟩
    refine ⟨hu.const_smul c, huD.const_smul c,
      HasCompactSupport.smul_left hus, HasCompactSupport.smul_left huDs, ?_, ?_⟩
    · intro x
      change c • u.1 (x, L) = 0
      simp [huEnd]
    · intro p
      exact (huDiff p).const_smul c

/-- A compactly supported C¹ cutoff field determines a regular pair
    with its actual Fréchet derivative. -/
noncomputable def regularFieldOfContDiff (L : ℝ) {v : X × ℝ → F}
    (hv : ContDiff ℝ 1 v) (hs : HasCompactSupport v) (hEnd : ∀ x, v (x, L) = 0) :
    regularFields (X := X) (F := F) L :=
  ⟨(v, fderiv ℝ v), hv.continuous, hv.continuous_fderiv (by simp), hs, hs.fderiv ℝ,
    hEnd, fun p => (hv.differentiable_one p).hasFDerivAt⟩

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Product volume on the flattened collar. Restricting the normal factor
    to the half-open interval keeps the boundary outside the volume data. -/
noncomputable def collarVolume (μ : Measure X) (L : ℝ) : Measure (X × ℝ) :=
  μ.prod (volume.restrict (Ioc 0 L))

abbrev VolumeJet (μ : Measure X) (L : ℝ) :=
  Lp F 2 (collarVolume μ L) × Lp ((X × ℝ) →L[ℝ] F) 2 (collarVolume μ L)

private theorem norm_toLp_two {T G : Type*} [MeasurableSpace T] [NormedAddCommGroup G]
    {ν : Measure T} {f : T → G} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂ν) := by
  rw [Lp.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
variable (L : ℝ)

private theorem value_memLp (u : regularFields (X := X) (F := F) L) :
    MemLp u.1.1 2 (collarVolume μ L) := by
  unfold collarVolume
  exact u.2.1.memLp_of_hasCompactSupport u.2.2.2.1

private theorem gradient_memLp (u : regularFields (X := X) (F := F) L) :
    MemLp u.1.2 2 (collarVolume μ L) := by
  unfold collarVolume
  exact u.2.2.1.memLp_of_hasCompactSupport u.2.2.2.2.1

/-- The volume graph map, with the full derivative in its second component. -/
noncomputable def volumeJetMap :
    regularFields (X := X) (F := F) L →ₗ[ℝ] VolumeJet (F := F) μ L where
  toFun u := ⟨(value_memLp μ L u).toLp _, (gradient_memLp μ L u).toLp _⟩
  map_add' u v := by
    apply Prod.ext
    · exact MemLp.toLp_add (value_memLp μ L u) (value_memLp μ L v)
    · exact MemLp.toLp_add (gradient_memLp μ L u) (gradient_memLp μ L v)
  map_smul' c u := by
    apply Prod.ext
    · exact MemLp.toLp_const_smul c (value_memLp μ L u)
    · exact MemLp.toLp_const_smul c (gradient_memLp μ L u)

private noncomputable def normalDerivative (u : regularFields (X := X) (F := F) L) :
    X × ℝ → F :=
  fun p => u.1.2 p (0, 1)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem normalDerivative_continuous (u : regularFields (X := X) (F := F) L) :
    Continuous (normalDerivative L u) :=
  (ContinuousLinearMap.apply ℝ F ((0, 1) : X × ℝ)).continuous.comp u.2.2.1

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem normalDerivative_compactSupport (u : regularFields (X := X) (F := F) L) :
    HasCompactSupport (normalDerivative L u) :=
  HasCompactSupport.comp_left
    (g := fun A : (X × ℝ) →L[ℝ] F => A (0, 1)) u.2.2.2.2.1 rfl

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem hasDerivAt_normalSlice (u : regularFields (X := X) (F := F) L)
    (x : X) (s : ℝ) :
    HasDerivAt (fun z => u.1.1 (x, z)) (normalDerivative L u (x, s)) s := by
  have hn := (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
  exact (u.2.2.2.2.2.2 (x, s)).comp_hasDerivAt s hn

section RegularTrace

variable [SFinite μ] [SecondCountableTopology X]

private theorem regular_trace_bound (hL : 0 ≤ L)
    (u : regularFields (X := X) (F := F) L) :
    MemLp (fun x => u.1.1 (x, 0)) 2 μ ∧
      (∫ x, ‖u.1.1 (x, 0)‖ ^ 2 ∂μ) ≤
        2 * Real.sqrt (∫ y, ‖u.1.1 y‖ ^ 2 ∂collarVolume μ L) *
          Real.sqrt (∫ y, ‖normalDerivative L u y‖ ^ 2 ∂collarVolume μ L) :=
  Lemma03FlatTrace.compact_support_flat_collar_trace μ L hL u.1.1 (normalDerivative L u)
    u.2.1 (normalDerivative_continuous L u) u.2.2.2.1 (normalDerivative_compactSupport L u)
    u.2.2.2.2.2.1 (fun x s _ => hasDerivAt_normalSlice L u x s)

/-- Restriction to the trace face on the smooth fields. -/
noncomputable def regularTrace (hL : 0 ≤ L) :
    regularFields (X := X) (F := F) L →ₗ[ℝ] Lp F 2 μ where
  toFun u := (regular_trace_bound μ L hL u).1.toLp _
  map_add' u v := MemLp.toLp_add (regular_trace_bound μ L hL u).1
    (regular_trace_bound μ L hL v).1
  map_smul' c u := MemLp.toLp_const_smul c (regular_trace_bound μ L hL u).1

theorem regularTrace_ae (hL : 0 ≤ L) (u : regularFields (X := X) (F := F) L) :
    regularTrace μ L hL u =ᵐ[μ] fun x => u.1.1 (x, 0) :=
  MemLp.coeFn_toLp (regular_trace_bound μ L hL u).1

theorem regularTrace_sq_le (hL : 0 ≤ L)
    (u : regularFields (X := X) (F := F) L) :
    ‖regularTrace μ L hL u‖ ^ 2 ≤
      2 * ‖(volumeJetMap μ L u).1‖ * ‖(volumeJetMap μ L u).2‖ := by
  have hd : MemLp (normalDerivative L u) 2 (collarVolume μ L) := by
    unfold collarVolume
    exact (normalDerivative_continuous L u).memLp_of_hasCompactSupport
      (normalDerivative_compactSupport L u)
  have hn : ‖hd.toLp _‖ ≤ ‖(gradient_memLp μ L u).toLp _‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    apply ENNReal.toReal_mono (gradient_memLp μ L u).eLpNorm_ne_top
    apply eLpNorm_mono
    intro p
    simpa [normalDerivative, Prod.norm_def] using (u.1.2 p).le_opNorm (0, 1)
  calc
    ‖regularTrace μ L hL u‖ ^ 2 ≤ 2 * ‖(value_memLp μ L u).toLp _‖ * ‖hd.toLp _‖ := by
      change ‖(regular_trace_bound μ L hL u).1.toLp _‖ ^ 2 ≤ _
      rw [norm_toLp_two, norm_toLp_two, norm_toLp_two, Real.sq_sqrt]
      · exact (regular_trace_bound μ L hL u).2
      · exact integral_nonneg fun _ => sq_nonneg _
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num) (norm_nonneg _))

theorem regularTrace_norm_le (hL : 0 ≤ L)
    (u : regularFields (X := X) (F := F) L) :
    ‖regularTrace μ L hL u‖ ≤ 2 * ‖volumeJetMap μ L u‖ := by
  unfold volumeJetMap
  change ‖regularTrace μ L hL u‖ ≤
    2 * max ‖(value_memLp μ L u).toLp _‖ ‖(gradient_memLp μ L u).toLp _‖
  let M := max ‖(value_memLp μ L u).toLp _‖ ‖(gradient_memLp μ L u).toLp _‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hM)).1
  calc
    _ ≤ 2 * ‖(value_memLp μ L u).toLp _‖ * ‖(gradient_memLp μ L u).toLp _‖ :=
      regularTrace_sq_le μ L hL u
    _ ≤ 2 * M * M :=
      mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
        (le_max_right _ _) (norm_nonneg _) (mul_nonneg (by norm_num) hM)
    _ ≤ (2 * M) ^ 2 := by nlinarith [sq_nonneg M]

end RegularTrace

/-- Closure of the full derivative graph of the smooth cutoff fields.
    The theorem below is about this completion. -/
noncomputable def collarCompletion : Submodule ℝ (VolumeJet (F := F) μ L) :=
  (volumeJetMap (F := F) μ L).range.topologicalClosure

/-- The smooth jets are dense in the graph completion by its definition. -/
noncomputable def intoCompletion :
    regularFields (X := X) (F := F) L →ₗ[ℝ] collarCompletion (F := F) μ L :=
  (volumeJetMap μ L).codRestrict _ fun u =>
    (volumeJetMap μ L).range.le_topologicalClosure (LinearMap.mem_range_self _ u)

theorem intoCompletion_denseRange :
    DenseRange (intoCompletion (F := F) μ L) := by
  let j := volumeJetMap (F := F) μ L
  let i := Set.inclusion (show j.range ≤ j.range.topologicalClosure from
    j.range.le_topologicalClosure)
  have hi : DenseRange i := by
    apply (denseRange_inclusion_iff _).2
    rw [Submodule.topologicalClosure_coe]
  change Dense (Set.range (intoCompletion (F := F) μ L))
  have h : Set.range (intoCompletion (F := F) μ L) = Set.range i := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨j u, LinearMap.mem_range_self _ _⟩, rfl⟩
    · rintro ⟨⟨_, ⟨u, rfl⟩⟩, rfl⟩
      exact ⟨u, rfl⟩
  rw [h]
  exact hi

private noncomputable def rangeInCompletion :
    (volumeJetMap (F := F) μ L).range →L[ℝ] collarCompletion (F := F) μ L :=
  (volumeJetMap (F := F) μ L).range.subtypeL.codRestrict _ fun u =>
    (volumeJetMap (F := F) μ L).range.le_topologicalClosure u.2

private theorem rangeInCompletion_denseRange : DenseRange (rangeInCompletion (F := F) μ L) := by
  refine Dense.mono ?_ (intoCompletion_denseRange (F := F) μ L)
  rintro _ ⟨u, rfl⟩
  exact ⟨⟨volumeJetMap μ L u, LinearMap.mem_range_self _ _⟩, rfl⟩

private theorem rangeInCompletion_isUniformInducing :
    IsUniformInducing (rangeInCompletion (F := F) μ L) :=
  (show Isometry (rangeInCompletion (F := F) μ L) from fun _ _ => rfl).isUniformInducing

variable [CompleteSpace F] [SFinite μ] [SecondCountableTopology X]

private noncomputable def boundedOnRange {V W Z : Type*}
    [AddCommGroup V] [Module ℝ V]
    [SeminormedAddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup Z] [Module ℝ Z]
    (j : V →ₗ[ℝ] W) (t : V →ₗ[ℝ] Z) : j.range →L[ℝ] Z :=
  LinearMap.compLeftInverse (σ₁₂ := RingHom.id ℝ) t j

private theorem boundedOnRange_apply {V W Z : Type*}
    [AddCommGroup V] [Module ℝ V]
    [SeminormedAddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup Z] [Module ℝ Z]
    (j : V →ₗ[ℝ] W) (t : V →ₗ[ℝ] Z) (h : ∃ C : ℝ, ∀ x, ‖t x‖ ≤ C * ‖j x‖)
    (x : V) : boundedOnRange j t ⟨j x, LinearMap.mem_range_self j x⟩ = t x :=
  LinearMap.compLeftInverse_apply_of_bdd (σ₁₂ := RingHom.id ℝ) t j h x _ rfl

private noncomputable def regularTraceOnRange (hL : 0 ≤ L) :
    (volumeJetMap (F := F) μ L).range →L[ℝ] Lp F 2 μ :=
  @boundedOnRange (regularFields (X := X) (F := F) L) (VolumeJet (F := F) μ L) (Lp F 2 μ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (volumeJetMap (F := F) μ L) (regularTrace (F := F) μ L hL)

/-- The bounded trace on the completion, extending smooth restriction. -/
noncomputable def traceOnCompletion (hL : 0 ≤ L) :
    collarCompletion (F := F) μ L →L[ℝ] Lp F 2 μ :=
  (regularTraceOnRange (F := F) μ L hL).extend (rangeInCompletion (F := F) μ L)

theorem traceOnCompletion_agrees (hL : 0 ≤ L)
    (u : regularFields (X := X) (F := F) L) :
    traceOnCompletion μ L hL (intoCompletion μ L u) = regularTrace μ L hL u := by
  let j : (volumeJetMap (F := F) μ L).range :=
    ⟨volumeJetMap μ L u, LinearMap.mem_range_self _ _⟩
  calc
    _ = regularTraceOnRange μ L hL j :=
      ContinuousLinearMap.extend_eq (e := rangeInCompletion (F := F) μ L)
        (regularTraceOnRange μ L hL) (rangeInCompletion_denseRange μ L)
        (rangeInCompletion_isUniformInducing μ L) j
    _ = _ := @boundedOnRange_apply (regularFields (X := X) (F := F) L)
      (VolumeJet (F := F) μ L) (Lp F 2 μ) inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance (volumeJetMap μ L) (regularTrace μ L hL)
      ⟨2, regularTrace_norm_le μ L hL⟩ u

theorem traceOnCompletion_sq_le (hL : 0 ≤ L) (u : collarCompletion (F := F) μ L) :
    ‖traceOnCompletion μ L hL u‖ ^ 2 ≤ 2 * ‖u.1.1‖ * ‖u.1.2‖ := by
  refine (intoCompletion_denseRange (F := F) μ L).induction_on u
    (isClosed_le ((traceOnCompletion μ L hL).continuous.norm.pow 2)
      ((continuous_const.mul (continuous_fst.comp continuous_subtype_val).norm).mul
        (continuous_snd.comp continuous_subtype_val).norm)) ?_
  intro v
  rw [traceOnCompletion_agrees]
  exact regularTrace_sq_le μ L hL v

theorem traceOnCompletion_norm_le (hL : 0 ≤ L) (u : collarCompletion (F := F) μ L) :
    ‖traceOnCompletion μ L hL u‖ ≤ 2 * ‖u‖ := by
  refine (intoCompletion_denseRange (F := F) μ L).induction_on u
    (isClosed_le (traceOnCompletion μ L hL).continuous.norm
      (continuous_const.mul continuous_norm)) ?_
  intro v
  rw [traceOnCompletion_agrees]
  exact regularTrace_norm_le μ L hL v

end DropFormation.Manuscript.AppA.Lemma03TraceCompletion
