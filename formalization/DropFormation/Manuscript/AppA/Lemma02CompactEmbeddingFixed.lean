import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Compactness after fixed smoothing in Lemma A.2

Convolution at a fixed scale sends an `L²`-bounded family with common compact
support into a uniformly bounded and uniformly Lipschitz family. Arzelà–Ascoli
on the sum of the supports gives compactness in the supremum norm, and extension
by zero sends that compact family continuously into `L²`.
-/

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Topology

namespace DropFormation.Manuscript.AppA.Lemma02CompactEmbeddingFixed

open Lemma03LocalMollify

section ConvolutionBounds

variable {G F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (μ : Measure G)
variable {Q : Set G} {K : G → ℝ} {f : G → F}

/-- The mollified field vanishes off the sum of the supports. -/
theorem support_mollify_subset (hQ : IsCompact Q)
    (hfs : f =ᵐ[μ.restrict Qᶜ] 0) :
    support (mollify μ K f) ⊆ Q + tsupport K := by
  intro x hx
  by_contra hxs
  apply hx
  unfold mollify
  apply integral_eq_zero_of_ae
  rw [Filter.EventuallyEq, ae_restrict_iff' hQ.isClosed.measurableSet.compl] at hfs
  filter_upwards [hfs] with y hy
  by_cases hyQ : y ∈ Q
  · have hyK : x - y ∉ tsupport K := by
      intro h
      exact hxs (Set.mem_add.mpr ⟨y, hyQ, x - y, h, by rw [add_comm, sub_add_cancel]⟩)
    simp [image_eq_zero_of_notMem_tsupport hyK]
  · simp [hy hyQ]

variable [NormedSpace ℝ G] [IsLocallyFiniteMeasure μ]

/-- Fixed smoothing of a compactly supported `L²` field belongs to `L²`. -/
theorem memLp_mollify (hQ : IsCompact Q) (hK : ContDiff ℝ 1 K) (hKc : HasCompactSupport K)
    (hf : MemLp f 2 μ) (hfs : f =ᵐ[μ.restrict Qᶜ] 0) :
    MemLp (mollify μ K f) 2 μ := by
  have hS : IsCompact (Q + tsupport K) := hQ.add hKc
  have hc : HasCompactSupport (mollify μ K f) :=
    hS.of_isClosed_subset isClosed_closure
      (closure_minimal (support_mollify_subset μ hQ hfs) hS.isClosed)
  exact (contDiff_mollify μ hK hKc (hf.locallyIntegrable (by norm_num))).continuous
    |>.memLp_of_hasCompactSupport hc

omit [NormedSpace ℝ G] [NormedSpace ℝ F] in
private theorem integrable_norm_integral_le (hQ : IsCompact Q) (hf : MemLp f 2 μ)
    (hfs : f =ᵐ[μ.restrict Qᶜ] 0) {B : ℝ≥0∞} (hB : B ≠ ⊤) (hbound : eLpNorm f 2 μ ≤ B) :
    Integrable f μ ∧ (∫ x, ‖f x‖ ∂μ) ≤ (B * μ Q ^ (1 / 2 : ℝ)).toReal := by
  have hm : MeasurableSet Q := hQ.isClosed.measurableSet
  have hind := indicator_ae_eq_of_restrict_compl_ae_eq_zero hm hfs
  let : IsFiniteMeasure (μ.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hQ.measure_lt_top⟩
  have hfi : Integrable f μ := memLp_one_iff_integrable.mp
    (((memLp_indicator_iff_restrict hm).2 ((hf.restrict Q).mono_exponent (by norm_num))).ae_eq hind)
  refine ⟨hfi, ?_⟩
  have hmono : eLpNorm f 1 (μ.restrict Q) ≤ eLpNorm f 2 (μ.restrict Q) * μ Q ^ (1 / 2 : ℝ) := by
    have hcomparison := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
      (hf.restrict Q).aestronglyMeasurable
    have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
    rwa [Measure.restrict_apply_univ, hexp] at hcomparison
  rw [integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_enorm,
    ← eLpNorm_congr_ae (p := 1) hind, eLpNorm_indicator_eq_eLpNorm_restrict hm]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg
    (by norm_num) hQ.measure_ne_top))
  exact hmono.trans (mul_le_mul_left ((eLpNorm_mono_measure f Measure.restrict_le_self).trans
    hbound) _)

/-- One fixed compactly supported kernel gives common supremum and Lipschitz bounds
for the mollified fields. -/
theorem mollify_uniform_bounds {ι : Type*} (hQ : IsCompact Q) (hK : ContDiff ℝ 1 K)
    (hKc : HasCompactSupport K) (u : ι → G → F) (hu : ∀ i, MemLp (u i) 2 μ)
    (hus : ∀ i, u i =ᵐ[μ.restrict Qᶜ] 0) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbound : ∀ i, eLpNorm (u i) 2 μ ≤ B) :
    ∃ C : ℝ, ∃ L : ℝ≥0,
      (∀ i x, ‖mollify μ K (u i) x‖ ≤ C) ∧ (∀ i, LipschitzWith L (mollify μ K (u i))) := by
  obtain ⟨A, hA⟩ := hKc.exists_bound_of_continuous hK.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hKc hK one_ne_zero
  let R : ℝ≥0 := (B * μ Q ^ (1 / 2 : ℝ)).toNNReal
  have hR (i : ι) := integrable_norm_integral_le μ hQ (hu i) (hus i) hB (hbound i)
  have hR' (i : ι) : (∫ x, ‖u i x‖ ∂μ) ≤ (R : ℝ) := (hR i).2
  have hInt (i : ι) (x : G) : Integrable (fun y => K (x - y) • u i y) μ :=
    hKc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (hR i).1.locallyIntegrable hK.continuous x
  refine ⟨A * R, L * R, ?_, ?_⟩
  · intro i x
    unfold mollify
    calc
      ‖∫ y, K (x - y) • u i y ∂μ‖ ≤ ∫ y, A * ‖u i y‖ ∂μ :=
        norm_integral_le_of_norm_le ((hR i).1.norm.const_mul A)
          (ae_of_all _ fun y => by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hA (x - y)) (norm_nonneg _))
      _ ≤ A * R := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hR' i) ((norm_nonneg (K 0)).trans (hA 0))
  · intro i
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    unfold mollify
    rw [← integral_sub (hInt i x) (hInt i y)]
    calc
      ‖∫ z, (K (x - z) • u i z - K (y - z) • u i z) ∂μ‖ ≤
          ∫ z, ((L : ℝ) * dist x y) * ‖u i z‖ ∂μ :=
        norm_integral_le_of_norm_le ((hR i).1.norm.const_mul ((L : ℝ) * dist x y))
          (ae_of_all _ fun z => by
            rw [← sub_smul, norm_smul, ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_right
              (by simpa only [dist_sub_right] using hL.dist_le_mul (x - z) (y - z))
              (norm_nonneg _))
      _ ≤ (↑(L * R) : ℝ) * dist x y := by
        rw [integral_const_mul, NNReal.coe_mul, mul_right_comm (L : ℝ) (R : ℝ) (dist x y)]
        exact mul_le_mul_of_nonneg_left (hR' i) (mul_nonneg L.coe_nonneg dist_nonneg)

end ConvolutionBounds

section ZeroExtension

variable {G F : Type*} [NormedAddCommGroup G] [NormedAddCommGroup F]

private noncomputable def extendZero (S : Set G) (u : S →ᵇ F) : G → F :=
  Function.extend (Subtype.val : S → G) u 0

private theorem extendZero_of_mem {S : Set G} (u : S →ᵇ F) {x : G} (hx : x ∈ S) :
    extendZero S u x = u ⟨x, hx⟩ :=
  Subtype.coe_injective.extend_apply u 0 ⟨x, hx⟩

private theorem extendZero_of_notMem {S : Set G} (u : S →ᵇ F) {x : G} (hx : x ∉ S) :
    extendZero S u x = 0 :=
  Function.extend_apply' (f := (Subtype.val : S → G)) u (0 : G → F) x
    (fun ⟨y, hy⟩ => hx (hy ▸ y.property))

private theorem support_extendZero {S : Set G} (u : S →ᵇ F) :
    support (extendZero S u) ⊆ S := by
  intro x hx
  by_contra hn
  exact hx (extendZero_of_notMem u hn)

variable [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable (μ : Measure G) [IsLocallyFiniteMeasure μ]

private theorem memLp_extendZero {S : Set G} (hS : IsCompact S) (u : S →ᵇ F) :
    MemLp (extendZero S u) 2 μ := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  have hc : HasCompactSupport (extendZero S u) :=
    hS.of_isClosed_subset isClosed_closure (closure_minimal (support_extendZero u) hS.isClosed)
  have hm : Measurable (extendZero S u) :=
    (MeasurableEmbedding.subtype_coe hS.isClosed.measurableSet).measurable_extend
      u.continuous.measurable measurable_const
  apply hc.memLp_of_bound hm.aestronglyMeasurable ‖u‖
  filter_upwards with x
  by_cases hx : x ∈ S
  · rw [extendZero_of_mem u hx]
    exact u.norm_coe_le_norm ⟨x, hx⟩
  · simp [extendZero_of_notMem u hx]

end ZeroExtension

section Compactness

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable (μ : Measure G) [IsLocallyFiniteMeasure μ] {Q : Set G} {K : G → ℝ}

/-- At a fixed scale the mollified `L²` family is totally bounded in `L²`. -/
theorem totallyBounded_mollify {ι : Type*} (hQ : IsCompact Q) (hK : ContDiff ℝ 1 K)
    (hKc : HasCompactSupport K) (u : ι → G → F) (hu : ∀ i, MemLp (u i) 2 μ)
    (hus : ∀ i, u i =ᵐ[μ.restrict Qᶜ] 0) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbound : ∀ i, eLpNorm (u i) 2 μ ≤ B) :
    TotallyBounded (range fun i => (memLp_mollify μ hQ hK hKc (hu i) (hus i)).toLp
      (mollify μ K (u i))) := by
  let S := Q + tsupport K
  have hS : IsCompact S := hQ.add hKc
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨C, L, hC, hL⟩ := mollify_uniform_bounds μ hQ hK hKc u hu hus hB hbound
  let a (i : ι) : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => mollify μ K (u i) x) ((hL i).continuous.comp continuous_subtype_val) C (fun x => hC i x)
  have hA : IsCompact (closure (range a)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 C) (isCompact_closedBall _ _)
    · rintro _ x ⟨i, rfl⟩
      exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right, a,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hC i x)
    · refine Metric.equicontinuous_of_continuity_modulus (fun d : ℝ => (L : ℝ) * d)
        ?_ _ ?_
      · have ht : Tendsto (fun d : ℝ => (L : ℝ) * d) (𝓝 0) (𝓝 ((L : ℝ) * 0)) :=
          (continuous_const.mul continuous_id).continuousAt
        simpa only [mul_zero] using ht
      · rintro x y ⟨_, ⟨i, rfl⟩⟩
        exact (hL i).dist_le_mul x y
  let J (g : S →ᵇ F) : Lp F 2 μ := (memLp_extendZero μ hS g).toLp (extendZero S g)
  let Cₛ : ℝ≥0∞ := μ S ^ (1 / 2 : ℝ)
  have hCₛ : Cₛ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hS.measure_ne_top
  have hJ : LipschitzWith Cₛ.toNNReal J := by
    apply LipschitzWith.of_dist_le_mul
    intro g k
    have hdist : ∀ x, dist (extendZero S g x) (extendZero S k x) ≤ dist g k := by
      intro x
      by_cases hx : x ∈ S
      · rw [extendZero_of_mem g hx, extendZero_of_mem k hx]
        exact BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : S)
      · simp [extendZero_of_notMem g hx, extendZero_of_notMem k hx]
    have hle : edist (J g) (J k) ≤ ENNReal.ofReal (dist g k) * Cₛ := by
      unfold J
      rw [Lp.edist_toLp_toLp]
      simpa [Cₛ] using (eLpNorm_sub_le_of_dist_bdd (s := S) (p := 2) μ (by norm_num)
        hS.isClosed.measurableSet dist_nonneg hdist (support_extendZero g) (support_extendZero k))
    obtain h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCₛ) hle
    rw [← Lp.dist_edist, ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg] at h
    simpa only [ENNReal.coe_toNNReal_eq_toReal, mul_comm] using h
  apply ((hA.image hJ.continuous).totallyBounded).subset
  rintro _ ⟨i, rfl⟩
  refine ⟨a i, subset_closure (mem_range_self i), ?_⟩
  apply MemLp.toLp_congr
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ S
  · exact extendZero_of_mem (a i) hx
  · have hz : mollify μ K (u i) x = 0 := by
      by_contra hn
      exact hx (support_mollify_subset μ hQ (hus i) hn)
    rw [extendZero_of_notMem (a i) hx, hz]

end Compactness

end DropFormation.Manuscript.AppA.Lemma02CompactEmbeddingFixed
