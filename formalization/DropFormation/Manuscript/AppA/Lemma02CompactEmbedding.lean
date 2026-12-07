import DropFormation.Manuscript.AppA.Lemma02CompactEmbeddingFixed
import DropFormation.Manuscript.AppA.Lemma02CompactEmbeddingTranslation
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
The compact-support Rellich argument used in Lemma A.2. Bounded weak `H¹`
fields are uniformly close in `L²` to their mollifications. At a fixed scale,
the mollified fields have a common compact support, a uniform bound, and a
uniform Lipschitz constant, giving finite `L²` nets.
-/

open Function MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace DropFormation.Manuscript.AppA.Lemma02CompactEmbedding

open Lemma03LocalMollify Lemma03MollifierConvergence
open Lemma02CompactEmbeddingFixed Lemma02CompactEmbeddingTranslation

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable [MeasurableSpace G] [BorelSpace G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
variable (μ : Measure G) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 1000000 in
/-- A uniformly `H¹`-bounded family of whole-space fields with a common
essential compact support is totally bounded in `L²`. -/
theorem totallyBounded {A : Set (Lp F 2 μ)} {Q : Set G} (hQ : IsCompact Q)
    {B C : ℝ} (hC : 0 ≤ C) (hs : ∀ u ∈ A, (u : G → F) =ᵐ[μ.restrict Qᶜ] 0)
    (hB : ∀ u ∈ A, ‖u‖ ≤ B)
    (hD : ∀ u ∈ A, ∃ D : G → G →L[ℝ] F, MemLp D 2 μ ∧
      WeakDerivative μ univ u D ∧ eLpNorm D 2 μ ≤ ENNReal.ofReal C) : TotallyBounded A := by
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  let a := (ε / 2) / (C + 1)
  have hC1 : 0 < C + 1 := by positivity
  have ha : 0 < a := div_pos (half_pos hε) hC1
  have haC : a * C ≤ ε / 2 := by
    calc
      a * C ≤ a * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ = ε / 2 := div_mul_cancel₀ _ hC1.ne'
  let b : ContDiffBump (0 : G) := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  let K := b.normed μ
  have hK : ContDiff ℝ 1 K := b.contDiff_normed
  have hKc : HasCompactSupport K := b.hasCompactSupport_normed
  let f : A → G → F := fun u => u.1
  have hf (u : A) : MemLp (f u) 2 μ := Lp.memLp u.1
  have hfs (u : A) : f u =ᵐ[μ.restrict Qᶜ] 0 := hs u.1 u.2
  let S : A → Lp F 2 μ := fun u => (memLp_mollify μ hQ hK hKc (hf u) (hfs u)).toLp
    (mollify μ K (f u))
  have hS : TotallyBounded (range S) := by
    apply totallyBounded_mollify μ hQ hK hKc f hf hfs (B := ENNReal.ofReal B) ENNReal.ofReal_ne_top
    intro u
    rw [show f u = (u.1 : G → F) by rfl, ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB u.1 u.2)
  have hdist (u : A) : dist (S u) u.1 ≤ ε / 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp
    have heq : edist (S u) u.1 = eLpNorm (mollify μ K (f u) - f u) 2 μ := by
      have htoLp : (hf u).toLp (f u) = u.1 := Lp.toLp_coeFn u.1 (hf u)
      calc
        edist (S u) u.1 = edist (S u) ((hf u).toLp (f u)) := congrArg (edist (S u)) htoLp.symm
        _ = _ := Lp.edist_toLp_toLp _ _ _ _
    rw [← Lp.edist_dist, heq]
    obtain ⟨D, hDm, hWeak, hDle⟩ := hD u.1 u.2
    refine eLpNorm_mollify_sub_le μ hK.continuous hKc b.nonneg_normed
      b.integral_normed (hf u) fun t ht => ?_
    have hn : ‖t‖ ≤ a := by
      have ht' : t ∈ ball (0 : G) a := (b.support_normed_eq (μ := μ)) ▸ ht
      simpa only [dist_zero_right] using (show dist t 0 < a from ht').le
    calc
      eLpNorm (fun x => f u (x - t) - f u x) 2 μ ≤ ‖t‖ₑ * eLpNorm D 2 μ := by
        simpa only [← sub_eq_add_neg, enorm_neg] using
          eLpNorm_translate_sub_le μ (hf u) hDm hWeak (-t)
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal C :=
        mul_le_mul' (by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hn) hDle
      _ ≤ ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_mul ha.le]
        exact ENNReal.ofReal_le_ofReal haC
  obtain ⟨T, hTf, hcover⟩ := Metric.totallyBounded_iff.1 hS (ε / 2) (half_pos hε)
  refine ⟨T, hTf, fun u hu => ?_⟩
  have hSuMem : S (⟨u, hu⟩ : A) ∈ range S := mem_range_self (⟨u, hu⟩ : A)
  have hSu : S ⟨u, hu⟩ ∈ ⋃ y ∈ T, ball y (ε / 2) := hcover hSuMem
  simp only [mem_iUnion, mem_ball] at hSu ⊢
  obtain ⟨y, hy, hyd⟩ := hSu
  refine ⟨y, hy, ?_⟩
  calc
    dist u y ≤ dist u (S ⟨u, hu⟩) + dist (S ⟨u, hu⟩) y := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt
      ((dist_comm _ _).trans_le (hdist ⟨u, hu⟩)) hyd
    _ = ε := add_halves ε

/-- The whole-space compactly supported embedding into `L²` is relatively
compact on each uniformly `H¹`-bounded family. -/
theorem isCompact_closure {A : Set (Lp F 2 μ)} {Q : Set G} (hQ : IsCompact Q)
    {B C : ℝ} (hC : 0 ≤ C) (hs : ∀ u ∈ A, (u : G → F) =ᵐ[μ.restrict Qᶜ] 0)
    (hB : ∀ u ∈ A, ‖u‖ ≤ B)
    (hD : ∀ u ∈ A, ∃ D : G → G →L[ℝ] F, MemLp D 2 μ ∧
      WeakDerivative μ univ u D ∧ eLpNorm D 2 μ ≤ ENNReal.ofReal C) :
    IsCompact (closure A) :=
  (totallyBounded μ hQ hC hs hB hD).closure.isCompact_of_isClosed isClosed_closure

/-- A bounded linear extension into whole-space `L²` is compact when its unit
ball image has common compact support and bounded weak gradients. -/
theorem isCompactOperator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V →L[ℝ] Lp F 2 μ) {Q : Set G} (hQ : IsCompact Q) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ v : V, ‖v‖ ≤ 1 → (J v : G → F) =ᵐ[μ.restrict Qᶜ] 0)
    (hD : ∀ v : V, ‖v‖ ≤ 1 → ∃ D : G → G →L[ℝ] F, MemLp D 2 μ ∧
      WeakDerivative μ univ (J v) D ∧ eLpNorm D 2 μ ≤ ENNReal.ofReal C) :
    IsCompactOperator J := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap zero_lt_one).2
  refine isCompact_closure μ hQ (B := ‖J‖) hC ?_ ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact hs v (by simpa only [mem_closedBall, dist_zero_right] using hv)
  · rintro _ ⟨v, hv, rfl⟩
    have hnorm : ‖v‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hv
    calc
      ‖J v‖ ≤ ‖J‖ * ‖v‖ := J.le_opNorm v
      _ ≤ ‖J‖ * 1 := mul_le_mul_of_nonneg_left hnorm (norm_nonneg J)
      _ = ‖J‖ := mul_one _
  · rintro _ ⟨v, hv, rfl⟩
    exact hD v (by simpa only [mem_closedBall, dist_zero_right] using hv)

end DropFormation.Manuscript.AppA.Lemma02CompactEmbedding
