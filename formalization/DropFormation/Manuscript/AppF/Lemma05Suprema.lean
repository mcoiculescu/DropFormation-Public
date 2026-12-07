import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.Compact

/-!
# Continuity of the moving suprema in Lemma F.5

A compact family of quantities is controlled uniformly by joint
continuity. A moving closed interval is reduced to the fixed unit interval
by the affine parametrization used in the manuscript.
-/

namespace DropFormation.Manuscript.AppF.Lemma05Suprema

open Filter Set
open scoped Topology

theorem continuous_sSup_range_of_compact {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {F : T → X → ℝ}
    (hF : Continuous (fun p : T × X => F p.1 p.2)) :
    Continuous (fun t => sSup (range (F t))) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 2 := half_pos hε
  have hG : Continuous (fun p : T × X => dist (F p.1 p.2) (F t₀ p.2)) :=
    hF.dist (hF.comp (continuous_const.prodMk continuous_snd))
  have hNear : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (univ : Set X), dist (F t x) (F t₀ x) < ε / 2 := by
    apply (isCompact_univ : IsCompact (univ : Set X)).eventually_forall_of_forall_eventually
    intro x _
    have hAt : dist (F t₀ x) (F t₀ x) < ε / 2 := by simpa only [dist_self] using hδ
    exact (hG.continuousAt (x := (t₀, x))).tendsto.eventually (Iio_mem_nhds hAt)
  have hBdd (t : T) : BddAbove (range (F t)) :=
    (isCompact_range (hF.comp (continuous_const.prodMk continuous_id))).bddAbove
  filter_upwards [hNear] with t ht
  have hUpper : sSup (range (F t)) ≤ sSup (range (F t₀)) + ε / 2 := by
    apply csSup_le (range_nonempty (F t))
    rintro _ ⟨x, rfl⟩
    have hx := ht x (mem_univ x)
    have hy := le_csSup (hBdd t₀) (mem_range_self x)
    rw [Real.dist_eq, abs_lt] at hx
    linarith [hx.2]
  have hLower : sSup (range (F t₀)) ≤ sSup (range (F t)) + ε / 2 := by
    apply csSup_le (range_nonempty (F t₀))
    rintro _ ⟨x, rfl⟩
    have hx := ht x (mem_univ x)
    have hy := le_csSup (hBdd t) (mem_range_self x)
    rw [Real.dist_eq, abs_lt] at hx
    linarith [hx.1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem image_affine_unitInterval {a b : ℝ} (hab : a ≤ b) :
    (fun v : ℝ => a + v * (b - a)) '' Icc (0 : ℝ) 1 = Icc a b := by
  change (fun v : ℝ => a + v • (b - a)) '' Icc (0 : ℝ) 1 = _
  rw [← segment_eq_image' ℝ a b, segment_eq_Icc hab]

private theorem continuous_affineFamily {T Y : Type*} [TopologicalSpace T] [TopologicalSpace Y]
    {a b : T → ℝ} {F : T → ℝ → Y} (ha : Continuous a) (hb : Continuous b)
    (hOrder : ∀ t, a t ≤ b t)
    (hF : ContinuousOn (fun p : T × ℝ => F p.1 p.2) {p | p.2 ∈ Icc (a p.1) (b p.1)}) :
    Continuous (fun p : T × Icc (0 : ℝ) 1 => F p.1 (a p.1 + (p.2 : ℝ) * (b p.1 - a p.1))) := by
  have hMap : Continuous (fun p : T × Icc (0 : ℝ) 1 =>
      (p.1, a p.1 + (p.2 : ℝ) * (b p.1 - a p.1))) := by
    fun_prop
  exact hF.comp_continuous hMap (fun p => by
    have hp := mem_image_of_mem (fun v : ℝ => a p.1 + v * (b p.1 - a p.1)) p.2.property
    rwa [image_affine_unitInterval (hOrder p.1)] at hp)

/-- The affine pullback of a jointly continuous field on a moving closed
interval is continuous in the supremum topology of the fixed unit interval. -/
theorem continuous_pullback_movingIcc {T : Type*} [TopologicalSpace T]
    {a b : T → ℝ} {F : T → ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hOrder : ∀ t, a t ≤ b t)
    (hF : ContinuousOn (fun p : T × ℝ => F p.1 p.2) {p | p.2 ∈ Icc (a p.1) (b p.1)}) :
    ∃ g : T → C(Icc (0 : ℝ) 1, ℝ), Continuous g ∧
      ∀ t (u : Icc (0 : ℝ) 1), g t u = F t (a t + (u : ℝ) * (b t - a t)) := by
  have hG := continuous_affineFamily ha hb hOrder hF
  refine ⟨fun t => ⟨_, hG.comp (continuous_const.prodMk continuous_id)⟩, ?_, fun _ _ => rfl⟩
  exact ContinuousMap.continuous_of_continuous_uncurry _ hG

/-- Supremum over a closed moving interval is continuous, including at
degenerate intervals where the endpoints coincide. -/
theorem continuous_sSup_image_movingIcc {T : Type*} [TopologicalSpace T]
    {a b : T → ℝ} {F : T → ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hOrder : ∀ t, a t ≤ b t)
    (hF : ContinuousOn (fun p : T × ℝ => F p.1 p.2) {p | p.2 ∈ Icc (a p.1) (b p.1)}) :
    Continuous (fun t => sSup (F t '' Icc (a t) (b t))) := by
  let U := Icc (0 : ℝ) 1
  let φ (t : T) (u : ℝ) := a t + u * (b t - a t)
  let g (t : T) (u : U) := F t (φ t u)
  have : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty U := ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩⟩
  have hImage (t : T) : φ t '' U = Icc (a t) (b t) := image_affine_unitInterval (hOrder t)
  have hg : Continuous (fun p : T × U => g p.1 p.2) := continuous_affineFamily ha hb hOrder hF
  have hRange (t : T) : range (g t) = F t '' Icc (a t) (b t) := by
    rw [← hImage t, image_image]
    ext x
    constructor
    · rintro ⟨u, h⟩
      exact ⟨u, u.property, h⟩
    · rintro ⟨u, hu, hx⟩
      exact ⟨⟨u, hu⟩, hx⟩
  simpa only [hRange] using continuous_sSup_range_of_compact hg

end DropFormation.Manuscript.AppF.Lemma05Suprema
