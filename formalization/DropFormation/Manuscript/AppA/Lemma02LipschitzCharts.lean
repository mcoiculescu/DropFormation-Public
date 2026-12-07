import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppA.Lemma03WeakGraphTrace
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
Finite collar localization for a bounded Lipschitz domain. Each chart has
a fixed thicker column inside its ambient patch. Thin columns cover the
complement of a compact interior set, with the same charts at every width.
-/

open MeasureTheory Set
open scoped NNReal

namespace DropFormation.Manuscript.AppA.Lemma02LipschitzCharts

open Lemma03AffineTransport Lemma03GraphChart Lemma03GraphTransport Lemma03WeakGraphTrace

private abbrev Coordinates := Transverse × ℝ

/-- Local graph data in an affine, volume-preserving Cartesian chart. -/
structure LipschitzChart (Ω : Set Cartesian) where
  linear : Coordinates ≃L[ℝ] Cartesian
  offset : Cartesian
  measurePreserving : MeasurePreserving (affineChart linear offset)
    ((volume : Measure Transverse).prod volume) (volume : Measure Cartesian)
  graph : Transverse → ℝ
  lipschitzConstant : ℝ≥0
  lipschitz : LipschitzWith lipschitzConstant graph
  patch : Set Coordinates
  isOpen_patch : IsOpen patch
  isBounded_patch : Bornology.IsBounded patch
  domain_eq : graphPatch graph patch = patch ∩ (affineChart linear offset) ⁻¹' Ω

/-- Each boundary point has a local Lipschitz graph over a Cartesian plane. -/
def HasLipschitzBoundary (Ω : Set Cartesian) : Prop :=
  ∀ x ∈ frontier Ω, ∃ C : LipschitzChart Ω, (affineChart C.linear C.offset).symm x ∈ C.patch

/-- The graph only needs to be Lipschitz on the projection of its original
chart. It extends with the same constant and the patch can be shrunk to a
bounded neighborhood of the boundary point. -/
theorem hasLipschitzBoundary_of_local {Ω : Set Cartesian}
    (h : ∀ x ∈ frontier Ω, ∃ (B : Coordinates ≃L[ℝ] Cartesian) (b : Cartesian)
      (g : Transverse → ℝ) (M : ℝ≥0) (P : Set Coordinates),
      MeasurePreserving (affineChart B b) ((volume : Measure Transverse).prod volume) volume ∧
      LipschitzOnWith M g (Prod.fst '' P) ∧ IsOpen P ∧ (affineChart B b).symm x ∈ P ∧
      graphPatch g P = P ∩ (affineChart B b) ⁻¹' Ω) : HasLipschitzBoundary Ω := by
  intro x hx
  obtain ⟨B, b, g, M, P, hμ, hLip, hP, hxP, hGeo⟩ := h x hx
  obtain ⟨g', hLip', hEq⟩ := hLip.extend_real
  let A := affineChart B b
  let W := P ∩ Metric.ball (A.symm x) 1
  have hW : IsOpen W := hP.inter Metric.isOpen_ball
  have hWb : Bornology.IsBounded W := Metric.isBounded_ball.subset inter_subset_right
  have hGeoW : graphPatch g' W = W ∩ A ⁻¹' Ω := by
    ext q
    constructor
    · rintro ⟨hq, hWq⟩
      have hPq : q ∈ P := hWq.1
      have hqEq := hEq (show q.1 ∈ Prod.fst '' P from ⟨q, hPq, rfl⟩)
      have hqG : q ∈ graphPatch g P := ⟨by
        change g q.1 < q.2
        rw [hqEq]
        exact hq, hPq⟩
      rw [hGeo] at hqG
      exact ⟨hWq, hqG.2⟩
    · rintro ⟨hWq, hΩq⟩
      have hPq : q ∈ P := hWq.1
      have hqEq := hEq (show q.1 ∈ Prod.fst '' P from ⟨q, hPq, rfl⟩)
      have hqG : q ∈ graphPatch g P := by rw [hGeo]; exact ⟨hPq, hΩq⟩
      refine ⟨?_, hWq⟩
      change g' q.1 < q.2
      rw [← hqEq]
      exact hqG.1
  exact ⟨⟨B, b, hμ, g', M, hLip', W, hW, hWb, hGeoW⟩,
    ⟨hxP, Metric.mem_ball_self zero_lt_one⟩⟩

/-- The liquid column of vertical height `r` over a base neighborhood. -/
def graphColumn (g : Transverse → ℝ) (U : Set Transverse) (r : ℝ) : Set Coordinates :=
  {q | q.1 ∈ U ∧ g q.1 < q.2 ∧ q.2 ≤ g q.1 + r}

theorem graphColumn_eq_preimage_inter_graphCollar (g : Transverse → ℝ) (U : Set Transverse) (r : ℝ) :
    graphColumn g U r = Prod.fst ⁻¹' U ∩ graphCollar g r := by
  ext q
  change (q.1 ∈ U ∧ g q.1 < q.2 ∧ q.2 ≤ g q.1 + r) ↔
    (q.1 ∈ U ∧ 0 < q.2 - g q.1 ∧ q.2 - g q.1 ≤ r)
  rw [sub_pos, sub_le_iff_le_add, add_comm r]

theorem measurableSet_graphColumn {g : Transverse → ℝ} (hg : Measurable g)
    {U : Set Transverse} (hU : MeasurableSet U) (r : ℝ) : MeasurableSet (graphColumn g U r) := by
  rw [graphColumn_eq_preimage_inter_graphCollar]
  exact (hU.preimage measurable_fst).inter (measurableSet_graphCollar hg r)

namespace LipschitzChart

variable {Ω : Set Cartesian} (C : LipschitzChart Ω)

/-- The translation of the vertical coordinate by the wall graph. -/
def shear : Coordinates ≃ᵐ Coordinates := graphShear C.lipschitz.continuous.measurable

/-- The shear is a homeomorphism because the wall graph is continuous. -/
noncomputable def shearHomeomorph : Coordinates ≃ₜ Coordinates :=
  graphShearHomeomorph C.lipschitz.continuous.measurable C.lipschitz.continuous

theorem graph_at_frontier (hΩ : IsOpen Ω) {x : Cartesian} (hx : x ∈ frontier Ω)
    (hPatch : (affineChart C.linear C.offset).symm x ∈ C.patch) :
    let q := (affineChart C.linear C.offset).symm x
    q.2 = C.graph q.1 := by
  let A := affineChart C.linear C.offset
  let q := A.symm x
  rw [hΩ.frontier_eq] at hx
  have hUpper : q.2 ≤ C.graph q.1 := by
    by_contra! h
    have hp : q ∈ C.patch ∩ A ⁻¹' Ω := by
      rw [← C.domain_eq]
      exact ⟨h, hPatch⟩
    have hA : A q ∈ Ω := hp.2
    exact hx.2 (by simpa only [q, Homeomorph.apply_symm_apply] using hA)
  have hLower : C.graph q.1 ≤ q.2 := by
    by_contra! h
    let W : Set Coordinates := C.patch ∩ {p | p.2 < C.graph p.1}
    have hW : IsOpen W :=
      C.isOpen_patch.inter (isOpen_lt continuous_snd (C.lipschitz.continuous.comp continuous_fst))
    have hxW : x ∈ A '' W := ⟨q, ⟨hPatch, h⟩, A.apply_symm_apply x⟩
    obtain ⟨y, ⟨p, hp, rfl⟩, hyΩ⟩ := mem_closure_iff.1 hx.1 (A '' W) (A.isOpen_image.2 hW) hxW
    have hLiquid : p ∈ graphPatch C.graph C.patch := by
      rw [C.domain_eq]
      exact ⟨hp.1, hyΩ⟩
    have hpBelow : p.2 < C.graph p.1 := hp.2
    have hpAbove : C.graph p.1 < p.2 := hLiquid.1
    exact (not_lt_of_ge hpBelow.le) hpAbove
  exact le_antisymm hUpper hLower

end LipschitzChart

/-- The chart restricted to a fixed two-sided graph box with compact
closure in the original ambient patch. -/
structure LocalizedChart (Ω : Set Cartesian) extends LipschitzChart Ω where
  center : Transverse
  width : ℝ
  width_pos : 0 < width
  closedBox_subset :
    graphShear lipschitz.continuous.measurable '' (Metric.closedBall center width ×ˢ Icc (-width) width) ⊆ patch

namespace LocalizedChart

variable {Ω : Set Cartesian} (C : LocalizedChart Ω)

/-- The fixed base of every column in this chart. -/
def base : Set Transverse := Metric.ball C.center C.width

theorem isOpen_base : IsOpen C.base := Metric.isOpen_ball

theorem measurableSet_base : MeasurableSet C.base := C.isOpen_base.measurableSet

/-- The two-sided open neighborhood used to cover the frontier. -/
def neighborhood (δ : ℝ) : Set Cartesian :=
  affineChart C.linear C.offset '' (C.toLipschitzChart.shear '' (C.base ×ˢ Ioo (-δ) δ))

theorem isOpen_neighborhood (δ : ℝ) : IsOpen (C.neighborhood δ) :=
  (affineChart C.linear C.offset).isOpen_image.2
    (C.toLipschitzChart.shearHomeomorph.isOpen_image.2 (C.isOpen_base.prod isOpen_Ioo))

theorem column_subset_closedBox :
    graphColumn C.graph C.base C.width ⊆
      C.toLipschitzChart.shear '' (Metric.closedBall C.center C.width ×ˢ Icc (-C.width) C.width) := by
  intro q hq
  refine ⟨C.toLipschitzChart.shear.symm q, ?_, C.toLipschitzChart.shear.apply_symm_apply q⟩
  change q.1 ∈ Metric.closedBall C.center C.width ∧ q.2 - C.graph q.1 ∈ Icc (-C.width) C.width
  refine ⟨Metric.ball_subset_closedBall hq.1, ?_, ?_⟩
  · exact (neg_nonpos.mpr C.width_pos.le).trans (sub_pos.mpr hq.2.1).le
  · exact sub_le_iff_le_add.mpr (by simpa only [add_comm C.width] using hq.2.2)

theorem column_subset_graphPatch : graphColumn C.graph C.base C.width ⊆ graphPatch C.graph C.patch :=
  fun _ hq => ⟨hq.2.1, C.closedBox_subset (C.column_subset_closedBox hq)⟩

private theorem compact_closedBox :
    IsCompact (C.toLipschitzChart.shear ''
      (Metric.closedBall C.center C.width ×ˢ Icc (-C.width) C.width)) :=
  ((isCompact_closedBall C.center C.width).prod
    (isCompact_Icc : IsCompact (Icc (-C.width) C.width))).image C.toLipschitzChart.shearHomeomorph.continuous

theorem compact_closure_column : IsCompact (closure (graphColumn C.graph C.base C.width)) := by
  exact C.compact_closedBox.of_isClosed_subset isClosed_closure
    (closure_minimal C.column_subset_closedBox C.compact_closedBox.isClosed)

theorem closure_column_subset_patch : closure (graphColumn C.graph C.base C.width) ⊆ C.patch := by
  exact (closure_minimal C.column_subset_closedBox C.compact_closedBox.isClosed).trans C.closedBox_subset

private theorem shear_mem_patch {δ : ℝ} (hδ : δ ≤ C.width) {q : Coordinates}
    (hq : q ∈ C.base ×ˢ Ioo (-δ) δ) : C.toLipschitzChart.shear q ∈ C.patch := by
  apply C.closedBox_subset
  exact ⟨q, ⟨Metric.ball_subset_closedBall hq.1,
    (neg_le_neg hδ).trans hq.2.1.le, hq.2.2.le.trans hδ⟩, rfl⟩

theorem frontier_mem_neighborhood (hΩ : IsOpen Ω) {δ : ℝ} (hδ : 0 < δ)
    {x : Cartesian} (hx : x ∈ frontier Ω) (hxBig : x ∈ C.neighborhood C.width) :
    x ∈ C.neighborhood δ := by
  let Φ := C.toLipschitzChart.shear
  obtain ⟨p, ⟨q, hq, rfl⟩, rfl⟩ := hxBig
  have hGraph := C.toLipschitzChart.graph_at_frontier hΩ hx
    (by simpa only [Homeomorph.symm_apply_apply] using C.shear_mem_patch le_rfl hq)
  have hGraph' : (Φ q).2 = C.graph (Φ q).1 := by
    simpa only [Homeomorph.symm_apply_apply] using hGraph
  change C.graph q.1 + q.2 = C.graph q.1 at hGraph'
  have hqz : q.2 = 0 := by linarith
  have hqδ : q.2 ∈ Ioo (-δ) δ := by
    rw [hqz]
    exact ⟨neg_lt_zero.mpr hδ, hδ⟩
  exact ⟨Φ q, ⟨q, ⟨hq.1, hqδ⟩, rfl⟩, rfl⟩

theorem mem_image_column_of_mem_neighborhood {δ : ℝ} (hδ : δ ≤ C.width) {x : Cartesian}
    (hxΩ : x ∈ Ω) (hx : x ∈ C.neighborhood δ) :
    x ∈ affineChart C.linear C.offset '' graphColumn C.graph C.base δ := by
  obtain ⟨p, ⟨q, hq, rfl⟩, rfl⟩ := hx
  let Φ := C.toLipschitzChart.shear
  have hLiquid : Φ q ∈ graphPatch C.graph C.patch := by
    rw [C.domain_eq]
    exact ⟨C.shear_mem_patch hδ hq, hxΩ⟩
  refine ⟨Φ q, ⟨hq.1, hLiquid.1, ?_⟩, rfl⟩
  change C.graph q.1 + q.2 ≤ C.graph q.1 + δ
  exact add_le_add le_rfl hq.2.2.le

end LocalizedChart

private theorem exists_localizedChart {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hLip : HasLipschitzBoundary Ω) {x : Cartesian} (hx : x ∈ frontier Ω) :
    ∃ C : LocalizedChart Ω, x ∈ C.neighborhood C.width := by
  obtain ⟨C, hxP⟩ := hLip x hx
  let A := affineChart C.linear C.offset
  let q := A.symm x
  let p : Coordinates := (q.1, 0)
  have hGraph := C.graph_at_frontier hΩ hx hxP
  have hShear : C.shear p = q := by
    change (q.1, C.graph q.1 + 0) = q
    exact Prod.ext rfl ((add_zero _).trans hGraph.symm)
  have hU : IsOpen (C.shear ⁻¹' C.patch) := C.isOpen_patch.preimage C.shearHomeomorph.continuous
  have hpU : p ∈ C.shear ⁻¹' C.patch := by
    change C.shear p ∈ C.patch
    rw [hShear]
    exact hxP
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p hpU
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hBox : C.shear '' (Metric.closedBall q.1 r ×ˢ Icc (-r) r) ⊆ C.patch := by
    rintro z ⟨y, hy, rfl⟩
    have hy₂ : y.2 ∈ Metric.closedBall (0 : ℝ) r := by
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
      exact hy.2
    have hyBall : y ∈ Metric.closedBall p r := by
      apply Metric.mem_closedBall.2
      rw [Prod.dist_eq]
      exact max_le (Metric.mem_closedBall.1 hy.1) (Metric.mem_closedBall.1 hy₂)
    exact hεU (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hyBall).trans_lt (half_lt_self hε)))
  let L : LocalizedChart Ω := {
    toLipschitzChart := C
    center := q.1
    width := r
    width_pos := hr
    closedBox_subset := hBox }
  refine ⟨L, C.shear p, ⟨p, ⟨Metric.mem_ball_self hr, neg_lt_zero.mpr hr, hr⟩, rfl⟩, ?_⟩
  change A (C.shear p) = x
  rw [hShear, show q = A.symm x from rfl, A.apply_symm_apply]

set_option maxHeartbeats 800000 in
/-- A finite collection of fixed Lipschitz charts covers all sufficiently
thin boundary layers outside a compact interior set. -/
theorem exists_finite_localization {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hLip : HasLipschitzBoundary Ω) :
    ∃ (n : ℕ) (C : Fin n → LocalizedChart Ω) (η : ℝ), 0 < η ∧ (∀ i, η ≤ (C i).width) ∧
      (∀ δ : ℝ, 0 < δ → frontier Ω ⊆ ⋃ i, (C i).neighborhood δ) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ η → ∃ K : Set Cartesian, IsCompact K ∧ K ⊆ Ω ∧
        Ω \ K ⊆ ⋃ i, affineChart (C i).linear (C i).offset '' graphColumn (C i).graph (C i).base δ) := by
  classical
  have hClosure : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hFrontier : IsCompact (frontier Ω) :=
    hClosure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose L hL using fun x : frontier Ω => exists_localizedChart hΩ hLip x.2
  obtain ⟨t, ht⟩ := hFrontier.elim_finite_subcover
    (fun x : frontier Ω => (L x).neighborhood (L x).width)
    (fun x => (L x).isOpen_neighborhood _) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hL ⟨x, hx⟩⟩)
  let C : Fin t.card → LocalizedChart Ω := fun i => L (t.equivFin.symm i).val
  have hCover : frontier Ω ⊆ ⋃ i, (C i).neighborhood (C i).width := by
    intro x hx
    obtain ⟨y, hy, hxL⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion_of_mem (t.equivFin ⟨y, hy⟩) (by simpa [C] using hxL)
  obtain ⟨η, hη, hWidth⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ))
    (fun i => (C i).width_pos)
  have hηWidth (i : Fin t.card) : η ≤ (C i).width := le_of_lt (by simpa only [zero_add] using hWidth i)
  have hCoverThin (δ : ℝ) (hδ : 0 < δ) : frontier Ω ⊆ ⋃ i, (C i).neighborhood δ := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hCover hx)
    exact mem_iUnion.2 ⟨i, (C i).frontier_mem_neighborhood hΩ hδ hx hi⟩
  refine ⟨t.card, C, η, hη, hηWidth, hCoverThin, ?_⟩
  intro δ hδ hδη
  let W := ⋃ i, (C i).neighborhood δ
  let K := closure Ω \ W
  have hW : IsOpen W := isOpen_iUnion fun i => (C i).isOpen_neighborhood δ
  have hF : frontier Ω ⊆ W := hCoverThin δ hδ
  refine ⟨K, hClosure.diff hW, ?_, ?_⟩
  · intro x hx
    by_contra hxΩ
    have hxF : x ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hx.1, hxΩ⟩
    exact hx.2 (hF hxF)
  · intro x hx
    have hxW : x ∈ W := by
      by_contra h
      exact hx.2 ⟨subset_closure hx.1, h⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxW
    exact mem_iUnion.2 ⟨i, (C i).mem_image_column_of_mem_neighborhood (hδη.trans (hηWidth i)) hx.1 hi⟩

end DropFormation.Manuscript.AppA.Lemma02LipschitzCharts
