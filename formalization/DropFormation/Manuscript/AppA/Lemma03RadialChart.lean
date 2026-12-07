import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppA.Lemma03WeakGraphTrace
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Local lateral wall charts for the round tube. A signed transverse Cartesian
coordinate represents the wall as the negative square root of the radius
squared minus the remaining transverse coordinate squared. At either axial
end, the signed axial coordinate increases into the segment.
-/

open Function MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.AppA.Lemma03RadialChart

open Lemma03AffineTransport Lemma03WeakGraphTrace

private noncomputable def transversePair : Transverse ≃L[ℝ] ℝ × ℝ :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    { toFun := fun x => (x 0, x 1)
      invFun := fun x => ![x.1, x.2]
      left_inv := by
        intro x
        funext j
        fin_cases j <;> rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

private theorem measurePreserving_transversePair :
    MeasurePreserving transversePair (volume : Measure Transverse)
      ((volume : Measure ℝ).prod volume) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- A possible reversal of the orientation of a Cartesian coordinate. -/
noncomputable def coordinateSign (flip : Bool) : ℝ ≃L[ℝ] ℝ :=
  if flip then (LinearEquiv.neg ℝ).toContinuousLinearEquiv else ContinuousLinearEquiv.refl ℝ ℝ

@[simp] theorem coordinateSign_false (x : ℝ) : coordinateSign false x = x := rfl

@[simp] theorem coordinateSign_true (x : ℝ) : coordinateSign true x = -x := rfl

theorem coordinateSign_sq (flip : Bool) (x : ℝ) : coordinateSign flip x ^ 2 = x ^ 2 := by
  cases flip <;> simp

theorem measurePreserving_coordinateSign (flip : Bool) :
    MeasurePreserving (coordinateSign flip) (volume : Measure ℝ) volume := by
  cases flip
  · exact MeasurePreserving.id volume
  · exact Measure.measurePreserving_neg volume

/-- Wall order `((y,z),s)` after choosing the transverse normal coordinate
and the signs of the normal and axial coordinates. -/
noncomputable def radialSplit (i : Fin 2) (normalFlip axialFlip : Bool) :
    Cartesian ≃L[ℝ] (ℝ × ℝ) × ℝ :=
  (cartesianSplit i.castSucc).trans
    ((transversePair.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (coordinateSign axialFlip))).prodCongr (coordinateSign normalFlip))

theorem radialSplit_tangential (i : Fin 2) (n a : Bool) (x : Cartesian) :
    (radialSplit i n a x).1.1 = x ((i.castSucc).succAbove 0) := rfl

private theorem transverseSplit_axial (i : Fin 2) : (i.castSucc).succAbove 1 = (2 : Fin 3) := by
  fin_cases i <;> rfl

theorem radialSplit_axial (i : Fin 2) (n a : Bool) (x : Cartesian) :
    (radialSplit i n a x).1.2 = coordinateSign a (x 2) := by
  change coordinateSign a (x ((i.castSucc).succAbove 1)) = _
  rw [transverseSplit_axial]

theorem radialSplit_normal (i : Fin 2) (n a : Bool) (x : Cartesian) :
    (radialSplit i n a x).2 = coordinateSign n (x i.castSucc) := rfl

theorem measurePreserving_radialSplit (i : Fin 2) (n a : Bool) :
    MeasurePreserving (radialSplit i n a) (volume : Measure Cartesian)
      (((volume : Measure ℝ).prod volume).prod volume) :=
  (((MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_coordinateSign a)).comp
    measurePreserving_transversePair).prod (measurePreserving_coordinateSign n) |>.comp
      (measurePreserving_cartesianSplit i.castSucc)

/-- Place the axial origin at `z₀`, without shifting the transverse coordinates. -/
noncomputable def radialChart (i : Fin 2) (n a : Bool) (z₀ : ℝ) : Cartesian ≃ₜ (ℝ × ℝ) × ℝ :=
  affineChart (radialSplit i n a) ((0, coordinateSign a (-z₀)), 0)

theorem radialChart_axial (i : Fin 2) (n a : Bool) (z₀ : ℝ) (x : Cartesian) :
    (radialChart i n a z₀ x).1.2 = coordinateSign a (x 2 - z₀) := by
  change (radialSplit i n a x).1.2 + coordinateSign a (-z₀) = _
  rw [radialSplit_axial, sub_eq_add_neg, map_add]

theorem radialChart_normal (i : Fin 2) (n a : Bool) (z₀ : ℝ) (x : Cartesian) :
    (radialChart i n a z₀ x).2 = coordinateSign n (x i.castSucc) := by
  change (radialSplit i n a x).2 + 0 = _
  rw [add_zero, radialSplit_normal]

theorem radialChart_radius_sq (i : Fin 2) (n a : Bool) (z₀ : ℝ) (x : Cartesian) :
    (radialChart i n a z₀ x).1.1 ^ 2 + (radialChart i n a z₀ x).2 ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 := by
  change ((radialSplit i n a x).1.1 + 0) ^ 2 + (radialChart i n a z₀ x).2 ^ 2 = _
  rw [add_zero, radialSplit_tangential, radialChart_normal, coordinateSign_sq]
  fin_cases i
  · change x 1 ^ 2 + x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2
    exact add_comm ..
  · rfl

theorem measurePreserving_radialChart (i : Fin 2) (n a : Bool) (z₀ : ℝ) :
    MeasurePreserving (radialChart i n a z₀) (volume : Measure Cartesian)
      (((volume : Measure ℝ).prod volume).prod volume) :=
  (((measurePreserving_add_right (volume : Measure ℝ) 0).prod
    (measurePreserving_add_right (volume : Measure ℝ) (coordinateSign a (-z₀)))).prod
    (measurePreserving_add_right (volume : Measure ℝ) 0)).comp (measurePreserving_radialSplit i n a)

/-- The radius in the signed axial coordinate. -/
noncomputable def chartRadius (h : ℝ → ℝ) (a : Bool) (z₀ : ℝ) (z : ℝ) : ℝ :=
  h (z₀ + coordinateSign a z)

theorem chartRadius_radialChart (h : ℝ → ℝ) (i : Fin 2) (n a : Bool) (z₀ : ℝ) (x : Cartesian) :
    chartRadius h a z₀ (radialChart i n a z₀ x).1.2 = h (x 2) := by
  rw [radialChart_axial]
  unfold chartRadius
  congr 1
  cases a <;> simp

theorem contDiff_chartRadius {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (a : Bool) (z₀ : ℝ) :
    ContDiff ℝ 1 (chartRadius h a z₀) :=
  hh.comp (contDiff_const.add (coordinateSign a).contDiff)

/-- The radicand is strictly positive where the chosen normal coordinate
at the wall is nonzero. -/
def radialRadicand (r : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := r q.2 ^ 2 - q.1 ^ 2

/-- The local wall graph on the negative side of the signed normal axis. -/
noncomputable def radialGraph (r : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -Real.sqrt (radialRadicand r q)

theorem contDiff_radialRadicand {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r) :
    ContDiff ℝ 1 (radialRadicand r) :=
  ((hr.comp contDiff_snd).pow 2).sub (contDiff_fst.pow 2)

theorem contDiffOn_radialGraph {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r) :
    ContDiffOn ℝ 1 (radialGraph r) {q | 0 < radialRadicand r q} :=
  ((contDiff_radialRadicand hr).contDiffOn.sqrt fun _ h => ne_of_gt h).neg

theorem radial_inside_iff {r : ℝ → ℝ} {q : ℝ × ℝ} {s : ℝ}
    (hq : 0 < radialRadicand r q) (hs : s < 0) :
    q.1 ^ 2 + s ^ 2 < r q.2 ^ 2 ↔ radialGraph r q < s := by
  have hsq := Real.sq_sqrt hq.le
  have hc := sq_lt_sq₀ (neg_nonneg.mpr hs.le) (Real.sqrt_nonneg (radialRadicand r q))
  rw [neg_sq, hsq] at hc
  unfold radialRadicand at hc
  simp only [radialGraph, radialRadicand]
  constructor
  · intro h
    have := hc.1 (by linarith)
    linarith
  · intro h
    have := hc.2 (by linarith)
    linarith

theorem radial_wall_iff {r : ℝ → ℝ} {q : ℝ × ℝ} {s : ℝ}
    (hq : 0 < radialRadicand r q) (hs : s < 0) :
    q.1 ^ 2 + s ^ 2 = r q.2 ^ 2 ↔ s = radialGraph r q := by
  have hsq := Real.sq_sqrt hq.le
  have hc := sq_le_sq₀ (neg_nonneg.mpr hs.le) (Real.sqrt_nonneg (radialRadicand r q))
  have hd := sq_le_sq₀ (Real.sqrt_nonneg (radialRadicand r q)) (neg_nonneg.mpr hs.le)
  rw [neg_sq, hsq] at hc hd
  unfold radialRadicand at hc hd
  simp only [radialGraph, radialRadicand]
  constructor
  · intro h
    have h₁ := hc.1 (by linarith)
    have h₂ := hd.1 (by linarith)
    linarith
  · intro h
    have h₁ := hc.2 (by linarith)
    have h₂ := hd.2 (by linarith)
    linarith

/-- An open segment of the round tube in the physical Cartesian coordinates. -/
def tubeSegment (h : ℝ → ℝ) (lo hi : ℝ) : Set Cartesian :=
  {x | x 2 ∈ Ioo lo hi ∧ x 0 ^ 2 + x 1 ^ 2 < h (x 2) ^ 2}

/-- The axial origin of a chart at either end of a segment. -/
def segmentEnd (upper : Bool) (lo hi : ℝ) : ℝ := if upper then hi else lo

theorem axial_mem_tubeSegment_iff (i : Fin 2) (n a : Bool) (lo hi : ℝ) (x : Cartesian) :
    x 2 ∈ Ioo lo hi ↔ (radialChart i n a (segmentEnd a lo hi) x).1.2 ∈ Ioo 0 (hi - lo) := by
  rw [radialChart_axial]
  cases a
  · change (lo < x 2 ∧ x 2 < hi) ↔ (0 < x 2 - lo ∧ x 2 - lo < hi - lo)
    constructor <;> (rintro ⟨h₁, h₂⟩; constructor <;> linarith)
  · change (lo < x 2 ∧ x 2 < hi) ↔ (0 < -(x 2 - hi) ∧ -(x 2 - hi) < hi - lo)
    constructor <;> (rintro ⟨h₁, h₂⟩; constructor <;> linarith)

/-- The physical tube becomes the upper side of the signed lateral graph,
intersected with the exact inward range of the segment. -/
theorem mem_tubeSegment_radialEnd_iff (h : ℝ → ℝ) (i : Fin 2) (n a : Bool) (lo hi : ℝ)
    (x : Cartesian) :
    let z₀ := segmentEnd a lo hi
    let q := radialChart i n a z₀ x
    let r := chartRadius h a z₀
    0 < radialRadicand r q.1 → q.2 < 0 →
      (x ∈ tubeSegment h lo hi ↔ q.1.2 ∈ Ioo 0 (hi - lo) ∧ radialGraph r q.1 < q.2) := by
  dsimp only
  intro hq hs
  change (_ ∧ _) ↔ _
  rw [axial_mem_tubeSegment_iff i n a lo hi x, ← radialChart_radius_sq i n a (segmentEnd a lo hi) x,
    ← chartRadius_radialChart h i n a (segmentEnd a lo hi) x, radial_inside_iff hq hs]

/-- Every positive-radius wall point permits one of the signed transverse
charts, without fixing a single normal axis around the circumference. -/
theorem exists_radialChart_at_wall {h : ℝ → ℝ} {x : Cartesian}
    (hpos : 0 < h (x 2)) (hwall : x 0 ^ 2 + x 1 ^ 2 = h (x 2) ^ 2) (a : Bool) (z₀ : ℝ) :
    ∃ (i : Fin 2) (n : Bool),
      let q := radialChart i n a z₀ x
      let r := chartRadius h a z₀
      q.2 < 0 ∧ 0 < radialRadicand r q.1 ∧ q.2 = radialGraph r q.1 := by
  have hNZ : ∃ i : Fin 2, x i.castSucc ≠ 0 := by
    by_contra! h
    have h₀ := h 0
    have h₁ := h 1
    change x 0 = 0 at h₀
    change x 1 = 0 at h₁
    nlinarith [sq_pos_of_pos hpos]
  obtain ⟨i, hi⟩ := hNZ
  have hSign : ∃ n, coordinateSign n (x i.castSucc) < 0 := by
    rcases lt_or_gt_of_ne hi with hneg | hp
    · exact ⟨false, by simpa using hneg⟩
    · exact ⟨true, by simpa using hp⟩
  obtain ⟨n, hn⟩ := hSign
  let q := radialChart i n a z₀ x
  let r := chartRadius h a z₀
  have hs : q.2 < 0 := by simpa only [q, radialChart_normal] using hn
  have hwall' : q.1.1 ^ 2 + q.2 ^ 2 = r q.1.2 ^ 2 := by
    simpa only [q, r, radialChart_radius_sq, chartRadius_radialChart] using hwall
  have hq : 0 < radialRadicand r q.1 := by
    unfold radialRadicand
    nlinarith [sq_pos_of_neg hs]
  exact ⟨i, n, hs, hq, (radial_wall_iff hq hs).1 hwall'⟩

/-- Both axial ends have an open bounded wall chart with a global C¹ graph
of bounded slope. The affine change of coordinates identifies the physical
liquid in the patch with the inward part of that graph chart. -/
theorem exists_radialEndGraph {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) {lo hi : ℝ} (hseg : lo < hi)
    (a : Bool) {x₀ : Cartesian} (hz : x₀ 2 = segmentEnd a lo hi) (hpos : 0 < h (x₀ 2))
    (hwall : x₀ 0 ^ 2 + x₀ 1 ^ 2 = h (x₀ 2) ^ 2) :
    ∃ (i : Fin 2) (n : Bool) (g : ℝ × ℝ → ℝ) (M : ℝ) (W : Set ((ℝ × ℝ) × ℝ)),
      let A := radialChart i n a (segmentEnd a lo hi)
      IsOpen W ∧ Bornology.IsBounded W ∧ A x₀ ∈ W ∧ (A x₀).1.2 = 0 ∧ (A x₀).2 = g (A x₀).1 ∧
      ContDiff ℝ 1 g ∧ 0 ≤ M ∧ (∀ p, ‖fderiv ℝ g p‖ ≤ M) ∧
      (∀ q ∈ W, 0 < chartRadius h a (segmentEnd a lo hi) q.1.2) ∧
      A '' tubeSegment h lo hi ∩ W = graphPatch g W ∩ {q | 0 < q.1.2} := by
  let z₀ := segmentEnd a lo hi
  obtain ⟨i, n, hs₀, hr₀, hw₀⟩ := exists_radialChart_at_wall hpos hwall a z₀
  let A := radialChart i n a z₀
  let q₀ := A x₀
  let r := chartRadius h a z₀
  let O : Set (ℝ × ℝ) := {p | 0 < radialRadicand r p}
  let U : Set ((ℝ × ℝ) × ℝ) :=
    Prod.fst ⁻¹' O ∩ {q | q.2 < 0} ∩ {q | q.1.2 < hi - lo} ∩ {q | 0 < r q.1.2}
  have hr : ContDiff ℝ 1 r := contDiff_chartRadius hh a z₀
  have hO : IsOpen O := isOpen_lt continuous_const (contDiff_radialRadicand hr).continuous
  have hU : IsOpen U :=
    (((hO.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).inter
      (isOpen_lt continuous_fst.snd continuous_const)).inter
    (isOpen_lt continuous_const (hr.continuous.comp continuous_fst.snd))
  have hqz : q₀.1.2 = 0 := by
    dsimp only [q₀, A]
    rw [radialChart_axial, show x₀ 2 = z₀ from hz, sub_self, map_zero]
  have hqr : 0 < r q₀.1.2 := by
    simpa only [r, q₀, A, chartRadius_radialChart] using hpos
  have hqAxial : q₀.1.2 < hi - lo := by rw [hqz]; exact sub_pos.mpr hseg
  have hqU : q₀ ∈ U := ⟨⟨⟨hr₀, hs₀⟩, hqAxial⟩, hqr⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU q₀ hqU
  let K := Metric.closedBall q₀ (ε / 2)
  let W := Metric.ball q₀ (ε / 2)
  have hKU : K ⊆ U := fun q hq => hεU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hq).trans_lt (half_lt_self hε)))
  have hWK : W ⊆ K := Metric.ball_subset_closedBall
  have hW₀ : q₀ ∈ W := Metric.mem_ball_self (half_pos hε)
  have hS : IsCompact (Prod.fst '' K) := (isCompact_closedBall _ _).image continuous_fst
  have hSO : Prod.fst '' K ⊆ O := by
    rintro p ⟨q, hq, rfl⟩
    exact (hKU hq).1.1.1
  obtain ⟨g, hg, ⟨M, hM⟩, hagree⟩ := exists_global_graph hS hO hSO
    (contDiffOn_radialGraph hr)
  have hgW (q : (ℝ × ℝ) × ℝ) (hq : q ∈ W) : g q.1 = radialGraph r q.1 :=
    (hagree q.1 ⟨q, hWK hq, rfl⟩).eq_of_nhds
  have hgw : q₀.2 = g q₀.1 := hw₀.trans (hgW q₀ hW₀).symm
  refine ⟨i, n, g, M, W, Metric.isOpen_ball, Metric.isBounded_ball, hW₀, hqz, hgw, hg,
    (norm_nonneg _).trans (hM 0), hM, fun _ hq => (hKU (hWK hq)).2, ?_⟩
  ext q
  by_cases hq : q ∈ W
  · have hqU := hKU (hWK hq)
    have hqAxial : q.1.2 < hi - lo := hqU.1.2
    have hmem : q ∈ A '' tubeSegment h lo hi ↔ A.symm q ∈ tubeSegment h lo hi := by
      constructor
      · rintro ⟨x, hx, hAx⟩
        rw [← hAx, A.symm_apply_apply]
        exact hx
      · intro hx
        exact ⟨A.symm q, hx, A.apply_symm_apply q⟩
    have he := mem_tubeSegment_radialEnd_iff h i n a lo hi (A.symm q)
    change 0 < radialRadicand r (A (A.symm q)).1 → (A (A.symm q)).2 < 0 → _ at he
    rw [A.apply_symm_apply] at he
    change (_ ∧ q ∈ W) ↔ ((g q.1 < q.2 ∧ q ∈ W) ∧ 0 < q.1.2)
    rw [hmem, he hqU.1.1.1 hqU.1.1.2, hgW q hq]
    constructor
    · rintro ⟨⟨hz, hs⟩, hqW⟩
      exact ⟨⟨hs, hqW⟩, hz.1⟩
    · rintro ⟨⟨hs, hqW⟩, hz⟩
      exact ⟨⟨⟨hz, hqAxial⟩, hs⟩, hqW⟩
  · simp [graphPatch, hq]

end DropFormation.Manuscript.AppA.Lemma03RadialChart
