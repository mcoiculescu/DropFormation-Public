import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The local contraction in Proposition 7.1

After freezing the linear equation, its solution map is linear in the
initial datum and forcing. The derivative bound on the nonlinear remainder
controls contraction on the closed path ball. The displacement of its
centre controls invariance of the same ball.
-/

open Function Set
open scoped NNReal

namespace DropFormation.Manuscript.S07.Prop01Contraction

private theorem existsUnique_fixedPoint_on_closedBall {E : Type*} [MetricSpace E]
    [CompleteSpace E] (Φ : E → E) {x : E} {r : ℝ} {q : ℝ≥0}
    (hr : 0 ≤ r) (hq : q < 1)
    (hLip : ∀ u ∈ Metric.closedBall x r, ∀ v ∈ Metric.closedBall x r,
      dist (Φ u) (Φ v) ≤ (q : ℝ) * dist u v)
    (hCentre : dist (Φ x) x ≤ (1 - (q : ℝ)) * r) :
    ∃! u : E, u ∈ Metric.closedBall x r ∧ Φ u = u := by
  let B := Metric.closedBall x r
  have hx : x ∈ B := Metric.mem_closedBall_self hr
  have hMap : MapsTo Φ B B := by
    intro y hy
    change dist (Φ y) x ≤ r
    calc
      _ ≤ dist (Φ y) (Φ x) + dist (Φ x) x := dist_triangle _ _ _
      _ ≤ (q : ℝ) * r + (1 - (q : ℝ)) * r :=
        add_le_add ((hLip y hy x hx).trans (mul_le_mul_of_nonneg_left hy q.coe_nonneg)) hCentre
      _ = r := by ring
  have : Nonempty B := ⟨⟨x, hx⟩⟩
  have : CompleteSpace B := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let toBall : B → B := hMap.restrict Φ B B
  have hContract : ContractingWith q toBall :=
    ⟨hq, LipschitzWith.of_dist_le_mul (fun u v => hLip u u.property v v.property)⟩
  let u := ContractingWith.fixedPoint toBall hContract
  have hu : IsFixedPt toBall u := hContract.fixedPoint_isFixedPt
  refine ⟨u, ⟨u.property, congrArg Subtype.val hu.eq⟩, ?_⟩
  intro v hv
  have hv' : IsFixedPt toBall (⟨v, hv.1⟩ : B) := Subtype.ext hv.2
  exact congrArg Subtype.val (hContract.fixedPoint_unique hv')

/-- Solve the fixed point equation `v = w + S (R v)` in the closed ball. Here `w` is the linear
solution with prescribed initial data and zero forcing, and `S` is the zero-initial forcing
solution operator. The derivative bound applies to their composition with the remainder. -/
theorem existsUnique_path_of_remainder_derivative_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : F →L[ℝ] E) (R : E → F) (D : E → E →L[ℝ] F) (w x : E)
    {r : ℝ} {q : ℝ≥0} (hr : 0 ≤ r) (hq : q < 1)
    (hDeriv : ∀ v ∈ Metric.closedBall x r, HasFDerivWithinAt R (D v) (Metric.closedBall x r) v)
    (hBound : ∀ v ∈ Metric.closedBall x r, ‖S‖ * ‖D v‖ ≤ (q : ℝ))
    (hCentre : ‖w + S (R x) - x‖ ≤ (1 - (q : ℝ)) * r) :
    ∃! v : E, v ∈ Metric.closedBall x r ∧ v = w + S (R v) := by
  let Φ := fun v => w + S (R v)
  have hΦ (v : E) (hv : v ∈ Metric.closedBall x r) :
      HasFDerivWithinAt Φ (S.comp (D v)) (Metric.closedBall x r) v :=
    (S.hasFDerivAt.comp_hasFDerivWithinAt v (hDeriv v hv)).const_add w
  have hΦbound (v : E) (hv : v ∈ Metric.closedBall x r) : ‖S.comp (D v)‖ ≤ (q : ℝ) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (hBound v hv)
  have hLip (u : E) (hu : u ∈ Metric.closedBall x r) (v : E) (hv : v ∈ Metric.closedBall x r) :
      dist (Φ u) (Φ v) ≤ (q : ℝ) * dist u v := by
    rw [dist_eq_norm, dist_eq_norm u v]
    exact (convex_closedBall x r).norm_image_sub_le_of_norm_hasFDerivWithin_le hΦ hΦbound hv hu
  simpa only [Φ, eq_comm] using existsUnique_fixedPoint_on_closedBall Φ hr hq hLip
    (by simpa only [Φ, dist_eq_norm] using hCentre)

end DropFormation.Manuscript.S07.Prop01Contraction
