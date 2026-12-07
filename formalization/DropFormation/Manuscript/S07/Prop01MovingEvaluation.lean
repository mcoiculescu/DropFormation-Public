import DropFormation.Definitions.Evolution
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Moving point evaluation in Proposition 7.1

The derivative of the lifted graph along an affine time change and an axial
translation has a time derivative term and an axial derivative term. The time
term uses the derivative in the little Hölder norm.
-/

namespace DropFormation.Manuscript.S07.Prop01MovingEvaluation

open Filter Set
open scoped Topology

/-- Convergence in the little Hölder norm controls evaluation at converging
axial points. -/
theorem tendsto_liftCircle_eval {L α : ℝ} {k : ℕ} {ι : Type*} {l : Filter ι}
    {v : ι → LittleHolder L k α} {w : LittleHolder L k α} {z : ι → ℝ} {x : ℝ}
    (hv : Tendsto v l (𝓝 w)) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i ↦ liftCircle L (v i) (z i)) l (𝓝 (liftCircle L w x)) := by
  have hw : Continuous (liftCircle L w) :=
    (w.val.property.1 : ContDiff ℝ k (liftCircle L w)).continuous
  have hzw := hw.continuousAt.tendsto.comp hz
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.1 hv (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.1 hzw (ε / 2) (half_pos hε)] with i hvi hzi
  have hbound :
      dist (liftCircle L (v i) (z i)) (liftCircle L w (z i)) ≤ dist (v i) w := by
    change dist ((v i).val (z i : AddCircle L)) (w.val (z i : AddCircle L)) ≤
      dist (v i).val w.val
    simpa only [NNReal.coe_one, one_mul] using
      (lipschitzWith_iff_dist_le_mul.mp
        (lipschitzWith_holderProfile_eval (k := k) (α := α) (z i : AddCircle L))) (v i).val w.val
  calc
    dist (liftCircle L (v i) (z i)) (liftCircle L w x) ≤
        dist (liftCircle L (v i) (z i)) (liftCircle L w (z i)) +
          dist (liftCircle L w (z i)) (liftCircle L w x) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hbound.trans_lt hvi) hzi
    _ = ε := add_halves ε

/-- The chain rule for moving axial evaluation of a differentiable
little Hölder profile path. -/
theorem hasDerivAt_moving_liftCircle {L α : ℝ}
    {v : ℝ → LittleHolder L 2 α} {d : LittleHolder L 2 α}
    {z : ℝ → ℝ} {b s : ℝ} (hv : HasDerivAt v d s) (hz : HasDerivAt z b s) :
    HasDerivAt (fun r ↦ liftCircle L (v r) (z r))
      (liftCircle L d (z s) + deriv (liftCircle L (v s)) (z s) * b) s := by
  have hprofile : ContDiff ℝ 2 (liftCircle L (v s)) := (v s).val.property.1
  have hspace : DifferentiableAt ℝ (liftCircle L (v s)) (z s) :=
    hprofile.differentiable (by norm_num) (z s)
  have hsp : HasDerivAt (fun r ↦ liftCircle L (v s) (z r))
      (deriv (liftCircle L (v s)) (z s) * b) s := hspace.hasDerivAt.comp s hz
  have hzLimit : Tendsto z (𝓝[≠] s) (𝓝 (z s)) :=
    hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htimeLimit := tendsto_liftCircle_eval hv.tendsto_slope hzLimit
  apply hasDerivAt_iff_tendsto_slope.2
  refine (htimeLimit.add hsp.tendsto_slope).congr' ?_
  refine Eventually.of_forall fun r ↦ ?_
  simp only [slope_def_module]
  change (r - s)⁻¹ * (liftCircle L (v r) (z r) - liftCircle L (v s) (z r)) +
      (r - s)⁻¹ * (liftCircle L (v s) (z r) - liftCircle L (v s) (z s)) =
    (r - s)⁻¹ * (liftCircle L (v r) (z r) - liftCircle L (v s) (z s))
  rw [← mul_add, sub_add_sub_cancel]

/-- An affine time and axial change of variables on the lifted periodic graph.
The interior condition gives an ordinary derivative at the evaluation time. -/
theorem hasDerivAt_reparametrized_liftCircle {L α T t₀ q z b s : ℝ}
    {h : ℝ → AddCircle L → ℝ} {v : ℝ → LittleHolder L 2 α} {d : LittleHolder L 2 α}
    (hvals : ∀ t ∈ Ico 0 T, (fun x ↦ v t x) = h t)
    (hder : HasDerivWithinAt v d (Ico 0 T) (t₀ + q * s))
    (ht : t₀ + q * s ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ liftCircle L (h (t₀ + q * r)) (z + b * r))
      (q * liftCircle L d (z + b * s) + b * deriv (liftCircle L (h (t₀ + q * s))) (z + b * s)) s := by
  have htmem : Ico 0 T ∈ 𝓝 (t₀ + q * s) :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self
  have htime : HasDerivAt (fun r : ℝ ↦ t₀ + q * r) q s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul q).const_add t₀
  have hspace : HasDerivAt (fun r : ℝ ↦ z + b * r) b s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul b).const_add z
  have hAlong : HasDerivAt (fun r ↦ v (t₀ + q * r)) (q • d) s :=
    (hder.hasDerivAt htmem).scomp s htime
  have hTimes : ∀ᶠ t in 𝓝 (t₀ + q * s), t ∈ Ico 0 T := htmem
  have hEq : (fun r ↦ liftCircle L (h (t₀ + q * r)) (z + b * r)) =ᶠ[𝓝 s]
      (fun r ↦ liftCircle L (v (t₀ + q * r)) (z + b * r)) := by
    filter_upwards [htime.continuousAt.tendsto.eventually hTimes] with r hr
    exact (congrFun (hvals _ hr) ((z + b * r : ℝ) : AddCircle L)).symm
  have hAt : liftCircle L (v (t₀ + q * s)) = liftCircle L (h (t₀ + q * s)) :=
    congrArg (liftCircle L) (hvals _ (Ioo_subset_Ico_self ht))
  have hMove := (hasDerivAt_moving_liftCircle hAlong hspace).congr_of_eventuallyEq hEq
  refine hMove.congr_deriv ?_
  change q * liftCircle L d (z + b * s) + deriv (liftCircle L (v (t₀ + q * s))) (z + b * s) * b =
    q * liftCircle L d (z + b * s) + b * deriv (liftCircle L (h (t₀ + q * s))) (z + b * s)
  rw [hAt, mul_comm (deriv (liftCircle L (h (t₀ + q * s))) (z + b * s)) b]

/-- The derivative witness of the graph-time class gives the chain rule at
all interior times under the affine time and axial parameter changes. -/
theorem exists_reparametrized_graph_derivative {L α T : ℝ} [Fact (0 < L)]
    {h : ℝ → AddCircle L → ℝ}
    (hh : HasGraphTimeRegularity (Ico 0 T) α h) :
    ∃ d : ℝ → LittleHolder L 2 α, ContinuousOn d (Ico 0 T) ∧
      ∀ t₀ q z b s, t₀ + q * s ∈ Ioo 0 T →
        HasDerivAt (fun r ↦ liftCircle L (h (t₀ + q * r)) (z + b * r))
          (q * liftCircle L (d (t₀ + q * s)) (z + b * s) +
            b * deriv (liftCircle L (h (t₀ + q * s))) (z + b * s)) s := by
  obtain ⟨_, v, d, _, _, hd, hvals, hder⟩ := hh
  exact ⟨d, hd, fun _ _ _ _ _ ht ↦ hasDerivAt_reparametrized_liftCircle
    (fun t htime ↦ (hvals t htime).2) (hder _ (Ioo_subset_Ico_self ht)) ht⟩

/-- For a graph obeying the kinematic equation, the time derivative term
in the affine change of variables is the original graph velocity. -/
theorem hasDerivAt_reparametrized_kinematicVelocity {L α T t₀ q z b s : ℝ}
    [Fact (0 < L)] {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L}
    (hreg : HasGraphTimeRegularity (Ico 0 T) α h) (hkin : KinematicOn (Ico 0 T) h u)
    (ht : t₀ + q * s ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ liftCircle L (h (t₀ + q * r)) (z + b * r))
      (q * kinematicVelocity (h (t₀ + q * s)) (u (t₀ + q * s)) (z + b * s) +
        b * deriv (liftCircle L (h (t₀ + q * s))) (z + b * s)) s := by
  obtain ⟨d, _, hd⟩ := exists_reparametrized_graph_derivative hreg
  let t := t₀ + q * s
  let x := z + b * s
  have hFixed : HasDerivAt (fun r ↦ liftCircle L (h r) x) (liftCircle L (d t) x) t := by
    simpa only [zero_add, one_mul, zero_mul, add_zero] using
      hd 0 1 x 0 t (by simpa only [zero_add, one_mul] using ht)
  have htmem : Ico 0 T ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self
  have hKinAt := (hkin t (Ioo_subset_Ico_self ht) x).hasDerivAt htmem
  have hvelocity : liftCircle L (d t) x = kinematicVelocity (h t) (u t) x :=
    hFixed.unique hKinAt
  change HasDerivAt (fun r ↦ liftCircle L (h (t₀ + q * r)) (z + b * r))
    (q * kinematicVelocity (h t) (u t) x + b * deriv (liftCircle L (h t)) x) s
  rw [← hvelocity]
  exact hd t₀ q z b s ht

end DropFormation.Manuscript.S07.Prop01MovingEvaluation
