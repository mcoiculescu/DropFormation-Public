import DropFormation.Manuscript.AppF.Lemma05Minimizer
import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S03.ProfileRegularity
import DropFormation.Definitions.LittleHolder
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Label geometry of the minimum in Lemma F.5

The inverse from Proposition 2.1 transfers the critical point and
curvature to the volume-label height. The exact little Hölder norm
controls uniform convergence of the lifted height.
-/

namespace DropFormation.Manuscript.AppF.Lemma05Minimizer

open Filter Set
open scoped ContDiff Topology
open DropFormation.Manuscript.S02.Prop01 (VolumeLabelReduction)

theorem tendstoUniformlyOn_littleHolder_lift {L α : ℝ} {k : ℕ} {D : Type*}
    {l : Filter D} {v : D → LittleHolder L k α} {w : LittleHolder L k α}
    (hv : Tendsto v l (𝓝 w)) (K : Set ℝ) :
    TendstoUniformlyOn (fun i s => liftCircle L (fun z => v i z) s)
      (liftCircle L (fun z => w z)) l K := by
  have hc : Continuous (fun f : LittleHolder L k α => (f.val : HolderProfile L k α)) :=
    continuous_subtype_val
  have hLift := (hc.tendsto w).comp hv
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hLift ε hε] with i hi s _
  have hEval := (lipschitzWith_holderProfile_eval (k := k) (α := α) (s : AddCircle L)).dist_le_mul
    w.val (v i).val
  simp only [NNReal.coe_one, one_mul] at hEval
  exact hEval.trans_lt (by simpa only [Function.comp_apply, dist_comm] using hi)

/-- The axial derivative transfers to the label by the inverse-area factor. -/
theorem labelSlope_volumeLabelHeight {L η γ : ℝ} {times : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction η γ times t₀ h u p A Z)
    {t : ℝ} (ht : t ∈ times) (hh : Differentiable ℝ (liftCircle L (h t))) (s : ℝ) :
    labelSlope (fun τ x => liftCircle L (h τ) (Z x τ)) t s =
      deriv (liftCircle L (h t)) (Z s t) * (liftCircle L (h t) (Z s t) ^ 2)⁻¹ :=
  (((hh _).hasDerivAt).comp s (hRed.inverseAxial s t ht)).deriv

/-- At a critical point the label curvature is the axial curvature times
the square of the inverse-area factor. -/
theorem labelCurvature_volumeLabelHeight {L η γ : ℝ} {times : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction η γ times t₀ h u p A Z)
    {s t : ℝ} (ht : t ∈ times) (hh : ContDiff ℝ 2 (liftCircle L (h t)))
    (hPos : 0 < liftCircle L (h t) (Z s t)) (hCritical : deriv (liftCircle L (h t)) (Z s t) = 0) :
    labelCurvature (fun τ x => liftCircle L (h τ) (Z x τ)) t s =
      deriv (deriv (liftCircle L (h t))) (Z s t) * (liftCircle L (h t) (Z s t) ^ 4)⁻¹ := by
  let g := liftCircle L (h t)
  let v (x : ℝ) := g (Z x t)
  have hG : Differentiable ℝ g := hh.differentiable (by norm_num)
  have hG' : Differentiable ℝ (deriv g) := hh.differentiable_deriv_two
  have hZ := hRed.inverseAxial s t ht
  have hFirst : HasDerivAt (fun x => deriv g (Z x t))
      (deriv (deriv g) (Z s t) * (v s ^ 2)⁻¹) s := ((hG' _).hasDerivAt).comp s hZ
  have hDg : HasDerivAt g (deriv g (Z s t)) (Z s t) := (hG _).hasDerivAt
  have hComp := hDg.comp s hZ
  have hV : DifferentiableAt ℝ v s := hComp.differentiableAt
  have hInv : DifferentiableAt ℝ (fun x => (v x ^ 2)⁻¹) s :=
    (hV.pow 2).inv (pow_ne_zero 2 hPos.ne')
  have heq : labelSlope (fun τ x => liftCircle L (h τ) (Z x τ)) t =
      fun x => deriv g (Z x t) * (v x ^ 2)⁻¹ :=
    funext (labelSlope_volumeLabelHeight hRed ht hG)
  change deriv (labelSlope _ t) s = _
  rw [heq, (hFirst.fun_mul hInv.hasDerivAt).deriv]
  change deriv (deriv g) (Z s t) * (v s ^ 2)⁻¹ * (v s ^ 2)⁻¹ +
    deriv g (Z s t) * deriv (fun x => (v x ^ 2)⁻¹) s = deriv (deriv g) (Z s t) * (v s ^ 4)⁻¹
  rw [show deriv g (Z s t) = 0 from hCritical, zero_mul, add_zero]
  field_simp [show v s ≠ 0 from hPos.ne']

/-- The length defined by the profile curvature normalization is `C¹`
along the minimizing label. -/
theorem contDiffAt_normalizedLength {H : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t₀ δ : ℝ}
    (hδ : 2 < δ) (hS : ContDiffAt ℝ 1 s t₀)
    (hM : ContDiffAt ℝ 1 (fun t => H t (s t)) t₀)
    (hC : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => labelCurvature H p.1 p.2) (t₀, s t₀))
    (hPos : 0 < H t₀ (s t₀)) (hCurv : 0 < labelCurvature H t₀ (s t₀)) :
    ContDiffAt ℝ 1 (fun t => Real.sqrt (H t (s t) *
      deriv (deriv (Similarity.profile δ hδ)) 0 / labelCurvature H t (s t))) t₀ := by
  have hProfile : 0 < deriv (deriv (Similarity.profile δ hδ)) 0 := by
    rw [Similarity.profile_curvature]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hPair : ContDiffAt ℝ 1 (fun t => (t, s t)) t₀ := contDiffAt_id.prodMk hS
  have hAt := hC.comp t₀ hPair
  have hConst : ContDiffAt ℝ 1 (fun _ : ℝ => deriv (deriv (Similarity.profile δ hδ)) 0) t₀ :=
    contDiffAt_const
  have hQ := (hM.mul hConst).div hAt hCurv.ne'
  exact hQ.sqrt (div_pos (mul_pos hPos hProfile) hCurv).ne'

end DropFormation.Manuscript.AppF.Lemma05Minimizer
