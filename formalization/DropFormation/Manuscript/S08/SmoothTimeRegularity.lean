import DropFormation.Manuscript.AppG.JointSmoothHolder
import DropFormation.Manuscript.S07.Prop01ContinuationLocality
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The smooth positive-time graph in the little Hölder time spaces
-/

namespace DropFormation.Manuscript.S08.SmoothTimeRegularity

open Filter Set
open scoped ContDiff Topology
open S07.Prop01ContinuationLocality

/-- Localize the smooth periodic lift in time. The cutoff equals one on a
neighborhood of the time at which the Hölder-valued path is constructed. -/
theorem graph_time_regularity_of_smooth {L T α : ℝ} [Fact (0 < L)]
    {h : ℝ → AddCircle L → ℝ} (hSmooth : IsSmoothPositiveTime h T)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    HasGraphTimeRegularity (Ioo 0 T) α h := by
  let J := Ioo (0 : ℝ) T
  apply hasGraphTimeRegularity_of_local (isOpen_Ioo.uniqueDiffOn)
  intro t₀ ht₀
  obtain ⟨R, hR, hBall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ioo_mem_nhds ht₀.1 ht₀.2)
  let ψ : ContDiffBump t₀ := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let F (tz : ℝ × ℝ) := ψ tz.1 * liftCircle L (h tz.1) tz.2
  have hSupp : tsupport (ψ : ℝ → ℝ) ⊆ J := ψ.tsupport_eq.symm ▸ hBall
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p.1 ∈ tsupport (ψ : ℝ → ℝ)
    · have hN : J ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hSupp hp, mem_univ _⟩
      exact (ψ.contDiff.contDiffAt.comp p contDiffAt_fst).mul (hSmooth.contDiffAt hN)
    · have hZero : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun _ : ℝ × ℝ => (0 : ℝ)) p := contDiffAt_const
      refine hZero.congr_of_eventuallyEq ?_
      have hClosed : IsClosed (tsupport (ψ : ℝ → ℝ)) := isClosed_closure
      have hN : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∉ tsupport (ψ : ℝ → ℝ) :=
        (continuous_fst.tendsto p).eventually (hClosed.isOpen_compl.mem_nhds hp)
      filter_upwards [hN] with q hq
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hq) _
  have hPer (t : ℝ) : Function.Periodic (fun z => F (t, z)) L := by
    intro z
    exact congrArg (ψ t * ·) (liftCircle_periodic (h t) z)
  have hL : 0 < L := Fact.out
  obtain ⟨q₃, hq₃, hVal₃⟩ := AppG.JointSmoothHolder.exists_contDiff_littleHolder_of_jointly_smooth
    (k := 3) hL hα₀ hα₁ hF hPer
  obtain ⟨q₂, hq₂, hVal₂⟩ := AppG.JointSmoothHolder.exists_contDiff_littleHolder_of_jointly_smooth
    (k := 2) hL hα₀ hα₁ hF hPer
  let U := J ∩ {t | ψ t = 1}
  have hNear : U ∈ 𝓝[J] t₀ := inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds ψ.eventuallyEq_one)
  refine ⟨U, inter_subset_left, hNear, q₃, q₂, deriv q₂, hq₃.continuous.continuousOn,
    hq₂.continuous.continuousOn, (hq₂.continuous_deriv (by simp)).continuousOn, ?_, ?_⟩
  · intro t ht
    have hOne : ψ t = 1 := ht.2
    constructor <;> funext z <;> obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    · simpa only [F, hOne, one_mul, liftCircle] using hVal₃ t x
    · simpa only [F, hOne, one_mul, liftCircle] using hVal₂ t x
  · intro t _
    exact ((hq₂.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt

end DropFormation.Manuscript.S08.SmoothTimeRegularity
