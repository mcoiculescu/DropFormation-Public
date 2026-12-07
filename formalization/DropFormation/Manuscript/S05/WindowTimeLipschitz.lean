import DropFormation.Manuscript.S05.WindowBackwardTime
import Mathlib.Topology.Order.OrderClosed

/-!
# Time-Lipschitz control up to the window endpoints

The uniform derivative bound on the interior determines a common
Lipschitz constant on all compact interior intervals. Continuity of
the endpoint trace extends that estimate to the closed time window.
-/

namespace DropFormation.Manuscript.S05.WindowTimeLipschitz

open Filter MeasureTheory Set
open scoped Interval NNReal
open WindowBackwardTime

/-- Local absolute continuity, a bounded a.e. derivative and a continuous
trace give the same time-Lipschitz bound on the entire closed window. -/
theorem lipschitzOnWith_of_localAC_of_ae_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f d : ℝ → E}
    {s t : ℝ} {B : ℝ≥0} (hst : s ≤ t) (hf : ContinuousOn f (Icc s t))
    (hLocal : ∀ a ∈ Ioo s t, ∀ b ∈ Ioo s t, a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hInt : IntervalIntegrable d volume s t)
    (hDeriv : ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt f (d r) r)
    (hCap : ∀ᵐ r ∂volume.restrict (Icc s t), ‖d r‖ ≤ (B : ℝ)) :
    LipschitzOnWith B f (Icc s t) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  rcases eq_or_lt_of_le hst with rfl | hst'
  · simp
  have hInterior (a : ℝ) (ha : a ∈ Ioo s t) (b : ℝ) (hb : b ∈ Ioo s t) (hab : a ≤ b) :
      ‖f b - f a‖ ≤ (B : ℝ) * ‖b - a‖ := by
    have hSub : uIcc a b ⊆ Icc s t :=
      (show OrdConnected (Icc s t) from ordConnected_Icc).uIcc_subset
        (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
    have hInt' := hInt.mono_set (by simpa only [uIcc_of_le hst] using hSub)
    have hDeriv' := hDeriv.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl))
    have hCap' := hCap.filter_mono (ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans hSub) le_rfl))
    rw [← integral_eq_sub_of_ae_hasDerivAt (hLocal a ha b hb hab) hInt' hDeriv', Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const_ae ((ae_restrict_iff' measurableSet_uIoc).mp hCap')
  let C := Ioo s t ×ˢ Ioo s t
  have hClosure : closure C = Icc s t ×ˢ Icc s t := by
    change closure (Ioo s t ×ˢ Ioo s t) = _
    rw [closure_prod_eq, closure_Ioo hst'.ne]
  have hLeft : ContinuousOn (fun p : ℝ × ℝ => f p.1) (closure C) :=
    hf.comp continuous_fst.continuousOn (fun p hp => (hClosure ▸ hp).1)
  have hRight : ContinuousOn (fun p : ℝ × ℝ => f p.2) (closure C) :=
    hf.comp continuous_snd.continuousOn (fun p hp => (hClosure ▸ hp).2)
  have hN : ContinuousOn (fun p : ℝ × ℝ => ‖f p.1 - f p.2‖) (closure C) := (hLeft.sub hRight).norm
  have hR : Continuous (fun p : ℝ × ℝ => (B : ℝ) * ‖p.1 - p.2‖) := by fun_prop
  have hLocalLe (p : ℝ × ℝ) (hp : p ∈ C) : ‖f p.1 - f p.2‖ ≤ (B : ℝ) * ‖p.1 - p.2‖ := by
    rcases le_total p.1 p.2 with h | h
    · rw [norm_sub_rev (f p.1) (f p.2), norm_sub_rev p.1 p.2]
      exact hInterior p.1 hp.1 p.2 hp.2 h
    · exact hInterior p.2 hp.2 p.1 hp.1 h
  intro a ha b hb
  exact le_on_closure hLocalLe hN hR.continuousOn (hClosure.symm ▸ mk_mem_prod ha hb)

end DropFormation.Manuscript.S05.WindowTimeLipschitz
