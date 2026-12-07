import DropFormation.Manuscript.AppE.Lemma01PairCompactness
import DropFormation.Manuscript.AppE.Lemma01PairFreezeError

/-!
# The endpoints of the limiting pair history

Constant extension permits evaluation at the moving initial times. The
initial fifth-jet bound yields a zero past trace when the history reaches the
initial time. This also handles histories whose lengths tend to zero.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairHistory

open Filter Set
open scoped Topology
open Lemma01PairCompactness Lemma01PairFreezeError

/-- Simultaneously extract the moving past endpoint and the signed, nonzero label separation. -/
theorem exists_history_and_separation_subseq {a d : ℕ → ℝ} {T dmin dmax : ℝ}
    (hmin : 0 < dmin) (ha : ∀ n, a n ∈ Icc (-T) 0)
    (hd : ∀ n, |d n| ∈ Icc dmin dmax) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s D : ℝ, s ∈ Icc (-T) 0 ∧ D ≠ 0 ∧
      Tendsto (fun n => a (φ n)) atTop (𝓝 s) ∧ Tendsto (fun n => d (φ n)) atTop (𝓝 D) := by
  let K := {d : ℝ | |d| ∈ Icc dmin dmax}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset (isClosed_Icc.preimage continuous_abs)
    (fun x hx => (abs_le.mp (show |x| ≤ dmax from (show |x| ∈ Icc dmin dmax from hx).2)))
  obtain ⟨⟨s, D⟩, hSD, φ, hφ, h⟩ := (isCompact_Icc.prod hK).tendsto_subseq
    (x := fun n => (a n, d n)) (fun n => ⟨ha n, hd n⟩)
  have hD : D ≠ 0 := by
    intro hzero
    have hLo : dmin ≤ |D| := (show |D| ∈ Icc dmin dmax from hSD.2).1
    rw [hzero, abs_zero] at hLo
    exact hmin.not_ge hLo
  exact ⟨φ, hφ, s, D, hSD.1, hD, continuous_fst.continuousAt.tendsto.comp h,
    continuous_snd.continuousAt.tendsto.comp h⟩

/-- The initial scaled bounds force the entire past trace to vanish in the limit. -/
theorem initialTrace_eq_zero {a b : ℕ → ℝ} {s κ : ℝ} {V : ℕ → ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    (ha : Tendsto a atTop (𝓝 s)) (hsa : ∀ n, a n ≤ 0) (hs : s ≤ 0)
    (hb : Tendsto b atTop (𝓝 0)) (hκ : κ < 5)
    (hV : TendstoLocallyUniformly V v atTop) (hv : Continuous v)
    (hData : ∀ x : ℝ, ∃ A : ℝ, ∀ n, |V n (a n, x)| ≤ A * b n ^ (5 - κ)) :
    ∀ x : ℝ, v (s, x) = 0 := by
  intro x
  obtain ⟨A, hA⟩ := hData x
  have hValue' := tendsto_historyValue hV hv ha ha
    (tendsto_const_nhds (x := x))
  have hValue : Tendsto (fun n => V n (a n, x)) atTop (𝓝 (v (s, x))) := by
    have hTime (n : ℕ) : historyTime (a n) (a n) = a n := historyTime_eq_on ⟨le_rfl, hsa n⟩
    have hEnd : historyTime s s = s := historyTime_eq_on ⟨le_rfl, hs⟩
    simpa only [hTime, hEnd] using hValue'
  have hSmall : Tendsto (fun n => A * b n ^ (5 - κ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (lower_order_tendsto_zero hκ hb).const_mul A
  have hNonpos : |v (s, x)| ≤ 0 := le_of_tendsto_of_tendsto' hValue.abs hSmall hA
  exact abs_eq_zero.mp (le_antisymm hNonpos (abs_nonneg _))

/-- A history shrinking to a point cannot have both vanishing initial data and a positive terminal
contact level. -/
theorem no_contact_of_collapsing_history {a b : ℕ → ℝ} {κ L : ℝ}
    {V : ℕ → ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hsa : ∀ n, a n ≤ 0)
    (hb : Tendsto b atTop (𝓝 0)) (hκ : κ < 5)
    (hV : TendstoLocallyUniformly V v atTop) (hv : Continuous v)
    (hData : ∀ x : ℝ, ∃ A : ℝ, ∀ n, |V n (a n, x)| ≤ A * b n ^ (5 - κ))
    (hContact : |v (0, 0)| = L) (hL : 0 < L) : False := by
  rw [initialTrace_eq_zero ha hsa le_rfl hb hκ hV hv hData 0, abs_zero] at hContact
  exact hL.ne' hContact.symm

end DropFormation.Manuscript.AppE.Lemma01PairHistory
