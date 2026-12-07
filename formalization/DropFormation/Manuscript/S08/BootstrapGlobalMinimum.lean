import DropFormation.Manuscript.S08.BootstrapExteriorGrowth
import DropFormation.Manuscript.S08.TerminalMass

/-!
# The neck minimum remains the global minimum on a bootstrap interval
-/

namespace DropFormation.Manuscript.S08.BootstrapGlobalMinimum

open Set Similarity
open S03.Prop01 (deltaZero two_lt_deltaZero)
open TerminalMass

/-- The normalized minimum law and the provisional error bounds give the
full time-rate interval, a strictly positive tension ratio, and the
linear lower height in the exterior. -/
theorem global_minimum_and_tension_on_prefix {X : Type*} {neck : Set X}
    {T b : ℝ} {m p q : ℝ → ℝ} {centre : ℝ → X} {H Ht e : ℝ → X → ℝ}
    (hT : 0 < T) (hb : 0 < b) (hStage : tauMin deltaZero m 0 ≤ b / 4)
    (hm₀ : m 0 ≤ b) (hm : ∀ t ∈ Icc 0 T, 0 < m t)
    (hmc : ContinuousOn m (Icc 0 T)) (hMin : ∀ t ∈ Icc 0 T,
      H t (centre t) = m t ∧ ∀ s ∈ neck, m t ≤ H t s)
    (hMd : ∀ t ∈ Ioo 0 T, HasDerivAt m ((1 - (qOfDelta deltaZero + p t)) / 6) t)
    (hp : ∀ t ∈ Icc 0 T, |p t| ≤ 3 / 200)
    (he : ∀ t ∈ Icc 0 T, ∀ s, |e t s| ≤ 3 / 200)
    (hTension : ∀ t ∈ Icc 0 T, q t / m t = qOfDelta deltaZero + p t + e t (centre t))
    (hInitial : ∀ s ∉ neck, b ≤ H 0 s)
    (hHc : ∀ s ∉ neck, ContinuousOn (fun t => H t s) (Icc 0 T))
    (hHd : ∀ s ∉ neck, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => H t s) (Ht t s) (Icc 0 T) t)
    (hLaw : ∀ t ∈ Icc 0 T, ∀ s, Ht t s = (1 / 6 : ℝ) * (1 - q t / H t s + e t s)) :
    AntitoneOn m (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, 0.9647 ≤ normalizedSlope deltaZero p t ∧
        normalizedSlope deltaZero p t ≤ 1.0353 ∧ 1 ≤ q t / m t ∧ q t / m t < 3 / 2 ∧
        q t ≤ 0.10325 * tauMin deltaZero m t) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∉ neck, b + (5 / 48 : ℝ) * t ≤ H t s) ∧
      (∀ t ∈ Icc 0 T, (∀ s, m t ≤ H t s) ∧ H t (centre t) = m t ∧
        ∀ s, 0 < q t / H t s ∧ q t / H t s < 3 / 2) := by
  have hBounds (t : ℝ) (ht : t ∈ Icc 0 T) :
      0.9647 ≤ normalizedSlope deltaZero p t ∧ normalizedSlope deltaZero p t ≤ 1.0353 ∧
      1 ≤ q t / m t ∧ q t / m t < 3 / 2 ∧ q t ≤ 0.10325 * tauMin deltaZero m t :=
    BootstrapScalarBounds.scalar_tension_and_rate (hm t ht) rfl (hp t ht) (he t ht (centre t)) (hTension t ht)
  have hTau : AntitoneOn (tauMin deltaZero m) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -(normalizedSlope deltaZero p t))
      (convex_Icc _ _) (hmc.div_const _)
    · rw [interior_Icc]
      intro t ht
      exact (hasDerivAt_tauMin_of_minimumLaw two_lt_deltaZero (hMd t ht)).hasDerivWithinAt
    · intro t ht
      exact neg_nonpos.mpr ((by norm_num : (0 : ℝ) ≤ 0.9647).trans (hBounds t (interior_subset ht)).1)
  have hAnti : AntitoneOn m (Icc 0 T) := by
    intro x hx y hy hxy
    exact (div_le_div_iff_of_pos_right (chiMin_pos two_lt_deltaZero)).mp (hTau hx hy hxy)
  have hZero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hExterior (t : ℝ) (ht : t ∈ Icc 0 T) (s : X) (hs : s ∉ neck) :
      b + (5 / 48 : ℝ) * t ≤ H t s := by
    apply BootstrapExteriorGrowth.exterior_height_growth hT hb (hInitial s hs) (hHc s hs) (hHd s hs)
      (τm := tauMin deltaZero m) (q := q) (e := fun r => e r s) _ (fun r hr => hLaw r hr s) t ht
    intro r hr
    exact ⟨(hTau hZero hr hr.1).trans hStage, (hBounds r hr).2.2.2.2, he r hr s⟩
  refine ⟨hAnti, hBounds, hExterior, ?_⟩
  intro t ht
  have hGlobal (s : X) : m t ≤ H t s := by
    by_cases hs : s ∈ neck
    · exact (hMin t ht).2 s hs
    · have hM := (hAnti hZero ht ht.1).trans hm₀
      exact hM.trans ((le_add_of_nonneg_right (mul_nonneg (by norm_num) ht.1)).trans (hExterior t ht s hs))
  refine ⟨hGlobal, (hMin t ht).1, ?_⟩
  intro s
  have hq : 0 < q t := by
    have hMq : m t ≤ q t := by
      simpa only [one_mul] using (le_div_iff₀ (hm t ht)).mp (hBounds t ht).2.2.1
    exact (hm t ht).trans_le hMq
  have hH : 0 < H t s := (hm t ht).trans_le (hGlobal s)
  exact ⟨div_pos hq hH, (div_le_div_of_nonneg_left hq.le (hm t ht) (hGlobal s)).trans_lt
    (hBounds t ht).2.2.2.1⟩

/-- The lower slope bound gives the short physical-time allowance used in
the envelope estimate. -/
theorem time_le_initial_tau_mul {T : ℝ} {m p : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ t ∈ Icc 0 T, 0 < m t) (hmc : ContinuousOn m (Icc 0 T))
    (hMd : ∀ t ∈ Ioo 0 T, HasDerivAt m ((1 - (qOfDelta deltaZero + p t)) / 6) t)
    (hSlope : ∀ t ∈ Icc 0 T, 0.9647 ≤ normalizedSlope deltaZero p t ∧
      normalizedSlope deltaZero p t ≤ 1.0353) :
    T ≤ (26 / 25 : ℝ) * tauMin deltaZero m 0 := by
  have hLife : (T : WithTop ℝ) ≤ ((tauMin deltaZero m 0 / 0.9647 : ℝ) : WithTop ℝ) := by
    apply normalized_lifetime_le two_lt_deltaZero (by exact_mod_cast hT)
    · intro t ht hEnd
      exact hm t ⟨ht, (WithTop.coe_lt_coe.mp hEnd).le⟩
    · exact hmc.mono fun _ ht => ⟨ht.1, (WithTop.coe_lt_coe.mp ht.2).le⟩
    · intro t ht hEnd
      exact hMd t ⟨ht, WithTop.coe_lt_coe.mp hEnd⟩
    · intro t ht hEnd
      exact hSlope t ⟨ht.le, (WithTop.coe_lt_coe.mp hEnd).le⟩
  refine (WithTop.coe_le_coe.mp hLife).trans ((div_le_iff₀ (by norm_num : (0 : ℝ) < 0.9647)).mpr ?_)
  have hτ : 0 ≤ tauMin deltaZero m 0 :=
    div_nonneg (hm 0 ⟨le_rfl, hT.le⟩).le (chiMin_pos two_lt_deltaZero).le
  linarith only [hτ]

end DropFormation.Manuscript.S08.BootstrapGlobalMinimum
