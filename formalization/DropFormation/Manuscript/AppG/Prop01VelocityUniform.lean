import DropFormation.Manuscript.AppG.Prop01VelocityIntegral
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Uniform bounds on compact exterior label arcs

For each exterior label, take the representative of the singular label in
the following period. Its distance from both endpoints is bounded below
uniformly on a compact set avoiding the singular label.
-/

namespace DropFormation.Manuscript.AppG.Prop01VelocityUniform

open MeasureTheory Set

noncomputable section

private theorem norm_coe_le_abs (S x : ℝ) : ‖(x : AddCircle S)‖ ≤ |x| := by
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples S) (m := x))

private theorem norm_coe_ge_of_signedPeriod {S x B : ℝ} (hS : 0 < S)
    (hB : 0 ≤ B) (hlower : B ≤ |x|) (hupper : |x| ≤ S - B) :
    B ≤ ‖(x : AddCircle S)‖ := by
  by_cases hsmall : |x| ≤ S / 2
  · rwa [(AddCircle.norm_coe_eq_abs_iff S hS.ne').mpr (by rwa [abs_of_pos hS])]
  by_cases hx : 0 ≤ x
  · let y := x - S
    have hshift : (y : AddCircle S) = (x : AddCircle S) := by
      simpa only [y, sub_add_cancel] using (AddCircle.coe_add_period S (x - S)).symm
    have hy : y ≤ 0 := by dsimp only [y]; rw [abs_of_nonneg hx] at hupper; linarith
    have hBounds : B ≤ |y| ∧ |y| ≤ S / 2 := by
      simp only [abs_of_nonpos hy, y]
      rw [abs_of_nonneg hx] at hsmall hupper
      exact ⟨by linarith, by linarith [lt_of_not_ge hsmall]⟩
    rw [← hshift, (AddCircle.norm_coe_eq_abs_iff S hS.ne').mpr
      (by simpa only [abs_of_pos hS] using hBounds.2)]
    exact hBounds.1
  · have hx' : x ≤ 0 := le_of_lt (lt_of_not_ge hx)
    let y := x + S
    have hshift : (y : AddCircle S) = (x : AddCircle S) := AddCircle.coe_add_period S x
    have hy : 0 ≤ y := by dsimp only [y]; rw [abs_of_nonpos hx'] at hupper; linarith
    have hBounds : B ≤ |y| ∧ |y| ≤ S / 2 := by
      simp only [abs_of_nonneg hy, y]
      rw [abs_of_nonpos hx'] at hsmall hupper
      exact ⟨by linarith, by linarith [lt_of_not_ge hsmall]⟩
    rw [← hshift, (AddCircle.norm_coe_eq_abs_iff S hS.ne').mpr
      (by simpa only [abs_of_pos hS] using hBounds.2)]
    exact hBounds.1

/-- The velocity bound is uniform over all admissible time slices of a compact exterior arc. -/
theorem exists_uniform_exteriorVelocityBound {S C c p : ℝ} [Fact (0 < S)]
    (hC : 0 ≤ C) (hc : 0 < c) (hp : 2 < p) (sStar : AddCircle S)
    {K : Set ℝ} (hK : IsCompact K) (hAway : ∀ s ∈ K, (s : AddCircle S) ≠ sStar) :
    ∃ bound : ℝ, ∀ {v H Ht : ℝ → ℝ}, Continuous H → Continuous Ht → (∀ s, 0 < H s) →
      Function.Periodic v S → (∀ s, HasDerivAt v (-(2 * ((H s ^ 3)⁻¹ * Ht s))) s) →
      (∀ s₀, (∫ s in s₀..s₀ + S, v s) = 0) → (∀ s, |Ht s| ≤ C) →
      (∀ s : ℝ, c * dist (s : AddCircle S) sStar ^ (1 / p : ℝ) ≤ H s) →
      ∀ s₀ ∈ K, |v s₀| ≤ bound := by
  by_cases hEmpty : K.Nonempty
  · have hS : 0 < S := Fact.out
    have hCont : Continuous (fun s : ℝ => dist (s : AddCircle S) sStar) :=
      (AddCircle.continuous_mk' S).dist continuous_const
    obtain ⟨sMin, hsMin, hMin⟩ := hK.exists_isMinOn hEmpty hCont.continuousOn
    let ε := dist (sMin : AddCircle S) sStar
    have hε : 0 < ε := dist_pos.mpr (hAway sMin hsMin)
    let B := ε / 2
    let b := c * B ^ (1 / p : ℝ)
    have hB : 0 < B := by dsimp only [B]; positivity
    have hb : 0 < b := mul_pos hc (Real.rpow_pos_of_pos hB _)
    have hεS : ε ≤ S / 2 := by
      change dist (sMin : AddCircle S) sStar ≤ S / 2
      rw [dist_eq_norm]
      simpa only [abs_of_pos hS] using AddCircle.norm_le_half_period S hS.ne'
        (x := (sMin : AddCircle S) - sStar)
    refine ⟨(∫ x in Icc (-B) B, (2 / S * C * (c ^ 3)⁻¹) * |x| ^ (1 - 3 / p : ℝ)) +
      S * (2 * C * (b ^ 3)⁻¹), ?_⟩
    intro v H Ht hH hHt hPos hv hv' hMean hRate hLower s₀ hs₀
    let r : Ico s₀ (s₀ + S) := AddCircle.equivIco S s₀ sStar
    have hr : ((r : ℝ) : AddCircle S) = sStar := AddCircle.coe_equivIco
    have hdist : ε ≤ dist (s₀ : AddCircle S) sStar := hMin hs₀
    have hLeft : ε ≤ (r : ℝ) - s₀ := by
      calc
        _ ≤ dist ((r : ℝ) : AddCircle S) (s₀ : AddCircle S) := by rw [hr, dist_comm]; exact hdist
        _ = ‖(((r : ℝ) - s₀ : ℝ) : AddCircle S)‖ := by rw [dist_eq_norm, AddCircle.coe_sub]
        _ ≤ _ := by simpa only [abs_of_nonneg (sub_nonneg.mpr r.property.1)] using
          norm_coe_le_abs S ((r : ℝ) - s₀)
    have hRight : ε ≤ s₀ + S - (r : ℝ) := by
      calc
        _ ≤ dist ((s₀ + S : ℝ) : AddCircle S) ((r : ℝ) : AddCircle S) := by
          rwa [hr, AddCircle.coe_add_period]
        _ = ‖((s₀ + S - (r : ℝ) : ℝ) : AddCircle S)‖ := by rw [dist_eq_norm, AddCircle.coe_sub]
        _ ≤ _ := by simpa only [abs_of_nonneg (sub_nonneg.mpr r.property.2.le)] using
          norm_coe_le_abs S (s₀ + S - (r : ℝ))
    refine Prop01VelocityIntegral.abs_labelVelocity_le (sStar := (r : ℝ))
      hS hB (by dsimp only [B]; linarith)
      (by dsimp only [B]; linarith) hC hc hb hp hH hHt hPos hv hv' (hMean s₀)
      (fun s _ => hRate s) ?_ ?_
    · intro x hx
      have hAbs : |x| ≤ |S| / 2 := by
        rw [abs_of_pos hS]
        exact (abs_le.mpr hx).trans (by dsimp only [B]; linarith)
      have hEq : dist (((r : ℝ) + x : ℝ) : AddCircle S) sStar = |x| := by
        rw [dist_eq_norm, AddCircle.coe_add, hr, add_sub_cancel_left]
        exact (AddCircle.norm_coe_eq_abs_iff S hS.ne').mpr hAbs
      simpa only [hEq] using hLower ((r : ℝ) + x)
    · intro s hs hsNear
      have hl : B ≤ |s - (r : ℝ)| := le_of_lt (lt_of_not_ge fun h => hsNear (abs_le.mp h))
      have hu : |s - (r : ℝ)| ≤ S - B := by
        obtain ⟨h₁, h₂⟩ := hs
        refine abs_le.mpr ⟨?_, ?_⟩ <;> dsimp only [B] <;> linarith
      have hn := norm_coe_ge_of_signedPeriod hS hB.le hl hu
      have hg : B ≤ dist (s : AddCircle S) sStar := by
        rw [dist_eq_norm, ← hr, ← AddCircle.coe_sub]
        exact hn
      calc
        b ≤ c * dist (s : AddCircle S) sStar ^ (1 / p : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB.le hg (by positivity)) hc.le
        _ ≤ H s := hLower s
  · refine ⟨0, ?_⟩
    intro v H Ht _ _ _ _ _ _ _ _ s hs
    exact (hEmpty ⟨s, hs⟩).elim

end

end DropFormation.Manuscript.AppG.Prop01VelocityUniform
