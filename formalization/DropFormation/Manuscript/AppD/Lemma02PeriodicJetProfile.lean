import DropFormation.Manuscript.AppD.Lemma02FrameCutoff
import DropFormation.Definitions.LineHolder
import DropFormation.Manuscript.AppF.FrameJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The periodic fourth jet belongs to the frozen multiplier domain
-/

namespace DropFormation.Manuscript.AppD.Lemma02PeriodicJetProfile

open Set
open scoped BigOperators ContDiff
open AppF.Lemma03 (radiusFrame)
open Lemma02FrameCutoff

private theorem periodic_iteratedDeriv {L : ℝ} {f : ℝ → ℝ}
    (hf : Function.Periodic f L) (j : ℕ) : Function.Periodic (iteratedDeriv j f) L := by
  intro x
  have hShift := iteratedDeriv_comp_add_const j f L
  rw [show (fun z => f (z + L)) = f from funext hf] at hShift
  exact (congrFun hShift x).symm

/-- At each fixed positive time, smooth periodic profiles and all their
jets have finite norm in the line Hölder space. -/
theorem exists_periodic_lineHolderProfile {f : ℝ → ℝ} {L α : ℝ}
    (hL : L ≠ 0) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hf : ContDiff ℝ ∞ f)
    (hPer : Function.Periodic f L) : ∃ F : LineHolderProfile 2 α, F.onReal = f := by
  have hBound (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x, |iteratedDeriv j f x| ≤ C := by
    have hCont := hf.continuous_iteratedDeriv j (by simp)
    obtain ⟨C, hC⟩ := ((periodic_iteratedDeriv hPer j).isBounded_of_continuous hL hCont).exists_norm_le
    have hp (x : ℝ) : |iteratedDeriv j f x| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC _ (mem_range_self x)
    exact ⟨C, (abs_nonneg _).trans (hp 0), hp⟩
  choose C hC hBC using hBound
  let B := ∑ j ∈ Finset.range 4, C j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hC j
  have hJets (j : ℕ) (hj : j ≤ 3) (x : ℝ) : |iteratedDeriv j f x| ≤ B :=
    (hBC j x).trans (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)))
  have h := holderBounds_of_three_jets hα₀ hα₁ hB (hf.of_le (by simp)) hJets
  exact ⟨LineHolderProfile.ofBounds h.regularity (by positivity) h.sup_bound h.increment_bound, rfl⟩

/-- The specific fourth jet `h³ h⁽⁴⁾` in the fixed-radius Eulerian frame
is an actual bounded `C^{2+α}` input to the cylinder multiplier. -/
theorem exists_frameFourthJet_lineHolderProfile {h : ℝ → ℝ} {L Z ρ α : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hh : ContDiff ℝ ∞ h) (hPer : Function.Periodic h L) :
    let b := radiusFrame h Z ρ
    ∃ F : LineHolderProfile 2 α, F.onReal = fun x => b x ^ (3 : ℕ) * iteratedDeriv 4 b x := by
  intro b
  have hb : ContDiff ℝ ∞ b :=
    (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ
  have hBP : Function.Periodic b (L / ρ) := by
    intro x
    change h (Z + ρ * (x + L / ρ)) / ρ = h (Z + ρ * x) / ρ
    rw [show Z + ρ * (x + L / ρ) = (Z + ρ * x) + L by field_simp [hρ.ne']; ring, hPer]
  have hb₄ : ContDiff ℝ ∞ (iteratedDeriv 4 b) := by
    rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv 4 hb
  have hBP3 : Function.Periodic (fun x => b x ^ (3 : ℕ)) (L / ρ) := fun x => by
    dsimp only
    rw [hBP x]
  exact exists_periodic_lineHolderProfile (div_ne_zero hL.ne' hρ.ne') hα₀ hα₁
    ((hb.pow 3).mul hb₄) (hBP3.mul (periodic_iteratedDeriv hBP 4))

end DropFormation.Manuscript.AppD.Lemma02PeriodicJetProfile
