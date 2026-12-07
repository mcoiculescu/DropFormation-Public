import DropFormation.Manuscript.AppF.Prop01InitialLabelJets
import DropFormation.Manuscript.AppF.Prop01InitialPairModulus
import DropFormation.Manuscript.AppF.Prop01ModelJetsOpen
import DropFormation.Manuscript.S03.Prop01

/-!
# Initial jet bounds and pair modulus on Sobolev data

The strict jet set is open in the initial Sobolev space. Every datum in
that set obeys (boot:data-Da) in its own initial volume-label period.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open DropFormation.Manuscript.S03.Prop01 (deltaZero deltaZero_bounds two_lt_deltaZero)

private theorem positive_circle_profile {L s : ℝ} [Fact (0 < L)]
    {f : PeriodicSobolev L s} (hf : ∀ x : ℝ, 0 < liftCircle L f.continuousProfile x)
    (x : AddCircle L) : 0 < f.continuousProfile x := by
  induction x using Quotient.inductionOn with
  | _ x => exact hf x

/-- The constant for the initial pair modulus depends only on the jet
constant and the fixed profile exponent. -/
def selectedInitialPairConstant (B : ℝ) : ℝ :=
  initialPairModulusConstant deltaZero (deltaZero * B) B (3 * B ^ (2 : ℕ) + B)

theorem selectedInitialPairConstant_pos {B : ℝ} (hB : 0 ≤ B) :
    0 < selectedInitialPairConstant B := by
  have hδ : 0 ≤ deltaZero := by linarith only [two_lt_deltaZero]
  exact initialPairModulusConstant_pos (mul_nonneg hδ hB) hB (by positivity)

/-- The open Eulerian jet conditions imply the manuscript's initial pair
modulus on the actual volume-label circle of each datum. -/
theorem selected_initial_pair_modulus {L s B ε : ℝ} [Fact (0 < L)]
    (hs : 23 / 2 < s) (hB : 0 ≤ B) (hε : 0 < ε) (f : PeriodicSobolev L s)
    (hf : f ∈ strictInitialJetProfiles L s B ε (3 - deltaZero) (9 / 2)) :
    let h := liftCircle L f.continuousProfile
    let z := (initialLabelIso (Fact.out : 0 < L) f.continuousProfile
      (positive_circle_profile hf.1)).symm
    let H := initialLabelHeight h z
    let a₄ := initialLabelFourthJet h z
    let S := initialLabelPeriod f.continuousProfile
    ∀ x y : ℝ, |a₄ y - a₄ x| ≤ selectedInitialPairConstant B * ε ^ (9 / 2 : ℝ) *
      ((H x + H y) / 2) ^ (4 * (3 - deltaZero) - deltaZero / 2) *
        (dist (x : AddCircle S) (y : AddCircle S)) ^ (1 / 2 : ℝ) := by
  let h := liftCircle L f.continuousProfile
  let hL : 0 < L := Fact.out
  let hp := positive_circle_profile hf.1
  let z := (initialLabelIso hL f.continuousProfile hp).symm
  let H := initialLabelHeight h z
  have hδ : 0 < deltaZero := by linarith only [two_lt_deltaZero]
  have hω : 0 ≤ 3 - deltaZero := by linarith only [deltaZero_bounds.2]
  have hExponent : 0 < 5 * (3 - deltaZero) - 3 := by linarith only [deltaZero_bounds.2]
  have hSmooth : ContDiff ℝ 5 h := f.contDiff_continuousProfile_lift 5 (by linarith)
  have hJets (x : ℝ) (j : ℕ) (hj : 0 < j) (hj₅ : j ≤ 5) :
      |scaledEulerianJet h j x| ≤ B * (ε * (h x) ^ (3 - deltaZero)) ^ j := by
    have hJet := hf.2 j hj (hj₅.trans (by norm_num : 5 ≤ 11)) x
    rw [initialJetExponent, ite_eq_left hj₅, Real.rpow_natCast] at hJet
    have hMin : 0 ≤ min 1 (h x) := le_min zero_le_one (hf.1 x).le
    have hWeight := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hMin (min_le_right 1 (h x)) hω) hε.le
    exact hJet.le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hε.le (Real.rpow_nonneg hMin _)) hWeight _) hB)
  obtain ⟨hHDiff, haDiff, hHDeriv, haDeriv, haBound⟩ := initialLabelJetBounds_of_dataJets
    (z := z) hSmooth hf.1 hδ.le hε.le hB (hasDerivAt_initialLabelIso_symm hL _ hp) hJets
  exact initialPairModulus_periodic hδ hExponent (mul_nonneg hδ.le hB) hB (by positivity)
    hε (fun u => hf.1 (z u)) (heightPower_increment_le_of_deriv_bound hHDiff hHDeriv)
    haDiff haDeriv haBound (initialLabelHeight_periodic hL _ hp)
    (initialLabelFourthJet_periodic hL _ hp)

end DropFormation.Manuscript.AppF.Prop01Model
