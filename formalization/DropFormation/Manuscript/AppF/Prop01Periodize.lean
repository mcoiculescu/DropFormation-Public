import DropFormation.Definitions.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Periodization of the model on the unit label circle

In Proposition F.1 the model is constant for absolute coordinates at
least one quarter. Its values on the centered fundamental interval
define a function on the circle. The same formula holds across both
ends of that interval, giving smoothness of the periodic lift.
-/

namespace DropFormation.Manuscript.AppF

open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

private instance unitPeriodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev centeredRep (z : AddCircle (1 : ℝ)) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ)) z : ℝ)

private theorem abs_centeredRep_le (z : AddCircle (1 : ℝ)) :
    |centeredRep z| ≤ 1 / 2 := by
  have hz := (AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ)) z).property
  exact abs_le.mpr ⟨hz.1, by linarith [hz.2]⟩

private theorem coe_centeredRep (z : AddCircle (1 : ℝ)) :
    (centeredRep z : AddCircle (1 : ℝ)) = z :=
  AddCircle.coe_equivIco

/-- The period-one function determined on the centered fundamental interval. -/
def periodizeModel (G : ℝ → ℝ) : AddCircle (1 : ℝ) → ℝ :=
  AddCircle.liftIco (1 : ℝ) (-(1 / 2 : ℝ)) G

theorem periodizeModel_exists_rep (G : ℝ → ℝ) (z : AddCircle (1 : ℝ)) :
    ∃ x : ℝ, |x| ≤ 1 / 2 ∧ (x : AddCircle (1 : ℝ)) = z ∧ periodizeModel G z = G x :=
  ⟨centeredRep z, abs_centeredRep_le z, coe_centeredRep z, rfl⟩

private theorem periodizeModel_lift_eq_Ico {G : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :
    liftCircle 1 (periodizeModel G) x = G x :=
  AddCircle.liftIco_coe_apply hx

/-- Agreement across the endpoints follows from the constant exterior. -/
theorem periodizeModel_lift_eq {G : ℝ → ℝ} {c x : ℝ}
    (hflat : ∀ y : ℝ, (1 / 4 : ℝ) ≤ |y| → G y = c) (hx : |x| ≤ 3 / 4) :
    liftCircle 1 (periodizeModel G) x = G x := by
  have hspan := abs_le.mp hx
  by_cases hleft : x < -(1 / 2 : ℝ)
  · have hshift : x + 1 ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
      ⟨by linarith [hspan.1], by linarith⟩
    calc
      liftCircle 1 (periodizeModel G) x = liftCircle 1 (periodizeModel G) (x + 1) :=
        (liftCircle_periodic (periodizeModel G) x).symm
      _ = G (x + 1) := periodizeModel_lift_eq_Ico hshift
      _ = G x := by
        rw [hflat (x + 1) ((show (1 / 4 : ℝ) ≤ x + 1 by linarith [hspan.1]).trans
          (le_abs_self _)), hflat x ((show (1 / 4 : ℝ) ≤ -x by linarith).trans (neg_le_abs _))]
  · by_cases hright : (1 / 2 : ℝ) ≤ x
    · have hshift : x - 1 ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
        ⟨by linarith, by linarith [hspan.2]⟩
      calc
        liftCircle 1 (periodizeModel G) x = liftCircle 1 (periodizeModel G) (x - 1) := by
          simpa only [sub_add_cancel] using liftCircle_periodic (periodizeModel G) (x - 1)
        _ = G (x - 1) := periodizeModel_lift_eq_Ico hshift
        _ = G x := by
          rw [hflat (x - 1) ((show (1 / 4 : ℝ) ≤ -(x - 1) by linarith [hspan.2]).trans
            (neg_le_abs _)), hflat x ((show (1 / 4 : ℝ) ≤ x by linarith).trans (le_abs_self _))]
    · exact periodizeModel_lift_eq_Ico ⟨le_of_not_gt hleft, by linarith⟩

/-- A flat exterior makes the periodic lift as smooth as the real profile. -/
theorem contDiff_lift_periodizeModel {n : ℕ∞ω} {G : ℝ → ℝ} {c : ℝ}
    (hG : ContDiff ℝ n G) (hflat : ∀ y : ℝ, (1 / 4 : ℝ) ≤ |y| → G y = c) :
    ContDiff ℝ n (liftCircle 1 (periodizeModel G)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let y := centeredRep (x : AddCircle (1 : ℝ))
  let translate : ℝ → ℝ := fun t => t + (y - x)
  have htranslate : ContDiff ℝ n translate := contDiff_id.add contDiff_const
  apply (hG.comp htranslate).contDiffAt.congr_of_eventuallyEq
  have hnear : {t : ℝ | |translate t| < 3 / 4} ∈ 𝓝 x := by
    apply (isOpen_lt htranslate.continuous.abs continuous_const).mem_nhds
    change |x + (y - x)| < 3 / 4
    rw [show x + (y - x) = y by ring]
    exact (abs_centeredRep_le _).trans_lt (by norm_num)
  filter_upwards [hnear] with t ht
  have hsame : (translate t : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
    dsimp only [translate]
    rw [AddCircle.coe_add, AddCircle.coe_sub, coe_centeredRep, sub_self, add_zero]
  calc
    liftCircle 1 (periodizeModel G) t = liftCircle 1 (periodizeModel G) (translate t) :=
      congrArg (periodizeModel G) hsame.symm
    _ = G (translate t) := periodizeModel_lift_eq hflat (le_of_lt ht)

/-- A symmetric real profile gives an even periodic lift. -/
theorem even_lift_periodizeModel {G : ℝ → ℝ} {c : ℝ}
    (hEven : Function.Even G) (hflat : ∀ y : ℝ, (1 / 4 : ℝ) ≤ |y| → G y = c) :
    Function.Even (liftCircle 1 (periodizeModel G)) := by
  intro x
  let y := centeredRep (x : AddCircle (1 : ℝ))
  have hy : |y| ≤ 3 / 4 := (abs_centeredRep_le _).trans (by norm_num)
  have hcoe : (y : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := coe_centeredRep _
  have hncoe : ((-y : ℝ) : AddCircle (1 : ℝ)) = ((-x : ℝ) : AddCircle (1 : ℝ)) := by
    simpa only [AddCircle.coe_neg] using congrArg Neg.neg hcoe
  calc
    liftCircle 1 (periodizeModel G) (-x) = liftCircle 1 (periodizeModel G) (-y) :=
      congrArg (periodizeModel G) hncoe.symm
    _ = G (-y) := periodizeModel_lift_eq hflat (by simpa only [abs_neg] using hy)
    _ = G y := hEven y
    _ = liftCircle 1 (periodizeModel G) y := (periodizeModel_lift_eq hflat hy).symm
    _ = liftCircle 1 (periodizeModel G) x := congrArg (periodizeModel G) hcoe

/-- The model as a continuous map on the unit circle. -/
def continuousPeriodizeModel (G : ℝ → ℝ) (hG : Continuous G) {c : ℝ}
    (hflat : ∀ y : ℝ, (1 / 4 : ℝ) ≤ |y| → G y = c) : C(AddCircle (1 : ℝ), ℝ) := by
  have hends : G (-(1 / 2 : ℝ)) = G (-(1 / 2 : ℝ) + 1) :=
    (hflat (-(1 / 2 : ℝ)) (by norm_num)).trans
      (hflat (-(1 / 2 : ℝ) + 1) (by norm_num)).symm
  exact ⟨periodizeModel G, AddCircle.liftIco_continuous hends hG.continuousOn⟩

@[simp] theorem continuousPeriodizeModel_apply (G : ℝ → ℝ) (hG : Continuous G) {c : ℝ}
    (hflat : ∀ y : ℝ, (1 / 4 : ℝ) ≤ |y| → G y = c) (z : AddCircle (1 : ℝ)) :
    continuousPeriodizeModel G hG hflat z = periodizeModel G z := rfl

/-- The circle's normalized Haar integral is the lift integral over one unit period. -/
theorem integral_liftCircle_one (a : ℝ) (f : AddCircle (1 : ℝ) → ℝ) :
    (∫ x in a..a + 1, liftCircle 1 f x) = ∫ x, f x ∂AddCircle.haarAddCircle := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  exact AddCircle.intervalIntegral_preimage (1 : ℝ) a f

/-- The integral in the model normalization uses the centered interval. -/
theorem integral_liftCircle_centered (f : AddCircle (1 : ℝ) → ℝ) :
    (∫ x in -(1 / 2 : ℝ)..(1 / 2 : ℝ), liftCircle 1 f x) =
      ∫ x, f x ∂AddCircle.haarAddCircle := by
  simpa only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
    integral_liftCircle_one (-(1 / 2 : ℝ)) f

end

end DropFormation.Manuscript.AppF
