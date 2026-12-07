import DropFormation.Definitions.LittleHolderComplete
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recovering a graph derivative from point evaluations in Proposition 7.1

Scalar fundamental theorems of calculus identify the profile increment with
the integral of its proposed derivative. The vector fundamental theorem then
gives the derivative in the little Hölder norm, including at the endpoints.
-/

namespace DropFormation.Manuscript.S07.Prop01GraphDerivativeFromEvaluation

open MeasureTheory Set
open scoped Topology

private noncomputable def periodicEval (L : ℝ) (k : ℕ) (α z : ℝ) :
    LittleHolder L k α →L[ℝ] ℝ where
  toFun v := liftCircle L v z
  map_add' f g := littleHolder_add_apply f g (z : AddCircle L)
  map_smul' c f := littleHolder_smul_apply c f (z : AddCircle L)
  cont := (lipschitzWith_holderProfile_eval (k := k) (α := α) (z : AddCircle L)).continuous.comp
    continuous_subtype_val

/-- Pointwise derivatives on the open interval, supplied by a continuous
little Hölder path, determine the profile increment in that space. -/
theorem eq_add_intervalIntegral_of_liftCircle_hasDerivAt {L α a b t : ℝ} {k : ℕ}
    {v d : ℝ → LittleHolder L k α} (hv : ContinuousOn v (Icc a b))
    (hd : ContinuousOn d (Icc a b))
    (hder : ∀ z : ℝ, ∀ s ∈ Ioo a b,
      HasDerivAt (fun r ↦ liftCircle L (v r) z) (liftCircle L (d s) z) s)
    (ht : t ∈ Icc a b) : v t = v a + ∫ s in a..t, d s := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hdInt : IntervalIntegrable d volume a t :=
    (hd.mono (uIcc_subset_Icc ha ht)).intervalIntegrable
  have hvSub : ContinuousOn v (Icc a t) := hv.mono (Icc_subset_Icc le_rfl ht.2)
  apply Subtype.ext
  apply Subtype.ext
  funext z
  refine Quotient.inductionOn z ?_
  intro x
  let e := periodicEval L k α x
  have hde : ContinuousOn (fun r ↦ e (d r)) (uIcc a t) :=
    e.continuous.comp_continuousOn (hd.mono (uIcc_subset_Icc ha ht))
  have hscalar : (∫ r in a..t, e (d r)) = e (v t) - e (v a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (e.continuous.comp_continuousOn hvSub)
      (fun r hr ↦ hder x r ⟨hr.1, hr.2.trans_le ht.2⟩) hde.intervalIntegrable
  change e (v t) = e (v a + ∫ s in a..t, d s)
  rw [map_add, ← e.intervalIntegral_comp_comm hdInt, hscalar]
  abel

/-- A continuous little Hölder path supplying the scalar derivatives is
the time derivative in the little Hölder norm on the closed interval. -/
theorem hasDerivWithinAt_of_liftCircle_hasDerivAt {L α a b t : ℝ} {k : ℕ}
    {v d : ℝ → LittleHolder L k α} (hv : ContinuousOn v (Icc a b))
    (hd : ContinuousOn d (Icc a b))
    (hder : ∀ z : ℝ, ∀ s ∈ Ioo a b,
      HasDerivAt (fun r ↦ liftCircle L (v r) z) (liftCircle L (d s) z) s)
    (ht : t ∈ Icc a b) : HasDerivWithinAt v (d t) (Icc a b) t := by
  let : Fact (t ∈ Icc a b) := ⟨ht⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hdInt : IntervalIntegrable d volume a t :=
    (hd.mono (uIcc_subset_Icc ha ht)).intervalIntegrable
  have hprimitive : HasDerivWithinAt (fun u ↦ ∫ s in a..u, d s) (d t) (Icc a b) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hdInt
      (hd.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hd t ht)
  exact (hprimitive.const_add (v a)).congr_of_mem
    (fun _ hu ↦ eq_add_intervalIntegral_of_liftCircle_hasDerivAt hv hd hder hu) ht

end DropFormation.Manuscript.S07.Prop01GraphDerivativeFromEvaluation
