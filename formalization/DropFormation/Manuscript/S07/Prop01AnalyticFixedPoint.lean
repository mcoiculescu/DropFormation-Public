import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Analytic dependence of the fixed point in Proposition 7.1

The equation on the path space has the form `v = Φ(p, v)`, with `p`
collecting the initial datum and the two real parameters. The analytic
inverse function theorem is applied to `(p, v) ↦ (p, v - Φ(p, v))`.
Its path derivative is invertible by the Neumann series.
-/

namespace DropFormation.Manuscript.S07.Prop01AnalyticFixedPoint

open Filter
open scoped Topology

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem invertible_derivative [CompleteSpace X] (D : P × X →L[ℝ] X)
    (hD : ‖D.comp (ContinuousLinearMap.inr ℝ P X)‖ < 1) :
    ∃ A : (P × X) ≃L[ℝ] (P × X),
      (A : P × X →L[ℝ] P × X) =
        (ContinuousLinearMap.fst ℝ P X).prod (ContinuousLinearMap.snd ℝ P X - D) := by
  let Dp := D.comp (ContinuousLinearMap.inl ℝ P X)
  let Dv := D.comp (ContinuousLinearMap.inr ℝ P X)
  let B : X ≃L[ℝ] X := ContinuousLinearEquiv.ofUnit (Units.oneSub Dv hD)
  let A := (ContinuousLinearMap.fst ℝ P X).prod (ContinuousLinearMap.snd ℝ P X - D)
  let C := (ContinuousLinearMap.fst ℝ P X).prod
    ((B.symm : X →L[ℝ] X).comp
      (ContinuousLinearMap.snd ℝ P X + Dp.comp (ContinuousLinearMap.fst ℝ P X)))
  have hSplit (x : P × X) : D x = Dp x.1 + Dv x.2 := by
    change D x = D (x.1, 0) + D (0, x.2)
    rw [← map_add, show (x.1, (0 : X)) + ((0 : P), x.2) = x by simp]
  have hB (x : X) : B x = x - Dv x := rfl
  have hA (x : P × X) : A x = (x.1, B x.2 - Dp x.1) := by
    refine Prod.ext rfl ?_
    change x.2 - D x = B x.2 - Dp x.1
    rw [hSplit x, hB x.2]
    abel
  have hC (x : P × X) : C x = (x.1, B.symm (x.2 + Dp x.1)) := rfl
  refine ⟨ContinuousLinearEquiv.equivOfInverse A C ?_ ?_, rfl⟩
  · intro x
    rw [hA, hC]
    apply Prod.ext
    · rfl
    · simp
  · intro x
    rw [hC, hA]
    apply Prod.ext
    · rfl
    · simp

/-- At a fixed point of an analytic parameterized map, an operator-norm
bound strictly below one on the path derivative gives a locally analytic
fixed-point branch. Any nearby fixed point belongs to this branch. -/
theorem exists_analytic_fixedPoint_near [CompleteSpace P] [CompleteSpace X]
    {Φ : P × X → X} {p₀ : P} {v₀ : X}
    (hΦ : AnalyticAt ℝ Φ (p₀, v₀)) (hfixed : Φ (p₀, v₀) = v₀)
    (hBound : ‖(fderiv ℝ Φ (p₀, v₀)).comp (ContinuousLinearMap.inr ℝ P X)‖ < 1) :
    ∃ v : P → X, v p₀ = v₀ ∧ AnalyticAt ℝ v p₀ ∧
      (∀ᶠ p in 𝓝 p₀, Φ (p, v p) = v p) ∧
      ∀ᶠ x in 𝓝 (p₀, v₀), Φ x = x.2 → x.2 = v x.1 := by
  let H (x : P × X) : P × X := (x.1, x.2 - Φ x)
  let j := ContinuousLinearMap.inl ℝ P X
  have hCenter : H (p₀, v₀) = j p₀ := by
    change (p₀, v₀ - Φ (p₀, v₀)) = (p₀, 0)
    rw [hfixed, sub_self]
  have hH : AnalyticAt ℝ H (p₀, v₀) :=
    analyticAt_fst.prod (analyticAt_snd.sub hΦ)
  obtain ⟨A, hA⟩ := invertible_derivative (fderiv ℝ Φ (p₀, v₀)) hBound
  have hStrict : HasStrictFDerivAt H (A : P × X →L[ℝ] P × X) (p₀, v₀) := by
    rw [hA]
    exact (ContinuousLinearMap.fst ℝ P X).hasStrictFDerivAt.prodMk
      ((ContinuousLinearMap.snd ℝ P X).hasStrictFDerivAt.sub hΦ.hasStrictFDerivAt)
  let I := hStrict.localInverse H A (p₀, v₀)
  have hI : AnalyticAt ℝ I (H (p₀, v₀)) :=
    (hStrict.toOpenPartialHomeomorph H).analyticAt_symm'
      hStrict.mem_toOpenPartialHomeomorph_source hH hStrict.hasFDerivAt.fderiv
  let v (p : P) := (I (j p)).2
  have hStart : I (j p₀) = (p₀, v₀) := by
    rw [← hCenter]
    exact hStrict.localInverse_apply_image
  have hAnalytic : AnalyticAt ℝ v p₀ := by
    rw [hCenter] at hI
    exact analyticAt_snd.comp (hI.comp (j.analyticAt p₀))
  refine ⟨v, congrArg Prod.snd hStart, hAnalytic, ?_, ?_⟩
  · have hRight : ∀ᶠ y in 𝓝 (j p₀), H (I y) = y := by
      rw [← hCenter]
      exact hStrict.eventually_right_inverse
    filter_upwards [j.continuous.continuousAt.eventually hRight] with p hp
    have hpFirst : (I (j p)).1 = p := congrArg Prod.fst hp
    have hpSecond : (I (j p)).2 - Φ (I (j p)) = 0 := congrArg Prod.snd hp
    have hpGraph : (p, v p) = I (j p) := Prod.ext hpFirst.symm rfl
    exact (congrArg Φ hpGraph).trans (sub_eq_zero.mp hpSecond).symm
  · filter_upwards [hStrict.eventually_left_inverse] with x hx
    intro hfx
    have hxZero : H x = j x.1 := Prod.ext rfl (sub_eq_zero.mpr hfx.symm)
    have hxInv : I (H x) = x := hx
    rw [hxZero] at hxInv
    exact (congrArg Prod.snd hxInv).symm

end DropFormation.Manuscript.S07.Prop01AnalyticFixedPoint
