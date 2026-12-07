import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Local-shift jets in Appendix G

At a fixed Eulerian point, the local shift \(Z_a(z)=z+a\psi(z)\) is affine
in the shift parameter. Its iterated derivative acts on a spatial jet by
multiplication by the corresponding power of the cutoff. Continuous
linear evaluation gives the same formula for a function-valued curve.
-/

namespace DropFormation.Manuscript.AppG.ExteriorShiftJets

open Filter
open scoped ContDiff Topology

/-- The parameter jet of \(f\circ Z_a\) at zero and at a fixed spatial point. -/
theorem iteratedDeriv_local_shift (j : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ j f) (ψ : ℝ → ℝ) (z : ℝ) :
    iteratedDeriv j (fun a : ℝ => f (z + a * ψ z)) 0 = ψ z ^ j * iteratedDeriv j f z := by
  have hTranslate : ContDiff ℝ j (fun s : ℝ => f (z + s)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have hD := congrFun (iteratedDeriv_comp_const_mul hTranslate (ψ z)) (0 : ℝ)
  change iteratedDeriv j (fun a : ℝ => f (z + ψ z * a)) 0 =
    ψ z ^ j * iteratedDeriv j (fun s : ℝ => f (z + s)) (ψ z * 0) at hD
  have hCurve : (fun a : ℝ => f (z + a * ψ z)) = fun a : ℝ => f (z + ψ z * a) := by
    funext a
    rw [mul_comm a (ψ z)]
  rw [hCurve]
  simpa only [iteratedDeriv_comp_const_add, mul_zero, add_zero] using hD

/-- Continuous linear evaluation commutes with the parameter derivative. -/
theorem evaluate_iteratedDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (ev : E →L[ℝ] F) {curve : ℝ → E} {a : ℝ}
    (hc : ContDiffAt ℝ j curve a) :
    ev (iteratedDeriv j curve a) = iteratedDeriv j (fun t : ℝ => ev (curve t)) a := by
  change ev (iteratedDeriv j curve a) = iteratedDeriv j (ev ∘ curve) a
  simp only [iteratedDeriv_eq_iteratedFDeriv, ev.iteratedFDeriv_comp_left hc (i := j) le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-- If evaluating a curve gives the local shift near \(a=0\), its parameter
jet evaluates to the spatial derivative times the cutoff power. -/
theorem evaluate_iteratedDeriv_local_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (ev : E →L[ℝ] ℝ) {curve : ℝ → E} {f : ℝ → ℝ}
    (hc : ContDiffAt ℝ j curve 0) (hf : ContDiff ℝ j f) (ψ : ℝ → ℝ) (z : ℝ)
    (hEval : (fun a : ℝ => ev (curve a)) =ᶠ[𝓝 (0 : ℝ)] (fun a : ℝ => f (z + a * ψ z))) :
    ev (iteratedDeriv j curve 0) = ψ z ^ j * iteratedDeriv j f z := by
  calc
    ev (iteratedDeriv j curve 0) = iteratedDeriv j (fun a : ℝ => ev (curve a)) 0 :=
      evaluate_iteratedDeriv j ev hc
    _ = iteratedDeriv j (fun a : ℝ => f (z + a * ψ z)) 0 :=
      Filter.EventuallyEq.iteratedDeriv_eq j hEval
    _ = ψ z ^ j * iteratedDeriv j f z := iteratedDeriv_local_shift j hf ψ z

end DropFormation.Manuscript.AppG.ExteriorShiftJets
