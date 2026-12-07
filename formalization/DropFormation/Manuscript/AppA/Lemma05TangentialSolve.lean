import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

/-!
# Parameter dependence of the weak mixed solve

A norm-dependent family of bounded mixed equations has a smooth local
solution curve when the data and operator are smooth, and the operator at
the reference parameter is a continuous linear equivalence.
-/

namespace DropFormation.Manuscript.AppA.Lemma05TangentialSolve

open ContinuousLinearMap Filter Set
open scoped ContDiff Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

noncomputable def parameterSolve (A : ℝ → X →L[ℝ] Y) (b : ℝ → Y) (t : ℝ) : X :=
  (A t).inverse (b t)

theorem eventually_isInvertible_continuous_family {A : ℝ → X →L[ℝ] Y} {t₀ : ℝ}
    (hA : ContinuousAt A t₀) (h₀ : (A t₀).IsInvertible) :
    ∀ᶠ t in 𝓝 t₀, (A t).IsInvertible := by
  obtain ⟨e, he⟩ := h₀
  let B (t : ℝ) := (e.symm : Y →L[ℝ] X).comp (A t)
  have hB : ContinuousAt B t₀ := continuousAt_const.clm_comp hA
  have hB₀ : B t₀ = 1 := by
    change (e.symm : Y →L[ℝ] X).comp (A t₀) = 1
    rw [← he]
    ext v
    exact e.symm_apply_apply v
  have hNear : {f : X →L[ℝ] X | IsUnit f} ∈ 𝓝 (B t₀) :=
    Units.isOpen.mem_nhds (by simp [hB₀])
  have hUnit : ∀ᶠ t in 𝓝 t₀, IsUnit (B t) := hB hNear
  filter_upwards [hUnit] with t ht
  rcases ht with ⟨u, hu⟩
  have hInv : (B t).IsInvertible := ⟨ContinuousLinearEquiv.ofUnit u, hu⟩
  exact isInvertible_equiv_comp.mp hInv

theorem eventually_parameterSolve_spec {A : ℝ → X →L[ℝ] Y} {b : ℝ → Y} {t₀ : ℝ}
    (hA : ContinuousAt A t₀) (h₀ : (A t₀).IsInvertible) :
    ∀ᶠ t in 𝓝 t₀, A t (parameterSolve A b t) = b t := by
  filter_upwards [eventually_isInvertible_continuous_family hA h₀] with t ht
  exact ht.self_apply_inverse (b t)

theorem contDiffAt_parameterSolve {A : ℝ → X →L[ℝ] Y} {b : ℝ → Y} {t₀ : ℝ}
    {n : ℕ∞ω} (h₀ : (A t₀).IsInvertible)
    (hA : ContDiffAt ℝ n A t₀) (hb : ContDiffAt ℝ n b t₀) :
    ContDiffAt ℝ n (parameterSolve A b) t₀ :=
  ((h₀.contDiffAt_map_inverse (n := n)).comp t₀ hA).clm_apply hb

/-- Differentiate the weak mixed equation through the local solve. -/
theorem hasDerivAt_parameterSolve {A : ℝ → X →L[ℝ] Y} {b : ℝ → Y} {t₀ : ℝ}
    {A' : X →L[ℝ] Y} {b' : Y} (h₀ : (A t₀).IsInvertible)
    (hA : HasDerivAt A A' t₀) (hb : HasDerivAt b b' t₀) :
    HasDerivAt (parameterSolve A b)
      ((A t₀).inverse (b' - A' (parameterSolve A b t₀))) t₀ := by
  have hInv : DifferentiableAt ℝ (inverse : (X →L[ℝ] Y) → Y →L[ℝ] X) (A t₀) :=
    (h₀.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero
  have hSol : DifferentiableAt ℝ (parameterSolve A b) t₀ :=
    (hInv.comp t₀ hA.differentiableAt).clm_apply hb.differentiableAt
  have hLocal : (fun t => A t (parameterSolve A b t)) =ᶠ[𝓝 t₀] b :=
    eventually_parameterSolve_spec hA.continuousAt h₀
  have hEq : A' (parameterSolve A b t₀) + A t₀ (deriv (parameterSolve A b) t₀) = b' :=
    ((hA.clm_apply hSol.hasDerivAt).congr_of_eventuallyEq hLocal.symm).unique hb
  refine hSol.hasDerivAt.congr_deriv ?_
  apply h₀.injective
  rw [h₀.self_apply_inverse]
  calc
    A t₀ (deriv (parameterSolve A b) t₀) =
      A' (parameterSolve A b t₀) + A t₀ (deriv (parameterSolve A b) t₀) -
        A' (parameterSolve A b t₀) := by abel
    _ = _ := by rw [hEq]

end DropFormation.Manuscript.AppA.Lemma05TangentialSolve
