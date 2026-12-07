import DropFormation.Definitions.Stokes
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FinCases

/-!
# Graph coordinates in the normal recovery step of Lemma A.5

The flattening adds the graph height to the last Cartesian coordinate. The
inverse differential gives the two tangential operators and fixes the
normal-coordinate derivative.
-/

open scoped ContDiff InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma05NormalShear

/-- The Cartesian vector in the given coordinate direction. -/
noncomputable def axis (i : Fin 3) : Cartesian := EuclideanSpace.single i 1

/-- Projection onto the base of the graph. -/
noncomputable def horizontal : Cartesian →L[ℝ] Transverse :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin 2 => EuclideanSpace.proj i.castSucc)

@[simp] theorem horizontal_apply (x : Cartesian) (i : Fin 2) : horizontal x i = x i.castSucc := rfl

@[simp] theorem horizontal_axis_two : horizontal (axis 2) = 0 := by
  ext i
  fin_cases i <;> simp [axis]

/-- The map from the flat coordinates to the physical graph coordinates. -/
noncomputable def shear (a : Transverse → ℝ) (x : Cartesian) : Cartesian :=
  x + a (horizontal x) • axis 2

/-- Flattening at the graph with height `a`. -/
noncomputable def unshear (a : Transverse → ℝ) (x : Cartesian) : Cartesian :=
  x - a (horizontal x) • axis 2

@[simp] theorem horizontal_shear (a : Transverse → ℝ) (x : Cartesian) :
    horizontal (shear a x) = horizontal x := by simp [shear]

@[simp] theorem horizontal_unshear (a : Transverse → ℝ) (x : Cartesian) :
    horizontal (unshear a x) = horizontal x := by simp [unshear]

@[simp] theorem unshear_shear (a : Transverse → ℝ) (x : Cartesian) :
    unshear a (shear a x) = x := by simp [unshear, shear]

@[simp] theorem shear_unshear (a : Transverse → ℝ) (x : Cartesian) :
    shear a (unshear a x) = x := by simp [shear, unshear]

/-- The row of the graph differential in Cartesian coordinates. -/
noncomputable def slope (a : Transverse → ℝ) (i : Fin 3) (x : Cartesian) : ℝ :=
  fderiv ℝ a (horizontal x) (horizontal (axis i))

@[simp] theorem slope_two (a : Transverse → ℝ) (x : Cartesian) : slope a 2 x = 0 := by
  simp [slope]

@[simp] theorem slope_shear (a : Transverse → ℝ) (i : Fin 3) (x : Cartesian) :
    slope a i (shear a x) = slope a i x := by simp [slope]

theorem slope_vertical_line (a : Transverse → ℝ) (i : Fin 3) (x : Cartesian) (t : ℝ) :
    slope a i (x + t • axis 2) = slope a i x := by simp [slope]

/-- The unnormalized graph normal `(-∇a,1)` in the flat coordinates. -/
noncomputable def normal (a : Transverse → ℝ) (x : Cartesian) : Cartesian :=
  axis 2 - slope a 0 x • axis 0 - slope a 1 x • axis 1

theorem normal_coordinates (a : Transverse → ℝ) (x : Cartesian) :
    normal a x 0 = -slope a 0 x ∧ normal a x 1 = -slope a 1 x ∧ normal a x 2 = 1 := by
  simp [normal, axis, PiLp.sub_apply, PiLp.smul_apply]

theorem normal_ne_zero (a : Transverse → ℝ) (x : Cartesian) : normal a x ≠ 0 := by
  intro hz
  have h := (normal_coordinates a x).2.2
  rw [hz, PiLp.zero_apply] at h
  exact zero_ne_one h

theorem normal_norm_sq (a : Transverse → ℝ) (x : Cartesian) :
    ‖normal a x‖ ^ 2 = 1 + slope a 0 x ^ 2 + slope a 1 x ^ 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := normal_coordinates a x
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h₀, h₁, h₂]
  ring

theorem inner_normal (a : Transverse → ℝ) (x v : Cartesian) :
    ⟪normal a x, v⟫_ℝ = v 2 - slope a 0 x * v 0 - slope a 1 x * v 1 := by
  simp only [normal, inner_sub_left, real_inner_smul_left, axis,
    ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]

theorem differentiableAt_shear {a : Transverse → ℝ} {x : Cartesian}
    (ha : DifferentiableAt ℝ a (horizontal x)) : DifferentiableAt ℝ (shear a) x := by
  exact differentiableAt_id.add ((ha.comp x horizontal.differentiableAt).smul_const _)

theorem hasFDerivAt_unshear {a : Transverse → ℝ} {x : Cartesian}
    (ha : DifferentiableAt ℝ a (horizontal x)) :
    HasFDerivAt (unshear a)
      (ContinuousLinearMap.id ℝ Cartesian -
        ((fderiv ℝ a (horizontal x)).comp horizontal).smulRight (axis 2)) x := by
  exact (hasFDerivAt_id x).sub ((ha.hasFDerivAt.comp x horizontal.hasFDerivAt).smul_const _)

theorem fderiv_unshear_axis {a : Transverse → ℝ} {x : Cartesian}
    (ha : DifferentiableAt ℝ a (horizontal x)) (i : Fin 3) :
    fderiv ℝ (unshear a) x (axis i) = axis i - slope a i x • axis 2 := by
  rw [(hasFDerivAt_unshear ha).fderiv]
  rfl

theorem contDiff_shear {n : ℕ∞ω} {a : Transverse → ℝ} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (shear a) :=
  contDiff_id.add ((ha.comp horizontal.contDiff).smul contDiff_const)

theorem contDiff_unshear {n : ℕ∞ω} {a : Transverse → ℝ} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (unshear a) :=
  contDiff_id.sub ((ha.comp horizontal.contDiff).smul contDiff_const)

section Pullback

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A coordinate partial derivative of a scalar or vector field. -/
noncomputable def coordinateDerivative (i : Fin 3) (f : Cartesian → F) (x : Cartesian) : F :=
  fderiv ℝ f x (axis i)

theorem contDiffAt_partial {n : ℕ∞ω} {i : Fin 3} {f : Cartesian → F} {x : Cartesian}
    (h : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (coordinateDerivative i f) x :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem pullback_comp_unshear (a : Transverse → ℝ) (f : Cartesian → F) :
    (f ∘ shear a) ∘ unshear a = f := by
  funext x
  simp [Function.comp_def]

/-- The physical partials pull back to `∂ᵢ - aᵢ ∂₃` with `a₃ = 0`. -/
theorem partial_shear {a : Transverse → ℝ} {f : Cartesian → F} {x : Cartesian}
    (ha : DifferentiableAt ℝ a (horizontal x))
    (hf : DifferentiableAt ℝ f (shear a x)) (i : Fin 3) :
    coordinateDerivative i f (shear a x) = coordinateDerivative i (f ∘ shear a) x -
      slope a i x • coordinateDerivative 2 (f ∘ shear a) x := by
  have hp := hf.comp x (differentiableAt_shear ha)
  have hu : DifferentiableAt ℝ a (horizontal (shear a x)) := by simpa using ha
  have hpu : DifferentiableAt ℝ (f ∘ shear a) (unshear a (shear a x)) := by simpa only [unshear_shear] using hp
  have hChain := fderiv_comp (shear a x) hpu (hasFDerivAt_unshear hu).differentiableAt
  rw [pullback_comp_unshear, unshear_shear] at hChain
  unfold coordinateDerivative
  rw [hChain, ContinuousLinearMap.comp_apply, fderiv_unshear_axis hu i, slope_shear, map_sub, map_smul]

end Pullback

/-- Divergence in the flattened coordinates, with the normal term isolated. -/
theorem divergence_shear {a : Transverse → ℝ} {u : Cartesian → Cartesian} {x : Cartesian}
    (ha : DifferentiableAt ℝ a (horizontal x)) (hu : DifferentiableAt ℝ u (shear a x)) :
    divergenceOf (fderiv ℝ u (shear a x)) =
      coordinateDerivative 0 (u ∘ shear a) x 0 + coordinateDerivative 1 (u ∘ shear a) x 1 +
        ⟪normal a x, coordinateDerivative 2 (u ∘ shear a) x⟫_ℝ := by
  rw [divergenceOf, Fin.sum_univ_three, inner_normal]
  change coordinateDerivative 0 u (shear a x) 0 + coordinateDerivative 1 u (shear a x) 1 + coordinateDerivative 2 u (shear a x) 2 = _
  rw [partial_shear ha hu 0, partial_shear ha hu 1, partial_shear ha hu 2, slope_two, zero_smul, sub_zero]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The pressure gradient has normal component `N ∂₃P` plus the flat horizontal gradient. -/
theorem gradient_shear {a : Transverse → ℝ} {p : Cartesian → ℝ} {x : Cartesian}
    (ha : DifferentiableAt ℝ a (horizontal x)) (hp : DifferentiableAt ℝ p (shear a x)) :
    gradient p (shear a x) =
      coordinateDerivative 0 (p ∘ shear a) x • axis 0 + coordinateDerivative 1 (p ∘ shear a) x • axis 1 +
        coordinateDerivative 2 (p ∘ shear a) x • normal a x := by
  have hComponent (i : Fin 3) : gradient p (shear a x) i = coordinateDerivative i p (shear a x) := by
    calc
      _ = ⟪gradient p (shear a x), EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ :=
        (EuclideanSpace.inner_basisFun_real (Fin 3) (gradient p (shear a x)) i).symm
      _ = _ := by simp only [coordinateDerivative, axis, EuclideanSpace.basisFun_apply, inner_gradient_left]
  obtain ⟨h₀, h₁, h₂⟩ := normal_coordinates a x
  ext i
  rw [hComponent, partial_shear ha hp i]
  fin_cases i <;>
    simp [axis, PiLp.add_apply, PiLp.smul_apply, h₀, h₁, h₂, mul_comm, sub_eq_add_neg]

end DropFormation.Manuscript.AppA.Lemma05NormalShear
