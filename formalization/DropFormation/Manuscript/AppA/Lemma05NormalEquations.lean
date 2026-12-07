import DropFormation.Manuscript.AppA.Lemma05NormalShear
import DropFormation.Manuscript.AppA.Lemma05NormalSystem
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-!
# The differentiated divergence and momentum equations at a graph

The normal velocity derivative is isolated to order two, and the normal
pressure derivative to order one. All other terms involve lower normal orders.
-/

open scoped ContDiff InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma05NormalShear

private theorem hasDerivAt_verticalLine (x : Cartesian) :
    HasDerivAt (fun t : ℝ => x + t • axis 2) (axis 2) 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis 2)).const_add x

private theorem hasDerivAt_vertical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Cartesian → F} {x : Cartesian} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • axis 2)) (coordinateDerivative 2 f x) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_verticalLine x) (by simp)

private theorem differentiableAt_slope {a : Transverse → ℝ} (ha : ContDiff ℝ 2 a)
    (i : Fin 3) (x : Cartesian) : DifferentiableAt ℝ (slope a i) x :=
  (((ha.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by decide)).clm_apply
    (contDiff_const (c := horizontal (axis i)))).differentiable_one
    (horizontal x)).comp x horizontal.differentiableAt

private theorem partial_two_slope {a : Transverse → ℝ} (ha : ContDiff ℝ 2 a)
    (i : Fin 3) (x : Cartesian) : coordinateDerivative 2 (slope a i) x = 0 := by
  have hd := hasDerivAt_vertical (differentiableAt_slope ha i x)
  simp_rw [slope_vertical_line] at hd
  rw [hd.deriv.symm, deriv_const]

private theorem normal_vertical_line (a : Transverse → ℝ) (x : Cartesian) (t : ℝ) :
    normal a (x + t • axis 2) = normal a x := by simp only [normal, slope_vertical_line]

/-- The normal derivative of the physical divergence in the flat chart. -/
theorem divergence_normal_identity {a : Transverse → ℝ} {u : Cartesian → Cartesian}
    {d : Cartesian → ℝ} {x : Cartesian} (ha : ContDiff ℝ 2 a) (hu : ContDiff ℝ 2 u)
    (hd : DifferentiableAt ℝ d (shear a x))
    (hdiv : ∀ y, divergenceOf (fderiv ℝ u y) = d y) :
    ⟪normal a x, coordinateDerivative 2 (coordinateDerivative 2 (u ∘ shear a)) x⟫_ℝ =
      coordinateDerivative 2 (d ∘ shear a) x - coordinateDerivative 2 (coordinateDerivative 0 (u ∘ shear a)) x 0 -
        coordinateDerivative 2 (coordinateDerivative 1 (u ∘ shear a)) x 1 := by
  let U := u ∘ shear a
  have hU : ContDiff ℝ 2 U := hu.comp (contDiff_shear ha)
  have hDeriv (i : Fin 3) := hasDerivAt_vertical
    ((contDiffAt_partial (n := 1) (i := i) (x := x) hU.contDiffAt).differentiableAt (by simp))
  have h₀ := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 (hDeriv 0)
  have h₁ := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 (hDeriv 1)
  have h₂ := (innerSL ℝ (normal a x)).hasFDerivAt.comp_hasDerivAt 0 (hDeriv 2)
  have hForm (t : ℝ) :
      (d ∘ shear a) (x + t • axis 2) =
        coordinateDerivative 0 U (x + t • axis 2) 0 + coordinateDerivative 1 U (x + t • axis 2) 1 +
          ⟪normal a x, coordinateDerivative 2 U (x + t • axis 2)⟫_ℝ := by
    change d (shear a (x + t • axis 2)) = _
    rw [← hdiv, divergence_shear (ha.differentiable (by simp) _) (hu.differentiable (by simp) _),
      normal_vertical_line]
  have hRight := (h₀.add h₁).add h₂
  have hLeft := hasDerivAt_vertical (hd.comp x (differentiableAt_shear (ha.differentiable (by simp) _)))
  have hUnique := hLeft.unique (hRight.congr_of_eventuallyEq (Filter.Eventually.of_forall hForm))
  change coordinateDerivative 2 (d ∘ shear a) x = coordinateDerivative 2 (coordinateDerivative 0 U) x 0 +
    coordinateDerivative 2 (coordinateDerivative 1 U) x 1 + ⟪normal a x, coordinateDerivative 2 (coordinateDerivative 2 U) x⟫_ℝ at hUnique
  change ⟪normal a x, coordinateDerivative 2 (coordinateDerivative 2 U) x⟫_ℝ = _
  linarith

private theorem partial_partial_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Cartesian → F} {x : Cartesian} (hU : ContDiffAt ℝ 2 u x) (i j : Fin 3) :
    coordinateDerivative i (coordinateDerivative j u) x = coordinateDerivative j (coordinateDerivative i u) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hU.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by decide)).differentiableAt (by simp)
  have hEntry (k l : Fin 3) : coordinateDerivative k (coordinateDerivative l u) x =
      fderiv ℝ (fderiv ℝ u) x (axis k) (axis l) := by
    let P := ContinuousLinearMap.apply ℝ F (axis l)
    have h := P.hasFDerivAt.comp x hD.hasFDerivAt
    exact congrArg (fun A : Cartesian →L[ℝ] F => A (axis k)) h.fderiv
  rw [hEntry i j, hEntry j i]
  exact (hU.isSymmSndFDerivAt (by simp)).eq _ _

private theorem partial_sub_smul {u v : Cartesian → Cartesian} {b : Cartesian → ℝ}
    {x : Cartesian} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hb : DifferentiableAt ℝ b x) (i : Fin 3) :
    coordinateDerivative i (fun y => u y - b y • v y) x =
      coordinateDerivative i u x - (b x • coordinateDerivative i v x + coordinateDerivative i b x • v x) := by
  have h := (hu.hasFDerivAt.sub (hb.hasFDerivAt.smul hv.hasFDerivAt)).fderiv
  exact congrArg (fun A : Cartesian →L[ℝ] Cartesian => A (axis i)) h

private theorem second_partial_shear {a : Transverse → ℝ} {u : Cartesian → Cartesian}
    (ha : ContDiff ℝ 2 a) (hu : ContDiff ℝ 2 u) (i : Fin 3) (x : Cartesian) :
    coordinateDerivative i (coordinateDerivative i u) (shear a x) =
      coordinateDerivative i (coordinateDerivative i (u ∘ shear a)) x
        - (2 * slope a i x) • coordinateDerivative i (coordinateDerivative 2 (u ∘ shear a)) x
        - coordinateDerivative i (slope a i) x • coordinateDerivative 2 (u ∘ shear a) x
        + slope a i x ^ 2 • coordinateDerivative 2 (coordinateDerivative 2 (u ∘ shear a)) x := by
  let U := u ∘ shear a
  have hU : ContDiff ℝ 2 U := hu.comp (contDiff_shear ha)
  have hAt {v : Cartesian → Cartesian} (hv : ContDiff ℝ 2 v) (j : Fin 3) (y : Cartesian) :
      DifferentiableAt ℝ (coordinateDerivative j v) y :=
    (contDiffAt_partial (n := 1) (i := j) hv.contDiffAt).differentiableAt (by simp)
  have hEq : (coordinateDerivative i u) ∘ shear a = fun y => coordinateDerivative i U y - slope a i y • coordinateDerivative 2 U y :=
    funext fun y => partial_shear (ha.differentiable (by simp) _) (hu.differentiable (by simp) _) i
  rw [partial_shear (ha.differentiable (by simp) _) (hAt hu i _) i, hEq]
  rw [partial_sub_smul (hAt hU i x) (hAt hU 2 x) (differentiableAt_slope ha i x) i,
    partial_sub_smul (hAt hU i x) (hAt hU 2 x) (differentiableAt_slope ha i x) 2,
    partial_two_slope ha i x, partial_partial_eq hU.contDiffAt 2 i, zero_smul, add_zero]
  ext j
  change (_ : Cartesian) j = _
  simp only [U, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem laplacian_eq_second_partials {u : Cartesian → Cartesian} {x : Cartesian}
    (hu : ContDiffAt ℝ 2 u x) :
    Laplacian.laplacian u x = ∑ i : Fin 3, coordinateDerivative i (coordinateDerivative i u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hD := (hu.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by decide)).differentiableAt
    (by simp : (1 : ℕ∞ω) ≠ 0)
  let P := ContinuousLinearMap.apply ℝ Cartesian (axis i)
  have h := P.hasFDerivAt.comp x hD.hasFDerivAt
  exact (congrArg (fun A : Cartesian →L[ℝ] Cartesian => A (axis i)) h.fderiv).symm

/-- The orders in this remainder are at most one in the normal direction. -/
noncomputable def tangentialLaplacian (a : Transverse → ℝ) (U : Cartesian → Cartesian)
    (x : Cartesian) : Cartesian :=
  coordinateDerivative 0 (coordinateDerivative 0 U) x + coordinateDerivative 1 (coordinateDerivative 1 U) x
    - (2 * slope a 0 x) • coordinateDerivative 0 (coordinateDerivative 2 U) x
    - (2 * slope a 1 x) • coordinateDerivative 1 (coordinateDerivative 2 U) x
    - (coordinateDerivative 0 (slope a 0) x + coordinateDerivative 1 (slope a 1) x) • coordinateDerivative 2 U x

/-- The exact coefficient of `∂₃²U` is `|N|²`. -/
theorem laplacian_shear {a : Transverse → ℝ} {u : Cartesian → Cartesian}
    (ha : ContDiff ℝ 2 a) (hu : ContDiff ℝ 2 u) (x : Cartesian) :
    Laplacian.laplacian u (shear a x) =
      ‖normal a x‖ ^ 2 • coordinateDerivative 2 (coordinateDerivative 2 (u ∘ shear a)) x +
        tangentialLaplacian a (u ∘ shear a) x := by
  rw [laplacian_eq_second_partials hu.contDiffAt, Fin.sum_univ_three, second_partial_shear ha hu 0,
    second_partial_shear ha hu 1, second_partial_shear ha hu 2, slope_two,
    partial_two_slope ha 2 x, normal_norm_sq]
  ext j
  simp only [tangentialLaplacian, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The forcing in the normal recovery system, with the two highest normal derivatives removed. -/
noncomputable def normalMomentumData (η : ℝ) (a : Transverse → ℝ) (U : Cartesian → Cartesian)
    (P : Cartesian → ℝ) (f : Cartesian → Cartesian) (x : Cartesian) : Cartesian :=
  f (shear a x) + η • tangentialLaplacian a U x
    - coordinateDerivative 0 P x • axis 0 - coordinateDerivative 1 P x • axis 1

/-- Momentum in graph coordinates, with just `∂₃²U` and `∂₃P` on the left. -/
theorem momentum_normal_identity {η : ℝ} {a : Transverse → ℝ}
    {u f : Cartesian → Cartesian} {p : Cartesian → ℝ} {x : Cartesian}
    (ha : ContDiff ℝ 2 a) (hu : ContDiff ℝ 2 u) (hp : DifferentiableAt ℝ p (shear a x))
    (hm : (-η) • Laplacian.laplacian u (shear a x) + gradient p (shear a x) = f (shear a x)) :
    (-η * ‖normal a x‖ ^ 2) • coordinateDerivative 2 (coordinateDerivative 2 (u ∘ shear a)) x +
        coordinateDerivative 2 (p ∘ shear a) x • normal a x =
      normalMomentumData η a (u ∘ shear a) (p ∘ shear a) f x := by
  rw [laplacian_shear ha hu x, gradient_shear (ha.differentiable (by simp) _) hp] at hm
  ext j
  have hj := congrArg (fun v : Cartesian => v j) hm
  simp only [normalMomentumData, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hj ⊢
  linarith only [hj]

/-- The actual pulled-back equations recover the highest normal velocity and pressure derivatives. -/
theorem normal_derivatives_of_stokes {η : ℝ} {a : Transverse → ℝ}
    {u f : Cartesian → Cartesian} {p d : Cartesian → ℝ} {x : Cartesian}
    (hη : 0 < η) (ha : ContDiff ℝ 2 a) (hu : ContDiff ℝ 2 u)
    (hp : DifferentiableAt ℝ p (shear a x)) (hd : DifferentiableAt ℝ d (shear a x))
    (hdiv : ∀ y, divergenceOf (fderiv ℝ u y) = d y)
    (hm : (-η) • Laplacian.laplacian u (shear a x) + gradient p (shear a x) = f (shear a x)) :
    let U := u ∘ shear a
    let P := p ∘ shear a
    let N := normal a x
    let s := coordinateDerivative 2 (d ∘ shear a) x - coordinateDerivative 2 (coordinateDerivative 0 U) x 0
      - coordinateDerivative 2 (coordinateDerivative 1 U) x 1
    let K := normalMomentumData η a U P f x
    coordinateDerivative 2 P x = ⟪N, K⟫_ℝ / ‖N‖ ^ 2 + η * s ∧
      coordinateDerivative 2 (coordinateDerivative 2 U) x =
        (η * ‖N‖ ^ 2)⁻¹ • (coordinateDerivative 2 P x • N - K) := by
  exact Lemma05NormalSystem.solve_normal_system hη.ne' (normal_ne_zero a x)
    (divergence_normal_identity ha hu hd hdiv) (momentum_normal_identity ha hu hp hm)

end DropFormation.Manuscript.AppA.Lemma05NormalShear
