import DropFormation.Manuscript.AppD.Lemma02PartitionEstimates
import DropFormation.Manuscript.S05.WindowShapePartitions
import DropFormation.Manuscript.S06.Prop01ClosureJets

/-!
# Shape partitions in the frozen frame

The single block gives the top direction. At the next order, differentiating
that direction leaves a single term with block sizes one and four. All the
remaining terms have block sizes at most four.
-/

namespace DropFormation.Manuscript.AppD.Lemma02ShapePartitions

open Filter Set
open scoped BigOperators ContDiff Topology
open AppG.ExteriorShift AppG.ExteriorShiftPartitions
open S05.WindowShapePartitions (iteratedDeriv_eval_of_translation)
open Lemma02PartitionEstimates

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

noncomputable section

/-- Finite summation of the localized partition estimates with a
constant depending only on the number of derivatives. -/
theorem norm_graded_partition_sum_le {j : ℕ} (parts : Finset (OrderedFinpartition j))
    (D : ∀ p : OrderedFinpartition j, ContinuousMultilinearMap ℝ (fun _ : Fin p.length => X) Y)
    (v inner outer : ℕ → X) {u C P : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hC : 1 ≤ C) (hP₀ : 0 ≤ P) (hj : j ≤ 5)
    (hSplit : ∀ p ∈ parts, ∀ i : Fin p.length,
      v (p.partSize i) = inner (p.partSize i) + outer (p.partSize i))
    (hP : ∀ p ∈ parts, ‖D p‖ ≤ P)
    (hInner : ∀ p ∈ parts, ∀ i : Fin p.length, ‖inner (p.partSize i)‖ ≤ C * u ^ p.partSize i)
    (hNorm : ∀ p ∈ parts, ∀ i : Fin p.length,
      ‖inner (p.partSize i)‖ ≤ 1 ∧ ‖outer (p.partSize i)‖ ≤ 1)
    (hExterior : ∀ p ∈ parts, ∀ S : Finset (Fin p.length), S ≠ Finset.univ →
      let f := S.piecewise (fun i => inner (p.partSize i)) (fun i => outer (p.partSize i))
      ‖D p f‖ ≤ P * u ^ (10 : ℕ) * ∏ i, ‖f i‖) :
    ‖∑ p ∈ parts, D p (fun i => v (p.partSize i))‖ ≤
      (parts.card : ℝ) * (2 * C) ^ j * P * u ^ j := by
  classical
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  calc
    _ ≤ ∑ p ∈ parts, ‖D p (fun i => v (p.partSize i))‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ parts, (2 * C) ^ j * P * u ^ j := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hs : (fun i : Fin p.length => v (p.partSize i)) =
          (fun i => inner (p.partSize i)) + (fun i => outer (p.partSize i)) :=
        funext (hSplit p hp)
      have hpWeight : ∑ i, p.partSize i = j := sum_partSize p
      rw [hs]
      calc
        _ ≤ (2 : ℝ) ^ p.length * (P * C ^ p.length * u ^ j) :=
          norm_partitionTerm_le_of_exterior (D p) (fun i => inner (p.partSize i))
            (fun i => outer (p.partSize i)) p.partSize hu hC (hP p hp) hj hpWeight
            (hInner p hp) (hNorm p hp) (hExterior p hp)
        _ = (2 * C) ^ p.length * P * u ^ j := by rw [mul_pow]; ring
        _ ≤ _ := by
          have hBase : 1 ≤ 2 * C := by linarith only [hC]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBase p.length_le) hP₀)
            (pow_nonneg hu.1 _)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- The full-block and multiblock formula for any translated realization of
the fixed-force closure map. -/
theorem iteratedDeriv_closure_eq_top_add_partitions {j : ℕ} (hj : 0 < j)
    (ev : ℝ → Y →L[ℝ] ℝ) {G : X → Y} {orbit : ℝ → X} {w : X} {g : ℝ → ℝ}
    (h₀ : orbit 0 = w) (hG : ContDiffAt ℝ (j : ℕ∞ω) G w)
    (hOrbit : ContDiffAt ℝ (j : ℕ∞ω) orbit 0)
    (hTranslate : ∀ x, (fun a : ℝ => ev x (G (orbit a))) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => g (x + a))) (x : ℝ) :
    iteratedDeriv j g x = ev x (fderiv ℝ G w (iteratedDeriv j orbit 0)) +
      ev x (chainRemainder hj G orbit 0) := by
  have hG' : ContDiffAt ℝ (j : ℕ∞ω) G (orbit 0) := by rwa [h₀]
  have hComp := hG'.comp (0 : ℝ) hOrbit
  have hEval := iteratedDeriv_eval_of_translation (ev x) hComp (hTranslate x)
  rw [← hEval, iteratedDeriv_comp_eq_linear_add_chainRemainder hj hG' hOrbit, h₀, map_add]

/-- Ordinary spatial smoothness of the closure follows from translating
the graph in the supported profile space. -/
theorem contDiffAt_of_translatedShapeEval {j : ℕ} (ev : ℝ → Y →L[ℝ] ℝ)
    {G : X → Y} {orbit : ℝ → X} {w : X} {g : ℝ → ℝ} {x : ℝ}
    (h₀ : orbit 0 = w) (hG : ContDiffAt ℝ (j : ℕ∞ω) G w)
    (hOrbit : ContDiffAt ℝ (j : ℕ∞ω) orbit 0)
    (hTranslate : (fun a : ℝ => ev x (G (orbit a))) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => g (x + a))) : ContDiffAt ℝ j g x := by
  have hG' : ContDiffAt ℝ (j : ℕ∞ω) G (orbit 0) := by rwa [h₀]
  have hComp : ContDiffAt ℝ j (fun a => ev x (G (orbit a))) 0 :=
    (ev x).contDiff.contDiffAt.comp (0 : ℝ) (hG'.comp 0 hOrbit)
  have hEval : ContDiffAt ℝ j (fun a => g (x + a)) 0 := hComp.congr_of_eventuallyEq hTranslate.symm
  have hUnshift : ContDiffAt ℝ j (fun z : ℝ => z - x) x := contDiffAt_id.sub contDiffAt_const
  have hFun : (fun a : ℝ => g (x + a)) ∘ (fun z : ℝ => z - x) = g := by
    funext z
    change g (x + (z - x)) = g z
    congr 1
    ring
  have hEval' : ContDiffAt ℝ j (fun a => g (x + a)) (x - x) := by simpa only [sub_self] using hEval
  simpa only [hFun] using ContDiffAt.comp (g := fun a => g (x + a)) (f := fun z => z - x) x hEval' hUnshift

/-- Differentiating the four-jet direction produces a five-jet direction
and the shape derivative with block sizes one and four. -/
theorem hasDerivAt_topShapeTerm (ev : ℝ → Y →L[ℝ] ℝ)
    {G : X → Y} {orbit : ℝ → X} {top : ℝ → ℝ} {w : X} {x : ℝ}
    (h₀ : orbit 0 = w) (hG : ContDiffAt ℝ 2 G w)
    (hOrbit : ContDiffAt ℝ 5 orbit 0)
    (hTranslate : (fun a : ℝ => ev x (fderiv ℝ G (orbit a) (iteratedDeriv 4 orbit a)))
      =ᶠ[𝓝 (0 : ℝ)] (fun a => top (x + a))) :
    HasDerivAt top
      (ev x (fderiv ℝ (fderiv ℝ G) w (iteratedDeriv 1 orbit 0) (iteratedDeriv 4 orbit 0) +
        fderiv ℝ G w (iteratedDeriv 5 orbit 0))) x := by
  have hG' : ContDiffAt ℝ 2 G (orbit 0) := by rwa [h₀]
  have hD := by
    have hMap : ContDiffAt ℝ 1 (fderiv ℝ G) (orbit 0) := hG'.fderiv_right (by norm_num)
    have hO := (hOrbit.of_le (show (1 : ℕ∞ω) ≤ 5 by norm_num)).differentiableAt_one.hasDerivAt
    exact hMap.differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 hO
  rw [← iteratedDeriv_one (f := orbit)] at hD
  have h4 : ContDiffAt ℝ 1 (iteratedDeriv 4 orbit) 0 := by
    let e' := ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 4) X).symm).toContinuousLinearEquiv
    rw [iteratedDeriv_eq_equiv_comp]
    change ContDiffAt ℝ 1 (e' ∘ iteratedFDeriv ℝ 4 orbit) 0
    exact e'.toContinuousLinearMap.contDiff.contDiffAt.comp 0 (hOrbit.iteratedFDeriv_right (by norm_num))
  have h4' : HasDerivAt (iteratedDeriv 4 orbit) (iteratedDeriv 5 orbit 0) 0 := by
    rw [show (5 : ℕ) = 4 + 1 by decide, iteratedDeriv_succ (n := 4)]
    exact h4.differentiableAt_one.hasDerivAt
  have hd := (ev x).hasFDerivAt.comp_hasDerivAt 0 (hD.clm_apply h4')
  have hShift := hd.congr_of_eventuallyEq hTranslate.symm
  have hUnshift : HasDerivAt (fun v : ℝ => v - x) 1 x := (hasDerivAt_id x).sub_const x
  have hBack := hShift.comp_of_eq x hUnshift (by simp)
  have hFun : (fun v : ℝ => top (x + v)) ∘ (fun v : ℝ => v - x) = top := by
    funext v
    change top (x + (v - x)) = top v
    congr 1
    ring
  simpa only [hFun, mul_one, Function.comp_apply, h₀] using hBack

/-- Translation equivariance along two affine direction curves gives
equivariance of the evaluated Fréchet derivative. The curves stay in the
allowed support class for sufficiently small direction parameters. -/
theorem eval_fderiv_eq_of_direction_germs (ev : ℝ → Y →L[ℝ] ℝ)
    {G : X → Y} {w wa v va : X} {x a : ℝ}
    (hG : DifferentiableAt ℝ G w) (hGa : DifferentiableAt ℝ G wa)
    (hTranslate : (fun t : ℝ => ev x (G (wa + t • va))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => ev (x + a) (G (w + t • v)))) :
    ev x (fderiv ℝ G wa va) = ev (x + a) (fderiv ℝ G w v) := by
  have hCurve (p q : X) : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
  have ha := hGa.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hCurve wa va) (by simp)
  have h := hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hCurve w v) (by simp)
  have hA := (ev x).hasFDerivAt.comp_hasDerivAt 0 ha
  have hB := (ev (x + a)).hasFDerivAt.comp_hasDerivAt 0 h
  exact (hA.congr_of_eventuallyEq hTranslate.symm).unique hB

/-- Subtracting the differentiated single block cancels the fifth
direction, leaving only blocks of size at most four. -/
theorem hasDerivAt_fourth_multiblock (ev : ℝ → Y →L[ℝ] ℝ)
    {G : X → Y} {orbit : ℝ → X} {w : X} {g top : ℝ → ℝ} {x : ℝ}
    (h₀ : orbit 0 = w) (hG : ContDiffAt ℝ 5 G w) (hOrbit : ContDiffAt ℝ 5 orbit 0)
    (hTranslate : ∀ x, (fun a : ℝ => ev x (G (orbit a))) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => g (x + a)))
    (hTranslateTop : (fun a : ℝ => ev x (fderiv ℝ G (orbit a) (iteratedDeriv 4 orbit a)))
      =ᶠ[𝓝 (0 : ℝ)] (fun a => top (x + a))) :
    HasDerivAt (fun y => iteratedDeriv 4 g y - top y)
      (ev x (chainRemainder (by decide : 0 < 5) G orbit 0) -
        ev x (fderiv ℝ (fderiv ℝ G) w (iteratedDeriv 1 orbit 0) (iteratedDeriv 4 orbit 0))) x := by
  have hReg := contDiffAt_of_translatedShapeEval (j := 5) ev h₀ hG hOrbit (hTranslate x)
  have hFifth := iteratedDeriv_closure_eq_top_add_partitions (by decide : 0 < 5)
    ev h₀ hG hOrbit hTranslate x
  have hTop := hasDerivAt_topShapeTerm ev h₀ (hG.of_le (by norm_num)) hOrbit hTranslateTop
  have hd := DropFormation.Manuscript.S06.Prop01ClosureJets.hasDerivAt_jet hReg (j := 4) (by decide)
  refine (hd.fun_sub hTop).congr_deriv ?_
  rw [hFifth, map_add]
  ring

/-- The extra term obtained when differentiating the first shape
derivative has exactly the spatial directions of orders one and four. -/
theorem fderiv_fderiv_eq_two_directions (G : X → Y) (w v₁ v₄ : X) :
    fderiv ℝ (fderiv ℝ G) w v₁ v₄ =
      iteratedFDeriv ℝ 2 G w (Fin.cons v₁ (fun _ : Fin 1 => v₄)) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  rfl

/-- The localized second derivative with directions of orders one and
four gains all five powers of the frame parameter. -/
theorem norm_mixed_partition_le {u C P : ℝ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) Y) (inner outer : Fin 2 → X)
    (hu : u ∈ Icc (0 : ℝ) 1) (hC : 1 ≤ C) (hP : ‖D‖ ≤ P)
    (hOne : ‖inner 0‖ ≤ C * u) (hFour : ‖inner 1‖ ≤ C * u ^ (4 : ℕ))
    (hNorm : ∀ i, ‖inner i‖ ≤ 1 ∧ ‖outer i‖ ≤ 1)
    (hExterior : ∀ S : Finset (Fin 2), S ≠ Finset.univ →
      ‖D (S.piecewise inner outer)‖ ≤ P * u ^ (10 : ℕ) * ∏ i, ‖S.piecewise inner outer i‖) :
    ‖D (inner + outer)‖ ≤ 4 * P * C ^ (2 : ℕ) * u ^ (5 : ℕ) := by
  let grade (i : Fin 2) : ℕ := if i = 0 then 1 else 4
  have hWeight : ∑ i, grade i = 5 := by simp [grade, Fin.sum_univ_two]
  have hInner (i : Fin 2) : ‖inner i‖ ≤ C * u ^ grade i := by
    fin_cases i
    · change ‖inner 0‖ ≤ C * u ^ grade 0
      simpa only [grade, ite_true, pow_one] using hOne
    · simpa [grade] using hFour
  refine (norm_partitionTerm_le_of_exterior D inner outer grade hu hC hP (by decide)
    hWeight hInner hNorm hExterior).trans_eq ?_
  ring

end

end DropFormation.Manuscript.AppD.Lemma02ShapePartitions
