import DropFormation.Manuscript.AppC.Prop01ForwardDifference
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The parameter cube for Proposition C.1(c)

The alternating forward difference is the Bochner average of the mixed
Fréchet derivative on the parameter cube, multiplied by the step to the
order of differentiation. The calculation only uses derivatives on the
open set containing the cube.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators ContDiff Interval unitInterval

namespace DropFormation.Manuscript.AppC.Prop01ForwardDifferenceCube

open DropFormation.Manuscript.AppC.Prop01ForwardDifference

noncomputable section

abbrev Cube (m : ℕ) := Fin m → I

/-- The probability measure of the real unit parameter cube. -/
def cubeMeasure (m : ℕ) : Measure (Cube m) :=
  Measure.pi (fun _ : Fin m => (volume : Measure I))

instance (m : ℕ) : IsProbabilityMeasure (cubeMeasure m) := by
  unfold cubeMeasure
  infer_instance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The affine map from the unit cube into the perturbation space. -/
def cubePoint {m : ℕ} (t : ℝ) (x : E) (v : Fin m → E) (u : Cube m) : E :=
  x + ∑ i, (t * (u i : ℝ)) • v i

theorem cubePoint_cons {m : ℕ} (t : ℝ) (x : E) (v : Fin (m + 1) → E)
    (s : I) (u : Cube m) :
    cubePoint t x v (Fin.cons s u) = cubePoint t (x + (t * (s : ℝ)) • v 0) (Fin.tail v) u := by
  simp [cubePoint, Fin.sum_univ_succ, Fin.tail, add_assoc]

theorem continuous_cubePoint {m : ℕ} (t : ℝ) (x : E) (v : Fin m → E) :
    Continuous (cubePoint t x v) := by
  unfold cubePoint
  apply continuous_const.add
  apply continuous_finsetSum
  intro i _
  have hi : Continuous (fun u : Cube m => (u i : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply i)
  exact (continuous_const.mul hi).smul continuous_const

private theorem continuousOn_iteratedFDeriv_open {U : Set E} {f : E → F} {j n : ℕ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hj : j ≤ n) :
    ContinuousOn (iteratedFDeriv ℝ j f) U :=
  (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hU.uniqueDiffOn).congr
    (iteratedFDerivWithin_of_isOpen j hU).symm

theorem continuous_iteratedFDeriv_on_cube {m : ℕ} {U : Set E} {f : E → F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ m f U) (t : ℝ) (x : E) (v : Fin m → E)
    (hcube : ∀ u : Cube m, cubePoint t x v u ∈ U) :
    Continuous (fun u : Cube m => iteratedFDeriv ℝ m f (cubePoint t x v u) v) := by
  have h : Continuous (fun u : Cube m => iteratedFDeriv ℝ m f (cubePoint t x v u)) := by
    apply continuousOn_univ.mp
    exact (continuousOn_iteratedFDeriv_open hU hf le_rfl).comp
      (continuous_cubePoint t x v).continuousOn (fun u _ => hcube u)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) F v).continuous.comp h

omit [NormedSpace ℝ F] in
private theorem continuous_integrable_of_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → F} (hg : Continuous g) : Integrable g μ := by
  simpa only [integrableOn_univ] using (hg.continuousOn.integrableOn_compact (μ := μ) isCompact_univ)

theorem integrable_iteratedFDeriv_on_cube {m : ℕ} {U : Set E} {f : E → F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ m f U) (t : ℝ) (x : E) (v : Fin m → E)
    (hcube : ∀ u : Cube m, cubePoint t x v u ∈ U) :
    Integrable (fun u : Cube m => iteratedFDeriv ℝ m f (cubePoint t x v u) v) (cubeMeasure m) :=
  continuous_integrable_of_compact (continuous_iteratedFDeriv_on_cube hU hf t x v hcube)

private theorem integral_cube_succ [CompleteSpace F] {m : ℕ} (g : Cube (m + 1) → F)
    (hg : Continuous g) :
    (∫ u, g u ∂cubeMeasure (m + 1)) =
      ∫ u, (∫ s : I, g (Fin.cons s u)) ∂cubeMeasure m := by
  let e : Cube (m + 1) ≃ᵐ I × Cube m :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => I) 0
  have he : MeasurePreserving e (cubeMeasure (m + 1)) ((volume : Measure I).prod (cubeMeasure m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure I)) 0
  have hcons (p : I × Cube m) : e.symm p = Fin.cons p.1 p.2 := by
    change @Fin.insertNth m (fun _ : Fin (m + 1) => I) 0 p.1 p.2 = Fin.cons p.1 p.2
    exact Fin.insertNth_zero' p.1 p.2
  have hc : Continuous (fun p : I × Cube m => g (Fin.cons p.1 p.2)) := by
    apply hg.comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (continuous_fst : Continuous (Prod.fst : I × Cube m → I))
    · have hcj : Continuous (fun p : I × Cube m => p.2 j) :=
        (continuous_apply j : Continuous (fun u : Cube m => u j)).comp
          (continuous_snd : Continuous (Prod.snd : I × Cube m → Cube m))
      simpa only [Fin.cons_succ] using hcj
  calc
    (∫ u, g u ∂cubeMeasure (m + 1)) =
        ∫ p : I × Cube m, g (e.symm p) ∂((volume : Measure I).prod (cubeMeasure m)) :=
      ((MeasurePreserving.symm e he).integral_comp' g).symm
    _ = ∫ p : I × Cube m, g (Fin.cons p.1 p.2) ∂((volume : Measure I).prod (cubeMeasure m)) := by
      simp only [hcons]
    _ = _ := integral_prod_symm _ (continuous_integrable_of_compact hc)

private theorem integral_cube_first_coordinate [CompleteSpace F]
    {m : ℕ} {U : Set E} {f : E → F} (hU : IsOpen U) (hf : ContDiffOn ℝ (m + 1 : ℕ) f U)
    (t : ℝ) (x : E) (v : Fin (m + 1) → E)
    (hcube : ∀ u : Cube (m + 1), cubePoint t x v u ∈ U) (u : Cube m) :
    t • (∫ s : I, iteratedFDeriv ℝ (m + 1) f (cubePoint t x v (Fin.cons s u)) v) =
      iteratedFDeriv ℝ m f (cubePoint t (x + t • v 0) (Fin.tail v) u) (Fin.tail v) -
        iteratedFDeriv ℝ m f (cubePoint t x (Fin.tail v) u) (Fin.tail v) := by
  let Y (s : ℝ) := cubePoint t (x + (t * s) • v 0) (Fin.tail v) u
  let g (s : ℝ) := iteratedFDeriv ℝ m f (Y s) (Fin.tail v)
  let g' (s : ℝ) := t • iteratedFDeriv ℝ (m + 1) f (Y s) v
  have hY (s : ℝ) (hs : s ∈ I) : Y s ∈ U := by
    simpa only [cubePoint_cons, Y] using hcube (Fin.cons ⟨s, hs⟩ u)
  have hY' (s : ℝ) : HasDerivAt Y (t • v 0) s := by
    have hts : HasDerivAt (fun q : ℝ => t * q) t s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul t
    exact ((hts.smul_const (v 0)).const_add x).add_const
      (∑ i : Fin m, (t * (u i : ℝ)) • Fin.tail v i)
  have hderiv (s : ℝ) (hs : s ∈ I) : HasDerivAt g (g' s) s := by
    have hm : (m : ℕ∞ω) < ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.lt_succ_self m
    have hd := (hf.contDiffAt (hU.mem_nhds (hY s hs))).differentiableAt_iteratedFDeriv hm
    have hline := (hd.hasFDerivAt.continuousMultilinear_apply_const (Fin.tail v)).comp_hasDerivAt s (hY' s)
    change HasDerivAt g (t • iteratedFDeriv ℝ (m + 1) f (Y s) v) s
    rw [iteratedFDeriv_succ_apply_left]
    simpa only [g, Function.comp_def, map_smul, ContinuousLinearMap.flipMultilinear_apply_apply] using hline
  have hg' : ContinuousOn g' I := by
    change ContinuousOn (fun s : ℝ => t • iteratedFDeriv ℝ (m + 1) f (Y s) v) I
    apply ContinuousOn.smul continuousOn_const
    have hYc : Continuous Y := continuous_iff_continuousAt.mpr (fun s => (hY' s).continuousAt)
    have h := (continuousOn_iteratedFDeriv_open hU hf le_rfl).comp hYc.continuousOn hY
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => E) F v).continuous.comp_continuousOn h
  have hFTC : (∫ s in (0 : ℝ)..1, g' s) = g 1 - g 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · simpa only [uIcc_of_le zero_le_one] using hderiv
    · exact hg'.intervalIntegrable_of_Icc zero_le_one
  calc
    t • (∫ s : I, iteratedFDeriv ℝ (m + 1) f (cubePoint t x v (Fin.cons s u)) v) =
        ∫ s : I, g' (s : ℝ) := by rw [← integral_smul]; simp only [cubePoint_cons, g', Y]
    _ = ∫ s in (0 : ℝ)..1, g' s := by
      rw [integral_subtype measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le zero_le_one]
    _ = _ := by simpa only [g, Y, mul_one, mul_zero, zero_smul, add_zero] using hFTC

/-- Exact forward-difference identity on the manuscript's entire parameter cube. -/
theorem forwardDifference_eq_smul_integral_iteratedFDeriv [CompleteSpace F]
    {m : ℕ} {U : Set E} {f : E → F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ m f U) (t : ℝ) (x : E) (v : Fin m → E)
    (hcube : ∀ u : Cube m, cubePoint t x v u ∈ U) :
    forwardDifference t f v x =
      t ^ m • ∫ u, iteratedFDeriv ℝ m f (cubePoint t x v u) v ∂cubeMeasure m := by
  revert hf x v hcube
  induction m with
  | zero =>
      intro hf x v hcube
      simp [forwardDifference_zero, cubePoint, measureReal_def]
  | succ m ih =>
      intro hf x v hcube
      have hf' : ContDiffOn ℝ m f U := hf.of_le (by exact_mod_cast Nat.le_succ m)
      have hc₁ (u : Cube m) : cubePoint t (x + t • v 0) (Fin.tail v) u ∈ U := by
        simpa [cubePoint_cons] using hcube (Fin.cons (1 : I) u)
      have hc₀ (u : Cube m) : cubePoint t x (Fin.tail v) u ∈ U := by
        simpa [cubePoint_cons] using hcube (Fin.cons (0 : I) u)
      have hi₁ := integrable_iteratedFDeriv_on_cube hU hf' t (x + t • v 0) (Fin.tail v) hc₁
      have hi₀ := integrable_iteratedFDeriv_on_cube hU hf' t x (Fin.tail v) hc₀
      let G (u : Cube (m + 1)) : F := iteratedFDeriv ℝ (m + 1) f (cubePoint t x v u) v
      have hG : Continuous G := continuous_iteratedFDeriv_on_cube hU hf t x v hcube
      have hlocal :
          (∫ u : Cube m,
              (iteratedFDeriv ℝ m f (cubePoint t (x + t • v 0) (Fin.tail v) u) (Fin.tail v) -
                iteratedFDeriv ℝ m f (cubePoint t x (Fin.tail v) u) (Fin.tail v)) ∂cubeMeasure m) =
            t • ∫ u : Cube m, (∫ s : I, G (Fin.cons s u)) ∂cubeMeasure m := by
        rw [← integral_smul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
          (integral_cube_first_coordinate hU hf t x v hcube u).symm)
      rw [forwardDifference_succ, ih hf' (x + t • v 0) (Fin.tail v) hc₁,
        ih hf' x (Fin.tail v) hc₀, ← smul_sub, ← integral_sub hi₁ hi₀, hlocal,
        ← integral_cube_succ G hG, ← mul_smul, ← pow_succ]

/-- The normalized difference is the probability average for a nonzero step. -/
theorem normalized_forwardDifference_eq_integral_iteratedFDeriv [CompleteSpace F]
    {m : ℕ} {U : Set E} {f : E → F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ m f U) {t : ℝ} (ht : t ≠ 0) (x : E) (v : Fin m → E)
    (hcube : ∀ u : Cube m, cubePoint t x v u ∈ U) :
    (t ^ m)⁻¹ • forwardDifference t f v x =
      ∫ u, iteratedFDeriv ℝ m f (cubePoint t x v u) v ∂cubeMeasure m := by
  rw [forwardDifference_eq_smul_integral_iteratedFDeriv hU hf t x v hcube, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero m ht), one_smul]

end

end DropFormation.Manuscript.AppC.Prop01ForwardDifferenceCube
