import DropFormation.Definitions.LineHolder
import DropFormation.Manuscript.AppC.Lemma06Kinematics
import DropFormation.Manuscript.AppG.ExteriorShift

/-!
# The shape derivative partitions in the moving window

The translation orbit identifies the axial jets of the cutoff graph and
its fixed-force graph velocity. The one-block contribution to the ninth
velocity derivative is the first shape derivative applied to the ninth
graph jet. The other partitions give the nonlinear shape contribution.
-/

namespace DropFormation.Manuscript.S05.WindowShapePartitions

open Filter Set
open scoped BigOperators ContDiff Topology
open AppC.Lemma06Cutoff (localizedRadius localizedRadius_eq_center)
open AppC.Lemma06Kinematics (correctedGraphVelocity reducedGraphVelocity)
open AppG.ExteriorShift (chainRemainder iteratedDeriv_comp_eq_linear_add_chainRemainder)
open AppG.ExteriorShiftJets (evaluate_iteratedDeriv)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The spare width of the fixed bump keeps the translated cutoff graph
straight outside the same `[-M,M]`. -/
theorem translatedLocalizedRadius_eq_center_off_window {M a z : ℝ} (hM : 0 < M)
    (b : ℝ → ℝ) (ha : |a| ≤ M / 4) (hz : M ≤ |z|) :
    localizedRadius M b (z + a) = b 0 := by
  have hTriangle : |z| ≤ |z + a| + |a| := by
    simpa only [← sub_eq_add_neg, add_sub_cancel_right, abs_neg] using abs_add_le (z + a) (-a)
  exact localizedRadius_eq_center hM b (by linarith only [ha, hz, hTriangle])

/-- Evaluation sends a derivative of a translation orbit to the associated
ordinary spatial jet. A translation germ and parameter differentiability
suffice for the equality. -/
theorem iteratedDeriv_eval_of_translation {j : ℕ} (ev : X →L[ℝ] ℝ)
    {curve : ℝ → X} {p : ℝ → ℝ} {z : ℝ}
    (hCurve : ContDiffAt ℝ (j : ℕ∞ω) curve 0)
    (hTranslate : (fun a : ℝ => ev (curve a)) =ᶠ[𝓝 (0 : ℝ)] (fun a => p (z + a))) :
    ev (iteratedDeriv j curve 0) = iteratedDeriv j p z := by
  rw [evaluate_iteratedDeriv j ev hCurve, Filter.EventuallyEq.iteratedDeriv_eq j hTranslate]
  simp only [iteratedDeriv_comp_const_add, add_zero]

private theorem localized_shape_linear_add_partitions {n : ℕ} (hn : 0 < n)
    (evalY : ℝ → Y →L[ℝ] ℝ) {M : ℝ} {b : ℝ → ℝ} {uSharp : Cartesian → Cartesian}
    {shape : X → Y} {orbit : ℝ → X} {h : X}
    (hOrbit_zero : orbit 0 = h) (hShape : ContDiffAt ℝ (n : ℕ∞ω) shape h)
    (hOrbit : ContDiffAt ℝ (n : ℕ∞ω) orbit 0)
    (hTranslateY : ∀ z : ℝ,
      (fun a : ℝ => evalY z (shape (orbit a))) =ᶠ[𝓝 (0 : ℝ)]
        (fun a => reducedGraphVelocity (localizedRadius M b) uSharp (z + a))) (z : ℝ) :
    iteratedDeriv n (reducedGraphVelocity (localizedRadius M b) uSharp) z =
      evalY z (fderiv ℝ shape h (iteratedDeriv n orbit 0)) +
        evalY z (chainRemainder hn shape orbit 0) := by
  have hShapeAt : ContDiffAt ℝ (n : ℕ∞ω) shape (orbit 0) := by
    rwa [hOrbit_zero]
  have hComp : ContDiffAt ℝ (n : ℕ∞ω) (shape ∘ orbit) 0 := hShapeAt.comp 0 hOrbit
  have hEval := iteratedDeriv_eval_of_translation (evalY z) hComp (hTranslateY z)
  have hChain := iteratedDeriv_comp_eq_linear_add_chainRemainder hn hShapeAt hOrbit
  rw [← hEval, hChain, hOrbit_zero, map_add]

/-- At every positive order the full-block term is the first shape
derivative. The remainder sums precisely the multiblock partitions. -/
theorem localized_shape_order [CompleteSpace Y] {n : ℕ} (hn : 0 < n)
    (evalX : ℝ → X →L[ℝ] ℝ) (evalY : ℝ → Y →L[ℝ] ℝ)
    {M : ℝ} {b : ℝ → ℝ} {uSharp : Cartesian → Cartesian}
    {shape : X → Y} {orbit : ℝ → X} {h : X}
    (hOrbit_zero : orbit 0 = h) (hShape : AnalyticAt ℝ shape h)
    (hOrbit : ContDiffAt ℝ (n : ℕ∞ω) orbit 0)
    (hTranslateX : ∀ z : ℝ,
      (fun a : ℝ => evalX z (orbit a)) =ᶠ[𝓝 (0 : ℝ)]
        (fun a => localizedRadius M b (z + a)))
    (hTranslateY : ∀ z : ℝ,
      (fun a : ℝ => evalY z (shape (orbit a))) =ᶠ[𝓝 (0 : ℝ)]
        (fun a => reducedGraphVelocity (localizedRadius M b) uSharp (z + a))) :
    (∀ j : ℕ, j ≤ n → ∀ z : ℝ,
      evalX z (iteratedDeriv j orbit 0) = iteratedDeriv j (localizedRadius M b) z) ∧
    ∀ z : ℝ, iteratedDeriv n (reducedGraphVelocity (localizedRadius M b) uSharp) z =
      evalY z (fderiv ℝ shape h (iteratedDeriv n orbit 0)) +
        evalY z (chainRemainder hn shape orbit 0) := by
  exact ⟨fun j hj z => iteratedDeriv_eval_of_translation (evalX z)
    (hOrbit.of_le (by exact_mod_cast hj)) (hTranslateX z),
    localized_shape_linear_add_partitions hn evalY hOrbit_zero hShape.contDiffAt hOrbit hTranslateY⟩

/-- The same partition identity when the shape map is parameterized by
the radius perturbation about the constant background `b 0`. The positive
graph jets agree with those of the perturbation. -/
theorem localized_defect_shape_order [CompleteSpace Y] {n : ℕ} (hn : 0 < n)
    (evalX : ℝ → X →L[ℝ] ℝ) (evalY : ℝ → Y →L[ℝ] ℝ)
    {M : ℝ} {b : ℝ → ℝ} {uSharp : Cartesian → Cartesian}
    {shape : X → Y} {orbit : ℝ → X} {w : X}
    (hOrbit_zero : orbit 0 = w) (hShape : AnalyticAt ℝ shape w)
    (hOrbit : ContDiffAt ℝ (n : ℕ∞ω) orbit 0)
    (hTranslateX : ∀ z : ℝ,
      (fun a : ℝ => evalX z (orbit a)) =ᶠ[𝓝 (0 : ℝ)]
        (fun a => localizedRadius M b (z + a) - b 0))
    (hTranslateY : ∀ z : ℝ,
      (fun a : ℝ => evalY z (shape (orbit a))) =ᶠ[𝓝 (0 : ℝ)]
        (fun a => reducedGraphVelocity (localizedRadius M b) uSharp (z + a))) :
    (∀ j : ℕ, 0 < j → j ≤ n → ∀ z : ℝ,
      evalX z (iteratedDeriv j orbit 0) = iteratedDeriv j (localizedRadius M b) z) ∧
    ∀ z : ℝ, iteratedDeriv n (reducedGraphVelocity (localizedRadius M b) uSharp) z =
      evalY z (fderiv ℝ shape w (iteratedDeriv n orbit 0)) +
        evalY z (chainRemainder hn shape orbit 0) := by
  refine ⟨?_, localized_shape_linear_add_partitions hn evalY hOrbit_zero hShape.contDiffAt
    hOrbit hTranslateY⟩
  intro j hj hjn z
  have hJet := iteratedDeriv_eval_of_translation (j := j) (p := fun x => localizedRadius M b x - b 0)
    (evalX z) (hOrbit.of_le (by exact_mod_cast hjn)) (hTranslateX z)
  have hDefect : (fun x => localizedRadius M b x - b 0) = fun x => -b 0 + localizedRadius M b x := by
    funext x
    exact sub_eq_neg_add _ _
  rw [hDefect, iteratedDeriv_const_add hj] at hJet
  exact hJet

/-- The complete ordered-partition sum, including the one-block term. -/
theorem localized_shape_partition_sum {n : ℕ} (evalY : ℝ → Y →L[ℝ] ℝ)
    {M : ℝ} {b : ℝ → ℝ} {uSharp : Cartesian → Cartesian}
    {shape : X → Y} {orbit : ℝ → X} {h : X}
    (hOrbit_zero : orbit 0 = h) (hShape : ContDiffAt ℝ (n : ℕ∞ω) shape h)
    (hOrbit : ContDiffAt ℝ (n : ℕ∞ω) orbit 0)
    (hTranslateY : ∀ z : ℝ,
      (fun a : ℝ => evalY z (shape (orbit a))) =ᶠ[𝓝 (0 : ℝ)]
        (fun a => reducedGraphVelocity (localizedRadius M b) uSharp (z + a)))
    (z : ℝ) :
    iteratedDeriv n (reducedGraphVelocity (localizedRadius M b) uSharp) z =
      ∑ c : OrderedFinpartition n, evalY z (iteratedFDeriv ℝ c.length shape h
        (fun i => iteratedDeriv (c.partSize i) orbit 0)) := by
  have hShapeAt : ContDiffAt ℝ (n : ℕ∞ω) shape (orbit 0) := by
    rwa [hOrbit_zero]
  have hComp : ContDiffAt ℝ (n : ℕ∞ω) (shape ∘ orbit) 0 := hShapeAt.comp 0 hOrbit
  have hEval := iteratedDeriv_eval_of_translation (evalY z) hComp (hTranslateY z)
  rw [← hEval, iteratedDeriv_vcomp_eq_sum_orderedFinpartition hShapeAt hOrbit le_rfl,
    hOrbit_zero, map_sum]

/-- The differentiated correction \(\mathcal V_1\) consists of the shape
partition sum and the linear correction \((e/2)b^{\sharp(n)}\). -/
theorem localized_corrected_shape_partition_sum {n : ℕ} (evalY : ℝ → Y →L[ℝ] ℝ)
    {M e z : ℝ} {b : ℝ → ℝ} {uSharp : Cartesian → Cartesian}
    {shape : X → Y} {orbit : ℝ → X} {h : X}
    (hOrbit_zero : orbit 0 = h) (hShape : ContDiffAt ℝ (n : ℕ∞ω) shape h)
    (hOrbit : ContDiffAt ℝ (n : ℕ∞ω) orbit 0)
    (hTranslateY : ∀ x : ℝ,
      (fun a : ℝ => evalY x (shape (orbit a))) =ᶠ[𝓝 (0 : ℝ)]
        (fun a => reducedGraphVelocity (localizedRadius M b) uSharp (x + a)))
    (hRadius : ContDiffAt ℝ (n : ℕ∞ω) (localizedRadius M b) z) :
    iteratedDeriv n (correctedGraphVelocity (localizedRadius M b) uSharp e) z =
      (∑ c : OrderedFinpartition n, evalY z (iteratedFDeriv ℝ c.length shape h
        (fun i => iteratedDeriv (c.partSize i) orbit 0))) +
        (e / 2) * iteratedDeriv n (localizedRadius M b) z := by
  let q := reducedGraphVelocity (localizedRadius M b) uSharp
  have hShapeAt : ContDiffAt ℝ (n : ℕ∞ω) shape (orbit 0) := by
    rwa [hOrbit_zero]
  have hComp : ContDiffAt ℝ (n : ℕ∞ω) (shape ∘ orbit) 0 := hShapeAt.comp 0 hOrbit
  have hEval : ContDiffAt ℝ (n : ℕ∞ω) (fun a : ℝ => evalY z (shape (orbit a))) 0 :=
    ContDiffAt.continuousLinearMap_comp (evalY z) hComp
  have hGerm : ContDiffAt ℝ (n : ℕ∞ω) (fun a : ℝ => q (z + a)) 0 :=
    hEval.congr_of_eventuallyEq (hTranslateY z).symm
  have hShift : ContDiffAt ℝ (n : ℕ∞ω) (fun x : ℝ => x - z) z := contDiffAt_id.sub contDiffAt_const
  have hUnshift : ((fun a : ℝ => q (z + a)) ∘ fun x : ℝ => x - z) = q := by
    funext x
    change q (z + (x - z)) = q x
    rw [show z + (x - z) = x by abel]
  have hq : ContDiffAt ℝ (n : ℕ∞ω) q z := by
    rw [← hUnshift]
    exact ContDiffAt.comp z (f := fun x : ℝ => x - z) (g := fun a : ℝ => q (z + a))
      (by simpa only [sub_self] using hGerm) hShift
  have hCorrected : correctedGraphVelocity (localizedRadius M b) uSharp e =
      fun x => q x + (e / 2) * localizedRadius M b x := by
    funext x
    unfold correctedGraphVelocity q
    ring
  rw [hCorrected, iteratedDeriv_fun_add hq (contDiffAt_const.mul hRadius),
    iteratedDeriv_const_mul_field]
  exact congrArg (fun u : ℝ => u + (e / 2) * iteratedDeriv n (localizedRadius M b) z)
    (localized_shape_partition_sum evalY hOrbit_zero hShape hOrbit hTranslateY z)

theorem translatedLocalizedDefect_mem_supportedLineHolder {M a σ : ℝ} {k : ℕ}
    {b : ℝ → ℝ} {f : LineHolderProfile k σ} (hM : 0 < M) (ha : |a| ≤ M / 4)
    (hLift : ∀ z : ℝ, f.onReal z = localizedRadius M b (z + a) - b 0) :
    f ∈ lineSupportedHolderSubmodule k σ M := by
  change ∀ z ∉ Icc (-M) M, f.onReal z = 0
  intro z hz
  have hzAbs : M ≤ |z| := le_of_lt (lt_of_not_ge fun h => hz (abs_le.mp h))
  rw [hLift, translatedLocalizedRadius_eq_center_off_window hM b ha hzAbs, sub_self]

/-- Specialize the positive-order chain rule to the fixed-support
perturbations and bounded line velocities of the fixed-force graph map. -/
theorem line_localized_shape_order {n : ℕ} (hn : 0 < n) {σ M : ℝ} {b : ℝ → ℝ}
    {uSharp : Cartesian → Cartesian}
    {shape : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ}
    {orbit : ℝ → LineSupportedHolderProfile 2 σ M} {w : LineSupportedHolderProfile 2 σ M}
    (hOrbit_zero : orbit 0 = w) (hShape : AnalyticAt ℝ shape w)
    (hOrbit : ContDiffAt ℝ (n : ℕ∞ω) orbit 0)
    (hTranslateX : ∀ z : ℝ,
      (fun a : ℝ => (orbit a).onReal z) =ᶠ[𝓝 (0 : ℝ)]
        (fun a => localizedRadius M b (z + a) - b 0))
    (hTranslateY : ∀ z : ℝ,
      (fun a : ℝ => (shape (orbit a)).onReal z) =ᶠ[𝓝 (0 : ℝ)]
        (fun a => reducedGraphVelocity (localizedRadius M b) uSharp (z + a))) :
    (∀ j : ℕ, 0 < j → j ≤ n → ∀ z : ℝ,
      (iteratedDeriv j orbit 0).onReal z = iteratedDeriv j (localizedRadius M b) z) ∧
    ∀ z : ℝ, iteratedDeriv n (reducedGraphVelocity (localizedRadius M b) uSharp) z =
      (fderiv ℝ shape w (iteratedDeriv n orbit 0)).onReal z +
        (chainRemainder hn shape orbit 0).onReal z :=
  localized_defect_shape_order hn
    (fun z => (LineHolderProfile.eval z).comp (lineSupportedHolderSubmodule 2 σ M).subtypeL)
    (LineHolderProfile.eval (k := 1) (α := σ)) hOrbit_zero hShape hOrbit hTranslateX hTranslateY

end DropFormation.Manuscript.S05.WindowShapePartitions
