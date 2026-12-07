import DropFormation.Manuscript.AppA.Lemma02ZeroTrace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The quantitative weak Korn inequality in Lemma A.2

The tested strain identity bounds the fluctuation of each gradient entry
using the zero-trace divergence lift. A smooth test of integral one recovers
the mean. The estimate records the dependence on the bound of the lift and
on the norms of that test.
-/

open ContinuousLinearMap Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma02WeakKorn

open Lemma02KornNorm Lemma02WeakIdentity Lemma02ZeroTrace Lemma03LocalMollify

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The constant one as an `L²` function on the cut domain. -/
def oneLp (Ω : Set Cartesian) [IsFiniteMeasure (volume.restrict Ω)] : ScalarLp Ω :=
  (memLp_const (1 : ℝ)).toLp (fun _ => 1)

private theorem oneLp_ae (Ω : Set Cartesian) [IsFiniteMeasure (volume.restrict Ω)] :
    oneLp Ω =ᵐ[volume.restrict Ω] fun _ => 1 := (memLp_const (1 : ℝ)).coeFn_toLp

/-- The part of the zero-trace divergence right inverse used by the Korn proof. Its output
gradient lies in the strong `L²` closure of compactly supported test gradients. -/
def HasZeroTraceDivergenceLift (Ω : Set Cartesian) [IsFiniteMeasure (volume.restrict Ω)]
    (B : ℝ) : Prop :=
  ∀ q : ScalarLp Ω, (∫ x in Ω, q x) = 0 →
    ∃ G ∈ closure (smoothTestGradients Ω), divergenceLp Ω G = q ∧ ‖G‖ ≤ B * ‖q‖

private theorem abs_inner_entryLp_le {Ω : Set Cartesian}
    (E G : GradientLp Ω) (a b c d : Fin 3) :
    |⟪entryLp Ω a b E, entryLp Ω c d G⟫_ℝ| ≤ ‖E‖ * ‖G‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_entryLp_le Ω a b E)
    (norm_entryLp_le Ω c d G) (norm_nonneg _) (norm_nonneg _))

set_option maxHeartbeats 1000000 in
/-- The fluctuation of a derivative entry is controlled by the strain and the divergence-lift
bound. The scalar pairing with the constant one expresses the mean-zero condition. -/
theorem norm_gradient_fluctuation_le {Ω : Set Cartesian} [IsFiniteMeasure (volume.restrict Ω)]
    {B : ℝ} (hB : 0 ≤ B) (hLift : HasZeroTraceDivergenceLift Ω B)
    {v : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume Ω v A) (hv : MemLp v 2 (volume.restrict Ω))
    (hA : MemLp A 2 (volume.restrict Ω)) (i j : Fin 3) {q : ScalarLp Ω} {c : ℝ}
    (hDecomp : entryLp Ω i j (hA.toLp A) = q + c • oneLp Ω)
    (hMean : ⟪q, oneLp Ω⟫_ℝ = 0) :
    ‖q‖ ≤ 9 * B * ‖strainLp Ω (hA.toLp A)‖ := by
  let E := strainLp Ω (hA.toLp A)
  have hIntegral : (∫ x in Ω, q x) = 0 := by
    have h := inner_eq_integral_reversed (Filter.EventuallyEq.rfl :
      q =ᵐ[volume.restrict Ω] (q : Cartesian → ℝ)) (oneLp_ae Ω)
    simpa only [hMean, one_mul] using h.symm
  obtain ⟨G, hG, hDiv, hGrad⟩ := hLift q hIntegral
  have h := strain_pairing_zeroTrace hWeak hv hA i j hG
  have hMean' : ⟪oneLp Ω, q⟫_ℝ = 0 := (real_inner_comm _ _).trans hMean
  rw [hDiv, hDecomp, inner_add_left, real_inner_smul_left,
    hMean', mul_zero, add_zero, real_inner_self_eq_norm_sq] at h
  change ‖q‖ ^ 2 = ∑ l : Fin 3,
    (⟪entryLp Ω i j E, entryLp Ω l l G⟫_ℝ + ⟪entryLp Ω i l E, entryLp Ω l j G⟫_ℝ -
      ⟪entryLp Ω j l E, entryLp Ω l i G⟫_ℝ) at h
  have hSq : ‖q‖ ^ 2 ≤ 9 * ‖E‖ * ‖G‖ := by
    rw [h]
    calc
      _ ≤ ∑ _l : Fin 3, 3 * ‖E‖ * ‖G‖ := by
        refine Finset.sum_le_sum fun l _ => ?_
        have h₁ := (abs_le.mp (abs_inner_entryLp_le E G i j l l)).2
        have h₂ := (abs_le.mp (abs_inner_entryLp_le E G i l l j)).2
        have h₃ := (abs_le.mp (abs_inner_entryLp_le E G j l l i)).1
        linarith only [h₁, h₂, h₃]
      _ = _ := by rw [Fin.sum_univ_three]; ring
  by_cases hq : q = 0
  · rw [hq, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hB) (norm_nonneg _)
  · apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hq)).mp
    calc
      _ = ‖q‖ ^ 2 := (pow_two _).symm
      _ ≤ 9 * ‖E‖ * ‖G‖ := hSq
      _ ≤ 9 * ‖E‖ * (B * ‖q‖) := mul_le_mul_of_nonneg_left hGrad
        (mul_nonneg (by norm_num) (norm_nonneg _))
      _ = _ := by ring

/-- A nonempty open cut domain admits a compactly supported smooth test of integral one. -/
theorem exists_normalized_smooth_test {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) : ∃ ψ : Cartesian → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ω ∧ (∫ x in Ω, ψ x) = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith only [hr]⟩
  let ψ := b.normed volume
  have hψΩ : tsupport ψ ⊆ Ω := by
    change tsupport (b.normed volume) ⊆ Ω
    rw [b.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (by change r / 2 < r; linarith only [hr])).trans hrΩ
  refine ⟨ψ, b.contDiff_normed, b.hasCompactSupport_normed, hψΩ, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
    image_eq_zero_of_notMem_tsupport fun ht => hy (hψΩ ht))]
  exact b.integral_normed

private def velocityEntryLp (Ω : Set Cartesian) (i : Fin 3) :
    Lp Cartesian 2 (volume.restrict Ω) →L[ℝ] ScalarLp Ω :=
  (EuclideanSpace.proj i).compLpL 2 (volume.restrict Ω)

set_option maxHeartbeats 1000000 in
private theorem norm_velocityEntryLp_le (Ω : Set Cartesian) (i : Fin 3)
    (v : Lp Cartesian 2 (volume.restrict Ω)) : ‖velocityEntryLp Ω i v‖ ≤ ‖v‖ := by
  let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  have hP : ‖P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => by
      change ‖x i‖ ≤ (1 : ℝ) * ‖x‖
      simpa only [one_mul] using PiLp.norm_apply_le x i
  change ‖P.compLp v‖ ≤ ‖v‖
  exact (P.norm_compLp_le v).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg v))

set_option maxHeartbeats 1000000 in
private theorem velocityEntryLp_toLp_ae {Ω : Set Cartesian} (i : Fin 3)
    {v : Cartesian → Cartesian} (hv : MemLp v 2 (volume.restrict Ω)) :
    velocityEntryLp Ω i (hv.toLp v) =ᵐ[volume.restrict Ω] fun x => v x i := by
  let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  change P.compLp (hv.toLp v) =ᵐ[volume.restrict Ω] fun x => P (v x)
  exact (P.coeFn_compLp' (hv.toLp v)).trans (hv.coeFn_toLp.mono fun _ hx => congrArg P hx)

set_option maxHeartbeats 1600000 in
/-- A quantitative Korn bound with the manuscript's dependence on the divergence lift and
the transported scalar test. The test is supplied with its weak derivative pairings. -/
theorem weak_korn_of_scalar_test {Ω : Set Cartesian} [IsFiniteMeasure (volume.restrict Ω)]
    {B P Q : ℝ} (hB : 0 ≤ B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hLift : HasZeroTraceDivergenceLift Ω B) {ψ : Cartesian → ℝ}
    (hNorm : (∫ x in Ω, ψ x) = 1)
    (hψLp : MemLp ψ 2 (volume.restrict Ω))
    (hDerivative : ∀ j : Fin 3, MemLp (testPartial j ψ) 2 (volume.restrict Ω))
    (hTest : ‖oneLp Ω‖ * ‖hψLp.toLp ψ‖ ≤ P)
    (hTestDeriv : ∀ j : Fin 3, ‖oneLp Ω‖ * ‖(hDerivative j).toLp (testPartial j ψ)‖ ≤ Q)
    {v : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume Ω v A) (hv : MemLp v 2 (volume.restrict Ω))
    (hA : MemLp A 2 (volume.restrict Ω))
    (hTestPair : ∀ i j : Fin 3, (∫ x in Ω, testPartial j ψ x * v x i) =
      -(∫ x in Ω, ψ x * A x (EuclideanSpace.single j 1) i)) :
    ‖hv.toLp v‖ + ‖hA.toLp A‖ ≤
      (1 + 81 * B * (1 + P) + 9 * Q) * (‖strainLp Ω (hA.toLp A)‖ + ‖hv.toLp v‖) := by
  let W := oneLp Ω
  let ψLp := hψLp.toLp ψ
  let V := hv.toLp v
  let E := strainLp Ω (hA.toLp A)
  have hOne : ⟪W, ψLp⟫_ℝ = 1 := by
    rw [inner_eq_integral_reversed (oneLp_ae Ω) hψLp.coeFn_toLp]
    simpa only [mul_one] using hNorm
  have hW : ‖W‖ ≠ 0 := by
    intro h
    have h' := norm_eq_zero.mp h
    rw [h', inner_zero_left] at hOne
    exact zero_ne_one hOne
  have hEntry (i j : Fin 3) : ‖entryLp Ω i j (hA.toLp A)‖ ≤
      ((1 + P) * (9 * B)) * ‖E‖ + Q * ‖V‖ := by
    let g := entryLp Ω i j (hA.toLp A)
    let c := ⟪g, W⟫_ℝ / ‖W‖ ^ 2
    let q := g - c • W
    have hMean : ⟪q, W⟫_ℝ = 0 := by
      dsimp only [q]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      dsimp only [c]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hW), sub_self]
    have hDecomp : g = q + c • W := (sub_add_cancel _ _).symm
    have hQn := norm_gradient_fluctuation_le hB hLift hWeak hv hA i j hDecomp hMean
    have hWeak' : ⟪g, ψLp⟫_ℝ = -⟪velocityEntryLp Ω i V, (hDerivative j).toLp (testPartial j ψ)⟫_ℝ := by
      rw [inner_eq_integral_reversed (entryLp_toLp_ae i j hA) hψLp.coeFn_toLp,
        inner_eq_integral_reversed (velocityEntryLp_toLp_ae i hv) (hDerivative j).coeFn_toLp]
      linarith only [hTestPair i j]
    refine (scalar_korn_from_fluctuation hDecomp hOne hWeak').trans ?_
    have hWP : ‖W‖ * ‖ψLp‖ ≤ P := hTest
    have hWQ : ‖W‖ * ‖(hDerivative j).toLp (testPartial j ψ)‖ ≤ Q := hTestDeriv j
    calc
      _ ≤ (1 + P) * (9 * B * ‖E‖) + Q * ‖V‖ := add_le_add
        (mul_le_mul (add_le_add le_rfl hWP) hQn (norm_nonneg _) (by positivity))
        (mul_le_mul hWQ (norm_velocityEntryLp_le Ω i V) (norm_nonneg _) hQ)
      _ = _ := by ring
  have hGrad : ‖hA.toLp A‖ ≤ 9 * (((1 + P) * (9 * B)) * ‖E‖ + Q * ‖V‖) := by
    refine (norm_Lp_gradient_le_sum_entries (hA.toLp A)).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (((1 + P) * (9 * B)) * ‖E‖ + Q * ‖V‖) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hEntry i j
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  change ‖V‖ + ‖hA.toLp A‖ ≤ _
  refine (add_le_add (le_refl ‖V‖) hGrad).trans ?_
  have hCoeff₁ : 0 ≤ (1 + P) * B := mul_nonneg (by linarith only [hP]) hB
  change ‖V‖ + 9 * (((1 + P) * (9 * B)) * ‖E‖ + Q * ‖V‖) ≤
    (1 + 81 * B * (1 + P) + 9 * Q) * (‖E‖ + ‖V‖)
  nlinarith only [norm_nonneg E, mul_nonneg hQ (norm_nonneg E), mul_nonneg hCoeff₁ (norm_nonneg V)]

set_option maxHeartbeats 1200000 in
/-- A smooth compactly supported normalized test supplies the pairings in the quantitative
Korn estimate. -/
theorem weak_korn_of_normalized_test {Ω : Set Cartesian} [IsFiniteMeasure (volume.restrict Ω)]
    {B P Q : ℝ} (hB : 0 ≤ B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hLift : HasZeroTraceDivergenceLift Ω B) {ψ : Cartesian → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hNorm : (∫ x in Ω, ψ x) = 1)
    (hψLp : MemLp ψ 2 (volume.restrict Ω))
    (hDerivative : ∀ j : Fin 3, MemLp (testPartial j ψ) 2 (volume.restrict Ω))
    (hTest : ‖oneLp Ω‖ * ‖hψLp.toLp ψ‖ ≤ P)
    (hTestDeriv : ∀ j : Fin 3, ‖oneLp Ω‖ * ‖(hDerivative j).toLp (testPartial j ψ)‖ ≤ Q)
    {v : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume Ω v A) (hv : MemLp v 2 (volume.restrict Ω))
    (hA : MemLp A 2 (volume.restrict Ω)) :
    ‖hv.toLp v‖ + ‖hA.toLp A‖ ≤
      (1 + 81 * B * (1 + P) + 9 * Q) * (‖strainLp Ω (hA.toLp A)‖ + ‖hv.toLp v‖) :=
  weak_korn_of_scalar_test hB hP hQ hLift hNorm hψLp hDerivative hTest hTestDeriv hWeak hv hA
    (weakDerivative_coordinate hWeak hv hA hψ hψc hψΩ)

set_option maxHeartbeats 1600000 in
/-- The weak first Korn inequality on a nonempty open finite-measure domain with a bounded
zero-trace divergence lift. -/
theorem exists_weak_korn_constant {Ω : Set Cartesian} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {B : ℝ} (hB : 0 ≤ B)
    (hLift : HasZeroTraceDivergenceLift Ω B) :
    ∃ C > 0, ∀ {v : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
      (_ : WeakDerivative volume Ω v A) (hv : MemLp v 2 (volume.restrict Ω))
      (hA : MemLp A 2 (volume.restrict Ω)),
      ‖hv.toLp v‖ + ‖hA.toLp A‖ ≤ C * (‖strainLp Ω (hA.toLp A)‖ + ‖hv.toLp v‖) := by
  obtain ⟨ψ, hψ, hψc, hψΩ, hNorm⟩ := exists_normalized_smooth_test hΩ hne
  have hψLp : MemLp ψ 2 (volume.restrict Ω) := hψ.continuous.memLp_of_hasCompactSupport hψc
  have hD (j : Fin 3) : MemLp (testPartial j ψ) 2 (volume.restrict Ω) :=
    (contDiff_partial hψ j).continuous.memLp_of_hasCompactSupport (hasCompactSupport_partial hψc j)
  let P := ‖oneLp Ω‖ * ‖hψLp.toLp ψ‖
  let Q := ∑ j : Fin 3, ‖oneLp Ω‖ * ‖(hD j).toLp (testPartial j ψ)‖
  have hP : 0 ≤ P := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hQj (j : Fin 3) : ‖oneLp Ω‖ * ‖(hD j).toLp (testPartial j ψ)‖ ≤ Q :=
    Finset.single_le_sum (f := fun k : Fin 3 => ‖oneLp Ω‖ * ‖(hD k).toLp (testPartial k ψ)‖)
      (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)
  have hSum : 0 ≤ 81 * B * (1 + P) := mul_nonneg (mul_nonneg (by norm_num) hB)
    (add_nonneg zero_le_one hP)
  have hLast : 0 ≤ 9 * Q := mul_nonneg (by norm_num) hQ
  refine ⟨1 + 81 * B * (1 + P) + 9 * Q, by linarith only [hSum, hLast], ?_⟩
  intro v A hWeak hv hA
  exact weak_korn_of_normalized_test hB hP hQ hLift hψ hψc hψΩ hNorm hψLp hD le_rfl hQj hWeak hv hA

end

end DropFormation.Manuscript.AppA.Lemma02WeakKorn
