import DropFormation.Manuscript.AppA.Lemma02WeakKorn
import DropFormation.Manuscript.AppC.Lemma02Stress

/-!
# Pressure from the zero-trace divergence lift and one mean correction

The weak stress pairing extends to the closure of the interior test
gradients. An end-zero correction of integral one supplies the part of
the pressure that has nonzero mean.
-/

open ContinuousLinearMap Filter MeasureTheory Set
open scoped InnerProductSpace

namespace DropFormation.Manuscript.AppC.Lemma02LpPressure

open AppA.Lemma02ZeroTrace AppA.Lemma02WeakKorn Lemma02Stress

noncomputable def slabStressPairing (Ω : Set Cartesian) (p : ScalarLp Ω)
    (D G : GradientLp Ω) : ℝ :=
  2 * (∑ j : Fin 3, ∑ i : Fin 3, ⟪entryLp Ω i j D, entryLp Ω i j G⟫_ℝ) -
    ⟪p, divergenceLp Ω G⟫_ℝ

/-- The continuous pairing is the integral of the physical stress contraction. -/
theorem slabStressPairing_eq_integral (Ω : Set Cartesian) (p : ScalarLp Ω)
    (A G : GradientLp Ω) : slabStressPairing Ω p (strainLp Ω A) G =
      ∫ x in Ω, frobeniusPairing (stress 1 (p x) (A x)) (G x) := by
  let μ := volume.restrict Ω
  let D := strainLp Ω A
  let t (i j : Fin 3) (x : Cartesian) :=
    strain (A x) (EuclideanSpace.single j 1) i * G x (EuclideanSpace.single j 1) i
  have hD (i j : Fin 3) : entryLp Ω i j D =ᵐ[μ]
      fun x => strain (A x) (EuclideanSpace.single j 1) i := by
    filter_upwards [entryLp_ae Ω i j D, strainLp_ae Ω A] with x h₁ h₂
    rw [h₁, h₂]
  have hEntryI (i j : Fin 3) : Integrable (t i j) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (entryLp Ω i j D) (entryLp Ω i j G)).congr ?_
    filter_upwards [hD i j, entryLp_ae Ω i j G] with x h₁ h₂
    change ⟪entryLp Ω i j D x, entryLp Ω i j G x⟫_ℝ = t i j x
    rw [h₁, h₂, Real.inner_apply]
  have hEntryEq (i j : Fin 3) : ⟪entryLp Ω i j D, entryLp Ω i j G⟫_ℝ = ∫ x in Ω, t i j x := by
    rw [inner_eq_integral_reversed (hD i j) (entryLp_ae Ω i j G)]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have hPoint (x : Cartesian) : frobeniusPairing (strain (A x)) (G x) =
      ∑ j : Fin 3, ∑ i : Fin 3, t i j x := by
    simp only [frobeniusPairing, PiLp.inner_apply, Real.inner_apply, t]
    rfl
  have hF : Integrable (fun x => frobeniusPairing (strain (A x)) (G x)) μ := by
    refine (integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun i _ => hEntryI i j).congr ?_
    exact Eventually.of_forall fun x => (hPoint x).symm
  have hFInt : (∫ x in Ω, frobeniusPairing (strain (A x)) (G x)) =
      ∑ j : Fin 3, ∑ i : Fin 3, ⟪entryLp Ω i j D, entryLp Ω i j G⟫_ℝ := by
    calc
      _ = ∫ x in Ω, ∑ j : Fin 3, ∑ i : Fin 3, t i j x :=
        integral_congr_ae (Eventually.of_forall hPoint)
      _ = ∑ j : Fin 3, ∫ x in Ω, ∑ i : Fin 3, t i j x :=
        integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hEntryI i j
      _ = _ := by
        apply Finset.sum_congr rfl fun j _ => ?_
        calc
          _ = ∑ i : Fin 3, ∫ x in Ω, t i j x := integral_finsetSum _ fun i _ => hEntryI i j
          _ = _ := Finset.sum_congr rfl fun i _ => (hEntryEq i j).symm
  have hDiv := divergenceLp_ae Ω G
  have hProd : Integrable (fun x => p x * divergenceOf (G x)) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) p (divergenceLp Ω G)).congr ?_
    filter_upwards [hDiv] with x hx
    change ⟪p x, divergenceLp Ω G x⟫_ℝ = p x * divergenceOf (G x)
    rw [hx, Real.inner_apply]
  have hPInt : (∫ x in Ω, p x * divergenceOf (G x)) = ⟪p, divergenceLp Ω G⟫_ℝ := by
    rw [inner_eq_integral_reversed (EventuallyEq.rfl : p =ᵐ[μ] fun x => p x) hDiv]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  symm
  calc
    _ = ∫ x in Ω, 2 * frobeniusPairing (strain (A x)) (G x) - p x * divergenceOf (G x) :=
      integral_congr_ae (Eventually.of_forall fun x => stress_pairing (p x) (A x) (G x))
    _ = 2 * (∫ x in Ω, frobeniusPairing (strain (A x)) (G x)) -
        ∫ x in Ω, p x * divergenceOf (G x) := by
      have hSplit := integral_sub (hF.const_mul 2) hProd
      rw [integral_const_mul] at hSplit
      exact hSplit
    _ = _ := by rw [hFInt, hPInt, slabStressPairing]

theorem continuous_slabStressPairing (Ω : Set Cartesian) (p : ScalarLp Ω) (D : GradientLp Ω) :
    Continuous (slabStressPairing Ω p D) := by
  have hEntry (i j : Fin 3) : Continuous fun G : GradientLp Ω =>
      ⟪entryLp Ω i j D, entryLp Ω i j G⟫_ℝ :=
    continuous_const.inner (entryLp Ω i j).continuous
  have hSum : Continuous fun G : GradientLp Ω =>
      ∑ j : Fin 3, ∑ i : Fin 3, ⟪entryLp Ω i j D, entryLp Ω i j G⟫_ℝ :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => hEntry i j
  have hDiv : Continuous fun G : GradientLp Ω => ⟪p, divergenceLp Ω G⟫_ℝ :=
    continuous_const.inner (divergenceLp Ω).continuous
  unfold slabStressPairing
  exact (continuous_const.mul hSum).sub hDiv

private theorem slabStressPairing_add_smul (Ω : Set Cartesian) (p : ScalarLp Ω)
    (D G H : GradientLp Ω) (m : ℝ) :
    slabStressPairing Ω p D (G + m • H) =
      slabStressPairing Ω p D G + m * slabStressPairing Ω p D H := by
  simp only [slabStressPairing, map_add, map_smul, inner_add_right,
    real_inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem strainPairing_le (Ω : Set Cartesian) (D G : GradientLp Ω) :
    (∑ j : Fin 3, ∑ i : Fin 3, ⟪entryLp Ω i j D, entryLp Ω i j G⟫_ℝ) ≤ 9 * ‖D‖ * ‖G‖ := by
  have hEntry (i j : Fin 3) :
      ⟪entryLp Ω i j D, entryLp Ω i j G⟫_ℝ ≤ ‖D‖ * ‖G‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul (norm_entryLp_le Ω i j D)
      (norm_entryLp_le Ω i j G) (norm_nonneg _) (norm_nonneg _))
  calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, ‖D‖ * ‖G‖ :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hEntry i j
    _ = _ := by simp only [Fin.sum_univ_three]; ring

theorem pressure_norm_le_of_zeroTrace_and_meanLift {Ω : Set Cartesian}
    [IsFiniteMeasure (volume.restrict Ω)] {B : ℝ} (hB : 0 ≤ B)
    (hLift : HasZeroTraceDivergenceLift Ω B) {p : ScalarLp Ω} {D : GradientLp Ω}
    (hTests : ∀ G ∈ smoothTestGradients Ω, slabStressPairing Ω p D G = 0)
    {G₁ : GradientLp Ω} (hMean : (∫ x in Ω, divergenceLp Ω G₁ x) = 1)
    (hMeanTest : slabStressPairing Ω p D G₁ = 0) :
    ‖p‖ ≤ 18 * (B * (1 + ‖oneLp Ω‖ * ‖divergenceLp Ω G₁‖) + ‖oneLp Ω‖ * ‖G₁‖) * ‖D‖ := by
  let μ := volume.restrict Ω
  let q₁ := divergenceLp Ω G₁
  let m := ∫ x in Ω, p x
  let q := p - m • q₁
  let C := B * (1 + ‖oneLp Ω‖ * ‖q₁‖) + ‖oneLp Ω‖ * ‖G₁‖
  have hqCoe : (q : Cartesian → ℝ) =ᵐ[μ] fun x => p x - m * q₁ x := by
    filter_upwards [Lp.coeFn_sub p (m • q₁), Lp.coeFn_smul m q₁] with x h₁ h₂
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul]
  have hpInt : Integrable (fun x => p x) μ := (Lp.memLp p).integrable (by norm_num)
  have hq₁Int : Integrable (fun x => q₁ x) μ := (Lp.memLp q₁).integrable (by norm_num)
  have hqMean : (∫ x in Ω, q x) = 0 := by
    rw [integral_congr_ae hqCoe, integral_sub hpInt (hq₁Int.const_mul m), integral_const_mul]
    change m - m * (∫ x in Ω, divergenceLp Ω G₁ x) = 0
    rw [hMean, mul_one, sub_self]
  have hOne : oneLp Ω =ᵐ[μ] fun _ => (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  have hMeanPair : ⟪oneLp Ω, p⟫_ℝ = m := by
    have hpCoe : p =ᵐ[μ] (fun x => p x) := EventuallyEq.rfl
    simpa only [mul_one, m] using inner_eq_integral_reversed hOne hpCoe
  have hMeanBound : |m| ≤ ‖oneLp Ω‖ * ‖p‖ := by
    rw [← hMeanPair]
    exact abs_real_inner_le_norm _ _
  have hQNorm : ‖q‖ ≤ (1 + ‖oneLp Ω‖ * ‖q₁‖) * ‖p‖ := by
    calc
      _ ≤ ‖p‖ + ‖m • q₁‖ := norm_sub_le _ _
      _ = ‖p‖ + |m| * ‖q₁‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖p‖ + (‖oneLp Ω‖ * ‖p‖) * ‖q₁‖ := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hMeanBound (norm_nonneg q₁))
      _ = _ := by ring
  obtain ⟨G, hG, hDiv, hGBound⟩ := hLift q hqMean
  have hClosed : IsClosed {G : GradientLp Ω | slabStressPairing Ω p D G = 0} :=
    isClosed_eq (continuous_slabStressPairing Ω p D) continuous_const
  have hZero : slabStressPairing Ω p D G = 0 :=
    (closure_minimal (fun _ h => hTests _ h) hClosed) hG
  let W := G + m • G₁
  have hWDiv : divergenceLp Ω W = p := by
    dsimp only [W]
    rw [map_add, map_smul, hDiv]
    exact sub_add_cancel p (m • q₁)
  have hWTest : slabStressPairing Ω p D W = 0 := by
    rw [show W = G + m • G₁ from rfl, slabStressPairing_add_smul, hZero, hMeanTest,
      mul_zero, add_zero]
  have hWBound : ‖W‖ ≤ C * ‖p‖ := by
    calc
      _ ≤ ‖G‖ + ‖m • G₁‖ := norm_add_le _ _
      _ = ‖G‖ + |m| * ‖G₁‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ B * ((1 + ‖oneLp Ω‖ * ‖q₁‖) * ‖p‖) + (‖oneLp Ω‖ * ‖p‖) * ‖G₁‖ :=
        add_le_add (hGBound.trans (mul_le_mul_of_nonneg_left hQNorm hB))
          (mul_le_mul_of_nonneg_right hMeanBound (norm_nonneg _))
      _ = _ := by dsimp only [C]; ring
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  by_cases hpZero : ‖p‖ = 0
  · change ‖p‖ ≤ 18 * C * ‖D‖
    rw [hpZero]
    positivity
  have hpPos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpZero)
  change ‖p‖ ≤ 18 * C * ‖D‖
  apply le_of_mul_le_mul_right _ hpPos
  have hPIdentity : ‖p‖ ^ 2 = 2 * (∑ j : Fin 3, ∑ i : Fin 3,
      ⟪entryLp Ω i j D, entryLp Ω i j W⟫_ℝ) := by
    rw [slabStressPairing, hWDiv, real_inner_self_eq_norm_sq] at hWTest
    linarith only [hWTest]
  calc
    ‖p‖ * ‖p‖ = ‖p‖ ^ 2 := (pow_two _).symm
    _ = _ := hPIdentity
    _ ≤ 2 * (9 * ‖D‖ * ‖W‖) := mul_le_mul_of_nonneg_left (strainPairing_le Ω D W) (by norm_num)
    _ ≤ 2 * (9 * ‖D‖ * (C * ‖p‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWBound (by positivity)) (by norm_num)
    _ = _ := by ring

end DropFormation.Manuscript.AppC.Lemma02LpPressure
