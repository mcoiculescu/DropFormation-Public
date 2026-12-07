import DropFormation.Manuscript.S05.WindowGradedPowers
import DropFormation.Manuscript.S05.WindowOrderNineLeibniz
import DropFormation.Manuscript.S06.Prop01HolderCalculus

/-!
# The nine differentiated frame terms in the central forcing

The derivative of the frame primitive is `2U/h`. The binomial rule for
that product gives the corrected velocity, the reciprocal, and the graph
jet as three separate factors. A remote term can use the boundedness of
the last two factors, while the local term gains `κ + 1` powers.
-/

namespace DropFormation.Manuscript.S05.WindowBetaForcing

open MeasureTheory Set
open scoped BigOperators ContDiff
open AppC.Lemma06Kinematics WindowGradedPowers WindowOrderNineLeibniz
open S06.Prop01HolderCalculus

noncomputable def betaTermCoefficient (i p : ℕ) : ℝ :=
  2 * ((9 : ℕ).choose (i + 1) : ℝ) * (i.choose p : ℝ)

theorem betaTermCoefficient_nonneg (i p : ℕ) : 0 ≤ betaTermCoefficient i p := by
  unfold betaTermCoefficient
  positivity

noncomputable def betaForcingCoefficient : ℝ :=
  ∑ i ∈ Finset.range 9, ∑ p ∈ Finset.range (i + 1), 4 * betaTermCoefficient i p

theorem betaForcingCoefficient_nonneg : 0 ≤ betaForcingCoefficient := by
  unfold betaForcingCoefficient
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ =>
    mul_nonneg (by norm_num) (betaTermCoefficient_nonneg i p)

/-- Expand the actual primitive derivative into the two binomial sums. -/
theorem betaLeibniz_eq_sum {h : ℝ → ℝ} {u : Cartesian → Cartesian} {e z : ℝ}
    {J : Set ℝ} (hJ : IsOpen J) (hz : z ∈ J)
    (hInt : ∀ x ∈ J, IntervalIntegrable (frameIntegrand h u e) volume 0 x)
    (hCont : ContinuousOn (frameIntegrand h u e) J)
    (hU : ContDiffAt ℝ 8 (correctedGraphVelocity h u e) z)
    (hInv : ContDiffAt ℝ 8 (fun x => (h x)⁻¹) z) :
    betaLeibniz h (framePrimitive h u e) z =
      ∑ i ∈ Finset.range 9, ∑ p ∈ Finset.range (i + 1), betaTermCoefficient i p *
        (iteratedDeriv p (correctedGraphVelocity h u e) z *
          iteratedDeriv (i - p) (fun x => (h x)⁻¹) z * iteratedDeriv (9 - i) h z) := by
  rw [betaLeibniz_framePrimitive_eq hJ hz hInt hCont]
  apply Finset.sum_congr rfl
  intro i hi
  have hi₈ : i ≤ 8 := by
    have := Finset.mem_range.mp hi
    omega
  have hiC : (i : ℕ∞ω) ≤ 8 := by exact_mod_cast hi₈
  have hF : frameIntegrand h u e = fun x => 2 * (correctedGraphVelocity h u e x * (h x)⁻¹) := by
    funext x
    simp only [frameIntegrand, div_eq_mul_inv, mul_assoc]
  rw [hF, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (hU.of_le hiC) (hInv.of_le hiC),
    ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  unfold betaTermCoefficient
  ring

private theorem weighted_beta_product_le {a b c ε E κ : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hE : 0 ≤ E) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hExp : κ + 1 ≤ a + b + c) :
    (ε ^ a + E) * ε ^ b * ε ^ c ≤ ε ^ (κ + 1) + E := by
  have hLocal : ε ^ a * ε ^ b * ε ^ c ≤ ε ^ (κ + 1) := by
    rw [← Real.rpow_add hε, ← Real.rpow_add hε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ hExp
  have hOther : ε ^ b * ε ^ c ≤ 1 := by
    rw [← Real.rpow_add hε]
    exact Real.rpow_le_one hε.le hε₁ (add_nonneg hb hc)
  calc
    _ = ε ^ a * ε ^ b * ε ^ c + E * (ε ^ b * ε ^ c) := by ring
    _ ≤ ε ^ (κ + 1) + E * 1 := add_le_add hLocal (mul_le_mul_of_nonneg_left hOther hE)
    _ = _ := by rw [mul_one]

/-- Bound all nine frame Leibniz terms once the corrected velocity and
reciprocal jets are supplied on the same central interval. The scale `E`
is the common screened error in the corrected velocity estimates. -/
theorem holder_betaLeibniz {h : ℝ → ℝ} {u : Cartesian → Cartesian} {e σ κ ε C E : ℝ}
    {I J : Set ℝ} (hJ : IsOpen J) (hI : I ⊆ J)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hκ : 1 ≤ κ) (hκ₅ : κ ≤ 5) (hE : 0 ≤ E)
    (hInt : ∀ x ∈ J, IntervalIntegrable (frameIntegrand h u e) volume 0 x)
    (hCont : ContinuousOn (frameIntegrand h u e) J)
    (hUSmooth : ContDiffOn ℝ 8 (correctedGraphVelocity h u e) J)
    (hInvSmooth : ContDiffOn ℝ 8 (fun x => (h x)⁻¹) J)
    (hU : ∀ p : ℕ, p ≤ 8 → HolderBound I σ (C * (ε ^ max 1 (min (p : ℝ) κ) + E))
      (C * (ε ^ max 1 (min (p : ℝ) κ) + E)) (iteratedDeriv p (correctedGraphVelocity h u e)))
    (hInv : ∀ q : ℕ, q ≤ 8 → HolderBound I σ (C * ε ^ min (q : ℝ) κ)
      (C * ε ^ min (q : ℝ) κ) (iteratedDeriv q (fun x => (h x)⁻¹)))
    (hHeight : ∀ r : ℕ, 1 ≤ r → r ≤ 9 → HolderBound I σ (C * ε ^ min (r : ℝ) κ)
      (C * ε ^ min (r : ℝ) κ) (iteratedDeriv r h)) :
    HolderBound I σ (betaForcingCoefficient * (C ^ 3 * (ε ^ (κ + 1) + E)))
      (betaForcingCoefficient * (C ^ 3 * (ε ^ (κ + 1) + E)))
      (betaLeibniz h (framePrimitive h u e)) := by
  let R := ε ^ (κ + 1) + E
  let term (i p : ℕ) (z : ℝ) := betaTermCoefficient i p *
    (iteratedDeriv p (correctedGraphVelocity h u e) z *
      iteratedDeriv (i - p) (fun x => (h x)⁻¹) z * iteratedDeriv (9 - i) h z)
  have hC : 0 ≤ C := by simpa only [Nat.cast_zero, min_eq_left (zero_le_one.trans hκ),
    Real.rpow_zero, mul_one] using (hInv 0 (by decide)).bound_nonneg
  have hTerm (i : ℕ) (hi : i ∈ Finset.range 9) (p : ℕ) (hp : p ∈ Finset.range (i + 1)) :
      HolderBound I σ (4 * betaTermCoefficient i p * (C ^ 3 * R))
        (4 * betaTermCoefficient i p * (C ^ 3 * R)) (term i p) := by
    have hi₈ : i ≤ 8 := by
      have := Finset.mem_range.mp hi
      omega
    have hpi : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hq₈ : i - p ≤ 8 := (Nat.sub_le _ _).trans hi₈
    have hr₁ : 1 ≤ 9 - i := by omega
    have hr₉ : 9 - i ≤ 9 := Nat.sub_le _ _
    have hPowers := weighted_beta_product_le hε hε₁ hE
      (le_min (Nat.cast_nonneg (i - p)) (zero_le_one.trans hκ))
      (le_min (Nat.cast_nonneg (9 - i)) (zero_le_one.trans hκ))
      (driftTerm_truncatedOrders_ge hκ hκ₅ hr₁ (by omega : p + (i - p) + (9 - i) = 9))
    have hThree := ((hU p (hpi.trans hi₈)).mul_same (hInv (i - p) hq₈)).mul_same
      (hHeight (9 - i) hr₁ hr₉)
    have hScaled := hThree.scale (betaTermCoefficient i p)
    have hCoeff := betaTermCoefficient_nonneg i p
    rw [abs_of_nonneg hCoeff] at hScaled
    have hBound : betaTermCoefficient i p * (2 * (2 * (C * (ε ^ max 1 (min (p : ℝ) κ) + E)) *
        (C * ε ^ min ((i - p : ℕ) : ℝ) κ)) * (C * ε ^ min ((9 - i : ℕ) : ℝ) κ)) ≤
        4 * betaTermCoefficient i p * (C ^ 3 * R) := by
      calc
        _ = (4 * betaTermCoefficient i p * C ^ 3) *
            ((ε ^ max 1 (min (p : ℝ) κ) + E) * ε ^ min ((i - p : ℕ) : ℝ) κ *
              ε ^ min ((9 - i : ℕ) : ℝ) κ) := by ring
        _ ≤ (4 * betaTermCoefficient i p * C ^ 3) * R :=
          mul_le_mul_of_nonneg_left hPowers (by positivity)
        _ = _ := by ring
    exact hScaled.weaken hBound hBound
  have hSummed := holderBound_finset_sum (Finset.range 9)
    (fun i z => ∑ p ∈ Finset.range (i + 1), term i p z)
    (fun i => ∑ p ∈ Finset.range (i + 1), 4 * betaTermCoefficient i p * (C ^ 3 * R))
    (fun i hi => holderBound_finset_sum (Finset.range (i + 1)) (term i)
      (fun p => 4 * betaTermCoefficient i p * (C ^ 3 * R)) (hTerm i hi))
  simp_rw [← Finset.sum_mul] at hSummed
  refine hSummed.congr ?_
  intro z hz
  exact (betaLeibniz_eq_sum hJ (hI hz) hInt hCont
    (hUSmooth.contDiffAt (hJ.mem_nhds (hI hz))) (hInvSmooth.contDiffAt (hJ.mem_nhds (hI hz)))).symm

end DropFormation.Manuscript.S05.WindowBetaForcing
