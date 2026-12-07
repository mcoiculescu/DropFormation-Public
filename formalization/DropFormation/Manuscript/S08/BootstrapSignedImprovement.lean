import DropFormation.Manuscript.S08.BootstrapSignedCoefficients
import DropFormation.Manuscript.S08.BootstrapSignedEntry
import DropFormation.Manuscript.S08.BootstrapSignedProfileJets
import DropFormation.Manuscript.S08.BootstrapSignedSlope
import DropFormation.Manuscript.S08.BootstrapSignedWeightedEquation

/-!
The signed-branch part of the derivative improvement in Proposition 8.1.
The literal weighted inverse-chart equations supply the exact rows for the
comparison, and the last-entry segment supplies their initial data.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.BootstrapSignedImprovement

open MeasureTheory Set
open scoped BigOperators
open Similarity S03.Prop01
open S06.Prop01Tension (labelBracket)
open AppF.Lemma05SpatialJets (ContinuousSpatialJetsOn)
open Filter Metric
open scoped Topology
open BootstrapSignedCoefficients BootstrapSignedEntry BootstrapSignedMaxGronwall
open BootstrapSignedProfileJets BootstrapSignedSlope BootstrapSignedWeightedEquation

/-- The signed drift of the selected profile. -/
abbrev selectedDrift := drift deltaZero two_lt_deltaZero

/-- The actual signed velocity in the fixed-label law. -/
def velocity (p : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  responseRate deltaZero * y + p t * selectedDrift y + W t y

/-- A signed derivative divided by the local length after rescaling. This
also gives the zeroth-order quantity W/h. -/
def scaledJet (f : ℝ → ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  labelBracket x ^ j * iteratedDeriv j f x / labelBracket x

theorem scaledJet_zero (f : ℝ → ℝ) (x : ℝ) : scaledJet f x 0 = f x / labelBracket x := by
  simp only [scaledJet, pow_zero, iteratedDeriv_zero, one_mul]

theorem scaledJet_succ (f : ℝ → ℝ) (x : ℝ) (j : ℕ) :
    scaledJet f x (j + 1) = labelBracket x ^ j * iteratedDeriv (j + 1) f x := by
  rw [scaledJet, pow_succ, mul_right_comm (labelBracket x ^ j),
    mul_div_cancel_right₀ _ (labelBracket_pos x).ne']

theorem scaledJet_one (f : ℝ → ℝ) (x : ℝ) : scaledJet f x 1 = deriv f x := by
  simpa only [zero_add, pow_zero, one_mul, iteratedDeriv_one] using scaledJet_succ f x 0

theorem abs_scaledJet_eq (f : ℝ → ℝ) (x : ℝ) (j : ℕ) :
    |scaledJet f x j| = labelBracket x ^ ((j : ℝ) - 1) * |iteratedDeriv j f x| := by
  rw [scaledJet, Real.rpow_sub_one (labelBracket_pos x).ne', Real.rpow_natCast,
    abs_div, abs_mul, abs_of_nonneg (pow_nonneg (labelBracket_pos x).le j),
    abs_of_pos (labelBracket_pos x)]
  ring

private theorem selectedDrift_contDiff : ContDiff ℝ 4 selectedDrift := by
  have hB : ContDiff ℝ 4 (responseModulation deltaZero two_lt_deltaZero) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      (S04.Prop02Volterra.responseModulation_analyticAt deltaZero two_lt_deltaZero y).contDiffAt
  exact contDiff_id.mul (contDiff_const.add hB)

private theorem velocity_deriv {p : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {t y : ℝ}
    (hW : DifferentiableAt ℝ (W t) y) :
    deriv (velocity p W t) y =
      responseRate deltaZero + p t * deriv selectedDrift y + deriv (W t) y := by
  have hg : DifferentiableAt ℝ selectedDrift y :=
    selectedDrift_contDiff.differentiable (by norm_num) y
  exact ((((hasDerivAt_id y).const_mul (responseRate deltaZero)).add
    (hg.hasDerivAt.const_mul (p t))).add hW.hasDerivAt).deriv.trans (by ring)

private theorem scaledJet_velocity {p : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {j : ℕ} {t y : ℝ}
    (hj : 2 ≤ j) (hj₄ : j ≤ 4) (hW : ContDiffAt ℝ 4 (W t) y) :
    scaledJet (velocity p W t) y j =
      p t * scaledJet selectedDrift y j + scaledJet (W t) y j := by
  have hWj : ContDiffAt ℝ j (W t) y := hW.of_le (by exact_mod_cast hj₄)
  have hGj : ContDiffAt ℝ j selectedDrift y :=
    (selectedDrift_contDiff.of_le (by exact_mod_cast hj₄)).contDiffAt
  have hLinear : ContDiffAt ℝ j (fun x : ℝ => responseRate deltaZero * x) y :=
    contDiffAt_const.mul contDiffAt_id
  have hDrift : ContDiffAt ℝ j (fun x => p t * selectedDrift x) y := contDiffAt_const.mul hGj
  have hZ : j ≠ 0 := by omega
  have hO : j ≠ 1 := by omega
  have hJet : iteratedDeriv j (velocity p W t) y =
      p t * iteratedDeriv j selectedDrift y + iteratedDeriv j (W t) y := by
    unfold velocity
    rw [iteratedDeriv_fun_add (hLinear.add hDrift) hWj,
      iteratedDeriv_fun_add hLinear hDrift, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_id, ite_eq_right hZ, ite_eq_right hO, mul_zero, zero_add]
  simp only [scaledJet, hJet]
  ring

private theorem continuous_labelBracket : Continuous labelBracket := by
  unfold labelBracket
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))

private theorem continuousOn_scaledJet {a b : ℝ} {X : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {j : ℕ}
    (hX : ContinuousOn X (Icc a b))
    (hW : ContinuousOn (fun t => iteratedDeriv j (W t) (X t)) (Icc a b)) :
    ContinuousOn (fun t => scaledJet (W t) (X t) j) (Icc a b) :=
  (((continuous_labelBracket.comp_continuousOn hX).pow j).mul hW).div
    (continuous_labelBracket.comp_continuousOn hX) (fun t _ => (labelBracket_pos (X t)).ne')

/-- The interval budget for the logarithmic slope also suffices for the
triangular row sums. -/
private theorem row_residual_budget {a b : ℝ} {M D : ℝ → ℝ} (hab : a ≤ b)
    (hMC : ContinuousOn M (Icc a b)) (hDC : ContinuousOn D (Icc a b))
    (hR : (∫ t in a..b, |M t| + D t) ≤ 1 / 20) :
    (∫ t in a..b, |M t| + 20 * D t) ≤ 1 := by
  have hF : ContinuousOn (fun t => |M t| + 20 * D t) (Icc a b) :=
    hMC.abs.add (continuousOn_const.mul hDC)
  have hG : ContinuousOn (fun t => 20 * (|M t| + D t)) (Icc a b) :=
    continuousOn_const.mul (hMC.abs.add hDC)
  calc
    _ ≤ ∫ t in a..b, 20 * (|M t| + D t) :=
      intervalIntegral.integral_mono_on hab (hF.intervalIntegrable_of_Icc hab)
        (hG.intervalIntegrable_of_Icc hab) fun t _ => by linarith only [abs_nonneg (M t)]
    _ ≤ 1 := by rw [intervalIntegral.integral_const_mul]; linarith only [hR]

private theorem weighted_higher_velocity {p : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {t y : ℝ}
    {j : ℕ} (hj : 2 ≤ j) (hj₄ : j ≤ 4) (hW : ContDiffAt ℝ 4 (W t) y) :
    labelBracket y ^ (j - 1) * iteratedDeriv j (velocity p W t) y =
      p t * scaledJet selectedDrift y j + scaledJet (W t) y j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simpa only [scaledJet_succ, Nat.succ_sub_one] using scaledJet_velocity (p := p) hj hj₄ hW

set_option maxHeartbeats 1600000 in
/-- On a signed segment the local fixed-label equations give the slope
and all four weighted derivative bounds. The forcing bound is stated
for its actual signed jets. The incoming data may be initial or core-entry
data. -/
theorem signed_estimates_on_segment
    {a b s r B N₀ : ℝ} {S L W : ℝ → ℝ → ℝ}
    {p M₁ D_W slopeScale intercept : ℝ → ℝ}
    (hab : a ≤ b) (hr : 0 < r) (hB : 0 ≤ B)
    (hG : ∀ x : ℝ, ∀ j ≤ 4,
      labelBracket x ^ j * |iteratedDeriv j selectedDrift x| ≤ B * labelBracket x)
    (hL : ContinuousSpatialJetsOn 4 (fun (t : Icc a b) => L t) (univ ×ˢ ball s r))
    (hFlux : ContinuousSpatialJetsOn 4
      (fun (t : Icc a b) y => velocity p W t (L t y)) (univ ×ˢ ball s r))
    (hS : ∀ t ∈ Icc a b, ContDiffAt ℝ 4 (S t) (L t s))
    (hW : ∀ t ∈ Icc a b, ContDiffAt ℝ 4 (W t) (L t s))
    (hFlow : ∀ t ∈ Icc a b, ∀ y ∈ ball s r,
      HasDerivWithinAt (fun τ => L τ y) (velocity p W t (L t y)) (Icc a b) t)
    (hAffine : ∀ t ∈ Icc a b, S t ∘ L t =ᶠ[𝓝 s] fun y => slopeScale t * y + intercept t)
    (hScale₀ : ∀ t ∈ Icc a b, slopeScale t ≠ 0)
    (hScale : ∀ t ∈ Icc a b, HasDerivWithinAt slopeScale
      ((responseRate deltaZero + p t + M₁ t) * slopeScale t) (Icc a b) t)
    (hV : ∀ j ∈ Set.Icc (1 : ℕ) 4, ContinuousOn (weightedJet j S L s) (Icc a b))
    (hV₁ : ∀ t ∈ Icc a b, 0 < weightedJet 1 S L s t)
    (hWC : ∀ j ≤ 4, ContinuousOn (fun t => iteratedDeriv j (W t) (L t s)) (Icc a b))
    (hWBound : ∀ t ∈ Icc a b, ∀ (j : ℕ), j ≤ 4 →
      labelBracket (L t s) ^ ((j : ℝ) - 1) * |iteratedDeriv j (W t) (L t s)| ≤ D_W t)
    (hpC : ContinuousOn p (Icc a b)) (hMC : ContinuousOn M₁ (Icc a b))
    (hDC : ContinuousOn D_W (Icc a b))
    (hp : (∫ t in a..b, |p t|) ≤ 3 / 20)
    (hResidual : (∫ t in a..b, |M₁ t| + D_W t) ≤ 1 / 20)
    (hSlopeEntry : weightedJet 1 S L s a ∈ Icc (2 / 3 : ℝ) (3 / 2))
    (hJetEntry : ∀ i : Fin 4, |weightedJet (i.val + 1) S L s a| ≤ N₀) :
    weightedJet 1 S L s b ∈ Ioo (1 / 2 : ℝ) 2 ∧
      ∀ i : Fin 4, |weightedJet (i.val + 1) S L s b| ≤
        Real.exp (3 * (1 + 18 * B) / 20 + 1) * N₀ := by
  let γ := responseRate deltaZero
  let X (t : ℝ) := L t s
  let Z (t : ℝ) := X t / labelBracket (X t)
  let G (j : ℕ) (t : ℝ) := scaledJet selectedDrift (X t) j
  let E (j : ℕ) (t : ℝ) := scaledJet (W t) (X t) j
  let A (t : ℝ) := γ + p t + M₁ t
  let V (i : Fin 4) := weightedJet (i.val + 1) S L s
  let U (j : ℕ) (t : ℝ) := p t * G j t + E j t
  let n (i : Fin 4) : ℝ := (i.val : ℝ) + 1
  let d (i : Fin 4) (t : ℝ) := dilation (n i) γ (labelBracket (X t))
  let R (i : Fin 4) (t : ℝ) := remainderDiagonal (n i) (p t) (M₁ t)
    (Z t) (G 0 t) (G 1 t) (E 0 t) (E 1 t)
  let C (i j : Fin 4) (t : ℝ) :=
    remainderMatrix (fun k => R k t) (U 2 t) (U 3 t) (U 4 t) i j
  have hrs : s ∈ ball s r := mem_ball_self hr
  have hXC : ContinuousOn X (Icc a b) :=
    fun t ht => (hFlow t ht s hrs).continuousWithinAt
  have hHC : ContinuousOn (fun t => labelBracket (X t)) (Icc a b) :=
    continuous_labelBracket.comp_continuousOn hXC
  have hH₀ (t : ℝ) : 0 < labelBracket (X t) := labelBracket_pos (X t)
  have hZC : ContinuousOn Z (Icc a b) := hXC.div hHC (fun t _ => (hH₀ t).ne')
  have hGC (j : ℕ) (hj : j ≤ 4) : ContinuousOn (G j) (Icc a b) :=
    continuousOn_scaledJet (W := fun _ => selectedDrift) hXC
      ((selectedDrift_contDiff.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp_continuousOn hXC)
  have hEC (j : ℕ) (hj : j ≤ 4) : ContinuousOn (E j) (Icc a b) :=
    continuousOn_scaledJet hXC (hWC j hj)
  have hUC (j : ℕ) (hj : j ≤ 4) : ContinuousOn (U j) (Icc a b) :=
    (hpC.mul (hGC j hj)).add (hEC j hj)
  have hRC (i : Fin 4) : ContinuousOn (R i) (Icc a b) := by
    have hgC : ContinuousOn (fun t => 1 - n i * G 1 t + (n i - 1) * Z t * G 0 t) (Icc a b) :=
      (continuousOn_const.sub (continuousOn_const.mul (hGC 1 (by norm_num)))).add
        ((continuousOn_const.mul hZC).mul (hGC 0 (by norm_num)))
    have hwC : ContinuousOn (fun t => -n i * E 1 t + (n i - 1) * Z t * E 0 t) (Icc a b) :=
      (continuousOn_const.mul (hEC 1 (by norm_num))).add
        ((continuousOn_const.mul hZC).mul (hEC 0 (by norm_num)))
    exact ((hpC.mul hgC).add hMC).add hwC
  have hdC (i : Fin 4) : ContinuousOn (d i) (Icc a b) :=
    continuousOn_const.div (hHC.pow 2) (fun t _ => pow_ne_zero _ (hH₀ t).ne')
  have hCC (i j : Fin 4) : ContinuousOn (C i j) (Icc a b) := by
    have h₂ := hUC 2 (by norm_num)
    have h₃ := hUC 3 (by norm_num)
    have h₄ := hUC 4 (by norm_num)
    fin_cases i
    · fin_cases j <;> first | exact hRC 0 | exact continuousOn_const
    · fin_cases j <;> first | exact h₂.neg | exact hRC 1 | exact continuousOn_const
    · fin_cases j
      · exact h₃.neg
      · exact continuousOn_const.mul h₂
      · exact hRC 2
      · exact continuousOn_const
    · fin_cases j
      · exact h₄.neg
      · exact continuousOn_const.mul h₃
      · exact continuousOn_const.mul h₂
      · exact hRC 3
  have hGcap (j : ℕ) (hj : j ≤ 4) (t : ℝ) : |G j t| ≤ B := by
    dsimp only [G, scaledJet]
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg (hH₀ t).le j), abs_of_pos (hH₀ t)]
    exact (div_le_iff₀ (hH₀ t)).2 (hG (X t) j hj)
  have hEcap (j : ℕ) (hj : j ≤ 4) (t : ℝ) (ht : t ∈ Icc a b) : |E j t| ≤ D_W t := by
    simpa only [E, abs_scaledJet_eq] using hWBound t ht j hj
  have hD₀ (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ D_W t :=
    (abs_nonneg (E 0 t)).trans (hEcap 0 (by norm_num) t ht)
  have hDamp (i : Fin 4) (t : ℝ) (_ : t ∈ Icc a b) : d i t ≤ 0 :=
    dilation_nonpos (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (responseRate_pos two_lt_deltaZero).le
  have hRow (i : Fin 4) (t : ℝ) (ht : t ∈ Icc a b) :
      (∑ j, |C i j t|) ≤ signedRate (1 + 18 * B) p M₁ D_W t := by
    have hu (j : ℕ) (hj : j ≤ 4) : |U j t| ≤ B * |p t| + D_W t :=
      abs_offDiagonal_le (hGcap j hj t) (hEcap j hj t ht)
    have h := remainderMatrix_row_sum_le (M₁ := M₁ t) (abs_div_labelBracket_le_one (X t))
      (hGcap 0 (by norm_num) t) (hGcap 1 (by norm_num) t)
      (hEcap 0 (by norm_num) t ht) (hEcap 1 (by norm_num) t ht)
      (hu 2 (by norm_num)) (hu 3 (by norm_num)) (hu 4 (by norm_num)) i
    exact h.trans_eq (by unfold signedRate; ring)
  have hUG (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ 4 (velocity p W t) (X t) :=
    ((contDiffAt_const.mul contDiffAt_id).add
      (contDiffAt_const.mul selectedDrift_contDiff.contDiffAt)).add (hW t ht)
  have hActual (j : ℕ) (hj : 1 ≤ j) (hj₄ : j ≤ 4) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (weightedJet j S L s)
        (weightedDiagonal j (A t) (X t) (velocity p W t (X t))
          (deriv (velocity p W t) (X t)) * weightedJet j S L s t -
          ∑ m ∈ Finset.Icc 2 j, (j.choose m : ℝ) * labelBracket (X t) ^ (m - 1) *
            iteratedDeriv m (velocity p W t) (X t) * weightedJet (j + 1 - m) S L s t) t := by
    have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
    exact (hasDerivWithinAt_weightedJet ordConnected_Icc hr hL hFlux hS hFlow hAffine hScale₀
      ht' (hUG t ht') (hScale t ht') hj hj₄).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hVel₁ (t : ℝ) (ht : t ∈ Icc a b) :
      deriv (velocity p W t) (X t) = γ + p t * G 1 t + E 1 t := by
    simpa only [G, E, scaledJet_one] using velocity_deriv
      (p := p) ((hW t ht).differentiableAt (by norm_num))
  have hSlopeEq (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (weightedJet 1 S L s)
        (slopeRate (p t) (M₁ t) (G 1 t) (E 1 t) * weightedJet 1 S L s t) t := by
    refine (hActual 1 (by norm_num) (by norm_num) t ht).congr_deriv ?_
    have hEmpty : Finset.Icc (2 : ℕ) 1 = ∅ := by decide
    have hDiag : weightedDiagonal 1 (A t) (X t) (velocity p W t (X t))
        (deriv (velocity p W t) (X t)) = slopeRate (p t) (M₁ t) (G 1 t) (E 1 t) := by
      rw [hVel₁ t (Ioo_subset_Icc_self ht)]
      norm_num [weightedDiagonal, A, slopeRate]
      ring
    rw [hDiag, hEmpty, Finset.sum_empty, sub_zero]
  have hODE (i : Fin 4) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (V i) (d i t * V i t + ∑ j, C i j t * V j t) t := by
    have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hi : i.val + 1 ≤ 4 := by omega
    refine (hActual (i.val + 1) (by omega) hi t ht).congr_deriv ?_
    have hDiag : weightedDiagonal (i.val + 1) (A t) (X t) (velocity p W t (X t))
        (deriv (velocity p W t) (X t)) = d i t + R i t := by
      rw [hVel₁ t ht']
      simpa only [A, n, d, R, Z, G, E, weightedDiagonal, velocity, γ, scaledJet_zero,
        scaledJet_one, Nat.cast_add, Nat.cast_one] using split_diagonal (n i) γ (p t) (M₁ t)
          (X t) (selectedDrift (X t)) (deriv selectedDrift (X t)) (W t (X t)) (deriv (W t) (X t))
    rw [hDiag, ← triangular_rhs_eq (fun k => d k t) (fun k => R k t)
      (fun m => U m t) (fun m => weightedJet m S L s t) i]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjbounds := Finset.mem_Icc.mp hj
    rw [mul_assoc ((i.val + 1).choose j : ℝ),
      weighted_higher_velocity hjbounds.1 (hjbounds.2.trans hi) (hW t ht')]
  have hSlope := signed_slope_improvement hab (hV 1 (by norm_num)) hV₁ hpC hMC
    (hGC 1 (by norm_num)) (hEC 1 (by norm_num)) (hDC.intervalIntegrable_of_Icc hab) hSlopeEq
    (fun t _ => by simpa only [G, scaledJet_one] using drift_deriv_mem_Icc deltaZero two_lt_deltaZero (X t))
    (fun t ht => hEcap 1 (by norm_num) t ht) hp hResidual hSlopeEntry
  refine ⟨hSlope.2, ?_⟩
  exact abs_weighted_jet_le_of_signed_budget hab (by positivity)
    (fun i => hV _ ⟨by omega, by omega⟩) hdC hCC hpC hMC hDC hD₀ hODE hDamp hRow hp
    (row_residual_budget hab hMC hDC hResidual) hJetEntry

/-- An undoubled weighted bound gives the ordinary signed derivative bound
with the exact real exponent used in the bootstrap. -/
theorem abs_chartJet_le_of_weighted {S L : ℝ → ℝ → ℝ} {s t B : ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hV : |weightedJet j S L s t| ≤ B) :
    |chartJet j S L s t| ≤ B * labelBracket (L t s) ^ (1 - (j : ℝ)) := by
  let h := labelBracket (L t s)
  have hh : 0 < h := labelBracket_pos (L t s)
  have hExp : 1 - (j : ℝ) = -((j - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj, Nat.cast_one]
    ring
  change |h ^ (j - 1) * chartJet j S L s t| ≤ B at hV
  rw [abs_mul, abs_of_nonneg (pow_nonneg hh.le _)] at hV
  change |chartJet j S L s t| ≤ B * h ^ (1 - (j : ℝ))
  rw [hExp, Real.rpow_neg hh.le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hh _)).2 (by simpa only [mul_comm] using hV)

end DropFormation.Manuscript.S08.BootstrapSignedImprovement
