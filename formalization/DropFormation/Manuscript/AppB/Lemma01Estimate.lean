import DropFormation.Definitions.ClosedPatchHolder

/-!
# The last estimate in Lemma B.1

The volume gradient norm consumes the positive-order velocity jets of the
local traction estimate. The normalized velocity and pressure L² terms
are supplied by the local Korn and divergence-lift estimates.
-/

namespace DropFormation.Manuscript.AppB.Lemma01Estimate

open Set
open scoped BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restoring the axial translation leaves every closed gradient jet unchanged. -/
noncomputable def gradientJetsOfSubtractConst {U : Set E} {W : E → F} {k : ℕ} (c : F)
    (J : ClosedPatchJets U (fun x => W x - c) (k + 1)) :
    ClosedPatchJets U (fderivWithin ℝ W U) k :=
  J.derivative.transfer (fun _ _ => fderivWithin_sub_const c)

@[simp] theorem holderNorm_gradientJetsOfSubtractConst {U : Set E} {W : E → F} {k : ℕ} (c : F)
    (J : ClosedPatchJets U (fun x => W x - c) (k + 1)) (β : ℝ) :
    (gradientJetsOfSubtractConst c J).holderNorm β = J.derivative.holderNorm β := rfl

theorem jetSup_nonneg {U : Set E} {f : E → F} {k : ℕ} (J : ClosedPatchJets U f k) (j : ℕ) :
    0 ≤ J.jetSup j := by
  let B := (fun x => ‖J.jet j x‖) '' closure U
  change 0 ≤ sSup B
  by_cases hB : BddAbove B
  · by_cases hU : (closure U).Nonempty
    · obtain ⟨x, hx⟩ := hU
      exact (norm_nonneg (J.jet j x)).trans (le_csSup hB (mem_image_of_mem _ hx))
    · have hB₀ : B = ∅ := by simp [B, not_nonempty_iff_eq_empty.mp hU]
      rw [hB₀, Real.sSup_empty]
  · rw [Real.sSup_of_not_bddAbove hB]

theorem derivative_jetSup_eq {U : Set E} {f : E → F} {k : ℕ} (J : ClosedPatchJets U f (k + 1)) (j : ℕ) :
    J.derivative.jetSup j = J.jetSup (j + 1) := by
  simp only [ClosedPatchJets.jetSup, ClosedPatchJets.derivative, LinearIsometryEquiv.norm_map]

theorem derivative_holderSeminorm_eq {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f (k + 1)) (β : ℝ) :
    J.derivative.holderSeminorm β = J.holderSeminorm β := by
  have hQuot : J.derivative.highestQuotients β = J.highestQuotients β := by
    ext q
    simp only [ClosedPatchJets.highestQuotients, mem_ofPred_eq, ClosedPatchJets.derivative,
      ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  simp only [ClosedPatchJets.holderSeminorm, hQuot]

theorem derivative_holderNorm_le {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f (k + 1)) (β : ℝ) : J.derivative.holderNorm β ≤ J.holderNorm β := by
  unfold ClosedPatchJets.holderNorm
  rw [derivative_holderSeminorm_eq, Finset.sum_range_succ' J.jetSup (k + 1)]
  simp only [derivative_jetSup_eq]
  linarith only [jetSup_nonneg J 0]

/-- Discharge the two L² remainders in the local traction estimate using
the precise normalized Korn and pressure bounds. -/
theorem localClosure_le_of_Schauder_and_L2 {U : Set E} {W : E → F} {p : E → ℝ} {k : ℕ}
    (JW : ClosedPatchJets U W (k + 1)) (JP : ClosedPatchJets U p k) {β : ℝ}
    {D fNorm fluxNorm divNorm wallNorm uL2 pL2 C CK CP : ℝ}
    (hD : 0 ≤ D) (hf : 0 ≤ fNorm) (hΦ : 0 ≤ fluxNorm) (hq : 0 ≤ divNorm) (hg : 0 ≤ wallNorm)
    (hC : 0 ≤ C) (hCK : 0 ≤ CK) (hCP : 0 ≤ CP)
    (hKorn : uL2 ≤ CK * D)
    (hPressure : pL2 ≤ CP * (D + fNorm + fluxNorm + wallNorm))
    (hSchauder : JW.holderNorm β + JP.holderNorm β ≤
      C * (fNorm + fluxNorm + divNorm + wallNorm + uL2 + pL2)) :
    JW.derivative.holderNorm β + JP.holderNorm β ≤
      C * (1 + CK + CP) * (D + fNorm + fluxNorm + divNorm + wallNorm) := by
  let B := D + fNorm + fluxNorm + divNorm + wallNorm
  have hU : uL2 ≤ CK * B := hKorn.trans (mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith) hCK)
  have hP : pL2 ≤ CP * B := hPressure.trans (mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith) hCP)
  have hData : fNorm + fluxNorm + divNorm + wallNorm ≤ B := by dsimp only [B]; linarith
  calc
    _ ≤ JW.holderNorm β + JP.holderNorm β := add_le_add (derivative_holderNorm_le JW β) le_rfl
    _ ≤ C * (fNorm + fluxNorm + divNorm + wallNorm + uL2 + pL2) := hSchauder
    _ ≤ C * (B + CK * B + CP * B) := mul_le_mul_of_nonneg_left (by linarith only [hU, hP, hData]) hC
    _ = _ := by dsimp only [B]; ring

end DropFormation.Manuscript.AppB.Lemma01Estimate
