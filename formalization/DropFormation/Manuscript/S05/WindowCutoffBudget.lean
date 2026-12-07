import DropFormation.Manuscript.S05.WindowCutoffHolder
import DropFormation.Manuscript.S05.WindowForcingDecay

/-!
# The uniform forcing bound for the cutoff window equation

The upper logarithmic width absorbs the nonlinear coefficient after
the induction bound and strain budget are fixed. The lower width
converts the screened remainder and exterior commutator to sixth powers.
-/

namespace DropFormation.Manuscript.S05.WindowCutoffBudget

open Set S06.Prop01HolderCalculus WindowCutoffHolder WindowForcingDecay

/-- On the actual logarithmic width range, the bounds from C.4 and the
central forcing estimate combine into the C.5 input bound. The final
constant is independent of the induction parameter and the screened
replacement constant. -/
theorem exists_holder_cutoffForcing_of_log_width {p c M₂ κ C P K : ℝ}
    (hp : 0 ≤ p) (hc : 0 < c) (hM₂ : 12 / c ≤ M₂) (hκ : κ ≤ 5)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hK : 0 ≤ K) :
    ∀ {D : ℝ}, 0 ≤ D → ∃ δ > (0 : ℝ), δ ≤ 1 ∧
      ∀ {u M B σ η ψ : ℝ} {φ v localComm remoteComm H : ℝ → ℝ}, 0 < u → u ≤ δ →
        0 ≤ M → 0 ≤ B → |η| ≤ K → |ψ| ≤ K →
        M₂ * Real.log (1 / u) ≤ M → M ≤ 2 * M₂ * Real.log (1 / u) →
        HolderBound univ σ (P * (C * u ^ κ * (1 + B) ^ (5 / 6 : ℝ)))
          (P * (C * u ^ κ * (1 + B) ^ (5 / 6 : ℝ))) (fun x => φ x * v x) →
        HolderBound univ σ (C * u ^ κ * (1 + B) ^ (5 / 6 : ℝ))
          (C * u ^ κ * (1 + B) ^ (5 / 6 : ℝ)) localComm →
        HolderBound univ σ (D * (1 + M) ^ p * Real.exp (-c * M))
          (D * (1 + M) ^ p * Real.exp (-c * M)) remoteComm →
        HolderBound univ σ (P * (D * (1 + M) ^ p * (u ^ (κ + 1) + Real.exp (-c * M))))
          (P * (D * (1 + M) ^ p * (u ^ (κ + 1) + Real.exp (-c * M)))) (fun x => φ x * H x) →
        let N := K * (P + 1) * (C + 1) * (u ^ κ * (1 + (1 + B) ^ (5 / 6 : ℝ)))
        HolderBound univ σ N N (cutoffForcing η ψ φ v (fun x => localComm x + remoteComm x) H) := by
  intro D hD
  obtain ⟨A, hA, hDecay⟩ := exists_log_window_decay_le_sixth_pow p hc
  have hM₂₀ : 0 ≤ M₂ := (div_nonneg (by norm_num) hc.le).trans hM₂
  obtain ⟨δ, hδ, hδOne, hSmall⟩ := exists_central_error_absorption hp
    (show 0 ≤ 2 * M₂ by positivity) (show 0 ≤ D * (1 + A) by positivity) hκ
  refine ⟨δ, hδ, hδOne, ?_⟩
  intro u M B σ η ψ φ v localComm remoteComm H hu huδ hM hB hη hψ hWidthLower hWidthUpper
    hV hLocal hRemote hH
  have hLog := Real.log_nonneg ((one_le_div hu).2 (huδ.trans hδOne))
  have hExp := hDecay hu hM ((mul_le_mul_of_nonneg_right hM₂ hLog).trans hWidthLower)
  let Q := (1 + M) ^ p
  let E := Real.exp (-c * M)
  let U := u ^ (κ + 1)
  let V := u ^ (6 : ℕ)
  have hQ : 1 ≤ Q := Real.one_le_rpow (by linarith only [hM]) hp
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hU : 0 ≤ U := Real.rpow_nonneg hu.le _
  have hV₀ : 0 ≤ V := pow_nonneg hu.le _
  have hEquiv : Q * E ≤ A * V := hExp
  have hBound : D * Q * (U + E) ≤ u ^ κ := by
    have hDom : A * V ≤ Q * ((1 + A) * V) := by
      exact (mul_le_mul_of_nonneg_right (by linarith only [hA]) hV₀).trans
        (le_mul_of_one_le_left (by positivity) hQ)
    calc
      _ = D * (Q * U + Q * E) := by ring
      _ ≤ D * (Q * U + Q * ((1 + A) * V)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (hEquiv.trans hDom)) hD
      _ ≤ D * (1 + A) * Q * (U + V) := by
        have hA₀ : 0 ≤ D * Q * A * U := by positivity
        nlinarith only [hA₀]
      _ ≤ _ := hSmall hu huδ hM hWidthUpper
  have hRemoteCap : D * Q * E ≤ u ^ κ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hU) (mul_nonneg hD (zero_le_one.trans hQ))).trans hBound
  have hHCap := mul_le_mul_of_nonneg_left hBound hP
  exact holder_cutoffForcing_of_absorption hu hB hP hK hC hη hψ hV hLocal
    (hRemote.weaken hRemoteCap hRemoteCap) (hH.weaken hHCap hHCap)

end DropFormation.Manuscript.S05.WindowCutoffBudget
