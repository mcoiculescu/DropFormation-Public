import DropFormation.Manuscript.S05.WindowCutoffHolder
import DropFormation.Manuscript.S05.WindowForcingCutoff
import DropFormation.Manuscript.S05.WindowTerminalDerivative

/-!
# The dilated cutoff equation on the line

The affine drift is canceled by the exact time derivative of the
dilation. The spatial cutoff extends the equation through its zero set,
where the remaining commutator cancels the cylinder action on the state.
-/

namespace DropFormation.Manuscript.S05.WindowDilationEquation

open AppC.Lemma05Dilation AppC.Lemma06Cutoff
open WindowCutoffHolder WindowForcingCutoff WindowTerminalDerivative

/-- The actual ninth jet of the localized graph in the two variables. -/
noncomputable def windowNinthJet (M : ℝ) (b : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv 9 (localizedRadius M (b p.2)) p.1

/-- The time derivative of the actual cutoff state, with the pointwise
representatives of the cylinder actions at the current time. The mixed
derivative and original equation are used only where the cutoff is nonzero. -/
theorem hasDerivAt_cutoffState {ψ e Av Aφv H : ℝ → ℝ} {b : ℝ → ℝ → ℝ} {M t y ψ' : ℝ}
    (hψ : HasDerivAt ψ ψ' t)
    (hDil : HasDerivAt (dilation e) (e t * dilation e t) t)
    (hInterior : spatialCutoff y ≠ 0 →
      ∃ D : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (windowNinthJet M b) D (dilation e t * y, t) ∧
        D (0, 1) = Av y - (e t * (dilation e t * y)) * D (1, 0) -
          9 * e t * windowNinthJet M b (dilation e t * y, t) + H y) :
    HasDerivAt (fun s => cutoffState ψ e M b s y)
      (ψ t * Aφv y + cutoffForcing (ψ' - 9 * e t * ψ t) (ψ t) spatialCutoff
        (fun x => windowNinthJet M b (dilation e t * x, t))
        (fun x => spatialCutoff x * Av x - Aφv x) H y) t := by
  by_cases hφ : spatialCutoff y = 0
  · simpa only [cutoffState, cutoffForcing, hφ, mul_zero, zero_mul, zero_add, add_zero, zero_sub,
      mul_neg, add_neg_cancel] using (hasDerivAt_const t (c := (0 : ℝ)))
  · obtain ⟨D, hD, hModel⟩ := hInterior hφ
    have hTransport : D (0, 1) =
        (Av y - 9 * e t * windowNinthJet M b (dilation e t * y, t) + H y) -
          (e t * (dilation e t * y)) • D (1, 0) := by
      rw [hModel, smul_eq_mul]
      ring
    have hV := hasDerivAt_dilation_cancels_strain hDil hD hTransport
    simpa only [cutoffForcing, cutoffState, windowNinthJet, mul_assoc] using
      (hasDerivAt_cutoff_dilated_equation (v := fun s x => windowNinthJet M b (dilation e s * x, s))
        (φ := spatialCutoff) (Aφv := Aφv y) (AZ := ψ t * Aφv y) hψ hV rfl)

end DropFormation.Manuscript.S05.WindowDilationEquation
