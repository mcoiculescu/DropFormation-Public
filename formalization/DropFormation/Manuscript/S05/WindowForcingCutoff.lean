import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# The space and time cutoffs of the order-nine equation

After removal of the affine transport, the product rule and time-slice
linearity of the cylinder operator give the three terms in the cutoff
forcing. The commutator retains the order `φ A - A φ`.
-/

namespace DropFormation.Manuscript.S05.WindowForcingCutoff

/-- The cutoff equation at any time at which the dilated graph equation
has the stated derivative. `Aφv` is the frozen operator applied after the
spatial cutoff and `AZ` includes the scalar time cutoff. -/
theorem hasDerivAt_cutoff_dilated_equation {v : ℝ → ℝ → ℝ} {ψ φ : ℝ → ℝ}
    {t y ψ' e Av Aφv AZ H : ℝ}
    (hψ : HasDerivAt ψ ψ' t)
    (hv : HasDerivAt (fun s => v s y) (Av - 9 * e * v t y + H) t)
    (hLinear : AZ = ψ t * Aφv) :
    HasDerivAt (fun s => ψ s * φ y * v s y)
      (AZ + ((ψ' - 9 * e * ψ t) * φ y * v t y +
        ψ t * (φ y * Av - Aφv) + ψ t * φ y * H)) t := by
  refine ((hψ.mul_const (φ y)).fun_mul hv).congr_deriv ?_
  rw [hLinear]
  ring

end DropFormation.Manuscript.S05.WindowForcingCutoff
