import DropFormation.Manuscript.S04.Lemma01Decay
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The minimum radius evolves by the fixed-label height law
-/

namespace DropFormation.Manuscript.S08.BootstrapMinimumLaw

open Similarity

/-- The derivative in the moving minimum is the time derivative at its
fixed label, because the spatial derivative vanishes there. -/
theorem hasDerivAt_moving_critical_value {H : ℝ → ℝ → ℝ} {centre : ℝ → ℝ}
    {t velocity rate : ℝ} {J : (ℝ × ℝ) →L[ℝ] ℝ}
    (hH : HasFDerivAt (fun p : ℝ × ℝ => H p.1 p.2) J (t, centre t))
    (hCentre : HasDerivAt centre velocity t)
    (hTime : HasDerivAt (fun u => H u (centre t)) rate t)
    (hCritical : HasDerivAt (H t) 0 (centre t)) :
    HasDerivAt (fun u => H u (centre u)) rate t := by
  have hTimeAxis := hH.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (centre t)))
  have hSpaceAxis := hH.comp_hasDerivAt (centre t)
    ((hasDerivAt_const (centre t) t).prodMk (hasDerivAt_id (centre t)))
  have hTimeEq : J (1, 0) = rate := hTimeAxis.deriv.symm.trans hTime.deriv
  have hSpaceEq : J (0, 1) = 0 := hSpaceAxis.deriv.symm.trans hCritical.deriv
  refine (hH.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hCentre)).congr_deriv ?_
  change J (1, velocity) = rate
  rw [show ((1, velocity) : ℝ × ℝ) = ((1, 0) : ℝ × ℝ) + velocity • (0, 1) by ext <;> simp,
    map_add, map_smul, hTimeEq, hSpaceEq, smul_zero, add_zero]

/-- The normalized minimum equation used to bound the positive lifespan. -/
theorem hasDerivAt_minimum_of_label_law {δ : ℝ} {H : ℝ → ℝ → ℝ}
    {centre mass p tension Ecentre : ℝ → ℝ} {t velocity rate : ℝ}
    {J : (ℝ × ℝ) →L[ℝ] ℝ}
    (hH : HasFDerivAt (fun x : ℝ × ℝ => H x.1 x.2) J (t, centre t))
    (hCentre : HasDerivAt centre velocity t)
    (hTime : HasDerivAt (fun u => H u (centre t)) rate t)
    (hCritical : HasDerivAt (H t) 0 (centre t))
    (hMass : mass = fun u => H u (centre u))
    (hLaw : 6 * rate = 1 - (tension t - Ecentre t) / mass t)
    (hp : p t = (tension t - Ecentre t) / mass t - qOfDelta δ) :
    HasDerivAt mass ((1 - (qOfDelta δ + p t)) / 6) t := by
  have hRate := hasDerivAt_moving_critical_value hH hCentre hTime hCritical
  rw [hMass]
  exact hRate.congr_deriv (by linarith only [hLaw, hp])

end DropFormation.Manuscript.S08.BootstrapMinimumLaw
