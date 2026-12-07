import DropFormation.Manuscript.AppF.Lemma05InitialMinimum
import DropFormation.Manuscript.S03.ProfileRegularity

/-!
# One-sided derivatives of the minimum height and curvature scale

The physical height and label curvature are evaluated on the same
minimizing branch. The square root defining the positive scale is
differentiated within the evolution interval.
-/

namespace DropFormation.Manuscript.AppF.Lemma05Minimizer

open Set

theorem hasDerivWithinAt_minimumHeight_normalizedLength {H : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {times : Set ℝ} {t₀ d δ : ℝ} (hδ : 2 < δ)
    (hS : HasDerivWithinAt s d times t₀)
    {Dh Dc : (ℝ × ℝ) →L[ℝ] ℝ}
    (hH : HasFDerivWithinAt (fun p : ℝ × ℝ => H p.1 p.2) Dh (times ×ˢ univ) (t₀, s t₀))
    (hC : HasFDerivWithinAt (fun p : ℝ × ℝ => labelCurvature H p.1 p.2) Dc
      (times ×ˢ univ) (t₀, s t₀))
    (hPos : 0 < H t₀ (s t₀)) (hCurv : 0 < labelCurvature H t₀ (s t₀)) :
    let m (t : ℝ) := H t (s t)
    let k (t : ℝ) := labelCurvature H t (s t)
    let c := deriv (deriv (Similarity.profile δ hδ)) 0
    let l (t : ℝ) := Real.sqrt (m t * c / k t)
    let dm := Dh (1, d)
    let dk := Dc (1, d)
    HasDerivWithinAt m dm times t₀ ∧
      HasDerivWithinAt l (((dm * c * k t₀ - m t₀ * c * dk) / (k t₀) ^ 2) / (2 * l t₀)) times t₀ := by
  have hPair : HasDerivWithinAt (fun t => (t, s t)) (1, d) times t₀ :=
    (hasDerivWithinAt_id t₀ times).prodMk hS
  have hMaps : MapsTo (fun t => (t, s t)) times (times ×ˢ univ) :=
    fun t ht => ⟨ht, mem_univ (s t)⟩
  have hM := hH.comp_hasDerivWithinAt t₀ hPair hMaps
  have hK := hC.comp_hasDerivWithinAt t₀ hPair hMaps
  let c := deriv (deriv (Similarity.profile δ hδ)) 0
  have hc : 0 < c := by
    dsimp [c]
    rw [Similarity.profile_curvature]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hQ := (hM.mul_const c).div hK hCurv.ne'
  exact ⟨hM, hQ.sqrt (div_pos (mul_pos hPos hc) hCurv).ne'⟩

end DropFormation.Manuscript.AppF.Lemma05Minimizer
