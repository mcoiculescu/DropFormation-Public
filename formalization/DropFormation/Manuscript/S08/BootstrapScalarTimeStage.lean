import DropFormation.Manuscript.S08.BootstrapGlobalMinimum

/-!
# Time allowance for the exterior material jets
-/

namespace DropFormation.Manuscript.S08.BootstrapScalarTimeStage

open Set Similarity TerminalMass
open S03.Prop01 (deltaZero)

/-- On a positive-radius bootstrap interval in scalar time, the minimum
law gives the stage bound used for the exterior jets. -/
theorem scalar_time_lt {T χ η : ℝ} {m p : ℝ → ℝ}
    (hT : 0 < T) (hχη : η < χ) (hmEnd : 0 < m T)
    (hmc : ContinuousOn m (Icc 0 T))
    (hMd : ∀ t ∈ Ioo 0 T, HasDerivAt m (-(χ + p t)) t)
    (hp : ∀ t ∈ Ioo 0 T, -η ≤ p t) :
    T < m 0 / (χ - η) := by
  have hAnti : AntitoneOn (fun t => m t + (χ - η) * t) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f := fun t : ℝ => m t + (χ - η) * t)
      (f' := fun t => -(χ + p t) + (χ - η)) (convex_Icc _ _)
      (hmc.add ((continuous_const.mul continuous_id).continuousOn))
    · rw [interior_Icc]
      intro t ht
      have hLinear : HasDerivAt (fun u : ℝ => (χ - η) * u) (χ - η) t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (χ - η)
      exact ((hMd t ht).fun_add hLinear).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      linarith only [hp t ht]
  have hCompare := hAnti (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)
    (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩) hT.le
  rw [lt_div_iff₀ (sub_pos.mpr hχη)]
  simp only [mul_zero, add_zero] at hCompare
  linarith only [hCompare, hmEnd, mul_comm T (χ - η)]

/-- The same stage bound in physical time, with the manuscript's factor six. -/
theorem physical_time_div_six_lt {T η : ℝ} {m p : ℝ → ℝ}
    (hT : 0 < T) (hη : η < chi deltaZero) (hmEnd : 0 < m T)
    (hmc : ContinuousOn m (Icc 0 T))
    (hMd : ∀ t ∈ Ioo 0 T, HasDerivAt m ((1 - (qOfDelta deltaZero + p t)) / 6) t)
    (hp : ∀ t ∈ Ioo 0 T, -η ≤ p t) :
    T / 6 < m 0 / (chi deltaZero - η) := by
  have hEnd : 0 < m (6 * (T / 6)) := by
    rw [show 6 * (T / 6) = T by ring]
    exact hmEnd
  have hContinuity : ContinuousOn (fun t => m (6 * t)) (Icc 0 (T / 6)) := by
    have hLinear : Continuous (fun t : ℝ => 6 * t) := continuous_const.mul continuous_id
    apply hmc.comp hLinear.continuousOn
    intro t ht
    exact ⟨mul_nonneg (by norm_num) ht.1, by linarith only [ht.2]⟩
  have hDeriv : ∀ t ∈ Ioo 0 (T / 6),
      HasDerivAt (fun u => m (6 * u)) (-(chi deltaZero + p (6 * t))) t := by
    intro t ht
    have ht' : 6 * t ∈ Ioo 0 T := ⟨mul_pos (by norm_num) ht.1, by linarith only [ht.2]⟩
    have hLinear : HasDerivAt (fun u : ℝ => 6 * u) 6 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (6 : ℝ)
    have hCoeff : ((1 - (qOfDelta deltaZero + p (6 * t))) / 6) * 6 =
        -(chi deltaZero + p (6 * t)) := by unfold chi; ring
    simpa only [Function.comp_def, hCoeff] using (hMd (6 * t) ht').comp t hLinear
  have hLower (t : ℝ) (ht : t ∈ Ioo 0 (T / 6)) : -η ≤ p (6 * t) :=
    hp (6 * t) ⟨mul_pos (by norm_num) ht.1, by linarith only [ht.2]⟩
  simpa only [mul_zero] using
    scalar_time_lt (by positivity : 0 < T / 6) hη hEnd hContinuity hDeriv hLower

end DropFormation.Manuscript.S08.BootstrapScalarTimeStage
