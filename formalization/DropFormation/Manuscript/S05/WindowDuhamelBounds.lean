import DropFormation.Manuscript.S05.WindowCutoffEvolution
import DropFormation.Manuscript.S05.WindowInitialState
import DropFormation.Manuscript.S05.WindowBackwardSynthesis
import DropFormation.Manuscript.S05.WindowMaximalRegularity
import DropFormation.Manuscript.S05.Theorem02InductionBounds

/-!
# Window Duhamel bounds and unconditional `TenthEstimate`

This module combines the backward cutoff evolution identity from
`WindowCutoffEvolution`, initial-state bounds from `WindowInitialState`,
compact-frequency Duhamel reconstruction from `WindowBackwardSynthesis`, and maximal
regularity from `WindowMaximalRegularity` to prove `HasWindowTenthEstimate`.
-/

noncomputable section

open scoped FourierTransform
open MeasureTheory Set Filter

namespace DropFormation.Manuscript.S05.WindowDuhamelBounds

open DropFormation.Manuscript.AppC.Lemma05Dilation
open DropFormation.Manuscript.AppC.Lemma06Cutoff
open DropFormation.Manuscript.AppC.Lemma05Homogeneous
open DropFormation.Manuscript.AppC.Lemma05Duhamel
open DropFormation.Manuscript.S06.Prop01HolderCalculus
open DropFormation.Manuscript.S05.Theorem02HolderNorm
open DropFormation.Manuscript.S05.Theorem02InductionQuantity
open DropFormation.Manuscript.S05.Theorem02WindowHypotheses
open DropFormation.Manuscript.S05.Theorem02FirstContact
open DropFormation.Manuscript.S05.Theorem02InductionBounds
open DropFormation.Manuscript.S05.WindowCutoffWeights
open DropFormation.Manuscript.S05.WindowTerminalDerivative
open DropFormation.Manuscript.S05.WindowInitialState
open DropFormation.Manuscript.S05.WindowBackwardSynthesis
open DropFormation.Manuscript.S05.WindowMaximalRegularity
open DropFormation.Manuscript.S05.WindowShapeForcing
open DropFormation.Manuscript.S05.WindowCutoffEvolution

private theorem continuous_cutoffState_zero {L α A K KE BD M₂ t₀ z₀ M : ℝ}
    {Z : ℝ → ℝ} (F : WindowFamily L α A K KE BD M₂)
    (win : WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
      (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
      t₀ z₀ α A K KE BD M₂ M) :
    let ρ := graphLift F.h t₀ z₀
    let b := windowChart (graphLift F.h) Z t₀ ρ
    Continuous (fun x => cutoffState (timeCutoff t₀ ρ) win.cylinderStrain M b 0 x) := by
  intro ρ b
  have hb0 : ContDiff ℝ 10 (b 0) := by
    have hCenter : b 0 = centerChart (graphLift F.h) t₀ z₀ := win.windowChart_at_center
    rw [hCenter]
    exact F.centerChart_contDiff t₀ z₀
  have hLoc10 : ContDiff ℝ 10 (localizedRadius M (b 0)) := by
    have hRad : localizedRadius M (b 0) = fun x => b 0 0 + windowCutoff M x * (b 0 x - b 0 0) := rfl
    rw [hRad]
    exact contDiff_const.add
      (((contDiff_windowCutoff M (n := ⊤)).of_le (WithTop.coe_le_coe.mpr le_top)).mul
        (hb0.sub contDiff_const))
  have h9Cont : Continuous (iteratedDeriv 9 (localizedRadius M (b 0))) :=
    hLoc10.continuous_iteratedDeriv 9 (by exact_mod_cast (by decide : 9 ≤ 10))
  have hJet : Continuous (fun x => iteratedDeriv 9 (localizedRadius M (b 0))
      (dilation win.cylinderStrain 0 * x)) :=
    h9Cont.comp (continuous_const.mul continuous_id)
  exact (continuous_const.mul (contDiff_spatialCutoff.continuous)).mul hJet

/-- Main conditional construction of `HasWindowTenthEstimate`. -/
theorem exists_windowTenthEstimate {α A K BD : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hA : 1 ≤ A) (hK : 1 ≤ K) (hBD : 0 ≤ BD)
    (hB1 : AppB.Lemma01Statement.statement)
    (hC1 : AppC.Prop01Statement.statement)
    (hC6 : AppC.Lemma06Statement.statement) :
    ∃ M₂ CT : ℝ, 1 ≤ M₂ ∧ 0 ≤ CT ∧ HasWindowTenthEstimate α A K BD M₂ CT := by
  have hK₀ : 0 ≤ K := by linarith only [hK]
  have h2K_pos : 0 ≤ 2 * (K + 2) := by positivity
  have hσ₀ : 0 < α / 2 := by linarith only [hα]
  have hσ₁ : α / 2 < 1 := by linarith only [hα₁]
  let L_dil := Real.exp (2 * (K + 2))
  have h1L : 1 ≤ L_dil := Real.one_le_exp h2K_pos
  let L_init := max 0 (initialDerivativeConstant L_dil)
  have hL_init_nonneg : 0 ≤ L_init := le_max_left _ _
  have hL_init_ge : initialDerivativeConstant L_dil ≤ L_init := le_max_right _ _
  obtain ⟨M₂, C_evol, hM₂, hC_evol_pos, hEvolAll⟩ :=
    exists_window_cutoff_evolution (BD := BD) hα hα₁ hA hK hB1 hC1 hC6
  obtain ⟨C_MR, hC_MR_pos, hMR_all⟩ :=
    exists_holderNorm_tenth_of_window_Duhamel (K := 2 * (K + 2))
      (lo := Real.exp (-(2 * (K + 2)))) (hi := L_dil) (σ := α / 2)
      h2K_pos (Real.exp_pos _) (Real.exp_pos _) hσ₀ hσ₁
  let CT := max 3 (C_MR * (2 + 2 * L_init + C_evol))
  have h3_le_CT : 3 ≤ CT := le_max_left _ _
  have hCT_nonneg : 0 ≤ CT := by linarith only [h3_le_CT]
  refine ⟨M₂, CT, hM₂, hCT_nonneg, ?_⟩
  intro KE hKE B hB
  obtain ⟨δ_evol, hδ_evol_pos, _, hEvol⟩ := hEvolAll KE B hKE hB
  let ε₀ := min (min δ_evol (Real.exp (-2))) (Real.exp (-(16 * centralHalfWidth K)))
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hδ_evol_pos (Real.exp_pos _)) (Real.exp_pos _)
  refine ⟨ε₀, hε₀_pos, ?_⟩
  intro L F hScales T hT hInd
  have hScales_evol : F.scalesAtMost δ_evol := fun t ht z =>
    (hScales t ht z).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hScales_exp2 : F.scalesAtMost (Real.exp (-2)) := fun t ht z =>
    (hScales t ht z).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hScales_width : F.scalesAtMost (Real.exp (-(16 * centralHalfWidth K))) := fun t ht z =>
    (hScales t ht z).trans (min_le_right _ _)
  refine tenthEstimate_of_before_terminal F hα hα₁ hT ?_ ?_
  · intro z
    have hInit10 := initial_jetNorm_le F hα hα₁ hBD hM₂ hScales_exp2 z (by decide) le_rfl
    have hFac : 1 ≤ 1 + (1 + B) ^ (5 / 6 : ℝ) := by
      have : 0 ≤ (1 + B) ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by positivity) _
      linarith only [this]
    have hBD_le : BD ≤ 1 + BD + (1 + B) ^ (5 / 6 : ℝ) := by linarith only [hFac]
    have hCT_mul : 3 * BD ≤ CT * (1 + BD + (1 + B) ^ (5 / 6 : ℝ)) :=
      mul_le_mul h3_le_CT hBD_le hBD (by linarith only [hCT_nonneg])
    have hPow0 : 0 ≤ F.u 0 z ^ (4 + α) :=
      Real.rpow_nonneg (F.scale_positive 0 ⟨le_rfl, F.end_nonneg⟩ z).le _
    calc
      F.jetNorm 0 z 10 ≤ 3 * BD * F.u 0 z ^ (4 + α) := hInit10
      _ ≤ (CT * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))) * F.u 0 z ^ (4 + α) :=
        mul_le_mul_of_nonneg_right hCT_mul hPow0
      _ = CT * F.u 0 z ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ)) := by ring
  · intro t₀ ht₀ _ _ z₀
    obtain ⟨Z, M, win⟩ := F.windows t₀ ⟨ht₀.1, ht₀.2.trans hT.2⟩ z₀
    let ρ := graphLift F.h t₀ z₀
    let s₀ := -(min 1 (t₀ / ρ))
    let b := windowChart (graphLift F.h) Z t₀ ρ
    let R := win.cylinderRadius
    let e := win.cylinderStrain
    let scale := dilation e
    let ε := F.u t₀ z₀
    let H_evol := C_evol * (ε ^ (4 + α) * (1 + (1 + B) ^ (5 / 6 : ℝ)))
    let I_init := (2 * BD + 2 * L_init * BD) * ε ^ (4 + α)
    have hε : 0 < ε := win.scale_pos
    have hρ : 0 < ρ := win.radius_pos
    have hPow_nonneg : 0 ≤ ε ^ (4 + α) := Real.rpow_nonneg hε.le _
    have hI_nonneg : 0 ≤ I_init := by dsimp only [I_init]; positivity
    have hH_evol0 : 0 ≤ H_evol := by dsimp only [H_evol]; positivity
    have hε_width : ε ≤ Real.exp (-(16 * centralHalfWidth K)) :=
      hScales_width t₀ ⟨ht₀.1, ht₀.2.trans hT.2⟩ z₀
    have ha4 : 4 ≤ centralHalfWidth K := four_le_centralHalfWidth hK₀
    have hM16 : 16 * centralHalfWidth K ≤ M := by
      have hL := Real.log_le_log hε hε_width
      rw [Real.log_exp] at hL
      have hLog16 : 16 * centralHalfWidth K ≤ Real.log (1 / ε) := by
        rw [one_div, Real.log_inv]; linarith only [hL]
      calc
        16 * centralHalfWidth K ≤ 1 * Real.log (1 / ε) := by linarith only [hLog16]
        _ ≤ M₂ * Real.log (1 / ε) := mul_le_mul_of_nonneg_right hM₂ (by linarith only [ha4, hLog16])
        _ ≤ M := win.width_lower
    have hM_nonneg : 0 ≤ M := by linarith only [ha4, hM16]
    have hM2 : 2 < M := by linarith only [ha4, hM16]
    have hs₀_le : s₀ ≤ 0 := neg_nonpos.mpr (le_min (by norm_num) (div_nonneg win.time_nonneg hρ.le))
    have hs₀_mem : s₀ ∈ normalizedTimes t₀ ρ := ⟨le_rfl, hs₀_le⟩
    have hNegS₀ : -s₀ ≤ 1 := by dsimp only [s₀]; rw [neg_neg]; exact min_le_left _ _
    have hLen : 0 - s₀ ≤ 1 := by rw [zero_sub]; exact hNegS₀
    have hR_meas : Measurable R :=
      win.measurable_cylinderRadius (F.continuousOn_windowRadius ⟨ht₀.1, ht₀.2.trans hT.2⟩ win)
    have he_meas : Measurable e := win.measurable_cylinderStrain hR_meas
    have hScale_meas : Measurable scale :=
      (win.continuous_cylinderDilation hM_nonneg hR_meas).measurable
    have hParams : ∀ r ∈ Icc s₀ 0, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ 2 * (K + 2) ∧
        scale r ∈ Icc (Real.exp (-(2 * (K + 2)))) L_dil := fun r hr =>
      ⟨win.cylinderRadius_mem hM_nonneg r, win.abs_cylinderStrain_le hM_nonneg r,
        win.cylinderDilation_mem hM_nonneg hr⟩
    obtain ⟨F_tot, hF_meas, hF_HB, hBackTests⟩ :=
      hEvol F hScales_evol hT ht₀ hInd win
    let initial := cutoffState (timeCutoff t₀ ρ) e M b s₀
    have hInitReg : ContDiff ℝ 1 initial ∧
        (∀ x, |initial x| ≤ I_init) ∧
        (∀ x y, |initial x - initial y| ≤ I_init * |x - y| ^ (α / 2)) ∧
        (∀ x y, |deriv initial x - deriv initial y| ≤ I_init * |x - y| ^ (α / 2)) := by
      by_cases hEarly : t₀ < ρ
      · have hs₀_eq : s₀ = -(t₀ / ρ) := by
          dsimp only [s₀]; rw [min_eq_right ((div_lt_one hρ).mpr hEarly).le]
        have hInner : 2 * scale (-(t₀ / ρ)) < M / 2 := by
          have hScaleMem := win.cylinderDilation_mem hM_nonneg (hs₀_eq ▸ hs₀_mem)
          have hCent : centralHalfWidth K = 2 * L_dil := rfl
          linarith only [hScaleMem.2, hCent, ha4, hM16]
        have hb10_s : ContDiff ℝ 10 (b (-(t₀ / ρ))) := by
          have hm := physicalTime_mem hρ (hs₀_eq ▸ hs₀_mem)
          have _ : physicalTime t₀ ρ (-(t₀ / ρ)) ∈ Icc 0 F.tb := ⟨hm.1, hm.2.trans (ht₀.2.trans hT.2)⟩
          exact ((F.h (physicalTime t₀ ρ (-(t₀ / ρ)))).property.1.comp
            (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ
        have hAbsBD : ∀ y, |cutoffState (timeCutoff t₀ ρ) e M b (-(t₀ / ρ)) y| ≤ BD * ε ^ (4 + α) :=
          abs_cutoffState_early_le hEarly hInner (mul_nonneg hBD hPow_nonneg)
            (fun x hx => win.initial_face hEarly x (abs_le.mpr hx) 9 (by decide) (by decide))
        have hEarlyB := cutoffState_early_initial_bounds hEarly hInner
          (win.cylinderDilation_mem hM_nonneg (hs₀_eq ▸ hs₀_mem)).2 h1L hσ₀ hσ₁ hBD hε
          hb10_s (fun x hx => win.initial_tenth_differentiable hEarly x (abs_lt.mpr hx))
          (fun j hj9 hj11 x hx => win.initial_face hEarly x (abs_le.mpr hx) j (by omega) hj11)
        have hSm1 : ContDiff ℝ 1 initial := by
          dsimp only [initial]; rw [hs₀_eq]; exact hEarlyB.1
        have hDerHB := hEarlyB.2
        have hDerBound : ∀ z, |deriv initial z| ≤ L_init * (BD * ε ^ (4 + α)) := fun z => by
          dsimp only [initial]; rw [hs₀_eq]
          refine (hDerHB.abs_le z (mem_univ _)).trans ?_
          exact mul_le_mul_of_nonneg_right hL_init_ge (mul_nonneg hBD hPow_nonneg)
        have hAbsInit : ∀ y, |initial y| ≤ I_init := fun y => by
          have h1 : |initial y| ≤ BD * ε ^ (4 + α) := by
            dsimp only [initial]; rw [hs₀_eq]; exact hAbsBD y
          have h2 : BD * ε ^ (4 + α) ≤ I_init := by
            dsimp only [I_init]
            have hT0 : 0 ≤ (BD + 2 * L_init * BD) * ε ^ (4 + α) := by positivity
            linarith only [hT0]
          exact h1.trans h2
        refine ⟨hSm1, hAbsInit, fun x y => ?_, fun x y => ?_⟩
        · by_cases hNear : |x - y| ≤ 1
          · have hLip : |initial x - initial y| ≤ (L_init * (BD * ε ^ (4 + α))) * |x - y| := by
              simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
                (fun z _ => hSm1.differentiable one_ne_zero z)
                (fun z _ => by simpa only [Real.norm_eq_abs] using hDerBound z)
                convex_univ (mem_univ y) (mem_univ x)
            have hRpow : |x - y| ≤ |x - y| ^ (α / 2) :=
              Real.self_le_rpow_of_le_one (abs_nonneg _) hNear hσ₁.le
            have hCo : L_init * (BD * ε ^ (4 + α)) ≤ I_init := by
              dsimp only [I_init]
              have hT0 : 0 ≤ (2 * BD + L_init * BD) * ε ^ (4 + α) := by positivity
              linarith only [hT0]
            calc
              |initial x - initial y| ≤ (L_init * (BD * ε ^ (4 + α))) * |x - y| := hLip
              _ ≤ I_init * |x - y| ^ (α / 2) :=
                mul_le_mul hCo hRpow (abs_nonneg _) hI_nonneg
          · have hFar : 1 ≤ |x - y| ^ (α / 2) := Real.one_le_rpow (lt_of_not_ge hNear).le hσ₀.le
            have hDiff : |initial x - initial y| ≤ 2 * (BD * ε ^ (4 + α)) := by
              have hx := hAbsBD x
              have hy := hAbsBD y
              dsimp only [initial]; rw [hs₀_eq]
              exact (abs_sub _ _).trans (by linarith only [hx, hy])
            have hCo : 2 * (BD * ε ^ (4 + α)) ≤ I_init := by
              dsimp only [I_init]
              have hT0 : 0 ≤ 2 * L_init * BD * ε ^ (4 + α) := by positivity
              linarith only [hT0]
            calc
              |initial x - initial y| ≤ 2 * (BD * ε ^ (4 + α)) := hDiff
              _ ≤ I_init * |x - y| ^ (α / 2) :=
                (hCo.trans (le_mul_of_one_le_right hI_nonneg hFar))
        · have hMod : |deriv initial x - deriv initial y| ≤
              initialDerivativeConstant L_dil * (BD * ε ^ (4 + α)) * |x - y| ^ (α / 2) := by
            dsimp only [initial]; rw [hs₀_eq]
            exact hDerHB.abs_sub_le y (mem_univ _) x (mem_univ _)
          have hCo : initialDerivativeConstant L_dil * (BD * ε ^ (4 + α)) ≤ I_init := by
            have h1 : initialDerivativeConstant L_dil * (BD * ε ^ (4 + α)) ≤ L_init * (BD * ε ^ (4 + α)) :=
              mul_le_mul_of_nonneg_right hL_init_ge (mul_nonneg hBD hPow_nonneg)
            have h2 : L_init * (BD * ε ^ (4 + α)) ≤ I_init := by
              dsimp only [I_init]
              have hT0 : 0 ≤ (2 * BD + L_init * BD) * ε ^ (4 + α) := by positivity
              linarith only [hT0]
            exact h1.trans h2
          exact hMod.trans (mul_le_mul_of_nonneg_right hCo (Real.rpow_nonneg (abs_nonneg _) _))
      · have hLate : ρ ≤ t₀ := le_of_not_gt hEarly
        have hs₀_eq : s₀ = -1 := by
          dsimp only [s₀]; rw [min_eq_left ((one_le_div hρ).mpr hLate)]
        have hZero : initial = fun _ => 0 := by
          dsimp only [initial]; rw [hs₀_eq]; exact cutoffState_late_eq_zero hLate
        have hLateB := cutoffState_late_initial_bounds (M := M) (σ := α / 2) (e := e) (b := b) hLate
        have hSm1 : ContDiff ℝ 1 initial := by
          dsimp only [initial]; rw [hs₀_eq]; exact hLateB.1
        refine ⟨hSm1, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
        · rw [hZero]; simp only [abs_zero]; exact hI_nonneg
        · rw [hZero]; simp only [sub_self, abs_zero]
          exact mul_nonneg hI_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        · rw [hZero]; simp only [deriv_const', sub_self, abs_zero]
          exact mul_nonneg hI_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    let terminal := cutoffState (timeCutoff t₀ ρ) e M b 0
    have hTermCont : Continuous terminal := continuous_cutoffState_zero F win
    obtain ⟨Z_pre, hZ_pre⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hTermCont.continuousOn (s := Icc (-2 : ℝ) 2))
    let Zbound := max Z_pre 0
    have hTermBound : ∀ x, |terminal x| ≤ Zbound := fun x => by
      by_cases hx : |x| ≤ 2
      · have hP := hZ_pre x (abs_le.mp hx)
        rw [Real.norm_eq_abs] at hP
        exact hP.trans (le_max_left _ _)
      · have hx2 : 2 ≤ |x| := le_of_not_ge hx
        have hZ : terminal x = 0 := by
          dsimp only [terminal, cutoffState]
          rw [spatialCutoff_eq_zero hx2, mul_zero, zero_mul]
        rw [hZ, abs_zero]
        exact le_max_right _ _
    have hBack := endpoint_eq_of_compact_frequency_tests (K := 2 * (K + 2))
      (lo := Real.exp (-(2 * (K + 2)))) (hi := L_dil) (σ := α / 2)
      (H := I_init + H_evol) (Zbound := Zbound)
      h2K_pos (Real.exp_pos _) (Real.exp_pos _) hσ₀ (add_nonneg hI_nonneg hH_evol0)
      hs₀_le hLen hR_meas he_meas hScale_meas hParams
      (fun x => (hInitReg.2.1 x).trans (by linarith only [hH_evol0]))
      (fun x y => (hInitReg.2.2.1 x y).trans (mul_le_mul_of_nonneg_right (by linarith only [hH_evol0])
        (Real.rpow_nonneg (abs_nonneg _) _)))
      hTermCont hTermBound hF_meas
      (fun r x => ((hF_HB r).abs_le x (mem_univ _)).trans (by linarith only [hI_nonneg]))
      (fun r x y => ((hF_HB r).abs_sub_le y (mem_univ _) x (mem_univ _)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hI_nonneg]) (Real.rpow_nonneg (abs_nonneg _) _)))
      (fun φ hφ => by simpa only [windowFrequency] using hBackTests φ hφ)
    have hDuhamelPt : ∀ x, (terminal x : ℂ) =
        cylindricalWindowHomogeneous R e scale s₀ 0 initial x +
          cylindricalWindowDuhamel R e scale s₀ 0 F_tot x := fun x =>
      congrFun hBack x
    have hPsi0 : timeCutoff t₀ ρ 0 = 1 := by
      dsimp only [timeCutoff]
      split_ifs
      · rfl
      · rw [mul_zero]; exact spatialCutoff_eq_one (by rw [abs_zero]; norm_num)
    have hHold10 : holderNorm (α / 2) (iteratedDeriv 10 (b 0)) ≤ C_MR * (I_init + H_evol) :=
      hMR_all hs₀_le hNegS₀ hM2 hPsi0 hR_meas he_meas hScale_meas hParams
        hInitReg.1 hI_nonneg hInitReg.2.1 hInitReg.2.2.2 hF_meas hF_HB hDuhamelPt
    have hJetEq : F.jetNorm t₀ z₀ 10 = holderNorm (α / 2) (iteratedDeriv 10 (b 0)) := by
      dsimp only [WindowFamily.jetNorm, b]
      rw [win.windowChart_at_center]
    rw [hJetEq]
    have hSum : I_init + H_evol ≤ (2 + 2 * L_init + C_evol) * (ε ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))) := by
      have hPow16 : 0 ≤ (1 + B) ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by positivity) _
      have hBD_le : BD ≤ 1 + BD + (1 + B) ^ (5 / 6 : ℝ) := by linarith only [hPow16]
      have h16_le : 1 + (1 + B) ^ (5 / 6 : ℝ) ≤ 1 + BD + (1 + B) ^ (5 / 6 : ℝ) := by linarith only [hBD]
      have hI_le : I_init ≤ (2 + 2 * L_init) * (ε ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))) := by
        calc
          I_init = (2 + 2 * L_init) * (ε ^ (4 + α) * BD) := by dsimp only [I_init]; ring
          _ ≤ (2 + 2 * L_init) * (ε ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBD_le hPow_nonneg) (by positivity)
      have hH_le : H_evol ≤ C_evol * (ε ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h16_le hPow_nonneg) hC_evol_pos.le
      calc
        I_init + H_evol ≤ (2 + 2 * L_init) * (ε ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))) +
            C_evol * (ε ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))) := add_le_add hI_le hH_le
        _ = (2 + 2 * L_init + C_evol) * (ε ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))) := by ring
    have hCT_ge : C_MR * (2 + 2 * L_init + C_evol) ≤ CT := le_max_right _ _
    calc
      holderNorm (α / 2) (iteratedDeriv 10 (b 0)) ≤ C_MR * (I_init + H_evol) := hHold10
      _ ≤ C_MR * ((2 + 2 * L_init + C_evol) * (ε ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hSum hC_MR_pos.le
      _ = (C_MR * (2 + 2 * L_init + C_evol)) * (ε ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))) := by ring
      _ ≤ CT * (ε ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_right hCT_ge (mul_nonneg hPow_nonneg (by positivity))
      _ = CT * F.u t₀ z₀ ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ)) := by dsimp only [ε]; ring

end DropFormation.Manuscript.S05.WindowDuhamelBounds
