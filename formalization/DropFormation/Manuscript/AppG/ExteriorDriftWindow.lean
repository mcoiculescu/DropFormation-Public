import DropFormation.Manuscript.AppG.ExteriorDrift
import DropFormation.Manuscript.AppG.ExteriorDriftInterpolation
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Exterior smoothing on a terminal time interval

The translated cutoff path obeys the frozen equation with zero initial
value. A maximal-regularity estimate for the frozen operator and the
local coefficient estimates give a bound at the final time.
-/

namespace DropFormation.Manuscript.AppG.ExteriorDriftWindow

open ExteriorAbsorption ExteriorDrift ExteriorDriftInterpolation Filter MeasureTheory Set
open S07.Prop01AxialDerivative S07.Prop01AxialTranslation
open scoped Topology

/-- Pointwise use of the frozen maximal-regularity estimate on the translated cutoff problem. -/
theorem norm_final_profile_le {L α t d C C₀ Cℓ Cℓν ell ν : ℝ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hd : 0 < d)
    {G : X1 L α → X0 L α} {d₀ : ℝ → ℝ} {f y : ℝ → X1 L α} {P g : ℝ → X0 L α}
    (hDrift : Continuous d₀) (hY : ContinuousOn y (Icc (t - d) t))
    (hP : ContinuousOn P (Icc (t - d) t)) (hg : ContinuousOn g (Icc (t - d) t))
    (hA : ContinuousOn (fun s => fderiv ℝ G (translateLittleHolder (driftShift d₀ t s) (f s)))
      (Icc (t - d) t))
    (hEvol : ∀ s ∈ Icc (t - d) t,
      HasDerivAt (fun r => lowerAxialOrder hL hα₀ hα₁ (y r))
        (fderiv ℝ G (f s) (y s) - d₀ s • axialDerivative (y s) - P s + g s) s)
    (hCov : ∀ s ∈ Icc (t - d) t,
      translateLittleHolder (driftShift d₀ t s) (fderiv ℝ G (f s) (y s)) =
        fderiv ℝ G (translateLittleHolder (driftShift d₀ t s) (f s))
          (translateLittleHolder (driftShift d₀ t s) (y s)))
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hCℓ : 0 ≤ Cℓ) (hCℓν : 0 ≤ Cℓν)
    (hell : 0 ≤ ell) (hν : 0 ≤ ν)
    (hVariation : ∀ s ∈ Icc (t - d) t,
      ‖fderiv ℝ G (translateLittleHolder (driftShift d₀ t s) (f s)) - fderiv ℝ G (f t)‖ ≤ C * d)
    (hTransport : ∀ s ∈ Icc (t - d) t,
      ‖timeCutoff t d s • translateLittleHolder (driftShift d₀ t s) (P s)‖ ≤
        (C * ell + ν * Cℓ) * ‖timeCutoff t d s • translateLittleHolder (driftShift d₀ t s) (y s)‖ +
          Cℓν * ‖lowerAxialOrder hL hα₀ hα₁
            (timeCutoff t d s • translateLittleHolder (driftShift d₀ t s) (y s))‖)
    (hData : ∀ s ∈ Icc (t - d) t, ‖g s‖ + ‖lowerAxialOrder hL hα₀ hα₁ (y s)‖ ≤ Cℓ)
    (hFrozen : ∀ {Z : ℝ → X1 L α} {R : ℝ → X0 L α}
      (hZ : ContinuousOn Z (Icc (t - d) t)) (hR : ContinuousOn R (Icc (t - d) t)),
      Z (t - d) = 0 →
      (∀ s ∈ Icc (t - d) t, HasDerivWithinAt (fun r => lowerAxialOrder hL hα₀ hα₁ (Z r))
        (fderiv ℝ G (f t) (Z s) + R s) (Icc (t - d) t) s) →
      ‖restrictTimePath hZ‖ ≤ C₀ * ‖restrictTimePath hR‖)
    (hSmall : C₀ * (C * ell + ν * Cℓ + C * d) ≤ 1 / 2) :
    ‖y t‖ ≤ 2 * C₀ * (Cℓν * Cℓ + Cℓ * (1 + 2 / d)) := by
  let a := driftShift d₀ t
  let χ := timeCutoff t d
  let ι := lowerAxialOrder (k := 2) hL hα₀ hα₁
  let yMove (s : ℝ) := translateLittleHolder (a s) (y s)
  let PMove (s : ℝ) := translateLittleHolder (a s) (P s)
  let gMove (s : ℝ) := translateLittleHolder (a s) (g s)
  let A (s : ℝ) := fderiv ℝ G (translateLittleHolder (a s) (f s))
  let A₀ := fderiv ℝ G (f t)
  let Y (s : ℝ) := χ s • yMove s
  let transport (s : ℝ) := χ s • PMove s
  let forcing (s : ℝ) := χ s • gMove s + d⁻¹ • ι (yMove s)
  let residual (s : ℝ) := (A s - A₀) (Y s) - transport s + forcing s
  have hShiftDiff : Differentiable ℝ a := fun s =>
    (hasDerivAt_driftShift (hDrift.intervalIntegrable s t)
      (hDrift.stronglyMeasurableAtFilter volume (𝓝 s)) hDrift.continuousAt).differentiableAt
  have hShiftCont : Continuous a := hShiftDiff.continuous
  have hCutCont : Continuous χ :=
    (show Differentiable ℝ χ from fun s => (hasDerivAt_timeCutoff t d s).differentiableAt).continuous
  have hYMove : ContinuousOn yMove (Icc (t - d) t) :=
    continuousOn_moving_translate hL hα₀ hα₁ hY hShiftCont.continuousOn
  have hPMove : ContinuousOn PMove (Icc (t - d) t) :=
    continuousOn_moving_translate hL hα₀ hα₁ hP hShiftCont.continuousOn
  have hgMove : ContinuousOn gMove (Icc (t - d) t) :=
    continuousOn_moving_translate hL hα₀ hα₁ hg hShiftCont.continuousOn
  have hYC : ContinuousOn Y (Icc (t - d) t) := hCutCont.continuousOn.smul hYMove
  have hTC : ContinuousOn transport (Icc (t - d) t) := hCutCont.continuousOn.smul hPMove
  have hFC : ContinuousOn forcing (Icc (t - d) t) :=
    (hCutCont.continuousOn.smul hgMove).add
      ((ι.continuous.comp_continuousOn hYMove).fun_const_smul d⁻¹)
  have hRC : ContinuousOn residual (Icc (t - d) t) :=
    ((((show ContinuousOn A (Icc (t - d) t) from hA).sub continuousOn_const).clm_apply hYC).sub hTC).add hFC
  have hAeq : A t = A₀ := by
    dsimp only [A, A₀, a]
    rw [driftShift_final, translateLittleHolder_zero_eq]
  have hDeriv (s : ℝ) (hs : s ∈ Icc (t - d) t) :
      HasDerivWithinAt (fun r => ι (Y r)) (A₀ (Y s) + residual s) (Icc (t - d) t) s := by
    have hMove : HasDerivAt (fun r => ι (yMove r)) (A s (yMove s) - PMove s + gMove s) s :=
      hasDerivAt_remove_constant_drift hL hα₀ hα₁ (t := t) (G := G) (d₀ := d₀)
        (f := f) (y := y) (P := P) (g := g) hDrift (hEvol s hs) rfl (hCov s hs)
    have hCut := hasDerivAt_timeCutoff_frozen hL hα₀ hα₁ (t := t) (d := d)
      (A := A) (y := yMove) (P := PMove) (g := gMove) hMove
    rw [hAeq] at hCut
    refine hCut.hasDerivWithinAt.congr_deriv ?_
    dsimp only [Y, χ, residual, transport, forcing]
    abel
  have h0 : Y (t - d) = 0 := (timeCutoff_driftShift_endpoints hd d₀ y).1
  have ht : Y t = y t := (timeCutoff_driftShift_endpoints hd d₀ y).2
  have hSmallNorm (s : ℝ) (hs : s ∈ Icc (t - d) t) : ‖ι (Y s)‖ ≤ Cℓ :=
    norm_lower_cutoff_translate_le hL hα₀ hα₁ hd hs
      ((le_add_of_nonneg_left (norm_nonneg (g s))).trans (hData s hs))
  have hForcing (s : ℝ) (hs : s ∈ Icc (t - d) t) : ‖forcing s‖ ≤ Cℓ * (1 + 2 / d) := by
    refine norm_cutoff_forcing_le hd hs (y := ι (yMove s)) (g := gMove s) ?_
    have hLowEq : ι (yMove s) = translateLittleHolder (a s) (ι (y s)) :=
      lowerAxialOrder_translate hL hα₀ hα₁ (a s) (y s)
    change ‖translateLittleHolder (a s) (g s)‖ + ‖ι (yMove s)‖ ≤ Cℓ
    rw [hLowEq, (translateLittleHolder (a s)).norm_map, (translateLittleHolder (a s)).norm_map]
    exact hData s hs
  have hMR := hFrozen hYC hRC h0 hDeriv
  have hBound := norm_exterior_cutoff_endpoint_le hL hα₀ hα₁ hd (restrictTimePath hYC)
    (restrictTimePath hTC) (restrictTimePath hFC) (restrictTimePath hRC) (fun s => A s) A₀
    hC hC₀ hCℓ hCℓν hell hν (fun s => hVariation s s.property) (fun s => hTransport s s.property)
    (fun s => hForcing s s.property) (fun _ => rfl) (fun s => hSmallNorm s s.property) hMR hSmall
  change ‖Y t‖ ≤ _ at hBound
  rwa [ht] at hBound

/-- On the interior of the unit-cutoff region, the recovered jets agree with the spatial jets
of the original height beginning at order `j`. -/
theorem localized_circleJet_eq {L α z : ℝ} {h ψ : ℝ → ℝ} {Y : X1 L α} (j i : ℕ)
    (hY : ∀ x : ℝ, liftCircle L Y x = ψ x ^ j * iteratedDeriv j h x)
    (hOne : ∀ᶠ x in 𝓝 z, ψ x = 1) :
    circleJet L i Y.val.val z = iteratedDeriv (j + i) h z := by
  have hEq : liftCircle L Y =ᶠ[𝓝 z] iteratedDeriv j h := by
    filter_upwards [hOne] with x hx
    rw [hY x, hx, one_pow, one_mul]
  change iteratedDeriv i (liftCircle L Y) z = _
  rw [hEq.iteratedDeriv_eq i, Nat.add_comm j i]
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

theorem abs_localized_jet_le {L α z : ℝ} {h ψ : ℝ → ℝ} {Y : X1 L α} (j i : ℕ)
    (hi : i ≤ 3) (hY : ∀ x : ℝ, liftCircle L Y x = ψ x ^ j * iteratedDeriv j h x)
    (hOne : ∀ᶠ x in 𝓝 z, ψ x = 1) : |iteratedDeriv (j + i) h z| ≤ ‖Y‖ := by
  rw [← localized_circleJet_eq j i hY hOne]
  exact abs_circleJet_le_littleHolder_norm Y hi z

theorem abs_localized_top_jet_sub_le {L α z w : ℝ} {h ψ : ℝ → ℝ} {Y : X1 L α} (j : ℕ)
    (hY : ∀ x : ℝ, liftCircle L Y x = ψ x ^ j * iteratedDeriv j h x)
    (hOneZ : ∀ᶠ x in 𝓝 z, ψ x = 1) (hOneW : ∀ᶠ x in 𝓝 w, ψ x = 1) :
    |iteratedDeriv (j + 3) h z - iteratedDeriv (j + 3) h w| ≤
      ‖Y‖ * dist (z : AddCircle L) (w : AddCircle L) ^ α := by
  rw [← localized_circleJet_eq j 3 hY hOneZ, ← localized_circleJet_eq j 3 hY hOneW]
  exact abs_top_circleJet_sub_le Y z w

end DropFormation.Manuscript.AppG.ExteriorDriftWindow
