import DropFormation.Manuscript.AppF.FrameJet

/-!
# The characteristic windows in Theorem 5.2

The axial variable and time are scaled by the radius at the centre. The
centre profile is the zero-time slice of the scaled characteristic window.
-/

namespace DropFormation.Manuscript.S05.Theorem02WindowHypotheses

open Set MeasureTheory
open DropFormation.Manuscript.AppF.Lemma03 (jet radiusFrame windowEnergy)

noncomputable section

/-- The time interval in central-radius units. -/
def normalizedTimes (t₀ ρ : ℝ) : Set ℝ :=
  Icc (-(min 1 (t₀ / ρ))) 0

/-- Physical time corresponding to the normalized time `τ`. -/
def physicalTime (t₀ ρ τ : ℝ) : ℝ := t₀ + ρ * τ

/-- The radius in the moving frame, where `Z` is parametrized by normalized time. -/
def windowChart (h : ℝ → ℝ → ℝ) (Z : ℝ → ℝ) (t₀ ρ τ : ℝ) : ℝ → ℝ :=
  radiusFrame (h (physicalTime t₀ ρ τ)) (Z τ) ρ

/-- The centre profile used in the induction quantity. -/
def centerChart (h : ℝ → ℝ → ℝ) (t₀ z₀ : ℝ) : ℝ → ℝ :=
  radiusFrame (h t₀) z₀ (h t₀ z₀)

/-- Physical tension in central-radius units. -/
def normalizedTension (T : ℝ → ℝ) (t₀ ρ τ : ℝ) : ℝ :=
  T (physicalTime t₀ ρ τ) / ρ

theorem zero_mem_normalizedTimes {t₀ ρ : ℝ} (ht₀ : 0 ≤ t₀) (hρ : 0 < ρ) :
    (0 : ℝ) ∈ normalizedTimes t₀ ρ :=
  ⟨neg_nonpos.mpr (le_min zero_le_one (div_nonneg ht₀ hρ.le)), le_rfl⟩

theorem physicalTime_initial {t₀ ρ : ℝ} (hρ : ρ ≠ 0) :
    physicalTime t₀ ρ (-(t₀ / ρ)) = 0 := by
  have hCancel : ρ * (t₀ / ρ) = t₀ := by
    rw [mul_comm, div_mul_cancel₀ _ hρ]
  rw [physicalTime, mul_neg, hCancel, add_neg_cancel]

theorem physicalTime_mem {t₀ ρ τ : ℝ} (hρ : 0 < ρ)
    (hτ : τ ∈ normalizedTimes t₀ ρ) : physicalTime t₀ ρ τ ∈ Icc 0 t₀ := by
  have hLo : -(t₀ / ρ) ≤ τ :=
    (neg_le_neg (min_le_right (1 : ℝ) (t₀ / ρ))).trans hτ.1
  have hMul := mul_le_mul_of_nonneg_left hLo hρ.le
  rw [mul_neg, mul_comm ρ, div_mul_cancel₀ _ hρ.ne'] at hMul
  exact ⟨by dsimp [physicalTime]; linarith only [hMul],
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hρ.le hτ.2)⟩

theorem initial_mem_normalizedTimes {t₀ ρ : ℝ} (ht₀ : 0 ≤ t₀) (hρ : 0 < ρ)
    (hEarly : t₀ < ρ) : -(t₀ / ρ) ∈ normalizedTimes t₀ ρ := by
  have hDiv : t₀ / ρ ≤ 1 := (div_le_iff₀ hρ).2 (by simpa using hEarly.le)
  refine ⟨?_, neg_nonpos.mpr (div_nonneg ht₀ hρ.le)⟩
  change -(min 1 (t₀ / ρ)) ≤ -(t₀ / ρ)
  rw [min_eq_right hDiv]

theorem windowChart_initial {h : ℝ → ℝ → ℝ} {Z : ℝ → ℝ} {t₀ ρ : ℝ} (hρ : ρ ≠ 0) :
    windowChart h Z t₀ ρ (-(t₀ / ρ)) = radiusFrame (h 0) (Z (-(t₀ / ρ))) ρ := by
  simp only [windowChart, physicalTime_initial hρ]

/-- The window assumptions in radius coordinates. The velocity `v τ` is
the normalized velocity with the frame translation subtracted. -/
structure WindowData (h u : ℝ → ℝ → ℝ) (T : ℝ → ℝ) (vbar : ℝ → ℝ → ℝ)
    (Z : ℝ → ℝ) (v : ℝ → Cartesian → Cartesian) (t₀ z₀ α A K KE BD M₂ M : ℝ) : Prop where
  time_nonneg : 0 ≤ t₀
  radius_pos : 0 < h t₀ z₀
  scale_pos : 0 < u t₀ z₀
  center : Z 0 = z₀
  trajectory : ∀ τ ∈ normalizedTimes t₀ (h t₀ z₀),
    HasDerivWithinAt Z
      (h t₀ z₀ * vbar (physicalTime t₀ (h t₀ z₀) τ) (Z τ))
      (normalizedTimes t₀ (h t₀ z₀)) τ
  width_lower : M₂ * Real.log (1 / u t₀ z₀) ≤ M
  width_upper : M ≤ 2 * M₂ * Real.log (1 / u t₀ z₀)
  scale_ratio : ∀ τ ∈ normalizedTimes t₀ (h t₀ z₀), ∀ x, |x| ≤ M →
    let scale := u (physicalTime t₀ (h t₀ z₀) τ) (Z τ + h t₀ z₀ * x)
    A⁻¹ * u t₀ z₀ ≤ scale ∧ scale ≤ A * u t₀ z₀
  radius_band : ∀ τ ∈ normalizedTimes t₀ (h t₀ z₀), ∀ x, |x| ≤ M →
    windowChart h Z t₀ (h t₀ z₀) τ x ∈ Icc (1 / 2) 2
  derivatives : ∀ τ ∈ normalizedTimes t₀ (h t₀ z₀), ∀ x, |x| ≤ M →
    ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      |iteratedDeriv j (windowChart h Z t₀ (h t₀ z₀) τ) x| ≤ (u t₀ z₀) ^ j
  fourth_modulus : ∀ τ ∈ normalizedTimes t₀ (h t₀ z₀), ∀ x y,
    |x| ≤ M → |y| ≤ M → |x - y| ≤ 1 →
      |iteratedDeriv 4 (windowChart h Z t₀ (h t₀ z₀) τ) x -
        iteratedDeriv 4 (windowChart h Z t₀ (h t₀ z₀) τ) y| ≤
          (u t₀ z₀) ^ (4 + α) * |x - y| ^ α
  tension_measurable :
    Measurable (fun τ : normalizedTimes t₀ (h t₀ z₀) => normalizedTension T t₀ (h t₀ z₀) τ)
  tension_bound : ∀ τ ∈ normalizedTimes t₀ (h t₀ z₀),
    |normalizedTension T t₀ (h t₀ z₀) τ| ≤ K
  strain : ∀ τ ∈ normalizedTimes t₀ (h t₀ z₀),
    windowEnergy (windowChart h Z t₀ (h t₀ z₀) τ)
      (normalizedTension T t₀ (h t₀ z₀) τ) (v τ) M ≤
        ENNReal.ofReal (KE * M ^ 3 * (u t₀ z₀) ^ 2)
  initial_face : t₀ < h t₀ z₀ → ∀ x, |x| ≤ M → ∀ j : ℕ, 5 ≤ j → j ≤ 11 →
    |iteratedDeriv j (windowChart h Z t₀ (h t₀ z₀) (-(t₀ / h t₀ z₀))) x| ≤
      BD * (u t₀ z₀) ^ (4 + α)
  initial_tenth_differentiable : t₀ < h t₀ z₀ → ∀ x, |x| < M →
    DifferentiableAt ℝ
      (iteratedDeriv 10 (windowChart h Z t₀ (h t₀ z₀) (-(t₀ / h t₀ z₀)))) x

variable {h u : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {vbar : ℝ → ℝ → ℝ}
variable {Z : ℝ → ℝ} {v : ℝ → Cartesian → Cartesian}
variable {t₀ z₀ α A K KE BD M₂ M : ℝ}

theorem WindowData.windowChart_at_center (data : WindowData h u T vbar Z v t₀ z₀ α A K KE BD M₂ M) :
    windowChart h Z t₀ (h t₀ z₀) 0 = centerChart h t₀ z₀ := by
  simp [windowChart, physicalTime, centerChart, data.center]

/-- The smallness threshold can be chosen so the logarithmic window
contains the closed unit chart. -/
theorem WindowData.one_le_width (data : WindowData h u T vbar Z v t₀ z₀ α A K KE BD M₂ M)
    (hM₂ : 1 ≤ M₂) (hSmall : u t₀ z₀ ≤ Real.exp (-1)) : 1 ≤ M := by
  have hLog := Real.log_le_log data.scale_pos hSmall
  rw [Real.log_exp] at hLog
  have hOne : 1 ≤ Real.log (1 / u t₀ z₀) := by
    rw [one_div, Real.log_inv]
    linarith only [hLog]
  calc
    1 ≤ M₂ := hM₂
    _ ≤ M₂ * Real.log (1 / u t₀ z₀) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne (zero_le_one.trans hM₂)
    _ ≤ M := data.width_lower

/-- The low derivative bounds at the centre are exactly (D2). -/
theorem WindowData.derivatives_at_center
    (data : WindowData h u T vbar Z v t₀ z₀ α A K KE BD M₂ M)
    (hM : 0 ≤ M) (j : ℕ) (hj : 1 ≤ j) (hj₄ : j ≤ 4) :
    |iteratedDeriv j (centerChart h t₀ z₀) 0| ≤ (u t₀ z₀) ^ j := by
  have hd := data.derivatives 0 (zero_mem_normalizedTimes data.time_nonneg data.radius_pos)
    0 (by simpa only [abs_zero] using hM) j hj hj₄
  rw [data.windowChart_at_center] at hd
  exact hd

/-- At physical time zero the initial-face bounds hold on the actual centre
profile used in the induction quantity. -/
theorem WindowData.initial_chart_derivatives
    (data : WindowData h u T vbar Z v 0 z₀ α A K KE BD M₂ M) (hM : 1 ≤ M)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (j : ℕ) (hj : 5 ≤ j) (hj₁₁ : j ≤ 11) :
    |iteratedDeriv j (centerChart h 0 z₀) x| ≤ BD * (u 0 z₀) ^ (4 + α) := by
  have hd := data.initial_face data.radius_pos x ((abs_le.mpr hx).trans hM) j hj hj₁₁
  simpa only [zero_div, neg_zero, data.windowChart_at_center] using hd

/-- The eleventh derivative exists on the open initial chart. -/
theorem WindowData.initial_tenth_differentiableAt_full
    (data : WindowData h u T vbar Z v 0 z₀ α A K KE BD M₂ M)
    {x : ℝ} (hx : x ∈ Ioo (-M) M) :
    DifferentiableAt ℝ (iteratedDeriv 10 (centerChart h 0 z₀)) x := by
  have hd := data.initial_tenth_differentiable data.radius_pos x (abs_lt.mpr hx)
  simpa only [zero_div, neg_zero, data.windowChart_at_center] using hd

/-- The initial data allow a mean-value estimate at order ten on the unit chart. -/
theorem WindowData.initial_tenth_differentiableAt
    (data : WindowData h u T vbar Z v 0 z₀ α A K KE BD M₂ M) (hM : 1 ≤ M)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (iteratedDeriv 10 (centerChart h 0 z₀)) x := by
  exact data.initial_tenth_differentiableAt_full
    (abs_lt.mp ((abs_lt.mpr hx).trans_le hM))

/-- The derivative at the centre of the radius profile is the physical jet. -/
theorem centerChart_derivative_eq_jet {j : ℕ} (hh : ContDiff ℝ j (h t₀))
    (hρ : 0 < h t₀ z₀) (hj : 1 ≤ j) :
    iteratedDeriv j (centerChart h t₀ z₀) 0 = jet (h t₀) j z₀ := by
  have hFrame := DropFormation.Manuscript.AppF.FrameJet.frame_jet_of_contDiff
    (Z := z₀) hh hρ hj 0
  have hOne : radiusFrame (h t₀) z₀ (h t₀ z₀) 0 = 1 := by
    simp [radiusFrame, hρ.ne']
  simpa only [centerChart, jet, hOne, one_pow, one_mul, mul_zero, add_zero] using hFrame

end

end DropFormation.Manuscript.S05.Theorem02WindowHypotheses
