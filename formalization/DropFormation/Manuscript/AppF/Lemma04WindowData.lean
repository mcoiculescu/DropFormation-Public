import DropFormation.Manuscript.AppF.Lemma04InitialFace
import DropFormation.Manuscript.AppF.Lemma04LogWidth
import DropFormation.Manuscript.AppF.Lemma04WindowScale

/-!
# Data for the characteristic window in Lemma F.4

The time parameter below is physical time. The affine change to radius time
maps the indicated closed time interval onto the window in Theorem 5.2.
-/

namespace DropFormation.Manuscript.AppF.Lemma04WindowData

open Set MeasureTheory Lemma03

/-- Physical times in the window preceding its centre. -/
def pastWindowTimes (t₀ ρ : ℝ) : Set ℝ := Icc (t₀ - min t₀ ρ) t₀

theorem normalizedTime_mem_pastWindowTimes {t₀ ρ τ : ℝ} (hρ : 0 < ρ)
    (hτ : τ ∈ Icc (-(min 1 (t₀ / ρ))) 0) : t₀ + ρ * τ ∈ pastWindowTimes t₀ ρ := by
  have hScale : ρ * (t₀ / ρ) = t₀ := by field_simp [hρ.ne']
  have hMin : ρ * min 1 (t₀ / ρ) = min t₀ ρ := by
    rw [mul_min_of_nonneg _ _ hρ.le, mul_one, hScale, min_comm]
  have hLo := mul_le_mul_of_nonneg_left hτ.1 hρ.le
  rw [mul_neg, hMin] at hLo
  exact ⟨by linarith only [hLo], by linarith only [mul_nonpos_of_nonneg_of_nonpos hρ.le hτ.2]⟩

/-- The centre scale is positive and continuous wherever the radius is. -/
theorem positive_continuous_scale {X : Type*} [TopologicalSpace X] {S : Set X}
    {h : X → ℝ} {A ω CD : ℝ} (hh : ContinuousOn h S) (hp : ∀ z ∈ S, 0 < h z)
    (hA : 0 < A) (hCD : 0 < CD) (hω : 0 ≤ ω) :
    ContinuousOn (fun z => CD * envelope A ω (h z)) S ∧
      ∀ z ∈ S, 0 < CD * envelope A ω (h z) := by
  have hScale : Continuous (fun r : ℝ => CD * envelope A ω r) :=
    continuous_const.mul (continuous_const.mul
      ((Real.continuous_rpow_const hω).comp (continuous_const.min continuous_id)))
  refine ⟨hScale.comp_continuousOn hh, fun z hz => ?_⟩
  exact mul_pos hCD (mul_pos hA (Real.rpow_pos_of_pos (lt_min zero_lt_one (hp z hz)) _))

/-- Conditions (D1)–(D4), the logarithmic width and scale ratios, and the initial
face in Theorem 5.2, measured in the fixed central-radius frame. -/
structure WindowData (h : ℝ → ℝ → ℝ) (Z T : ℝ → ℝ) (v : ℝ → Cartesian → Cartesian)
    (t₀ ρ α ω A CD KE BD M₂ M u : ℝ) : Prop where
  width_lower : M₂ * Real.log (1 / u) ≤ M
  width_upper : M ≤ 2 * M₂ * Real.log (1 / u)
  scale_pos : 0 < u
  radius_band : ∀ t ∈ pastWindowTimes t₀ ρ, ∀ x, |x| ≤ M →
    radiusFrame (h t) (Z t) ρ x ∈ Icc (1 / 2 : ℝ) 2
  scale_ratio : ∀ t ∈ pastWindowTimes t₀ ρ, ∀ x, |x| ≤ M →
    let w := CD * envelope A ω (h t (Z t + ρ * x))
    ((2 : ℝ)^ω)⁻¹ * u ≤ w ∧ w ≤ (2 : ℝ)^ω * u
  derivatives : ∀ t ∈ pastWindowTimes t₀ ρ, ∀ x, |x| ≤ M → ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
    |iteratedDeriv j (radiusFrame (h t) (Z t) ρ) x| ≤ u ^ j
  fourth_modulus : ∀ t ∈ pastWindowTimes t₀ ρ, ∀ x y, |x| ≤ M → |y| ≤ M → |x - y| ≤ 1 →
    |iteratedDeriv 4 (radiusFrame (h t) (Z t) ρ) x -
        iteratedDeriv 4 (radiusFrame (h t) (Z t) ρ) y| ≤ u ^ (4 + α) * |x - y| ^ α
  tension_measurable : Measurable (fun t => T t / ρ)
  tension_bound : ∀ t ∈ pastWindowTimes t₀ ρ, |T t / ρ| ≤ 2
  strain : ∀ t ∈ pastWindowTimes t₀ ρ,
    windowEnergy (radiusFrame (h t) (Z t) ρ) (T t / ρ) (v t) M ≤
      ENNReal.ofReal (KE * M ^ 3 * u ^ 2)
  initial_face : t₀ < ρ → ∀ x, |x| ≤ M → ∀ j : ℕ, 5 ≤ j → j ≤ 11 →
    |iteratedDeriv j (radiusFrame (h 0) (Z 0) ρ) x| ≤ BD * u ^ (4 + α)

set_option maxHeartbeats 800000 in
/-- Supply the moving-window data from the bootstrap slice estimates and the
scalar evolution along the central label, given the normalized Appendix B
comparison on the window. The smallness threshold is uniform in `ρ` and `t₀`.
The input ceiling `uMax` allows the threshold of Theorem 5.2 to be imposed. -/
theorem window_data_of_slice_estimates {α ω μ C C₄ Cenergy Bd : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hω : 0 < ω) (hω₁ : ω < 1)
    (hμ : 0 < μ) (hC : 1 ≤ C) (hC₄ : 0 ≤ C₄) (henergyC : 0 ≤ Cenergy)
    (hBd : 0 ≤ Bd) :
    ∃ CD ≥ (3 : ℝ), ∃ KE ≥ (1 : ℝ), ∃ BD ≥ (1 : ℝ),
      ∀ {Cσ : ℝ}, 1 ≤ Cσ → ∀ M₂ uMax : ℝ, 0 < M₂ → 0 < uMax → ∃ ε₀ > (0 : ℝ),
      ∀ (h : ℝ → ℝ → ℝ) (Z T Ht e : ℝ → ℝ) (v : ℝ → Cartesian → Cartesian)
        (t₀ ρ ε : ℝ),
        let A := Cσ * ε
        let w := fun t z => envelope A ω (h t z)
        let u := CD * envelope A ω ρ
        let M := 2 * M₂ * Real.log (1 / u)
        0 ≤ t₀ → 0 < ρ → 0 < ε → ε ≤ ε₀ → h t₀ (Z t₀) = ρ →
        ContinuousOn (fun t => h t (Z t)) (Icc 0 t₀) →
        (∀ t ∈ Icc 0 t₀, HasDerivWithinAt (fun τ => h τ (Z τ)) (Ht t) (Icc 0 t₀) t) →
        (∀ t ∈ Icc 0 t₀, |e t| ≤ 3 / 200) →
        (∀ t ∈ Icc 0 t₀, 6 * Ht t = 1 - T t / h t (Z t) + e t) →
        Measurable T →
        (∀ t ∈ Icc 0 t₀, ∀ z, 0 < T t / h t z ∧ T t / h t z < 3 / 2) →
        (∀ t ∈ pastWindowTimes t₀ ρ, ContDiff ℝ 4 (h t) ∧ ∀ z, 0 < h t z) →
        (∀ t ∈ pastWindowTimes t₀ ρ, ∀ z, |jet (h t) 1 z| ≤ w t z) →
        (∀ t ∈ pastWindowTimes t₀ ρ, ∀ z j, 1 ≤ j → j ≤ 4 → |jet (h t) j z| ≤ C * (w t z) ^ j) →
        (∀ t ∈ pastWindowTimes t₀ ρ, ∀ x y, naturalDistance (h t) x y ≤ 1 →
          |jet (h t) 4 x - jet (h t) 4 y| ≤
            C₄ * (w t x) ^ (4 + α) * (naturalDistance (h t) x y) ^ α) →
        (t₀ < ρ → ContDiff ℝ 11 (h 0) ∧ ∀ z j, 5 ≤ j → j ≤ 11 →
          |jet (h 0) j z| ≤ Bd * (envelope ε ω (h 0 z)) ^
            (if j ≤ 5 then (j : ℝ) else 4 + α)) →
        (∀ t ∈ pastWindowTimes t₀ ρ,
          WindowEnergyEstimate (radiusFrame (h t) (Z t) ρ) (T t / ρ) (v t) M μ Cenergy) →
        u ≤ uMax ∧ WindowData h Z T v t₀ ρ α ω A CD KE BD M₂ M u := by
  obtain ⟨CD, hCD, K, _, A₀, hA₀, hSlice⟩ :=
    result_of_windowEnergy hα hα₁ hω hω₁ hμ hC hC₄ henergyC
  have hCD₀ : 0 < CD := by linarith
  let KE := max 1 K
  let BD := max 1 (1024 * Bd)
  refine ⟨CD, hCD, KE, le_max_left _ _, BD, le_max_left _ _, ?_⟩
  intro Cσ hCσ M₂ uMax hM₂ huMax
  have hCσ₀ : 0 < Cσ := by linarith
  obtain ⟨u₀, hu₀, hWidth⟩ := Lemma04LogWidth.exists_log_width_threshold hM₂
  let uBound := min u₀ (min 1 uMax)
  have hUBound : 0 < uBound := lt_min hu₀ (lt_min zero_lt_one huMax)
  let Amax := min A₀ (uBound / CD)
  have hAmax : 0 < Amax := lt_min hA₀ (div_pos hUBound hCD₀)
  refine ⟨Amax / Cσ, div_pos hAmax hCσ₀, ?_⟩
  intro h Z T Ht e v t₀ ρ ε
  dsimp only
  intro ht₀ hρ hε hε₀ hCenter hCont hTime he hLaw hMeas hT hSmooth hSlope hJets hPair hInit hEnergy
  let A := Cσ * ε
  let u := CD * envelope A ω ρ
  let M := 2 * M₂ * Real.log (1 / u)
  have hA₀' : 0 < A := mul_pos hCσ₀ hε
  have hA : A ≤ Amax := by
    simpa only [A, mul_comm Cσ ε] using (le_div_iff₀ hCσ₀).mp hε₀
  have hAsmall : A ≤ A₀ := hA.trans (min_le_left _ _)
  have hAWidth : A ≤ uBound / CD := hA.trans (min_le_right _ _)
  have hPow : 0 < (min 1 ρ) ^ ω := Real.rpow_pos_of_pos (lt_min zero_lt_one hρ) _
  have hu : 0 < u := mul_pos hCD₀ (mul_pos hA₀' hPow)
  have huBound : u ≤ uBound := by
    have hCap := Real.rpow_le_one (le_min zero_le_one hρ.le) (min_le_left _ _) hω.le
    calc
      u ≤ CD * A := mul_le_mul_of_nonneg_left
        (by simpa only [envelope, mul_one] using mul_le_mul_of_nonneg_left hCap hA₀'.le) hCD₀.le
      _ ≤ uBound := by
        simpa only [mul_comm CD A] using (le_div_iff₀ hCD₀).mp hAWidth
  have hu₁ : u ≤ 1 := huBound.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huMax' : u ≤ uMax := huBound.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hWidthLo, hWidthHi, hWidth₂, hWidthSmall⟩ :=
    hWidth hu (huBound.trans (min_le_left _ _)) hCD (rfl : u = CD * envelope A ω ρ)
  have hRadius := Lemma04WindowScale.radius_and_tension_on_past_window ht₀ hρ hCenter
    hCont hTime (fun t ht => hT t ht (Z t)) he hLaw
  have hpast (t : ℝ) (ht : t ∈ pastWindowTimes t₀ ρ) : t ∈ Icc 0 t₀ :=
    ⟨by linarith only [ht.1, min_le_left t₀ ρ], ht.2⟩
  have hCenterBand (t : ℝ) (ht : t ∈ pastWindowTimes t₀ ρ) :
      radiusFrame (h t) (Z t) ρ 0 ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    have hBt := hRadius t ht
    change (3 / 4 : ℝ) ≤ radiusFrame (h t) (Z t) ρ 0 ∧ radiusFrame (h t) (Z t) ρ 0 ≤ 5 / 4
    simpa only [radiusFrame, mul_zero, add_zero] using And.intro hBt.1 hBt.2.1
  have hProof (t : ℝ) (ht : t ∈ pastWindowTimes t₀ ρ) :=
    hSlice (h t) (v t) A (Z t) ρ M (T t) (hSmooth t ht).1 (hSmooth t ht).2
      hA₀' hAsmall hρ (hT t (hpast t ht)) (hSlope t ht) (hJets t ht) (hPair t ht)
      (hCenterBand t ht) hWidth₂ hWidthSmall (hEnergy t ht)
  refine ⟨huMax', {
    width_lower := hWidthLo
    width_upper := hWidthHi
    scale_pos := hu
    radius_band := fun t ht => (hProof t ht).1
    scale_ratio := ?_
    derivatives := fun t ht => (hProof t ht).2.1
    fourth_modulus := fun t ht => (hProof t ht).2.2.1
    tension_measurable := hMeas.div_const ρ
    tension_bound := ?_
    strain := ?_
    initial_face := ?_
  }⟩
  · intro t ht x hx
    have hb : h t (Z t + ρ * x) / ρ ∈ Icc (1 / 2 : ℝ) 2 := (hProof t ht).1 x hx
    have h := Lemma04ScaleRatio.envelope_ratio_bounds (mul_nonneg hCD₀.le hA₀'.le) hω.le hρ hb
    simpa only [u, A, envelope, mul_assoc] using h
  · intro t ht
    have hB := hRadius t ht
    rw [abs_of_pos hB.2.2.1]
    exact hB.2.2.2.le
  · intro t ht
    exact (hProof t ht).2.2.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 K) (pow_nonneg (by linarith) 3)) (sq_nonneg u)))
  · intro htρ x hx j hj₅ hj₁₁
    have h0 : 0 ∈ pastWindowTimes t₀ ρ := by simp [pastWindowTimes, min_eq_left htρ.le, ht₀]
    obtain ⟨hReg, hData⟩ := hInit htρ
    have hOrders := Lemma04InitialFace.initial_face_orders hReg (hSmooth 0 h0).2 hρ hε hω.le
      hω₁.le (by linarith : 0 < 4 + α) (by linarith : 4 + α ≤ 5) hCσ hCD hBd hData
      (hProof 0 h0).1 hu₁ x hx j hj₅ hj₁₁
    exact hOrders.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (1024 * Bd))
      (Real.rpow_nonneg hu.le _))

end DropFormation.Manuscript.AppF.Lemma04WindowData
