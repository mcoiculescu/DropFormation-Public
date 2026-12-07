import DropFormation.Manuscript.AppE.Lemma01PairArc

/-!
# Pair quotient bounds on short and long label arcs
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairArcBounds

open Set Lemma01PairQuotient Lemma01PairArc

/-- The bound on the real-lift derivative supplies a global Lipschitz bound on the label circle. -/
theorem abs_sub_le_distance_of_lift_hasDerivAt {S K : ℝ} {a : AddCircle S → ℝ} {a' : ℝ → ℝ}
    (hDeriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => a (y : AddCircle S)) (a' x) x)
    (hBound : ∀ x, |a' x| ≤ K) (x y : AddCircle S) : |a x - a y| ≤ K * dist x y := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v, hv, hdist⟩ := exists_shortestLift u y
  have h := (convex_uIcc (𝕜 := ℝ) u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w : ℝ => a (w : AddCircle S)) (f' := a')
    (fun w _ => (hDeriv w).hasDerivWithinAt)
    (fun w _ => by simpa only [Real.norm_eq_abs] using hBound w)
    right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm u v, hdist, hv, dist_comm] at h
  exact h

theorem radiusScale_mul_length_le {ε δ c H₁ H₂ ell : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 3) (h₁ : 0 < H₁) (h₂ : 0 < H₂) (hc : 0 < c)
    (hRatio : |H₂ / H₁ - 1| ≤ 0.01) (hShort : ε * ell ≤ c * ((H₁ + H₂) / 2) ^ δ) :
    (ε * H₁ ^ (3 - δ)) * (ell / H₁ ^ (3 : ℕ)) ≤ 2 * c := by
  let μ := (H₁ + H₂) / 2
  have hμ : 0 < μ := half_pos (add_pos h₁ h₂)
  have hPow : H₁ ^ (3 : ℕ) = H₁ ^ (3 - δ) * H₁ ^ δ := by
    rw [← Real.rpow_add h₁, sub_add_cancel]
    norm_num
  have hScale : (ε * H₁ ^ (3 - δ)) * (ell / H₁ ^ (3 : ℕ)) = ε * ell / H₁ ^ δ := by
    rw [hPow]
    field_simp [(Real.rpow_pos_of_pos h₁ (3 - δ)).ne', (Real.rpow_pos_of_pos h₁ δ).ne']
  have hMeanRatio : μ / H₁ ≤ 1.01 := by
    have hE : μ / H₁ = (1 + H₂ / H₁) / 2 := by dsimp only [μ]; field_simp [h₁.ne']
    rw [hE]
    linarith only [(abs_le.mp hRatio).2]
  have hPowRatio : (μ / H₁) ^ δ ≤ 2 :=
    (Real.rpow_le_rpow (div_nonneg hμ.le h₁.le) hMeanRatio hδ.1).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ.2).trans (by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num))
  rw [hScale]
  calc
    _ ≤ c * μ ^ δ / H₁ ^ δ := div_le_div_of_nonneg_right hShort (Real.rpow_nonneg h₁.le _)
    _ = c * (μ / H₁) ^ δ := by rw [Real.div_rpow hμ.le h₁.le, mul_div_assoc]
    _ ≤ c * 2 := mul_le_mul_of_nonneg_left hPowRatio hc.le
    _ = 2 * c := mul_comm _ _

theorem pairScale_lower_on_longArc {ε δ α c H₁ H₂ ell : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hα : 0 ≤ α) (h₁ : 0 < H₁) (h₂ : 0 < H₂) (hell : 0 ≤ ell)
    (hLong : c * ((H₁ + H₂) / 2) ^ δ ≤ ε * ell) :
    let μ := (H₁ + H₂) / 2
    let ω := 3 - δ
    let q := 4 * ω - δ * α
    c ^ α * ε ^ (4 : ℝ) * μ ^ (4 * ω) ≤ pairScale ε (4 + α) q α H₁ H₂ ell := by
  intro μ ω q
  have hμ : 0 < μ := half_pos (add_pos h₁ h₂)
  have hP := Real.rpow_le_rpow (mul_nonneg hc.le (Real.rpow_nonneg hμ.le _)) hLong hα
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hμ.le _), ← Real.rpow_mul hμ.le,
    Real.mul_rpow hε.le hell] at hP
  have hQ : q + δ * α = 4 * ω := by dsimp only [q]; ring
  calc
    _ = ε ^ (4 : ℝ) * μ ^ q * (c ^ α * μ ^ (δ * α)) := by
      rw [← hQ, Real.rpow_add hμ]
      ring
    _ ≤ ε ^ (4 : ℝ) * μ ^ q * (ε ^ α * ell ^ α) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = _ := by
      rw [pairScale, Real.rpow_add hε]
      dsimp only [μ]
      ring

/-- The pair quotient is uniformly bounded before the short-arc argument is needed. -/
theorem pairModulus_le_on_longArc {X : Type*} [MetricSpace X] {H a : X → ℝ}
    {x y : X} {ε δ α m c U : ℝ} (hε : 0 < ε) (hc : 0 < c) (hα : 0 ≤ α)
    (hδ : δ ≤ 3) (hU : 0 ≤ U) (h₁ : 0 < H x) (h₂ : 0 < H y) (hm : m ≤ H x)
    (ha₁ : |a x| ≤ U * (ε * H x ^ (3 - δ)) ^ (4 : ℝ))
    (ha₂ : |a y| ≤ U * (ε * H y ^ (3 - δ)) ^ (4 : ℝ))
    (hLong : c * ((H x + H y) / 2) ^ δ ≤ ε * dist x y) :
    let ω := 3 - δ
    let q := 4 * ω - δ * α
    pairModulus ε (4 + α) q α m H a x y ≤ 2 * U * (2 : ℝ) ^ (4 * ω) / c ^ α := by
  intro ω q
  let μ := (H x + H y) / 2
  have hμ : 0 < μ := half_pos (add_pos h₁ h₂)
  have hω : 0 ≤ ω := sub_nonneg.mpr hδ
  have hN : c ^ α * ε ^ (4 : ℝ) * μ ^ (4 * ω) ≤
      pairScale ε (4 + α) q α (H x) (H y) (dist x y) :=
    pairScale_lower_on_longArc hε hc hα h₁ h₂ dist_nonneg hLong
  have hNpos : 0 < pairScale ε (4 + α) q α (H x) (H y) (dist x y) :=
    (by positivity : 0 < c ^ α * ε ^ (4 : ℝ) * μ ^ (4 * ω)).trans_le hN
  have hW : firstLabelWeight m (H x) ≤ 1 := by
    rw [firstLabelWeight]
    apply Real.exp_le_one_iff.mpr
    have hm' := (div_le_one h₁).mpr hm
    linarith only [hm']
  have hA (h : ℝ) (hh : 0 < h) (hh' : h ≤ 2 * μ) :
      U * (ε * h ^ ω) ^ (4 : ℝ) ≤ U * (ε ^ (4 : ℝ) * (2 * μ) ^ (4 * ω)) := by
    rw [Real.mul_rpow hε.le (Real.rpow_nonneg hh.le _), ← Real.rpow_mul hh.le, mul_comm ω]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hh.le hh' (by positivity)) (Real.rpow_nonneg hε.le _)) hU
  have hA₁ := ha₁.trans (hA (H x) h₁ (by dsimp only [μ]; linarith only [h₂]))
  have hA₂ := ha₂.trans (hA (H y) h₂ (by dsimp only [μ]; linarith only [h₁]))
  let B := 2 * U * (2 : ℝ) ^ (4 * ω) / c ^ α
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [pairModulus, div_le_iff₀ hNpos]
  change _ ≤ B * pairScale ε (4 + α) q α (H x) (H y) (dist x y)
  calc
    _ ≤ 1 * |a x - a y| := mul_le_mul_of_nonneg_right hW (abs_nonneg _)
    _ ≤ U * (ε ^ (4 : ℝ) * (2 * μ) ^ (4 * ω)) + U * (ε ^ (4 : ℝ) * (2 * μ) ^ (4 * ω)) :=
      (one_mul _).le.trans ((abs_sub _ _).trans (add_le_add hA₁ hA₂))
    _ = B * (c ^ α * ε ^ (4 : ℝ) * μ ^ (4 * ω)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hμ.le]
      dsimp only [B]
      field_simp [(Real.rpow_pos_of_pos hc α).ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN hB

/-- A first-contact pair with the short-arc jet bound stays away from the diagonal. -/
theorem separation_lower_of_contact {α κ A b d N W Δ L : ℝ}
    (hα : α < 1) (hA : 0 < A) (hb : 0 < b) (hd : 0 < d) (hL : 0 < L)
    (hW : W ≤ 1) (hScale : b ^ κ * d ^ α / 2 ≤ N)
    (hJet : |Δ| ≤ A * b ^ κ * d) (hContact : W * |Δ| / N = L) :
    (L / (2 * A)) ^ (1 / (1 - α) : ℝ) ≤ d := by
  have hB : 0 < b ^ κ * d ^ α / 2 :=
    half_pos (mul_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos hd _))
  have hN := hB.trans_le hScale
  have hLevel : L * N = W * |Δ| := ((div_eq_iff hN.ne').mp hContact).symm
  have hBound : L * (b ^ κ * d ^ α / 2) ≤ A * b ^ κ * d := by
    calc
      _ ≤ L * N := mul_le_mul_of_nonneg_left hScale hL.le
      _ = W * |Δ| := hLevel
      _ ≤ |Δ| := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hW (abs_nonneg Δ)
      _ ≤ _ := hJet
  have hMain : L ≤ 2 * A * d ^ (1 - α) := by
    calc
      L ≤ (A * b ^ κ * d) / (b ^ κ * d ^ α / 2) := (le_div_iff₀ hB).mpr hBound
      _ = _ := by
        rw [Real.rpow_sub hd, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hb κ).ne', (Real.rpow_pos_of_pos hd α).ne']
  have hγ : 0 < 1 - α := sub_pos.mpr hα
  have hA' : 0 < 2 * A := mul_pos (by norm_num) hA
  have hRatio : L / (2 * A) ≤ d ^ (1 - α) := (div_le_iff₀ hA').mpr (by linarith only [hMain])
  have h := Real.rpow_le_rpow (div_nonneg hL.le hA'.le) hRatio (div_nonneg zero_le_one hγ.le)
  rw [one_div, Real.rpow_rpow_inv hd.le hγ.ne'] at h
  simpa only [one_div] using h

/-- The higher closure jet has a small contribution when the scaled pair is far apart. -/
theorem closureDifference_le_of_scaledSeparation {H₁ H₂ b₁ b₂ C d κ α N A₁ A₂ : ℝ}
    (h₁ : 0 < H₁) (h₂ : 0 < H₂) (hb₁ : 0 < b₁) (hd : 0 < d) (hC : 0 ≤ C)
    (hHeightRatio : H₁ / H₂ ≤ 2) (hb₂ : b₂ ^ κ ≤ 2 * b₁ ^ κ)
    (hA₁ : |A₁| ≤ C * b₁ ^ κ) (hA₂ : |A₂| ≤ C * b₂ ^ κ)
    (hN : b₁ ^ κ * d ^ α / 2 ≤ N) :
    H₁ * |A₁ / H₁ - A₂ / H₂| / N ≤ 10 * C / d ^ α := by
  have hFactor : H₁ * |A₁ / H₁ - A₂ / H₂| = |A₁ - (H₁ / H₂) * A₂| := by
    calc
      _ = |H₁ * (A₁ / H₁ - A₂ / H₂)| := by rw [abs_mul, abs_of_pos h₁]
      _ = _ := by
        congr 1
        field_simp [h₁.ne', h₂.ne']
  have hTwo : |(H₁ / H₂) * A₂| ≤ 2 * (C * (2 * b₁ ^ κ)) := by
    rw [abs_mul, abs_of_pos (div_pos h₁ h₂)]
    exact mul_le_mul hHeightRatio (hA₂.trans (mul_le_mul_of_nonneg_left hb₂ hC)) (abs_nonneg _) (by norm_num)
  have hD : H₁ * |A₁ / H₁ - A₂ / H₂| ≤ 5 * C * b₁ ^ κ := by
    rw [hFactor]
    calc
      _ ≤ |A₁| + |(H₁ / H₂) * A₂| := abs_sub _ _
      _ ≤ C * b₁ ^ κ + 2 * (C * (2 * b₁ ^ κ)) := add_le_add hA₁ hTwo
      _ = _ := by ring
  have hB : 0 < b₁ ^ κ * d ^ α / 2 :=
    half_pos (mul_pos (Real.rpow_pos_of_pos hb₁ κ) (Real.rpow_pos_of_pos hd α))
  calc
    _ ≤ (5 * C * b₁ ^ κ) / N := div_le_div_of_nonneg_right hD (hB.trans_le hN).le
    _ ≤ (5 * C * b₁ ^ κ) / (b₁ ^ κ * d ^ α / 2) := by
      exact div_le_div_of_nonneg_left (by positivity) hB hN
    _ = _ := by
      field_simp [(Real.rpow_pos_of_pos hb₁ κ).ne', (Real.rpow_pos_of_pos hd α).ne']
      ring

theorem closureDifference_lt_one_threshold {C d α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hd : (10 * C + 1) ^ (1 / α : ℝ) < d) : 10 * C / d ^ α < 1 := by
  have hBase : 0 < 10 * C + 1 := by positivity
  have hd₀ : 0 < d := (Real.rpow_pos_of_pos hBase _).trans hd
  have hd' := Real.rpow_lt_rpow (Real.rpow_nonneg hBase.le _) hd hα
  rw [one_div, Real.rpow_inv_rpow hBase.le hα.ne'] at hd'
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos hd₀ α)).mpr (by linarith only [hd'])

/-- Dividing a lower-jet increment by the pair scale leaves the power of `b * d` bounded
on the short arc. -/
theorem lowerJetDifference_ratio_le {b d α N C c : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hα : α < 1) (hC : 0 ≤ C) (hArc : b * d ≤ 2 * c)
    (hN : b ^ (4 + α) * d ^ α / 2 ≤ N) :
    C * b ^ (5 : ℝ) * d / N ≤ 2 * C * (2 * c) ^ (1 - α) := by
  have hScale : 0 < b ^ (4 + α) * d ^ α / 2 :=
    half_pos (mul_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos hd _))
  have hPow : b ^ (5 : ℝ) = b ^ (4 + α) * b ^ (1 - α) := by
    rw [← Real.rpow_add hb]
    congr 1
    ring
  have hDpow : d = d ^ α * d ^ (1 - α) := by
    rw [← Real.rpow_add hd, show α + (1 - α) = 1 by ring, Real.rpow_one]
  calc
    _ ≤ (C * b ^ (5 : ℝ) * d) / (b ^ (4 + α) * d ^ α / 2) :=
      div_le_div_of_nonneg_left (by positivity) hScale hN
    _ = 2 * C * (b * d) ^ (1 - α) := by
      rw [Real.mul_rpow hb.le hd.le, hPow]
      rw [congrArg (fun x => C * (b ^ (4 + α) * b ^ (1 - α)) * x) hDpow]
      field_simp [(Real.rpow_pos_of_pos hb (4 + α)).ne', (Real.rpow_pos_of_pos hd α).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hb.le hd.le) hArc (sub_nonneg.mpr hα.le)) (by positivity)

/-- The lower material remainder and the second-label fourth jet contribute together at order
five on the short arc. The derivatives are expressed in the physical volume label. -/
theorem lowerMaterialDifference_le_of_deriv {p c p' c' : ℝ → ℝ} {x y H b A B U a₄ : ℝ}
    (hA₄ : |a₄| ≤ U * b ^ (4 : ℕ))
    (hp : ∀ z ∈ uIcc x y, HasDerivAt p (p' z) z)
    (hc : ∀ z ∈ uIcc x y, HasDerivAt c (c' z) z)
    (hp' : ∀ z ∈ uIcc x y, |p' z| ≤ A * b ^ (5 : ℕ) / H ^ (3 : ℕ))
    (hc' : ∀ z ∈ uIcc x y, |c' z| ≤ B * b / H ^ (3 : ℕ)) :
    |(p x - p y) + a₄ * (c x - c y)| ≤
      (A + U * B) * b ^ (5 : ℕ) * (|y - x| / H ^ (3 : ℕ)) := by
  have hArc := convex_uIcc (𝕜 := ℝ) x y
  have hP := hArc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hp z hz).hasDerivWithinAt) (fun z hz => by simpa only [Real.norm_eq_abs] using hp' z hz)
    right_mem_uIcc left_mem_uIcc
  have hC := hArc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hc z hz).hasDerivWithinAt) (fun z hz => by simpa only [Real.norm_eq_abs] using hc' z hz)
    right_mem_uIcc left_mem_uIcc
  simp only [Real.norm_eq_abs, abs_sub_comm x y] at hP hC
  calc
    _ ≤ |p x - p y| + |a₄| * |c x - c y| := by
      simpa only [abs_mul] using abs_add_le (p x - p y) (a₄ * (c x - c y))
    _ ≤ (A * b ^ (5 : ℕ) / H ^ (3 : ℕ)) * |y - x| +
          (U * b ^ (4 : ℕ)) * ((B * b / H ^ (3 : ℕ)) * |y - x|) :=
      add_le_add hP (mul_le_mul hA₄ hC (abs_nonneg _) ((abs_nonneg _).trans hA₄))
    _ = _ := by ring

end DropFormation.Manuscript.AppE.Lemma01PairArcBounds
