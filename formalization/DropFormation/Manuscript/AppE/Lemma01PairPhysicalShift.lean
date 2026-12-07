import DropFormation.Manuscript.AppE.Lemma01PairPhysicalCoordinate
import DropFormation.Manuscript.AppE.Lemma01PairFrameLimit

/-!
# The second label in the first Eulerian frame

The inverse volume-label derivative bounds the signed frame coordinate of
the second label. The area integral identifies its exact location.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairPhysicalShift

open Filter Set
open scoped Topology
open Lemma01PairCoordinate Lemma01PairPhysicalCoordinate
open AppF.Lemma03 S02.Prop01Labels

noncomputable section

/-- The signed second coordinate has the exact separation in volume
labels when evaluated by the first frame's area map. -/
theorem frameLabel_at_second_inverseLabel {h Q : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}
    {z₀ t₀ t H Hstar s₁ y d : ℝ} (hH : H ≠ 0) (hStar : Hstar ≠ 0)
    (hh : Continuous (fun z => h z t))
    (hInverse : ∀ s, volumeLabel h Q z₀ t₀ (Z s) t = s) :
    let s := s₁ + Hstar ^ (3 : ℕ) * y
    let τ := (Z (s + Hstar ^ (3 : ℕ) * d) - Z s) / H
    frameLabel y ((H / Hstar) ^ (3 : ℕ)) (radiusFrame (fun z => h z t) (Z s) H) τ = y + d := by
  intro s τ
  have hAnchor : (volumeLabel h Q z₀ t₀ (Z s) t - s₁) / Hstar ^ (3 : ℕ) = y := by
    rw [hInverse]
    change (s₁ + Hstar ^ (3 : ℕ) * y - s₁) / Hstar ^ (3 : ℕ) = y
    field_simp [hStar]; ring
  have hEnd : Z s + H * τ = Z (s + Hstar ^ (3 : ℕ) * d) := by
    dsimp only [τ]
    field_simp [hH]; ring
  have hFrame := frameLabel_eq_rescaled_volumeLabel (h := h) (Q := Q)
    (z₀ := z₀) (t₀ := t₀) (t := t) (Z := Z s) (Hstar := Hstar) (s₁ := s₁) (w := τ) hH hh
  dsimp only at hFrame
  rw [hAnchor, hEnd, hInverse] at hFrame
  rw [hFrame]
  change (s₁ + Hstar ^ (3 : ℕ) * y + Hstar ^ (3 : ℕ) * d - s₁) / Hstar ^ (3 : ℕ) = y + d
  field_simp [hStar]; ring

/-- A lower height on the connecting label arc bounds the displacement in
the first Eulerian frame. -/
theorem abs_secondFrameCoordinate_le {H Z : ℝ → ℝ} {c Hstar s d : ℝ}
    (hc : 0 < c) (hStar : 0 < Hstar)
    (hPos : ∀ v ∈ uIcc s (s + Hstar ^ (3 : ℕ) * d), c * Hstar ≤ H v)
    (hZ : ∀ v ∈ uIcc s (s + Hstar ^ (3 : ℕ) * d), HasDerivAt Z (H v ^ (2 : ℕ))⁻¹ v) :
    |(Z (s + Hstar ^ (3 : ℕ) * d) - Z s) / H s| ≤ |d| / c ^ (3 : ℕ) := by
  let b := s + Hstar ^ (3 : ℕ) * d
  have hC : 0 < c * Hstar := mul_pos hc hStar
  have hHs : 0 < H s := hC.trans_le (hPos s left_mem_uIcc)
  have hInv (v : ℝ) (hv : v ∈ uIcc s b) : ‖(H v ^ (2 : ℕ))⁻¹‖ ≤ ((c * Hstar) ^ (2 : ℕ))⁻¹ := by
    have hvPos : 0 < H v := hC.trans_le (hPos v hv)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hvPos _))]
    exact inv_anti₀ (pow_pos hC _) (pow_le_pow_left₀ hC.le (hPos v hv) _)
  have hDiff := (convex_uIcc (𝕜 := ℝ) s b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (hZ v hv).hasDerivWithinAt) hInv left_mem_uIcc right_mem_uIcc
  have hLen : |b - s| = Hstar ^ (3 : ℕ) * |d| := by
    dsimp only [b]
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos hStar _)]
  have hBound : |Z b - Z s| ≤ ((c * Hstar) ^ (2 : ℕ))⁻¹ * (Hstar ^ (3 : ℕ) * |d|) := by
    dsimp only [b] at hLen ⊢
    simpa only [Real.norm_eq_abs, hLen] using hDiff
  change |(Z b - Z s) / H s| ≤ _
  rw [abs_div, abs_of_pos hHs]
  calc
    _ ≤ (((c * Hstar) ^ (2 : ℕ))⁻¹ * (Hstar ^ (3 : ℕ) * |d|)) / H s :=
      div_le_div_of_nonneg_right hBound hHs.le
    _ ≤ (((c * Hstar) ^ (2 : ℕ))⁻¹ * (Hstar ^ (3 : ℕ) * |d|)) / (c * Hstar) :=
      div_le_div_of_nonneg_left (by positivity) hC (hPos s left_mem_uIcc)
    _ = _ := by field_simp [hc.ne', hStar.ne']

/-- The estimate on the individual area integrals is uniform with respect
to a bounded displacement in the area coordinate. -/
theorem tendstoUniformlyOn_frameRectangle {X : Type*} {S : Set X}
    {x r : X → ℝ} {ρ : ℕ → X → ℝ} {h : ℕ → X → ℝ → ℝ} {B : ℕ → ℝ} {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hh : ∀ n z, z ∈ S → Continuous (h n z))
    (hBound : ∀ᶠ n in atTop, ∀ z ∈ S, |ρ n z| ≤ M)
    (hNear : ∀ᶠ n in atTop, ∀ z ∈ S, ∀ v ∈ Icc (-R) R, |h n z v ^ (2 : ℕ) - 1| ≤ B n)
    (hB : Tendsto B atTop (𝓝 0)) (hρ : TendstoUniformlyOn ρ r atTop S) :
    TendstoUniformlyOn (fun n (p : X × ℝ) => frameLabel (x p.1) (ρ n p.1) (h n p.1) p.2)
      (fun p => x p.1 + r p.1 * p.2) atTop (S ×ˢ Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let η := ε / (2 * (M + 1) * (R + 1))
  have hDen : 0 < 2 * (M + 1) * (R + 1) := by positivity
  have hη : 0 < η := div_pos hε hDen
  filter_upwards [hBound, hNear, (Metric.tendsto_nhds.mp hB) η hη,
    (Metric.tendstoUniformlyOn_iff.mp hρ) η hη] with n hb hn hBn hρn p hp
  have hD : |ρ n p.1 - r p.1| < η := by
    simpa only [Real.dist_eq, abs_sub_comm] using hρn p.1 hp.1
  have hSmall : B n < η := (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hBn)
  have hB₀ : 0 ≤ B n := (abs_nonneg _).trans (hn _ hp.1 0 ⟨neg_nonpos.mpr hR, hR⟩)
  have hArc : uIcc 0 p.2 ⊆ Icc (-R) R := uIcc_subset_Icc ⟨neg_nonpos.mpr hR, hR⟩ hp.2
  rw [dist_comm, Real.dist_eq]
  calc
    _ ≤ (|ρ n p.1| * B n + |ρ n p.1 - r p.1|) * |p.2| :=
      frameLabel_sub_linear_le (hh n p.1 hp.1) (fun v hv => hn p.1 hp.1 v (hArc hv))
    _ ≤ (M * η + η) * |p.2| := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul (hb p.1 hp.1) hSmall.le hB₀ hM) hD.le) (abs_nonneg _)
    _ ≤ (M * η + η) * (R + 1) :=
      mul_le_mul_of_nonneg_left ((abs_le.mpr hp.2).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    _ = ε / 2 := by
      dsimp only [η]
      field_simp [show M + 1 ≠ 0 by positivity, show R + 1 ≠ 0 by positivity]
    _ < ε := by linarith

end

end DropFormation.Manuscript.AppE.Lemma01PairPhysicalShift
