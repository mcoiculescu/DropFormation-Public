import DropFormation.Manuscript.AppD.Lemma02FrameLocalization
import DropFormation.Manuscript.AppD.Lemma02PhysicalFrame
import DropFormation.Manuscript.AppD.Lemma02TopVariation

/-!
# Combining the physical closure terms in the same frame

The localization and the remote top direction contribute Hölder increments.
The lower partitions, top variation and screened tail contribute derivative
bounds. All five terms are evaluated in the frame of the first label.
-/

namespace DropFormation.Manuscript.AppD.Lemma02PhysicalEstimate

open Set
open scoped ContDiff
open AppC.Prop01RemoteGraphVelocity (WindowPerturbation windowGraph)
open S06.Prop01ClosureJets (JetBounds)
open S06.Prop01HolderCalculus (HolderBound)
open S02.Prop01Labels (volumeLabel volumeLabelIso)
open AppF.Lemma03 (radiusFrame frame_height)
open Lemma02FrameOperator Lemma02FreezeAssemble Lemma02FrameLocalization
open Lemma02TopVariation Lemma02PhysicalFrame

noncomputable section

/-- The signed pair segment lies in both the closed observation interval
and the open interval carrying the local regularity. -/
theorem pair_segment_in_frame {N τ : ℝ} (hN : 0 < N) (hτ : |τ| ≤ N / 8) :
    uIcc 0 τ ⊆ {x : ℝ | |x| ≤ N / 8} ∧ uIcc 0 τ ⊆ Ioo (-N / 4) (N / 4) := by
  have hSeg (x : ℝ) (hx : x ∈ uIcc 0 τ) : |x| ≤ |τ| := by
    rcases le_total 0 τ with hp | hn
    · rw [uIcc_of_le hp] at hx
      simpa only [abs_of_nonneg hp, abs_of_nonneg hx.1] using hx.2
    · rw [uIcc_of_ge hn] at hx
      simpa only [abs_of_nonpos hn, abs_of_nonpos hx.2] using neg_le_neg hx.1
  refine ⟨fun x hx => (hSeg x hx).trans hτ, ?_⟩
  intro x hx
  have h := (hSeg x hx).trans hτ
  have hlt : |x| < N / 4 := h.trans_lt (by linarith only [hN])
  have hlt' := abs_lt.mp hlt
  exact ⟨by linarith only [hlt'.1], hlt'.2⟩

/-- The interval required for C.6 is admissible once the logarithmic
window has reached its fixed minimum width. -/
theorem localization_interval_admissible {M : ℝ} (hM : 32 ≤ M) :
    20 < M ∧ 0 < (M / 16) / 4 ∧ (M / 16) / 4 ≤ M / 4 - 5 ∧
      Icc (-((M / 16) / 4 + 4)) ((M / 16) / 4 + 4) ⊆ Icc (-M) M := by
  refine ⟨by linarith only [hM], by linarith only [hM], by linarith only [hM], ?_⟩
  intro x hx
  exact ⟨by linarith only [hM, hx.1], by linarith only [hM, hx.2]⟩

/-- The five estimates on the actual frame functions give their common
two-label closure bound. -/
theorem twoPoint_frame_freeze_of_comparisons {α M u p A L τ : ℝ} {K : Set ℝ}
    {h e g loc : ℝ → ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (G : WindowPerturbation α M → LineHolderProfile 1 α)
    (P : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α)
    (w vFull vNear vFar : WindowPerturbation α M) (a₄ : LineHolderProfile 2 α)
    (hK : IsOpen K) (hPair : uIcc 0 τ ⊆ K) (hu : u ∈ Icc (0 : ℝ) 1) (hp : 1 ≤ p)
    (hA : 0 ≤ A)
    (hRadius : EqOn (windowGraph 1 w) h K) (hHeight : ∀ x ∈ K, h x ≠ 0)
    (hh : JetBounds K 4 α L h)
    (he : ∀ x ∈ K, ContDiffAt ℝ 4 e x) (hg : ∀ x ∈ K, ContDiffAt ℝ 4 g x)
    (hLocalEq : EqOn (fun x => e x - g x) loc K)
    (hLocal : JetBounds K 4 α (u ^ (7 : ℕ)) loc)
    (hSplit : vFull = vNear + vFar)
    (hLower : ∀ x ∈ K,
      let low := fun z => frameOperator h g z - h z ^ (3 : ℕ) * (fderiv ℝ G w vFull).onReal z
      HasDerivAt low (deriv low x) x ∧ |deriv low x| ≤ A * p * u ^ (5 : ℕ))
    (hFar : HolderBound K α (A * u ^ (8 : ℕ)) (A * u ^ (8 : ℕ)) (fderiv ℝ G w vFar).onReal)
    (hVar : ‖topVariation hα₀ hα₁ G P w vNear‖ ≤ A * p * u ^ (5 : ℕ))
    (hTail : ∀ x ∈ uIcc 0 τ,
      let tail := (P (a₄ - (cubeDirection hα₀ hα₁ w vNear).val)).onReal
      |deriv tail x| ≤ A * u ^ (8 : ℕ)) :
    let B := 1 + 96 * L ^ (3 : ℕ) + (1 + 4 * L ^ (3 : ℕ)) * A
    |(frameOperator h e 0 - frameOperator h e τ) - ((P a₄).onReal 0 - (P a₄).onReal τ)| ≤
      (3 * B) * (p * u ^ (5 : ℕ) * |τ| + u ^ (7 : ℕ) * |τ| ^ α) := by
  intro B
  have hu₀ : 0 ≤ u := hu.1
  let locB := frameOperator h loc
  let low := fun z => frameOperator h g z - h z ^ (3 : ℕ) * (fderiv ℝ G w vFull).onReal z
  let far := fun z => h z ^ (3 : ℕ) * (fderiv ℝ G w vFar).onReal z
  let variation := (topVariation hα₀ hα₁ G P w vNear).onReal
  let tail := (P (a₄ - (cubeDirection hα₀ hα₁ w vNear).val)).onReal
  have hL := hh.nonneg
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hA' : A ≤ B := by
    have h := mul_nonneg (show 0 ≤ 4 * L ^ (3 : ℕ) by positivity) hA
    dsimp only [B]
    nlinarith only [pow_nonneg hL 3, h]
  have hLocC : 96 * L ^ (3 : ℕ) ≤ B := by
    have h := mul_nonneg (show 0 ≤ 1 + 4 * L ^ (3 : ℕ) by positivity) hA
    dsimp only [B]
    linarith only [h]
  have hFarC : (4 * L ^ (3 : ℕ)) * A ≤ B := by
    dsimp only [B]
    nlinarith only [hA, pow_nonneg hL 3]
  have hLBound : |locB 0 - locB τ| ≤ B * u ^ (7 : ℕ) * |τ| ^ α := by
    have h := frameOperator_localization_increment hh hLocal (hPair right_mem_uIcc)
      (hPair left_mem_uIcc) hHeight
    simp only [zero_sub, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLocC (by positivity))
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hFBound : |far 0 - far τ| ≤ B * u ^ (8 : ℕ) * |τ| ^ α := by
    have hBase : HolderBound K α L L h := by
      simpa only [iteratedDeriv_zero] using (show HolderBound K α L L (iteratedDeriv 0 h) from
        ⟨hL, hL, hh.pointwise _ (by decide), hh.increment _ (by decide)⟩)
    have hMul := (((hBase.mul hBase).mul hBase).mul hFar).abs_sub_le τ (hPair right_mem_uIcc)
      0 (hPair left_mem_uIcc)
    have heq (z : ℝ) : h z * h z * h z = h z ^ (3 : ℕ) := by ring
    have hn : (L * L * L) * (A * u ^ (8 : ℕ)) +
        (A * u ^ (8 : ℕ)) * (L * L * L + L * (L * L + L * L)) =
        ((4 * L ^ (3 : ℕ)) * A) * u ^ (8 : ℕ) := by ring
    rw [heq, heq, hn, zero_sub, abs_neg] at hMul
    exact hMul.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFarC (by positivity))
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hId (x : ℝ) (hx : x ∈ uIcc 0 τ) : frameOperator h e x - (P a₄).onReal x =
      locB x + low x + far x + variation x - tail x := by
    have hx' := hPair hx
    have hL := frameOperator_sub_eq_of_eqOn hK hx' (hh.smooth x hx') (hHeight x hx')
      (he x hx') (hg x hx') hLocalEq
    have hD : h x ^ (3 : ℕ) * (fderiv ℝ G w vFull).onReal x =
        h x ^ (3 : ℕ) * (fderiv ℝ G w vNear).onReal x + far x := by
      simp only [hSplit, map_add, LineHolderProfile.add_onReal, Pi.add_apply, mul_add, far]
    have hP : (P a₄).onReal x = (P (cubeDirection hα₀ hα₁ w vNear).val).onReal x + tail x := by
      have hDecompose : (cubeDirection hα₀ hα₁ w vNear).val +
          (a₄ - (cubeDirection hα₀ hα₁ w vNear).val) = a₄ := by abel
      calc
        _ = (P ((cubeDirection hα₀ hα₁ w vNear).val +
            (a₄ - (cubeDirection hα₀ hα₁ w vNear).val))).onReal x := by rw [hDecompose]
        _ = _ := by simp only [map_add, LineHolderProfile.add_onReal, Pi.add_apply, tail]
    have hV : variation x = h x ^ (3 : ℕ) * (fderiv ℝ G w vNear).onReal x -
        (P (cubeDirection hα₀ hα₁ w vNear).val).onReal x := by
      dsimp only [variation]
      rw [topVariation_onReal, hRadius hx']
    dsimp only [locB, low]
    rw [← hL, hD, hV, hP]
    ring
  refine twoPointFreezeBound hu hp hB hId hLBound hFBound
    (fun x hx => (hLower x (hPair hx)).1)
    (fun x _ => (hasDerivAt_of_topVariation_norm _ hVar x).1)
    (fun x _ => ((P (a₄ - (cubeDirection hα₀ hα₁ w vNear).val)).contDiff.differentiable
      (by norm_num) x).hasDerivAt) ?_ ?_ ?_
  · intro x hx
    exact ((hLower x (hPair hx)).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (by linarith only [hp])) (by positivity))
  · intro x _
    exact ((hasDerivAt_of_topVariation_norm _ hVar x).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (by linarith only [hp])) (by positivity))
  · intro x hx
    exact (hTail x hx).trans (mul_le_mul_of_nonneg_right hA' (by positivity))

/-- Both labels and their heights are pulled back by the same affine
Eulerian frame, using the actual volume-label isomorphism. -/
theorem physical_volumeLabel_pair {h Q : ℝ → ℝ → ℝ} {L z₀ t₀ t s₁ s₂ : ℝ}
    (hL : 0 < L) (hh : Continuous (fun z => h z t)) (hPositive : ∀ z, 0 < h z t)
    (hPeriod : Function.Periodic (fun z => h z t) L) :
    let label := volumeLabelIso (Q := Q) (z₀ := z₀) (t₀ := t₀) hL hh hPositive hPeriod
    let Z := label.symm s₁
    let H₁ := h Z t
    let b := radiusFrame (fun z => h z t) Z H₁
    let s := fun x => label (Z + H₁ * x)
    let τ := (label.symm s₂ - Z) / H₁
    0 < H₁ ∧ s 0 = s₁ ∧ s τ = s₂ ∧
      (∀ x, h (label.symm (s x)) t = H₁ * b x) ∧
      (∀ x, HasDerivAt s (H₁ ^ (3 : ℕ) * b x ^ (2 : ℕ)) x) := by
  intro label Z H₁ b s τ
  have hH₁ : 0 < H₁ := hPositive Z
  have hAtPair : Z + H₁ * τ = label.symm s₂ := calc
    _ = Z + (label.symm s₂ - Z) := by
      dsimp only [τ]
      rw [← mul_div_assoc, mul_comm H₁, mul_div_cancel_right₀ _ hH₁.ne']
    _ = _ := by abel
  refine ⟨hH₁, ?_, ?_, ?_, ?_⟩
  · simp only [s, mul_zero, add_zero, Z, OrderIso.apply_symm_apply]
  · simp only [s, hAtPair, OrderIso.apply_symm_apply]
  · intro x
    simpa only [s, OrderIso.symm_apply_apply] using (frame_height (h := fun z => h z t) hH₁ x)
  · intro x
    change HasDerivAt (fun y => volumeLabel h Q z₀ t₀ (Z + H₁ * y) t)
      (H₁ ^ (3 : ℕ) * b x ^ (2 : ℕ)) x
    exact hasDerivAt_frameVolumeLabel hh hH₁.ne' x

/-- The common first-label frame bound is exactly the volume-label
increment in the statement of D.2. -/
theorem twoPoint_volumeLabelBound_of_frame {h H e s F : ℝ → ℝ} {H₁ τ R : ℝ}
    (hH : ContDiff ℝ ∞ H) (he : ContDiff ℝ ∞ e) (h₁ : H₁ ≠ 0)
    (hHeight : ∀ x, H (s x) = H₁ * h x)
    (hLabel : ∀ x, HasDerivAt s (H₁ ^ (3 : ℕ) * h x ^ (2 : ℕ)) x)
    (hBound : |(frameOperator h (e ∘ s) 0 - frameOperator h (e ∘ s) τ) - (F 0 - F τ)| ≤ R) :
    |H₁ * ((((labelDerivative H)^[4]) e) (s 0) / H (s 0) -
        (((labelDerivative H)^[4]) e) (s τ) / H (s τ)) - (F 0 - F τ)| ≤ R := by
  have hEq (x : ℝ) : frameOperator h (e ∘ s) x =
      H₁ * ((((labelDerivative H)^[4]) e) (s x) / H (s x)) := by
    rw [frameOperator_eq_physicalSectionError hH he h₁ hHeight hLabel, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hEq, hEq, ← mul_sub] at hBound
  exact hBound

theorem twoPoint_volumeLabelBound_of_frame_four {h H e s F : ℝ → ℝ} {H₁ τ R : ℝ}
    (hH : ContDiff ℝ 4 H) (he : ContDiff ℝ 4 e) (h₁ : H₁ ≠ 0)
    (hHeight : ∀ x, H (s x) = H₁ * h x)
    (hLabel : ∀ x, HasDerivAt s (H₁ ^ (3 : ℕ) * h x ^ (2 : ℕ)) x)
    (hBound : |(frameOperator h (e ∘ s) 0 - frameOperator h (e ∘ s) τ) - (F 0 - F τ)| ≤ R) :
    |H₁ * ((((labelDerivative H)^[4]) e) (s 0) / H (s 0) -
        (((labelDerivative H)^[4]) e) (s τ) / H (s τ)) - (F 0 - F τ)| ≤ R := by
  have hEq (x : ℝ) : frameOperator h (e ∘ s) x =
      H₁ * ((((labelDerivative H)^[4]) e) (s x) / H (s x)) := by
    rw [frameOperator_eq_physicalSectionError_four hH he h₁ hHeight hLabel,
      div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hEq, hEq, ← mul_sub] at hBound
  exact hBound

end

end DropFormation.Manuscript.AppD.Lemma02PhysicalEstimate
