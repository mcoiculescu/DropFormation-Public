import DropFormation.Manuscript.AppF.Lemma05MixedTime
import DropFormation.Manuscript.S08.BootstrapCoreTaylor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The central-neck material equations in the derivative step of Proposition 8.1.
Differentiate the normalized height equation at a fixed volume label, then
convert label derivatives to the moving length scale. Differentiating the
power of that scale gives the term `-j * a` in the coefficient of `X_j`.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.BootstrapCoreMaterial

open Set
open AppF (JointSpatialJets)
open AppF.Lemma05MixedTime (hasDerivWithinAt_iteratedDeriv_of_timeDerivative)
open BootstrapCoreTaylor

/-- The moving coordinate of a fixed volume label. -/
def coordinate (center length : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (s - center t) / length t

/-- A fixed-label field written in the moving curvature scale. -/
def coreProfile (center length : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  Y t (center t + length t * x)

/-- A spatial derivative of the scaled field along one fixed volume label. -/
def materialJet (j : ℕ) (center length : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  iteratedDeriv j (coreProfile center length Y t) (coordinate center length s t)

private theorem center_add_length_mul_coordinate {center length : ℝ → ℝ} {s t : ℝ}
    (hl : length t ≠ 0) : center t + length t * coordinate center length s t = s := by
  unfold coordinate
  rw [mul_comm (length t), div_mul_cancel₀ _ hl]
  ring

/-- Evaluation of the scaled field on a material curve recovers its fixed-label value. -/
theorem coreProfile_coordinate {center length : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {s t : ℝ}
    (hl : length t ≠ 0) : coreProfile center length Y t (coordinate center length s t) = Y t s := by
  rw [coreProfile, center_add_length_mul_coordinate hl]

/-- The location law follows from the length and centre modulation laws. -/
theorem hasDerivWithinAt_coordinate {times : Set ℝ} {center length a M₀ : ℝ → ℝ} {s t : ℝ}
    (hl₀ : length t ≠ 0)
    (hc : HasDerivWithinAt center (-(length t * M₀ t)) times t)
    (hl : HasDerivWithinAt length (-(a t) * length t) times t) :
    HasDerivWithinAt (coordinate center length s)
      (a t * coordinate center length s t + M₀ t) times t := by
  refine ((hc.const_sub s).fun_div hl hl₀).congr_deriv ?_
  unfold coordinate
  field_simp [hl₀]
  ring

/-- Rewrite the normalized particle law using the full tension ratio `T/m`
and the forcing `e = E/H`. -/
theorem hasDerivWithinAt_fixedLabel_of_normalizedLaw {times : Set ℝ} {H m : ℝ → ℝ}
    {t T E E₀ : ℝ} (hH₀ : H t ≠ 0) (hm₀ : m t ≠ 0)
    (h : HasDerivWithinAt (fun r => H r / m r)
      (u ((T - E₀) / m t) (H t / m t) + (E - E₀) / (m t * (H t / m t))) times t) :
    HasDerivWithinAt (fun r => H r / m r)
      (u (T / m t) (H t / m t) - E₀ / m t * (H t / m t) + E / H t) times t := by
  refine h.congr_deriv ?_
  unfold u
  field_simp [hH₀, hm₀]
  ring

theorem contDiff_coreProfile {j : ℕ} {center length : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {t : ℝ}
    (hY : ContDiff ℝ j (Y t)) : ContDiff ℝ j (coreProfile center length Y t) :=
  hY.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

private theorem iteratedDeriv_coreProfile {j : ℕ} {center length : ℝ → ℝ}
    {Y : ℝ → ℝ → ℝ} {t x : ℝ} (hY : ContDiff ℝ j (Y t)) :
    iteratedDeriv j (coreProfile center length Y t) x =
      length t ^ j * iteratedDeriv j (Y t) (center t + length t * x) := by
  have hTranslate : ContDiff ℝ j (fun y : ℝ => Y t (center t + y)) :=
    hY.comp (contDiff_const.add contDiff_id)
  have h := congrFun (iteratedDeriv_comp_const_mul hTranslate (length t)) x
  change iteratedDeriv j (fun z : ℝ => Y t (center t + length t * z)) x = _
  simpa only [iteratedDeriv_comp_const_add] using h

/-- A derivative in the moving coordinate equals the fixed-label derivative
times the corresponding power of the length scale. -/
theorem materialJet_eq_scaled {j : ℕ} {center length : ℝ → ℝ} {Y : ℝ → ℝ → ℝ}
    {s t : ℝ} (hl : length t ≠ 0) (hY : ContDiff ℝ j (Y t)) :
    materialJet j center length Y s t = length t ^ j * iteratedDeriv j (Y t) s := by
  rw [materialJet, iteratedDeriv_coreProfile hY, center_add_length_mul_coordinate hl]

/-- Joint continuity of the fixed-label jets gives continuity along the
moving characteristic, including at the time endpoints. -/
theorem continuousOn_materialJet {times : Set ℝ} {n j : ℕ} {center length : ℝ → ℝ}
    {Y : ℝ → ℝ → ℝ} (hj : j ≤ n) (s : ℝ)
    (hY : JointSpatialJets n (fun (t : times) => Y t)) (hl : ContinuousOn length times)
    (hl₀ : ∀ t ∈ times, length t ≠ 0) :
    ContinuousOn (materialJet j center length Y s) times := by
  have hFixed : ContinuousOn (fun t => iteratedDeriv j (Y t) s) times :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((hY.joint j hj).comp (continuous_id.prodMk continuous_const))
  exact ((hl.pow j).mul hFixed).congr fun t ht =>
    materialJet_eq_scaled (hl₀ t ht) ((hY.of_le hj).slices ⟨t, ht⟩)

private def fixedLabelRhs (q e₀ : ℝ → ℝ) (Y g : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  u (q t) (Y t s) - e₀ t * Y t s + g t s

private theorem jointSpatialJets_fixedLabelRhs {times : Set ℝ} {q e₀ : ℝ → ℝ}
    {Y g : ℝ → ℝ → ℝ} (hY : JointSpatialJets 4 (fun (t : times) => Y t))
    (hg : JointSpatialJets 4 (fun (t : times) => g t))
    (hY₀ : ∀ t ∈ times, ∀ s, 0 < Y t s)
    (hq : ContinuousOn q times) (he₀ : ContinuousOn e₀ times) :
    JointSpatialJets 4 (fun (t : times) => fixedLabelRhs q e₀ Y g t) := by
  have hqC : Continuous (fun t : times => q t) :=
    continuousOn_iff_continuous_domRestrict.mp hq
  have he₀C : Continuous (fun t : times => e₀ t) :=
    continuousOn_iff_continuous_domRestrict.mp he₀
  have hQ : JointSpatialJets 4 (fun (t : times) (_ : ℝ) => q t) :=
    .constant_in_space hqC
  have hQm : JointSpatialJets 4 (fun (t : times) (_ : ℝ) => q t - 1) :=
    .constant_in_space (hqC.sub continuous_const)
  have hOne : JointSpatialJets 4 (fun (_ : times) (_ : ℝ) => (1 : ℝ)) :=
    .constant_in_space continuous_const
  have hE : JointSpatialJets 4 (fun (t : times) (_ : ℝ) => e₀ t) :=
    .constant_in_space he₀C
  have hInv := hY.inv (fun t s => (hY₀ t t.property s).ne')
  change JointSpatialJets 4 (fun (t : times) s =>
    (q t - 1) * Y t s + 1 - q t / Y t s - e₀ t * Y t s + g t s)
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using
    (((((hQm.mul hY).add hOne).add (hQ.mul hInv).neg).add (hE.mul hY).neg).add hg)

private theorem materialJet_fixedLabelRhs {j : ℕ} {center length q e₀ : ℝ → ℝ}
    {Y g : ℝ → ℝ → ℝ} {s t : ℝ} (hY : ContDiff ℝ j (Y t))
    (hg : ContDiff ℝ j (g t)) (hY₀ : ∀ x, 0 < Y t x) :
    materialJet j center length (fixedLabelRhs q e₀ Y g) s t =
      iteratedDeriv j (fun x => u (q t) (coreProfile center length Y t x))
        (coordinate center length s t) -
      e₀ t * materialJet j center length Y s t + materialJet j center length g s t := by
  have hX : ContDiff ℝ j (coreProfile center length Y t) := contDiff_coreProfile hY
  have hgX : ContDiff ℝ j (coreProfile center length g t) := contDiff_coreProfile hg
  have hU : ContDiff ℝ j (fun x => u (q t) (coreProfile center length Y t x)) := by
    unfold u
    exact ((contDiff_const.mul hX).add contDiff_const).sub
      (contDiff_const.div hX (fun x => (hY₀ (center t + length t * x)).ne'))
  have hE : ContDiff ℝ j (fun x => e₀ t * coreProfile center length Y t x) :=
    contDiff_const.mul hX
  change iteratedDeriv j (fun x => u (q t) (coreProfile center length Y t x) -
      e₀ t * coreProfile center length Y t x + coreProfile center length g t x)
    (coordinate center length s t) = _
  rw [iteratedDeriv_fun_add (hU.sub hE).contDiffAt hgX.contDiffAt,
    iteratedDeriv_fun_sub hU.contDiffAt hE.contDiffAt, iteratedDeriv_const_mul_field]
  rfl

private theorem hasDerivWithinAt_length_power {times : Set ℝ} {length a : ℝ → ℝ}
    {t : ℝ} (j : ℕ) (hl : HasDerivWithinAt length (-(a t) * length t) times t) :
    HasDerivWithinAt (fun r => length r ^ j) (-(j : ℝ) * a t * length t ^ j) times t := by
  refine (hl.fun_pow j).congr_deriv ?_
  cases j with
  | zero => norm_num
  | succ j =>
    simp only [Nat.cast_succ, Nat.succ_sub_one, pow_succ]
    ring

/-- Commuting time differentiation with the fixed-label spatial jet and
differentiating the scale power gives the material equation. -/
theorem hasDerivWithinAt_materialJet {times : Set ℝ} (hTimes : OrdConnected times)
    {center length a q e₀ : ℝ → ℝ} {Y g : ℝ → ℝ → ℝ} {j : ℕ} (hj : j ≤ 4)
    (hY : JointSpatialJets 4 (fun (r : times) => Y r))
    (hg : JointSpatialJets 4 (fun (r : times) => g r))
    (hY₀ : ∀ r ∈ times, ∀ y, 0 < Y r y) (hl₀ : ∀ r ∈ times, length r ≠ 0)
    (hq : ContinuousOn q times) (he₀ : ContinuousOn e₀ times)
    (hTime : ∀ r ∈ times, ∀ y, HasDerivWithinAt (fun v => Y v y)
      (u (q r) (Y r y) - e₀ r * Y r y + g r y) times r)
    {t : ℝ} (ht : t ∈ times) (s : ℝ)
    (hl : HasDerivWithinAt length (-(a t) * length t) times t) :
    HasDerivWithinAt (materialJet j center length Y s)
      (iteratedDeriv j (fun x => u (q t) (coreProfile center length Y t x))
          (coordinate center length s t) -
        (e₀ t + (j : ℝ) * a t) * materialJet j center length Y s t +
        materialJet j center length g s t) times t := by
  have hRhs := jointSpatialJets_fixedLabelRhs hY hg hY₀ hq he₀
  have hMixed := hasDerivWithinAt_iteratedDeriv_of_timeDerivative hTimes
    (hY.of_le hj) (hRhs.of_le hj) hTime ⟨t, ht⟩ s
  have hPow := hasDerivWithinAt_length_power j hl
  have hScaled (r : ℝ) (hr : r ∈ times) : materialJet j center length Y s r =
      length r ^ j * iteratedDeriv j (Y r) s :=
    materialJet_eq_scaled (hl₀ r hr) ((hY.of_le hj).slices ⟨r, hr⟩)
  have hRhsScaled : materialJet j center length (fixedLabelRhs q e₀ Y g) s t =
      length t ^ j * iteratedDeriv j (fixedLabelRhs q e₀ Y g t) s :=
    materialJet_eq_scaled (hl₀ t ht) ((hRhs.of_le hj).slices ⟨t, ht⟩)
  refine ((hPow.fun_mul hMixed).congr_of_mem hScaled ht).congr_deriv ?_
  change (-(j : ℝ) * a t * length t ^ j) * iteratedDeriv j (Y t) s +
    length t ^ j * iteratedDeriv j (fixedLabelRhs q e₀ Y g t) s = _
  rw [mul_assoc (-(j : ℝ) * a t) (length t ^ j), ← hScaled t ht, ← hRhsScaled,
    materialJet_fixedLabelRhs ((hY.of_le hj).slices ⟨t, ht⟩)
      ((hg.of_le hj).slices ⟨t, ht⟩) (hY₀ t ht)]
  ring

/-- The third and fourth material equations with the chain-rule sources
expanded as the polynomials of the manuscript. -/
theorem hasDerivWithinAt_materialJet_three_and_four {times : Set ℝ} (hTimes : OrdConnected times)
    {center length a q e₀ : ℝ → ℝ} {Y g : ℝ → ℝ → ℝ}
    (hY : JointSpatialJets 4 (fun (r : times) => Y r))
    (hg : JointSpatialJets 4 (fun (r : times) => g r))
    (hY₀ : ∀ r ∈ times, ∀ y, 0 < Y r y) (hl₀ : ∀ r ∈ times, length r ≠ 0)
    (hq : ContinuousOn q times) (he₀ : ContinuousOn e₀ times)
    (hTime : ∀ r ∈ times, ∀ y, HasDerivWithinAt (fun v => Y v y)
      (u (q r) (Y r y) - e₀ r * Y r y + g r y) times r)
    {t : ℝ} (ht : t ∈ times) (s : ℝ)
    (hl : HasDerivWithinAt length (-(a t) * length t) times t) :
    HasDerivWithinAt (materialJet 3 center length Y s)
      ((u1 (q t) (Y t s) - e₀ t - 3 * a t) * materialJet 3 center length Y s t +
        sourceThree (q t) (Y t s) (materialJet 1 center length Y s t)
          (materialJet 2 center length Y s t) + materialJet 3 center length g s t) times t ∧
    HasDerivWithinAt (materialJet 4 center length Y s)
      ((u1 (q t) (Y t s) - e₀ t - 4 * a t) * materialJet 4 center length Y s t +
        sourceFour (q t) (Y t s) (materialJet 1 center length Y s t)
          (materialJet 2 center length Y s t) (materialJet 3 center length Y s t) +
        materialJet 4 center length g s t) times t := by
  have hX : ContDiff ℝ 4 (coreProfile center length Y t) :=
    contDiff_coreProfile (hY.slices ⟨t, ht⟩)
  have hValue : coreProfile center length Y t (coordinate center length s t) = Y t s :=
    coreProfile_coordinate (hl₀ t ht)
  have hPos : 0 < coreProfile center length Y t (coordinate center length s t) := by
    rw [hValue]
    exact hY₀ t ht s
  have h3 := hasDerivWithinAt_materialJet hTimes (center := center) (j := 3) (by norm_num) hY hg
    hY₀ hl₀ hq he₀ hTime ht s hl
  have h4 := hasDerivWithinAt_materialJet hTimes (center := center) (j := 4) (by norm_num) hY hg
    hY₀ hl₀ hq he₀ hTime ht s hl
  constructor
  · refine h3.congr_deriv ?_
    have hChain := iteratedDeriv_u_comp_three (q t) hX.contDiffAt hPos
    change iteratedDeriv 3 (fun x => u (q t) (coreProfile center length Y t x))
      (coordinate center length s t) = _ at hChain
    rw [hChain, hValue]
    simp only [materialJet]
    ring
  · refine h4.congr_deriv ?_
    have hChain := iteratedDeriv_u_comp_four (q t) hX.contDiffAt hPos
    change iteratedDeriv 4 (fun x => u (q t) (coreProfile center length Y t x))
      (coordinate center length s t) = _ at hChain
    rw [hChain, hValue]
    simp only [materialJet]
    ring

end DropFormation.Manuscript.S08.BootstrapCoreMaterial
