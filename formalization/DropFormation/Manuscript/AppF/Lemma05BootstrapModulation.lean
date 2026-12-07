import DropFormation.Manuscript.AppF.Lemma05BootstrapNeck
import DropFormation.Manuscript.AppF.Lemma05BootstrapMinimum
import DropFormation.Manuscript.AppF.Lemma05ModulationTime
import DropFormation.Manuscript.AppF.Prop01ParametricJets
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# The physical modulation coefficients in the signed chart

Evaluate the actual fixed-label error at the raw inverse label and
divide by the minimum. The first two derivatives of this input at zero
are determined by the error and inverse spatial jets.
-/

namespace DropFormation.Manuscript.AppF.Lemma05BootstrapModulation

open Filter Set
open scoped ContDiff Topology
open DropFormation.Manuscript.S04.Prop02ForcingCoordinates (signedForcing)
open DropFormation.Manuscript.AppF.Lemma05ModulationTime (continuous_modulationJets)
open DropFormation.Manuscript.AppF.Lemma05BootstrapMinimum (curvatureLength)
open DropFormation.Manuscript.AppF.Lemma05BootstrapNeck
open DropFormation.Manuscript.AppF.Lemma06ChartLimit
  (signedChart_at_minimum hasDerivAt_signedChart_normalized_at_minimum)
open DropFormation.Manuscript.S08.BootstrapContinuationChart (chartGraph)

/-- The fixed-label error in minimum-height units as a function of signed
coordinate. `Z` here returns the raw physical volume label. -/
noncomputable def forcingInput {A : Type*} (E : A → ℝ → ℝ) (m : A → ℝ)
    (Z : A → ℝ → ℝ) (t : A) (y : ℝ) : ℝ := E t (Z t y) / m t

/-- The zeroth Taylor coefficient of the signed forcing times `𝒮'`. -/
noncomputable def modulationZero {A : Type*} (δ : ℝ) (hδ : 2 < δ)
    (E : A → ℝ → ℝ) (m : A → ℝ) (Z S : A → ℝ → ℝ) (t : A) : ℝ :=
  signedForcing δ hδ (forcingInput E m Z t) 0 * deriv (S t) 0

/-- The first Taylor coefficient of the same product in the signed
coordinate, with the normalized inverse slope equal to one at zero. -/
noncomputable def modulationOne {A : Type*} (δ : ℝ) (hδ : 2 < δ)
    (E : A → ℝ → ℝ) (m : A → ℝ) (Z S : A → ℝ → ℝ) (t : A) : ℝ :=
  deriv (fun y => signedForcing δ hδ (forcingInput E m Z t) y * deriv (S t) y) 0

private theorem iteratedDeriv_two_eq (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  simpa only [iteratedDeriv_one] using (iteratedDeriv_succ' (n := 1) (f := f))

/-- The `C²` joint error family and the inverse chart jets at zero supply
the exact physical modulation coefficients of the bootstrap. -/
theorem continuous_physical_modulation {A : Type*} [TopologicalSpace A] {δ : ℝ} (hδ : 2 < δ)
    {E Z S : A → ℝ → ℝ} {m : A → ℝ} (hE : JointSpatialJets 2 E)
    (hm : Continuous m) (hmPos : ∀ t, 0 < m t)
    (hZD : ∀ t, ContDiffAt ℝ 2 (Z t) 0) (hSD : ∀ t, ContDiffAt ℝ 2 (S t) 0)
    (hZ₀ : Continuous (fun t => Z t 0)) (hZ₁ : Continuous (fun t => deriv (Z t) 0))
    (hZ₂ : Continuous (fun t => deriv (deriv (Z t)) 0))
    (hS₁ : Continuous (fun t => deriv (S t) 0)) (hS₂ : Continuous (fun t => deriv (deriv (S t)) 0)) :
    Continuous (modulationZero δ hδ E m Z S) ∧ Continuous (modulationOne δ hδ E m Z S) := by
  let U := forcingInput E m Z
  have hU (t : A) : ContDiffAt ℝ 2 (U t) 0 :=
    ((hE.slices t).contDiffAt.comp 0 (hZD t)).div_const (m t)
  have hE₁ : Continuous (fun t => deriv (E t) (Z t 0)) := by
    simpa only [iteratedDeriv_one, id_eq] using
      (hE.joint 1 (by decide)).comp' (continuous_id.prodMk hZ₀)
  have hE₂ : Continuous (fun t => deriv (deriv (E t)) (Z t 0)) := by
    simpa only [iteratedDeriv_two_eq, id_eq] using
      (hE.joint 2 le_rfl).comp' (continuous_id.prodMk hZ₀)
  have hU_eq₁ (t : A) : deriv (U t) 0 = deriv (E t) (Z t 0) * deriv (Z t) 0 / m t := by
    change deriv (fun y => (E t ∘ Z t) y / m t) 0 = _
    rw [deriv_div_const, deriv_comp]
    · exact (hE.slices t).differentiable (by norm_num) _
    · exact (hZD t).differentiableAt (by norm_num)
  have hU_eq₂ (t : A) : deriv (deriv (U t)) 0 =
      (deriv (deriv (E t)) (Z t 0) * deriv (Z t) 0 ^ 2 +
        deriv (E t) (Z t 0) * deriv (deriv (Z t)) 0) / m t := by
    rw [← iteratedDeriv_two_eq]
    change iteratedDeriv 2 (fun y => (E t ∘ Z t) y / m t) 0 = _
    rw [iteratedDeriv_div_const, iteratedDeriv_comp_two (hE.slices t).contDiffAt (hZD t)]
    simp only [iteratedDeriv_two_eq]
  have hU₁ : Continuous (fun t => deriv (U t) 0) :=
    ((hE₁.mul hZ₁).div hm (fun t => (hmPos t).ne')).congr (fun t => (hU_eq₁ t).symm)
  have hU₂ : Continuous (fun t => deriv (deriv (U t)) 0) :=
    (((hE₂.mul (hZ₁.pow 2)).add (hE₁.mul hZ₂)).div hm (fun t => (hmPos t).ne')).congr
      (fun t => (hU_eq₂ t).symm)
  exact continuous_modulationJets hδ hU hSD hU₁ hU₂ hS₁ hS₂

/-- The local formula using the actual closed-range slope has the same
value and derivative at zero as the ordinary derivative formula. -/
theorem modulation_at_zero_of_slope {A : Type*} {δ : ℝ} (hδ : 2 < δ)
    {E Z S : A → ℝ → ℝ} {m : A → ℝ} (t : A) {dS : ℝ → ℝ}
    (hSlope : dS =ᶠ[𝓝 0] deriv (S t)) :
    signedForcing δ hδ (forcingInput E m Z t) 0 * dS 0 = modulationZero δ hδ E m Z S t ∧
      deriv (fun y => signedForcing δ hδ (forcingInput E m Z t) y * dS y) 0 =
        modulationOne δ hδ E m Z S t := by
  constructor
  · rw [modulationZero, hSlope.eq_of_nhds]
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hSlope] with y hy
    rw [hy]

/-- Curvature normalization gives the inverse chart origin and the unit
slope used to convert the first Taylor coefficient into a modulation. -/
theorem normalizedNeckInverse_origin {D : Set ℝ} {δ a b t : ℝ} (hδ : 2 < δ)
    {H : ℝ → ℝ → ℝ} {center mass : ℝ → ℝ}
    (hG : PhysicalNeckGeometry D a b H center mass (curvatureLength δ hδ H center mass))
    (hJ : PhysicalNeckJets D δ a b H center mass (curvatureLength δ hδ H center mass))
    (ht : t ∈ D) :
    let S := normalizedNeckInverse δ H center mass (curvatureLength δ hδ H center mass) a b t
    S 0 = 0 ∧ HasDerivAt S 1 0 := by
  let ℓ := curvatureLength δ hδ H center mass t
  let X (s : ℝ) := H t s / mass t
  let Λ := signedForward δ H center mass t
  let Z := rawNeckInverse δ H center mass a b t
  have hp : 0 < ℓ := hG.lengthPositive t ht
  have hm := hG.massPositive t ht
  have hC := hG.curvaturePositive t ht
  have hCenter := hG.centerInterior t ht
  have hZero := hJ.zeroInterior t ht
  have hQ : 0 < deriv (deriv (Similarity.profile δ hδ)) 0 := by
    rw [Similarity.profile_curvature]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hSquare : ℓ ^ 2 = mass t * deriv (deriv (Similarity.profile δ hδ)) 0 /
      deriv (deriv (H t)) (center t) :=
    Real.sq_sqrt (div_pos (mul_pos hm hQ) hC).le
  have hUnit : X (center t) = 1 := by
    change H t (center t) / mass t = 1
    rw [← hG.mass_eq t ht, div_self hm.ne']
  have hFirst : deriv X = fun s => deriv (H t) s / mass t := funext fun _ => deriv_div_const _
  have hCritical : deriv X (center t) = 0 := by
    rw [hFirst]
    change deriv (H t) (center t) / mass t = 0
    rw [hG.stationary t ht, zero_div]
  have hNorm : deriv (deriv X) (center t) = deriv (deriv (Similarity.profile δ hδ)) 0 / ℓ ^ 2 := by
    rw [hFirst, deriv_div_const, hSquare]
    field_simp [hm.ne', hC.ne', hQ.ne']
  have hChart : HasDerivAt Λ ℓ⁻¹ (center t) :=
    hasDerivAt_signedChart_normalized_at_minimum hδ
      (((hG.heightJets.slices ⟨t, ht⟩).of_le (by norm_num)).div_const _) hUnit hCritical hp hNorm
  have hΛ₀ : Λ (center t) = 0 := by
    change Lemma06ChartLimit.signedChart δ (center t) (X (center t)) (center t) = 0
    rw [hUnit, signedChart_at_minimum]
  have hZ₀ : Z 0 = center t := by
    have hInv := hJ.rawLeftInverse t ht (Ioo_subset_Icc_self hCenter)
    change Z (Λ (center t)) = center t at hInv
    simpa only [hΛ₀] using hInv
  have hZ : DifferentiableAt ℝ Z 0 :=
    ((hJ.rawContDiff t ht).contDiffAt (Icc_mem_nhds hZero.1 hZero.2)).differentiableAt (by norm_num)
  have hId : HasDerivAt (Λ ∘ Z) 1 0 := by
    apply (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hZero.1 hZero.2] with y hy
    exact hJ.rawRightInverse t ht hy
  have hAtZ : HasDerivAt Λ ℓ⁻¹ (Z 0) := by simpa only [hZ₀] using hChart
  have hMul : ℓ⁻¹ * deriv Z 0 = 1 := (hAtZ.comp 0 hZ.hasDerivAt).unique hId
  have hDeriv : deriv Z 0 = ℓ := by
    calc
      deriv Z 0 = (ℓ * ℓ⁻¹) * deriv Z 0 := by rw [mul_inv_cancel₀ hp.ne', one_mul]
      _ = ℓ := by rw [mul_assoc, hMul, mul_one]
  refine ⟨?_, ?_⟩
  · change (Z 0 - center t) / ℓ = 0
    rw [hZ₀, sub_self, zero_div]
  · change HasDerivAt (fun y => (Z y - center t) / ℓ) 1 0
    have hD := (hZ.hasDerivAt.sub_const (center t)).div_const ℓ
    rw [hDeriv, div_self hp.ne'] at hD
    exact hD

private theorem continuous_ordinary_jet_at_zero {D : Set ℝ} {F : ℝ → ℝ → ℝ}
    {left right : ℝ → ℝ} {j : ℕ} (hj : j ≤ 4)
    (hInterior : ∀ t ∈ D, 0 ∈ Ioo (left t) (right t))
    (hSmooth : ∀ t ∈ D, ContDiffAt ℝ 4 (F t) 0)
    (hJ : ContinuousOn (fun q : ℝ × ℝ =>
      iteratedDerivWithin j (F q.1) (Icc (left q.1) (right q.1)) q.2) (chartGraph D left right)) :
    Continuous (fun t : D => iteratedDeriv j (F t) 0) := by
  have hAt : Continuous (fun t : D =>
      iteratedDerivWithin j (F t) (Icc (left t) (right t)) 0) :=
    hJ.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun t => ⟨t.2, Ioo_subset_Icc_self (hInterior t t.2)⟩)
  apply hAt.congr
  intro t
  have hi := hInterior t t.2
  have hle : (j : ℕ∞ω) ≤ 4 := by exact_mod_cast hj
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (hi.1.trans hi.2))
    ((hSmooth t t.2).of_le hle) (Ioo_subset_Icc_self hi)

/-- Both modulation coefficients in physical time are continuous on
the regular prefix, using its exact inverse and the fixed-label error. -/
theorem continuousOn_modulation_of_neck {D : Set ℝ} {δ a b : ℝ} (hδ : 2 < δ)
    {H E : ℝ → ℝ → ℝ} {center mass length : ℝ → ℝ}
    (hGeometry : PhysicalNeckGeometry D a b H center mass length)
    (hNeck : PhysicalNeckJets D δ a b H center mass length)
    (hE : JointSpatialJets 2 (fun t : D => E t)) (hm : ContinuousOn mass D) :
    ContinuousOn (modulationZero δ hδ E mass (rawNeckInverse δ H center mass a b)
      (normalizedNeckInverse δ H center mass length a b)) D ∧
    ContinuousOn (modulationOne δ hδ E mass (rawNeckInverse δ H center mass a b)
      (normalizedNeckInverse δ H center mass length a b)) D := by
  let Z := rawNeckInverse δ H center mass a b
  let S := normalizedNeckInverse δ H center mass length a b
  have hZ (t : ℝ) (ht : t ∈ D) : ContDiffAt ℝ 4 (Z t) 0 := by
    have hI := hNeck.zeroInterior t ht
    exact (hNeck.rawContDiff t ht).contDiffAt (Icc_mem_nhds hI.1 hI.2)
  have hS (t : ℝ) (ht : t ∈ D) : ContDiffAt ℝ 4 (S t) 0 :=
    ((hZ t ht).sub contDiffAt_const).div_const (length t)
  have hZ₀ := continuous_ordinary_jet_at_zero (j := 0) (by decide) hNeck.zeroInterior hZ
    (hNeck.rawJetsContinuous 0 (by decide))
  have hZ₁ := continuous_ordinary_jet_at_zero (j := 1) (by decide) hNeck.zeroInterior hZ
    (hNeck.rawJetsContinuous 1 (by decide))
  have hZ₂ := continuous_ordinary_jet_at_zero (j := 2) (by decide) hNeck.zeroInterior hZ
    (hNeck.rawJetsContinuous 2 (by decide))
  have hS₁ := continuous_ordinary_jet_at_zero (j := 1) (by decide) hNeck.zeroInterior hS
    (hNeck.normalizedJetsContinuous 1 (by decide))
  have hS₂ := continuous_ordinary_jet_at_zero (j := 2) (by decide) hNeck.zeroInterior hS
    (hNeck.normalizedJetsContinuous 2 (by decide))
  obtain ⟨h₀, h₁⟩ := continuous_physical_modulation hδ hE hm.domRestrict
    (fun t => hGeometry.massPositive t t.2)
    (fun t => (hZ t t.2).of_le (by norm_num)) (fun t => (hS t t.2).of_le (by norm_num))
    (by simpa only [iteratedDeriv_zero] using hZ₀) (by simpa only [iteratedDeriv_one] using hZ₁)
    (by simpa only [iteratedDeriv_two_eq] using hZ₂) (by simpa only [iteratedDeriv_one] using hS₁)
    (by simpa only [iteratedDeriv_two_eq] using hS₂)
  exact ⟨continuousOn_iff_continuous_domRestrict.mpr h₀, continuousOn_iff_continuous_domRestrict.mpr h₁⟩

end DropFormation.Manuscript.AppF.Lemma05BootstrapModulation
