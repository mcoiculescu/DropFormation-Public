import DropFormation.Manuscript.S06.Prop01QuadraticChart
import DropFormation.Manuscript.S04.Prop02ForcingCoordinates

/-!
# Composition of the normalized closure and the two forcing jets
-/

namespace DropFormation.Manuscript.S06.Prop01CoreForcing

open Set Prop01HolderCalculus Prop01InverseHolder Prop01DividedDifference
open Prop01QuadraticChart (average_holderBound)
open Prop01ClosureJets (hasDerivAt_jet)
open DropFormation.Manuscript.S04.Prop02ForcingCoordinates
  (forcingFactor forcingFactor_differentiableAt signedForcing)
open Similarity

noncomputable section

private theorem forcingFactor_contDiff (δ : ℝ) (hδ : 2 < δ) : ContDiff ℝ 2 (forcingFactor δ hδ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hp : ContDiffAt ℝ 2 (profile δ hδ) x := (analyticAt_profile δ hδ x).contDiffAt
  have hx : profile δ hδ x + (2 * δ - 1) ≠ 0 := by linarith [one_le_profile δ hδ x]
  have hP : ContDiffAt ℝ 2 (fun y => (profile δ hδ y + (2 * δ - 1)) ^ (2 * δ - 2)) x :=
    (hp.add contDiffAt_const).rpow_const_of_ne hx
  exact contDiffAt_const.mul hP

private theorem exists_forcingFactor_holder (δ : ℝ) (hδ : 2 < δ) {α : ℝ} (hα : 0 ≤ α)
    (hα₁ : α ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧
      HolderBound (Icc (-1 : ℝ) 1) α C C (forcingFactor δ hδ) ∧
      HolderBound (Icc (-1 : ℝ) 1) α C C (deriv (forcingFactor δ hδ)) := by
  let I := Icc (-1 : ℝ) 1
  let P := forcingFactor δ hδ
  have hP : ContDiff ℝ 2 P := forcingFactor_contDiff δ hδ
  have hD : ∀ x, HasDerivAt P (deriv P x) x := fun x =>
    (hP.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hD' : ∀ x, HasDerivAt (deriv P) (iteratedDeriv 2 P x) x := by
    intro x
    simpa only [iteratedDeriv_one] using hasDerivAt_jet (j := 1) (n := 2) hP.contDiffAt (by decide)
  have hc0 := hP.continuous
  have hc1 : Continuous (deriv P) := by
    simpa only [iteratedDeriv_one] using hP.continuous_iteratedDeriv 1 (by norm_num)
  have hc2 : Continuous (iteratedDeriv 2 P) := hP.continuous_iteratedDeriv 2 (by norm_num)
  obtain ⟨C0, h0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hc0.abs.continuousOn
  obtain ⟨C1, h1⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hc1.abs.continuousOn
  obtain ⟨C2, h2⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hc2.abs.continuousOn
  let B := max 0 (max C0 (max C1 C2))
  let C := B + B * (2 : ℝ) ^ (1 - α)
  have hB : 0 ≤ B := le_max_left _ _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h0B (x : ℝ) (hx : x ∈ I) : |P x| ≤ B :=
    (h0 (mem_image_of_mem (fun x => |P x|) hx)).trans
      ((le_max_left C0 _).trans (le_max_right 0 _))
  have h1B (x : ℝ) (hx : x ∈ I) : |deriv P x| ≤ B :=
    (h1 (mem_image_of_mem (fun x => |deriv P x|) hx)).trans
      ((le_max_left C1 C2).trans ((le_max_right C0 _).trans (le_max_right 0 _)))
  have h2B (x : ℝ) (hx : x ∈ I) : |iteratedDeriv 2 P x| ≤ B :=
    (h2 (mem_image_of_mem (fun x => |iteratedDeriv 2 P x|) hx)).trans
      ((le_max_right C1 C2).trans ((le_max_right C0 _).trans (le_max_right 0 _)))
  have hDiam (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) : |y - x| ≤ 2 := by
    apply abs_le.mpr
    have h₁ : -1 ≤ x ∧ x ≤ 1 := hx
    have h₂ : -1 ≤ y ∧ y ≤ 1 := hy
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hLip₀ := abs_sub_le_of_derivative_bound (convex_Icc (-1 : ℝ) 1)
    (fun x _ => (hD x).hasDerivWithinAt) h1B
  have hLip₁ := abs_sub_le_of_derivative_bound (convex_Icc (-1 : ℝ) 1)
    (fun x _ => (hD' x).hasDerivWithinAt) h2B
  have hb : B ≤ C := le_add_of_nonneg_right (by positivity)
  have hh : B * (2 : ℝ) ^ (1 - α) ≤ C := le_add_of_nonneg_left hB
  exact ⟨C, hC, (HolderBound.of_lipschitz hα₁ hα zero_le_two hB hB h0B hLip₀ hDiam).weaken hb hh,
    (HolderBound.of_lipschitz hα₁ hα zero_le_two hB hB h1B hLip₁ hDiam).weaken hb hh⟩

/-- The local product is controlled with one derivative and its Hölder increment. -/
theorem exists_local_forcing_product_bound {δ α A B C : ℝ} (hδ : 2 < δ) (hα : 0 < α)
    (hα₁ : α ≤ 1) (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {d e : ℝ}, 0 < d → d ≤ 1 → 0 ≤ e →
      ∀ {K : Set ℝ} {S S₁ S₂ F F₁ F₂ : ℝ → ℝ},
      let I := Icc (-d) d
      MapsTo S I K →
      (∀ y ∈ I, HasDerivWithinAt S (S₁ y) I y) → (∀ y ∈ I, 0 ≤ S₁ y ∧ S₁ y ≤ A) →
      (∀ y ∈ I, HasDerivWithinAt S₁ (S₂ y) I y) → HolderBound I α C C S₁ → HolderBound I α C C S₂ →
      (∀ x ∈ K, HasDerivWithinAt F (F₁ x) K x) → (∀ x ∈ K, HasDerivWithinAt F₁ (F₂ x) K x) →
      HolderBound K α (B * e) (B * e) F₁ → HolderBound K α (B * e) (B * e) F₂ →
      let V := fun y => signedForcing δ hδ (F ∘ S) y * S₁ y
      ∃ V₁ : ℝ → ℝ, HolderBound I α (Q * e) (Q * e) V ∧
        HolderBound I α (Q * e) (Q * e) V₁ ∧
        ∀ y ∈ I, HasDerivWithinAt V (V₁ y) I y := by
  obtain ⟨R, hR, hFixed, hFixed₁⟩ := exists_forcingFactor_holder δ hδ hα.le hα₁
  let L := B + B * A ^ α
  let L₁ := 2 * L * C
  let L₂ := 2 * L * (2 * C * C) + L₁
  let N₀ := 2 * R * L₁
  let N₁ := 2 * R * L₁ + 2 * R * L₂
  let Q₀ := 2 * N₀ * C
  let Q₁ := 2 * N₁ * C + 2 * N₀ * C
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hL₁ : 0 ≤ L₁ := by dsimp only [L₁]; positivity
  have hL₂ : 0 ≤ L₂ := by dsimp only [L₂]; positivity
  have hN₀ : 0 ≤ N₀ := by dsimp only [N₀]; positivity
  have hN₁ : 0 ≤ N₁ := by dsimp only [N₁]; positivity
  have hQ₀ : 0 ≤ Q₀ := by dsimp only [Q₀]; positivity
  have hQ₁ : 0 ≤ Q₁ := by dsimp only [Q₁]; positivity
  refine ⟨Q₀ + Q₁, add_nonneg hQ₀ hQ₁, ?_⟩
  intro d e hd hd₁ he K S S₁ S₂ F F₁ F₂
  dsimp only
  intro hMap hS hSlope hS₁ hBS₁ hBS₂ hF hF₁ hBF₁ hBF₂
  let I := Icc (-d) d
  let U := F ∘ S
  let U₁ := fun y => F₁ (S y) * S₁ y
  let U₂ := fun y => F₂ (S y) * (S₁ y * S₁ y) + F₁ (S y) * S₂ y
  let D₀ := dslope U 0
  let D₁ := average id U₂
  let P := forcingFactor δ hδ
  let P₁ := deriv P
  let N := fun y => P y * D₀ y
  let N' := fun y => P₁ y * D₀ y + P y * D₁ y
  let V₁ := fun y => N' y * S₁ y + N y * S₂ y
  have hI : Convex ℝ I := convex_Icc _ _
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, hd.le⟩
  have hDom : I ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) hd₁
  have hLip := chart_slope_norm_le hI hS hSlope
  have hComposed {G : ℝ → ℝ} (hG : HolderBound K α (B * e) (B * e) G) :
      HolderBound I α (L * e) (L * e) (G ∘ S) := by
    have h₀ : B * e ≤ L * e := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he
    have h₁ : B * e * A ^ α ≤ L * e := by
      calc
        _ = (B * A ^ α) * e := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) he
    exact (hG.comp hα.le hA.le hMap hLip).weaken h₀ h₁
  have hU (y : ℝ) (hy : y ∈ I) : HasDerivWithinAt U (U₁ y) I y :=
    (hF (S y) (hMap hy)).comp y (hS y hy) hMap
  have hU₁ (y : ℝ) (hy : y ∈ I) : HasDerivWithinAt U₁ (U₂ y) I y := by
    have hh := ((hF₁ (S y) (hMap hy)).comp y (hS y hy) hMap).fun_mul (hS₁ y hy)
    exact hh.congr_deriv (by simp only [U₂, Function.comp_apply, mul_assoc])
  have hBU₁ : HolderBound I α (L₁ * e) (L₁ * e) U₁ := by
    rw [show L₁ * e = 2 * (L * e) * C by dsimp only [L₁]; ring]
    exact (hComposed hBF₁).mul_same hBS₁
  have hBU₂ : HolderBound I α (L₂ * e) (L₂ * e) U₂ := by
    rw [show L₂ * e = 2 * (L * e) * (2 * C * C) + 2 * (L * e) * C by dsimp only [L₂, L₁]; ring]
    exact ((hComposed hBF₂).mul_same (hBS₁.mul_same hBS₁)).add_same ((hComposed hBF₁).mul_same hBS₂)
  have hU₀ : HasDerivAt U (U₁ 0) 0 := (hU 0 h0).hasDerivAt (Icc_mem_nhds (by linarith) hd)
  have hWa : ∀ t ∈ Icc (0 : ℝ) 1, |id t| ≤ 1 := fun t ht => by
    simpa only [id_eq, abs_of_nonneg ht.1] using ht.2
  have hBD₀ : HolderBound I α (L₁ * e) (L₁ * e) D₀ :=
    (average_holderBound hI h0 hα continuousOn_const (fun _ _ => by norm_num) hBU₁).congr
      (fun y hy => (dslope_eq_average_of_within hI h0 (hBU₁.continuousOn hα) hU₀ hU hy).symm)
  have hBD₁ : HolderBound I α (L₂ * e) (L₂ * e) D₁ :=
    average_holderBound hI h0 hα continuousOn_id hWa hBU₂
  have hDD (y : ℝ) (hy : y ∈ I) : HasDerivWithinAt D₀ (D₁ y) I y :=
    hasDerivWithinAt_dslope hI h0 hy (mul_nonneg hL₂ he) hα (hBU₂.continuousOn hα) hU₀ hU hU₁
      (fun u hu v hv => hBU₂.abs_sub_le v hv u hu)
  have hPder (y : ℝ) : HasDerivAt P (P₁ y) y := forcingFactor_differentiableAt δ hδ y |>.hasDerivAt
  have hBN : HolderBound I α (N₀ * e) (N₀ * e) N := by
    rw [show N₀ * e = 2 * R * (L₁ * e) by dsimp only [N₀]; ring]
    exact (hFixed.mono hDom).mul_same hBD₀
  have hBN' : HolderBound I α (N₁ * e) (N₁ * e) N' := by
    rw [show N₁ * e = 2 * R * (L₁ * e) + 2 * R * (L₂ * e) by dsimp only [N₁]; ring]
    exact ((hFixed₁.mono hDom).mul_same hBD₀).add_same ((hFixed.mono hDom).mul_same hBD₁)
  have hBV : HolderBound I α (Q₀ * e) (Q₀ * e) (fun y => N y * S₁ y) := by
    rw [show Q₀ * e = 2 * (N₀ * e) * C by dsimp only [Q₀]; ring]
    exact hBN.mul_same hBS₁
  have hBV₁ : HolderBound I α (Q₁ * e) (Q₁ * e) V₁ := by
    rw [show Q₁ * e = 2 * (N₁ * e) * C + 2 * (N₀ * e) * C by dsimp only [Q₁]; ring]
    exact (hBN'.mul_same hBS₁).add_same (hBN.mul_same hBS₂)
  have h₀Q : Q₀ * e ≤ (Q₀ + Q₁) * e := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hQ₁) he
  have h₁Q : Q₁ * e ≤ (Q₀ + Q₁) * e := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hQ₀) he
  refine ⟨V₁, hBV.weaken h₀Q h₀Q, hBV₁.weaken h₁Q h₁Q, ?_⟩
  intro y hy
  exact ((hPder y).hasDerivWithinAt.fun_mul (hDD y hy)).fun_mul (hS₁ y hy)

end

end DropFormation.Manuscript.S06.Prop01CoreForcing
