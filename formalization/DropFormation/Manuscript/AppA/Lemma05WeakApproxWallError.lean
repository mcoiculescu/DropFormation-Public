import DropFormation.Manuscript.AppA.Lemma05WeakApproxWallArea
import DropFormation.Manuscript.AppA.Lemma05WeakApprox

/-! The wall traction difference in normalized fixed-reference graph coordinates. -/

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

open Set
open Lemma05Statement Lemma05CurvedFlattening

/-- The exact fixed-reference traction correction has a Hölder bound linear in the
slope and traction differences. The constant depends only on the order, exponent
and common bounds for the slopes and the transported traction. -/
theorem holderData_fixed_reference_normAreaDensity_error
    {U : Set Transverse} (k : ℕ) (hConv : Convex ℝ U) (hU : IsOpen U)
    {β B Bv : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hB : 0 ≤ B) (hBv : 0 ≤ Bv) :
    ∃ C ≥ 0, ∀ {εs εv : ℝ}, 0 ≤ εs → 0 ≤ εv →
      ∀ {a a₀ : Transverse → ℝ} {b b₀ : Transverse → Cartesian},
      HolderData U (fderiv ℝ a) k β B →
      HolderData U (fderiv ℝ a₀) k β B →
      HolderData U b k β Bv →
      HolderData U (fderiv ℝ a - fderiv ℝ a₀) k β εs →
      HolderData U (b - b₀) k β εv →
      HolderData U (fun w => (normAreaDensity a w / normAreaDensity a₀ w) • b w - b₀ w)
        k β (C * (εs + εv)) := by
  obtain ⟨Csq, hCsq, hSq⟩ := holderData_norm_sq (E := Transverse) k hConv hβ₀ hβ₁
  let Bsq := 1 + Csq * B ^ 2
  have hBsq : 0 ≤ Bsq := by
    dsimp only [Bsq]
    positivity
  obtain ⟨BA, hBA, hSqrt⟩ :=
    holderData_sqrt (E := Transverse) k β 1 Bsq hβ₀ hβ₁ zero_lt_one hBsq
  obtain ⟨Carea, hCarea, hAreaDiff⟩ := holderData_area_density_diff k hConv hU hβ₀ hβ₁ hB
  obtain ⟨Cwall, hCwall, hWallError⟩ :=
    holderData_fixed_reference_wall_error k hConv hβ₀ hβ₁ hBA hBv
  refine ⟨Cwall * (Carea + 1), by positivity, ?_⟩
  intro εs εv hεs hεv a a₀ b b₀ hA hA₀ hb hSlopeDiff hTractionDiff
  have hOne : HolderData U (fun _ => (1 : ℝ)) k β 1 := by
    simpa only [norm_one] using holderData_const hU (1 : ℝ) k (β := β)
  have hSquare : HolderData U (fun w => 1 + ‖fderiv ℝ a₀ w‖ ^ 2) k β Bsq :=
    holderData_congr (fun _ _ => rfl) (holderData_add hOne (hSq hB hA₀))
  have hLower : ∀ w ∈ U, 1 ≤ 1 + ‖fderiv ℝ a₀ w‖ ^ 2 :=
    fun _ _ => le_add_of_nonneg_right (sq_nonneg _)
  have hA₀Area : HolderData U (normAreaDensity a₀) k β BA := hSqrt hConv hLower hSquare
  have hA₀Lower : ∀ w ∈ U, 1 ≤ normAreaDensity a₀ w := by
    intro w hw
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ normAreaDensity a₀ w := Real.sqrt_le_sqrt (hLower w hw)
  have hDiff : HolderData U (normAreaDensity a - normAreaDensity a₀) k β (Carea * εs) :=
    hAreaDiff hεs hA hA₀ hSlopeDiff
  refine holderData_mono (hWallError (mul_nonneg hCarea hεs) hεv hA₀Area hA₀Lower hb hDiff hTractionDiff) ?_
  have hScale : Carea * εs + εv ≤ (Carea + 1) * εs + (Carea + 1) * εv := by
    refine add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hεs) ?_
    have hCareaOne : 1 ≤ Carea + 1 := le_add_of_nonneg_left hCarea
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hCareaOne hεv
  calc
    Cwall * (Carea * εs + εv) ≤ Cwall * ((Carea + 1) * εs + (Carea + 1) * εv) :=
      mul_le_mul_of_nonneg_left hScale hCwall
    _ = Cwall * (Carea + 1) * (εs + εv) := by ring

end DropFormation.Manuscript.AppA.Lemma05WeakApprox
