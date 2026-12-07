import DropFormation.Manuscript.AppB.ScreenedSummation
import DropFormation.Manuscript.AppB.ScreenedTubeTiles
import DropFormation.Manuscript.AppB.ScreenedWeight

/-!
# The screened strain estimate from local weak bounds

The supremum of the intrinsic weight on each inner tile compares to the
pointwise weight throughout the doubled slab with an absolute constant.
-/

namespace DropFormation.Manuscript.AppB.ScreenedStrain

open MeasureTheory Set ScreenedTiling ScreenedWeight

noncomputable section

def tileWeight (h : ℝ → ℝ) (μ z₀ c : ℝ) : ℝ :=
  sSup (screeningWeight h μ z₀ '' innerTile h c)

private theorem centre_mem_innerTile {h : ℝ → ℝ} {c : ℝ} (hc : 0 < h c) :
    c ∈ innerTile h c := by
  change c - h c / 2 ≤ c ∧ c < c + h c / 2
  exact ⟨by linarith only [hc], by linarith only [hc]⟩

theorem tileWeight_nonneg {h : ℝ → ℝ} {μ z₀ c : ℝ} (hμ : 0 ≤ μ) (hc : 0 < h c) :
    0 ≤ tileWeight h μ z₀ c := by
  have hUpper : BddAbove (screeningWeight h μ z₀ '' innerTile h c) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    rw [screeningWeight, ← Real.exp_zero, Real.exp_le_exp]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (abs_nonneg _)
  exact (Real.exp_pos _).le.trans (le_csSup hUpper (mem_image_of_mem _ (centre_mem_innerTile hc)))

theorem tileWeight_le_on_doubledTile {h : ℝ → ℝ} {μ δ z₀ c z : ℝ}
    (hh : Continuous h) (hpos : ∀ x, 0 < h x) (hμ₀ : 0 ≤ μ) (hμ : μ ≤ 1 / 400)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 40) (hLip : ∀ x y, |h x - h y| ≤ δ * |x - y|)
    (hz : z ∈ doubledTile h c) :
    tileWeight h μ z₀ c ≤ Real.exp (1 / 100) * screeningWeight h μ z₀ z := by
  have hδ₁ : δ < 1 := by linarith only [hδ]
  have hzC : |z - c| ≤ h c := abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hExponent : 2 * μ / (1 - δ) ≤ 1 / 100 := by
    apply (div_le_iff₀ (sub_pos.mpr hδ₁)).mpr
    linarith only [hμ, hδ]
  refine csSup_le ⟨_, mem_image_of_mem _ (centre_mem_innerTile (hpos c))⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxC := (abs_sub_le_of_mem_innerTile hx).trans (by linarith only [hpos c] : h c / 2 ≤ h c)
  exact (screeningWeight_le_on_doubledTile hh hpos hδ₀ hδ₁ hμ₀ hLip hxC hzC).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hExponent) (Real.exp_pos _).le)

/-- The volume and wall integrals in the weak identity split over the matching inner slabs. -/
theorem hasSum_innerSlab_weak_contributions {Ω Γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ] {ν : Measure Ω} {σ : Measure Γ}
    {h : ℝ → ℝ} (T : RadiusTiling h) {axial : Ω → ℝ} {axialWall : Γ → ℝ}
    {D : Set Ω} {W : Set Γ} {f P : Ω → ℝ} {g : Γ → ℝ} {I : ℝ}
    (hAxial : Measurable axial) (hAxialWall : Measurable axialWall)
    (hD : MeasurableSet D) (hW : MeasurableSet W)
    (hf : IntegrableOn f D ν) (hg : IntegrableOn g W σ) (hP : IntegrableOn P D ν)
    (hEqual : 2 * I = (∫ x in D, f x ∂ν) - (∫ x in W, g x ∂σ) - (∫ x in D, P x ∂ν)) :
    HasSum (fun j => (∫ x in innerSlab T axial D j, f x ∂ν) -
      (∫ x in innerSlab T axialWall W j, g x ∂σ) - (∫ x in innerSlab T axial D j, P x ∂ν)) (2 * I) := by
  have hCoverD := iUnion_innerSlab_eq T axial D
  have hCoverW := iUnion_innerSlab_eq T axialWall W
  have hMeasD := measurableSet_innerSlab T hAxial hD
  have hMeasW := measurableSet_innerSlab T hAxialWall hW
  have hPairD := pairwise_disjoint_innerSlab T axial D
  have hPairW := pairwise_disjoint_innerSlab T axialWall W
  have hF := hasSum_integral_iUnion hMeasD hPairD (hCoverD.symm ▸ hf)
  have hG := hasSum_integral_iUnion hMeasW hPairW (hCoverW.symm ▸ hg)
  have hPSum := hasSum_integral_iUnion hMeasD hPairD (hCoverD.symm ▸ hP)
  rw [hCoverD] at hF hPSum
  rw [hCoverW] at hG
  rw [hEqual]
  exact (hF.sub hG).sub hPSum

/-- The true radius tiling and intrinsic weight supply all the comparison and overlap hypotheses. -/
theorem strainEnergy_le_of_radius_tiling {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {h : ℝ → ℝ} {δ μ C z₀ : ℝ} (T : RadiusTiling h) {axial : Ω → ℝ} {D : Set Ω}
    (hAxial : Measurable axial) (hD : MeasurableSet D) (hh : Continuous h)
    (hpos : ∀ x, 0 < h x) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 40)
    (hLip : ∀ x y, |h x - h y| ≤ δ * |x - y|) (hC : 0 ≤ C) (hμ₀ : 0 < μ)
    (hμ : μ ≤ min (1 / 400) (1 + C * (12 * Real.exp (1 / 100)))⁻¹)
    {F : Ω → ℝ} {G : ℝ → ℝ} {contribution : ℤ → ℝ}
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x)
    (hIntF : Integrable (fun x => screeningWeight h μ z₀ (axial x) * F x) ν)
    (hIntG : Integrable (fun x => screeningWeight h μ z₀ x * G x))
    (hLocalF : ∀ j, IntegrableOn F (doubledSlab T axial D j) ν)
    (hLocalG : ∀ j, IntegrableOn G (doubledTile h (T.centre j)))
    (hSum : HasSum contribution (2 * ∫ x, screeningWeight h μ z₀ (axial x) * F x ∂ν))
    (hLocal : ∀ j, let X := Real.sqrt (∫ x in doubledSlab T axial D j, F x ∂ν)
                   let Y := Real.sqrt (∫ x in doubledTile h (T.centre j), G x)
                   contribution j ≤ C * tileWeight h μ z₀ (T.centre j) *
                     (X * Y + μ * X * (X + Y))) :
    (∫ x, screeningWeight h μ z₀ (axial x) * F x ∂ν) ≤
      (2 * C * (12 * Real.exp (1 / 100))) ^ 2 * ∫ x, screeningWeight h μ z₀ x * G x := by
  have hWeight (j : ℤ) (x : ℝ) (hx : x ∈ doubledTile h (T.centre j)) :
      tileWeight h μ z₀ (T.centre j) ≤ Real.exp (1 / 100) * screeningWeight h μ z₀ x :=
    tileWeight_le_on_doubledTile hh hpos hμ₀.le (hμ.trans (min_le_left _ _)) hδ₀ hδ hLip hx
  exact ScreenedSummation.strainEnergy_le_of_doubled_overlap (N := 12) (R := Real.exp (1 / 100))
    hC (Real.exp_pos _).le hμ₀ hμ (fun j => tileWeight_nonneg hμ₀.le (hpos (T.centre j)))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) hF hG
    (measurableSet_doubledSlab T hAxial hD) (fun _ => measurableSet_Ioo)
    hIntF hIntG hLocalF hLocalG (fun j x hx => hWeight j (axial x) hx.2) hWeight
    (doubledSlab_overlap T axial D hδ₀ hδ hpos hLip) (doubledTile_overlap T hδ₀ hδ hpos hLip)
    hSum hLocal

end

end DropFormation.Manuscript.AppB.ScreenedStrain
