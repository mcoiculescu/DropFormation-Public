import DropFormation.Manuscript.S06.Prop01ChartProfileJets
import DropFormation.Manuscript.S06.Prop01ClosureJets
import DropFormation.Manuscript.S06.Prop01DividedDifference
import DropFormation.Manuscript.S06.Prop01InverseHolder

/-!
# Quadratic factor and inverse chart bounds in Proposition 6.1
-/

namespace DropFormation.Manuscript.S06.Prop01QuadraticChart

open Set Prop01HolderCalculus Prop01InverseHolder Prop01DividedDifference
open Prop01ChartProfileJets (chartProfile contDiffAt_chartProfile_comp exists_chartProfile_jet_bounds)
open Prop01ClosureJets (hasDerivAt_jet)
open Similarity

noncomputable section

theorem average_holderBound {D : Set ℝ} {α M H : ℝ} {F w : ℝ → ℝ}
    (hD : Convex ℝ D) (h0 : 0 ∈ D) (hα : 0 < α)
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (hwB : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ 1)
    (hF : HolderBound D α M H F) : HolderBound D α M H (average w F) := by
  refine ⟨hF.bound_nonneg, hF.increment_nonneg, ?_, ?_⟩
  · intro x hx
    simpa only [one_mul] using average_abs_le hD h0 zero_le_one hwB hF.abs_le hx
  · intro x hx y hy
    simpa only [one_mul] using average_holder_le hD h0 zero_le_one hF.increment_nonneg hα.le
      hw (hF.continuousOn hα) hwB (fun u hu v hv => hF.abs_sub_le v hv u hu) hy hx

theorem image_core_eq_Icc {d : ℝ} (hd : 0 < d) {S S₁ : ℝ → ℝ}
    (hS : ∀ y ∈ Icc (-d) d, HasDerivWithinAt S (S₁ y) (Icc (-d) d) y)
    (hSlope : ∀ y ∈ Icc (-d) d, 0 < S₁ y) :
    S '' Icc (-d) d = Icc (S (-d)) (S d) := by
  let I := Icc (-d) d
  have hCont : ContinuousOn S I := fun y hy => (hS y hy).continuousWithinAt
  have hM : StrictMonoOn S I := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hCont
    (fun z hz => (hS z (interior_subset hz)).mono interior_subset)
    fun z hz => hSlope z (interior_subset hz)
  exact hCont.image_Icc_of_monotoneOn (by linarith) hM.monotoneOn

theorem image_core_subset_unit {d A : ℝ} (hd : 0 < d) (hA : 0 < A) (hAd : A * d ≤ 1)
    {S S₁ : ℝ → ℝ} (hS0 : S 0 = 0)
    (hS : ∀ y ∈ Icc (-d) d, HasDerivWithinAt S (S₁ y) (Icc (-d) d) y)
    (hSlope : ∀ y ∈ Icc (-d) d, 0 ≤ S₁ y ∧ S₁ y ≤ A) :
    S '' Icc (-d) d ⊆ Icc (-1 : ℝ) 1 := by
  rintro x ⟨y, hy, rfl⟩
  have h := chart_slope_norm_le (convex_Icc _ _) hS hSlope 0 ⟨by linarith, hd.le⟩ y hy
  rw [hS0, sub_zero, sub_zero] at h
  exact abs_le.mp (h.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr hy) hA.le).trans hAd))

private theorem chartProfile_profile_eq_sq {δ : ℝ} (hδ : 2 < δ) (y : ℝ) :
    chartProfile (2 * δ - 1) (profile δ hδ y) = y ^ 2 := by
  let x := profile δ hδ y
  let c := 2 * δ - 1
  have hx : 1 ≤ x := one_le_profile δ hδ y
  have hxc : 0 ≤ x + c := by dsimp only [c]; linarith
  have hSq := congrArg (fun t : ℝ => t ^ 2) (heightCoordinate_profile δ hδ y)
  change (Real.sqrt (x - 1) * (x + c) ^ (c / 2)) ^ 2 = |y| ^ 2 at hSq
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hx), ← Real.rpow_two,
    ← Real.rpow_mul hxc, show c / 2 * 2 = c by ring, sq_abs] at hSq
  exact hSq

/-- The normalized inverse chart has two controlled Hölder derivatives on the core. -/
theorem exists_inverse_holder_of_profile {δ α A B : ℝ} (hδ : 2 < δ) (hα : 0 < α)
    (hα₁ : α ≤ 1) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d aMin : ℝ}, 0 < d → A * d ≤ 1 → 0 < aMin →
      ∀ {S S₁ X : ℝ → ℝ} {V : Set ℝ},
      let I := Icc (-d) d
      let K := S '' I
      S 0 = 0 → (∀ y ∈ I, HasDerivWithinAt S (S₁ y) I y) →
      (∀ y ∈ I, aMin ≤ S₁ y ∧ S₁ y ≤ A) → (∀ y ∈ I, X (S y) = profile δ hδ y) →
      IsOpen V → K ⊆ V → ContDiffOn ℝ 4 X V →
      (∀ j : ℕ, j ≤ 4 → ∀ x ∈ K, |iteratedDeriv j X x| ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, |iteratedDeriv 4 X x - iteratedDeriv 4 X y| ≤ B * |x - y| ^ α) →
      ∃ S₂ : ℝ → ℝ, HolderBound I α C C S₁ ∧ HolderBound I α C C S₂ ∧
        ∀ y ∈ I, HasDerivWithinAt S₁ (S₂ y) I y := by
  let c := 2 * δ - 1
  have hc : 0 < c := by dsimp only [c]; linarith
  obtain ⟨B₁, hB₁, hProfile⟩ := exists_chartProfile_jet_bounds c B α hc hB hα.le hα₁
  have hr : 0 < (A ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hA)
  obtain ⟨B₂, hB₂, hCharts⟩ := exists_chart_derivative_holder_bound hα.le hα₁ hB₁ hr
  obtain ⟨C, hC, hInverse⟩ := exists_inverse_derivative_holder_bound hα.le hA hB₂
  refine ⟨C, hC, ?_⟩
  intro d aMin hd hAd haMin S S₁ X V
  dsimp only
  intro hS0 hS hSlope hComp hV hSub hX hSup hHolder
  let I := Icc (-d) d
  let K := S '' I
  let g := chartProfile c ∘ X
  let gj (j : ℕ) := iteratedDeriv j g
  let w₀ : ℝ → ℝ := fun t => 1 - t
  let w₁ : ℝ → ℝ := fun t => t * w₀ t
  let w₂ : ℝ → ℝ := fun t => t * w₁ t
  let A₀ := average w₀ (gj 2)
  let A₁ := average w₁ (gj 3)
  let A₂ := average w₂ (gj 4)
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, hd.le⟩
  have h0K : (0 : ℝ) ∈ K := ⟨0, h0, hS0⟩
  have hMap : MapsTo S I K := fun y hy => mem_image_of_mem S hy
  have hSlopePos (y : ℝ) (hy : y ∈ I) : 0 < S₁ y := haMin.trans_le (hSlope y hy).1
  have hK : Convex ℝ K := by
    change Convex ℝ (S '' Icc (-d) d)
    rw [image_core_eq_Icc hd hS hSlopePos]
    exact convex_Icc _ _
  have hBox : K ⊆ Icc (-1 : ℝ) 1 := image_core_subset_unit hd hA hAd hS0 hS
    fun y hy => ⟨(hSlopePos y hy).le, (hSlope y hy).2⟩
  have hOne (x : ℝ) (hx : x ∈ K) : 1 ≤ X x := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hComp y hy]
    exact one_le_profile δ hδ y
  obtain ⟨hGsup, hGinc⟩ := hProfile K V X hK hBox hV hSub hX hOne hSup hHolder
  have hg (x : ℝ) (hx : x ∈ K) : ContDiffAt ℝ 4 g x :=
    contDiffAt_chartProfile_comp ((hX x (hSub hx)).contDiffAt (hV.mem_nhds (hSub hx)))
      (add_pos_of_nonneg_of_pos (zero_le_one.trans (hOne x hx)) hc)
  have hGder (j : ℕ) (hj : j + 1 ≤ 4) (x : ℝ) (hx : x ∈ K) :
      HasDerivAt (gj j) (gj (j+1) x) x := hasDerivAt_jet (hg x hx) hj
  have hGj (j : ℕ) (hj : j ≤ 4) : HolderBound K α B₁ B₁ (gj j) :=
    ⟨hB₁, hB₁, hGsup j hj, fun x hx y hy => hGinc j hj y hy x hx⟩
  have hw₀ : ContinuousOn w₀ (Icc (0 : ℝ) 1) := continuous_const.continuousOn.sub continuousOn_id
  have hw₁ : ContinuousOn w₁ (Icc (0 : ℝ) 1) := continuousOn_id.mul hw₀
  have hw₂ : ContinuousOn w₂ (Icc (0 : ℝ) 1) := continuousOn_id.mul hw₁
  have hwb₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |w₀ t| ≤ 1 := by
    change |1 - t| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith only [ht.1]
  have hwb₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |w₁ t| ≤ 1 := by
    change |t * w₀ t| ≤ 1
    rw [abs_mul, abs_of_nonneg ht.1]
    simpa only [one_mul] using mul_le_mul ht.2 (hwb₀ t ht) (abs_nonneg _) zero_le_one
  have hwb₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |w₂ t| ≤ 1 := by
    change |t * w₁ t| ≤ 1
    rw [abs_mul, abs_of_nonneg ht.1]
    simpa only [one_mul] using mul_le_mul ht.2 (hwb₁ t ht) (abs_nonneg _) zero_le_one
  have hA₀B := average_holderBound hK h0K hα hw₀ hwb₀ (hGj 2 (by norm_num))
  have hA₁B := average_holderBound hK h0K hα hw₁ hwb₁ (hGj 3 (by norm_num))
  have hA₂B := average_holderBound hK h0K hα hw₂ hwb₂ (hGj 4 le_rfl)
  have hA₀ (x : ℝ) (hx : x ∈ K) : HasDerivWithinAt A₀ (A₁ x) K x :=
    hasDerivWithinAt_average hK h0K hx zero_le_one hB₁ hα hw₀ ((hGj 3 (by norm_num)).continuousOn hα)
      hwb₀ (fun z hz => (hGder 2 (by norm_num) z hz).hasDerivWithinAt)
      (fun u hu v hv => hGinc 3 (by norm_num) u hu v hv)
  have hA₁ (x : ℝ) (hx : x ∈ K) : HasDerivWithinAt A₁ (A₂ x) K x :=
    hasDerivWithinAt_average hK h0K hx zero_le_one hB₁ hα hw₁ ((hGj 4 le_rfl).continuousOn hα)
      hwb₁ (fun z hz => (hGder 3 le_rfl z hz).hasDerivWithinAt)
      (fun u hu v hv => hGinc 4 le_rfl u hu v hv)
  have hgSq (y : ℝ) (hy : y ∈ I) : g (S y) = y ^ 2 := by
    change chartProfile c (X (S y)) = y ^ 2
    rw [hComp y hy]
    exact chartProfile_profile_eq_sq hδ y
  have hg0 : g 0 = 0 := by simpa only [hS0, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hgSq 0 h0
  have hg1 (x : ℝ) (hx : x ∈ K) : HasDerivAt g (gj 1 x) x := by
    simpa only [gj, iteratedDeriv_zero] using hGder 0 (by norm_num) x hx
  have hg'0 : gj 1 0 = 0 := by
    have h := (hg1 (S 0) (hMap h0)).comp_hasDerivWithinAt 0 (hS 0 h0)
    have hSquare : HasDerivWithinAt (fun y : ℝ => y ^ 2) 0 I 0 := by
      simpa using (hasDerivWithinAt_id (0 : ℝ) I).fun_pow 2
    have hUnique := uniqueDiffOn_Icc (by linarith : -d < d) 0 h0
    have hEq := ((h.congr_of_mem (fun y hy => (hgSq y hy).symm) h0).derivWithin hUnique).symm.trans
      (hSquare.derivWithin hUnique)
    change gj 1 (S 0) * S₁ 0 = 0 at hEq
    rw [hS0] at hEq
    exact (mul_eq_zero.mp hEq).resolve_right (hSlopePos 0 h0).ne'
  have hMono : StrictMonoOn S I := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun z hz => (hS z hz).continuousWithinAt)
    (fun z hz => (hS z (interior_subset hz)).mono interior_subset)
    fun z hz => hSlopePos z (interior_subset hz)
  have hFactor (y : ℝ) (hy : y ∈ I) (hy₀ : y ≠ 0) : A₀ (S y) = y ^ 2 / (S y) ^ 2 := by
    have hSy : S y ≠ 0 := fun he => hy₀ (hMono.injOn hy h0 (he.trans hS0.symm))
    have hSeg : uIcc 0 (S y) ⊆ K := by
      rw [← segment_eq_uIcc]
      exact hK.segment_subset h0K (hMap hy)
    have h := Prop01Local.quadratic_factor_eq_average (x := S y) hSy hg0 hg'0
      (fun z hz => hg1 z (hSeg hz)) (fun z hz => hGder 1 (by norm_num) z (hSeg hz))
      (((hGj 2 (by norm_num)).continuousOn hα).mono hSeg)
    rw [hgSq y hy] at h
    exact h.symm
  obtain ⟨hALower, hIdent⟩ := chart_factors_of_quadratic hd hA haMin hS0 hS hSlope
    (hA₀B.continuousOn hα) hFactor
  obtain ⟨hDchart, hD₂chart⟩ := hCharts hBox hA₀B hA₁B hA₂B hALower
  exact hInverse hd hMap hS (fun y hy => ⟨hSlopePos y hy, (hSlope y hy).2⟩)
    hA₀ hA₁ (fun x hx => hr.trans_le (hALower x hx)) hIdent hDchart hD₂chart

end

end DropFormation.Manuscript.S06.Prop01QuadraticChart
