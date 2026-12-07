import DropFormation.Manuscript.S06.Prop01HolderCalculus
import DropFormation.Manuscript.S06.Prop01Local
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The inverse chart in the local forcing estimate

The quadratic factor supplies the regular signed chart through the
minimum. Differentiating its inverse transfers the Hölder estimates
to the two derivatives of the chart used in the forcing.
-/

namespace DropFormation.Manuscript.S06.Prop01InverseHolder

open Set Filter Prop01HolderCalculus
open scoped Topology

noncomputable section

def rootSlope (a a₁ : ℝ → ℝ) (x : ℝ) : ℝ := a₁ x / (2 * Real.sqrt (a x))

def rootCurvature (a a₁ a₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a₂ x - 2 * rootSlope a a₁ x ^ 2) / (2 * Real.sqrt (a x))

def chart (a : ℝ → ℝ) (x : ℝ) : ℝ := x * Real.sqrt (a x)

def chartSlope (a a₁ : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (a x) + x * rootSlope a a₁ x

def chartCurvature (a a₁ a₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * rootSlope a a₁ x + x * rootCurvature a a₁ a₂ x

theorem hasDerivWithinAt_chart {K : Set ℝ} {a a₁ : ℝ → ℝ} {x : ℝ}
    (ha : HasDerivWithinAt a (a₁ x) K x) (hPos : 0 < a x) :
    HasDerivWithinAt (chart a) (chartSlope a a₁ x) K x := by
  change HasDerivWithinAt (fun y => y * Real.sqrt (a y))
    (Real.sqrt (a x) + x * (a₁ x / (2 * Real.sqrt (a x)))) K x
  simpa only [id_eq, one_mul] using
    (hasDerivWithinAt_id x K).fun_mul (ha.sqrt hPos.ne')

theorem hasDerivWithinAt_chartSlope {K : Set ℝ} {a a₁ a₂ : ℝ → ℝ} {x : ℝ}
    (ha : HasDerivWithinAt a (a₁ x) K x) (ha₁ : HasDerivWithinAt a₁ (a₂ x) K x)
    (hPos : 0 < a x) : HasDerivWithinAt (chartSlope a a₁) (chartCurvature a a₁ a₂ x) K x := by
  have hSqrt := ha.sqrt hPos.ne'
  have hs : Real.sqrt (a x) ≠ 0 := (Real.sqrt_pos.mpr hPos).ne'
  have hRootSlope : HasDerivWithinAt (rootSlope a a₁) (rootCurvature a a₁ a₂ x) K x := by
    refine (ha₁.div (hSqrt.const_mul 2) (mul_ne_zero (by norm_num) hs)).congr_deriv ?_
    dsimp [rootCurvature, rootSlope]
    field_simp [hs]
  have h := hSqrt.add ((hasDerivWithinAt_id x K).mul hRootSlope)
  change HasDerivWithinAt (chartSlope a a₁)
    (rootSlope a a₁ x + (1 * rootSlope a a₁ x + x * rootCurvature a a₁ a₂ x)) K x at h
  exact h.congr_deriv (by rw [chartCurvature]; ring)

theorem chart_slope_norm_le {D : Set ℝ} {S S₁ : ℝ → ℝ} {A : ℝ}
    (hD : Convex ℝ D) (hS : ∀ y ∈ D, HasDerivWithinAt S (S₁ y) D y)
    (hSlope : ∀ y ∈ D, 0 ≤ S₁ y ∧ S₁ y ≤ A) :
    ∀ x ∈ D, ∀ y ∈ D, |S y - S x| ≤ A * |y - x| :=
  abs_sub_le_of_derivative_bound hD hS fun y hy => by
    rw [abs_of_nonneg (hSlope y hy).1]
    exact (hSlope y hy).2

/-- The chart identity and the factor's lower bound include the centre. -/
theorem chart_factors_of_quadratic {d A a₁ : ℝ} (hd : 0 < d) (hA : 0 < A) (ha₁ : 0 < a₁)
    {S S₁ a : ℝ → ℝ} (hS₀ : S 0 = 0)
    (hS : ∀ y ∈ Icc (-d) d, HasDerivWithinAt S (S₁ y) (Icc (-d) d) y)
    (hSlope : ∀ y ∈ Icc (-d) d, a₁ ≤ S₁ y ∧ S₁ y ≤ A)
    (haCont : ContinuousOn a (S '' Icc (-d) d))
    (hFactor : ∀ y ∈ Icc (-d) d, y ≠ 0 → a (S y) = y ^ 2 / (S y) ^ 2) :
    (∀ x ∈ S '' Icc (-d) d, (A ^ 2)⁻¹ ≤ a x) ∧
      ∀ y ∈ Icc (-d) d, chart a (S y) = y := by
  let I : Set ℝ := Icc (-d) d
  have h0 : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr hd.le, hd.le⟩
  have hCont : ContinuousOn S I := fun y hy => (hS y hy).continuousWithinAt
  have hStrict : StrictMonoOn S I := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hCont
    (fun y hy => (hS y (interior_subset hy)).mono interior_subset)
    (fun y hy => ha₁.trans_le (hSlope y (interior_subset hy)).1)
  have hNonzero (y : ℝ) (hy : y ∈ I) (hy₀ : y ≠ 0) : S y ≠ 0 := by
    intro he
    apply hy₀ (hStrict.injOn hy h0 (he.trans hS₀.symm))
  have hAway (y : ℝ) (hy : y ∈ I) (hy₀ : y ≠ 0) : (A ^ 2)⁻¹ ≤ a (S y) := by
    have hSub : uIcc 0 y ⊆ I := uIcc_subset_Icc h0 hy
    rw [hFactor y hy hy₀]
    exact Prop01Local.quadratic_factor_lower_bound hA hS₀ (hNonzero y hy hy₀)
      (fun z hz => (hS z (hSub hz)).mono hSub) fun z hz => by
        rw [abs_of_pos (ha₁.trans_le (hSlope z (hSub hz)).1)]
        exact (hSlope z (hSub hz)).2
  have hCentre : (A ^ 2)⁻¹ ≤ a (S 0) := by
    have hNear : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hd) hd
    have hComp : ContinuousOn (a ∘ S) I := haCont.comp hCont fun y hy => mem_image_of_mem S hy
    have hT : Tendsto (a ∘ S) (𝓝[>] (0 : ℝ)) (𝓝 (a (S 0))) :=
      ((hComp 0 h0).continuousAt hNear).tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto hT
    have hNear' : I ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds hNear
    filter_upwards [hNear',
      self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with y hy hy₀
    exact hAway y hy (show 0 < y from hy₀).ne'
  have hBound (y : ℝ) (hy : y ∈ I) : (A ^ 2)⁻¹ ≤ a (S y) := by
    by_cases hy₀ : y = 0
    · simpa only [hy₀] using hCentre
    · exact hAway y hy hy₀
  refine ⟨?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    exact hBound y hy
  · intro y hy
    by_cases hy₀ : y = 0
    · simp only [hy₀, hS₀, chart, zero_mul]
    have ha₀ : 0 ≤ a (S y) := (inv_nonneg.mpr (sq_nonneg A)).trans (hBound y hy)
    have hSquared : (chart a (S y)) ^ 2 = y ^ 2 := by
      rw [chart, mul_pow, Real.sq_sqrt ha₀, hFactor y hy hy₀]
      field_simp [hNonzero y hy hy₀]
    by_cases hyPos : 0 ≤ y
    · have hSig := hStrict.monotoneOn h0 hy hyPos
      rw [hS₀] at hSig
      have hNonneg : 0 ≤ chart a (S y) := mul_nonneg hSig (Real.sqrt_nonneg _)
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hSquared).resolve_right (fun he => hy₀ (by linarith))
    · have hyNeg : y ≤ 0 := le_of_not_ge hyPos
      have hSig := hStrict.monotoneOn hy h0 hyNeg
      rw [hS₀] at hSig
      have hneg : chart a (S y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hSig (Real.sqrt_nonneg _)
      have h := (sq_eq_sq_iff_eq_or_eq_neg.mp hSquared)
      exact h.resolve_right (fun he => hy₀ (by linarith))

/-- The chain rule gives the inverse slope and its second derivative on the closed core. -/
theorem inverse_chart_derivatives {d A : ℝ} (hd : 0 < d)
    {S S₁ a a₁ a₂ : ℝ → ℝ} {K : Set ℝ}
    (hMap : MapsTo S (Icc (-d) d) K)
    (hS : ∀ y ∈ Icc (-d) d, HasDerivWithinAt S (S₁ y) (Icc (-d) d) y)
    (hSlope : ∀ y ∈ Icc (-d) d, 0 < S₁ y ∧ S₁ y ≤ A)
    (ha : ∀ x ∈ K, HasDerivWithinAt a (a₁ x) K x)
    (ha₁ : ∀ x ∈ K, HasDerivWithinAt a₁ (a₂ x) K x)
    (hPos : ∀ x ∈ K, 0 < a x)
    (hInv : ∀ y ∈ Icc (-d) d, chart a (S y) = y) :
    let S₂ := fun y => -(chartCurvature a a₁ a₂ (S y) * (S₁ y) ^ 3)
    (∀ y ∈ Icc (-d) d, S₁ y = (chartSlope a a₁ (S y))⁻¹ ∧ A⁻¹ ≤ chartSlope a a₁ (S y)) ∧
      ∀ y ∈ Icc (-d) d, HasDerivWithinAt S₁ (S₂ y) (Icc (-d) d) y := by
  let I : Set ℝ := Icc (-d) d
  let D := fun y => chartSlope a a₁ (S y)
  let D' := fun y => chartCurvature a a₁ a₂ (S y) * S₁ y
  have hUnique : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hDer (y : ℝ) (hy : y ∈ I) : HasDerivWithinAt D (D' y) I y :=
    (hasDerivWithinAt_chartSlope (ha (S y) (hMap hy)) (ha₁ (S y) (hMap hy))
      (hPos (S y) (hMap hy))).comp y (hS y hy) hMap
  have hOne (y : ℝ) (hy : y ∈ I) : D y * S₁ y = 1 := by
    have hChain : HasDerivWithinAt (fun z => chart a (S z)) (D y * S₁ y) I y :=
      (hasDerivWithinAt_chart (ha (S y) (hMap hy)) (hPos (S y) (hMap hy))).comp y (hS y hy) hMap
    have hId : HasDerivWithinAt id (D y * S₁ y) I y :=
      hChain.congr_of_mem (fun z hz => (hInv z hz).symm) hy
    exact (hId.derivWithin (hUnique y hy)).symm.trans
      ((hasDerivWithinAt_id y I).derivWithin (hUnique y hy))
  have hD (y : ℝ) (hy : y ∈ I) : D y = (S₁ y)⁻¹ := by
    rw [← one_div, eq_div_iff (hSlope y hy).1.ne']
    exact hOne y hy
  have hInverseSlope (y : ℝ) (hy : y ∈ I) : S₁ y = (D y)⁻¹ := by rw [hD y hy, inv_inv]
  refine ⟨?_, ?_⟩
  · intro y hy
    refine ⟨hInverseSlope y hy, ?_⟩
    change A⁻¹ ≤ D y
    rw [hD y hy]
    exact (inv_le_inv₀ ((hSlope y hy).1.trans_le (hSlope y hy).2) (hSlope y hy).1).2 (hSlope y hy).2
  · intro y hy
    have hD₀ : D y ≠ 0 := by rw [hD y hy]; exact inv_ne_zero (hSlope y hy).1.ne'
    have h := ((hDer y hy).inv hD₀).congr_of_mem (fun z hz => hInverseSlope z hz) hy
    refine h.congr_deriv ?_
    dsimp only [D']
    rw [hD y hy, inv_pow, div_inv_eq_mul]
    ring

/-- The first two derivatives of the regular signed chart are bounded in Hölder norm. -/
theorem exists_chart_derivative_holder_bound {α B r : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hB : 0 ≤ B) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : Set ℝ} {a a₁ a₂ : ℝ → ℝ}, K ⊆ Icc (-1 : ℝ) 1 →
      HolderBound K α B B a → HolderBound K α B B a₁ → HolderBound K α B B a₂ →
      (∀ x ∈ K, r ≤ a x) → HolderBound K α C C (chartSlope a a₁) ∧
        HolderBound K α C C (chartCurvature a a₁ a₂) := by
  let t : ℝ := 2 * Real.sqrt r
  let R : ℝ := Real.sqrt B + B / t
  let J : ℝ := t⁻¹ + (2 * R) / t ^ 2
  let P : ℝ := 2 * B * J
  let V : ℝ := 2 * P * P
  let Q : ℝ := 2 * (B + 2 * V) * J
  let Z : ℝ := 1 + (2 : ℝ) ^ (1 - α)
  let C₁ : ℝ := R + 2 * Z * P
  let C₂ : ℝ := 2 * P + 2 * Z * Q
  have ht : 0 < t := mul_pos (by norm_num) (Real.sqrt_pos.mpr hr)
  have hR : 0 ≤ R := add_nonneg (Real.sqrt_nonneg _) (div_nonneg hB ht.le)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro K a a₁ a₂ hK ha ha₁ ha₂ hLower
  have hRoot : HolderBound K α R R (fun x => Real.sqrt (a x)) := by
    refine (ha.sqrt_pos hr hLower).weaken ?_ ?_
    · exact le_add_of_nonneg_right (div_nonneg hB ht.le)
    · exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hDen : HolderBound K α (2 * R) (2 * R) (fun x => 2 * Real.sqrt (a x)) := by
    simpa only [abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] using hRoot.scale 2
  have hDenLower (x : ℝ) (hx : x ∈ K) : t ≤ 2 * Real.sqrt (a x) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hLower x hx)) (by norm_num)
  have hInv : HolderBound K α J J (fun x => (2 * Real.sqrt (a x))⁻¹) := by
    exact (hDen.inv_pos ht hDenLower).weaken (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (inv_nonneg.mpr ht.le))
  have hRoot₁ : HolderBound K α P P (rootSlope a a₁) := by
    change HolderBound K α P P (fun x => a₁ x / (2 * Real.sqrt (a x)))
    simpa only [P, div_eq_mul_inv] using ha₁.mul_same hInv
  have hSquare : HolderBound K α V V (fun x => rootSlope a a₁ x ^ 2) := by
    simpa only [V, pow_two] using hRoot₁.mul_same hRoot₁
  have hSquare₂ : HolderBound K α (2 * V) (2 * V) (fun x => 2 * rootSlope a a₁ x ^ 2) := by
    simpa only [abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] using hSquare.scale 2
  have hRoot₂ : HolderBound K α Q Q (rootCurvature a a₁ a₂) := by
    change HolderBound K α Q Q (fun x => (a₂ x - 2 * rootSlope a a₁ x ^ 2) / (2 * Real.sqrt (a x)))
    simpa only [Q, sub_eq_add_neg, div_eq_mul_inv] using
      (ha₂.add_same hSquare₂.neg).mul_same hInv
  have hId : HolderBound K α Z Z (fun x => x) := by
    have h := HolderBound.of_lipschitz hα₁ hα (zero_le_two : (0 : ℝ) ≤ 2)
      (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one : (0 : ℝ) ≤ 1)
      (f := fun x => x) (fun x hx => abs_le.mpr (hK hx))
      (fun _ _ _ _ => by rw [one_mul]) (fun x hx y hy => by
        have hx' := hK hx
        have hy' := hK hy
        apply abs_le.mpr
        constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2])
    refine h.weaken (le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num) _)) ?_
    dsimp only [Z]
    rw [one_mul]
    exact le_add_of_nonneg_left zero_le_one
  have hSlope : HolderBound K α C₁ C₁ (chartSlope a a₁) :=
    hRoot.add_same (hId.mul_same hRoot₁)
  have hTwo : HolderBound K α (2 * P) (2 * P) (fun x => 2 * rootSlope a a₁ x) := by
    simpa only [abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] using hRoot₁.scale 2
  have hCurvature : HolderBound K α C₂ C₂ (chartCurvature a a₁ a₂) :=
    hTwo.add_same (hId.mul_same hRoot₂)
  exact ⟨hSlope.weaken (le_add_of_nonneg_right hC₂) (le_add_of_nonneg_right hC₂),
    hCurvature.weaken (le_add_of_nonneg_left hC₁) (le_add_of_nonneg_left hC₁)⟩

/-- The regular inverse has uniformly Hölder first and second derivatives. -/
theorem exists_inverse_derivative_holder_bound {α A B : ℝ} (hα : 0 ≤ α)
    (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℝ}, 0 < d → ∀ {K : Set ℝ} {S S₁ a a₁ a₂ : ℝ → ℝ},
      MapsTo S (Icc (-d) d) K →
      (∀ y ∈ Icc (-d) d, HasDerivWithinAt S (S₁ y) (Icc (-d) d) y) →
      (∀ y ∈ Icc (-d) d, 0 < S₁ y ∧ S₁ y ≤ A) →
      (∀ x ∈ K, HasDerivWithinAt a (a₁ x) K x) →
      (∀ x ∈ K, HasDerivWithinAt a₁ (a₂ x) K x) → (∀ x ∈ K, 0 < a x) →
      (∀ y ∈ Icc (-d) d, chart a (S y) = y) →
      HolderBound K α B B (chartSlope a a₁) → HolderBound K α B B (chartCurvature a a₁ a₂) →
      ∃ S₂ : ℝ → ℝ, HolderBound (Icc (-d) d) α C C S₁ ∧
        HolderBound (Icc (-d) d) α C C S₂ ∧
        ∀ y ∈ Icc (-d) d, HasDerivWithinAt S₁ (S₂ y) (Icc (-d) d) y := by
  let R : ℝ := B + B * A ^ α
  let P : ℝ := A + R / (A⁻¹) ^ 2
  let V : ℝ := 2 * (2 * P * P) * P
  let C : ℝ := P + 2 * R * V
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro d hd K S S₁ a a₁ a₂ hMap hS hSl ha ha₁ hPos hInv hSlope hCurvature
  let I : Set ℝ := Icc (-d) d
  have hLip := chart_slope_norm_le (convex_Icc (-d) d) hS
    (fun y hy => ⟨(hSl y hy).1.le, (hSl y hy).2⟩)
  have hD (F : ℝ → ℝ) (hF : HolderBound K α B B F) : HolderBound I α R R (F ∘ S) :=
    (hF.comp hα hA.le hMap hLip).weaken (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left hB)
  obtain ⟨hLower, hS₂⟩ := inverse_chart_derivatives hd hMap hS hSl ha ha₁ hPos hInv
  have hS₁ : HolderBound I α P P S₁ := by
    have h := (hD _ hSlope).inv_pos (inv_pos.mpr hA) fun y hy => (hLower y hy).2
    have hBnd : HolderBound I α P P (fun y => (chartSlope a a₁ (S y))⁻¹) := by
      apply h.weaken
      · rw [inv_inv]
        exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left hA.le
    exact hBnd.congr fun y hy => (hLower y hy).1.symm
  have hCube : HolderBound I α V V (fun y => S₁ y ^ 3) := by
    simpa only [V, pow_succ', pow_zero, mul_one, mul_assoc] using (hS₁.mul_same hS₁).mul_same hS₁
  let S₂ := fun y => -(chartCurvature a a₁ a₂ (S y) * (S₁ y) ^ 3)
  have hSecond : HolderBound I α (2 * R * V) (2 * R * V) S₂ :=
    ((hD _ hCurvature).mul_same hCube).neg
  have hPX : P ≤ C := le_add_of_nonneg_right (by dsimp only [V]; positivity)
  have hVX : 2 * R * V ≤ C := le_add_of_nonneg_left hP
  exact ⟨S₂, hS₁.weaken hPX hPX, hSecond.weaken hVX hVX, hS₂⟩

end

end DropFormation.Manuscript.S06.Prop01InverseHolder
