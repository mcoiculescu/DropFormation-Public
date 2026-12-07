import DropFormation.Definitions.Geometry
import DropFormation.Manuscript.AppA.Lemma05CurvedFlattening

namespace DropFormation.Manuscript.AppA.Lemma05CurvedFlattening

open Set
open Lemma05Statement

/-- The squared area-factor difference is `HolderData` with a bound linear in
the `HolderData` budget of the slope difference. -/
theorem holderData_one_plus_norm_sq_diff
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (k : ℕ) (hConv : Convex ℝ U) {β B : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {ε : ℝ} (_hε : 0 ≤ ε) {f g : E → Transverse →L[ℝ] ℝ},
    HolderData U f k β B → HolderData U g k β B →
    HolderData U (f - g) k β ε →
    HolderData U (fun x => (1 + ‖f x‖ ^ 2) - (1 + ‖g x‖ ^ 2)) k β (C * B * ε) := by
  obtain ⟨Cbil, hCbil, hBil⟩ := holderData_bilinear (E := E) k
  refine ⟨4 * Cbil, by positivity, ?_⟩
  intro ε hε f g hf hg hdiff
  let e0 : Transverse := basis2 0
  let e1 : Transverse := basis2 1
  let ev0 : (Transverse →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e0
  let ev1 : (Transverse →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e1
  have hev0 : ‖ev0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    change |L e0| ≤ 1 * ‖L‖
    calc
      |L e0| = ‖L e0‖ := by simp
      _ ≤ ‖L‖ * ‖e0‖ := L.le_opNorm e0
      _ = ‖L‖ := by simp [e0, norm_basis2]
      _ = 1 * ‖L‖ := (one_mul _).symm
  have hev1 : ‖ev1‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    change |L e1| ≤ 1 * ‖L‖
    calc
      |L e1| = ‖L e1‖ := by simp
      _ ≤ ‖L‖ * ‖e1‖ := L.le_opNorm e1
      _ = ‖L‖ := by simp [e1, norm_basis2]
      _ = 1 * ‖L‖ := (one_mul _).symm
  have hdiff0 : HolderData U (fun x => ev0 ((f - g) x)) k β ε := by
    exact holderData_mono (holderData_compCLM ev0 hdiff)
      (by simpa only [one_mul] using mul_le_of_le_one_left (by positivity : 0 ≤ ε) hev0)
  have hdiff1 : HolderData U (fun x => ev1 ((f - g) x)) k β ε := by
    exact holderData_mono (holderData_compCLM ev1 hdiff)
      (by simpa only [one_mul] using mul_le_of_le_one_left (by positivity : 0 ≤ ε) hev1)
  have hsum : HolderData U (f + g) k β (B + B) := holderData_add hf hg
  have hsum0 : HolderData U (fun x => ev0 ((f + g) x)) k β (B + B) := by
    exact holderData_mono (holderData_compCLM ev0 hsum) (by simpa only [one_mul] using mul_le_of_le_one_left (by positivity : 0 ≤ B + B) hev0)
  have hsum1 : HolderData U (fun x => ev1 ((f + g) x)) k β (B + B) := by
    exact holderData_mono (holderData_compCLM ev1 hsum) (by simpa only [one_mul] using mul_le_of_le_one_left (by positivity : 0 ≤ B + B) hev1)
  let mulB : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hMulNorm : ∀ a b : ℝ, ‖mulB a b‖ ≤ 1 * ‖a‖ * ‖b‖ := by
    intro a b
    change ‖a * b‖ ≤ 1 * ‖a‖ * ‖b‖
    rw [one_mul, norm_mul]
  have hprod0 := hBil mulB 1 zero_le_one hMulNorm hConv hβ₀ hβ₁ hdiff0 hsum0
  have hprod1 := hBil mulB 1 zero_le_one hMulNorm hConv hβ₀ hβ₁ hdiff1 hsum1
  have hsumprod := holderData_add hprod0 hprod1
  have hEq : EqOn (fun x => mulB (ev0 ((f - g) x)) (ev0 ((f + g) x)) +
      mulB (ev1 ((f - g) x)) (ev1 ((f + g) x)))
      (fun x => (1 + ‖f x‖ ^ 2) - (1 + ‖g x‖ ^ 2)) U := by
    intro x _
    change ((f x) e0 - (g x) e0) * ((f x) e0 + (g x) e0) +
      ((f x) e1 - (g x) e1) * ((f x) e1 + (g x) e1) =
      (1 + ‖f x‖ ^ 2) - (1 + ‖g x‖ ^ 2)
    rw [(riesz_transverse (f x)).2, (riesz_transverse (g x)).2]
    dsimp [e0, e1]
    ring
  have hbound : (Cbil * 1 * ε * (B + B) + Cbil * 1 * ε * (B + B)) ≤
      (4 * Cbil) * B * ε := by
    apply le_of_eq
    ring
  have hmono := holderData_mono hsumprod hbound
  exact holderData_congr hEq hmono

/-- Square-root composition is Lipschitz in `HolderData` on functions bounded below by one.
The reciprocal of the sum of roots has a uniform Holder budget fixed by the common input budget. -/
theorem holderData_sqrt_diff_of_lower_one
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (k : ℕ) (hConv : Convex ℝ U) {β P : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hP : 0 ≤ P) :
    ∃ C ≥ 0, ∀ {D : ℝ} {p q : E → ℝ},
    HolderData U p k β P → HolderData U q k β P →
    (∀ x ∈ U, 1 ≤ p x) → (∀ x ∈ U, 1 ≤ q x) →
    HolderData U (p - q) k β D →
    HolderData U (fun x => Real.sqrt (p x) - Real.sqrt (q x)) k β (C * D) := by
  obtain ⟨Broot, hBroot, hSqrt⟩ := holderData_sqrt (E := E) k β 1 P hβ₀ hβ₁ zero_lt_one hP
  obtain ⟨Binv, hBinv, hInv⟩ := holderData_inv (E := E) k β 2 (2 * Broot)
    hβ₀ hβ₁ (by norm_num) (by positivity)
  obtain ⟨Cbil, hCbil, hBil⟩ := holderData_bilinear (E := E) k
  refine ⟨Cbil * Binv, by positivity, ?_⟩
  intro D p q hp hq hpLower hqLower hDiff
  have hrootP := hSqrt hConv hpLower hp
  have hrootQ := hSqrt hConv hqLower hq
  have hDen : HolderData U (fun x => Real.sqrt (p x) + Real.sqrt (q x)) k β (Broot + Broot) :=
    holderData_add hrootP hrootQ
  have hDenLower : ∀ x ∈ U, 2 ≤ Real.sqrt (p x) + Real.sqrt (q x) := by
    intro x hx
    have hp1 : 1 ≤ Real.sqrt (p x) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hpLower x hx)
    have hq1 : 1 ≤ Real.sqrt (q x) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hqLower x hx)
    linarith
  have hDen2 : HolderData U (fun x => Real.sqrt (p x) + Real.sqrt (q x)) k β (2 * Broot) :=
    holderData_mono hDen (by nlinarith [hBroot])
  have hDenInv := hInv hConv hDenLower hDen2
  let mulB : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hMulNorm : ∀ a b : ℝ, ‖mulB a b‖ ≤ 1 * ‖a‖ * ‖b‖ := by
    intro a b
    change ‖a * b‖ ≤ 1 * ‖a‖ * ‖b‖
    rw [one_mul, norm_mul]
  have hProd := hBil mulB 1 zero_le_one hMulNorm hConv hβ₀ hβ₁ hDiff hDenInv
  have hEq : EqOn (fun x => mulB (p x - q x) ((Real.sqrt (p x) + Real.sqrt (q x))⁻¹))
      (fun x => Real.sqrt (p x) - Real.sqrt (q x)) U := by
    intro x hx
    have hp0 : 0 ≤ p x := le_trans (by norm_num) (hpLower x hx)
    have hq0 : 0 ≤ q x := le_trans (by norm_num) (hqLower x hx)
    have hdenPos : 0 < Real.sqrt (p x) + Real.sqrt (q x) := by
      linarith [hDenLower x hx]
    change (p x - q x) * (Real.sqrt (p x) + Real.sqrt (q x))⁻¹ = _
    rw [← div_eq_mul_inv]
    have hSq : (Real.sqrt (p x) - Real.sqrt (q x)) *
        (Real.sqrt (p x) + Real.sqrt (q x)) = p x - q x := by
      nlinarith [Real.mul_self_sqrt hp0, Real.mul_self_sqrt hq0]
    exact (eq_div_of_mul_eq hdenPos.ne' hSq).symm
  have hBound : Cbil * 1 * D * Binv ≤ (Cbil * Binv) * D := by
    apply le_of_eq
    ring
  exact holderData_congr hEq (holderData_mono hProd hBound)

/-- Full `HolderData` convergence estimate for the normalized graph area density.
The constant depends on the common slope budget. -/
theorem holderData_area_density_diff
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (k : ℕ) (hConv : Convex ℝ U) (hU : IsOpen U) {β B : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {ε : ℝ} (_hε : 0 ≤ ε) {f g : E → Transverse →L[ℝ] ℝ},
    HolderData U f k β B → HolderData U g k β B →
    HolderData U (f - g) k β ε →
    HolderData U
      (fun x => Real.sqrt (1 + ‖f x‖ ^ 2) - Real.sqrt (1 + ‖g x‖ ^ 2))
      k β (C * ε) := by
  obtain ⟨Csq, hCsq, hSq⟩ := holderData_norm_sq (E := E) k hConv hβ₀ hβ₁
  let P := 1 + Csq * B ^ 2
  obtain ⟨Cdiff, hCdiff, hSqDiff⟩ := holderData_one_plus_norm_sq_diff k hConv hβ₀ hβ₁ hB
  obtain ⟨Croot, hCroot, hRoot⟩ := holderData_sqrt_diff_of_lower_one
    (E := E) k hConv hβ₀ hβ₁ (show 0 ≤ P by dsimp [P]; positivity)
  refine ⟨Croot * Cdiff * B, by positivity, ?_⟩
  intro ε hε f g hf hg hdiff
  have hSqF : HolderData U (fun x => ‖f x‖ ^ 2) k β (Csq * B ^ 2) := hSq hB hf
  have hSqG : HolderData U (fun x => ‖g x‖ ^ 2) k β (Csq * B ^ 2) := hSq hB hg
  have hp : HolderData U (fun x => 1 + ‖f x‖ ^ 2) k β P := by
    dsimp [P]
    exact holderData_congr (fun _ _ => rfl) (holderData_add
      (holderData_mono (holderData_const (E := E) hU (1 : ℝ) k) (le_of_eq norm_one)) hSqF)
  have hq : HolderData U (fun x => 1 + ‖g x‖ ^ 2) k β P := by
    dsimp [P]
    exact holderData_congr (fun _ _ => rfl) (holderData_add
      (holderData_mono (holderData_const (E := E) hU (1 : ℝ) k) (le_of_eq norm_one)) hSqG)
  have hpLower : ∀ x ∈ U, 1 ≤ 1 + ‖f x‖ ^ 2 := by intro x _; nlinarith [sq_nonneg (‖f x‖)]
  have hqLower : ∀ x ∈ U, 1 ≤ 1 + ‖g x‖ ^ 2 := by intro x _; nlinarith [sq_nonneg (‖g x‖)]
  have hRootDiff := hRoot hp hq hpLower hqLower (hSqDiff hε hf hg hdiff)
  have hbound : Croot * (Cdiff * B * ε) ≤ (Croot * Cdiff * B) * ε := by
    apply le_of_eq
    ring
  exact holderData_mono hRootDiff hbound

/-- Fixed-reference wall correction: changing both the area density and the wall
field costs linearly in their two small `HolderData` differences. -/
theorem holderData_fixed_reference_wall_error
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (k : ℕ) (hConv : Convex ℝ U) {β BA Bv : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hBA : 0 ≤ BA) (hBv : 0 ≤ Bv) :
    ∃ C ≥ 0, ∀ {εA εv : ℝ} (_hεA : 0 ≤ εA) (_hεv : 0 ≤ εv)
      {An Am : E → ℝ} {bn bm : E → Cartesian},
      HolderData U Am k β BA → (∀ x ∈ U, 1 ≤ Am x) →
      HolderData U bn k β Bv → HolderData U (An - Am) k β εA →
      HolderData U (bn - bm) k β εv →
      HolderData U (fun x => (An x / Am x) • bn x - bm x) k β (C * (εA + εv)) := by
  obtain ⟨Binv, hBinv, hInv⟩ := holderData_inv (E := E) k β 1 BA
    hβ₀ hβ₁ (by norm_num) hBA
  obtain ⟨Cbil, hCbil, hBil⟩ := holderData_bilinear (E := E) k
  refine ⟨Cbil * Cbil * Binv * Bv + 1, by positivity, ?_⟩
  intro εA εv hεA hεv An Am bn bm hAm hAmLower hbn hAdiff hbdiff
  have hAmInv := hInv hConv hAmLower hAm
  let mulB : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hMulNorm : ∀ a b : ℝ, ‖mulB a b‖ ≤ 1 * ‖a‖ * ‖b‖ := by
    intro a b
    change ‖a * b‖ ≤ 1 * ‖a‖ * ‖b‖
    rw [one_mul, norm_mul]
  have hratio : HolderData U (fun x => ((An - Am) x) * (Am x)⁻¹) k β
      (Cbil * 1 * εA * Binv) := by
    exact hBil mulB 1 zero_le_one hMulNorm hConv hβ₀ hβ₁ hAdiff hAmInv
  let smulB : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.lsmul ℝ ℝ
  have hSmulNorm : ∀ a v, ‖smulB a v‖ ≤ 1 * ‖a‖ * ‖v‖ := by
    intro a v
    change ‖a • v‖ ≤ 1 * ‖a‖ * ‖v‖
    rw [one_mul, norm_smul, Real.norm_eq_abs]
  have hCorrection : HolderData U (fun x => smulB (((An - Am) x) * (Am x)⁻¹) (bn x)) k β
      (Cbil * 1 * (Cbil * 1 * εA * Binv) * Bv) := by
    exact hBil smulB 1 zero_le_one hSmulNorm hConv hβ₀ hβ₁ hratio hbn
  have hsum := holderData_add hCorrection hbdiff
  have hEq : EqOn (fun x => smulB (((An - Am) x) * (Am x)⁻¹) (bn x) + (bn x - bm x))
      (fun x => (An x / Am x) • bn x - bm x) U := by
    intro x hx
    have hAmPos : 0 < Am x := lt_of_lt_of_le zero_lt_one (hAmLower x hx)
    have hAmNe : Am x ≠ 0 := hAmPos.ne'
    have hscalar : ((An x - Am x) * (Am x)⁻¹) + 1 = An x / Am x := by
      field_simp [hAmNe]
      ring
    change (((An x - Am x) * (Am x)⁻¹) • bn x) + (bn x - bm x) = _
    calc
      (((An x - Am x) * (Am x)⁻¹) • bn x) + (bn x - bm x)
          = ((((An x - Am x) * (Am x)⁻¹) + 1) • bn x) - bm x := by module
      _ = (An x / Am x) • bn x - bm x := by rw [hscalar]
  have hbound : Cbil * 1 * (Cbil * 1 * εA * Binv) * Bv + εv ≤
      (Cbil * Cbil * Binv * Bv + 1) * (εA + εv) := by
    have hCbil0 : 0 ≤ Cbil := hCbil
    have hBinv0 : 0 ≤ Binv := hBinv
    have hBv0 : 0 ≤ Bv := hBv
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hCbil0 hCbil0) hBinv0) hBv0,
      mul_nonneg hεA hCbil0, mul_nonneg hεv hCbil0]
  exact holderData_congr hEq (holderData_mono hsum hbound)

end DropFormation.Manuscript.AppA.Lemma05CurvedFlattening
