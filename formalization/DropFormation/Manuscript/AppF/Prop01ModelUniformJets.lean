import DropFormation.Manuscript.AppF.Prop01ModelJets
import DropFormation.Manuscript.AppF.Prop01ModelRadiusJets

/-!
# Uniform model jets in Proposition F.1

The polynomial profile estimates give weighted derivatives of the smoothed
radius. The volume-label expansion transfers those bounds to the scaled
Eulerian derivatives and supplies the strict bootstrap margins.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Set
open scoped BigOperators

private theorem scaledEulerianJet_periodic (L : ℝ) (f : AddCircle L → ℝ) (j : ℕ) :
    Function.Periodic (scaledEulerianJet (liftCircle L f) j) L := by
  intro z
  change (liftCircle L f (z + L)) ^ (j - 1) * circleJet L j f (z + L) =
    (liftCircle L f z) ^ (j - 1) * circleJet L j f z
  rw [liftCircle_periodic f, circleJet_periodic L j f z]

private theorem modelRadius_uniform_upper (δ : ℝ) (hδ : 2 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ m : ℝ, 0 < m → m ≤ 1 →
      ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), liftCircle 1 (modelRadius m δ hδ) x ≤ R := by
  obtain ⟨c, C, hc, hC, hBound⟩ := modelRadius_rpow_bounds δ hδ
  have hδ₀ : 0 < δ := by linarith
  let R := (C * (3 / 2)) ^ (1 / δ)
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨R, hR, ?_⟩
  intro m hm hm₁ x hx
  have hG : (liftCircle 1 (modelRadius m δ hδ) x) ^ δ ≤ C * (3 / 2) :=
    (hBound m hm x hx).2.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.rpow_le_one hm.le hm₁ hδ₀.le, abs_le.mpr hx]) hC.le)
  have hRpow : R ^ δ = C * (3 / 2) := by
    dsimp only [R]
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hδ₀.ne', Real.rpow_one]
  by_contra! h
  have hlt := Real.rpow_lt_rpow hR.le h hδ₀
  rw [hRpow] at hlt
  exact hG.not_gt hlt

/-- Uniform Eulerian model jets follow from the weighted radius derivatives and the
inverse period bounds. The estimate holds on the whole axial covering space. -/
theorem modelGraph_scaled_jet_bound_of_radius_weighted
    (δ : ℝ) (hδ : 2 < δ) (hδ₃ : δ < 3) {L₁ : ℝ} (hL₁ : 0 < L₁) (k : ℕ)
    {A : ℝ} (hA : 0 ≤ A)
    (hRadius : ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
      ∀ i ≤ k, |iteratedDeriv i (liftCircle 1 (modelRadius m δ hδ)) x| ≤
        A * liftCircle 1 (modelRadius m δ hδ) x *
          (((liftCircle 1 (modelRadius m δ hδ) x) ^ δ)⁻¹) ^ i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m ε : ℝ) (hm : 0 < m) (_hm₁ : m ≤ 1) (hε : 0 < ε)
      (j : ℕ) (_hj : 0 < j) (_hjk : j ≤ k) (z : ℝ),
      let h := liftCircle (L₁ / ε) (modelGraph (div_pos hL₁ hε) hm δ hδ)
      |scaledEulerianJet h j z| ≤ C * (ε * (min 1 (h z)) ^ (3 - δ)) ^ j := by
  have hExponent : 0 ≤ 3 - δ := by linarith
  obtain ⟨R, hR, hRbound⟩ := modelRadius_uniform_upper δ hδ
  obtain ⟨cScale, CScale, hcScale, hCScale, hScale⟩ := model_inverse_neck_scale_bounds δ hδ hL₁
  let K := max 1 (R ^ (3 - δ))
  have hK₀ : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let D := fun j : ℕ => jetExpansionConstant A j * (CScale * K) ^ j
  have hD₀ (j : ℕ) : 0 ≤ D j := by
    dsimp [D, jetExpansionConstant]
    positivity
  let C := (∑ j ∈ Finset.range (k + 1), D j) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => hD₀ j) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro m ε hm hm₁ hε j hj hjk p
  dsimp only
  let L := L₁ / ε
  have hL : 0 < L := div_pos hL₁ hε
  let : Fact (0 < L) := ⟨hL⟩
  let G := modelRadius m δ hδ
  let hp := modelRadius_pos hm δ hδ
  let z := axialCoordinate hL G hp
  let H := modelGraph hL hm δ hδ
  let h := liftCircle L H
  let a := z (-(1 / 2 : ℝ))
  let t : ℝ := (AddCircle.equivIco L a (p : AddCircle L) : ℝ)
  have ht := (AddCircle.equivIco L a (p : AddCircle L)).property
  have htCircle : (t : AddCircle L) = (p : AddCircle L) := AddCircle.coe_equivIco
  have hUpper : z (1 / 2) = a + L := by
    simpa only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
      axialCoordinate_add_one hL G hp (-(1 / 2 : ℝ))
  let x := z.symm t
  have hx : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    have hBelow : z (-(1 / 2 : ℝ)) ≤ t := ht.1
    have hAbove : t ≤ z (1 / 2) := ht.2.le.trans_eq hUpper.symm
    exact ⟨by simpa only [OrderIso.symm_apply_apply] using z.symm.monotone hBelow,
      by simpa only [OrderIso.symm_apply_apply] using z.symm.monotone hAbove⟩
  have hPoint : z x = t := z.apply_symm_apply t
  have hRadiusEq : h t = h p := congrArg (H : AddCircle L → ℝ) htCircle
  have hJetEq : scaledEulerianJet h j t = scaledEulerianJet h j p := by
    let periodic := scaledEulerianJet_periodic L H j
    exact congrArg periodic.lift htCircle
  change |scaledEulerianJet h j p| ≤ C * (ε * (min 1 (h p)) ^ (3 - δ)) ^ j
  rw [← hJetEq, ← hRadiusEq, ← hPoint]
  have hGraph : h = graphLift hL G hp := liftCircle_graph hL G hp (contDiff_lift_modelRadius m δ hδ)
  rw [hGraph]
  let r := liftCircle 1 G x
  have hr : 0 < r := hp (x : AddCircle (1 : ℝ))
  have hrR : r ≤ R := hRbound m hm hm₁ x hx
  let S := volumePeriod L G
  have hS : 0 < S := volumePeriod_pos hL G hp
  have hScaleBound : S⁻¹ ≤ CScale * ε := by
    rw [← neckScale_ratio hS hm (δ := δ)]
    exact (hScale hm hm₁ hε).2.le
  have hHeightBound : r ^ (3 - δ) ≤ K * (min 1 r) ^ (3 - δ) := by
    by_cases hr₁ : r ≤ 1
    · rw [min_eq_right hr₁]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hr.le _) (le_max_left _ _)
    · rw [min_eq_left (le_of_not_ge hr₁), Real.one_rpow, mul_one]
      exact (Real.rpow_le_rpow hr.le hrR hExponent).trans (le_max_right _ _)
  have hSmall : S⁻¹ * r ^ (3 - δ) ≤ (CScale * K) * (ε * (min 1 r) ^ (3 - δ)) := by
    calc
      _ ≤ (CScale * ε) * (K * (min 1 r) ^ (3 - δ)) :=
        mul_le_mul hScaleBound hHeightBound (Real.rpow_nonneg hr.le _) (by positivity)
      _ = _ := by ring
  have hPointwise := abs_scaledEulerianJet_graphLift_le hL G hp
    (contDiff_lift_modelRadius m δ hδ) δ j hj x hA
    (fun i hi => hRadius m hm hm₁ x hx i (hi.trans hjk))
  have hCoeff : D j ≤ C :=
    (Finset.single_le_sum (fun i _ => hD₀ i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))).trans (le_add_of_nonneg_right zero_le_one)
  have hBase : 0 ≤ ε * (min 1 r) ^ (3 - δ) :=
    mul_nonneg hε.le (Real.rpow_nonneg (le_min zero_le_one hr.le) _)
  rw [graphLift_axialCoordinate hL G hp]
  calc
    _ ≤ jetExpansionConstant A j * (S⁻¹ * r ^ (3 - δ)) ^ j := hPointwise
    _ ≤ jetExpansionConstant A j * ((CScale * K) * (ε * (min 1 r) ^ (3 - δ))) ^ j :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hS.le) (Real.rpow_nonneg hr.le _)) hSmall _)
        (by unfold jetExpansionConstant; positivity)
    _ = D j * (ε * (min 1 r) ^ (3 - δ)) ^ j := by simp only [D, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (pow_nonneg hBase _)

/-- The model estimate in (boot:data-jets), with the stronger exponent equal
to the derivative order. -/
theorem modelGraph_scaled_jet_bound (δ : ℝ) (hδ : 2 < δ) (hδ₃ : δ < 3)
    {L₁ : ℝ} (hL₁ : 0 < L₁) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m ε : ℝ) (hm : 0 < m) (_hm₁ : m ≤ 1) (hε : 0 < ε)
      (j : ℕ) (_hj : 0 < j) (_hjk : j ≤ k) (z : ℝ),
        let h := liftCircle (L₁ / ε) (modelGraph (div_pos hL₁ hε) hm δ hδ)
        |scaledEulerianJet h j z| ≤ C * (ε * (min 1 (h z)) ^ (3 - δ)) ^ j := by
  obtain ⟨A, hA, hWeighted⟩ := canonical_modelRadius_weighted_jets δ hδ k
  exact modelGraph_scaled_jet_bound_of_radius_weighted δ hδ hδ₃ hL₁ k hA.le hWeighted

/-- The exponent of the initial jet condition through order eleven. -/
def initialJetExponent (κ : ℝ) (j : ℕ) : ℝ :=
  if j ≤ 5 then (j : ℝ) else κ

/-- A single strict initial jet bound holds through order eleven for the model,
uniformly in both (m) and (ε). -/
theorem modelGraph_strict_initial_jets (δ : ℝ) (hδ : 2 < δ) (hδ₃ : δ < 3)
    {L₁ κ : ℝ} (hL₁ : 0 < L₁) (hκ : κ ≤ 6) :
    ∃ B : ℝ, 0 < B ∧ ∀ (m ε : ℝ) (hm : 0 < m) (_hm₁ : m ≤ 1) (hε : 0 < ε)
      (_hε₁ : ε ≤ 1) (j : ℕ) (_hj : 0 < j) (_hjk : j ≤ 11) (z : ℝ),
        let h := liftCircle (L₁ / ε) (modelGraph (div_pos hL₁ hε) hm δ hδ)
        |scaledEulerianJet h j z| <
          B * (ε * (min 1 (h z)) ^ (3 - δ)) ^ initialJetExponent κ j := by
  obtain ⟨C, hC, hModel⟩ := modelGraph_scaled_jet_bound δ hδ hδ₃ hL₁ 11
  refine ⟨3 * C, by positivity, ?_⟩
  intro m ε hm hm₁ hε hε₁ j hj hjk z
  dsimp only
  let h := liftCircle (L₁ / ε) (modelGraph (div_pos hL₁ hε) hm δ hδ)
  let w := ε * (min 1 (h z)) ^ (3 - δ)
  have hh : 0 < h z := modelGraph_pos (div_pos hL₁ hε) hm δ hδ (z : AddCircle (L₁ / ε))
  have hBase : 0 < min 1 (h z) := lt_min zero_lt_one hh
  have hw : 0 < w := mul_pos hε (Real.rpow_pos_of_pos hBase _)
  have hw₁ : w ≤ 1 := by
    have hPow := Real.rpow_le_one hBase.le (min_le_left 1 (h z)) (sub_nonneg.mpr hδ₃.le)
    exact (mul_le_mul_of_nonneg_left hPow hε.le).trans (by simpa only [mul_one] using hε₁)
  have hOrder : initialJetExponent κ j ≤ (j : ℝ) := by
    unfold initialJetExponent
    split
    · exact le_rfl
    · have hNat : 6 ≤ j := by omega
      exact hκ.trans (by exact_mod_cast hNat)
  have hPower : w ^ j ≤ w ^ initialJetExponent κ j := by
    rw [← Real.rpow_natCast w j]
    exact Real.rpow_le_rpow_of_exponent_ge hw hw₁ hOrder
  calc
    |scaledEulerianJet h j z| ≤ C * w ^ j := hModel m ε hm hm₁ hε j hj hjk z
    _ ≤ C * w ^ initialJetExponent κ j := mul_le_mul_of_nonneg_left hPower hC.le
    _ < 3 * C * w ^ initialJetExponent κ j :=
      mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hw _)

end DropFormation.Manuscript.AppF.Prop01Model
