import DropFormation.Manuscript.AppF.Prop01Model
import DropFormation.Manuscript.AppF.Prop01ProfileJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Weighted derivatives of the initial model radius

For the model in Proposition F.1, the center uses exact dilation of the
similarity profile. On the exterior part of the centered label interval,
the fixed cutoff stays away from zero. The derivative bounds for the
dilated profile and the cutoff then give the composition estimate.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open Filter Set
open scoped BigOperators ContDiff Topology

private theorem uniformBoundUpTo (k : ℕ) (P : ℕ → ℝ → Prop)
    (hmono : ∀ i {a b : ℝ}, a ≤ b → P i a → P i b)
    (h : ∀ i ≤ k, ∃ B : ℝ, 0 ≤ B ∧ P i B) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ k, P i B := by
  classical
  have hFin : ∀ j : Fin (k + 1), ∃ B : ℝ, 0 ≤ B ∧ P j.val B :=
    fun j => h j.val (Nat.le_of_lt_succ j.isLt)
  choose B hB hP using hFin
  have hsum : 0 ≤ ∑ j : Fin (k + 1), B j :=
    Finset.sum_nonneg fun j _ => hB j
  refine ⟨1 + ∑ j : Fin (k + 1), B j, by linarith, ?_⟩
  intro i hi
  let j : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have hj : B j ≤ ∑ l : Fin (k + 1), B l :=
    Finset.single_le_sum (fun l _ => hB l) (Finset.mem_univ j)
  exact hmono i (by linarith) (hP j)

/-- The fixed cutoff has uniformly bounded jets on the centered interval. -/
private theorem cutoff_jet_bound (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ k, ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      ‖iteratedFDeriv ℝ j initialCutoff x‖ ≤ B := by
  apply uniformBoundUpTo k
    (fun j B => ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖iteratedFDeriv ℝ j initialCutoff x‖ ≤ B)
  · exact fun _ _ _ hab H x hx => (H x hx).trans hab
  · intro j _
    have hcont := contDiff_initialCutoff.continuous_iteratedFDeriv
      (show (j : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω) by simp)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun x hx => (hB x hx).trans (le_max_right _ _)⟩

private def scaledProfile (m p : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  m * f (t / p)

private theorem iteratedDeriv_scaledProfile {f : ℝ → ℝ} {i : ℕ}
    (hf : ContDiff ℝ i f) (m p t : ℝ) :
    iteratedDeriv i (scaledProfile m p f) t =
      m * ((p⁻¹) ^ i * iteratedDeriv i f (t / p)) := by
  have hin : (fun v : ℝ => f (v / p)) = fun v => f (p⁻¹ * v) := by
    funext v
    rw [div_eq_mul_inv, mul_comm v]
  unfold scaledProfile
  rw [iteratedDeriv_const_mul_field (x := t) m (fun v => f (v / p)),
    hin, iteratedDeriv_comp_const_mul hf]
  simp only [div_eq_mul_inv, mul_comm t p⁻¹]

/-- Dilation transfers the profile weight from its argument to the original label. -/
private theorem scaledProfile_jet_bound {f : ℝ → ℝ} {i : ℕ} {m p A : ℝ}
    (hf : ContDiff ℝ i f) (hm : 0 < m) (hp : 0 < p) (t : ℝ)
    (hweight : |iteratedDeriv i f (t / p)| ≤ A * f (t / p) / (1 + |t / p|) ^ i) :
    |iteratedDeriv i (scaledProfile m p f) t| ≤
      A * scaledProfile m p f t * ((p + |t|)⁻¹) ^ i := by
  have hscale : p * (1 + |t / p|) = p + |t| := by
    rw [abs_div, abs_of_pos hp, mul_add, mul_one, ← mul_div_assoc,
      mul_div_cancel_left₀ _ hp.ne']
  rw [iteratedDeriv_scaledProfile hf, abs_mul, abs_of_pos hm, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) _)]
  calc
    _ ≤ m * (p⁻¹ ^ i * (A * f (t / p) / (1 + |t / p|) ^ i)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hweight (pow_nonneg (inv_nonneg.mpr hp.le) _)) hm.le
    _ = _ := by
      rw [← hscale, mul_inv_rev, mul_pow, scaledProfile]
      simp only [div_eq_mul_inv, inv_pow]
      ring

/-- The model has the weighted radius jet estimates from the exact profile estimates. -/
theorem modelRadius_weighted_jets (δ : ℝ) (hδ : 2 < δ) (k : ℕ)
    (hProfile : ∀ i ≤ k, ∃ D : ℝ, 0 < D ∧ ∀ y,
      |iteratedDeriv i (Similarity.profile δ hδ) y| ≤
        D * Similarity.profile δ hδ y / (1 + |y|) ^ i) :
    ∃ A : ℝ, 0 < A ∧ ∀ m : ℝ, 0 < m → m ≤ 1 →
      ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ i ≤ k,
        let G := liftCircle 1 (Prop01Model.modelRadius m δ hδ)
        |iteratedDeriv i G x| ≤ A * G x * (((G x) ^ δ)⁻¹) ^ i := by
  let f := Similarity.profile δ hδ
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f :=
    contDiff_iff_contDiffAt.mpr fun y => (Similarity.analyticAt_profile δ hδ y).contDiffAt
  obtain ⟨D, hD, hWeighted⟩ := uniformBoundUpTo k
    (fun i A => ∀ y, |iteratedDeriv i f y| ≤ A * f y / (1 + |y|) ^ i)
    (by
      intro i a b hab H y
      have hfy : 0 ≤ f y := zero_le_one.trans (Similarity.one_le_profile δ hδ y)
      exact (H y).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab hfy)
        (pow_nonneg (by positivity) _)))
    (by
      intro i hi
      obtain ⟨D, hD, H⟩ := hProfile i hi
      exact ⟨D, hD.le, H⟩)
  obtain ⟨B, hB, hCutoff⟩ := cutoff_jet_bound k
  obtain ⟨c, C, _hc, hC, hGrowth⟩ := Prop01Model.modelRadius_rpow_bounds δ hδ
  let U := 1 + 2 * C
  let Cₒ := ((k.factorial : ℕ) : ℝ) * D * (8 : ℝ) ^ k * B ^ k
  let A := (D + Cₒ) * U ^ k
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hCₒ : 0 ≤ Cₒ := by dsimp [Cₒ]; positivity
  have hInnerA : D * U ^ k ≤ A := by
    unfold A
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCₒ) (by positivity)
  have hOuterA : Cₒ * U ^ k ≤ A := by
    unfold A
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine ⟨A, (by dsimp [A]; positivity), ?_⟩
  intro m hm hm₁
  let p := m ^ δ
  let R := scaledProfile m p f
  let G := liftCircle 1 (Prop01Model.modelRadius m δ hδ)
  have hp : 0 < p := Real.rpow_pos_of_pos hm _
  have hp₁ : p ≤ 1 := Real.rpow_le_one hm.le hm₁ (by linarith)
  have hG (x : ℝ) : 0 < G x :=
    Prop01Model.modelRadius_pos hm δ hδ (x : AddCircle (1 : ℝ))
  have hR : ContDiff ℝ (↑(⊤ : ℕ∞)) R :=
    contDiff_const.mul (hf.comp (contDiff_id.div_const _))
  have hScaled (t : ℝ) (i : ℕ) (hi : i ≤ k) :
      |iteratedDeriv i R t| ≤ D * R t * ((p + |t|)⁻¹) ^ i :=
    scaledProfile_jet_bound (hf.of_le (by simp)) hm hp t (hWeighted i hi (t / p))
  have hNonneg : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ∀ i ≤ k,
      |iteratedDeriv i G x| ≤ A * G x * (((G x) ^ δ)⁻¹) ^ i := by
    intro x hx i hi
    have hGx : 0 < G x := hG x
    have hxCentered : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
      ⟨by linarith [hx.1], hx.2⟩
    have hxAbs : |x| ≤ (1 / 2 : ℝ) := abs_le.mpr hxCentered
    have hLift : G =ᶠ[𝓝 x] Prop01Model.rawRadius m δ hδ :=
      (continuous_abs.continuousAt.eventually_lt continuousAt_const
        (hxAbs.trans_lt (by norm_num : (1 / 2 : ℝ) < 3 / 4))).mono
        fun y hy => Prop01Model.lift_modelRadius_eq m δ hδ hy.le
    let W := (G x) ^ δ
    have hW : 0 < W := Real.rpow_pos_of_pos hGx _
    have hGrowthUpper : W ≤ C * (p + |x|) :=
      (hGrowth m hm x hxCentered).2
    have hWU : W ≤ U := by
      have hq₂ : p + |x| ≤ 2 := by linarith
      exact hGrowthUpper.trans ((mul_le_mul_of_nonneg_left hq₂ hC.le).trans
        (by dsimp [U]; linarith))
    by_cases hxInner : x < (1 / 8 : ℝ)
    · have hLocal : G =ᶠ[𝓝 x] R := hLift.trans
        ((continuous_abs.continuousAt.eventually_lt continuousAt_const
          (by rwa [abs_of_nonneg hx.1])).mono
          fun y hy => Prop01Model.rawRadius_inner m δ hδ hy.le)
      have hq : 0 < p + |x| := add_pos_of_pos_of_nonneg hp (abs_nonneg _)
      have hWq : W ≤ U * (p + |x|) :=
        hGrowthUpper.trans (mul_le_mul_of_nonneg_right (by dsimp [U]; linarith) hq.le)
      have hInv : (p + |x|)⁻¹ ≤ U * W⁻¹ := by
        rw [← div_eq_mul_inv]
        apply (le_div_iff₀ hW).mpr
        calc
          _ ≤ (p + |x|)⁻¹ * (U * (p + |x|)) :=
            mul_le_mul_of_nonneg_left hWq (inv_nonneg.mpr hq.le)
          _ = U := by
            rw [← mul_assoc, mul_comm (p + |x|)⁻¹ U, mul_assoc,
              inv_mul_cancel₀ hq.ne', mul_one]
      have hJet := hScaled x i hi
      rw [← hLocal.iteratedDeriv_eq i, ← hLocal.eq_of_nhds] at hJet
      calc
        _ ≤ D * G x * ((p + |x|)⁻¹) ^ i := hJet
        _ ≤ D * G x * (U * W⁻¹) ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hq.le) hInv i)
            (mul_nonneg hD₀.le hGx.le)
        _ = (D * U ^ i) * G x * (W⁻¹) ^ i := by rw [mul_pow]; ring
        _ ≤ A * G x * (W⁻¹) ^ i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU hi) (by positivity)).trans hInnerA)
              hGx.le) (by positivity)
    · have hxOuter : (1 / 8 : ℝ) ≤ x := le_of_not_gt hxInner
      have hxPos : 0 < x := (by norm_num : (0 : ℝ) < 1 / 8).trans_le hxOuter
      have hLocal : G =ᶠ[𝓝 x] (R ∘ initialCutoff) :=
        hLift.trans ((continuousAt_const.eventually_lt continuousAt_id hxPos).mono
          fun y hy => by
            change 0 < y at hy
            simp only [Prop01Model.rawRadius, Function.comp_apply, R,
              scaledProfile, f, p, abs_of_pos hy])
      have hFloor : (1 / 8 : ℝ) ≤ initialCutoff x := by
        rw [← initialCutoff_eq_self (x := (1 / 8 : ℝ)) le_rfl]
        exact monotone_initialCutoff hxOuter
      let q := p + |initialCutoff x|
      have hq : 0 < q := add_pos_of_pos_of_nonneg hp (abs_nonneg _)
      have hq₈ : (1 / 8 : ℝ) ≤ q := by
        dsimp [q]
        rw [abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 8).trans hFloor)]
        linarith
      have hInv : q⁻¹ ≤ (8 : ℝ) := by
        have h := (inv_le_inv₀ hq (by norm_num : (0 : ℝ) < 1 / 8)).mpr hq₈
        norm_num at h
        exact h
      have hOuterJet (j : ℕ) (hj : j ≤ i) :
          ‖iteratedFDeriv ℝ j R (initialCutoff x)‖ ≤ D * G x * (8 : ℝ) ^ k := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        have h := hScaled (initialCutoff x) j (hj.trans hi)
        have hRValue : R (initialCutoff x) = G x := hLocal.eq_of_nhds.symm
        rw [hRValue] at h
        exact h.trans (mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (inv_nonneg.mpr hq.le) hInv j).trans
            (pow_le_pow_right₀ (by norm_num) (hj.trans hi)))
          (mul_nonneg hD₀.le hGx.le))
      have hInnerJet (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ i) :
          ‖iteratedFDeriv ℝ j initialCutoff x‖ ≤ B ^ j := by
        refine (hCutoff j (hj.trans hi) x hx).trans ?_
        simpa only [pow_one] using pow_le_pow_right₀ hB hj₁
      have hComp := norm_iteratedFDeriv_comp_le hR contDiff_initialCutoff
        (show (i : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω) by simp) x hOuterJet hInnerJet
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
        ← hLocal.iteratedDeriv_eq i] at hComp
      have hFact : (i.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hi
      have hUnweighted : |iteratedDeriv i G x| ≤ Cₒ * G x := by
        calc
          _ ≤ (i.factorial : ℝ) * (D * G x * (8 : ℝ) ^ k) * B ^ i := hComp
          _ ≤ (k.factorial : ℝ) * (D * G x * (8 : ℝ) ^ k) * B ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_right hFact (by positivity))
              (pow_le_pow_right₀ hB hi) (by positivity) (by positivity)
          _ = _ := by dsimp [Cₒ]; ring
      have hCancel : W ^ i * (W⁻¹) ^ i = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hW.ne', one_pow]
      calc
        _ ≤ Cₒ * G x := hUnweighted
        _ = Cₒ * G x * W ^ i * (W⁻¹) ^ i := by
          rw [mul_assoc (Cₒ * G x), hCancel, mul_one]
        _ ≤ Cₒ * G x * U ^ k * (W⁻¹) ^ i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ hW.le hWU i).trans (pow_le_pow_right₀ hU hi))
              (mul_nonneg hCₒ hGx.le)) (by positivity)
        _ = (Cₒ * U ^ k) * G x * (W⁻¹) ^ i := by ring
        _ ≤ A * G x * (W⁻¹) ^ i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOuterA hGx.le)
            (by positivity)
  intro x hx i hi
  change |iteratedDeriv i G x| ≤ A * G x * (((G x) ^ δ)⁻¹) ^ i
  by_cases hx₀ : 0 ≤ x
  · exact hNonneg x ⟨hx₀, hx.2⟩ i hi
  · have hxNeg : -x ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hx.1]⟩
    have hEven : Function.Even G := Prop01Model.even_lift_modelRadius m δ hδ
    have hFn : (fun y => G (-y)) = G := funext hEven
    have hReflection : iteratedDeriv i G x = (-1 : ℝ) ^ i * iteratedDeriv i G (-x) := by
      simpa only [hFn, smul_eq_mul] using iteratedDeriv_comp_neg i G x
    rw [hReflection, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simpa only [hEven x] using hNonneg (-x) hxNeg i hi

/-- The weighted radius jets for the canonical similarity profile. -/
theorem canonical_modelRadius_weighted_jets (δ : ℝ) (hδ : 2 < δ) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ m : ℝ, 0 < m → m ≤ 1 →
      ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ i ≤ k,
        let G := liftCircle 1 (Prop01Model.modelRadius m δ hδ)
        |iteratedDeriv i G x| ≤ A * G x * (((G x) ^ δ)⁻¹) ^ i :=
  modelRadius_weighted_jets δ hδ k (fun i _ => profile_iteratedDeriv_bound δ hδ i)

end DropFormation.Manuscript.AppF
