import DropFormation.Manuscript.AppF.Prop01ModelJets
import DropFormation.Manuscript.S02.Prop01Labels

/-!
# Initial jets in volume labels

In a volume label, the spatial derivative is the axial derivative times
the reciprocal section area. The first, fourth, and fifth initial jets
give the two differentiated bounds used in (boot:data-Da).
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Set

/-- Pullback of the axial radius by the inverse volume coordinate. -/
def initialLabelHeight (h z : ℝ → ℝ) (s : ℝ) : ℝ := h (z s)

/-- Pullback of the fourth scaled axial jet by the inverse volume coordinate. -/
def initialLabelFourthJet (h z : ℝ → ℝ) (s : ℝ) : ℝ :=
  scaledEulerianJet h 4 (z s)

theorem hasDerivAt_labelHeightRpow {h z : ℝ → ℝ} {δ s : ℝ}
    (hh : DifferentiableAt ℝ h (z s)) (hp : 0 < h (z s))
    (hz : HasDerivAt z ((h (z s) ^ (2 : ℕ))⁻¹) s) :
    HasDerivAt (fun u => initialLabelHeight h z u ^ δ)
      (δ * (initialLabelHeight h z s) ^ (δ - 3) * scaledEulerianJet h 1 (z s)) s := by
  let r := h (z s)
  have hH : HasDerivAt (fun u => h (z u)) (deriv h (z s) * (r ^ (2 : ℕ))⁻¹) s :=
    hh.hasDerivAt.comp s hz
  have hD := hH.rpow_const (p := δ) (Or.inl hp.ne')
  apply hD.congr_deriv
  have hPower : (r ^ (2 : ℕ))⁻¹ * r ^ (δ - 1) = r ^ (δ - 3) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_neg hp.le, ← Real.rpow_add hp]
    congr 1
    ring
  simp only [initialLabelHeight, scaledEulerianJet, Nat.reduceSub, pow_zero, one_mul, iteratedDeriv_one]
  change deriv h (z s) * (r ^ (2 : ℕ))⁻¹ * δ * r ^ (δ - 1) =
    δ * r ^ (δ - 3) * deriv h (z s)
  rw [← hPower]
  ring

theorem hasDerivAt_labelFourthJet {h z : ℝ → ℝ} {s : ℝ} (hh : ContDiff ℝ 5 h)
    (hp : 0 < h (z s)) (hz : HasDerivAt z ((h (z s) ^ (2 : ℕ))⁻¹) s) :
    HasDerivAt (initialLabelFourthJet h z)
      ((initialLabelHeight h z s ^ (3 : ℕ))⁻¹ *
        (3 * scaledEulerianJet h 1 (z s) * scaledEulerianJet h 4 (z s) +
          scaledEulerianJet h 5 (z s))) s := by
  let x := z s
  let r := h x
  have hFirst : HasDerivAt h (deriv h x) x :=
    (hh.differentiable (by norm_num) x).hasDerivAt
  have hFourth : HasDerivAt (iteratedDeriv 4 h) (iteratedDeriv 5 h x) x := by
    have hDerivFourth := (hh.differentiable_iteratedDeriv 4 (by norm_num) x).hasDerivAt
    exact hDerivFourth.congr_deriv (congrFun (iteratedDeriv_succ (n := 4) (f := h)) x).symm
  have hA : HasDerivAt (scaledEulerianJet h 4)
      (3 * r ^ (2 : ℕ) * deriv h x * iteratedDeriv 4 h x +
        r ^ (3 : ℕ) * iteratedDeriv 5 h x) x := by
    change HasDerivAt (fun u => h u ^ (3 : ℕ) * iteratedDeriv 4 h u) _ x
    exact (hFirst.pow 3).fun_mul hFourth
  have hComp : HasDerivAt (initialLabelFourthJet h z)
      ((3 * r ^ (2 : ℕ) * deriv h x * iteratedDeriv 4 h x +
        r ^ (3 : ℕ) * iteratedDeriv 5 h x) * (r ^ (2 : ℕ))⁻¹) s :=
    hA.comp s hz
  apply hComp.congr_deriv
  simp only [initialLabelHeight, scaledEulerianJet, Nat.reduceSub, iteratedDeriv_one,
    pow_zero, one_mul]
  change _ = (r ^ (3 : ℕ))⁻¹ *
    (3 * deriv h x * (r ^ (3 : ℕ) * iteratedDeriv 4 h x) +
      r ^ (4 : ℕ) * iteratedDeriv 5 h x)
  have hr : r ≠ 0 := hp.ne'
  field_simp [hr]

private theorem initial_weight_pow {ε r ω : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    (ε * r ^ ω) ^ j = ε ^ j * r ^ ((j : ℝ) * ω) := by
  rw [mul_pow, ← Real.rpow_natCast (r ^ ω) j, ← Real.rpow_mul hr, mul_comm ω]

/-- The first, fourth, and fifth data jets give exactly the derivative bounds
for the label height and fourth jet used in Proposition F.1. -/
theorem initialLabelJetBounds_of_dataJets {h z : ℝ → ℝ} {δ ε B : ℝ}
    (hh : ContDiff ℝ 5 h) (hp : ∀ x, 0 < h x) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hz : ∀ s, HasDerivAt z ((h (z s) ^ (2 : ℕ))⁻¹) s)
    (hJets : ∀ x : ℝ, ∀ j : ℕ, 0 < j → j ≤ 5 →
      |scaledEulerianJet h j x| ≤ B * (ε * (h x) ^ (3 - δ)) ^ j) :
    let H := initialLabelHeight h z
    let A₄ := initialLabelFourthJet h z
    Differentiable ℝ (fun s => H s ^ δ) ∧ Differentiable ℝ A₄ ∧
      (∀ s, |deriv (fun u => H u ^ δ) s| ≤ δ * B * ε) ∧
      (∀ s, |deriv A₄ s| ≤ (3 * B ^ (2 : ℕ) + B) * ε ^ (5 : ℕ) *
        (H s) ^ (5 * (3 - δ) - 3)) ∧
      ∀ s, |A₄ s| ≤ B * ε ^ (4 : ℕ) * (H s) ^ (4 * (3 - δ)) := by
  dsimp only
  let ω := 3 - δ
  have hPower (s : ℝ) := hasDerivAt_labelHeightRpow (δ := δ)
    (hh.differentiable (by norm_num) (z s)) (hp (z s)) (hz s)
  have hFourth (s : ℝ) := hasDerivAt_labelFourthJet hh (hp (z s)) (hz s)
  refine ⟨fun s => (hPower s).differentiableAt, fun s => (hFourth s).differentiableAt, ?_, ?_, ?_⟩
  · intro s
    let r := h (z s)
    have hr : 0 < r := hp (z s)
    have hFirst : |scaledEulerianJet h 1 (z s)| ≤ B * (ε * r ^ ω) := by
      simpa only [pow_one] using hJets (z s) 1 (by norm_num) (by norm_num)
    have hCombine : r ^ (δ - 3) * r ^ ω = 1 := by
      rw [← Real.rpow_add hr, show δ - 3 + ω = 0 by dsimp [ω]; ring, Real.rpow_zero]
    rw [(hPower s).deriv, abs_mul, abs_mul, abs_of_nonneg hδ]
    change δ * |r ^ (δ - 3)| * _ ≤ _
    rw [abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    calc
      _ ≤ (δ * r ^ (δ - 3)) * (B * (ε * r ^ ω)) :=
        mul_le_mul_of_nonneg_left hFirst (mul_nonneg hδ (Real.rpow_nonneg hr.le _))
      _ = δ * B * ε * (r ^ (δ - 3) * r ^ ω) := by ring
      _ = _ := by rw [hCombine, mul_one]
  · intro s
    let r := h (z s)
    let W := ε * r ^ ω
    have hr : 0 < r := hp (z s)
    have hW : 0 ≤ W := mul_nonneg hε (Real.rpow_nonneg hr.le _)
    have hFirst : |scaledEulerianJet h 1 (z s)| ≤ B * W := by
      simpa only [pow_one] using hJets (z s) 1 (by norm_num) (by norm_num)
    have hFour : |scaledEulerianJet h 4 (z s)| ≤ B * W ^ (4 : ℕ) :=
      hJets (z s) 4 (by norm_num) (by norm_num)
    have hFive : |scaledEulerianJet h 5 (z s)| ≤ B * W ^ (5 : ℕ) :=
      hJets (z s) 5 (by norm_num) (by norm_num)
    have hBound : |3 * scaledEulerianJet h 1 (z s) * scaledEulerianJet h 4 (z s) +
        scaledEulerianJet h 5 (z s)| ≤ (3 * B ^ (2 : ℕ) + B) * W ^ (5 : ℕ) := by
      calc
        _ ≤ 3 * |scaledEulerianJet h 1 (z s)| * |scaledEulerianJet h 4 (z s)| +
          |scaledEulerianJet h 5 (z s)| := by
            simpa only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))] using
              abs_add_le (3 * scaledEulerianJet h 1 (z s) * scaledEulerianJet h 4 (z s))
                (scaledEulerianJet h 5 (z s))
        _ ≤ (3 * (B * W)) * (B * W ^ (4 : ℕ)) + B * W ^ (5 : ℕ) :=
          add_le_add (mul_le_mul
            (mul_le_mul_of_nonneg_left hFirst (by norm_num)) hFour (abs_nonneg _) (by positivity)) hFive
        _ = _ := by ring
    have hInv : (r ^ (3 : ℕ))⁻¹ * r ^ ((5 : ℝ) * ω) = r ^ (5 * ω - 3) := by
      rw [← Real.rpow_natCast r 3, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
      congr 1
      ring
    rw [(hFourth s).deriv, abs_mul]
    change |(r ^ (3 : ℕ))⁻¹| * _ ≤ _
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
    change (r ^ (3 : ℕ))⁻¹ * _ ≤ (3 * B ^ (2 : ℕ) + B) * ε ^ (5 : ℕ) * r ^ (5 * ω - 3)
    calc
      _ ≤ (r ^ (3 : ℕ))⁻¹ * ((3 * B ^ (2 : ℕ) + B) * W ^ (5 : ℕ)) :=
        mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr (pow_nonneg hr.le _))
      _ = (3 * B ^ (2 : ℕ) + B) * ε ^ (5 : ℕ) * ((r ^ (3 : ℕ))⁻¹ * r ^ ((5 : ℝ) * ω)) := by
        rw [show W ^ (5 : ℕ) = ε ^ (5 : ℕ) * r ^ ((5 : ℝ) * ω) from initial_weight_pow hr.le 5]
        ring
      _ = _ := by rw [hInv]
  · intro s
    have h := hJets (z s) 4 (by norm_num) (by norm_num)
    rw [initial_weight_pow (hp (z s)).le, ← mul_assoc] at h
    exact h


open DropFormation.Manuscript.S02.Prop01Labels

/-- The initial period in the volume label of a positive physical radius. -/
def initialLabelPeriod {L : ℝ} (f : C(AddCircle L, ℝ)) : ℝ :=
  labelPeriod (fun x _ => liftCircle L f x) L 0

/-- The exact initial label coordinate from Proposition 2.1, anchored at zero. -/
def initialLabelIso {L : ℝ} (hL : 0 < L) (f : C(AddCircle L, ℝ))
    (hf : ∀ x, 0 < f x) : ℝ ≃o ℝ :=
  volumeLabelIso (h := fun x _ => liftCircle L f x) (Q := fun _ _ => 0)
    (z₀ := 0) (t₀ := 0) (t := 0)
    hL (f.continuous.comp (AddCircle.continuous_mk' L)) (fun x => hf (x : AddCircle L))
    (liftCircle_periodic f)

theorem initialLabelPeriod_pos {L : ℝ} (hL : 0 < L) (f : C(AddCircle L, ℝ))
    (hf : ∀ x, 0 < f x) : 0 < initialLabelPeriod f :=
  labelPeriod_pos (h := fun x _ => liftCircle L f x) (t := 0)
    hL (f.continuous.comp (AddCircle.continuous_mk' L))
    (fun x => hf (x : AddCircle L))

theorem hasDerivAt_initialLabelIso_symm {L : ℝ} (hL : 0 < L) (f : C(AddCircle L, ℝ))
    (hf : ∀ x, 0 < f x) (s : ℝ) :
    HasDerivAt (initialLabelIso hL f hf).symm ((liftCircle L f
      ((initialLabelIso hL f hf).symm s) ^ (2 : ℕ))⁻¹) s :=
  hasDerivAt_inverseVolumeLabel (h := fun x _ => liftCircle L f x) (Q := fun _ _ => 0)
    (z₀ := 0) (t₀ := 0) (t := 0)
    hL (f.continuous.comp (AddCircle.continuous_mk' L)) (fun x => hf (x : AddCircle L))
    (liftCircle_periodic f) s

theorem initialLabelIso_add_period {L : ℝ} (hL : 0 < L) (f : C(AddCircle L, ℝ))
    (hf : ∀ x, 0 < f x) (x : ℝ) :
    initialLabelIso hL f hf (x + L) = initialLabelIso hL f hf x + initialLabelPeriod f := by
  have hShift := volumeLabel_shift_int (h := fun z _ => liftCircle L f z)
    (Q := fun _ _ => 0) (z₀ := 0) (t₀ := 0) (z := x) (t := 0) 1
    (f.continuous.comp (AddCircle.continuous_mk' L)) (liftCircle_periodic f)
  change volumeLabel (fun z _ => liftCircle L f z) (fun _ _ => 0) 0 0 (x + L) 0 =
    volumeLabel (fun z _ => liftCircle L f z) (fun _ _ => 0) 0 0 x 0 + initialLabelPeriod f
  simpa only [initialLabelPeriod, Int.cast_one, one_mul] using hShift

theorem initialLabelIso_symm_add_period {L : ℝ} (hL : 0 < L) (f : C(AddCircle L, ℝ))
    (hf : ∀ x, 0 < f x) (s : ℝ) :
    (initialLabelIso hL f hf).symm (s + initialLabelPeriod f) =
      (initialLabelIso hL f hf).symm s + L := by
  let e := initialLabelIso hL f hf
  apply e.injective
  rw [e.apply_symm_apply, initialLabelIso_add_period, e.apply_symm_apply]

theorem initialLabelHeight_periodic {L : ℝ} (hL : 0 < L) (f : C(AddCircle L, ℝ))
    (hf : ∀ x, 0 < f x) :
    Function.Periodic (initialLabelHeight (liftCircle L f) (initialLabelIso hL f hf).symm)
      (initialLabelPeriod f) := by
  intro s
  simp only [initialLabelHeight, initialLabelIso_symm_add_period]
  exact liftCircle_periodic f _

theorem initialLabelFourthJet_periodic {L : ℝ} (hL : 0 < L) (f : C(AddCircle L, ℝ))
    (hf : ∀ x, 0 < f x) :
    Function.Periodic (initialLabelFourthJet (liftCircle L f) (initialLabelIso hL f hf).symm)
      (initialLabelPeriod f) := by
  intro s
  simp only [initialLabelFourthJet, initialLabelIso_symm_add_period]
  change
    liftCircle L f ((initialLabelIso hL f hf).symm s + L) ^ (4 - 1 : ℕ) *
      circleJet L 4 f ((initialLabelIso hL f hf).symm s + L) =
    liftCircle L f ((initialLabelIso hL f hf).symm s) ^ (4 - 1 : ℕ) *
      circleJet L 4 f ((initialLabelIso hL f hf).symm s)
  rw [liftCircle_periodic f, circleJet_periodic L 4 f]

end DropFormation.Manuscript.AppF.Prop01Model
