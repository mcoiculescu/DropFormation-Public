import DropFormation.Definitions.ClosedPatchHolder
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A positive extension of the axial radius in Lemma B.1

An exponential quadratic on each exterior ray matches the value and the
first two derivatives at the adjacent endpoint. The resulting profile is
positive and twice continuously differentiable on the real line.
-/

namespace DropFormation.Manuscript.AppB.Lemma01ProfileExtension

open Filter Set
open scoped ContDiff Topology

noncomputable section

private def glueInterval (a b : ℝ) (l f r : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < a then l x else if b < x then r x else f x

private theorem glueInterval_eqOn_middle {a b : ℝ} (l f r : ℝ → ℝ) :
    EqOn (glueInterval a b l f r) f (Icc a b) := by
  intro x hx
  simp only [glueInterval, ite_eq_right (not_lt.mpr hx.1), ite_eq_right (not_lt.mpr hx.2)]

private theorem glueInterval_eqOn_left {a b : ℝ} {l f r : ℝ → ℝ}
    (hab : a < b) (ha : l a = f a) : EqOn (glueInterval a b l f r) l (Iic a) := by
  intro x hx
  rcases lt_or_eq_of_le (show x ≤ a from hx) with h | h
  · simp only [glueInterval, ite_eq_left h]
  · subst x
    exact (glueInterval_eqOn_middle l f r (left_mem_Icc.mpr hab.le)).trans ha.symm

private theorem glueInterval_eqOn_right {a b : ℝ} {l f r : ℝ → ℝ}
    (hab : a < b) (hb : r b = f b) : EqOn (glueInterval a b l f r) r (Ici b) := by
  intro x hx
  rcases lt_or_eq_of_le (show b ≤ x from hx) with h | h
  · simp only [glueInterval, ite_eq_right (not_lt.mpr (hab.le.trans h.le)), ite_eq_left h]
  · subst x
    exact (glueInterval_eqOn_middle l f r (right_mem_Icc.mpr hab.le)).trans hb.symm

private theorem endpoint_derivative_left {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hD : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) : HasDerivWithinAt f (g a) (Ici a) a := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hN : Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
  have hG : Tendsto g (𝓝[>] a) (𝓝 (g a)) :=
    (hg a ha).mono_left (nhdsWithin_le_of_mem (mem_of_superset hN Ioo_subset_Icc_self))
  have hEq : g =ᶠ[𝓝[>] a] (fun x => deriv f x) := by
    filter_upwards [hN] with x hx using (hD x hx).deriv.symm
  exact hasDerivWithinAt_Ici_of_tendsto_deriv (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
    ((hf a ha).mono Ioo_subset_Icc_self) hN (Tendsto.congr' hEq hG)

private theorem endpoint_derivative_right {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hD : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) : HasDerivWithinAt f (g b) (Iic b) b := by
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hN : Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
  have hG : Tendsto g (𝓝[<] b) (𝓝 (g b)) :=
    (hg b hb).mono_left (nhdsWithin_le_of_mem (mem_of_superset hN Ioo_subset_Icc_self))
  have hEq : g =ᶠ[𝓝[<] b] (fun x => deriv f x) := by
    filter_upwards [hN] with x hx using (hD x hx).deriv.symm
  exact hasDerivWithinAt_Iic_of_tendsto_deriv (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
    ((hf b hb).mono Ioo_subset_Icc_self) hN (Tendsto.congr' hEq hG)

private theorem hasDerivAt_glueInterval {a b : ℝ} {l l' f f' r r' : ℝ → ℝ}
    (hab : a < b) (hl : ∀ x, HasDerivAt l (l' x) x) (hr : ∀ x, HasDerivAt r (r' x) x)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hD : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (ha : l a = f a) (hb : r b = f b) (ha' : l' a = f' a) (hb' : r' b = f' b)
    (x : ℝ) : HasDerivAt (glueInterval a b l f r) (glueInterval a b l' f' r' x) x := by
  have hLeft : EqOn (glueInterval a b l f r) l (Iic a) := glueInterval_eqOn_left hab ha
  have hRight : EqOn (glueInterval a b l f r) r (Ici b) := glueInterval_eqOn_right hab hb
  have hMiddle := glueInterval_eqOn_middle (a := a) (b := b) l f r
  have hLeft' : EqOn (glueInterval a b l' f' r') l' (Iic a) := glueInterval_eqOn_left hab ha'
  have hRight' : EqOn (glueInterval a b l' f' r') r' (Ici b) := glueInterval_eqOn_right hab hb'
  have hMiddle' := glueInterval_eqOn_middle (a := a) (b := b) l' f' r'
  rcases lt_trichotomy x a with hxa | hxa | hax
  · rw [hLeft' hxa.le]
    apply (hl x).congr_of_eventuallyEq
    filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Iio a from hxa)] with y hy
    exact hLeft (Iio_subset_Iic_self hy)
  · subst x
    have haI : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    rw [hMiddle' haI]
    have hL : HasDerivWithinAt (glueInterval a b l f r) (f' a) (Iic a) a :=
      (((hl a).hasDerivWithinAt (s := Iic a)).congr_of_mem (fun _ hy => hLeft hy) self_mem_Iic).congr_deriv ha'
    have hR : HasDerivWithinAt (glueInterval a b l f r) (f' a) (Icc a b) a :=
      (endpoint_derivative_left hab hf hf' hD).congr_mono (fun _ hy => hMiddle hy) (hMiddle haI)
        (fun _ hy => hy.1)
    have hBoth := hL.union (hR.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab))
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hBoth
  · rcases lt_trichotomy x b with hxb | hxb | hbx
    · rw [hMiddle' (show x ∈ Icc a b from ⟨hax.le, hxb.le⟩)]
      apply (hD x ⟨hax, hxb⟩).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo a b from ⟨hax, hxb⟩)] with y hy
      exact hMiddle (Ioo_subset_Icc_self hy)
    · subst x
      have hbI : b ∈ Icc a b := right_mem_Icc.mpr hab.le
      rw [hMiddle' hbI]
      have hL : HasDerivWithinAt (glueInterval a b l f r) (f' b) (Icc a b) b :=
        (endpoint_derivative_right hab hf hf' hD).congr_mono (fun _ hy => hMiddle hy) (hMiddle hbI)
          (fun _ hy => hy.2)
      have hR : HasDerivWithinAt (glueInterval a b l f r) (f' b) (Ici b) b :=
        (((hr b).hasDerivWithinAt (s := Ici b)).congr_of_mem (fun _ hy => hRight hy) self_mem_Ici).congr_deriv hb'
      have hBoth := (hL.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)).union hR
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hBoth
    · rw [hRight' hbx.le]
      apply (hr x).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi b from hbx)] with y hy
      exact hRight (Ioi_subset_Ici_self hy)

private theorem continuous_glueInterval {a b : ℝ} {l f r : ℝ → ℝ} (hab : a < b)
    (hl : Continuous l) (hf : ContinuousOn f (Icc a b)) (hr : Continuous r)
    (ha : l a = f a) (hb : r b = f b) : Continuous (glueInterval a b l f r) := by
  have hLeft := (hl.continuousOn (s := Iic a)).congr (glueInterval_eqOn_left (r := r) hab ha)
  have hMiddle := hf.congr (glueInterval_eqOn_middle l f r)
  have hRight := (hr.continuousOn (s := Ici b)).congr (glueInterval_eqOn_right (l := l) hab hb)
  have hLM := hLeft.union_of_isClosed hMiddle isClosed_Iic isClosed_Icc
  rw [Iic_union_Icc_eq_Iic hab.le] at hLM
  have hAll := hLM.union_of_isClosed hRight isClosed_Iic isClosed_Ici
  rwa [Iic_union_Ici, continuousOn_univ] at hAll

private def exterior (x₀ v A B x : ℝ) : ℝ :=
  v * Real.exp (A * (x - x₀) + (B / 2) * (x - x₀) ^ 2)

private def exteriorDeriv (x₀ v A B x : ℝ) : ℝ :=
  exterior x₀ v A B x * (A + B * (x - x₀))

private def exteriorSecond (x₀ v A B x : ℝ) : ℝ :=
  exterior x₀ v A B x * ((A + B * (x - x₀)) ^ 2 + B)

private theorem hasDerivAt_exterior (x₀ v A B x : ℝ) :
    HasDerivAt (exterior x₀ v A B) (exteriorDeriv x₀ v A B x) x := by
  have hx : HasDerivAt (fun y : ℝ => y - x₀) 1 x := (hasDerivAt_id' x).sub_const x₀
  have hLinear := hx.const_mul A
  have hQuad := (hx.fun_pow 2).const_mul (B / 2)
  have hPoly : HasDerivAt (fun y : ℝ => A * (y - x₀) + (B / 2) * (y - x₀) ^ 2)
      (A + B * (x - x₀)) x :=
    (hLinear.fun_add hQuad).congr_deriv (by
      norm_num
      ring)
  unfold exteriorDeriv exterior
  rw [mul_assoc]
  exact hPoly.exp.const_mul v

private theorem hasDerivAt_exteriorDeriv (x₀ v A B x : ℝ) :
    HasDerivAt (exteriorDeriv x₀ v A B) (exteriorSecond x₀ v A B x) x := by
  have hLinear : HasDerivAt (fun y : ℝ => A + B * (y - x₀)) B x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const x₀).const_mul B).const_add A
  exact ((hasDerivAt_exterior x₀ v A B x).fun_mul hLinear).congr_deriv (by
    unfold exteriorSecond exteriorDeriv
    ring)

private theorem exterior_matches (x₀ v d e : ℝ) (hv : v ≠ 0) :
    exterior x₀ v (d / v) (e / v - (d / v) ^ 2) x₀ = v ∧
      exteriorDeriv x₀ v (d / v) (e / v - (d / v) ^ 2) x₀ = d ∧
      exteriorSecond x₀ v (d / v) (e / v - (d / v) ^ 2) x₀ = e := by
  refine ⟨?_, ?_, ?_⟩
  · simp [exterior]
  · simp only [exteriorDeriv, exterior, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, add_zero, Real.exp_zero, mul_one]
    field_simp [hv]
  · simp only [exteriorSecond, exterior, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, add_zero, Real.exp_zero, mul_one]
    field_simp [hv]
    ring

/-- Positive closed interval data with continuous first and second jets extend positively to `ℝ`. -/
theorem exists_positive_contDiff_two_extension {a b : ℝ} {f f₁ f₂ : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₂ : ContinuousOn f₂ (Icc a b)) (hPos : ∀ x ∈ Icc a b, 0 < f x)
    (hD : ∀ x ∈ Ioo a b, HasDerivAt f (f₁ x) x) (hD₁ : ∀ x ∈ Ioo a b, HasDerivAt f₁ (f₂ x) x) :
    ∃ H : ℝ → ℝ, ContDiff ℝ 2 H ∧ (∀ x, 0 < H x) ∧ EqOn H f (Icc a b) ∧
      EqOn (deriv H) f₁ (Icc a b) ∧ EqOn (deriv (deriv H)) f₂ (Icc a b) := by
  let A (z : ℝ) := f₁ z / f z
  let B (z : ℝ) := f₂ z / f z - A z ^ 2
  let E (z : ℝ) := exterior z (f z) (A z) (B z)
  let E₁ (z : ℝ) := exteriorDeriv z (f z) (A z) (B z)
  let E₂ (z : ℝ) := exteriorSecond z (f z) (A z) (B z)
  let H := glueInterval a b (E a) f (E b)
  let H₁ := glueInterval a b (E₁ a) f₁ (E₁ b)
  let H₂ := glueInterval a b (E₂ a) f₂ (E₂ b)
  have ha := hPos a (left_mem_Icc.mpr hab.le)
  have hb := hPos b (right_mem_Icc.mpr hab.le)
  obtain ⟨ha₀, ha₁, ha₂⟩ := exterior_matches a (f a) (f₁ a) (f₂ a) ha.ne'
  obtain ⟨hb₀, hb₁, hb₂⟩ := exterior_matches b (f b) (f₁ b) (f₂ b) hb.ne'
  have hH : ∀ x, HasDerivAt H (H₁ x) x :=
    hasDerivAt_glueInterval hab (hasDerivAt_exterior a (f a) (A a) (B a))
      (hasDerivAt_exterior b (f b) (A b) (B b)) hf hf₁ hD ha₀ hb₀ ha₁ hb₁
  have hH₁ : ∀ x, HasDerivAt H₁ (H₂ x) x :=
    hasDerivAt_glueInterval hab (hasDerivAt_exteriorDeriv a (f a) (A a) (B a))
      (hasDerivAt_exteriorDeriv b (f b) (A b) (B b)) hf₁ hf₂ hD₁ ha₁ hb₁ ha₂ hb₂
  have hEq : deriv H = H₁ := funext fun x => (hH x).deriv
  have hEq₁ : deriv H₁ = H₂ := funext fun x => (hH₁ x).deriv
  have hCont : Continuous H₂ := continuous_glueInterval hab
    (show Continuous (E₂ a) by unfold E₂ exteriorSecond exterior; fun_prop) hf₂
    (show Continuous (E₂ b) by unfold E₂ exteriorSecond exterior; fun_prop) ha₂ hb₂
  refine ⟨H, ?_, ?_, glueInterval_eqOn_middle (E a) f (E b), ?_, ?_⟩
  · rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, hEq, contDiff_one_iff_deriv, hEq₁]
    exact ⟨fun x => (hH x).differentiableAt, by simp,
      fun x => (hH₁ x).differentiableAt, hCont⟩
  · intro x
    by_cases hxa : x < a
    · have hL : H x = E a x := glueInterval_eqOn_left (r := E b) hab ha₀ hxa.le
      rw [hL]
      exact mul_pos ha (Real.exp_pos _)
    · by_cases hbx : b < x
      · have hR : H x = E b x := glueInterval_eqOn_right (l := E a) hab hb₀ hbx.le
        rw [hR]
        exact mul_pos hb (Real.exp_pos _)
      · have hx : x ∈ Icc a b := ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩
        have hM : H x = f x := glueInterval_eqOn_middle (E a) f (E b) hx
        rw [hM]
        exact hPos x hx
  · rw [hEq]
    exact glueInterval_eqOn_middle (E₁ a) f₁ (E₁ b)
  · rw [hEq, hEq₁]
    exact glueInterval_eqOn_middle (E₂ a) f₂ (E₂ b)

/-- The same extension with jets from the closed Hölder data of the radius profile. -/
theorem exists_positive_contDiff_two_extension_of_closedPatchJets {a b m : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (J : ClosedPatchJets (Ioo a b) f k) (hab : a < b) (hk : 2 ≤ k) (hm : 0 < m)
    (hLower : ∀ x ∈ Ioo a b, m ≤ f x) :
    ∃ H : ℝ → ℝ, ContDiff ℝ 2 H ∧ (∀ x, 0 < H x) ∧ EqOn H f (Ioo a b) ∧
      EqOn H (fun x => J.jet 0 x (fun _ => 1)) (Icc a b) ∧
      EqOn (deriv H) (fun x => J.jet 1 x (fun _ => 1)) (Icc a b) ∧
      EqOn (deriv (deriv H)) (fun x => J.jet 2 x (fun _ => 1)) (Icc a b) := by
  let g (j : ℕ) (x : ℝ) := J.jet j x (fun _ => 1)
  have hCont (j : ℕ) (hj : j ≤ 2) : ContinuousOn (g j) (closure (Ioo a b)) :=
    (J.continuous j (hj.trans hk)).eval_const (fun _ => 1)
  have hContClosed (j : ℕ) (hj : j ≤ 2) : ContinuousOn (g j) (Icc a b) := by
    rw [← closure_Ioo hab.ne]
    exact hCont j hj
  have hAgree (j : ℕ) (hj : j ≤ 2) : EqOn (g j) (iteratedDerivWithin j f (Ioo a b)) (Ioo a b) := by
    intro x hx
    change J.jet j x (fun _ => 1) = iteratedDerivWithin j f (Ioo a b) x
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, J.agree j (hj.trans hk) hx]
  have hZero : EqOn (g 0) f (Ioo a b) := by
    simpa only [iteratedDerivWithin_zero] using hAgree 0 (by decide)
  have hPos : ∀ x ∈ Icc a b, 0 < g 0 x := by
    intro x hx
    have hClosure : x ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    have hM : ∀ y ∈ Ioo a b, (fun _ : ℝ => m) y ≤ g 0 y := fun y hy =>
      (hLower y hy).trans_eq (hZero hy).symm
    exact hm.trans_le (le_on_closure hM continuous_const.continuousOn (hCont 0 (by decide)) hClosure)
  have hD (j : ℕ) (hj : j < 2) (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (g j) (g (j + 1) x) x := by
    have hN := J.isOpen.mem_nhds hx
    have hjk : j < k := hj.trans_le hk
    have hDiff := J.contDiffOn.differentiableOn_iteratedDerivWithin (m := j)
      (by exact_mod_cast hjk) J.isOpen.uniqueDiffOn x hx
    have hDer := hDiff.hasDerivWithinAt.hasDerivAt hN
    have hJet : derivWithin (iteratedDerivWithin j f (Ioo a b)) (Ioo a b) x = g (j + 1) x := by
      rw [← iteratedDerivWithin_succ]
      exact (hAgree (j + 1) (Nat.succ_le_of_lt hj) hx).symm
    apply (hDer.congr_deriv hJet).congr_of_eventuallyEq
    filter_upwards [hN] with y hy using hAgree j hj.le hy
  obtain ⟨H, hH, hHPos, hH₀, hH₁, hH₂⟩ := exists_positive_contDiff_two_extension hab
    (hContClosed 0 (by decide)) (hContClosed 1 (by decide)) (hContClosed 2 le_rfl)
    hPos (hD 0 (by decide)) (hD 1 (by decide))
  exact ⟨H, hH, hHPos, (hH₀.mono Ioo_subset_Icc_self).trans hZero, hH₀, hH₁, hH₂⟩

end

end DropFormation.Manuscript.AppB.Lemma01ProfileExtension
