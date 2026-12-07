import DropFormation.Definitions.LineHolder
import DropFormation.Manuscript.AppD.Lemma02FrameCutoff

/-!
# The supported Hölder directions in Lemma D.2

The pointwise jet estimates enter the same supported normed space as the
fixed-force graph map. Its norm is the sum of the three derivative suprema
and the highest derivative's Hölder seminorm.
-/

namespace DropFormation.Manuscript.AppD.Lemma02FrameCutoff

open Filter Set AppC.Lemma06Cutoff
open scoped ContDiff Topology

private theorem HolderBounds.nonnegative {α C : ℝ} {f : ℝ → ℝ} (hf : HolderBounds α C f) :
    0 ≤ C := (abs_nonneg _).trans (hf.sup_bound 0 (by norm_num) 0)

/-- A supported raw function with the cutoff bounds defines an element
of the supported Hölder space. -/
noncomputable def HolderBounds.toSupported {α C M : ℝ} {f : ℝ → ℝ}
    (hf : HolderBounds α C f) (hs : ∀ x ∉ Icc (-M) M, f x = 0) :
    LineSupportedHolderProfile 2 α M :=
  ⟨LineHolderProfile.ofBounds (B := fun _ => C) hf.regularity hf.nonnegative
    hf.sup_bound hf.increment_bound, hs⟩

@[simp] theorem HolderBounds.toSupported_onReal {α C M : ℝ} {f : ℝ → ℝ}
    (hf : HolderBounds α C f) (hs : ∀ x ∉ Icc (-M) M, f x = 0) :
    (hf.toSupported hs).onReal = f := rfl

theorem HolderBounds.norm_toSupported_le {α C M : ℝ} {f : ℝ → ℝ}
    (hf : HolderBounds α C f) (hs : ∀ x ∉ Icc (-M) M, f x = 0) :
    ‖hf.toSupported hs‖ ≤ 4 * C := by
  change ‖LineHolderProfile.ofBounds (α := α) (B := fun _ => C) hf.regularity
    hf.nonnegative hf.sup_bound hf.increment_bound‖ ≤ _
  refine (LineHolderProfile.norm_ofBounds_le (B := fun _ => C) hf.regularity hf.nonnegative
    hf.sup_bound hf.increment_bound).trans_eq ?_
  norm_num [Finset.sum_const, nsmul_eq_mul]
  ring

private theorem onReal_injective {α M : ℝ} :
    Function.Injective (LineSupportedHolderProfile.onReal (k := 2) (α := α) (M := M)) := by
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  funext z
  refine Quotient.inductionOn z fun x => ?_
  exact congrFun h x

theorem localizedRadius_defect_eq_zero_of_outside {M : ℝ} {h : ℝ → ℝ} (hM : 0 < M)
    (hZero : h 0 = 1) {x : ℝ} (hx : M < |x|) :
    localizedRadius M h x - 1 = 0 := by
  rw [localizedRadius_eq_center hM h (by linarith only [hM, hx]), hZero, sub_self]

theorem iteratedDeriv_localizedRadius_eq_zero_of_outside {M : ℝ} {h : ℝ → ℝ} {j : ℕ} (hM : 0 < M)
    (hj : 1 ≤ j) {x : ℝ} (hx : M < |x|) :
    iteratedDeriv j (localizedRadius M h) x = 0 := by
  have hNear : {z : ℝ | M < |z|} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds hx
  have hEq : localizedRadius M h =ᶠ[𝓝 x] (fun _ : ℝ => h 0) := by
    filter_upwards [hNear] with z hz
    have hz' : M < |z| := hz
    exact localizedRadius_eq_center hM h (by linarith only [hM, hz'])
  rw [hEq.iteratedDeriv_eq j, iteratedDeriv_const, ite_eq_right (by omega : j ≠ 0)]

/-- The localized defect and each partition direction have the actual norm
bounds in the supported space used by Proposition C.1. -/
theorem exists_graded_frame_cutoff_profiles (C : ℝ) (hC : 0 ≤ C) :
    ∃ K > (0 : ℝ), ∀ {M u α D : ℝ} {h : ℝ → ℝ},
      16 ≤ M → 0 < u → u ≤ 1 → 0 ≤ α → α ≤ 1 → D * u ^ α ≤ 1 → h 0 = 1 →
      ContDiff ℝ (7 : ℕ) h →
      (∀ x, |x| ≤ M → ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j h x| ≤ C * u ^ j) →
      (∀ x, |x| ≤ M → ∀ j, 5 ≤ j → j ≤ 7 → |iteratedDeriv j h x| ≤ C * D * u ^ (4 + α)) →
      let b := localizedRadius M h
      let N := M / 16
      let P := LineSupportedHolderProfile 2 α (M + 1)
      ∃ w : P, w.onReal = (fun x => b x - 1) ∧ ‖w‖ ≤ K * (M * u) ∧
        ∀ i, 1 ≤ i → i ≤ 4 → ∃ v inner outer : P,
          v.onReal = iteratedDeriv i b ∧
          inner.onReal = (fun x => windowCutoff N x * iteratedDeriv i h x) ∧
          outer.onReal = (fun x => (1 - windowCutoff N x) * iteratedDeriv i b x) ∧
          v = inner + outer ∧ ‖v‖ ≤ K * (M * u) ∧ ‖inner‖ ≤ K * u ^ i ∧
          ‖outer‖ ≤ K * (M * u) ∧ (∀ x, |x| ≤ N / 2 → outer.onReal x = 0) := by
  obtain ⟨K, hK, hBounds⟩ := exists_graded_frame_cutoff_bounds C hC
  refine ⟨4 * K, by positivity, ?_⟩
  intro M u α D h hM hu₀ hu₁ hα₀ hα₁ hSmall hZero hh hLow hHigh
  let b := localizedRadius M h
  let N := M / 16
  let P := LineSupportedHolderProfile 2 α (M + 1)
  have hM₀ : 0 < M := by linarith only [hM]
  obtain ⟨hw, hDirections⟩ := hBounds hM hu₀ hu₁ hα₀ hα₁ hSmall hZero hh hLow hHigh
  have hOut (x : ℝ) (hx : x ∉ Icc (-(M + 1)) (M + 1)) : M < |x| := by
    have hAbs : M + 1 < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
    linarith only [hAbs]
  have hwSupport (x : ℝ) (hx : x ∉ Icc (-(M + 1)) (M + 1)) : b x - 1 = 0 :=
    localizedRadius_defect_eq_zero_of_outside hM₀ hZero (hOut x hx)
  let w : P := hw.toSupported hwSupport
  have hWnorm : ‖w‖ ≤ (4 * K) * (M * u) := by
    simpa only [mul_assoc] using hw.norm_toSupported_le hwSupport
  refine ⟨w, rfl, hWnorm, ?_⟩
  intro i hi hi₄
  obtain ⟨hv, hInner, hOuter, hInnerEq, hOutside⟩ := hDirections i hi hi₄
  have hSup (x : ℝ) (hx : x ∉ Icc (-(M + 1)) (M + 1)) : iteratedDeriv i b x = 0 :=
    iteratedDeriv_localizedRadius_eq_zero_of_outside hM₀ hi (hOut x hx)
  have hInnerSup (x : ℝ) (hx : x ∉ Icc (-(M + 1)) (M + 1)) :
      windowCutoff N x * iteratedDeriv i b x = 0 := by rw [hSup x hx, mul_zero]
  have hOuterSup (x : ℝ) (hx : x ∉ Icc (-(M + 1)) (M + 1)) :
      (1 - windowCutoff N x) * iteratedDeriv i b x = 0 := by rw [hSup x hx, mul_zero]
  let v : P := hv.toSupported hSup
  let inner : P := hInner.toSupported hInnerSup
  let outer : P := hOuter.toSupported hOuterSup
  have hSplit : v = inner + outer := by
    apply onReal_injective
    funext x
    change iteratedDeriv i b x =
      windowCutoff N x * iteratedDeriv i b x + (1 - windowCutoff N x) * iteratedDeriv i b x
    ring
  refine ⟨v, inner, outer, rfl, funext hInnerEq, rfl, hSplit, ?_, ?_, ?_, hOutside⟩
  · simpa only [mul_assoc] using hv.norm_toSupported_le hSup
  · simpa only [mul_assoc] using hInner.norm_toSupported_le hInnerSup
  · simpa only [mul_assoc] using hOuter.norm_toSupported_le hOuterSup

end DropFormation.Manuscript.AppD.Lemma02FrameCutoff
