import DropFormation.Manuscript.AppF.Lemma04LabelExpansion
import Mathlib.Tactic.Ring

/-!
# Natural differentiation under the inverse volume coordinate

The identity `Z' = (h ∘ Z)⁻²` converts the Eulerian weight `h` to the
label weight `(h ∘ Z)^3`. On open domains the conversion can be
iterated with one derivative of regularity lost at each step.
-/

open Filter Set
open scoped ContDiff Topology

namespace DropFormation.Manuscript.AppF.Lemma04NaturalPullback

open Lemma04LabelExpansion
open S05.Prop01WeightedEvaluation

theorem contDiffOn_iterateD {h f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {n j : ℕ} (hj : j ≤ n) (hh : ContDiffOn ℝ n h U) (hf : ContDiffOn ℝ n f U) :
    ContDiffOn ℝ (n - j : ℕ) (iterateD h j f) U := by
  induction j with
  | zero => simpa [iterateD] using hf
  | succ j ih =>
    let m := n - (j + 1)
    have hm : m ≤ n := Nat.sub_le _ _
    have hjm : m + 1 ≤ n - j := by dsimp [m]; omega
    have hd : ContDiffOn ℝ m (deriv (iterateD h j f)) U :=
      (ih (by omega)).deriv_of_isOpen hU (by exact_mod_cast hjm)
    have hHeight : ContDiffOn ℝ m h U := hh.of_le (by exact_mod_cast hm)
    exact hHeight.mul hd

theorem differentiableAt_iterateD {h f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {n j : ℕ} (hj : j < n) (hh : ContDiffOn ℝ n h U) (hf : ContDiffOn ℝ n f U)
    {z : ℝ} (hz : z ∈ U) : DifferentiableAt ℝ (iterateD h j f) z := by
  have hne : n - j ≠ 0 := (Nat.sub_pos_of_lt hj).ne'
  have hSmooth := contDiffOn_iterateD hU hj.le hh hf
  exact (hSmooth.differentiableOn (by exact_mod_cast hne) z hz).differentiableAt
    (hU.mem_nhds hz)

/-- Pullback by the inverse volume map commutes with natural derivatives. -/
theorem naturalPower_comp_eqOn {h f Z : ℝ → ℝ} {U I : Set ℝ}
    (hU : IsOpen U) (hI : IsOpen I) {n j : ℕ} (hj : j ≤ n)
    (hh : ContDiffOn ℝ n h U) (hf : ContDiffOn ℝ n f U)
    (hmap : MapsTo Z I U) (hnz : ∀ z ∈ U, h z ≠ 0)
    (hZ : ∀ s ∈ I, HasDerivAt Z ((h (Z s) ^ (2 : ℕ))⁻¹) s) :
    EqOn (naturalPower (h ∘ Z) (f ∘ Z) j) (iterateD h j f ∘ Z) I := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    have hPrev := ih (by omega)
    intro s hs
    have hEvent : naturalPower (h ∘ Z) (f ∘ Z) j =ᶠ[𝓝 s] (iterateD h j f ∘ Z) := by
      filter_upwards [hI.mem_nhds hs] with u hu using hPrev hu
    have hd := differentiableAt_iterateD hU (show j < n by omega) hh hf (hmap hs)
    have hDeriv := (hd.hasDerivAt.comp s (hZ s hs)).congr_of_eventuallyEq hEvent
    change h (Z s) ^ 3 * deriv (naturalPower (h ∘ Z) (f ∘ Z) j) s =
      h (Z s) * deriv (iterateD h j f) (Z s)
    rw [hDeriv.deriv]
    calc
      _ = h (Z s) * (h (Z s) ^ 2 * (h (Z s) ^ 2)⁻¹) *
          deriv (iterateD h j f) (Z s) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 (hnz (Z s) (hmap hs))), mul_one]

/-- The iterated Eulerian natural derivative is additive on smooth fields. -/
theorem iterateD_add_eqOn {h f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {n j : ℕ} (hj : j ≤ n) (hh : ContDiffOn ℝ n h U) (hf : ContDiffOn ℝ n f U)
    (hg : ContDiffOn ℝ n g U) :
    EqOn (iterateD h j (f + g)) (iterateD h j f + iterateD h j g) U := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    have hPrev := ih (by omega)
    intro z hz
    have hEvent : iterateD h j (f + g) =ᶠ[𝓝 z] (iterateD h j f + iterateD h j g) := by
      filter_upwards [hU.mem_nhds hz] with x hx using hPrev hx
    have hjn : j < n := by omega
    have hdf := differentiableAt_iterateD hU hjn hh hf hz
    have hdg := differentiableAt_iterateD hU hjn hh hg hz
    have hDeriv := (hdf.hasDerivAt.add hdg.hasDerivAt).congr_of_eventuallyEq hEvent
    change h z * deriv (iterateD h j (f + g)) z =
      h z * deriv (iterateD h j f) z + h z * deriv (iterateD h j g) z
    rw [hDeriv.deriv, mul_add]

end DropFormation.Manuscript.AppF.Lemma04NaturalPullback
