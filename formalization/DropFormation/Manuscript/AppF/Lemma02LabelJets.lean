import DropFormation.Manuscript.AppF.Lemma03
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pullback of the Eulerian jets to a normalized neck

A label derivative in the normalized neck variable is the axial derivative
multiplied by the inverse square of the radius and by the label scale.
-/

namespace DropFormation.Manuscript.AppF.Lemma02LabelJets

open Set Filter
open scoped Topology

noncomputable section

/-- The normalized differential operator in the label-jet identity. -/
def neckOperator (X f : ℝ → ℝ) (s : ℝ) : ℝ :=
  X s ^ 2 * deriv f s

private theorem ordinaryJets_pullback {h z X : ℝ → ℝ} {S : Set ℝ} {m l : ℝ}
    (hS : IsOpen S) (hh : ContDiff ℝ 4 h) (hm : 0 < m) (hl : 0 < l)
    (hX : ∀ s ∈ S, 0 < X s)
    (hGraph : ∀ s ∈ S, h (z s) = m * X s)
    (hChart : ∀ s ∈ S, HasDerivAt z (l / (m * X s)^2) s) :
    ∀ j : ℕ, j ≤ 4 → ∀ s ∈ S,
      iteratedDeriv j h (z s) = m * (m ^ 2 / l) ^ j * ((neckOperator X)^[j]) X s := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    simpa only [iteratedDeriv_zero, Function.iterate_zero_apply, pow_zero, mul_one] using hGraph s hs
  | succ j ih =>
    intro hj s hs
    have hj' : j ≤ 4 := by omega
    have hjn : j < 4 := by omega
    have hR := hS.mem_nhds hs
    have hEq : (fun y => iteratedDeriv j h (z y)) =ᶠ[𝓝 s]
        (fun y => (m * (m ^ 2 / l)^j) * ((neckOperator X)^[j]) X y) :=
      (show ∀ᶠ y in 𝓝 s, y ∈ S from hR).mono (fun y hy => ih hj' y hy)
    have hOuter : HasDerivAt (iteratedDeriv j h) (iteratedDeriv (j + 1) h (z s)) (z s) := by
      rw [iteratedDeriv_succ]
      exact (hh.differentiable_iteratedDeriv j (by exact_mod_cast hjn) _).hasDerivAt
    have hComp := HasDerivAt.comp (h := z) s hOuter (hChart s hs)
    have hd := hEq.deriv_eq
    change deriv (iteratedDeriv j h ∘ z) s = _ at hd
    rw [hComp.deriv, deriv_const_mul_field] at hd
    have hX₀ := (hX s hs).ne'
    have hDen : 0 < (m * X s)^2 := pow_pos (mul_pos hm (hX s hs)) _
    have hRaw := (eq_div_iff (ne_of_gt (div_pos hl hDen))).2 hd
    rw [hRaw, Function.iterate_succ_apply', neckOperator, pow_succ (m ^ 2 / l) j]
    field_simp [hm.ne', hl.ne', hX₀]

/-- The pullback identity (boot:label-jets) on the normalized open neck.
The closed-arc statement follows when the chart and both sides extend continuously. -/
theorem labelJet_eq {h z X : ℝ → ℝ} {S : Set ℝ} {m l : ℝ}
    (hS : IsOpen S) (hh : ContDiff ℝ 4 h) (hm : 0 < m) (hl : 0 < l)
    (hX : ∀ s ∈ S, 0 < X s)
    (hGraph : ∀ s ∈ S, h (z s) = m * X s)
    (hChart : ∀ s ∈ S, HasDerivAt z (l / (m * X s)^2) s)
    {j : ℕ} (hj : 1 ≤ j) (hj₄ : j ≤ 4) {s : ℝ} (hs : s ∈ S) :
    Lemma03.jet h j (z s) =
      (m ^ 3 / l) ^ j * (X s ^ (j - 1) * ((neckOperator X)^[j]) X s) := by
  have h := ordinaryJets_pullback hS hh hm hl hX hGraph hChart j hj₄ s hs
  unfold Lemma03.jet
  rw [hGraph s hs, h, mul_pow, div_pow, div_pow, ← pow_mul, ← pow_mul]
  have hP : m ^ (j - 1) * m * m ^ (2 * j) = m ^ (3 * j) := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  rw [← hP]
  ring

end

end DropFormation.Manuscript.AppF.Lemma02LabelJets
