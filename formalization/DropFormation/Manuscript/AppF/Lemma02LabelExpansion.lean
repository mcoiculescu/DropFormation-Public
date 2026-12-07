import DropFormation.Manuscript.AppF.Lemma02NeckAlgebra
import DropFormation.Manuscript.AppF.Lemma02LabelJets

namespace DropFormation.Manuscript.AppF.Lemma02LabelExpansion

open Set Lemma02LabelJets Lemma02NeckAlgebra

noncomputable section

private def shapeWord (X : ℝ → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  let X₁ := iteratedDeriv 1 X s
  let X₂ := iteratedDeriv 2 X s
  let X₃ := iteratedDeriv 3 X s
  let X₄ := iteratedDeriv 4 X s
  let x := X s
  match j with
  | 0 => x
  | 1 => x ^ 2 * X₁
  | 2 => x ^ 4 * X₂ + 2 * x ^ 3 * X₁ ^ 2
  | 3 => x ^ 6 * X₃ + 8 * x ^ 5 * X₁ * X₂ + 6 * x ^ 4 * X₁ ^ 3
  | 4 => x ^ 8 * X₄ + 14 * x ^ 7 * X₁ * X₃ + 8 * x ^ 7 * X₂ ^ 2 +
       58 * x ^ 6 * X₁ ^ 2 * X₂ + 24 * x ^ 5 * X₁ ^ 4
  | _ => 0

private theorem shapeWord_succ {X : ℝ → ℝ} (hX : ContDiff ℝ 4 X) (j : ℕ)
    (hj : j < 4) : neckOperator X (shapeWord X j) = shapeWord X (j + 1) := by
  funext s
  have Hd (i : ℕ) (hi : i < 4) :
      HasDerivAt (iteratedDeriv i X) (iteratedDeriv (i+1) X s) s := by
    rw [iteratedDeriv_succ]
    exact (hX.differentiable_iteratedDeriv i (by exact_mod_cast hi) s).hasDerivAt
  have h0 : HasDerivAt X (iteratedDeriv 1 X s) s := by
    simpa only [iteratedDeriv_zero] using Hd 0 (by norm_num)
  have h1 := Hd 1 (by norm_num)
  have h2 := Hd 2 (by norm_num)
  have h3 := Hd 3 (by norm_num)
  have H₁ := (h0.pow 2).mul h1
  have H₂ := ((h0.pow 4).mul h2).add
    ((((h0.pow 3).mul (h1.pow 2))).const_mul 2)
  have H₃ :=
    (((h0.pow 6).mul h3).add ((((h0.pow 5).mul h1).mul h2).const_mul 8)).add
      (((h0.pow 4).mul (h1.pow 3)).const_mul 6)
  have h0Fun : shapeWord X 0 = X := rfl
  have h1Fun : shapeWord X 1 = X ^ 2 * iteratedDeriv 1 X := by
    funext y
    simp only [shapeWord, Pi.mul_apply, Pi.pow_apply]
  have h2Fun : shapeWord X 2 = X ^ 4 * iteratedDeriv 2 X +
      (fun y => 2 * (X ^ 3 * iteratedDeriv 1 X ^ 2) y) := by
    funext y
    simp only [shapeWord, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, mul_assoc]
  have h3Fun : shapeWord X 3 =
      (X ^ 6 * iteratedDeriv 3 X + fun y => 8 * (X ^ 5 * iteratedDeriv 1 X * iteratedDeriv 2 X) y) +
        (fun y => 6 * (X ^ 4 * iteratedDeriv 1 X ^ 3) y) := by
    funext y
    simp only [shapeWord, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, mul_assoc]
  interval_cases j
  · rw [neckOperator, h0Fun, ← iteratedDeriv_one]
    rfl
  · rw [neckOperator, h1Fun, H₁.deriv]
    simp only [shapeWord, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceSub]
    ring
  · rw [neckOperator, h2Fun, H₂.deriv]
    simp only [shapeWord, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceSub]
    ring
  · rw [neckOperator, h3Fun, H₃.deriv]
    simp only [shapeWord, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceSub]
    ring

theorem neckOperator_iterate_eq_shapeWord {X : ℝ → ℝ} (hX : ContDiff ℝ 4 X) :
    ∀ j : ℕ, j ≤ 4 → ((neckOperator X)^[j]) X = shapeWord X j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega), shapeWord_succ hX j (by omega)]

/-- The ordinary profile derivatives give the polynomial for the homogeneous
neck operator without assuming smoothness beyond order four. -/
theorem neckOperator_eq_jetPolynomial {X : ℝ → ℝ} (hX : ContDiff ℝ 4 X)
    (j : ℕ) (hj : 1 ≤ j) (hj₄ : j ≤ 4) (s : ℝ) :
    X s ^ (j - 1) * (((neckOperator X)^[j]) X) s =
      jetPolynomial j (X s) (fun i => iteratedDeriv (i.val + 1) X s) := by
  rw [neckOperator_iterate_eq_shapeWord hX j hj₄]
  interval_cases j <;> simp [shapeWord, jetPolynomial] <;> ring

/-- The normalized geometric jet estimate in Lemma F.2 follows from the
chart identities and the order-four ordinary shape-jet bounds. -/
theorem neck_bound_of_shapeDerivatives (C : ℝ) :
    ∃ N ≥ (1 : ℝ), ∀ {h z X : ℝ → ℝ} {S : Set ℝ} {m l : ℝ},
      IsOpen S → ContDiff ℝ 4 h → ContDiff ℝ 4 X → 0 < m → 0 < l →
      (∀ s ∈ S, 0 < X s) →
      (∀ s ∈ S, h (z s) = m * X s) →
      (∀ s ∈ S, HasDerivAt z (l / (m * X s)^2) s) →
      ∀ (j : ℕ) (s W : ℝ), 1 ≤ j → j ≤ 4 → s ∈ S → 0 < W →
      (∀ k : Fin 4, |iteratedDeriv (k.val+1) X s| ≤ C * X s / W ^ (k.val+1)) →
      |Lemma03.jet h j (z s)| ≤ N * ((h (z s)) ^ 3 / (l * W)) ^ j := by
  obtain ⟨N, hN, hBound⟩ := normalized_neck_bound_of_labelJets C
  refine ⟨N, hN, ?_⟩
  intro h z X S m l hS hh hX hm hl hXp hGraph hChart j s W hj hj₄ hs hW hShape
  have hJet := labelJet_eq hS hh hm hl hXp hGraph hChart hj hj₄ hs
  rw [neckOperator_eq_jetPolynomial hX j hj hj₄ s] at hJet
  rw [hGraph s hs]
  exact hBound j m l (X s) W (Lemma03.jet h j (z s))
    (fun i => iteratedDeriv (i.val+1) X s) hj hj₄ hm hl (hXp s hs) hW hShape hJet

end

end DropFormation.Manuscript.AppF.Lemma02LabelExpansion
