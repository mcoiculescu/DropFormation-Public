import DropFormation.Manuscript.AppA.Lemma05WallSeries
import DropFormation.Manuscript.S07.Lemma03DyadicSynthesis

/-!
# Hölder reconstruction of the flat traction correction

The high annuli use the split at frequency times separation equal to one.
The low annuli have a summable bound for both the suprema and the Lipschitz
constants. All derivatives and increments are taken on the physical domain.
-/

open Filter Set
open scoped ContDiff

namespace DropFormation.Manuscript.AppA.Lemma05WallHolder

open Lemma05WallSeries S07.Lemma03DyadicSynthesis

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem summable_norm_geometric {G : Type*} [NormedAddCommGroup G]
    {u : ℕ → G} {A q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hu : ∀ n, ‖u n‖ ≤ A * q ^ n) : Summable (fun n => ‖u n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu
    ((summable_geometric_of_lt_one hq hq₁).mul_left A)

private theorem norm_tsum_le_geometric {G : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    {u : ℕ → G} {A q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hu : ∀ n, ‖u n‖ ≤ A * q ^ n) : ‖∑' n, u n‖ ≤ A * (1 - q)⁻¹ := by
  have hGeo := (summable_geometric_of_lt_one hq hq₁).mul_left A
  have hSum := summable_norm_geometric hq hq₁ hu
  calc
    _ ≤ ∑' n, ‖u n‖ := norm_tsum_le_tsum_norm hSum
    _ ≤ ∑' n, A * q ^ n := hSum.tsum_le_tsum hu hGeo
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq₁]

private theorem min_two_distance_le_rpow {d β : ℝ} (hd : 0 ≤ d)
    (hβ : 0 < β) (hβ₁ : β < 1) : min 2 d ≤ 2 * d ^ β := by
  by_cases hd₁ : d ≤ 1
  · have hPow : d ≤ d ^ β := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hd hd₁ hβ.le hβ₁.le
    exact (min_le_right _ _).trans (by linarith [Real.rpow_nonneg hd β])
  · have hPow := Real.one_le_rpow (le_of_not_ge hd₁) hβ.le
    exact (min_le_left _ _).trans (by linarith)

private theorem norm_jet_sub_le {s : Set E} (hs : Convex ℝ s)
    (hsUnique : UniqueDiffOn ℝ s) {k : ℕ} {f : E → F}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f s) {D : ℝ}
    (hD : ∀ x ∈ s, ‖iteratedFDerivWithin ℝ (k + 1) f s x‖ ≤ D)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖iteratedFDerivWithin ℝ k f s x - iteratedFDerivWithin ℝ k f s y‖ ≤ D * dist x y := by
  rw [dist_eq_norm]
  apply hs.norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) _ _ hy hx
  · apply hf.differentiableOn_iteratedFDerivWithin _ hsUnique
    exact_mod_cast Nat.lt_succ_self k
  · intro z hz
    rw [norm_fderivWithin_iteratedFDerivWithin]
    exact hD z hz

variable [CompleteSpace F]

/-- The dyadic increment split yields the highest Hölder seminorm on a closed
convex domain, together with bounded derivatives through that order. -/
theorem holder_of_dyadic_blocks {s : Set E} (hs : Convex ℝ s)
    (hsUnique : UniqueDiffOn ℝ s) (k : ℕ) {β B D qLow : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hqLow : 0 ≤ qLow) (hqLow₁ : qLow < 1) (hi lo : ℕ → E → F)
    (hHi : ∀ n, ContDiffOn ℝ (k + 1 : ℕ) (hi n) s)
    (hLo : ∀ n, ContDiffOn ℝ (k + 1 : ℕ) (lo n) s)
    (hHijet : ∀ j ≤ k, ∀ n x, x ∈ s →
      ‖iteratedFDerivWithin ℝ j (hi n) s x‖ ≤ B * ((2 : ℝ) ^ (-β)) ^ n)
    (hHinext : ∀ n x, x ∈ s →
      ‖iteratedFDerivWithin ℝ (k + 1) (hi n) s x‖ ≤ B * ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n)
    (hLojet : ∀ j ≤ k + 1, ∀ n x, x ∈ s →
      ‖iteratedFDerivWithin ℝ j (lo n) s x‖ ≤ D * qLow ^ n) :
    let u := fun x => (∑' n, hi n x) + ∑' n, lo n x
    ContDiffOn ℝ k u s ∧
      (∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j u s x‖ ≤
        B * (1 - (2 : ℝ) ^ (-β))⁻¹ + D * (1 - qLow)⁻¹) ∧
      ∀ x ∈ s, ∀ y ∈ s, ‖iteratedFDerivWithin ℝ k u s x - iteratedFDerivWithin ℝ k u s y‖ ≤
        (2 * B * (((2 : ℝ) ^ (1 - β)) / ((2 : ℝ) ^ (1 - β) - 1) +
          (1 - (2 : ℝ) ^ (-β))⁻¹) + (2 * D) * (1 - qLow)⁻¹) * dist x y ^ β := by
  let q : ℝ := (2 : ℝ) ^ (-β)
  let v := fun x => ∑' n, hi n x
  let w := fun x => ∑' n, lo n x
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hβ)
  have hLowBound : ∀ j ≤ k, ∀ n x, x ∈ s →
      ‖iteratedFDerivWithin ℝ j (lo n) s x‖ ≤ D * qLow ^ n :=
    fun j hj => hLojet j (hj.trans (Nat.le_succ k))
  obtain ⟨hv, hvJet⟩ := contDiffOn_tsum_iteratedFDerivWithin hs hsUnique
    (fun n => (hHi n).of_le (by exact_mod_cast Nat.le_succ k))
    (M := fun _ n => B * q ^ n)
    (fun _ _ => (summable_geometric_of_lt_one hq hq₁).mul_left B) hHijet
  obtain ⟨hw, hwJet⟩ := contDiffOn_tsum_iteratedFDerivWithin hs hsUnique
    (fun n => (hLo n).of_le (by exact_mod_cast Nat.le_succ k))
    (M := fun _ n => D * qLow ^ n)
    (fun _ _ => (summable_geometric_of_lt_one hqLow hqLow₁).mul_left D) hLowBound
  have hSumJet {j : ℕ} (hj : j ≤ k) {x : E} (hx : x ∈ s) :
      iteratedFDerivWithin ℝ j (v + w) s x =
        (∑' n, iteratedFDerivWithin ℝ j (hi n) s x) +
          (∑' n, iteratedFDerivWithin ℝ j (lo n) s x) := by
    have hvx : ContDiffWithinAt ℝ j v s x := (hv x hx).of_le (by exact_mod_cast hj)
    have hwx : ContDiffWithinAt ℝ j w s x := (hw x hx).of_le (by exact_mod_cast hj)
    rw [iteratedFDerivWithin_add_apply hvx hwx hsUnique hx, hvJet j hj hx, hwJet j hj hx]
  change ContDiffOn ℝ k (v + w) s ∧ _
  refine ⟨hv.add hw, ?_, ?_⟩
  · intro j hj x hx
    change ‖iteratedFDerivWithin ℝ j (v + w) s x‖ ≤ _
    rw [hSumJet hj hx]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_tsum_le_geometric hq hq₁ (fun n => hHijet j hj n x hx))
      (norm_tsum_le_geometric hqLow hqLow₁ (fun n => hLowBound j hj n x hx)))
  · intro x hx y hy
    let d := dist x y
    let uHi (z : E) (n : ℕ) := iteratedFDerivWithin ℝ k (hi n) s z
    let uLo (z : E) (n : ℕ) := iteratedFDerivWithin ℝ k (lo n) s z
    have hHiInc (n : ℕ) : ‖uHi x n - uHi y n‖ ≤
        (2 * B) * (q ^ n * min 1 ((2 : ℝ) ^ n * d)) := by
      have hSmall := norm_jet_sub_le hs hsUnique (hHi n) (hHinext n) hx hy
      have hLarge : ‖uHi x n - uHi y n‖ ≤ 2 * B * q ^ n := by
        calc
          _ ≤ ‖uHi x n‖ + ‖uHi y n‖ := norm_sub_le _ _
          _ ≤ B * q ^ n + B * q ^ n :=
            add_le_add (hHijet k le_rfl n x hx) (hHijet k le_rfl n y hy)
          _ = _ := by ring
      rw [← mul_assoc, mul_min_of_nonneg _ _ (by positivity), mul_one]
      refine le_min hLarge (hSmall.trans ?_)
      dsimp [d]
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hB (pow_nonneg hq n))
        (pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) n)) (dist_nonneg : 0 ≤ dist x y)]
    have hHiSum := norm_tsum_sub_le_of_dyadic_increment hβ hβ₁ (d := d) dist_nonneg
      (show 0 ≤ 2 * B by positivity)
      (summable_norm_geometric hq hq₁ (fun n => hHijet k le_rfl n x hx))
      (summable_norm_geometric hq hq₁ (fun n => hHijet k le_rfl n y hy)) hHiInc
    have hLoInc (n : ℕ) : ‖uLo x n - uLo y n‖ ≤ ((2 * D) * d ^ β) * qLow ^ n := by
      have hSmall := norm_jet_sub_le hs hsUnique (hLo n) (hLojet (k + 1) le_rfl n) hx hy
      have hLarge : ‖uLo x n - uLo y n‖ ≤ (D * qLow ^ n) * 2 := by
        calc
          _ ≤ ‖uLo x n‖ + ‖uLo y n‖ := norm_sub_le _ _
          _ ≤ D * qLow ^ n + D * qLow ^ n :=
            add_le_add (hLowBound k le_rfl n x hx) (hLowBound k le_rfl n y hy)
          _ = _ := by ring
      calc
        _ ≤ (D * qLow ^ n) * min 2 d := by
          rw [mul_min_of_nonneg _ _ (by positivity)]
          exact le_min hLarge hSmall
        _ ≤ (D * qLow ^ n) * (2 * d ^ β) :=
          mul_le_mul_of_nonneg_left (min_two_distance_le_rpow dist_nonneg hβ hβ₁)
            (by positivity)
        _ = _ := by ring
    have hLoSum : ‖(∑' n, uLo x n) - (∑' n, uLo y n)‖ ≤
        (2 * D * d ^ β) * (1 - qLow)⁻¹ := by
      have hsx := summable_norm_geometric hqLow hqLow₁ (fun n => hLowBound k le_rfl n x hx)
      have hsy := summable_norm_geometric hqLow hqLow₁ (fun n => hLowBound k le_rfl n y hy)
      rw [← hsx.of_norm.tsum_sub hsy.of_norm]
      exact norm_tsum_le_geometric hqLow hqLow₁ hLoInc
    change ‖iteratedFDerivWithin ℝ k (v + w) s x - iteratedFDerivWithin ℝ k (v + w) s y‖ ≤ _
    rw [hSumJet le_rfl hx, hSumJet le_rfl hy]
    change ‖((∑' n, uHi x n) + ∑' n, uLo x n) -
        ((∑' n, uHi y n) + ∑' n, uLo y n)‖ ≤ _
    rw [show ((∑' n, uHi x n) + ∑' n, uLo x n) -
        ((∑' n, uHi y n) + ∑' n, uLo y n) =
        ((∑' n, uHi x n) - ∑' n, uHi y n) +
          ((∑' n, uLo x n) - ∑' n, uLo y n) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hHiSum hLoSum).trans_eq (by dsimp [d]; ring))

end

end DropFormation.Manuscript.AppA.Lemma05WallHolder
