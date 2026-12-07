import DropFormation.Manuscript.AppB.WindowEnergy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Summation and absorption in the screened energy estimate

The tile weights are the suprema of the screening weight on the inner
intervals. The square sums first come from the overlap of the doubled
intervals. Cauchy–Schwarz then controls the mixed sum with the same weights.
-/

namespace DropFormation.Manuscript.AppB.ScreenedSummation

open Filter MeasureTheory Set
open scoped BigOperators Topology

private theorem summable_weighted_product {ι : Type*} {w X Y : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hX : ∀ j, 0 ≤ X j) (hY : ∀ j, 0 ≤ Y j)
    (hX₂ : Summable fun j => w j * X j ^ 2) (hY₂ : Summable fun j => w j * Y j ^ 2) :
    Summable fun j => w j * (X j * Y j) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hw j) (mul_nonneg (hX j) (hY j)))
    (fun j => ?_) (hX₂.add hY₂)
  rw [← mul_add]
  have hProduct := mul_nonneg (hX j) (hY j)
  have hYoung : X j * Y j ≤ X j ^ 2 + Y j ^ 2 := by
    nlinarith only [sq_nonneg (X j - Y j), hProduct]
  exact mul_le_mul_of_nonneg_left hYoung (hw j)

/-- Cauchy–Schwarz for the full weighted tile sum. -/
theorem weighted_product_tsum_le {ι : Type*} {w X Y : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hX : ∀ j, 0 ≤ X j) (hY : ∀ j, 0 ≤ Y j)
    (hX₂ : Summable fun j => w j * X j ^ 2) (hY₂ : Summable fun j => w j * Y j ^ 2) :
    (∑' j, w j * (X j * Y j)) ≤ Real.sqrt (∑' j, w j * X j ^ 2) *
      Real.sqrt (∑' j, w j * Y j ^ 2) := by
  have hMixed := (summable_weighted_product hw hX hY hX₂ hY₂).hasSum
  have hXLim := hX₂.hasSum
  have hYLim := hY₂.hasSum
  unfold HasSum at hMixed hXLim hYLim
  apply le_of_tendsto_of_tendsto' hMixed (hXLim.sqrt.mul hYLim.sqrt)
  intro s
  have hWeightSquare (W : ι → ℝ) (j : ι) : (Real.sqrt (w j) * W j) ^ 2 = w j * W j ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hw j)]
  have hWeightProduct (j : ι) : (Real.sqrt (w j) * X j) * (Real.sqrt (w j) * Y j) =
      w j * (X j * Y j) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw j)]
  simpa only [hWeightSquare, hWeightProduct] using Real.sum_mul_le_sqrt_mul_sqrt s
    (fun j => Real.sqrt (w j) * X j) (fun j => Real.sqrt (w j) * Y j)

/-- The local screened estimates and the squared overlap bounds imply the weak strain inequality. -/
theorem weakBound_of_tile_sums {ι : Type*} {w X Y contribution : ι → ℝ} {I J C K μ : ℝ}
    (hI : 0 ≤ I) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hw : ∀ j, 0 ≤ w j) (hX : ∀ j, 0 ≤ X j) (hY : ∀ j, 0 ≤ Y j)
    (hX₂ : Summable fun j => w j * X j ^ 2) (hY₂ : Summable fun j => w j * Y j ^ 2)
    (hXI : (∑' j, w j * X j ^ 2) ≤ K * I) (hYJ : (∑' j, w j * Y j ^ 2) ≤ K * J)
    (hSum : HasSum contribution (2 * I))
    (hLocal : ∀ j, contribution j ≤ C * w j * (X j * Y j + μ * X j * (X j + Y j))) :
    2 * I ≤ (C * K) * μ * I + (2 * C * K) * Real.sqrt (I * J) := by
  have hMixed := (summable_weighted_product hw hX hY hX₂ hY₂).hasSum
  have hMixedBound := weighted_product_tsum_le hw hX hY hX₂ hY₂
  have hXY : (∑' j, w j * (X j * Y j)) ≤ K * Real.sqrt (I * J) := by
    calc
      _ ≤ Real.sqrt (∑' j, w j * X j ^ 2) * Real.sqrt (∑' j, w j * Y j ^ 2) := hMixedBound
      _ ≤ Real.sqrt (K * I) * Real.sqrt (K * J) :=
        mul_le_mul (Real.sqrt_le_sqrt hXI) (Real.sqrt_le_sqrt hYJ)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = K * Real.sqrt (I * J) := by
        rw [Real.sqrt_mul hK, Real.sqrt_mul hK, mul_mul_mul_comm, Real.mul_self_sqrt hK,
          ← Real.sqrt_mul hI]
  have hBoundSum := (hX₂.hasSum.mul_left (C * μ)).add (hMixed.mul_left (C * (1 + μ)))
  have hBound : 2 * I ≤ C * μ * (∑' j, w j * X j ^ 2) +
      C * (1 + μ) * (∑' j, w j * (X j * Y j)) := by
    unfold HasSum at hSum hBoundSum
    apply le_of_tendsto_of_tendsto' hSum hBoundSum
    intro s
    apply Finset.sum_le_sum
    intro j _
    exact (hLocal j).trans_eq (by ring)
  calc
    2 * I ≤ C * μ * (∑' j, w j * X j ^ 2) +
        C * (1 + μ) * (∑' j, w j * (X j * Y j)) := hBound
    _ ≤ C * μ * (K * I) + C * (1 + μ) * (K * Real.sqrt (I * J)) :=
      add_le_add (mul_le_mul_of_nonneg_left hXI (mul_nonneg hC hμ₀))
        (mul_le_mul_of_nonneg_left hXY (mul_nonneg hC (by linarith)))
    _ ≤ (C * K) * μ * I + (2 * C * K) * Real.sqrt (I * J) := by
      have hCoeff : C * (1 + μ) ≤ 2 * C := by
        simpa only [mul_comm 2 C] using mul_le_mul_of_nonneg_left
          (show 1 + μ ≤ 2 by linarith) hC
      have hProduct := mul_le_mul_of_nonneg_right hCoeff (mul_nonneg hK (Real.sqrt_nonneg (I * J)))
      nlinarith only [hProduct]

/-- The manuscript's choice of screening rate absorbs the weak error. -/
theorem strainEnergy_le_of_tile_sums {ι : Type*} {w X Y contribution : ι → ℝ} {I J C K μ : ℝ}
    (hI : 0 ≤ I) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hμ₀ : 0 < μ) (hμ : μ ≤ min (1 / 400) (1 + C * K)⁻¹)
    (hw : ∀ j, 0 ≤ w j) (hX : ∀ j, 0 ≤ X j) (hY : ∀ j, 0 ≤ Y j)
    (hX₂ : Summable fun j => w j * X j ^ 2) (hY₂ : Summable fun j => w j * Y j ^ 2)
    (hXI : (∑' j, w j * X j ^ 2) ≤ K * I) (hYJ : (∑' j, w j * Y j ^ 2) ≤ K * J)
    (hSum : HasSum contribution (2 * I))
    (hLocal : ∀ j, contribution j ≤ C * w j * (X j * Y j + μ * X j * (X j + Y j))) :
    I ≤ (2 * C * K) ^ 2 * J := by
  have hμ₁ : μ ≤ 1 := (hμ.trans (min_le_left _ _)).trans (by norm_num)
  have hDenom : 0 < 1 + C * K := by positivity
  have hScreen : (C * K) * μ ≤ 1 := by
    have hRate : μ ≤ 1 / (1 + C * K) := by
      simpa only [one_div] using hμ.trans (min_le_right _ _)
    have hProduct := (le_div_iff₀ hDenom).mp hRate
    nlinarith only [hProduct, hμ₀]
  exact WindowEnergy.strainEnergy_le_of_weakBound hI hJ (by positivity) hScreen
    (weakBound_of_tile_sums hI hC hK hμ₀.le hμ₁ hw hX hY hX₂ hY₂ hXI hYJ hSum hLocal)

/-- Bounded overlap of doubled tiles controls the sum of weighted tile integrals. -/
theorem summable_and_tsum_le_of_weight_comparison_and_overlap {ι Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} {U : ι → Set Ω} {w : ι → ℝ} {ψ F : Ω → ℝ}
    {R : ℝ} {N : ℕ} (hR : 0 ≤ R) (hψ : ∀ x, 0 ≤ ψ x) (hF : ∀ x, 0 ≤ F x)
    (hw : ∀ j, 0 ≤ w j) (hU : ∀ j, MeasurableSet (U j))
    (hIntegrable : Integrable (fun x => ψ x * F x) ν)
    (hLocal : ∀ j, IntegrableOn F (U j) ν)
    (hCompare : ∀ j x, x ∈ U j → w j ≤ R * ψ x)
    (hOverlap : ∀ x (s : Finset ι), (∀ j ∈ s, x ∈ U j) → s.card ≤ N) :
    (Summable fun j => w j * (∫ x in U j, F x ∂ν)) ∧
    (∑' j, w j * (∫ x in U j, F x ∂ν)) ≤ ((N : ℝ) * R) * ∫ x, ψ x * F x ∂ν := by
  classical
  let piece (j : ι) := (U j).indicator fun x => w j * F x
  have hPiece (j : ι) : Integrable (piece j) ν :=
    (integrable_indicator_iff (hU j)).mpr ((hLocal j).const_mul (w j))
  have hEq (j : ι) : ∫ x, piece j x ∂ν = w j * (∫ x in U j, F x ∂ν) := by
    simp only [piece, integral_indicator (hU j), integral_const_mul]
  have hNonneg : ∀ j, 0 ≤ w j * (∫ x in U j, F x ∂ν) := fun j =>
    mul_nonneg (hw j) (integral_nonneg hF)
  have hFinite (s : Finset ι) : (∑ j ∈ s, w j * (∫ x in U j, F x ∂ν)) ≤
      ((N : ℝ) * R) * ∫ x, ψ x * F x ∂ν := by
    simp only [← hEq, ← integral_finsetSum s (fun j _ => hPiece j), ← integral_const_mul]
    apply integral_mono (integrable_finsetSum s (fun j _ => hPiece j))
      (hIntegrable.const_mul ((N : ℝ) * R))
    intro x
    let hit := s.filter fun j => x ∈ U j
    have hCount : (hit.card : ℝ) ≤ N := by
      exact_mod_cast hOverlap x hit (fun j hj => (Finset.mem_filter.mp hj).2)
    have hCut : (∑ j ∈ s, piece j x) = ∑ j ∈ hit, w j * F x := by
      dsimp only [hit]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hx : x ∈ U j <;> simp [piece, hx]
    calc
      _ = ∑ j ∈ hit, w j * F x := hCut
      _ ≤ ∑ _j ∈ hit, R * (ψ x * F x) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hCompare j x (Finset.mem_filter.mp hj).2) (hF x)
      _ = (hit.card : ℝ) * (R * (ψ x * F x)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) * R) * (ψ x * F x) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hCount (mul_nonneg hR (mul_nonneg (hψ x) (hF x)))
  exact ⟨summable_of_sum_le hNonneg hFinite, Real.tsum_le_of_sum_le hNonneg hFinite⟩

/-- The weak identity splits over the measurable partition by the inner tiles. -/
theorem hasSum_contribution_of_weak_identity {ι Ω Γ : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace Γ] {ν : Measure Ω} {σ : Measure Γ}
    {U : ι → Set Ω} {V : ι → Set Γ} {f P : Ω → ℝ} {g : Γ → ℝ} {I : ℝ}
    (hU : ∀ j, MeasurableSet (U j)) (hV : ∀ j, MeasurableSet (V j))
    (hPairU : Pairwise fun i j => Disjoint (U i) (U j))
    (hPairV : Pairwise fun i j => Disjoint (V i) (V j))
    (hCoverU : (⋃ j, U j) = univ) (hCoverV : (⋃ j, V j) = univ)
    (hf : Integrable f ν) (hg : Integrable g σ) (hP : Integrable P ν)
    (hEqual : 2 * I = (∫ x, f x ∂ν) - (∫ x, g x ∂σ) - (∫ x, P x ∂ν)) :
    HasSum (fun j => (∫ x in U j, f x ∂ν) - (∫ x in V j, g x ∂σ) -
      (∫ x in U j, P x ∂ν)) (2 * I) := by
  have hFsum := hasSum_integral_iUnion hU hPairU hf.integrableOn
  have hGsum := hasSum_integral_iUnion hV hPairV hg.integrableOn
  have hPsum := hasSum_integral_iUnion hU hPairU hP.integrableOn
  rw [hCoverU, setIntegral_univ] at hFsum hPsum
  rw [hCoverV, setIntegral_univ] at hGsum
  rw [hEqual]
  exact (hFsum.sub hGsum).sub hPsum

/-- The doubled-tile overlap bounds give the screened estimate with the local weak bounds. -/
theorem strainEnergy_le_of_doubled_overlap {ι Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {ν : Measure Ω} {σ : Measure Ξ}
    {D : ι → Set Ω} {E : ι → Set Ξ} {w contribution : ι → ℝ}
    {ψ F : Ω → ℝ} {φ G : Ξ → ℝ} {C R μ : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hμ₀ : 0 < μ)
    (hμ : μ ≤ min (1 / 400) (1 + C * ((N : ℝ) * R))⁻¹)
    (hw : ∀ j, 0 ≤ w j) (hψ : ∀ x, 0 ≤ ψ x) (hφ : ∀ x, 0 ≤ φ x)
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x)
    (hD : ∀ j, MeasurableSet (D j)) (hE : ∀ j, MeasurableSet (E j))
    (hIntF : Integrable (fun x => ψ x * F x) ν) (hIntG : Integrable (fun x => φ x * G x) σ)
    (hLocalF : ∀ j, IntegrableOn F (D j) ν) (hLocalG : ∀ j, IntegrableOn G (E j) σ)
    (hCompareF : ∀ j x, x ∈ D j → w j ≤ R * ψ x)
    (hCompareG : ∀ j x, x ∈ E j → w j ≤ R * φ x)
    (hOverlapF : ∀ x (s : Finset ι), (∀ j ∈ s, x ∈ D j) → s.card ≤ N)
    (hOverlapG : ∀ x (s : Finset ι), (∀ j ∈ s, x ∈ E j) → s.card ≤ N)
    (hSum : HasSum contribution (2 * ∫ x, ψ x * F x ∂ν))
    (hLocal : ∀ j, let X := Real.sqrt (∫ x in D j, F x ∂ν)
                   let Y := Real.sqrt (∫ x in E j, G x ∂σ)
                   contribution j ≤ C * w j * (X * Y + μ * X * (X + Y))) :
    (∫ x, ψ x * F x ∂ν) ≤ (2 * C * ((N : ℝ) * R)) ^ 2 * ∫ x, φ x * G x ∂σ := by
  let X (j : ι) := Real.sqrt (∫ x in D j, F x ∂ν)
  let Y (j : ι) := Real.sqrt (∫ x in E j, G x ∂σ)
  have hX₂ (j : ι) : X j ^ 2 = ∫ x in D j, F x ∂ν :=
    Real.sq_sqrt (integral_nonneg hF)
  have hY₂ (j : ι) : Y j ^ 2 = ∫ x in E j, G x ∂σ :=
    Real.sq_sqrt (integral_nonneg hG)
  obtain ⟨hXsum, hXbound⟩ := summable_and_tsum_le_of_weight_comparison_and_overlap hR hψ hF
    hw hD hIntF hLocalF hCompareF hOverlapF
  obtain ⟨hYsum, hYbound⟩ := summable_and_tsum_le_of_weight_comparison_and_overlap hR hφ hG
    hw hE hIntG hLocalG hCompareG hOverlapG
  exact strainEnergy_le_of_tile_sums (X := X) (Y := Y)
    (integral_nonneg fun x => mul_nonneg (hψ x) (hF x))
    (integral_nonneg fun x => mul_nonneg (hφ x) (hG x)) hC (mul_nonneg (Nat.cast_nonneg N) hR)
    hμ₀ hμ hw (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (by simpa only [hX₂] using hXsum) (by simpa only [hY₂] using hYsum)
    (by simpa only [hX₂] using hXbound) (by simpa only [hY₂] using hYbound) hSum
    (show ∀ j, contribution j ≤ C * w j * (X j * Y j + μ * X j * (X j + Y j)) from hLocal)

end DropFormation.Manuscript.AppB.ScreenedSummation
