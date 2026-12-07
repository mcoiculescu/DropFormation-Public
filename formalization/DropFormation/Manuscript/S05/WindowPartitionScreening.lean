import DropFormation.Manuscript.AppD.Lemma02PartitionEstimates
import DropFormation.Manuscript.AppG.ExteriorShift
import DropFormation.Manuscript.S05.WindowGradedPowers
import DropFormation.Manuscript.S06.Prop01HolderCalculus

/-!
# Screened shape partitions in the moving window

Expanding a shape derivative in the inner and outer parts of each
direction gives one product of graded inner norms. Every other term has
a direction vanishing on the screening interval and uses Proposition
C.1(c). Summing on the central interval preserves both the supremum and
Hölder increment estimates.
-/

namespace DropFormation.Manuscript.S05.WindowPartitionScreening

open Set
open scoped BigOperators
open AppG.ExteriorShift (chainRemainder)
open AppG.ExteriorShiftPartitions
open S06.Prop01HolderCalculus (HolderBound)
open WindowGradedPowers

private theorem holderBound_uniform_finset_sum {ι : Type*} {I : Set ℝ} {σ B : ℝ} {f : ι → ℝ → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, HolderBound I σ B B (f i)) :
    HolderBound I σ ((s.card : ℝ) * B) ((s.card : ℝ) * B)
      (fun z => ∑ i ∈ s, f i z) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    holderBound_finset_sum s f (fun _ => B) h

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The sum of the inner and outer direction contributions to one
partition term. The operator norm and remote-direction hypotheses are
the two estimates of Proposition C.1 on the supported directions. -/
theorem holder_screenedPartitionTerm {m : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => X) Y)
    (evalX : ℝ → X →L[ℝ] ℝ) (evalY : ℝ → Y →L[ℝ] ℝ)
    (inner outer : Fin m → X) (weight : Fin m → ℕ)
    {I : Set ℝ} {σ u κ w A C P c d : ℝ}
    (hI : I ⊆ Icc (-(d / 2)) (d / 2))
    (hu : 0 < u) (huOne : u ≤ 1) (hκ : 0 ≤ κ) (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hOp : ‖D‖ ≤ P)
    (hEval : ∀ v : Y, HolderBound I σ (A * ‖v‖) (A * ‖v‖) (fun z => evalY z v))
    (hWeight : w ≤ ∑ i : Fin m, min (weight i : ℝ) κ)
    (hInner : ∀ i, ‖inner i‖ ≤ C * u ^ min (weight i : ℝ) κ)
    (hOuter : ∀ i, ‖outer i‖ ≤ C)
    (hZero : ∀ i, EqOn (fun z => evalX z (outer i)) (fun _ => 0) (Icc (-d) d))
    (hScreen : ∀ f : Fin m → X,
      (∃ i, EqOn (fun z => evalX z (f i)) (fun _ => 0) (Icc (-d) d)) →
      HolderBound (Icc (-(d / 2)) (d / 2)) σ
        (P * Real.exp (-c * d) * ∏ i, ‖f i‖)
        (P * Real.exp (-c * d) * ∏ i, ‖f i‖) (fun z => evalY z (D f))) :
    let B := (2 : ℝ) ^ m * (A * P * C ^ m * (u ^ w + Real.exp (-c * d)))
    HolderBound I σ B B (fun z => evalY z (D (inner + outer))) := by
  classical
  let E := Real.exp (-c * d)
  let B := A * P * C ^ m * (u ^ w + E)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hP₀ : 0 ≤ P := (norm_nonneg D).trans hOp
  have hPower₀ : 0 ≤ u ^ w := Real.rpow_nonneg hu.le _
  have hE₀ : 0 ≤ E := Real.exp_nonneg _
  have hInnerProduct : (∏ i, ‖inner i‖) ≤ C ^ m * u ^ w := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (gradedProduct_le (Finset.univ : Finset (Fin m)) weight (fun i => ‖inner i‖) hu huOne hC₀
        (fun i _ => norm_nonneg (inner i)) (fun i _ => hInner i) hWeight)
  have hInnerNorm (i : Fin m) : ‖inner i‖ ≤ C := by
    have hOne : u ^ min (weight i : ℝ) κ ≤ 1 := by
      rw [← Real.rpow_zero u]
      exact Real.rpow_le_rpow_of_exponent_ge hu huOne (le_min (Nat.cast_nonneg _) hκ)
    exact (hInner i).trans ((mul_le_mul_of_nonneg_left hOne hC₀).trans_eq (mul_one C))
  have hTerm (S : Finset (Fin m)) :
      HolderBound I σ B B (fun z => evalY z (D (S.piecewise inner outer))) := by
    rcases eq_or_ne S Finset.univ with rfl | hS
    · have hNorm : ‖D inner‖ ≤ P * (C ^ m * u ^ w) :=
        (D.le_opNorm inner).trans
          (mul_le_mul hOp hInnerProduct (Finset.prod_nonneg fun _ _ => norm_nonneg _) hP₀)
      have hBound : A * ‖D inner‖ ≤ B := by
        calc
          _ ≤ A * (P * (C ^ m * u ^ w)) := mul_le_mul_of_nonneg_left hNorm hA₀
          _ = (A * P * C ^ m) * u ^ w := by ring
          _ ≤ B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE₀)
            (mul_nonneg (mul_nonneg hA₀ hP₀) (pow_nonneg hC₀ _))
      simpa only [Finset.piecewise_univ] using (hEval (D inner)).weaken hBound hBound
    · obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
        by_contra! hs
        exact hS (Finset.eq_univ_of_forall hs)
      have hVanishing : EqOn (fun z => evalX z (S.piecewise inner outer i))
          (fun _ => 0) (Icc (-d) d) := by
        simpa only [Finset.piecewise_eq_of_notMem _ _ _ hi] using hZero i
      have hProduct : (∏ i, ‖S.piecewise inner outer i‖) ≤ C ^ m := by
        calc
          _ ≤ ∏ _ : Fin m, C := by
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => ?_)
            by_cases hj : j ∈ S
            · simpa only [Finset.piecewise_eq_of_mem _ _ _ hj] using hInnerNorm j
            · simpa only [Finset.piecewise_eq_of_notMem _ _ _ hj] using hOuter j
          _ = C ^ m := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hBound : P * E * (∏ i, ‖S.piecewise inner outer i‖) ≤ B := by
        calc
          _ ≤ P * E * C ^ m := mul_le_mul_of_nonneg_left hProduct (mul_nonneg hP₀ hE₀)
          _ = (P * C ^ m) * E := by ring
          _ ≤ (A * P * C ^ m) * E := by
            have hAP : P ≤ A * P := by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hP₀
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hAP (pow_nonneg hC₀ _)) hE₀
          _ ≤ B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hPower₀)
            (mul_nonneg (mul_nonneg hA₀ hP₀) (pow_nonneg hC₀ _))
      exact ((hScreen (S.piecewise inner outer) ⟨i, hVanishing⟩).mono hI).weaken hBound hBound
  have hSum := holderBound_uniform_finset_sum (Finset.univ : Finset (Finset (Fin m)))
    (fun S _ => hTerm S)
  have hCount : ((Finset.univ : Finset (Finset (Fin m))).card : ℝ) = (2 : ℝ) ^ m := by
    simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hCount] at hSum
  have hExpand : D (inner + outer) = ∑ S : Finset (Fin m), D (S.piecewise inner outer) :=
    D.toMultilinearMap.map_add_univ inner outer
  change HolderBound I σ ((2 : ℝ) ^ m * B) ((2 : ℝ) ^ m * B)
    (fun z => evalY z (D (inner + outer)))
  apply hSum.congr
  intro z _
  rw [hExpand]
  exact (map_sum (evalY z) (fun S : Finset (Fin m) => D (S.piecewise inner outer))
    Finset.univ).symm

/-- Sum the screened estimates over any indicated collection of partitions.
The block orders are restricted to the derivatives for which the
localized shape directions have the required Hölder bounds. -/
theorem holder_screenedPartitionSum {j : ℕ} {F : X → Y} {g : ℝ → X} {a : ℝ}
    (parts : Finset (OrderedFinpartition j))
    (evalX : ℝ → X →L[ℝ] ℝ) (evalY : ℝ → Y →L[ℝ] ℝ) (inner outer : ℕ → X)
    {I : Set ℝ} {σ u κ w A C P c d : ℝ}
    (hj : 0 < j) (hjNine : j ≤ 9) (hI : I ⊆ Icc (-(d / 2)) (d / 2))
    (hu : 0 < u) (huOne : u ≤ 1) (hκ : 0 ≤ κ) (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hOp : ∀ m, 0 < m → m ≤ 9 → ‖iteratedFDeriv ℝ m F (g a)‖ ≤ P)
    (hEval : ∀ v : Y, HolderBound I σ (A * ‖v‖) (A * ‖v‖) (fun z => evalY z v))
    (hOrder : ∀ p ∈ parts, ∀ i, p.partSize i ≤ 8)
    (hGrade : ∀ p ∈ parts, w ≤ ∑ i : Fin p.length, min (p.partSize i : ℝ) κ)
    (hSplit : ∀ k, 0 < k → k ≤ 8 → inner k + outer k = iteratedDeriv k g a)
    (hInner : ∀ k, 0 < k → k ≤ 8 → ‖inner k‖ ≤ C * u ^ min (k : ℝ) κ)
    (hOuter : ∀ k, 0 < k → k ≤ 8 → ‖outer k‖ ≤ C)
    (hZero : ∀ k, 0 < k → k ≤ 8 →
      EqOn (fun z => evalX z (outer k)) (fun _ => 0) (Icc (-d) d))
    (hScreen : ∀ m, 0 < m → m ≤ 9 → ∀ f : Fin m → X,
      (∃ i, EqOn (fun z => evalX z (f i)) (fun _ => 0) (Icc (-d) d)) →
      HolderBound (Icc (-(d / 2)) (d / 2)) σ
        (P * Real.exp (-c * d) * ∏ i, ‖f i‖)
        (P * Real.exp (-c * d) * ∏ i, ‖f i‖)
        (fun z => evalY z ((iteratedFDeriv ℝ m F (g a)) f))) :
    let B := (parts.card : ℝ) * ((2 : ℝ) ^ 9 * (A * P * C ^ 9 * (u ^ w + Real.exp (-c * d))))
    HolderBound I σ B B
      (fun z => evalY z (∑ p ∈ parts,
        iteratedFDeriv ℝ p.length F (g a) (fun i => iteratedDeriv (p.partSize i) g a))) := by
  let B := (2 : ℝ) ^ 9 * (A * P * C ^ 9 * (u ^ w + Real.exp (-c * d)))
  let term (p : OrderedFinpartition j) : Y :=
    iteratedFDeriv ℝ p.length F (g a) (fun i => iteratedDeriv (p.partSize i) g a)
  have hTerm (p : OrderedFinpartition j) (hp : p ∈ parts) :
      HolderBound I σ B B (fun z => evalY z (term p)) := by
    have hm := p.length_le.trans hjNine
    have hmp := p.length_pos hj
    have hOp' := hOp p.length hmp hm
    have hP₀ : 0 ≤ P := (norm_nonneg _).trans hOp'
    let v : Fin p.length → X := fun i => inner (p.partSize i)
    let r : Fin p.length → X := fun i => outer (p.partSize i)
    have hBound := holder_screenedPartitionTerm
      (iteratedFDeriv ℝ p.length F (g a)) evalX evalY v r p.partSize
      hI hu huOne hκ hA hC hOp' hEval (hGrade p hp)
      (fun i => hInner _ (p.partSize_pos i) (hOrder p hp i))
      (fun i => hOuter _ (p.partSize_pos i) (hOrder p hp i))
      (fun i => hZero _ (p.partSize_pos i) (hOrder p hp i))
      (hScreen p.length hmp hm)
    have hFactor : (2 : ℝ) ^ p.length * (A * P * C ^ p.length * (u ^ w + Real.exp (-c * d))) ≤ B := by
      have hSum₀ := add_nonneg (Real.rpow_nonneg hu.le w) (Real.exp_nonneg (-c * d))
      have hAP : 0 ≤ A * P := mul_nonneg (zero_le_one.trans hA) hP₀
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hm) hAP) hSum₀)
        (mul_nonneg (mul_nonneg hAP (pow_nonneg (zero_le_one.trans hC) _)) hSum₀)
        (pow_nonneg (by norm_num) _)
    have heq : v + r = fun i => iteratedDeriv (p.partSize i) g a :=
      funext fun i => hSplit _ (p.partSize_pos i) (hOrder p hp i)
    exact (hBound.weaken hFactor hFactor).congr (fun z _ => by rw [heq])
  exact (holderBound_uniform_finset_sum parts hTerm).congr (fun z _ => by rw [map_sum])

/-- For the ninth derivative, cut off each lower direction through
`M/8`. The very same split gives both the inner directions and the
remote directions in the multiblock shape remainder. -/
theorem holder_orderNine_chainRemainder {F : X → Y} {g : ℝ → X} {a : ℝ}
    (evalX : ℝ → X →L[ℝ] ℝ) (evalY : ℝ → Y →L[ℝ] ℝ)
    (inner : ℕ → X) (χ : ℝ → ℝ)
    {I : Set ℝ} {σ u κ A C P c M : ℝ}
    (hI : I ⊆ Icc (-(M / 16)) (M / 16))
    (hu : 0 < u) (huOne : u ≤ 1) (hκ₀ : 4 < κ) (hκ₁ : κ < 5) (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hOp : ∀ m, 0 < m → m ≤ 9 → ‖iteratedFDeriv ℝ m F (g a)‖ ≤ P)
    (hEval : ∀ v : Y, HolderBound I σ (A * ‖v‖) (A * ‖v‖) (fun z => evalY z v))
    (hCutoff : ∀ z ∈ Icc (-(M / 8)) (M / 8), χ z = 1)
    (hCut : ∀ k, 0 < k → k ≤ 8 → ∀ z,
      evalX z (inner k) = χ z * evalX z (iteratedDeriv k g a))
    (hInner : ∀ k, 0 < k → k ≤ 8 → ‖inner k‖ ≤ C * u ^ min (k : ℝ) κ)
    (hOuter : ∀ k, 0 < k → k ≤ 8 → ‖iteratedDeriv k g a - inner k‖ ≤ C)
    (hScreen : ∀ m, 0 < m → m ≤ 9 → ∀ f : Fin m → X,
      (∃ i, EqOn (fun z => evalX z (f i)) (fun _ => 0) (Icc (-(M / 8)) (M / 8))) →
      HolderBound (Icc (-(M / 16)) (M / 16)) σ
        (P * Real.exp (-c * (M / 8)) * ∏ i, ‖f i‖)
        (P * Real.exp (-c * (M / 8)) * ∏ i, ‖f i‖)
        (fun z => evalY z ((iteratedFDeriv ℝ m F (g a)) f))) :
    let parts := Finset.univ.erase (singleBlock 9 (by decide))
    let B := (parts.card : ℝ) *
      ((2 : ℝ) ^ 9 * (A * P * C ^ 9 * (u ^ (κ + 1) + Real.exp (-c * (M / 8)))))
    HolderBound I σ B B
      (fun z => evalY z (chainRemainder (j := 9) (by decide) F g a)) := by
  classical
  let parts := Finset.univ.erase (singleBlock 9 (by decide))
  let outer (k : ℕ) := iteratedDeriv k g a - inner k
  have hHalf : (M / 8) / 2 = M / 16 := by ring
  have hI' : I ⊆ Icc (-((M / 8) / 2)) ((M / 8) / 2) := by simpa only [hHalf] using hI
  have hScreen' (m : ℕ) (hm₀ : 0 < m) (hm₁ : m ≤ 9) (f : Fin m → X)
      (hf : ∃ i, EqOn (fun z => evalX z (f i)) (fun _ => 0) (Icc (-(M / 8)) (M / 8))) :
      HolderBound (Icc (-((M / 8) / 2)) ((M / 8) / 2)) σ
        (P * Real.exp (-c * (M / 8)) * ∏ i, ‖f i‖)
        (P * Real.exp (-c * (M / 8)) * ∏ i, ‖f i‖)
        (fun z => evalY z ((iteratedFDeriv ℝ m F (g a)) f)) := by
    simpa only [hHalf] using hScreen m hm₀ hm₁ f hf
  have hOrder (p : OrderedFinpartition 9) (hp : p ∈ parts) (i : Fin p.length) :
      p.partSize i ≤ 8 :=
    Nat.le_of_lt_succ (partSize_lt_of_ne_singleBlock p (by decide) (Finset.mem_erase.mp hp).1 i)
  have hGrade (p : OrderedFinpartition 9) (hp : p ∈ parts) :
      κ + 1 ≤ ∑ i : Fin p.length, min (p.partSize i : ℝ) κ := by
    exact partition_truncatedOrders_ge (by linarith only [hκ₀]) hκ₁.le p (Finset.mem_erase.mp hp).1
  have hSplit (k : ℕ) : inner k + outer k = iteratedDeriv k g a := by
    dsimp only [outer]
    abel
  have hZero (k : ℕ) (hk₀ : 0 < k) (hk₈ : k ≤ 8) :
      EqOn (fun z => evalX z (outer k)) (fun _ => 0) (Icc (-(M / 8)) (M / 8)) := by
    intro z hz
    change evalX z (iteratedDeriv k g a - inner k) = 0
    rw [map_sub (evalX z), hCut k hk₀ hk₈ z, hCutoff z hz, one_mul, sub_self]
  exact holder_screenedPartitionSum parts evalX evalY inner outer (by decide) le_rfl hI'
    hu huOne (by linarith only [hκ₀]) hA hC hOp hEval hOrder hGrade
    (fun k _ _ => hSplit k) hInner hOuter hZero hScreen'

end DropFormation.Manuscript.S05.WindowPartitionScreening
