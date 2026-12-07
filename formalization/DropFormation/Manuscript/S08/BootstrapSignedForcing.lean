import DropFormation.Manuscript.S04.Prop02ForcingCoordinates
import DropFormation.Manuscript.S08.BootstrapNeckDecay
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Data.Nat.Choose.Sum

/-!
The forcing estimate on the signed branches of the neck hierarchy.
At each signed label the scale and profile height are held fixed while
differentiating the normalized numerator and reciprocal denominator.
-/

namespace DropFormation.Manuscript.S08.BootstrapSignedForcing

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology
open Similarity
open S04.Prop02ForcingCoordinates (label_div_profile_mul_deriv_eq_forcingFactor signedForcing
  signedForcing_eq_quotient)
open S06.Prop01Tension (labelBracket coordinatePowerConstant profile_forcingPower_le)

noncomputable section

private theorem iteratedDeriv_linear_input (n : ℕ) (f : ℝ → ℝ) (h : ℝ) :
    iteratedDeriv n (fun z => f (h * z)) = fun y => h ^ n * iteratedDeriv n f (h * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext y
    simp only [iteratedDeriv_succ, ih, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul,
      pow_succ, mul_assoc]

private theorem iteratedDeriv_affine {f : ℝ → ℝ} (n : ℕ) (x h y : ℝ) :
    iteratedDeriv n (fun z => f (x + h * z)) y = h ^ n * iteratedDeriv n f (x + h * y) := by
  let F (z : ℝ) := f (x + z)
  change iteratedDeriv n (fun z => F (h * z)) y = _
  rw [iteratedDeriv_linear_input]
  simp only [F, iteratedDeriv_comp_const_add]

/-- One bound for the number of terms in the scalar chain rule through order four. -/
noncomputable def signedCompositionCount : ℝ :=
  ∑ j ∈ Finset.range 5, (Fintype.card (OrderedFinpartition j) : ℝ)

theorem signedCompositionCount_nonneg : 0 ≤ signedCompositionCount := by
  unfold signedCompositionCount
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem abs_normalized_comp_jet_le {A B : ℝ → ℝ} {a Bs : ℝ}
    (hA : ContDiffAt ℝ 4 A (B 0)) (hB : ContDiffAt ℝ 4 B 0)
    (ha : 0 ≤ a) (hBs : 1 ≤ Bs)
    (hAj : ∀ j ≤ 4, |iteratedDeriv j A (B 0)| ≤ a)
    (hBj : ∀ j, 0 < j → j ≤ 4 → |iteratedDeriv j B 0| ≤ Bs)
    {n : ℕ} (hn : n ≤ 4) :
    |iteratedDeriv n (A ∘ B) 0| ≤ signedCompositionCount * a * Bs ^ 4 := by
  classical
  have hn' : (n : ℕ∞ω) ≤ 4 := by exact_mod_cast hn
  have hCard : (Fintype.card (OrderedFinpartition n) : ℝ) ≤ signedCompositionCount := by
    unfold signedCompositionCount
    have hMem : n ∈ Finset.range 5 := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    exact Finset.single_le_sum
      (f := fun i => (Fintype.card (OrderedFinpartition i) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hMem
  have hTerm (c : OrderedFinpartition n) :
      |iteratedDeriv c.length A (B 0) * ∏ i : Fin c.length, iteratedDeriv (c.partSize i) B 0| ≤
        a * Bs ^ 4 := by
    rw [abs_mul, Finset.abs_prod]
    have hProd : (∏ i : Fin c.length, |iteratedDeriv (c.partSize i) B 0|) ≤ Bs ^ 4 := by
      calc
        _ ≤ ∏ _ : Fin c.length, Bs :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ =>
            hBj (c.partSize i) (c.partSize_pos i) ((c.partSize_le i).trans hn))
        _ = Bs ^ c.length := by simp
        _ ≤ Bs ^ 4 := pow_le_pow_right₀ hBs (c.length_le.trans hn)
    exact mul_le_mul (hAj c.length (c.length_le.trans hn)) hProd
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) ha
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hA hB hn']
  calc
    _ ≤ ∑ c : OrderedFinpartition n,
        |iteratedDeriv c.length A (B 0) * ∏ i : Fin c.length, iteratedDeriv (c.partSize i) B 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : OrderedFinpartition n, a * Bs ^ 4 :=
      Finset.sum_le_sum fun c _ => hTerm c
    _ = (Fintype.card (OrderedFinpartition n) : ℝ) * a * Bs ^ 4 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ signedCompositionCount * a * Bs ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCard ha)
        (pow_nonneg (zero_le_one.trans hBs) _)

/-- The ordinary-label forcing derivatives give bounded rescaled signed jets.
The chart and forcing are each rescaled by the same frozen length. -/
theorem abs_iteratedDeriv_scaled_composition_le {e S : ℝ → ℝ}
    {Λ h F d v α Ce Bh Bs : ℝ} (he : ContDiffAt ℝ 4 e (S Λ)) (hS : ContDiffAt ℝ 4 S Λ)
    (hh : 0 < h) (hF : 1 ≤ F) (hv : 0 ≤ v) (hv₁ : v ≤ 1) (hα : 0 ≤ α) (hα₂ : α ≤ 2)
    (hCe : 0 ≤ Ce) (hBh : 1 ≤ Bh) (hBs : 1 ≤ Bs) (hScale : h ≤ Bh * F ^ d)
    (hOrd : ∀ j ≤ 4, |iteratedDeriv j e (S Λ)| ≤
      Ce * v ^ min 2 (4 + α - (j : ℝ)) * F ^ (-((j : ℝ) * d)))
    (hChart : ∀ j, 0 < j → j ≤ 4 → h ^ j / h * |iteratedDeriv j S Λ| ≤ Bs)
    {n : ℕ} (hn : n ≤ 4) :
    |iteratedDeriv n (fun y => e (S (Λ + h * y))) 0| ≤
      signedCompositionCount * Ce * Bh ^ 4 * Bs ^ 4 * v ^ α := by
  let A (y : ℝ) := e (S Λ + h * y)
  let B (y : ℝ) := (S (Λ + h * y) - S Λ) / h
  let a : ℝ := Ce * Bh ^ 4 * v ^ α
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hFd : 0 < F ^ d := Real.rpow_pos_of_pos hFpos d
  have hBh₀ : 0 ≤ Bh := zero_le_one.trans hBh
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg hCe (pow_nonneg hBh₀ _)) (Real.rpow_nonneg hv _)
  have hAffine (x : ℝ) : ContDiffAt ℝ 4 (fun y : ℝ => x + h * y) 0 :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hA : ContDiffAt ℝ 4 A 0 := by
    have hE : ContDiffAt ℝ 4 e (S Λ + h * 0) := by simpa only [mul_zero, add_zero] using he
    exact hE.comp 0 (hAffine (S Λ))
  have hScaledS : ContDiffAt ℝ 4 (fun y : ℝ => S (Λ + h * y)) 0 := by
    have hS' : ContDiffAt ℝ 4 S (Λ + h * 0) := by simpa only [mul_zero, add_zero] using hS
    exact hS'.comp 0 (hAffine Λ)
  have hB : ContDiffAt ℝ 4 B 0 := (hScaledS.sub contDiffAt_const).div_const h
  have hB₀ : B 0 = 0 := by simp [B]
  have hAj (j : ℕ) (hj : j ≤ 4) : |iteratedDeriv j A (B 0)| ≤ a := by
    rw [hB₀]
    have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
    have hExponent : α ≤ min 2 (4 + α - (j : ℝ)) :=
      le_min hα₂ (by linarith only [hj'])
    have hPower := Real.rpow_le_rpow_of_exponent_ge' hv hv₁ hα hExponent
    have hFPower : F ^ (-((j : ℝ) * d)) = ((F ^ d) ^ j)⁻¹ := by
      rw [Real.rpow_neg hFpos.le, mul_comm (j : ℝ) d, Real.rpow_mul_natCast hFpos.le]
    have hRatio : h ^ j / (F ^ d) ^ j ≤ Bh ^ 4 := by
      apply (div_le_iff₀ (pow_pos hFd _)).2
      calc
        h ^ j ≤ (Bh * F ^ d) ^ j := pow_le_pow_left₀ hh.le hScale _
        _ = Bh ^ j * (F ^ d) ^ j := mul_pow _ _ _
        _ ≤ Bh ^ 4 * (F ^ d) ^ j :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBh hj) (pow_nonneg hFd.le _)
    calc
      _ = h ^ j * |iteratedDeriv j e (S Λ)| := by
        simp only [A, iteratedDeriv_affine, mul_zero, add_zero, abs_mul,
          abs_of_nonneg (pow_nonneg hh.le _)]
      _ ≤ h ^ j * (Ce * v ^ min 2 (4 + α - (j : ℝ)) * F ^ (-((j : ℝ) * d))) :=
        mul_le_mul_of_nonneg_left (hOrd j hj) (pow_nonneg hh.le _)
      _ = (Ce * v ^ min 2 (4 + α - (j : ℝ))) * (h ^ j / (F ^ d) ^ j) := by
        rw [hFPower, div_eq_mul_inv]
        ring
      _ ≤ Ce * v ^ α * Bh ^ 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPower hCe) hRatio
          (div_nonneg (pow_nonneg hh.le _) (pow_nonneg hFd.le _))
          (mul_nonneg hCe (Real.rpow_nonneg hv _))
      _ = a := by dsimp only [a]; ring
  have hBj (j : ℕ) (hj₀ : 0 < j) (hj : j ≤ 4) : |iteratedDeriv j B 0| ≤ Bs := by
    have hj' : (j : ℕ∞ω) ≤ 4 := by exact_mod_cast hj
    unfold B
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_sub (hScaledS.of_le hj') contDiffAt_const,
      iteratedDeriv_const, ite_eq_right hj₀.ne', sub_zero, iteratedDeriv_affine, mul_zero, add_zero,
      abs_div, abs_of_pos hh, abs_mul, abs_of_nonneg (pow_nonneg hh.le _)]
    calc
      _ = h ^ j / h * |iteratedDeriv j S Λ| := by ring
      _ ≤ Bs := hChart j hj₀ hj
  have hComp : A ∘ B = fun y => e (S (Λ + h * y)) := by
    funext y
    change e (S Λ + h * ((S (Λ + h * y) - S Λ) / h)) = e (S (Λ + h * y))
    congr 1
    field_simp [hh.ne']
    ring
  have hA' : ContDiffAt ℝ 4 A (B 0) := by rwa [hB₀]
  calc
    _ ≤ signedCompositionCount * a * Bs ^ 4 := by
      rw [← hComp]
      exact abs_normalized_comp_jet_le hA' hB ha hBs hAj hBj hn
    _ = _ := by dsimp only [a]; ring

private theorem abs_iteratedDeriv_product_le {f g : ℝ → ℝ} {A B : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) (hA : 0 ≤ A)
    (hF : ∀ j ≤ n, |iteratedDeriv j f 0| ≤ A) (hG : ∀ j ≤ n, |iteratedDeriv j g 0| ≤ B) :
    |iteratedDeriv n (fun y => f y * g y) 0| ≤ (2 : ℝ) ^ n * (A * B) := by
  have hPascal : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [iteratedDeriv_fun_mul hf hg]
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1),
        |(n.choose j : ℝ) * iteratedDeriv j f 0 * iteratedDeriv (n - j) g 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (A * B) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hChoose : 0 ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
      rw [abs_mul, abs_mul, abs_of_nonneg hChoose, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hF j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (hG (n - j) (Nat.sub_le _ _)) (abs_nonneg _) hA) hChoose
    _ = _ := by rw [← Finset.sum_mul, hPascal]

private theorem abs_iteratedDeriv_constant_le (c : ℝ) (n : ℕ) :
    |iteratedDeriv n (fun _ : ℝ => c) 0| ≤ |c| := by
  rw [iteratedDeriv_const]
  split_ifs
  · exact le_rfl
  · simpa only [abs_zero] using abs_nonneg c

private theorem normalize_forcing_quotient {F : ℝ} (hF : F ≠ 0) (h f f' e e₀ : ℝ) :
    (f * e - e₀) / (f * f') / h =
      (F ^ 2 / (h * f * f') * (f / F * e - e₀ / F)) / F := by
  rw [div_div, show f * f' * h = h * f * f' by ring]
  generalize h * f * f' = D
  by_cases hD : D = 0
  · simp only [hD, div_zero, zero_mul, zero_div]
  · field_simp [hF, hD]

private theorem profile_deriv_ne_zero {d Λ : ℝ} (hd : 2 < d) (hΛ : Λ ≠ 0) :
    deriv (profile d hd) Λ ≠ 0 := by
  intro hp
  have h := label_div_profile_mul_deriv_eq_forcingFactor hd hΛ
  rw [hp, mul_zero, div_zero] at h
  have hd₀ : 0 < d := by linarith
  have hPlus : 0 < profile d hd Λ + (2 * d - 1) := by
    linarith only [one_le_profile d hd Λ, hd]
  exact (mul_pos hd₀ (Real.rpow_pos_of_pos hPlus _)).ne' h.symm

private theorem small_scale_ratio_le {F ε d α : ℝ} (hF : 1 ≤ F) (hε : 0 ≤ ε)
    (hαω : (3 - d) * α ≤ 1) : (ε * F ^ (3 - d)) ^ α / F ≤ ε ^ α := by
  have hF₀ : 0 ≤ F := zero_le_one.trans hF
  rw [Real.mul_rpow hε (Real.rpow_nonneg hF₀ _), ← Real.rpow_mul hF₀]
  apply (div_le_iff₀ (zero_lt_one.trans_le hF)).mpr
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hF hαω).trans_eq (Real.rpow_one F))
    (Real.rpow_nonneg hε _)

set_option maxHeartbeats 1000000 in
/-- The actual signed forcing jet estimate from the normalized profile and
forcing jets. The constant term in the numerator is the forcing at the
minimum. The normalization gives a factor of the reciprocal profile height. -/
theorem weighted_signed_forcing_jet_le
    {d Λ ε α A B C E₀ : ℝ} (hd : 2 < d) (hd₃ : d ≤ 3) (hΛ : Λ ≠ 0)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hα : 0 ≤ α) (hα₂ : α ≤ 2) (hαω : (3 - d) * α ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE₀ : 0 ≤ E₀)
    {S e : ℝ → ℝ} (hS₀ : S 0 = 0) (hS : ContDiffAt ℝ 4 S Λ)
    (he : ContDiffAt ℝ 4 e (S Λ)) (hCenter : |e 0| ≤ E₀ * ε ^ 2) :
    let f := profile d hd
    let h := labelBracket Λ
    let F := f Λ
    let v := ε * F ^ (3 - d)
    (∀ j ≤ 4, |iteratedDeriv j (fun y => f (Λ + h * y) / F) 0| ≤ A) →
    (∀ j ≤ 4, |iteratedDeriv j
      (fun y => F ^ 2 / (h * f (Λ + h * y) * deriv f (Λ + h * y))) 0| ≤ B) →
    (∀ j ≤ 4, |iteratedDeriv j (fun y => e (S (Λ + h * y))) 0| ≤ C * v ^ α) →
    ∀ j : ℕ, j ≤ 4 →
      h ^ ((j : ℝ) - 1) * |iteratedDeriv j (signedForcing d hd (fun x => f x * e (S x))) Λ| ≤
        (16 * B * (16 * A * C + E₀)) * ε ^ α := by
  dsimp only
  intro hProfile hReciprocal hComposition j hj
  let f := profile d hd
  let h := labelBracket Λ
  let F := f Λ
  let v := ε * F ^ (3 - d)
  let z (y : ℝ) := Λ + h * y
  let a (y : ℝ) := f (z y) / F
  let b (y : ℝ) := F ^ 2 / (h * f (z y) * deriv f (z y))
  let E (y : ℝ) := e (S (z y))
  let N (y : ℝ) := a y * E y - e 0 / F
  let W := signedForcing d hd (fun x => f x * e (S x))
  let Wq (x : ℝ) := (f x * e (S x) - e 0) / (f x * deriv f x)
  have hh : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hF : 1 ≤ F := one_le_profile d hd Λ
  have hF₀ : 0 < F := zero_lt_one.trans_le hF
  have hv : 0 ≤ v := mul_nonneg hε (Real.rpow_nonneg hF₀.le _)
  have hpow : 0 ≤ v ^ α := Real.rpow_nonneg hv _
  have hz₀ : z 0 = Λ := by simp [z]
  have hz : ContDiffAt ℝ 4 z 0 := contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hf₅ : ContDiffAt ℝ 5 f Λ := (analyticAt_profile d hd Λ).contDiffAt
  have hf₄ : ContDiffAt ℝ 4 f Λ := hf₅.of_le (by norm_num)
  have hfd : ContDiffAt ℝ 4 (deriv f) Λ := hf₅.derivWithin (by norm_num)
  have hfz : ContDiffAt ℝ 4 (fun y => f (z y)) 0 :=
    (show ContDiffAt ℝ 4 f (z 0) by rwa [hz₀]).comp 0 hz
  have hfdz : ContDiffAt ℝ 4 (fun y => deriv f (z y)) 0 :=
    (show ContDiffAt ℝ 4 (deriv f) (z 0) by rwa [hz₀]).comp 0 hz
  have ha : ContDiffAt ℝ 4 a 0 := hfz.div contDiffAt_const hF₀.ne'
  have hb : ContDiffAt ℝ 4 b 0 :=
    contDiffAt_const.div ((contDiffAt_const.mul hfz).mul hfdz) (by
      have hNonzero := mul_ne_zero (mul_ne_zero hh.ne' hF₀.ne') (profile_deriv_ne_zero hd hΛ)
      simpa only [hz₀] using hNonzero)
  have hES : ContDiffAt ℝ 4 (fun x => e (S x)) Λ := he.comp Λ hS
  have hE : ContDiffAt ℝ 4 E 0 :=
    (show ContDiffAt ℝ 4 (fun x => e (S x)) (z 0) by rwa [hz₀]).comp 0 hz
  have hAE : ContDiffAt ℝ 4 (fun y => a y * E y) 0 := ha.mul hE
  have hN : ContDiffAt ℝ 4 N 0 := hAE.sub contDiffAt_const
  have hεv : ε ≤ v :=
    le_mul_of_one_le_right hε (Real.one_le_rpow hF (sub_nonneg.mpr hd₃))
  have hεpow : ε ^ (2 : ℕ) ≤ v ^ α := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_ge' hε hε₁ hα (by exact_mod_cast hα₂)).trans
      (Real.rpow_le_rpow hε hεv hα)
  have hCenterScaled : |e 0 / F| ≤ E₀ * v ^ α := by
    rw [abs_div, abs_of_pos hF₀]
    exact (div_le_self (abs_nonneg _) hF).trans
      (hCenter.trans (mul_le_mul_of_nonneg_left hεpow hE₀))
  have hNbound (i : ℕ) (hi : i ≤ 4) : |iteratedDeriv i N 0| ≤ (16 * A * C + E₀) * v ^ α := by
    have hOrder : (i : ℕ∞ω) ≤ 4 := by exact_mod_cast hi
    have hAEbound := abs_iteratedDeriv_product_le (n := i) (ha.of_le hOrder) (hE.of_le hOrder)
      hA (fun m hm => hProfile m (hm.trans hi)) (fun m hm => hComposition m (hm.trans hi))
    have h2 : (2 : ℝ) ^ i ≤ 16 := by
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi).trans_eq (by norm_num)
    change |iteratedDeriv i (fun y => a y * E y - e 0 / F) 0| ≤ _
    rw [iteratedDeriv_fun_sub (hAE.of_le hOrder) contDiffAt_const]
    calc
      _ ≤ |iteratedDeriv i (fun y => a y * E y) 0| +
          |iteratedDeriv i (fun _ : ℝ => e 0 / F) 0| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ i * (A * (C * v ^ α)) + E₀ * v ^ α :=
        add_le_add hAEbound ((abs_iteratedDeriv_constant_le _ _).trans hCenterScaled)
      _ ≤ 16 * (A * (C * v ^ α)) + E₀ * v ^ α :=
        add_le_add (mul_le_mul_of_nonneg_right h2 (mul_nonneg hA (mul_nonneg hC hpow))) le_rfl
      _ = _ := by ring
  have hOrder : (j : ℕ∞ω) ≤ 4 := by exact_mod_cast hj
  have h2 : (2 : ℝ) ^ j ≤ 16 := by
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans_eq (by norm_num)
  have hProd : |iteratedDeriv j (fun y => b y * N y) 0| ≤
      (16 * B * (16 * A * C + E₀)) * v ^ α := by
    calc
      _ ≤ (2 : ℝ) ^ j * (B * ((16 * A * C + E₀) * v ^ α)) :=
        abs_iteratedDeriv_product_le (hb.of_le hOrder) (hN.of_le hOrder) hB
          (fun i hi => hReciprocal i (hi.trans hj)) (fun i hi => hNbound i (hi.trans hj))
      _ ≤ 16 * (B * ((16 * A * C + E₀) * v ^ α)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  have hRaw : W =ᶠ[𝓝 Λ] Wq := by
    filter_upwards [eventually_ne_nhds hΛ] with x hx
    simpa only [W, Wq, f, profile_zero, hS₀, one_mul] using
      signedForcing_eq_quotient hd (fun x => profile d hd x * e (S x)) hx
  have hFactor : (fun y => Wq (z y) / h) = fun y => b y * N y / F := by
    funext y
    exact normalize_forcing_quotient hF₀.ne' h (f (z y)) (deriv f (z y)) (E y) (e 0)
  change h ^ ((j : ℝ) - 1) * |iteratedDeriv j W Λ| ≤ _
  calc
    _ = |iteratedDeriv j (fun y => Wq (z y) / h) 0| := by
      change _ = |iteratedDeriv j (fun y => Wq (Λ + h * y) / h) 0|
      rw [hRaw.iteratedDeriv_eq j, iteratedDeriv_div_const, iteratedDeriv_affine, mul_zero, add_zero,
        abs_div, abs_mul, abs_of_nonneg (pow_nonneg hh.le _), abs_of_pos hh,
        Real.rpow_sub_one hh.ne', Real.rpow_natCast]
      ring
    _ = |iteratedDeriv j (fun y => b y * N y) 0| / F := by
      rw [hFactor, iteratedDeriv_div_const, abs_div, abs_of_pos hF₀]
    _ ≤ (16 * B * (16 * A * C + E₀)) * v ^ α / F :=
      div_le_div_of_nonneg_right hProd hF₀.le
    _ = (16 * B * (16 * A * C + E₀)) * (v ^ α / F) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (small_scale_ratio_le hF hε hαω) (by positivity)

private theorem profile_bracket_scale_ge_one (d : ℝ) (hd : 2 < d) :
    1 ≤ 1 + coordinatePowerConstant d := by
  unfold coordinatePowerConstant
  exact le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _)

/-- The positive scale used for the signed differentiation is bounded by
the corresponding power of the profile height. -/
theorem labelBracket_le_profile_power (d : ℝ) (hd : 2 < d) (Λ : ℝ) :
    labelBracket Λ ≤ (1 + coordinatePowerConstant d) * profile d hd Λ ^ d := by
  let F := profile d hd Λ
  let K := 1 + coordinatePowerConstant d
  let p := 3 / d - 2
  have hd₀ : 0 < d := by linarith
  have hF : 0 < F := zero_lt_one.trans_le (one_le_profile d hd Λ)
  have hK : 0 < K := zero_lt_one.trans_le (profile_bracket_scale_ge_one d hd)
  have hp : p < 0 := sub_neg.mpr ((div_lt_iff₀ hd₀).mpr (by linarith))
  have hdp : d * p = 3 - 2 * d := by
    dsimp only [p]
    field_simp [hd₀.ne']
  have hNegp : -p = 2 - 3 / d := by dsimp only [p]; ring
  have hPow : (F ^ d) ^ p ≤ ((1 + |Λ|) / K) ^ p := by
    rw [← Real.rpow_mul hF.le, hdp, Real.div_rpow (by positivity) hK.le, div_eq_mul_inv,
      ← Real.rpow_neg hK.le p, mul_comm ((1 + |Λ|) ^ p), hNegp]
    exact profile_forcingPower_le hd Λ
  have hDiv : (1 + |Λ|) / K ≤ F ^ d :=
    (Real.rpow_le_rpow_iff_of_neg (Real.rpow_pos_of_pos hF _) (div_pos (by positivity) hK) hp).mp hPow
  calc
    labelBracket Λ ≤ 1 + |Λ| := by
      unfold labelBracket
      calc
        _ ≤ Real.sqrt ((1 + |Λ|) ^ (2 : ℕ)) := Real.sqrt_le_sqrt (by
          rw [← sq_abs Λ]
          nlinarith only [abs_nonneg Λ])
        _ = _ := Real.sqrt_sq (by positivity)
    _ ≤ F ^ d * K := (div_le_iff₀ hK).mp hDiv
    _ = _ := mul_comm _ _

set_option maxHeartbeats 1000000 in
/-- The ordinary-label window estimate transfers to the signed forcing
derivatives through order four. The profile factors retain their pointwise
normalized jet hypotheses so the uniform cut estimate applies directly. -/
theorem weighted_signed_forcing_jet_le_of_ordinary
    {d Λ ε α A B C E₀ R : ℝ} (hd : 2 < d) (hd₃ : d ≤ 3) (hΛ : Λ ≠ 0)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hα : 0 ≤ α) (hα₂ : α ≤ 2) (hαω : (3 - d) * α ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE₀ : 0 ≤ E₀) (hR : 1 ≤ R)
    {S e : ℝ → ℝ} (hS₀ : S 0 = 0) (hS : ContDiffAt ℝ 4 S Λ)
    (he : ContDiffAt ℝ 4 e (S Λ)) (hCenter : |e 0| ≤ E₀ * ε ^ 2) :
    let f := profile d hd
    let h := labelBracket Λ
    let F := f Λ
    let v := ε * F ^ (3 - d)
    let K := 1 + coordinatePowerConstant d
    v ≤ 1 →
    (∀ j : ℕ, 0 < j → j ≤ 4 → h ^ ((j : ℝ) - 1) * |iteratedDeriv j S Λ| ≤ R) →
    (∀ j ≤ 4, |iteratedDeriv j e (S Λ)| ≤
      C * v ^ min 2 (4 + α - (j : ℝ)) * F ^ (-((j : ℝ) * d))) →
    (∀ j ≤ 4, |iteratedDeriv j (fun y => f (Λ + h * y) / F) 0| ≤ A) →
    (∀ j ≤ 4, |iteratedDeriv j
      (fun y => F ^ 2 / (h * f (Λ + h * y) * deriv f (Λ + h * y))) 0| ≤ B) →
    ∀ j : ℕ, j ≤ 4 →
      h ^ ((j : ℝ) - 1) * |iteratedDeriv j (signedForcing d hd (fun x => f x * e (S x))) Λ| ≤
        (16 * B * (16 * A * (signedCompositionCount * C * K ^ 4 * R ^ 4) + E₀)) * ε ^ α := by
  dsimp only
  intro hv₁ hChart hOrd hProfile hReciprocal j hj
  let F := profile d hd Λ
  let h := labelBracket Λ
  let K := 1 + coordinatePowerConstant d
  have hh : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hF : 1 ≤ F := one_le_profile d hd Λ
  have hv : 0 ≤ ε * F ^ (3 - d) := mul_nonneg hε (Real.rpow_nonneg (zero_le_one.trans hF) _)
  have hK : 1 ≤ K := profile_bracket_scale_ge_one d hd
  have hC₁ : 0 ≤ signedCompositionCount * C * K ^ 4 * R ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg signedCompositionCount_nonneg hC)
      (pow_nonneg (zero_le_one.trans hK) _)) (pow_nonneg (zero_le_one.trans hR) _)
  have hChart' (i : ℕ) (hi₀ : 0 < i) (hi : i ≤ 4) :
      h ^ i / h * |iteratedDeriv i S Λ| ≤ R := by
    have hBound := hChart i hi₀ hi
    change h ^ ((i : ℝ) - 1) * |iteratedDeriv i S Λ| ≤ R at hBound
    rwa [Real.rpow_sub_one hh.ne', Real.rpow_natCast] at hBound
  apply weighted_signed_forcing_jet_le hd hd₃ hΛ hε hε₁ hα hα₂ hαω hA hB hC₁ hE₀
    hS₀ hS he hCenter hProfile hReciprocal ?_ j hj
  intro i hi
  exact abs_iteratedDeriv_scaled_composition_le he hS hh hF hv hv₁ hα hα₂ hC hK hR
    (labelBracket_le_profile_power d hd Λ) hOrd hChart' hi

private def forcingJetValues (cut : Set ℝ) (W : ℝ → ℝ) : Set ℝ :=
  {x | ∃ Λ ∈ cut, ∃ j : ℕ, j ≤ 4 ∧
    x = labelBracket Λ ^ ((j : ℝ) - 1) * |iteratedDeriv j W Λ|}

/-- The supremum of the weighted forcing jets of orders zero through four
over the signed cut. -/
def forcingJetSup (cut : Set ℝ) (W : ℝ → ℝ) : ℝ := sSup (forcingJetValues cut W)

private theorem forcingJetValues_bddAbove {cut : Set ℝ} {W : ℝ → ℝ} {A : ℝ}
    (hBound : ∀ Λ ∈ cut, ∀ j : ℕ, j ≤ 4 →
      labelBracket Λ ^ ((j : ℝ) - 1) * |iteratedDeriv j W Λ| ≤ A) :
    BddAbove (forcingJetValues cut W) := by
  refine ⟨A, ?_⟩
  rintro _ ⟨Λ, hΛ, j, hj, rfl⟩
  exact hBound Λ hΛ j hj

/-- A uniform pointwise bound controls the actual signed forcing
supremum, including when the cut is empty. -/
theorem forcingJetSup_nonneg_le {cut : Set ℝ} {W : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hBound : ∀ Λ ∈ cut, ∀ j : ℕ, j ≤ 4 →
      labelBracket Λ ^ ((j : ℝ) - 1) * |iteratedDeriv j W Λ| ≤ A) :
    0 ≤ forcingJetSup cut W ∧ forcingJetSup cut W ≤ A := by
  unfold forcingJetSup
  by_cases hne : (forcingJetValues cut W).Nonempty
  · have hUpper : sSup (forcingJetValues cut W) ≤ A := by
      apply csSup_le hne
      rintro _ ⟨Λ, hΛ, j, hj, rfl⟩
      exact hBound Λ hΛ j hj
    obtain ⟨x, hx⟩ := hne
    have hx₀ : 0 ≤ x := by
      rcases hx with ⟨Λ, _, j, _, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (abs_nonneg _)
    exact ⟨hx₀.trans (le_csSup (forcingJetValues_bddAbove hBound) hx), hUpper⟩
  · rw [not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact ⟨le_rfl, hA⟩

/-- Each weighted derivative on the cut is bounded by the forcing
supremum once a finite uniform bound is available. -/
theorem weighted_jet_le_forcingJetSup {cut : Set ℝ} {W : ℝ → ℝ} {A : ℝ}
    (hBound : ∀ Λ ∈ cut, ∀ j : ℕ, j ≤ 4 →
      labelBracket Λ ^ ((j : ℝ) - 1) * |iteratedDeriv j W Λ| ≤ A)
    {Λ : ℝ} (hΛ : Λ ∈ cut) {j : ℕ} (hj : j ≤ 4) :
    labelBracket Λ ^ ((j : ℝ) - 1) * |iteratedDeriv j W Λ| ≤ forcingJetSup cut W :=
  le_csSup (forcingJetValues_bddAbove hBound) ⟨Λ, hΛ, j, hj, rfl⟩

/-- Exponential decay of the neck parameter gives a common modulation and
signed forcing budget for every characteristic subinterval. -/
theorem integral_signed_forcing_budget
    {εN M₁ D_W : ℝ → ℝ} {a b T B C_M C_W γ α : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hB : 0 ≤ B) (hCM : 0 ≤ C_M) (hCW : 0 ≤ C_W)
    (hγ : 0 < γ) (hα : 0 < α)
    (hM₁ : ContinuousOn M₁ (Icc 0 T)) (hDW : ContinuousOn D_W (Icc 0 T))
    (hε₀ : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ εN t)
    (hε : ∀ t ∈ Icc (0 : ℝ) T, εN t ≤ B * Real.exp (-γ * t))
    (hDW₀ : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ D_W t)
    (hMdecay : ∀ t ∈ Icc (0 : ℝ) T, |M₁ t| ≤ C_M * εN t ^ 2)
    (hWdecay : ∀ t ∈ Icc (0 : ℝ) T, D_W t ≤ C_W * εN t ^ α) :
    (∫ t in a..b, |M₁ t| + D_W t) ≤ C_M * B ^ 2 / (2 * γ) + C_W * B ^ α / (α * γ) := by
  have hT : 0 ≤ T := ha.trans (hab.trans hbT)
  have h2γ : 0 < 2 * γ := mul_pos (by norm_num) hγ
  have hαγ : 0 < α * γ := mul_pos hα hγ
  have hM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      |M₁ t| ≤ C_M * B ^ 2 * Real.exp (-(2 * γ) * t) := by
    calc
      |M₁ t| ≤ C_M * εN t ^ 2 := hMdecay t ht
      _ ≤ C_M * (B * Real.exp (-γ * t)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hε₀ t ht) (hε t ht) 2) hCM
      _ = _ := by
        rw [mul_pow, pow_two (Real.exp (-γ * t)), ← Real.exp_add,
          show -γ * t + -γ * t = -(2 * γ) * t by ring]
        ring
  have hW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      |D_W t| ≤ C_W * B ^ α * Real.exp (-(α * γ) * t) := by
    rw [abs_of_nonneg (hDW₀ t ht)]
    calc
      D_W t ≤ C_W * εN t ^ α := hWdecay t ht
      _ ≤ C_W * (B * Real.exp (-γ * t)) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hε₀ t ht) (hε t ht) hα.le) hCW
      _ = _ := by
        rw [Real.mul_rpow hB (Real.exp_nonneg _), ← Real.exp_mul,
          show (-γ * t) * α = -(α * γ) * t by ring]
        ring
  have hIntM := BootstrapNeckDecay.integral_abs_le_exponential_budget hT h2γ hM₁ hM
  have hIntW := BootstrapNeckDecay.integral_abs_le_exponential_budget hT hαγ hDW hW
  have hBudgetM :
      (1 - Real.exp (-(2 * γ) * T)) * (C_M * B ^ 2 / (2 * γ)) ≤ C_M * B ^ 2 / (2 * γ) :=
    mul_le_of_le_one_left (div_nonneg (mul_nonneg hCM (sq_nonneg B)) h2γ.le)
      (sub_le_self _ (Real.exp_nonneg _))
  have hBudgetW :
      (1 - Real.exp (-(α * γ) * T)) * (C_W * B ^ α / (α * γ)) ≤ C_W * B ^ α / (α * γ) :=
    mul_le_of_le_one_left (div_nonneg (mul_nonneg hCW (Real.rpow_nonneg hB _)) hαγ.le)
      (sub_le_self _ (Real.exp_nonneg _))
  have hAbsW : (∫ t in (0 : ℝ)..T, D_W t) = ∫ t in (0 : ℝ)..T, |D_W t| := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT]
    intro t ht
    exact (abs_of_nonneg (hDW₀ t ht)).symm
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] (fun t => |M₁ t| + D_W t) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      add_nonneg (abs_nonneg _) (hDW₀ t (Ioc_subset_Icc_self ht))
  calc
    _ ≤ ∫ t in (0 : ℝ)..T, |M₁ t| + D_W t :=
      intervalIntegral.integral_mono_interval ha hab hbT hNonneg
        ((hM₁.abs.add hDW).intervalIntegrable_of_Icc hT)
    _ = (∫ t in (0 : ℝ)..T, |M₁ t|) + ∫ t in (0 : ℝ)..T, |D_W t| := by
      rw [intervalIntegral.integral_add (hM₁.abs.intervalIntegrable_of_Icc hT)
        (hDW.intervalIntegrable_of_Icc hT), hAbsW]
    _ ≤ _ := add_le_add (hIntM.trans hBudgetM) (hIntW.trans hBudgetW)

/-- The common budget can be made arbitrarily small after fixing the decay
rate, exponent, and both forcing constants. -/
theorem exists_small_signed_forcing_budget
    {C_M C_W γ α η : ℝ} (hα : 0 < α) (hη : 0 < η) :
    ∃ r > 0, ∀ B : ℝ, 0 ≤ B → B ≤ r →
      C_M * B ^ 2 / (2 * γ) + C_W * B ^ α / (α * γ) < η := by
  let F (B : ℝ) := C_M * B ^ 2 / (2 * γ) + C_W * B ^ α / (α * γ)
  have hF : Continuous F :=
    ((continuous_const.mul (continuous_id.pow 2)).div_const _).add
      ((continuous_const.mul (Real.continuous_rpow_const hα.le)).div_const _)
  have hF₀ : F 0 < η := by simpa [F, Real.zero_rpow hα.ne'] using hη
  obtain ⟨r, hr, hsmall⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hF.continuousAt.eventually_lt continuousAt_const hF₀)
  refine ⟨r / 2, half_pos hr, fun B hB hBr => hsmall B ?_⟩
  have hLt : B < r := hBr.trans_lt (half_lt_self hr)
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hB] using hLt

end

end DropFormation.Manuscript.S08.BootstrapSignedForcing
