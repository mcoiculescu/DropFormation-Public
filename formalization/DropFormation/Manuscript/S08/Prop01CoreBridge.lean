import DropFormation.Manuscript.S08.Prop01ChartBridge
import DropFormation.Manuscript.S08.Prop01JetBridge
import DropFormation.Manuscript.S08.BootstrapCoreImprovement
import DropFormation.Manuscript.AppF.Lemma05SpatialJets

/-!
# Core `X^(3), X^(4)` improvement bridge for Proposition 8.1

Translates `ChartHypotheses`, `ScalarImprovement`, `S06.Prop01.Hypotheses`,
`AppF.Lemma04Statement.ClosureEstimates`, and initial `core_jets` into
`BootstrapCoreImprovement.Evolution` and `BootstrapCoreImprovement.Bounds`,
and applies `BootstrapCoreImprovement.exists_radius_for_core_improvement` to conclude
`|C.toFields.Xjet j (t, z)| ≤ xStarTarget` for `j ∈ {3, 4}` and `|z| ≤ ζc`.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.Prop01CoreBridge

open Filter MeasureTheory Set Similarity
open scoped Topology ContDiff
open S02.Prop01 (VolumeLabelReduction sectionError tension)
open S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)
open S04.Prop02 (Chart ChartHypotheses Parameters)
open S04.Prop02Selected (gain weight weight_spec)
open S06.Prop01 (neckParameter)
open AppF (PositiveInitialNeckClass modelScalarParameters)
open AppF.Prop01 (InitialBounds)
open AppF.Lemma05Statement (RegularNeck)
open AppF.Lemma05BootstrapFields (minimumHeight)
open AppF.Lemma05BootstrapPeriod (volumePeriod labelHeight labelError labelRemainder labelJet)
open AppF.Lemma05BootstrapMinimum (curvatureLength)
open AppF.Lemma05BootstrapClock (inverseMinimumClock)
open BootstrapContinuation (lifespan)
open BootstrapContinuationAssembly (Bounds)
open BootstrapNeckDecay (gammaC gammaC_pos)
open BootstrapScalarParameters (parameters)
open Prop01Bootstrap (ScalarImprovement theta xStarTarget)
open Prop01ChartBridge (physicalChart collar_neck_identities inverseMinimumClock_deriv_on_prefix
  profile_deriv_zero initial_neck_alignment initial_neck_alignment_uncond)
open Prop01Statement (Evolution weight_le)

section CalculusHelpers

private theorem hasDerivWithinAt_Icc_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x := by
  intro x hx
  rcases hab.eq_or_lt with rfl | hab_lt
  · obtain rfl : x = a := le_antisymm hx.2 hx.1
    rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]
    simp
  · by_cases hx_int : x ∈ Ioo a b
    · exact (hd x hx_int).hasDerivWithinAt
    · rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hCont := (Metric.continuousWithinAt_iff.mp (hf' x hx)) ε hε
      rcases hCont with ⟨δ, hδ_pos, hδ⟩
      refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
      have hy_mem : y ∈ Icc a b := hy.1
      have hy_ne : y ≠ x := fun hEq => hy.2 (mem_singleton_iff.mpr hEq)
      rw [slope_def_field]
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f f' hxy
          (hf.mono (Icc_subset_Icc hx.1 hy_mem.2))
          fun z hz => hd z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy_mem.2⟩
        have hξ_mem : ξ ∈ Icc a b := ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hy_mem.2⟩
        have hξ_dist : dist ξ x < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)] at hdist
          linarith only [hξ.2, hdist]
        rw [← hEq]
        exact hδ hξ_mem hξ_dist
      · exact False.elim (hy_ne rfl)
      · obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f f' hyx
          (hf.mono (Icc_subset_Icc hy_mem.1 hx.2))
          fun z hz => hd z ⟨hy_mem.1.trans_lt hz.1, hz.2.trans_le hx.2⟩
        have hξ_mem : ξ ∈ Icc a b := ⟨hy_mem.1.trans hξ.1.le, hξ.2.le.trans hx.2⟩
        have hξ_dist : dist ξ x < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyx)] at hdist
          linarith only [hξ.1, hdist]
        have hEq' : (f y - f x) / (y - x) = f' ξ := by
          rw [hEq]
          have hSub : x - y ≠ 0 := sub_ne_zero.mpr hyx.ne'
          have hSub' : y - x ≠ 0 := sub_ne_zero.mpr hyx.ne
          field_simp [hSub, hSub']
          ring
        rw [hEq']
        exact hδ hξ_mem hξ_dist

private theorem contDiff_iteratedDeriv_nat {f : ℝ → ℝ} :
    ∀ k m : ℕ, ContDiff ℝ (m + k : ℕ) f → ContDiff ℝ m (iteratedDeriv k f)
  | 0, m, hf => by simpa only [Nat.add_zero, iteratedDeriv_zero] using hf
  | k + 1, m, hf => by
    rw [iteratedDeriv_succ']
    have h1 : ContDiff ℝ (((m + k : ℕ) : WithTop ℕ∞) + 1) f := by
      have hNat : m + (k + 1) = (m + k) + 1 := by omega
      rw [hNat] at hf
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact hf
    exact contDiff_iteratedDeriv_nat k m (contDiff_succ_iff_deriv.mp h1).2.2

private theorem iteratedDeriv_add_shift (k m : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv m f) = iteratedDeriv (k + m) f := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

private theorem iteratedDeriv_affine {f : ℝ → ℝ} {c l : ℝ} :
    ∀ n : ℕ, ContDiff ℝ n f →
      ∀ ζ : ℝ, iteratedDeriv n (fun z => f (c + l * z)) ζ = l ^ n * iteratedDeriv n f (c + l * ζ)
  | 0, _, ζ => by simp
  | n + 1, hf, ζ => by
    have hf_n : ContDiff ℝ n f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have hEq : (iteratedDeriv n fun z => f (c + l * z)) =
        fun z => l ^ n * iteratedDeriv n f (c + l * z) :=
      funext (iteratedDeriv_affine n hf_n)
    rw [iteratedDeriv_succ, hEq]
    have hDiff : Differentiable ℝ (iteratedDeriv n f) :=
      hf.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)
    have hAff : HasDerivAt (fun z : ℝ => c + l * z) l ζ := by
      simpa using ((hasDerivAt_id' ζ).const_mul l).const_add c
    have hComp : HasDerivAt (fun z : ℝ => l ^ n * iteratedDeriv n f (c + l * z))
        (l ^ n * (deriv (iteratedDeriv n f) (c + l * ζ) * l)) ζ :=
      ((hDiff (c + l * ζ)).hasDerivAt.comp ζ hAff).const_mul (l ^ n)
    rw [hComp.deriv, iteratedDeriv_succ]
    ring

private theorem leibniz_abs_le {n : ℕ} {f g : ℝ → ℝ} {F G : ℕ → ℝ} {ζ : ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hF : ∀ k ≤ n, |iteratedDeriv k f ζ| ≤ F k)
    (hG : ∀ k ≤ n, |iteratedDeriv k g ζ| ≤ G k) :
    |iteratedDeriv n (fun x => f x * g x) ζ| ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i * G (n - i) := by
  have hMul : (fun x => f x * g x) = f * g := rfl
  rw [hMul, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hSub_le : n - i ≤ n := Nat.sub_le n i
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hFi : 0 ≤ F i := (abs_nonneg _).trans (hF i hi_le)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hF i hi_le) (Nat.cast_nonneg _))
    (hG (n - i) hSub_le) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hFi)

private theorem leibniz_abs_le_const_mul {n : ℕ} {c : ℝ} {f : ℝ → ℝ} {A : ℝ} {ζ : ℝ}
    (hc : 0 ≤ c) (hf : ContDiff ℝ n f) (hF : |iteratedDeriv n f ζ| ≤ A) :
    |iteratedDeriv n (fun x => c * f x) ζ| ≤ c * A := by
  rw [iteratedDeriv_const_mul c hf.contDiffAt, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hF hc

private def powIterBound (B : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B i * powIterBound B k (j - i)

private theorem powIterBound_nonneg {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j) :
    ∀ k j : ℕ, 0 ≤ powIterBound B k j
  | 0, j => by unfold powIterBound; split_ifs <;> norm_num
  | k + 1, j => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB i)) (powIterBound_nonneg hB k (j - i))

private theorem abs_iteratedDeriv_pow_le {n : ℕ} {f : ℝ → ℝ} {B : ℕ → ℝ} {ζ : ℝ}
    (hf : ContDiff ℝ n f) (hF : ∀ j ≤ n, |iteratedDeriv j f ζ| ≤ B j) :
    ∀ k : ℕ, ∀ j ≤ n, |iteratedDeriv j (fun x => f x ^ k) ζ| ≤ powIterBound B k j
  | 0, j, _ => by
    simp only [pow_zero]
    rcases eq_or_ne j 0 with rfl | hj
    · simp [powIterBound]
    · simp [powIterBound, hj, iteratedDeriv_const]
  | k + 1, j, hj => by
    have hEq : (fun x => f x ^ (k + 1)) = fun x => f x * f x ^ k := by
      ext x; rw [pow_succ']
    rw [hEq]
    have hPow_cd : ContDiff ℝ j (fun x => f x ^ k) := (hf.of_le (Nat.cast_le.mpr hj)).pow k
    have hInd := fun m (hm : m ≤ j) => abs_iteratedDeriv_pow_le hf hF k m (hm.trans hj)
    have hF_j := fun m (hm : m ≤ j) => hF m (hm.trans hj)
    simpa only [powIterBound] using leibniz_abs_le (hf.of_le (Nat.cast_le.mpr hj)) hPow_cd hF_j hInd

private theorem labelJet_succ_of_contDiff {g Z H : ℝ → ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hg : ContDiff ℝ (j + 2) g) (hPos : ∀ s : ℝ, 0 < H s)
    (hHZ : ∀ s : ℝ, H s = g (Z s)) (hZ : ∀ s : ℝ, HasDerivAt Z (H s ^ 2)⁻¹ s) :
    ∀ s : ℝ, H s ^ 3 * deriv (fun x => AppF.Prop01Model.scaledEulerianJet g j (Z x)) s =
      ((j : ℝ) - 1) * AppF.Prop01Model.scaledEulerianJet g 1 (Z s) *
        AppF.Prop01Model.scaledEulerianJet g j (Z s) +
        AppF.Prop01Model.scaledEulerianJet g (j + 1) (Z s) := by
  intro s
  rcases Nat.exists_eq_add_of_le' hj with ⟨k, rfl⟩
  cases k with
  | zero =>
    simp only [Nat.cast_one, sub_self, zero_mul, zero_add]
    have hD1 : Differentiable ℝ (deriv g) := by
      have := hg.differentiable_iteratedDeriv 1 (by norm_num)
      simpa only [iteratedDeriv_one] using this
    have hComp : HasDerivAt (fun x => deriv g (Z x))
        (iteratedDeriv 2 g (Z s) * (H s ^ 2)⁻¹) s := by
      have h := (hD1 (Z s)).hasDerivAt.comp s (hZ s)
      rwa [show deriv (deriv g) = iteratedDeriv 2 g by rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
    have hEq : (fun x => AppF.Prop01Model.scaledEulerianJet g 1 (Z x)) = fun x => deriv g (Z x) := by
      ext x
      simp [AppF.Prop01Model.scaledEulerianJet, iteratedDeriv_one]
    rw [hEq, hComp.deriv]
    simp only [AppF.Prop01Model.scaledEulerianJet, ← hHZ s]
    have hs0 : H s ≠ 0 := (hPos s).ne'
    norm_num
    field_simp [hs0]
  | succ m =>
    have hg_j : Differentiable ℝ (iteratedDeriv (m + 2) g) :=
      hg.differentiable_iteratedDeriv (m + 2) (by
        exact_mod_cast (by omega : m + 2 < m + 1 + 1 + 2))
    have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
    have hZ_s := hZ s
    have hG_s : HasDerivAt (fun x => g (Z x)) (deriv g (Z s) * (H s ^ 2)⁻¹) s :=
      (hg1 (Z s)).hasDerivAt.comp s hZ_s
    have hPow_s : HasDerivAt (fun x => g (Z x) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * g (Z s) ^ m * (deriv g (Z s) * (H s ^ 2)⁻¹)) s :=
      hG_s.pow (m + 1)
    have hDer_s : HasDerivAt (fun x => iteratedDeriv (m + 2) g (Z x))
        (iteratedDeriv (m + 3) g (Z s) * (H s ^ 2)⁻¹) s := by
      have h := (hg_j (Z s)).hasDerivAt.comp s hZ_s
      rwa [← iteratedDeriv_succ] at h
    have hProd_s := hPow_s.mul hDer_s
    change H s ^ 3 * deriv ((fun x => g (Z x) ^ (m + 1)) *
        fun x => iteratedDeriv (m + 2) g (Z x)) s = _
    rw [hProd_s.deriv]
    simp only [AppF.Prop01Model.scaledEulerianJet, Nat.reduceSub, Nat.add_sub_cancel,
      pow_zero, one_mul, iteratedDeriv_one]
    have hs0 : H s ≠ 0 := (hPos s).ne'
    have hg0 : g (Z s) ≠ 0 := (hHZ s ▸ hPos s).ne'
    rw [← hHZ s]
    push_cast
    field_simp [hs0, hg0]
    ring

end CalculusHelpers

section HigherJetsAndForcing

private theorem rpow_half_monotone_bounds {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    (1 : ℝ) ≤ lam ^ (-1 / 2 : ℝ) ∧ lam ^ (-1 / 2 : ℝ) ≤ lam ^ (-3 / 2 : ℝ) ∧
      lam ^ (2 : ℝ) * lam ^ (-3 / 2 : ℝ) = lam ^ (1 / 2 : ℝ) ∧
      lam ^ (2 : ℝ) * lam ^ (-1 / 2 : ℝ) ≤ lam ^ (1 / 2 : ℝ) := by
  have h1 : (1 : ℝ) ≤ lam ^ (-1 / 2 : ℝ) := by
    rw [show (1 : ℝ) = lam ^ (0 : ℝ) from (Real.rpow_zero lam).symm]
    exact Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam_le (by norm_num)
  have h2 : lam ^ (-1 / 2 : ℝ) ≤ lam ^ (-3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam_le (by norm_num)
  have h3 : lam ^ (2 : ℝ) * lam ^ (-3 / 2 : ℝ) = lam ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hlam_pos]
    norm_num
  have h4 : lam ^ (2 : ℝ) * lam ^ (-1 / 2 : ℝ) ≤ lam ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hlam_pos]
    exact Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam_le (by norm_num)
  exact ⟨h1, h2, h3, h4⟩

private theorem profile_one_ge_one : 1 ≤ profile deltaZero two_lt_deltaZero 1 := by
  have hUnif := Prop01ChartBridge.exists_s06_uniform_constants
    (C₅ := 0) (CR0 := 0) (ΨR := 0) (Cσ := 0) (cLowEff := 1) (K_pair := 0)
    le_rfl le_rfl le_rfl le_rfl one_pos le_rfl
  exact hUnif.choose_spec.2.1

set_option maxHeartbeats 1600000 in
/-- Uniform `O(lam^{1/2})` core forcing derivative bound for `j ∈ {3, 4}` on `[-1/16, 1/16]`
derived directly from `ClosureEstimates` (`GradedJets` + `RemainderClosure`). -/
theorem exists_core_forcing_uniform_bound {C₅ CR0 ΨR Cσ cLowEff B_s06 : ℝ}
    (hC₅ : 0 ≤ C₅) (_hCR0 : 0 ≤ CR0) (hΨR : 0 ≤ ΨR) (hCσ : 0 ≤ Cσ)
    (hcLow : 0 < cLowEff) (_hBs06 : 1 ≤ B_s06) :
    ∃ K_core ≥ (0 : ℝ),
      ∀ {L ε m l c Tc : ℝ} {h : AddCircle L → ℝ} {Z E R : ℝ → ℝ} {a : ℕ → ℝ → ℝ},
        0 < m → 0 < l → m ^ (3 : ℕ) / l ≤ 1 →
        0 ≤ ε → Tc / m ∈ Icc 1 2 →
        cLowEff * ε ≤ m ^ deltaZero / l →
        ContDiff ℝ 10 (liftCircle L h) →
        ContDiff ℝ 10 (fun s => liftCircle L h (Z s)) →
        ContDiff ℝ 8 E →
        ContDiff ℝ 8 R →
        (∀ s : ℝ, 0 < liftCircle L h (Z s)) →
        (∀ s : ℝ, HasDerivAt Z ((liftCircle L h (Z s)) ^ 2)⁻¹ s) →
        (∀ s : ℝ, R s = E s - ((3 * liftCircle L h (Z s) + Tc) * liftCircle L h (Z s) *
          iteratedDeriv 2 (liftCircle L h) (Z s) +
          (liftCircle L h (Z s) - 3 * Tc) * deriv (liftCircle L h) (Z s) ^ 2) / 4) →
        (∀ j ∈ Icc 1 10, ∀ s : ℝ,
          a j s = AppF.Prop01Model.scaledEulerianJet (liftCircle L h) j (Z s)) →
        AppF.Lemma04Statement.ClosureEstimates C₅ CR0 ΨR Cσ ε Tc
          (fun s => liftCircle L h (Z s)) E R a →
        (∀ ζ ∈ Icc (-1 / 16 : ℝ) (1 / 16),
          1 ≤ liftCircle L h (Z (c + l * ζ)) / m ∧
          liftCircle L h (Z (c + l * ζ)) / m ≤ profile deltaZero two_lt_deltaZero 1) →
        (∀ j ≤ 4, ∀ ζ ∈ Icc (-1 / 16 : ℝ) (1 / 16),
          |iteratedDeriv j (fun z => liftCircle L h (Z (c + l * z)) / m) ζ| ≤ B_s06) →
        ∀ j : ℕ, j = 3 ∨ j = 4 → ∀ ζ ∈ Icc (-1 / 16 : ℝ) (1 / 16),
          |iteratedDeriv j (fun z => E (c + l * z) / liftCircle L h (Z (c + l * z))) ζ| ≤
            K_core * (m ^ (3 : ℕ) / l) ^ (1 / 2 : ℝ) := by
  let M_X := profile deltaZero two_lt_deltaZero 1
  have hMX : 1 ≤ M_X := profile_one_ge_one
  let cS := Cσ / cLowEff
  let B₀ := max B_s06 1
  have hB₀_ge : 1 ≤ B₀ := le_max_right _ _
  have hB₀_nn : 0 ≤ B₀ := zero_le_one.trans hB₀_ge
  let P_X := powIterBound (fun _ => B₀)
  have hPX_nn : ∀ k j, 0 ≤ P_X k j := powIterBound_nonneg fun _ => hB₀_nn
  let C_a := max 1 (C₅ * (cS * M_X ^ AppF.Lemma04Statement.omega))
  have hCa_ge : 1 ≤ C_a := le_max_left _ _
  have hCa_nn : 0 ≤ C_a := zero_le_one.trans hCa_ge
  let B_R4_1 :=
    14 * ∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * P_X 10 i *
        ∑ k ∈ Finset.range (1 - i + 1), ((1 - i).choose k : ℝ) * B₀ * B₀ +
      8 * ∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * P_X 10 i * P_X 2 (1 - i) +
      58 * ∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * P_X 9 i *
        ∑ k ∈ Finset.range (1 - i + 1), ((1 - i).choose k : ℝ) * P_X 2 k * B₀ +
      24 * ∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * P_X 8 i * P_X 4 (1 - i)
  have hBR4_1_nn : 0 ≤ B_R4_1 := by
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn _ _))
          (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB₀_nn) hB₀_nn))
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn _ _)) (hPX_nn _ _))
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn _ _))
          (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn _ _)) hB₀_nn))
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn _ _)) (hPX_nn _ _))
  let B_a92 := C_a ^ (9 / 2 : ℝ)
  have hBa92_nn : 0 ≤ B_a92 := Real.rpow_nonneg hCa_nn _
  let B_P4_1 := 3 * C_a ^ 5 + B_a92
  have hBP4_1_nn : 0 ≤ B_P4_1 := add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCa_nn 5)) hBa92_nn
  let B_X5 := B_P4_1 + P_X 11 1 * B₀ + B_R4_1
  have hBX5_nn : 0 ≤ B_X5 := add_nonneg (add_nonneg hBP4_1_nn (mul_nonneg (hPX_nn 11 1) hB₀_nn)) hBR4_1_nn
  let B_X_up5 := fun j => if j ≤ 4 then B₀ else B_X5
  have hUp5_nn : ∀ j, 0 ≤ B_X_up5 j := fun j => by
    dsimp only [B_X_up5]; split_ifs <;> first | exact hB₀_nn | exact hBX5_nn
  let B_R4_2 :=
    14 * ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P_X 10 i *
        ∑ k ∈ Finset.range (2 - i + 1), ((2 - i).choose k : ℝ) * B₀ * B_X_up5 (2 - i - k + 3) +
      8 * ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P_X 10 i * P_X 2 (2 - i) +
      58 * ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P_X 9 i *
        ∑ k ∈ Finset.range (2 - i + 1), ((2 - i).choose k : ℝ) * P_X 2 k * B₀ +
      24 * ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P_X 8 i * P_X 4 (2 - i)
  have hBR4_2_nn : 0 ≤ B_R4_2 := by
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn 10 i))
          (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB₀_nn) (hUp5_nn _)))
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn 10 i)) (hPX_nn 2 _))
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn 9 i))
          (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn 2 k)) hB₀_nn))
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn 8 i)) (hPX_nn 4 _))
  let B_P4_2 := 3 * B₀ * B_P4_1 + (3 * C_a ^ 6 + 3 * C_a * (3 * C_a ^ 5 + B_a92) +
    4 * C_a * B_a92 + B_a92)
  have hBP4_2_nn : 0 ≤ B_P4_2 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB₀_nn) hBP4_1_nn)
    (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCa_nn 6))
      (mul_nonneg (mul_nonneg (by norm_num) hCa_nn)
        (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCa_nn 5)) hBa92_nn)))
      (mul_nonneg (mul_nonneg (by norm_num) hCa_nn) hBa92_nn)) hBa92_nn)
  let B_X6 := B_P4_2 + 2 * P_X 11 1 * B_X5 + P_X 11 2 * B₀ + B_R4_2
  have hBX6_nn : 0 ≤ B_X6 := add_nonneg (add_nonneg (add_nonneg hBP4_2_nn
    (mul_nonneg (mul_nonneg (by norm_num) (hPX_nn 11 1)) hBX5_nn))
    (mul_nonneg (hPX_nn 11 2) hB₀_nn)) hBR4_2_nn
  let B_X_up6 := fun j => if j ≤ 4 then B₀ else if j = 5 then B_X5 else B_X6
  have hUp6_nn : ∀ j, 0 ≤ B_X_up6 j := fun j => by
    dsimp only [B_X_up6]; split_ifs <;> first | exact hB₀_nn | exact hBX5_nn | exact hBX6_nn
  let B_Q (n : ℕ) :=
    ((∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (3 * B₀ + 2) * P_X 4 (i - k)) *
        B_X_up6 (n - i + 2)) +
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (7 * B₀ + 2) * P_X 3 (i - k)) *
        (∑ k ∈ Finset.range (n - i + 1), ((n - i).choose k : ℝ) *
          B_X_up6 (k + 1) * B_X_up6 (n - i - k + 1))) / 4
  let B_rem := ΨR * max 1 (cS * M_X ^ AppF.Lemma04Statement.omega) ^ (9 / 2 : ℝ)
  let K_core := B_rem + max (B_Q 3) (B_Q 4)
  have hBQ_nn : ∀ n, 0 ≤ B_Q n := fun n => by
    refine div_nonneg (add_nonneg ?_ ?_) (by norm_num)
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hB₀_nn])) (hPX_nn 4 _)))
        (hUp6_nn _)
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hB₀_nn])) (hPX_nn 3 _)))
        (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hUp6_nn _)) (hUp6_nn _))
  refine ⟨K_core, add_nonneg (mul_nonneg hΨR (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
    (le_trans (hBQ_nn 3) (le_max_left _ _)), ?_⟩
  intro L ε m l c Tc h Z E R a hm hl hlam_le hε hq hScale hg_cd hH_cd hE_cd hR_cd
    hPos hZ hR_eq ha_eq hClos hX_box hX_pt j hj ζ hζ
  let g := liftCircle L h
  let H := fun s => g (Z s)
  let X := fun z => H (c + l * z) / m
  let lam := m ^ (3 : ℕ) / l
  have hlam_pos : 0 < lam := div_pos (pow_pos hm 3) hl
  obtain ⟨hLam1, hLam13, hLam23, hLam21⟩ := rpow_half_monotone_bounds hlam_pos hlam_le
  have hX_cd : ContDiff ℝ 10 X :=
    (hH_cd.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const m
  have hK₀_pt : ∀ k ≤ 4, ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16), |iteratedDeriv k X z| ≤ B₀ :=
    fun k hk z hz => (hX_pt k hk z hz).trans (le_max_left _ _)
  have hK₀_box : ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16), 1 ≤ X z ∧ X z ≤ M_X := hX_box
  -- Step 1: `a k (c + l * z)` bounds from `GradedJets`
  have hLS_le : ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16),
      AppF.Lemma04Statement.localScale Cσ ε (H (c + l * z)) ≤
        cS * M_X ^ AppF.Lemma04Statement.omega * lam := by
    intro z hz
    have hHz : H (c + l * z) = m * X z := by
      change H (c + l * z) = m * (H (c + l * z) / m)
      field_simp [hm.ne']
    rw [hHz]
    have hω : 0 < AppF.Lemma04Statement.omega := by
      change 0 < 3 - deltaZero; linarith only [deltaZero_bounds.2]
    have hmX_pos : 0 < m * X z := mul_pos hm (zero_lt_one.trans_le (hK₀_box z hz).1)
    have hMin_pos : 0 < min 1 (m * X z) := lt_min zero_lt_one hmX_pos
    have hMin_le : min 1 (m * X z) ^ AppF.Lemma04Statement.omega ≤
        (m * X z) ^ AppF.Lemma04Statement.omega :=
      Real.rpow_le_rpow hMin_pos.le (min_le_right _ _) hω.le
    have hX_rpow : X z ^ AppF.Lemma04Statement.omega ≤ M_X ^ AppF.Lemma04Statement.omega :=
      Real.rpow_le_rpow (zero_le_one.trans (hK₀_box z hz).1) (hK₀_box z hz).2 hω.le
    have hε_le : ε ≤ (m ^ deltaZero / l) / cLowEff :=
      (le_div_iff₀ hcLow).2 (by linarith only [hScale])
    have hPow3 : m ^ deltaZero * m ^ AppF.Lemma04Statement.omega = m ^ (3 : ℕ) := by
      rw [← Real.rpow_add hm]
      have hExp : deltaZero + AppF.Lemma04Statement.omega = ((3 : ℕ) : ℝ) := by
        change deltaZero + (3 - deltaZero) = 3; ring
      rw [hExp, Real.rpow_natCast]
    calc AppF.Lemma04Statement.localScale Cσ ε (m * X z)
        = Cσ * ε * min 1 (m * X z) ^ AppF.Lemma04Statement.omega := rfl
      _ ≤ Cσ * ((m ^ deltaZero / l) / cLowEff) * (m * X z) ^ AppF.Lemma04Statement.omega := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hε_le hCσ) hMin_le
            (Real.rpow_nonneg hMin_pos.le _) (by positivity)
      _ = cS * ((m ^ deltaZero * m ^ AppF.Lemma04Statement.omega) / l) *
            X z ^ AppF.Lemma04Statement.omega := by
          rw [Real.mul_rpow hm.le (zero_le_one.trans (hK₀_box z hz).1)]
          ring
      _ = cS * lam * X z ^ AppF.Lemma04Statement.omega := by rw [hPow3]
      _ ≤ cS * M_X ^ AppF.Lemma04Statement.omega * lam := by
          nlinarith [mul_nonneg (div_nonneg hCσ hcLow.le) hlam_pos.le, hX_rpow]
  have ha_bd : ∀ k ∈ Icc (1 : ℕ) 10, ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16),
      |a k (c + l * z)| ≤ C_a ^ min (k : ℝ) (9 / 2 : ℝ) * lam ^ min (k : ℝ) (9 / 2 : ℝ) := by
    intro k hk z hz
    have hGj := hClos.1 (c + l * z) k hk
    have hk_pos : 0 < min (k : ℝ) AppF.Lemma04Statement.kappa := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      change 0 < min (k : ℝ) (4 + 1 / 2)
      exact lt_min (by linarith only [hk1]) (by norm_num)
    have hPow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hGj hk_pos.le
    have hLS_nn : 0 ≤ AppF.Lemma04Statement.localScale Cσ ε (H (c + l * z)) := by
      change 0 ≤ Cσ * ε * min 1 (H (c + l * z)) ^ AppF.Lemma04Statement.omega
      exact mul_nonneg (mul_nonneg hCσ hε) (Real.rpow_nonneg (le_min zero_le_one (hPos _).le) _)
    rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one,
      Real.mul_rpow hC₅ hLS_nn] at hPow
    have hLS_z := hLS_le z hz
    have hKappa : AppF.Lemma04Statement.kappa = 9 / 2 := by
      change 4 + 1 / 2 = (9 / 2 : ℝ); norm_num
    rw [hKappa] at hPow hk_pos
    calc |a k (c + l * z)|
        ≤ C₅ ^ min (k : ℝ) (9 / 2) *
            AppF.Lemma04Statement.localScale Cσ ε (H (c + l * z)) ^ min (k : ℝ) (9 / 2) := hPow
      _ ≤ C₅ ^ min (k : ℝ) (9 / 2) *
            (cS * M_X ^ AppF.Lemma04Statement.omega * lam) ^ min (k : ℝ) (9 / 2) := by
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hLS_nn hLS_z hk_pos.le) (Real.rpow_nonneg hC₅ _)
      _ = (C₅ * (cS * M_X ^ AppF.Lemma04Statement.omega)) ^ min (k : ℝ) (9 / 2) *
            lam ^ min (k : ℝ) (9 / 2) := by
          have hcS_nn : 0 ≤ cS * M_X ^ AppF.Lemma04Statement.omega :=
            mul_nonneg (div_nonneg hCσ hcLow.le) (Real.rpow_nonneg (zero_le_one.trans hMX) _)
          rw [Real.mul_rpow hcS_nn hlam_pos.le, ← mul_assoc, ← Real.mul_rpow hC₅ hcS_nn]
      _ ≤ C_a ^ min (k : ℝ) (9 / 2) * lam ^ min (k : ℝ) (9 / 2) := by
          gcongr
          exact le_max_right _ _
  -- Step 2: `a k (c + l * z) = lam ^ k * P_fun k z` for `k = 1..4`
  let P_fun (k : ℕ) (z : ℝ) : ℝ :=
    AppF.Lemma02NeckAlgebra.jetPolynomial k (X z) (fun i => iteratedDeriv (i.val + 1) X z)
  have hA1_eq : ∀ z : ℝ, a 1 (c + l * z) = lam * P_fun 1 z := by
    intro z
    rw [ha_eq 1 (by norm_num)]
    have hL1 := Prop01JetBridge.labelJet_one_eq (hg_cd.of_le (by norm_num)) hPos (fun _ => rfl) hZ (c + l * z)
    change AppF.Prop01Model.scaledEulerianJet g 1 (Z (c + l * z)) = _
    rw [hL1]
    have hAff1 : l * deriv H (c + l * z) = m * deriv X z := by
      have h1 := iteratedDeriv_affine (f := H) (c := c) (l := l) 1 (hH_cd.of_le (by norm_num)) z
      rw [iteratedDeriv_one, iteratedDeriv_one] at h1
      have hX_deriv : deriv X z = deriv (fun w => H (c + l * w)) z / m := by
        change deriv (fun w => H (c + l * w) / m) z = _
        rw [deriv_div_const]
      rw [hX_deriv, h1, pow_one]
      have hm0 : m ≠ 0 := hm.ne'
      field_simp [hm0]
    have hH_eq : liftCircle L h (Z (c + l * z)) = m * X z := by
      change H (c + l * z) = m * (H (c + l * z) / m); field_simp [hm.ne']
    have hDeriv_eq : deriv (fun s => liftCircle L h (Z s)) (c + l * z) = (m / l) * deriv X z := by
      have hl0 : l ≠ 0 := hl.ne'
      field_simp [hl0] at hAff1 ⊢
      linarith only [hAff1]
    rw [hH_eq, hDeriv_eq]
    simp only [P_fun, AppF.Lemma02NeckAlgebra.jetPolynomial, Fin.val_zero, zero_add, iteratedDeriv_one, lam]
    ring
  have hAJ_succ : ∀ k ∈ Icc (1 : ℕ) 5, ∀ z : ℝ,
      HasDerivAt (fun w => a k (c + l * w))
        ((lam * X z ^ 3)⁻¹ * (((k : ℝ) - 1) * a 1 (c + l * z) * a k (c + l * z) +
          a (k + 1) (c + l * z))) z := by
    intro k hk z
    have hk1 : 1 ≤ k := hk.1
    have hk5 : k ≤ 5 := hk.2
    have hEq_k : (fun w => a k (c + l * w)) =
        fun w => AppF.Prop01Model.scaledEulerianJet g k (Z (c + l * w)) := by
      ext w; exact ha_eq k ⟨hk1, hk5.trans (by norm_num)⟩ _
    rw [hEq_k]
    have hg_k2 : ContDiff ℝ (k + 2 : ℕ) g := hg_cd.of_le (by exact_mod_cast (by omega : k + 2 ≤ 10))
    have hSucc := labelJet_succ_of_contDiff hk1 hg_k2 hPos (fun _ => rfl) hZ (c + l * z)
    have hg_k : Differentiable ℝ (fun s => AppF.Prop01Model.scaledEulerianJet g k (Z s)) := by
      have hZ_diff : Differentiable ℝ Z := fun s => (hZ s).differentiableAt
      rcases Nat.exists_eq_add_of_le' hk1 with ⟨m', rfl⟩
      have hm5 : m' + 1 ≤ 5 := hk5
      have hG_diff : Differentiable ℝ g := hg_cd.differentiable (by norm_num)
      have hJet_diff : Differentiable ℝ (iteratedDeriv (m' + 1) g) :=
        hg_cd.differentiable_iteratedDeriv (m' + 1) (by exact_mod_cast (by omega : m' + 1 < 10))
      exact ((hG_diff.comp hZ_diff).pow m').mul (hJet_diff.comp hZ_diff)
    have hAff : HasDerivAt (fun w : ℝ => c + l * w) l z := by
      simpa using ((hasDerivAt_id' z).const_mul l).const_add c
    have hComp := (hg_k (c + l * z)).hasDerivAt.comp z hAff
    have hH_eq : H (c + l * z) = m * X z := by
      change H (c + l * z) = m * (H (c + l * z) / m); field_simp [hm.ne']
    have hDeriv_eq : deriv (fun s => AppF.Prop01Model.scaledEulerianJet g k (Z s)) (c + l * z) =
        (H (c + l * z) ^ 3)⁻¹ *
          (((k : ℝ) - 1) * a 1 (c + l * z) * a k (c + l * z) + a (k + 1) (c + l * z)) := by
      have hk10 : k + 1 ∈ Icc 1 10 := ⟨by linarith only [hk1], by linarith only [hk5]⟩
      have hk_Icc : k ∈ Icc 1 10 := ⟨hk1, hk5.trans (by norm_num)⟩
      have hSucc' := hSucc
      rw [← ha_eq 1 (by norm_num), ← ha_eq k hk_Icc, ← ha_eq (k + 1) hk10] at hSucc'
      have hH0 : H (c + l * z) ≠ 0 := (hPos _).ne'
      rw [← hSucc']
      field_simp [hH0]
      ring
    refine hComp.congr_deriv ?_
    rw [hDeriv_eq, hH_eq]
    have hm0 : m ≠ 0 := hm.ne'
    have hl0 : l ≠ 0 := hl.ne'
    have hX0 : X z ≠ 0 := (div_pos (hPos _) hm).ne'
    dsimp only [lam]
    field_simp [hm0, hl0, hX0]
  have hP2_deriv : ∀ z : ℝ, HasDerivAt (P_fun 1)
      (X z ^ 2 * iteratedDeriv 2 X z + 2 * X z * deriv X z ^ 2) z := by
    intro z
    have h1 : HasDerivAt X (deriv X z) z := (hX_cd.differentiable (by norm_num) z).hasDerivAt
    have h2 : HasDerivAt (deriv X) (iteratedDeriv 2 X z) z := by
      have h := (hX_cd.differentiable_iteratedDeriv 1 (by norm_num) z).hasDerivAt
      rwa [iteratedDeriv_one,
        show deriv (deriv X) = iteratedDeriv 2 X by rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
    have hEq : P_fun 1 = fun w => X w ^ 2 * deriv X w := by
      ext w; simp [P_fun, AppF.Lemma02NeckAlgebra.jetPolynomial, iteratedDeriv_one]
    rw [hEq]
    exact ((h1.pow 2).mul h2).congr_deriv (by norm_num; ring)
  have hA2_eq : ∀ z : ℝ, a 2 (c + l * z) = lam ^ 2 * P_fun 2 z := by
    intro z
    have hComp : HasDerivAt (fun w => a 1 (c + l * w)) (lam * deriv (P_fun 1) z) z := by
      have hEq : (fun w => a 1 (c + l * w)) = fun w => lam * P_fun 1 w := funext hA1_eq
      rw [hEq]
      exact ((hP2_deriv z).const_mul lam).congr_deriv (by rw [(hP2_deriv z).deriv])
    have hRHS := hAJ_succ 1 (by norm_num) z
    have hEqD := hComp.unique hRHS
    rw [(hP2_deriv z).deriv] at hEqD
    have hX0 : X z ≠ 0 := (div_pos (hPos _) hm).ne'
    have hlam0 : lam ≠ 0 := hlam_pos.ne'
    simp only [Nat.cast_one, sub_self, zero_mul, zero_add] at hEqD
    have hSolve : a 2 (c + l * z) =
        lam ^ 2 * X z ^ 3 * (X z ^ 2 * iteratedDeriv 2 X z + 2 * X z * deriv X z ^ 2) := by
      field_simp [hlam0, hX0] at hEqD
      linarith only [hEqD]
    rw [hSolve]
    simp only [P_fun, AppF.Lemma02NeckAlgebra.jetPolynomial, Fin.val_zero, Fin.val_one, zero_add,
      Nat.reduceAdd, iteratedDeriv_one]
    ring
  have hP3_deriv : ∀ z : ℝ, HasDerivAt (P_fun 2)
      (X z ^ 5 * iteratedDeriv 3 X z + 5 * X z ^ 4 * deriv X z * iteratedDeriv 2 X z +
        4 * X z ^ 4 * deriv X z * iteratedDeriv 2 X z + 8 * X z ^ 3 * deriv X z ^ 3) z := by
    intro z
    have h1 : HasDerivAt X (deriv X z) z := (hX_cd.differentiable (by norm_num) z).hasDerivAt
    have h2 : HasDerivAt (deriv X) (iteratedDeriv 2 X z) z := by
      have h := (hX_cd.differentiable_iteratedDeriv 1 (by norm_num) z).hasDerivAt
      rwa [iteratedDeriv_one,
        show deriv (deriv X) = iteratedDeriv 2 X by rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
    have h3 : HasDerivAt (iteratedDeriv 2 X) (iteratedDeriv 3 X z) z := by
      have h := (hX_cd.differentiable_iteratedDeriv 2 (by norm_num) z).hasDerivAt
      rwa [← iteratedDeriv_succ] at h
    have hEq : P_fun 2 = fun w => X w ^ 5 * iteratedDeriv 2 X w + 2 * X w ^ 4 * deriv X w ^ 2 := by
      ext w; simp [P_fun, AppF.Lemma02NeckAlgebra.jetPolynomial, iteratedDeriv_one]
    rw [hEq]
    exact (((h1.pow 5).mul h3).add (((h1.pow 4).const_mul 2).mul (h2.pow 2))).congr_deriv (by norm_num; ring)
  have hA3_eq : ∀ z : ℝ, a 3 (c + l * z) = lam ^ 3 * P_fun 3 z := by
    intro z
    have hComp : HasDerivAt (fun w => a 2 (c + l * w)) (lam ^ 2 * deriv (P_fun 2) z) z := by
      have hEq : (fun w => a 2 (c + l * w)) = fun w => lam ^ 2 * P_fun 2 w := funext hA2_eq
      rw [hEq]
      exact ((hP3_deriv z).const_mul (lam ^ 2)).congr_deriv (by rw [(hP3_deriv z).deriv])
    have hRHS := hAJ_succ 2 (by norm_num) z
    have hEqD := hComp.unique hRHS
    rw [(hP3_deriv z).deriv, hA1_eq z, hA2_eq z] at hEqD
    have hX0 : X z ≠ 0 := (div_pos (hPos _) hm).ne'
    have hlam0 : lam ≠ 0 := hlam_pos.ne'
    have hSolve : a 3 (c + l * z) = lam ^ 3 * (X z ^ 3 * (X z ^ 5 * iteratedDeriv 3 X z +
        5 * X z ^ 4 * deriv X z * iteratedDeriv 2 X z +
        4 * X z ^ 4 * deriv X z * iteratedDeriv 2 X z + 8 * X z ^ 3 * deriv X z ^ 3) -
        P_fun 1 z * P_fun 2 z) := by
      have hMul := congrArg (fun t => (lam * X z ^ 3) * t) hEqD
      have hDen : lam * X z ^ 3 ≠ 0 := mul_ne_zero hlam0 (pow_ne_zero 3 hX0)
      rw [mul_inv_cancel_left₀ hDen] at hMul
      rw [show (((2 : ℕ) : ℝ) - 1) = 1 from by norm_num] at hMul
      calc a 3 (c + l * z)
          = (1 * (lam * P_fun 1 z) * (lam ^ 2 * P_fun 2 z) + a 3 (c + l * z)) -
              lam ^ 3 * P_fun 1 z * P_fun 2 z := by ring
        _ = (lam * X z ^ 3) * (lam ^ 2 * (X z ^ 5 * iteratedDeriv 3 X z +
              5 * X z ^ 4 * deriv X z * iteratedDeriv 2 X z +
              4 * X z ^ 4 * deriv X z * iteratedDeriv 2 X z + 8 * X z ^ 3 * deriv X z ^ 3)) -
              lam ^ 3 * P_fun 1 z * P_fun 2 z := by rw [← hMul]
        _ = _ := by ring
    rw [hSolve]
    simp only [P_fun, AppF.Lemma02NeckAlgebra.jetPolynomial, Fin.val_zero, Fin.val_one,
      Fin.val_two, zero_add, Nat.reduceAdd, iteratedDeriv_one]
    ring
  have hP4_deriv : ∀ z : ℝ, HasDerivAt (P_fun 3)
      (X z ^ 8 * iteratedDeriv 4 X z + 8 * X z ^ 7 * deriv X z * iteratedDeriv 3 X z +
        8 * (X z ^ 7 * deriv X z * iteratedDeriv 3 X z + X z ^ 7 * iteratedDeriv 2 X z ^ 2 +
          7 * X z ^ 6 * deriv X z ^ 2 * iteratedDeriv 2 X z) +
        6 * (X z ^ 6 * 3 * deriv X z ^ 2 * iteratedDeriv 2 X z + 6 * X z ^ 5 * deriv X z ^ 4)) z := by
    intro z
    have h1 : HasDerivAt X (deriv X z) z := (hX_cd.differentiable (by norm_num) z).hasDerivAt
    have h2 : HasDerivAt (deriv X) (iteratedDeriv 2 X z) z := by
      have h := (hX_cd.differentiable_iteratedDeriv 1 (by norm_num) z).hasDerivAt
      rwa [iteratedDeriv_one,
        show deriv (deriv X) = iteratedDeriv 2 X by rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
    have h3 : HasDerivAt (iteratedDeriv 2 X) (iteratedDeriv 3 X z) z := by
      have h := (hX_cd.differentiable_iteratedDeriv 2 (by norm_num) z).hasDerivAt
      rwa [← iteratedDeriv_succ] at h
    have h4 : HasDerivAt (iteratedDeriv 3 X) (iteratedDeriv 4 X z) z := by
      have h := (hX_cd.differentiable_iteratedDeriv 3 (by norm_num) z).hasDerivAt
      rwa [← iteratedDeriv_succ] at h
    have hEq : P_fun 3 = fun w => X w ^ 8 * iteratedDeriv 3 X w +
        8 * X w ^ 7 * deriv X w * iteratedDeriv 2 X w + 6 * X w ^ 6 * deriv X w ^ 3 := by
      ext w; simp [P_fun, AppF.Lemma02NeckAlgebra.jetPolynomial, iteratedDeriv_one]
    rw [hEq]
    exact ((((h1.pow 8).mul h4).add (((((h1.pow 7).const_mul 8).mul h2).mul h3))).add
      (((h1.pow 6).const_mul 6).mul (h2.pow 3))).congr_deriv (by norm_num; ring)
  have hA4_eq : ∀ z : ℝ, a 4 (c + l * z) = lam ^ 4 * P_fun 4 z := by
    intro z
    have hComp : HasDerivAt (fun w => a 3 (c + l * w)) (lam ^ 3 * deriv (P_fun 3) z) z := by
      have hEq : (fun w => a 3 (c + l * w)) = fun w => lam ^ 3 * P_fun 3 w := funext hA3_eq
      rw [hEq]
      exact ((hP4_deriv z).const_mul (lam ^ 3)).congr_deriv (by rw [(hP4_deriv z).deriv])
    have hRHS := hAJ_succ 3 (by norm_num) z
    have hEqD := hComp.unique hRHS
    rw [(hP4_deriv z).deriv, hA1_eq z, hA3_eq z] at hEqD
    have hX0 : X z ≠ 0 := (div_pos (hPos _) hm).ne'
    have hlam0 : lam ≠ 0 := hlam_pos.ne'
    have hSolve : a 4 (c + l * z) = lam ^ 4 * (X z ^ 3 * (X z ^ 8 * iteratedDeriv 4 X z +
        8 * X z ^ 7 * deriv X z * iteratedDeriv 3 X z +
        8 * (X z ^ 7 * deriv X z * iteratedDeriv 3 X z + X z ^ 7 * iteratedDeriv 2 X z ^ 2 +
          7 * X z ^ 6 * deriv X z ^ 2 * iteratedDeriv 2 X z) +
        6 * (X z ^ 6 * 3 * deriv X z ^ 2 * iteratedDeriv 2 X z + 6 * X z ^ 5 * deriv X z ^ 4)) -
        2 * P_fun 1 z * P_fun 3 z) := by
      have hMul := congrArg (fun t => (lam * X z ^ 3) * t) hEqD
      have hDen : lam * X z ^ 3 ≠ 0 := mul_ne_zero hlam0 (pow_ne_zero 3 hX0)
      rw [mul_inv_cancel_left₀ hDen] at hMul
      rw [show (((3 : ℕ) : ℝ) - 1) = 2 from by norm_num] at hMul
      calc a 4 (c + l * z)
          = (2 * (lam * P_fun 1 z) * (lam ^ 3 * P_fun 3 z) + a 4 (c + l * z)) -
              2 * lam ^ 4 * P_fun 1 z * P_fun 3 z := by ring
        _ = (lam * X z ^ 3) * (lam ^ 3 * (X z ^ 8 * iteratedDeriv 4 X z +
              8 * X z ^ 7 * deriv X z * iteratedDeriv 3 X z +
              8 * (X z ^ 7 * deriv X z * iteratedDeriv 3 X z + X z ^ 7 * iteratedDeriv 2 X z ^ 2 +
                7 * X z ^ 6 * deriv X z ^ 2 * iteratedDeriv 2 X z) +
              6 * (X z ^ 6 * 3 * deriv X z ^ 2 * iteratedDeriv 2 X z + 6 * X z ^ 5 * deriv X z ^ 4))) -
              2 * lam ^ 4 * P_fun 1 z * P_fun 3 z := by rw [← hMul]
        _ = _ := by ring
    rw [hSolve]
    simp only [P_fun, AppF.Lemma02NeckAlgebra.jetPolynomial, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, zero_add, Nat.reduceAdd, iteratedDeriv_one]
    ring
  -- Step 3: `deriv P_fun 4` and `iteratedDeriv 2 (P_fun 4)` -> `X^(5)` and `X^(6)`
  let R₄ (z : ℝ) : ℝ := 14 * (X z ^ 10 * (iteratedDeriv 1 X z * iteratedDeriv 3 X z)) +
    8 * (X z ^ 10 * iteratedDeriv 2 X z ^ 2) +
    58 * (X z ^ 9 * (iteratedDeriv 1 X z ^ 2 * iteratedDeriv 2 X z)) +
    24 * (X z ^ 8 * iteratedDeriv 1 X z ^ 4)
  have hP4_split : P_fun 4 = fun z => X z ^ 11 * iteratedDeriv 4 X z + R₄ z := by
    ext z
    dsimp only [P_fun, AppF.Lemma02NeckAlgebra.jetPolynomial, R₄]
    norm_num
    ring
  have hXd_cd : ∀ k ≤ 6, ContDiff ℝ 4 (iteratedDeriv k X) := fun k hk =>
    contDiff_iteratedDeriv_nat k 4 (hX_cd.of_le (by exact_mod_cast (by omega : 4 + k ≤ 10)))
  have hR4_cd : ContDiff ℝ 4 R₄ := by
    have h0 := hXd_cd 0 (by omega)
    have h1 := hXd_cd 1 (by omega)
    have h2 := hXd_cd 2 (by omega)
    have h3 := hXd_cd 3 (by omega)
    rw [iteratedDeriv_zero] at h0
    exact (((((contDiff_const (c := (14 : ℝ))).mul ((h0.pow 10).mul (h1.mul h3))).add
        ((contDiff_const (c := (8 : ℝ))).mul ((h0.pow 10).mul (h2.pow 2))))).add
        ((contDiff_const (c := (58 : ℝ))).mul ((h0.pow 9).mul ((h1.pow 2).mul h2)))).add
        ((contDiff_const (c := (24 : ℝ))).mul ((h0.pow 8).mul (h1.pow 4)))
  have hP4_rhs : ∀ z : ℝ, HasDerivAt (P_fun 4)
      (lam ^ (-5 : ℤ) * X z ^ (-3 : ℤ) *
        (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z))) z := by
    intro z
    have hEq : P_fun 4 = fun w => lam ^ (-4 : ℤ) * a 4 (c + l * w) := by
      ext w
      rw [hA4_eq w]
      have hlam0 : lam ≠ 0 := hlam_pos.ne'
      rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, zpow_neg, zpow_natCast]
      field_simp [hlam0]
    rw [hEq]
    have hA4_d := (hAJ_succ 4 (by norm_num) z).const_mul (lam ^ (-4 : ℤ))
    refine hA4_d.congr_deriv ?_
    have hlam0 : lam ≠ 0 := hlam_pos.ne'
    have hX0 : X z ≠ 0 := (div_pos (hPos _) hm).ne'
    norm_num
    field_simp [hlam0, hX0]
  have hP4_lhs : ∀ z : ℝ, HasDerivAt (P_fun 4)
      (X z ^ 11 * iteratedDeriv 5 X z + deriv (fun w => X w ^ 11) z * iteratedDeriv 4 X z + deriv R₄ z) z := by
    intro z
    rw [hP4_split]
    have hX11_d : HasDerivAt (fun w => X w ^ 11) (deriv (fun w => X w ^ 11) z) z :=
      ((((hX_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 10)).pow 11).differentiable (by norm_num)) z).hasDerivAt
    have hX4_d : HasDerivAt (iteratedDeriv 4 X) (iteratedDeriv 5 X z) z := by
      have h := (hX_cd.differentiable_iteratedDeriv 4 (by norm_num) z).hasDerivAt
      rwa [← iteratedDeriv_succ] at h
    have hR4_d : HasDerivAt R₄ (deriv R₄ z) z :=
      (hR4_cd.differentiable (by norm_num) z).hasDerivAt
    exact ((hX11_d.mul hX4_d).add hR4_d).congr_deriv (by ring)
  have hDeriv_R4_1 : ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16), |deriv R₄ z| ≤ B_R4_1 := by
    intro z hz
    have h0 : ContDiff ℝ 1 (iteratedDeriv 0 X) := (hXd_cd 0 (by omega)).of_le (by norm_num)
    have h1 : ContDiff ℝ 1 (iteratedDeriv 1 X) := (hXd_cd 1 (by omega)).of_le (by norm_num)
    have h2 : ContDiff ℝ 1 (iteratedDeriv 2 X) := (hXd_cd 2 (by omega)).of_le (by norm_num)
    have h3 : ContDiff ℝ 1 (iteratedDeriv 3 X) := (hXd_cd 3 (by omega)).of_le (by norm_num)
    rw [iteratedDeriv_zero] at h0
    have hX_le : ∀ k ≤ 4, |iteratedDeriv k X z| ≤ B₀ := fun k hk => hK₀_pt k hk z hz
    have hPow : ∀ k, ∀ m ≤ 1, |iteratedDeriv m (fun w => X w ^ k) z| ≤ P_X k m :=
      fun k m hm => abs_iteratedDeriv_pow_le (h0.of_le (by norm_num)) (fun j hj => hX_le j (hj.trans (by omega))) k m hm
    have hPow1 : ∀ m ≤ 1, |iteratedDeriv m (iteratedDeriv 1 X) z| ≤ B₀ := fun m hm => by
      rw [iteratedDeriv_add_shift]; exact hX_le (m + 1) (by omega)
    have hPow2 : ∀ m ≤ 1, |iteratedDeriv m (iteratedDeriv 2 X) z| ≤ B₀ := fun m hm => by
      rw [iteratedDeriv_add_shift]; exact hX_le (m + 2) (by omega)
    have hPow3 : ∀ m ≤ 1, |iteratedDeriv m (iteratedDeriv 3 X) z| ≤ B₀ := fun m hm => by
      rw [iteratedDeriv_add_shift]; exact hX_le (m + 3) (by omega)
    have hT1 : |iteratedDeriv 1 (fun w => 14 * (X w ^ 10 * (iteratedDeriv 1 X w * iteratedDeriv 3 X w))) z| ≤
        14 * ∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * P_X 10 i *
          ∑ k ∈ Finset.range (1 - i + 1), ((1 - i).choose k : ℝ) * B₀ * B₀ := by
      refine leibniz_abs_le_const_mul (by norm_num) ((h0.pow 10).mul (h1.mul h3)) ?_
      refine leibniz_abs_le (G := fun m => ∑ k ∈ Finset.range (m + 1), ((m : ℕ).choose k : ℝ) * B₀ * B₀)
        (h0.pow 10) (h1.mul h3) (fun i hi => hPow 10 i hi) (fun m hm => ?_)
      exact leibniz_abs_le (h1.of_le (by exact_mod_cast hm)) (h3.of_le (by exact_mod_cast hm))
        (fun k hk => hPow1 k (hk.trans hm)) (fun k hk => hPow3 k (hk.trans hm))
    have hT2 : |iteratedDeriv 1 (fun w => 8 * (X w ^ 10 * iteratedDeriv 2 X w ^ 2)) z| ≤
        8 * ∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * P_X 10 i * P_X 2 (1 - i) := by
      refine leibniz_abs_le_const_mul (by norm_num) ((h0.pow 10).mul (h2.pow 2)) ?_
      exact leibniz_abs_le (h0.pow 10) (h2.pow 2) (fun i hi => hPow 10 i hi)
        (fun m hm => abs_iteratedDeriv_pow_le h2 hPow2 2 m hm)
    have hT3 : |iteratedDeriv 1 (fun w => 58 * (X w ^ 9 * (iteratedDeriv 1 X w ^ 2 * iteratedDeriv 2 X w))) z| ≤
        58 * ∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * P_X 9 i *
          ∑ k ∈ Finset.range (1 - i + 1), ((1 - i).choose k : ℝ) * P_X 2 k * B₀ := by
      refine leibniz_abs_le_const_mul (by norm_num) ((h0.pow 9).mul ((h1.pow 2).mul h2)) ?_
      refine leibniz_abs_le (G := fun m => ∑ k ∈ Finset.range (m + 1), ((m : ℕ).choose k : ℝ) * P_X 2 k * B₀)
        (h0.pow 9) ((h1.pow 2).mul h2) (fun i hi => hPow 9 i hi) (fun m hm => ?_)
      exact leibniz_abs_le ((h1.pow 2).of_le (by exact_mod_cast hm)) (h2.of_le (by exact_mod_cast hm))
        (fun k hk => abs_iteratedDeriv_pow_le h1 hPow1 2 k (hk.trans hm)) (fun k hk => hPow2 k (hk.trans hm))
    have hT4 : |iteratedDeriv 1 (fun w => 24 * (X w ^ 8 * iteratedDeriv 1 X w ^ 4)) z| ≤
        24 * ∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * P_X 8 i * P_X 4 (1 - i) := by
      refine leibniz_abs_le_const_mul (by norm_num) ((h0.pow 8).mul (h1.pow 4)) ?_
      exact leibniz_abs_le (h0.pow 8) (h1.pow 4) (fun i hi => hPow 8 i hi)
        (fun m hm => abs_iteratedDeriv_pow_le h1 hPow1 4 m hm)
    rw [← iteratedDeriv_one]
    have hEqR : R₄ =
        (((fun w => 14 * (X w ^ 10 * (iteratedDeriv 1 X w * iteratedDeriv 3 X w))) +
          (fun w => 8 * (X w ^ 10 * iteratedDeriv 2 X w ^ 2))) +
         (fun w => 58 * (X w ^ 9 * (iteratedDeriv 1 X w ^ 2 * iteratedDeriv 2 X w)))) +
        (fun w => 24 * (X w ^ 8 * iteratedDeriv 1 X w ^ 4)) := rfl
    rw [hEqR, iteratedDeriv_add, iteratedDeriv_add, iteratedDeriv_add]
    · exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hT1 hT2)) hT3)) hT4)
    · exact ((contDiff_const (c := (14 : ℝ))).mul ((h0.pow 10).mul (h1.mul h3))).contDiffAt
    · exact ((contDiff_const (c := (8 : ℝ))).mul ((h0.pow 10).mul (h2.pow 2))).contDiffAt
    · exact (((contDiff_const (c := (14 : ℝ))).mul ((h0.pow 10).mul (h1.mul h3))).add
        ((contDiff_const (c := (8 : ℝ))).mul ((h0.pow 10).mul (h2.pow 2)))).contDiffAt
    · exact ((contDiff_const (c := (58 : ℝ))).mul ((h0.pow 9).mul ((h1.pow 2).mul h2))).contDiffAt
    · exact ((((contDiff_const (c := (14 : ℝ))).mul ((h0.pow 10).mul (h1.mul h3))).add
        ((contDiff_const (c := (8 : ℝ))).mul ((h0.pow 10).mul (h2.pow 2)))).add
        ((contDiff_const (c := (58 : ℝ))).mul ((h0.pow 9).mul ((h1.pow 2).mul h2)))).contDiffAt
    · exact ((contDiff_const (c := (24 : ℝ))).mul ((h0.pow 8).mul (h1.pow 4))).contDiffAt
  have hP4_d1_bd : ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16), |deriv (P_fun 4) z| ≤ B_P4_1 * lam ^ (-1 / 2 : ℝ) := by
    intro z hz
    rw [(hP4_rhs z).deriv, abs_mul, abs_mul]
    have hX1 : 1 ≤ X z := (hK₀_box z hz).1
    have hX_inv3 : |X z ^ (-3 : ℤ)| ≤ 1 := by
      rw [abs_of_pos (zpow_pos (zero_lt_one.trans_le hX1) _), show (-3 : ℤ) = -(3 : ℕ) from rfl,
        zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hX1)
    have ha1 := ha_bd 1 (by norm_num) z hz
    have ha4 := ha_bd 4 (by norm_num) z hz
    have ha5 := ha_bd 5 (by norm_num) z hz
    norm_num at ha1 ha4 ha5
    have hNum : |3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)| ≤
        3 * C_a ^ 5 * lam ^ 5 + B_a92 * lam ^ (9 / 2 : ℝ) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (ha5.trans_eq rfl))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |a 1 (c + l * z)| * |a 4 (c + l * z)|
          = 3 * (|a 1 (c + l * z)| * |a 4 (c + l * z)|) := mul_assoc _ _ _
        _ ≤ 3 * ((C_a * lam) * (C_a ^ 4 * lam ^ 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul ha1 ha4 (abs_nonneg _) (mul_nonneg hCa_nn hlam_pos.le))
              (by norm_num)
        _ = 3 * C_a ^ 5 * lam ^ 5 := by ring
    have hLam5 : |lam ^ (-5 : ℤ)| = lam ^ (-5 : ℝ) := by
      rw [abs_of_pos (zpow_pos hlam_pos _), ← Real.rpow_intCast]
      norm_num
    have hStep : |lam ^ (-5 : ℤ)| * |X z ^ (-3 : ℤ)| * |3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)| ≤
        (|lam ^ (-5 : ℤ)| * 1) * (3 * C_a ^ 5 * lam ^ 5 + B_a92 * lam ^ (9 / 2 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hX_inv3 (abs_nonneg _)) hNum
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
    rw [mul_one, hLam5] at hStep
    have hExp5 : lam ^ (-5 : ℝ) * (3 * C_a ^ 5 * lam ^ 5 + B_a92 * lam ^ (9 / 2 : ℝ)) =
        3 * C_a ^ 5 * 1 + B_a92 * lam ^ (-1 / 2 : ℝ) := by
      have h1 : lam ^ (-5 : ℝ) * lam ^ 5 = 1 := by
        rw [← Real.rpow_natCast lam 5, ← Real.rpow_add hlam_pos]; norm_num
      have h2 : lam ^ (-5 : ℝ) * lam ^ (9 / 2 : ℝ) = lam ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_add hlam_pos]; norm_num
      calc lam ^ (-5 : ℝ) * (3 * C_a ^ 5 * lam ^ 5 + B_a92 * lam ^ (9 / 2 : ℝ))
          = 3 * C_a ^ 5 * (lam ^ (-5 : ℝ) * lam ^ 5) + B_a92 * (lam ^ (-5 : ℝ) * lam ^ (9 / 2 : ℝ)) := by ring
        _ = 3 * C_a ^ 5 * 1 + B_a92 * lam ^ (-1 / 2 : ℝ) := by rw [h1, h2]
    rw [hExp5] at hStep
    have h_le : 3 * C_a ^ 5 * 1 ≤ 3 * C_a ^ 5 * lam ^ (-1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hLam1 (mul_nonneg (by norm_num) (pow_nonneg hCa_nn 5))
    rw [hLam5]
    exact hStep.trans (by dsimp only [B_P4_1]; linarith only [h_le])
  have hX5_bd : ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16), |iteratedDeriv 5 X z| ≤ B_X5 * lam ^ (-1 / 2 : ℝ) := by
    intro z hz
    have hX1 : 1 ≤ X z := (hK₀_box z hz).1
    have hX11_ge : 1 ≤ X z ^ 11 := one_le_pow₀ hX1
    have hEq := (hP4_lhs z).unique (hP4_rhs z)
    rw [← (hP4_rhs z).deriv] at hEq
    have hAbs : |X z ^ 11 * iteratedDeriv 5 X z| ≤
        |deriv (P_fun 4) z| + |deriv (fun w => X w ^ 11) z| * |iteratedDeriv 4 X z| + |deriv R₄ z| := by
      have hSub : X z ^ 11 * iteratedDeriv 5 X z =
          deriv (P_fun 4) z - deriv (fun w => X w ^ 11) z * iteratedDeriv 4 X z - deriv R₄ z := by
        linarith only [hEq]
      rw [hSub]
      have hMul := abs_mul (deriv (fun w => X w ^ 11) z) (iteratedDeriv 4 X z)
      have hSub1 := abs_sub (deriv (P_fun 4) z - deriv (fun w => X w ^ 11) z * iteratedDeriv 4 X z) (deriv R₄ z)
      have hSub2 := abs_sub (deriv (P_fun 4) z) (deriv (fun w => X w ^ 11) z * iteratedDeriv 4 X z)
      linarith only [hMul, hSub1, hSub2]
    have hX11_d1 : |deriv (fun w => X w ^ 11) z| ≤ P_X 11 1 := by
      rw [← iteratedDeriv_one]
      exact abs_iteratedDeriv_pow_le (n := 1) (B := fun _ => B₀)
        (hX_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 10))
        (fun j hj => hK₀_pt j (hj.trans (by norm_num)) z hz) 11 1 (by norm_num)
    have hX5_le : |iteratedDeriv 5 X z| ≤ |X z ^ 11 * iteratedDeriv 5 X z| := by
      rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hX11_ge)]
      exact le_mul_of_one_le_left (abs_nonneg _) hX11_ge
    refine hX5_le.trans ?_
    have h1 := hP4_d1_bd z hz
    have h2 : |deriv (fun w => X w ^ 11) z| * |iteratedDeriv 4 X z| ≤ P_X 11 1 * B₀ :=
      mul_le_mul hX11_d1 (hK₀_pt 4 (by norm_num) z hz) (abs_nonneg _) (hPX_nn 11 1)
    have h3 := hDeriv_R4_1 z hz
    have h2_le : P_X 11 1 * B₀ ≤ P_X 11 1 * B₀ * lam ^ (-1 / 2 : ℝ) :=
      le_mul_of_one_le_right (mul_nonneg (hPX_nn 11 1) hB₀_nn) hLam1
    have h3_le : B_R4_1 ≤ B_R4_1 * lam ^ (-1 / 2 : ℝ) :=
      le_mul_of_one_le_right hBR4_1_nn hLam1
    calc |X z ^ 11 * iteratedDeriv 5 X z|
        ≤ |deriv (P_fun 4) z| + |deriv (fun w => X w ^ 11) z| * |iteratedDeriv 4 X z| + |deriv R₄ z| := hAbs
      _ ≤ B_P4_1 * lam ^ (-1 / 2 : ℝ) + P_X 11 1 * B₀ * lam ^ (-1 / 2 : ℝ) + B_R4_1 * lam ^ (-1 / 2 : ℝ) :=
          add_le_add (add_le_add h1 (h2.trans h2_le)) (h3.trans h3_le)
      _ = B_X5 * lam ^ (-1 / 2 : ℝ) := by
          rw [show B_X5 = B_P4_1 + P_X 11 1 * B₀ + B_R4_1 from rfl]
          ring
  have hDeriv_R4_2 : ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16), |iteratedDeriv 2 R₄ z| ≤ B_R4_2 * lam ^ (-1 / 2 : ℝ) := by
    intro z hz
    have h0 : ContDiff ℝ 2 (iteratedDeriv 0 X) := (hXd_cd 0 (by omega)).of_le (by norm_num)
    have h1 : ContDiff ℝ 2 (iteratedDeriv 1 X) := (hXd_cd 1 (by omega)).of_le (by norm_num)
    have h2 : ContDiff ℝ 2 (iteratedDeriv 2 X) := (hXd_cd 2 (by omega)).of_le (by norm_num)
    have h3 : ContDiff ℝ 2 (iteratedDeriv 3 X) := (hXd_cd 3 (by omega)).of_le (by norm_num)
    rw [iteratedDeriv_zero] at h0
    have hX_le : ∀ k ≤ 4, |iteratedDeriv k X z| ≤ B₀ := fun k hk => hK₀_pt k hk z hz
    have hPow : ∀ k, ∀ m ≤ 2, |iteratedDeriv m (fun w => X w ^ k) z| ≤ P_X k m :=
      fun k m hm => abs_iteratedDeriv_pow_le (h0.of_le (by norm_num)) (fun j hj => hX_le j (hj.trans (by omega))) k m hm
    have hPow1 : ∀ m ≤ 2, |iteratedDeriv m (iteratedDeriv 1 X) z| ≤ B₀ := fun m hm => by
      rw [iteratedDeriv_add_shift]; exact hX_le (m + 1) (by omega)
    have hPow2 : ∀ m ≤ 2, |iteratedDeriv m (iteratedDeriv 2 X) z| ≤ B₀ := fun m hm => by
      rw [iteratedDeriv_add_shift]; exact hX_le (m + 2) (by omega)
    have hPow3 : ∀ m ≤ 2, |iteratedDeriv m (iteratedDeriv 3 X) z| ≤ B_X_up5 (m + 3) * lam ^ (-1 / 2 : ℝ) := by
      intro m hm
      rw [iteratedDeriv_add_shift]
      dsimp only [B_X_up5]
      split_ifs with hm2
      · calc |iteratedDeriv (m + 3) X z| ≤ B₀ := hX_le (m + 3) (by omega)
          _ ≤ B₀ * lam ^ (-1 / 2 : ℝ) := le_mul_of_one_le_right hB₀_nn hLam1
      · have hm_eq : m = 2 := by omega
        subst hm_eq
        exact hX5_bd z hz
    have hT1 : |iteratedDeriv 2 (fun w => 14 * (X w ^ 10 * (iteratedDeriv 1 X w * iteratedDeriv 3 X w))) z| ≤
        (14 * ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P_X 10 i *
          ∑ k ∈ Finset.range (2 - i + 1), ((2 - i).choose k : ℝ) * B₀ * B_X_up5 (2 - i - k + 3)) *
          lam ^ (-1 / 2 : ℝ) := by
      rw [mul_assoc (14 : ℝ)]
      refine leibniz_abs_le_const_mul (c := (14 : ℝ)) (by norm_num) ((h0.pow 10).mul (h1.mul h3)) ?_
      have hL : |iteratedDeriv 2 (fun w => X w ^ 10 * (iteratedDeriv 1 X w * iteratedDeriv 3 X w)) z| ≤
          ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P_X 10 i *
            (∑ k ∈ Finset.range (2 - i + 1), ((2 - i).choose k : ℝ) * B₀ *
              (B_X_up5 (2 - i - k + 3) * lam ^ (-1 / 2 : ℝ))) := by
        refine leibniz_abs_le
          (G := fun m => ∑ k ∈ Finset.range (m + 1), ((m : ℕ).choose k : ℝ) * B₀ *
            (B_X_up5 (m - k + 3) * lam ^ (-1 / 2 : ℝ)))
          (h0.pow 10) (h1.mul h3) (fun i hi => hPow 10 i hi) (fun m hm => ?_)
        exact leibniz_abs_le (F := fun _ => B₀)
          (G := fun k => B_X_up5 (k + 3) * lam ^ (-1 / 2 : ℝ))
          (h1.of_le (by exact_mod_cast hm)) (h3.of_le (by exact_mod_cast hm))
          (fun k hk => hPow1 k (hk.trans hm)) (fun k hk => hPow3 k (hk.trans hm))
      refine hL.trans_eq ?_
      have hDist : ∀ i : ℕ, ((2 : ℕ).choose i : ℝ) * P_X 10 i *
            (∑ k ∈ Finset.range (2 - i + 1), ((2 - i).choose k : ℝ) * B₀ *
              (B_X_up5 (2 - i - k + 3) * lam ^ (-1 / 2 : ℝ))) =
          (((2 : ℕ).choose i : ℝ) * P_X 10 i *
            ∑ k ∈ Finset.range (2 - i + 1), ((2 - i).choose k : ℝ) * B₀ * B_X_up5 (2 - i - k + 3)) *
            lam ^ (-1 / 2 : ℝ) := by
        intro i
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      simp_rw [hDist, ← Finset.sum_mul]
    have hT2 : |iteratedDeriv 2 (fun w => 8 * (X w ^ 10 * iteratedDeriv 2 X w ^ 2)) z| ≤
        (8 * ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P_X 10 i * P_X 2 (2 - i)) *
          lam ^ (-1 / 2 : ℝ) := by
      have hRaw : |iteratedDeriv 2 (fun w => 8 * (X w ^ 10 * iteratedDeriv 2 X w ^ 2)) z| ≤
          8 * ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P_X 10 i * P_X 2 (2 - i) := by
        refine leibniz_abs_le_const_mul (by norm_num) ((h0.pow 10).mul (h2.pow 2)) ?_
        exact leibniz_abs_le (h0.pow 10) (h2.pow 2) (fun i hi => hPow 10 i hi)
          (fun m hm => abs_iteratedDeriv_pow_le h2 hPow2 2 m hm)
      exact hRaw.trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn 10 _)) (hPX_nn 2 _))) hLam1)
    have hT3 : |iteratedDeriv 2 (fun w => 58 * (X w ^ 9 * (iteratedDeriv 1 X w ^ 2 * iteratedDeriv 2 X w))) z| ≤
        (58 * ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P_X 9 i *
          ∑ k ∈ Finset.range (2 - i + 1), ((2 - i).choose k : ℝ) * P_X 2 k * B₀) *
          lam ^ (-1 / 2 : ℝ) := by
      have hRaw : |iteratedDeriv 2 (fun w => 58 * (X w ^ 9 * (iteratedDeriv 1 X w ^ 2 * iteratedDeriv 2 X w))) z| ≤
          58 * ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P_X 9 i *
            ∑ k ∈ Finset.range (2 - i + 1), ((2 - i).choose k : ℝ) * P_X 2 k * B₀ := by
        refine leibniz_abs_le_const_mul (by norm_num) ((h0.pow 9).mul ((h1.pow 2).mul h2)) ?_
        refine leibniz_abs_le
          (G := fun m => ∑ k ∈ Finset.range (m + 1), ((m : ℕ).choose k : ℝ) * P_X 2 k * B₀)
          (h0.pow 9) ((h1.pow 2).mul h2) (fun i hi => hPow 9 i hi) (fun m hm => ?_)
        exact leibniz_abs_le (F := fun k => P_X 2 k) (G := fun _ => B₀)
          ((h1.pow 2).of_le (by exact_mod_cast hm)) (h2.of_le (by exact_mod_cast hm))
          (fun k hk => abs_iteratedDeriv_pow_le h1 hPow1 2 k (hk.trans hm)) (fun k hk => hPow2 k (hk.trans hm))
      exact hRaw.trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn 9 _))
          (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn 2 _)) hB₀_nn))) hLam1)
    have hT4 : |iteratedDeriv 2 (fun w => 24 * (X w ^ 8 * iteratedDeriv 1 X w ^ 4)) z| ≤
        (24 * ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P_X 8 i * P_X 4 (2 - i)) *
          lam ^ (-1 / 2 : ℝ) := by
      have hRaw : |iteratedDeriv 2 (fun w => 24 * (X w ^ 8 * iteratedDeriv 1 X w ^ 4)) z| ≤
          24 * ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P_X 8 i * P_X 4 (2 - i) := by
        refine leibniz_abs_le_const_mul (by norm_num) ((h0.pow 8).mul (h1.pow 4)) ?_
        exact leibniz_abs_le (h0.pow 8) (h1.pow 4) (fun i hi => hPow 8 i hi)
          (fun m hm => abs_iteratedDeriv_pow_le h1 hPow1 4 m hm)
      exact hRaw.trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPX_nn 8 _)) (hPX_nn 4 _))) hLam1)
    have hEqR : R₄ =
        (((fun w => 14 * (X w ^ 10 * (iteratedDeriv 1 X w * iteratedDeriv 3 X w))) +
          (fun w => 8 * (X w ^ 10 * iteratedDeriv 2 X w ^ 2))) +
         (fun w => 58 * (X w ^ 9 * (iteratedDeriv 1 X w ^ 2 * iteratedDeriv 2 X w)))) +
        (fun w => 24 * (X w ^ 8 * iteratedDeriv 1 X w ^ 4)) := rfl
    rw [hEqR, iteratedDeriv_add, iteratedDeriv_add, iteratedDeriv_add]
    · calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hT1 hT2)) hT3)) hT4)
        _ = B_R4_2 * lam ^ (-1 / 2 : ℝ) := by dsimp only [B_R4_2]; ring
    · exact ((contDiff_const (c := (14 : ℝ))).mul ((h0.pow 10).mul (h1.mul h3))).contDiffAt
    · exact ((contDiff_const (c := (8 : ℝ))).mul ((h0.pow 10).mul (h2.pow 2))).contDiffAt
    · exact (((contDiff_const (c := (14 : ℝ))).mul ((h0.pow 10).mul (h1.mul h3))).add
        ((contDiff_const (c := (8 : ℝ))).mul ((h0.pow 10).mul (h2.pow 2)))).contDiffAt
    · exact ((contDiff_const (c := (58 : ℝ))).mul ((h0.pow 9).mul ((h1.pow 2).mul h2))).contDiffAt
    · exact ((((contDiff_const (c := (14 : ℝ))).mul ((h0.pow 10).mul (h1.mul h3))).add
        ((contDiff_const (c := (8 : ℝ))).mul ((h0.pow 10).mul (h2.pow 2)))).add
        ((contDiff_const (c := (58 : ℝ))).mul ((h0.pow 9).mul ((h1.pow 2).mul h2)))).contDiffAt
    · exact ((contDiff_const (c := (24 : ℝ))).mul ((h0.pow 8).mul (h1.pow 4))).contDiffAt
  have hP4_d2_bd : ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16), |iteratedDeriv 2 (P_fun 4) z| ≤ B_P4_2 * lam ^ (-3 / 2 : ℝ) := by
    intro z hz
    have hP4_eq : deriv (P_fun 4) = fun w => lam ^ (-5 : ℤ) * (X w ^ (-3 : ℤ) *
        (3 * a 1 (c + l * w) * a 4 (c + l * w) + a 5 (c + l * w))) := by
      ext w
      rw [(hP4_rhs w).deriv]
      ring
    have hX0 : X z ≠ 0 := (zero_lt_one.trans_le (hK₀_box z hz).1).ne'
    have hX_inv3_d : HasDerivAt (fun w => X w ^ (-3 : ℤ))
        ((-3 : ℤ) * X z ^ ((-3 : ℤ) - 1) * deriv X z) z := by
      have h1 : HasDerivAt (fun w => (X w ^ 3)⁻¹)
          (-(↑3 * X z ^ 2 * deriv X z) / (X z ^ 3) ^ 2) z := by
        have hPow3d : HasDerivAt (fun w => X w ^ 3) (↑3 * X z ^ (3 - 1) * deriv X z) z :=
          (hX_cd.differentiable (by norm_num : (10 : WithTop ℕ∞) ≠ 0) z).hasDerivAt.pow 3
        have hInv := hPow3d.inv (pow_ne_zero 3 hX0)
        change HasDerivAt (fun w => (X w ^ 3)⁻¹) _ z at hInv
        refine hInv.congr_deriv ?_
        simp only [Nat.reduceSub]
      have hEq : (fun w => (X w ^ 3)⁻¹) = fun w => X w ^ (-3 : ℤ) := by
        ext w; rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
      rw [hEq] at h1
      refine h1.congr_deriv ?_
      rw [show (-3 : ℤ) - 1 = -(4 : ℕ) from rfl, zpow_neg, zpow_natCast]
      norm_num
      field_simp [hX0]
    have hA1_d := hAJ_succ 1 (by norm_num) z
    have hA4_d := hAJ_succ 4 (by norm_num) z
    have hA5_d := hAJ_succ 5 (by norm_num) z
    have hSum_d : HasDerivAt (fun w => 3 * a 1 (c + l * w) * a 4 (c + l * w) + a 5 (c + l * w))
        ((lam * X z ^ 3)⁻¹ *
          (3 * a 2 (c + l * z) * a 4 (c + l * z) +
           3 * a 1 (c + l * z) * (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)) +
           (4 * a 1 (c + l * z) * a 5 (c + l * z) + a 6 (c + l * z)))) z := by
      have h14 := (hA1_d.const_mul 3).mul hA4_d
      refine (h14.add hA5_d).congr_deriv ?_
      norm_num
      ring
    have hG_d : HasDerivAt (fun w => lam ^ (-5 : ℤ) * (X w ^ (-3 : ℤ) *
        (3 * a 1 (c + l * w) * a 4 (c + l * w) + a 5 (c + l * w))))
        (lam ^ (-5 : ℤ) * ((((-3 : ℤ) * X z ^ ((-3 : ℤ) - 1) * deriv X z) *
          (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z))) +
          X z ^ (-3 : ℤ) * ((lam * X z ^ 3)⁻¹ *
            (3 * a 2 (c + l * z) * a 4 (c + l * z) +
             3 * a 1 (c + l * z) * (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)) +
             (4 * a 1 (c + l * z) * a 5 (c + l * z) + a 6 (c + l * z)))))) z :=
      (hX_inv3_d.mul hSum_d).const_mul (lam ^ (-5 : ℤ))
    rw [iteratedDeriv_succ, iteratedDeriv_one, hP4_eq, hG_d.deriv]
    have ha1 := ha_bd 1 (by norm_num) z hz
    have ha2 := ha_bd 2 (by norm_num) z hz
    have ha4 := ha_bd 4 (by norm_num) z hz
    have ha5 := ha_bd 5 (by norm_num) z hz
    have ha6 := ha_bd 6 (by norm_num) z hz
    norm_num at ha1 ha2 ha4 ha5 ha6
    have hX1 : 1 ≤ X z := (hK₀_box z hz).1
    have hX_inv3 : |X z ^ (-3 : ℤ)| ≤ 1 := by
      rw [abs_of_pos (zpow_pos (zero_lt_one.trans_le hX1) _), show (-3 : ℤ) = -(3 : ℕ) from rfl,
        zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hX1)
    have hX_inv4 : |X z ^ (-4 : ℤ)| ≤ 1 := by
      rw [abs_of_pos (zpow_pos (zero_lt_one.trans_le hX1) _), show (-4 : ℤ) = -(4 : ℕ) from rfl,
        zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hX1)
    have hX_inv6 : |(X z ^ 3)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (pow_pos (zero_lt_one.trans_le hX1) 3))]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hX1)
    have hDx : |deriv X z| ≤ B₀ := by rw [← iteratedDeriv_one]; exact hK₀_pt 1 (by norm_num) z hz
    have hTermA : |lam ^ (-5 : ℤ) * (((-3 : ℤ) * X z ^ ((-3 : ℤ) - 1) * deriv X z) *
        (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)))| ≤
        3 * B₀ * B_P4_1 * lam ^ (-3 / 2 : ℝ) := by
      have hNum : |3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)| ≤
          3 * C_a ^ 5 * lam ^ 5 + B_a92 * lam ^ (9 / 2 : ℝ) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ (ha5.trans_eq rfl))
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        calc 3 * |a 1 (c + l * z)| * |a 4 (c + l * z)|
            = 3 * (|a 1 (c + l * z)| * |a 4 (c + l * z)|) := mul_assoc _ _ _
          _ ≤ 3 * ((C_a * lam) * (C_a ^ 4 * lam ^ 4)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul ha1 ha4 (abs_nonneg _) (mul_nonneg hCa_nn hlam_pos.le))
                (by norm_num)
          _ = 3 * C_a ^ 5 * lam ^ 5 := by ring
      rw [show (-3 : ℤ) - 1 = (-4 : ℤ) from rfl, abs_mul, abs_mul, abs_mul, abs_mul]
      have hLam5 : |lam ^ (-5 : ℤ)| = lam ^ (-5 : ℝ) := by
        rw [abs_of_pos (zpow_pos hlam_pos _), ← Real.rpow_intCast]; norm_num
      have h3abs : |((-3 : ℤ) : ℝ)| = 3 := by norm_num
      rw [hLam5, h3abs]
      have h12 : 3 * |X z ^ (-4 : ℤ)| * |deriv X z| ≤ 3 * B₀ := by
        calc 3 * |X z ^ (-4 : ℤ)| * |deriv X z|
            ≤ 3 * 1 * B₀ := mul_le_mul (mul_le_mul_of_nonneg_left hX_inv4 (by norm_num)) hDx
                (abs_nonneg _) (by norm_num)
          _ = 3 * B₀ := by ring
      have hBound : lam ^ (-5 : ℝ) * (3 * |X z ^ (-4 : ℤ)| * |deriv X z| *
            |3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)|) ≤
          lam ^ (-5 : ℝ) * (3 * B₀ * (3 * C_a ^ 5 * lam ^ 5 + B_a92 * lam ^ (9 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h12 hNum (abs_nonneg _) (mul_nonneg (by norm_num) hB₀_nn))
          (Real.rpow_nonneg hlam_pos.le _)
      refine hBound.trans ?_
      have h1 : lam ^ (-5 : ℝ) * lam ^ 5 = 1 := by
        rw [← Real.rpow_natCast lam 5, ← Real.rpow_add hlam_pos]; norm_num
      have h2 : lam ^ (-5 : ℝ) * lam ^ (9 / 2 : ℝ) = lam ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_add hlam_pos]; norm_num
      have hEq : lam ^ (-5 : ℝ) * (3 * B₀ * (3 * C_a ^ 5 * lam ^ 5 + B_a92 * lam ^ (9 / 2 : ℝ))) =
          3 * B₀ * (3 * C_a ^ 5 * (lam ^ (-5 : ℝ) * lam ^ 5) + B_a92 * (lam ^ (-5 : ℝ) * lam ^ (9 / 2 : ℝ))) := by ring
      rw [hEq, h1, h2, mul_one]
      have h_le1 : 3 * C_a ^ 5 ≤ 3 * C_a ^ 5 * lam ^ (-1 / 2 : ℝ) :=
        le_mul_of_one_le_right (mul_nonneg (by norm_num) (pow_nonneg hCa_nn 5)) hLam1
      have h_le2 : B_a92 * lam ^ (-1 / 2 : ℝ) ≤ B_a92 * lam ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hLam13 hBa92_nn
      have h_le3 : 3 * C_a ^ 5 * lam ^ (-1 / 2 : ℝ) ≤ 3 * C_a ^ 5 * lam ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hLam13 (mul_nonneg (by norm_num) (pow_nonneg hCa_nn 5))
      calc 3 * B₀ * (3 * C_a ^ 5 + B_a92 * lam ^ (-1 / 2 : ℝ))
          ≤ 3 * B₀ * (3 * C_a ^ 5 * lam ^ (-3 / 2 : ℝ) + B_a92 * lam ^ (-3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add (h_le1.trans h_le3) h_le2) (mul_nonneg (by norm_num) hB₀_nn)
        _ = 3 * B₀ * B_P4_1 * lam ^ (-3 / 2 : ℝ) := by rw [show B_P4_1 = 3 * C_a ^ 5 + B_a92 from rfl]; ring
    have hTermB : |lam ^ (-5 : ℤ) * (X z ^ (-3 : ℤ) * ((lam * X z ^ 3)⁻¹ *
        (3 * a 2 (c + l * z) * a 4 (c + l * z) +
         3 * a 1 (c + l * z) * (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)) +
         (4 * a 1 (c + l * z) * a 5 (c + l * z) + a 6 (c + l * z)))))| ≤
        (3 * C_a ^ 6 + 3 * C_a * (3 * C_a ^ 5 + B_a92) + 4 * C_a * B_a92 + B_a92) * lam ^ (-3 / 2 : ℝ) := by
      have hLam6 : |lam ^ (-5 : ℤ)| * |lam⁻¹| = lam ^ (-6 : ℝ) := by
        rw [abs_of_pos (zpow_pos hlam_pos _), abs_of_pos (inv_pos.mpr hlam_pos),
          ← Real.rpow_intCast lam (-5), ← Real.rpow_neg_one lam, ← Real.rpow_add hlam_pos]
        norm_num
      have hInv_mul : (lam * X z ^ 3)⁻¹ = lam⁻¹ * (X z ^ 3)⁻¹ := by rw [mul_inv_rev, mul_comm (X z ^ 3)⁻¹]
      rw [hInv_mul]
      have hAbs_pre : |lam ^ (-5 : ℤ) * (X z ^ (-3 : ℤ) * (lam⁻¹ * (X z ^ 3)⁻¹ *
          (3 * a 2 (c + l * z) * a 4 (c + l * z) +
           3 * a 1 (c + l * z) * (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)) +
           (4 * a 1 (c + l * z) * a 5 (c + l * z) + a 6 (c + l * z)))))| ≤
          lam ^ (-6 : ℝ) * (3 * C_a ^ 6 * lam ^ 6 +
            3 * C_a * lam * (3 * C_a ^ 5 * lam ^ 5 + B_a92 * lam ^ (9 / 2 : ℝ)) +
            (4 * C_a * lam * (B_a92 * lam ^ (9 / 2 : ℝ)) + B_a92 * lam ^ (9 / 2 : ℝ))) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
        have hPre : |lam ^ (-5 : ℤ)| * (|X z ^ (-3 : ℤ)| * (|lam⁻¹| * |(X z ^ 3)⁻¹|)) ≤ lam ^ (-6 : ℝ) := by
          have h1 : |X z ^ (-3 : ℤ)| * (|lam⁻¹| * |(X z ^ 3)⁻¹|) ≤ |lam⁻¹| := by
            have := mul_le_mul hX_inv3 (mul_le_of_le_one_right (abs_nonneg (lam⁻¹)) hX_inv6)
              (mul_nonneg (abs_nonneg (lam⁻¹)) (abs_nonneg _)) zero_le_one
            linarith only [this]
          calc |lam ^ (-5 : ℤ)| * (|X z ^ (-3 : ℤ)| * (|lam⁻¹| * |(X z ^ 3)⁻¹|))
              ≤ |lam ^ (-5 : ℤ)| * |lam⁻¹| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = lam ^ (-6 : ℝ) := hLam6
        have hSum_bd : |3 * a 2 (c + l * z) * a 4 (c + l * z) +
            3 * a 1 (c + l * z) * (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)) +
            (4 * a 1 (c + l * z) * a 5 (c + l * z) + a 6 (c + l * z))| ≤
            3 * C_a ^ 6 * lam ^ 6 + 3 * C_a * lam * (3 * C_a ^ 5 * lam ^ 5 + B_a92 * lam ^ (9 / 2 : ℝ)) +
            (4 * C_a * lam * (B_a92 * lam ^ (9 / 2 : ℝ)) + B_a92 * lam ^ (9 / 2 : ℝ)) := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
            ((abs_add_le _ _).trans (add_le_add ?_ (ha6.trans_eq rfl))))
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            calc 3 * |a 2 (c + l * z)| * |a 4 (c + l * z)|
                = 3 * (|a 2 (c + l * z)| * |a 4 (c + l * z)|) := mul_assoc _ _ _
              _ ≤ 3 * ((C_a ^ 2 * lam ^ 2) * (C_a ^ 4 * lam ^ 4)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul ha2 ha4 (abs_nonneg _)
                    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num)
              _ = 3 * C_a ^ 6 * lam ^ 6 := by ring
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            have hSub : |3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)| ≤
                3 * C_a ^ 5 * lam ^ 5 + B_a92 * lam ^ (9 / 2 : ℝ) := by
              refine (abs_add_le _ _).trans (add_le_add ?_ (ha5.trans_eq rfl))
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
              calc 3 * |a 1 (c + l * z)| * |a 4 (c + l * z)|
                  = 3 * (|a 1 (c + l * z)| * |a 4 (c + l * z)|) := mul_assoc _ _ _
                _ ≤ 3 * ((C_a * lam) * (C_a ^ 4 * lam ^ 4)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul ha1 ha4 (abs_nonneg _)
                      (mul_nonneg hCa_nn hlam_pos.le)) (by norm_num)
                _ = 3 * C_a ^ 5 * lam ^ 5 := by ring
            exact (mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by norm_num)) hSub (abs_nonneg _)
              (mul_nonneg (by norm_num) (mul_nonneg hCa_nn hlam_pos.le))).trans_eq (by ring)
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            calc 4 * |a 1 (c + l * z)| * |a 5 (c + l * z)|
                = 4 * (|a 1 (c + l * z)| * |a 5 (c + l * z)|) := mul_assoc _ _ _
              _ ≤ 4 * ((C_a * lam) * (B_a92 * lam ^ (9 / 2 : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul ha1 (ha5.trans_eq rfl) (abs_nonneg _)
                    (mul_nonneg hCa_nn hlam_pos.le)) (by norm_num)
              _ = 4 * C_a * lam * (B_a92 * lam ^ (9 / 2 : ℝ)) := by ring
        calc |lam ^ (-5 : ℤ)| * (|X z ^ (-3 : ℤ)| * (|lam⁻¹| * |(X z ^ 3)⁻¹| *
              |3 * a 2 (c + l * z) * a 4 (c + l * z) +
               3 * a 1 (c + l * z) * (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)) +
               (4 * a 1 (c + l * z) * a 5 (c + l * z) + a 6 (c + l * z))|))
            = (|lam ^ (-5 : ℤ)| * (|X z ^ (-3 : ℤ)| * (|lam⁻¹| * |(X z ^ 3)⁻¹|))) *
              |3 * a 2 (c + l * z) * a 4 (c + l * z) +
               3 * a 1 (c + l * z) * (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)) +
               (4 * a 1 (c + l * z) * a 5 (c + l * z) + a 6 (c + l * z))| := by ring
          _ ≤ lam ^ (-6 : ℝ) * _ := mul_le_mul hPre hSum_bd (abs_nonneg _) (Real.rpow_nonneg hlam_pos.le _)
      refine hAbs_pre.trans ?_
      have h66 : lam ^ (-6 : ℝ) * lam ^ 6 = 1 := by
        rw [← Real.rpow_natCast lam 6, ← Real.rpow_add hlam_pos]; norm_num
      have h65 : lam ^ (-6 : ℝ) * (lam * lam ^ 5) = 1 := by
        rw [← Real.rpow_natCast lam 5, ← mul_assoc, ← Real.rpow_add_one hlam_pos.ne', ← Real.rpow_add hlam_pos]
        norm_num
      have h6_112 : lam ^ (-6 : ℝ) * (lam * lam ^ (9 / 2 : ℝ)) = lam ^ (-1 / 2 : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add_one hlam_pos.ne', ← Real.rpow_add hlam_pos]; norm_num
      have h6_92 : lam ^ (-6 : ℝ) * lam ^ (9 / 2 : ℝ) = lam ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_add hlam_pos]; norm_num
      have hExp : lam ^ (-6 : ℝ) * (3 * C_a ^ 6 * lam ^ 6 +
            3 * C_a * lam * (3 * C_a ^ 5 * lam ^ 5 + B_a92 * lam ^ (9 / 2 : ℝ)) +
            (4 * C_a * lam * (B_a92 * lam ^ (9 / 2 : ℝ)) + B_a92 * lam ^ (9 / 2 : ℝ))) =
          3 * C_a ^ 6 * (lam ^ (-6 : ℝ) * lam ^ 6) +
            3 * C_a * (3 * C_a ^ 5 * (lam ^ (-6 : ℝ) * (lam * lam ^ 5)) +
              B_a92 * (lam ^ (-6 : ℝ) * (lam * lam ^ (9 / 2 : ℝ)))) +
            4 * C_a * B_a92 * (lam ^ (-6 : ℝ) * (lam * lam ^ (9 / 2 : ℝ))) +
            B_a92 * (lam ^ (-6 : ℝ) * lam ^ (9 / 2 : ℝ)) := by ring
      rw [hExp, h66, h65, h6_112, h6_92, mul_one, mul_one]
      have h_le1 : (3 * C_a ^ 6 + 3 * C_a * (3 * C_a ^ 5)) ≤
          (3 * C_a ^ 6 + 3 * C_a * (3 * C_a ^ 5)) * lam ^ (-3 / 2 : ℝ) :=
        le_mul_of_one_le_right (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCa_nn 6))
          (mul_nonneg (mul_nonneg (by norm_num) hCa_nn) (mul_nonneg (by norm_num) (pow_nonneg hCa_nn 5))))
          (hLam1.trans hLam13)
      have h_le2 : (3 * C_a * B_a92 + 4 * C_a * B_a92) * lam ^ (-1 / 2 : ℝ) ≤
          (3 * C_a * B_a92 + 4 * C_a * B_a92) * lam ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hLam13 (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCa_nn) hBa92_nn)
          (mul_nonneg (mul_nonneg (by norm_num) hCa_nn) hBa92_nn))
      calc 3 * C_a ^ 6 + 3 * C_a * (3 * C_a ^ 5 + B_a92 * lam ^ (-1 / 2 : ℝ)) +
            4 * C_a * B_a92 * lam ^ (-1 / 2 : ℝ) + B_a92 * lam ^ (-3 / 2 : ℝ)
          = (3 * C_a ^ 6 + 3 * C_a * (3 * C_a ^ 5)) +
              (3 * C_a * B_a92 + 4 * C_a * B_a92) * lam ^ (-1 / 2 : ℝ) + B_a92 * lam ^ (-3 / 2 : ℝ) := by ring
        _ ≤ (3 * C_a ^ 6 + 3 * C_a * (3 * C_a ^ 5)) * lam ^ (-3 / 2 : ℝ) +
              (3 * C_a * B_a92 + 4 * C_a * B_a92) * lam ^ (-3 / 2 : ℝ) + B_a92 * lam ^ (-3 / 2 : ℝ) :=
            add_le_add (add_le_add h_le1 h_le2) le_rfl
        _ = (3 * C_a ^ 6 + 3 * C_a * (3 * C_a ^ 5 + B_a92) + 4 * C_a * B_a92 + B_a92) * lam ^ (-3 / 2 : ℝ) := by ring
    have hDist : lam ^ (-5 : ℤ) * (((-3 : ℤ) * X z ^ ((-3 : ℤ) - 1) * deriv X z) *
          (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)) +
          X z ^ (-3 : ℤ) * ((lam * X z ^ 3)⁻¹ *
            (3 * a 2 (c + l * z) * a 4 (c + l * z) +
             3 * a 1 (c + l * z) * (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)) +
             (4 * a 1 (c + l * z) * a 5 (c + l * z) + a 6 (c + l * z))))) =
        (lam ^ (-5 : ℤ) * (((-3 : ℤ) * X z ^ ((-3 : ℤ) - 1) * deriv X z) *
          (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)))) +
        (lam ^ (-5 : ℤ) * (X z ^ (-3 : ℤ) * ((lam * X z ^ 3)⁻¹ *
          (3 * a 2 (c + l * z) * a 4 (c + l * z) +
           3 * a 1 (c + l * z) * (3 * a 1 (c + l * z) * a 4 (c + l * z) + a 5 (c + l * z)) +
           (4 * a 1 (c + l * z) * a 5 (c + l * z) + a 6 (c + l * z)))))) := by ring
    rw [hDist]
    calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add hTermA hTermB)
      _ = B_P4_2 * lam ^ (-3 / 2 : ℝ) := by dsimp only [B_P4_2]; ring
  have hX6_bd : ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16), |iteratedDeriv 6 X z| ≤ B_X6 * lam ^ (-3 / 2 : ℝ) := by
    intro z hz
    have hX1 : 1 ≤ X z := (hK₀_box z hz).1
    have hX11_ge : 1 ≤ X z ^ 11 := one_le_pow₀ hX1
    have h0 : ContDiff ℝ 2 (iteratedDeriv 0 X) := (hXd_cd 0 (by omega)).of_le (by norm_num)
    have h4 : ContDiff ℝ 2 (iteratedDeriv 4 X) := (hXd_cd 4 (by omega)).of_le (by norm_num)
    rw [iteratedDeriv_zero] at h0
    have hP4_2_eq : iteratedDeriv 2 (P_fun 4) z =
        X z ^ 11 * iteratedDeriv 6 X z + 2 * deriv (fun w => X w ^ 11) z * iteratedDeriv 5 X z +
          iteratedDeriv 2 (fun w => X w ^ 11) z * iteratedDeriv 4 X z + iteratedDeriv 2 R₄ z := by
      have hMul2 := iteratedDeriv_mul ((h0.pow 11).contDiffAt) h4.contDiffAt (n := 2) (x := z)
      have hSum2 : P_fun 4 = (fun w => X w ^ 11 * iteratedDeriv 4 X w) + R₄ := by
        rw [hP4_split]; rfl
      rw [hSum2, iteratedDeriv_add ((h0.pow 11).mul h4).contDiffAt (hR4_cd.of_le (by norm_num)).contDiffAt]
      change iteratedDeriv 2 ((fun w => X w ^ 11) * iteratedDeriv 4 X) z + iteratedDeriv 2 R₄ z = _
      rw [hMul2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
        Nat.choose_one_right, Nat.cast_ofNat, Nat.reduceSub, Nat.choose_self, Nat.sub_self,
        iteratedDeriv_one, iteratedDeriv_add_shift, ← iteratedDeriv_succ]
    have hAbs : |X z ^ 11 * iteratedDeriv 6 X z| ≤
        |iteratedDeriv 2 (P_fun 4) z| + 2 * |deriv (fun w => X w ^ 11) z| * |iteratedDeriv 5 X z| +
          |iteratedDeriv 2 (fun w => X w ^ 11) z| * |iteratedDeriv 4 X z| + |iteratedDeriv 2 R₄ z| := by
      have hSub : X z ^ 11 * iteratedDeriv 6 X z =
          iteratedDeriv 2 (P_fun 4) z - 2 * deriv (fun w => X w ^ 11) z * iteratedDeriv 5 X z -
            iteratedDeriv 2 (fun w => X w ^ 11) z * iteratedDeriv 4 X z - iteratedDeriv 2 R₄ z := by
        linarith only [hP4_2_eq]
      rw [hSub]
      have hMul := abs_mul (2 * deriv (fun w => X w ^ 11) z) (iteratedDeriv 5 X z)
      have hMul2 := abs_mul (iteratedDeriv 2 (fun w => X w ^ 11) z) (iteratedDeriv 4 X z)
      have hMul3 : |2 * deriv (fun w => X w ^ 11) z| = 2 * |deriv (fun w => X w ^ 11) z| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hMul3] at hMul
      have hS1 := abs_sub (iteratedDeriv 2 (P_fun 4) z - 2 * deriv (fun w => X w ^ 11) z * iteratedDeriv 5 X z -
        iteratedDeriv 2 (fun w => X w ^ 11) z * iteratedDeriv 4 X z) (iteratedDeriv 2 R₄ z)
      have hS2 := abs_sub (iteratedDeriv 2 (P_fun 4) z - 2 * deriv (fun w => X w ^ 11) z * iteratedDeriv 5 X z)
        (iteratedDeriv 2 (fun w => X w ^ 11) z * iteratedDeriv 4 X z)
      have hS3 := abs_sub (iteratedDeriv 2 (P_fun 4) z) (2 * deriv (fun w => X w ^ 11) z * iteratedDeriv 5 X z)
      linarith only [hMul, hMul2, hS1, hS2, hS3]
    have hX11_d1 : |deriv (fun w => X w ^ 11) z| ≤ P_X 11 1 := by
      rw [← iteratedDeriv_one]
      exact abs_iteratedDeriv_pow_le (n := 2) (B := fun _ => B₀)
        h0 (fun k hk => hK₀_pt k (hk.trans (by norm_num)) z hz) 11 1 (by norm_num)
    have hX11_d2 : |iteratedDeriv 2 (fun w => X w ^ 11) z| ≤ P_X 11 2 :=
      abs_iteratedDeriv_pow_le (n := 2) (B := fun _ => B₀)
        h0 (fun k hk => hK₀_pt k (hk.trans (by norm_num)) z hz) 11 2 (by norm_num)
    have hX6_le : |iteratedDeriv 6 X z| ≤ |X z ^ 11 * iteratedDeriv 6 X z| := by
      rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hX11_ge)]
      exact le_mul_of_one_le_left (abs_nonneg _) hX11_ge
    refine hX6_le.trans (hAbs.trans ?_)
    have h1 := hP4_d2_bd z hz
    have h2 : 2 * |deriv (fun w => X w ^ 11) z| * |iteratedDeriv 5 X z| ≤
        2 * P_X 11 1 * (B_X5 * lam ^ (-1 / 2 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hX11_d1 (by norm_num)) (hX5_bd z hz) (abs_nonneg _)
        (mul_nonneg (by norm_num) (hPX_nn 11 1))
    have h3 : |iteratedDeriv 2 (fun w => X w ^ 11) z| * |iteratedDeriv 4 X z| ≤ P_X 11 2 * B₀ :=
      mul_le_mul hX11_d2 (hK₀_pt 4 (by norm_num) z hz) (abs_nonneg _) (hPX_nn 11 2)
    have h4 := hDeriv_R4_2 z hz
    have h2_le : 2 * P_X 11 1 * (B_X5 * lam ^ (-1 / 2 : ℝ)) ≤
        2 * P_X 11 1 * B_X5 * lam ^ (-3 / 2 : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hLam13 (mul_nonneg (mul_nonneg (by norm_num) (hPX_nn 11 1)) hBX5_nn)
    have h3_le : P_X 11 2 * B₀ ≤ P_X 11 2 * B₀ * lam ^ (-3 / 2 : ℝ) :=
      le_mul_of_one_le_right (mul_nonneg (hPX_nn 11 2) hB₀_nn) (hLam1.trans hLam13)
    have h4_le : B_R4_2 * lam ^ (-1 / 2 : ℝ) ≤ B_R4_2 * lam ^ (-3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hLam13 hBR4_2_nn
    calc |iteratedDeriv 2 (P_fun 4) z| + 2 * |deriv (fun w => X w ^ 11) z| * |iteratedDeriv 5 X z| +
          |iteratedDeriv 2 (fun w => X w ^ 11) z| * |iteratedDeriv 4 X z| + |iteratedDeriv 2 R₄ z|
        ≤ B_P4_2 * lam ^ (-3 / 2 : ℝ) + 2 * P_X 11 1 * B_X5 * lam ^ (-3 / 2 : ℝ) +
          P_X 11 2 * B₀ * lam ^ (-3 / 2 : ℝ) + B_R4_2 * lam ^ (-3 / 2 : ℝ) :=
          add_le_add (add_le_add (add_le_add h1 (h2.trans h2_le)) (h3.trans h3_le)) (h4.trans h4_le)
      _ = B_X6 * lam ^ (-3 / 2 : ℝ) := by
          rw [show B_X6 = B_P4_2 + 2 * P_X 11 1 * B_X5 + P_X 11 2 * B₀ + B_R4_2 from rfl]
          ring
  -- Step 5: Split `E / H = R / H + lam^2 * Q` and bound `iteratedDeriv j` for `j ∈ {3, 4}`
  let q := Tc / m
  let Q (z : ℝ) : ℝ :=
    ((3 * X z + q) * X z ^ 4 * iteratedDeriv 2 X z +
      (7 * X z - q) * X z ^ 3 * iteratedDeriv 1 X z ^ 2) / 4
  have hQ_eq : ∀ z : ℝ, E (c + l * z) / H (c + l * z) =
      R (c + l * z) / H (c + l * z) + lam ^ 2 * Q z := by
    intro z
    have hClos_eq := Prop01Conversion.labelClosure_eq_axialClosure (T := Tc)
      (hg_cd.of_le (by norm_num)) (hH_cd.of_le (by norm_num)) hPos (fun _ => rfl) hZ (s := c + l * z)
    have hH_eq : H (c + l * z) = m * X z := by
      change H (c + l * z) = m * (H (c + l * z) / m); field_simp [hm.ne']
    have hH1_eq : deriv H (c + l * z) = (m / l) * iteratedDeriv 1 X z := by
      have h1 := iteratedDeriv_affine (f := H) (c := c) (l := l) 1 (hH_cd.of_le (by norm_num)) z
      rw [iteratedDeriv_one, iteratedDeriv_one] at h1
      have hXd : iteratedDeriv 1 X z = deriv (fun w => H (c + l * w)) z / m := by
        rw [iteratedDeriv_one]; change deriv (fun w => H (c + l * w) / m) z = _; rw [deriv_div_const]
      rw [hXd, h1, pow_one]
      have hm0 : m ≠ 0 := hm.ne'
      have hl0 : l ≠ 0 := hl.ne'
      field_simp [hm0, hl0]
    have hH2_eq : iteratedDeriv 2 H (c + l * z) = (m / l ^ 2) * iteratedDeriv 2 X z := by
      have h2 := iteratedDeriv_affine (f := H) (c := c) (l := l) 2 (hH_cd.of_le (by norm_num)) z
      have hXd : iteratedDeriv 2 X z = iteratedDeriv 2 (fun w => H (c + l * w)) z / m := by
        change iteratedDeriv 2 (fun w => H (c + l * w) / m) z = _
        have hCd2 : ContDiff ℝ 2 (fun w => H (c + l * w)) :=
          (hH_cd.of_le (by norm_num)).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
        rw [show (fun w => H (c + l * w) / m) = fun w => m⁻¹ * H (c + l * w) by ext w; ring,
          iteratedDeriv_const_mul m⁻¹ hCd2.contDiffAt]
        ring
      rw [hXd, h2]
      have hm0 : m ≠ 0 := hm.ne'
      have hl0 : l ≠ 0 := hl.ne'
      field_simp [hm0, hl0]
    have hTc_eq : Tc = q * m := by
      dsimp only [q]
      have hm0 : m ≠ 0 := hm.ne'
      field_simp [hm0]
    have hRE := hR_eq (c + l * z)
    have hH0 : H (c + l * z) ≠ 0 := (hPos _).ne'
    have hX0 : X z ≠ 0 := (div_pos (hPos _) hm).ne'
    have hSub : E (c + l * z) = R (c + l * z) +
        S06.Prop01Local.secondOrderClosure (H (c + l * z)) (deriv H (c + l * z))
          (iteratedDeriv 2 H (c + l * z)) Tc := by
      rw [hClos_eq]
      linarith only [hRE]
    rw [hSub, add_div]
    congr 1
    dsimp only [S06.Prop01Local.secondOrderClosure, Q, lam]
    rw [hH_eq, hH1_eq, hH2_eq, hTc_eq]
    have hm0 : m ≠ 0 := hm.ne'
    have hl0 : l ≠ 0 := hl.ne'
    field_simp [hm0, hl0, hX0]
  have hf_rem_cd : ContDiff ℝ 8 (fun s => R s / H s) :=
    hR_cd.div (hH_cd.of_le (by norm_num)) (fun s => (hPos s).ne')
  have hj_le_4 : j ≤ 4 := by rcases hj with rfl | rfl <;> norm_num
  have hj_ge_3 : 3 ≤ j := by rcases hj with rfl | rfl <;> norm_num
  have hRem_bd : |iteratedDeriv j (fun z => R (c + l * z) / H (c + l * z)) ζ| ≤ B_rem * lam ^ (1 / 2 : ℝ) := by
    have hAff := iteratedDeriv_affine (f := fun s => R s / H s) (c := c) (l := l) j
      (hf_rem_cd.of_le (by exact_mod_cast (by omega : j ≤ 8))) ζ
    rw [hAff]
    have hClos_j := hClos.2.2 (c + l * ζ) j ⟨by omega, hj_le_4⟩
    have hMin_eq : min (4 + (j : ℝ)) AppF.Lemma04Statement.kappa = 9 / 2 := by
      change min (4 + (j : ℝ)) (4 + 1 / 2) = 9 / 2
      rcases hj with rfl | rfl <;> norm_num
    have hKappa_nn : 0 ≤ (9 / 2 : ℝ) := by norm_num
    have hLS_nn : 0 ≤ AppF.Lemma04Statement.localScale Cσ ε (H (c + l * ζ)) := by
      change 0 ≤ Cσ * ε * min 1 (H (c + l * ζ)) ^ AppF.Lemma04Statement.omega
      exact mul_nonneg (mul_nonneg hCσ hε) (Real.rpow_nonneg (le_min zero_le_one (hPos _).le) _)
    have hLS_le' : AppF.Lemma04Statement.localScale Cσ ε (H (c + l * ζ)) ≤
        max 1 (cS * M_X ^ AppF.Lemma04Statement.omega) * lam := by
      calc AppF.Lemma04Statement.localScale Cσ ε (H (c + l * ζ))
          ≤ cS * M_X ^ AppF.Lemma04Statement.omega * lam := hLS_le ζ hζ
        _ ≤ max 1 (cS * M_X ^ AppF.Lemma04Statement.omega) * lam :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hlam_pos.le
    have hLab_le : |H (c + l * ζ) ^ (3 * j) * iteratedDeriv j (fun s => R s / H s) (c + l * ζ)| ≤
        B_rem * lam ^ (9 / 2 : ℝ) := by
      have h1 : |H (c + l * ζ) ^ (3 * j) * iteratedDeriv j (fun s => R s / H s) (c + l * ζ)| ≤
          ΨR * AppF.Lemma04Statement.localScale Cσ ε (H (c + l * ζ)) ^ (9 / 2 : ℝ) := by
        have hSub := (le_add_of_nonneg_right (abs_nonneg _)).trans hClos_j
        simpa only [AppF.Lemma04Statement.labelOperator, hMin_eq] using hSub
      refine h1.trans ?_
      have hPow := Real.rpow_le_rpow hLS_nn hLS_le' hKappa_nn
      rw [Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) hlam_pos.le] at hPow
      exact (mul_le_mul_of_nonneg_left hPow hΨR).trans_eq (mul_assoc _ _ _).symm
    have hX1 : 1 ≤ X ζ := (hK₀_box ζ hζ).1
    have hH_eq : H (c + l * ζ) = m * X ζ := by
      change H (c + l * ζ) = m * (H (c + l * ζ) / m); field_simp [hm.ne']
    have hH_pow_ge : m ^ (3 * j) ≤ H (c + l * ζ) ^ (3 * j) := by
      rw [hH_eq, mul_pow]
      exact le_mul_of_one_le_right (pow_nonneg hm.le _) (one_le_pow₀ hX1)
    have hInv_pow : l ^ j / H (c + l * ζ) ^ (3 * j) ≤ lam⁻¹ ^ j := by
      have hBase : l / H (c + l * ζ) ^ 3 ≤ (m ^ 3 / l)⁻¹ := by
        rw [inv_div, hH_eq, mul_pow]
        exact div_le_div_of_nonneg_left hl.le (pow_pos hm 3) (le_mul_of_one_le_right (pow_nonneg hm.le 3) (one_le_pow₀ hX1))
      calc l ^ j / H (c + l * ζ) ^ (3 * j)
          = l ^ j / (H (c + l * ζ) ^ 3) ^ j := by rw [← pow_mul]
        _ = (l / H (c + l * ζ) ^ 3) ^ j := (div_pow _ _ _).symm
        _ ≤ lam⁻¹ ^ j := pow_le_pow_left₀ (div_nonneg hl.le (pow_nonneg (hPos _).le 3)) hBase j
    have hProd : |l ^ j * iteratedDeriv j (fun s => R s / H s) (c + l * ζ)| =
        (l ^ j / H (c + l * ζ) ^ (3 * j)) *
          |H (c + l * ζ) ^ (3 * j) * iteratedDeriv j (fun s => R s / H s) (c + l * ζ)| := by
      dsimp only [H, g]
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hl j), abs_of_pos (pow_pos (hPos _) (3 * j))]
      have hH0 : H (c + l * ζ) ^ (3 * j) ≠ 0 := (pow_pos (hPos _) (3 * j)).ne'
      dsimp only [H, g] at hH0
      field_simp [hH0]
    rw [hProd]
    have hStep := mul_le_mul hInv_pow hLab_le (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hlam_pos.le) j)
    refine hStep.trans ?_
    have hLam_exp : lam⁻¹ ^ j * (B_rem * lam ^ (9 / 2 : ℝ)) = B_rem * lam ^ (9 / 2 - (j : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast lam j, ← Real.rpow_neg hlam_pos.le,
        mul_left_comm, ← Real.rpow_add hlam_pos]
      ring_nf
    rw [hLam_exp]
    have hExp_ge : (1 / 2 : ℝ) ≤ 9 / 2 - (j : ℝ) := by
      rcases hj with rfl | rfl <;> norm_num
    have hBrem_nn : 0 ≤ B_rem :=
      mul_nonneg hΨR (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam_le hExp_ge) hBrem_nn
  have hQ_bd : |iteratedDeriv j (fun z => lam ^ 2 * Q z) ζ| ≤ B_Q j * lam ^ (1 / 2 : ℝ) := by
    have h0 := hXd_cd 0 (by omega)
    have h1 := hXd_cd 1 (by omega)
    have h2 := hXd_cd 2 (by omega)
    rw [iteratedDeriv_zero] at h0
    have hQ_cd : ContDiff ℝ 4 Q :=
      (((((contDiff_const (c := (3 : ℝ))).mul h0).add contDiff_const).mul (h0.pow 4)).mul h2).add
        (((((contDiff_const (c := (7 : ℝ))).mul h0).sub contDiff_const).mul (h0.pow 3)).mul (h1.pow 2)) |>.div_const 4
    rw [iteratedDeriv_const_mul (lam ^ 2) (hQ_cd.of_le (by exact_mod_cast hj_le_4)).contDiffAt,
      abs_mul, abs_of_pos (pow_pos hlam_pos 2)]
    have hX_le : ∀ k ≤ 4, |iteratedDeriv k X ζ| ≤ B₀ := fun k hk => hK₀_pt k hk ζ hζ
    have hX_up6_bd : ∀ k ≤ 6, |iteratedDeriv k X ζ| ≤ B_X_up6 k * lam ^ (-3 / 2 : ℝ) := by
      intro k hk
      dsimp only [B_X_up6]
      split_ifs with hk4 hk5
      · exact (hX_le k hk4).trans (le_mul_of_one_le_right hB₀_nn (hLam1.trans hLam13))
      · subst hk5
        exact (hX5_bd ζ hζ).trans (mul_le_mul_of_nonneg_left hLam13 hBX5_nn)
      · have hk6 : k = 6 := by omega
        subst hk6
        exact hX6_bd ζ hζ
    have hPow_bd : ∀ p m, m ≤ 4 → |iteratedDeriv m (fun w => X w ^ p) ζ| ≤ P_X p m :=
      fun p m hm => abs_iteratedDeriv_pow_le h0 hX_le p m hm
    have hLin1 : ∀ m ≤ j, |iteratedDeriv m (fun w => 3 * X w + q) ζ| ≤ 3 * B₀ + 2 := by
      intro m hm
      have hq_abs : |q| ≤ 2 := abs_le.mpr ⟨by linarith only [hq.1], hq.2⟩
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [iteratedDeriv_zero]
        refine (abs_add_le _ _).trans (add_le_add ?_ hq_abs)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul_of_nonneg_left (hX_le 0 (by omega)) (by norm_num)
      · have hEq : (fun w => 3 * X w + q) = (fun w => 3 * X w) + fun _ => q := rfl
        have hcd3 : ContDiff ℝ m (fun w => 3 * X w) :=
          (contDiff_const (c := (3 : ℝ))).mul (h0.of_le (by exact_mod_cast hm.trans hj_le_4))
        rw [hEq, iteratedDeriv_add hcd3.contDiffAt contDiff_const.contDiffAt,
          iteratedDeriv_const]
        simp only [hm0, ↓reduceIte, add_zero]
        rw [iteratedDeriv_const_mul 3 (h0.of_le (by exact_mod_cast hm.trans hj_le_4 : (m : WithTop ℕ∞) ≤ 4)).contDiffAt,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith only [hX_le m (hm.trans hj_le_4)]
    have hLin2 : ∀ m ≤ j, |iteratedDeriv m (fun w => 7 * X w - q) ζ| ≤ 7 * B₀ + 2 := by
      intro m hm
      have hq_abs : |q| ≤ 2 := abs_le.mpr ⟨by linarith only [hq.1], hq.2⟩
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [iteratedDeriv_zero]
        refine (abs_sub _ _).trans (add_le_add ?_ hq_abs)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
        exact mul_le_mul_of_nonneg_left (hX_le 0 (by omega)) (by norm_num)
      · have hEq : (fun w => 7 * X w - q) = (fun w => 7 * X w) + fun _ => -q := by
          ext w; exact sub_eq_add_neg _ _
        have hcd7 : ContDiff ℝ m (fun w => 7 * X w) :=
          (contDiff_const (c := (7 : ℝ))).mul (h0.of_le (by exact_mod_cast hm.trans hj_le_4))
        rw [hEq, iteratedDeriv_add hcd7.contDiffAt contDiff_const.contDiffAt,
          iteratedDeriv_const]
        simp only [hm0, ↓reduceIte, add_zero]
        rw [iteratedDeriv_const_mul 7 (h0.of_le (by exact_mod_cast hm.trans hj_le_4 : (m : WithTop ℕ∞) ≤ 4)).contDiffAt,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
        linarith only [hX_le m (hm.trans hj_le_4)]
    have hTerm1 : |iteratedDeriv j (fun w => (3 * X w + q) * X w ^ 4 * iteratedDeriv 2 X w) ζ| ≤
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (3 * B₀ + 2) * P_X 4 (i - k)) *
          B_X_up6 (j - i + 2)) * lam ^ (-3 / 2 : ℝ) := by
      have hL := leibniz_abs_le (((((contDiff_const (c := (3 : ℝ))).mul h0).add contDiff_const).mul (h0.pow 4)).of_le
          (by exact_mod_cast hj_le_4))
        (h2.of_le (by exact_mod_cast hj_le_4))
        (F := fun i => ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (3 * B₀ + 2) * P_X 4 (i - k))
        (G := fun m => B_X_up6 (m + 2) * lam ^ (-3 / 2 : ℝ))
        (fun i hi => leibniz_abs_le ((((contDiff_const (c := (3 : ℝ))).mul h0).add contDiff_const).of_le
            (by exact_mod_cast hi.trans hj_le_4))
          ((h0.pow 4).of_le (by exact_mod_cast hi.trans hj_le_4))
          (fun k hk => hLin1 k (hk.trans hi))
          (fun k hk => hPow_bd 4 k (hk.trans (hi.trans hj_le_4))))
        (fun m hm => by rw [iteratedDeriv_add_shift]; exact hX_up6_bd (m + 2) (by omega))
      refine hL.trans_eq ?_
      simp only [Finset.sum_mul, mul_assoc]
    have hSq1 : ∀ m ≤ j, |iteratedDeriv m (fun w => iteratedDeriv 1 X w ^ 2) ζ| ≤
        (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * B_X_up6 (k + 1) * B_X_up6 (m - k + 1)) *
          lam ^ (-3 / 2 : ℝ) := by
      intro m hm
      have hMul := leibniz_abs_le (h1.of_le (by exact_mod_cast hm.trans hj_le_4))
        (h1.of_le (by exact_mod_cast hm.trans hj_le_4))
        (F := fun k => B_X_up6 (k + 1) * (if k + 1 ≤ 4 then 1 else lam ^ (-1 / 2 : ℝ)))
        (G := fun k => B_X_up6 (k + 1) * (if k + 1 ≤ 4 then 1 else lam ^ (-1 / 2 : ℝ)))
        (fun k hk => by
          rw [iteratedDeriv_add_shift]
          dsimp only [B_X_up6]
          split_ifs with h4 h5
          · rw [mul_one]; exact hX_le (k + 1) h4
          · exact h5 ▸ hX5_bd ζ hζ
          · exfalso; omega)
        (fun k hk => by
          rw [iteratedDeriv_add_shift]
          dsimp only [B_X_up6]
          split_ifs with h4 h5
          · rw [mul_one]; exact hX_le (k + 1) h4
          · exact h5 ▸ hX5_bd ζ hζ
          · exfalso; omega)
      have hSq_eq : (fun w => iteratedDeriv 1 X w ^ 2) = fun w => iteratedDeriv 1 X w * iteratedDeriv 1 X w := by
        ext w; rw [sq]
      rw [hSq_eq]
      refine hMul.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hPair : (if k + 1 ≤ 4 then (1 : ℝ) else lam ^ (-1 / 2 : ℝ)) *
          (if m - k + 1 ≤ 4 then 1 else lam ^ (-1 / 2 : ℝ)) ≤ lam ^ (-3 / 2 : ℝ) := by
        split_ifs
        · rw [mul_one]; exact hLam1.trans hLam13
        · rw [one_mul]; exact hLam13
        · rw [mul_one]; exact hLam13
        · exfalso; omega
      have hCoeff : 0 ≤ (m.choose k : ℝ) * B_X_up6 (k + 1) * B_X_up6 (m - k + 1) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hUp6_nn _)) (hUp6_nn _)
      calc (m.choose k : ℝ) * (B_X_up6 (k + 1) * (if k + 1 ≤ 4 then (1 : ℝ) else lam ^ (-1 / 2 : ℝ))) *
            (B_X_up6 (m - k + 1) * (if m - k + 1 ≤ 4 then 1 else lam ^ (-1 / 2 : ℝ)))
          = ((m.choose k : ℝ) * B_X_up6 (k + 1) * B_X_up6 (m - k + 1)) *
              ((if k + 1 ≤ 4 then (1 : ℝ) else lam ^ (-1 / 2 : ℝ)) *
                (if m - k + 1 ≤ 4 then 1 else lam ^ (-1 / 2 : ℝ))) := by ring
        _ ≤ ((m.choose k : ℝ) * B_X_up6 (k + 1) * B_X_up6 (m - k + 1)) * lam ^ (-3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hPair hCoeff
    have hTerm2 : |iteratedDeriv j (fun w => (7 * X w - q) * X w ^ 3 * iteratedDeriv 1 X w ^ 2) ζ| ≤
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (7 * B₀ + 2) * P_X 3 (i - k)) *
          (∑ k ∈ Finset.range (j - i + 1), ((j - i).choose k : ℝ) *
            B_X_up6 (k + 1) * B_X_up6 (j - i - k + 1))) * lam ^ (-3 / 2 : ℝ) := by
      have hL := leibniz_abs_le (((((contDiff_const (c := (7 : ℝ))).mul h0).sub contDiff_const).mul (h0.pow 3)).of_le
          (by exact_mod_cast hj_le_4))
        ((h1.pow 2).of_le (by exact_mod_cast hj_le_4))
        (F := fun i => ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (7 * B₀ + 2) * P_X 3 (i - k))
        (G := fun m => (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
          B_X_up6 (k + 1) * B_X_up6 (m - k + 1)) * lam ^ (-3 / 2 : ℝ))
        (fun i hi => leibniz_abs_le ((((contDiff_const (c := (7 : ℝ))).mul h0).sub contDiff_const).of_le
            (by exact_mod_cast hi.trans hj_le_4))
          ((h0.pow 3).of_le (by exact_mod_cast hi.trans hj_le_4))
          (fun k hk => hLin2 k (hk.trans hi))
          (fun k hk => hPow_bd 3 k (hk.trans (hi.trans hj_le_4))))
        (fun m hm => hSq1 m hm)
      refine hL.trans_eq ?_
      simp only [Finset.sum_mul, mul_assoc]
    have hQ_num : Q = (fun w => (4 : ℝ)⁻¹ * (((3 * X w + q) * X w ^ 4 * iteratedDeriv 2 X w) +
        ((7 * X w - q) * X w ^ 3 * iteratedDeriv 1 X w ^ 2))) := by
      ext w; dsimp only [Q]; ring
    have hQ_sum : |iteratedDeriv j Q ζ| ≤ B_Q j * lam ^ (-3 / 2 : ℝ) := by
      rw [hQ_num, iteratedDeriv_const_mul (4 : ℝ)⁻¹
        (((((((contDiff_const (c := (3 : ℝ))).mul h0).add contDiff_const).mul (h0.pow 4)).mul h2).add
          (((((contDiff_const (c := (7 : ℝ))).mul h0).sub contDiff_const).mul (h0.pow 3)).mul (h1.pow 2))).of_le
          (by exact_mod_cast hj_le_4)).contDiffAt,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)]
      rw [show (fun w => (3 * X w + q) * X w ^ 4 * iteratedDeriv 2 X w +
          (7 * X w - q) * X w ^ 3 * iteratedDeriv 1 X w ^ 2) =
          (fun w => (3 * X w + q) * X w ^ 4 * iteratedDeriv 2 X w) +
          (fun w => (7 * X w - q) * X w ^ 3 * iteratedDeriv 1 X w ^ 2) from rfl,
        iteratedDeriv_add
          ((((((contDiff_const (c := (3 : ℝ))).mul h0).add contDiff_const).mul (h0.pow 4)).mul h2).of_le (by exact_mod_cast hj_le_4)).contDiffAt
          ((((((contDiff_const (c := (7 : ℝ))).mul h0).sub contDiff_const).mul (h0.pow 3)).mul (h1.pow 2)).of_le (by exact_mod_cast hj_le_4)).contDiffAt]
      have hAdd := (abs_add_le _ _).trans (add_le_add hTerm1 hTerm2)
      calc (4 : ℝ)⁻¹ * _ ≤ (4 : ℝ)⁻¹ * _ := mul_le_mul_of_nonneg_left hAdd (by norm_num)
        _ = B_Q j * lam ^ (-3 / 2 : ℝ) := by dsimp only [B_Q]; ring
    have hPow2_eq : lam ^ 2 * lam ^ (-3 / 2 : ℝ) = lam ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast lam 2, show ((2 : ℕ) : ℝ) = 2 from by norm_num, ← Real.rpow_add hlam_pos]
      norm_num
    calc lam ^ 2 * |iteratedDeriv j Q ζ|
        ≤ lam ^ 2 * (B_Q j * lam ^ (-3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hQ_sum (sq_nonneg _)
      _ = B_Q j * (lam ^ 2 * lam ^ (-3 / 2 : ℝ)) := by ring
      _ = B_Q j * lam ^ (1 / 2 : ℝ) := by rw [hPow2_eq]
  -- Combine `hRem_bd` and `hQ_bd`
  have hSum_eq : (fun z => E (c + l * z) / H (c + l * z)) =
      (fun z => R (c + l * z) / H (c + l * z)) + (fun z => lam ^ 2 * Q z) := funext hQ_eq
  have hRem_aff_cd : ContDiff ℝ j (fun z => R (c + l * z) / H (c + l * z)) :=
    (hf_rem_cd.of_le (by exact_mod_cast (by omega : j ≤ 8))).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hQ_aff_cd : ContDiff ℝ j (fun z => lam ^ 2 * Q z) := by
    have h0 := hXd_cd 0 (by omega)
    have h1 := hXd_cd 1 (by omega)
    have h2 := hXd_cd 2 (by omega)
    rw [iteratedDeriv_zero] at h0
    have hQ4 : ContDiff ℝ 4 Q :=
      ((((((contDiff_const (c := (3 : ℝ))).mul h0).add contDiff_const).mul (h0.pow 4)).mul h2).add
        (((((contDiff_const (c := (7 : ℝ))).mul h0).sub contDiff_const).mul (h0.pow 3)).mul (h1.pow 2))).div_const 4
    exact (contDiff_const (c := lam ^ 2)).mul (hQ4.of_le (by exact_mod_cast hj_le_4))
  change |iteratedDeriv j (fun z => E (c + l * z) / H (c + l * z)) ζ| ≤ K_core * lam ^ (1 / 2 : ℝ)
  rw [hSum_eq, iteratedDeriv_add hRem_aff_cd.contDiffAt hQ_aff_cd.contDiffAt]
  have hMaxQ : B_Q j ≤ max (B_Q 3) (B_Q 4) := by
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc |iteratedDeriv j (fun z => R (c + l * z) / H (c + l * z)) ζ +
          iteratedDeriv j (fun z => lam ^ 2 * Q z) ζ|
      ≤ |iteratedDeriv j (fun z => R (c + l * z) / H (c + l * z)) ζ| +
          |iteratedDeriv j (fun z => lam ^ 2 * Q z) ζ| := abs_add_le _ _
    _ ≤ B_rem * lam ^ (1 / 2 : ℝ) + B_Q j * lam ^ (1 / 2 : ℝ) := add_le_add hRem_bd hQ_bd
    _ ≤ B_rem * lam ^ (1 / 2 : ℝ) + max (B_Q 3) (B_Q 4) * lam ^ (1 / 2 : ℝ) := by
        gcongr
    _ = K_core * lam ^ (1 / 2 : ℝ) := by dsimp only [K_core]; ring

end HigherJetsAndForcing

section CoreImprovement

private theorem coreProfile_slope_curvature_physicalChart {L₁ ε tb S_per a b' r c CF : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {Z : ℝ → ℝ → ℝ}
    (htb_life : tb ∈ lifespan T) (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r)) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
    ∀ u ∈ Icc 0 σ,
      iteratedDeriv 1 (BootstrapCoreMaterial.coreProfile phys.centre phys.l
        (fun v s => phys.H v s / phys.m v) u) 0 = 0 ∧
      iteratedDeriv 2 (BootstrapCoreMaterial.coreProfile phys.centre phys.l
        (fun v s => phys.H v s / phys.m v) u) 0 = BootstrapCoreSources.selectedCurvature := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let H := labelHeight h Z
  let m := minimumHeight h Z center
  let τ := inverseMinimumClock T m
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  dsimp only
  intro u hu
  have ht : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
  let X := BootstrapCoreMaterial.coreProfile phys.centre phys.l (fun v s => phys.H v s / phys.m v) u
  have hX_cd : ContDiff ℝ 4 X := by
    have hH_cd : ContDiff ℝ 4 (H (τ u)) := (hH_jets.slices ⟨τ u, ht⟩).of_le (by norm_num)
    exact (hH_cd.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const (phys.m u)
  have hEnds := hCol.2.2.2.2.2.2.2.2.1 (τ u) ht
  have hDom_nhds : phys.domain u ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds hEnds.2.1 hEnds.2.2.1
  have h0_dom : (0 : ℝ) ∈ phys.domain u := ⟨hEnds.2.1.le, hEnds.2.2.1.le⟩
  have hEq_ev : (fun y => X (phys.S u y)) =ᶠ[𝓝 (0 : ℝ)] profile deltaZero two_lt_deltaZero := by
    refine Filter.eventuallyEq_of_mem hDom_nhds fun y hy => ?_
    exact (hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht y hy).2.2.2.2
  have hS_cd : ContDiffAt ℝ 4 (phys.S u) 0 :=
    (hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht 0 h0_dom).2.1
  have hS0 : phys.S u 0 = 0 := (hCol.2.2.2.2.2.2.2.2.2.2 (τ u) ht).1
  have hDS0 : deriv (phys.S u) 0 = 1 := (hCol.2.2.2.2.2.2.2.2.2.2 (τ u) ht).2
  have hProf_d1 : deriv (profile deltaZero two_lt_deltaZero) 0 = 0 := profile_deriv_zero two_lt_deltaZero
  have hS_d1 : HasDerivAt (phys.S u) (deriv (phys.S u) 0) 0 :=
    (hS_cd.differentiableAt (by norm_num)).hasDerivAt
  have hX_d1 : HasDerivAt X (deriv X (phys.S u 0)) (phys.S u 0) :=
    (hX_cd.differentiable (by norm_num) (phys.S u 0)).hasDerivAt
  have hComp_d1 : HasDerivAt (fun y => X (phys.S u y)) (deriv X (phys.S u 0) * deriv (phys.S u) 0) 0 :=
    hX_d1.comp 0 hS_d1
  rw [hS0] at hComp_d1
  have hD1_eq : deriv X 0 = 0 := by
    have h1 := hComp_d1.deriv
    rw [hEq_ev.deriv_eq, hProf_d1, hDS0, mul_one] at h1
    exact h1.symm
  have hS_d2 : HasDerivAt (deriv (phys.S u)) (iteratedDeriv 2 (phys.S u) 0) 0 := by
    have hD_cd : ContDiffAt ℝ 2 (deriv (phys.S u)) 0 := by
      have hS3 : ContDiffAt ℝ (2 + 1 : ℕ) (phys.S u) 0 := hS_cd.of_le (by norm_num)
      exact (hS3.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have h := (hD_cd.differentiableAt (by norm_num)).hasDerivAt
    rwa [show deriv (deriv (phys.S u)) = iteratedDeriv 2 (phys.S u) by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
  have hX1_d : HasDerivAt (deriv X) (iteratedDeriv 2 X (phys.S u 0)) (phys.S u 0) := by
    have h := (hX_cd.differentiable_iteratedDeriv 1 (by norm_num) (phys.S u 0)).hasDerivAt
    rwa [iteratedDeriv_one,
      show deriv (deriv X) = iteratedDeriv 2 X by rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
  have hComp1_d : HasDerivAt (fun y => deriv X (phys.S u y)) (iteratedDeriv 2 X 0 * deriv (phys.S u) 0) 0 :=
    (hX1_d.comp 0 hS_d1).congr_deriv (by rw [hS0])
  have hProd_d : HasDerivAt (fun y => deriv X (phys.S u y) * deriv (phys.S u) y)
      ((iteratedDeriv 2 X 0 * deriv (phys.S u) 0) * deriv (phys.S u) 0 +
        deriv X (phys.S u 0) * iteratedDeriv 2 (phys.S u) 0) 0 :=
    hComp1_d.mul hS_d2
  have hDeriv_eq_ev : deriv (fun y => X (phys.S u y)) =ᶠ[𝓝 (0 : ℝ)]
      fun y => deriv X (phys.S u y) * deriv (phys.S u) y := by
    have hS_nh : ∀ᶠ y in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (phys.S u) y :=
      (hS_cd.of_le (by norm_num)).eventually (by simp)
    refine hS_nh.mono fun y hy => ?_
    have hSy : HasDerivAt (phys.S u) (deriv (phys.S u) y) y := (hy.differentiableAt (by norm_num)).hasDerivAt
    have hXy : HasDerivAt X (deriv X (phys.S u y)) (phys.S u y) :=
      (hX_cd.differentiable (by norm_num) (phys.S u y)).hasDerivAt
    exact (hXy.comp y hSy).deriv
  have hD2_eq : iteratedDeriv 2 X 0 = BootstrapCoreSources.selectedCurvature := by
    have hEv2 : deriv (fun y => X (phys.S u y)) =ᶠ[𝓝 (0 : ℝ)]
        deriv (profile deltaZero two_lt_deltaZero) := hEq_ev.deriv
    have hEq2 : deriv (fun y => deriv X (phys.S u y) * deriv (phys.S u) y) 0 =
        deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 :=
      (hDeriv_eq_ev.symm.trans hEv2).deriv_eq
    rw [hProd_d.deriv, hS0, hD1_eq, hDS0, mul_one, mul_one, zero_mul, add_zero] at hEq2
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hEq2
    change iteratedDeriv 2 X 0 = iteratedDeriv 2 (profile deltaZero two_lt_deltaZero) 0
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hEq2]
  refine ⟨?_, hD2_eq⟩
  rw [iteratedDeriv_one]
  exact hD1_eq

private theorem core_evolution_of_inputs {L₁ ε tb S_per a b' r c CF : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {Z : ℝ → ℝ → ℝ}
    (htb_life : tb ∈ lifespan T) (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r))
    (hHeightTime : ∀ (n : ℕ), n ≤ 8 → ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ →
      let H := labelHeight h Z
      let Ht (t s : ℝ) := (1 / 6 : ℝ) *
        (1 - (tension 1 1 h u' π t - labelError 1 1 h u' π Z t s) / H t s)
      ∃ f g : ℝ → C(Icc a₀ b₀, ℝ),
        ContinuousOn f (lifespan T) ∧ ContinuousOn g (lifespan T) ∧
        (∀ t ∈ lifespan T, ∀ s : Icc a₀ b₀,
          f t s = iteratedDeriv n (H t) s ∧ g t s = iteratedDeriv n (Ht t) s) ∧
        ∀ t ∈ lifespan T, HasDerivWithinAt f (g t) (lifespan T) t)
    (hChart : ChartHypotheses (physicalChart T h u' π Z center S_per a b' r c ε CF)
      parameters (Icc 0 (TerminalMass.logarithmicTime (minimumHeight h Z center) tb))) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
    BootstrapCoreImprovement.Evolution σ phys.centre phys.l
      (fun u => phys.T u / phys.m u) phys.tension phys.M₀ phys.M₁
      (fun u s => phys.H u s / phys.m u) (fun u s => phys.E u s / phys.H u s) := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let H := labelHeight h Z
  let E := labelError 1 1 h u' π Z
  let Tc := tension 1 1 h u' π
  let m := minimumHeight h Z center
  let τ := inverseMinimumClock T m
  let σ := TerminalMass.logarithmicTime m tb
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  have hσ_nonneg : 0 ≤ σ := hClock.1
  have hτ_cont : Continuous (fun u : Icc 0 σ => (⟨τ u, hClock.2.2.2.2.1 u.2⟩ : Icc 0 tb)) :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hClock.2.2.1) _
  have hM_log_cont : Continuous (fun u : Icc 0 σ => phys.m u) :=
    continuousOn_iff_continuous_domRestrict.mp hChart.mass_continuous
  have hY_joints : AppF.JointSpatialJets 4 (fun u : Icc 0 σ => fun s => phys.H u s / phys.m u) := by
    refine ⟨fun u => ((hH_jets.slices ⟨τ u, hClock.2.2.2.2.1 u.2⟩).of_le (by norm_num)).div_const _, fun j hj => ?_⟩
    have hJetH : Continuous fun p : Icc 0 σ × ℝ => iteratedDeriv j (H (τ p.1)) p.2 :=
      (hH_jets.joint j (hj.trans (by norm_num))).comp (hτ_cont.prodMap continuous_id)
    have hDiv_eq : (fun p : Icc 0 σ × ℝ => iteratedDeriv j (fun s => phys.H p.1 s / phys.m p.1) p.2) =
        fun p : Icc 0 σ × ℝ => iteratedDeriv j (H (τ p.1)) p.2 / phys.m p.1 := by
      ext p
      have hCd : ContDiff ℝ j (H (τ p.1)) :=
        (hH_jets.slices ⟨τ p.1, hClock.2.2.2.2.1 p.1.2⟩).of_le (by exact_mod_cast hj.trans (by norm_num))
      have hInv : (fun s => phys.H p.1 s / phys.m p.1) = fun s => (phys.m p.1)⁻¹ * H (τ p.1) s := by
        ext s; change H (τ p.1) s / phys.m p.1 = _; ring
      rw [hInv, iteratedDeriv_const_mul (phys.m p.1)⁻¹ hCd.contDiffAt]
      ring
    rw [hDiv_eq]
    exact hJetH.div (hM_log_cont.comp continuous_fst) fun p => (hChart.mass_pos p.1 p.1.2).ne'
  have hG_joints : AppF.JointSpatialJets 4 (fun u : Icc 0 σ => fun s => phys.E u s / phys.H u s) := by
    have hH_on : AppF.Lemma05SpatialJets.ContinuousSpatialJetsOn 4
        (fun (t : Icc 0 tb) s => H t s) univ :=
      .of_joint (⟨fun a => (hH_jets.slices a).of_le (by norm_num),
        fun j hj => hH_jets.joint j (hj.trans (by norm_num))⟩)
    have hE_on : AppF.Lemma05SpatialJets.ContinuousSpatialJetsOn 4
        (fun (t : Icc 0 tb) s => E t s) univ :=
      .of_joint (⟨fun a => (hE_jets.slices a).of_le (by norm_num),
        fun j hj => hE_jets.joint j (hj.trans (by norm_num))⟩)
    have hInv_cd : ContDiffOn ℝ 4 (Inv.inv : ℝ → ℝ) (Ioi 0) :=
      (contDiffOn_inv (𝕜 := ℝ)).mono fun _ hx => ne_of_gt hx
    have hHinv_on : AppF.Lemma05SpatialJets.ContinuousSpatialJetsOn 4
        (fun (t : Icc 0 tb) s => (H t s)⁻¹) univ :=
      hH_on.comp isOpen_Ioi hInv_cd fun p _ => hPos p.1 p.1.2 p.2
    have hDiv_on := hE_on.mul hHinv_on
    refine ⟨fun u => ?_, fun j hj => ?_⟩
    · exact ((hE_jets.slices ⟨τ u, hClock.2.2.2.2.1 u.2⟩).of_le (by norm_num)).div
        ((hH_jets.slices ⟨τ u, hClock.2.2.2.2.1 u.2⟩).of_le (by norm_num))
        fun s => (hPos (τ u) (hClock.2.2.2.2.1 u.2) s).ne'
    · have hCont := hDiv_on.2 j hj
      rw [continuousOn_univ] at hCont
      have hEq : (fun p : Icc 0 σ × ℝ => iteratedDeriv j (fun s => phys.E p.1 s / phys.H p.1 s) p.2) =
          (fun p : Icc 0 tb × ℝ => iteratedDeriv j (fun s => E p.1 s * (H p.1 s)⁻¹) p.2) ∘
            (fun p : Icc 0 σ × ℝ => (⟨τ p.1, hClock.2.2.2.2.1 p.1.2⟩, p.2)) := by
        ext p; rfl
      rw [hEq]
      exact hCont.comp (hτ_cont.prodMap continuous_id)
  have hCenter_deriv : ∀ u ∈ Icc 0 σ,
      HasDerivWithinAt phys.centre (-(phys.l u * phys.M₀ u)) (Icc 0 σ) u := by
    refine hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hσ_nonneg hChart.centre_continuous
      ((hChart.scale_continuous.mul hChart.M₀_continuous).neg) fun u hu => ?_
    simpa only [neg_mul] using hChart.centre_law u (by rwa [interior_Icc])
  have hLength_deriv : ∀ u ∈ Icc 0 σ,
      HasDerivWithinAt phys.l (-BootstrapCoreImprovement.coreRate phys.tension phys.M₁ u * phys.l u)
        (Icc 0 σ) u := by
    refine hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hσ_nonneg hChart.scale_continuous
      (((((continuousOn_const.add hChart.tension_continuous).add hChart.M₁_continuous).neg)).mul
        hChart.scale_continuous) fun u hu => ?_
    have hLaw := hChart.scale_law u (by rwa [interior_Icc])
    refine hLaw.congr_deriv ?_
    dsimp only [BootstrapCoreImprovement.coreRate]
    ring
  have hHeight_deriv : ∀ u ∈ Icc 0 σ, ∀ s : ℝ,
      HasDerivWithinAt (fun v => phys.H v s / phys.m v)
        (BootstrapCoreTaylor.u (phys.T u / phys.m u) (phys.H u s / phys.m u) -
          BootstrapCoreImprovement.centerForcing phys.centre (fun v x => phys.E v x / phys.H v x) u *
            (phys.H u s / phys.m u) + phys.E u s / phys.H u s) (Icc 0 σ) u := by
    intro u hu s
    have hH_s_cont : ContinuousOn (fun v => phys.H v s) (Icc 0 σ) := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have hEq : (Icc 0 σ).domRestrict (fun v => phys.H v s) =
          (fun p : Icc 0 tb × ℝ => iteratedDeriv 0 (H p.1) p.2) ∘
            (fun x : Icc 0 σ => ((⟨τ x, hClock.2.2.2.2.1 x.2⟩ : Icc 0 tb), s)) := by
        ext x
        change H (τ x) s = iteratedDeriv 0 (H (τ x)) s
        rw [iteratedDeriv_zero]
      rw [hEq]
      exact (hH_jets.joint 0 (by omega)).comp (hτ_cont.prodMk continuous_const)
    have hE_s_cont : ContinuousOn (fun v => phys.E v s) (Icc 0 σ) := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have hEq : (Icc 0 σ).domRestrict (fun v => phys.E v s) =
          (fun p : Icc 0 tb × ℝ => iteratedDeriv 0 (E p.1) p.2) ∘
            (fun x : Icc 0 σ => ((⟨τ x, hClock.2.2.2.2.1 x.2⟩ : Icc 0 tb), s)) := by
        ext x
        change E (τ x) s = iteratedDeriv 0 (E (τ x)) s
        rw [iteratedDeriv_zero]
      rw [hEq]
      exact (hE_jets.joint 0 (by omega)).comp (hτ_cont.prodMk continuous_const)
    have hY_cont : ContinuousOn (fun v => phys.H v s / phys.m v) (Icc 0 σ) :=
      hH_s_cont.div hChart.mass_continuous fun v hv => (hChart.mass_pos v hv).ne'
    have hCenter_E_cont : ContinuousOn (fun v => phys.E v (phys.centre v)) (Icc 0 σ) := by
      have hE_joint : Continuous fun p : Icc 0 σ × ℝ => phys.E p.1 p.2 := by
        have hEq : (fun p : Icc 0 σ × ℝ => phys.E p.1 p.2) =
            (fun p : Icc 0 tb × ℝ => iteratedDeriv 0 (E p.1) p.2) ∘
              (fun p : Icc 0 σ × ℝ => ((⟨τ p.1, hClock.2.2.2.2.1 p.1.2⟩ : Icc 0 tb), p.2)) := by
          ext p
          change E (τ p.1) p.2 = iteratedDeriv 0 (E (τ p.1)) p.2
          rw [iteratedDeriv_zero]
        rw [hEq]
        exact (hE_jets.joint 0 (by omega)).comp (hτ_cont.prodMap continuous_id)
      have hPath : Continuous (fun v : Icc 0 σ => (v, phys.centre v)) :=
        continuous_id.prodMk (continuousOn_iff_continuous_domRestrict.mp hChart.centre_continuous)
      exact continuousOn_iff_continuous_domRestrict.mpr (hE_joint.comp hPath)
    have hCenter_H_cont : ContinuousOn (fun v => phys.H v (phys.centre v)) (Icc 0 σ) := by
      have hH_joint : Continuous fun p : Icc 0 σ × ℝ => phys.H p.1 p.2 := by
        have hEq : (fun p : Icc 0 σ × ℝ => phys.H p.1 p.2) =
            (fun p : Icc 0 tb × ℝ => iteratedDeriv 0 (H p.1) p.2) ∘
              (fun p : Icc 0 σ × ℝ => ((⟨τ p.1, hClock.2.2.2.2.1 p.1.2⟩ : Icc 0 tb), p.2)) := by
          ext p
          change H (τ p.1) p.2 = iteratedDeriv 0 (H (τ p.1)) p.2
          rw [iteratedDeriv_zero]
        rw [hEq]
        exact (hH_jets.joint 0 (by omega)).comp (hτ_cont.prodMap continuous_id)
      have hPath : Continuous (fun v : Icc 0 σ => (v, phys.centre v)) :=
        continuous_id.prodMk (continuousOn_iff_continuous_domRestrict.mp hChart.centre_continuous)
      exact continuousOn_iff_continuous_domRestrict.mpr (hH_joint.comp hPath)
    have hTc_log_cont : ContinuousOn phys.T (Icc 0 σ) := by
      have hTc_eq : ∀ v ∈ Icc 0 σ, phys.T v =
          (phys.tension v + qOfDelta deltaZero) * phys.m v + phys.E v (phys.centre v) := by
        intro v hv
        have hm0 : phys.m v ≠ 0 := (hChart.mass_pos v hv).ne'
        change Tc (τ v) = ((Tc (τ v) - E (τ v) (center (τ v))) / phys.m v - qOfDelta deltaZero +
          qOfDelta deltaZero) * phys.m v + E (τ v) (center (τ v))
        field_simp [hm0]
        ring
      exact (((hChart.tension_continuous.add continuousOn_const).mul hChart.mass_continuous).add
        hCenter_E_cont).congr (fun v hv => (hTc_eq v hv))
    have hRHS_cont : ContinuousOn (fun v =>
        BootstrapCoreTaylor.u (phys.T v / phys.m v) (phys.H v s / phys.m v) -
          BootstrapCoreImprovement.centerForcing phys.centre (fun w x => phys.E w x / phys.H w x) v *
            (phys.H v s / phys.m v) + phys.E v s / phys.H v s) (Icc 0 σ) := by
      have hq_cont : ContinuousOn (fun v => phys.T v / phys.m v) (Icc 0 σ) :=
        hTc_log_cont.div hChart.mass_continuous fun v hv => (hChart.mass_pos v hv).ne'
      have hg_cont : ContinuousOn (fun v => phys.E v s / phys.H v s) (Icc 0 σ) :=
        hE_s_cont.div hH_s_cont fun v hv => (hPos (τ v) (hClock.2.2.2.2.1 hv) s).ne'
      have hcf_cont : ContinuousOn
          (BootstrapCoreImprovement.centerForcing phys.centre (fun w x => phys.E w x / phys.H w x)) (Icc 0 σ) :=
        hCenter_E_cont.div hCenter_H_cont fun v hv => (hPos (τ v) (hClock.2.2.2.2.1 hv) _).ne'
      have hu_cont : ContinuousOn
          (fun v => BootstrapCoreTaylor.u (phys.T v / phys.m v) (phys.H v s / phys.m v)) (Icc 0 σ) := by
        dsimp only [BootstrapCoreTaylor.u]
        exact (((hq_cont.sub continuousOn_const).mul hY_cont).add continuousOn_const).sub
          (hq_cont.div hY_cont fun v hv => (div_pos (hPos (τ v) (hClock.2.2.2.2.1 hv) s) (hChart.mass_pos v hv)).ne')
      exact (hu_cont.sub (hcf_cont.mul hY_cont)).add hg_cont
    refine hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hσ_nonneg hY_cont hRHS_cont (fun v hv => ?_) u hu
    have hv_Icc : v ∈ Icc 0 σ := Ioo_subset_Icc_self hv
    have hClock_v := hClock.2.2.2.2.2.2.2.2 v hv
    have hτv_Icc : τ v ∈ Icc 0 tb := Ioo_subset_Icc_self hClock_v.1
    obtain ⟨f, g, _, _, hFg, hF_deriv⟩ := hHeightTime 0 (by norm_num) s s le_rfl
    have hτv_life : τ v ∈ lifespan T := ⟨hτv_Icc.1, (WithTop.coe_le_coe.mpr hτv_Icc.2).trans_lt htb_life.2⟩
    let eval : C(Icc s s, ℝ) →L[ℝ] ℝ :=
      { toFun := fun φ => φ ⟨s, le_rfl, le_rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_eval_const (⟨s, le_rfl, le_rfl⟩ : Icc s s) }
    have hEv_d : HasDerivWithinAt (fun t => H t s)
        ((1 / 6 : ℝ) * (1 - (Tc (τ v) - E (τ v) s) / H (τ v) s)) (lifespan T) (τ v) := by
      have h1 := eval.hasFDerivAt.comp_hasDerivWithinAt (τ v) (hF_deriv (τ v) hτv_life)
      have hEq1 : (fun t => H t s) =ᶠ[𝓝[lifespan T] τ v] (⇑eval ∘ f) := by
        refine eventually_nhdsWithin_of_forall fun t ht => ?_
        have hFg0 := hFg t ht ⟨s, le_rfl, le_rfl⟩
        rw [iteratedDeriv_zero] at hFg0
        exact hFg0.1.symm
      have hAt : H (τ v) s = (⇑eval ∘ f) (τ v) := by
        have hFg0 := hFg (τ v) hτv_life ⟨s, le_rfl, le_rfl⟩
        rw [iteratedDeriv_zero] at hFg0
        exact hFg0.1.symm
      refine (h1.congr_of_eventuallyEq hEq1 hAt).congr_deriv ?_
      dsimp only [eval, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      exact (hFg (τ v) hτv_life ⟨s, le_rfl, le_rfl⟩).2
    have hLife_nhds : lifespan T ∈ 𝓝 (τ v) :=
      mem_of_superset (Ioo_mem_nhds hClock_v.1.1 hClock_v.1.2) fun t ht =>
        ⟨ht.1.le, (WithTop.coe_lt_coe.mpr ht.2).trans htb_life.2⟩
    have hH_t_at : HasDerivAt (fun t => H t s)
        ((1 / 6 : ℝ) * (1 - (Tc (τ v) - E (τ v) s) / H (τ v) s)) (τ v) :=
      hEv_d.hasDerivAt hLife_nhds
    have hH_v : HasDerivAt (fun w => phys.H w s)
        (((1 / 6 : ℝ) * (1 - (Tc (τ v) - E (τ v) s) / H (τ v) s)) * (6 * m (τ v))) v :=
      hH_t_at.comp v hClock_v.2
    have hm_v : HasDerivAt phys.m ((-(qOfDelta deltaZero - 1) - phys.tension v) * phys.m v) v :=
      hChart.mass_law v (by rwa [interior_Icc])
    have hm0 : phys.m v ≠ 0 := (hChart.mass_pos v hv_Icc).ne'
    have hH0 : phys.H v s ≠ 0 := (hPos (τ v) hτv_Icc s).ne'
    have hQuo := hH_v.div hm_v hm0
    have hAlg : (((1 / 6 : ℝ) * (1 - (Tc (τ v) - E (τ v) s) / H (τ v) s)) * (6 * m (τ v)) * phys.m v -
        phys.H v s * ((-(qOfDelta deltaZero - 1) - phys.tension v) * phys.m v)) / phys.m v ^ 2 =
        BootstrapCoreTaylor.u ((phys.T v - phys.E v (phys.centre v)) / phys.m v) (phys.H v s / phys.m v) +
          (phys.E v s - phys.E v (phys.centre v)) / (phys.m v * (phys.H v s / phys.m v)) := by
      have hm_eq_v : phys.m v = m (τ v) := rfl
      have hTv : phys.T v = Tc (τ v) := rfl
      have hHv : phys.H v s = H (τ v) s := rfl
      have hEv : phys.E v s = E (τ v) s := rfl
      have hE0 : phys.E v (phys.centre v) = E (τ v) (center (τ v)) := rfl
      have hTp : phys.tension v = (Tc (τ v) - E (τ v) (center (τ v))) / m (τ v) - qOfDelta deltaZero := rfl
      rw [hTp, hTv, hHv, hEv, hE0, hm_eq_v]
      have hm_pos : m (τ v) ≠ 0 := hm0
      have hH_pos : H (τ v) s ≠ 0 := hH0
      dsimp only [BootstrapCoreTaylor.u]
      field_simp [hm_pos, hH_pos]
      ring
    have hNorm_law := BootstrapCoreMaterial.hasDerivWithinAt_fixedLabel_of_normalizedLaw
      (times := univ) (H := fun w => phys.H w s) (m := phys.m)
      (t := v) (T := phys.T v) (E := phys.E v s) (E₀ := phys.E v (phys.centre v))
      hH0 hm0 (hQuo.congr_deriv hAlg).hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at hNorm_law
    refine hNorm_law.congr_deriv ?_
    have hm_c : phys.H v (phys.centre v) = phys.m v := (hm_eq (τ v) hτv_Icc).symm
    change BootstrapCoreTaylor.u (phys.T v / phys.m v) (phys.H v s / phys.m v) -
        phys.E v (phys.centre v) / phys.m v * (phys.H v s / phys.m v) + phys.E v s / phys.H v s =
      BootstrapCoreTaylor.u (phys.T v / phys.m v) (phys.H v s / phys.m v) -
        (phys.E v (phys.centre v) / phys.H v (phys.centre v)) * (phys.H v s / phys.m v) +
        phys.E v s / phys.H v s
    rw [hm_c]
  exact
    { heightJoints := hY_joints
      forcingJoints := hG_joints
      minimum := fun u hu s =>
        (one_le_div (hChart.mass_pos u hu)).2 (by
          change m (τ u) ≤ H (τ u) s
          dsimp only [m]
          rw [hm_eq (τ u) (hClock.2.2.2.2.1 hu)]
          exact hMin (τ u) (hClock.2.2.2.2.1 hu) s)
      length_pos := hChart.scale_pos
      tension_error_continuous := hChart.tension_continuous
      curvature_modulation_continuous := hChart.M₁_continuous
      center_derivative := hCenter_deriv
      length_derivative := hLength_deriv
      height_derivative := hHeight_deriv }

private theorem coreEvolution_mono {σ σ' : ℝ} {center length q p M₀ M₁ : ℝ → ℝ}
    {Y g : ℝ → ℝ → ℝ} (hσ : σ' ≤ σ)
    (hEv : BootstrapCoreImprovement.Evolution σ center length q p M₀ M₁ Y g) :
    BootstrapCoreImprovement.Evolution σ' center length q p M₀ M₁ Y g := by
  have hSub : Icc 0 σ' ⊆ Icc 0 σ := Icc_subset_Icc_right hσ
  have hEmb : Continuous (fun u : Icc 0 σ' => (⟨u.1, hSub u.2⟩ : Icc 0 σ)) :=
    continuous_subtype_val.subtype_mk _
  exact
    { heightJoints := ⟨fun u => hEv.heightJoints.slices ⟨u.1, hSub u.2⟩,
        fun j hj => (hEv.heightJoints.joint j hj).comp (hEmb.prodMap continuous_id)⟩
      forcingJoints := ⟨fun u => hEv.forcingJoints.slices ⟨u.1, hSub u.2⟩,
        fun j hj => (hEv.forcingJoints.joint j hj).comp (hEmb.prodMap continuous_id)⟩
      minimum := fun t ht s => hEv.minimum t (hSub ht) s
      length_pos := fun t ht => hEv.length_pos t (hSub ht)
      tension_error_continuous := hEv.tension_error_continuous.mono hSub
      curvature_modulation_continuous := hEv.curvature_modulation_continuous.mono hSub
      center_derivative := fun t ht => (hEv.center_derivative t (hSub ht)).mono hSub
      length_derivative := fun t ht => (hEv.length_derivative t (hSub ht)).mono hSub
      height_derivative := fun t ht s => (hEv.height_derivative t (hSub ht) s).mono hSub }

private theorem coreBounds_mono {σ σ' r A : ℝ} {center length q p M₀ M₁ : ℝ → ℝ}
    {Y g : ℝ → ℝ → ℝ} (hσ : σ' ≤ σ)
    (hB : BootstrapCoreImprovement.Bounds σ r A center length q p M₀ M₁ Y g) :
    BootstrapCoreImprovement.Bounds σ' r A center length q p M₀ M₁ Y g :=
  { tension := fun t ht => hB.tension t (Icc_subset_Icc_right hσ ht)
    tension_range := fun t ht => hB.tension_range t (Icc_subset_Icc_right hσ ht)
    tension_error_small := fun t ht => hB.tension_error_small t (Icc_subset_Icc_right hσ ht)
    center_damping := fun t ht => hB.center_damping t (Icc_subset_Icc_right hσ ht)
    modulation_small := fun t ht => hB.modulation_small t (Icc_subset_Icc_right hσ ht)
    center_slope := fun t ht => hB.center_slope t (Icc_subset_Icc_right hσ ht)
    center_curvature := fun t ht => hB.center_curvature t (Icc_subset_Icc_right hσ ht)
    relaxed_third := fun t ht => hB.relaxed_third t (Icc_subset_Icc_right hσ ht)
    forcing_third := fun t ht => hB.forcing_third t (Icc_subset_Icc_right hσ ht)
    forcing_fourth := fun t ht => hB.forcing_fourth t (Icc_subset_Icc_right hσ ht)
    initial_third := hB.initial_third
    initial_fourth := hB.initial_fourth }

/-- Core `X^(3), X^(4)` improvement theorem for Proposition 8.1:
produces `ζ₀ > 0` (independent of `ζc, V, B, K, Cσ, ..., CF, ε, T, h`) and shows that for any
`ζc ∈ Ioc 0 ζ₀` and `ε` satisfying the smallness thresholds, `|C.toFields.Xjet j (t, z)| ≤ xStarTarget`
for all `t ∈ Icc 0 tb`, `j ∈ Icc 3 4`, and `z ∈ Icc (-ζc) ζc`. -/
theorem core_improvement_of_inputs :
    ∃ ζ₀ > (0 : ℝ),
      ∀ {L₁ ε tb S_per a b' r c CF s κ b d Bd cLambda CLambda bEnd BEnd ηp stage dStar
          ζc V B K B_s06 K_core : ℝ}
        (hL₁ : 0 < L₁) (hε : 0 < ε),
        0 ≤ tb → 0 < c → 23 / 2 < s →
        0 < S_per → b' - a < S_per / 4 → 0 < r → r < S_per / 8 →
        0 < ζc → ζc ≤ ζ₀ → 0 ≤ B_s06 → 0 ≤ K_core →
        0 ≤ CF → 0 ≤ ηp →
        ηp ≤ 3 * weight / 20 →
        Real.exp (4 / 5) * (CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero)) * ε ≤ 1 →
        B_s06 * (Real.exp (4 / 5) * (CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero)) * ε) ^ 2 +
          4 * CF * (CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero) * ε) ^ 2 ≤ 1 / 4 →
        CF * (CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero) * ε) ^ 2 ≤ ζc / 4 →
        K_core * (Real.exp (4 / 5) * (CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero)) * ε) ^ (1 / 2 : ℝ) ≤
          xStarTarget / 4 →
        letI : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
        ∀ {f : PositiveInitialNeckClass (L₁ / ε) s c κ (-(L₁ / ε / 2)) (-b) (-d) d b (L₁ / ε / 2)}
          {e : ℝ ≃o ℝ}
          (_hInitB : InitialBounds (L₁ := L₁) (modelScalarParameters _ weight_le)
            f e ε Bd CF cLambda CLambda bEnd BEnd ηp stage dStar)
          {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
          {π : ℝ → Pressure (L₁ / ε)} {A_red Z : ℝ → ℝ → ℝ}
          (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
          (_hEv0 : h 0 = f.val.val.continuousProfile)
          (_htb_life : tb ∈ lifespan T)
          (center : ℝ → ℝ)
          (_hInitNeck : Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) c
            (a - S_per / 4) (volumePeriod h 0) a b')
          (_hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
          (_hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
          (_hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
          (_hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
          (_hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
          (_hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
          (_hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
          (_hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
          (_hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r))
          (_hHeightTime : ∀ (n : ℕ), n ≤ 8 → ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ →
            let H := labelHeight h Z
            let Ht (t s : ℝ) := (1 / 6 : ℝ) *
              (1 - (tension 1 1 h u' π t - labelError 1 1 h u' π Z t s) / H t s)
            ∃ f g : ℝ → C(Icc a₀ b₀, ℝ),
              ContinuousOn f (lifespan T) ∧ ContinuousOn g (lifespan T) ∧
              (∀ t ∈ lifespan T, ∀ s : Icc a₀ b₀,
                f t s = iteratedDeriv n (H t) s ∧ g t s = iteratedDeriv n (Ht t) s) ∧
              ∀ t ∈ lifespan T, HasDerivWithinAt f (g t) (lifespan T) t)
          (_hTens_bd : ∀ t ∈ Icc 0 tb,
            (∀ s : ℝ, 0 < tension 1 1 h u' π t / labelHeight h Z t s ∧
              tension 1 1 h u' π t / labelHeight h Z t s < 3 / 2) ∧
            tension 1 1 h u' π t / minimumHeight h Z center t ∈ Icc 1 2),
          let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
          let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
          let P := Prop01Bootstrap.targets ηp phys.εM phys.Lb ζc V xStarTarget ε B K
          let C := AppF.Lemma05BootstrapFields.physicalFields hRed P two_lt_deltaZero a b' center
          BootstrapForcingPrefix.ProvisionalPrefix phys σ weight ηp →
            phys.εM ≤ 2 * gammaC / 2 →
            neckParameter phys 0 * S06.Prop01Tension.labelBracket phys.Lb ^ ((3 - deltaZero) / deltaZero) ≤
              CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero) * ε →
            ChartHypotheses phys parameters (Icc 0 σ) →
            (∀ u ∈ Icc 0 σ, S06.Prop01.Hypotheses phys u B_s06 (1 / 2) (1 / 4) 4) →
            (∀ u ∈ Icc 0 σ, ∀ j : ℕ, j = 3 ∨ j = 4 → ∀ ζ ∈ Icc (-1 / 16 : ℝ) (1 / 16),
              |iteratedDeriv j (fun z => phys.E u (phys.centre u + phys.l u * z) /
                phys.H u (phys.centre u + phys.l u * z)) ζ| ≤
                K_core * neckParameter phys u ^ (1 / 2 : ℝ)) →
            (∀ t ∈ Icc 0 tb, ScalarImprovement P C.toFields C.M₀ C.physicalM₁ t) →
            (∀ t ∈ Icc 0 tb, Bounds (· ≤ ·) P C.toFields t) →
            ∀ t ∈ Icc 0 tb, ∀ j ∈ Icc 3 4, ∀ z ∈ Icc (-ζc) ζc,
              |C.toFields.Xjet j (t, z)| ≤ xStarTarget := by
  obtain ⟨ρ, hρ_mem, hCoreImp⟩ := BootstrapCoreImprovement.exists_radius_for_core_improvement
    BootstrapCoreSources.selectedReferenceJetNorm_nonneg
  refine ⟨min ρ (1 / 16), lt_min hρ_mem.1 (by norm_num), ?_⟩
  intro L₁ ε tb S_per a b' r c CF s κ b d Bd cLambda CLambda bEnd BEnd ηp stage dStar
    ζc V B K B_s06 K_core hL₁ hε htb hc hs hS_pos hb_gap hr hrS hζ_pos hζ_le
    hBs06 hKcore hCF hηp_nn hηp hEps1 hEps2 hEps3 hEps4 f e hInitB T h u' π A_red Z hRed hEv0 htb_life center
    hInitNeck hmC_life hmPos_life hm_eq hH_jets hE_jets hPos hMin hReg hReg_col hHeightTime hTens_bd
    phys σ P C hPref hSmallκ hInit_neck hChart hS06 hCoreForc hScalar hBounds
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let m := minimumHeight h Z center
  let τ := inverseMinimumClock T m
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  have hEvol := core_evolution_of_inputs hL₁ hε htb hS_pos hb_gap hr hrS htb_life center
    hmC_life hmPos_life hm_eq hH_jets hE_jets hPos hMin hReg hReg_col hHeightTime hChart
  let Cinit := CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero)
  have hNeck0_le : neckParameter phys 0 ≤ Cinit * ε := by
    have hBr : 1 ≤ S06.Prop01Tension.labelBracket phys.Lb := by
      change (1 : ℝ) ≤ Real.sqrt (1 + phys.Lb ^ 2)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + phys.Lb ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg phys.Lb))
    have hExp_nn : 0 ≤ (3 - deltaZero) / deltaZero := by
      have hdz2 := deltaZero_bounds.2
      have hdz1 := deltaZero_bounds.1
      norm_num at hdz1 hdz2
      exact div_nonneg (by linarith) (by linarith)
    have hPow_ge : 1 ≤ S06.Prop01Tension.labelBracket phys.Lb ^ ((3 - deltaZero) / deltaZero) :=
      Real.one_le_rpow hBr hExp_nn
    have hNeck0_nn : 0 ≤ neckParameter phys 0 :=
      div_nonneg (pow_nonneg (hChart.mass_pos 0 hChart.zero_mem).le 3)
        (hChart.scale_pos 0 hChart.zero_mem).le
    exact (le_mul_of_one_le_right hNeck0_nn hPow_ge).trans hInit_neck
  have hNeck_u_le : ∀ u ∈ Icc 0 σ, neckParameter phys u ≤ Real.exp (4 / 5) * (Cinit * ε) := by
    intro u hu
    have hDec := BootstrapForcingPrefix.neck_decay_of_provisional_prefix hPref weight_spec.1
      hηp hSmallκ hChart.mass_pos hChart.scale_pos hu
    have hExp_le : Real.exp (-gammaC * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gammaC_pos.le) hu.1)
    calc neckParameter phys u
        ≤ Real.exp (4 / 5) * neckParameter phys 0 * Real.exp (-gammaC * u) := hDec
      _ ≤ Real.exp (4 / 5) * neckParameter phys 0 * 1 :=
          mul_le_mul_of_nonneg_left hExp_le (mul_nonneg (Real.exp_pos _).le
            (div_nonneg (pow_nonneg (hChart.mass_pos 0 hChart.zero_mem).le 3)
              (hChart.scale_pos 0 hChart.zero_mem).le))
      _ ≤ Real.exp (4 / 5) * (Cinit * ε) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hNeck0_le (Real.exp_pos _).le
  have hEpsM_nn : 0 ≤ phys.εM := by
    have hτ0 : τ 0 = 0 := hClock.2.2.2.2.2.2.2.1
    have hNeck0_eq : neckParameter phys 0 = m 0 ^ 3 / curvatureLength deltaZero two_lt_deltaZero
        (labelHeight h Z) center m 0 := by
      change m (τ 0) ^ 3 / curvatureLength deltaZero two_lt_deltaZero
          (labelHeight h Z) center m (τ 0) = _
      rw [hτ0]
    have hεM_eq : phys.εM = CF * neckParameter phys 0 ^ 2 := by
      rw [hNeck0_eq]; rfl
    rw [hεM_eq]
    exact mul_nonneg hCF (sq_nonneg _)
  have hEpsM_le : phys.εM ≤ CF * (Cinit * ε) ^ 2 := by
    have hτ0 : τ 0 = 0 := hClock.2.2.2.2.2.2.2.1
    have hNeck0_eq : neckParameter phys 0 = m 0 ^ 3 / curvatureLength deltaZero two_lt_deltaZero
        (labelHeight h Z) center m 0 := by
      change m (τ 0) ^ 3 / curvatureLength deltaZero two_lt_deltaZero
          (labelHeight h Z) center m (τ 0) = _
      rw [hτ0]
    have hεM_eq : phys.εM = CF * neckParameter phys 0 ^ 2 := by
      rw [hNeck0_eq]; rfl
    rw [hεM_eq]
    have hNeck0_nn : 0 ≤ neckParameter phys 0 :=
      div_nonneg (pow_nonneg (hChart.mass_pos 0 hChart.zero_mem).le 3)
        (hChart.scale_pos 0 hChart.zero_mem).le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNeck0_nn hNeck0_le 2) hCF
  have hSlopeCurv := coreProfile_slope_curvature_physicalChart (c := c) (CF := CF) (u' := u') (π := π)
    hL₁ hε htb hS_pos hb_gap hr hrS htb_life
    center hmC_life hmPos_life hm_eq hH_jets hPos hMin hReg hReg_col
  have h0_Icc : (0 : ℝ) ∈ Icc 0 tb := ⟨le_rfl, htb⟩
  have h0_T : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, (WithTop.coe_le_coe.mpr htb).trans_lt htb_life.2⟩
  have hAlign := initial_neck_alignment_uncond f hs hRed hEv0 h0_T
    (show Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) c (a - S_per / 4)
      (volumePeriod h 0) a b' from hInitNeck)
    (hReg.interior 0 h0_Icc) (hReg.uniqueMinimum 0 h0_Icc)
  obtain ⟨_shift, _, _, _, _, _, _, hNorm_eq, _, _⟩ := hAlign.2
  have hCoreBds : BootstrapCoreImprovement.Bounds σ ζc xStarTarget phys.centre phys.l
      (fun u => phys.T u / phys.m u) phys.tension phys.M₀ phys.M₁
      (fun u s => phys.H u s / phys.m u) (fun u s => phys.E u s / phys.H u s) := by
    refine
      { tension := fun u hu => ?_
        tension_range := fun u hu => (hTens_bd (τ u) (hClock.2.2.2.2.1 hu)).2
        tension_error_small := fun u hu => ?_
        center_damping := fun u hu => ?_
        modulation_small := fun u hu => ?_
        center_slope := fun u hu => (hSlopeCurv u hu).1
        center_curvature := fun u hu => (hSlopeCurv u hu).2
        relaxed_third := fun u hu x hx => ?_
        forcing_third := fun u hu x hx => ?_
        forcing_fourth := fun u hu x hx => ?_
        initial_third := fun x hx => ?_
        initial_fourth := fun x hx => ?_ }
    · have ht := hClock.2.2.2.2.1 hu
      have hm0 : phys.m u ≠ 0 := (hChart.mass_pos u hu).ne'
      have hm_c : phys.H u (phys.centre u) = phys.m u := (hm_eq (τ u) ht).symm
      change phys.T u / phys.m u = qOfDelta deltaZero +
          ((phys.T u - phys.E u (phys.centre u)) / phys.m u - qOfDelta deltaZero) +
          phys.E u (phys.centre u) / phys.H u (phys.centre u)
      rw [hm_c]
      field_simp [hm0]
      ring
    · have ht := hClock.2.2.2.2.1 hu
      have hSc := (hScalar (τ u) ht).1
      have hσ_eq : C.toFields.σ (τ u) = u := hClock.2.2.2.2.2.2.1 u hu
      have hp_eq : C.toFields.p (τ u) = phys.tension u := rfl
      rw [hσ_eq, hp_eq] at hSc
      have hTheta_le : theta ≤ 1 := by
        dsimp only [theta]; linarith only [weight_spec.2.2.1]
      have hExp_le : Real.exp (-weight * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr weight_spec.1.le) hu.1)
      have hη_pos : 0 ≤ ηp * Real.exp (-weight * u) :=
        mul_nonneg hηp_nn (Real.exp_pos _).le
      calc |phys.tension u|
          ≤ theta * (ηp * Real.exp (-weight * u)) := hSc
        _ ≤ 1 * (ηp * 1) :=
            mul_le_mul hTheta_le (mul_le_mul_of_nonneg_left hExp_le hηp_nn) hη_pos zero_le_one
        _ ≤ (3 * weight / 20) := by linarith only [hηp]
        _ ≤ 3 * (1 / 100) / 20 := by linarith only [weight_le]
        _ = 3 / 2000 := by norm_num
    · have h0_dom : (0 : ℝ) ∈ phys.domain u :=
        ⟨(hChart.left_negative u hu).le, (hChart.right_positive u hu).le⟩
      have hRel0 := (hS06 u hu).toFixedHypotheses.relative_forcing 0 h0_dom
      have hCoord0 : phys.coordinate u 0 = phys.centre u := by
        change phys.centre u + phys.l u * phys.S u 0 = phys.centre u
        rw [hChart.chart_centre u hu, mul_zero, add_zero]
      rw [hCoord0, profile_zero, Real.one_rpow, mul_one] at hRel0
      have hMod := hChart.modulation_bound u hu
      have hExp_le : Real.exp (-parameters.κ * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (by change 0 ≤ 2 * gammaC; linarith only [gammaC_pos])) hu.1)
      have hM1_le : |phys.M₁ u| ≤ phys.εM :=
        ((le_add_of_nonneg_left (abs_nonneg (phys.M₀ u))).trans hMod).trans
          (mul_le_of_le_one_right hEpsM_nn hExp_le)
      have hNeck_sq : phys.m u ^ 3 / phys.l u ≤ Real.exp (4 / 5) * Cinit * ε := by
        rw [mul_assoc]
        exact hNeck_u_le u hu
      have hNeck_sq' : (phys.m u ^ 3 / phys.l u) ^ 2 ≤ (Real.exp (4 / 5) * Cinit * ε) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (pow_nonneg (hChart.mass_pos u hu).le 3) (hChart.scale_pos u hu).le)
          hNeck_sq 2
      have hCF_term : |BootstrapCoreImprovement.centerForcing phys.centre (fun v s => phys.E v s / phys.H v s) u| ≤
          B_s06 * (Real.exp (4 / 5) * Cinit * ε) ^ 2 :=
        hRel0.trans (mul_le_mul_of_nonneg_left hNeck_sq' hBs06)
      linarith only [hCF_term, hM1_le, hEpsM_le, hEps2]
    · have hMod := hChart.modulation_bound u hu
      have hExp_le : Real.exp (-parameters.κ * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (by change 0 ≤ 2 * gammaC; linarith only [gammaC_pos])) hu.1)
      calc |phys.M₀ u| + |phys.M₁ u|
          ≤ phys.εM * Real.exp (-parameters.κ * u) := hMod
        _ ≤ phys.εM * 1 := mul_le_mul_of_nonneg_left hExp_le hEpsM_nn
        _ ≤ CF * (Cinit * ε) ^ 2 := by rw [mul_one]; exact hEpsM_le
        _ ≤ ζc / 4 := hEps3
    · have ht := hClock.2.2.2.2.1 hu
      have hBd := (hBounds (τ u) ht).2.1.2.2 3 (by norm_num) x (by change x ∈ Icc (-ζc) ζc; exact abs_le.mp hx)
      have hX_eq : iteratedDeriv 3 (BootstrapCoreMaterial.coreProfile phys.centre phys.l
          (fun v s => phys.H v s / phys.m v) u) x = C.toFields.Xjet 3 (τ u, x) := rfl
      rw [hX_eq]
      exact hBd
    · have hx16 : x ∈ Icc (-1 / 16 : ℝ) (1 / 16) := by
        have hζ16 : ζc ≤ 1 / 16 := hζ_le.trans (min_le_right _ _)
        have hx' := abs_le.mp hx
        exact ⟨by linarith only [hx'.1, hζ16], by linarith only [hx'.2, hζ16]⟩
      have hF3 := hCoreForc u hu 3 (Or.inl rfl) x hx16
      have hLam_rpow : (phys.m u ^ 3 / phys.l u) ^ (1 / 2 : ℝ) ≤ (Real.exp (4 / 5) * Cinit * ε) ^ (1 / 2 : ℝ) := by
        refine Real.rpow_le_rpow (div_nonneg (pow_nonneg (hChart.mass_pos u hu).le 3) (hChart.scale_pos u hu).le)
          ?_ (by norm_num)
        rw [mul_assoc]
        exact hNeck_u_le u hu
      exact (hF3.trans (mul_le_mul_of_nonneg_left hLam_rpow hKcore)).trans hEps4
    · have hx16 : x ∈ Icc (-1 / 16 : ℝ) (1 / 16) := by
        have hζ16 : ζc ≤ 1 / 16 := hζ_le.trans (min_le_right _ _)
        have hx' := abs_le.mp hx
        exact ⟨by linarith only [hx'.1, hζ16], by linarith only [hx'.2, hζ16]⟩
      have hF4 := hCoreForc u hu 4 (Or.inr rfl) x hx16
      have hLam_rpow : (phys.m u ^ 3 / phys.l u) ^ (1 / 2 : ℝ) ≤ (Real.exp (4 / 5) * Cinit * ε) ^ (1 / 2 : ℝ) := by
        refine Real.rpow_le_rpow (div_nonneg (pow_nonneg (hChart.mass_pos u hu).le 3) (hChart.scale_pos u hu).le)
          ?_ (by norm_num)
        rw [mul_assoc]
        exact hNeck_u_le u hu
      exact (hF4.trans (mul_le_mul_of_nonneg_left hLam_rpow hKcore)).trans hEps4
    · have hx' := abs_le.mp hx
      have hζ1 : ζc ≤ 1 := hζ_le.trans ((min_le_right _ _).trans (by norm_num))
      have hx1 : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith only [hx'.1, hζ1], by linarith only [hx'.2, hζ1]⟩
      have hInit3 := hInitB.core_jets 3 (by norm_num) (by norm_num)
      have hProf0 : BootstrapCoreMaterial.coreProfile phys.centre phys.l
          (fun v s => phys.H v s / phys.m v) 0 =
          f.normalizedHeight deltaZero two_lt_deltaZero := by
        ext z
        have hτ0 : τ 0 = 0 := hClock.2.2.2.2.2.2.2.1
        change labelHeight h Z (τ 0) (center (τ 0) + curvatureLength deltaZero two_lt_deltaZero
          (labelHeight h Z) center m (τ 0) * z) / m (τ 0) = _
        rw [hτ0]
        dsimp only [m]
        rw [hm_eq 0 h0_Icc]
        exact hNorm_eq z
      rw [hProf0]
      have hCd_norm : ContDiff ℝ 4 (f.normalizedHeight deltaZero two_lt_deltaZero) := by
        rw [← hProf0]
        change ContDiff ℝ 4 (fun ζ => labelHeight h Z (τ 0) (center (τ 0) +
          curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m (τ 0) * ζ) / m (τ 0))
        exact (((hH_jets.slices ⟨τ 0, hClock.2.2.2.2.1 (⟨le_rfl, hClock.1⟩ : (0 : ℝ) ∈ Icc 0 σ)⟩).of_le
          (by norm_num : (4 : WithTop ℕ∞) ≤ 10)).comp
          (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const _
      have hBdd : BddAbove ((fun y => |iteratedDeriv 3 (f.normalizedHeight deltaZero two_lt_deltaZero) y|) '' Icc (-1) 1) :=
        (isCompact_Icc.image (Continuous.abs (hCd_norm.continuous_iteratedDeriv (m := 3) (by norm_num)))).bddAbove
      have hSup_ge : |iteratedDeriv 3 (f.normalizedHeight deltaZero two_lt_deltaZero) x| ≤
          AppF.initialCoreJetSup (f.normalizedHeight deltaZero two_lt_deltaZero) 3 :=
        le_csSup hBdd ⟨x, hx1, rfl⟩
      have hRef_le : AppF.initialCoreJetSup (profile deltaZero two_lt_deltaZero) 3 ≤
          BootstrapCoreSources.selectedReferenceJetNorm := le_max_left _ _
      have hXstar : BootstrapCoreSources.selectedReferenceJetNorm + 1 / 2 ≤ xStarTarget := by
        dsimp only [xStarTarget, BootstrapCoreSources.target]
        have hCurv := sq_nonneg BootstrapCoreSources.selectedCurvature
        have hRef_nn := BootstrapCoreSources.selectedReferenceJetNorm_nonneg
        linarith only [hCurv, hRef_nn]
      linarith only [hSup_ge, hInit3, hRef_le, hXstar]
    · have hx' := abs_le.mp hx
      have hζ1 : ζc ≤ 1 := hζ_le.trans ((min_le_right _ _).trans (by norm_num))
      have hx1 : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith only [hx'.1, hζ1], by linarith only [hx'.2, hζ1]⟩
      have hInit4 := hInitB.core_jets 4 (by norm_num) (by norm_num)
      have hProf0 : BootstrapCoreMaterial.coreProfile phys.centre phys.l
          (fun v s => phys.H v s / phys.m v) 0 =
          f.normalizedHeight deltaZero two_lt_deltaZero := by
        ext z
        have hτ0 : τ 0 = 0 := hClock.2.2.2.2.2.2.2.1
        change labelHeight h Z (τ 0) (center (τ 0) + curvatureLength deltaZero two_lt_deltaZero
          (labelHeight h Z) center m (τ 0) * z) / m (τ 0) = _
        rw [hτ0]
        dsimp only [m]
        rw [hm_eq 0 h0_Icc]
        exact hNorm_eq z
      rw [hProf0]
      have hCd_norm : ContDiff ℝ 4 (f.normalizedHeight deltaZero two_lt_deltaZero) := by
        rw [← hProf0]
        change ContDiff ℝ 4 (fun ζ => labelHeight h Z (τ 0) (center (τ 0) +
          curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m (τ 0) * ζ) / m (τ 0))
        exact (((hH_jets.slices ⟨τ 0, hClock.2.2.2.2.1 (⟨le_rfl, hClock.1⟩ : (0 : ℝ) ∈ Icc 0 σ)⟩).of_le
          (by norm_num : (4 : WithTop ℕ∞) ≤ 10)).comp
          (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const _
      have hBdd : BddAbove ((fun y => |iteratedDeriv 4 (f.normalizedHeight deltaZero two_lt_deltaZero) y|) '' Icc (-1) 1) :=
        (isCompact_Icc.image (Continuous.abs (hCd_norm.continuous_iteratedDeriv (m := 4) (by norm_num)))).bddAbove
      have hSup_ge : |iteratedDeriv 4 (f.normalizedHeight deltaZero two_lt_deltaZero) x| ≤
          AppF.initialCoreJetSup (f.normalizedHeight deltaZero two_lt_deltaZero) 4 :=
        le_csSup hBdd ⟨x, hx1, rfl⟩
      have hRef_le : AppF.initialCoreJetSup (profile deltaZero two_lt_deltaZero) 4 ≤
          BootstrapCoreSources.selectedReferenceJetNorm := le_max_right _ _
      have hXstar : BootstrapCoreSources.selectedReferenceJetNorm + 1 / 2 ≤ xStarTarget := by
        dsimp only [xStarTarget, BootstrapCoreSources.target]
        have hCurv := sq_nonneg BootstrapCoreSources.selectedCurvature
        have hRef_nn := BootstrapCoreSources.selectedReferenceJetNorm_nonneg
        linarith only [hCurv, hRef_nn]
      linarith only [hSup_ge, hInit4, hRef_le, hXstar]
  intro t ht j hj z hz
  have hu : C.toFields.σ t ∈ Icc 0 σ := hClock.2.2.2.1 ht
  have hτu : τ (C.toFields.σ t) = t := hClock.2.2.2.2.2.1 t ht
  have hImp := hCoreImp hu.1 hζ_pos (hζ_le.trans (min_le_left _ _))
    (coreEvolution_mono hu.2 hEvol) (coreBounds_mono hu.2 hCoreBds) z
    (abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2]⟩)
  have hJ : j = 3 ∨ j = 4 := by
    have hj1 := hj.1; have hj2 := hj.2; omega
  have hEqJ : C.toFields.Xjet j (t, z) = iteratedDeriv j (BootstrapCoreMaterial.coreProfile phys.centre phys.l
      (fun v s => phys.H v s / phys.m v) (C.toFields.σ t)) z := by
    change AppF.Lemma05BootstrapNeck.normalizedHeightJet (labelHeight h Z) center m
        (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m) j (t, z) = _
    dsimp only [AppF.Lemma05BootstrapNeck.normalizedHeightJet, BootstrapCoreMaterial.coreProfile]
    change iteratedDeriv j (fun ζ => labelHeight h Z t (center t + curvatureLength _ _ _ _ _ t * ζ) / m t) z =
      iteratedDeriv j (fun ζ => labelHeight h Z (τ (C.toFields.σ t))
        (center (τ (C.toFields.σ t)) + curvatureLength _ _ _ _ _ (τ (C.toFields.σ t)) * ζ) /
        m (τ (C.toFields.σ t))) z
    rw [hτu]
  rw [hEqJ]
  rcases hJ with rfl | rfl
  · exact hImp.1
  · exact hImp.2

end CoreImprovement

end DropFormation.Manuscript.S08.Prop01CoreBridge