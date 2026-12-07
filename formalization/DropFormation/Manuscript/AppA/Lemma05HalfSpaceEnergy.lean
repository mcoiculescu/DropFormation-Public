import Mathlib
import DropFormation.Definitions.ClosedPatchHolder
import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
import DropFormation.Manuscript.AppA.Lemma03LocalizedDensity
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppA.Lemma05Hestenes
import DropFormation.Manuscript.AppA.Lemma05HalfSpaceTraction
import DropFormation.Manuscript.AppA.Lemma05FlatVolumeStokes
import DropFormation.Manuscript.AppC.Lemma02Stress

/-!
# Half-Space Weak Identity, Trace Inequality, and Energy Uniqueness (`A.5`)

Reusable analytical infrastructure for `Lemma05HalfSpaceSchauder`:
1. `HolderData` combinators (`holderData_ofLe_convex`, `holderData_add`, `holderData_compCLM`,
   `holderData_of_contDiffOn_closedHalfSpace`) and quantitative dyadic-shell `eLpNorm` bounds
   (`eLpNorm_le_of_decay`).
2. Measure-preserving coordinate splitting `splitCoord` on `ℝ³` and integration by parts
   on `halfSpace`, yielding `wholeSpace_halfSpace_div_eq`, `wholeSpace_halfSpace_weak_eq`,
   and the localized `L²` boundary trace inequality `halfSpace_trace_l2_le`.
3. `H¹` strain-energy inequality `halfSpace_energy_strain_le`, uniqueness of bounded `L⁶`
   zero-strain displacements (`rigid_of_weakDerivative_strain_zero`), and weakly
   traction-free zero-stress pressures (`pressure_eq_zero_of_weak`).
-/

noncomputable section

open scoped Topology ENNReal InnerProductSpace
open MeasureTheory Filter Metric Set

namespace DropFormation.Manuscript.AppA.Lemma05HalfSpaceEnergy

open Lemma05Statement Lemma05ClosedPatchAlgebra Lemma05Hestenes Lemma05AnnularKernel
open Lemma05HalfSpaceTraction Lemma05FlatVolumeStokes
open Lemma03LocalMollify Lemma03LocalizedDensity
open DropFormation.Manuscript.AppC.Lemma02Stress

/-! ## Section 1: HolderData combinators and quantitative decay bounds -/

section HolderTools

lemma holderData_ofLe_convex {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hConv : Convex ℝ U)
    {f : E → F} {m k : ℕ} (hm : m ≤ k) {β B : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (h : HolderData U f k β B) :
    HolderData U f m β (4 * B) := by
  obtain ⟨J, hJ⟩ := h
  exact ⟨closedPatchJetsOfLe J hm, holderBudget_ofLe_convex hConv J hβ₀ hβ₁ hJ hm⟩

lemma holderData_add {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f g : E → F}
    {k : ℕ} {β Bf Bg : ℝ} (hf : HolderData U f k β Bf) (hg : HolderData U g k β Bg) :
    HolderData U (f + g) k β (Bf + Bg) := by
  obtain ⟨Jf, hJf⟩ := hf
  obtain ⟨Jg, hJg⟩ := hg
  exact ⟨closedPatchJetsAdd Jf Jg, holderBudget_closedPatchJetsAdd hJf hJg⟩

lemma holderData_compCLM {E F₁ F₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {U : Set E} (L : F₁ →L[ℝ] F₂) {f : E → F₁} {k : ℕ} {β B : ℝ}
    (hf : HolderData U f k β B) :
    HolderData U (fun x => L (f x)) k β (‖L‖ * B) := by
  obtain ⟨Jf, hJf⟩ := hf
  exact ⟨closedPatchJetsCompCLM L Jf, holderBudget_closedPatchJetsCompCLM L hJf⟩

lemma holderData_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (k : ℕ) {β : ℝ} :
    HolderData U (0 : E → F) k β 0 := by
  have h := holderBudget_closedPatchJetsConst hU (0 : F) k (β := β)
  rw [norm_zero] at h
  exact ⟨closedPatchJetsConst hU (0 : F) k, h⟩

private lemma measurableSet_halfSpace : MeasurableSet halfSpace :=
  isOpen_halfSpace.measurableSet

private lemma halfSpace_subset_closedHalfSpace : halfSpace ⊆ closedHalfSpace :=
  fun x hx => show (0 : ℝ) ≤ x.ofLp 2 from le_of_lt hx

lemma holderData_of_contDiffOn_closedHalfSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {β M_pt H_pt : ℝ} (hM : 0 ≤ M_pt) (hH : 0 ≤ H_pt)
    {f : Cartesian → F} (hf_cd : ContDiffOn ℝ m f closedHalfSpace)
    (hf_bd : ∀ j ≤ m, ∀ x ∈ closedHalfSpace, ‖iteratedFDerivWithin ℝ j f closedHalfSpace x‖ ≤ M_pt)
    (hf_hold : ∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
      ‖iteratedFDerivWithin ℝ m f closedHalfSpace x -
        iteratedFDerivWithin ℝ m f closedHalfSpace y‖ ≤ H_pt * dist x y ^ β)
    {R₁ : ℝ} :
    HolderData (halfSpace ∩ ball (0 : Cartesian) R₁) f m β (((m : ℝ) + 1) * M_pt + H_pt) := by
  let U : Set Cartesian := halfSpace ∩ ball (0 : Cartesian) R₁
  have hOpenU : IsOpen U := isOpen_halfSpace.inter isOpen_ball
  have hSubU : U ⊆ closedHalfSpace := fun x hx => halfSpace_subset_closedHalfSpace hx.1
  have hClosU : closure U ⊆ closedHalfSpace :=
    closure_minimal hSubU (isClosed_le continuous_const (coordProjCLM 2).continuous)
  let J : ClosedPatchJets U f m :=
    { isOpen := hOpenU
      contDiffOn := hf_cd.mono hSubU
      jet := fun j => iteratedFDerivWithin ℝ j f closedHalfSpace
      agree := fun j hj x hx => by
        have hxHalf : x ∈ halfSpace := hx.1
        have hNhds : closedHalfSpace ∈ 𝓝 x :=
          Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hxHalf) halfSpace_subset_closedHalfSpace
        have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ m := by exact_mod_cast hj
        have hDiffAt : ContDiffAt ℝ j f x := (hf_cd.contDiffAt hNhds).of_le hj'
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hOpenU.uniqueDiffOn hDiffAt hx,
          iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_closedHalfSpace hDiffAt (hSubU hx)]
      continuous := fun j hj =>
        (hf_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj)
          uniqueDiffOn_closedHalfSpace).mono hClosU }
  refine ⟨J, fun _ => M_pt, H_pt, ⟨fun _ _ => hM, hH, ?_, ?_⟩, ?_⟩
  · intro j hj x hx
    exact hf_bd j hj x (hClosU hx)
  · intro x hx y hy _
    exact hf_hold x (hClosU hx) y (hClosU hy)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith

lemma eLpNorm_le_of_decay {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] {p : ℝ} (hp : 1 ≤ p)
    {R α : ℝ} (hR : 0 < R) (hDim : (Module.finrank ℝ E : ℝ) < p * α) :
    ∃ C_dec : ℝ, 0 ≤ C_dec ∧ ∀ {f : E → F} {C₀ D : ℝ}, 0 ≤ C₀ → 0 ≤ D →
      AEStronglyMeasurable f volume →
      (∀ x : E, ‖x‖ ≤ R → ‖f x‖ ≤ C₀) →
      (∀ x : E, R ≤ ‖x‖ → ‖f x‖ ≤ D * ‖x‖ ^ (-α)) →
      eLpNorm f (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C_dec * (C₀ + D)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  have hα_nn : 0 ≤ α := by
    have hdp : 0 < p * α := lt_of_le_of_lt hd_nn hDim
    exact (mul_pos_iff.mp hdp).elim (fun h => h.2.le) (fun h => absurd h.1 (not_lt.mpr hp0.le))
  have hBallFin : volume (ball (0 : E) 1) < ⊤ := MeasureTheory.measure_ball_lt_top
  let v1 : ℝ := (volume (ball (0 : E) 1)).toReal
  have hv1_nn : 0 ≤ v1 := ENNReal.toReal_nonneg
  have hv1_eq : volume (ball (0 : E) 1) = ENNReal.ofReal v1 := (ENNReal.ofReal_toReal hBallFin.ne).symm
  let q : ℝ := (2 : ℝ) ^ (d - p * α)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hDim)
  let K_in : ℝ := R ^ d * v1
  let K_out : ℝ := R ^ (-α * p) * (R * 2) ^ d * v1 * (1 - q)⁻¹
  let C_dec : ℝ := (K_in + K_out) ^ (1 / p)
  have hK_in_nn : 0 ≤ K_in := by positivity
  have hK_out_nn : 0 ≤ K_out := mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hq_lt1.le))
  refine ⟨C_dec, Real.rpow_nonneg (add_nonneg hK_in_nn hK_out_nn) _, ?_⟩
  intro f C₀ D hC₀ hD _hMeas hIn hOut
  let M : ℝ := C₀ + D
  have hM_nn : 0 ≤ M := add_nonneg hC₀ hD
  have hC₀_le : C₀ ≤ M := le_add_of_nonneg_right hD
  have hD_le : D ≤ M := le_add_of_nonneg_left hC₀
  have hCov : (univ : Set E) = closedBall (0 : E) R ∪ ⋃ n : ℕ,
      closedBall (0 : E) (R * (2 : ℝ) ^ (n + 1)) \ ball (0 : E) (R * (2 : ℝ) ^ n) := by
    ext x
    simp only [mem_univ, mem_union, mem_closedBall_zero_iff, mem_iUnion, Set.mem_sdiff,
      mem_ball_zero_iff, not_lt, true_iff]
    by_cases hx : ‖x‖ ≤ R
    · exact Or.inl hx
    · right
      have hx_gt : 1 < ‖x‖ / R := (one_lt_div hR).mpr (not_le.mp hx)
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖x‖ / R) (by norm_num : (1 : ℝ) < 2)
      have hEx : ∃ m : ℕ, ‖x‖ / R < (2 : ℝ) ^ m := ⟨N, hN⟩
      let m := Nat.find hEx
      have hm_lt : ‖x‖ / R < (2 : ℝ) ^ m := Nat.find_spec hEx
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, pow_zero] at hm_lt
        linarith
      refine ⟨m - 1, ?_, ?_⟩
      · have hEq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
        rw [hEq]
        exact ((div_lt_iff₀' hR).mp hm_lt).le
      · have hm_min := Nat.find_min hEx (Nat.sub_lt hm_pos zero_lt_one)
        rw [not_lt] at hm_min
        calc R * (2 : ℝ) ^ (m - 1) ≤ R * (‖x‖ / R) := mul_le_mul_of_nonneg_left hm_min hR.le
          _ = ‖x‖ := by field_simp [hR.ne']
  have hIn_le : ∫⁻ x in closedBall (0 : E) R, ‖f x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal (K_in * M ^ p) := by
    have hLe : ∀ x ∈ closedBall (0 : E) R, ‖f x‖ₑ ^ p ≤ ENNReal.ofReal (M ^ p) := by
      intro x hx
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
        ((hIn x (mem_closedBall_zero_iff.mp hx)).trans hC₀_le) hp0.le)
    refine (setLIntegral_mono' measurableSet_closedBall hLe).trans ?_
    rw [setLIntegral_const, MeasureTheory.Measure.addHaar_closedBall volume (0 : E) (r := R) hR.le,
      ← Real.rpow_natCast R (Module.finrank ℝ E), hv1_eq,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_nn _)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [K_in, d]; ring_nf; exact le_rfl)
  have hShell_le (n : ℕ) :
      ∫⁻ x in closedBall (0 : E) (R * (2 : ℝ) ^ (n + 1)) \ ball (0 : E) (R * (2 : ℝ) ^ n),
          ‖f x‖ₑ ^ p ∂volume
        ≤ ENNReal.ofReal ((R ^ (-α * p) * (R * 2) ^ d * v1 * M ^ p) * q ^ n) := by
    let S_n := closedBall (0 : E) (R * (2 : ℝ) ^ (n + 1)) \ ball (0 : E) (R * (2 : ℝ) ^ n)
    have hS_meas : MeasurableSet S_n := measurableSet_closedBall.diff measurableSet_ball
    have hPt : ∀ x ∈ S_n, ‖f x‖ₑ ^ p ≤ ENNReal.ofReal ((M * (R * (2 : ℝ) ^ n) ^ (-α)) ^ p) := by
      intro x hx
      have hx_ge : R * (2 : ℝ) ^ n ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx.2
      have hx_geR : R ≤ ‖x‖ := by
        calc R = R * (2 : ℝ) ^ (0 : ℕ) := by ring
          _ ≤ R * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (Nat.zero_le n)) hR.le
          _ ≤ ‖x‖ := hx_ge
      have hPow_le : ‖x‖ ^ (-α) ≤ (R * (2 : ℝ) ^ n) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hx_ge (neg_nonpos.mpr hα_nn)
      have hFx_le : ‖f x‖ ≤ M * (R * (2 : ℝ) ^ n) ^ (-α) :=
        (hOut x hx_geR).trans (mul_le_mul hD_le hPow_le (Real.rpow_nonneg (by positivity) _) hM_nn)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hFx_le hp0.le)
    have hVol : volume S_n ≤ ENNReal.ofReal ((R * (2 : ℝ) ^ (n + 1)) ^ d * v1) := by
      refine (measure_mono sdiff_subset).trans ?_
      rw [MeasureTheory.Measure.addHaar_closedBall volume (0 : E) (r := R * (2 : ℝ) ^ (n + 1)) (by positivity),
        ← Real.rpow_natCast (R * (2 : ℝ) ^ (n + 1)) (Module.finrank ℝ E), hv1_eq,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    calc
      ∫⁻ x in S_n, ‖f x‖ₑ ^ p ∂volume
        ≤ ∫⁻ _ in S_n, ENNReal.ofReal ((M * (R * (2 : ℝ) ^ n) ^ (-α)) ^ p) ∂volume :=
          setLIntegral_mono' hS_meas hPt
      _ = ENNReal.ofReal ((M * (R * (2 : ℝ) ^ n) ^ (-α)) ^ p) * volume S_n := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((M * (R * (2 : ℝ) ^ n) ^ (-α)) ^ p) *
            ENNReal.ofReal ((R * (2 : ℝ) ^ (n + 1)) ^ d * v1) :=
          mul_le_mul_of_nonneg_left hVol (by positivity)
      _ = ENNReal.ofReal ((M * (R * (2 : ℝ) ^ n) ^ (-α)) ^ p * ((R * (2 : ℝ) ^ (n + 1)) ^ d * v1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((R ^ (-α * p) * (R * 2) ^ d * v1 * M ^ p) * q ^ n) := by
          congr 1
          rw [Real.mul_rpow hM_nn (Real.rpow_nonneg (by positivity) _),
            Real.mul_rpow hR.le (pow_nonneg (by norm_num) n),
            Real.mul_rpow hR.le (pow_nonneg (by norm_num) (n + 1)),
            Real.mul_rpow (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg (pow_nonneg (by norm_num) n) _),
            ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast (2 : ℝ) (n + 1),
            ← Real.rpow_mul hR.le, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          have h2_d : (2 : ℝ) ^ (↑(n + 1) * d) = 2 ^ d * (2 : ℝ) ^ ((n : ℝ) * d) := by
            push_cast [Nat.cast_add, Nat.cast_one]
            rw [add_mul, one_mul, Real.rpow_add (by norm_num)]; ring
          have h2_q : q ^ n = (2 : ℝ) ^ ((n : ℝ) * d) * (2 : ℝ) ^ (-(n : ℝ) * p * α) := by
            dsimp only [q]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (d - p * α)) n, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num)]
            congr 1; ring
          have hR2 : (R * 2) ^ d = R ^ d * 2 ^ d := Real.mul_rpow hR.le (by norm_num)
          rw [h2_d, h2_q, hR2]
          ring
  have hTsum_le :
      (∑' n : ℕ, ENNReal.ofReal ((R ^ (-α * p) * (R * 2) ^ d * v1 * M ^ p) * q ^ n)) ≤
        ENNReal.ofReal (K_out * M ^ p) := by
    let A : ℝ := R ^ (-α * p) * (R * 2) ^ d * v1 * M ^ p
    have hA_nn : 0 ≤ A := by positivity
    have hEqTerm (n : ℕ) : ENNReal.ofReal (A * q ^ n) = ENNReal.ofReal A * (ENNReal.ofReal q) ^ n := by
      rw [ENNReal.ofReal_mul hA_nn, ENNReal.ofReal_pow hq_pos.le]
    change (∑' n : ℕ, ENNReal.ofReal (A * q ^ n)) ≤ ENNReal.ofReal (K_out * M ^ p)
    simp_rw [hEqTerm]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq_pos.le,
      ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt1),
      ← ENNReal.ofReal_mul hA_nn]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [A, K_out]; ring_nf; exact le_rfl)
  have hTot_int : ∫⁻ x : E, ‖f x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal ((K_in + K_out) * M ^ p) := by
    calc
      ∫⁻ x : E, ‖f x‖ₑ ^ p ∂volume
        = ∫⁻ x in (univ : Set E), ‖f x‖ₑ ^ p ∂volume := by rw [setLIntegral_univ]
      _ ≤ (∫⁻ x in closedBall (0 : E) R, ‖f x‖ₑ ^ p ∂volume) +
            ∫⁻ x in ⋃ n : ℕ, closedBall (0 : E) (R * (2 : ℝ) ^ (n + 1)) \ ball (0 : E) (R * (2 : ℝ) ^ n),
              ‖f x‖ₑ ^ p ∂volume := by
          conv_lhs => rw [hCov]
          exact lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (K_in * M ^ p) +
            ∑' n : ℕ, ∫⁻ x in closedBall (0 : E) (R * (2 : ℝ) ^ (n + 1)) \ ball (0 : E) (R * (2 : ℝ) ^ n),
              ‖f x‖ₑ ^ p ∂volume :=
          add_le_add hIn_le (lintegral_iUnion_le _ _)
      _ ≤ ENNReal.ofReal (K_in * M ^ p) +
            ∑' n : ℕ, ENNReal.ofReal ((R ^ (-α * p) * (R * 2) ^ d * v1 * M ^ p) * q ^ n) :=
          add_le_add le_rfl (ENNReal.tsum_le_tsum hShell_le)
      _ ≤ ENNReal.ofReal (K_in * M ^ p) + ENNReal.ofReal (K_out * M ^ p) :=
          add_le_add le_rfl hTsum_le
      _ = ENNReal.ofReal ((K_in + K_out) * M ^ p) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_neTop, ENNReal.toReal_ofReal hp0.le]
  calc
    (∫⁻ x : E, ‖f x‖ₑ ^ p ∂volume) ^ (1 / p)
      ≤ (ENNReal.ofReal ((K_in + K_out) * M ^ p)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hTot_int (by positivity)
    _ = ENNReal.ofReal (((K_in + K_out) * M ^ p) ^ (1 / p)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
    _ = ENNReal.ofReal (C_dec * M) := by
          congr 1
          rw [Real.mul_rpow (add_nonneg hK_in_nn hK_out_nn) (Real.rpow_nonneg hM_nn _),
            ← Real.rpow_mul hM_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]

end HolderTools

/-! ## Section 2: Half-space splitting, integration by parts, and trace inequality -/

section HalfSpaceIBP

private def coordProjPlaneCLM (j : Fin 2) : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

/-- Measurable equivalence splitting `Cartesian` into normal coordinate `t` in slot `k`
and transverse plane coordinates `x' : Plane`. -/
def splitCoord (k : Fin 3) : ℝ × Plane ≃ᵐ Cartesian where
  toFun p := WithLp.toLp 2 (Fin.insertNth k p.1 p.2.ofLp)
  invFun x := (x k, WithLp.toLp 2 (Fin.removeNth k x.ofLp))
  left_inv := fun ⟨t, x'⟩ => Prod.ext (by simp [Fin.insertNth_apply_same])
    (by ext i; simp [Fin.removeNth])
  right_inv x := by
    ext i
    simp
  measurable_toFun := by
    refine (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp ?_
    exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm.measurable.comp
      (measurable_fst.prodMk ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable.comp measurable_snd))
  measurable_invFun := by
    refine Measurable.prodMk ?_ ?_
    · exact (coordProjCLM k).continuous.measurable
    · exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
        (measurable_pi_lambda _ fun i => (coordProjCLM (k.succAbove i)).continuous.measurable)

@[simp]
lemma splitCoord_two (t : ℝ) (x' : Plane) :
    splitCoord 2 (t, x') = toHalfSpace x' t := by
  ext i
  fin_cases i <;> rfl

lemma splitCoord_apply_same (k : Fin 3) (t : ℝ) (x' : Plane) :
    (splitCoord k (t, x')).ofLp k = t := by
  fin_cases k <;> rfl

lemma splitCoord_apply_succAbove (k : Fin 3) (j : Fin 2) (t : ℝ) (x' : Plane) :
    (splitCoord k (t, x')).ofLp (k.succAbove j) = x'.ofLp j := by
  fin_cases k <;> fin_cases j <;> rfl

lemma continuous_splitCoord (k : Fin 3) : Continuous (splitCoord k) := by
  have hEq : (splitCoord k : ℝ × Plane → Cartesian) =
      fun p => p.1 • basisVec3 k + ∑ j : Fin 2, (p.2 j) • basisVec3 (k.succAbove j) := by
    ext ⟨t, x'⟩ i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_two]
    fin_cases k <;> fin_cases i
    · change t = t * (basisVec3 0).ofLp 0 + (x'.ofLp 0 * (basisVec3 1).ofLp 0 + x'.ofLp 1 * (basisVec3 2).ofLp 0)
      simp [basisVec3]
    · change x'.ofLp 0 = t * (basisVec3 0).ofLp 1 + (x'.ofLp 0 * (basisVec3 1).ofLp 1 + x'.ofLp 1 * (basisVec3 2).ofLp 1)
      simp [basisVec3]
    · change x'.ofLp 1 = t * (basisVec3 0).ofLp 2 + (x'.ofLp 0 * (basisVec3 1).ofLp 2 + x'.ofLp 1 * (basisVec3 2).ofLp 2)
      simp [basisVec3]
    · change x'.ofLp 0 = t * (basisVec3 1).ofLp 0 + (x'.ofLp 0 * (basisVec3 0).ofLp 0 + x'.ofLp 1 * (basisVec3 2).ofLp 0)
      simp [basisVec3]
    · change t = t * (basisVec3 1).ofLp 1 + (x'.ofLp 0 * (basisVec3 0).ofLp 1 + x'.ofLp 1 * (basisVec3 2).ofLp 1)
      simp [basisVec3]
    · change x'.ofLp 1 = t * (basisVec3 1).ofLp 2 + (x'.ofLp 0 * (basisVec3 0).ofLp 2 + x'.ofLp 1 * (basisVec3 2).ofLp 2)
      simp [basisVec3]
    · change x'.ofLp 0 = t * (basisVec3 2).ofLp 0 + (x'.ofLp 0 * (basisVec3 0).ofLp 0 + x'.ofLp 1 * (basisVec3 1).ofLp 0)
      simp [basisVec3]
    · change x'.ofLp 1 = t * (basisVec3 2).ofLp 1 + (x'.ofLp 0 * (basisVec3 0).ofLp 1 + x'.ofLp 1 * (basisVec3 1).ofLp 1)
      simp [basisVec3]
    · change t = t * (basisVec3 2).ofLp 2 + (x'.ofLp 0 * (basisVec3 0).ofLp 2 + x'.ofLp 1 * (basisVec3 1).ofLp 2)
      simp [basisVec3]
  rw [hEq]
  refine (continuous_fst.smul continuous_const).add ?_
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  exact ((coordProjPlaneCLM j).continuous.comp continuous_snd).smul continuous_const

lemma measurePreserving_splitCoord (k : Fin 3) :
    MeasurePreserving (splitCoord k) volume volume := by
  let e1 : ℝ × Plane ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let e2 : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm
  let e3 : (Fin 3 → ℝ) ≃ᵐ Cartesian := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have h1 : MeasurePreserving e1 volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2)).symm
  have h2 : MeasurePreserving e2 volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm
  have h3 : MeasurePreserving e3 volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hComp : (splitCoord k : ℝ × Plane → Cartesian) = fun p => e3 (e2 (e1 p)) := by
    ext ⟨t, x'⟩ i; rfl
  rw [hComp]
  exact h3.comp (h2.comp h1)

lemma splitCoord_apply_add_smul (k : Fin 3) (t s : ℝ) (x' : Plane) :
    splitCoord k (t + s, x') = splitCoord k (t, x') + s • basisVec3 k := by
  ext i
  fin_cases k <;> fin_cases i
  · change t + s = t + s * (basisVec3 0).ofLp 0; simp [basisVec3]
  · change x'.ofLp 0 = x'.ofLp 0 + s * (basisVec3 0).ofLp 1; simp [basisVec3]
  · change x'.ofLp 1 = x'.ofLp 1 + s * (basisVec3 0).ofLp 2; simp [basisVec3]
  · change x'.ofLp 0 = x'.ofLp 0 + s * (basisVec3 1).ofLp 0; simp [basisVec3]
  · change t + s = t + s * (basisVec3 1).ofLp 1; simp [basisVec3]
  · change x'.ofLp 1 = x'.ofLp 1 + s * (basisVec3 1).ofLp 2; simp [basisVec3]
  · change x'.ofLp 0 = x'.ofLp 0 + s * (basisVec3 2).ofLp 0; simp [basisVec3]
  · change x'.ofLp 1 = x'.ofLp 1 + s * (basisVec3 2).ofLp 1; simp [basisVec3]
  · change t + s = t + s * (basisVec3 2).ofLp 2; simp [basisVec3]

lemma hasDerivAt_splitCoord (k : Fin 3) {f : Cartesian → ℝ} {t : ℝ} {x' : Plane}
    (hf : DifferentiableAt ℝ f (splitCoord k (t, x'))) :
    HasDerivAt (fun τ : ℝ => f (splitCoord k (τ, x')))
      (lineDeriv ℝ f (splitCoord k (t, x')) (basisVec3 k)) t := by
  have hLine : HasDerivAt (fun τ : ℝ => splitCoord k (t, x') + (τ - t) • basisVec3 k)
      (basisVec3 k) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).sub_const t).smul_const (basisVec3 k)).const_add _
  have hAt : splitCoord k (t, x') + (t - t) • basisVec3 k = splitCoord k (t, x') := by simp
  have hComp := (hAt ▸ hf.hasFDerivAt).comp_hasDerivAt t hLine
  rw [hAt, ← hf.lineDeriv_eq_fderiv] at hComp
  have hEq : (fun τ : ℝ => f (splitCoord k (τ, x'))) =
      f ∘ fun τ : ℝ => splitCoord k (t, x') + (τ - t) • basisVec3 k := by
    ext τ
    dsimp only [Function.comp_apply]
    rw [← splitCoord_apply_add_smul k t (τ - t) x', add_sub_cancel]
  exact hEq ▸ hComp

lemma compactSupport_vanish_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F}
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ (tsupport φ ⊆ ball (0 : E) R) ∧
      (∀ x : E, R ≤ ‖x‖ → φ x = 0) ∧
      (∀ x : E, R ≤ ‖x‖ → fderiv ℝ φ x = 0) := by
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.isBounded.subset_ball (0 : E)
  let R := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hSub : tsupport φ ⊆ ball (0 : E) R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  have hZero : ∀ x : E, R ≤ ‖x‖ → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hMem => (not_lt.mpr hx) (mem_ball_zero_iff.mp (hSub hMem))
  refine ⟨R, hR_pos, hSub, hZero, fun x hx => ?_⟩
  by_cases hgt : R < ‖x‖
  · have h0 : φ =ᶠ[𝓝 x] (0 : E → F) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
      exact hZero y hy.le
    exact h0.fderiv_eq.trans (hasFDerivAt_const _ x).fderiv
  · have hLim : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • x) atTop (𝓝 x) := by
      have h1 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using h1.smul_const x
    have hEv : ∀ᶠ n : ℕ in atTop, R < ‖(1 + 1 / ((n : ℝ) + 1)) • x‖ := by
      refine Eventually.of_forall fun n => ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hxPos : 0 < ‖x‖ := hR_pos.trans_le hx
      have h1lt : 1 < 1 + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      calc R ≤ ‖x‖ := hx
        _ = 1 * ‖x‖ := (one_mul _).symm
        _ < (1 + 1 / ((n : ℝ) + 1)) * ‖x‖ := mul_lt_mul_of_pos_right h1lt hxPos
    have hFd : ∀ᶠ n : ℕ in atTop, fderiv ℝ φ ((1 + 1 / ((n : ℝ) + 1)) • x) = 0 := by
      filter_upwards [hEv] with n hn
      have h0 : φ =ᶠ[𝓝 ((1 + 1 / ((n : ℝ) + 1)) • x)] (0 : E → F) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hn] with y hy
        exact hZero y hy.le
      exact h0.fderiv_eq.trans (hasFDerivAt_const _ _).fderiv
    exact tendsto_nhds_unique ((hφ_cd.continuous_fderiv (by norm_num)).tendsto x |>.comp hLim)
      (tendsto_const_nhds.congr' (by filter_upwards [hFd] with n hn; exact hn.symm))

private lemma norm_le_norm_splitCoord (k : Fin 3) (t : ℝ) (x' : Plane) :
    |t| ≤ ‖splitCoord k (t, x')‖ := by
  have h := PiLp.norm_apply_le (splitCoord k (t, x')) k
  simpa [splitCoord_apply_same, Real.norm_eq_abs] using h

lemma integrable_mul_lineDeriv_halfSpace {S φ : Cartesian → ℝ} (k : Fin 3)
    (hS : ContDiff ℝ 1 S) (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun x => S x * lineDeriv ℝ φ x (basisVec3 k)) (volume.restrict halfSpace) ∧
      Integrable (fun x => lineDeriv ℝ S x (basisVec3 k) * φ x) (volume.restrict halfSpace) := by
  obtain ⟨R, hR_pos, _, hZeroOut, hZeroFdOut⟩ := compactSupport_vanish_ball hφ hφ_supp
  let F1 : Cartesian → ℝ := fun x => S x * lineDeriv ℝ φ x (basisVec3 k)
  let F2 : Cartesian → ℝ := fun x => lineDeriv ℝ S x (basisVec3 k) * φ x
  have hF1_cont : Continuous F1 :=
    hS.continuous.mul (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).continuous.comp
      (hφ.continuous_fderiv (by norm_num))).congr fun x =>
        (hφ.differentiable (by norm_num) x).lineDeriv_eq_fderiv.symm)
  have hF2_cont : Continuous F2 :=
    (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).continuous.comp
      (hS.continuous_fderiv (by norm_num))).congr fun x =>
        (hS.differentiable (by norm_num) x).lineDeriv_eq_fderiv.symm).mul hφ.continuous
  have hF1_cs : HasCompactSupport F1 := by
    refine (isCompact_closedBall (0 : Cartesian) R).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    apply hx
    have hxLe : R ≤ ‖x‖ := (not_le.mp hlt).le
    simp [F1, (hφ.differentiable (by norm_num) x).lineDeriv_eq_fderiv, hZeroFdOut x hxLe]
  have hF2_cs : HasCompactSupport F2 := by
    refine (isCompact_closedBall (0 : Cartesian) R).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    apply hx
    simp [F2, hZeroOut x (not_le.mp hlt).le]
  exact ⟨(hF1_cont.integrable_of_hasCompactSupport hF1_cs).restrict,
    (hF2_cont.integrable_of_hasCompactSupport hF2_cs).restrict⟩

lemma halfSpace_ibp_tangential (k : Fin 2) {S φ : Cartesian → ℝ}
    (hS : ContDiff ℝ 1 S) (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x in halfSpace, S x * lineDeriv ℝ φ x (basisVec3 k.castSucc) =
      - ∫ x in halfSpace, lineDeriv ℝ S x (basisVec3 k.castSucc) * φ x := by
  obtain ⟨R, hR_pos, _, hZeroOut, hZeroFdOut⟩ := compactSupport_vanish_ball hφ hφ_supp
  obtain ⟨hInt1, hInt2⟩ := integrable_mul_lineDeriv_halfSpace k.castSucc hS hφ hφ_supp
  let e := splitCoord k.castSucc
  let F : Cartesian → ℝ := fun x =>
    S x * lineDeriv ℝ φ x (basisVec3 k.castSucc) +
      lineDeriv ℝ S x (basisVec3 k.castSucc) * φ x
  have hF_int : Integrable F (volume.restrict halfSpace) := hInt1.add hInt2
  have hSum0 : ∫ x in halfSpace, F x = 0 := by
    have hPre : e ⁻¹' halfSpace = {p : ℝ × Plane | 0 < p.2 1} := by
      ext ⟨t, x'⟩
      fin_cases k <;> rfl
    have hIndInt : Integrable (fun p : ℝ × Plane => halfSpace.indicator F (e p)) volume := by
      have h1 := ((measurePreserving_splitCoord k.castSucc).integrable_comp_emb e.measurableEmbedding).mpr
        ((integrable_indicator_iff measurableSet_halfSpace).mpr hF_int)
      exact h1
    rw [← integral_indicator measurableSet_halfSpace,
      ← (measurePreserving_splitCoord k.castSucc).integral_comp e.measurableEmbedding _,
      Measure.volume_eq_prod, integral_prod_symm _ hIndInt]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x' => ?_)
    by_cases hx' : 0 < x' 1
    · have hMem : ∀ t : ℝ, e (t, x') ∈ halfSpace := fun t => by
        have : (t, x') ∈ e ⁻¹' halfSpace := hPre.symm ▸ hx'
        exact this
      simp_rw [Set.indicator_of_mem (hMem _)]
      have hEqI : (∫ t : ℝ, F (e (t, x'))) = ∫ t in (-R)..R, F (e (t, x')) := by
        have hSubIoc : Function.support (fun t => F (e (t, x'))) ⊆ Ioc (-R) R := by
          intro t ht
          by_contra htNot
          have htAbs : R ≤ |t| := by
            rw [mem_Ioc, not_and_or, not_lt, not_le] at htNot
            rcases htNot with h1 | h2
            · exact (by linarith : R ≤ -t).trans (neg_le_abs t)
            · exact h2.le.trans (le_abs_self t)
          have hOut : R ≤ ‖e (t, x')‖ := htAbs.trans (norm_le_norm_splitCoord k.castSucc t x')
          apply ht
          simp [F, hZeroOut _ hOut, (hφ.differentiable (by norm_num) _).lineDeriv_eq_fderiv,
            hZeroFdOut _ hOut]
        have hIntIoc : ∫ t in Ioc (-R) R, F (e (t, x')) = ∫ t : ℝ, F (e (t, x')) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
            Function.notMem_support.mp (fun h => ht (hSubIoc h))
        rw [← hIntIoc, ← intervalIntegral.integral_of_le (by linarith [hR_pos])]
      have hDeriv : ∀ t ∈ uIcc (-R) R, HasDerivAt (fun τ : ℝ => S (e (τ, x')) * φ (e (τ, x')))
          (F (e (t, x'))) t := by
        intro t _
        have h1 := hasDerivAt_splitCoord k.castSucc (hS.differentiable (by norm_num) (e (t, x')))
        have h2 := hasDerivAt_splitCoord k.castSucc (hφ.differentiable (by norm_num) (e (t, x')))
        exact (h1.mul h2).congr_deriv (by dsimp only [F]; ring)
      have hContF : Continuous (fun t => F (e (t, x'))) := by
        have hF_cont : Continuous F :=
          (hS.continuous.mul (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k.castSucc)).continuous.comp
            (hφ.continuous_fderiv (by norm_num))).congr fun x =>
              (hφ.differentiable (by norm_num) x).lineDeriv_eq_fderiv.symm)).add
            ((((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k.castSucc)).continuous.comp
              (hS.continuous_fderiv (by norm_num))).congr fun x =>
                (hS.differentiable (by norm_num) x).lineDeriv_eq_fderiv.symm).mul hφ.continuous)
        exact hF_cont.comp ((continuous_splitCoord k.castSucc).comp (continuous_id.prodMk continuous_const))
      dsimp only [Pi.zero_apply]
      rw [hEqI, intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hContF.intervalIntegrable (-R) R),
        hZeroOut _ ((le_abs_self R).trans (norm_le_norm_splitCoord k.castSucc R x')),
        hZeroOut _ ((le_abs_self R).trans (by simpa [abs_neg] using norm_le_norm_splitCoord k.castSucc (-R) x')),
        mul_zero, mul_zero, sub_self]
    · have hNotMem : ∀ t : ℝ, e (t, x') ∉ halfSpace := by
        intro t h
        have hmem : (t, x') ∈ e ⁻¹' halfSpace := h
        rw [hPre] at hmem
        exact hx' hmem
      simp [Set.indicator_of_notMem (hNotMem _)]
  rw [integral_add hInt1 hInt2] at hSum0
  linarith

lemma halfSpace_ibp_normal {S φ : Cartesian → ℝ}
    (hS : ContDiff ℝ 1 S) (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x in halfSpace, S x * lineDeriv ℝ φ x (basisVec3 2) =
      - (∫ x in halfSpace, lineDeriv ℝ S x (basisVec3 2) * φ x) -
        ∫ x' : Plane, S (toHalfSpace x' 0) * φ (toHalfSpace x' 0) := by
  obtain ⟨R, hR_pos, _, hZeroOut, hZeroFdOut⟩ := compactSupport_vanish_ball hφ hφ_supp
  obtain ⟨hInt1, hInt2⟩ := integrable_mul_lineDeriv_halfSpace 2 hS hφ hφ_supp
  let e := splitCoord 2
  let F : Cartesian → ℝ := fun x =>
    S x * lineDeriv ℝ φ x (basisVec3 2) + lineDeriv ℝ S x (basisVec3 2) * φ x
  have hF_int : Integrable F (volume.restrict halfSpace) := hInt1.add hInt2
  have hPre : e ⁻¹' halfSpace = Ioi (0 : ℝ) ×ˢ univ := by
    ext ⟨t, x'⟩
    simp [e, halfSpace, toHalfSpace]
  have hIndInt : Integrable (fun p : ℝ × Plane => halfSpace.indicator F (e p)) volume :=
    ((measurePreserving_splitCoord 2).integrable_comp_emb e.measurableEmbedding).mpr
      ((integrable_indicator_iff measurableSet_halfSpace).mpr hF_int)
  have hBdry_int : Integrable (fun x' : Plane => S (toHalfSpace x' 0) * φ (toHalfSpace x' 0)) volume := by
    have hC0 : Continuous (fun x' : Plane => toHalfSpace x' 0) := by
      have hEq : (fun x' : Plane => toHalfSpace x' 0) = fun x' => splitCoord 2 (0, x') := by
        ext x' i; fin_cases i <;> rfl
      rw [hEq]
      exact (continuous_splitCoord 2).comp (continuous_const.prodMk continuous_id)
    have hContB : Continuous (fun x' : Plane => S (toHalfSpace x' 0) * φ (toHalfSpace x' 0)) :=
      (hS.continuous.comp hC0).mul (hφ.continuous.comp hC0)
    have hCS : HasCompactSupport (fun x' : Plane => S (toHalfSpace x' 0) * φ (toHalfSpace x' 0)) := by
      refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset (isClosed_tsupport _) ?_
      refine closure_minimal (fun x' hx' => ?_) isClosed_closedBall
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      apply hx'
      have hNorm : R ≤ ‖toHalfSpace x' 0‖ := by
        have h1 : ‖x'‖ ≤ ‖toHalfSpace x' 0‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
          exact Real.sqrt_le_sqrt (by simp [toHalfSpace])
        exact (not_le.mp hlt).le.trans h1
      simp [hZeroOut _ hNorm]
    exact hContB.integrable_of_hasCompactSupport hCS
  have hSum_eq : ∫ x in halfSpace, F x = - ∫ x' : Plane, S (toHalfSpace x' 0) * φ (toHalfSpace x' 0) := by
    rw [← integral_indicator measurableSet_halfSpace,
      ← (measurePreserving_splitCoord 2).integral_comp e.measurableEmbedding _,
      Measure.volume_eq_prod, integral_prod_symm _ hIndInt, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    have hSplitInd : ∀ t : ℝ, halfSpace.indicator F (e (t, x')) = (Ioi (0 : ℝ)).indicator (fun t => F (e (t, x'))) t := by
      intro t
      by_cases ht : 0 < t
      · have hm : e (t, x') ∈ halfSpace := by
          change 0 < (e (t, x')).ofLp 2
          rwa [splitCoord_apply_same]
        simp [Set.indicator_of_mem hm, Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
      · have hnm : e (t, x') ∉ halfSpace := by
          change ¬ 0 < (e (t, x')).ofLp 2
          rwa [splitCoord_apply_same]
        simp [Set.indicator_of_notMem hnm, Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
    simp_rw [hSplitInd]
    rw [integral_indicator measurableSet_Ioi]
    have hSubIoc : Function.support (fun t => F (e (t, x'))) ∩ Ioi 0 ⊆ Ioc 0 R := by
      intro t ⟨ht, ht0⟩
      refine ⟨ht0, ?_⟩
      by_contra hgt
      have hOut : R ≤ ‖e (t, x')‖ :=
        ((not_le.mp hgt).le.trans (le_abs_self t)).trans (norm_le_norm_splitCoord 2 t x')
      apply ht
      simp [F, hZeroOut _ hOut, (hφ.differentiable (by norm_num) _).lineDeriv_eq_fderiv,
        hZeroFdOut _ hOut]
    have hEqI : (∫ t in Ioi (0 : ℝ), F (e (t, x'))) = ∫ t in (0 : ℝ)..R, F (e (t, x')) := by
      have hSplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hR_pos.le).symm
      have hDisj : Disjoint (Ioc (0 : ℝ) R) (Ioi R) := Ioc_disjoint_Ioi_same
      have hZeroIoi : ∫ t in Ioi R, F (e (t, x')) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        have hOut : R ≤ ‖e (t, x')‖ :=
          ((mem_Ioi.mp ht).le.trans (le_abs_self t)).trans (norm_le_norm_splitCoord 2 t x')
        simp [F, hZeroOut _ hOut, (hφ.differentiable (by norm_num) _).lineDeriv_eq_fderiv,
          hZeroFdOut _ hOut]
      have hContF : Continuous (fun t => F (e (t, x'))) := by
        have hF_cont : Continuous F :=
          (hS.continuous.mul (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 2)).continuous.comp
            (hφ.continuous_fderiv (by norm_num))).congr fun x =>
              (hφ.differentiable (by norm_num) x).lineDeriv_eq_fderiv.symm)).add
            ((((ContinuousLinearMap.apply ℝ ℝ (basisVec3 2)).continuous.comp
              (hS.continuous_fderiv (by norm_num))).congr fun x =>
                (hS.differentiable (by norm_num) x).lineDeriv_eq_fderiv.symm).mul hφ.continuous)
        exact hF_cont.comp ((continuous_splitCoord 2).comp (continuous_id.prodMk continuous_const))
      have hInt_ioc : IntegrableOn (fun t => F (e (t, x'))) (Ioc (0 : ℝ) R) volume :=
        hContF.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hInt_ioi : IntegrableOn (fun t => F (e (t, x'))) (Ioi R) volume := by
        refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have hOut : R ≤ ‖e (t, x')‖ :=
          ((mem_Ioi.mp ht).le.trans (le_abs_self t)).trans (norm_le_norm_splitCoord 2 t x')
        simp [F, hZeroOut _ hOut, (hφ.differentiable (by norm_num) _).lineDeriv_eq_fderiv,
          hZeroFdOut _ hOut]
      rw [hSplit, setIntegral_union hDisj measurableSet_Ioi hInt_ioc hInt_ioi, hZeroIoi, add_zero,
        ← intervalIntegral.integral_of_le hR_pos.le]
    have hContF : Continuous (fun t => F (e (t, x'))) := by
      have hF_cont : Continuous F :=
        (hS.continuous.mul (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 2)).continuous.comp
          (hφ.continuous_fderiv (by norm_num))).congr fun x =>
            (hφ.differentiable (by norm_num) x).lineDeriv_eq_fderiv.symm)).add
          ((((ContinuousLinearMap.apply ℝ ℝ (basisVec3 2)).continuous.comp
            (hS.continuous_fderiv (by norm_num))).congr fun x =>
              (hS.differentiable (by norm_num) x).lineDeriv_eq_fderiv.symm).mul hφ.continuous)
      exact hF_cont.comp ((continuous_splitCoord 2).comp (continuous_id.prodMk continuous_const))
    have hDeriv : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt (fun τ : ℝ => S (e (τ, x')) * φ (e (τ, x')))
        (F (e (t, x'))) t := by
      intro t _
      have h1 := hasDerivAt_splitCoord 2 (hS.differentiable (by norm_num) (e (t, x')))
      have h2 := hasDerivAt_splitCoord 2 (hφ.differentiable (by norm_num) (e (t, x')))
      exact (h1.mul h2).congr_deriv (by dsimp only [F]; ring)
    rw [hEqI, intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hContF.intervalIntegrable 0 R),
      hZeroOut _ ((le_abs_self R).trans (norm_le_norm_splitCoord 2 R x')),
      mul_zero, zero_sub]
    simp [e]
  rw [integral_add hInt1 hInt2] at hSum_eq
  linarith

end HalfSpaceIBP

/-! ## Section 3: Whole-space weak identity and energy bounds -/

section WholeSpaceHalfSpace

private noncomputable def adjointCLM : Tensor →L[ℝ] Tensor :=
  (ContinuousLinearMap.adjoint : Tensor ≃ₗᵢ[ℝ] Tensor).toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def strainCLM : Tensor →L[ℝ] Tensor :=
  LinearMap.mkContinuous
    { toFun := strain
      map_add' := fun A B => by
        ext v i
        simp only [strain, smul_apply, add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [map_add ContinuousLinearMap.adjoint A B]
        simp only [add_apply, PiLp.add_apply]
        ring
      map_smul' := fun c A => by
        ext v i
        simp only [strain, smul_apply, add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [map_smul ContinuousLinearMap.adjoint c A]
        simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]
        ring }
    1 fun A => by
      change ‖strain A‖ ≤ 1 * ‖A‖
      rw [one_mul, strain, norm_smul, Real.norm_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * ‖A + ContinuousLinearMap.adjoint A‖
          ≤ (1 / 2 : ℝ) * (‖A‖ + ‖ContinuousLinearMap.adjoint A‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ = ‖A‖ := by rw [(ContinuousLinearMap.adjoint : Tensor ≃ₗᵢ[ℝ] Tensor).norm_map A]; ring

private lemma memLp_fun_add {F : Type*} [NormedAddCommGroup F] {μ : Measure Cartesian}
    {f g : Cartesian → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun x => f x + g x) 2 μ :=
  (hf.add hg).ae_eq (Eventually.of_forall fun _ => rfl)

private lemma norm_integral_sub_le_l2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set Cartesian} (hS_lt : volume S < ⊤) {f g : Cartesian → F}
    (hf : MemLp f 2 (volume.restrict S)) (hg : MemLp g 2 (volume.restrict S)) :
    ‖(∫ y in S, f y) - ∫ y in S, g y‖ ≤
      (volume.real S) ^ (1 / 2 : ℝ) * (eLpNorm (fun y => f y - g y) 2 (volume.restrict S)).toReal := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS_lt⟩
  rw [← integral_sub (hf.integrable one_le_two) (hg.integrable one_le_two)]
  have hNorm := norm_integral_le_integral_norm (fun y => f y - g y) (μ := volume.restrict S)
  have hConj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hL := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hConj
    ((hf.sub hg).aestronglyMeasurable.enorm)
    (aemeasurable_const : AEMeasurable (fun _ : Cartesian => (1 : ℝ≥0∞)) (volume.restrict S))
  have hInt_norm : ∫ y in S, ‖f y - g y‖ = (∫⁻ y in S, ‖f y - g y‖ₑ).toReal := by
    rw [show (fun y => ‖f y - g y‖) = fun y => ‖(f - g) y‖ from rfl,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
        ((hf.sub hg).norm.integrable one_le_two).aestronglyMeasurable]
    simp only [ofReal_norm]; rfl
  have hR1 : (∫⁻ _ in S, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = (volume S) ^ (1 / 2 : ℝ) := by simp
  have hL' : (∫⁻ y in S, ‖f y - g y‖ₑ) ≤
      (∫⁻ y in S, ‖f y - g y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (volume S) ^ (1 / 2 : ℝ) := by
    simpa [hR1] using hL
  have hE1 : (∫⁻ y in S, ‖f y - g y‖ₑ) ≤
      eLpNorm (fun y => f y - g y) 2 (volume.restrict S) * (volume S) ^ (1 / 2 : ℝ) := by
    rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat]
  have hTR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (hf.sub hg).eLpNorm_lt_top.ne
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hS_lt.ne).ne) hE1
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm] at hTR
  exact hNorm.trans (hInt_norm ▸ hTR)

private lemma norm_smulRight_le (c : Cartesian →L[ℝ] ℝ) (g : Cartesian) :
    ‖c.smulRight g‖ ≤ ‖c‖ * ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm (‖c‖) (‖g‖) (‖v‖)]
  exact mul_le_mul_of_nonneg_right (c.le_opNorm v) (norm_nonneg _)

private lemma tendsto_mollify_shift_L2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : Cartesian → F} (hf : MemLp f 2 volume) :
    Tendsto (fun n : ℕ =>
      eLpNorm (fun x => mollify volume (bumpKernel (E := Cartesian) (1 / ((n : ℝ) + 4)) (by positivity)) f x - f x) 2 volume)
      atTop (𝓝 0) := by
  have hT := (tendsto_mollify_bump_L2 hf).comp (tendsto_add_atTop_nat 3)
  refine hT.congr fun n => ?_
  have hK : bumpKernel (E := Cartesian) (1 / (((n + 3 : ℕ) : ℝ) + 1)) (by positivity) =
      bumpKernel (E := Cartesian) (1 / ((n : ℝ) + 4)) (by positivity) := by
    congr 1; push_cast; ring
  simp only [Function.comp_apply]
  rw [hK]

private lemma convex_halfSpace_gt (c : ℝ) :
    Convex ℝ {y : Cartesian | c < y.ofLp 2} := by
  intro x hx y hy a b ha hb hab
  change c < (a • x + b • y).ofLp 2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hx' : c < x.ofLp 2 := hx
  have hy' : c < y.ofLp 2 := hy
  calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    _ < a * x.ofLp 2 + b * y.ofLp 2 := by
      by_cases ha0 : a = 0
      · subst ha0; simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul, one_mul]; exact hy'
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith only [mul_lt_mul_of_pos_left hx' ha_pos, mul_le_mul_of_nonneg_left hy'.le hb]

private lemma lineDeriv_add_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Cartesian → F} {x v : Cartesian}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lineDeriv ℝ (fun y => f y + g y) x v = lineDeriv ℝ f x v + lineDeriv ℝ g x v := by
  have hD : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [hD.differentiableAt.lineDeriv_eq_fderiv, hD.fderiv, add_apply,
    hf.lineDeriv_eq_fderiv, hg.lineDeriv_eq_fderiv]

private lemma lineDeriv_const_mul_apply {f : Cartesian → ℝ} {c : ℝ} {x v : Cartesian}
    (hf : DifferentiableAt ℝ f x) :
    lineDeriv ℝ (fun y => c * f y) x v = c * lineDeriv ℝ f x v := by
  have hD : HasFDerivAt (fun y => c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  rw [hD.differentiableAt.lineDeriv_eq_fderiv, hD.fderiv, smul_apply, smul_eq_mul,
    hf.lineDeriv_eq_fderiv]

private lemma lineDeriv_coordProj {g : Cartesian → Cartesian} {x u : Cartesian}
    (hg : DifferentiableAt ℝ g x) (l : Fin 3) :
    lineDeriv ℝ (fun y => (g y).ofLp l) x u = ((fderiv ℝ g x) u).ofLp l := by
  have hC : HasFDerivAt (fun y => (g y).ofLp l) ((coordProjCLM l).comp (fderiv ℝ g x)) x :=
    (coordProjCLM l).hasFDerivAt.comp x hg.hasFDerivAt
  rw [hC.differentiableAt.lineDeriv_eq_fderiv, hC.fderiv]
  rfl

private lemma adjoint_apply_basisVec3 (A : Tensor) (l k : Fin 3) :
    ((ContinuousLinearMap.adjoint A) (basisVec3 k)).ofLp l = (A (basisVec3 l)).ofLp k := by
  have h1 : ((ContinuousLinearMap.adjoint A) (basisVec3 k)).ofLp l =
      ⟪(ContinuousLinearMap.adjoint A) (basisVec3 k), basisVec3 l⟫_ℝ := by
    simp [PiLp.inner_apply, basisVec3]
  have h2 : (A (basisVec3 l)).ofLp k = ⟪basisVec3 k, A (basisVec3 l)⟫_ℝ := by
    simp [PiLp.inner_apply, basisVec3]
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_left]

private lemma lineDeriv_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Cartesian → F} (hg : Differentiable ℝ g) (x v : Cartesian) :
    lineDeriv ℝ g x v = (fderiv ℝ g x) v :=
  (hg x).lineDeriv_eq_fderiv

private lemma lineDeriv_lineDeriv_symm {g : Cartesian → ℝ} (hg : ContDiff ℝ 2 g)
    (x v w : Cartesian) :
    lineDeriv ℝ (fun y => lineDeriv ℝ g y v) x w =
      lineDeriv ℝ (fun y => lineDeriv ℝ g y w) x v := by
  have hDiff : ∀ u : Cartesian, HasFDerivAt (fun y => lineDeriv ℝ g y u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ g) x)) x := by
    intro u
    have hEq : (fun y => lineDeriv ℝ g y u) =
        fun y => (ContinuousLinearMap.apply ℝ ℝ u) (fderiv ℝ g y) := by
      ext y; exact (hg.differentiable (by norm_num) y).lineDeriv_eq_fderiv
    rw [hEq]
    have hFdDiff : DifferentiableAt ℝ (fderiv ℝ g) x :=
      ((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
        (by norm_num : (1 : WithTop ℕ∞) ≠ 0)) x
    exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hFdDiff.hasFDerivAt
  rw [(hDiff v).differentiableAt.lineDeriv_eq_fderiv, (hDiff v).fderiv,
    (hDiff w).differentiableAt.lineDeriv_eq_fderiv, (hDiff w).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq w v

lemma wholeSpace_energy_memLp {η : ℝ} (hη : 0 < η) {R₀ B_f B_Φ B_d : ℝ}
    (hR₀ : 0 < R₀) (hf_nn : 0 ≤ B_f) (hΦ_nn : 0 ≤ B_Φ) (hd_nn : 0 ≤ B_d)
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ (⊤ : ℕ∞) d)
    (hf_sub : tsupport f ⊆ ball 0 R₀) (hΦ_sub : tsupport Φ ⊆ ball 0 R₀)
    (hd_sub : tsupport d ⊆ ball 0 R₀)
    (hf_bd : ∀ y, ‖f y‖ ≤ B_f) (hΦ_bd : ∀ y, ‖Φ y‖ ≤ B_Φ) (hd_bd : ∀ y, ‖d y‖ ≤ B_d) :
    let v := wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
    let π := wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
    MemLp v 6 volume ∧ MemLp (fderiv ℝ v) 2 volume ∧ MemLp π 2 volume := by
  intro v π
  let R := max 1 (2 * R₀)
  have hR_pos : 0 < R := by positivity
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := wholeSpaceVelocity_contDiff hη hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
  have hπ_cd : ContDiff ℝ (⊤ : ℕ∞) π := wholeSpacePressure_contDiff hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
  obtain ⟨Cv, hCv⟩ := (isCompact_closedBall (0 : Cartesian) R).exists_bound_of_continuousOn
    hv_cd.continuous.continuousOn
  obtain ⟨CG, hCG⟩ := (isCompact_closedBall (0 : Cartesian) R).exists_bound_of_continuousOn
    (hv_cd.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨Cπ, hCπ⟩ := (isCompact_closedBall (0 : Cartesian) R).exists_bound_of_continuousOn
    hπ_cd.continuous.continuousOn
  obtain ⟨C_far, hCfar_nn, hFar⟩ := wholeSpace_far_decay hη
  let D : ℝ := C_far * volume.real (ball (0 : Cartesian) R₀) * (B_f + B_Φ + B_d)
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg hCfar_nn ENNReal.toReal_nonneg) (by positivity)
  have hFar' : ∀ x : Cartesian, R ≤ ‖x‖ →
      ‖v x‖ ≤ D * ‖x‖ ^ (-1 : ℝ) ∧ ‖fderiv ℝ v x‖ ≤ D * ‖x‖ ^ (-2 : ℝ) ∧
        ‖π x‖ ≤ D * ‖x‖ ^ (-2 : ℝ) := fun x hx =>
    hFar hR₀ hf_nn hΦ_nn hd_nn f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
      hf_sub hΦ_sub hd_sub hf_bd hΦ_bd hd_bd x hx
  obtain ⟨C6, _, hC6⟩ := eLpNorm_le_of_decay (E := Cartesian) (F := Cartesian)
    (by norm_num : (1 : ℝ) ≤ 6) (α := 1) hR_pos (by norm_num [finrank_euclideanSpace_fin])
  obtain ⟨C2g, _, hC2g⟩ := eLpNorm_le_of_decay (E := Cartesian) (F := Tensor)
    (by norm_num : (1 : ℝ) ≤ 2) (α := 2) hR_pos (by norm_num [finrank_euclideanSpace_fin])
  obtain ⟨C2p, _, hC2p⟩ := eLpNorm_le_of_decay (E := Cartesian) (F := ℝ)
    (by norm_num : (1 : ℝ) ≤ 2) (α := 2) hR_pos (by norm_num [finrank_euclideanSpace_fin])
  have hCv_nn : 0 ≤ max Cv 0 := le_max_right _ _
  have hCG_nn : 0 ≤ max CG 0 := le_max_right _ _
  have hCπ_nn : 0 ≤ max Cπ 0 := le_max_right _ _
  have hv_eLp : eLpNorm v 6 volume ≤ ENNReal.ofReal (C6 * (max Cv 0 + D)) := by
    simpa only [ENNReal.ofReal_ofNat] using hC6 hCv_nn hD_nn hv_cd.continuous.aestronglyMeasurable
      (fun x hx => (hCv x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _))
      (fun x hx => (hFar' x hx).1)
  have hG_eLp : eLpNorm (fderiv ℝ v) 2 volume ≤ ENNReal.ofReal (C2g * (max CG 0 + D)) := by
    simpa only [ENNReal.ofReal_ofNat] using hC2g hCG_nn hD_nn
      (hv_cd.continuous_fderiv (by norm_num)).aestronglyMeasurable
      (fun x hx => (hCG x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _))
      (fun x hx => (hFar' x hx).2.1)
  have hπ_eLp : eLpNorm π 2 volume ≤ ENNReal.ofReal (C2p * (max Cπ 0 + D)) := by
    simpa only [ENNReal.ofReal_ofNat] using hC2p hCπ_nn hD_nn hπ_cd.continuous.aestronglyMeasurable
      (fun x hx => (hCπ x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _))
      (fun x hx => (hFar' x hx).2.2)
  exact ⟨⟨hv_cd.continuous.aestronglyMeasurable, hv_eLp.trans_lt ENNReal.ofReal_lt_top⟩,
    ⟨(hv_cd.continuous_fderiv (by norm_num)).aestronglyMeasurable, hG_eLp.trans_lt ENNReal.ofReal_lt_top⟩,
    ⟨hπ_cd.continuous.aestronglyMeasurable, hπ_eLp.trans_lt ENNReal.ofReal_lt_top⟩⟩

lemma wholeSpace_vel_eLpNorm6_le {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ C_v : ℝ, 0 ≤ C_v ∧
      ∀ {B_f B_Φ B_d : ℝ}, 0 ≤ B_f → 0 ≤ B_Φ → 0 ≤ B_d →
        ∀ {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
          (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
          (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ)
          (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ (⊤ : ℕ∞) d),
          tsupport f ⊆ ball 0 R₀ →
          tsupport Φ ⊆ ball 0 R₀ →
          tsupport d ⊆ ball 0 R₀ →
          (∀ y, ‖f y‖ ≤ B_f) →
          HolderData (ball 0 R₀) Φ 0 β B_Φ →
          HolderData (ball 0 R₀) d 0 β B_d →
          eLpNorm (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) 6 volume ≤
            ENNReal.ofReal (C_v * (B_f + B_Φ + B_d)) := by
  let R := max 1 (2 * R₀)
  have hR_pos : 0 < R := by positivity
  obtain ⟨C_loc, hCloc_nn, hLoc⟩ := wholeSpace_holder_zero hη hβ₀ hβ₁
  obtain ⟨C_far, hCfar_nn, hFar⟩ := wholeSpace_far_decay hη
  obtain ⟨C_dec, hCdec_nn, hDec⟩ := eLpNorm_le_of_decay (E := Cartesian) (F := Cartesian)
    (by norm_num : (1 : ℝ) ≤ 6) (α := 1) hR_pos (by norm_num [finrank_euclideanSpace_fin])
  let V₀ := volume.real (ball (0 : Cartesian) R₀)
  let C_in := C_loc * (1 + V₀)
  let C_out := C_far * V₀
  let C_v := C_dec * (C_in + C_out)
  refine ⟨C_v, by positivity, fun {B_f B_Φ B_d} hBf hBΦ hBd {f Φ d}
      hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd hf_sub hΦ_sub hd_sub hf_bd hΦ_hd hd_hd => ?_⟩
  have hLoc0 := (hLoc hR₀ (by positivity : 0 < R + 1) hBf hBΦ hBd f Φ d
    hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd hf_sub hΦ_sub hd_sub hf_bd hΦ_hd hd_hd).1
  obtain ⟨J, M_j, H_j, hBud, hSum⟩ := hLoc0
  have hΦ_bd : ∀ y : Cartesian, ‖Φ y‖ ≤ B_Φ := by
    intro y
    by_cases hy : y ∈ ball (0 : Cartesian) R₀
    · obtain ⟨JΦ, MΦ, HΦ, hBΦ', hSumΦ⟩ := hΦ_hd
      have h0 := hBΦ'.jet_le 0 (Nat.zero_le 0) y (subset_closure hy)
      rw [JΦ.agree 0 (Nat.zero_le 0) hy, norm_iteratedFDerivWithin_zero] at h0
      have hM0 : MΦ 0 ≤ ∑ j ∈ Finset.range 1, MΦ j := by simp
      exact h0.trans (hM0.trans ((le_add_of_nonneg_right hBΦ'.H_nonneg).trans hSumΦ))
    · have h0 : Φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hΦ_sub h))
      rw [h0, norm_zero]
      exact hBΦ
  have hd_bd : ∀ y : Cartesian, ‖d y‖ ≤ B_d := by
    intro y
    by_cases hy : y ∈ ball (0 : Cartesian) R₀
    · obtain ⟨Jd, Md, Hd, hBd', hSumd⟩ := hd_hd
      have h0 := hBd'.jet_le 0 (Nat.zero_le 0) y (subset_closure hy)
      rw [Jd.agree 0 (Nat.zero_le 0) hy, norm_iteratedFDerivWithin_zero] at h0
      have hM0 : Md 0 ≤ ∑ j ∈ Finset.range 1, Md j := by simp
      exact h0.trans (hM0.trans ((le_add_of_nonneg_right hBd'.H_nonneg).trans hSumd))
    · have h0 : d y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hd_sub h))
      rw [h0, norm_zero]
      exact hBd
  have hIn : ∀ x : Cartesian, ‖x‖ ≤ R →
      ‖wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd x‖ ≤
        C_in * (B_f + B_Φ + B_d) := by
    intro x hx
    have hx_mem : x ∈ ball (0 : Cartesian) (R + 1) := by
      rw [mem_ball_zero_iff]; linarith
    have h0 := hBud.jet_le 0 (Nat.zero_le 1) x (subset_closure hx_mem)
    rw [J.agree 0 (Nat.zero_le 1) hx_mem, norm_iteratedFDerivWithin_zero] at h0
    have hSum_le : M_j 0 ≤ C_in * (B_f + B_Φ + B_d) := by
      have hM0_le : M_j 0 ≤ ∑ j ∈ Finset.range 2, M_j j :=
        Finset.single_le_sum (fun j hj => hBud.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (by norm_num))
      exact hM0_le.trans ((le_add_of_nonneg_right hBud.H_nonneg).trans hSum)
    exact h0.trans hSum_le
  have hOut : ∀ x : Cartesian, R ≤ ‖x‖ →
      ‖wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd x‖ ≤
        (C_out * (B_f + B_Φ + B_d)) * ‖x‖ ^ (-1 : ℝ) := fun x hx =>
    (hFar hR₀ hBf hBΦ hBd f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
      hf_sub hΦ_sub hd_sub hf_bd hΦ_bd hd_bd x hx).1
  have hv_cd := wholeSpaceVelocity_contDiff hη hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
  have hRes := hDec (mul_nonneg (mul_nonneg hCloc_nn (by positivity)) (by positivity))
    (mul_nonneg (mul_nonneg hCfar_nn ENNReal.toReal_nonneg) (by positivity))
    hv_cd.continuous.aestronglyMeasurable hIn hOut
  have h6 : (ENNReal.ofReal 6 : ℝ≥0∞) = 6 := by norm_num
  rw [h6] at hRes
  calc eLpNorm (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) 6 volume
      ≤ ENNReal.ofReal (C_dec * (C_in * (B_f + B_Φ + B_d) + C_out * (B_f + B_Φ + B_d))) := hRes
    _ = ENNReal.ofReal (C_v * (B_f + B_Φ + B_d)) := by congr 1; dsimp [C_v]; ring

lemma wholeSpace_halfSpace_div_eq {η : ℝ} (hη : 0 < η)
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ (⊤ : ℕ∞) d) :
    ∀ x : Cartesian, divergenceOf (fderiv ℝ
      (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) x) = d x := by
  intro x
  let v := wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
  have hv_diff := (wholeSpaceVelocity_contDiff hη hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd).differentiable (by norm_num)
  have hDiv := (wholeSpace_solves_pde hη f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd).1 x
  refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hDiv
  have hComp : HasFDerivAt (fun y => (v y).ofLp j)
      ((coordProjCLM j).comp (fderiv ℝ v x)) x :=
    (coordProjCLM j).hasFDerivAt.comp x (hv_diff x).hasFDerivAt
  rw [hComp.differentiableAt.lineDeriv_eq_fderiv, hComp.fderiv]
  rfl

lemma wholeSpace_halfSpace_weak_eq {η : ℝ} (hη : 0 < η)
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ (⊤ : ℕ∞) d)
    {ψ : Cartesian → Cartesian} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ) :
    let v := wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
    let π := wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
    ∫ x in halfSpace, frobeniusPairing (stress η (π x) (fderiv ℝ v x) + Φ x) (fderiv ℝ ψ x) =
      (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) -
        ∫ z' : Plane, ⟪(stress η (π (toHalfSpace z' 0))
          (fderiv ℝ v (toHalfSpace z' 0)) + Φ (toHalfSpace z' 0)) (basisVec3 2),
          ψ (toHalfSpace z' 0)⟫_ℝ := by
  intro v π
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := wholeSpaceVelocity_contDiff hη hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
  have hπ_cd : ContDiff ℝ (⊤ : ℕ∞) π := wholeSpacePressure_contDiff hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
  let S : Cartesian → Tensor := fun x => stress η (π x) (fderiv ℝ v x) + Φ x
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S := by
    have hGrad_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ v) := hv_cd.fderiv_right (by norm_num)
    have hAdj_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => ContinuousLinearMap.adjoint (fderiv ℝ v x)) := by
      have hL := (adjointCLM).contDiff (n := (⊤ : ℕ∞))
      exact hL.comp hGrad_cd
    have hStr_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => strain (fderiv ℝ v x)) :=
      ((hGrad_cd.add hAdj_cd).const_smul (1 / 2 : ℝ))
    have hId_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => (-π x) • ContinuousLinearMap.id ℝ Cartesian) :=
      (hπ_cd.neg).smul contDiff_const
    exact (hId_cd.add (hStr_cd.const_smul (2 * η))).add hΦ_cd
  let S_entry : Fin 3 → Fin 3 → Cartesian → ℝ := fun l k x => (S x (basisVec3 k)).ofLp l
  let ψ_comp : Fin 3 → Cartesian → ℝ := fun l x => (ψ x).ofLp l
  have hS_entry_cd (l k : Fin 3) : ContDiff ℝ 1 (S_entry l k) :=
    ((coordProjCLM l).contDiff.comp ((ContinuousLinearMap.apply ℝ Cartesian (basisVec3 k)).contDiff.comp
      (hS_cd.of_le (by norm_num))))
  have hψ_comp_cd (l : Fin 3) : ContDiff ℝ 1 (ψ_comp l) :=
    (coordProjCLM l).contDiff.comp (hψ_cd.of_le (by norm_num))
  have hψ_comp_supp (l : Fin 3) : HasCompactSupport (ψ_comp l) :=
    hψ_supp.comp_left (map_zero (coordProjCLM l))
  have hExpand (x : Cartesian) :
      frobeniusPairing (S x) (fderiv ℝ ψ x) =
        ∑ k : Fin 3, ∑ l : Fin 3, S_entry l k x * lineDeriv ℝ (ψ_comp l) x (basisVec3 k) := by
    simp only [frobeniusPairing]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [PiLp.inner_apply, Real.inner_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [lineDeriv_coordProj (hψ_cd.differentiable (by norm_num) x) l]
    change (S x (basisVec3 k)).ofLp l * ((fderiv ℝ ψ x) (basisVec3 k)).ofLp l =
      S_entry l k x * ((fderiv ℝ ψ x) (basisVec3 k)).ofLp l
    rfl
  have hInt (l k : Fin 3) := integrable_mul_lineDeriv_halfSpace k (hS_entry_cd l k)
    (hψ_comp_cd l) (hψ_comp_supp l)
  have hLhs_sum : (∫ x in halfSpace, frobeniusPairing (S x) (fderiv ℝ ψ x)) =
      ∑ k : Fin 3, ∑ l : Fin 3, ∫ x in halfSpace, S_entry l k x * lineDeriv ℝ (ψ_comp l) x (basisVec3 k) := by
    simp_rw [hExpand]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hInt l k).1]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact integral_finsetSum _ fun l _ => (hInt l k).1
  have hIBP_all (k : Fin 3) (l : Fin 3) :
      ∫ x in halfSpace, S_entry l k x * lineDeriv ℝ (ψ_comp l) x (basisVec3 k) =
        - (∫ x in halfSpace, lineDeriv ℝ (S_entry l k) x (basisVec3 k) * ψ_comp l x) -
          if k = 2 then ∫ z' : Plane, S_entry l 2 (toHalfSpace z' 0) * ψ_comp l (toHalfSpace z' 0) else 0 := by
    fin_cases k
    · simpa using halfSpace_ibp_tangential 0 (hS_entry_cd l 0) (hψ_comp_cd l) (hψ_comp_supp l)
    · simpa using halfSpace_ibp_tangential 1 (hS_entry_cd l 1) (hψ_comp_cd l) (hψ_comp_supp l)
    · simpa using halfSpace_ibp_normal (hS_entry_cd l 2) (hψ_comp_cd l) (hψ_comp_supp l)
  have hS_pde (l : Fin 3) (x : Cartesian) :
      - ∑ k : Fin 3, lineDeriv ℝ (S_entry l k) x (basisVec3 k) = (f x).ofLp l := by
    let v_comp : Fin 3 → Cartesian → ℝ := fun m y => (v y).ofLp m
    have hv_comp_cd (m : Fin 3) : ContDiff ℝ 2 (v_comp m) :=
      (coordProjCLM m).contDiff.comp (hv_cd.of_le (by norm_num))
    have hEntry_eq (k : Fin 3) (y : Cartesian) :
        S_entry l k y = -((if l = k then (1 : ℝ) else 0) * π y) +
          η * lineDeriv ℝ (v_comp l) y (basisVec3 k) +
          η * lineDeriv ℝ (v_comp k) y (basisVec3 l) +
          (Φ y (basisVec3 k)).ofLp l := by
      have hDv := (hv_cd.differentiable (by norm_num) y)
      have hVl : lineDeriv ℝ (v_comp l) y (basisVec3 k) = ((fderiv ℝ v y) (basisVec3 k)).ofLp l := by
        dsimp only [v_comp]; exact lineDeriv_coordProj hDv l
      have hVk : lineDeriv ℝ (v_comp k) y (basisVec3 l) = ((fderiv ℝ v y) (basisVec3 l)).ofLp k := by
        dsimp only [v_comp]; exact lineDeriv_coordProj hDv k
      simp only [S_entry, S, stress, strain, add_apply,
        smul_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, adjoint_apply_basisVec3]
      rw [← hVl, ← hVk]
      simp only [basisVec3, PiLp.single_apply]
      by_cases hlk : l = k <;> simp [hlk] <;> ring
    have hDeriv_entry (k : Fin 3) :
        lineDeriv ℝ (S_entry l k) x (basisVec3 k) =
          -(if l = k then lineDeriv ℝ π x (basisVec3 k) else 0) +
          η * lineDeriv ℝ (fun y => lineDeriv ℝ (v_comp l) y (basisVec3 k)) x (basisVec3 k) +
          η * lineDeriv ℝ (fun y => lineDeriv ℝ (v_comp k) y (basisVec3 l)) x (basisVec3 k) +
          lineDeriv ℝ (fun y => (Φ y (basisVec3 k)).ofLp l) x (basisVec3 k) := by
      have hS_fun : S_entry l k = fun y => -((if l = k then (1 : ℝ) else 0) * π y) +
          η * lineDeriv ℝ (v_comp l) y (basisVec3 k) +
          η * lineDeriv ℝ (v_comp k) y (basisVec3 l) +
          (Φ y (basisVec3 k)).ofLp l := funext (hEntry_eq k)
      rw [hS_fun]
      have hDπ : DifferentiableAt ℝ π x := (hπ_cd.differentiable (by norm_num)) x
      have hDv1 : DifferentiableAt ℝ (fun y => lineDeriv ℝ (v_comp l) y (basisVec3 k)) x := by
        have hEq : (fun y => lineDeriv ℝ (v_comp l) y (basisVec3 k)) =
            fun y => (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)) (fderiv ℝ (v_comp l) y) := by
          ext y; exact ((hv_comp_cd l).differentiable (by norm_num) y).lineDeriv_eq_fderiv
        rw [hEq]
        exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).differentiableAt.comp x
          (((hv_comp_cd l).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
            (by norm_num : (1 : WithTop ℕ∞) ≠ 0) x)
      have hDv2 : DifferentiableAt ℝ (fun y => lineDeriv ℝ (v_comp k) y (basisVec3 l)) x := by
        have hEq : (fun y => lineDeriv ℝ (v_comp k) y (basisVec3 l)) =
            fun y => (ContinuousLinearMap.apply ℝ ℝ (basisVec3 l)) (fderiv ℝ (v_comp k) y) := by
          ext y; exact ((hv_comp_cd k).differentiable (by norm_num) y).lineDeriv_eq_fderiv
        rw [hEq]
        exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 l)).differentiableAt.comp x
          (((hv_comp_cd k).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
            (by norm_num : (1 : WithTop ℕ∞) ≠ 0) x)
      have hDΦ : DifferentiableAt ℝ (fun y => (Φ y (basisVec3 k)).ofLp l) x :=
        ((coordProjCLM l).differentiableAt.comp x
          ((ContinuousLinearMap.apply ℝ Cartesian (basisVec3 k)).differentiableAt.comp x
            (hΦ_cd.differentiable (by norm_num) x)))
      have h1 : DifferentiableAt ℝ (fun y => -((if l = k then (1 : ℝ) else 0) * π y)) x :=
        (hDπ.const_mul _).neg
      have hL1 := h1.lineDeriv_eq_fderiv (v := basisVec3 k)
      rw [((hDπ.hasFDerivAt.const_mul _).fun_neg).fderiv] at hL1
      rw [lineDeriv_add_apply ((h1.fun_add (hDv1.const_mul η)).fun_add (hDv2.const_mul η)) hDΦ,
        lineDeriv_add_apply (h1.fun_add (hDv1.const_mul η)) (hDv2.const_mul η),
        lineDeriv_add_apply h1 (hDv1.const_mul η),
        lineDeriv_const_mul_apply hDv1, lineDeriv_const_mul_apply hDv2]
      have hπ_lin : lineDeriv ℝ (fun y => -((if l = k then (1 : ℝ) else 0) * π y)) x (basisVec3 k) =
          -(if l = k then lineDeriv ℝ π x (basisVec3 k) else 0) := by
        rw [hL1, neg_apply, smul_apply, smul_eq_mul,
          ← hDπ.lineDeriv_eq_fderiv]
        split_ifs <;> ring
      rw [hπ_lin]
    simp_rw [hDeriv_entry, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hSumπ : (∑ k : Fin 3, if l = k then lineDeriv ℝ π x (basisVec3 k) else 0) =
        lineDeriv ℝ π x (basisVec3 l) := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hDiv_symm : (∑ k : Fin 3, lineDeriv ℝ (fun y => lineDeriv ℝ (v_comp k) y (basisVec3 l)) x (basisVec3 k)) =
        lineDeriv ℝ d x (basisVec3 l) := by
      have hSymm (k : Fin 3) :
          lineDeriv ℝ (fun y => lineDeriv ℝ (v_comp k) y (basisVec3 l)) x (basisVec3 k) =
            lineDeriv ℝ (fun y => lineDeriv ℝ (v_comp k) y (basisVec3 k)) x (basisVec3 l) :=
        lineDeriv_lineDeriv_symm (hv_comp_cd k) x (basisVec3 l) (basisVec3 k)
      simp_rw [hSymm]
      have hSumD : (fun y => ∑ k : Fin 3, lineDeriv ℝ (v_comp k) y (basisVec3 k)) = d := by
        ext y
        exact (wholeSpace_solves_pde hη f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd).1 y
      have hDiffK (k : Fin 3) : DifferentiableAt ℝ (fun y => lineDeriv ℝ (v_comp k) y (basisVec3 k)) x := by
        have hEq : (fun y => lineDeriv ℝ (v_comp k) y (basisVec3 k)) =
            fun y => (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)) (fderiv ℝ (v_comp k) y) := by
          ext y; exact ((hv_comp_cd k).differentiable (by norm_num) y).lineDeriv_eq_fderiv
        rw [hEq]
        exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).differentiableAt.comp x
          (((hv_comp_cd k).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
            (by norm_num : (1 : WithTop ℕ∞) ≠ 0) x)
      have hSum_eval : (fun y => ∑ k : Fin 3, lineDeriv ℝ (v_comp k) y (basisVec3 k)) = d := hSumD
      have h01 := (hDiffK 0).hasFDerivAt.add (hDiffK 1).hasFDerivAt
      have h012 := h01.add (hDiffK 2).hasFDerivAt
      have hLin : lineDeriv ℝ (fun y => ∑ k : Fin 3, lineDeriv ℝ (v_comp k) y (basisVec3 k)) x (basisVec3 l) =
          ∑ k : Fin 3, lineDeriv ℝ (fun y => lineDeriv ℝ (v_comp k) y (basisVec3 k)) x (basisVec3 l) := by
        have hEqFun : (fun y => ∑ k : Fin 3, lineDeriv ℝ (v_comp k) y (basisVec3 k)) =
            ((fun y => lineDeriv ℝ (v_comp 0) y (basisVec3 0)) +
              (fun y => lineDeriv ℝ (v_comp 1) y (basisVec3 1))) +
              (fun y => lineDeriv ℝ (v_comp 2) y (basisVec3 2)) := by
          ext y; simp [Fin.sum_univ_three]
        rw [hEqFun, h012.differentiableAt.lineDeriv_eq_fderiv, h012.fderiv, add_apply,
          add_apply, ← (hDiffK 0).lineDeriv_eq_fderiv,
          ← (hDiffK 1).lineDeriv_eq_fderiv, ← (hDiffK 2).lineDeriv_eq_fderiv, Fin.sum_univ_three]
      rw [← hLin, hSum_eval]
    have hMom : -η * (∑ k : Fin 3, lineDeriv ℝ (fun y => lineDeriv ℝ (v_comp l) y (basisVec3 k)) x (basisVec3 k)) +
          lineDeriv ℝ π x (basisVec3 l) =
        (f x).ofLp l + (∑ k : Fin 3, lineDeriv ℝ (fun y => (Φ y (basisVec3 k)).ofLp l) x (basisVec3 k)) +
          η * lineDeriv ℝ d x (basisVec3 l) :=
      (wholeSpace_solves_pde hη f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd).2 l x
    rw [hSumπ, hDiv_symm]
    linarith [hMom]
  have hVol_int (l : Fin 3) :
      Integrable (fun x => (f x).ofLp l * ψ_comp l x) (volume.restrict halfSpace) := by
    have hCont : Continuous (fun x => (f x).ofLp l * ψ_comp l x) :=
      ((coordProjCLM l).continuous.comp hf_cd.continuous).mul (hψ_comp_cd l).continuous
    have hCS : HasCompactSupport (fun x => (f x).ofLp l * ψ_comp l x) :=
      (hψ_comp_supp l).mul_left
    exact (hCont.integrable_of_hasCompactSupport hCS).restrict
  have hBdry_int (l : Fin 3) :
      Integrable (fun z' : Plane => S_entry l 2 (toHalfSpace z' 0) * ψ_comp l (toHalfSpace z' 0)) volume := by
    obtain ⟨R, _, _, hZeroOut, _⟩ := compactSupport_vanish_ball (hψ_comp_cd l) (hψ_comp_supp l)
    have hC0 : Continuous (fun z' : Plane => toHalfSpace z' 0) := by
      have hEq : (fun z' : Plane => toHalfSpace z' 0) = fun z' => splitCoord 2 (0, z') := by
        ext z' i; fin_cases i <;> rfl
      rw [hEq]
      exact (continuous_splitCoord 2).comp (continuous_const.prodMk continuous_id)
    have hCont : Continuous (fun z' : Plane => S_entry l 2 (toHalfSpace z' 0) * ψ_comp l (toHalfSpace z' 0)) :=
      ((hS_entry_cd l 2).continuous.comp hC0).mul ((hψ_comp_cd l).continuous.comp hC0)
    have hCS : HasCompactSupport (fun z' : Plane => S_entry l 2 (toHalfSpace z' 0) * ψ_comp l (toHalfSpace z' 0)) := by
      refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset (isClosed_tsupport _) ?_
      refine closure_minimal (fun z' hz' => ?_) isClosed_closedBall
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      apply hz'
      have hNorm : R ≤ ‖toHalfSpace z' 0‖ := by
        have h1 : ‖z'‖ ≤ ‖toHalfSpace z' 0‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
          exact Real.sqrt_le_sqrt (by simp [toHalfSpace])
        exact (not_le.mp hlt).le.trans h1
      simp [hZeroOut _ hNorm]
    exact hCont.integrable_of_hasCompactSupport hCS
  rw [hLhs_sum]
  simp_rw [hIBP_all, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have hVol_eq : (∑ l : Fin 3, ∑ k : Fin 3, - ∫ x in halfSpace, lineDeriv ℝ (S_entry l k) x (basisVec3 k) * ψ_comp l x) =
      ∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ := by
    have hL (l : Fin 3) :
        (∑ k : Fin 3, - ∫ x in halfSpace, lineDeriv ℝ (S_entry l k) x (basisVec3 k) * ψ_comp l x) =
          ∫ x in halfSpace, (f x).ofLp l * ψ_comp l x := by
      rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun k _ => (hInt l k).2, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← Finset.sum_mul, ← neg_mul]
      congr 1
      exact hS_pde l x
    simp_rw [hL]
    rw [← integral_finsetSum _ fun l _ => hVol_int l]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PiLp.inner_apply, Real.inner_apply, ψ_comp]
  have hBdry_eq :
      (∑ x : Fin 3, ∑ k : Fin 3,
          if k = 2 then ∫ z' : Plane, S_entry x 2 (toHalfSpace z' 0) * ψ_comp x (toHalfSpace z' 0) else 0) =
        ∫ z' : Plane, ⟪S (toHalfSpace z' 0) (basisVec3 2), ψ (toHalfSpace z' 0)⟫_ℝ := by
    have hK (l : Fin 3) :
        (∑ k : Fin 3, if k = 2 then ∫ z' : Plane, S_entry l 2 (toHalfSpace z' 0) * ψ_comp l (toHalfSpace z' 0) else 0) =
          ∫ z' : Plane, S_entry l 2 (toHalfSpace z' 0) * ψ_comp l (toHalfSpace z' 0) := by
      rw [Finset.sum_eq_single (2 : Fin 3)]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    simp_rw [hK, ← integral_finsetSum _ fun l _ => hBdry_int l]
    refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
    simp only [PiLp.inner_apply, Real.inner_apply, S_entry, ψ_comp]
  rw [Finset.sum_comm] at hBdry_eq
  rw [hVol_eq, hBdry_eq]

end WholeSpaceHalfSpace

/-! ## Section 4: Weak product rule, energy uniqueness, and pressure zero -/

section EnergyUniqueness

lemma weakDerivative_smul_scalar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set Cartesian} (_hΩ : IsOpen Ω) {u : Cartesian → F} {G : Cartesian → Cartesian →L[ℝ] F}
    (hWD : WeakDerivative volume Ω u G) (hu_mem : MemLp u 2 (volume.restrict Ω))
    (hG_mem : MemLp G 2 (volume.restrict Ω))
    {η_cut : Cartesian → ℝ} (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η_cut) :
    WeakDerivative volume Ω (fun x => η_cut x • u x)
      (fun x => η_cut x • G x + (fderiv ℝ η_cut x).smulRight (u x)) := by
  intro e ψ hψ_cd hψ_supp hψ_sub
  let φ : Cartesian → ℝ := fun y => ψ y * η_cut y
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hψ_cd.mul hη_cd
  have hφ_supp : HasCompactSupport φ := hψ_supp.mul_right
  have hφ_sub : tsupport φ ⊆ Ω := tsupport_mul_subset_left.trans hψ_sub
  have hWe := hWD e φ hφ_cd hφ_supp hφ_sub
  have hDiff_prod (y : Cartesian) :
      fderiv ℝ φ y e = fderiv ℝ ψ y e * η_cut y + ψ y * fderiv ℝ η_cut y e := by
    have hD : HasFDerivAt φ (ψ y • fderiv ℝ η_cut y + η_cut y • fderiv ℝ ψ y) y :=
      (hψ_cd.differentiable (by norm_num) y).hasFDerivAt.mul
        (hη_cd.differentiable (by norm_num) y).hasFDerivAt
    change (fderiv ℝ φ y) e = _
    rw [hD.fderiv]
    simp [add_apply, smul_apply, smul_eq_mul]
    ring
  have hInt_mem {g : Cartesian → F} (hg : MemLp g 2 (volume.restrict Ω))
      {c : Cartesian → ℝ} (hc_cont : Continuous c) (hc_supp : HasCompactSupport c) :
      Integrable (fun y => c y • g y) (volume.restrict Ω) := by
    have hc_mem : MemLp c 2 (volume.restrict Ω) :=
      (hc_cont.memLp_of_hasCompactSupport hc_supp).restrict Ω
    exact (memLp_one_iff_integrable.mp (hg.smul hc_mem)).congr (Eventually.of_forall fun _ => rfl)
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  have hDψ_cont : Continuous (fun y => fderiv ℝ ψ y e) :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hψ_cd.continuous_fderiv (by norm_num))
  have hDψ_supp : HasCompactSupport (fun y => fderiv ℝ ψ y e) := by
    obtain ⟨R, _, _, _, hZeroFd⟩ := compactSupport_vanish_ball (hψ_cd.of_le (by norm_num)) hψ_supp
    refine (isCompact_closedBall (0 : Cartesian) R).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    apply hy
    simp [hZeroFd y (not_le.mp hlt).le]
  have hInt1 : Integrable (fun y => fderiv ℝ ψ y e • (η_cut y • u y)) (volume.restrict Ω) :=
    (hInt_mem hu_mem (hDψ_cont.mul hη_cd.continuous) hDψ_supp.mul_right).congr
      (Eventually.of_forall fun y => (smul_smul _ _ _).symm)
  have hInt2 : Integrable (fun y => (ψ y * fderiv ℝ η_cut y e) • u y) (volume.restrict Ω) :=
    hInt_mem hu_mem (hψ_cont.mul ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
      (hη_cd.continuous_fderiv (by norm_num)))) hψ_supp.mul_right
  have hInt3 : Integrable (fun y => ψ y • (η_cut y • G y e)) (volume.restrict Ω) := by
    have hGe : MemLp (fun y => G y e) 2 (volume.restrict Ω) :=
      ((ContinuousLinearMap.apply ℝ F e).comp_memLp' hG_mem)
    exact (hInt_mem hGe (hψ_cont.mul hη_cd.continuous) hψ_supp.mul_right).congr
      (Eventually.of_forall fun y => (smul_smul _ _ _).symm)
  have hSplit1 : (fun y => fderiv ℝ φ y e • u y) =
      fun y => fderiv ℝ ψ y e • (η_cut y • u y) + (ψ y * fderiv ℝ η_cut y e) • u y := by
    ext y
    rw [hDiff_prod y, add_smul]
    simp only [smul_smul]
  have hSplit2 : (fun y => ψ y • (η_cut y • G y + (fderiv ℝ η_cut y).smulRight (u y)) e) =
      fun y => ψ y • (η_cut y • G y e) + (ψ y * fderiv ℝ η_cut y e) • u y := by
    ext y
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_add, smul_smul]
  have hSplit3 : (fun y => φ y • G y e) = fun y => ψ y • (η_cut y • G y e) := by
    ext y; simp only [φ, mul_comm, smul_smul]
  rw [hSplit1, hSplit3, integral_add hInt1 hInt2] at hWe
  rw [hSplit2, integral_add hInt3 hInt2]
  rw [eq_sub_of_add_eq hWe]
  abel

private lemma volume_halfSpace_eq_top : volume halfSpace = ⊤ := by
  let e := splitCoord 2
  have hPre : e ⁻¹' halfSpace = Ioi (0 : ℝ) ×ˢ (univ : Set Plane) := by
    ext ⟨t, x'⟩; simp [e, halfSpace, toHalfSpace]
  have hEq : volume halfSpace = (volume : Measure (ℝ × Plane)) (e ⁻¹' halfSpace) :=
    ((measurePreserving_splitCoord 2).measure_preimage_emb e.measurableEmbedding _).symm
  rw [hEq, hPre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi]
  exact ENNReal.top_mul (isOpen_univ.measure_pos volume univ_nonempty).ne'

private lemma volume_halfSpace_diff_ball_eq_top (r₀ : ℝ) :
    volume (halfSpace \ ball (0 : Cartesian) r₀) = ⊤ := by
  have hLe : volume halfSpace ≤ volume (halfSpace \ ball (0 : Cartesian) r₀) + volume (ball (0 : Cartesian) r₀) := by
    calc volume halfSpace ≤ volume ((halfSpace \ ball (0 : Cartesian) r₀) ∪ ball (0 : Cartesian) r₀) :=
          measure_mono (fun x hx => by by_cases h : x ∈ ball (0 : Cartesian) r₀ <;> [exact Or.inr h; exact Or.inl ⟨hx, h⟩])
      _ ≤ _ := measure_union_le _ _
  rw [volume_halfSpace_eq_top] at hLe
  by_contra hNe
  exact absurd (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hNe, measure_ball_lt_top.ne⟩))
    (not_lt.mpr hLe)

private lemma hasFDerivAt_bump_scale (b : ContDiffBump (0 : Cartesian)) {R : ℝ} (_hR : 0 < R) (x : Cartesian) :
    HasFDerivAt (fun y => b (R⁻¹ • y)) (R⁻¹ • fderiv ℝ b (R⁻¹ • x)) x := by
  have hS : HasFDerivAt (fun y : Cartesian => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ Cartesian) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have hB : HasFDerivAt (b : Cartesian → ℝ) (fderiv ℝ b (R⁻¹ • x)) (R⁻¹ • x) :=
    ((b.contDiff (n := (⊤ : ℕ∞))).differentiable (by norm_num) (R⁻¹ • x)).hasFDerivAt
  refine (hB.comp x hS).congr_fderiv ?_
  ext v; simp

private lemma frobeniusPairing_abs_le (A B : Tensor) :
    |frobeniusPairing A B| ≤ 3 * ‖A‖ * ‖B‖ := by
  have hTerm (j : Fin 3) : |⟪A (basisVec3 j), B (basisVec3 j)⟫_ℝ| ≤ ‖A‖ * ‖B‖ := by
    have hj : ‖basisVec3 j‖ = 1 := by simp [basisVec3]
    calc |⟪A (basisVec3 j), B (basisVec3 j)⟫_ℝ|
        ≤ ‖A (basisVec3 j)‖ * ‖B (basisVec3 j)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖basisVec3 j‖) * (‖B‖ * ‖basisVec3 j‖) :=
          mul_le_mul (A.le_opNorm _) (B.le_opNorm _) (norm_nonneg _) (by positivity)
      _ = ‖A‖ * ‖B‖ := by rw [hj]; ring
  calc |frobeniusPairing A B|
      ≤ ∑ j : Fin 3, |⟪A (basisVec3 j), B (basisVec3 j)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun j _ => hTerm j
    _ = 3 * ‖A‖ * ‖B‖ := by simp; ring

private lemma integrable_frobeniusPairing_of_memLp {μ : Measure Cartesian} {S B : Cartesian → Tensor}
    (hS : MemLp S 2 μ) (hB : MemLp B 2 μ) :
    Integrable (fun x => frobeniusPairing (S x) (B x)) μ ∧
      |∫ x, frobeniusPairing (S x) (B x) ∂μ| ≤
        3 * (eLpNorm S 2 μ).toReal * (eLpNorm B 2 μ).toReal := by
  have hMeas : AEStronglyMeasurable (fun x => frobeniusPairing (S x) (B x)) μ := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
    have hSj : AEStronglyMeasurable (fun x => S x (basisVec3 j)) μ :=
      (ContinuousLinearMap.apply ℝ Cartesian (basisVec3 j)).continuous.comp_aestronglyMeasurable
        hS.aestronglyMeasurable
    have hBj : AEStronglyMeasurable (fun x => B x (basisVec3 j)) μ :=
      (ContinuousLinearMap.apply ℝ Cartesian (basisVec3 j)).continuous.comp_aestronglyMeasurable
        hB.aestronglyMeasurable
    exact hSj.inner hBj
  have hS_norm : MemLp (fun x => ‖S x‖) 2 μ := hS.norm
  have hB_norm : MemLp (fun x => ‖B x‖) 2 μ := hB.norm
  have hProd_int : Integrable (fun x => ‖S x‖ * ‖B x‖) μ :=
    hS_norm.integrable_mul hB_norm (p := 2) (q := 2)
  have hInt : Integrable (fun x => frobeniusPairing (S x) (B x)) μ := by
    refine (hProd_int.const_mul 3).mono hMeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    exact (frobeniusPairing_abs_le (S x) (B x)).trans_eq (by ring)
  have hHold : ∫⁻ x, ENNReal.ofReal (‖S x‖ * ‖B x‖) ∂μ ≤ eLpNorm S 2 μ * eLpNorm B 2 μ := by
    have hEq : (fun x => ENNReal.ofReal (‖S x‖ * ‖B x‖)) = fun x => ‖S x‖ₑ * ‖B x‖ₑ := by
      ext x; rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    rw [hEq]
    have hConj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hL := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hConj
      hS.aestronglyMeasurable.enorm hB.aestronglyMeasurable.enorm
    simpa [eLpNorm_eq_lintegral_rpow_enorm_toReal, one_div] using hL
  have hInt_norm_le : ∫ x, ‖S x‖ * ‖B x‖ ∂μ ≤ (eLpNorm S 2 μ).toReal * (eLpNorm B 2 μ).toReal := by
    have hEq : ∫ x, ‖S x‖ * ‖B x‖ ∂μ = (∫⁻ x, ENNReal.ofReal (‖S x‖ * ‖B x‖) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        hProd_int.aestronglyMeasurable
    rw [hEq, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hS.eLpNorm_lt_top.ne hB.eLpNorm_lt_top.ne) hHold
  have hAbs_le : |∫ x, frobeniusPairing (S x) (B x) ∂μ| ≤
      3 * ∫ x, ‖S x‖ * ‖B x‖ ∂μ := by
    calc |∫ x, frobeniusPairing (S x) (B x) ∂μ|
        ≤ ∫ x, |frobeniusPairing (S x) (B x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, 3 * (‖S x‖ * ‖B x‖) ∂μ :=
          integral_mono hInt.abs (hProd_int.const_mul 3) fun x =>
            (frobeniusPairing_abs_le (S x) (B x)).trans_eq (by ring)
      _ = 3 * ∫ x, ‖S x‖ * ‖B x‖ ∂μ := integral_const_mul _ _
  exact ⟨hInt, hAbs_le.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hInt_norm_le (by norm_num))⟩

private lemma smulRight_memLp {μ : Measure Cartesian} {g : Cartesian → Cartesian} {c : Cartesian → Cartesian →L[ℝ] ℝ}
    {C : ℝ} (_hC : 0 ≤ C) (hc_cont : Continuous c) (hc_le : ∀ x, ‖c x‖ ≤ C)
    (hg : MemLp g 2 μ) :
    MemLp (fun x => (c x).smulRight (g x)) 2 μ := by
  have hM : AEStronglyMeasurable (fun x => (c x).smulRight (g x)) μ :=
    (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian).continuous₂.comp_aestronglyMeasurable₂
      hc_cont.aestronglyMeasurable hg.aestronglyMeasurable
  refine hg.of_le_mul (c := C) hM (Eventually.of_forall fun x => ?_)
  exact (norm_smulRight_le (c x) (g x)).trans (mul_le_mul_of_nonneg_right (hc_le x) (norm_nonneg _))

private lemma memLp_stress {η : ℝ} {p : Cartesian → ℝ} {G : Cartesian → Tensor}
    (hp2 : MemLp p 2 (volume.restrict halfSpace)) (hG2 : MemLp G 2 (volume.restrict halfSpace)) :
    MemLp (fun x => stress η (p x) (G x)) 2 (volume.restrict halfSpace) := by
  have hId : MemLp (fun x => (-p x) • ContinuousLinearMap.id ℝ Cartesian) 2 (volume.restrict halfSpace) := by
    have hM : AEStronglyMeasurable (fun x => (-p x) • ContinuousLinearMap.id ℝ Cartesian) (volume.restrict halfSpace) :=
      hp2.neg.aestronglyMeasurable.smul_const (ContinuousLinearMap.id ℝ Cartesian)
    refine hp2.neg.of_le_mul (c := ‖ContinuousLinearMap.id ℝ Cartesian‖) hM (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left le_rfl (norm_nonneg _)
  have hStr : MemLp (fun x => strain (G x)) 2 (volume.restrict halfSpace) :=
    strainCLM.comp_memLp' hG2
  exact memLp_fun_add hId (hStr.const_smul (2 * η))

private lemma clm_eq_zero_of_basis {A : Tensor} (hA0 : ∀ j : Fin 3, A (basisVec3 j) = 0)
    (v : Cartesian) : A v = 0 := by
  have hSpan : v = ∑ j : Fin 3, (v.ofLp j) • basisVec3 j := by
    ext i; fin_cases i <;> simp [basisVec3, Fin.sum_univ_three]
  rw [hSpan]
  simp [map_sum, map_smul, hA0]

private noncomputable def halfSpaceEnergyCutBump : ContDiffBump (0 : Cartesian) :=
  ⟨1, 2, zero_lt_one, by norm_num⟩

private lemma memLp_indicator_of_memLp_inter {F : Type*} [NormedAddCommGroup F]
    {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) (hSub : Ω ⊆ halfSpace)
    {p : ℝ≥0∞} {f : Cartesian → F} (hf : MemLp f p (volume.restrict Ω)) :
    MemLp (Ω.indicator f) p (volume.restrict halfSpace) := by
  have hRest : (volume.restrict halfSpace).restrict Ω = volume.restrict Ω := by
    rw [Measure.restrict_restrict hΩ, inter_eq_self_of_subset_left hSub]
  exact (memLp_indicator_iff_restrict hΩ).2 (hRest ▸ hf)

private lemma halfSpace_strain_diff_mem {R C_b2 : ℝ}
    {u_η v : Cartesian → Cartesian} {D_η : Cartesian → Tensor} {χ_R : Cartesian → ℝ}
    (hR_pos : 0 < R) (_hCb2_nn : 0 ≤ max C_b2 0)
    (hχR_cd : ContDiff ℝ (⊤ : ℕ∞) χ_R)
    (hχ_bd : ∀ x, 0 ≤ χ_R x ∧ χ_R x ≤ 1)
    (hDχR_le : ∀ x, ‖fderiv ℝ χ_R x‖ ≤ R⁻¹ * max C_b2 0)
    (hχ_one : ∀ x, ‖x‖ ≤ (5 / 2 : ℝ) * R → χ_R x = 1 ∧ fderiv ℝ χ_R x = 0)
    (hχ_zero : ∀ x, 3 * R ≤ ‖x‖ → χ_R x = 0 ∧ fderiv ℝ χ_R x = 0)
    (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v) (hv_supp : HasCompactSupport v)
    (hu_η_mem : MemLp u_η 2 (volume.restrict (halfSpace ∩ ball 0 (3 * R))))
    (hDη_mem : MemLp D_η 2 (volume.restrict (halfSpace ∩ ball 0 (3 * R))))
    (hu_zero_far : ∀ x, 2 * R ≤ ‖x‖ → u_η x = 0)
    (hD_zero_far : ∀ x, 2 * R ≤ ‖x‖ → D_η x = 0)
    {eps : ℝ} (heps : 0 ≤ eps)
    (hv_L2 : eLpNorm (v - u_η) 2 (volume.restrict (halfSpace ∩ ball 0 (3 * R))) ≤ ENNReal.ofReal eps)
    (hv_DL2 : eLpNorm (fderiv ℝ v - D_η) 2 (volume.restrict (halfSpace ∩ ball 0 (3 * R))) ≤ ENNReal.ofReal eps) :
    let φ : Cartesian → Cartesian := fun x => χ_R x • v x
    MemLp (fun x => fderiv ℝ φ x - D_η x) 2 (volume.restrict halfSpace) ∧
      eLpNorm (fun x => fderiv ℝ φ x - D_η x) 2 (volume.restrict halfSpace) ≤
        ENNReal.ofReal ((1 + R⁻¹ * max C_b2 0) * eps) := by
  intro φ
  let Ω : Set Cartesian := halfSpace ∩ ball (0 : Cartesian) (3 * R)
  have hOpenΩ : IsOpen Ω := isOpen_halfSpace.inter isOpen_ball
  have hDF_eq (x : Cartesian) :
      fderiv ℝ φ x = χ_R x • fderiv ℝ v x + (fderiv ℝ χ_R x).smulRight (v x) := by
    have hD := (hχR_cd.differentiable (by norm_num) x).hasFDerivAt.smul
      (hv_cd.differentiable (by norm_num) x).hasFDerivAt
    change fderiv ℝ (χ_R • v) x = _
    rw [hD.fderiv]
  have hSub_eq (x : Cartesian) : x ∉ Ω → x ∈ halfSpace → fderiv ℝ φ x - D_η x = 0 := by
    intro hxΩ hxH
    have hxOut : 3 * R ≤ ‖x‖ := by
      by_contra hlt
      exact hxΩ ⟨hxH, mem_ball_zero_iff.mpr (not_le.mp hlt)⟩
    have h2R : 2 * R ≤ ‖x‖ := by linarith
    rw [hDF_eq x, (hχ_zero x hxOut).1, (hχ_zero x hxOut).2]
    ext w
    simp [hD_zero_far x h2R]
  have hSub_in (x : Cartesian) : x ∈ Ω →
      fderiv ℝ φ x - D_η x =
        χ_R x • (fderiv ℝ v x - D_η x) + (fderiv ℝ χ_R x).smulRight (v x - u_η x) := by
    intro _
    rw [hDF_eq x]
    by_cases hx52 : ‖x‖ ≤ (5 / 2 : ℝ) * R
    · rw [(hχ_one x hx52).1, (hχ_one x hx52).2]
      ext w; simp
    · have h2R : 2 * R ≤ ‖x‖ := by linarith [not_le.mp hx52]
      ext w
      simp [hD_zero_far x h2R, hu_zero_far x h2R]
  let err : Cartesian → Tensor := fun y =>
    χ_R y • (fderiv ℝ v y - D_η y) + (fderiv ℝ χ_R y).smulRight (v y - u_η y)
  have hDiff_mem_Ω : MemLp (fun x => fderiv ℝ v x - D_η x) 2 (volume.restrict Ω) :=
    ((hv_cd.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport
      (by
        obtain ⟨Rv, _, _, _, hZv⟩ := compactSupport_vanish_ball (hv_cd.of_le (by norm_num)) hv_supp
        refine (isCompact_closedBall (0 : Cartesian) Rv).of_isClosed_subset (isClosed_tsupport _) ?_
        refine closure_minimal (fun y hy => ?_) isClosed_closedBall
        rw [mem_closedBall_zero_iff]; by_contra hlt; apply hy; exact hZv y (not_le.mp hlt).le)
      |>.restrict Ω).sub hDη_mem
  have hVal_mem_Ω : MemLp (fun x => v x - u_η x) 2 (volume.restrict Ω) :=
    ((hv_cd.continuous.memLp_of_hasCompactSupport hv_supp).restrict Ω).sub hu_η_mem
  have hT1 : MemLp (fun x => χ_R x • (fderiv ℝ v x - D_η x)) 2 (volume.restrict Ω) ∧
      eLpNorm (fun x => χ_R x • (fderiv ℝ v x - D_η x)) 2 (volume.restrict Ω) ≤ ENNReal.ofReal eps := by
    have hM : MemLp (fun x => χ_R x • (fderiv ℝ v x - D_η x)) 2 (volume.restrict Ω) := by
      refine hDiff_mem_Ω.of_le_mul (c := 1) (hχR_cd.continuous.aestronglyMeasurable.smul
        hDiff_mem_Ω.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hχ_bd x).1]
      exact mul_le_mul_of_nonneg_right (hχ_bd x).2 (norm_nonneg _)
    refine ⟨hM, ?_⟩
    have hE : eLpNorm (fun x => χ_R x • (fderiv ℝ v x - D_η x)) 2 (volume.restrict Ω) ≤
        eLpNorm (fun x => fderiv ℝ v x - D_η x) 2 (volume.restrict Ω) := by
      refine eLpNorm_mono_enorm fun x => ?_
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by
        rw [norm_smul, Real.norm_of_nonneg (hχ_bd x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd x).2)
    exact hE.trans hv_DL2
  have hT2 : MemLp (fun x => (fderiv ℝ χ_R x).smulRight (v x - u_η x)) 2 (volume.restrict Ω) ∧
      eLpNorm (fun x => (fderiv ℝ χ_R x).smulRight (v x - u_η x)) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal ((R⁻¹ * max C_b2 0) * eps) := by
    have hM : MemLp (fun x => (fderiv ℝ χ_R x).smulRight (v x - u_η x)) 2 (volume.restrict Ω) :=
      smulRight_memLp (by positivity) (hχR_cd.continuous_fderiv (by norm_num)) hDχR_le hVal_mem_Ω
    refine ⟨hM, ?_⟩
    have hE : eLpNorm (fun x => (fderiv ℝ χ_R x).smulRight (v x - u_η x)) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal (R⁻¹ * max C_b2 0) * eLpNorm (v - u_η) 2 (volume.restrict Ω) := by
      have hC : eLpNorm (fun x => (fderiv ℝ χ_R x).smulRight (v x - u_η x)) 2 (volume.restrict Ω) ≤
          eLpNorm (fun x => (R⁻¹ * max C_b2 0) • (v x - u_η x)) 2 (volume.restrict Ω) := by
        refine eLpNorm_mono_enorm fun x => ?_
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact (norm_smulRight_le _ _).trans (mul_le_mul_of_nonneg_right (hDχR_le x) (norm_nonneg _)))
      refine hC.trans ?_
      change eLpNorm ((R⁻¹ * max C_b2 0) • (v - u_η)) 2 (volume.restrict Ω) ≤ _
      rw [eLpNorm_const_smul]
      exact mul_le_mul_of_nonneg_right (by rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]) (by positivity)
    refine hE.trans ?_
    calc ENNReal.ofReal (R⁻¹ * max C_b2 0) * eLpNorm (v - u_η) 2 (volume.restrict Ω)
        ≤ ENNReal.ofReal (R⁻¹ * max C_b2 0) * ENNReal.ofReal eps :=
          mul_le_mul_of_nonneg_left hv_L2 (by positivity)
      _ = ENNReal.ofReal ((R⁻¹ * max C_b2 0) * eps) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  have hE_mem : MemLp err 2 (volume.restrict Ω) := memLp_fun_add hT1.1 hT2.1
  have hE_eLp : eLpNorm err 2 (volume.restrict Ω) ≤ ENNReal.ofReal ((1 + R⁻¹ * max C_b2 0) * eps) := by
    refine (eLpNorm_add_le hT1.1.aestronglyMeasurable hT2.1.aestronglyMeasurable one_le_two).trans ?_
    refine (add_le_add hT1.2 hT2.2).trans ?_
    rw [← ENNReal.ofReal_add heps (mul_nonneg (by positivity) heps)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  have hInd_ae : (fun x => fderiv ℝ φ x - D_η x) =ᵐ[volume.restrict halfSpace] Ω.indicator err := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [Set.indicator_of_mem hxΩ]; exact hSub_in x hxΩ
    · rw [Set.indicator_of_notMem hxΩ]; exact hSub_eq x hxΩ hx
  have hInd_mem : MemLp (Ω.indicator err) 2 (volume.restrict halfSpace) :=
    memLp_indicator_of_memLp_inter hOpenΩ.measurableSet inter_subset_left hE_mem
  refine ⟨hInd_mem.ae_eq hInd_ae.symm, ?_⟩
  rw [eLpNorm_congr_ae hInd_ae,
    eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume.restrict halfSpace) (p := 2) (f := err)
      hOpenΩ.measurableSet,
    Measure.restrict_restrict hOpenΩ.measurableSet, inter_eq_self_of_subset_left inter_subset_left]
  exact hE_eLp

private lemma halfSpace_strain_mom_limit {R : ℝ} (hR_pos : 0 < R)
    {S : Cartesian → Tensor} (hS_mem : MemLp S 2 (volume.restrict halfSpace))
    (hMom : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (S x) (fderiv ℝ ψ x) = 0)
    {u_η : Cartesian → Cartesian} {D_η : Cartesian → Tensor}
    (hWD_η : WeakDerivative volume (halfSpace ∩ ball 0 (3 * R)) u_η D_η)
    (hu_η_mem : MemLp u_η 2 (volume.restrict (halfSpace ∩ ball 0 (3 * R))))
    (hDη_mem : MemLp D_η 2 (volume.restrict (halfSpace ∩ ball 0 (3 * R))))
    (hu_out : ∀ x ∈ halfSpace ∩ ball 0 (3 * R), x ∉ closedBall (0 : Cartesian) (2 * R) → u_η x = 0)
    (hD_out : ∀ x ∈ halfSpace ∩ ball 0 (3 * R), x ∉ closedBall (0 : Cartesian) (2 * R) → D_η x = 0)
    (hu_zero_far : ∀ x, 2 * R ≤ ‖x‖ → u_η x = 0)
    (hD_zero_far : ∀ x, 2 * R ≤ ‖x‖ → D_η x = 0)
    (hInward : ∀ s ∈ Ioo 0 (R / 2), ∀ x ∈ closure (halfSpace ∩ ball 0 (3 * R)),
      x + s • basisVec3 2 ∈ (halfSpace ∩ ball 0 (3 * R)) ∪ (closedBall (0 : Cartesian) (2 * R))ᶜ) :
    ∫ x in halfSpace, frobeniusPairing (S x) (D_η x) = 0 := by
  let Ω : Set Cartesian := halfSpace ∩ ball (0 : Cartesian) (3 * R)
  let K : Set Cartesian := closedBall (0 : Cartesian) (2 * R)
  have hOpenΩ : IsOpen Ω := isOpen_halfSpace.inter isOpen_ball
  have hBddΩ : Bornology.IsBounded Ω := isBounded_ball.subset inter_subset_right
  have hClosK : IsClosed K := isClosed_closedBall
  let b2 : ContDiffBump (0 : Cartesian) := ⟨(5 / 2 : ℝ), (11 / 4 : ℝ), by norm_num, by norm_num⟩
  let χ_R : Cartesian → ℝ := fun y => b2 (R⁻¹ • y)
  have hχR_cd : ContDiff ℝ (⊤ : ℕ∞) χ_R := (b2.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul R⁻¹)
  have hApprox (m : ℕ) : ∃ v : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v ∧
      eLpNorm (v - u_η) 2 (volume.restrict Ω) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) ∧
      eLpNorm (fderiv ℝ v - D_η) 2 (volume.restrict Ω) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
    exists_smooth_approximation volume hOpenΩ hBddΩ hClosK hWD_η hu_η_mem hDη_mem hu_out hD_out
      (basisVec3 2) (by positivity) hInward (by positivity) ENNReal.ofReal_ne_top
  choose v_m hv_cd hv_supp hv_L2 hv_DL2 using hApprox
  let φ_m : ℕ → Cartesian → Cartesian := fun m x => χ_R x • v_m m x
  have hχ_one (x : Cartesian) (hx : ‖x‖ ≤ (5 / 2 : ℝ) * R) : χ_R x = 1 ∧ fderiv ℝ χ_R x = 0 := by
    have h1 : χ_R x = 1 := b2.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      change R⁻¹ * ‖x‖ ≤ 5 / 2
      rw [← div_eq_inv_mul, div_le_iff₀ hR_pos]
      linarith)
    have hFd : fderiv ℝ χ_R x = 0 := by
      by_cases hlt : ‖x‖ < (5 / 2 : ℝ) * R
      · have hEv : χ_R =ᶠ[𝓝 x] 1 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
          exact b2.one_of_mem_closedBall (by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
            change R⁻¹ * ‖y‖ ≤ 5 / 2
            rw [← div_eq_inv_mul, div_le_iff₀ hR_pos]
            linarith)
        exact hEv.fderiv_eq.trans (hasFDerivAt_const _ x).fderiv
      · have hxEq : ‖x‖ = (5 / 2 : ℝ) * R := le_antisymm hx (not_lt.mp hlt)
        have hLim : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • x) atTop (𝓝 x) := by
          have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          simpa using h1.smul_const x
        have hEv : ∀ᶠ n : ℕ in atTop, fderiv ℝ χ_R ((1 - 1 / ((n : ℝ) + 2)) • x) = 0 := by
          refine Eventually.of_forall fun n => ?_
          have hn_lt : ‖(1 - 1 / ((n : ℝ) + 2)) • x‖ < (5 / 2 : ℝ) * R := by
            have hPos1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
              have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
              linarith
            rw [norm_smul, Real.norm_of_nonneg hPos1, hxEq]
            have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            nlinarith
          have h0 : χ_R =ᶠ[𝓝 ((1 - 1 / ((n : ℝ) + 2)) • x)] 1 := by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hn_lt] with y hy
            exact b2.one_of_mem_closedBall (by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
              change R⁻¹ * ‖y‖ ≤ 5 / 2
              rw [← div_eq_inv_mul, div_le_iff₀ hR_pos]
              linarith)
          exact h0.fderiv_eq.trans (hasFDerivAt_const _ _).fderiv
        exact tendsto_nhds_unique ((hχR_cd.continuous_fderiv (by norm_num)).tendsto x |>.comp hLim)
          (tendsto_const_nhds.congr' (by filter_upwards [hEv] with n hn; exact hn.symm))
    exact ⟨h1, hFd⟩
  have hχ_zero (x : Cartesian) (hx : 3 * R ≤ ‖x‖) : χ_R x = 0 ∧ fderiv ℝ χ_R x = 0 := by
    have hEv : χ_R =ᶠ[𝓝 x] 0 := by
      have hgt : (11 / 4 : ℝ) * R < ‖x‖ := by linarith
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
      exact b2.zero_of_le_dist (by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        change 11 / 4 ≤ R⁻¹ * ‖y‖
        rw [← div_eq_inv_mul, le_div_iff₀ hR_pos]
        linarith)
    exact ⟨hEv.eq_of_nhds, hEv.fderiv_eq.trans (hasFDerivAt_const _ x).fderiv⟩
  obtain ⟨C_b2, hCb2⟩ := (isCompact_closedBall (0 : Cartesian) (11 / 4)).exists_bound_of_continuousOn
    ((b2.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by norm_num)).continuousOn
  have hCb2_all (y : Cartesian) : ‖fderiv ℝ b2 y‖ ≤ max C_b2 0 := by
    by_cases hy : ‖y‖ ≤ 11 / 4
    · exact (hCb2 y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_left _ _)
    · have hEv : (b2 : Cartesian → ℝ) =ᶠ[𝓝 y] (0 : Cartesian → ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hy)] with z hz
        exact b2.zero_of_le_dist (by simpa [dist_zero_right, b2] using hz.le)
      rw [hEv.fderiv_eq.trans (hasFDerivAt_const _ y).fderiv, norm_zero]
      exact le_max_right _ _
  have hDχR_le (x : Cartesian) : ‖fderiv ℝ χ_R x‖ ≤ R⁻¹ * max C_b2 0 := by
    rw [(hasFDerivAt_bump_scale b2 hR_pos x).fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
    exact mul_le_mul_of_nonneg_left (hCb2_all _) (inv_nonneg.mpr hR_pos.le)
  have hφ_cd (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ_m m) := hχR_cd.smul (hv_cd m)
  have hφ_supp (m : ℕ) : HasCompactSupport (φ_m m) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cartesian) (3 * R))
      fun x hx => by
        by_contra h
        rw [mem_closedBall_zero_iff, not_le] at h
        exact hx (by simp [φ_m, (hχ_zero x h.le).1])
  have hDiff_mem (m : ℕ) :
      MemLp (fun x => fderiv ℝ (φ_m m) x - D_η x) 2 (volume.restrict halfSpace) ∧
        eLpNorm (fun x => fderiv ℝ (φ_m m) x - D_η x) 2 (volume.restrict halfSpace) ≤
          ENNReal.ofReal ((1 + R⁻¹ * max C_b2 0) * (1 / ((m : ℝ) + 1))) :=
    halfSpace_strain_diff_mem hR_pos (le_max_right C_b2 0) hχR_cd
      (fun x => ⟨b2.nonneg, b2.le_one⟩) hDχR_le hχ_one hχ_zero (hv_cd m) (hv_supp m)
      hu_η_mem hDη_mem hu_zero_far hD_zero_far (by positivity) (hv_L2 m).le (hv_DL2 m).le
  have hDη_mem_half : MemLp D_η 2 (volume.restrict halfSpace) := by
    have hAe : D_η =ᵐ[volume.restrict halfSpace] Ω.indicator D_η := by
      filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hxH
      by_cases hxΩ : x ∈ Ω
      · rw [Set.indicator_of_mem hxΩ]
      · rw [Set.indicator_of_notMem hxΩ]
        have hxOut : 3 * R ≤ ‖x‖ := by
          by_contra hlt
          exact hxΩ ⟨hxH, mem_ball_zero_iff.mpr (not_le.mp hlt)⟩
        have h2R : 2 * R ≤ ‖x‖ := by linarith
        simp [hD_zero_far x h2R]
    exact (memLp_indicator_of_memLp_inter hOpenΩ.measurableSet inter_subset_left hDη_mem).ae_eq hAe.symm
  have hφ_mem (m : ℕ) : MemLp (fderiv ℝ (φ_m m)) 2 (volume.restrict halfSpace) := by
    have hEq : fderiv ℝ (φ_m m) = fun x => (fderiv ℝ (φ_m m) x - D_η x) + D_η x := by
      ext x v; simp
    rw [hEq]
    exact memLp_fun_add (hDiff_mem m).1 hDη_mem_half
  have hTendsto_0 : Tendsto (fun m : ℕ => ∫ x in halfSpace, frobeniusPairing (S x) (fderiv ℝ (φ_m m) x))
      atTop (𝓝 (∫ x in halfSpace, frobeniusPairing (S x) (D_η x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hBound (m : ℕ) : ‖(∫ x in halfSpace, frobeniusPairing (S x) (fderiv ℝ (φ_m m) x)) -
        ∫ x in halfSpace, frobeniusPairing (S x) (D_η x)‖ ≤
        3 * (eLpNorm S 2 (volume.restrict halfSpace)).toReal *
          ((1 + R⁻¹ * max C_b2 0) * (1 / ((m : ℝ) + 1))) := by
      have h1 := integrable_frobeniusPairing_of_memLp hS_mem (hφ_mem m)
      have h2 := integrable_frobeniusPairing_of_memLp hS_mem hDη_mem_half
      have h3 := integrable_frobeniusPairing_of_memLp hS_mem (hDiff_mem m).1
      rw [Real.norm_eq_abs, ← integral_sub h1.1 h2.1]
      have hLin : (fun x => frobeniusPairing (S x) (fderiv ℝ (φ_m m) x) - frobeniusPairing (S x) (D_η x)) =
          fun x => frobeniusPairing (S x) (fderiv ℝ (φ_m m) x - D_η x) := by
        ext x
        simp only [frobeniusPairing, sub_apply, inner_sub_right, Finset.sum_sub_distrib]
      rw [hLin]
      refine h3.2.trans ?_
      have hLeR : (eLpNorm (fun x => fderiv ℝ (φ_m m) x - D_η x) 2 (volume.restrict halfSpace)).toReal ≤
          (1 + R⁻¹ * max C_b2 0) * (1 / ((m : ℝ) + 1)) := by
        have hT := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hDiff_mem m).2
        rwa [ENNReal.toReal_ofReal (by positivity)] at hT
      exact mul_le_mul_of_nonneg_left hLeR (by positivity)
    refine squeeze_zero (fun _ => norm_nonneg _) hBound ?_
    have hDiv0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ((hDiv0.const_mul (1 + R⁻¹ * max C_b2 0)).const_mul
      (3 * (eLpNorm S 2 (volume.restrict halfSpace)).toReal))
  have hConst0 : (fun m : ℕ => ∫ x in halfSpace, frobeniusPairing (S x) (fderiv ℝ (φ_m m) x)) = fun _ => 0 := by
    ext m; exact hMom (φ_m m) (hφ_cd m) (hφ_supp m)
  rw [hConst0] at hTendsto_0
  exact tendsto_nhds_unique hTendsto_0 tendsto_const_nhds

private lemma halfSpace_strain_step {η : ℝ} (hη : 0 < η)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    (hWD : WeakDerivative volume halfSpace u G)
    (hDiv : ∀ᵐ x ∂volume.restrict halfSpace, divergenceOf (G x) = 0)
    (hMom : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p x) (G x)) (fderiv ℝ ψ x) = 0)
    (hG2 : MemLp G 2 (volume.restrict halfSpace))
    (hp2 : MemLp p 2 (volume.restrict halfSpace))
    (hLoc2 : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)))
    {R : ℝ} (hR_pos : 0 < R) :
    ∫ x in halfSpace, 2 * η * halfSpaceEnergyCutBump (R⁻¹ • x) * strainDensity (G x) =
      - ∫ x in halfSpace, frobeniusPairing (stress η (p x) (G x))
        ((fderiv ℝ (fun y => halfSpaceEnergyCutBump (R⁻¹ • y)) x).smulRight (u x)) := by
    let b1 : ContDiffBump (0 : Cartesian) := halfSpaceEnergyCutBump
    obtain ⟨C_b1, hCb1⟩ := (isCompact_closedBall (0 : Cartesian) 2).exists_bound_of_continuousOn
      ((b1.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by norm_num)).continuousOn
    have hCb1_all (y : Cartesian) : ‖fderiv ℝ b1 y‖ ≤ max C_b1 0 := by
      by_cases hy : ‖y‖ ≤ 2
      · exact (hCb1 y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_left _ _)
      · have hEv : (b1 : Cartesian → ℝ) =ᶠ[𝓝 y] (0 : Cartesian → ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hy)] with z hz
          exact b1.zero_of_le_dist (by simpa [dist_zero_right, b1, halfSpaceEnergyCutBump] using hz.le)
        have h0 : fderiv ℝ b1 y = 0 := hEv.fderiv_eq.trans (hasFDerivAt_const _ y).fderiv
        rw [h0, norm_zero]
        exact le_max_right _ _
    let C_grad := max C_b1 0
    let η_R : Cartesian → ℝ := fun y => b1 (R⁻¹ • y)
    have hηR_cd : ContDiff ℝ (⊤ : ℕ∞) η_R := (b1.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul R⁻¹)
    let Ω : Set Cartesian := halfSpace ∩ ball (0 : Cartesian) (3 * R)
    let K : Set Cartesian := closedBall (0 : Cartesian) (2 * R)
    have hOpenΩ : IsOpen Ω := isOpen_halfSpace.inter isOpen_ball
    let u_η : Cartesian → Cartesian := fun x => η_R x • u x
    let D_η : Cartesian → Tensor := fun x => η_R x • G x + (fderiv ℝ η_R x).smulRight (u x)
    have hWD_Ω : WeakDerivative volume Ω u G := by
      intro e ψ hψ_cd hψ_supp hψ_sub
      have hSub : tsupport ψ ⊆ halfSpace := hψ_sub.trans inter_subset_left
      have hEq1 : ∫ x in Ω, fderiv ℝ ψ x e • u x = ∫ x in halfSpace, fderiv ℝ ψ x e • u x := by
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_halfSpace inter_subset_left
          fun x ⟨_, hxΩ⟩ => ?_).symm
        have hxNot : x ∉ tsupport ψ := fun hm => hxΩ (hψ_sub hm)
        have h0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxNot
        have hFd : fderiv ℝ ψ x = 0 := h0.fderiv_eq.trans (hasFDerivAt_const _ x).fderiv
        simp [hFd]
      have hEq2 : ∫ x in Ω, ψ x • G x e = ∫ x in halfSpace, ψ x • G x e := by
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_halfSpace inter_subset_left
          fun x ⟨_, hxΩ⟩ => ?_).symm
        have hxNot : x ∉ tsupport ψ := fun hm => hxΩ (hψ_sub hm)
        simp [image_eq_zero_of_notMem_tsupport hxNot]
      rw [hEq1, hEq2]
      exact hWD e ψ hψ_cd hψ_supp hSub
    have hu_Ω : MemLp u 2 (volume.restrict Ω) := hLoc2 (3 * R) (by positivity)
    have hG_Ω : MemLp G 2 (volume.restrict Ω) := hG2.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hWD_η : WeakDerivative volume Ω u_η D_η :=
      weakDerivative_smul_scalar hOpenΩ hWD_Ω hu_Ω hG_Ω hηR_cd
    have hηR_le : ∀ x, ‖η_R x‖ ≤ 1 := fun x => by
      rw [Real.norm_of_nonneg b1.nonneg]; exact b1.le_one
    have hDηR_le : ∀ x, ‖fderiv ℝ η_R x‖ ≤ R⁻¹ * C_grad := fun x => by
      rw [(hasFDerivAt_bump_scale b1 hR_pos x).fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      exact mul_le_mul_of_nonneg_left (hCb1_all _) (inv_nonneg.mpr hR_pos.le)
    have hu_η_mem : MemLp u_η 2 (volume.restrict Ω) := by
      refine hu_Ω.of_le_mul (c := 1) (hηR_cd.continuous.aestronglyMeasurable.smul hu_Ω.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Real.norm_of_nonneg b1.nonneg]
      exact mul_le_mul_of_nonneg_right b1.le_one (norm_nonneg _)
    have hDη_mem : MemLp D_η 2 (volume.restrict Ω) := by
      have h1 : MemLp (fun x => η_R x • G x) 2 (volume.restrict Ω) := by
        refine hG_Ω.of_le_mul (c := 1) (hηR_cd.continuous.aestronglyMeasurable.smul hG_Ω.aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [norm_smul, Real.norm_of_nonneg b1.nonneg]
        exact mul_le_mul_of_nonneg_right b1.le_one (norm_nonneg _)
      have h2 : MemLp (fun x => (fderiv ℝ η_R x).smulRight (u x)) 2 (volume.restrict Ω) :=
        smulRight_memLp (by positivity) (hηR_cd.continuous_fderiv (by norm_num)) hDηR_le hu_Ω
      exact memLp_fun_add h1 h2
    have hη_zero : ∀ x, 2 * R ≤ ‖x‖ → η_R x = 0 ∧ fderiv ℝ η_R x = 0 := by
      intro x hx
      have hOut : b1.rOut ≤ dist (R⁻¹ • x) 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        change 2 ≤ R⁻¹ * ‖x‖
        rw [← div_eq_inv_mul, le_div_iff₀ hR_pos]
        linarith
      have hz := b1.zero_of_le_dist hOut
      have hFd : fderiv ℝ η_R x = 0 := by
        by_cases hgt : 2 * R < ‖x‖
        · have hEv : η_R =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
            exact b1.zero_of_le_dist (by
              rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
              change 2 ≤ R⁻¹ * ‖y‖
              rw [← div_eq_inv_mul, le_div_iff₀ hR_pos]
              linarith)
          exact hEv.fderiv_eq.trans (hasFDerivAt_const _ x).fderiv
        · have hxEq : ‖x‖ = 2 * R := le_antisymm (not_lt.mp hgt) hx
          have hLim : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • x) atTop (𝓝 x) := by
            have h1 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
              tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            simpa using h1.smul_const x
          have hEv : ∀ᶠ n : ℕ in atTop, fderiv ℝ η_R ((1 + 1 / ((n : ℝ) + 1)) • x) = 0 := by
            refine Eventually.of_forall fun n => ?_
            have hn_gt : 2 * R < ‖(1 + 1 / ((n : ℝ) + 1)) • x‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), hxEq]
              have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              nlinarith
            have h0 : η_R =ᶠ[𝓝 ((1 + 1 / ((n : ℝ) + 1)) • x)] 0 := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hn_gt] with y hy
              exact b1.zero_of_le_dist (by
                rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
                change 2 ≤ R⁻¹ * ‖y‖
                rw [← div_eq_inv_mul, le_div_iff₀ hR_pos]
                linarith)
            exact h0.fderiv_eq.trans (hasFDerivAt_const _ _).fderiv
          exact tendsto_nhds_unique ((hηR_cd.continuous_fderiv (by norm_num)).tendsto x |>.comp hLim)
            (tendsto_const_nhds.congr' (by filter_upwards [hEv] with n hn; exact hn.symm))
      exact ⟨hz, hFd⟩
    have hu_out : ∀ x ∈ Ω, x ∉ K → u_η x = 0 := fun x _ hx => by
      have hgt : 2 * R < ‖x‖ := by simpa [K, mem_closedBall_zero_iff] using hx
      simp [u_η, (hη_zero x hgt.le).1]
    have hD_out : ∀ x ∈ Ω, x ∉ K → D_η x = 0 := fun x _ hx => by
      have hgt : 2 * R < ‖x‖ := by simpa [K, mem_closedBall_zero_iff] using hx
      ext v
      simp [D_η, (hη_zero x hgt.le).1, (hη_zero x hgt.le).2]
    have hInward : ∀ s ∈ Ioo 0 (R / 2), ∀ x ∈ closure Ω, x + s • basisVec3 2 ∈ Ω ∪ Kᶜ := by
      intro s hs x hx
      have hClos_sub : closure Ω ⊆ closedHalfSpace ∩ closedBall (0 : Cartesian) (3 * R) :=
        closure_minimal (fun y hy => ⟨halfSpace_subset_closedHalfSpace hy.1, ball_subset_closedBall hy.2⟩)
          ((isClosed_le continuous_const (coordProjCLM 2).continuous).inter isClosed_closedBall)
      obtain ⟨hxHalf, hxBall⟩ := hClos_sub hx
      by_cases hxSmall : ‖x‖ ≤ (5 / 2 : ℝ) * R
      · left
        refine ⟨?_, ?_⟩
        · change 0 < (x + s • basisVec3 2).ofLp 2
          have hx0 : 0 ≤ x.ofLp 2 := hxHalf
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec3, PiLp.single_apply]
          norm_num
          linarith [hs.1]
        · rw [mem_ball_zero_iff]
          calc ‖x + s • basisVec3 2‖ ≤ ‖x‖ + ‖s • basisVec3 2‖ := norm_add_le _ _
            _ = ‖x‖ + s := by
                rw [norm_smul, Real.norm_of_nonneg hs.1.le,
                  show ‖basisVec3 2‖ = 1 by simp [basisVec3], mul_one]
            _ < 3 * R := by linarith [hs.2]
      · right
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        have hxBig : (5 / 2 : ℝ) * R < ‖x‖ := not_le.mp hxSmall
        have hSub : ‖x‖ - s ≤ ‖x + s • basisVec3 2‖ := by
          have := norm_sub_le (x + s • basisVec3 2) (s • basisVec3 2)
          simpa [norm_smul, Real.norm_of_nonneg hs.1.le, show ‖basisVec3 2‖ = 1 by simp [basisVec3]] using this
        linarith [hs.2]
    have hMom_limit : ∫ x in halfSpace, frobeniusPairing (stress η (p x) (G x)) (D_η x) = 0 :=
      halfSpace_strain_mom_limit hR_pos (memLp_stress hp2 hG2) hMom hWD_η hu_η_mem hDη_mem
        hu_out hD_out (fun x hx => by simp [u_η, (hη_zero x hx).1])
        (fun x hx => by ext v; simp [D_η, (hη_zero x hx).1, (hη_zero x hx).2]) hInward
    have hPair_eq : ∀ᵐ x ∂volume.restrict halfSpace,
        frobeniusPairing (stress η (p x) (G x)) (D_η x) =
          2 * η * η_R x * strainDensity (G x) +
            frobeniusPairing (stress η (p x) (G x)) ((fderiv ℝ η_R x).smulRight (u x)) := by
      filter_upwards [hDiv] with x hxDiv
      simp only [D_η, frobeniusPairing, add_apply, smul_apply, inner_add_right, real_inner_smul_right,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have hSt : frobeniusPairing (stress η (p x) (G x)) (G x) = 2 * η * strainDensity (G x) := by
        have hScale : stress η (p x) (G x) = η • stress 1 (p x / η) (G x) := by
          ext v
          simp only [stress, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_add,
            smul_smul, neg_smul, mul_neg, mul_div_cancel₀ _ hη.ne', mul_one, mul_comm η 2]
        rw [hScale, show frobeniusPairing (η • stress 1 (p x / η) (G x)) (G x) =
            η * frobeniusPairing (stress 1 (p x / η) (G x)) (G x) by
          simp [frobeniusPairing, inner_smul_left, Finset.mul_sum],
          stress_pairing_velocityGradient, hxDiv, mul_zero, sub_zero]
        ring
      change η_R x * frobeniusPairing (stress η (p x) (G x)) (G x) + _ = _
      rw [hSt]
      ring
    have hInt_st : Integrable (fun x => 2 * η * η_R x * strainDensity (G x)) (volume.restrict halfSpace) := by
      have hBd : Integrable (fun x => (6 * η) * ‖G x‖ ^ 2) (volume.restrict halfSpace) := by
        simpa using (hG2.norm.integrable_sq).const_mul (6 * η)
      have hStrain_meas : AEStronglyMeasurable (fun x => strainDensity (G x)) (volume.restrict halfSpace) := by
        change AEStronglyMeasurable (fun x => ∑ j : Fin 3, ‖strain (G x) (basisVec3 j)‖ ^ 2)
          (volume.restrict halfSpace)
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
        exact ((ContinuousLinearMap.apply ℝ Cartesian (basisVec3 j)).continuous.comp_aestronglyMeasurable
          (strainCLM.continuous.comp_aestronglyMeasurable hG2.aestronglyMeasurable)).norm.pow 2
      have hMeas : AEStronglyMeasurable (fun x => 2 * η * η_R x * strainDensity (G x)) (volume.restrict halfSpace) :=
        ((hηR_cd.continuous.aestronglyMeasurable.const_mul (2 * η))).mul hStrain_meas
      refine hBd.mono hMeas (Eventually.of_forall fun x => ?_)
      have hSd_nn : 0 ≤ strainDensity (G x) := strainDensity_nonneg (G x)
      have hStrain_op : ‖strain (G x)‖ ≤ ‖G x‖ := by
        calc ‖strain (G x)‖ = (1 / 2 : ℝ) * ‖G x + ContinuousLinearMap.adjoint (G x)‖ := by
              rw [strain, norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ ≤ (1 / 2 : ℝ) * (‖G x‖ + ‖ContinuousLinearMap.adjoint (G x)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
          _ = ‖G x‖ := by
              rw [(ContinuousLinearMap.adjoint : Tensor ≃ₗᵢ[ℝ] Tensor).norm_map (G x)]; ring
      have hSd_le : strainDensity (G x) ≤ 3 * ‖G x‖ ^ 2 := by
        rw [strainDensity]
        calc ∑ j : Fin 3, ‖strain (G x) (basisVec3 j)‖ ^ 2 ≤ ∑ _ : Fin 3, ‖G x‖ ^ 2 :=
              Finset.sum_le_sum fun j _ => by
                have hCol : ‖strain (G x) (basisVec3 j)‖ ≤ ‖G x‖ :=
                  ((strain (G x)).le_opNorm (basisVec3 j)).trans
                    (by rw [show ‖basisVec3 j‖ = 1 by simp [basisVec3], mul_one]; exact hStrain_op)
                exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hCol
          _ = 3 * ‖G x‖ ^ 2 := by simp
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) b1.nonneg) hSd_nn),
        Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
      have h1 : 2 * η * η_R x * strainDensity (G x) ≤ 2 * η * 1 * (3 * ‖G x‖ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left b1.le_one (by positivity)) hSd_le hSd_nn (by positivity)
      linarith
    have hInt_tail : Integrable (fun x => frobeniusPairing (stress η (p x) (G x))
        ((fderiv ℝ η_R x).smulRight (u x))) (volume.restrict halfSpace) := by
      let S : Cartesian → Tensor := fun x => stress η (p x) (G x)
      have hS_mem : MemLp S 2 (volume.restrict halfSpace) := memLp_stress hp2 hG2
      have hT_mem_Ω : MemLp (fun x => (fderiv ℝ η_R x).smulRight (u x)) 2 (volume.restrict Ω) :=
        smulRight_memLp (C := R⁻¹ * C_grad) (by positivity)
          (hηR_cd.continuous_fderiv (by norm_num)) hDηR_le hu_Ω
      have hT_mem : MemLp (fun x => (fderiv ℝ η_R x).smulRight (u x)) 2 (volume.restrict halfSpace) := by
        have hAe : (fun x => (fderiv ℝ η_R x).smulRight (u x)) =ᵐ[volume.restrict halfSpace]
            Ω.indicator (fun x => (fderiv ℝ η_R x).smulRight (u x)) := by
          filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hxH
          by_cases hxΩ : x ∈ Ω
          · rw [Set.indicator_of_mem hxΩ]
          · rw [Set.indicator_of_notMem hxΩ]
            have hxOut : 3 * R ≤ ‖x‖ := by
              by_contra hlt; exact hxΩ ⟨hxH, mem_ball_zero_iff.mpr (not_le.mp hlt)⟩
            have h2R : 2 * R ≤ ‖x‖ := by linarith
            simp [(hη_zero x h2R).2]
        exact (memLp_indicator_of_memLp_inter hOpenΩ.measurableSet inter_subset_left hT_mem_Ω).ae_eq hAe.symm
      exact (integrable_frobeniusPairing_of_memLp hS_mem hT_mem).1
    have hSum_int := hInt_st.add hInt_tail
    have hEq_int : ∫ x in halfSpace, frobeniusPairing (stress η (p x) (G x)) (D_η x) =
        (∫ x in halfSpace, 2 * η * η_R x * strainDensity (G x)) +
          ∫ x in halfSpace, frobeniusPairing (stress η (p x) (G x)) ((fderiv ℝ η_R x).smulRight (u x)) := by
      rw [← integral_add hInt_st hInt_tail]
      exact integral_congr_ae hPair_eq
    rw [hMom_limit] at hEq_int
    linarith

lemma halfSpace_strain_zero_of_homog {η : ℝ} (hη : 0 < η)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    (hWD : WeakDerivative volume halfSpace u G)
    (hDiv : ∀ᵐ x ∂volume.restrict halfSpace, divergenceOf (G x) = 0)
    (hMom : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p x) (G x)) (fderiv ℝ ψ x) = 0)
    (hG2 : MemLp G 2 (volume.restrict halfSpace))
    (hp2 : MemLp p 2 (volume.restrict halfSpace))
    (hLoc2 : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)))
    (hFar6 : ∃ r₀ : ℝ, 0 < r₀ ∧ MemLp u 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₀))) :
    ∀ᵐ x ∂volume.restrict halfSpace, strain (G x) = 0 := by
  obtain ⟨r₀, hr₀_pos, hu6⟩ := hFar6
  let b1 : ContDiffBump (0 : Cartesian) := halfSpaceEnergyCutBump
  obtain ⟨C_b1, hCb1⟩ := (isCompact_closedBall (0 : Cartesian) 2).exists_bound_of_continuousOn
    ((b1.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by norm_num)).continuousOn
  have hCb1_all (y : Cartesian) : ‖fderiv ℝ b1 y‖ ≤ max C_b1 0 := by
    by_cases hy : ‖y‖ ≤ 2
    · exact (hCb1 y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_left _ _)
    · have hEv : (b1 : Cartesian → ℝ) =ᶠ[𝓝 y] (0 : Cartesian → ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hy)] with z hz
        exact b1.zero_of_le_dist (by simpa [dist_zero_right, b1, halfSpaceEnergyCutBump] using hz.le)
      have h0 : fderiv ℝ b1 y = 0 := hEv.fderiv_eq.trans (hasFDerivAt_const _ y).fderiv
      rw [h0, norm_zero]
      exact le_max_right _ _
  let C_grad := max C_b1 0
  have hStrain_step (R : ℝ) (hR_gt : max r₀ 1 < R) :
      ∫ x in halfSpace, 2 * η * b1 (R⁻¹ • x) * strainDensity (G x) =
        - ∫ x in halfSpace, frobeniusPairing (stress η (p x) (G x))
          ((fderiv ℝ (fun y => b1 (R⁻¹ • y)) x).smulRight (u x)) :=
    halfSpace_strain_step hη hWD hDiv hMom hG2 hp2 hLoc2
      ((lt_of_le_of_lt (le_max_right r₀ 1) hR_gt).trans_le' zero_le_one)
  have hS_mem : MemLp (fun x => stress η (p x) (G x)) 2 (volume.restrict halfSpace) :=
    memLp_stress hp2 hG2
  have hTail_tendsto : Tendsto (fun R : ℝ =>
      ∫ x in halfSpace, frobeniusPairing (stress η (p x) (G x))
        ((fderiv ℝ (fun y => b1 (R⁻¹ • y)) x).smulRight (u x))) atTop (𝓝 0) := by
    let M_u6 : ℝ := (eLpNorm u 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₀))).toReal
    let V1 : ℝ := volume.real (ball (0 : Cartesian) 1)
    let C_u : ℝ := 2 * V1 ^ (1 / 3 : ℝ)
    have hCu_nn : 0 ≤ C_u := by positivity
    let R_n (R : ℝ) : Set Cartesian := halfSpace ∩ (ball (0 : Cartesian) (2 * R) \ ball (0 : Cartesian) R)
    have hTail_bound (R : ℝ) (hR_gt : max r₀ 1 < R) :
        ‖∫ x in halfSpace, frobeniusPairing (stress η (p x) (G x))
          ((fderiv ℝ (fun y => b1 (R⁻¹ • y)) x).smulRight (u x))‖ ≤
          3 * C_grad * (M_u6 * C_u) *
            (eLpNorm (fun x => stress η (p x) (G x)) 2 (volume.restrict (R_n R))).toReal := by
      have hR_pos : 0 < R := (lt_of_le_of_lt (le_max_right r₀ 1) hR_gt).trans_le' zero_le_one
      have hR_r0 : r₀ < R := lt_of_le_of_lt (le_max_left r₀ 1) hR_gt
      have hRn_meas : MeasurableSet (R_n R) :=
        measurableSet_halfSpace.inter (measurableSet_ball.diff measurableSet_ball)
      have hRn_sub_half : R_n R ⊆ halfSpace := inter_subset_left
      have hRn_sub_far : R_n R ⊆ halfSpace \ ball (0 : Cartesian) r₀ := fun x hx =>
        ⟨hx.1, fun hbr0 => hx.2.2 (ball_subset_ball hR_r0.le hbr0)⟩
      have hη_supp_ann : ∀ x ∈ halfSpace, x ∉ R_n R →
          fderiv ℝ (fun y => b1 (R⁻¹ • y)) x = 0 := by
        intro x hxH hxRn
        by_cases hlt : ‖x‖ < R
        · have hEv : (fun y => b1 (R⁻¹ • y)) =ᶠ[𝓝 x] 1 := by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
            exact b1.one_of_mem_closedBall (by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
              change R⁻¹ * ‖y‖ ≤ 1
              rw [← div_eq_inv_mul, div_le_one hR_pos]
              exact hy.le)
          exact hEv.fderiv_eq.trans (hasFDerivAt_const _ x).fderiv
        · have h2R : 2 * R ≤ ‖x‖ := by
            by_contra hlt2
            exact hxRn ⟨hxH, mem_ball_zero_iff.mpr (not_le.mp hlt2),
              by simpa [mem_ball_zero_iff] using not_lt.mp hlt⟩
          have hEv : ∀ y, 2 * R < ‖y‖ → b1 (R⁻¹ • y) = 0 := fun y hy => b1.zero_of_le_dist (by
            rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
            change 2 ≤ R⁻¹ * ‖y‖
            rw [← div_eq_inv_mul, le_div_iff₀ hR_pos]; linarith)
          by_cases hgt : 2 * R < ‖x‖
          · have h0 : (fun y => b1 (R⁻¹ • y)) =ᶠ[𝓝 x] 0 := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
              exact hEv y hy
            exact h0.fderiv_eq.trans (hasFDerivAt_const _ x).fderiv
          · have hxEq : ‖x‖ = 2 * R := le_antisymm (not_lt.mp hgt) h2R
            have hLim : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • x) atTop (𝓝 x) := by
              have h1 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
                tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              simpa using h1.smul_const x
            have hEv2 : ∀ᶠ n : ℕ in atTop, fderiv ℝ (fun y => b1 (R⁻¹ • y)) ((1 + 1 / ((n : ℝ) + 1)) • x) = 0 := by
              refine Eventually.of_forall fun n => ?_
              have hn_gt : 2 * R < ‖(1 + 1 / ((n : ℝ) + 1)) • x‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by positivity), hxEq]
                have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                nlinarith
              have h0 : (fun y => b1 (R⁻¹ • y)) =ᶠ[𝓝 ((1 + 1 / ((n : ℝ) + 1)) • x)] 0 := by
                filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hn_gt] with y hy
                exact hEv y hy
              exact h0.fderiv_eq.trans (hasFDerivAt_const _ _).fderiv
            exact tendsto_nhds_unique ((((b1.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul R⁻¹)).continuous_fderiv
              (by norm_num)).tendsto x |>.comp hLim)
              (tendsto_const_nhds.congr' (by filter_upwards [hEv2] with n hn; exact hn.symm))
      have hInt_ann : ∫ x in halfSpace, frobeniusPairing (stress η (p x) (G x))
          ((fderiv ℝ (fun y => b1 (R⁻¹ • y)) x).smulRight (u x)) =
          ∫ x in R_n R, frobeniusPairing (stress η (p x) (G x))
            ((fderiv ℝ (fun y => b1 (R⁻¹ • y)) x).smulRight (u x)) := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_halfSpace hRn_sub_half
          fun x ⟨hxH, hxN⟩ => ?_
        simp [hη_supp_ann x hxH hxN, frobeniusPairing]
      rw [hInt_ann, Real.norm_eq_abs]
      have hS_rn : MemLp (fun x => stress η (p x) (G x)) 2 (volume.restrict (R_n R)) :=
        hS_mem.mono_measure (Measure.restrict_mono hRn_sub_half le_rfl)
      have hu_rn6 : MemLp u 6 (volume.restrict (R_n R)) :=
        hu6.mono_measure (Measure.restrict_mono hRn_sub_far le_rfl)
      have hVol_rn_lt : volume (R_n R) < ⊤ :=
        (measure_mono (inter_subset_right.trans Set.sdiff_subset)).trans_lt measure_ball_lt_top
      have hu_rn2 : MemLp u 2 (volume.restrict (R_n R)) := by
        have : IsFiniteMeasure (volume.restrict (R_n R)) := ⟨by rw [Measure.restrict_apply_univ]; exact hVol_rn_lt⟩
        exact hu_rn6.mono_exponent (by norm_num)
      have hT_rn : MemLp (fun x => (fderiv ℝ (fun y => b1 (R⁻¹ • y)) x).smulRight (u x)) 2 (volume.restrict (R_n R)) := by
        refine smulRight_memLp (C := R⁻¹ * C_grad) (by positivity)
          (((b1.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul R⁻¹)).continuous_fderiv
            (by norm_num)) (fun x => ?_) hu_rn2
        rw [(hasFDerivAt_bump_scale b1 hR_pos x).fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        exact mul_le_mul_of_nonneg_left (hCb1_all _) (inv_nonneg.mpr hR_pos.le)
      have hHold1 := (integrable_frobeniusPairing_of_memLp hS_rn hT_rn).2
      have hT_eLp_le : (eLpNorm (fun x => (fderiv ℝ (fun y => b1 (R⁻¹ • y)) x).smulRight (u x))
          2 (volume.restrict (R_n R))).toReal ≤ R⁻¹ * C_grad * (eLpNorm u 2 (volume.restrict (R_n R))).toReal := by
        have hE : eLpNorm (fun x => (fderiv ℝ (fun y => b1 (R⁻¹ • y)) x).smulRight (u x))
            2 (volume.restrict (R_n R)) ≤
            ENNReal.ofReal (R⁻¹ * C_grad) * eLpNorm u 2 (volume.restrict (R_n R)) := by
          have hC : eLpNorm (fun x => (fderiv ℝ (fun y => b1 (R⁻¹ • y)) x).smulRight (u x))
              2 (volume.restrict (R_n R)) ≤
              eLpNorm (fun x => (R⁻¹ * C_grad) • u x) 2 (volume.restrict (R_n R)) := by
            refine eLpNorm_mono_enorm fun x => ?_
            rw [← ofReal_norm, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
              have hD : ‖fderiv ℝ (fun y => b1 (R⁻¹ • y)) x‖ ≤ R⁻¹ * C_grad := by
                rw [(hasFDerivAt_bump_scale b1 hR_pos x).fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
                exact mul_le_mul_of_nonneg_left (hCb1_all _) (inv_nonneg.mpr hR_pos.le)
              exact (norm_smulRight_le _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _)))
          refine hC.trans ?_
          change eLpNorm ((R⁻¹ * C_grad) • u) 2 (volume.restrict (R_n R)) ≤ _
          rw [eLpNorm_const_smul]
          exact mul_le_mul_of_nonneg_right (by rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]) (by positivity)
        have hTR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu_rn2.eLpNorm_lt_top.ne) hE
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hTR
      have hu2_le_u6 : (eLpNorm u 2 (volume.restrict (R_n R))).toReal ≤ R * (M_u6 * C_u) := by
        have hVol_le : volume (R_n R) ≤ ENNReal.ofReal ((2 * R) ^ 3 * V1) := by
          refine (measure_mono (inter_subset_right.trans Set.sdiff_subset)).trans ?_
          rw [Measure.addHaar_ball volume (0 : Cartesian) (r := 2 * R) (by positivity),
            finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
            ← ENNReal.ofReal_mul (by positivity)]
          exact le_rfl
        have hConj : (3 : ℝ).HolderConjugate (3 / 2 : ℝ) := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
        have hL := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (R_n R)) hConj
          ((hu_rn6.aestronglyMeasurable.enorm).pow_const 2)
          (aemeasurable_const : AEMeasurable (fun _ : Cartesian => (1 : ℝ≥0∞)) (volume.restrict (R_n R)))
        have hL6 : (∫⁻ x in R_n R, (‖u x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) =
            (eLpNorm u 6 (volume.restrict (R_n R))) ^ (2 : ℝ) := by
          have hP : (fun x => (‖u x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) = fun x => ‖u x‖ₑ ^ (6 : ℝ) := by
            ext x; rw [← ENNReal.rpow_mul]; norm_num
          rw [hP, eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (6 : ℝ≥0∞)) (by norm_num) (by norm_num),
            ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
          norm_num
        have hLvol : (∫⁻ _ in R_n R, (1 : ℝ≥0∞) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) =
            (volume (R_n R)) ^ (2 / 3 : ℝ) := by simp
        have hE2_le : eLpNorm u 2 (volume.restrict (R_n R)) ≤
            eLpNorm u 6 (volume.restrict (R_n R)) * (volume (R_n R)) ^ (1 / 3 : ℝ) := by
          have hL2 : ∫⁻ x in R_n R, ‖u x‖ₑ ^ (2 : ℝ) ≤
              (eLpNorm u 6 (volume.restrict (R_n R))) ^ (2 : ℝ) * (volume (R_n R)) ^ (2 / 3 : ℝ) := by
            have hL' : ∫⁻ x in R_n R, ‖u x‖ₑ ^ (2 : ℝ) ≤
                (∫⁻ x in R_n R, (‖u x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) *
                  (∫⁻ _ in R_n R, (1 : ℝ≥0∞) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
              simpa [one_div, show ((3 / 2 : ℝ)⁻¹) = 2 / 3 by norm_num] using hL
            rw [hL6, hLvol] at hL'
            exact hL'
          have hRpow := ENNReal.rpow_le_rpow hL2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num),
            ENNReal.toReal_ofNat]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num,
            show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num, ENNReal.rpow_one] at hRpow
          exact hRpow
        have hVol_pow : (volume (R_n R)) ^ (1 / 3 : ℝ) ≤ ENNReal.ofReal (R * C_u) := by
          calc (volume (R_n R)) ^ (1 / 3 : ℝ)
              ≤ (ENNReal.ofReal ((2 * R) ^ 3 * V1)) ^ (1 / 3 : ℝ) := ENNReal.rpow_le_rpow hVol_le (by norm_num)
            _ = ENNReal.ofReal (((2 * R) ^ 3 * V1) ^ (1 / 3 : ℝ)) :=
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
            _ = ENNReal.ofReal (R * C_u) := by
                congr 1
                dsimp only [V1, C_u, Measure.real]
                rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
                  ← Real.rpow_natCast (2 * R) 3, ← Real.rpow_mul (by positivity)]
                norm_num
                ring
        have hU6_mono : eLpNorm u 6 (volume.restrict (R_n R)) ≤
            eLpNorm u 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₀)) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hRn_sub_far le_rfl)
        have hProd : eLpNorm u 2 (volume.restrict (R_n R)) ≤
            eLpNorm u 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₀)) * ENNReal.ofReal (R * C_u) :=
          hE2_le.trans (mul_le_mul' hU6_mono hVol_pow)
        have hTR := ENNReal.toReal_mono
          (ENNReal.mul_ne_top hu6.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top) hProd
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hTR
        refine hTR.trans_eq (by dsimp only [M_u6]; ring)
      refine hHold1.trans ?_
      have hProd1 : R⁻¹ * C_grad * (eLpNorm u 2 (volume.restrict (R_n R))).toReal ≤
          C_grad * (M_u6 * C_u) := by
        calc R⁻¹ * C_grad * (eLpNorm u 2 (volume.restrict (R_n R))).toReal
            ≤ R⁻¹ * C_grad * (R * (M_u6 * C_u)) := mul_le_mul_of_nonneg_left hu2_le_u6 (by positivity)
          _ = C_grad * (M_u6 * C_u) := by field_simp [hR_pos.ne']
      calc 3 * (eLpNorm (fun x => stress η (p x) (G x)) 2 (volume.restrict (R_n R))).toReal *
            (eLpNorm (fun x => (fderiv ℝ (fun y => b1 (R⁻¹ • y)) x).smulRight (u x))
              2 (volume.restrict (R_n R))).toReal
          ≤ 3 * (eLpNorm (fun x => stress η (p x) (G x)) 2 (volume.restrict (R_n R))).toReal *
              (C_grad * (M_u6 * C_u)) :=
            mul_le_mul_of_nonneg_left (hT_eLp_le.trans hProd1) (by positivity)
        _ = 3 * C_grad * (M_u6 * C_u) *
              (eLpNorm (fun x => stress η (p x) (G x)) 2 (volume.restrict (R_n R))).toReal := by ring
    have hS_ann_tendsto : Tendsto (fun R : ℝ =>
        (eLpNorm (fun x => stress η (p x) (G x)) 2 (volume.restrict (R_n R))).toReal) atTop (𝓝 0) := by
      have hSq_tendsto : Tendsto (fun R : ℝ => ∫ x in halfSpace, (R_n R).indicator (fun y => ‖stress η (p y) (G y)‖ ^ 2) x)
          atTop (𝓝 0) := by
        have hSq_int : Integrable (fun x => ‖stress η (p x) (G x)‖ ^ 2) (volume.restrict halfSpace) := by
          simpa using hS_mem.norm.integrable_sq
        have hDom := tendsto_integral_filter_of_dominated_convergence
          (F := fun R x => (R_n R).indicator (fun y => ‖stress η (p y) (G y)‖ ^ 2) x)
          (f := fun _ => (0 : ℝ))
          (bound := fun x => ‖stress η (p x) (G x)‖ ^ 2)
          (μ := volume.restrict halfSpace) (l := atTop)
          (Eventually.of_forall fun R => hSq_int.aestronglyMeasurable.indicator
            (measurableSet_halfSpace.inter (measurableSet_ball.diff measurableSet_ball)))
          (Eventually.of_forall fun R => Eventually.of_forall fun x => by
            by_cases hx : x ∈ R_n R
            · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
            · rw [Set.indicator_of_notMem hx, norm_zero]; exact sq_nonneg _)
          hSq_int (by
            filter_upwards with x
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_gt_atTop ‖x‖] with R hR
            have hxNot : x ∉ R_n R := fun hx => hx.2.2 (mem_ball_zero_iff.mpr hR)
            simp [Set.indicator_of_notMem hxNot])
        simpa using hDom
      have hEq (R : ℝ) : (eLpNorm (fun x => stress η (p x) (G x)) 2 (volume.restrict (R_n R))).toReal =
          Real.sqrt (∫ x in halfSpace, (R_n R).indicator (fun y => ‖stress η (p y) (G y)‖ ^ 2) x) := by
        have hRn_meas : MeasurableSet (R_n R) :=
          measurableSet_halfSpace.inter (measurableSet_ball.diff measurableSet_ball)
        have hSub : R_n R ⊆ halfSpace := inter_subset_left
        have hS_rn : MemLp (fun x => stress η (p x) (G x)) 2 (volume.restrict (R_n R)) :=
          hS_mem.mono_measure (Measure.restrict_mono hSub le_rfl)
        have hInt_eq : ∫ x in halfSpace, (R_n R).indicator (fun y => ‖stress η (p y) (G y)‖ ^ 2) x =
            ∫ x in R_n R, ‖stress η (p x) (G x)‖ ^ 2 := by
          rw [setIntegral_indicator hRn_meas, inter_eq_self_of_subset_right hSub]
        rw [hInt_eq]
        have h2_int : ∫ x in R_n R, ‖stress η (p x) (G x)‖ ^ 2 =
            (∫⁻ x in R_n R, ‖stress η (p x) (G x)‖ₑ ^ (2 : ℝ)).toReal := by
          have hEqE : (fun x => ENNReal.ofReal (‖stress η (p x) (G x)‖ ^ 2)) =
              fun x => ‖stress η (p x) (G x)‖ₑ ^ (2 : ℝ) := by
            ext x; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]; norm_cast
          rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
            (by simpa using hS_rn.norm.integrable_sq.aestronglyMeasurable)]
          congr 1; exact lintegral_congr (fun x => congr_fun hEqE x)
        rw [h2_int, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
          ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
      simp_rw [hEq]
      simpa using hSq_tendsto.sqrt
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_gt_atTop (max r₀ 1) |>.mono fun R hR => hTail_bound R hR) ?_
    simpa using hS_ann_tendsto.const_mul (3 * C_grad * (M_u6 * C_u))
  have hLhs_tendsto : Tendsto (fun n : ℕ =>
      ∫ x in halfSpace, 2 * η * b1 ((max r₀ 1 + 1 + (n : ℝ))⁻¹ • x) * strainDensity (G x))
      atTop (𝓝 0) := by
    let seq : ℕ → ℝ := fun n => max r₀ 1 + 1 + (n : ℝ)
    have hSeq_gt : ∀ n : ℕ, max r₀ 1 < seq n := fun n => by dsimp [seq]; linarith
    have hSeq_top : Tendsto seq atTop atTop := by
      simpa [seq, add_comm] using
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := max r₀ 1 + 1)))
    have hNeg := (hTail_tendsto.comp hSeq_top).neg
    rw [neg_zero] at hNeg
    refine hNeg.congr' (Eventually.of_forall fun n => ?_)
    simpa [seq] using (hStrain_step (seq n) (hSeq_gt n)).symm
  let seq : ℕ → ℝ := fun n => max r₀ 1 + 1 + (n : ℝ)
  let F_n : ℕ → Cartesian → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (2 * η * b1 ((seq n)⁻¹ • x) * strainDensity (G x))
  have hStrain_meas : AEStronglyMeasurable (fun x => strainDensity (G x)) (volume.restrict halfSpace) := by
    change AEStronglyMeasurable (fun x => ∑ j : Fin 3, ‖strain (G x) (basisVec3 j)‖ ^ 2)
      (volume.restrict halfSpace)
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
    exact ((ContinuousLinearMap.apply ℝ Cartesian (basisVec3 j)).continuous.comp_aestronglyMeasurable
      (strainCLM.continuous.comp_aestronglyMeasurable hG2.aestronglyMeasurable)).norm.pow 2
  have hAEM_fn (n : ℕ) : AEMeasurable (F_n n) (volume.restrict halfSpace) := by
    have hB_m : AEStronglyMeasurable (fun x => 2 * η * b1 ((seq n)⁻¹ • x)) (volume.restrict halfSpace) :=
      (((b1.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul (seq n)⁻¹)).continuous.aestronglyMeasurable.const_mul
        (2 * η)).restrict
    exact (hB_m.mul hStrain_meas).aemeasurable.ennreal_ofReal
  have hLiminf_eq (x : Cartesian) :
      Filter.liminf (fun n => F_n n x) atTop = ENNReal.ofReal (2 * η * strainDensity (G x)) := by
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
    have hPos : 0 < seq n := by dsimp [seq]; positivity
    have h1 : b1 ((seq n)⁻¹ • x) = 1 := b1.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPos.le)]
      change (seq n)⁻¹ * ‖x‖ ≤ 1
      rw [← div_eq_inv_mul, div_le_one hPos]
      have hCeil : ‖x‖ ≤ (n : ℝ) := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hn)
      dsimp [seq]
      linarith [le_max_right r₀ 1])
    dsimp [F_n]
    rw [h1, mul_one]
  have hInt_fn (n : ℕ) :
      ∫⁻ x in halfSpace, F_n n x =
        ENNReal.ofReal (∫ x in halfSpace, 2 * η * b1 ((seq n)⁻¹ • x) * strainDensity (G x)) := by
    have hInt_n : Integrable (fun x => 2 * η * b1 ((seq n)⁻¹ • x) * strainDensity (G x))
        (volume.restrict halfSpace) := by
      have hBd : Integrable (fun x => (6 * η) * ‖G x‖ ^ 2) (volume.restrict halfSpace) := by
        simpa using (hG2.norm.integrable_sq).const_mul (6 * η)
      have hMeas : AEStronglyMeasurable (fun x => 2 * η * b1 ((seq n)⁻¹ • x) * strainDensity (G x))
          (volume.restrict halfSpace) :=
        ((((b1.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul (seq n)⁻¹)).continuous.aestronglyMeasurable.const_mul
          (2 * η)).restrict).mul hStrain_meas
      refine hBd.mono hMeas (Eventually.of_forall fun x => ?_)
      have hSd_nn : 0 ≤ strainDensity (G x) := strainDensity_nonneg (G x)
      have hStrain_op : ‖strain (G x)‖ ≤ ‖G x‖ := by
        calc ‖strain (G x)‖ = (1 / 2 : ℝ) * ‖G x + ContinuousLinearMap.adjoint (G x)‖ := by
              rw [strain, norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ ≤ (1 / 2 : ℝ) * (‖G x‖ + ‖ContinuousLinearMap.adjoint (G x)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
          _ = ‖G x‖ := by
              rw [(ContinuousLinearMap.adjoint : Tensor ≃ₗᵢ[ℝ] Tensor).norm_map (G x)]; ring
      have hSd_le : strainDensity (G x) ≤ 3 * ‖G x‖ ^ 2 := by
        rw [strainDensity]
        calc ∑ j : Fin 3, ‖strain (G x) (basisVec3 j)‖ ^ 2 ≤ ∑ _ : Fin 3, ‖G x‖ ^ 2 :=
              Finset.sum_le_sum fun j _ => by
                have hCol : ‖strain (G x) (basisVec3 j)‖ ≤ ‖G x‖ :=
                  ((strain (G x)).le_opNorm (basisVec3 j)).trans
                    (by rw [show ‖basisVec3 j‖ = 1 by simp [basisVec3], mul_one]; exact hStrain_op)
                exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hCol
          _ = 3 * ‖G x‖ ^ 2 := by simp
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) b1.nonneg) hSd_nn),
        Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
      have h1 : 2 * η * b1 ((seq n)⁻¹ • x) * strainDensity (G x) ≤ 2 * η * 1 * (3 * ‖G x‖ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left b1.le_one (by positivity)) hSd_le hSd_nn (by positivity)
      linarith
    exact (ofReal_integral_eq_lintegral_ofReal hInt_n
      (Eventually.of_forall fun x => mul_nonneg (mul_nonneg (by positivity) b1.nonneg)
        (strainDensity_nonneg _))).symm
  have hLim_rhs : Filter.liminf (fun n => ∫⁻ x in halfSpace, F_n n x) atTop = 0 := by
    simp_rw [hInt_fn]
    refine Tendsto.liminf_eq ?_
    simpa [Function.comp_def, seq, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLhs_tendsto
  have hFatou : ∫⁻ x in halfSpace, ENNReal.ofReal (2 * η * strainDensity (G x)) = 0 := by
    refine le_antisymm ?_ zero_le
    calc ∫⁻ x in halfSpace, ENNReal.ofReal (2 * η * strainDensity (G x))
        = ∫⁻ x in halfSpace, Filter.liminf (fun n => F_n n x) atTop := by
          simp_rw [hLiminf_eq]
      _ ≤ Filter.liminf (fun n => ∫⁻ x in halfSpace, F_n n x) atTop :=
          MeasureTheory.lintegral_liminf_le' hAEM_fn
      _ = 0 := hLim_rhs
  have hAe0 := (lintegral_eq_zero_iff' (by
    exact ((hStrain_meas.const_mul (2 * η)).aemeasurable.ennreal_ofReal))).mp hFatou
  filter_upwards [hAe0] with x hx
  have hSd_nn : 0 ≤ strainDensity (G x) := strainDensity_nonneg (G x)
  have hPos : 2 * η * strainDensity (G x) ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  have hSd0 : strainDensity (G x) = 0 := le_antisymm (by nlinarith) hSd_nn
  have hCol0 (j : Fin 3) : strain (G x) (basisVec3 j) = 0 := by
    have hLe : ‖strain (G x) (basisVec3 j)‖ ^ 2 ≤ strainDensity (G x) :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖strain (G x) (basisVec3 i)‖) (Finset.mem_univ j)
    rw [hSd0] at hLe
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hLe (sq_nonneg _)))
  ext v
  have hv : v = ∑ j : Fin 3, (v.ofLp j) • basisVec3 j := by
    ext i
    simp [basisVec3, Fin.sum_univ_three]
    fin_cases i <;> simp
  rw [hv]
  simp [map_sum, map_smul, hCol0]

private lemma fderiv_fderiv_eq_zero_of_strain_zero {w : Cartesian → Cartesian} {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hw : ContDiff ℝ 2 w) (hStr : ∀ x ∈ Ω, strain (fderiv ℝ w x) = 0) :
    ∀ x ∈ Ω, fderiv ℝ (fderiv ℝ w) x = 0 := by
  intro x hx
  let w_comp : Fin 3 → Cartesian → ℝ := fun m y => (w y).ofLp m
  have hw_comp_cd (m : Fin 3) : ContDiff ℝ 2 (w_comp m) := (coordProjCLM m).contDiff.comp hw
  let T : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k i j =>
    lineDeriv ℝ (fun y => lineDeriv ℝ (w_comp j) y (basisVec3 i)) x (basisVec3 k)
  have hSkew (k i j : Fin 3) : T k i j + T k j i = 0 := by
    have hZero : ∀ y ∈ Ω, lineDeriv ℝ (w_comp j) y (basisVec3 i) +
        lineDeriv ℝ (w_comp i) y (basisVec3 j) = 0 := by
      intro y hy
      have hS := congr_arg (fun A : Tensor => (A (basisVec3 i)).ofLp j) (hStr y hy)
      have hDv := hw.differentiable (by norm_num) y
      have h1 : lineDeriv ℝ (w_comp j) y (basisVec3 i) = ((fderiv ℝ w y) (basisVec3 i)).ofLp j :=
        lineDeriv_coordProj hDv j
      have h2 : lineDeriv ℝ (w_comp i) y (basisVec3 j) = ((fderiv ℝ w y) (basisVec3 j)).ofLp i :=
        lineDeriv_coordProj hDv i
      simp only [strain, smul_apply, add_apply,
        PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, adjoint_apply_basisVec3,
        zero_apply, PiLp.zero_apply] at hS
      rw [h1, h2]
      linarith
    have hEv : (fun y => lineDeriv ℝ (w_comp j) y (basisVec3 i) +
        lineDeriv ℝ (w_comp i) y (basisVec3 j)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hZero y hy
    have hD1 : DifferentiableAt ℝ (fun y => lineDeriv ℝ (w_comp j) y (basisVec3 i)) x := by
      have hEq : (fun y => lineDeriv ℝ (w_comp j) y (basisVec3 i)) =
          fun y => (ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)) (fderiv ℝ (w_comp j) y) := by
        ext y; exact ((hw_comp_cd j).differentiable (by norm_num) y).lineDeriv_eq_fderiv
      rw [hEq]
      exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)).differentiableAt.comp x
        (((hw_comp_cd j).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
          (by norm_num : (1 : WithTop ℕ∞) ≠ 0) x)
    have hD2 : DifferentiableAt ℝ (fun y => lineDeriv ℝ (w_comp i) y (basisVec3 j)) x := by
      have hEq : (fun y => lineDeriv ℝ (w_comp i) y (basisVec3 j)) =
          fun y => (ContinuousLinearMap.apply ℝ ℝ (basisVec3 j)) (fderiv ℝ (w_comp i) y) := by
        ext y; exact ((hw_comp_cd i).differentiable (by norm_num) y).lineDeriv_eq_fderiv
      rw [hEq]
      exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 j)).differentiableAt.comp x
        (((hw_comp_cd i).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
          (by norm_num : (1 : WithTop ℕ∞) ≠ 0) x)
    have hL : lineDeriv ℝ (fun y => lineDeriv ℝ (w_comp j) y (basisVec3 i) +
        lineDeriv ℝ (w_comp i) y (basisVec3 j)) x (basisVec3 k) = 0 := by
      have hF : fderiv ℝ (fun y => lineDeriv ℝ (w_comp j) y (basisVec3 i) +
          lineDeriv ℝ (w_comp i) y (basisVec3 j)) x = 0 :=
        hEv.fderiv_eq.trans (hasFDerivAt_const _ x).fderiv
      have hD12 : DifferentiableAt ℝ (fun y => lineDeriv ℝ (w_comp j) y (basisVec3 i) +
          lineDeriv ℝ (w_comp i) y (basisVec3 j)) x := hD1.add hD2
      rw [hD12.lineDeriv_eq_fderiv, hF, zero_apply]
    rw [← lineDeriv_add_apply hD1 hD2]
    exact hL
  have hSymm (k i j : Fin 3) : T k i j = T i k j :=
    lineDeriv_lineDeriv_symm (hw_comp_cd j) x (basisVec3 i) (basisVec3 k)
  have hT0 (k i j : Fin 3) : T k i j = 0 := by
    have h1 := hSkew k i j
    have h2 := hSkew i k j
    have h3 := hSkew j i k
    rw [hSymm i k j] at h2
    rw [hSymm j i k, hSymm j k i] at h3
    linarith
  have hComp (k i j : Fin 3) : ((fderiv ℝ (fderiv ℝ w) x (basisVec3 k)) (basisVec3 i)).ofLp j = 0 := by
    have hFd1 : HasFDerivAt (fun y => (fderiv ℝ w y (basisVec3 i)).ofLp j)
        ((coordProjCLM j).comp ((ContinuousLinearMap.apply ℝ Cartesian (basisVec3 i)).comp
          (fderiv ℝ (fderiv ℝ w) x))) x := by
      have hD : DifferentiableAt ℝ (fderiv ℝ w) x :=
        ((hw.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
          (by norm_num : (1 : WithTop ℕ∞) ≠ 0)) x
      exact (coordProjCLM j).hasFDerivAt.comp x
        ((ContinuousLinearMap.apply ℝ Cartesian (basisVec3 i)).hasFDerivAt.comp x hD.hasFDerivAt)
    have hEq : (fun y => lineDeriv ℝ (w_comp j) y (basisVec3 i)) =
        fun y => (fderiv ℝ w y (basisVec3 i)).ofLp j := by
      ext y
      exact lineDeriv_coordProj (hw.differentiable (by norm_num) y) j
    have hL := hFd1.differentiableAt.lineDeriv_eq_fderiv (v := basisVec3 k)
    rw [hFd1.fderiv] at hL
    have hEq2 : (((fderiv ℝ (fderiv ℝ w) x) (basisVec3 k)) (basisVec3 i)).ofLp j =
        lineDeriv ℝ (fun y => (fderiv ℝ w y (basisVec3 i)).ofLp j) x (basisVec3 k) := by
      rw [hL]; rfl
    rw [hEq2, ← hEq]
    exact hT0 k i j
  ext k v
  have hk_span : k = ∑ a : Fin 3, (k.ofLp a) • basisVec3 a := by
    ext idx; fin_cases idx <;> simp [basisVec3, Fin.sum_univ_three]
  have hv_span : v = ∑ b : Fin 3, (v.ofLp b) • basisVec3 b := by
    ext idx; fin_cases idx <;> simp [basisVec3, Fin.sum_univ_three]
  rw [hk_span, hv_span]
  have h0 (a b : Fin 3) : ((fderiv ℝ (fderiv ℝ w) x) (basisVec3 a)) (basisVec3 b) = 0 := by
    ext j; exact hComp a b j
  simp only [map_sum, map_smul, sum_apply, smul_apply, h0, smul_zero, Finset.sum_const_zero,
    zero_apply]

private lemma locallyIntegrable_indicator_halfSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Cartesian → F} (hLoc : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R))) :
    LocallyIntegrable (halfSpace.indicator u) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : Cartesian)
  let R := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hK_sub : K ⊆ ball (0 : Cartesian) R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  have hu2 := hLoc R hR_pos
  have hInd : MemLp (halfSpace.indicator u) 2 (volume.restrict (ball (0 : Cartesian) R)) := by
    have hRest : (volume.restrict (ball (0 : Cartesian) R)).restrict halfSpace =
        volume.restrict (halfSpace ∩ ball (0 : Cartesian) R) := by
      rw [Measure.restrict_restrict measurableSet_halfSpace]
    exact (memLp_indicator_iff_restrict measurableSet_halfSpace).2 (hu2.mono_measure (le_of_eq hRest))
  have : IsFiniteMeasure (volume.restrict (ball (0 : Cartesian) R)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (hInd.integrable one_le_two).mono_measure (Measure.restrict_mono hK_sub le_rfl)

private lemma ball_reflect_integral_eq (z : Cartesian) (r : ℝ) (_hr : 0 < r)
    (a : Cartesian) (A : Tensor) :
    ∫ y in ball z r, (a + A (y - z)) = (volume.real (ball z r)) • a := by
  have hSub : ∫ y in ball z r, A (y - z) = 0 := by
    let e : Cartesian ≃ᵐ Cartesian :=
      { toFun := fun y => (2 : ℝ) • z - y
        invFun := fun y => (2 : ℝ) • z - y
        left_inv := fun y => sub_sub_cancel _ _
        right_inv := fun y => sub_sub_cancel _ _
        measurable_toFun := measurable_const.sub measurable_id
        measurable_invFun := measurable_const.sub measurable_id }
    have hMP : MeasurePreserving e volume volume :=
      (Measure.measurePreserving_sub_left volume ((2 : ℝ) • z)).congr
        (measurable_const.sub measurable_id) (Eventually.of_forall fun _ => rfl)
    have hPre : e ⁻¹' ball z r = ball z r := by
      ext y
      simp only [mem_preimage, mem_ball, dist_eq_norm]
      change ‖(2 : ℝ) • z - y - z‖ < r ↔ ‖y - z‖ < r
      have h1 : (2 : ℝ) • z - y - z = -(y - z) := by rw [two_smul]; abel
      rw [h1, norm_neg]
    have hNeg : ∫ y in ball z r, A (y - z) = - ∫ y in ball z r, A (y - z) := by
      calc ∫ y in ball z r, A (y - z)
          = ∫ y in e ⁻¹' ball z r, A (e y - z) := by
            rw [← (hMP.setIntegral_preimage_emb e.measurableEmbedding (fun y => A (y - z)) (ball z r))]
        _ = ∫ y in ball z r, - A (y - z) := by
            rw [hPre]
            refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
            have h1 : e y - z = -(y - z) := by dsimp [e]; rw [two_smul]; abel
            rw [h1, A.map_neg]
        _ = - ∫ y in ball z r, A (y - z) := integral_neg _
    have hSum0 : (∫ y in ball z r, A (y - z)) + ∫ y in ball z r, A (y - z) = 0 := by
      conv_lhs => rhs; rw [hNeg]
      exact add_neg_cancel _
    have h2R : (2 : ℝ) • ∫ y in ball z r, A (y - z) = 0 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
      exact hSum0
    exact (smul_eq_zero.mp h2R).resolve_left (by norm_num)
  have hIntA : IntegrableOn (fun _ : Cartesian => a) (ball z r) volume :=
    integrableOn_const (measure_ball_lt_top.ne)
  have hIntL : IntegrableOn (fun y : Cartesian => A (y - z)) (ball z r) volume :=
    ((A.continuous.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  rw [integral_add hIntA hIntL, hSub, add_zero, setIntegral_const]

private lemma affine_eLpNorm6_linear_zero
    {u : Cartesian → Cartesian} {r₀ : ℝ} (hu6 : MemLp u 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₀)))
    {x₀ a : Cartesian} {A : Tensor}
    (hu_ae_aff : ∀ᵐ x ∂volume.restrict halfSpace, u x = a + A (x - x₀)) :
    ∀ j : Fin 3, A (basisVec3 j) = 0 := by
  intro j
  by_contra hj
  obtain ⟨v, hv2, hAv⟩ : ∃ v : Cartesian, 0 ≤ v.ofLp 2 ∧ A v ≠ 0 := by
    by_cases h : 0 ≤ (basisVec3 j).ofLp 2
    · exact ⟨basisVec3 j, h, hj⟩
    · exact ⟨-basisVec3 j, by simpa using neg_nonneg.mpr (le_of_not_ge h), by
        rw [A.map_neg]; exact neg_ne_zero.mpr hj⟩
  have hAv_pos : 0 < ‖A v‖ := norm_pos_iff.mpr hAv
  obtain ⟨y₀, hy02⟩ : ∃ y₀ : Cartesian, y₀.ofLp 2 = |r₀| + 2 := ⟨toHalfSpace 0 (|r₀| + 2), rfl⟩
  obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : ℝ, C₀ = ‖a + A (y₀ - x₀)‖ + ‖A‖ := ⟨_, rfl⟩
  have hC₀_nn : 0 ≤ C₀ := hC₀_eq ▸ by positivity
  have hVol1_pos : 0 < volume (ball (0 : Cartesian) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hV_nn : 0 < (volume.real (ball (0 : Cartesian) 1)) ^ (1 / 6 : ℝ) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hVol1_pos.ne' measure_ball_lt_top.ne) _
  let M_u6 : ℝ := (eLpNorm u 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₀))).toReal
  obtain ⟨t, ht_pos, ht_big⟩ : ∃ t : ℝ, 0 < t ∧
      M_u6 + 1 < (t * ‖A v‖ - C₀) * (volume.real (ball (0 : Cartesian) 1)) ^ (1 / 6 : ℝ) := by
    let V1_6 : ℝ := (volume.real (ball (0 : Cartesian) 1)) ^ (1 / 6 : ℝ)
    let t := (C₀ + (M_u6 + 2) / V1_6) / ‖A v‖
    refine ⟨t, by positivity, ?_⟩
    have ht_eq : t * ‖A v‖ - C₀ = (M_u6 + 2) / V1_6 := by
      dsimp [t]; field_simp [hAv_pos.ne']; ring
    rw [ht_eq, div_mul_cancel₀ _ hV_nn.ne']
    linarith
  have hDiffPos : 0 ≤ t * ‖A v‖ - C₀ := by
    have hM_nn : 0 ≤ M_u6 := ENNReal.toReal_nonneg
    by_contra hneg
    have : (t * ‖A v‖ - C₀) * (volume.real (ball (0 : Cartesian) 1)) ^ (1 / 6 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hneg) hV_nn.le
    linarith
  let B_t : Set Cartesian := ball (y₀ + t • v) 1
  have hBt_sub : B_t ⊆ halfSpace \ ball (0 : Cartesian) r₀ := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h2 : |z.ofLp 2 - (y₀ + t • v).ofLp 2| ≤ ‖z - (y₀ + t • v)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - (y₀ + t • v)) 2
    have hTv : |r₀| + 2 ≤ (y₀ + t • v).ofLp 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy02]
      linarith [mul_nonneg ht_pos.le hv2]
    have hz2 : |r₀| + 1 < z.ofLp 2 := by linarith [neg_abs_le (z.ofLp 2 - (y₀ + t • v).ofLp 2)]
    refine ⟨?_, ?_⟩
    · change 0 < z.ofLp 2; linarith only [hz2, abs_nonneg r₀]
    · rw [mem_ball_zero_iff, not_lt]
      have hz_norm : z.ofLp 2 ≤ ‖z‖ := (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 2)
      linarith only [hz2, hz_norm, le_abs_self r₀]
  have hLow : ∀ z ∈ B_t, t * ‖A v‖ - C₀ ≤ ‖a + A (z - x₀)‖ := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hEq : a + A (z - x₀) = t • A v + (a + A (y₀ - x₀) + A (z - (y₀ + t • v))) := by
      have hSub : z - x₀ = t • v + ((y₀ - x₀) + (z - (y₀ + t • v))) := by abel
      rw [hSub, A.map_add, A.map_add, A.map_smul]; abel
    rw [hEq]
    have hTri := norm_sub_le (t • A v + (a + A (y₀ - x₀) + A (z - (y₀ + t • v))))
      (a + A (y₀ - x₀) + A (z - (y₀ + t • v)))
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hTri
    have hErr : ‖a + A (y₀ - x₀) + A (z - (y₀ + t • v))‖ ≤ C₀ := by
      calc ‖a + A (y₀ - x₀) + A (z - (y₀ + t • v))‖
          ≤ ‖a + A (y₀ - x₀)‖ + ‖A (z - (y₀ + t • v))‖ := norm_add_le _ _
        _ ≤ ‖a + A (y₀ - x₀)‖ + ‖A‖ * ‖z - (y₀ + t • v)‖ :=
            add_le_add le_rfl (A.le_opNorm (z - (y₀ + t • v)))
        _ ≤ ‖a + A (y₀ - x₀)‖ + ‖A‖ * 1 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _))
        _ = C₀ := by rw [mul_one, ← hC₀_eq]
    linarith only [hTri, hErr]
  have hAe_far : ∀ᵐ z ∂volume.restrict (halfSpace \ ball (0 : Cartesian) r₀), u z = a + A (z - x₀) :=
    ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hu_ae_aff
  have hBt_eLp : ENNReal.ofReal ((t * ‖A v‖ - C₀) * (volume.real (ball (0 : Cartesian) 1)) ^ (1 / 6 : ℝ)) ≤
      eLpNorm u 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₀)) := by
    have hAe_Bt : ∀ᵐ z ∂volume.restrict B_t, u z = a + A (z - x₀) :=
      ae_mono (Measure.restrict_mono hBt_sub le_rfl) hAe_far
    have h1 : eLpNorm (fun _ : Cartesian => t * ‖A v‖ - C₀) 6 (volume.restrict B_t) ≤
        eLpNorm u 6 (volume.restrict B_t) := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball, hAe_Bt] with z hz hUz
      rw [hUz, Real.norm_of_nonneg hDiffPos]
      exact hLow z hz
    have hVolBt : volume B_t = volume (ball (0 : Cartesian) 1) := by
      dsimp [B_t]
      rw [Measure.addHaar_ball volume (y₀ + t • v) (r := 1) zero_le_one,
        one_pow, ENNReal.ofReal_one, one_mul]
    have hConst : eLpNorm (fun _ : Cartesian => t * ‖A v‖ - C₀) 6 (volume.restrict B_t) =
        ENNReal.ofReal ((t * ‖A v‖ - C₀) * (volume.real (ball (0 : Cartesian) 1)) ^ (1 / 6 : ℝ)) := by
      rw [eLpNorm_const' _ (by norm_num) (by norm_num), Measure.restrict_apply_univ, hVolBt,
        ENNReal.toReal_ofNat]
      rw [← ofReal_norm, Real.norm_of_nonneg hDiffPos,
        ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
        ← ENNReal.ofReal_mul hDiffPos]
      rfl
    exact (hConst ▸ h1).trans (eLpNorm_mono_measure _ (Measure.restrict_mono hBt_sub le_rfl))
  have hTR := ENNReal.toReal_mono hu6.eLpNorm_lt_top.ne hBt_eLp
  rw [ENNReal.toReal_ofReal (mul_nonneg hDiffPos hV_nn.le)] at hTR
  change (t * ‖A v‖ - C₀) * (volume.real (ball (0 : Cartesian) 1)) ^ (1 / 6 : ℝ) ≤ M_u6 at hTR
  linarith only [ht_big, hTR]

private lemma strain_mollify_zero_of_ball
    {G_ext : Cartesian → Tensor} (hG_loc : LocallyIntegrable G_ext volume)
    (hStrain_ext : ∀ᵐ y ∂volume.restrict halfSpace, strainCLM (G_ext y) = 0)
    {z : Cartesian} {r : ℝ} (hr : 0 < r) (hSubHalf : closedBall z r ⊆ halfSpace) :
    strain (mollify volume (bumpKernel (E := Cartesian) r hr) G_ext z) = 0 := by
  let K : Cartesian → ℝ := bumpKernel r hr
  have hSupp : ∀ w, w ∉ closedBall z r → K (z - w) = 0 := by
    intro w hw
    rw [mem_closedBall_iff_norm, not_le, norm_sub_rev] at hw
    exact bumpKernel_eq_zero_of_lt hr hw
  have hIntG : Integrable (fun w => K (z - w) • G_ext w) volume := by
    have hContK : Continuous (fun w => K (z - w)) :=
      (bumpKernel_continuous r hr).comp (continuous_const.sub continuous_id)
    obtain ⟨Ck, hCk⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn hContK.continuousOn
    have hOn : IntegrableOn (fun w => K (z - w) • G_ext w) (closedBall z r) volume :=
      Integrable.bdd_smul (hG_loc.integrableOn_isCompact (isCompact_closedBall z r)) Ck
        (hContK.continuousOn.aestronglyMeasurable measurableSet_closedBall)
        (ae_restrict_of_forall_mem measurableSet_closedBall fun w hw => hCk w hw)
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero
      (f := fun w => K (z - w) • G_ext w) hOn fun w hw => by
        rw [hSupp w hw]; exact zero_smul ℝ (G_ext w)
  have hStr_comm : strain (mollify volume K G_ext z) =
      ∫ w, K (z - w) • strainCLM (G_ext w) ∂volume := by
    change strainCLM (∫ w, K (z - w) • G_ext w ∂volume) = _
    rw [← ContinuousLinearMap.integral_comp_comm strainCLM hIntG]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    exact strainCLM.map_smul _ _
  rw [hStr_comm]
  refine integral_eq_zero_of_ae ?_
  have hAe_half : ∀ᵐ w ∂volume, w ∈ halfSpace → strainCLM (G_ext w) = 0 :=
    (ae_restrict_iff' measurableSet_halfSpace).mp hStrain_ext
  filter_upwards [hAe_half] with w hw
  change K (z - w) • strainCLM (G_ext w) = 0
  by_cases hwB : w ∈ closedBall z r
  · rw [hw (hSubHalf hwB)]; ext v; simp
  · rw [hSupp w hwB]; exact zero_smul ℝ (strainCLM (G_ext w))

private lemma mollify_u_ext_affine_above
    {u_ext : Cartesian → Cartesian} {G_ext : Cartesian → Tensor}
    (hu_loc : LocallyIntegrable u_ext volume)
    (hG_loc : LocallyIntegrable G_ext volume)
    (hWD_ext : WeakDerivative volume halfSpace u_ext G_ext)
    (hStrain_ext : ∀ᵐ x ∂volume.restrict halfSpace, strainCLM (G_ext x) = 0)
    {c r : ℝ} (hc_lt2 : c < 2) (hr_pos : 0 < r) (hr_lt : r < c) :
    ∃ (a : Cartesian) (A : Tensor),
      ∀ x ∈ {y : Cartesian | c < y.ofLp 2},
        mollify volume (bumpKernel r hr_pos) u_ext x = a + A (x - toHalfSpace 0 2) := by
  let w := mollify volume (bumpKernel r hr_pos) u_ext
  let Ω₀ : Set Cartesian := {y : Cartesian | c < y.ofLp 2}
  have hOpen0 : IsOpen Ω₀ := isOpen_lt continuous_const (coordProjCLM 2).continuous
  have hConv0 : Convex ℝ Ω₀ := convex_halfSpace_gt c
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w :=
    contDiff_mollify volume (bumpKernel_contDiff r hr_pos)
      (bumpKernel_hasCompactSupport _ _) hu_loc
  have hFd_eq : ∀ x ∈ Ω₀, fderiv ℝ w x =
      mollify volume (bumpKernel r hr_pos) G_ext x := by
    intro x hx
    refine fderiv_mollify_eq volume (bumpKernel_contDiff _ _)
      (bumpKernel_hasCompactSupport _ _) hu_loc hG_loc (bumpKernel_tsupport _ _).subset ?_ hWD_ext
    intro y hy
    rw [mem_closedBall_iff_norm] at hy
    change 0 < y.ofLp 2
    have h2 : |y.ofLp 2 - x.ofLp 2| ≤ ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 2
    linarith [show c < x.ofLp 2 from hx, hr_lt, neg_abs_le (y.ofLp 2 - x.ofLp 2)]
  have hStr0 : ∀ x ∈ Ω₀, strain (fderiv ℝ w x) = 0 := by
    intro x hx
    rw [hFd_eq x hx]
    refine strain_mollify_zero_of_ball hG_loc hStrain_ext hr_pos fun y hy => ?_
    rw [mem_closedBall_iff_norm] at hy
    change 0 < y.ofLp 2
    have h2 : |y.ofLp 2 - x.ofLp 2| ≤ ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 2
    linarith [show c < x.ofLp 2 from hx, hr_lt, neg_abs_le (y.ofLp 2 - x.ofLp 2)]
  have hD2 : ∀ x ∈ Ω₀, fderiv ℝ (fderiv ℝ w) x = 0 :=
    fderiv_fderiv_eq_zero_of_strain_zero hOpen0 (hw_cd.of_le (by norm_num)) hStr0
  have hFd_const : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, fderiv ℝ w x = fderiv ℝ w y :=
    fun x hx y hy => hConv0.is_const_of_fderivWithin_eq_zero
      (((hw_cd.of_le (by norm_num) : ContDiff ℝ 2 w).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
        (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableOn
      (fun z hz => by
        rw [fderivWithin_eq_fderiv (hOpen0.uniqueDiffWithinAt hz)
          ((((hw_cd.of_le (by norm_num) : ContDiff ℝ 2 w).fderiv_right
            (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
            (by norm_num : (1 : WithTop ℕ∞) ≠ 0)) z)]
        exact hD2 z hz) hx hy
  let x₀ : Cartesian := toHalfSpace 0 2
  have hx₀ : x₀ ∈ Ω₀ := by change c < 2; exact hc_lt2
  let A : Tensor := fderiv ℝ w x₀
  let g : Cartesian → Cartesian := fun y => w y - A (y - x₀)
  have hg_diff (z : Cartesian) : DifferentiableAt ℝ g z :=
    (hw_cd.differentiable (by norm_num) z).fun_sub
      (A.differentiableAt.comp z ((hasFDerivAt_id z).sub_const x₀).differentiableAt)
  have hg_const : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, g x = g y := by
    intro x hx y hy
    refine hConv0.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun z _ => (hg_diff z).differentiableWithinAt) ?_ hx hy
    intro z hz
    rw [fderivWithin_eq_fderiv (hOpen0.uniqueDiffWithinAt hz) (hg_diff z)]
    have hDg : fderiv ℝ g z = fderiv ℝ w z - A := by
      have h1 := (hw_cd.differentiable (by norm_num) z).hasFDerivAt
      have h2 : HasFDerivAt (fun y => A (y - x₀)) A z :=
        (A.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)).congr_fderiv (by simp)
      exact (h1.fun_sub h2).fderiv
    rw [hDg, hFd_const z hz x₀ hx₀, sub_self]
  refine ⟨g x₀, A, fun x hx =>
    eq_add_of_sub_eq (by simpa [g] using hg_const x hx x₀ hx₀)⟩

lemma rigid_of_weakDerivative_strain_zero
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor}
    (hWD : WeakDerivative volume halfSpace u G)
    (hStrain : ∀ᵐ x ∂volume.restrict halfSpace, strain (G x) = 0)
    (hG2 : MemLp G 2 (volume.restrict halfSpace))
    (hLoc2 : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)))
    (hFar6 : ∃ r₀ : ℝ, 0 < r₀ ∧ MemLp u 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₀))) :
    ∀ᵐ x ∂volume.restrict halfSpace, u x = 0 := by
  obtain ⟨r₀, hr₀_pos, hu6⟩ := hFar6
  let u_ext := halfSpace.indicator u
  let G_ext := halfSpace.indicator G
  have hu_loc : LocallyIntegrable u_ext volume := locallyIntegrable_indicator_halfSpace hLoc2
  have hG_loc : LocallyIntegrable G_ext volume :=
    locallyIntegrable_indicator_halfSpace (fun R _ => hG2.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
  have hWD_ext : WeakDerivative volume halfSpace u_ext G_ext := by
    intro e ψ hψ_cd hψ_supp hψ_sub
    have hEq1 : ∫ x in halfSpace, fderiv ℝ ψ x e • u_ext x = ∫ x in halfSpace, fderiv ℝ ψ x e • u x :=
      setIntegral_congr_fun measurableSet_halfSpace fun x hx => by simp [u_ext, hx]
    have hEq2 : ∫ x in halfSpace, ψ x • G_ext x e = ∫ x in halfSpace, ψ x • G x e :=
      setIntegral_congr_fun measurableSet_halfSpace fun x hx => by simp [G_ext, hx]
    rw [hEq1, hEq2]
    exact hWD e ψ hψ_cd hψ_supp hψ_sub
  have hStrain_ext : ∀ᵐ x ∂volume.restrict halfSpace, strainCLM (G_ext x) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace, hStrain] with x hx hS
    simpa [G_ext, hx, strainCLM] using hS
  let seq_eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
  have hEps_pos (n : ℕ) : 0 < seq_eps n := by dsimp [seq_eps]; positivity
  have hEps_lt (n : ℕ) : seq_eps n < 1 / 2 := by
    dsimp [seq_eps]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let w_n (n : ℕ) := mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) u_ext
  have hw_affine (n : ℕ) : ∃ (a_n : Cartesian) (A_n : Tensor),
      ∀ x ∈ {y : Cartesian | (1 / 2 : ℝ) < y.ofLp 2}, w_n n x = a_n + A_n (x - toHalfSpace 0 2) :=
    mollify_u_ext_affine_above hu_loc hG_loc hWD_ext hStrain_ext (by norm_num : (1 / 2 : ℝ) < 2)
      (hEps_pos n) (hEps_lt n)
  let x₀ : Cartesian := toHalfSpace 0 2
  have hw_conv_L2 (R : ℝ) (hR : 0 < R) :
      Tendsto (fun n : ℕ => eLpNorm (fun x => w_n n x - u x) 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)))
        atTop (𝓝 0) := by
    classical
    let u_R := (halfSpace ∩ ball (0 : Cartesian) (R + 1)).indicator u
    have huR_mem : MemLp u_R 2 volume :=
      (memLp_indicator_iff_restrict (measurableSet_halfSpace.inter measurableSet_ball)).2
        (hLoc2 (R + 1) (by positivity))
    let K_n (n : ℕ) : Cartesian → ℝ := bumpKernel (seq_eps n) (hEps_pos n)
    have hTend_seq : Tendsto (fun n : ℕ =>
        eLpNorm (fun x => mollify volume (K_n n) u_R x - u_R x) 2 volume) atTop (𝓝 0) :=
      tendsto_mollify_shift_L2 huR_mem
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTend_seq
      (fun _ => by positivity) ?_
    intro n
    have hAe : (fun x => w_n n x - u x) =ᵐ[volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)]
        fun x => mollify volume (K_n n) u_R x - u_R x := by
      filter_upwards [ae_restrict_mem (measurableSet_halfSpace.inter measurableSet_ball)] with x ⟨hxH, hxB⟩
      have huEq : u_R x = u x := by
        dsimp only [u_R]
        rw [Set.indicator_apply]
        split_ifs with h
        · rfl
        · exact absurd ⟨hxH, ball_subset_ball (by linarith) hxB⟩ h
      have hmEq : w_n n x = mollify volume (K_n n) u_R x := by
        dsimp only [w_n]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hyB : y ∈ closedBall x (seq_eps n)
        · have hyBall : y ∈ ball (0 : Cartesian) (R + 1) := by
            rw [mem_ball_zero_iff]
            rw [mem_closedBall_iff_norm] at hyB
            calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
              _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
              _ < seq_eps n + R := add_lt_add_of_le_of_lt hyB (mem_ball_zero_iff.mp hxB)
              _ < R + 1 := by linarith [hEps_lt n]
          by_cases hyH : y ∈ halfSpace
          · dsimp only [K_n, u_ext, u_R]
            rw [Set.indicator_apply, Set.indicator_apply]
            split_ifs <;> simp_all
          · dsimp only [K_n, u_ext, u_R]
            rw [Set.indicator_apply, Set.indicator_apply]
            split_ifs <;> simp_all
        · rw [mem_closedBall_iff_norm, not_le, norm_sub_rev] at hyB
          dsimp only [K_n]
          rw [bumpKernel_eq_zero_of_lt (hEps_pos n) hyB, zero_smul, zero_smul]
      rw [huEq, hmEq]
    dsimp only
    rw [eLpNorm_congr_ae hAe]
    exact eLpNorm_mono_measure (fun x => mollify volume (K_n n) u_R x - u_R x) Measure.restrict_le_self
  let B_c : Set Cartesian := ball x₀ (1 / 4)
  let B_j (j : Fin 3) : Set Cartesian := ball (x₀ + (1 / 2 : ℝ) • basisVec3 j) (1 / 4)
  have hBc_sub : B_c ⊆ halfSpace ∩ ball (0 : Cartesian) 4 := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have h2 : |y.ofLp 2 - x₀.ofLp 2| ≤ ‖y - x₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x₀) 2
    have hx₀2 : x₀.ofLp 2 = 2 := rfl
    have hx₀norm : ‖x₀‖ = 2 := by
      simp [x₀, toHalfSpace, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine ⟨?_, ?_⟩
    · change 0 < y.ofLp 2; linarith [neg_abs_le (y.ofLp 2 - x₀.ofLp 2)]
    · rw [mem_ball_zero_iff]
      calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ < 1 / 4 + 2 := add_lt_add_of_lt_of_le hy hx₀norm.le
        _ < 4 := by norm_num
  have hBj_sub (j : Fin 3) : B_j j ⊆ halfSpace ∩ ball (0 : Cartesian) 4 := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    let c_j := x₀ + (1 / 2 : ℝ) • basisVec3 j
    have h2 : |y.ofLp 2 - c_j.ofLp 2| ≤ ‖y - c_j‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - c_j) 2
    have hc2 : 3 / 2 ≤ c_j.ofLp 2 := by
      have : |(1 / 2 : ℝ) * (basisVec3 j).ofLp 2| ≤ 1 / 2 := by
        fin_cases j <;> simp [basisVec3]
      change 3 / 2 ≤ x₀.ofLp 2 + (1 / 2 : ℝ) * (basisVec3 j).ofLp 2
      have hx₀2 : x₀.ofLp 2 = 2 := rfl
      linarith [neg_abs_le ((1 / 2 : ℝ) * (basisVec3 j).ofLp 2)]
    have hc_norm : ‖c_j‖ ≤ 5 / 2 := by
      have hx₀norm : ‖x₀‖ = 2 := by simp [x₀, toHalfSpace, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      calc ‖c_j‖ ≤ ‖x₀‖ + ‖(1 / 2 : ℝ) • basisVec3 j‖ := norm_add_le _ _
        _ ≤ 2 + 1 / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), show ‖basisVec3 j‖ = 1 by simp [basisVec3]]
            linarith
        _ = 5 / 2 := by norm_num
    refine ⟨?_, ?_⟩
    · change 0 < y.ofLp 2; linarith [neg_abs_le (y.ofLp 2 - c_j.ofLp 2)]
    · rw [mem_ball_zero_iff]
      calc ‖y‖ = ‖(y - c_j) + c_j‖ := by abel_nf
        _ ≤ ‖y - c_j‖ + ‖c_j‖ := norm_add_le _ _
        _ < 1 / 4 + 5 / 2 := add_lt_add_of_lt_of_le hy hc_norm
        _ < 4 := by norm_num
  have hBc_in0 : B_c ⊆ {y : Cartesian | (1 / 2 : ℝ) < y.ofLp 2} := by
    intro y hy; rw [mem_ball, dist_eq_norm] at hy
    have h2 : |y.ofLp 2 - x₀.ofLp 2| ≤ ‖y - x₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x₀) 2
    change 1 / 2 < y.ofLp 2; have hx₀2 : x₀.ofLp 2 = 2 := rfl
    linarith [neg_abs_le (y.ofLp 2 - x₀.ofLp 2)]
  have hBj_in0 (j : Fin 3) : B_j j ⊆ {y : Cartesian | (1 / 2 : ℝ) < y.ofLp 2} := by
    intro y hy; rw [mem_ball, dist_eq_norm] at hy
    let c_j := x₀ + (1 / 2 : ℝ) • basisVec3 j
    have h2 : |y.ofLp 2 - c_j.ofLp 2| ≤ ‖y - c_j‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - c_j) 2
    have hc2 : 3 / 2 ≤ c_j.ofLp 2 := by
      have : |(1 / 2 : ℝ) * (basisVec3 j).ofLp 2| ≤ 1 / 2 := by
        fin_cases j <;> simp [basisVec3]
      change 3 / 2 ≤ x₀.ofLp 2 + (1 / 2 : ℝ) * (basisVec3 j).ofLp 2
      have hx₀2 : x₀.ofLp 2 = 2 := rfl
      linarith [neg_abs_le ((1 / 2 : ℝ) * (basisVec3 j).ofLp 2)]
    change 1 / 2 < y.ofLp 2
    linarith [neg_abs_le (y.ofLp 2 - c_j.ofLp 2)]
  choose a_n A_n hAff using hw_affine
  have hBall_avg_tendsto {S : Set Cartesian} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ halfSpace ∩ ball (0 : Cartesian) 4) :
      Tendsto (fun n : ℕ => ∫ y in S, w_n n y) atTop (𝓝 (∫ y in S, u y)) := by
    have hVol_lt : volume S < ⊤ := (measure_mono (hS_sub.trans inter_subset_right)).trans_lt measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hVol_lt⟩
    have hu_S : MemLp u 2 (volume.restrict S) :=
      (hLoc2 4 (by norm_num)).mono_measure (Measure.restrict_mono hS_sub le_rfl)
    have memLp_w4 : ∀ m : ℕ, MemLp (w_n m) 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) 4)) := by
      intro m
      have hw_cd := contDiff_mollify volume (bumpKernel_contDiff (seq_eps m) (hEps_pos m))
        (bumpKernel_hasCompactSupport _ _) hu_loc
      obtain ⟨Cw, hCw⟩ := (isCompact_closedBall (0 : Cartesian) 4).exists_bound_of_continuousOn
        hw_cd.continuous.continuousOn
      have : IsFiniteMeasure (volume.restrict (halfSpace ∩ ball (0 : Cartesian) 4)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top⟩
      exact MemLp.of_bound hw_cd.continuous.aestronglyMeasurable.restrict Cw
        (ae_restrict_of_forall_mem (measurableSet_halfSpace.inter measurableSet_ball) fun y hy =>
          hCw y (ball_subset_closedBall hy.2))
    have hBound (n : ℕ) : ‖(∫ y in S, w_n n y) - ∫ y in S, u y‖ ≤
        (volume.real S) ^ (1 / 2 : ℝ) *
          (eLpNorm (fun x => w_n n x - u x) 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) 4))).toReal := by
      have hw_S : MemLp (w_n n) 2 (volume.restrict S) :=
        (memLp_w4 n).mono_measure (Measure.restrict_mono hS_sub le_rfl)
      have hMono : (eLpNorm (fun y => w_n n y - u y) 2 (volume.restrict S)).toReal ≤
          (eLpNorm (fun x => w_n n x - u x) 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) 4))).toReal := by
        refine ENNReal.toReal_mono ?_ (eLpNorm_mono_measure _ (Measure.restrict_mono hS_sub le_rfl))
        exact ((memLp_w4 n).sub (hLoc2 4 (by norm_num))).eLpNorm_lt_top.ne
      exact (norm_integral_sub_le_l2 hVol_lt hw_S hu_S).trans
        (mul_le_mul_of_nonneg_left hMono (by positivity))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hBound ?_
    have hLim0 : Tendsto (fun n : ℕ =>
        (eLpNorm (fun x => w_n n x - u x) 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) 4))).toReal)
        atTop (𝓝 0) := by
      have hT := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hw_conv_L2 4 (by norm_num))
      rw [ENNReal.toReal_zero] at hT
      exact hT
    simpa using hLim0.const_mul ((volume.real S) ^ (1 / 2 : ℝ))
  have hBc_vol_pos : 0 < volume.real B_c :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (by norm_num)).ne' measure_ball_lt_top.ne
  have hBj_vol_pos (j : Fin 3) : 0 < volume.real (B_j j) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  have ha_eq (n : ℕ) : ∫ y in B_c, w_n n y = (volume.real B_c) • a_n n := by
    rw [setIntegral_congr_fun measurableSet_ball (fun y hy => hAff n y (hBc_in0 hy))]
    exact ball_reflect_integral_eq x₀ (1 / 4) (by norm_num) (a_n n) (A_n n)
  have hAj_eq (j : Fin 3) (n : ℕ) :
      ∫ y in B_j j, w_n n y = (volume.real (B_j j)) • (a_n n + (1 / 2 : ℝ) • A_n n (basisVec3 j)) := by
    rw [setIntegral_congr_fun measurableSet_ball (fun y hy => hAff n y (hBj_in0 j hy))]
    have hLin : ∀ y, a_n n + A_n n (y - x₀) =
        (a_n n + (1 / 2 : ℝ) • A_n n (basisVec3 j)) + A_n n (y - (x₀ + (1 / 2 : ℝ) • basisVec3 j)) := by
      intro y
      have hSub : y - x₀ = (1 / 2 : ℝ) • basisVec3 j + (y - (x₀ + (1 / 2 : ℝ) • basisVec3 j)) := by abel
      rw [hSub, (A_n n).map_add, (A_n n).map_smul, add_assoc]
    have hEqFn : (fun y => a_n n + A_n n (y - x₀)) =
        fun y => (a_n n + (1 / 2 : ℝ) • A_n n (basisVec3 j)) + A_n n (y - (x₀ + (1 / 2 : ℝ) • basisVec3 j)) :=
      funext hLin
    rw [hEqFn]
    exact ball_reflect_integral_eq (x₀ + (1 / 2 : ℝ) • basisVec3 j) (1 / 4) (by norm_num) _ (A_n n)
  let a : Cartesian := (volume.real B_c)⁻¹ • ∫ y in B_c, u y
  have ha_tendsto : Tendsto a_n atTop (𝓝 a) := by
    have hEq : a_n = fun n => (volume.real B_c)⁻¹ • ∫ y in B_c, w_n n y := by
      ext n; rw [ha_eq n, smul_smul, inv_mul_cancel₀ hBc_vol_pos.ne', one_smul]
    rw [hEq]
    exact (hBall_avg_tendsto measurableSet_ball hBc_sub).const_smul _
  let v_lim (j : Fin 3) : Cartesian :=
    (2 : ℝ) • ((volume.real (B_j j))⁻¹ • (∫ y in B_j j, u y) - a)
  have hAj_tendsto (j : Fin 3) : Tendsto (fun n => A_n n (basisVec3 j)) atTop (𝓝 (v_lim j)) := by
    have hEq : (fun n => A_n n (basisVec3 j)) = fun n =>
        (2 : ℝ) • ((volume.real (B_j j))⁻¹ • (∫ y in B_j j, w_n n y) - a_n n) := by
      ext n
      rw [hAj_eq j n, smul_smul, inv_mul_cancel₀ (hBj_vol_pos j).ne', one_smul,
        add_sub_cancel_left, smul_smul]
      norm_num
    rw [hEq]
    exact (((hBall_avg_tendsto measurableSet_ball (hBj_sub j)).const_smul _).sub ha_tendsto).const_smul 2
  let A : Tensor :=
    ∑ j : Fin 3, (coordProjCLM j).smulRight (v_lim j)
  have hA_basis (j : Fin 3) : A (basisVec3 j) = v_lim j := by
    simp only [A, sum_apply, ContinuousLinearMap.smulRight_apply, coordProjCLM_apply]
    rw [Finset.sum_eq_single j]
    · simp [basisVec3]
    · intro k _ hk; simp [basisVec3, Ne.symm hk]
    · simp
  have hW_pt_all (y : Cartesian) (hyH : y ∈ halfSpace) :
      Tendsto (fun n => w_n n y) atTop (𝓝 (a + A (y - x₀))) := by
    have hy2 : 0 < y.ofLp 2 := hyH
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hy2
    have hw_aff_k (n : ℕ) (hn : k + 1 ≤ n) :
        w_n n y = a_n n + A_n n (y - x₀) := by
      have hEpsK : seq_eps n < 1 / ((k : ℝ) + 1) := by
        dsimp [seq_eps]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hn
        linarith
      have hCk2 : 1 / ((k : ℝ) + 1) < 2 := by
        have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
        exact (div_le_one_of_le₀ this (by positivity)).trans_lt (by norm_num)
      obtain ⟨a_k, A_k, hAk⟩ :=
        mollify_u_ext_affine_above hu_loc hG_loc hWD_ext hStrain_ext hCk2 (hEps_pos n) hEpsK
      have hz_mid0 : x₀ ∈ {z : Cartesian | (1 / 2 : ℝ) < z.ofLp 2} := by
        change (1 / 2 : ℝ) < 2; norm_num
      have hx₀K : x₀ ∈ {z : Cartesian | 1 / ((k : ℝ) + 1) < z.ofLp 2} := by
        change 1 / ((k : ℝ) + 1) < 2; exact hCk2
      have ha_eqk : a_k = a_n n := by
        have h1 := hAk x₀ hx₀K
        have h2 := hAff n x₀ hz_mid0
        simp only [x₀, sub_self, map_zero, add_zero] at h1 h2
        exact h1.symm.trans h2
      have hA_eqk : A_k = A_n n := by
        have hNhdsK : {z : Cartesian | 1 / ((k : ℝ) + 1) < z.ofLp 2} ∈ 𝓝 x₀ :=
          (isOpen_lt continuous_const (coordProjCLM 2).continuous).mem_nhds hx₀K
        have hNhds0 : {z : Cartesian | (1 / 2 : ℝ) < z.ofLp 2} ∈ 𝓝 x₀ :=
          (isOpen_lt continuous_const (coordProjCLM 2).continuous).mem_nhds hz_mid0
        have hEv1 : w_n n =ᶠ[𝓝 x₀] fun z => a_k + A_k (z - x₀) := Filter.mem_of_superset hNhdsK hAk
        have hEv2 : w_n n =ᶠ[𝓝 x₀] fun z => a_n n + A_n n (z - x₀) := Filter.mem_of_superset hNhds0 (hAff n)
        have hD1 : HasFDerivAt (fun z => a_k + A_k (z - x₀)) A_k x₀ :=
          ((hasFDerivAt_const a_k x₀).fun_add
            (A_k.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀))).congr_fderiv (by simp)
        have hD2 : HasFDerivAt (fun z => a_n n + A_n n (z - x₀)) (A_n n) x₀ :=
          ((hasFDerivAt_const (a_n n) x₀).fun_add
            ((A_n n).hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀))).congr_fderiv (by simp)
        calc A_k = fderiv ℝ (w_n n) x₀ := (hEv1.fderiv_eq.trans hD1.fderiv).symm
          _ = A_n n := hEv2.fderiv_eq.trans hD2.fderiv
      change mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) u_ext y = _
      rw [hAk y hk, ha_eqk, hA_eqk]
    have hDiff_tendsto : Tendsto (fun n => a_n n + A_n n (y - x₀)) atTop (𝓝 (a + A (y - x₀))) := by
      have hSpan : y - x₀ = ∑ j : Fin 3, ((y - x₀).ofLp j) • basisVec3 j := by
        ext i; fin_cases i <;> simp [basisVec3, Fin.sum_univ_three]
      have hA_eq (M : Tensor) : M (y - x₀) = ∑ j : Fin 3, ((y - x₀).ofLp j) • M (basisVec3 j) := by
        conv_lhs => rw [hSpan]
        simp [map_sum, map_smul]
      simp_rw [hA_eq]
      refine ha_tendsto.add (tendsto_finsetSum Finset.univ fun j _ => ?_)
      rw [hA_basis j]
      exact (hAj_tendsto j).const_smul ((y - x₀).ofLp j)
    exact hDiff_tendsto.congr' (by filter_upwards [eventually_ge_atTop (k + 1)] with n hn; exact (hw_aff_k n hn).symm)
  have hu_ae_aff : ∀ᵐ x ∂volume.restrict halfSpace, u x = a + A (x - x₀) := by
    have hBall_ae (R : ℕ) :
        ∀ᵐ x ∂volume.restrict (halfSpace ∩ ball (0 : Cartesian) ((R : ℝ) + 1)),
          u x = a + A (x - x₀) := by
      have hw_mem (n : ℕ) :
          MemLp (w_n n) 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) ((R : ℝ) + 1))) := by
        have hw_cd := contDiff_mollify volume (bumpKernel_contDiff (seq_eps n) (hEps_pos n))
          (bumpKernel_hasCompactSupport _ _) hu_loc
        obtain ⟨Cw, hCw⟩ := (isCompact_closedBall (0 : Cartesian) ((R : ℝ) + 1)).exists_bound_of_continuousOn
          hw_cd.continuous.continuousOn
        have : IsFiniteMeasure (volume.restrict (halfSpace ∩ ball (0 : Cartesian) ((R : ℝ) + 1))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top⟩
        exact MemLp.of_bound hw_cd.continuous.aestronglyMeasurable.restrict Cw
          (ae_restrict_of_forall_mem (measurableSet_halfSpace.inter measurableSet_ball) fun y hy =>
            hCw y (ball_subset_closedBall hy.2))
      have hMeas : TendstoInMeasure (volume.restrict (halfSpace ∩ ball (0 : Cartesian) ((R : ℝ) + 1)))
          (fun n => w_n n) atTop u :=
        tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num) (by norm_num)
          (fun n => (hw_mem n).aestronglyMeasurable)
          (hLoc2 ((R : ℝ) + 1) (by positivity)).aestronglyMeasurable
          (hw_conv_L2 ((R : ℝ) + 1) (by positivity))
      obtain ⟨φ, hφ_mono, hAe⟩ := hMeas.exists_seq_tendsto_ae
      filter_upwards [ae_restrict_mem (measurableSet_halfSpace.inter measurableSet_ball), hAe] with x hx hTend
      have hPt := (hW_pt_all x hx.1).comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique hTend hPt
    rw [ae_restrict_iff' measurableSet_halfSpace]
    have hBall_ae' (R : ℕ) : ∀ᵐ x ∂volume, x ∈ halfSpace ∩ ball (0 : Cartesian) ((R : ℝ) + 1) →
        u x = a + A (x - x₀) :=
      (ae_restrict_iff' (measurableSet_halfSpace.inter measurableSet_ball)).mp (hBall_ae R)
    filter_upwards [ae_all_iff.mpr hBall_ae'] with x hx hxH
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    exact hx N ⟨hxH, mem_ball_zero_iff.mpr (by linarith)⟩
  have hA0 : ∀ j : Fin 3, A (basisVec3 j) = 0 :=
    affine_eLpNorm6_linear_zero hu6 hu_ae_aff
  have ha0 : a = 0 := by
    by_contra ha_ne
    have hu_a : ∀ᵐ x ∂volume.restrict (halfSpace \ ball (0 : Cartesian) r₀), u x = a := by
      filter_upwards [ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl) hu_ae_aff] with x hx
      rw [hx, clm_eq_zero_of_basis hA0 (x - x₀), add_zero]
    have hEq_eLp : eLpNorm (fun _ : Cartesian => a) 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₀)) =
        eLpNorm u 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₀)) :=
      eLpNorm_congr_ae (hu_a.mono fun _ hx => hx.symm)
    rw [eLpNorm_const' a (by norm_num) (by norm_num), Measure.restrict_apply_univ,
      volume_halfSpace_diff_ball_eq_top r₀, ENNReal.top_rpow_of_pos (by norm_num)] at hEq_eLp
    have hEnorm_ne : ‖a‖ₑ ≠ 0 := by simp [ha_ne]
    rw [ENNReal.mul_top hEnorm_ne] at hEq_eLp
    exact hu6.eLpNorm_lt_top.ne hEq_eLp.symm
  filter_upwards [hu_ae_aff] with x hx
  rw [hx, ha0, clm_eq_zero_of_basis hA0 (x - x₀), add_zero]

private lemma memLp_mollify_bump {f : Cartesian → ℝ} (hf : MemLp f 2 volume) {r : ℝ} (hr : 0 < r) :
    MemLp (mollify volume (bumpKernel r hr) f) 2 volume := by
  have hCont : Continuous (mollify volume (bumpKernel r hr) f) :=
    (contDiff_mollify volume (bumpKernel_contDiff r hr) (bumpKernel_hasCompactSupport r hr)
      (hf.locallyIntegrable one_le_two)).continuous
  have hSub : eLpNorm (fun x => mollify volume (bumpKernel r hr) f x - f x) 2 volume ≤
      2 * eLpNorm f 2 volume := by
    refine Lemma03MollifierConvergence.eLpNorm_mollify_sub_le volume (bumpKernel_continuous r hr)
      (bumpKernel_hasCompactSupport r hr) (bumpKernel_nonneg r hr) (bumpKernel_integral r hr) hf
      fun t _ => ?_
    have hTrans : MemLp (fun x => f (x - t)) 2 volume ∧
        eLpNorm (fun x => f (x - t)) 2 volume = eLpNorm f 2 volume := by
      have hMP := measurePreserving_sub_right volume t
      exact ⟨hf.comp_measurePreserving hMP, eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hMP⟩
    refine (eLpNorm_sub_le hTrans.1.aestronglyMeasurable hf.aestronglyMeasurable one_le_two).trans ?_
    rw [hTrans.2, two_mul]
  have hSubMem : MemLp (fun x => mollify volume (bumpKernel r hr) f x - f x) 2 volume :=
    ⟨(hCont.aestronglyMeasurable).sub hf.aestronglyMeasurable,
      hSub.trans_lt (ENNReal.mul_lt_top (by norm_num) hf.eLpNorm_lt_top)⟩
  have hEq : mollify volume (bumpKernel r hr) f =
      (fun x => mollify volume (bumpKernel r hr) f x - f x) + f := by
    ext x; simp
  rw [hEq]
  exact hSubMem.add hf

lemma pressure_eq_zero_of_weak {η : ℝ} (_hη : 0 < η) {p : Cartesian → ℝ}
    (hMom : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p x) 0) (fderiv ℝ ψ x) = 0)
    (hp2 : MemLp p 2 (volume.restrict halfSpace)) :
    ∀ᵐ x ∂volume.restrict halfSpace, p x = 0 := by
  have hWD : WeakDerivative volume halfSpace p (0 : Cartesian → Cartesian →L[ℝ] ℝ) := by
    intro e θ hθ_cd hθ_supp hθ_sub
    let ψ : Cartesian → Cartesian := fun x => θ x • e
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hθ_cd.smul contDiff_const
    have hψ_supp : HasCompactSupport ψ := hθ_supp.smul_right
    have hM := hMom ψ hψ_cd hψ_supp
    have hEq (x : Cartesian) :
        frobeniusPairing (stress η (p x) 0) (fderiv ℝ ψ x) = - (fderiv ℝ θ x e * p x) := by
      have hFd : fderiv ℝ ψ x = (fderiv ℝ θ x).smulRight e := by
        have hD := (hθ_cd.differentiable (by norm_num) x).hasFDerivAt.smul_const e
        rw [hD.fderiv]
      have hSt1 : stress η (p x) 0 = stress 1 (p x) 0 := by
        ext v; simp [stress, strain]
      rw [hSt1, hFd, stress_pairing]
      have hZeroStrain : strain (0 : Tensor) = 0 := by ext v; simp [strain]
      have hFP0 : frobeniusPairing (0 : Tensor) ((fderiv ℝ θ x).smulRight e) = 0 := by
        simp [frobeniusPairing]
      have hDiv : divergenceOf ((fderiv ℝ θ x).smulRight e) = fderiv ℝ θ x e := by
        have hSpan : e = ∑ j : Fin 3, (e.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
          ext i; fin_cases i <;> simp [Fin.sum_univ_three]
        conv_rhs => rw [hSpan]
        simp only [divergenceOf, ContinuousLinearMap.smulRight_apply, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        fin_cases j <;> simp [mul_comm]
      rw [hZeroStrain, hFP0, mul_zero, zero_sub, hDiv]
      ring
    simp_rw [hEq, integral_neg, neg_eq_zero] at hM
    simpa [smul_eq_mul] using hM
  let p_ext := halfSpace.indicator p
  have hp_loc : LocallyIntegrable p_ext volume :=
    locallyIntegrable_indicator_halfSpace (fun _ _ => hp2.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
  have hWD_ext : WeakDerivative volume halfSpace p_ext (0 : Cartesian → Cartesian →L[ℝ] ℝ) := by
    intro e ψ hψ_cd hψ_supp hψ_sub
    have hEq1 : ∫ x in halfSpace, fderiv ℝ ψ x e • p_ext x = ∫ x in halfSpace, fderiv ℝ ψ x e • p x :=
      setIntegral_congr_fun measurableSet_halfSpace fun x hx => by simp [p_ext, hx]
    rw [hEq1]
    simpa using hWD e ψ hψ_cd hψ_supp hψ_sub
  let seq_eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
  have hEps_pos (n : ℕ) : 0 < seq_eps n := by dsimp [seq_eps]; positivity
  have hEps_lt (n : ℕ) : seq_eps n < 1 / 2 := by
    dsimp [seq_eps]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let p_n (n : ℕ) := mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) p_ext
  let x₀ : Cartesian := toHalfSpace 0 2
  let B_c : Set Cartesian := ball x₀ (1 / 4)
  have hBc_sub : B_c ⊆ halfSpace := by
    intro y hy; rw [mem_ball, dist_eq_norm] at hy
    have h2 : |y.ofLp 2 - x₀.ofLp 2| ≤ ‖y - x₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x₀) 2
    change 0 < y.ofLp 2; have hx₀2 : x₀.ofLp 2 = 2 := rfl
    linarith [neg_abs_le (y.ofLp 2 - x₀.ofLp 2)]
  have hp_conv_L2 : Tendsto (fun n : ℕ => eLpNorm (fun x => p_n n x - p x) 2 (volume.restrict halfSpace))
      atTop (𝓝 0) := by
    have hp_mem_vol : MemLp p_ext 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_halfSpace).2 hp2
    have hTend_seq : Tendsto (fun n : ℕ =>
        eLpNorm (fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) p_ext x - p_ext x) 2 volume)
        atTop (𝓝 0) :=
      tendsto_mollify_shift_L2 hp_mem_vol
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTend_seq
      (fun _ => by positivity) ?_
    intro n
    have hAe : (fun x => p_n n x - p x) =ᵐ[volume.restrict halfSpace]
        fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) p_ext x - p_ext x := by
      filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hxH
      dsimp only [p_n, p_ext]
      rw [Set.indicator_of_mem hxH]
    dsimp only
    rw [eLpNorm_congr_ae hAe]
    exact eLpNorm_mono_measure
      (fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) p_ext x - p_ext x)
      Measure.restrict_le_self
  have hAvg_tend : Tendsto (fun n : ℕ => ∫ y in B_c, p_n n y) atTop (𝓝 (∫ y in B_c, p y)) := by
    have hVol_lt : volume B_c < ⊤ := measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict B_c) := ⟨by simpa using hVol_lt⟩
    have hp_Bc : MemLp p 2 (volume.restrict B_c) := hp2.mono_measure (Measure.restrict_mono hBc_sub le_rfl)
    have hBound (n : ℕ) : ‖(∫ y in B_c, p_n n y) - ∫ y in B_c, p y‖ ≤
        (volume.real B_c) ^ (1 / 2 : ℝ) *
          (eLpNorm (fun x => p_n n x - p x) 2 (volume.restrict halfSpace)).toReal := by
      have hpn_Bc : MemLp (p_n n) 2 (volume.restrict B_c) := by
        have hcd := contDiff_mollify volume (bumpKernel_contDiff (seq_eps n) (hEps_pos n))
          (bumpKernel_hasCompactSupport _ _) hp_loc
        obtain ⟨Cp, hCp⟩ := (isCompact_closedBall x₀ (1 / 4)).exists_bound_of_continuousOn
          hcd.continuous.continuousOn
        exact MemLp.of_bound hcd.continuous.aestronglyMeasurable.restrict Cp
          (ae_restrict_of_forall_mem measurableSet_ball fun y hy => hCp y (ball_subset_closedBall hy))
      have hMono : (eLpNorm (fun y => p_n n y - p y) 2 (volume.restrict B_c)).toReal ≤
          (eLpNorm (fun x => p_n n x - p x) 2 (volume.restrict halfSpace)).toReal := by
        refine ENNReal.toReal_mono ?_ (eLpNorm_mono_measure _ (Measure.restrict_mono hBc_sub le_rfl))
        have hpn_h : MemLp (p_n n) 2 (volume.restrict halfSpace) :=
          (memLp_mollify_bump ((memLp_indicator_iff_restrict measurableSet_halfSpace).2 hp2)
            (hEps_pos n)).restrict halfSpace
        exact (hpn_h.sub hp2).eLpNorm_lt_top.ne
      exact (norm_integral_sub_le_l2 hVol_lt hpn_Bc hp_Bc).trans
        (mul_le_mul_of_nonneg_left hMono (by positivity))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hBound ?_
    have hLim0 : Tendsto (fun n : ℕ =>
        (eLpNorm (fun x => p_n n x - p x) 2 (volume.restrict halfSpace)).toReal) atTop (𝓝 0) := by
      have hT := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hp_conv_L2
      rw [ENNReal.toReal_zero] at hT
      exact hT
    simpa using hLim0.const_mul ((volume.real B_c) ^ (1 / 2 : ℝ))
  let c : ℝ := (volume.real B_c)⁻¹ * ∫ y in B_c, p y
  have hp_pt (y : Cartesian) (hyH : y ∈ halfSpace) : Tendsto (fun n => p_n n y) atTop (𝓝 c) := by
    have hy2 : 0 < y.ofLp 2 := hyH
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hy2
    let Ω_k : Set Cartesian := {z : Cartesian | 1 / ((k : ℝ) + 1) < z.ofLp 2}
    have hOpenK : IsOpen Ω_k := isOpen_lt continuous_const (coordProjCLM 2).continuous
    have hConvK : Convex ℝ Ω_k := convex_halfSpace_gt (1 / ((k : ℝ) + 1))
    have hp_const_k (n : ℕ) (hn : k + 1 ≤ n) : p_n n y = (volume.real B_c)⁻¹ * ∫ z in B_c, p_n n z := by
      have hEpsK : seq_eps n < 1 / ((k : ℝ) + 1) := by
        dsimp [seq_eps]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hn
        linarith
      have hp_cd := contDiff_mollify volume (bumpKernel_contDiff (seq_eps n) (hEps_pos n))
        (bumpKernel_hasCompactSupport _ _) hp_loc
      have hFd0 : ∀ z ∈ Ω_k, fderiv ℝ (p_n n) z = 0 := by
        intro z hz
        rw [fderiv_mollify_eq volume (bumpKernel_contDiff _ _)
          (bumpKernel_hasCompactSupport _ _) hp_loc
          (locallyIntegrable_const (0 : Cartesian →L[ℝ] ℝ) :
            LocallyIntegrable (0 : Cartesian → Cartesian →L[ℝ] ℝ) volume)
          (bumpKernel_tsupport _ _).subset ?_ hWD_ext]
        · simp [mollify]
        · intro w hw; rw [mem_closedBall_iff_norm] at hw
          change 0 < w.ofLp 2
          have h2 : |w.ofLp 2 - z.ofLp 2| ≤ ‖w - z‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - z) 2
          linarith [show 1 / ((k : ℝ) + 1) < z.ofLp 2 from hz, hEpsK, neg_abs_le (w.ofLp 2 - z.ofLp 2)]
      have hConst_k : ∀ z ∈ Ω_k, p_n n z = p_n n y := fun z hz =>
        hConvK.is_const_of_fderivWithin_eq_zero
          (hp_cd.differentiable (by norm_num)).differentiableOn
          (fun w hw => by
            rw [fderivWithin_eq_fderiv (hOpenK.uniqueDiffWithinAt hw) (hp_cd.differentiable (by norm_num) w)]
            exact hFd0 w hw) hz hk
      have hBc_inK : ∀ z ∈ B_c, z ∈ Ω_k := fun z hz => by
        rw [mem_ball, dist_eq_norm] at hz
        have h2 : |z.ofLp 2 - x₀.ofLp 2| ≤ ‖z - x₀‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - x₀) 2
        have hx₀2 : x₀.ofLp 2 = 2 := rfl
        have : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        change 1 / ((k : ℝ) + 1) < z.ofLp 2
        linarith [neg_abs_le (z.ofLp 2 - x₀.ofLp 2)]
      have hInt_eq : ∫ z in B_c, p_n n z = ∫ _ in B_c, p_n n y :=
        setIntegral_congr_fun measurableSet_ball fun z hz => hConst_k z (hBc_inK z hz)
      have hVol_pos : 0 < volume.real B_c :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (by norm_num)).ne' measure_ball_lt_top.ne
      rw [hInt_eq, setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hVol_pos.ne', one_mul]
    have hC_tend : Tendsto (fun n => (volume.real B_c)⁻¹ * ∫ z in B_c, p_n n z) atTop (𝓝 c) :=
      hAvg_tend.const_mul _
    exact hC_tend.congr' (by filter_upwards [eventually_ge_atTop (k + 1)] with n hn; exact (hp_const_k n hn).symm)
  have hp_ae_c : ∀ᵐ x ∂volume.restrict halfSpace, p x = c := by
    have hpn_h (n : ℕ) : MemLp (p_n n) 2 (volume.restrict halfSpace) :=
      (memLp_mollify_bump ((memLp_indicator_iff_restrict measurableSet_halfSpace).2 hp2)
        (hEps_pos n)).restrict halfSpace
    have hMeas : TendstoInMeasure (volume.restrict halfSpace) (fun n => p_n n) atTop p :=
      tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num) (by norm_num)
        (fun n => (hpn_h n).aestronglyMeasurable) hp2.aestronglyMeasurable hp_conv_L2
    obtain ⟨φ, hφ_mono, hAe⟩ := hMeas.exists_seq_tendsto_ae
    filter_upwards [ae_restrict_mem measurableSet_halfSpace, hAe] with x hx hTend
    exact tendsto_nhds_unique hTend ((hp_pt x hx).comp hφ_mono.tendsto_atTop)
  have hc0 : c = 0 := by
    by_contra hc_ne
    have hEq_eLp : eLpNorm (fun _ : Cartesian => c) 2 (volume.restrict halfSpace) =
        eLpNorm p 2 (volume.restrict halfSpace) := eLpNorm_congr_ae (hp_ae_c.mono fun _ hx => hx.symm)
    rw [eLpNorm_const' c (by norm_num) (by norm_num), Measure.restrict_apply_univ,
      volume_halfSpace_eq_top, ENNReal.top_rpow_of_pos (by norm_num)] at hEq_eLp
    have hEnorm_ne : ‖c‖ₑ ≠ 0 := by simp [hc_ne]
    rw [ENNReal.mul_top hEnorm_ne] at hEq_eLp
    exact hp2.eLpNorm_lt_top.ne hEq_eLp.symm
  filter_upwards [hp_ae_c] with x hx; rw [hx, hc0]

end EnergyUniqueness

end DropFormation.Manuscript.AppA.Lemma05HalfSpaceEnergy
