import DropFormation.Manuscript.AppB.Lemma01
import DropFormation.Manuscript.AppC.Prop01AnalyticOperator
import DropFormation.Manuscript.AppC.Prop01CommutatorAndRemote
import DropFormation.Manuscript.AppC.Prop01CylinderDerivative
import DropFormation.Manuscript.AppC.Prop01LinearInverse
import DropFormation.Manuscript.AppC.Prop01Realization
import DropFormation.Manuscript.AppC.Prop01Rescaling
import DropFormation.Manuscript.AppC.Prop01Statement

/-!
# Proposition C.1 (`prop:cyl`) assembly

Wires the linear cylinder inverse (`Prop01LinearInverse`), the fixed-force
realization (`Prop01Realization`), the analytic operator and uniform derivative
bounds (`Prop01AnalyticOperator`), the cylinder Fréchet derivative multiplier
identification (`Prop01CylinderDerivative`), and the scaling reduction
(`Prop01Rescaling`) into `UnitProp01At` and `Prop01Statement.statement`,
parameterized on the commutator-perturbation and remote-localization estimates
from `Prop01CommutatorAndRemote`.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Prop01

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

open Prop01AnalyticOperator
open Prop01CommutatorAndRemote
open Prop01CylinderDerivative
open Prop01HolderRestriction
open Prop01LinearInverse
open Prop01Perturbation
open Prop01Realization
open Prop01RemoteGraphVelocity
open Prop01Rescaling
open WindowSetting
open Lemma04AngularKernelBounds (cylinderAngularSymbol)
open Lemma04DyadicMultiplier (lineMultiplier)
open Lemma04HolderInput (realProfileLInf realProfileLInf_ae)

noncomputable section

/-- Continuous linear embedding from `LineSupportedHolderProfile 2 σ M` into
`WindowPerturbation σ M = LineSupportedHolderProfile 2 σ (M + 1)`. -/
private def embedSupportCLM (σ M : ℝ) :
    LineSupportedHolderProfile 2 σ M →L[ℝ] WindowPerturbation σ M :=
  LinearMap.mkContinuous
    { toFun := fun w => ⟨w.val, fun z hz => w.zero_of_not_mem (by
        rintro ⟨hl, hr⟩
        apply hz
        exact ⟨by linarith, by linarith⟩)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun _ => by rw [one_mul]; rfl)

@[simp]
private lemma embedSupportCLM_val {σ M : ℝ} (w : LineSupportedHolderProfile 2 σ M) :
    (embedSupportCLM σ M w).val = w.val := rfl

@[simp]
private lemma embedSupportCLM_onReal {σ M : ℝ} (w : LineSupportedHolderProfile 2 σ M) :
    (embedSupportCLM σ M w).onReal = w.onReal := rfl

@[simp]
private lemma norm_embedSupportCLM_apply {σ M : ℝ} (w : LineSupportedHolderProfile 2 σ M) :
    ‖embedSupportCLM σ M w‖ = ‖w‖ := rfl

private lemma unitVelocityOp_graphOperator_of_small {σ M : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hM : 1 ≤ M)
    (L : LinearCylinderInverse σ M) (T : ℝ)
    {w : LineSupportedHolderProfile 2 σ M}
    (hwBall : embedSupportCLM σ M w ∈
      Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M))
    (hwSmall : ‖w‖ ≤ 1 / 56) :
    (∃ u p, IsRegularFixedForceSolution 1 T (fun z => 1 + w.onReal z) u p) ∧
      (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T (embedSupportCLM σ M w)).onReal =
        graphOperator 1 T (fun z => 1 + w.onReal z) := by
  obtain ⟨p, hSol, hVel⟩ :=
    unitVelocityOp_realizes_fixedForce hσ₀.le hσ₁.le hM L T hwBall
      (by simpa only [norm_embedSupportCLM_apply] using hwSmall)
  let g : ℝ → ℝ := fun z => 1 + w.onReal z
  have hg_eq : windowGraph 1 (embedSupportCLM σ M w) = g := by
    funext z
    simp [windowGraph, g, embedSupportCLM_onReal]
  rw [hg_eq] at hSol hVel
  let u := fun x => stretchingVelocity (backgroundStrain 1 T) x +
    unitDisturbance hσ₀.le hσ₁.le (by linarith) L T (embedSupportCLM σ M w) x
  have hEx : ∃ u' p', IsRegularFixedForceSolution 1 T g u' p' := ⟨u, p, hSol⟩
  have hFixEq : fixedForceVelocity 1 T g = hEx.choose := by
    dsimp only [fixedForceVelocity]
    split_ifs
    rfl
  have hSolFix : IsRegularFixedForceSolution 1 T g (fixedForceVelocity 1 T g)
      hEx.choose_spec.choose := by
    rw [hFixEq]
    exact hEx.choose_spec.choose_spec
  have hCont2 : ContDiff ℝ 2 g := contDiff_const.add w.val.contDiff
  have h0 (z : ℝ) : |w.onReal z| ≤ 1 / 56 := (w.val.abs_apply_le z).trans hwSmall
  have h1 (z : ℝ) : |deriv w.onReal z| ≤ 1 / 56 := by
    have ha := w.val.abs_iteratedDeriv_le (j := 1) (by norm_num) z
    rw [iteratedDeriv_one] at ha
    exact ha.trans hwSmall
  have h2 (z : ℝ) : |deriv (deriv w.onReal) z| ≤ 1 / 56 := by
    have ha := w.val.abs_iteratedDeriv_le (j := 2) (by norm_num) z
    rw [iteratedDeriv_succ, iteratedDeriv_one] at ha
    exact ha.trans hwSmall
  have hBand (z : ℝ) : 9 / 10 ≤ g z ∧ g z ≤ 11 / 10 := by
    have hz := abs_le.mp (h0 z)
    dsimp only [g]
    constructor <;> linarith
  have hSlope (z : ℝ) : |deriv g z| ≤ 1 / 40 := by
    have hD : deriv g z = deriv w.onReal z := by
      dsimp only [g]
      rw [deriv_const_add']
    rw [hD]
    exact (h1 z).trans (by norm_num)
  have hCurv (z : ℝ) : |g z * deriv (deriv g) z| ≤ 1 / 40 := by
    have hD : deriv g = deriv w.onReal := by
      funext t
      dsimp only [g]
      rw [deriv_const_add']
    rw [hD, abs_mul]
    have hgb : |g z| ≤ 11 / 10 := abs_le.mpr ⟨by linarith [(hBand z).1], (hBand z).2⟩
    exact (mul_le_mul hgb (h2 z) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hFlat : ∀ z ∉ Icc (-M) M, g z = 1 := by
    intro z hz
    dsimp only [g]
    rw [w.zero_of_not_mem hz, add_zero]
  refine ⟨hEx, ?_⟩
  rw [hVel]
  exact reducedGraphVelocity_eq_of_isRegularFixedForceSolution hM hCont2 hBand hSlope hCurv hFlat
    hSol hSolFix

/-- Assemble `UnitProp01At K σ k hσ₀ hσ₁` for any small radius `c₀ ≤ min (rOpConst C_L) (1 / 56)`
from an arbitrary commutator-perturbation estimate (clause 5) and remote-localization estimate
(clause 6) for the `unitVelocityOp` family. -/
theorem unitProp01At_of_commutator_and_remote
    (hB1 : AppB.Lemma01Statement.statement)
    {K σ : ℝ} {k : ℕ} (hK : 0 ≤ K) (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (_hk : 1 ≤ k)
    (C_L : ℝ) (_hCL : 0 ≤ C_L)
    (L_fam : ∀ {M : ℝ}, 1 ≤ M → { L : LinearCylinderInverse σ M // L.C = C_L })
    (c₀ : ℝ) (hc₀ : 0 < c₀) (hc₀_op : c₀ ≤ rOpConst C_L) (hc₀_56 : c₀ ≤ 1 / 56)
    (hComm :
      ∃ C_c > (0 : ℝ), ∃ p_c : ℝ, 0 ≤ p_c ∧
        ∀ (M : ℝ) (hM : 1 ≤ M) (T : ℝ), |T| ≤ K →
          let L := (L_fam hM).1
          let V : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ :=
            fun w => unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T (embedSupportCLM σ M w)
          ∀ (w : LineSupportedHolderProfile 2 σ M), ‖w‖ ≤ perturbationRadius c₀ M / 4 →
            ∀ w₃ : LineHolderProfile 3 σ, w₃.onReal = w.onReal →
              ∀ (f : LineSupportedHolderProfile 2 σ M) (f₁ : LineHolderProfile 1 σ),
                f₁.onReal = f.onReal →
                  ∃ dVf₀ Af : LineHolderProfile 0 σ,
                    dVf₀.onReal = ((fderiv ℝ V w) f).onReal ∧
                    Lp.toTemperedDistribution
                        (realProfileLInf Af.contDiff.continuous Af.abs_apply_le) =
                      lineMultiplier (cylinderAngularSymbol 1 (backgroundStrain 1 T))
                        (Lp.toTemperedDistribution
                          (realProfileLInf f.val.contDiff.continuous f.val.abs_apply_le)) ∧
                    ‖dVf₀ - Af‖ ≤ (C_c * (1 + M) ^ p_c) * ‖w₃‖ * ‖f₁‖)
    (hRemote :
      ∃ C_r > (0 : ℝ), ∃ p_r : ℝ, 0 ≤ p_r ∧ ∃ cstar > (0 : ℝ),
        ∀ (M : ℝ) (hM : 1 ≤ M) (T : ℝ), |T| ≤ K →
          let L := (L_fam hM).1
          let V : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ :=
            fun w => unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T (embedSupportCLM σ M w)
          ∀ (w : LineSupportedHolderProfile 2 σ M), ‖w‖ ≤ perturbationRadius c₀ M / 4 →
            ∀ (a d : ℝ) (hd : 0 ≤ d) (m : ℕ), 1 ≤ m → m ≤ k + 2 →
              ∀ f : Fin m → LineSupportedHolderProfile 2 σ M,
                (∃ i, ∀ z ∈ Icc (a - d) (a + d), (f i).onReal z = 0) →
                ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith only [hd])
                    hσ₀.le hσ₁.le ((iteratedFDeriv ℝ m V w) f)‖ ≤
                  (C_r * (1 + M) ^ p_r) * Real.exp (-cstar * d) * ∏ i, ‖f i‖) :
    UnitProp01At K σ k hσ₀ hσ₁ := by
  let _ := hB1
  obtain ⟨C_c, hCc_pos, p_c, hpc_nn, hComm_spec⟩ := hComm
  obtain ⟨C_r, hCr_pos, p_r, hpr_nn, cstar, hcstar_pos, hRemote_spec⟩ := hRemote
  let C_a : ℝ := (∑ m ∈ Finset.Icc 1 (k + 2), unitVelocityDerivBound m) + 1
  have hCa_pos : 0 < C_a := by
    have hS : 0 ≤ ∑ m ∈ Finset.Icc 1 (k + 2), unitVelocityDerivBound m :=
      Finset.sum_nonneg fun m _ => unitVelocityDerivBound_nonneg m
    dsimp [C_a]
    linarith
  let C_unif : ℝ := C_a * (1 + K) * (max 1 C_L) ^ (k + 3)
  have hCunif_pos : 0 < C_unif := by
    have h1 : 0 < 1 + K := by linarith
    have h2 : 0 < max 1 C_L := by positivity
    positivity
  let p_a : ℝ := (3 / 2 : ℝ) * ((k + 2 : ℕ) + 1)
  have hpa_nn : 0 ≤ p_a := by dsimp [p_a]; positivity
  let Cstar : ℝ := max C_unif (max C_c C_r)
  let pstar : ℝ := max p_a (max p_c p_r)
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le hCunif_pos (le_max_left _ _)
  have hpstar_nn : 0 ≤ pstar := le_trans hpa_nn (le_max_left _ _)
  refine ⟨c₀, hc₀, Cstar, hCstar_pos, pstar, hpstar_nn, cstar, hcstar_pos, ?_⟩
  intro M hM T hT
  let L := (L_fam hM).1
  have hLC : L.C = C_L := (L_fam hM).2
  let rM := perturbationRadius c₀ M
  let Pstar := Cstar * (1 + M) ^ pstar
  let V : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ :=
    fun w => unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T (embedSupportCLM σ M w)
  have h1M_ge : 1 ≤ 1 + M := by linarith
  have hPa_le : (1 + M) ^ p_a ≤ (1 + M) ^ pstar :=
    Real.rpow_le_rpow_of_exponent_le h1M_ge (le_max_left _ _)
  have hPc_le : (1 + M) ^ p_c ≤ (1 + M) ^ pstar :=
    Real.rpow_le_rpow_of_exponent_le h1M_ge (le_trans (le_max_left _ _) (le_max_right _ _))
  have hPr_le : (1 + M) ^ p_r ≤ (1 + M) ^ pstar :=
    Real.rpow_le_rpow_of_exponent_le h1M_ge (le_trans (le_max_right _ _) (le_max_right _ _))
  have hrM_pos : 0 < rM := by
    dsimp [rM, perturbationRadius]
    exact mul_pos hc₀ (Real.rpow_pos_of_pos (by linarith) _)
  have hrM_le_op : rM ≤ perturbationRadius (rOpConst L.C) M := by
    dsimp [rM, perturbationRadius]
    rw [hLC]
    exact mul_le_mul_of_nonneg_right hc₀_op (Real.rpow_nonneg (by linarith) _)
  have hw_ball {w : LineSupportedHolderProfile 2 σ M} (hw : ‖w‖ ≤ rM / 4) :
      embedSupportCLM σ M w ∈
        Metric.ball (0 : WindowPerturbation σ M) (perturbationRadius (rOpConst L.C) M) := by
    rw [Metric.mem_ball, dist_zero_right, norm_embedSupportCLM_apply]
    exact hw.trans_lt (lt_of_lt_of_le (by linarith [hrM_pos]) hrM_le_op)
  have hw_small {w : LineSupportedHolderProfile 2 σ M} (hw : ‖w‖ ≤ rM / 4) :
      ‖w‖ ≤ 1 / 56 := by
    have hpow : (1 + M) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1M_ge (by norm_num)
    have hrM_56 : rM ≤ 1 / 56 := by
      dsimp [rM, perturbationRadius]
      exact (mul_le_of_le_one_right hc₀.le hpow).trans hc₀_56
    exact hw.trans (by linarith [hrM_pos])
  refine ⟨V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause (1): realization + graphOperator
    intro w hw
    exact unitVelocityOp_graphOperator_of_small hσ₀ hσ₁ hM L T (hw_ball hw) (hw_small hw)
  · -- Clause (2): AnalyticOnNhd
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hAn : AnalyticAt ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T)
        (embedSupportCLM σ M w) :=
      (unitVelocityOp_analytic_and_bound hσ₀ hσ₁ hM L T).1 (embedSupportCLM σ M w) (hw_ball hw)
    exact hAn.comp ((embedSupportCLM σ M).analyticAt w)
  · -- Clause (3): uniform derivative bounds
    intro w hw m hm1 hmk f
    have hAn : AnalyticAt ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T)
        (embedSupportCLM σ M w) :=
      (unitVelocityOp_analytic_and_bound hσ₀ hσ₁ hM L T).1 (embedSupportCLM σ M w) (hw_ball hw)
    have hComp : iteratedFDeriv ℝ m V w =
        (iteratedFDeriv ℝ m (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T)
          (embedSupportCLM σ M w)).compContinuousLinearMap (fun _ => embedSupportCLM σ M) :=
      iteratedFDeriv_comp_clm_of_analyticAt (embedSupportCLM σ M)
        (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) m w hAn
    rw [hComp]
    change ‖iteratedFDeriv ℝ m (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T)
        (embedSupportCLM σ M w) (fun i => embedSupportCLM σ M (f i))‖ ≤ _
    have hNorm : ‖iteratedFDeriv ℝ m (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T)
        (embedSupportCLM σ M w) (fun i => embedSupportCLM σ M (f i))‖ ≤
        ‖iteratedFDeriv ℝ m (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T)
          (embedSupportCLM σ M w)‖ * ∏ i, ‖embedSupportCLM σ M (f i)‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    simp_rw [norm_embedSupportCLM_apply] at hNorm
    have hOpBd := unitVelocityOp_deriv_bound_explicit hσ₀ hσ₁ hM L T hm1 (hw_ball hw)
    have hUm : unitVelocityDerivBound m ≤ C_a := by
      have hm_mem : m ∈ Finset.Icc 1 (k + 2) := Finset.mem_Icc.mpr ⟨hm1, hmk⟩
      have hle : unitVelocityDerivBound m ≤ ∑ j ∈ Finset.Icc 1 (k + 2), unitVelocityDerivBound j :=
        Finset.single_le_sum (fun j _ => unitVelocityDerivBound_nonneg j) hm_mem
      dsimp [C_a]
      linarith
    have hTbd : 1 + |T| ≤ 1 + K := by linarith [hT]
    have hCLbd : (max 1 L.C) ^ (m + 1) ≤ (max 1 C_L) ^ (k + 3) := by
      rw [hLC]
      exact pow_le_pow_right₀ (le_max_left 1 C_L) (by omega)
    have hMbd : (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) ≤ (1 + M) ^ p_a := by
      refine Real.rpow_le_rpow_of_exponent_le h1M_ge ?_
      dsimp [p_a]
      have hm_cast : (m : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast hmk
      linarith
    have hCoef : unitVelocityDerivBound m * (1 + |T|) * (max 1 L.C) ^ (m + 1) *
        (1 + M) ^ ((3 / 2 : ℝ) * (m + 1)) ≤ Cstar * (1 + M) ^ pstar := by
      have h1 : unitVelocityDerivBound m * (1 + |T|) * (max 1 L.C) ^ (m + 1) ≤ C_unif := by
        dsimp [C_unif]
        refine mul_le_mul (mul_le_mul hUm hTbd (by positivity) hCa_pos.le) hCLbd
          (by positivity) (by positivity)
      have h2 : C_unif ≤ Cstar := le_max_left _ _
      exact (mul_le_mul h1 hMbd (by positivity) hCunif_pos.le).trans
        (mul_le_mul h2 hPa_le (by positivity) hCstar_pos.le)
    exact hNorm.trans (mul_le_mul_of_nonneg_right (hOpBd.trans hCoef)
      (Finset.prod_nonneg fun i _ => norm_nonneg (f i)))
  · -- Clause (4): cylinder Fréchet derivative at 0
    intro g
    have hDiff0 : DifferentiableAt ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T)
        (embedSupportCLM σ M 0) :=
      ((unitVelocityOp_analytic_and_bound hσ₀ hσ₁ hM L T).1 0
        (Metric.mem_ball_self (by
          dsimp [perturbationRadius]
          exact mul_pos (rOpConst_pos L.C) (Real.rpow_pos_of_pos (by linarith) _)))).differentiableAt
    have hFd : fderiv ℝ V 0 =
        (fderiv ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) 0).comp
          (embedSupportCLM σ M) := by
      have h0 : embedSupportCLM σ M 0 = 0 := map_zero _
      simpa only [V, Function.comp_def, h0, ContinuousLinearMap.fderiv] using
        fderiv_comp (0 : LineSupportedHolderProfile 2 σ M) hDiff0
          (embedSupportCLM σ M).differentiableAt
    have hEqg : fderiv ℝ V 0 g =
        fderiv ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) 0 (embedSupportCLM σ M g) := by
      rw [hFd]; rfl
    have hCyl := fderiv_unitVelocityOp_zero_eq_cylinderMultiplier hσ₀ hσ₁ hM L T
      (embedSupportCLM σ M g)
    dsimp only at hCyl
    have hCon : ∀ {a b : LineHolderProfile 1 σ}
        {ha : Continuous a.onReal} {hb : Continuous b.onReal}
        {ha' : ∀ z, |a.onReal z| ≤ ‖a‖} {hb' : ∀ z, |b.onReal z| ≤ ‖b‖},
        a = b →
          Lp.toTemperedDistribution (realProfileLInf ha ha') =
            Lp.toTemperedDistribution (realProfileLInf hb hb') := by
      rintro a _ ha hb ha' hb' rfl; rfl
    rw [hCon hEqg]
    exact hCyl
  · -- Clause (5): commutator perturbation bound
    intro w hw w₃ hw₃ f f₁ hf₁
    obtain ⟨dVf₀, Af, hdVf, hAf, hBd⟩ := hComm_spec M hM T hT w hw w₃ hw₃ f f₁ hf₁
    refine ⟨dVf₀, Af, hdVf, hAf, hBd.trans ?_⟩
    have hCc_le : C_c ≤ Cstar := le_trans (le_max_left _ _) (le_max_right _ _)
    have hProd : C_c * (1 + M) ^ p_c ≤ Pstar :=
      mul_le_mul hCc_le hPc_le (by positivity) hCstar_pos.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hProd (norm_nonneg w₃)) (norm_nonneg f₁)
  · -- Clause (6): remote localization bound
    intro w hw a d hd m hm1 hmk f hf
    have hBd := hRemote_spec M hM T hT w hw a d hd m hm1 hmk f hf
    refine hBd.trans ?_
    have hCr_le : C_r ≤ Cstar := le_trans (le_max_right _ _) (le_max_right _ _)
    have hProd : C_r * (1 + M) ^ p_r ≤ Pstar :=
      mul_le_mul hCr_le hPr_le (by positivity) hCstar_pos.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hProd (Real.exp_pos _).le)
      (Finset.prod_nonneg fun i _ => norm_nonneg (f i))

/-- Parameterized Proposition C.1 reduction to `Prop01Statement.statement`,
given unit-scale commutator and remote bounds at arbitrary `(K, σ, k)`. -/
theorem of_commutator_and_remote
    (hB1 : AppB.Lemma01Statement.statement)
    (hInputs :
      ∀ (K σ : ℝ) (k : ℕ), 0 ≤ K → ∀ (hσ₀ : 0 < σ) (hσ₁ : σ < 1), 1 ≤ k →
        ∃ (C_L : ℝ) (_hCL : 0 ≤ C_L)
          (L_fam : ∀ {M : ℝ}, 1 ≤ M → { L : LinearCylinderInverse σ M // L.C = C_L })
          (c₀ : ℝ) (_hc₀ : 0 < c₀) (_hc₀_op : c₀ ≤ rOpConst C_L) (_hc₀_56 : c₀ ≤ 1 / 56),
          (∃ C_c > (0 : ℝ), ∃ p_c : ℝ, 0 ≤ p_c ∧
            ∀ (M : ℝ) (hM : 1 ≤ M) (T : ℝ), |T| ≤ K →
              let L := (L_fam hM).1
              let V : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ :=
                fun w => unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T (embedSupportCLM σ M w)
              ∀ (w : LineSupportedHolderProfile 2 σ M), ‖w‖ ≤ perturbationRadius c₀ M / 4 →
                ∀ w₃ : LineHolderProfile 3 σ, w₃.onReal = w.onReal →
                  ∀ (f : LineSupportedHolderProfile 2 σ M) (f₁ : LineHolderProfile 1 σ),
                    f₁.onReal = f.onReal →
                      ∃ dVf₀ Af : LineHolderProfile 0 σ,
                        dVf₀.onReal = ((fderiv ℝ V w) f).onReal ∧
                        Lp.toTemperedDistribution
                            (realProfileLInf Af.contDiff.continuous Af.abs_apply_le) =
                          lineMultiplier (cylinderAngularSymbol 1 (backgroundStrain 1 T))
                            (Lp.toTemperedDistribution
                              (realProfileLInf f.val.contDiff.continuous f.val.abs_apply_le)) ∧
                        ‖dVf₀ - Af‖ ≤ (C_c * (1 + M) ^ p_c) * ‖w₃‖ * ‖f₁‖) ∧
          (∃ C_r > (0 : ℝ), ∃ p_r : ℝ, 0 ≤ p_r ∧ ∃ cstar > (0 : ℝ),
            ∀ (M : ℝ) (hM : 1 ≤ M) (T : ℝ), |T| ≤ K →
              let L := (L_fam hM).1
              let V : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ :=
                fun w => unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T (embedSupportCLM σ M w)
              ∀ (w : LineSupportedHolderProfile 2 σ M), ‖w‖ ≤ perturbationRadius c₀ M / 4 →
                ∀ (a d : ℝ) (hd : 0 ≤ d) (m : ℕ), 1 ≤ m → m ≤ k + 2 →
                  ∀ f : Fin m → LineSupportedHolderProfile 2 σ M,
                    (∃ i, ∀ z ∈ Icc (a - d) (a + d), (f i).onReal z = 0) →
                    ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith only [hd])
                        hσ₀.le hσ₁.le ((iteratedFDeriv ℝ m V w) f)‖ ≤
                      (C_r * (1 + M) ^ p_r) * Real.exp (-cstar * d) * ∏ i, ‖f i‖)) :
    Prop01Statement.statement := by
  refine prop01Statement_of_unit ?_
  intro K σ k hK hσ₀ hσ₁ hk
  obtain ⟨C_L, hCL, L_fam, c₀, hc₀, hc₀_op, hc₀_56, hComm, hRemote⟩ :=
    hInputs K σ k hK hσ₀ hσ₁ hk
  exact unitProp01At_of_commutator_and_remote hB1 hK hσ₀ hσ₁ hk C_L hCL L_fam
    c₀ hc₀ hc₀_op hc₀_56 hComm hRemote

/-- Full Proposition C.1 (`prop:cyl`) reduction from Appendix B Lemma B.1. -/
theorem of_inputs (hB1 : AppB.Lemma01Statement.statement) :
    Prop01Statement.statement := by
  refine of_commutator_and_remote hB1 ?_
  intro K σ k hK hσ₀ hσ₁ _hk
  obtain ⟨C_L, hCL, hExL⟩ := exists_linearCylinderInverse hB1 hσ₀ hσ₁
  let L_fam : ∀ {M : ℝ}, 1 ≤ M → { L : LinearCylinderInverse σ M // L.C = C_L } :=
    fun hM => ⟨(hExL hM).choose, (hExL hM).choose_spec⟩
  let c₀ : ℝ := min (commRadiusConst C_L) (remoteRadiusConst C_L)
  have hc₀ : 0 < c₀ := lt_min (commRadiusConst_pos C_L) (remoteRadiusConst_pos C_L)
  have hc₀_comm : c₀ ≤ commRadiusConst C_L := min_le_left _ _
  have hc₀_rem : c₀ ≤ remoteRadiusConst C_L := min_le_right _ _
  have hc₀_op : c₀ ≤ rOpConst C_L := hc₀_comm.trans (commRadiusConst_le_rOpConst C_L)
  have hc₀_56 : c₀ ≤ 1 / 56 := hc₀_rem.trans (remoteRadiusConst_le_56 C_L)
  refine ⟨C_L, hCL, L_fam, c₀, hc₀, hc₀_op, hc₀_56, ?_, ?_⟩
  · obtain ⟨C_c, hCc, p_c, hpc, hComm⟩ :=
      unitVelocityOp_commutator_bound hK hσ₀ hσ₁ hCL hc₀ hc₀_comm L_fam
    refine ⟨C_c, hCc, p_c, hpc, ?_⟩
    intro M hM T hT L V w hw w₃ hw₃ f f₁ hf₁
    have hEst := hComm M hM T hT w hw w₃ hw₃ f f₁ hf₁
    let dVf₀ : LineHolderProfile 0 σ := lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V w) f)
    let Af : LineHolderProfile 0 σ := lineHolder1To0 hσ₀.le hσ₁.le ((fderiv ℝ V 0) f)
    refine ⟨dVf₀, Af, rfl, ?_, hEst⟩
    have hDiff0 : DifferentiableAt ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T)
        (embedSupportCLM σ M 0) :=
      ((unitVelocityOp_analytic_and_bound hσ₀ hσ₁ hM L T).1 0
        (Metric.mem_ball_self (by
          dsimp [perturbationRadius]
          exact mul_pos (rOpConst_pos L.C) (Real.rpow_pos_of_pos (by linarith) _)))).differentiableAt
    have hFd : fderiv ℝ V 0 =
        (fderiv ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) 0).comp
          (embedSupportCLM σ M) := by
      have h0 : embedSupportCLM σ M 0 = 0 := map_zero _
      simpa only [V, Function.comp_def, h0, ContinuousLinearMap.fderiv] using
        fderiv_comp (0 : LineSupportedHolderProfile 2 σ M) hDiff0
          (embedSupportCLM σ M).differentiableAt
    have hEqf : fderiv ℝ V 0 f =
        fderiv ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) 0 (embedSupportCLM σ M f) := by
      rw [hFd]; rfl
    let dUf := fderiv ℝ (unitVelocityOp hσ₀.le hσ₁.le (by linarith) L T) 0 (embedSupportCLM σ M f)
    have hAf_onReal : Af.onReal = dUf.onReal := by
      dsimp only [Af, dUf]
      rw [lineHolder1To0_onReal, hEqf]
    have hLInf_eq :
        realProfileLInf Af.contDiff.continuous Af.abs_apply_le =
          realProfileLInf dUf.contDiff.continuous dUf.abs_apply_le := by
      apply Lp.ext
      have hEqFun : (fun z : ℝ => (Af.onReal z : ℂ)) = fun z : ℝ => (dUf.onReal z : ℂ) := by
        funext z
        rw [congrFun hAf_onReal z]
      exact (realProfileLInf_ae Af.contDiff.continuous Af.abs_apply_le).trans
        ((EventuallyEq.of_eq hEqFun).trans
          (realProfileLInf_ae dUf.contDiff.continuous dUf.abs_apply_le).symm)
    rw [hLInf_eq]
    exact fderiv_unitVelocityOp_zero_eq_cylinderMultiplier hσ₀ hσ₁ hM L T (embedSupportCLM σ M f)
  · exact unitVelocityOp_remote_bound hB1 hK hσ₀ hσ₁ hCL hc₀ hc₀_rem L_fam

/-- Proposition C.1 on the window operator estimates. -/
theorem result : Prop01Statement.statement :=
  of_inputs AppB.Lemma01.result

end

end DropFormation.Manuscript.AppC.Prop01
