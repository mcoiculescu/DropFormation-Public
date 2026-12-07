import DropFormation.Manuscript.S01.Theorem01Terminal
import DropFormation.Manuscript.S01.Theorem01ExteriorShift
import DropFormation.Manuscript.AppF.Lemma03LocalEstimates
import DropFormation.Manuscript.S05.Prop01ScreenedEnergy
import DropFormation.Manuscript.S08.PrecompactHolder
import DropFormation.Manuscript.AppA.Lemma05TubeCover
import DropFormation.Manuscript.AppG.ExteriorDriftCoefficients
import DropFormation.Manuscript.AppC.Lemma06WindowDivergence
import DropFormation.Manuscript.AppC.Lemma02PressureNorm
import DropFormation.Manuscript.S07.Lemma03Statement
import DropFormation.Manuscript.S07.Prop01LocalAnalytic
import DropFormation.Manuscript.AppG.ExteriorAbsorption
import DropFormation.Manuscript.AppG.ExteriorShift
import DropFormation.Manuscript.AppG.ExteriorShiftPullback
import DropFormation.Manuscript.AppG.ExteriorDriftWindow
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.S07.Lemma02HolderBridge
import DropFormation.Manuscript.AppG.Prop01HeightRegularity
import DropFormation.Manuscript.S07.Prop01GraphVelocityAnalytic

/-!
# Local exterior bounds and localization of the graph equation

Implements the first two paragraphs (`Local bounds for the Stokes field` and
`Localization of the graph equation`) of `proof-exterior.tex` (`ext:smooth-limit`).
-/

noncomputable section

namespace DropFormation.Manuscript.S01.Theorem01ExteriorLocal

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise Topology
open Theorem01SobolevInputs Theorem01Terminal Theorem01ExteriorShift
open AppA.Lemma02SlabSymmetry (SlabSymmetric)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma05Statement AppA.Lemma05TubeCover
open AppB.Lemma01LateralMeasure AppB.Lemma01MeanSubtraction AppB.Lemma01Statement
  AppB.Lemma01WeakSymmetry AppB.ScreenedPressureSlab
open AppB.Lemma01PolarAverage (wallPoint)
open AppC.Lemma02RampCancellation AppC.Lemma02Stress AppC.Lemma03WallPolar
open AppF.Lemma03LocalEstimates AppF.Lemma03Statement AppF.Lemma03WeakBalance
  AppF.Lemma03WindowEnergyForm AppF.Lemma04Statement AppF.Lemma05BootstrapPeriod
open AppG.Prop01InverseLift
open S02.Prop01 (tension)
open S02.Prop01Balance (sectionFlux sectionFlux_eq_disc sectionPoint)
open S03.Prop01 (deltaZero deltaZero_bounds)
open S05.Prop01JetScale (jetScale jetScale_nonneg)
open S05.Prop01Rate
  (μC μC_pos unitSlabKornConstant unitSlabKornConstant_pos unitSlabKornConstant_spec
   unitSlabPressureConstant unitSlabPressureConstant_pos unitSlabPressureConstant_spec)
open S05.Prop01ScreenedEnergy (affineMap frame_jet_of_contDiff)
open S05.Prop01SlabBounds
  (gradientDensity_le_three_opNorm_sq norm_strain_sq_le_strainDensity
   strainDensity_le_three_norm_strain_sq)

/-! ## Section 1: Exterior height, `C^{10}` derivative, and global closure bounds -/

private theorem closure_jet_le_small {C₅ CR0 ΨR Cσ ε T : ℝ} {H E R : ℝ → ℝ}
    {a : ℕ → ℝ → ℝ}
    (hε : 0 < ε) (hH_pos : ∀ s, 0 < H s)
    (hSmall : max 1 |C₅| * (max 1 |Cσ| * ε) ≤ min (1 / 400) (μC / 4))
    (hClos : ClosureEstimates C₅ CR0 ΨR Cσ ε T H E R a) :
    ∀ (s : ℝ) (j : ℕ), j ∈ Icc (1 : ℕ) 10 →
      |a j s| ≤ (μC / 4) ^ min (j : ℝ) (9 / 2 : ℝ) ∧ |a j s| ≤ 1 / 400 := by
  have hω_pos : 0 < omega := by
    unfold omega
    linarith only [deltaZero_bounds.2]
  have hC₅_abs : |C₅| ≤ max 1 |C₅| := le_max_right _ _
  have hCσ_abs : |Cσ| ≤ max 1 |Cσ| := le_max_right _ _
  have hCσ_nn : 0 ≤ max 1 |Cσ| := le_trans zero_le_one (le_max_left _ _)
  intro s j hj
  have hG := hClos.1 s j hj
  have hKappa : kappa = (9 / 2 : ℝ) := by unfold kappa alphaStar; norm_num
  rw [hKappa] at hG
  have hMin_pos : 0 < min (j : ℝ) (9 / 2 : ℝ) := by
    refine lt_min ?_ (by norm_num)
    exact_mod_cast (show 0 < j from lt_of_lt_of_le zero_lt_one hj.1)
  have hMin_ge1 : 1 ≤ min (j : ℝ) (9 / 2 : ℝ) := by
    refine le_min ?_ (by norm_num)
    exact_mod_cast hj.1
  have hAbsScale : |localScale Cσ ε (H s)| ≤ max 1 |Cσ| * ε := by
    unfold localScale envelope
    have hMin1 : min 1 (H s) ^ omega ≤ 1 :=
      Real.rpow_le_one (le_min zero_le_one (hH_pos s).le) (min_le_left _ _) hω_pos.le
    have hMin0 : 0 ≤ min 1 (H s) ^ omega :=
      Real.rpow_nonneg (le_min zero_le_one (hH_pos s).le) _
    rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_nonneg hMin0]
    calc
      (|Cσ| * ε) * min 1 (H s) ^ omega ≤ (max 1 |Cσ| * ε) * min 1 (H s) ^ omega :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCσ_abs hε.le) hMin0
      _ ≤ max 1 |Cσ| * ε := mul_le_of_le_one_right (mul_nonneg hCσ_nn hε.le) hMin1
  have hPowBase : C₅ * localScale Cσ ε (H s) ≤ μC / 4 := by
    have hAbsProd : |C₅ * localScale Cσ ε (H s)| ≤ max 1 |C₅| * (max 1 |Cσ| * ε) := by
      rw [abs_mul]
      exact mul_le_mul hC₅_abs hAbsScale (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
    exact (le_abs_self _).trans (hAbsProd.trans (hSmall.trans (min_le_right _ _)))
  have hPow_le : |a j s| ^ (1 / min (j : ℝ) (9 / 2 : ℝ)) ≤ μC / 4 := hG.trans hPowBase
  have hBase_nn : 0 ≤ |a j s| := abs_nonneg _
  have hBound : |a j s| ≤ (μC / 4) ^ min (j : ℝ) (9 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hBase_nn _) hPow_le hMin_pos.le
    rwa [← Real.rpow_mul hBase_nn, one_div_mul_cancel hMin_pos.ne', Real.rpow_one] at h1
  refine ⟨hBound, hBound.trans ?_⟩
  have hμ_inv400 : μC / 4 ≤ 1 / 400 := by
    linarith only [S05.Prop01Rate.μC_le_inv400]
  have hPow_le1 : (μC / 4) ^ min (j : ℝ) (9 / 2 : ℝ) ≤ μC / 4 := by
    have hμ_le1 : μC / 4 ≤ 1 := hμ_inv400.trans (by norm_num)
    calc
      (μC / 4) ^ min (j : ℝ) (9 / 2 : ℝ) ≤ (μC / 4) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos μC_pos (by norm_num)) hμ_le1 hMin_ge1
      _ = μC / 4 := Real.rpow_one _
  exact hPow_le1.trans hμ_inv400

theorem exterior_height_and_jet_bounds {s : ℝ} (setup : BootstrapSetup s)
    [Fact (0 < 1 / setup.ε)] {f : PeriodicSobolev (1 / setup.ε) s}
    (b : TerminalBundle setup f) {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (hSub : Icc a₀ b₀ ⊆ (periodicOrbit (1 / setup.ε) (b.Zlim b.sStar))ᶜ) :
    ∃ (t₀ c_min M_10 B_vel : ℝ), t₀ ∈ Ioo 0 b.T₁ ∧ 0 < c_min ∧ 0 ≤ M_10 ∧ 0 ≤ B_vel ∧
      ∀ t ∈ Ico t₀ b.T₁,
        (∀ z ∈ Icc a₀ b₀, c_min ≤ liftCircle (1 / setup.ε) (b.h t) z ∧
          liftCircle (1 / setup.ε) (b.h t) z ≤ b.Hout) ∧
        (∀ j ∈ Icc (1 : ℕ) 10, ∀ z ∈ Icc a₀ b₀,
          |iteratedDeriv j (liftCircle (1 / setup.ε) (b.h t)) z| ≤ M_10) ∧
        (∀ z : ℝ, jetScale (9 / 2 : ℝ) 6 (fun k => jet (liftCircle (1 / setup.ε) (b.h t)) k z) ≤
          μC / 4) ∧
        (∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 10,
          |jet (liftCircle (1 / setup.ε) (b.h t)) j z| ≤ 1 / 400) ∧
        (∀ x ∈ Icc a₀ b₀, |b.F.Q t x / (Real.pi * b.F.h t x ^ 2)| ≤ B_vel) := by
  let L : ℝ := 1 / setup.ε
  let U : Set ℝ := (periodicOrbit L (b.Zlim b.sStar))ᶜ
  have hU : IsOpen U := (isClosed_periodicOrbit L (b.Zlim b.sStar)).isOpen_compl
  have hUnif : TendstoUniformlyOn b.F.h b.Hlim (𝓝[<] b.T₁) (Icc a₀ b₀) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp b.hHlim_conv _ hSub isCompact_Icc
  have hSliceCont : ∀ᶠ t in 𝓝[<] b.T₁, ContinuousOn (b.F.h t) (Icc a₀ b₀) := by
    refine (show ∀ᶠ t in 𝓝[<] b.T₁, t ∈ Ioo 0 b.T₁ from Ioo_mem_nhdsLT b.hT₁).mono fun t ht => ?_
    rw [b.hF_h]
    exact ((b.hSmooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht.1, ht.2⟩))).mono (subset_univ _)
  have hHlim_cont : ContinuousOn b.Hlim (Icc a₀ b₀) :=
    hUnif.continuousOn hSliceCont.frequently
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hab.le) hHlim_cont
  let c_min : ℝ := b.Hlim z_min / 2
  have hc_pos : 0 < c_min := half_pos (b.hHlim_pos z_min (hSub hz_min_mem))
  have hHeight_ev : ∀ᶠ t in 𝓝[<] b.T₁, ∀ z ∈ Icc a₀ b₀, c_min ≤ liftCircle L (b.h t) z := by
    have hClose := (Metric.tendstoUniformlyOn_iff.mp hUnif) c_min hc_pos
    filter_upwards [hClose] with t ht z hz
    have hDist := ht z hz
    rw [Real.dist_eq, abs_sub_lt_iff] at hDist
    have hMinZ : 2 * c_min ≤ b.Hlim z := by
      dsimp only [c_min]
      linarith only [show b.Hlim z_min ≤ b.Hlim z from hz_min hz]
    rw [b.hF_h] at hDist
    linarith only [hDist.1, hMinZ]
  obtain ⟨B_vel0, hVel_ev⟩ := b.hExtVel (Icc a₀ b₀) isCompact_Icc hSub
  let B_vel := max B_vel0 0
  have hVel_ev' : ∀ᶠ t in 𝓝[<] b.T₁,
      ∀ x ∈ Icc a₀ b₀, |b.F.Q t x / (Real.pi * b.F.h t x ^ 2)| ≤ B_vel :=
    hVel_ev.mono fun t ht x hx => (ht x hx).trans (le_max_left _ _)
  have hIoo : ∀ᶠ t in 𝓝[<] b.T₁, t ∈ Ioo 0 b.T₁ := Ioo_mem_nhdsLT b.hT₁
  have hLate := hIoo.and (hHeight_ev.and hVel_ev')
  obtain ⟨t_raw, ht_raw, hBody⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset b.hT₁).mp hLate
  let t₀ : ℝ := (t_raw + b.T₁) / 2
  have ht_raw_0 : 0 ≤ t_raw := ht_raw.1
  have ht_raw_T : t_raw < b.T₁ := ht_raw.2
  have ht₀ : t₀ ∈ Ioo 0 b.T₁ := ⟨by dsimp [t₀]; linarith [b.hT₁], by dsimp [t₀]; linarith⟩
  have ht₀_raw : t_raw < t₀ := by dsimp [t₀]; linarith
  let M_10 : ℝ := (Finset.Icc 1 10).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩⟩
    fun j : ℕ => c_min⁻¹ ^ (j - 1) * (1 / 400 : ℝ)
  have hM10_nn : 0 ≤ M_10 := by
    have hMem : (1 : ℕ) ∈ Finset.Icc 1 10 := Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩
    exact le_trans (by positivity)
      (Finset.le_sup' (fun j : ℕ => c_min⁻¹ ^ (j - 1) * (1 / 400 : ℝ)) hMem)
  refine ⟨t₀, c_min, M_10, B_vel, ht₀, hc_pos, hM10_nn, le_max_right _ _, fun t ht => ?_⟩
  have ht_ico : t ∈ Ico 0 b.T₁ := ⟨ht₀.1.le.trans ht.1, ht.2⟩
  have ht_data := hBody ⟨ht₀_raw.trans_le ht.1, ht.2⟩
  have hH_pos : ∀ s, 0 < labelHeight b.h b.Z t s := fun s =>
    b.hEvo.2.1 t ht_ico (b.Z s t : AddCircle L)
  have hGlobJet : ∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 10,
      |jet (liftCircle L (b.h t)) j z| ≤ (μC / 4) ^ min (j : ℝ) (9 / 2 : ℝ) ∧
      |jet (liftCircle L (b.h t)) j z| ≤ 1 / 400 := by
    intro z j hj
    let s := b.A z t
    have hZeq : b.Z s t = z := b.hRed.inverseLeft z t ht_ico
    have hJetEq : labelJet b.h b.Z t j s = jet (liftCircle L (b.h t)) j z := by
      unfold labelJet AppF.Prop01Model.scaledEulerianJet jet
      rw [hZeq]
    rw [← hJetEq]
    exact closure_jet_le_small setup.hε hH_pos setup.hWindowSmall (b.hClos t ht_ico) s j hj
  refine ⟨fun z hz => ⟨ht_data.2.1 z hz, ?_⟩, fun j hj z hz => ?_, fun z => ?_,
    fun z j hj => (hGlobJet z j hj).2, ht_data.2.2⟩
  · have hZeq : b.Z (b.A z t) t = z := b.hRed.inverseLeft z t ht_ico
    simpa only [labelHeight, hZeq] using b.hH_upper t ht_ico (b.A z t)
  · have hc_z : c_min ≤ liftCircle L (b.h t) z := ht_data.2.1 z hz
    have hJ : |jet (liftCircle L (b.h t)) j z| ≤ 1 / 400 := (hGlobJet z j hj).2
    have hPosZ : 0 < liftCircle L (b.h t) z := hc_pos.trans_le hc_z
    have hPowPos : 0 < liftCircle L (b.h t) z ^ (j - 1) := pow_pos hPosZ _
    have hEqJ : |iteratedDeriv j (liftCircle L (b.h t)) z| =
        (liftCircle L (b.h t) z ^ (j - 1))⁻¹ * |jet (liftCircle L (b.h t)) j z| := by
      unfold jet
      rw [abs_mul, abs_of_pos hPowPos, inv_mul_cancel_left₀ hPowPos.ne']
    rw [hEqJ]
    have hInv_le : (liftCircle L (b.h t) z ^ (j - 1))⁻¹ ≤ c_min⁻¹ ^ (j - 1) := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hPosZ.le) ((inv_le_inv₀ hPosZ hc_pos).mpr hc_z) _
    have hj_fin : j ∈ Finset.Icc 1 10 := Finset.mem_Icc.mpr hj
    calc
      (liftCircle L (b.h t) z ^ (j - 1))⁻¹ * |jet (liftCircle L (b.h t)) j z|
          ≤ c_min⁻¹ ^ (j - 1) * (1 / 400 : ℝ) :=
            mul_le_mul hInv_le hJ (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hc_pos.le) _)
      _ ≤ M_10 := Finset.le_sup' (fun j : ℕ => c_min⁻¹ ^ (j - 1) * (1 / 400 : ℝ)) hj_fin
  · unfold jetScale
    have hSup : ((Finset.Icc 1 6).sup fun j =>
        Real.toNNReal (|jet (liftCircle L (b.h t)) j z| ^ (1 / min (j : ℝ) (9 / 2 : ℝ)))) ≤
        Real.toNNReal (μC / 4) := by
      refine Finset.sup_le fun j hj => Real.toNNReal_le_toNNReal ?_
      have hj10 : j ∈ Icc (1 : ℕ) 10 :=
        ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (by norm_num)⟩
      have hMinPos : 0 < min (j : ℝ) (9 / 2 : ℝ) := lt_min (by exact_mod_cast hj10.1) (by norm_num)
      have hB := (hGlobJet z j hj10).1
      calc
        |jet (liftCircle L (b.h t)) j z| ^ (1 / min (j : ℝ) (9 / 2 : ℝ))
            ≤ ((μC / 4) ^ min (j : ℝ) (9 / 2 : ℝ)) ^ (1 / min (j : ℝ) (9 / 2 : ℝ)) :=
              Real.rpow_le_rpow (abs_nonneg _) hB (one_div_nonneg.mpr hMinPos.le)
        _ = μC / 4 := by
              rw [← Real.rpow_mul (div_nonneg μC_pos.le (by norm_num)),
                mul_one_div_cancel hMinPos.ne', Real.rpow_one]
    have hVal := NNReal.coe_le_coe.mpr hSup
    rwa [Real.coe_toNNReal _ (div_nonneg μC_pos.le (by norm_num))] at hVal

/-! ## Section 2: Uniform local `L²` bounds for `(u, π)` on exterior slabs -/

private theorem frame_jet_window {hl : ℝ → ℝ} (hh : ContDiff ℝ 6 hl) {Z ρ : ℝ}
    (hρ : 0 < ρ) {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6) (x : ℝ) :
    S05.Prop01JetIdentities.jet (radiusFrame hl Z ρ) j x =
      S05.Prop01JetIdentities.jet hl j (Z + ρ * x) :=
  frame_jet_of_contDiff hh hρ hj1 hj6 x

private theorem radiusFrame_window_bounds {hl : ℝ → ℝ} (hh : ContDiff ℝ 6 hl)
    (hp : ∀ z, 0 < hl z) (hGlob : ∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 10, |jet hl j z| ≤ 1 / 400)
    (hJetμ : ∀ z : ℝ, jetScale (9 / 2 : ℝ) 6 (fun k => jet hl k z) ≤ μC / 4)
    (z₀ : ℝ) :
    let R := hl z₀
    let hb := radiusFrame hl z₀ R
    (∀ x, |x| < 2 → hb x ∈ Icc (9 / 10 : ℝ) (11 / 10)) ∧
    (∀ x ∈ Ioo (-1 : ℝ) 1, |deriv hb x| ≤ 1 / 20) ∧
    (∀ x ∈ Ioo (-1 : ℝ) 1, |deriv (deriv hb) x| ≤ 1 / 20) ∧
    (∀ x, gradedSize hb x ≤ 1) ∧
    (∀ x, 4 * |jet hb 1 x| ≤ μC ∧ 4 * |jet hb 2 x| ≤ μC) := by
  intro R hb
  have hR : 0 < R := hp z₀
  have hSlope_hl : ∀ z, |deriv hl z| ≤ 1 / 400 := fun z => by
    have h1 := hGlob z 1 ⟨le_rfl, by norm_num⟩
    simpa only [jet, Nat.sub_self, pow_zero, one_mul, iteratedDeriv_one] using h1
  have hBand : ∀ x, |x| < 2 → hb x ∈ Icc (9 / 10 : ℝ) (11 / 10) := by
    intro x hx
    have hMV := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => ((hh.differentiable (by decide) z).hasDerivAt.hasDerivWithinAt))
      (fun z _ => by simpa only [Real.norm_eq_abs] using hSlope_hl z)
      (mem_univ z₀) (mem_univ (z₀ + R * x))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMV
    have hDiff : |hb x - 1| ≤ 1 / 200 := by
      have h1 : |hl (z₀ + R * x) - hl z₀| ≤ (1 / 400 : ℝ) * (2 * R) := by
        calc
          |hl (z₀ + R * x) - hl z₀| ≤ (1 / 400 : ℝ) * |(z₀ + R * x) - z₀| := hMV
          _ = (1 / 400 : ℝ) * (R * |x|) := by rw [add_sub_cancel_left, abs_mul, abs_of_pos hR]
          _ ≤ (1 / 400 : ℝ) * (R * 2) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hx.le hR.le) (by norm_num)
          _ = (1 / 400 : ℝ) * (2 * R) := by ring
      change |hl (z₀ + R * x) / R - 1| ≤ 1 / 200
      rw [show hl (z₀ + R * x) / R - 1 = (hl (z₀ + R * x) - R) / R by field_simp [hR.ne'],
        abs_div, abs_of_pos hR, div_le_iff₀ hR]
      dsimp only [R] at h1 ⊢
      linarith only [h1]
    rw [abs_sub_le_iff] at hDiff
    exact ⟨by linarith only [hDiff.2], by linarith only [hDiff.1]⟩
  have hJet_hb : ∀ x, ∀ j ∈ Icc (1 : ℕ) 6, |jet hb j x| ≤ 1 / 400 := by
    intro x j hj
    change |S05.Prop01JetIdentities.jet hb j x| ≤ 1 / 400
    rw [frame_jet_window hh hR hj.1 hj.2 x]
    exact hGlob _ j ⟨hj.1, hj.2.trans (by norm_num)⟩
  have hSlope_hb : ∀ x ∈ Ioo (-1 : ℝ) 1, |deriv hb x| ≤ 1 / 20 := fun x _ => by
    have h1 := hJet_hb x 1 ⟨le_rfl, by norm_num⟩
    have h1' : |deriv hb x| ≤ 1 / 400 := by
      simpa only [jet, Nat.sub_self, pow_zero, one_mul, iteratedDeriv_one] using h1
    exact h1'.trans (by norm_num)
  have hCurv_hb : ∀ x ∈ Ioo (-1 : ℝ) 1, |deriv (deriv hb) x| ≤ 1 / 20 := fun x hx => by
    have h2 := hJet_hb x 2 ⟨by norm_num, by norm_num⟩
    have hB := hBand x (by rw [abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hId : hb x * deriv (deriv hb) x = jet hb 2 x := by
      simp only [jet, iteratedDeriv_succ, iteratedDeriv_zero, show (2 : ℕ) - 1 = 1 from rfl,
        pow_one]
    have hAbs : |hb x| * |deriv (deriv hb) x| ≤ 1 / 400 := by
      rw [← abs_mul, hId]; exact h2
    have hLb : (9 / 10 : ℝ) ≤ |hb x| := by
      rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hB.1)]; exact hB.1
    nlinarith [abs_nonneg (deriv (deriv hb) x)]
  have hGrade : ∀ x, gradedSize hb x ≤ 1 := by
    intro x
    unfold gradedSize
    have h1 : |jet hb 1 x| ≤ 1 := (hJet_hb x 1 ⟨le_rfl, by norm_num⟩).trans (by norm_num)
    have hSq (k : ℕ) (hk : k ∈ Icc (1 : ℕ) 6) : Real.sqrt |jet hb k x| ≤ 1 :=
      Real.sqrt_le_one.mpr ((hJet_hb x k hk).trans (by norm_num))
    exact max_le h1 (max_le (hSq 2 ⟨by norm_num, by norm_num⟩)
      (max_le (hSq 3 ⟨by norm_num, by norm_num⟩) (hSq 4 ⟨by norm_num, by norm_num⟩)))
  have hδ : ∀ x, 4 * |jet hb 1 x| ≤ μC ∧ 4 * |jet hb 2 x| ≤ μC := by
    intro x
    have hJS := hJetμ (z₀ + R * x)
    have h1 : |jet hb 1 x| ≤ μC / 4 := by
      change |S05.Prop01JetIdentities.jet hb 1 x| ≤ μC / 4
      rw [frame_jet_window hh hR le_rfl (by norm_num) x]
      have hMem : (1 : ℕ) ∈ Finset.Icc 1 6 := Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩
      have hSup := Finset.le_sup (f := fun j =>
        Real.toNNReal (|jet hl j (z₀ + R * x)| ^ (1 / min (j : ℝ) (9 / 2 : ℝ)))) hMem
      have hVal := (NNReal.coe_le_coe.mpr hSup).trans hJS
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _)] at hVal
      change |jet hl 1 (z₀ + R * x)| ^ (1 / min ((1 : ℕ) : ℝ) (9 / 2 : ℝ)) ≤ μC / 4 at hVal
      have hVal' : |jet hl 1 (z₀ + R * x)| ≤ μC / 4 := by
        simpa only [Nat.cast_one, show min (1 : ℝ) (9 / 2 : ℝ) = 1 by norm_num,
          div_one, Real.rpow_one] using hVal
      exact hVal'
    have h2 : |jet hb 2 x| ≤ μC / 4 := by
      change |S05.Prop01JetIdentities.jet hb 2 x| ≤ μC / 4
      rw [frame_jet_window hh hR (by norm_num) (by norm_num) x]
      have hMem : (2 : ℕ) ∈ Finset.Icc 1 6 := Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
      have hSup := Finset.le_sup (f := fun j =>
        Real.toNNReal (|jet hl j (z₀ + R * x)| ^ (1 / min (j : ℝ) (9 / 2 : ℝ)))) hMem
      have hVal := (NNReal.coe_le_coe.mpr hSup).trans hJS
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _)] at hVal
      change |jet hl 2 (z₀ + R * x)| ^ (1 / min ((2 : ℕ) : ℝ) (9 / 2 : ℝ)) ≤ μC / 4 at hVal
      have hMin2 : min ((2 : ℕ) : ℝ) (9 / 2 : ℝ) = 2 := by norm_num
      rw [hMin2] at hVal
      have hSq := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hVal (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Real.rpow_mul (abs_nonneg _), show (1 / (2 : ℝ)) * 2 = 1 by norm_num,
        Real.rpow_one] at hSq
      have hμ_le1 : (μC / 4) ^ (2 : ℝ) ≤ μC / 4 := by
        have h1 : μC / 4 ≤ 1 := by linarith only [S05.Prop01Rate.μC_le_inv400]
        calc
          (μC / 4) ^ (2 : ℝ) ≤ (μC / 4) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (div_pos μC_pos (by norm_num)) h1 (by norm_num)
          _ = μC / 4 := Real.rpow_one _
      exact hSq.trans hμ_le1
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  exact ⟨hBand, hSlope_hb, hCurv_hb, hGrade, hδ⟩

private theorem flux_eq_F_Q {s : ℝ} (setup : BootstrapSetup s)
    [Fact (0 < 1 / setup.ε)] {f : PeriodicSobolev (1 / setup.ε) s}
    (b : TerminalBundle setup f) {t : ℝ} (ht : t ∈ Ioo 0 b.T₁) (x : ℝ) :
    sectionFlux (b.h t) (b.u t) x = b.F.Q t x := by
  let L : ℝ := 1 / setup.ε
  have ht_ico : t ∈ Ico 0 b.T₁ := ⟨ht.1.le, ht.2⟩
  let l := b.A x t
  have hx_eq : b.Z l t = x := b.hRed.inverseLeft x t ht_ico
  have h1 : HasDerivWithinAt (fun r => b.Z l r)
      (sectionFlux (b.h t) (b.u t) x / (Real.pi * liftCircle L (b.h t) x ^ 2))
      (Ico 0 b.T₁) t := by
    simpa only [hx_eq, S02.Prop01.meanVelocity, sectionFlux, S02.Prop01.flux] using
      b.hRed.inverseTime l t ht_ico
  have h2 : HasDerivWithinAt (fun r => b.F.Z r l) (b.F.V t l) (Ioo 0 b.T₁) t :=
    (b.F.Z_time t ht l).hasDerivWithinAt
  have h1' : HasDerivWithinAt (fun r => b.F.Z r l)
      (sectionFlux (b.h t) (b.u t) x / (Real.pi * liftCircle L (b.h t) x ^ 2))
      (Ioo 0 b.T₁) t := by
    refine (h1.mono Ioo_subset_Ico_self).congr (fun r hr => b.hF_Z r hr l) (b.hF_Z t ht l)
  have hEqV : sectionFlux (b.h t) (b.u t) x / (Real.pi * liftCircle L (b.h t) x ^ 2) = b.F.V t l :=
    (h1'.derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht)).symm.trans
      (h2.derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht))
  rw [b.F.V_eq t ht l, b.hF_Z t ht l, hx_eq, b.hF_h] at hEqV
  have hDen : Real.pi * liftCircle L (b.h t) x ^ 2 ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (b.hEvo.2.1 t ht_ico (x : AddCircle L)).ne')
  change sectionFlux (b.h t) (b.u t) x / (Real.pi * liftCircle L (b.h t) x ^ 2) =
    b.F.Q t x / (Real.pi * liftCircle L (b.h t) x ^ 2) at hEqV
  exact mul_right_cancel₀ hDen ((div_eq_div_iff hDen hDen).mp hEqV)

private theorem localSize_le_five_halves {hb : ℝ → ℝ} {Tt M : ℝ} (hM : 0 < M)
    (hT : ∀ z, 0 < Tt / hb z ∧ Tt / hb z < 3 / 2)
    (hG : ∀ z, gradedSize hb z ≤ 1) :
    localSize hb Tt M ≤ 5 / 2 := by
  have hPt (x : ℝ) (_ : |x| < M) : (1 + |Tt / hb x|) * gradedSize hb x ≤ 5 / 2 := by
    have hC : 1 + |Tt / hb x| ≤ 5 / 2 := by rw [abs_of_pos (hT x).1]; linarith only [(hT x).2]
    calc
      (1 + |Tt / hb x|) * gradedSize hb x ≤ (5 / 2) * gradedSize hb x :=
        mul_le_mul_of_nonneg_right hC (gradedSize_nonneg _ _)
      _ ≤ 5 / 2 := mul_le_of_le_one_right (by norm_num) (hG x)
  have hNE : {r | ∃ x, |x| < M ∧ r = (1 + |Tt / hb x|) * gradedSize hb x}.Nonempty :=
    ⟨(1 + |Tt / hb 0|) * gradedSize hb 0, 0, by simpa only [abs_zero] using hM, rfl⟩
  exact csSup_le hNE fun _ ⟨x, hx, hEq⟩ => hEq ▸ hPt x hx

private theorem screenedSize_le_five_halves {hb : ℝ → ℝ} {Tt μ M : ℝ} (hM : 0 < M)
    (hμ : 0 ≤ μ) (hT : ∀ z, 0 < Tt / hb z ∧ Tt / hb z < 3 / 2)
    (hG : ∀ z, gradedSize hb z ≤ 1) :
    screenedSize hb Tt μ M ≤ 5 / 2 := by
  have hPt (x y : ℝ) (_ : |y| < M + 201 / 100) :
      Real.exp (-μ * naturalDistance hb x y / 4) * ((1 + |Tt / hb x|) * gradedSize hb x ^ 2) ≤ 5 / 2 := by
    have hExp : Real.exp (-μ * naturalDistance hb x y / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (abs_nonneg _)) (by norm_num))
    have hC : 1 + |Tt / hb x| ≤ 5 / 2 := by rw [abs_of_pos (hT x).1]; linarith only [(hT x).2]
    have hG2 : gradedSize hb x ^ 2 ≤ 1 := by
      have h0 := gradedSize_nonneg hb x
      nlinarith only [h0, hG x]
    have hProd : (1 + |Tt / hb x|) * gradedSize hb x ^ 2 ≤ 5 / 2 :=
      (mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans
        (mul_le_of_le_one_right (by norm_num) hG2)
    calc
      Real.exp (-μ * naturalDistance hb x y / 4) * ((1 + |Tt / hb x|) * gradedSize hb x ^ 2)
          ≤ 1 * (5 / 2) := mul_le_mul hExp hProd (mul_nonneg (by positivity) (sq_nonneg _)) zero_le_one
      _ = 5 / 2 := one_mul _
  have h0y : |(0 : ℝ)| < M + 201 / 100 := by rw [abs_zero]; linarith only [hM]
  have hNE : {r | ∃ x y, |y| < M + 201 / 100 ∧
      r = Real.exp (-μ * naturalDistance hb x y / 4) *
        ((1 + |Tt / hb x|) * gradedSize hb x ^ 2)}.Nonempty :=
    ⟨Real.exp (-μ * naturalDistance hb 0 0 / 4) * ((1 + |Tt / hb 0|) * gradedSize hb 0 ^ 2),
      0, 0, h0y, rfl⟩
  exact csSup_le hNE fun _ ⟨x, y, hy, hEq⟩ => hEq ▸ hPt x y hy

private theorem volume_real_ball_transverse_one :
    volume.real (Metric.ball (0 : Transverse) 1) = Real.pi := by
  rw [Measure.real_def, EuclideanSpace.volume_ball]
  have hCard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hCard, show ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
    Real.Gamma_one, mul_one, div_one, Real.sq_sqrt Real.pi_pos.le, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal Real.pi_pos.le]

private theorem unitSlab_volume_real_bounds {hb : ℝ → ℝ}
    (hBounds : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ hb z ∧ hb z ≤ 11 / 10) :
    0 < volume (unitSlab hb 1) ∧ volume (unitSlab hb 1) < (⊤ : ℝ≥0∞) ∧
      volume.real (unitSlab hb 1) ≤ volume.real (Metric.ball (0 : Cartesian) 2) ∧
      volume.real (Metric.ball (0 : Cartesian) (1 / 4)) ≤ volume.real (unitSlab hb 1) := by
  have hV := unitSlab_volume_pos_lt_top (by norm_num) (by norm_num)
    (fun z hz => (hBounds z hz).1) (fun z hz => (hBounds z hz).2)
  have hBallSub : Metric.ball (0 : Cartesian) (1 / 4) ⊆ unitSlab hb 1 :=
    Metric.ball_subset_closedBall.trans (closedBall_subset_unitSlab (by norm_num) fun z hz => (hBounds z hz).1)
  have hBallSup : unitSlab hb 1 ⊆ Metric.ball (0 : Cartesian) 2 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hNormSq : ‖x‖ ^ 2 < 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hTr : x 0 ^ 2 + x 1 ^ 2 = ‖transversePart x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
      have hT : ‖transversePart x‖ < 11 / 10 := hx.2.trans_le (hBounds (x 2) (abs_lt.mp hx.1)).2
      have hTsq : x 0 ^ 2 + x 1 ^ 2 < (11 / 10 : ℝ) ^ 2 := by
        rw [hTr]
        exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hT
      have hZsq : x 2 ^ 2 < 1 ^ 2 := by
        rw [← sq_abs (x 2)]
        exact (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr hx.1
      linarith only [hTsq, hZsq]
    exact (sq_lt_sq₀ (norm_nonneg x) zero_le_two).mp hNormSq
  have hFin2 : volume (Metric.ball (0 : Cartesian) 2) < (⊤ : ℝ≥0∞) :=
    (isCompact_closedBall (0 : Cartesian) 2).measure_lt_top.trans_le'
      (measure_mono Metric.ball_subset_closedBall)
  exact ⟨hV.1, hV.2, ENNReal.toReal_mono hFin2.ne (measure_mono hBallSup),
    ENNReal.toReal_mono hV.2.ne (measure_mono hBallSub)⟩

private theorem windowEnergy_unitSlab_strain_le {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 6 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p)
    (hGlob : ∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 10, |jet (liftCircle L h) j z| ≤ 1 / 400)
    (hJetμ : ∀ z : ℝ, jetScale (9 / 2 : ℝ) 6 (fun k => jet (liftCircle L h) k z) ≤ μC / 4)
    (hTens : ∀ z : ℝ, 0 < tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / liftCircle L h z ∧
      tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / liftCircle L h z < 3 / 2)
    (z₀ : ℝ) :
    let hl := liftCircle L h
    let R := hl z₀
    let hb := radiusFrame hl z₀ R
    let u_win := windowVelocity u z₀ R 0
    ∫ x in unitSlab hb 1, strainDensity (fderiv ℝ u_win x) ≤
      6 * (energyConstant * (2 ^ 3 * (5 / 2 : ℝ) ^ 2 + (2 + 3) * μC⁻¹ * (5 / 2 : ℝ) ^ 2) +
        volume.real (Metric.ball (0 : Cartesian) 2)) := by
  intro hl R hb u_win
  have hR : 0 < R := hp (z₀ : AddCircle L)
  have hL : 0 < L := Fact.out
  have hL' : 0 < R⁻¹ * L := mul_pos (inv_pos.mpr hR) hL
  let _ : Fact (0 < R⁻¹ * L) := ⟨hL'⟩
  let h_f := frameRadius h z₀ R hL hR
  let u_f := frameVelocity u z₀ R hL hR
  let p_f := framePressure p z₀ R hL hR
  have hB := radiusFrame_window_bounds hh (fun z => hp (z : AddCircle L)) hGlob hJetμ z₀
  have hBand : ∀ x, |x| < 2 → hb x ∈ Icc (1 / 2 : ℝ) 2 := fun x hx =>
    ⟨by linarith only [(hB.1 x hx).1], by linarith only [(hB.1 x hx).2]⟩
  have hWinEst := windowEnergyEstimate_of_classicalStokes (hh.of_le (by norm_num)) hp hs hR
    (by norm_num : (1 : ℝ) ≤ 2) μC_pos le_rfl (c := 0) hBand hB.2.2.2.1 hB.2.2.2.2
  let Tt := tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / R
  have hT_ratio : ∀ z : ℝ, 0 < Tt / hb z ∧ Tt / hb z < 3 / 2 := fun z => by
    have hZ := hTens (z₀ + R * z)
    have hEq : Tt / hb z = tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / hl (z₀ + R * z) := by
      dsimp only [Tt, hb, radiusFrame]
      field_simp [hR.ne']
    rwa [hEq]
  have hLocSz : localSize hb Tt 2 ≤ 5 / 2 := localSize_le_five_halves (by norm_num) hT_ratio hB.2.2.2.1
  have hScrSz : screenedSize hb Tt μC 2 ≤ 5 / 2 :=
    screenedSize_le_five_halves (by norm_num) μC_pos.le hT_ratio hB.2.2.2.1
  have hLocSz_nn : 0 ≤ localSize hb Tt 2 := by
    have hBdd : BddAbove {r | ∃ x, |x| < (2 : ℝ) ∧ r = (1 + |Tt / hb x|) * gradedSize hb x} :=
      ⟨5 / 2, fun _ ⟨x, _, hEq⟩ => by
        rw [hEq]
        have hC : 1 + |Tt / hb x| ≤ 5 / 2 := by
          rw [abs_of_pos (hT_ratio x).1]; linarith only [(hT_ratio x).2]
        exact (mul_le_mul_of_nonneg_right hC (gradedSize_nonneg _ _)).trans
          (mul_le_of_le_one_right (by norm_num) (hB.2.2.2.1 x))⟩
    exact (mul_nonneg (by positivity) (gradedSize_nonneg hb 0)).trans
      (le_csSup hBdd ⟨0, by rw [abs_zero]; norm_num, rfl⟩)
  have hScrSz_nn : 0 ≤ screenedSize hb Tt μC 2 := by
    have hBdd : BddAbove {r | ∃ x y, |y| < (2 : ℝ) + 201 / 100 ∧
        r = Real.exp (-μC * naturalDistance hb x y / 4) *
          ((1 + |Tt / hb x|) * gradedSize hb x ^ 2)} :=
      ⟨5 / 2, fun _ ⟨x, y, _, hEq⟩ => by
        rw [hEq]
        have hExp : Real.exp (-μC * naturalDistance hb x y / 4) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr μC_pos.le) (abs_nonneg _)) (by norm_num))
        have hC : 1 + |Tt / hb x| ≤ 5 / 2 := by
          rw [abs_of_pos (hT_ratio x).1]; linarith only [(hT_ratio x).2]
        have hG2 : gradedSize hb x ^ 2 ≤ 1 := by
          have := gradedSize_nonneg hb x; nlinarith only [this, hB.2.2.2.1 x]
        exact (mul_le_mul hExp ((mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans
          (mul_le_of_le_one_right (by norm_num) hG2))
          (mul_nonneg (by positivity) (sq_nonneg _)) zero_le_one).trans (by norm_num)⟩
    exact (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _))).trans
      (le_csSup hBdd ⟨0, 0, by rw [abs_zero]; norm_num, rfl⟩)
  let C_win : ℝ := energyConstant * (2 ^ 3 * (5 / 2 : ℝ) ^ 2 + (2 + 3) * μC⁻¹ * (5 / 2 : ℝ) ^ 2)
  have hWinRhs : energyConstant * (2 ^ 3 * localSize hb Tt 2 ^ 2 +
      (2 + 3) * μC⁻¹ * screenedSize hb Tt μC 2 ^ 2) ≤ C_win := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) energyConstant_nonneg
    · exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hLocSz_nn (by norm_num)).mpr hLocSz) (by norm_num)
    · exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hScrSz_nn (by norm_num)).mpr hScrSz)
        (mul_nonneg (by norm_num) (inv_nonneg.mpr μC_pos.le))
  have hWinLe : windowEnergy hb Tt u_win 2 ≤ ENNReal.ofReal C_win :=
    hWinEst.trans (ENNReal.ofReal_le_ofReal hWinRhs)
  have hhb_cd : ContDiff ℝ 6 hb := by
    have : hb = fun z => hl (z₀ + R * z) / R := rfl
    rw [this]
    exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const R
  have hWinDom_open : IsOpen (windowDomain hb 2) := by
    have hEqDom : windowDomain hb 2 =
        {x : Cartesian | x 2 ∈ Ioo (-2 : ℝ) 2} ∩ {x : Cartesian | x 0 ^ 2 + x 1 ^ 2 < hb (x 2) ^ 2} := by
      ext x; simp [windowDomain, abs_lt]
    rw [hEqDom]
    refine IsOpen.inter (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)) ?_
    have hC1 : Continuous (fun x : Cartesian => x 0 ^ 2 + x 1 ^ 2) :=
      ((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)
    have hC2 : Continuous (fun x : Cartesian => hb (x 2) ^ 2) :=
      (hhb_cd.continuous.comp (PiLp.continuous_apply 2 _ 2)).pow 2
    exact isOpen_lt hC1 hC2
  have hSubDom : unitSlab hb 1 ⊆ windowDomain hb 2 := fun x hx => by
    refine ⟨lt_trans hx.1 (by norm_num), ?_⟩
    have hTr : x 0 ^ 2 + x 1 ^ 2 = ‖transversePart x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
    rw [hTr]
    exact (sq_lt_sq₀ (norm_nonneg _) (lt_of_lt_of_le (by norm_num)
      (hB.1 (x 2) (lt_trans hx.1 (by norm_num))).1).le).mpr hx.2
  have hFrame := frame_classicalStokes (hh.of_le (by norm_num)) hp hs z₀ R hR
  have hEqBr : liftCircle (R⁻¹ * L) h_f = hb := funext (liftCircle_frameRadius h z₀ R hL hR)
  have hEqUw : u_win = liftField (R⁻¹ * L) u_f := funext fun x =>
    (liftField_frameVelocity u z₀ R hL hR x).symm
  have hOpenSlab : IsOpen (unitSlab hb 1) := isOpen_unitSlab fun _ _ => hhb_cd.continuous.continuousAt
  have hVol := unitSlab_volume_real_bounds fun z hz =>
    hB.1 z (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])
  have hSubTube : unitSlab hb 1 ⊆ liftedTube h_f := fun x hx => by
    change ‖(periodicProjection (R⁻¹ * L) x).1‖ < liftCircle (R⁻¹ * L) h_f (x 2)
    have hP : (periodicProjection (R⁻¹ * L) x).1 = transversePart x := by
      ext i; fin_cases i <;> rfl
    rw [hP, hEqBr]
    exact hx.2
  have hUw_cd2 : ContDiffOn ℝ 2 u_win (unitSlab hb 1) := by
    rw [hEqUw]
    exact hFrame.velocityInterior.mono hSubTube
  have hUw_grad : ContinuousOn (fderiv ℝ u_win) (unitSlab hb 1) :=
    hUw_cd2.continuousOn_fderiv_of_isOpen hOpenSlab (by norm_num)
  let e : ℝ := (Tt - hb 0) / (3 * hb 0 ^ 2)
  have hhb0 : hb 0 = 1 := by
    change hl (z₀ + R * 0) / R = 1
    rw [mul_zero, add_zero, div_self hR.ne']
  have he_abs : |e| ≤ 1 / 3 := by
    have ht0 := hT_ratio 0
    rw [hhb0, div_one] at ht0
    have he_eq : e = (Tt - 1) / 3 := by dsimp [e]; rw [hhb0]; ring
    rw [he_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by norm_num)]
    rw [abs_sub_le_iff]
    exact ⟨by linarith only [ht0.2], by linarith only [ht0.1]⟩
  let gWin : Cartesian → ℝ := fun x =>
    ∑ j : Fin 3, ∑ i : Fin 3,
      ((fderiv ℝ u_win x) (EuclideanSpace.single j 1) i -
        if i = j then (if i = 2 then e else -(e / 2)) else 0) ^ 2
  have hWinEq : ∀ x ∈ unitSlab hb 1,
      gWin x = ∑ j : Fin 3, ∑ i : Fin 3,
        ((fderivWithin ℝ u_win (windowDomain hb 2) x) (EuclideanSpace.single j 1) i -
          if i = j then (if i = 2 then e else -(e / 2)) else 0) ^ 2 := fun x hx => by
    rw [fderivWithin_of_isOpen hWinDom_open (hSubDom hx)]
  have hLInt : ∫⁻ x in unitSlab hb 1, ENNReal.ofReal (gWin x) ≤ ENNReal.ofReal C_win := by
    calc
      ∫⁻ x in unitSlab hb 1, ENNReal.ofReal (gWin x)
          = ∫⁻ x in unitSlab hb 1, ENNReal.ofReal (∑ j : Fin 3, ∑ i : Fin 3,
              ((fderivWithin ℝ u_win (windowDomain hb 2) x) (EuclideanSpace.single j 1) i -
                if i = j then (if i = 2 then e else -(e / 2)) else 0) ^ 2) := by
              refine setLIntegral_congr_fun hOpenSlab.measurableSet fun x hx => ?_
              rw [hWinEq x hx]
      _ ≤ windowEnergy hb Tt u_win 2 := lintegral_mono_set hSubDom
      _ ≤ ENNReal.ofReal C_win := hWinLe
  have hCwin_nn : 0 ≤ C_win := by
    have : 0 ≤ 2 ^ 3 * (5 / 2 : ℝ) ^ 2 + (2 + 3) * μC⁻¹ * (5 / 2 : ℝ) ^ 2 := by
      have := μC_pos; positivity
    exact mul_nonneg energyConstant_nonneg this
  have hGWin_nn : ∀ x, 0 ≤ gWin x := fun x =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGWin_meas : AEStronglyMeasurable gWin (volume.restrict (unitSlab hb 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hOpenSlab.measurableSet
    refine continuousOn_finsetSum Finset.univ fun j _ =>
      continuousOn_finsetSum Finset.univ fun i _ => ?_
    exact (((PiLp.continuous_apply 2 _ i).comp_continuousOn
      (hUw_grad.clm_apply continuousOn_const)).sub continuousOn_const).pow 2
  have hGWin_int : IntegrableOn gWin (unitSlab hb 1) :=
    ⟨hGWin_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hGWin_nn)).2
      (hLInt.trans_lt ENNReal.ofReal_lt_top)⟩
  have hIntGWin : ∫ x in unitSlab hb 1, gWin x ≤ C_win := by
    have hL := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hGWin_nn) hGWin_meas
    have hL' : ∫ x in unitSlab hb 1, gWin x =
        (∫⁻ x in unitSlab hb 1, ENNReal.ofReal (gWin x)).toReal := by
      simpa only [integral] using hL
    rw [hL']
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLInt).trans_eq (ENNReal.toReal_ofReal hCwin_nn)
  have hPt_strain (x : Cartesian) :
      strainDensity (fderiv ℝ u_win x) ≤ 6 * gWin x + 6 := by
    have hS1 : strainDensity (fderiv ℝ u_win x) ≤ 3 * gradientDensity (fderiv ℝ u_win x) := by
      have h1 := strainDensity_le_three_norm_strain_sq (fderiv ℝ u_win x)
      have h2 : ‖strain (fderiv ℝ u_win x)‖ ≤ ‖fderiv ℝ u_win x‖ := by
        -- strain A = (1/2) (A + A^T), ‖A^T‖ = ‖A‖
        have hAdj : ‖(fderiv ℝ u_win x).adjoint‖ = ‖fderiv ℝ u_win x‖ :=
          LinearIsometryEquiv.norm_map _ _
        calc
          ‖strain (fderiv ℝ u_win x)‖ = ‖(1 / 2 : ℝ) • (fderiv ℝ u_win x + (fderiv ℝ u_win x).adjoint)‖ := rfl
          _ ≤ (1 / 2 : ℝ) * (‖fderiv ℝ u_win x‖ + ‖(fderiv ℝ u_win x).adjoint‖) := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
              exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
          _ = ‖fderiv ℝ u_win x‖ := by rw [hAdj]; ring
      have h3 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h2
      have h4 := S05.Prop01SlabBounds.opNorm_sq_le_gradientDensity (fderiv ℝ u_win x)
      linarith only [h1, h3, h4]
    have hGradEq : gradientDensity (fderiv ℝ u_win x) =
        ∑ j : Fin 3, ∑ i : Fin 3, ((fderiv ℝ u_win x) (EuclideanSpace.single j 1) i) ^ 2 := by
      unfold gradientDensity
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
    have hPtSum : gradientDensity (fderiv ℝ u_win x) ≤ 2 * gWin x + 2 := by
      rw [hGradEq]
      let d (j i : Fin 3) : ℝ := if i = j then (if i = 2 then e else -(e / 2)) else 0
      have hTerm (j i : Fin 3) : ((fderiv ℝ u_win x) (EuclideanSpace.single j 1) i) ^ 2 ≤
          2 * ((fderiv ℝ u_win x) (EuclideanSpace.single j 1) i - d j i) ^ 2 + 2 * d j i ^ 2 := by
        nlinarith [sq_nonneg ((fderiv ℝ u_win x) (EuclideanSpace.single j 1) i - 2 * d j i)]
      have hSum : ∑ j : Fin 3, ∑ i : Fin 3, ((fderiv ℝ u_win x) (EuclideanSpace.single j 1) i) ^ 2 ≤
          2 * gWin x + 2 * ∑ j : Fin 3, ∑ i : Fin 3, d j i ^ 2 := by
        calc
          _ ≤ ∑ j : Fin 3, ∑ i : Fin 3,
              (2 * ((fderiv ℝ u_win x) (EuclideanSpace.single j 1) i - d j i) ^ 2 + 2 * d j i ^ 2) :=
                Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hTerm j i
          _ = 2 * gWin x + 2 * ∑ j : Fin 3, ∑ i : Fin 3, d j i ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.mul_sum, gWin, d]
      have hDSum : ∑ j : Fin 3, ∑ i : Fin 3, d j i ^ 2 = (3 / 2 : ℝ) * e ^ 2 := by
        dsimp only [d]
        simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        norm_num
        ring
      have he2 : e ^ 2 ≤ 1 / 9 := by
        rw [← sq_abs e]
        exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr he_abs |>.trans_eq (by norm_num)
      linarith only [hSum, hDSum, he2]
    linarith only [hS1, hPtSum]
  let _ : IsFiniteMeasure (volume.restrict (unitSlab hb 1)) :=
    isFiniteMeasure_restrict.mpr hVol.2.1.ne
  have hRHSInt : IntegrableOn (fun x => 6 * gWin x + 6) (unitSlab hb 1) :=
    (hGWin_int.const_mul 6).add (integrableOn_const (hs := hVol.2.1.ne))
  have hMono := integral_mono_of_nonneg (ae_of_all _ fun x => strainDensity_nonneg _) hRHSInt
    (ae_of_all _ hPt_strain)
  rw [integral_add (hGWin_int.const_mul 6) (integrableOn_const (hs := hVol.2.1.ne)),
    integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def] at hMono
  have hV_le : volume.real (unitSlab hb 1) ≤ volume.real (Metric.ball (0 : Cartesian) 2) :=
    hVol.2.2.1
  rw [Measure.real_def] at hV_le
  calc
    ∫ x in unitSlab hb 1, strainDensity (fderiv ℝ u_win x)
        ≤ 6 * (∫ x in unitSlab hb 1, gWin x) +
            (volume (unitSlab hb 1)).toReal * 6 := hMono
    _ ≤ 6 * C_win + 6 * volume.real (Metric.ball (0 : Cartesian) 2) := by
          linarith only [hIntGWin, hV_le]
    _ = 6 * (C_win + volume.real (Metric.ball (0 : Cartesian) 2)) := by ring

private noncomputable def frameStrainConst : ℝ :=
  6 * (energyConstant * (2 ^ 3 * (5 / 2 : ℝ) ^ 2 + (2 + 3) * μC⁻¹ * (5 / 2 : ℝ) ^ 2) +
    volume.real (Metric.ball (0 : Cartesian) 2))

private theorem frameStrainConst_nonneg : 0 ≤ frameStrainConst := by
  unfold frameStrainConst
  have h1 := energyConstant_nonneg
  have h2 : 0 ≤ μC⁻¹ := inv_nonneg.mpr μC_pos.le
  positivity

private lemma transverse_setIntegral_ball_smul {r : ℝ} (hr : 0 < r) {g : Transverse → ℝ}
    (hg : ContinuousOn g (Metric.ball (0 : Transverse) r)) :
    (∫ y in Metric.ball (0 : Transverse) r, g y) =
      r ^ 2 * ∫ s in Metric.ball (0 : Transverse) 1, g (r • s) := by
  have hPre : (fun s : Transverse => r • s) ⁻¹' Metric.ball (0 : Transverse) r =
      Metric.ball (0 : Transverse) 1 := by
    ext s
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_iff_lt_one_right hr
  have hInd : (fun s : Transverse => (Metric.ball (0 : Transverse) 1).indicator (fun t => g (r • t)) s) =
      fun s => (Metric.ball (0 : Transverse) r).indicator g (r • s) := by
    funext s
    by_cases hs : s ∈ Metric.ball (0 : Transverse) 1
    · have hs' : r • s ∈ Metric.ball (0 : Transverse) r := by rwa [← hPre] at hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
    · have hs' : r • s ∉ Metric.ball (0 : Transverse) r := by rwa [← hPre] at hs
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
  have hf_map : Measure.map (fun s : Transverse => r • s) volume =
      ENNReal.ofReal (r⁻¹ ^ 2) • volume := by
    ext s hs
    rw [Measure.map_apply (continuous_const_smul r).measurable hs, Measure.smul_apply, smul_eq_mul]
    have hPreSet : (fun x : Transverse => r • x) ⁻¹' s = r⁻¹ • s := by
      ext x
      rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'), inv_inv]
    rw [hPreSet, Measure.addHaar_smul volume r⁻¹ s]
    have hDim : Module.finrank ℝ Transverse = 2 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
      rw [finrank_euclideanSpace_fin]
    rw [hDim, abs_of_pos (pow_pos (inv_pos.mpr hr) 2)]
  have hMeasInd : AEStronglyMeasurable ((Metric.ball (0 : Transverse) r).indicator g) volume :=
    (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).2
      (hg.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
  have hMapEq := MeasureTheory.integral_map (continuous_const_smul r).aemeasurable
    (by rw [hf_map]; exact hMeasInd.smul_measure _)
  rw [hf_map, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at hMapEq
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← integral_indicator Metric.isOpen_ball.measurableSet, hInd, ← hMapEq,
    smul_eq_mul, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]

private lemma unitSlab_eq_rampSlab_Ioo (h : ℝ → ℝ) :
    unitSlab h 1 = rampSlab h (Ioo (-1 : ℝ) 1) := by
  ext x
  simp [unitSlab, rampSlab, abs_lt, transversePart]

private lemma frame_radial_slice_bound {hb : ℝ → ℝ} (hhb_cd : ContDiff ℝ 6 hb)
    (hPosHb : ∀ z : ℝ, 0 < hb z)
    (hBand : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ hb z ∧ hb z ≤ 11 / 10)
    (hOpenSlab : IsOpen (unitSlab hb 1))
    {φ : Cartesian → ℝ} (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_cont : ContinuousOn φ (unitSlab hb 1))
    (hφ_slab : IntegrableOn φ (unitSlab hb 1) volume)
    (hφ_prod : IntegrableOn (fun p : ℝ × Transverse => φ (sectionPoint (hb p.1 • p.2) p.1))
      (Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : Transverse) 1) volume) :
    (∫ τ in Ioo (-1 : ℝ) 1,
      ∫ s in Metric.ball (0 : Transverse) 1, φ (sectionPoint (hb τ • s) τ)) ≤
      2 * ∫ x in unitSlab hb 1, φ x := by
  have hProd : Integrable (fun p : ℝ × Transverse => φ (sectionPoint (hb p.1 • p.2) p.1))
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Transverse) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hφ_prod
  have hFub : Integrable (fun p : ℝ × Transverse =>
      (unitSlab hb 1).indicator φ (sectionPoint p.2 p.1))
      (volume.prod volume) := by
    have hPres := measurePreserving_axialTransverse.symm axialTransverse
    have hF0 : Integrable ((unitSlab hb 1).indicator φ ∘ axialTransverse.symm)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hPres.integrable_comp_of_integrable
        ((integrable_indicator_iff hOpenSlab.measurableSet).2 hφ_slab)
    refine hF0.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply]
    congr 1
    ext i; fin_cases i <;> rfl
  have hRhsInt : IntegrableOn
      (fun τ => 2 * ∫ y in Metric.ball (0 : Transverse) (hb τ), φ (sectionPoint y τ))
      (Ioo (-1 : ℝ) 1) volume := by
    have hLeft := (hFub.integral_prod_left.const_mul 2).integrableOn (s := Ioo (-1 : ℝ) 1)
    refine hLeft.congr_fun (fun τ hτ => ?_) measurableSet_Ioo
    dsimp only
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Metric.ball (0 : Transverse) (hb τ)
    · have hyU : sectionPoint y τ ∈ unitSlab hb 1 := by
        have hTr : transversePart (sectionPoint y τ) = y := by ext i; fin_cases i <;> rfl
        have hAx2 : (sectionPoint y τ).ofLp 2 = τ := rfl
        refine ⟨by rw [hAx2]; exact abs_lt.mpr hτ, ?_⟩
        rw [hTr, hAx2]; simpa [Metric.mem_ball, dist_zero_right] using hy
      dsimp only
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hyU]
    · have hyU : sectionPoint y τ ∉ unitSlab hb 1 := fun hm => by
        have hTr : transversePart (sectionPoint y τ) = y := by ext i; fin_cases i <;> rfl
        have hAx2 : (sectionPoint y τ).ofLp 2 = τ := rfl
        exact hy (by simpa [Metric.mem_ball, dist_zero_right, hTr, hAx2] using hm.2)
      dsimp only
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hyU]
  calc
    ∫ τ in Ioo (-1 : ℝ) 1, ∫ s in Metric.ball (0 : Transverse) 1, φ (sectionPoint (hb τ • s) τ)
        ≤ ∫ τ in Ioo (-1 : ℝ) 1,
            2 * ∫ y in Metric.ball (0 : Transverse) (hb τ), φ (sectionPoint y τ) := by
          refine setIntegral_mono_on hProd.integral_prod_left hRhsInt
            measurableSet_Ioo fun τ hτ => ?_
          have hTauPos : 0 < hb τ := hPosHb τ
          have hTauGe : (9 / 10 : ℝ) ≤ hb τ := (hBand τ hτ).1
          have hSliceCont : ContinuousOn (fun y : Transverse => φ (sectionPoint y τ))
              (Metric.ball (0 : Transverse) (hb τ)) := by
            refine hφ_cont.comp ?_ fun y hy => ?_
            · refine ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)).continuousOn
              fin_cases i
              · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
              · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
              · exact continuous_const
            · have hTr : transversePart (sectionPoint y τ) = y := by ext i; fin_cases i <;> rfl
              have hAx2 : (sectionPoint y τ).ofLp 2 = τ := rfl
              refine ⟨by rw [hAx2]; exact abs_lt.mpr hτ, ?_⟩
              rw [hTr, hAx2]; simpa [Metric.mem_ball, dist_zero_right] using hy
          have hBallSmul := transverse_setIntegral_ball_smul hTauPos hSliceCont
          have hInvLe : (hb τ ^ 2)⁻¹ ≤ 2 := by
            have hSqGe : (81 / 100 : ℝ) ≤ hb τ ^ 2 := by nlinarith only [hTauGe]
            rw [inv_le_iff_one_le_mul₀ (pow_pos hTauPos 2)]
            linarith only [hSqGe]
          have hIntPos : 0 ≤ ∫ y in Metric.ball (0 : Transverse) (hb τ), φ (sectionPoint y τ) :=
            integral_nonneg fun _ => hφ_nn _
          have hEq1 : (∫ s in Metric.ball (0 : Transverse) 1, φ (sectionPoint (hb τ • s) τ)) =
              (hb τ ^ 2)⁻¹ * ∫ y in Metric.ball (0 : Transverse) (hb τ), φ (sectionPoint y τ) := by
            rw [hBallSmul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hTauPos.ne'), one_mul]
          rw [hEq1]
          exact mul_le_mul_of_nonneg_right hInvLe hIntPos
    _ = 2 * ∫ τ in Ioo (-1 : ℝ) 1, ∫ y in Metric.ball (0 : Transverse) (hb τ), φ (sectionPoint y τ) :=
          integral_const_mul _ _
    _ = 2 * ∫ x in unitSlab hb 1, φ x := by
          rw [unitSlab_eq_rampSlab_Ioo,
            AppC.Lemma02RampCancellation.setIntegral_rampSlab_eq_iterated hhb_cd.continuous.measurable
              measurableSet_Ioo (by rwa [← unitSlab_eq_rampSlab_Ioo])]

private lemma frame_ball0_integral_bound {hb : ℝ → ℝ} (hhb_cd : ContDiff ℝ 6 hb)
    (hPosHb : ∀ z : ℝ, 0 < hb z)
    (hBand : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ hb z ∧ hb z ≤ 11 / 10)
    (hOpenSlab : IsOpen (unitSlab hb 1))
    {w₀ : Cartesian → Cartesian} {Du : Cartesian → Cartesian →L[ℝ] Cartesian} {K₀ : ℝ}
    (hW0_contCl : ContinuousOn w₀ (closure (unitSlab hb 1)))
    (hW0_l1_mem : IntegrableOn (fun x => ‖w₀ x‖) (unitSlab hb 1) volume)
    (hW0_l1_le : ∫ x in unitSlab hb 1, ‖w₀ x‖ ≤
      (1 / 2 : ℝ) * volume.real (Metric.ball (0 : Cartesian) 2) + (1 / 2 : ℝ) * K₀ ^ 2)
    (hDUw_l1_le : ∫ x in unitSlab hb 1, ‖Du x‖ ≤
      (1 / 2 : ℝ) * volume.real (Metric.ball (0 : Cartesian) 2) + (1 / 2 : ℝ) * K₀ ^ 2)
    (hΦ_cont : Continuous (fun p : ℝ × Transverse => sectionPoint (hb p.1 • p.2) p.1))
    (hΦ_clos : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ q ∈ Metric.closedBall (0 : Transverse) 1,
      sectionPoint (hb τ • q) τ ∈ closure (unitSlab hb 1))
    (hDUw_prod_int : IntegrableOn (fun p : ℝ × Transverse => ‖Du (sectionPoint (hb p.1 • p.2) p.1)‖)
      (Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : Transverse) 1) volume)
    (hW0_prod_int : IntegrableOn (fun p : ℝ × Transverse => ‖w₀ (sectionPoint (hb p.1 • p.2) p.1)‖)
      (Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : Transverse) 1) volume)
    (hSlice_w0_0_int : IntegrableOn (fun s : Transverse => w₀ (sectionPoint (hb 0 • s) 0) 2)
      (Metric.ball (0 : Transverse) 1) volume)
    (hSlice_w0_z_int : ∀ z ∈ Ioo (-1 : ℝ) 1,
      IntegrableOn (fun s : Transverse => w₀ (sectionPoint (hb z • s) z) 2)
        (Metric.ball (0 : Transverse) 1) volume)
    (hGrad_ball_sum : (∫ s in Metric.ball (0 : Transverse) 1,
      ∫ τ in Ioo (-1 : ℝ) 1, ‖Du (sectionPoint (hb τ • s) τ)‖) ≤
      2 * ∫ x in unitSlab hb 1, ‖Du x‖)
    (hFTC : ∀ z ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ∀ s ∈ Metric.ball (0 : Transverse) 1,
      |w₀ (sectionPoint (hb 0 • s) 0) 2 - w₀ (sectionPoint (hb z • s) z) 2| ≤
        2 * ∫ τ in Ioo (-1 : ℝ) 1, ‖Du (sectionPoint (hb τ • s) τ)‖) :
    |∫ s in Metric.ball (0 : Transverse) 1, w₀ (sectionPoint (hb 0 • s) 0) 2| ≤
      3 * volume.real (Metric.ball (0 : Cartesian) 2) + 3 * K₀ ^ 2 := by
  let Φ (τ : ℝ) (s : Transverse) : Cartesian := sectionPoint (hb τ • s) τ
  have hSubHalf : Ioo (-1 / 2 : ℝ) (1 / 2) ⊆ Ioo (-1 : ℝ) 1 := fun z hz =>
    ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hHalfInt : IntegrableOn (fun z => |∫ s in Metric.ball (0 : Transverse) 1, w₀ (Φ z s) 2|)
      (Ioo (-1 / 2 : ℝ) (1 / 2)) volume := by
    have hProd2 : Integrable (fun p : ℝ × Transverse => w₀ (Φ p.1 p.2) 2)
        ((volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict (Metric.ball (0 : Transverse) 1))) := by
      have hContP : ContinuousOn (fun p : ℝ × Transverse => w₀ (Φ p.1 p.2) 2)
          (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Metric.closedBall (0 : Transverse) 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
          (hW0_contCl.comp hΦ_cont.continuousOn fun p hp =>
            hΦ_clos p.1 ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩ p.2 hp.2)
      have hCompHalf : IsCompact (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Metric.closedBall (0 : Transverse) 1) :=
        isCompact_Icc.prod (isCompact_closedBall (0 : Transverse) 1)
      have hInt : IntegrableOn (fun p : ℝ × Transverse => w₀ (Φ p.1 p.2) 2)
          (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Metric.ball (0 : Transverse) 1) volume :=
        (hContP.integrableOn_compact (μ := volume) hCompHalf).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hInt
    exact hProd2.integral_prod_left.abs
  have hSlice_ball_bd : ∀ z ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      |∫ s in Metric.ball (0 : Transverse) 1, w₀ (Φ 0 s) 2| ≤
        |∫ s in Metric.ball (0 : Transverse) 1, w₀ (Φ z s) 2| +
          4 * ∫ x in unitSlab hb 1, ‖Du x‖ := by
    intro z hz
    have hZ1 : z ∈ Ioo (-1 : ℝ) 1 := hSubHalf hz
    have hDiffInt : (∫ s in Metric.ball (0 : Transverse) 1, w₀ (Φ 0 s) 2) -
        (∫ s in Metric.ball (0 : Transverse) 1, w₀ (Φ z s) 2) =
        ∫ s in Metric.ball (0 : Transverse) 1, (w₀ (Φ 0 s) 2 - w₀ (Φ z s) 2) :=
      (integral_sub hSlice_w0_0_int (hSlice_w0_z_int z hZ1)).symm
    have hRhsInt : IntegrableOn (fun s => 2 * ∫ τ in Ioo (-1 : ℝ) 1, ‖Du (Φ τ s)‖)
        (Metric.ball (0 : Transverse) 1) volume := by
      have hProd : Integrable (fun p : ℝ × Transverse => ‖Du (Φ p.1 p.2)‖)
          ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Transverse) 1))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hDUw_prod_int
      exact hProd.integral_prod_right.const_mul 2
    have hAbsDiff :
        |∫ s in Metric.ball (0 : Transverse) 1, (w₀ (Φ 0 s) 2 - w₀ (Φ z s) 2)| ≤
          ∫ s in Metric.ball (0 : Transverse) 1, 2 * ∫ τ in Ioo (-1 : ℝ) 1, ‖Du (Φ τ s)‖ := by
      calc
        |∫ s in Metric.ball (0 : Transverse) 1, (w₀ (Φ 0 s) 2 - w₀ (Φ z s) 2)|
            ≤ ∫ s in Metric.ball (0 : Transverse) 1, |w₀ (Φ 0 s) 2 - w₀ (Φ z s) 2| :=
              abs_integral_le_integral_abs
        _ ≤ ∫ s in Metric.ball (0 : Transverse) 1,
              2 * ∫ τ in Ioo (-1 : ℝ) 1, ‖Du (Φ τ s)‖ :=
            setIntegral_mono_on (hSlice_w0_0_int.sub (hSlice_w0_z_int z hZ1)).abs hRhsInt
              Metric.isOpen_ball.measurableSet fun s hs => hFTC z hz s hs
    rw [integral_const_mul] at hAbsDiff
    have hTri : |∫ s in Metric.ball (0 : Transverse) 1, w₀ (Φ 0 s) 2| ≤
        |∫ s in Metric.ball (0 : Transverse) 1, w₀ (Φ z s) 2| +
          |∫ s in Metric.ball (0 : Transverse) 1, (w₀ (Φ 0 s) 2 - w₀ (Φ z s) 2)| := by
      rw [← hDiffInt]
      have hSub : ∀ a b : ℝ, |a| ≤ |b| + |a - b| := fun a b => by
        calc
          |a| = |(a - b) + b| := by ring_nf
          _ ≤ |a - b| + |b| := abs_add_le _ _
          _ = |b| + |a - b| := add_comm _ _
      exact hSub _ _
    linarith only [hTri, hAbsDiff, hGrad_ball_sum]
  have hW0_avg_slice :
      (∫ z in Ioo (-1 / 2 : ℝ) (1 / 2), |∫ s in Metric.ball (0 : Transverse) 1, w₀ (Φ z s) 2|) ≤
        2 * ∫ x in unitSlab hb 1, ‖w₀ x‖ := by
    have hProd : Integrable (fun p : ℝ × Transverse => ‖w₀ (Φ p.1 p.2)‖)
        ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Transverse) 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hW0_prod_int
    calc
      ∫ z in Ioo (-1 / 2 : ℝ) (1 / 2), |∫ s in Metric.ball (0 : Transverse) 1, w₀ (Φ z s) 2|
          ≤ ∫ z in Ioo (-1 / 2 : ℝ) (1 / 2), ∫ s in Metric.ball (0 : Transverse) 1, ‖w₀ (Φ z s)‖ := by
            refine setIntegral_mono_on hHalfInt
              (IntegrableOn.mono_set hProd.integral_prod_left hSubHalf)
              measurableSet_Ioo fun z hz => ?_
            calc
              |∫ s in Metric.ball (0 : Transverse) 1, w₀ (Φ z s) 2|
                  ≤ ∫ s in Metric.ball (0 : Transverse) 1, |w₀ (Φ z s) 2| :=
                    abs_integral_le_integral_abs
              _ ≤ ∫ s in Metric.ball (0 : Transverse) 1, ‖w₀ (Φ z s)‖ := by
                  refine setIntegral_mono_on (hSlice_w0_z_int z (hSubHalf hz)).abs ?_
                    Metric.isOpen_ball.measurableSet fun s _ =>
                      by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (w₀ (Φ z s)) 2
                  have hContN : ContinuousOn (fun s : Transverse => ‖w₀ (Φ z s)‖)
                      (Metric.closedBall (0 : Transverse) 1) :=
                    (hW0_contCl.comp (hΦ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
                      fun s hs => hΦ_clos z (Ioo_subset_Icc_self (hSubHalf hz)) s hs).norm
                  exact (hContN.integrableOn_compact (μ := volume) (isCompact_closedBall 0 1)).mono_set
                    Metric.ball_subset_closedBall
      _ ≤ ∫ z in Ioo (-1 : ℝ) 1, ∫ s in Metric.ball (0 : Transverse) 1, ‖w₀ (Φ z s)‖ :=
            setIntegral_mono_set hProd.integral_prod_left
              (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _)
              (LE.le.eventuallyLE hSubHalf)
      _ ≤ 2 * ∫ x in unitSlab hb 1, ‖w₀ x‖ :=
            frame_radial_slice_bound hhb_cd hPosHb hBand hOpenSlab (fun _ => norm_nonneg _)
              (hW0_contCl.mono subset_closure).norm hW0_l1_mem hW0_prod_int
  let c₀ : ℝ := |∫ s in Metric.ball (0 : Transverse) 1, w₀ (Φ 0 s) 2|
  have hHalfVol : volume.real (Ioo (-1 / 2 : ℝ) (1 / 2)) = 1 := by
    rw [Measure.real_def, Real.volume_Ioo]
    norm_num
  have hConstEq : (∫ _ in Ioo (-1 / 2 : ℝ) (1 / 2), c₀) = c₀ := by
    rw [setIntegral_const, smul_eq_mul, hHalfVol, one_mul]
  have hRhsInt := hHalfInt.add (integrableOn_const (C := 4 * ∫ x in unitSlab hb 1, ‖Du x‖)
    (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
  have hMono : c₀ ≤ ∫ z in Ioo (-1 / 2 : ℝ) (1 / 2),
      (|∫ s in Metric.ball (0 : Transverse) 1, w₀ (Φ z s) 2| +
        4 * ∫ x in unitSlab hb 1, ‖Du x‖) := by
    rw [← hConstEq]
    refine setIntegral_mono_on (integrableOn_const (C := c₀)
      (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
      hRhsInt measurableSet_Ioo fun z hz => hSlice_ball_bd z hz
  rw [integral_add hHalfInt (integrableOn_const (C := 4 * ∫ x in unitSlab hb 1, ‖Du x‖)
      (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)),
    setIntegral_const, smul_eq_mul, hHalfVol, one_mul] at hMono
  linarith only [hMono, hW0_avg_slice, hW0_l1_le, hDUw_l1_le]

private lemma smul_sectionPoint_add_single (R z₀ : ℝ) (s : Transverse) :
    R • sectionPoint s 0 + EuclideanSpace.single (2 : Fin 3) z₀ = sectionPoint (R • s) z₀ := by
  ext i
  fin_cases i
  · change R * s.ofLp 0 + (0 : ℝ) = R * s.ofLp 0; ring
  · change R * s.ofLp 1 + (0 : ℝ) = R * s.ofLp 1; ring
  · change R * 0 + z₀ = z₀; ring

private lemma frame_slab_pressure_l2 {L' : ℝ} [Fact (0 < L')]
    {hb : ℝ → ℝ} {h_f : AddCircle L' → ℝ} {u_f : Velocity L'} {p_f : Pressure L'}
    {u_win : Cartesian → Cartesian} {p_win : Cartesian → ℝ} {K₀ : ℝ}
    (hFrame : ClassicalStokes 1 1 h_f u_f p_f)
    (hEqBr : liftCircle L' h_f = hb)
    (hEqUw : u_win = liftField L' u_f)
    (hEqPw : p_win = liftField L' p_f)
    (hBand : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ hb z ∧ hb z ≤ 11 / 10)
    (hSlope : ∀ x ∈ Ioo (-1 : ℝ) 1, |deriv hb x| ≤ 1 / 20)
    (hCurv : ∀ x ∈ Ioo (-1 : ℝ) 1, |deriv (deriv hb) x| ≤ 1 / 20)
    (hPosHb : ∀ z : ℝ, 0 < hb z)
    (hPosHf : ∀ z : AddCircle L', 0 < h_f z)
    (hhb_cd : ContDiff ℝ 6 hb)
    (hContHf : Continuous h_f)
    (hOpenSlab : IsOpen (unitSlab hb 1))
    (hSubClTube : closure (unitSlab hb 1) ⊆ liftedClosedTube h_f)
    (hClosCompact : IsCompact (closure (unitSlab hb 1)))
    (hFinSlab : IsFiniteMeasure (volume.restrict (unitSlab hb 1)))
    (hDUw_memLp : MemLp (fderiv ℝ u_win) 2 (volume.restrict (unitSlab hb 1)))
    (hStrain_l2 : Real.sqrt (∫ x in unitSlab hb 1, strainDensity (fderiv ℝ u_win x)) ≤ K₀) :
    Real.sqrt (∫ y in unitSlab hb 1, p_win y ^ 2) ≤ unitSlabPressureConstant * (K₀ + 12) := by
  have hPw_contCl : ContinuousOn p_win (closure (unitSlab hb 1)) := by
    rw [hEqPw]
    exact hFrame.pressureClosure.mono hSubClTube
  have hPw_memLp : MemLp p_win 2 (volume.restrict (unitSlab hb 1)) := by
    obtain ⟨Mp, hMp⟩ := hClosCompact.exists_bound_of_continuousOn hPw_contCl
    exact MemLp.of_bound ((hPw_contCl.mono subset_closure).aestronglyMeasurable hOpenSlab.measurableSet)
      (max Mp 0) (ae_restrict_of_forall_mem hOpenSlab.measurableSet fun x hx =>
        (hMp x (subset_closure hx)).trans (le_max_left _ _))
  let g_wall : Cartesian → Cartesian := AppC.Lemma06CapillaryExistence.capillaryWallTraction hb
  let G_wall : Real.Angle → ℝ → Cartesian := fun θ z =>
    (-AppC.Prop01GraphBoundary.graphCurvature hb z) •
      AppC.Lemma06CapillaryExistence.wallNormalAngle hb θ z
  have hD1 : Continuous (deriv hb) := hhb_cd.continuous_deriv (by decide)
  have hD2 : Continuous (deriv (deriv hb)) :=
    (hhb_cd.continuous_iteratedDeriv 2 (by decide)).congr fun z => by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hCurvCont : Continuous (AppC.Prop01GraphBoundary.graphCurvature hb) := by
    unfold AppC.Prop01GraphBoundary.graphCurvature AppC.Prop01GraphBoundary.normalFactor
    have hNfPos : ∀ z, 0 < Real.sqrt (1 + deriv hb z ^ 2) := fun z => Real.sqrt_pos.2 (by positivity)
    have hDen1 : Continuous (fun z => hb z * Real.sqrt (1 + deriv hb z ^ 2)) :=
      hhb_cd.continuous.mul (Real.continuous_sqrt.comp (continuous_const.add (hD1.pow 2)))
    have hDen2 : Continuous (fun z => Real.sqrt (1 + deriv hb z ^ 2) ^ 3) :=
      (Real.continuous_sqrt.comp (continuous_const.add (hD1.pow 2))).pow 3
    exact (continuous_const.div hDen1 fun z => mul_ne_zero (hPosHb z).ne' (hNfPos z).ne').sub
      (hD2.div hDen2 fun z => pow_ne_zero 3 (hNfPos z).ne')
  have hGwall_cont : Continuous (fun q : ℝ × Real.Angle => G_wall q.2 q.1) := by
    refine (hCurvCont.comp continuous_fst).neg.smul ?_
    unfold AppC.Lemma06CapillaryExistence.wallNormalAngle AppC.Prop01GraphBoundary.normalFactor
    have hNfPos : ∀ z, Real.sqrt (1 + deriv hb z ^ 2) ≠ 0 := fun z => (Real.sqrt_pos.2 (by positivity)).ne'
    have hNfC : Continuous (fun z => Real.sqrt (1 + deriv hb z ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add (hD1.pow 2))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (Real.Angle.continuous_cos.comp continuous_snd).div (hNfC.comp continuous_fst) (fun p => hNfPos p.1)
    · exact (Real.Angle.continuous_sin.comp continuous_snd).div (hNfC.comp continuous_fst) (fun p => hNfPos p.1)
    · exact (hD1.comp continuous_fst).neg.div (hNfC.comp continuous_fst) (fun p => hNfPos p.1)
  have hG_eq_wall : ∀ q : ℝ × Real.Angle,
      g_wall (wallPoint hb q.2 q.1) = G_wall q.2 q.1 := fun q =>
    AppC.Lemma06CapillaryExistence.capillaryWallTraction_wallPoint (hPosHb q.1).ne' q.2
  have hg_cont : ContinuousOn (fun q : ℝ × Real.Angle => g_wall (wallPoint hb q.2 q.1)) univ := by
    simpa only [hG_eq_wall] using hGwall_cont.continuousOn
  have hLatMeasure_le : (lateralMeasure hb 1) univ ≤ ENNReal.ofReal 32 := by
    have hDens : ∀ z ∈ Ioo (-1 : ℝ) 1, lateralAreaDensity hb z ≤ 16 := fun z hz => by
      unfold lateralAreaDensity
      have hz1 := (hBand z hz).2
      have hzD : |deriv hb z| ≤ 1 / 20 := hSlope z hz
      have hPi : Real.pi < 4 := Real.pi_lt_four
      have hSqrt : Real.sqrt (1 + deriv hb z ^ 2) ≤ 21 / 20 := by
        have hD2 : deriv hb z ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
          rw [← sq_abs (deriv hb z)]
          exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hzD
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by
          rw [Real.sq_sqrt (by positivity)]; linarith only [hD2])
      have hProd1 : hb z * Real.sqrt (1 + deriv hb z ^ 2) ≤ (11 / 10 : ℝ) * (21 / 20) :=
        mul_le_mul hz1 hSqrt (Real.sqrt_nonneg _) (by positivity)
      have hMain : (2 * Real.pi) * (hb z * Real.sqrt (1 + deriv hb z ^ 2)) ≤
          8 * ((11 / 10 : ℝ) * (21 / 20)) :=
        mul_le_mul (by linarith only [hPi]) hProd1 (mul_nonneg (hPosHb z).le (Real.sqrt_nonneg _))
          (by norm_num)
      linarith only [hMain]
    have hM := AppB.Lemma01LateralMeasure.lateralMeasure_univ_le hDens
    refine hM.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hFinLat : IsFiniteMeasure (lateralMeasure hb 1) :=
    ⟨hLatMeasure_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hGwall_ae : ∀ᵐ q ∂lateralMeasure hb 1, ‖G_wall q.2 q.1‖ ≤ 2 := by
    filter_upwards [AppB.Lemma01LateralMeasure.lateralMeasure_ae_mem_axial] with q hq
    have hCurvBd : |AppC.Prop01GraphBoundary.graphCurvature hb q.1| ≤ 2 := by
      unfold AppC.Prop01GraphBoundary.graphCurvature AppC.Prop01GraphBoundary.normalFactor
      have hNfGe : 1 ≤ Real.sqrt (1 + deriv hb q.1 ^ 2) :=
        (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by
          rw [Real.sq_sqrt (by positivity)]; linarith only [sq_nonneg (deriv hb q.1)])
      have hT1 : |1 / (hb q.1 * Real.sqrt (1 + deriv hb q.1 ^ 2))| ≤ 10 / 9 := by
        have hDenGe : (9 / 10 : ℝ) ≤ hb q.1 * Real.sqrt (1 + deriv hb q.1 ^ 2) := by
          nlinarith only [(hBand q.1 hq).1, hNfGe]
        rw [abs_of_pos (div_pos one_pos (by linarith only [hDenGe]))]
        exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) hDenGe).trans_eq (by norm_num)
      have hT2 : |deriv (deriv hb) q.1 / Real.sqrt (1 + deriv hb q.1 ^ 2) ^ 3| ≤ 1 / 20 := by
        have hNfPos : 0 < Real.sqrt (1 + deriv hb q.1 ^ 2) := Real.sqrt_pos.2 (by positivity)
        rw [abs_div, abs_of_pos (pow_pos hNfPos 3)]
        exact (div_le_self (abs_nonneg _) (one_le_pow₀ hNfGe)).trans (hCurv q.1 hq)
      calc
        |1 / (hb q.1 * Real.sqrt (1 + deriv hb q.1 ^ 2)) -
            deriv (deriv hb) q.1 / Real.sqrt (1 + deriv hb q.1 ^ 2) ^ 3|
            ≤ |1 / (hb q.1 * Real.sqrt (1 + deriv hb q.1 ^ 2))| +
                |deriv (deriv hb) q.1 / Real.sqrt (1 + deriv hb q.1 ^ 2) ^ 3| := abs_sub _ _
        _ ≤ 10 / 9 + 1 / 20 := add_le_add hT1 hT2
        _ ≤ 2 := by norm_num
    have hNormW : ‖AppC.Lemma06CapillaryExistence.wallNormalAngle hb q.2 q.1‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      unfold AppC.Lemma06CapillaryExistence.wallNormalAngle AppC.Prop01GraphBoundary.normalFactor
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hDen : 1 + deriv hb q.1 ^ 2 ≠ 0 := by positivity
      have hSq : Real.sqrt (1 + deriv hb q.1 ^ 2) ^ 2 = 1 + deriv hb q.1 ^ 2 :=
        Real.sq_sqrt (by positivity)
      calc
        (q.2.cos / Real.sqrt (1 + deriv hb q.1 ^ 2)) ^ 2 +
            (q.2.sin / Real.sqrt (1 + deriv hb q.1 ^ 2)) ^ 2 +
            (-deriv hb q.1 / Real.sqrt (1 + deriv hb q.1 ^ 2)) ^ 2
            = (q.2.cos ^ 2 + q.2.sin ^ 2 + deriv hb q.1 ^ 2) / Real.sqrt (1 + deriv hb q.1 ^ 2) ^ 2 := by ring
        _ = (1 + deriv hb q.1 ^ 2) / (1 + deriv hb q.1 ^ 2) := by
            rw [Real.Angle.cos_sq_add_sin_sq, hSq]
        _ = 1 := div_self hDen
        _ = 1 ^ 2 := by norm_num
    rw [show G_wall q.2 q.1 = (-AppC.Prop01GraphBoundary.graphCurvature hb q.1) •
        AppC.Lemma06CapillaryExistence.wallNormalAngle hb q.2 q.1 from rfl,
      norm_smul, Real.norm_eq_abs, abs_neg, hNormW, mul_one]
    exact hCurvBd
  have hWeakId : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ 1 ψ → EndSupportedTest ψ →
      SlabWeakIdentity hb 1 (fun y => stress 1 (p_win y) (fderiv ℝ u_win y)) 0 0 G_wall ψ := by
    intro ψ hψ hψEnd
    obtain ⟨J, _, hJSub, hJZero⟩ := hψEnd
    have hψSupp : ∀ x ∈ liftedClosedTube h_f, x 2 ∉ Ioo (-1 : ℝ) 1 → ψ x = 0 :=
      fun x _ hx => (hJZero x fun hxJ => hx (hJSub hxJ)).1
    have hUw2 : ContDiffOn ℝ 2 u_win (liftedTube h_f) := by
      rw [hEqUw]; exact hFrame.velocityInterior
    have hUw1 : ContDiffOn ℝ 1 u_win (liftedClosedTube h_f) := by
      rw [hEqUw]; exact hFrame.velocityClosure
    have hPw1 : ContDiffOn ℝ 1 p_win (liftedTube h_f) := by
      rw [hEqPw]; exact hFrame.pressureInterior
    have hPw0 : ContinuousOn p_win (liftedClosedTube h_f) := by
      rw [hEqPw]; exact hFrame.pressureClosure
    have hMom : ∀ x ∈ liftedTube h_f,
        -InnerProductSpace.laplacianWithin u_win (liftedTube h_f) x +
          gradientWithin p_win (liftedTube h_f) x = 0 := by
      intro x hx
      rw [hEqUw, hEqPw]
      simpa only [neg_smul, one_smul] using hFrame.momentum x hx
    have hIncomp : ∀ x ∈ liftedTube h_f,
        divergenceOf (fderivWithin ℝ u_win (liftedTube h_f) x) = 0 := by
      intro x hx
      rw [hEqUw]
      exact hFrame.incompressible x hx
    have hTraction : ∀ x ∈ liftedSurface h_f,
        stress 1 (p_win x) (fderivWithin ℝ u_win (liftedClosedTube h_f) x)
          (outwardNormal h_f (periodicProjection L' x).1 (x 2)) = g_wall x := by
      intro x hx
      have hTrU := hFrame.traction x hx
      rw [← hEqUw, ← hEqPw] at hTrU
      rw [hTrU, ← AppC.Prop01GraphBoundary.graphCurvature_liftCircle h_f (x 2), hEqBr,
        ← S05.Prop01ComparisonField.wallNormal_liftCircle h_f x, hEqBr]
      simpa only [neg_one_mul] using
        (S05.Prop01ComparisonField.capillaryWallTraction_eq_neg_curvature_smul_wallNormal hb x).symm
    have hIBP := stress_ibp_on_volumeCut (b := h_f)
      (by rw [hEqBr]; exact hhb_cd.of_le (by norm_num)) hPosHf
      hUw2 hUw1 hPw1 hPw0 continuousOn_const hMom hIncomp
      (by rw [hEqBr]; exact hg_cont) hTraction (by norm_num : (-1 : ℝ) ≤ 1)
      hψ.contDiffOn hψSupp
    have hAeSet : rampSlab hb (Ioo (-1 : ℝ) 1) =ᵐ[volume]
        AppC.Lemma03WallPolar.volumeCut hb (Ico (-1 : ℝ) 1) := by
      simpa only [hEqBr] using S05.Prop01ScreenedIdentity.rampSlab_Ioo_ae_eq_volumeCut_Ico h_f (-1) 1
    have hOpenTube : IsOpen (liftedTube h_f) := isOpen_liftedTube hContHf
    have hLHS : (∫ x in unitSlab hb 1,
        frobeniusPairing (stress 1 (p_win x) (fderiv ℝ u_win x)) (fderiv ℝ ψ x)) =
        ∫ x in AppC.Lemma03WallPolar.volumeCut (liftCircle L' h_f) (Ico (-1 : ℝ) 1),
          frobeniusPairing (stress 1 (p_win x) (fderivWithin ℝ u_win (liftedTube h_f) x))
            (fderivWithin ℝ ψ (liftedTube h_f) x) := by
      rw [unitSlab_eq_rampSlab_Ioo, setIntegral_congr_set hAeSet, hEqBr]
      refine setIntegral_congr_fun (measurableSet_rampSlab hhb_cd.continuous.measurable measurableSet_Ico)
        fun x hxCut => ?_
      have hxTube : x ∈ liftedTube h_f := by
        rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hPosHf, hEqBr]
        simpa [periodicProjection] using hxCut.2
      rw [fderivWithin_of_isOpen hOpenTube hxTube, fderivWithin_of_isOpen hOpenTube hxTube]
    have hIntZeroBulk : (∫ x in AppC.Lemma03WallPolar.volumeCut (liftCircle L' h_f) (Ico (-1 : ℝ) 1),
        ⟪(0 : Cartesian), ψ x⟫_ℝ) = 0 := by simp
    have hWallEq : (∫ q in Ioo (-1 : ℝ) 1 ×ˢ univ,
        ⟪g_wall (wallPoint (liftCircle L' h_f) q.2 q.1),
          ψ (wallPoint (liftCircle L' h_f) q.2 q.1)⟫_ℝ
          ∂globalWallMeasure (liftCircle L' h_f)) =
        lateralPairing hb 1 ψ G_wall := by
      rw [hEqBr, ← setIntegral_univ (μ := (globalWallMeasure hb).restrict (Ioo (-1 : ℝ) 1 ×ˢ univ)),
        globalWallMeasure_restrict_Ioo]
      have hEqIntegrand :
          (fun q : ℝ × Real.Angle => ⟪g_wall (wallPoint hb q.2 q.1), ψ (wallPoint hb q.2 q.1)⟫_ℝ) =
            fun q => ⟪ψ (wallPoint hb q.2 q.1), G_wall q.2 q.1⟫_ℝ :=
        funext fun q => by rw [hG_eq_wall q, real_inner_comm]
      rw [hEqIntegrand]
      have hIntPair : Integrable (fun q : ℝ × Real.Angle => ⟪ψ (wallPoint hb q.2 q.1), G_wall q.2 q.1⟫_ℝ)
          (lateralMeasure hb 1) := by
        have hPairCont : Continuous (fun q : ℝ × Real.Angle =>
            ⟪ψ (wallPoint hb q.2 q.1), G_wall q.2 q.1⟫_ℝ) :=
          (hψ.continuous.comp (AppB.Lemma01LateralMeasure.continuous_wallPoint hhb_cd.continuous)).inner
            hGwall_cont
        obtain ⟨Mp, hMp⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
          (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
            hPairCont.continuousOn
        refine Integrable.of_bound hPairCont.aestronglyMeasurable (max Mp 0) ?_
        filter_upwards [AppB.Lemma01LateralMeasure.lateralMeasure_ae_mem_axial] with q hq
        exact (hMp q ⟨Ioo_subset_Icc_self hq, trivial⟩).trans (le_max_left _ _)
      rw [setIntegral_univ]
      exact AppB.Lemma01LateralMeasure.integral_lateralMeasure_pairing
        (AppB.Lemma01LateralMeasure.aemeasurable_lateralAreaDensity (hhb_cd.of_le (by norm_num)).contDiffOn)
        (fun z hz => (hPosHb z).le) hIntPair
    have hZeroB : (∫ y in unitSlab hb 1, frobeniusPairing ((0 : Cartesian → Tensor) y) (fderiv ℝ ψ y)) = 0 := by
      unfold frobeniusPairing; simp
    have hZeroF : (∫ y in unitSlab hb 1, ⟪(0 : Cartesian → Cartesian) y, ψ y⟫_ℝ) = 0 := by simp
    unfold SlabWeakIdentity
    rw [hLHS, hIBP, hIntZeroBulk, zero_add, hWallEq, hZeroB, hZeroF]
    ring
  have hZeroTensorMem : MemLp (0 : Cartesian → Cartesian →L[ℝ] Cartesian) 2 (volume.restrict (unitSlab hb 1)) :=
    MemLp.of_bound aestronglyMeasurable_zero 0 (ae_of_all _ fun _ => by simp)
  have hZeroFMem : MemLp (0 : Cartesian → Cartesian) 2 (volume.restrict (unitSlab hb 1)) :=
    MemLp.of_bound aestronglyMeasurable_zero 0 (ae_of_all _ fun _ => by simp)
  have hGwall_memLp : MemLp (fun q : ℝ × Real.Angle => G_wall q.2 q.1) 2 (lateralMeasure hb 1) :=
    MemLp.of_bound hGwall_cont.aestronglyMeasurable 2 hGwall_ae
  have hPress := unitSlabPressureConstant_spec (hhb_cd.of_le (by norm_num)) hPosHb hBand hSlope hCurv
    hPw_memLp hDUw_memLp hZeroTensorMem hZeroFMem hGwall_memLp hWeakId
  have hZ0 : gradientDensity (0 : Cartesian →L[ℝ] Cartesian) = 0 := by unfold gradientDensity; simp
  simp only [Pi.zero_apply, hZ0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, integral_zero, Real.sqrt_zero, add_zero] at hPress
  have hGwall_int_le : Real.sqrt (∫ q : ℝ × Real.Angle, ‖G_wall q.2 q.1‖ ^ 2 ∂lateralMeasure hb 1) ≤ 12 := by
    have hSqInt : Integrable (fun q : ℝ × Real.Angle => ‖G_wall q.2 q.1‖ ^ 2) (lateralMeasure hb 1) :=
      (memLp_two_iff_integrable_sq_norm hGwall_memLp.aestronglyMeasurable).mp hGwall_memLp
    have hPt : ∀ᵐ q ∂lateralMeasure hb 1, ‖G_wall q.2 q.1‖ ^ 2 ≤ 4 := by
      filter_upwards [hGwall_ae] with q hq
      exact ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hq).trans (by norm_num)
    have hArea : (lateralMeasure hb 1).real univ ≤ 32 := by
      rw [Measure.real_def]
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 32)] using
        ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hLatMeasure_le
    have hSq : ∫ q : ℝ × Real.Angle, ‖G_wall q.2 q.1‖ ^ 2 ∂lateralMeasure hb 1 ≤ 128 := by
      calc
        ∫ q : ℝ × Real.Angle, ‖G_wall q.2 q.1‖ ^ 2 ∂lateralMeasure hb 1
            ≤ ∫ _ : ℝ × Real.Angle, (4 : ℝ) ∂lateralMeasure hb 1 :=
              integral_mono_ae hSqInt (integrable_const 4) hPt
        _ = (lateralMeasure hb 1).real univ * 4 := by rw [integral_const, smul_eq_mul]
        _ ≤ 32 * 4 := mul_le_mul_of_nonneg_right hArea (by norm_num)
        _ = 128 := by norm_num
    exact (Real.sqrt_le_sqrt hSq).trans (by
      rw [show (12 : ℝ) = Real.sqrt 144 by norm_num]
      exact Real.sqrt_le_sqrt (by norm_num))
  exact hPress.trans (mul_le_mul_of_nonneg_left (add_le_add hStrain_l2 hGwall_int_le)
    unitSlabPressureConstant_pos.le)

private lemma frame_ball0_of_l2 {L' : ℝ} [Fact (0 < L')]
    {hb : ℝ → ℝ} {h_f : AddCircle L' → ℝ} {u_f : Velocity L'}
    {u_win w₀ : Cartesian → Cartesian} {K₀ : ℝ}
    (hBand : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ hb z ∧ hb z ≤ 11 / 10)
    (hSlope : ∀ x ∈ Ioo (-1 : ℝ) 1, |deriv hb x| ≤ 1 / 20)
    (hPosHb : ∀ z : ℝ, 0 < hb z)
    (hhb_cd : ContDiff ℝ 6 hb)
    (hOpenSlab : IsOpen (unitSlab hb 1))
    (hClosCompact : IsCompact (closure (unitSlab hb 1)))
    (hFinSlab : IsFiniteMeasure (volume.restrict (unitSlab hb 1)))
    (hVolLe : volume.real (unitSlab hb 1) ≤ volume.real (Metric.ball (0 : Cartesian) 2))
    (hK₀_nn : 0 ≤ K₀)
    (hDerivEq : ∀ x : Cartesian, fderiv ℝ w₀ x = fderiv ℝ u_win x)
    (hW0_contCl : ContinuousOn w₀ (closure (unitSlab hb 1)))
    (hW0_memLp : MemLp w₀ 2 (volume.restrict (unitSlab hb 1)))
    (hDUw_contCl : ContinuousOn (fderivWithin ℝ (liftField L' u_f) (liftedClosedTube h_f))
      (closure (unitSlab hb 1)))
    (hDUw_eq_on : ∀ x ∈ unitSlab hb 1,
      fderiv ℝ u_win x = fderivWithin ℝ (liftField L' u_f) (liftedClosedTube h_f) x)
    (hDUw_memLp : MemLp (fderiv ℝ u_win) 2 (volume.restrict (unitSlab hb 1)))
    (hW0_cd1 : ContDiffOn ℝ 1 w₀ (unitSlab hb 1))
    (hW0_l2 : Real.sqrt (∫ x in unitSlab hb 1, ‖w₀ x‖ ^ 2) ≤ K₀)
    (hGrad_l2 : Real.sqrt (∫ x in unitSlab hb 1, gradientDensity (fderiv ℝ u_win x)) ≤ K₀) :
    |∫ s in Metric.ball (0 : Transverse) 1, w₀ (sectionPoint (hb 0 • s) 0) 2| ≤
      3 * volume.real (Metric.ball (0 : Cartesian) 2) + 3 * K₀ ^ 2 := by
  let _ : IsFiniteMeasure (volume.restrict (unitSlab hb 1)) := hFinSlab
  have hW0_sq_int : ∫ x in unitSlab hb 1, ‖w₀ x‖ ^ 2 ≤ K₀ ^ 2 := by
    have hnn : 0 ≤ ∫ x in unitSlab hb 1, ‖w₀ x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    simpa only [Real.sq_sqrt hnn] using (sq_le_sq₀ (Real.sqrt_nonneg _) hK₀_nn).mpr hW0_l2
  have hGrad_int : ∫ x in unitSlab hb 1, gradientDensity (fderiv ℝ u_win x) ≤ K₀ ^ 2 := by
    have hnn : 0 ≤ ∫ x in unitSlab hb 1, gradientDensity (fderiv ℝ u_win x) :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    simpa only [Real.sq_sqrt hnn] using (sq_le_sq₀ (Real.sqrt_nonneg _) hK₀_nn).mpr hGrad_l2
  have hW0_l1_mem : IntegrableOn (fun x => ‖w₀ x‖) (unitSlab hb 1) :=
    hW0_memLp.norm.integrable (by norm_num)
  have hW0_sq_mem : IntegrableOn (fun x => ‖w₀ x‖ ^ 2) (unitSlab hb 1) :=
    (memLp_two_iff_integrable_sq_norm hW0_memLp.aestronglyMeasurable).mp hW0_memLp
  have hDUw_l1_mem : IntegrableOn (fun x => ‖fderiv ℝ u_win x‖) (unitSlab hb 1) :=
    hDUw_memLp.norm.integrable (by norm_num)
  have hDUw_sq_mem : IntegrableOn (fun x => ‖fderiv ℝ u_win x‖ ^ 2) (unitSlab hb 1) :=
    (memLp_two_iff_integrable_sq_norm hDUw_memLp.aestronglyMeasurable).mp hDUw_memLp
  have hW0_l1_le : ∫ x in unitSlab hb 1, ‖w₀ x‖ ≤
      (1 / 2 : ℝ) * volume.real (Metric.ball (0 : Cartesian) 2) + (1 / 2 : ℝ) * K₀ ^ 2 := by
    have hPt : ∀ x : Cartesian, ‖w₀ x‖ ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) * ‖w₀ x‖ ^ 2 := fun x => by
      nlinarith only [sq_nonneg (‖w₀ x‖ - 1)]
    have hC_int : IntegrableOn (fun _ : Cartesian => (1 / 2 : ℝ)) (unitSlab hb 1) :=
      integrable_const (1 / 2 : ℝ)
    have hMono := (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (hC_int.add (hW0_sq_mem.const_mul (1 / 2))) (ae_of_all _ hPt)).trans_eq
      (integral_add hC_int (hW0_sq_mem.const_mul (1 / 2)))
    rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hMono
    linarith only [hMono, hVolLe, hW0_sq_int]
  have hDUw_sq_le : ∫ x in unitSlab hb 1, ‖fderiv ℝ u_win x‖ ^ 2 ≤ K₀ ^ 2 := by
    have hGradMem : IntegrableOn (fun x => gradientDensity (fderiv ℝ u_win x)) (unitSlab hb 1) := by
      have hCont : ContinuousOn (fun x => gradientDensity (fderivWithin ℝ (liftField L' u_f)
          (liftedClosedTube h_f) x)) (closure (unitSlab hb 1)) := by
        unfold gradientDensity
        exact continuousOn_finsetSum Finset.univ fun k _ =>
          (hDUw_contCl.clm_apply continuousOn_const).norm.pow 2
      have hIntCl := (hCont.integrableOn_compact (μ := volume) hClosCompact).mono_set subset_closure
      refine hIntCl.congr_fun (fun x hx => ?_) hOpenSlab.measurableSet
      rw [hDUw_eq_on x hx]
    have hMono := integral_mono hDUw_sq_mem hGradMem fun x =>
      S05.Prop01SlabBounds.opNorm_sq_le_gradientDensity (fderiv ℝ u_win x)
    exact hMono.trans hGrad_int
  have hDUw_l1_le : ∫ x in unitSlab hb 1, ‖fderiv ℝ u_win x‖ ≤
      (1 / 2 : ℝ) * volume.real (Metric.ball (0 : Cartesian) 2) + (1 / 2 : ℝ) * K₀ ^ 2 := by
    have hPt : ∀ x : Cartesian, ‖fderiv ℝ u_win x‖ ≤
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * ‖fderiv ℝ u_win x‖ ^ 2 := fun x => by
      nlinarith only [sq_nonneg (‖fderiv ℝ u_win x‖ - 1)]
    have hC_int : IntegrableOn (fun _ : Cartesian => (1 / 2 : ℝ)) (unitSlab hb 1) :=
      integrable_const (1 / 2 : ℝ)
    have hMono := (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (hC_int.add (hDUw_sq_mem.const_mul (1 / 2))) (ae_of_all _ hPt)).trans_eq
      (integral_add hC_int (hDUw_sq_mem.const_mul (1 / 2)))
    rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hMono
    linarith only [hMono, hVolLe, hDUw_sq_le]
  let Φ (τ : ℝ) (s : Transverse) : Cartesian := sectionPoint (hb τ • s) τ
  have hΦ_mem : ∀ τ ∈ Ioo (-1 : ℝ) 1, ∀ s ∈ Metric.ball (0 : Transverse) 1,
      Φ τ s ∈ unitSlab hb 1 := by
    intro τ hτ s hs
    have hTr : transversePart (Φ τ s) = hb τ • s := by ext i; fin_cases i <;> rfl
    have hAx2 : Φ τ s 2 = τ := rfl
    refine ⟨by rw [hAx2]; exact abs_lt.mpr hτ, ?_⟩
    rw [hTr, hAx2, norm_smul, Real.norm_of_nonneg (hPosHb τ).le]
    have hs1 : ‖s‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hs
    nlinarith only [hPosHb τ, hs1]
  have hΦ_cont : Continuous (fun p : ℝ × Transverse => Φ p.1 p.2) := by
    unfold Φ sectionPoint
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (hhb_cd.continuous.comp continuous_fst).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_snd)
    · exact (hhb_cd.continuous.comp continuous_fst).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_snd)
    · exact continuous_fst
  have hΦ_clos : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ q ∈ Metric.closedBall (0 : Transverse) 1,
      Φ τ q ∈ closure (unitSlab hb 1) := by
    intro τ hτ q hq
    let γ : ℝ → Cartesian := fun t => Φ (t * τ) (t • q)
    have hγ_cont : Continuous γ :=
      hΦ_cont.comp ((continuous_id.mul continuous_const).prodMk (continuous_id.smul continuous_const))
    have hγ_1 : γ 1 = Φ τ q := by simp [γ]
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := 1)) ε hε
    let r : ℝ := 1 - min (1 / 2 : ℝ) (δ / 2)
    have hr : 0 < r ∧ r < 1 := by
      have h1 : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ)
      have h2 : min (1 / 2 : ℝ) (δ / 2) ≤ 1 / 2 := min_le_left _ _
      exact ⟨by linarith only [h2], by linarith only [h1]⟩
    have hAbsTau : |τ| ≤ 1 := abs_le.mpr hτ
    have hRTau : |r * τ| < 1 := by
      rw [abs_mul, abs_of_pos hr.1]
      exact (mul_le_mul_of_nonneg_left hAbsTau hr.1.le).trans_lt (by linarith only [hr.2])
    refine ⟨γ r, hΦ_mem _ (abs_lt.mp hRTau) _ ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le]
      have hq1 : ‖q‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
      calc
        r * ‖q‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hq1 hr.1.le
        _ < 1 := by linarith only [hr.2]
    · rw [← hγ_1, dist_comm]
      refine hδ_lt ?_
      rw [Real.dist_eq, abs_lt]
      have h3 : min (1 / 2 : ℝ) (δ / 2) ≤ δ / 2 := min_le_right _ _
      have h4 : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ)
      constructor <;> linarith only [h3, h4]
  have hD1 : Continuous (deriv hb) := hhb_cd.continuous_deriv (by decide)
  have hFTC : ∀ z ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ∀ s ∈ Metric.ball (0 : Transverse) 1,
      |w₀ (Φ 0 s) 2 - w₀ (Φ z s) 2| ≤
        2 * ∫ τ in Ioo (-1 : ℝ) 1, ‖fderiv ℝ u_win (Φ τ s)‖ := by
    intro z hz s hs
    let g : ℝ → ℝ := fun τ => w₀ (Φ τ s) 2
    let g' : ℝ → ℝ := fun τ =>
      (fderiv ℝ u_win (Φ τ s) (WithLp.toLp 2 ![deriv hb τ * s 0, deriv hb τ * s 1, 1])) 2
    have hDeriv : ∀ τ ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' τ) τ := by
      intro τ hτ
      have hCurve : HasDerivAt (fun t => Φ t s)
          (WithLp.toLp 2 ![deriv hb τ * s 0, deriv hb τ * s 1, 1]) τ := by
        have hHbAt : HasDerivAt hb (deriv hb τ) τ :=
          ((hhb_cd.differentiable (by decide)) τ).hasDerivAt
        have hPi : HasDerivAt (fun t => ![hb t * s 0, hb t * s 1, t])
            ![deriv hb τ * s 0, deriv hb τ * s 1, 1] τ := by
          rw [hasDerivAt_pi]
          intro i; fin_cases i
          · exact hHbAt.mul_const (s 0)
          · exact hHbAt.mul_const (s 1)
          · exact hasDerivAt_id τ
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt τ hPi
      have hW0_at : HasFDerivAt w₀ (fderiv ℝ u_win (Φ τ s)) (Φ τ s) := by
        have hAt := (hW0_cd1.contDiffAt (hOpenSlab.mem_nhds (hΦ_mem τ hτ s hs))).differentiableAt
          one_ne_zero |>.hasFDerivAt
        rwa [hDerivEq (Φ τ s)] at hAt
      exact ((EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).hasFDerivAt.comp (Φ τ s) hW0_at).comp_hasDerivAt
        τ hCurve
    have hUiccSub : uIcc 0 z ⊆ Ioo (-1 : ℝ) 1 := by
      rcases le_total 0 z with h0z | hz0
      · rw [uIcc_of_le h0z]; intro τ hτ; exact ⟨by linarith only [hτ.1], by linarith only [hτ.2, hz.2]⟩
      · rw [uIcc_of_ge hz0]; intro τ hτ; exact ⟨by linarith only [hτ.1, hz.1], by linarith only [hτ.2]⟩
    have hIntG' : IntervalIntegrable g' volume 0 z := by
      have hContG' : ContinuousOn g' (Ioo (-1 : ℝ) 1) := by
        have hG'_eq : ∀ τ ∈ Ioo (-1 : ℝ) 1, g' τ =
            (fderivWithin ℝ (liftField L' u_f) (liftedClosedTube h_f) (Φ τ s)
              (WithLp.toLp 2 ![deriv hb τ * s 0, deriv hb τ * s 1, 1])) 2 := fun τ hτ => by
          rw [← hDUw_eq_on (Φ τ s) (hΦ_mem τ hτ s hs)]
        refine ContinuousOn.congr ?_ hG'_eq
        have hFdOn : ContinuousOn
            (fun τ => fderivWithin ℝ (liftField L' u_f) (liftedClosedTube h_f) (Φ τ s))
            (Ioo (-1 : ℝ) 1) :=
          hDUw_contCl.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
            fun τ hτ => subset_closure (hΦ_mem τ hτ s hs)
        have hTanOn : Continuous (fun τ => WithLp.toLp 2 ![deriv hb τ * s 0, deriv hb τ * s 1, 1]) := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact hD1.mul continuous_const
          · exact hD1.mul continuous_const
          · exact continuous_const
        exact (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous.comp_continuousOn
          (hFdOn.clm_apply hTanOn.continuousOn)
      exact (hContG'.mono hUiccSub).intervalIntegrable
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ => hDeriv τ (hUiccSub hτ)) hIntG'
    have hBound : ∀ τ ∈ uIoc 0 z, ‖g' τ‖ ≤ 2 * ‖fderiv ℝ u_win (Φ τ s)‖ := by
      intro τ hτ
      have hτIoo : τ ∈ Ioo (-1 : ℝ) 1 := hUiccSub (uIoc_subset_uIcc hτ)
      have hVecNorm : ‖WithLp.toLp 2 ![deriv hb τ * s 0, deriv hb τ * s 1, 1]‖ ≤ 2 := by
        have hsSq : s 0 ^ 2 + s 1 ^ 2 < 1 := by
          have hs1 : ‖s‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hs
          have hNormEq : s 0 ^ 2 + s 1 ^ 2 = ‖s‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          rw [hNormEq]
          nlinarith only [norm_nonneg s, hs1]
        have hdSq : deriv hb τ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
          rw [← sq_abs (deriv hb τ)]
          exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (hSlope τ hτIoo)
        have hSqLe : ‖WithLp.toLp 2 ![deriv hb τ * s 0, deriv hb τ * s 1, 1]‖ ^ 2 ≤ 4 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hStep1 : deriv hb τ ^ 2 * (s 0 ^ 2 + s 1 ^ 2) ≤ deriv hb τ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hsSq.le (sq_nonneg _)
          have hEqVec : (deriv hb τ * s 0) ^ 2 + (deriv hb τ * s 1) ^ 2 + 1 ^ 2 =
              deriv hb τ ^ 2 * (s 0 ^ 2 + s 1 ^ 2) + 1 := by ring
          rw [hEqVec]
          linarith only [hStep1, hdSq]
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hSqLe.trans (by norm_num))
      calc
        ‖g' τ‖ ≤ ‖fderiv ℝ u_win (Φ τ s) (WithLp.toLp 2 ![deriv hb τ * s 0, deriv hb τ * s 1, 1])‖ :=
          PiLp.norm_apply_le _ 2
        _ ≤ ‖fderiv ℝ u_win (Φ τ s)‖ *
              ‖WithLp.toLp 2 ![deriv hb τ * s 0, deriv hb τ * s 1, 1]‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ u_win (Φ τ s)‖ * 2 := mul_le_mul_of_nonneg_left hVecNorm (norm_nonneg _)
        _ = 2 * ‖fderiv ℝ u_win (Φ τ s)‖ := mul_comm _ _
    have hAbsLe : |g 0 - g z| ≤ ∫ τ in uIoc 0 z, 2 * ‖fderiv ℝ u_win (Φ τ s)‖ := by
      have hSub : g 0 - g z = -(∫ τ in 0..z, g' τ) := by linarith only [hEq]
      rw [hSub, abs_neg, ← Real.norm_eq_abs]
      have hContNorm : ContinuousOn (fun τ => 2 * ‖fderiv ℝ u_win (Φ τ s)‖) (Ioo (-1 : ℝ) 1) := by
        refine ContinuousOn.const_mul (ContinuousOn.norm ?_) 2
        refine ContinuousOn.congr ?_ (fun τ hτ => hDUw_eq_on (Φ τ s) (hΦ_mem τ hτ s hs))
        exact hDUw_contCl.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun τ hτ => subset_closure (hΦ_mem τ hτ s hs)
      have hIntNorm : IntervalIntegrable (fun τ => 2 * ‖fderiv ℝ u_win (Φ τ s)‖) volume 0 z :=
        (hContNorm.mono hUiccSub).intervalIntegrable
      rcases le_total 0 z with h0z | hz0
      · rw [uIoc_of_le h0z, ← intervalIntegral.integral_of_le h0z]
        exact intervalIntegral.norm_integral_le_of_norm_le h0z
          (ae_of_all _ fun τ hτ => hBound τ (by rw [uIoc_of_le h0z]; exact hτ)) hIntNorm
      · rw [uIoc_of_ge hz0, ← intervalIntegral.integral_of_le hz0,
          intervalIntegral.integral_symm z 0, norm_neg]
        exact intervalIntegral.norm_integral_le_of_norm_le hz0
          (ae_of_all _ fun τ hτ => hBound τ (by rw [uIoc_of_ge hz0]; exact hτ)) hIntNorm.symm
    have hIntIoo : IntegrableOn (fun τ => 2 * ‖fderiv ℝ u_win (Φ τ s)‖) (Ioo (-1 : ℝ) 1) := by
      have hContIcc : ContinuousOn (fun τ => 2 * ‖fderivWithin ℝ (liftField L' u_f)
          (liftedClosedTube h_f) (Φ τ s)‖) (Icc (-1 : ℝ) 1) := by
        refine ContinuousOn.const_mul (ContinuousOn.norm ?_) 2
        exact hDUw_contCl.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun τ hτ => hΦ_clos τ hτ s (Metric.ball_subset_closedBall hs)
      have hBase := (hContIcc.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
      refine hBase.congr_fun (fun τ hτ => ?_) measurableSet_Ioo
      dsimp only
      rw [hDUw_eq_on (Φ τ s) (hΦ_mem τ hτ s hs)]
    have hUsubIoo : uIoc 0 z ⊆ Ioo (-1 : ℝ) 1 := uIoc_subset_uIcc.trans hUiccSub
    have hMono := setIntegral_mono_set hIntIoo (ae_of_all _ fun τ => by positivity)
      (LE.le.eventuallyLE hUsubIoo)
    calc
      |w₀ (Φ 0 s) 2 - w₀ (Φ z s) 2| ≤ ∫ τ in uIoc 0 z, 2 * ‖fderiv ℝ u_win (Φ τ s)‖ := hAbsLe
      _ ≤ ∫ τ in Ioo (-1 : ℝ) 1, 2 * ‖fderiv ℝ u_win (Φ τ s)‖ := hMono
      _ = 2 * ∫ τ in Ioo (-1 : ℝ) 1, ‖fderiv ℝ u_win (Φ τ s)‖ := integral_const_mul _ _
  have hCompBox : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : Transverse) 1) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Transverse) 1)
  have hDUw_prod_int : IntegrableOn (fun p : ℝ × Transverse => ‖fderiv ℝ u_win (Φ p.1 p.2)‖)
      (Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : Transverse) 1) := by
    have hCont : ContinuousOn (fun p : ℝ × Transverse =>
        ‖fderivWithin ℝ (liftField L' u_f) (liftedClosedTube h_f) (Φ p.1 p.2)‖)
        (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : Transverse) 1) :=
      (hDUw_contCl.comp hΦ_cont.continuousOn fun p hp => hΦ_clos p.1 hp.1 p.2 hp.2).norm
    have hBase := (hCont.integrableOn_compact (μ := volume) hCompBox).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)
    refine hBase.congr_fun (fun p hp => ?_) (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)
    dsimp only
    rw [hDUw_eq_on (Φ p.1 p.2) (hΦ_mem p.1 hp.1 p.2 hp.2)]
  have hW0_prod_int : IntegrableOn (fun p : ℝ × Transverse => ‖w₀ (Φ p.1 p.2)‖)
      (Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : Transverse) 1) := by
    have hCont : ContinuousOn (fun p : ℝ × Transverse => ‖w₀ (Φ p.1 p.2)‖)
        (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : Transverse) 1) :=
      (hW0_contCl.comp hΦ_cont.continuousOn fun p hp => hΦ_clos p.1 hp.1 p.2 hp.2).norm
    exact (hCont.integrableOn_compact (μ := volume) hCompBox).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)
  have hSlice_w0_0_int : IntegrableOn (fun s : Transverse => w₀ (Φ 0 s) 2)
      (Metric.ball (0 : Transverse) 1) := by
    have hCont : ContinuousOn (fun s : Transverse => w₀ (Φ 0 s) 2)
        (Metric.closedBall (0 : Transverse) 1) := by
      refine (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn ?_
      exact hW0_contCl.comp (hΦ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun s hs => hΦ_clos 0 ⟨by norm_num, by norm_num⟩ s hs
    exact (hCont.integrableOn_compact (μ := volume) (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  have hSlice_w0_z_int : ∀ z ∈ Ioo (-1 : ℝ) 1,
      IntegrableOn (fun s : Transverse => w₀ (Φ z s) 2) (Metric.ball (0 : Transverse) 1) := by
    intro z hz
    have hCont : ContinuousOn (fun s : Transverse => w₀ (Φ z s) 2)
        (Metric.closedBall (0 : Transverse) 1) := by
      refine (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn ?_
      exact hW0_contCl.comp (hΦ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun s hs => hΦ_clos z (Ioo_subset_Icc_self hz) s hs
    exact (hCont.integrableOn_compact (μ := volume) (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  have hGrad_ball_sum :
      (∫ s in Metric.ball (0 : Transverse) 1,
        ∫ τ in Ioo (-1 : ℝ) 1, ‖fderiv ℝ u_win (Φ τ s)‖) ≤
        2 * ∫ x in unitSlab hb 1, ‖fderiv ℝ u_win x‖ := by
    have hProd : Integrable (fun p : ℝ × Transverse => ‖fderiv ℝ u_win (Φ p.1 p.2)‖)
        ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Transverse) 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hDUw_prod_int
    have hContGrad : ContinuousOn (fun x => ‖fderiv ℝ u_win x‖) (unitSlab hb 1) := by
      refine ContinuousOn.norm ?_
      refine ContinuousOn.congr (hDUw_contCl.mono subset_closure) hDUw_eq_on
    rw [← integral_prod_symm _ hProd, integral_prod _ hProd]
    exact frame_radial_slice_bound hhb_cd hPosHb hBand hOpenSlab (fun _ => norm_nonneg _)
      hContGrad hDUw_l1_mem hDUw_prod_int
  exact frame_ball0_integral_bound hhb_cd hPosHb hBand hOpenSlab hW0_contCl hW0_l1_mem
    hW0_l1_le hDUw_l1_le hΦ_cont hΦ_clos hDUw_prod_int hW0_prod_int
    hSlice_w0_0_int hSlice_w0_z_int hGrad_ball_sum hFTC

private lemma frame_velocity_l2_of_ball0 {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L} {hb : ℝ → ℝ}
    {u_win w₀ : Cartesian → Cartesian} {m z₀ R K₀ B_flux : ℝ}
    (hp : ∀ z, 0 < h z) (hs : ClassicalStokes 1 1 h u p)
    (hR : 0 < R) (hR_eq : R = liftCircle L h z₀)
    (hHb0 : hb 0 = 1)
    (hm_def : ∀ x : Cartesian, w₀ x = u_win x - m • axialUnit)
    (hU_win_def : ∀ x : Cartesian, u_win x =
      liftField L u (R • x + EuclideanSpace.single (2 : Fin 3) z₀) -
        EuclideanSpace.single (2 : Fin 3) 0)
    (hUw_cont : ContinuousOn u_win (closure (unitSlab hb 1)))
    (hUw_memLp : MemLp u_win 2 (volume.restrict (unitSlab hb 1)))
    (hW0_memLp : MemLp w₀ 2 (volume.restrict (unitSlab hb 1)))
    (hFinSlab : IsFiniteMeasure (volume.restrict (unitSlab hb 1)))
    (hVolLe : volume.real (unitSlab hb 1) ≤ volume.real (Metric.ball (0 : Cartesian) 2))
    (hW0_l2 : Real.sqrt (∫ x in unitSlab hb 1, ‖w₀ x‖ ^ 2) ≤ K₀)
    (hBall0_eq : |∫ s in Metric.ball (0 : Transverse) 1, w₀ (sectionPoint (hb 0 • s) 0) 2| ≤
      3 * volume.real (Metric.ball (0 : Cartesian) 2) + 3 * K₀ ^ 2)
    (hB0 : 0 ≤ B_flux)
    (hFluxBd : |sectionFlux h u z₀ / (Real.pi * R ^ 2)| ≤ B_flux) :
    Real.sqrt (∫ y in unitSlab hb 1, ‖u_win y‖ ^ 2) ≤
      K₀ + (B_flux + Real.pi⁻¹ * (3 * volume.real (Metric.ball (0 : Cartesian) 2) + 3 * K₀ ^ 2)) *
        Real.sqrt (volume.real (Metric.ball (0 : Cartesian) 2)) := by
  let _ : IsFiniteMeasure (volume.restrict (unitSlab hb 1)) := hFinSlab
  let hl := liftCircle L h
  have hΦ0_eq : ∀ s : Transverse, sectionPoint (hb 0 • s) 0 = sectionPoint s 0 := fun s => by
    simp [hHb0, one_smul]
  have hSlice_u_eq : (∫ s in Metric.ball (0 : Transverse) 1, u_win (sectionPoint (hb 0 • s) 0) 2) =
      Real.pi * (sectionFlux h u z₀ / (Real.pi * R ^ 2)) := by
    have hZero2 : (EuclideanSpace.single (2 : Fin 3) (0 : ℝ)).ofLp 2 = 0 := rfl
    have hPt : ∀ s : Transverse, u_win (sectionPoint (hb 0 • s) 0) 2 =
        (liftField L u (sectionPoint (R • s) z₀)) 2 := fun s => by
      rw [hΦ0_eq s, hU_win_def (sectionPoint s 0)]
      change (liftField L u (R • sectionPoint s 0 + EuclideanSpace.single (2 : Fin 3) z₀)).ofLp 2 -
          (EuclideanSpace.single (2 : Fin 3) (0 : ℝ)).ofLp 2 = _
      rw [smul_sectionPoint_add_single R z₀ s, hZero2, sub_zero]
    simp_rw [hPt]
    have hFluxDisc := S02.Prop01Balance.sectionFlux_eq_disc h u z₀
    have hSliceUCont : ContinuousOn (fun y : Transverse => (liftField L u (sectionPoint y z₀)) 2)
        (Metric.ball (0 : Transverse) R) := by
      refine (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn ?_
      refine hs.velocityClosure.continuousOn.comp ?_ fun y hy => subset_closure ?_
      · refine ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)).continuousOn
        fin_cases i
        · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
        · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
        · exact continuous_const
      · change sectionPoint y z₀ ∈ liftedTube h
        rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp]
        have hTr : (periodicProjection L (sectionPoint y z₀)).1 = y := by ext i; fin_cases i <;> rfl
        have hZ2 : sectionPoint y z₀ 2 = z₀ := rfl
        rw [hTr, hZ2, ← hR_eq]
        simpa [Metric.mem_ball, dist_zero_right] using hy
    have hSmul := transverse_setIntegral_ball_smul hR hSliceUCont
    have hAxEq : ∀ y : Transverse, axialVelocity u (y, (z₀ : AddCircle L)) =
        (liftField L u (sectionPoint y z₀)) 2 := fun y => by
      have hProj : periodicProjection L (sectionPoint y z₀) = (y, (z₀ : AddCircle L)) := by
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · rfl
      change u (y, (z₀ : AddCircle L)) 2 = u (periodicProjection L (sectionPoint y z₀)) 2
      rw [hProj]
    simp_rw [hAxEq, ← hR_eq] at hFluxDisc
    change (∫ y in Metric.ball (0 : Transverse) R, (liftField L u (sectionPoint y z₀)) 2) =
      R ^ 2 * ∫ s in Metric.ball (0 : Transverse) 1, (liftField L u (sectionPoint (R • s) z₀)) 2 at hSmul
    rw [← hFluxDisc] at hSmul
    calc
      ∫ s in Metric.ball (0 : Transverse) 1, (liftField L u (sectionPoint (R • s) z₀)) 2
          = R⁻¹ ^ 2 * sectionFlux h u z₀ := by
            rw [hSmul, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hR.ne'), one_mul]
      _ = Real.pi * (sectionFlux h u z₀ / (Real.pi * R ^ 2)) := by
            field_simp [Real.pi_ne_zero, hR.ne']
  have hSlice_w0_0_eq :
      (∫ s in Metric.ball (0 : Transverse) 1, w₀ (sectionPoint (hb 0 • s) 0) 2) =
      Real.pi * (sectionFlux h u z₀ / (Real.pi * R ^ 2) - m) := by
    have hEqPt : ∀ s : Transverse,
        w₀ (sectionPoint (hb 0 • s) 0) 2 = u_win (sectionPoint (hb 0 • s) 0) 2 - m := fun s => by
      simp [hm_def, axialUnit, PiLp.sub_apply, PiLp.smul_apply]
    simp_rw [hEqPt]
    have hIntU : IntegrableOn (fun s => u_win (sectionPoint (hb 0 • s) 0) 2)
        (Metric.ball (0 : Transverse) 1) := by
      have hClosed0 : ∀ s ∈ Metric.closedBall (0 : Transverse) 1,
          sectionPoint (hb 0 • s) 0 ∈ closure (unitSlab hb 1) := by
        intro s hsS
        rw [hHb0, one_smul]
        let γ : ℝ → Cartesian := fun t => sectionPoint (t • s) 0
        have hγ_cont : Continuous γ := by
          unfold γ sectionPoint
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact continuous_id.mul continuous_const
          · exact continuous_id.mul continuous_const
          · exact continuous_const
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := 1)) ε hε
        let r : ℝ := 1 - min (1 / 2 : ℝ) (δ / 2)
        have hr : 0 < r ∧ r < 1 := by
          have h1 := lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ)
          have h2 := min_le_left (1 / 2 : ℝ) (δ / 2)
          exact ⟨by linarith only [h2], by linarith only [h1]⟩
        refine ⟨γ r, ?_, ?_⟩
        · have hTr : transversePart (γ r) = r • s := by ext i; fin_cases i <;> rfl
          have hAx : (γ r) 2 = 0 := rfl
          refine ⟨by rw [hAx, abs_zero]; norm_num, ?_⟩
          rw [hTr, hAx, hHb0, norm_smul, Real.norm_of_nonneg hr.1.le]
          have hs1 : ‖s‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hsS
          exact (mul_le_mul_of_nonneg_left hs1 hr.1.le).trans_lt (by linarith only [hr.2])
        · have hγ1 : γ 1 = sectionPoint s 0 := by simp [γ]
          rw [← hγ1, dist_comm]
          refine hδ_lt ?_
          rw [Real.dist_eq, abs_lt]
          have h3 := min_le_right (1 / 2 : ℝ) (δ / 2)
          have h4 := lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ)
          constructor <;> linarith only [h3, h4]
      have hSecCont : Continuous (fun s : Transverse => sectionPoint (hb 0 • s) 0) := by
        unfold sectionPoint
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
        · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
        · exact continuous_const
      have hCont : ContinuousOn (fun s => u_win (sectionPoint (hb 0 • s) 0) 2)
          (Metric.closedBall (0 : Transverse) 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
          (hUw_cont.comp hSecCont.continuousOn hClosed0)
      exact (hCont.integrableOn_compact (μ := volume) (isCompact_closedBall 0 1)).mono_set
        Metric.ball_subset_closedBall
    rw [integral_sub hIntU (integrableOn_const (C := m)
        (hs := (Metric.isBounded_ball (x := (0 : Transverse)) (r := 1)).measure_lt_top.ne)),
      setIntegral_const, smul_eq_mul, volume_real_ball_transverse_one, hSlice_u_eq]
    ring
  have hM_abs : |m| ≤ B_flux + Real.pi⁻¹ * (3 * volume.real (Metric.ball (0 : Cartesian) 2) + 3 * K₀ ^ 2) := by
    have hPiPos : 0 < Real.pi := Real.pi_pos
    have h1 : Real.pi * |sectionFlux h u z₀ / (Real.pi * R ^ 2) - m| ≤
        3 * volume.real (Metric.ball (0 : Cartesian) 2) + 3 * K₀ ^ 2 := by
      rw [show Real.pi * |sectionFlux h u z₀ / (Real.pi * R ^ 2) - m| =
          |Real.pi * (sectionFlux h u z₀ / (Real.pi * R ^ 2) - m)| by rw [abs_mul, abs_of_pos hPiPos],
        ← hSlice_w0_0_eq]
      exact hBall0_eq
    have h2 : |sectionFlux h u z₀ / (Real.pi * R ^ 2) - m| ≤
        Real.pi⁻¹ * (3 * volume.real (Metric.ball (0 : Cartesian) 2) + 3 * K₀ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hPiPos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hPiPos.ne', one_mul] at this
    have h3 : |m| ≤ |sectionFlux h u z₀ / (Real.pi * R ^ 2)| +
        |sectionFlux h u z₀ / (Real.pi * R ^ 2) - m| := by
      have hEq : m = sectionFlux h u z₀ / (Real.pi * R ^ 2) -
          (sectionFlux h u z₀ / (Real.pi * R ^ 2) - m) := by ring
      calc
        |m| = |sectionFlux h u z₀ / (Real.pi * R ^ 2) -
            (sectionFlux h u z₀ / (Real.pi * R ^ 2) - m)| := congrArg abs hEq
        _ ≤ |sectionFlux h u z₀ / (Real.pi * R ^ 2)| +
              |sectionFlux h u z₀ / (Real.pi * R ^ 2) - m| := abs_sub _ _
    linarith only [h3, h2, hFluxBd]
  have hAxNorm : ‖axialUnit‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [axialUnit]
  have hConstMem : MemLp (fun _ : Cartesian => m • axialUnit) 2 (volume.restrict (unitSlab hb 1)) :=
    memLp_const (m • axialUnit)
  have hAddEq : (hUw_memLp.toLp u_win) = hW0_memLp.toLp w₀ + hConstMem.toLp (fun _ => m • axialUnit) := by
    ext1
    filter_upwards [hUw_memLp.coeFn_toLp, hW0_memLp.coeFn_toLp, hConstMem.coeFn_toLp,
      (Lp.coeFn_add (hW0_memLp.toLp w₀) (hConstMem.toLp (fun _ => m • axialUnit)))] with y hy1 hy2 hy3 hy4
    rw [hy4, Pi.add_apply, hy1, hy2, hy3]
    simp [hm_def]
  have hNormUw : ‖hUw_memLp.toLp u_win‖ = Real.sqrt (∫ y in unitSlab hb 1, ‖u_win y‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), AppC.Lemma02LpPressure.sq_norm_toLp_eq_integral hUw_memLp]
  have hNormW0 : ‖hW0_memLp.toLp w₀‖ = Real.sqrt (∫ y in unitSlab hb 1, ‖w₀ y‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), AppC.Lemma02LpPressure.sq_norm_toLp_eq_integral hW0_memLp]
  have hNormM : ‖hConstMem.toLp (fun _ => m • axialUnit)‖ =
      |m| * Real.sqrt (volume.real (unitSlab hb 1)) := by
    have hSq : ‖hConstMem.toLp (fun _ => m • axialUnit)‖ ^ 2 =
        |m| ^ 2 * volume.real (unitSlab hb 1) := by
      rw [AppC.Lemma02LpPressure.sq_norm_toLp_eq_integral hConstMem]
      simp_rw [norm_smul, Real.norm_eq_abs, hAxNorm, mul_one, setIntegral_const, smul_eq_mul]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hSq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  have hTri : Real.sqrt (∫ y in unitSlab hb 1, ‖u_win y‖ ^ 2) ≤
      Real.sqrt (∫ y in unitSlab hb 1, ‖w₀ y‖ ^ 2) + |m| * Real.sqrt (volume.real (unitSlab hb 1)) := by
    rw [← hNormUw, ← hNormW0, ← hNormM, hAddEq]
    exact norm_add_le _ _
  have hSqrtVol : Real.sqrt (volume.real (unitSlab hb 1)) ≤
      Real.sqrt (volume.real (Metric.ball (0 : Cartesian) 2)) :=
    Real.sqrt_le_sqrt hVolLe
  have hMulM : |m| * Real.sqrt (volume.real (unitSlab hb 1)) ≤
      (B_flux + Real.pi⁻¹ * (3 * volume.real (Metric.ball (0 : Cartesian) 2) + 3 * K₀ ^ 2)) *
        Real.sqrt (volume.real (Metric.ball (0 : Cartesian) 2)) :=
    mul_le_mul hM_abs hSqrtVol (Real.sqrt_nonneg _)
      (by have := Real.pi_pos; have := hB0; positivity)
  linarith only [hTri, hW0_l2, hMulM]

private theorem frame_slab_velocity_pressure_l2 {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 6 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p)
    (hGlob : ∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 10, |jet (liftCircle L h) j z| ≤ 1 / 400)
    (hJetμ : ∀ z : ℝ, jetScale (9 / 2 : ℝ) 6 (fun k => jet (liftCircle L h) k z) ≤ μC / 4)
    (hTens : ∀ z : ℝ, 0 < tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / liftCircle L h z ∧
      tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / liftCircle L h z < 3 / 2)
    (z₀ B_flux : ℝ) (hB0 : 0 ≤ B_flux)
    (hFluxBd : |sectionFlux h u z₀ / (Real.pi * liftCircle L h z₀ ^ 2)| ≤ B_flux) :
    let hl := liftCircle L h
    let R := hl z₀
    let hb := radiusFrame hl z₀ R
    let u_win := windowVelocity u z₀ R 0
    let p_win : Cartesian → ℝ := fun y => R * liftField L p (R • y + EuclideanSpace.single (2 : Fin 3) z₀)
    (Real.sqrt (∫ y in unitSlab hb 1, ‖u_win y‖ ^ 2) ≤
      unitSlabKornConstant * Real.sqrt frameStrainConst +
        (B_flux + Real.pi⁻¹ * (3 * volume.real (Metric.ball (0 : Cartesian) 2) +
          3 * (unitSlabKornConstant * Real.sqrt frameStrainConst) ^ 2)) *
          Real.sqrt (volume.real (Metric.ball (0 : Cartesian) 2))) ∧
      Real.sqrt (∫ y in unitSlab hb 1, p_win y ^ 2) ≤
        unitSlabPressureConstant * (Real.sqrt frameStrainConst + 12) := by
  intro hl R hb u_win p_win
  have hR : 0 < R := hp (z₀ : AddCircle L)
  have hL : 0 < L := Fact.out
  have hL' : 0 < R⁻¹ * L := mul_pos (inv_pos.mpr hR) hL
  let _ : Fact (0 < R⁻¹ * L) := ⟨hL'⟩
  let h_f : AddCircle (R⁻¹ * L) → ℝ := frameRadius h z₀ R hL hR
  let u_f : Velocity (R⁻¹ * L) := frameVelocity u z₀ R hL hR
  let p_f : Pressure (R⁻¹ * L) := framePressure p z₀ R hL hR
  have hFrame : ClassicalStokes 1 1 h_f u_f p_f :=
    frame_classicalStokes (hh.of_le (by norm_num)) hp hs z₀ R hR
  have hEqBr : liftCircle (R⁻¹ * L) h_f = hb := by
    ext y
    change liftCircle (R⁻¹ * L)
        (S08.ParameterDilation.scaledRadius (inv_pos.mpr hR) hL
          (S07.Prop01AxialTranslation.axialTranslate z₀ h)) y =
      liftCircle L h (z₀ + R * y) / R
    rw [S08.ParameterDilation.liftCircle_scaledRadius,
      S07.Prop01AxialTranslation.liftCircle_axialTranslate]
    simp only [inv_inv]
    ring
  have hEqUw : u_win = liftField (R⁻¹ * L) u_f :=
    funext fun x => (liftField_frameVelocity u z₀ R hL hR x).symm
  have hEqPw : p_win = liftField (R⁻¹ * L) p_f := by
    ext y
    change R * liftField L p (R • y + EuclideanSpace.single (2 : Fin 3) z₀) =
      liftField (R⁻¹ * L) (S08.ParameterDilation.scaledPressure (inv_pos.mpr hR) hL 1
        (shiftPeriodic z₀ p)) y
    rw [S08.ParameterDilation.liftField_scaledPressure, one_div, inv_inv, liftField_shiftPeriodic]
    congr 2
    ext k
    fin_cases k
    · change R * y 0 + 0 = R * y 0 + z₀ * (0 : ℝ); ring
    · change R * y 1 + 0 = R * y 1 + z₀ * (0 : ℝ); ring
    · change R * y 2 + z₀ = R * y 2 + z₀ * (1 : ℝ); ring
  have hB := radiusFrame_window_bounds hh (fun z => hp (z : AddCircle L)) hGlob hJetμ z₀
  have hBand : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ hb z ∧ hb z ≤ 11 / 10 :=
    fun z hz => hB.1 z (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have hPosHb : ∀ z : ℝ, 0 < hb z := fun z => div_pos (hp ((z₀ + R * z : ℝ) : AddCircle L)) hR
  have hPosHf : ∀ z : AddCircle (R⁻¹ * L), 0 < h_f z := by
    intro z
    induction z using Quotient.inductionOn' with
    | _ w =>
      change 0 < liftCircle (R⁻¹ * L) h_f w
      rw [hEqBr]
      exact hPosHb w
  have hhb_cd : ContDiff ℝ 6 hb := by
    change ContDiff ℝ 6 (fun y : ℝ => hl (z₀ + R * y) / R)
    exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const R
  have hContHf : Continuous h_f := by
    rw [continuous_coinduced_dom]
    change Continuous (liftCircle (R⁻¹ * L) h_f)
    rw [hEqBr]; exact hhb_cd.continuous
  have hOpenSlab : IsOpen (unitSlab hb 1) :=
    isOpen_unitSlab fun _ _ => hhb_cd.continuous.continuousAt
  have hVol := unitSlab_volume_real_bounds hBand
  have hFinSlab : IsFiniteMeasure (volume.restrict (unitSlab hb 1)) :=
    isFiniteMeasure_restrict.mpr hVol.2.1.ne
  have hSubTube : unitSlab hb 1 ⊆ liftedTube h_f := by
    intro y hy
    rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hPosHf]
    rw [hEqBr]
    exact hy.2
  have hSubClTube : closure (unitSlab hb 1) ⊆ liftedClosedTube h_f := by
    have hClosed : IsClosed (liftedClosedTube h_f) := by
      have hEqSet : liftedClosedTube h_f =
          {x : Cartesian | ‖transversePart x‖ ≤ liftCircle (R⁻¹ * L) h_f (x 2)} := by
        ext x; exact S05.Prop01ScreenedIdentity.mem_liftedClosedTube_iff_transverse hContHf hPosHf
      rw [hEqSet, hEqBr]
      exact isClosed_le
        (continuous_fst.comp (continuous_periodicProjection (R⁻¹ * L))).norm
        (hhb_cd.continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
    exact closure_minimal (hSubTube.trans fun _ hx => subset_closure hx) hClosed
  have hSlabSubBall2 : unitSlab hb 1 ⊆ Metric.ball (0 : Cartesian) 2 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hAx : |x 2| < 1 := hx.1
    have hTr : ‖transversePart x‖ < hb (x 2) := hx.2
    have hHbLe : hb (x 2) ≤ 11 / 10 := (hBand (x 2) (abs_lt.mp hAx)).2
    have hSq : ‖x‖ ^ 2 < 4 := by
      have hNormSq : ‖x‖ ^ 2 = ‖transversePart x‖ ^ 2 + (x 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_three, Fin.sum_univ_two, transversePart]
      have h1 : ‖transversePart x‖ ^ 2 < (11 / 10 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (transversePart x)]) (hTr.trans_le hHbLe)
      have h2 : (x 2) ^ 2 < 1 := by
        have := abs_lt.mp hAx
        nlinarith
      linarith
    exact (sq_lt_sq₀ (norm_nonneg x) (by norm_num)).mp (by nlinarith)
  have hClosCompact : IsCompact (closure (unitSlab hb 1)) :=
    (isCompact_closedBall (0 : Cartesian) 2).of_isClosed_subset isClosed_closure
      (closure_minimal (hSlabSubBall2.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
  have hStrainLe : ∫ x in unitSlab hb 1, strainDensity (fderiv ℝ u_win x) ≤ frameStrainConst :=
    windowEnergy_unitSlab_strain_le hh hp hs hGlob hJetμ hTens z₀
  let w₀ : Cartesian → Cartesian := subtractSlabAxialMean hb 1 u_win
  let m : ℝ := slabAxialMean hb 1 u_win
  have hm_def : ∀ x : Cartesian, w₀ x = u_win x - m • axialUnit := fun _ => rfl
  have hDerivEq : ∀ x : Cartesian, fderiv ℝ w₀ x = fderiv ℝ u_win x := fun x => by
    change fderiv ℝ (fun y => u_win y - m • axialUnit) x = fderiv ℝ u_win x
    exact fderiv_sub_const (m • axialUnit)
  have hUw_contCl : ContinuousOn u_win (closure (unitSlab hb 1)) := by
    rw [hEqUw]
    exact hFrame.velocityClosure.continuousOn.mono hSubClTube
  have hW0_contCl : ContinuousOn w₀ (closure (unitSlab hb 1)) :=
    hUw_contCl.sub continuousOn_const
  have hW0_memLp : MemLp w₀ 2 (volume.restrict (unitSlab hb 1)) := by
    obtain ⟨Mw, hMw⟩ := hClosCompact.exists_bound_of_continuousOn hW0_contCl
    exact MemLp.of_bound ((hW0_contCl.mono subset_closure).aestronglyMeasurable hOpenSlab.measurableSet)
      (max Mw 0)
      (ae_restrict_of_forall_mem hOpenSlab.measurableSet fun x hx =>
        (hMw x (subset_closure hx)).trans (le_max_left _ _))
  have hUw_memLp : MemLp u_win 2 (volume.restrict (unitSlab hb 1)) := by
    obtain ⟨Mu, hMu⟩ := hClosCompact.exists_bound_of_continuousOn hUw_contCl
    exact MemLp.of_bound ((hUw_contCl.mono subset_closure).aestronglyMeasurable hOpenSlab.measurableSet)
      (max Mu 0)
      (ae_restrict_of_forall_mem hOpenSlab.measurableSet fun x hx =>
        (hMu x (subset_closure hx)).trans (le_max_left _ _))
  have hUniqueHf : UniqueDiffOn ℝ (liftedClosedTube h_f) :=
    uniqueDiffOn_liftedClosedTube hContHf hPosHf (by rw [hEqBr]; exact hhb_cd.differentiable (by decide))
  have hDUw_contCl : ContinuousOn (fderivWithin ℝ (liftField (R⁻¹ * L) u_f) (liftedClosedTube h_f))
      (closure (unitSlab hb 1)) :=
    (hFrame.velocityClosure.continuousOn_fderivWithin hUniqueHf le_rfl).mono hSubClTube
  have hDUw_eq_on : ∀ x ∈ unitSlab hb 1,
      fderiv ℝ u_win x = fderivWithin ℝ (liftField (R⁻¹ * L) u_f) (liftedClosedTube h_f) x := by
    intro x hx
    rw [hEqUw]
    have hxTube : x ∈ liftedTube h_f := hSubTube hx
    have hOpenTube : IsOpen (liftedTube h_f) := isOpen_liftedTube hContHf
    have hDiffCl : DifferentiableWithinAt ℝ (liftField (R⁻¹ * L) u_f) (liftedClosedTube h_f) x :=
      hFrame.velocityClosure.differentiableOn one_ne_zero _ (subset_closure hxTube)
    exact (fderivWithin_of_isOpen hOpenTube hxTube).symm.trans
      (fderivWithin_subset (fun _ hy => subset_closure hy)
        (hOpenTube.uniqueDiffWithinAt hxTube) hDiffCl)
  have hDUw_memLp : MemLp (fderiv ℝ u_win) 2 (volume.restrict (unitSlab hb 1)) := by
    obtain ⟨Md, hMd⟩ := hClosCompact.exists_bound_of_continuousOn hDUw_contCl
    have hAEM : AEStronglyMeasurable (fderivWithin ℝ (liftField (R⁻¹ * L) u_f) (liftedClosedTube h_f))
        (volume.restrict (unitSlab hb 1)) :=
      (hDUw_contCl.mono subset_closure).aestronglyMeasurable hOpenSlab.measurableSet
    have hMemCl : MemLp (fderivWithin ℝ (liftField (R⁻¹ * L) u_f) (liftedClosedTube h_f)) 2
        (volume.restrict (unitSlab hb 1)) :=
      MemLp.of_bound hAEM (max Md 0)
        (ae_restrict_of_forall_mem hOpenSlab.measurableSet fun x hx =>
          (hMd x (subset_closure hx)).trans (le_max_left _ _))
    refine hMemCl.ae_eq ?_
    filter_upwards [ae_restrict_mem hOpenSlab.measurableSet] with x hx
    exact (hDUw_eq_on x hx).symm
  have hDW0_memLp : MemLp (fderiv ℝ w₀) 2 (volume.restrict (unitSlab hb 1)) := by
    simpa only [show fderiv ℝ w₀ = fderiv ℝ u_win from funext hDerivEq] using hDUw_memLp
  have hW0_cd1 : ContDiffOn ℝ 1 w₀ (unitSlab hb 1) := by
    have hUw1 : ContDiffOn ℝ 1 u_win (unitSlab hb 1) := by
      rw [hEqUw]
      exact (hFrame.velocityInterior.of_le (by norm_num)).mono hSubTube
    exact hUw1.sub contDiffOn_const
  have hW0_weak : WeakDerivative volume (unitSlab hb 1) w₀ (fderiv ℝ w₀) :=
    AppC.Lemma06WindowDivergence.weakDerivative_of_contDiffOn hOpenSlab hW0_cd1
  have hW0_sym : SlabSymmetric hb 1 w₀ := by
    have hAx : CartesianAxisymmetricOn (unitSlab hb 1) u_win := by
      intro y hy θ
      rw [hEqUw]
      have hxMem : periodicProjection (R⁻¹ * L) y ∈ closure (tube h_f) := subset_closure (hSubTube hy)
      have hProjRot : periodicProjection (R⁻¹ * L) (rotateCartesian θ y) =
          (rotateTransverse θ (periodicProjection (R⁻¹ * L) y).1,
            (periodicProjection (R⁻¹ * L) y).2) := by
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · simp [periodicProjection, rotateCartesian]
      change u_f (periodicProjection (R⁻¹ * L) (rotateCartesian θ y)) =
        rotateCartesian θ (u_f (periodicProjection (R⁻¹ * L) y))
      rw [hProjRot]
      exact hFrame.axisymmetric _ hxMem θ
    have hAxW0 := AppB.Lemma01MeanSubtraction.cartesianAxisymmetric_subtractSlabAxialMean hAx
    refine ⟨fun θ => ?_, ?_⟩
    · filter_upwards [ae_restrict_mem hOpenSlab.measurableSet] with y hy
      rw [← AppB.Lemma01OrthogonalAction.rotation_real]
      exact hAxW0 y hy θ
    · filter_upwards [ae_restrict_mem hOpenSlab.measurableSet] with y hy
      have hxMem : periodicProjection (R⁻¹ * L) y ∈ closure (tube h_f) := subset_closure (hSubTube hy)
      have hSw := hFrame.swirlFree (periodicProjection (R⁻¹ * L) y) hxMem
      have h0 : w₀ y 0 = (liftField (R⁻¹ * L) u_f y) 0 := by
        simp [hm_def, hEqUw, axialUnit, PiLp.sub_apply, PiLp.smul_apply]
      have h1 : w₀ y 1 = (liftField (R⁻¹ * L) u_f y) 1 := by
        simp [hm_def, hEqUw, axialUnit, PiLp.sub_apply, PiLp.smul_apply]
      rw [h0, h1]
      exact hSw
  have hW0_mean0 : (∫ x in unitSlab hb 1, w₀ x 2) = 0 :=
    AppB.Lemma01MeanSubtraction.integral_axialComponent_subtractSlabAxialMean
      hVol.1 hVol.2.1 hUw_memLp
  have hKorn := unitSlabKornConstant_spec (hhb_cd.of_le (by norm_num)) hPosHb
    hBand hB.2.1 hB.2.2.1 hW0_weak hW0_memLp hDW0_memLp hW0_sym hW0_mean0
  have hStrainW0 : ∫ x in unitSlab hb 1, strainDensity (fderiv ℝ w₀ x) ≤ frameStrainConst := by
    simpa only [show fderiv ℝ w₀ = fderiv ℝ u_win from funext hDerivEq] using hStrainLe
  let K₀ : ℝ := unitSlabKornConstant * Real.sqrt frameStrainConst
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg unitSlabKornConstant_pos.le (Real.sqrt_nonneg _)
  have hKornLe : Real.sqrt (∫ x in unitSlab hb 1, ‖w₀ x‖ ^ 2) +
      Real.sqrt (∫ x in unitSlab hb 1, gradientDensity (fderiv ℝ u_win x)) ≤ K₀ := by
    have h1 := hKorn.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hStrainW0)
      unitSlabKornConstant_pos.le)
    simpa only [show fderiv ℝ w₀ = fderiv ℝ u_win from funext hDerivEq] using h1
  have hW0_l2 : Real.sqrt (∫ x in unitSlab hb 1, ‖w₀ x‖ ^ 2) ≤ K₀ := by
    linarith only [hKornLe, Real.sqrt_nonneg (∫ x in unitSlab hb 1, gradientDensity (fderiv ℝ u_win x))]
  have hGrad_l2 : Real.sqrt (∫ x in unitSlab hb 1, gradientDensity (fderiv ℝ u_win x)) ≤ K₀ := by
    linarith only [hKornLe, Real.sqrt_nonneg (∫ x in unitSlab hb 1, ‖w₀ x‖ ^ 2)]
  have hBall0_eq :
      |∫ s in Metric.ball (0 : Transverse) 1, w₀ (sectionPoint (hb 0 • s) 0) 2| ≤
        3 * volume.real (Metric.ball (0 : Cartesian) 2) + 3 * K₀ ^ 2 :=
    frame_ball0_of_l2 hBand hB.2.1 hPosHb hhb_cd hOpenSlab hClosCompact
      hFinSlab hVol.2.2.1 hK₀_nn hDerivEq hW0_contCl hW0_memLp hDUw_contCl hDUw_eq_on hDUw_memLp hW0_cd1
      hW0_l2 hGrad_l2
  have hHb0 : hb 0 = 1 := by
    change hl (z₀ + R * 0) / R = 1
    rw [mul_zero, add_zero, div_self hR.ne']
  have hUw_l2_le : Real.sqrt (∫ y in unitSlab hb 1, ‖u_win y‖ ^ 2) ≤
      K₀ + (B_flux + Real.pi⁻¹ * (3 * volume.real (Metric.ball (0 : Cartesian) 2) + 3 * K₀ ^ 2)) *
        Real.sqrt (volume.real (Metric.ball (0 : Cartesian) 2)) :=
    frame_velocity_l2_of_ball0 hp hs hR rfl hHb0 hm_def (fun _ => rfl) hUw_contCl hUw_memLp
      hW0_memLp hFinSlab hVol.2.2.1 hW0_l2 hBall0_eq hB0 hFluxBd
  have hStrain_l2 : Real.sqrt (∫ x in unitSlab hb 1, strainDensity (fderiv ℝ u_win x)) ≤
      Real.sqrt frameStrainConst := Real.sqrt_le_sqrt hStrainLe
  exact ⟨hUw_l2_le, frame_slab_pressure_l2 hFrame hEqBr hEqUw hEqPw hBand hB.2.1 hB.2.2.1
    hPosHb hPosHf hhb_cd hContHf hOpenSlab hSubClTube hClosCompact hFinSlab hDUw_memLp hStrain_l2⟩

/-- Uniform `L²` velocity and pressure bounds on exterior balls of radius `R₀ ≤ c_min`. -/
theorem exterior_ball_l2_bounds {s : ℝ} (setup : BootstrapSetup s)
    [Fact (0 < 1 / setup.ε)] {f : PeriodicSobolev (1 / setup.ε) s}
    (b : TerminalBundle setup f) {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (hSub : Icc a₀ b₀ ⊆ (periodicOrbit (1 / setup.ε) (b.Zlim b.sStar))ᶜ) :
    ∃ (t₀ c_min R_max M_10 B_vel L_u L_p : ℝ),
      t₀ ∈ Ioo 0 b.T₁ ∧ 0 < c_min ∧ 0 < R_max ∧ 0 ≤ M_10 ∧ 0 ≤ B_vel ∧ 0 ≤ L_u ∧ 0 ≤ L_p ∧
      ∀ t ∈ Ico t₀ b.T₁,
        (∀ z ∈ Icc a₀ b₀, c_min ≤ liftCircle (1 / setup.ε) (b.h t) z ∧
          liftCircle (1 / setup.ε) (b.h t) z ≤ R_max) ∧
        (∀ j ∈ Icc (1 : ℕ) 10, ∀ z ∈ Icc a₀ b₀,
          |iteratedDeriv j (liftCircle (1 / setup.ε) (b.h t)) z| ≤ M_10) ∧
        (∀ (c : Cartesian) (R₀ : ℝ), c 2 ∈ Icc a₀ b₀ → 0 < R₀ → R₀ ≤ c_min →
          l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField (1 / setup.ε) (b.u t)) ≤ L_u ∧
          l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField (1 / setup.ε) (b.π t)) ≤ L_p) := by
  let L : ℝ := 1 / setup.ε
  obtain ⟨t₀, c_min, M_10, B_vel, ht₀, hc_min, hM10, hBvel, hExt⟩ :=
    exterior_height_and_jet_bounds setup b hab hSub
  have hHoutPos : 0 < b.Hout := by
    have ht₀_ico : t₀ ∈ Ico t₀ b.T₁ := ⟨le_rfl, ht₀.2⟩
    have hMem := (hExt t₀ ht₀_ico).1 a₀ ⟨le_rfl, hab.le⟩
    linarith [hMem.1]
  let K₀ : ℝ := unitSlabKornConstant * Real.sqrt frameStrainConst
  let C_u : ℝ := K₀ + (B_vel + Real.pi⁻¹ * (3 * volume.real (Metric.ball (0 : Cartesian) 2) + 3 * K₀ ^ 2)) *
      Real.sqrt (volume.real (Metric.ball (0 : Cartesian) 2))
  let C_p : ℝ := unitSlabPressureConstant * (Real.sqrt frameStrainConst + 12)
  have hCu_nn : 0 ≤ C_u := by have := Real.pi_pos; have := unitSlabKornConstant_pos; positivity
  have hCp_nn : 0 ≤ C_p :=
    mul_nonneg unitSlabPressureConstant_pos.le (by positivity)
  let L_u : ℝ := b.Hout * Real.sqrt b.Hout * C_u
  let L_p : ℝ := Real.sqrt b.Hout * C_p
  refine ⟨t₀, c_min, b.Hout, M_10, B_vel, L_u, L_p, ht₀, hc_min, hHoutPos, hM10, hBvel,
    by positivity, by positivity, ?_⟩
  intro t ht
  have ht_oo : t ∈ Ioo 0 b.T₁ := ⟨ht₀.1.trans_le ht.1, ht.2⟩
  have ht_ico : t ∈ Ico 0 b.T₁ := ⟨ht_oo.1.le, ht_oo.2⟩
  have ht_life : t ∈ S08.BootstrapContinuation.lifespan (b.T₁ : WithTop ℝ) :=
    ⟨ht_ico.1, WithTop.coe_lt_coe.mpr ht_ico.2⟩
  have hSmooth6 : ContDiff ℝ 6 (liftCircle L (b.h t)) := by
    have hSlice : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ => liftCircle L (b.h t) z) univ :=
      b.hSmooth.comp (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ => (t, z)).contDiffOn
        (fun z _ => ⟨ht_oo.1, ht_oo.2⟩)
    exact (contDiffOn_univ.mp hSlice).of_le (by norm_num)
  have hPos_t : ∀ z : AddCircle L, 0 < b.h t z := b.hS08Evo.positive t ht_life
  have hStokes_t : ClassicalStokes 1 1 (b.h t) (b.u t) (b.π t) := b.hS08Evo.stokes t ht_life
  have hTens_t : ∀ z : ℝ,
      0 < tension 1 1 (fun _ => b.h t) (fun _ => b.u t) (fun _ => b.π t) 0 / liftCircle L (b.h t) z ∧
        tension 1 1 (fun _ => b.h t) (fun _ => b.u t) (fun _ => b.π t) 0 / liftCircle L (b.h t) z < 3 / 2 := by
    intro z
    have hZeq : b.Z (b.A z t) t = z := b.hRed.inverseLeft z t ht_ico
    have hEqH : AppF.Lemma05BootstrapPeriod.labelHeight b.h b.Z t (b.A z t) = liftCircle L (b.h t) z := by
      simp [AppF.Lemma05BootstrapPeriod.labelHeight, hZeq, L]
    have hTenEq : tension 1 1 (fun _ => b.h t) (fun _ => b.u t) (fun _ => b.π t) 0 =
        tension 1 1 b.h b.u b.π t := rfl
    rw [hTenEq, ← hEqH]
    exact b.hTens_ratio t ht_ico (b.A z t)
  refine ⟨(hExt t ht).1, (hExt t ht).2.1, ?_⟩
  intro c R₀ hcMem hR₀ hR₀Le
  let z₀ : ℝ := c 2
  let hl : ℝ → ℝ := liftCircle L (b.h t)
  let R : ℝ := hl z₀
  let hb : ℝ → ℝ := radiusFrame hl z₀ R
  let u_win := windowVelocity (b.u t) z₀ R 0
  let p_win : Cartesian → ℝ := fun y => R * liftField L (b.π t) (R • y + EuclideanSpace.single (2 : Fin 3) z₀)
  have hR_bounds := (hExt t ht).1 z₀ hcMem
  have hR_ge : R₀ ≤ R := hR₀Le.trans hR_bounds.1
  have hR_pos : 0 < R := hR₀.trans_le hR_ge
  have hR_le : R ≤ b.Hout := hR_bounds.2
  have hFluxBd : |sectionFlux (b.h t) (b.u t) z₀ / (Real.pi * R ^ 2)| ≤ B_vel := by
    rw [flux_eq_F_Q setup b ht_oo z₀]
    change |b.F.Q t z₀ / (Real.pi * liftCircle (1 / setup.ε) (b.h t) z₀ ^ 2)| ≤ B_vel
    rw [← congrFun (congrFun b.hF_h t) z₀]
    exact (hExt t ht).2.2.2.2 z₀ hcMem
  obtain ⟨hUw_l2, hPw_l2⟩ :=
    frame_slab_velocity_pressure_l2 hSmooth6 hPos_t hStokes_t (hExt t ht).2.2.2.1 (hExt t ht).2.2.1
      hTens_t z₀ B_vel hBvel hFluxBd
  let S_phys : Set Cartesian := rampSlab hl (Ioo (z₀ - R) (z₀ + R))
  let D := AppA.Lemma01Dilation.dilation (z₀ • axialUnit) R hR_pos.ne'
  have hD_apply : ∀ y : Cartesian, D y = R • y + EuclideanSpace.single (2 : Fin 3) z₀ := fun y => by
    ext i
    fin_cases i <;>
      simp [D, AppA.Lemma01Dilation.dilation, axialUnit, add_comm]
  have hPre_S : D ⁻¹' S_phys = unitSlab hb 1 := by
    ext y
    have hD2 : (D y) 2 = z₀ + R * y 2 := by
      rw [hD_apply]; simp [PiLp.add_apply, PiLp.smul_apply]; ring
    have hDTr : transversePart (D y) = R • transversePart y := by
      rw [hD_apply]; ext i; fin_cases i <;> simp [transversePart]
    have hTransEq : !₂[(D y) 0, (D y) 1] = transversePart (D y) := rfl
    change (z₀ - R < (D y) 2 ∧ (D y) 2 < z₀ + R) ∧ ‖!₂[(D y) 0, (D y) 1]‖ < hl ((D y) 2) ↔
      |y 2| < 1 ∧ ‖transversePart y‖ < hl (z₀ + R * y 2) / R
    rw [hTransEq, hD2, hDTr, norm_smul, Real.norm_of_nonneg hR_pos.le, abs_lt, lt_div_iff₀ hR_pos]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩
    · refine ⟨⟨by nlinarith, by nlinarith⟩, by linarith⟩
    · refine ⟨⟨by nlinarith, by nlinarith⟩, by linarith⟩
  have hBallSub : liftedTube (b.h t) ∩ Metric.ball c R₀ ⊆ S_phys := by
    intro x hx
    have hxTube : x ∈ liftedTube (b.h t) := hx.1
    have hxBall : dist x c < R₀ := hx.2
    have hDist2 : |x 2 - z₀| ≤ ‖x - c‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - c) 2
    have hAx : |x 2 - z₀| < R := hDist2.trans_lt (hxBall.trans_le hR_ge)
    have hTr : ‖WithLp.toLp 2 ![x 0, x 1]‖ < hl (x 2) := by
      rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hPos_t] at hxTube
      simpa only [hl, periodicProjection] using hxTube
    exact ⟨abs_lt.mp hAx |>.imp (fun h1 => by linarith) (fun h2 => by linarith), hTr⟩
  have hContHt : Continuous (b.h t) := continuous_coinduced_dom.mpr hSmooth6.continuous
  have hOpenU : IsOpen (liftedTube (b.h t)) := isOpen_liftedTube hContHt
  have hSubCl : closure S_phys ⊆ liftedClosedTube (b.h t) := by
    have hClosed : IsClosed (liftedClosedTube (b.h t)) := by
      have hEqSet : liftedClosedTube (b.h t) =
          {x : Cartesian | ‖transversePart x‖ ≤ liftCircle L (b.h t) (x 2)} := by
        ext x; exact S05.Prop01ScreenedIdentity.mem_liftedClosedTube_iff_transverse hContHt hPos_t
      rw [hEqSet]
      exact isClosed_le (continuous_fst.comp (continuous_periodicProjection L)).norm
        (hSmooth6.continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
    refine closure_minimal (fun x hx => subset_closure ?_) hClosed
    change x ∈ liftedTube (b.h t)
    rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hPos_t]
    simpa only [periodicProjection] using hx.2
  have hCompactCl : IsCompact (closure S_phys) := by
    have hSubBall : S_phys ⊆ Metric.closedBall (z₀ • axialUnit) (b.Hout + R) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hxTr : ‖transversePart x‖ < hl (x 2) := hx.2
      have hHbLe : hl (x 2) ≤ b.Hout := by
        have hZeq := b.hRed.inverseLeft (x 2) t ht_ico
        have hH := b.hH_upper t ht_ico (b.A (x 2) t)
        simpa only [AppF.Lemma05BootstrapPeriod.labelHeight, hZeq, L] using hH
      have hNormSq : ‖x - z₀ • axialUnit‖ ^ 2 = ‖transversePart x‖ ^ 2 + (x 2 - z₀) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_three, Fin.sum_univ_two, transversePart, axialUnit]
      have hAx : |x 2 - z₀| < R := abs_lt.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
      have h1 : ‖transversePart x‖ ^ 2 ≤ b.Hout ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hHoutPos.le).mpr (hxTr.le.trans hHbLe)
      have h2 : (x 2 - z₀) ^ 2 ≤ R ^ 2 := by
        have := abs_lt.mp hAx
        nlinarith [sq_abs (x 2 - z₀)]
      have hSum : ‖x - z₀ • axialUnit‖ ^ 2 ≤ (b.Hout + R) ^ 2 := by
        nlinarith [hNormSq, h1, h2, hHoutPos, hR_pos]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSum
    exact (isCompact_closedBall (z₀ • axialUnit) (b.Hout + R)).of_isClosed_subset isClosed_closure
      (closure_minimal hSubBall Metric.isClosed_closedBall)
  have hS_meas : MeasurableSet S_phys := measurableSet_rampSlab hSmooth6.continuous.measurable measurableSet_Ioo
  have hFinS : IsFiniteMeasure (volume.restrict S_phys) :=
    isFiniteMeasure_restrict.mpr (lt_of_le_of_lt (measure_mono subset_closure) hCompactCl.measure_lt_top).ne
  have hContHb : Continuous hb := by
    change Continuous (fun y : ℝ => hl (z₀ + R * y) / R)
    exact (hSmooth6.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).div_const R
  have hUnit_meas : MeasurableSet (unitSlab hb 1) :=
    (isOpen_unitSlab fun _ _ => hContHb.continuousAt).measurableSet
  have hMemU : MemLp (liftField L (b.u t)) 2 (volume.restrict S_phys) := by
    have hContU := hStokes_t.velocityClosure.continuousOn.mono hSubCl
    obtain ⟨Mu, hMu⟩ := hCompactCl.exists_bound_of_continuousOn hContU
    exact MemLp.of_bound ((hContU.mono subset_closure).aestronglyMeasurable hS_meas) (max Mu 0)
      (ae_restrict_of_forall_mem hS_meas fun x hx => (hMu x (subset_closure hx)).trans (le_max_left _ _))
  have hMemP : MemLp (liftField L (b.π t)) 2 (volume.restrict S_phys) := by
    have hContP := hStokes_t.pressureClosure.mono hSubCl
    obtain ⟨Mp, hMp⟩ := hCompactCl.exists_bound_of_continuousOn hContP
    exact MemLp.of_bound ((hContP.mono subset_closure).aestronglyMeasurable hS_meas) (max Mp 0)
      (ae_restrict_of_forall_mem hS_meas fun x hx => (hMp x (subset_closure hx)).trans (le_max_left _ _))
  have hDil (φ : Cartesian → ℝ) :
      (∫ x in S_phys, φ x) = R ^ 3 * ∫ y in unitSlab hb 1, φ (D y) := by
    have hInd : (fun y : Cartesian => (unitSlab hb 1).indicator (fun z => φ (D z)) y) =
        fun y => (S_phys.indicator φ) (D y) := by
      funext y
      by_cases hy : y ∈ unitSlab hb 1
      · have hy' : D y ∈ S_phys := by rw [← hPre_S] at hy; exact hy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      · have hy' : D y ∉ S_phys := by rw [← hPre_S] at hy; exact hy
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    rw [← integral_indicator hS_meas, ← integral_indicator hUnit_meas, hInd,
      AppA.Lemma01Dilation.integral_comp_dilation (z₀ • axialUnit) hR_pos (S_phys.indicator φ),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hR_pos.ne'), one_mul]
  have hU_int_eq : (∫ x in S_phys, ‖liftField L (b.u t) x‖ ^ 2) =
      R ^ 3 * ∫ y in unitSlab hb 1, ‖u_win y‖ ^ 2 := by
    rw [hDil (fun x => ‖liftField L (b.u t) x‖ ^ 2)]
    congr 1
    refine setIntegral_congr_fun hUnit_meas fun y _ => ?_
    have hEqU : u_win y = liftField L (b.u t) (D y) := by
      rw [hD_apply]
      ext i
      fin_cases i <;> simp [u_win, windowVelocity, L]
    rw [hEqU]
  have hP_int_eq : (∫ x in S_phys, ‖liftField L (b.π t) x‖ ^ 2) =
      R * ∫ y in unitSlab hb 1, p_win y ^ 2 := by
    rw [hDil (fun x => ‖liftField L (b.π t) x‖ ^ 2)]
    have hFun : (fun y : Cartesian => ‖liftField L (b.π t) (D y)‖ ^ 2) =
        fun y => R⁻¹ ^ 2 * p_win y ^ 2 := by
      funext y
      have hEqP : p_win y = R * liftField L (b.π t) (D y) := by rw [hD_apply]
      rw [Real.norm_eq_abs, sq_abs, hEqP]
      field_simp [hR_pos.ne']
    rw [hFun, integral_const_mul]
    field_simp [hR_pos.ne']
  have hL2_le_sqrt : ∀ {G : Type} [NormedAddCommGroup G] {U : Set Cartesian} {g : Cartesian → G},
      MemLp g 2 (volume.restrict U) → l2Norm U g ≤ Real.sqrt (∫ x in U, ‖g x‖ ^ 2) := by
    intro G _ U g hg
    have hNorm : ‖hg.toLp g‖ = l2Norm U g := by
      rw [l2Norm, Lp.norm_def, ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) hg.eLpNorm_ne_top]
      exact eLpNorm_congr_ae hg.coeFn_toLp
    rw [← hNorm, ← AppC.Lemma02LpPressure.sq_norm_toLp_eq_integral hg, Real.sqrt_sq (norm_nonneg _)]
  have hL2_mono : ∀ {G : Type} [NormedAddCommGroup G] {Q₁ Q₂ : Set Cartesian} {g : Cartesian → G},
      Q₁ ⊆ Q₂ → MemLp g 2 (volume.restrict Q₂) → l2Norm Q₁ g ≤ l2Norm Q₂ g :=
    fun hSub hg => ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure _ (Measure.restrict_mono hSub le_rfl))
  constructor
  · calc
      l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField L (b.u t))
          ≤ l2Norm S_phys (liftField L (b.u t)) := hL2_mono hBallSub hMemU
      _ ≤ Real.sqrt (∫ x in S_phys, ‖liftField L (b.u t) x‖ ^ 2) := hL2_le_sqrt hMemU
      _ = (R * Real.sqrt R) * Real.sqrt (∫ y in unitSlab hb 1, ‖u_win y‖ ^ 2) := by
            rw [hU_int_eq, Real.sqrt_mul (pow_nonneg hR_pos.le 3),
              show R ^ 3 = R ^ 2 * R by ring, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR_pos.le]
      _ ≤ (b.Hout * Real.sqrt b.Hout) * C_u :=
            mul_le_mul (mul_le_mul hR_le (Real.sqrt_le_sqrt hR_le) (Real.sqrt_nonneg _) hHoutPos.le)
              hUw_l2 (Real.sqrt_nonneg _) (by positivity)
  · calc
      l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField L (b.π t))
          ≤ l2Norm S_phys (liftField L (b.π t)) := hL2_mono hBallSub hMemP
      _ ≤ Real.sqrt (∫ x in S_phys, ‖liftField L (b.π t) x‖ ^ 2) := hL2_le_sqrt hMemP
      _ = Real.sqrt R * Real.sqrt (∫ y in unitSlab hb 1, p_win y ^ 2) := by
            rw [hP_int_eq, Real.sqrt_mul hR_pos.le]
      _ ≤ Real.sqrt b.Hout * C_p :=
            mul_le_mul (Real.sqrt_le_sqrt hR_le) hPw_l2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-! ## Section 3: Global graph velocity package on compact positive profile sets -/

private lemma shiftProfileFun_zero {L α : ℝ} (hL : 0 < L)
    (v ψ : LittleHolder L 3 α)
    (hz : ∀ z : ℝ, 0 < 1 + (0 : ℝ) * deriv (liftCircle L ψ.val) z) :
    shiftProfileFun hL ((0 : ℝ), v, ψ) hz = fun z => v z := by
  have hInvId : ∀ ζ : ℝ, shiftAxInv hL ((0 : ℝ), v, ψ) hz ζ = ζ := fun ζ => by
    have hAx : shiftAx L ((0 : ℝ), v, ψ) ζ = ζ := by
      unfold shiftAx
      simp
    conv_lhs => rw [← hAx]
    exact shiftAxInv_shiftAx hL ((0 : ℝ), v, ψ) hz ζ
  funext z
  induction z using Quotient.inductionOn with
  | _ ζ =>
    change liftCircle L (shiftProfileFun hL ((0 : ℝ), v, ψ) hz) ζ = liftCircle L v.val ζ
    rw [liftCircle_shiftProfileFun, hInvId ζ]

/-- Global Stokes graph-velocity operator `G : LittleHolder L 3 (1/2) → LittleHolder L 2 (1/2)`
together with real-analyticity at every positive profile and translation equivariance. -/
theorem global_graph_velocity_package {L : ℝ} [Fact (0 < L)]
    (hS07 : S07.Lemma02Statement.statement) (hL03 : S07.Lemma03Statement.statement) :
    ∃ G : LittleHolder L 3 (1 / 2) → LittleHolder L 2 (1 / 2),
      S07.Lemma03Statement.RepresentsStokesGraphVelocity 1 1 (1 / 2) G ∧
      (∀ v : LittleHolder L 3 (1 / 2), (∀ z : AddCircle L, 0 < v z) → AnalyticAt ℝ G v) ∧
      (∀ (v : LittleHolder L 3 (1 / 2)) (u : Velocity L) (π : Pressure L),
        (∀ z : AddCircle L, 0 < v z) →
        ClassicalStokes 1 1 (fun z => v z) u π →
        ∀ s z : ℝ,
          liftCircle L (G (S07.Prop01AxialTranslation.translateLittleHolder s v)).val z =
            kinematicVelocity (fun x => v x) u (z + s)) := by
  have hL : 0 < L := Fact.out
  obtain ⟨G, hRep, _⟩ := hL03 L 1 1 one_pos one_pos (1 / 2) (by norm_num) (by norm_num)
  refine ⟨G, hRep, ?_, ?_⟩
  · intro v₀ hv₀
    obtain ⟨U, G_fam, hU, hp₀, hG_an, hG_prop⟩ :=
      exists_analytic_shift_stokes_family hL (by norm_num) (by norm_num) v₀ 0 hv₀ hS07
    let ι : LittleHolder L 3 (1 / 2) → Theorem01ExteriorOperator.Param L (1 / 2) :=
      fun v => ((0 : ℝ), v, 0)
    have hι_cont : Continuous ι :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hι_an : AnalyticAt ℝ ι v₀ :=
      analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
    have hEq_ev : (fun v => G_fam (ι v)) =ᶠ[𝓝 v₀] G := by
      filter_upwards [(hU.preimage hι_cont).mem_nhds hp₀] with v hv
      obtain ⟨hp, u₁, π₁, _, _, hCl₁, hVel₁⟩ := hG_prop (ι v) hv
      have hProf : shiftProfileFun hL (ι v) hp.2 = fun z => v z :=
        shiftProfileFun_zero hL v 0 hp.2
      have hCl₁' : ClassicalStokes 1 1 (fun z => v z) u₁ π₁ := by
        simpa only [hProf] using hCl₁
      obtain ⟨u₂, π₂, hCl₂, hVel₂⟩ := hRep v hp.1
      apply Subtype.ext
      apply Subtype.ext
      ext x
      induction x using Quotient.inductionOn with
      | _ z =>
        have hEqZ : liftCircle L (G_fam (ι v)).val z = liftCircle L (G v).val z := by
          rw [hVel₁ z, hVel₂ z, hProf]
          have hAx : shiftAx L (ι v) z = z := by dsimp only [ι]; unfold shiftAx; simp
          rw [hAx]
          exact S07.Prop01LocalAnalytic.classicalStokes_kinematicVelocity_eq one_pos v hp.1 hCl₁' hCl₂ z
        exact hEqZ
    exact (hG_an.comp_of_eq hι_an rfl).congr hEq_ev
  · intro v u π hv hs s z
    exact S07.Prop01LocalAnalytic.liftCircle_graphVelocity_axialTranslate one_pos hRep hv hs s z

/-- Uniform Lipschitz `DF`, linear maximal-regularity absorption `C₀`, and uniform bounded
Stokes realizations `(u, π)` on any compact set `K ⊂ LittleHolder L 3 (1/2)` of positive profiles. -/
theorem compact_profile_package {L : ℝ} [Fact (0 < L)]
    (hS07 : S07.Lemma02Statement.statement) (hL03 : S07.Lemma03Statement.statement)
    {G : LittleHolder L 3 (1 / 2) → LittleHolder L 2 (1 / 2)}
    (hRep : S07.Lemma03Statement.RepresentsStokesGraphVelocity 1 1 (1 / 2) G)
    (hAn : ∀ v : LittleHolder L 3 (1 / 2), (∀ z : AddCircle L, 0 < v z) → AnalyticAt ℝ G v)
    {K : Set (LittleHolder L 3 (1 / 2))} (hK : IsCompact K)
    {c_min : ℝ} (hc_min : 0 < c_min)
    (hK_pos : ∀ v ∈ K, ∀ z : AddCircle L, c_min ≤ v z) :
    (∃ K_lip : NNReal, LipschitzOnWith K_lip (fderiv ℝ G) K) ∧
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ v ∈ K, ∀ {t d : ℝ}, 0 < d → d < 1 →
        ∀ {Z : ℝ → LittleHolder L 3 (1 / 2)} {R : ℝ → LittleHolder L 2 (1 / 2)}
          (hZ : ContinuousOn Z (Icc (t - d) t)) (hR : ContinuousOn R (Icc (t - d) t)),
          Z (t - d) = 0 →
          (∀ s ∈ Icc (t - d) t,
            HasDerivWithinAt
              (fun r => S07.Prop01AxialDerivative.lowerAxialOrder (Fact.out : 0 < L)
                (by norm_num) (by norm_num) (Z r))
              (fderiv ℝ G v (Z s) + R s) (Icc (t - d) t) s) →
          ‖AppG.ExteriorAbsorption.restrictTimePath hZ‖ ≤
            C₀ * ‖AppG.ExteriorAbsorption.restrictTimePath hR‖) ∧
      (∃ B_u B_p : ℝ, 0 ≤ B_u ∧ 0 ≤ B_p ∧ ∀ v ∈ K,
        ∃ (u : Velocity L) (π : Pressure L),
          ClassicalStokes 1 1 (fun z => v z) u π ∧
          (∀ y ∈ liftedClosedTube (fun z => v z),
            ‖liftField L u y‖ ≤ B_u ∧ |liftField L π y| ≤ B_p) ∧
          ∀ z : ℝ, liftCircle L (G v).val z = kinematicVelocity (fun z => v z) u z) := by
  have hL : 0 < L := Fact.out
  have hAnK : ∀ v ∈ K, AnalyticAt ℝ G v := fun v hv => hAn v fun z => hc_min.trans_le (hK_pos v hv z)
  refine ⟨AppG.ExteriorDriftCoefficients.exists_lipschitzOnWith_fderiv_of_analyticAt hK hAnK, ?_, ?_⟩
  · -- Part (b): finite subcover for uniform linear evolution absorption constant C₀
    have hLoc : ∀ g₀ : LittleHolder L 3 (1 / 2), ∃ (r Cg : ℝ),
        0 < r ∧ 0 < Cg ∧ (g₀ ∈ K →
        ∀ v ∈ Metric.ball g₀ r, ∀ {t d : ℝ}, 0 < d → d < 1 →
          ∀ {Z : ℝ → LittleHolder L 3 (1 / 2)} {R : ℝ → LittleHolder L 2 (1 / 2)}
            (hZ : ContinuousOn Z (Icc (t - d) t)) (hR : ContinuousOn R (Icc (t - d) t)),
            Z (t - d) = 0 →
            (∀ s ∈ Icc (t - d) t,
              HasDerivWithinAt
                (fun r => S07.Prop01AxialDerivative.lowerAxialOrder hL
                  (by norm_num) (by norm_num) (Z r))
                (fderiv ℝ G v (Z s) + R s) (Icc (t - d) t) s) →
            ‖AppG.ExteriorAbsorption.restrictTimePath hZ‖ ≤
              (2 * Cg) * ‖AppG.ExteriorAbsorption.restrictTimePath hR‖) := by
      intro g₀
      by_cases hg₀ : g₀ ∈ K
      · have hg₀_pos : ∀ z : AddCircle L, 0 < g₀ z := fun z => hc_min.trans_le (hK_pos g₀ hg₀ z)
        obtain ⟨_, _, hL03_lin⟩ :=
          hL03 L 1 1 one_pos one_pos (1 / 2) (by norm_num) (by norm_num)
        obtain ⟨Cg, hCg_pos, hCg_spec⟩ :=
          hL03_lin G hRep g₀ hg₀_pos 1 one_pos 0 1 one_pos
        have hAeq : (1 : ℝ) • fderiv ℝ G g₀ + (0 : ℝ) •
            S07.Prop01AxialDerivative.axialDerivative (L := L) (k := 2) (α := 1 / 2) =
            fderiv ℝ G g₀ := by
          simp
        have hFd_cont : ContinuousAt (fderiv ℝ G) g₀ :=
          ((hAn g₀ hg₀_pos).contDiffAt (n := 2)).continuousAt_fderiv (by decide)
        obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hFd_cont ((2 * Cg)⁻¹)
          (inv_pos.2 (by positivity))
        refine ⟨r, Cg, hr_pos, hCg_pos, fun _ v hv {t d} hd hd_lt {Z R} hZ hR hZ0 hZ_deriv => ?_⟩
        have hvDiff : ‖fderiv ℝ G v - fderiv ℝ G g₀‖ ≤ (2 * Cg)⁻¹ := by
          rw [← dist_eq_norm]
          exact (hr_ball hv).le
        let mapT : Icc (0 : ℝ) d → Icc (t - d) t := fun τ =>
          ⟨t - d + τ.1, ⟨by linarith only [τ.2.1], by linarith only [τ.2.2]⟩⟩
        have hMapCont : Continuous (fun τ : Icc (0 : ℝ) d => (mapT τ).1) :=
          continuous_const.add continuous_subtype_val
        let Z_s : C(Icc (0 : ℝ) d, LittleHolder L 3 (1 / 2)) :=
          ⟨fun τ => Z (mapT τ).1, hZ.comp_continuous hMapCont fun τ => (mapT τ).2⟩
        let R_s : C(Icc (0 : ℝ) d, LittleHolder L 2 (1 / 2)) :=
          ⟨fun τ => (fderiv ℝ G v - fderiv ℝ G g₀) (Z_s τ) + R (mapT τ).1,
            ((fderiv ℝ G v - fderiv ℝ G g₀).continuous.comp Z_s.continuous).add
              (hR.comp_continuous hMapCont fun τ => (mapT τ).2)⟩
        have hLin : S07.Lemma03Statement.IsLinearEvolution hd.le (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)
            ((1 : ℝ) • fderiv ℝ G g₀ + (0 : ℝ) •
              S07.Prop01AxialDerivative.axialDerivative (L := L) (k := 2) (α := 1 / 2))
            0 R_s Z_s := by
          refine ⟨?_, fun τ => ?_⟩
          · change Z (t - d + 0) = 0
            rw [add_zero]
            exact hZ0
          · rw [hAeq]
            have hMapDeriv : HasDerivWithinAt (fun r => t - d + r) 1 (Icc (0 : ℝ) d) τ.1 :=
              ((hasDerivAt_id τ.1).const_add (t - d)).hasDerivWithinAt
            have hMapTo : MapsTo (fun r => t - d + r) (Icc (0 : ℝ) d) (Icc (t - d) t) :=
              fun r hr => ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
            have hComp := (hZ_deriv (t - d + τ.1) (mapT τ).2).scomp τ.1 hMapDeriv hMapTo
            rw [one_smul] at hComp
            have hCon : EqOn
                (fun r => S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num)
                  (Set.IccExtend hd.le Z_s r))
                (fun r => S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num)
                  (Z (t - d + r))) (Icc (0 : ℝ) d) := fun r hr => by
              dsimp only [Set.IccExtend, Function.comp_def]
              rw [Set.projIcc_of_mem hd.le hr]
              rfl
            have hDerivEq : fderiv ℝ G v (Z (t - d + τ.1)) + R (t - d + τ.1) =
                fderiv ℝ G g₀ (Z_s τ) + R_s τ := by
              change fderiv ℝ G v (Z_s τ) + R (mapT τ).1 =
                fderiv ℝ G g₀ (Z_s τ) + ((fderiv ℝ G v - fderiv ℝ G g₀) (Z_s τ) + R (mapT τ).1)
              simp only [sub_apply]
              abel
            exact (hComp.congr_deriv hDerivEq).congr hCon (hCon τ.2)
        obtain ⟨v_sol, _, hUniq, hBound⟩ := hCg_spec hd.le hd_lt.le 0 R_s
        have hZ_eq : Z_s = v_sol := hUniq Z_s hLin
        have hNormZs_le : ‖Z_s‖ ≤ Cg * ‖R_s‖ := by
          have h1 : ‖v_sol‖ ≤ ‖v_sol‖ + ‖((1 : ℝ) • fderiv ℝ G g₀ + (0 : ℝ) •
              S07.Prop01AxialDerivative.axialDerivative (L := L) (k := 2) (α := 1 / 2)).compLeftContinuous
              ℝ (Icc (0 : ℝ) d) v_sol + R_s‖ := le_add_of_nonneg_right (norm_nonneg _)
          have h2 := h1.trans hBound
          rw [← hZ_eq, norm_zero, zero_add] at h2
          exact h2
        have hNormZs_eq : ‖Z_s‖ = ‖AppG.ExteriorAbsorption.restrictTimePath hZ‖ := by
          apply le_antisymm
          · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun τ => ?_
            exact (AppG.ExteriorAbsorption.restrictTimePath hZ).norm_coe_le_norm (mapT τ)
          · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => ?_
            let τ₀ : Icc (0 : ℝ) d :=
              ⟨s.1 - (t - d), ⟨sub_nonneg.mpr s.2.1, by linarith only [s.2.2]⟩⟩
            have hEq : AppG.ExteriorAbsorption.restrictTimePath hZ s = Z_s τ₀ := by
              change Z s.1 = Z (t - d + (s.1 - (t - d)))
              ring_nf
            rw [hEq]
            exact Z_s.norm_coe_le_norm τ₀
        have hNormRs_le : ‖R_s‖ ≤ (2 * Cg)⁻¹ * ‖Z_s‖ +
            ‖AppG.ExteriorAbsorption.restrictTimePath hR‖ := by
          refine (ContinuousMap.norm_le _ (by positivity)).mpr fun τ => ?_
          calc
            ‖R_s τ‖ ≤ ‖(fderiv ℝ G v - fderiv ℝ G g₀) (Z_s τ)‖ + ‖R (mapT τ).1‖ := norm_add_le _ _
            _ ≤ ‖fderiv ℝ G v - fderiv ℝ G g₀‖ * ‖Z_s τ‖ +
                  ‖AppG.ExteriorAbsorption.restrictTimePath hR‖ :=
                add_le_add ((fderiv ℝ G v - fderiv ℝ G g₀).le_opNorm _)
                  ((AppG.ExteriorAbsorption.restrictTimePath hR).norm_coe_le_norm (mapT τ))
            _ ≤ (2 * Cg)⁻¹ * ‖Z_s‖ + ‖AppG.ExteriorAbsorption.restrictTimePath hR‖ :=
                add_le_add (mul_le_mul hvDiff (Z_s.norm_coe_le_norm τ) (norm_nonneg _) (by positivity))
                  le_rfl
        have hMul : Cg * (2 * Cg)⁻¹ = 1 / 2 := by
          field_simp [hCg_pos.ne']
        have h3 : ‖Z_s‖ ≤ (1 / 2 : ℝ) * ‖Z_s‖ +
            Cg * ‖AppG.ExteriorAbsorption.restrictTimePath hR‖ := by
          calc
            ‖Z_s‖ ≤ Cg * ((2 * Cg)⁻¹ * ‖Z_s‖ + ‖AppG.ExteriorAbsorption.restrictTimePath hR‖) :=
              hNormZs_le.trans (mul_le_mul_of_nonneg_left hNormRs_le hCg_pos.le)
            _ = (1 / 2 : ℝ) * ‖Z_s‖ + Cg * ‖AppG.ExteriorAbsorption.restrictTimePath hR‖ := by
              rw [mul_add, ← mul_assoc, hMul]
        rw [← hNormZs_eq]
        linarith only [h3]
      · exact ⟨1, 1, one_pos, one_pos, fun h => (hg₀ h).elim⟩
    choose r Cg hr_pos hCg_pos hSpec using hLoc
    obtain ⟨s, hsK, hsFin, hsSub⟩ := hK.elim_finite_subcover_image
      (fun g (_ : g ∈ K) => Metric.isOpen_ball (x := g) (ε := r g))
      (fun g hg => Set.mem_iUnion₂.2 ⟨g, hg, Metric.mem_ball_self (hr_pos g)⟩)
    let fs := hsFin.toFinset
    let C₀ : ℝ := (insert (0 : ℝ) (fs.image (fun g => 2 * Cg g))).max' (Finset.insert_nonempty _ _)
    have hC₀_ge : ∀ g ∈ s, 2 * Cg g ≤ C₀ := fun g hg =>
      Finset.le_max' (insert (0 : ℝ) (fs.image (fun g => 2 * Cg g))) (2 * Cg g)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hsFin.mem_toFinset.mpr hg)))
    have hC₀_nn : 0 ≤ C₀ :=
      Finset.le_max' (insert (0 : ℝ) (fs.image (fun g => 2 * Cg g))) 0 (Finset.mem_insert_self _ _)
    refine ⟨C₀, hC₀_nn, fun v hv {t d} hd hd_lt {Z R} hZ hR hZ0 hZ_deriv => ?_⟩
    have hvCov := hsSub hv
    rw [Set.mem_iUnion₂] at hvCov
    obtain ⟨g₀, hg₀_mem, hv_ball⟩ := hvCov
    have hLe := hSpec g₀ (hsK hg₀_mem) v hv_ball hd hd_lt hZ hR hZ0 hZ_deriv
    exact hLe.trans (mul_le_mul_of_nonneg_right (hC₀_ge g₀ hg₀_mem) (norm_nonneg _))
  · -- Part (c): uniform bounded Stokes realizations (u, π) on compact K
    have hLocB : ∀ v₀ : LittleHolder L 3 (1 / 2), ∃ (r Bu Bp : ℝ),
        0 < r ∧ 0 ≤ Bu ∧ 0 ≤ Bp ∧ (v₀ ∈ K →
        ∀ v ∈ Metric.ball v₀ r,
          ∃ (u : Velocity L) (π : Pressure L),
            ClassicalStokes 1 1 (fun z => v z) u π ∧
            (∀ y ∈ liftedClosedTube (fun z => v z), ‖liftField L u y‖ ≤ Bu ∧ |liftField L π y| ≤ Bp) ∧
            ∀ z : ℝ, liftCircle L (G v).val z = kinematicVelocity (fun z => v z) u z) := by
      intro v₀
      by_cases hv₀ : v₀ ∈ K
      · have hv₀_pos : ∀ z : AddCircle L, 0 < v₀ z := fun z => hc_min.trans_le (hK_pos v₀ hv₀ z)
        obtain ⟨U, _G_fam, Bu, Bp, hU, hp₀, _hG_an, hBu0, hBp0, hProp⟩ :=
          exists_bounded_analytic_shift_stokes_family hL (by norm_num) (by norm_num) v₀ 0 hv₀_pos hS07
        let ι : LittleHolder L 3 (1 / 2) → Theorem01ExteriorOperator.Param L (1 / 2) :=
          fun v => ((0 : ℝ), v, 0)
        have hι_cont : Continuous ι :=
          continuous_const.prodMk (continuous_id.prodMk continuous_const)
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hU.preimage hι_cont) v₀ hp₀
        refine ⟨r, Bu, Bp, hr_pos, hBu0, hBp0, fun _ v hv => ?_⟩
        obtain ⟨hp, u, π, _, _, hCl, hPtBd, _⟩ := hProp (ι v) (hr_sub hv)
        have hProf : shiftProfileFun hL (ι v) hp.2 = fun z => v z :=
          shiftProfileFun_zero hL v 0 hp.2
        have hCl' : ClassicalStokes 1 1 (fun z => v z) u π := by simpa only [hProf] using hCl
        have hPtBd' : ∀ y ∈ liftedClosedTube (fun z => v z), ‖liftField L u y‖ ≤ Bu ∧ |liftField L π y| ≤ Bp := by
          simpa only [hProf] using hPtBd
        obtain ⟨u₂, π₂, hCl₂, hVel₂⟩ := hRep v hp.1
        refine ⟨u, π, hCl', hPtBd', fun z => ?_⟩
        rw [hVel₂ z]
        exact S07.Prop01LocalAnalytic.classicalStokes_kinematicVelocity_eq one_pos v hp.1 hCl₂ hCl' z
      · exact ⟨1, 0, 0, one_pos, le_rfl, le_rfl, fun h => (hv₀ h).elim⟩
    choose rB Bu Bp hrB_pos hBu0 hBp0 hSpecB using hLocB
    obtain ⟨sB, hsBK, hsBFin, hsBSub⟩ := hK.elim_finite_subcover_image
      (fun g (_ : g ∈ K) => Metric.isOpen_ball (x := g) (ε := rB g))
      (fun g hg => Set.mem_iUnion₂.2 ⟨g, hg, Metric.mem_ball_self (hrB_pos g)⟩)
    let fsB := hsBFin.toFinset
    let B_u : ℝ := (insert (0 : ℝ) (fsB.image Bu)).max' (Finset.insert_nonempty _ _)
    let B_p : ℝ := (insert (0 : ℝ) (fsB.image Bp)).max' (Finset.insert_nonempty _ _)
    have hBu_ge : ∀ g ∈ sB, Bu g ≤ B_u := fun g hg =>
      Finset.le_max' (insert (0 : ℝ) (fsB.image Bu)) (Bu g)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hsBFin.mem_toFinset.mpr hg)))
    have hBp_ge : ∀ g ∈ sB, Bp g ≤ B_p := fun g hg =>
      Finset.le_max' (insert (0 : ℝ) (fsB.image Bp)) (Bp g)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hsBFin.mem_toFinset.mpr hg)))
    refine ⟨B_u, B_p,
      Finset.le_max' (insert (0 : ℝ) (fsB.image Bu)) 0 (Finset.mem_insert_self _ _),
      Finset.le_max' (insert (0 : ℝ) (fsB.image Bp)) 0 (Finset.mem_insert_self _ _),
      fun v hv => ?_⟩
    have hvCov := hsBSub hv
    rw [Set.mem_iUnion₂] at hvCov
    obtain ⟨g₀, hg₀_mem, hv_ball⟩ := hvCov
    obtain ⟨u, π, hCl, hBd, hVel⟩ := hSpecB g₀ (hsBK hg₀_mem) v hv_ball
    exact ⟨u, π, hCl, fun y hy => ⟨(hBd y hy).1.trans (hBu_ge g₀ hg₀_mem),
      (hBd y hy).2.trans (hBp_ge g₀ hg₀_mem)⟩, hVel⟩

/-- Uniform local shift-analytic derivative bound `A_shift` through order `j_max` on any
compact positive profile set `K` and fixed smooth periodic cutoff `ψ_lh`. -/
theorem compact_shift_analytic_package {L : ℝ} [Fact (0 < L)]
    (hS07 : S07.Lemma02Statement.statement)
    {G : LittleHolder L 3 (1 / 2) → LittleHolder L 2 (1 / 2)}
    (hRep : S07.Lemma03Statement.RepresentsStokesGraphVelocity 1 1 (1 / 2) G)
    {K : Set (LittleHolder L 3 (1 / 2))} (hK : IsCompact K)
    {c_min : ℝ} (hc_min : 0 < c_min)
    (hK_pos : ∀ v ∈ K, ∀ z : AddCircle L, c_min ≤ v z)
    (ψ_lh : LittleHolder L 3 (1 / 2)) (j_max : ℕ) :
    ∃ A_shift : ℝ, 0 ≤ A_shift ∧ ∀ v ∈ K,
      ∃ (F : ℝ × LittleHolder L 3 (1 / 2) → LittleHolder L 2 (1 / 2)),
        AnalyticAt ℝ F ((0 : ℝ), v) ∧
        (∀ᶠ y in 𝓝 v, F (0, y) = G y) ∧
        (∀ᶠ p in 𝓝 ((0 : ℝ), v),
          ∃ (hp : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L ψ_lh.val) z)
            (u : Velocity L) (π : Pressure L),
            ClassicalStokes 1 1 (shiftProfileFun (Fact.out : 0 < L) (p.1, p.2, ψ_lh) hp) u π ∧
            ∀ z : ℝ, liftCircle L (F p).val z =
              kinematicVelocity (shiftProfileFun (Fact.out : 0 < L) (p.1, p.2, ψ_lh) hp) u
                (z + p.1 * liftCircle L ψ_lh.val z)) ∧
        ∀ k : ℕ, k ≤ j_max → ‖iteratedFDeriv ℝ k F ((0 : ℝ), v)‖ ≤ A_shift := by
  have hL : 0 < L := Fact.out
  have hLocS : ∀ v₀ : LittleHolder L 3 (1 / 2), ∃ (r A_loc : ℝ),
      0 < r ∧ 0 ≤ A_loc ∧ (v₀ ∈ K →
      ∀ v ∈ K ∩ Metric.ball v₀ r,
        ∃ (F : ℝ × LittleHolder L 3 (1 / 2) → LittleHolder L 2 (1 / 2)),
          AnalyticAt ℝ F ((0 : ℝ), v) ∧
          (∀ᶠ y in 𝓝 v, F (0, y) = G y) ∧
          (∀ᶠ p in 𝓝 ((0 : ℝ), v),
            ∃ (hp : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L ψ_lh.val) z)
              (u : Velocity L) (π : Pressure L),
              ClassicalStokes 1 1 (shiftProfileFun hL (p.1, p.2, ψ_lh) hp) u π ∧
              ∀ z : ℝ, liftCircle L (F p).val z =
                kinematicVelocity (shiftProfileFun hL (p.1, p.2, ψ_lh) hp) u
                  (z + p.1 * liftCircle L ψ_lh.val z)) ∧
          ∀ k : ℕ, k ≤ j_max → ‖iteratedFDeriv ℝ k F ((0 : ℝ), v)‖ ≤ A_loc) := by
    intro v₀
    by_cases hv₀ : v₀ ∈ K
    · have hv₀_pos : ∀ z : AddCircle L, 0 < v₀ z := fun z => hc_min.trans_le (hK_pos v₀ hv₀ z)
      obtain ⟨U, G_fam, hU, hp₀, hG_an, hG_prop⟩ :=
        exists_analytic_shift_stokes_family hL (by norm_num) (by norm_num) v₀ ψ_lh hv₀_pos hS07
      let emb : ℝ × LittleHolder L 3 (1 / 2) → Theorem01ExteriorOperator.Param L (1 / 2) :=
        fun q => (q.1, q.2, ψ_lh)
      have hEmb_cont : Continuous emb :=
        continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
      have hEmb_an : ∀ q : ℝ × LittleHolder L 3 (1 / 2), AnalyticAt ℝ emb q := fun q =>
        analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
      let F : ℝ × LittleHolder L 3 (1 / 2) → LittleHolder L 2 (1 / 2) := fun q => G_fam (emb q)
      have hF_an₀ : AnalyticAt ℝ F ((0 : ℝ), v₀) := hG_an.comp_of_eq (hEmb_an _) rfl
      have hF_ev : ∀ᶠ q in 𝓝 ((0 : ℝ), v₀),
          AnalyticAt ℝ F q ∧ emb q ∈ U :=
        (hF_an₀.eventually_analyticAt).and ((hU.preimage hEmb_cont).mem_nhds hp₀)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hF_ev
      let r : ℝ := δ / 2
      have hr_pos : 0 < r := half_pos hδ_pos
      let K_sub : Set (LittleHolder L 3 (1 / 2)) := K ∩ Metric.closedBall v₀ r
      have hK_sub : IsCompact K_sub :=
        hK.inter_right (isClosed_le (continuous_id.dist continuous_const) continuous_const)
      have hContIter : ∀ k : ℕ, k ≤ j_max →
          ContinuousOn (fun v : LittleHolder L 3 (1 / 2) => iteratedFDeriv ℝ k F ((0 : ℝ), v))
            K_sub := by
        intro k _ v hvK
        have hMemBall : ((0 : ℝ), v) ∈ Metric.ball ((0 : ℝ), v₀) δ := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          refine ⟨by simpa using hδ_pos, ?_⟩
          exact lt_of_le_of_lt (Metric.mem_closedBall.mp hvK.2) (half_lt_self hδ_pos)
        have hAn_v : AnalyticAt ℝ F ((0 : ℝ), v) := (hδ_ball _ hMemBall).1
        have hCd : ContDiffAt ℝ (↑(⊤ : ℕ∞)) F ((0 : ℝ), v) := hAn_v.contDiffAt
        have hContAt : ContinuousAt (fun w : LittleHolder L 3 (1 / 2) =>
            iteratedFDeriv ℝ k F ((0 : ℝ), w)) v :=
          (hCd.continuousAt_iteratedFDeriv (by simp)).comp
            (continuous_const.prodMk continuous_id).continuousAt
        exact hContAt.continuousWithinAt
      obtain ⟨A_raw, hA_raw⟩ := AppG.ExteriorShift.exists_uniform_shift_derivative_bound hK_sub
        j_max (fun _ => F) id hContIter
      let A_loc : ℝ := max A_raw 0
      refine ⟨r, A_loc, hr_pos, le_max_right _ _, fun _ v hv => ?_⟩
      have hMemBall : ((0 : ℝ), v) ∈ Metric.ball ((0 : ℝ), v₀) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa using hδ_pos, lt_trans (Metric.mem_ball.mp hv.2) (half_lt_self hδ_pos)⟩
      have hv_sub : v ∈ K_sub := ⟨hv.1, Metric.ball_subset_closedBall hv.2⟩
      have hU_nb : (0, v) ∈ (emb ⁻¹' U) := (hδ_ball _ hMemBall).2
      have hU_open : IsOpen (emb ⁻¹' U) := hU.preimage hEmb_cont
      refine ⟨F, (hδ_ball _ hMemBall).1, ?_, ?_, fun k hk => (hA_raw v hv_sub k hk).trans (le_max_left _ _)⟩
      · have hZero_cont : Continuous (fun y : LittleHolder L 3 (1 / 2) => ((0 : ℝ), y)) :=
          continuous_const.prodMk continuous_id
        filter_upwards [(hU_open.preimage hZero_cont).mem_nhds hU_nb] with y hy
        obtain ⟨hp, u₁, π₁, _, _, hCl₁, hVel₁⟩ := hG_prop (emb (0, y)) hy
        have hProf : shiftProfileFun hL (emb (0, y)) hp.2 = fun z => y z :=
          shiftProfileFun_zero hL y ψ_lh hp.2
        have hCl₁' : ClassicalStokes 1 1 (fun z => y z) u₁ π₁ := by simpa only [hProf] using hCl₁
        obtain ⟨u₂, π₂, hCl₂, hVel₂⟩ := hRep y hp.1
        apply Subtype.ext
        apply Subtype.ext
        ext x
        induction x using Quotient.inductionOn with
        | _ z =>
          change liftCircle L (G_fam (emb (0, y))).val z = liftCircle L (G y).val z
          rw [hVel₁ z, hVel₂ z, hProf]
          have hAx : shiftAx L (emb (0, y)) z = z := by dsimp only [emb]; unfold shiftAx; simp
          rw [hAx]
          exact S07.Prop01LocalAnalytic.classicalStokes_kinematicVelocity_eq one_pos y hp.1 hCl₁' hCl₂ z
      · filter_upwards [hU_open.mem_nhds hU_nb] with p hpU
        obtain ⟨hp, u, π, _, _, hCl, hVel⟩ := hG_prop (emb p) hpU
        exact ⟨hp.2, u, π, hCl, fun z => hVel z⟩
    · exact ⟨1, 0, one_pos, le_rfl, fun h => (hv₀ h).elim⟩
  choose rS A_loc hrS_pos hAloc0 hSpecS using hLocS
  obtain ⟨sS, hsSK, hsSFin, hsSSub⟩ := hK.elim_finite_subcover_image
    (fun g (_ : g ∈ K) => Metric.isOpen_ball (x := g) (ε := rS g))
    (fun g hg => Set.mem_iUnion₂.2 ⟨g, hg, Metric.mem_ball_self (hrS_pos g)⟩)
  let fsS := hsSFin.toFinset
  let A_shift : ℝ := (insert (0 : ℝ) (fsS.image A_loc)).max' (Finset.insert_nonempty _ _)
  have hA_ge : ∀ g ∈ sS, A_loc g ≤ A_shift := fun g hg =>
    Finset.le_max' (insert (0 : ℝ) (fsS.image A_loc)) (A_loc g)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hsSFin.mem_toFinset.mpr hg)))
  refine ⟨A_shift,
    Finset.le_max' (insert (0 : ℝ) (fsS.image A_loc)) 0 (Finset.mem_insert_self _ _),
    fun v hv => ?_⟩
  have hvCov := hsSSub hv
  rw [Set.mem_iUnion₂] at hvCov
  obtain ⟨g₀, hg₀_mem, hv_ball⟩ := hvCov
  obtain ⟨F, hFan, hF0, hFp, hFbd⟩ := hSpecS g₀ (hsSK hg₀_mem) v ⟨hv, hv_ball⟩
  exact ⟨F, hFan, hF0, hFp, fun k hk => (hFbd k hk).trans (hA_ge g₀ hg₀_mem)⟩

/-! ## Section 4: Smooth periodic cutoff, local Stokes elliptic bounds, and meridian jets -/

private lemma periodic_cutoff_of_interval {L a₀ b₀ a_in b_in : ℝ}
    (hL : 0 < L) (ha : a₀ < a_in) (hab_in : a_in < b_in) (hb : b_in < b₀)
    (hLen : b₀ - a₀ < L / 2) :
    ∃ (δ : ℝ) (χ : ℝ → ℝ),
      0 < δ ∧ a₀ + δ < a_in - 2 * δ ∧ b_in + 2 * δ < b₀ - δ ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧ Function.Periodic χ L ∧
      (∀ z : ℝ, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ Icc (a_in - δ) (b_in + δ), χ z = 1) ∧
      (∀ z ∈ Icc a₀ (a₀ + L), z ∉ Ioo (a_in - 2 * δ) (b_in + 2 * δ) → χ z = 0) := by
  let d₀ : ℝ := min (a_in - a₀) (b₀ - b_in)
  have hd₀ : 0 < d₀ := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  let δ : ℝ := d₀ / 4
  have hδ : 0 < δ := by positivity
  have hd₁ : δ ≤ (a_in - a₀) / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hd₂ : δ ≤ (b₀ - b_in) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hδL : δ < L / 8 := by
    have : d₀ ≤ b₀ - a₀ := (min_le_left _ _).trans (by linarith only [hab_in, hb])
    dsimp only [δ]
    linarith only [this, hLen]
  let c : ℝ := (a_in + b_in) / 2
  let rIn : ℝ := (b_in - a_in) / 2 + δ
  let rOut : ℝ := (b_in - a_in) / 2 + 2 * δ
  have hrIn : 0 < rIn := by dsimp only [rIn]; linarith only [hab_in, hδ]
  have hrLt : rIn < rOut := by dsimp only [rIn, rOut]; linarith only [hδ]
  let bBump : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hrIn, hrLt⟩
  let χ₀ : ℝ → ℝ := fun z => bBump (z - c)
  have hχ₀_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ₀ :=
    (bBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)
  have hχ₀_one : ∀ z ∈ Icc (a_in - δ) (b_in + δ), χ₀ z = 1 := by
    intro z hz
    refine bBump.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    change -rIn ≤ z - c ∧ z - c ≤ rIn
    dsimp only [c, rIn]
    constructor <;> linarith only [hz.1, hz.2]
  have hχ₀_zero : ∀ z, z ∉ Ioo (a_in - 2 * δ) (b_in + 2 * δ) → χ₀ z = 0 := by
    intro z hz
    refine bBump.zero_of_le_dist ?_
    rw [dist_zero_right, Real.norm_eq_abs]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
    change rOut ≤ |z - c|
    dsimp only [c, rOut]
    rcases hz with h1 | h2
    · exact le_trans (by linarith only [h1]) (neg_le_abs _)
    · exact le_trans (by linarith only [h2]) (le_abs_self _)
  let χ : ℝ → ℝ := fun z => χ₀ (a₀ + toIcoMod hL 0 (z - a₀))
  have hχ_per : Function.Periodic χ L := fun z => by
    dsimp only [χ]
    rw [show z + L - a₀ = (z - a₀) + L by ring, toIcoMod_add_right]
  have hχ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ := by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    let r₀ : ℝ := toIcoMod hL 0 (z₀ - a₀)
    let m₀ : ℤ := toIcoDiv hL 0 (z₀ - a₀)
    have hr₀_mem : r₀ ∈ Ico 0 L := toIcoMod_mem_Ico' hL (z₀ - a₀)
    have hz₀_eq : r₀ + m₀ • L = z₀ - a₀ := toIcoMod_add_toIcoDiv_zsmul hL 0 (z₀ - a₀)
    rcases eq_or_lt_of_le hr₀_mem.1 with hr₀_zero | hr₀_pos
    · have hZeroBall : ∀ z ∈ Metric.ball z₀ δ, χ z = 0 := by
        intro z hz
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
        let r : ℝ := toIcoMod hL 0 (z - a₀)
        have hOut : a₀ + r ∉ Ioo (a_in - 2 * δ) (b_in + 2 * δ) := by
          have hz_sub : z - a₀ - m₀ • L = z - z₀ := by
            dsimp only [r₀] at hr₀_zero hz₀_eq
            linarith only [hz₀_eq, hr₀_zero]
          rcases le_or_gt 0 (z - z₀) with hge | hlt
          · have hIn : z - a₀ - m₀ • L ∈ Ico 0 (0 + L) := by
              rw [zero_add, hz_sub]
              exact ⟨hge, by linarith only [hz.2, hδL, hL]⟩
            have hr_eq : r = z - z₀ := by
              have hMod := (toIcoMod_eq_self hL).mpr hIn
              have hPer := toIcoMod_sub_zsmul hL 0 (z - a₀) m₀
              dsimp only [r]
              linarith only [hMod, hPer, hz_sub]
            intro hMem
            linarith only [hMem.1, hr_eq, hz.2, hd₁, hδ]
          · have hShift : z - a₀ - (m₀ - 1) • L = z - z₀ + L := by
              rw [sub_smul, one_smul]; linarith only [hz_sub]
            have hIn : z - a₀ - (m₀ - 1) • L ∈ Ico 0 (0 + L) := by
              rw [zero_add, hShift]
              exact ⟨by linarith only [hz.1, hδL, hL], by linarith only [hlt]⟩
            have hr_eq : r = z - z₀ + L := by
              have hMod := (toIcoMod_eq_self hL).mpr hIn
              have hPer := toIcoMod_sub_zsmul hL 0 (z - a₀) (m₀ - 1)
              dsimp only [r]
              linarith only [hMod, hPer, hShift]
            intro hMem
            linarith only [hMem.2, hr_eq, hz.1, hδL, hLen, hd₂, hδ, hL]
        exact hχ₀_zero (a₀ + r) hOut
      exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) hZeroBall)
    · let η : ℝ := min r₀ (L - r₀)
      have hη : 0 < η := lt_min hr₀_pos (sub_pos.mpr hr₀_mem.2)
      have hEqBall : ∀ z ∈ Metric.ball z₀ η, χ z = χ₀ (z - m₀ • L) := by
        intro z hz
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
        have h1 : η ≤ r₀ := min_le_left _ _
        have h2 : η ≤ L - r₀ := min_le_right _ _
        have hIn : z - a₀ - m₀ • L ∈ Ico 0 (0 + L) := by
          rw [zero_add]
          exact ⟨by dsimp only [r₀] at hz₀_eq; linarith only [hz.1, h1, hz₀_eq],
            by dsimp only [r₀] at hz₀_eq; linarith only [hz.2, h2, hz₀_eq]⟩
        have hr_eq : toIcoMod hL 0 (z - a₀) = z - a₀ - m₀ • L := by
          have hMod := (toIcoMod_eq_self hL).mpr hIn
          have hPer := toIcoMod_sub_zsmul hL 0 (z - a₀) m₀
          linarith only [hMod, hPer]
        dsimp only [χ]
        rw [hr_eq, show a₀ + (z - a₀ - m₀ • L) = z - m₀ • L by ring]
      exact (hχ₀_cd.contDiffAt.comp z₀ (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
        (eventually_of_mem (Metric.ball_mem_nhds z₀ hη) hEqBall)
  have hχ_eq_id : ∀ z ∈ Ico a₀ (a₀ + L), χ z = χ₀ z := by
    intro z hz
    have hIn : z - a₀ ∈ Ico 0 (0 + L) := by
      rw [zero_add]
      exact ⟨sub_nonneg.mpr hz.1, by linarith only [hz.2]⟩
    dsimp only [χ]
    rw [(toIcoMod_eq_self hL).mpr hIn, add_sub_cancel]
  refine ⟨δ, χ, hδ, by linarith only [hd₁, hδ], by linarith only [hd₂, hδ], hχ_cd, hχ_per,
    fun z => ⟨bBump.nonneg, bBump.le_one⟩, ?_, ?_⟩
  · intro z hz
    have hzIn : z ∈ Ico a₀ (a₀ + L) :=
      ⟨by linarith only [hz.1, hd₁, hδ], by linarith only [hz.2, hd₂, hLen, hδ, hL]⟩
    rw [hχ_eq_id z hzIn]
    exact hχ₀_one z hz
  · intro z hz hOut
    rcases eq_or_lt_of_le hz.2 with rfl | hLt
    · rw [hχ_per a₀, hχ_eq_id a₀ ⟨le_rfl, by linarith only [hL]⟩]
      exact hχ₀_zero a₀ (fun h => by linarith only [h.1, hd₁, hδ])
    · rw [hχ_eq_id z ⟨hz.1, hLt⟩]
      exact hχ₀_zero z hOut

private lemma cutoff_profile_of_exterior_jets {L a₀ b₀ a_in b_in δ c_min R_max M_k : ℝ}
    {χ : ℝ → ℝ} (hL : 0 < L) (ha : a₀ < a_in) (hab_in : a_in < b_in) (hb : b_in < b₀)
    (hLen : b₀ - a₀ < L / 2)
    (hδ : 0 < δ) (hδL_left : a₀ + δ < a_in - 2 * δ) (hδL_right : b_in + 2 * δ < b₀ - δ)
    (hχ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_per : Function.Periodic χ L)
    (hχ_bd : ∀ z : ℝ, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_one : ∀ z ∈ Icc (a_in - δ) (b_in + δ), χ z = 1)
    (hχ_zero : ∀ z ∈ Icc a₀ (a₀ + L), z ∉ Ioo (a_in - 2 * δ) (b_in + 2 * δ) → χ z = 0)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ R_max) (hMk : 0 ≤ M_k)
    {k : ℕ} (hk5 : 5 ≤ k) :
    ∃ B_f ≥ 0,
      ∀ {h : AddCircle L → ℝ},
        ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L h) →
        (∀ z ∈ Icc a₀ b₀, c_min ≤ liftCircle L h z ∧ liftCircle L h z ≤ R_max) →
        (∀ i ≤ k, ∀ z ∈ Icc a₀ b₀, |iteratedDeriv i (liftCircle L h) z| ≤ M_k) →
        (∀ z ∈ Icc a₀ b₀, ∀ w ∈ Icc a₀ b₀,
          |iteratedDeriv k (liftCircle L h) z - iteratedDeriv k (liftCircle L h) w| ≤
            M_k * dist z w ^ (1 / 2 : ℝ)) →
        ∃ (f : LittleHolder L 3 (1 / 2)),
          ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f.val) ∧
          (∀ z : AddCircle L, c_min ≤ f z ∧ f z ≤ R_max) ∧
          (∀ z : ℝ, liftCircle L f.val z = liftCircle L h z * χ z + c_min * (1 - χ z)) ∧
          (∀ z ∈ Icc (a_in - δ) (b_in + δ), liftCircle L f.val z = liftCircle L h z) ∧
          (∀ j ≤ 4, ∀ z : ℝ, |circleJet L j f.val z| ≤ B_f) ∧
          ∃ (J : ClosedPatchJets Set.univ (liftCircle L f.val) k),
            HolderBudget J (1 / 2) B_f := by
  have : Fact (0 < L) := ⟨hL⟩
  have hχ_per_deriv : ∀ m : ℕ, Function.Periodic (iteratedDeriv m χ) L := fun m z => by
    have hEq : (fun w => χ (w + L)) = χ := funext hχ_per
    change iteratedDeriv m χ (z + L) = iteratedDeriv m χ z
    rw [← congrFun (iteratedDeriv_comp_add_const m χ L) z, hEq]
  have hχ_bd_all : ∃ B_χ : ℝ, 0 ≤ B_χ ∧
      ∀ m ≤ k + 1, ∀ z : ℝ, |iteratedDeriv m χ z| ≤ B_χ := by
    have hEach : ∀ m : ℕ, ∃ Bm ≥ 0, ∀ z : ℝ, |iteratedDeriv m χ z| ≤ Bm := fun m => by
      have hCont : Continuous (iteratedDeriv m χ) := hχ_cd.continuous_iteratedDeriv m (by simp)
      obtain ⟨Bm, hBm⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hCont.continuousOn (s := Icc a₀ (a₀ + L)))
      refine ⟨max Bm 0, le_max_right _ _, fun z => ?_⟩
      let r : ℝ := toIcoMod hL a₀ z
      have hr : r ∈ Icc a₀ (a₀ + L) := Ico_subset_Icc_self (toIcoMod_mem_Ico hL a₀ z)
      have hz_eq : r + toIcoDiv hL a₀ z • L = z := toIcoMod_add_toIcoDiv_zsmul hL a₀ z
      rw [← hz_eq, (hχ_per_deriv m).zsmul (toIcoDiv hL a₀ z) r]
      have h1 := hBm r hr
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    choose Bm hBm0 hBm_le using hEach
    let B_χ : ℝ := (insert (0 : ℝ) ((Finset.range (k + 2)).image Bm)).max'
      (Finset.insert_nonempty _ _)
    refine ⟨B_χ, Finset.le_max' _ 0 (Finset.mem_insert_self _ _), fun m hm z => ?_⟩
    have hmR : m ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
    exact (hBm_le m z).trans (Finset.le_max' _ (Bm m)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmR)))
  obtain ⟨B_χ, hBχ_nn, hBχ_le⟩ := hχ_bd_all
  let C_comp : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B_χ
  let B_jet : ℝ := max c_min (M_k * C_comp + c_min * (B_χ + 1))
  let C_lip : ℝ := (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (M_k * B_χ + M_k * B_χ)) + c_min * B_χ
  let H_lip : ℝ := max (C_lip * (L + 1) ^ (1 / 2 : ℝ) + M_k * B_χ) (2 * B_jet / Real.sqrt δ)
  let B_f : ℝ := (k + 1 : ℝ) * B_jet + H_lip
  have hBjet_nn : 0 ≤ B_jet := le_max_of_le_left hc_min.le
  have hClip_nn : 0 ≤ C_lip := by
    dsimp only [C_lip]
    refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (mul_nonneg hc_min.le hBχ_nn)
    exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hHlip_nn : 0 ≤ H_lip := by
    refine le_max_of_le_left (add_nonneg (mul_nonneg hClip_nn (Real.rpow_nonneg (by positivity) _))
      (mul_nonneg hMk hBχ_nn))
  have hBf_nn : 0 ≤ B_f := by positivity
  refine ⟨B_f, hBf_nn, ?_⟩
  intro h hh_cd hh_band hh_bd hh_hol
  let lift_f : ℝ → ℝ := fun z =>
    liftCircle L h (a₀ + toIcoMod hL 0 (z - a₀)) * χ z + c_min * (1 - χ z)
  have hLf_per : Function.Periodic lift_f L := fun z => by
    dsimp only [lift_f]
    rw [show z + L - a₀ = (z - a₀) + L by ring, toIcoMod_add_right, hχ_per z]
  have hLf_eq_id : ∀ z ∈ Ico a₀ (a₀ + L),
      lift_f z = liftCircle L h z * χ z + c_min * (1 - χ z) := fun z hz => by
    have hIn : z - a₀ ∈ Ico 0 (0 + L) := by
      rw [zero_add]
      exact ⟨sub_nonneg.mpr hz.1, by linarith only [hz.2]⟩
    dsimp only [lift_f]
    rw [(toIcoMod_eq_self hL).mpr hIn, add_sub_cancel]
  have hLf_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) lift_f := by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    let r₀ : ℝ := toIcoMod hL 0 (z₀ - a₀)
    let m₀ : ℤ := toIcoDiv hL 0 (z₀ - a₀)
    have hr₀_mem : r₀ ∈ Ico 0 L := toIcoMod_mem_Ico' hL (z₀ - a₀)
    have hz₀_eq : r₀ + m₀ • L = z₀ - a₀ := toIcoMod_add_toIcoDiv_zsmul hL 0 (z₀ - a₀)
    have hPerH : Function.Periodic (liftCircle L h) L := fun x => liftCircle_periodic h x
    rcases eq_or_lt_of_le hr₀_mem.1 with hr₀_zero | hr₀_pos
    · have hConstBall : ∀ z ∈ Metric.ball z₀ δ, lift_f z = c_min := by
        intro z hz
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
        let r : ℝ := toIcoMod hL 0 (z - a₀)
        have hz_sub : z - a₀ - m₀ • L = z - z₀ := by
          dsimp only [r₀] at hr₀_zero hz₀_eq
          linarith only [hz₀_eq, hr₀_zero]
        have hOut : a₀ + r ∉ Ioo (a_in - 2 * δ) (b_in + 2 * δ) := by
          rcases le_or_gt 0 (z - z₀) with hge | hlt
          · have hIn : z - a₀ - m₀ • L ∈ Ico 0 (0 + L) := by
              rw [zero_add, hz_sub]
              exact ⟨hge, by linarith only [hz.2, hδ, hδL_left, hδL_right, ha, hab_in, hb, hLen, hL]⟩
            have hr_eq : r = z - z₀ := by
              have hMod := (toIcoMod_eq_self hL).mpr hIn
              have hPer := toIcoMod_sub_zsmul hL 0 (z - a₀) m₀
              dsimp only [r]
              linarith only [hMod, hPer, hz_sub]
            intro hMem
            linarith only [hMem.1, hr_eq, hz.2, hδL_left]
          · have hShift : z - a₀ - (m₀ - 1) • L = z - z₀ + L := by
              rw [sub_smul, one_smul]; linarith only [hz_sub]
            have hIn : z - a₀ - (m₀ - 1) • L ∈ Ico 0 (0 + L) := by
              rw [zero_add, hShift]
              exact ⟨by linarith only [hz.1, hδ, hδL_left, hδL_right, ha, hab_in, hb, hLen, hL],
                by linarith only [hlt]⟩
            have hr_eq : r = z - z₀ + L := by
              have hMod := (toIcoMod_eq_self hL).mpr hIn
              have hPer := toIcoMod_sub_zsmul hL 0 (z - a₀) (m₀ - 1)
              dsimp only [r]
              linarith only [hMod, hPer, hShift]
            intro hMem
            linarith only [hMem.2, hr_eq, hz.1, hδL_right, hLen, ha, hab_in, hb]
        have hχ0 : χ z = 0 := by
          have hr_mem : r ∈ Ico 0 L := toIcoMod_mem_Ico' hL (z - a₀)
          have hz_in : a₀ + r ∈ Icc a₀ (a₀ + L) := ⟨by linarith only [hr_mem.1], by linarith only [hr_mem.2]⟩
          rw [show χ z = χ (a₀ + r) from by
            have hz_per : (z - a₀) - r = toIcoDiv hL 0 (z - a₀) • L := by
              have := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a₀)
              dsimp only [r] at *; linarith only [this]
            have hz_eq' : z = (a₀ + r) + toIcoDiv hL 0 (z - a₀) • L := by linarith only [hz_per]
            conv_lhs => rw [hz_eq', hχ_per.zsmul]]
          exact hχ_zero (a₀ + r) hz_in hOut
        dsimp only [lift_f]
        rw [hχ0]
        ring
      exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) hConstBall)
    · let η : ℝ := min r₀ (L - r₀)
      have hη : 0 < η := lt_min hr₀_pos (sub_pos.mpr hr₀_mem.2)
      have hEqBall : ∀ z ∈ Metric.ball z₀ η,
          lift_f z = liftCircle L h (z - m₀ • L) * χ z + c_min * (1 - χ z) := by
        intro z hz
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
        have h1 : η ≤ r₀ := min_le_left _ _
        have h2 : η ≤ L - r₀ := min_le_right _ _
        have hIn : z - a₀ - m₀ • L ∈ Ico 0 (0 + L) := by
          rw [zero_add]
          exact ⟨by dsimp only [r₀] at hz₀_eq; linarith only [hz.1, h1, hz₀_eq],
            by dsimp only [r₀] at hz₀_eq; linarith only [hz.2, h2, hz₀_eq]⟩
        have hr_eq : toIcoMod hL 0 (z - a₀) = z - a₀ - m₀ • L := by
          have hMod := (toIcoMod_eq_self hL).mpr hIn
          have hPer := toIcoMod_sub_zsmul hL 0 (z - a₀) m₀
          linarith only [hMod, hPer]
        dsimp only [lift_f]
        rw [hr_eq, show a₀ + (z - a₀ - m₀ • L) = z - m₀ • L by ring]
      exact (((hh_cd.contDiffAt.comp z₀ (contDiffAt_id.sub contDiffAt_const)).mul hχ_cd.contDiffAt).add
        (contDiffAt_const.mul (contDiffAt_const.sub hχ_cd.contDiffAt))).congr_of_eventuallyEq
        (eventually_of_mem (Metric.ball_mem_nhds z₀ hη) hEqBall)
  let f_add : AddCircle L → ℝ := Quotient.lift lift_f fun a b hab => by
    have hab' : -a + b ∈ AddSubgroup.zmultiples L := (QuotientAddGroup.leftRel_apply).mp hab
    rw [AddSubgroup.mem_zmultiples_iff] at hab'
    obtain ⟨m, hm⟩ := hab'
    have hEq : b = a + m • L := by linarith [show (m : ℤ) • L = m • L from rfl]
    rw [hEq]
    exact (hLf_per.zsmul m a).symm
  have hf_lift : liftCircle L f_add = lift_f := rfl
  have hf_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f_add) := by
    rw [hf_lift]; exact hLf_cd
  have hf_band : ∀ z : AddCircle L, c_min ≤ f_add z ∧ f_add z ≤ R_max := by
    intro z
    induction z using Quotient.inductionOn with
    | _ w =>
      let r : ℝ := toIcoMod hL a₀ w
      have hr : r ∈ Ico a₀ (a₀ + L) := toIcoMod_mem_Ico hL a₀ w
      have hw_eq : r + toIcoDiv hL a₀ w • L = w := toIcoMod_add_toIcoDiv_zsmul hL a₀ w
      change c_min ≤ lift_f w ∧ lift_f w ≤ R_max
      rw [← hw_eq, hLf_per.zsmul, hLf_eq_id r hr]
      have hχr := hχ_bd r
      by_cases hIn : r ∈ Ioo (a_in - 2 * δ) (b_in + 2 * δ)
      · have hIcc : r ∈ Icc a₀ b₀ :=
          ⟨by linarith only [hIn.1, hδL_left, hδ], by linarith only [hIn.2, hδL_right, hδ]⟩
        have hHr := hh_band r hIcc
        constructor <;> nlinarith only [hHr.1, hHr.2, hχr.1, hχr.2, hc_le]
      · have h0 : χ r = 0 := hχ_zero r (Ico_subset_Icc_self hr) hIn
        rw [h0]
        constructor <;> linarith only [hc_le]
  have hf_agree : ∀ z ∈ Icc (a_in - δ) (b_in + δ), liftCircle L f_add z = liftCircle L h z := by
    intro z hz
    have hzIn : z ∈ Ico a₀ (a₀ + L) :=
      ⟨by linarith only [hz.1, hδL_left, hδ],
       by linarith only [hz.2, hδL_right, hδ, hLen, hL]⟩
    rw [hf_lift, hLf_eq_id z hzIn, hχ_one z hz]
    ring
  have hLf_deriv_const : ∀ z : ℝ,
      a₀ + toIcoMod hL 0 (z - a₀) ∉ Icc (a_in - 2 * δ) (b_in + 2 * δ) →
      ∀ m : ℕ, iteratedDeriv m lift_f z = if m = 0 then c_min else 0 := by
    intro z hz m
    -- Neighborhood where a₀ + toIcoMod ∉ Ioo (a_in - 2δ, b_in + 2δ)
    let r : ℝ := toIcoMod hL 0 (z - a₀)
    have hr_mem : r ∈ Ico 0 L := toIcoMod_mem_Ico' hL (z - a₀)
    have hz_split : a₀ + r < a_in - 2 * δ ∨ b_in + 2 * δ < a₀ + r := by
      simp only [mem_Icc, not_and, not_le] at hz
      by_cases hLft : a₀ + r < a_in - 2 * δ
      · exact Or.inl hLft
      · exact Or.inr (hz (le_of_not_gt hLft))
    let η₀ : ℝ := min (δ / 2) (if a₀ + r < a_in - 2 * δ then (a_in - 2 * δ) - (a₀ + r)
      else (a₀ + r) - (b_in + 2 * δ))
    have hη₀ : 0 < η₀ := by
      refine lt_min (by positivity) ?_
      split_ifs with hLft
      · linarith only [hLft]
      · rcases hz_split with h1 | h2
        · exact absurd h1 hLft
        · linarith only [h2]
    have hη_le1 : η₀ ≤ δ / 2 := min_le_left _ _
    have hLocC : ∀ w ∈ Metric.ball z η₀, lift_f w = c_min := by
      intro w hw
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw
      have h_mod : toIcoMod hL a₀ w ∉ Ioo (a_in - 2 * δ) (b_in + 2 * δ) := by
        intro hMem
        have hEqZ : toIcoMod hL a₀ z = a₀ + toIcoMod hL 0 (z - a₀) := by
          let m₀ : ℤ := toIcoDiv hL 0 (z - a₀)
          have hSub_eq : z - a₀ - m₀ • L = toIcoMod hL 0 (z - a₀) := by
            have := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a₀)
            dsimp only [m₀]; linarith only [this]
          have hMem_r : z - m₀ • L ∈ Ico a₀ (a₀ + L) := by
            have hr' := toIcoMod_mem_Ico' hL (z - a₀)
            rw [← hSub_eq] at hr'
            exact ⟨by linarith only [hr'.1], by linarith only [hr'.2]⟩
          have hm1 := (toIcoMod_eq_self hL).mpr hMem_r
          have hm2 := toIcoMod_sub_zsmul hL a₀ z m₀
          linarith only [hm1, hm2, hSub_eq]
        have hw_id := toIcoMod_add_toIcoDiv_zsmul hL a₀ w
        have hz_id := toIcoMod_add_toIcoDiv_zsmul hL a₀ z
        let rw_v := toIcoMod hL a₀ w
        let rz_v := toIcoMod hL a₀ z
        have hDiff : (rw_v - rz_v) + (toIcoDiv hL a₀ w - toIcoDiv hL a₀ z) • L = w - z := by
          rw [sub_smul]; linarith only [hw_id, hz_id]
        have hDm : toIcoDiv hL a₀ w - toIcoDiv hL a₀ z = 0 := by
          have hrw : rw_v ∈ Ico a₀ (a₀ + L) := toIcoMod_mem_Ico hL a₀ w
          have hrz : rz_v ∈ Ico a₀ (a₀ + L) := toIcoMod_mem_Ico hL a₀ z
          have hw_oo : rw_v ∈ Ioo (a_in - 2 * δ) (b_in + 2 * δ) := hMem
          rw [zsmul_eq_mul] at hDiff
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : toIcoDiv hL a₀ w - toIcoDiv hL a₀ z ≤ -1 := Int.le_sub_one_of_lt hlt
            have hleR : ((toIcoDiv hL a₀ w - toIcoDiv hL a₀ z : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
            have hLle : ((toIcoDiv hL a₀ w - toIcoDiv hL a₀ z : ℤ) : ℝ) * L ≤ -L := by nlinarith only [hleR, hL]
            linarith only [hDiff, hLle, hw_oo.2, hrz.1, hw.1, hη_le1, hδ, hδL_left, hδL_right, ha, hab_in, hb, hLen, hL]
          · have hge : 1 ≤ toIcoDiv hL a₀ w - toIcoDiv hL a₀ z := hgt
            have hgeR : (1 : ℝ) ≤ ((toIcoDiv hL a₀ w - toIcoDiv hL a₀ z : ℤ) : ℝ) := by exact_mod_cast hge
            have hLge : L ≤ ((toIcoDiv hL a₀ w - toIcoDiv hL a₀ z : ℤ) : ℝ) * L := by nlinarith only [hgeR, hL]
            linarith only [hDiff, hLge, hw_oo.1, hrz.2, hw.2, hη_le1, hδ, hδL_left, hδL_right, ha, hab_in, hb, hLen, hL]
        have hClose : |rw_v - rz_v| < η₀ := by
          have : rw_v - rz_v = w - z := by rw [hDm, zero_zsmul, add_zero] at hDiff; exact hDiff
          rw [this, abs_lt]
          exact hw
        dsimp only [rz_v, rw_v, r] at hClose ⊢
        rw [hEqZ] at hClose
        rw [abs_lt] at hClose
        simp only [mem_Icc, not_and, not_le] at hz
        simp only [mem_Ioo] at hMem
        by_cases hLeft : a₀ + toIcoMod hL 0 (z - a₀) < a_in - 2 * δ
        · have hGap : η₀ ≤ (a_in - 2 * δ) - (a₀ + toIcoMod hL 0 (z - a₀)) := by
            dsimp only [η₀, r]
            split_ifs
            exact min_le_right _ _
          linarith only [hClose.2, hMem.1, hGap]
        · have hRight := hz (le_of_not_gt hLeft)
          have hGap : η₀ ≤ (a₀ + toIcoMod hL 0 (z - a₀)) - (b_in + 2 * δ) := by
            dsimp only [η₀, r]
            split_ifs
            exact min_le_right _ _
          linarith only [hClose.1, hMem.2, hGap]
      have hw_mod_eq : lift_f w = lift_f (toIcoMod hL a₀ w) := by
        have hw_id := toIcoMod_add_toIcoDiv_zsmul hL a₀ w
        conv_lhs => rw [← hw_id, hLf_per.zsmul]
      rw [hw_mod_eq, hLf_eq_id _ (toIcoMod_mem_Ico hL a₀ w),
        hχ_zero _ (Ico_subset_Icc_self (toIcoMod_mem_Ico hL a₀ w)) h_mod]
      ring
    have hEqEv : lift_f =ᶠ[𝓝 z] fun _ => c_min :=
      eventually_of_mem (Metric.ball_mem_nhds z hη₀) hLocC
    rw [hEqEv.iteratedDeriv_eq m]
    cases m with
    | zero => simp
    | succ m' => simp [iteratedDeriv_succ']
  -- Uniform derivative and Holder bounds for lift_f on ℝ
  have hLf_deriv_eq_in : ∀ z : ℝ, a₀ + toIcoMod hL 0 (z - a₀) ∈ Ioo a₀ b₀ →
      ∀ m : ℕ, m ≤ k →
        let r := a₀ + toIcoMod hL 0 (z - a₀)
        iteratedDeriv m lift_f z =
          (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
            iteratedDeriv j (liftCircle L h) r * iteratedDeriv (m - j) χ z) +
          c_min * iteratedDeriv m (fun w => 1 - χ w) z := by
    intro z hz m _ r
    let m₀ : ℤ := toIcoDiv hL 0 (z - a₀)
    have hr_id : r + m₀ • L = z := by
      have := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a₀)
      dsimp only [r, m₀]; linarith only [this]
    have hPerH : Function.Periodic (liftCircle L h) L := fun x => liftCircle_periodic h x
    have hShift_eq : ∀ w ∈ Metric.ball z (min (r - a₀) (b₀ - r)),
        lift_f w = liftCircle L h (w - m₀ • L) * χ w + c_min * (1 - χ w) := by
      intro w hw
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw
      have h1 : min (r - a₀) (b₀ - r) ≤ r - a₀ := min_le_left _ _
      have h2 : min (r - a₀) (b₀ - r) ≤ b₀ - r := min_le_right _ _
      have hIn : w - a₀ - m₀ • L ∈ Ico 0 (0 + L) := by
        rw [zero_add]
        exact ⟨by linarith only [hw.1, h1, hr_id], by linarith only [hw.2, h2, hr_id, hLen, hL]⟩
      have hMod : toIcoMod hL 0 (w - a₀) = w - a₀ - m₀ • L := by
        have hm1 := (toIcoMod_eq_self hL).mpr hIn
        have hm2 := toIcoMod_sub_zsmul hL 0 (w - a₀) m₀
        linarith only [hm1, hm2]
      dsimp only [lift_f]
      rw [hMod, show a₀ + (w - a₀ - m₀ • L) = w - m₀ • L by ring]
    have hη_pos : 0 < min (r - a₀) (b₀ - r) := lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)
    have hEv : lift_f =ᶠ[𝓝 z] fun w => liftCircle L h (w - m₀ • L) * χ w + c_min * (1 - χ w) :=
      eventually_of_mem (Metric.ball_mem_nhds z hη_pos) hShift_eq
    rw [hEv.iteratedDeriv_eq m]
    have hSum : (fun w => liftCircle L h (w - m₀ • L) * χ w + c_min * (1 - χ w)) =
        (fun w => liftCircle L h (w - m₀ • L) * χ w) + (fun w => c_min * (1 - χ w)) := rfl
    have hCd_Hshift : ContDiffAt ℝ (↑m) (fun w => liftCircle L h (w - m₀ • L)) z :=
      (hh_cd.of_le (by simp)).contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)
    have hCd_χm : ContDiffAt ℝ (↑m) χ z := (hχ_cd.of_le (by simp)).contDiffAt
    have hCd_term1 : ContDiffAt ℝ (↑m) (fun w => liftCircle L h (w - m₀ • L) * χ w) z :=
      hCd_Hshift.mul hCd_χm
    have hCd_term2 : ContDiffAt ℝ (↑m) (fun w => c_min * (1 - χ w)) z :=
      contDiffAt_const.mul (contDiffAt_const.sub hCd_χm)
    rw [hSum, iteratedDeriv_add hCd_term1 hCd_term2,
      iteratedDeriv_fun_mul hCd_Hshift hCd_χm,
      iteratedDeriv_const_mul_field]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hSubConst : iteratedDeriv j (fun w => liftCircle L h (w - m₀ • L)) z =
        iteratedDeriv j (liftCircle L h) r := by
      have := congrFun (iteratedDeriv_comp_add_const j (liftCircle L h) (-(m₀ • L))) z
      simpa only [sub_eq_add_neg, show z + -(m₀ • L) = r by linarith only [hr_id]] using this
    rw [hSubConst]
  have hLf_bd : ∀ m ≤ k, ∀ z : ℝ, |iteratedDeriv m lift_f z| ≤ B_jet := by
    intro m hm z
    by_cases hIn : a₀ + toIcoMod hL 0 (z - a₀) ∈ Icc (a_in - 2 * δ) (b_in + 2 * δ)
    · have hInOo : a₀ + toIcoMod hL 0 (z - a₀) ∈ Ioo a₀ b₀ :=
        ⟨by linarith only [hIn.1, hδL_left, hδ], by linarith only [hIn.2, hδL_right, hδ]⟩
      have hIcc : a₀ + toIcoMod hL 0 (z - a₀) ∈ Icc a₀ b₀ := Ioo_subset_Icc_self hInOo
      rw [hLf_deriv_eq_in z hInOo m hm]
      have hOneM : |iteratedDeriv m (fun w => 1 - χ w) z| ≤ B_χ + 1 := by
        have hEq1 : (fun w => (1 : ℝ) - χ w) = (fun _ => (1 : ℝ)) - χ := rfl
        rw [hEq1, iteratedDeriv_sub contDiffAt_const (hχ_cd.of_le (by simp)).contDiffAt]
        have hC : |iteratedDeriv m (fun _ : ℝ => (1 : ℝ)) z| ≤ 1 := by
          cases m with
          | zero => simp
          | succ m' => simp [iteratedDeriv_succ']
        exact (abs_sub _ _).trans ((add_le_add hC (hBχ_le m (by omega) z)).trans_eq (add_comm 1 B_χ))
      have hSumLe : |∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
          iteratedDeriv j (liftCircle L h) (a₀ + toIcoMod hL 0 (z - a₀)) * iteratedDeriv (m - j) χ z| ≤
          M_k * C_comp := by
        calc
          _ ≤ ∑ j ∈ Finset.range (m + 1), |(m.choose j : ℝ) *
              iteratedDeriv j (liftCircle L h) (a₀ + toIcoMod hL 0 (z - a₀)) * iteratedDeriv (m - j) χ z| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (m + 1), (k.choose j : ℝ) * M_k * B_χ := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hCh : (m.choose j : ℝ) ≤ (k.choose j : ℝ) :=
              Nat.cast_le.mpr (Nat.choose_le_choose j hm)
            exact mul_le_mul (mul_le_mul hCh (hh_bd j (hj_le.trans hm) _ hIcc) (abs_nonneg _)
              (Nat.cast_nonneg _)) (hBχ_le (m - j) (by omega) z) (abs_nonneg _) (by positivity)
          _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * M_k * B_χ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMk) hBχ_nn)
          _ = M_k * C_comp := by
            dsimp only [C_comp]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      calc
        |_| ≤ |∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
            iteratedDeriv j (liftCircle L h) (a₀ + toIcoMod hL 0 (z - a₀)) * iteratedDeriv (m - j) χ z| +
            |c_min * iteratedDeriv m (fun w => 1 - χ w) z| := abs_add_le _ _
        _ ≤ M_k * C_comp + c_min * (B_χ + 1) := by
          refine add_le_add hSumLe ?_
          rw [abs_mul, abs_of_pos hc_min]
          exact mul_le_mul_of_nonneg_left hOneM hc_min.le
        _ ≤ B_jet := le_max_right _ _
    · rw [hLf_deriv_const z hIn m]
      split_ifs
      · rw [abs_of_pos hc_min]; exact le_max_left _ _
      · simpa only [abs_zero] using hBjet_nn
  have hLf_hol : ∀ z w : ℝ, |iteratedDeriv k lift_f z - iteratedDeriv k lift_f w| ≤
      H_lip * dist z w ^ (1 / 2 : ℝ) := by
    have hHalfSub : ∀ z w : ℝ, dist z w < L + 1 →
        dist z w ≤ (L + 1) ^ (1 / 2 : ℝ) * dist z w ^ (1 / 2 : ℝ) := fun z w hdzw => by
      have hSq1 : dist z w ^ (1 / 2 : ℝ) ≤ (L + 1) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hdzw.le (by norm_num)
      calc
        dist z w = dist z w ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = dist z w ^ (1 / 2 : ℝ) * dist z w ^ (1 / 2 : ℝ) := Real.rpow_add' dist_nonneg (by norm_num)
        _ ≤ (L + 1) ^ (1 / 2 : ℝ) * dist z w ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hSq1 (Real.rpow_nonneg dist_nonneg _)
    have hχ_lip : ∀ m ≤ k, ∀ z w : ℝ,
        |iteratedDeriv m χ z - iteratedDeriv m χ w| ≤ B_χ * dist z w := fun m hm z w => by
      have hLip : LipschitzOnWith (Real.toNNReal B_χ) (iteratedDeriv m χ) univ := by
        refine convex_univ.lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => ?_) (fun x _ => ?_)
        · exact ContDiff.differentiable_iteratedDeriv m hχ_cd (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) x
        · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
            Real.coe_toNNReal B_χ hBχ_nn, ← iteratedDeriv_succ]
          exact hBχ_le (m + 1) (by omega) x
      simpa only [Real.dist_eq, Real.coe_toNNReal B_χ hBχ_nn] using
        hLip.dist_le_mul z (mem_univ _) w (mem_univ _)
    have hh_lip : ∀ j < k, ∀ u v : ℝ, u ∈ Icc a₀ b₀ → v ∈ Icc a₀ b₀ →
        |iteratedDeriv j (liftCircle L h) u - iteratedDeriv j (liftCircle L h) v| ≤
          M_k * dist u v := fun j hj u v hu hv => by
      have hLip : LipschitzOnWith (Real.toNNReal M_k) (iteratedDeriv j (liftCircle L h)) (Icc a₀ b₀) := by
        refine (convex_Icc a₀ b₀).lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => ?_) (fun x hx => ?_)
        · exact ContDiff.differentiable_iteratedDeriv j hh_cd (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) x
        · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
            Real.coe_toNNReal M_k hMk, ← iteratedDeriv_succ]
          exact hh_bd (j + 1) (by omega) x hx
      simpa only [Real.dist_eq, Real.coe_toNNReal M_k hMk] using hLip.dist_le_mul u hu v hv
    have hMainIn : ∀ z w : ℝ, dist z w < δ →
        a₀ + toIcoMod hL 0 (z - a₀) ∈ Icc (a_in - 2 * δ) (b_in + 2 * δ) →
        |iteratedDeriv k lift_f z - iteratedDeriv k lift_f w| ≤
          H_lip * dist z w ^ (1 / 2 : ℝ) := by
      intro z w hNear hzIn
      have hzOo : a₀ + toIcoMod hL 0 (z - a₀) ∈ Ioo a₀ b₀ :=
        ⟨by linarith only [hzIn.1, hδL_left, hδ], by linarith only [hzIn.2, hδL_right, hδ]⟩
      let m₀ : ℤ := toIcoDiv hL 0 (z - a₀)
      let rz : ℝ := a₀ + toIcoMod hL 0 (z - a₀)
      let rw_v : ℝ := w - m₀ • L
      have hrz_eq : rz + m₀ • L = z := by
        have := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a₀)
        dsimp only [rz, m₀]; linarith only [this]
      have hrw_near : |rw_v - rz| < δ := by
        have : rw_v - rz = w - z := by dsimp only [rw_v]; linarith only [hrz_eq]
        rw [this, abs_sub_comm]; simpa only [Real.dist_eq] using hNear
      have hrw_oo : rw_v ∈ Ioo a₀ b₀ := by
        rw [abs_lt] at hrw_near
        exact ⟨by linarith only [hzIn.1, hδL_left, hrw_near.1],
          by linarith only [hzIn.2, hδL_right, hrw_near.2]⟩
      have hMod_w : a₀ + toIcoMod hL 0 (w - a₀) = rw_v := by
        have hIn : w - a₀ - m₀ • L ∈ Ico 0 (0 + L) := by
          rw [zero_add]
          exact ⟨by linarith only [hrw_oo.1], by linarith only [hrw_oo.2, hLen, hL]⟩
        have hm1 := (toIcoMod_eq_self hL).mpr hIn
        have hm2 := toIcoMod_sub_zsmul hL 0 (w - a₀) m₀
        dsimp only [rw_v]; linarith only [hm1, hm2]
      have hDist_r : dist rz rw_v = dist z w := by
        simp only [Real.dist_eq, show rz - rw_v = z - w by dsimp only [rw_v]; linarith only [hrz_eq]]
      have hDist_lt : dist z w < L + 1 :=
        hNear.trans (by linarith only [hδ, hδL_left, hδL_right, ha, hab_in, hb, hLen, hL])
      have hHalf := hHalfSub z w hDist_lt
      rw [hLf_deriv_eq_in z hzOo k le_rfl,
        hLf_deriv_eq_in w (by rw [hMod_w]; exact hrw_oo) k le_rfl, hMod_w]
      have hTerm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
          |(k.choose j : ℝ) * iteratedDeriv j (liftCircle L h) rz * iteratedDeriv (k - j) χ z -
            (k.choose j : ℝ) * iteratedDeriv j (liftCircle L h) rw_v * iteratedDeriv (k - j) χ w| ≤
            (k.choose j : ℝ) * (M_k * B_χ + M_k * B_χ) * dist z w +
              (if j = k then M_k * B_χ * dist z w ^ (1 / 2 : ℝ) else 0) := by
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hEqSub : (k.choose j : ℝ) * iteratedDeriv j (liftCircle L h) rz * iteratedDeriv (k - j) χ z -
            (k.choose j : ℝ) * iteratedDeriv j (liftCircle L h) rw_v * iteratedDeriv (k - j) χ w =
            (k.choose j : ℝ) * ((iteratedDeriv j (liftCircle L h) rz -
                iteratedDeriv j (liftCircle L h) rw_v) * iteratedDeriv (k - j) χ z +
              iteratedDeriv j (liftCircle L h) rw_v * (iteratedDeriv (k - j) χ z -
                iteratedDeriv (k - j) χ w)) := by ring
        rw [hEqSub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hPart2 : |iteratedDeriv j (liftCircle L h) rw_v *
            (iteratedDeriv (k - j) χ z - iteratedDeriv (k - j) χ w)| ≤
            M_k * B_χ * dist z w := by
          rw [abs_mul]
          calc
            _ ≤ M_k * (B_χ * dist z w) :=
              mul_le_mul (hh_bd j hj_le rw_v (Ioo_subset_Icc_self hrw_oo))
                (hχ_lip (k - j) (by omega) z w) (abs_nonneg _) hMk
            _ = M_k * B_χ * dist z w := by ring
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul]
          have hPart1 : |(iteratedDeriv j (liftCircle L h) rz -
              iteratedDeriv j (liftCircle L h) rw_v) * χ z| ≤ M_k * B_χ * dist z w ^ (1 / 2 : ℝ) := by
            rw [abs_mul, ← hDist_r]
            calc
              _ ≤ (M_k * dist rz rw_v ^ (1 / 2 : ℝ)) * B_χ :=
                mul_le_mul (hh_hol rz (Ioo_subset_Icc_self hzOo) rw_v (Ioo_subset_Icc_self hrw_oo))
                  (hBχ_le 0 (by omega) z) (abs_nonneg _)
                  (mul_nonneg hMk (Real.rpow_nonneg dist_nonneg _))
              _ = M_k * B_χ * dist rz rw_v ^ (1 / 2 : ℝ) := by ring
          have hPart2' : |iteratedDeriv j (liftCircle L h) rw_v * (χ z - χ w)| ≤
              M_k * B_χ * dist z w := by
            simpa only [Nat.sub_self, iteratedDeriv_zero] using hPart2
          calc
            |_| ≤ |(iteratedDeriv j (liftCircle L h) rz - iteratedDeriv j (liftCircle L h) rw_v) * χ z| +
                |iteratedDeriv j (liftCircle L h) rw_v * (χ z - χ w)| := abs_add_le _ _
            _ ≤ M_k * B_χ * dist z w ^ (1 / 2 : ℝ) + M_k * B_χ * dist z w := add_le_add hPart1 hPart2'
            _ ≤ (M_k * B_χ + M_k * B_χ) * dist z w + M_k * B_χ * dist z w ^ (1 / 2 : ℝ) := by
                have : 0 ≤ M_k * B_χ * dist z w := by positivity
                linarith only [this]
        · have hj_lt : j < k := lt_of_le_of_ne hj_le hjk
          simp only [hjk, ↓reduceIte, add_zero]
          have hPart1 : |iteratedDeriv j (liftCircle L h) rz -
              iteratedDeriv j (liftCircle L h) rw_v| * |iteratedDeriv (k - j) χ z| ≤
              M_k * B_χ * dist z w := by
            rw [← hDist_r]
            calc
              _ ≤ (M_k * dist rz rw_v) * B_χ :=
                mul_le_mul (hh_lip j hj_lt rz rw_v (Ioo_subset_Icc_self hzOo) (Ioo_subset_Icc_self hrw_oo))
                  (hBχ_le (k - j) (by omega) z) (abs_nonneg _) (mul_nonneg hMk dist_nonneg)
              _ = M_k * B_χ * dist rz rw_v := by ring
          have hSum12 : |(iteratedDeriv j (liftCircle L h) rz - iteratedDeriv j (liftCircle L h) rw_v) *
              iteratedDeriv (k - j) χ z + iteratedDeriv j (liftCircle L h) rw_v *
              (iteratedDeriv (k - j) χ z - iteratedDeriv (k - j) χ w)| ≤
              (M_k * B_χ + M_k * B_χ) * dist z w := by
            calc
              _ ≤ |iteratedDeriv j (liftCircle L h) rz - iteratedDeriv j (liftCircle L h) rw_v| *
                    |iteratedDeriv (k - j) χ z| +
                  |iteratedDeriv j (liftCircle L h) rw_v *
                    (iteratedDeriv (k - j) χ z - iteratedDeriv (k - j) χ w)| := by
                rw [← abs_mul]; exact abs_add_le _ _
              _ ≤ M_k * B_χ * dist z w + M_k * B_χ * dist z w := add_le_add hPart1 hPart2
              _ = (M_k * B_χ + M_k * B_χ) * dist z w := by ring
          calc
            _ ≤ (k.choose j : ℝ) * ((M_k * B_χ + M_k * B_χ) * dist z w) :=
              mul_le_mul_of_nonneg_left hSum12 (Nat.cast_nonneg _)
            _ = (k.choose j : ℝ) * (M_k * B_χ + M_k * B_χ) * dist z w := by ring
      have hTail : |c_min * iteratedDeriv k (fun u => 1 - χ u) z -
          c_min * iteratedDeriv k (fun u => 1 - χ u) w| ≤ c_min * B_χ * dist z w := by
        have hEq1 : (fun u => (1 : ℝ) - χ u) = (fun _ => (1 : ℝ)) - χ := rfl
        rw [hEq1, iteratedDeriv_sub contDiffAt_const (hχ_cd.of_le (by simp)).contDiffAt,
          iteratedDeriv_sub contDiffAt_const (hχ_cd.of_le (by simp)).contDiffAt]
        have hSameC : iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) z =
            iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) w := by
          cases k with
          | zero => simp
          | succ k' => simp [iteratedDeriv_succ']
        rw [hSameC, show c_min * (iteratedDeriv k (fun _ => (1 : ℝ)) w - iteratedDeriv k χ z) -
            c_min * (iteratedDeriv k (fun _ => (1 : ℝ)) w - iteratedDeriv k χ w) =
            c_min * (iteratedDeriv k χ w - iteratedDeriv k χ z) by ring,
          abs_mul, abs_of_pos hc_min, abs_sub_comm]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hχ_lip k le_rfl z w) hc_min.le
      have hSumAll : |∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
            iteratedDeriv j (liftCircle L h) rz * iteratedDeriv (k - j) χ z -
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
            iteratedDeriv j (liftCircle L h) rw_v * iteratedDeriv (k - j) χ w| ≤
          (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (M_k * B_χ + M_k * B_χ)) * dist z w +
            M_k * B_χ * dist z w ^ (1 / 2 : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ j ∈ Finset.range (k + 1),
              |(k.choose j : ℝ) * iteratedDeriv j (liftCircle L h) rz * iteratedDeriv (k - j) χ z -
                (k.choose j : ℝ) * iteratedDeriv j (liftCircle L h) rw_v * iteratedDeriv (k - j) χ w| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (k + 1),
              ((k.choose j : ℝ) * (M_k * B_χ + M_k * B_χ) * dist z w +
                (if j = k then M_k * B_χ * dist z w ^ (1 / 2 : ℝ) else 0)) :=
            Finset.sum_le_sum hTerm
          _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq']
            simp
      have hSplit : ∀ A B C D : ℝ, |(A + B) - (C + D)| ≤ |A - C| + |B - D| := fun A B C D => by
        rw [show (A + B) - (C + D) = (A - C) + (B - D) by ring]; exact abs_add_le _ _
      calc
        |_| ≤ |∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
              iteratedDeriv j (liftCircle L h) rz * iteratedDeriv (k - j) χ z -
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
              iteratedDeriv j (liftCircle L h) rw_v * iteratedDeriv (k - j) χ w| +
            |c_min * iteratedDeriv k (fun u => 1 - χ u) z -
              c_min * iteratedDeriv k (fun u => 1 - χ u) w| := hSplit _ _ _ _
        _ ≤ C_lip * dist z w + M_k * B_χ * dist z w ^ (1 / 2 : ℝ) := by
            dsimp only [C_lip]
            linarith only [hSumAll, hTail]
        _ ≤ C_lip * ((L + 1) ^ (1 / 2 : ℝ) * dist z w ^ (1 / 2 : ℝ)) +
            M_k * B_χ * dist z w ^ (1 / 2 : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hHalf hClip_nn) le_rfl
        _ = (C_lip * (L + 1) ^ (1 / 2 : ℝ) + M_k * B_χ) * dist z w ^ (1 / 2 : ℝ) := by ring
        _ ≤ H_lip * dist z w ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
    intro z w
    by_cases hFar : δ ≤ dist z w
    · have hSqrt : Real.sqrt δ ≤ dist z w ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow hδ.le hFar (by norm_num)
      have hDiv : (2 * B_jet / Real.sqrt δ) * Real.sqrt δ = 2 * B_jet :=
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr hδ).ne'
      calc
        |iteratedDeriv k lift_f z - iteratedDeriv k lift_f w|
            ≤ |iteratedDeriv k lift_f z| + |iteratedDeriv k lift_f w| := abs_sub _ _
        _ ≤ B_jet + B_jet := add_le_add (hLf_bd k le_rfl z) (hLf_bd k le_rfl w)
        _ = 2 * B_jet := by ring
        _ = (2 * B_jet / Real.sqrt δ) * Real.sqrt δ := hDiv.symm
        _ ≤ H_lip * dist z w ^ (1 / 2 : ℝ) :=
          mul_le_mul (le_max_right _ _) hSqrt (Real.sqrt_nonneg _) hHlip_nn
    · have hNear : dist z w < δ := lt_of_not_ge hFar
      by_cases hzIn : a₀ + toIcoMod hL 0 (z - a₀) ∈ Icc (a_in - 2 * δ) (b_in + 2 * δ)
      · exact hMainIn z w hNear hzIn
      · by_cases hwIn : a₀ + toIcoMod hL 0 (w - a₀) ∈ Icc (a_in - 2 * δ) (b_in + 2 * δ)
        · rw [abs_sub_comm, dist_comm z w]
          exact hMainIn w z (by rwa [dist_comm]) hwIn
        · rw [hLf_deriv_const z hzIn k, hLf_deriv_const w hwIn k, sub_self, abs_zero]
          exact mul_nonneg hHlip_nn (Real.rpow_nonneg dist_nonneg _)
  let f_hp : HolderProfile L 3 (1 / 2) :=
    HolderProfile.ofContDiffSucc hL (by norm_num) (by norm_num) (hf_cd.of_le (by norm_cast))
  let f_lh : LittleHolder L 3 (1 / 2) := ⟨f_hp, subset_closure hf_cd⟩
  let J : ClosedPatchJets Set.univ (liftCircle L f_lh.val) k :=
    { isOpen := isOpen_univ
      contDiffOn := (hf_cd.of_le (by exact_mod_cast le_top)).contDiffOn
      jet := fun j => iteratedFDeriv ℝ j (liftCircle L f_lh.val)
      agree := fun j _ x _ => congrFun iteratedFDerivWithin_univ.symm x
      continuous := fun j _ => (hf_cd.continuous_iteratedFDeriv (by simp)).continuousOn }
  have hJetLe : ∀ j ≤ k, ∀ z : ℝ, ‖J.jet j z‖ ≤ B_jet := fun j hj z => by
    change ‖iteratedFDeriv ℝ j lift_f z‖ ≤ B_jet
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hLf_bd j hj z
  have hInc : ∀ z ∈ closure (univ : Set ℝ), ∀ w ∈ closure (univ : Set ℝ), z ≠ w →
      ‖J.jet k z - J.jet k w‖ ≤ H_lip * dist z w ^ (1 / 2 : ℝ) := fun z _ w _ _ => by
    change ‖iteratedFDeriv ℝ k lift_f z - iteratedFDeriv ℝ k lift_f w‖ ≤ H_lip * dist z w ^ (1 / 2 : ℝ)
    have hNorm : ‖iteratedFDeriv ℝ k lift_f z - iteratedFDeriv ℝ k lift_f w‖ ≤
        |iteratedDeriv k lift_f z - iteratedDeriv k lift_f w| := by
      refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun m => ?_
      change ‖iteratedFDeriv ℝ k lift_f z m - iteratedFDeriv ℝ k lift_f w m‖ ≤
        |iteratedDeriv k lift_f z - iteratedDeriv k lift_f w| * ∏ i : Fin k, ‖m i‖
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
        iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, smul_eq_mul,
        ← mul_sub, Real.norm_eq_abs, abs_mul, mul_comm, Finset.abs_prod]
      simp only [Real.norm_eq_abs, le_rfl]
    exact hNorm.trans (hLf_hol z w)
  have hBudget : HolderBudget J (1 / 2) B_f := by
    refine ⟨fun _ => B_jet, H_lip, ⟨fun _ _ => hBjet_nn, hHlip_nn, fun j hj z _ => hJetLe j hj z,
      hInc⟩, ?_⟩
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rfl
  have hf_formula : ∀ z : ℝ,
      liftCircle L f_lh.val z = liftCircle L h z * χ z + c_min * (1 - χ z) := by
    intro z
    change lift_f z = liftCircle L h z * χ z + c_min * (1 - χ z)
    dsimp only [lift_f]
    have hz_eq := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a₀)
    have hPerH := (liftCircle_periodic h).zsmul (toIcoDiv hL 0 (z - a₀)) (a₀ + toIcoMod hL 0 (z - a₀))
    have hSum : a₀ + toIcoMod hL 0 (z - a₀) + toIcoDiv hL 0 (z - a₀) • L = z := by
      linarith only [hz_eq]
    rw [hSum] at hPerH
    rw [hPerH]
  refine ⟨f_lh, hf_cd, hf_band, hf_formula, hf_agree, fun j hj z => ?_, J, hBudget⟩
  change |iteratedDeriv j lift_f z| ≤ B_f
  have h1 := hLf_bd j (by omega) z
  have h2 : B_jet ≤ B_f := by
    dsimp only [B_f]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    nlinarith only [hk1, hBjet_nn, hHlip_nn]
  exact h1.trans h2

private lemma holder_limit_iteratedDeriv {a b a' b' M : ℝ}
    (_hab : a < b) (hab' : a' < b') (hSub : Icc a' b' ⊆ Ioo a b) (hM : 0 ≤ M)
    {k : ℕ} (hk : 1 ≤ k) {f_eps : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hCd : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ContDiffOn ℝ k (f_eps ε) (Ioo a b))
    (hBd : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ i ≤ k, ∀ z ∈ Ioo a b,
      |iteratedDeriv i (f_eps ε) z| ≤ M)
    (hHol : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ z ∈ Ioo a b, ∀ w ∈ Ioo a b,
      |iteratedDeriv k (f_eps ε) z - iteratedDeriv k (f_eps ε) w| ≤ M * dist z w ^ (1 / 2 : ℝ))
    (hLim : ∀ z ∈ Ioo a b,
      Tendsto (fun ε => f_eps ε z) (nhdsWithin 0 (Ioi 0)) (𝓝 (f z))) :
    ContDiffOn ℝ k f (Ioo a' b') ∧
      (∀ i ≤ k, ∀ z ∈ Ioo a' b', |iteratedDeriv i f z| ≤ M) ∧
      (∀ z ∈ Ioo a' b', ∀ w ∈ Ioo a' b',
        |iteratedDeriv k f z - iteratedDeriv k f w| ≤ M * dist z w ^ (1 / 2 : ℝ)) := by
  let εn : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 3)
  have hεn_mem : ∀ n : ℕ, εn n ∈ Ioo (0 : ℝ) (1 / 2) := fun n => by
    dsimp only [εn]
    constructor
    · positivity
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hεn_lim : Tendsto εn atTop (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => (hεn_mem n).1)
    exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 2)).congr fun n => by
        dsimp only [εn, Function.comp_apply]
        rw [one_div]; push_cast; ring_nf
  have hDiff_n : ∀ n : ℕ, ∀ i < k, ∀ z ∈ Ioo a b,
      DifferentiableAt ℝ (iteratedDeriv i (f_eps (εn n))) z := fun n i hi z hz => by
    have hEq : iteratedDeriv i (f_eps (εn n)) =
        fun x => (iteratedFDeriv ℝ i (f_eps (εn n)) x) (fun _ => 1) :=
      funext fun x => iteratedDeriv_eq_iteratedFDeriv
    rw [hEq]
    have hDF : DifferentiableAt ℝ (iteratedFDeriv ℝ i (f_eps (εn n))) z :=
      ((hCd _ (hεn_mem n)).contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast hi)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ℝ) ℝ
      (fun _ => 1)).differentiableAt.comp z hDF
  have hLower : ∀ i : ℕ, i ≤ k - 1 →
      (∀ z ∈ Ioo a' b', Tendsto (fun n => iteratedDeriv i (f_eps (εn n)) z) atTop
        (𝓝 (iteratedDeriv i f z))) ∧
      (∀ j < i, ∀ z ∈ Ioo a' b', DifferentiableAt ℝ (iteratedDeriv j f) z) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨fun z hz => ?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩
      rw [iteratedDeriv_zero]
      exact (hLim z (hSub (Ioo_subset_Icc_self hz))).comp hεn_lim
    | succ i ih =>
      obtain ⟨hLim_i, hDiff_prev⟩ := ih (by omega)
      have hStep := AppG.Prop01HeightRegularity.deriv_uniform_of_compactness (l := atTop)
        (f := fun n => iteratedDeriv i (f_eps (εn n)))
        (g := fun n => iteratedDeriv (i + 1) (f_eps (εn n)))
        (F := iteratedDeriv i f) hab' hM
        (Eventually.of_forall fun n => ⟨fun x hx => hBd _ (hεn_mem n) (i + 1) (by omega) x (hSub hx),
          by
            refine (convex_Icc a' b').lipschitzOnWith_of_nnnorm_deriv_le ?_ ?_
            · exact fun x hx => hDiff_n n (i + 1) (by omega) x (hSub hx)
            · intro x hx
              rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
                Real.coe_toNNReal M hM, ← iteratedDeriv_succ]
              exact hBd _ (hεn_mem n) (i + 2) (by omega) x (hSub hx)⟩)
        (Eventually.of_forall fun n x hx => by
          rw [iteratedDeriv_succ]
          exact (hDiff_n n i (by omega) x (hSub (Ioo_subset_Icc_self hx))).hasDerivAt)
        hLim_i
      refine ⟨fun z hz => ?_, fun j hj z hz => ?_⟩
      · have hTend := (hStep.2.1.tendsto_at hz).congr (fun _ => rfl)
        simpa only [← iteratedDeriv_succ] using hTend
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hDiff_prev j hlt z hz
        · exact hStep.1 z hz
  obtain ⟨hLim_top, hDiff_lower⟩ := hLower (k - 1) le_rfl
  let J := Icc a' b'
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let pack : ℕ → BoundedContinuousFunction J ℝ := fun n =>
    ⟨⟨fun x => iteratedDeriv k (f_eps (εn n)) x.1, by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      have hEq : iteratedDeriv k (f_eps (εn n)) =
          fun y => (iteratedFDeriv ℝ k (f_eps (εn n)) y) (fun _ => 1) :=
        funext fun y => iteratedDeriv_eq_iteratedFDeriv
      have hContAt : ContinuousAt (iteratedDeriv k (f_eps (εn n))) x.1 := by
        rw [hEq]
        have hCF : ContinuousAt (iteratedFDeriv ℝ k (f_eps (εn n))) x.1 :=
          ((hCd _ (hεn_mem n)).contDiffAt (isOpen_Ioo.mem_nhds (hSub x.2))).continuousAt_iteratedFDeriv
            le_rfl
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ
          (fun _ => 1)).continuous.continuousAt.comp hCF
      exact hContAt.comp continuous_subtype_val.continuousAt⟩,
    ⟨2 * M, fun x y => by
      simp only [Real.dist_eq]
      exact (abs_sub _ _).trans ((add_le_add
        (hBd _ (hεn_mem n) k le_rfl x.1 (hSub x.2))
        (hBd _ (hεn_mem n) k le_rfl y.1 (hSub y.2))).trans_eq (two_mul _).symm)⟩⟩
  let A : Set (BoundedContinuousFunction J ℝ) := Set.range pack
  have hCompCl : IsCompact (closure A) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A
    · rintro f x ⟨n, rfl⟩
      exact abs_le.mp (hBd _ (hεn_mem n) k le_rfl x.1 (hSub x.2))
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      let δ₀ : ℝ := (ε / (M + 1)) ^ 2
      have hδ₀ : 0 < δ₀ := by positivity
      refine ⟨δ₀, hδ₀, fun y hy ⟨_, ⟨n, rfl⟩⟩ => ?_⟩
      change dist (iteratedDeriv k (f_eps (εn n)) x.1) (iteratedDeriv k (f_eps (εn n)) y.1) < ε
      rw [dist_comm, Real.dist_eq]
      have hLe := hHol _ (hεn_mem n) y.1 (hSub y.2) x.1 (hSub x.2)
      have hSq : dist y.1 x.1 ^ (1 / 2 : ℝ) ≤ ε / (M + 1) := by
        have hy' : dist y.1 x.1 < (ε / (M + 1)) ^ 2 := by
          simpa only [Subtype.dist_eq] using dist_comm x y ▸ hy
        calc
          dist y.1 x.1 ^ (1 / 2 : ℝ) ≤ ((ε / (M + 1)) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow dist_nonneg hy'.le (by norm_num)
          _ = ε / (M + 1) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      calc
        |iteratedDeriv k (f_eps (εn n)) y.1 - iteratedDeriv k (f_eps (εn n)) x.1|
            ≤ M * dist y.1 x.1 ^ (1 / 2 : ℝ) := hLe
        _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hSq hM
        _ < (M + 1) * (ε / (M + 1)) := by
            refine mul_lt_mul_of_pos_right (lt_add_one M) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
  have hSeq := hCompCl.isSeqCompact (fun n => subset_closure ⟨n, rfl⟩)
  obtain ⟨Gk, _, φ, hφ_mono, hφ_lim⟩ := hSeq
  let g_lim : ℝ → ℝ := fun x => if hx : x ∈ J then Gk ⟨x, hx⟩ else 0
  have hUnif_k : TendstoUniformlyOn (fun m x => iteratedDeriv k (f_eps (εn (φ m))) x) g_lim
      atTop (Ioo a' b') := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hφ_lim
    obtain ⟨N, hN⟩ := hφ_lim ε hε
    refine eventually_atTop.2 ⟨N, fun m hm x hx => ?_⟩
    have hxJ : x ∈ J := Ioo_subset_Icc_self hx
    have hDist := (BoundedContinuousFunction.dist_coe_le_dist ⟨x, hxJ⟩).trans_lt (hN m hm)
    dsimp only [g_lim, pack]
    split_ifs
    rw [dist_comm]
    exact hDist
  have hDeriv_top : ∀ z ∈ Ioo a' b', HasDerivAt (iteratedDeriv (k - 1) f) (g_lim z) z := by
    intro z hz
    refine hasDerivAt_of_tendstoUniformlyOn
      (f := fun m => iteratedDeriv (k - 1) (f_eps (εn (φ m)))) isOpen_Ioo hUnif_k ?_
      (fun x hx => ?_) hz
    · refine Eventually.of_forall fun m x hx => ?_
      rw [show k = (k - 1) + 1 by omega, iteratedDeriv_succ]
      exact (hDiff_n (φ m) (k - 1) (by omega) x (hSub (Ioo_subset_Icc_self hx))).hasDerivAt
    · exact (hLim_top x hx).comp hφ_mono.tendsto_atTop
  have hTop_eq : ∀ z ∈ Ioo a' b', iteratedDeriv k f z = g_lim z := fun z hz => by
    rw [show k = (k - 1) + 1 by omega, iteratedDeriv_succ]
    exact (hDeriv_top z hz).deriv
  have hCont_k : ContinuousOn (iteratedDeriv k f) (Ioo a' b') := by
    have hCg : ContinuousOn g_lim (Ioo a' b') := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (Ioo a' b').domRestrict g_lim =
          fun x : Ioo a' b' => Gk ⟨x.1, Ioo_subset_Icc_self x.2⟩ := by
        ext x
        change (if hx : x.1 ∈ J then Gk ⟨x.1, hx⟩ else 0) = Gk ⟨x.1, Ioo_subset_Icc_self x.2⟩
        split_ifs with hxJ'
        · rfl
        · exact (hxJ' (Ioo_subset_Icc_self x.2)).elim
      rw [hEq]
      exact Gk.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
    exact hCg.congr fun z hz => hTop_eq z hz
  have hCd_up : ∀ m : ℕ, m ≤ k → ContDiffOn ℝ m (iteratedDeriv (k - m) f) (Ioo a' b') := by
    intro m hm
    induction m with
    | zero =>
      simpa only [Nat.sub_zero, Nat.cast_zero] using contDiffOn_zero.mpr hCont_k
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have hStep_diff : ∀ z ∈ Ioo a' b', DifferentiableAt ℝ (iteratedDeriv (k - (m + 1)) f) z := by
        intro z hz
        rcases eq_or_lt_of_le (show k - (m + 1) ≤ k - 1 by omega) with hEq | hLt
        · rw [hEq]
          exact (hDeriv_top z hz).differentiableAt
        · exact hDiff_lower (k - (m + 1)) hLt z hz
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun z hz => (hStep_diff z hz).differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
      refine (ih hm_le).congr fun z hz => ?_
      rw [← iteratedDeriv_succ, show k - (m + 1) + 1 = k - m by omega]
  have hCd_f : ContDiffOn ℝ k f (Ioo a' b') := by
    simpa only [Nat.sub_self, iteratedDeriv_zero] using hCd_up k le_rfl
  refine ⟨hCd_f, fun i hi z hz => ?_, fun z hz w hw => ?_⟩
  · by_cases hik : i = k
    · subst hik
      have hLimZ : Tendsto (fun m => iteratedDeriv i (f_eps (εn (φ m))) z) atTop
          (𝓝 (iteratedDeriv i f z)) := by
        rw [hTop_eq z hz]
        exact hUnif_k.tendsto_at hz
      have hAbs : Tendsto (fun m => |iteratedDeriv i (f_eps (εn (φ m))) z|) atTop
          (𝓝 |iteratedDeriv i f z|) := continuous_abs.continuousAt.tendsto.comp hLimZ
      exact le_of_tendsto hAbs (Eventually.of_forall fun m =>
        hBd _ (hεn_mem (φ m)) i le_rfl z (hSub (Ioo_subset_Icc_self hz)))
    · obtain ⟨hLim_i, _⟩ := hLower i (by omega)
      have hAbs : Tendsto (fun n => |iteratedDeriv i (f_eps (εn n)) z|) atTop
          (𝓝 |iteratedDeriv i f z|) := continuous_abs.continuousAt.tendsto.comp (hLim_i z hz)
      exact le_of_tendsto hAbs (Eventually.of_forall fun n =>
        hBd _ (hεn_mem n) i hi z (hSub (Ioo_subset_Icc_self hz)))
  · have hLimZ := hUnif_k.tendsto_at hz
    have hLimW := hUnif_k.tendsto_at hw
    rw [← hTop_eq z hz] at hLimZ
    rw [← hTop_eq w hw] at hLimW
    have hAbs := continuous_abs.continuousAt.tendsto.comp (hLimZ.sub hLimW)
    exact le_of_tendsto hAbs (Eventually.of_forall fun m =>
      hHol _ (hεn_mem (φ m)) z (hSub (Ioo_subset_Icc_self hz)) w (hSub (Ioo_subset_Icc_self hw)))

private lemma weakDerivative_of_contDiffOn {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {u : Cartesian → Cartesian} (hu : ContDiffOn ℝ 1 u Ω) :
    WeakDerivative volume Ω u (fderiv ℝ u) := by
  intro e ψ hψ hK hSupp
  have hDiffΩ : DifferentiableOn ℝ u Ω := hu.differentiableOn one_ne_zero
  have hDiffΨ : Differentiable ℝ ψ := (hψ.of_le (by norm_num)).differentiable one_ne_zero
  have hC1Ψ : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  obtain ⟨R, hR⟩ := hK.isCompact.isBounded.subset_ball (0 : Cartesian)
  have hCoord (j : Fin 3) :
      ∫ y in Ω, fderiv ℝ ψ y e * u y j = -∫ y in Ω, ψ y * (fderiv ℝ u y e) j := by
    let g : Cartesian → ℝ := fun y => ψ y * u y j
    let W : Cartesian → Cartesian := fun y => g y • e
    have hG_cd : ContDiff ℝ 1 g := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ Ω
      · have huAt : ContDiffAt ℝ 1 u y := hu.contDiffAt (hΩ.mem_nhds hy)
        exact hC1Ψ.contDiffAt.mul (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff (n := (1 : ℕ))).contDiffAt.comp y huAt)
      · have hyT : y ∉ tsupport ψ := fun hIn => hy (hSupp hIn)
        have hEv : g =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hyT] with z hz
          simp [g, image_eq_zero_of_notMem_tsupport hz]
        exact contDiffAt_const.congr_of_eventuallyEq hEv
    have hW1 : ContDiff ℝ 1 W := hG_cd.smul contDiff_const
    have hWSupp : ∀ y ∉ Metric.ball (0 : Cartesian) R, W y = 0 := by
      intro y hy
      have hyT : y ∉ tsupport ψ := fun hIn => hy (hR hIn)
      have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyT
      simp [W, g, hψ0]
    have hDivZero := S07.Lemma02ClassicalWeak.integral_divergenceOf_eq_zero_of_compactSupport hW1 hWSupp
    have hDiffG : Differentiable ℝ g := hG_cd.differentiable one_ne_zero
    have hDivW (y : Cartesian) : divergenceOf (fderiv ℝ W y) = fderiv ℝ g y e := by
      have hFDW : fderiv ℝ W y = (fderiv ℝ g y).smulRight e :=
        ((hDiffG y).hasFDerivAt.smul_const e).fderiv
      rw [divergenceOf, hFDW]
      simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
      have hDecomp : e = ∑ i : Fin 3, e i • EuclideanSpace.single i (1 : ℝ) := by
        simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e).symm
      conv_rhs => rw [hDecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hZeroG : (∫ y : Cartesian, fderiv ℝ g y e) = 0 := by
      simpa only [hDivW] using hDivZero
    have hZeroOn : (∫ y in Ω, fderiv ℝ g y e) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero ?_, hZeroG]
      intro y hy
      have hyT : y ∉ tsupport ψ := fun hIn => hy (hSupp hIn)
      have hEv : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hyT] with z hz
        simp [g, image_eq_zero_of_notMem_tsupport hz]
      simp [hEv.fderiv_eq]
    have hDerivG (y : Cartesian) : y ∈ Ω →
        fderiv ℝ g y e = fderiv ℝ ψ y e * u y j + ψ y * (fderiv ℝ u y e) j := fun hy => by
      have h1 : HasFDerivAt ψ (fderiv ℝ ψ y) y := (hDiffΨ y).hasFDerivAt
      have hDuAt : DifferentiableAt ℝ u y := hDiffΩ.differentiableAt (hΩ.mem_nhds hy)
      have h2 : HasFDerivAt (fun z => (u z) j)
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).comp (fderiv ℝ u y)) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt.comp y hDuAt.hasFDerivAt
      have hMul : fderiv ℝ (fun z => ψ z * (u z) j) y =
          ψ y • ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).comp (fderiv ℝ u y)) +
            (u y j) • fderiv ℝ ψ y :=
        (h1.mul h2).fderiv
      change fderiv ℝ (fun z => ψ z * (u z) j) y e = _
      rw [hMul, add_comm]
      simp [mul_comm]
    have hInt1 : IntegrableOn (fun y => fderiv ℝ ψ y e * u y j) Ω volume := by
      have hContOn : ContinuousOn (fun y => fderiv ℝ ψ y e * u y j) (tsupport ψ) :=
        (((hC1Ψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.mul
          ((PiLp.continuous_apply 2 _ j).comp_continuousOn (hu.continuousOn.mono hSupp)))
      have hComp : IntegrableOn (fun y => fderiv ℝ ψ y e * u y j) (tsupport ψ) volume :=
        hContOn.integrableOn_compact hK.isCompact
      have hZero : ∀ y ∈ (tsupport ψ)ᶜ, fderiv ℝ ψ y e * u y j = 0 := fun y hy => by
        have hEv : ψ =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        simp [hEv.fderiv_eq]
      have hIntCompl : IntegrableOn (fun y => fderiv ℝ ψ y e * u y j) (tsupport ψ)ᶜ volume :=
        (integrableOn_zero (μ := volume) (s := (tsupport ψ)ᶜ)).congr_fun
          (fun y hy => (hZero y hy).symm) (isClosed_tsupport ψ).isOpen_compl.measurableSet
      exact (hComp.union hIntCompl).mono_set (by simp)
    have hInt2 : IntegrableOn (fun y => ψ y * (fderiv ℝ u y e) j) Ω volume := by
      have hDuCont : ContinuousOn (fderiv ℝ u) Ω := by
        have h1 : ContinuousOn (fderivWithin ℝ u Ω) Ω :=
          hu.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl
        exact h1.congr fun y hy => (fderivWithin_of_isOpen hΩ hy).symm
      have hContOn : ContinuousOn (fun y => ψ y * (fderiv ℝ u y e) j) (tsupport ψ) :=
        (hDiffΨ.continuous.continuousOn.mul
          ((PiLp.continuous_apply 2 _ j).comp_continuousOn
            ((hDuCont.mono hSupp).clm_apply continuousOn_const)))
      have hComp : IntegrableOn (fun y => ψ y * (fderiv ℝ u y e) j) (tsupport ψ) volume :=
        hContOn.integrableOn_compact hK.isCompact
      have hZero : ∀ y ∈ (tsupport ψ)ᶜ, ψ y * (fderiv ℝ u y e) j = 0 := fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport hy]
      have hIntCompl : IntegrableOn (fun y => ψ y * (fderiv ℝ u y e) j) (tsupport ψ)ᶜ volume :=
        (integrableOn_zero (μ := volume) (s := (tsupport ψ)ᶜ)).congr_fun
          (fun y hy => (hZero y hy).symm) (isClosed_tsupport ψ).isOpen_compl.measurableSet
      exact (hComp.union hIntCompl).mono_set (by simp)
    have hIntAdd : (∫ y in Ω, fderiv ℝ ψ y e * u y j) + ∫ y in Ω, ψ y * (fderiv ℝ u y e) j = 0 := by
      rw [← integral_add hInt1 hInt2]
      calc
        ∫ y in Ω, (fderiv ℝ ψ y e * u y j + ψ y * (fderiv ℝ u y e) j)
            = ∫ y in Ω, fderiv ℝ g y e := setIntegral_congr_fun hΩ.measurableSet
                fun y hy => (hDerivG y hy).symm
        _ = 0 := hZeroOn
    linarith
  have hIntVec1 : IntegrableOn (fun y => fderiv ℝ ψ y e • u y) Ω volume := by
    have hContOn : ContinuousOn (fun y => fderiv ℝ ψ y e • u y) (tsupport ψ) :=
      ((hC1Ψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.smul
        (hu.continuousOn.mono hSupp)
    have hComp : IntegrableOn (fun y => fderiv ℝ ψ y e • u y) (tsupport ψ) volume :=
      hContOn.integrableOn_compact hK.isCompact
    have hZero : ∀ y ∈ (tsupport ψ)ᶜ, fderiv ℝ ψ y e • u y = 0 := fun y hy => by
      have hEv : ψ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      simp [hEv.fderiv_eq]
    have hIntCompl : IntegrableOn (fun y => fderiv ℝ ψ y e • u y) (tsupport ψ)ᶜ volume :=
      (integrableOn_zero (μ := volume) (s := (tsupport ψ)ᶜ)).congr_fun
        (fun y hy => (hZero y hy).symm) (isClosed_tsupport ψ).isOpen_compl.measurableSet
    exact (hComp.union hIntCompl).mono_set (by simp)
  have hIntVec2 : IntegrableOn (fun y => ψ y • fderiv ℝ u y e) Ω volume := by
    have hDuCont : ContinuousOn (fderiv ℝ u) Ω :=
      (hu.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl).congr
        fun y hy => (fderivWithin_of_isOpen hΩ hy).symm
    have hContOn : ContinuousOn (fun y => ψ y • fderiv ℝ u y e) (tsupport ψ) :=
      hDiffΨ.continuous.continuousOn.smul ((hDuCont.mono hSupp).clm_apply continuousOn_const)
    have hComp : IntegrableOn (fun y => ψ y • fderiv ℝ u y e) (tsupport ψ) volume :=
      hContOn.integrableOn_compact hK.isCompact
    have hZero : ∀ y ∈ (tsupport ψ)ᶜ, ψ y • fderiv ℝ u y e = 0 := fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy]
    have hIntCompl : IntegrableOn (fun y => ψ y • fderiv ℝ u y e) (tsupport ψ)ᶜ volume :=
      (integrableOn_zero (μ := volume) (s := (tsupport ψ)ᶜ)).congr_fun
        (fun y hy => (hZero y hy).symm) (isClosed_tsupport ψ).isOpen_compl.measurableSet
    exact (hComp.union hIntCompl).mono_set (by simp)
  ext j
  have hL1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).integral_comp_comm hIntVec1
  have hL2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).integral_comp_comm hIntVec2
  have hEq1 : (fun x => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) (fderiv ℝ ψ x e • u x)) =
      fun x => fderiv ℝ ψ x e * (u x).ofLp j := funext fun _ => rfl
  have hEq2 : (fun x => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) (ψ x • fderiv ℝ u x e)) =
      fun x => ψ x * ((fderiv ℝ u x) e).ofLp j := funext fun _ => rfl
  rw [hEq1] at hL1
  rw [hEq2] at hL2
  change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) (∫ y in Ω, fderiv ℝ ψ y e • u y) =
    -(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) (∫ y in Ω, ψ y • fderiv ℝ u y e)
  rw [← hL1, ← hL2]
  exact hCoord j

private lemma memLp_two_of_compact_superset {E : Type*} [NormedAddCommGroup E]
    {Q K : Set Cartesian} (hQ_meas : MeasurableSet Q) (hQK : Q ⊆ K) (hK : IsCompact K)
    {c : Cartesian} {R : ℝ} (hQB : Q ⊆ Metric.ball c R)
    {g f : Cartesian → E} (hg : ContinuousOn g K) (hf_eq : EqOn f g Q) :
    MemLp f 2 (volume.restrict Q) := by
  have hMeas : AEStronglyMeasurable f (volume.restrict Q) :=
    ((hg.mono hQK).congr hf_eq).aestronglyMeasurable hQ_meas
  have hFin : volume Q < ⊤ := (measure_mono hQB).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hFin⟩
  rcases hK.exists_bound_of_continuousOn hg with ⟨C, hC⟩
  refine MemLp.of_bound hMeas C ?_
  filter_upwards [ae_restrict_mem hQ_meas] with x hx
  rw [hf_eq hx]
  exact hC x (hQK hx)

private lemma stress_sub_linear (η p₁ p₂ : ℝ) (G₁ G₂ : Tensor) :
    stress η (p₁ - p₂) (G₁ - G₂) = stress η p₁ G₁ - stress η p₂ G₂ := by
  ext v i
  simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub,
    sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

private lemma localWeakSolution_diff_on_agree_ball {L : ℝ} [Fact (0 < L)]
    {h₁ h₂ : AddCircle L → ℝ}
    (hh₁ : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L h₁))
    (hh₂ : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L h₂))
    (hp₁ : ∀ z : AddCircle L, 0 < h₁ z) (hp₂ : ∀ z : AddCircle L, 0 < h₂ z)
    {u₁ u₂ : Velocity L} {π₁ π₂ : Pressure L}
    (hS₁ : ClassicalStokes 1 1 h₁ u₁ π₁) (hS₂ : ClassicalStokes 1 1 h₂ u₂ π₂)
    {z₀' R₀ c₁ c₂ : ℝ} (hc₁₂ : c₁ ≤ c₂)
    (hAgree : ∀ z ∈ Icc c₁ c₂, liftCircle L h₁ z = liftCircle L h₂ z)
    (hBallZ : ∀ x ∈ Metric.closedBall (tubeWallPoint L h₂ !₂[0, z₀']) R₀, x 2 ∈ Ioo c₁ c₂)
    {wall : (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ}
    (hWallZero : ∀ ψ : Cartesian → Cartesian, wall 0 ψ = 0) :
    LocalWeakSolution 1
      (liftedTube h₂ ∩ Metric.ball (tubeWallPoint L h₂ !₂[0, z₀']) R₀)
      (Metric.ball (tubeWallPoint L h₂ !₂[0, z₀']) R₀)
      wall
      (fun x => liftField L u₁ x - liftField L u₂ x)
      (fderiv ℝ (fun x => liftField L u₁ x - liftField L u₂ x))
      (fun x => liftField L π₁ x - liftField L π₂ x)
      0 0 0 0 := by
  have hL : 0 < L := Fact.out
  let c' := tubeWallPoint L h₂ !₂[0, z₀']
  let Q := liftedTube h₂ ∩ Metric.ball c' R₀
  have hCont₁ : Continuous (liftCircle L h₁) := hh₁.continuous
  have hCont₂ : Continuous (liftCircle L h₂) := hh₂.continuous
  have hc_add₁ : Continuous h₁ := continuous_coinduced_dom.mpr hCont₁
  have hc_add₂ : Continuous h₂ := continuous_coinduced_dom.mpr hCont₂
  have hOpen₁ : IsOpen (liftedTube h₁) := isOpen_liftedTube hc_add₁
  have hOpen₂ : IsOpen (liftedTube h₂) := isOpen_liftedTube hc_add₂
  have hOpenQ : IsOpen Q := hOpen₂.inter Metric.isOpen_ball
  have hClosed₁ : IsClosed (liftedClosedTube h₁) :=
    isClosed_closure.preimage (continuous_periodicProjection L)
  have hClosed₂ : IsClosed (liftedClosedTube h₂) :=
    isClosed_closure.preimage (continuous_periodicProjection L)
  have hTubeEqCl : ∀ x ∈ Metric.closedBall c' R₀, x ∈ liftedClosedTube h₁ ↔ x ∈ liftedClosedTube h₂ := by
    intro x hx
    have hz := hAgree (x 2) (Ioo_subset_Icc_self (hBallZ x hx))
    rw [S05.Prop01ScreenedIdentity.mem_liftedClosedTube_iff_transverse hc_add₁ hp₁,
      S05.Prop01ScreenedIdentity.mem_liftedClosedTube_iff_transverse hc_add₂ hp₂, hz]
  have hTubeEq : ∀ x ∈ Metric.closedBall c' R₀, x ∈ liftedTube h₁ ↔ x ∈ liftedTube h₂ := by
    intro x hx
    have hz := hAgree (x 2) (Ioo_subset_Icc_self (hBallZ x hx))
    rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp₁,
      S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp₂, hz]
  have hQ_sub₁ : Q ⊆ liftedTube h₁ := fun x hx => (hTubeEq x (Metric.ball_subset_closedBall hx.2)).mpr hx.1
  have hQ_sub₂ : Q ⊆ liftedTube h₂ := Set.inter_subset_left
  let K_cl : Set Cartesian := liftedClosedTube h₂ ∩ Metric.closedBall c' R₀
  have hK_cl : IsCompact K_cl := (isCompact_closedBall c' R₀).inter_left hClosed₂
  have hQ_subK : Q ⊆ K_cl := fun _ hx => ⟨subset_closure hx.1, Metric.ball_subset_closedBall hx.2⟩
  have hK_sub₁ : K_cl ⊆ liftedClosedTube h₁ := fun x hx => (hTubeEqCl x hx.2).mpr hx.1
  let v₁ := liftField L u₁
  let v₂ := liftField L u₂
  let p₁ := liftField L π₁
  let p₂ := liftField L π₂
  let v_diff : Cartesian → Cartesian := fun x => v₁ x - v₂ x
  let p_diff : Cartesian → ℝ := fun x => p₁ x - p₂ x
  have hv₁_cdQ : ContDiffOn ℝ 2 v₁ Q := hS₁.velocityInterior.mono hQ_sub₁
  have hv₂_cdQ : ContDiffOn ℝ 2 v₂ Q := hS₂.velocityInterior.mono hQ_sub₂
  have hv_cdQ : ContDiffOn ℝ 2 v_diff Q := hv₁_cdQ.sub hv₂_cdQ
  have hMemV : MemLp v_diff 2 (volume.restrict Q) :=
    memLp_two_of_compact_superset hOpenQ.measurableSet hQ_subK hK_cl Set.inter_subset_right
      ((hS₁.velocityClosure.continuousOn.mono hK_sub₁).sub
        (hS₂.velocityClosure.continuousOn.mono Set.inter_subset_left))
      (fun _ _ => rfl)
  have hMemP : MemLp p_diff 2 (volume.restrict Q) :=
    memLp_two_of_compact_superset hOpenQ.measurableSet hQ_subK hK_cl Set.inter_subset_right
      ((hS₁.pressureClosure.mono hK_sub₁).sub
        (hS₂.pressureClosure.mono Set.inter_subset_left))
      (fun _ _ => rfl)
  have hUniqueCl₁ : UniqueDiffOn ℝ (liftedClosedTube h₁) :=
    uniqueDiffOn_liftedClosedTube hc_add₁ hp₁
      ((hh₁.of_le (by norm_num)).differentiable one_ne_zero)
  have hUniqueCl₂ : UniqueDiffOn ℝ (liftedClosedTube h₂) :=
    uniqueDiffOn_liftedClosedTube hc_add₂ hp₂
      ((hh₂.of_le (by norm_num)).differentiable one_ne_zero)
  let G_cl : Cartesian → Tensor := fun x =>
    fderivWithin ℝ v₁ (liftedClosedTube h₁) x - fderivWithin ℝ v₂ (liftedClosedTube h₂) x
  have hG_cl_cont : ContinuousOn G_cl K_cl :=
    ((hS₁.velocityClosure.continuousOn_fderivWithin hUniqueCl₁ le_rfl).mono hK_sub₁).sub
      ((hS₂.velocityClosure.continuousOn_fderivWithin hUniqueCl₂ le_rfl).mono Set.inter_subset_left)
  have hSubCl₁ : liftedTube h₁ ⊆ liftedClosedTube h₁ := fun _ hy => subset_closure hy
  have hSubCl₂ : liftedTube h₂ ⊆ liftedClosedTube h₂ := fun _ hy => subset_closure hy
  have hGrad_eq : ∀ x ∈ Q, fderiv ℝ v_diff x = G_cl x := fun x hx => by
    have hx₁ : x ∈ liftedTube h₁ := hQ_sub₁ hx
    have hx₂ : x ∈ liftedTube h₂ := hQ_sub₂ hx
    have hD₁ : DifferentiableAt ℝ v₁ x :=
      (hS₁.velocityInterior.differentiableOn (by norm_num)).differentiableAt (hOpen₁.mem_nhds hx₁)
    have hD₂ : DifferentiableAt ℝ v₂ x :=
      (hS₂.velocityInterior.differentiableOn (by norm_num)).differentiableAt (hOpen₂.mem_nhds hx₂)
    have hFw₁ : fderivWithin ℝ v₁ (liftedClosedTube h₁) x = fderiv ℝ v₁ x := by
      rw [← fderivWithin_subset hSubCl₁ (hOpen₁.uniqueDiffWithinAt hx₁)
        (hS₁.velocityClosure.differentiableOn one_ne_zero _ (hSubCl₁ hx₁)),
        fderivWithin_of_isOpen hOpen₁ hx₁]
    have hFw₂ : fderivWithin ℝ v₂ (liftedClosedTube h₂) x = fderiv ℝ v₂ x := by
      rw [← fderivWithin_subset hSubCl₂ (hOpen₂.uniqueDiffWithinAt hx₂)
        (hS₂.velocityClosure.differentiableOn one_ne_zero _ (hSubCl₂ hx₂)),
        fderivWithin_of_isOpen hOpen₂ hx₂]
    have hSubEq : (fun y => v₁ y - v₂ y) = v₁ - v₂ := rfl
    change fderiv ℝ (fun y => v₁ y - v₂ y) x = _
    dsimp only [G_cl]
    rw [hSubEq, fderiv_sub hD₁ hD₂, hFw₁, hFw₂]
  have hMemG : MemLp (fderiv ℝ v_diff) 2 (volume.restrict Q) :=
    memLp_two_of_compact_superset hOpenQ.measurableSet hQ_subK hK_cl Set.inter_subset_right
      hG_cl_cont hGrad_eq
  have hWeakG : WeakDerivative volume Q v_diff (fderiv ℝ v_diff) :=
    weakDerivative_of_contDiffOn hOpenQ (hv_cdQ.of_le (by norm_num))
  have hDiv : ∀ᵐ x ∂(volume.restrict Q), divergenceOf (fderiv ℝ v_diff x) = (0 : ℝ) := by
    filter_upwards [ae_restrict_mem hOpenQ.measurableSet] with x hx
    have hx₁ : x ∈ liftedTube h₁ := hQ_sub₁ hx
    have hx₂ : x ∈ liftedTube h₂ := hQ_sub₂ hx
    have hD₁ : DifferentiableAt ℝ v₁ x :=
      (hS₁.velocityInterior.differentiableOn (by norm_num)).differentiableAt (hOpen₁.mem_nhds hx₁)
    have hD₂ : DifferentiableAt ℝ v₂ x :=
      (hS₂.velocityInterior.differentiableOn (by norm_num)).differentiableAt (hOpen₂.mem_nhds hx₂)
    have h1 := hS₁.incompressible x hx₁
    have h2 := hS₂.incompressible x hx₂
    rw [fderivWithin_of_isOpen hOpen₁ hx₁] at h1
    rw [fderivWithin_of_isOpen hOpen₂ hx₂] at h2
    have hSubEq : (fun y => v₁ y - v₂ y) = v₁ - v₂ := rfl
    change divergenceOf (fderiv ℝ (fun y => v₁ y - v₂ y) x) = 0
    rw [hSubEq, fderiv_sub hD₁ hD₂]
    simp only [divergenceOf, sub_apply, PiLp.sub_apply,
      Finset.sum_sub_distrib] at h1 h2 ⊢
    linarith only [h1, h2]
  refine ⟨hMemV, hMemG, hMemP, hWeakG, hDiv, fun ψ hψ _hψ_supp hψ_ball => ?_⟩
  have hψ_vanish₁ : ∀ x ∈ liftedClosedTube h₁, x 2 ∉ Ioo c₁ c₂ → ψ x = 0 := fun x _ hx2 =>
    image_eq_zero_of_notMem_tsupport fun hIn => hx2 (hBallZ x (Metric.ball_subset_closedBall (hψ_ball hIn)))
  have hψ_vanish₂ : ∀ x ∈ liftedClosedTube h₂, x 2 ∉ Ioo c₁ c₂ → ψ x = 0 := fun x _ hx2 =>
    image_eq_zero_of_notMem_tsupport fun hIn => hx2 (hBallZ x (Metric.ball_subset_closedBall (hψ_ball hIn)))
  have hMom₁ : ∀ x ∈ liftedTube h₁,
      -InnerProductSpace.laplacianWithin v₁ (liftedTube h₁) x +
        gradientWithin p₁ (liftedTube h₁) x = (0 : Cartesian) := fun x hx => by
    simpa only [one_smul, neg_smul] using hS₁.momentum x hx
  have hMom₂ : ∀ x ∈ liftedTube h₂,
      -InnerProductSpace.laplacianWithin v₂ (liftedTube h₂) x +
        gradientWithin p₂ (liftedTube h₂) x = (0 : Cartesian) := fun x hx => by
    simpa only [one_smul, neg_smul] using hS₂.momentum x hx
  let g₁ : Cartesian → Cartesian := fun x =>
    (-1 * curvature h₁ (x 2)) • outwardNormal h₁ (periodicProjection L x).1 (x 2)
  let g₂ : Cartesian → Cartesian := fun x =>
    (-1 * curvature h₂ (x 2)) • outwardNormal h₂ (periodicProjection L x).1 (x 2)
  have hDerivEq : ∀ z ∈ Ioo c₁ c₂,
      deriv (liftCircle L h₁) z = deriv (liftCircle L h₂) z := fun z hz =>
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz)
      fun w hw => hAgree w (Ioo_subset_Icc_self hw)).deriv_eq
  have hDeriv2Eq : ∀ z ∈ Ioo c₁ c₂,
      deriv (deriv (liftCircle L h₁)) z = deriv (deriv (liftCircle L h₂)) z := fun z hz =>
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) hDerivEq).deriv_eq
  have hCurvCont : ∀ {h : AddCircle L → ℝ}, ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L h) →
      (∀ z : AddCircle L, 0 < h z) →
      Continuous (fun q : ℝ × Real.Angle =>
        ((-1 * curvature h ((wallPoint (liftCircle L h) q.2 q.1) 2)) •
          outwardNormal h (periodicProjection L (wallPoint (liftCircle L h) q.2 q.1)).1
            ((wallPoint (liftCircle L h) q.2 q.1) 2))) := by
    intro h hh hp
    have hc1 : Continuous (liftCircle L h) := hh.continuous
    have hc2 : Continuous (deriv (liftCircle L h)) := hh.continuous_deriv (by simp)
    have hc3 : Continuous (deriv (deriv (liftCircle L h))) := by
      have := hh.continuous_iteratedDeriv 2 (by simp)
      simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using this
    have hWp : Continuous (fun q : ℝ × Real.Angle => wallPoint (liftCircle L h) q.2 q.1) :=
      AppB.Lemma01LateralMeasure.continuous_wallPoint hc1
    have hZ : Continuous (fun q : ℝ × Real.Angle => (wallPoint (liftCircle L h) q.2 q.1) 2) :=
      (PiLp.continuous_apply 2 _ 2).comp hWp
    have hProj : Continuous (fun q : ℝ × Real.Angle =>
        (periodicProjection L (wallPoint (liftCircle L h) q.2 q.1)).1) :=
      (continuous_periodicProjection L).fst.comp hWp
    have hHz_ne : ∀ z : ℝ, liftCircle L h z ≠ 0 := fun z => (hp (z : AddCircle L)).ne'
    have hNF_cont : Continuous (fun z : ℝ => √(1 + deriv (liftCircle L h) z ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add (hc2.pow 2))
    have hNF_ne : ∀ z : ℝ, √(1 + deriv (liftCircle L h) z ^ 2) ≠ 0 := fun z =>
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hCurv_cont : Continuous (curvature h) := by
      refine Continuous.sub ?_ ?_
      · exact continuous_const.div (hc1.mul hNF_cont) fun z => mul_ne_zero (hHz_ne z) (hNF_ne z)
      · exact hc3.div (hNF_cont.pow 3) fun z => pow_ne_zero 3 (hNF_ne z)
    have hOut_cont : Continuous (fun q : ℝ × Real.Angle =>
        outwardNormal h (periodicProjection L (wallPoint (liftCircle L h) q.2 q.1)).1
          ((wallPoint (liftCircle L h) q.2 q.1) 2)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (((PiLp.continuous_apply 2 _ 0).comp hProj).div (hc1.comp hZ)
          fun q => hHz_ne _).div (hNF_cont.comp hZ) fun q => hNF_ne _
      · exact (((PiLp.continuous_apply 2 _ 1).comp hProj).div (hc1.comp hZ)
          fun q => hHz_ne _).div (hNF_cont.comp hZ) fun q => hNF_ne _
      · exact (hc2.comp hZ).neg.div (hNF_cont.comp hZ) fun q => hNF_ne _
    exact (continuous_const.mul (hCurv_cont.comp hZ)).smul hOut_cont
  have hg₁_cont : ContinuousOn (fun q : ℝ × Real.Angle => g₁ (wallPoint (liftCircle L h₁) q.2 q.1)) univ :=
    (hCurvCont hh₁ hp₁).continuousOn
  have hg₂_cont : ContinuousOn (fun q : ℝ × Real.Angle => g₂ (wallPoint (liftCircle L h₂) q.2 q.1)) univ :=
    (hCurvCont hh₂ hp₂).continuousOn
  have hTr₁ : ∀ x ∈ liftedSurface h₁,
      stress 1 (p₁ x) (fderivWithin ℝ v₁ (liftedClosedTube h₁) x)
        (outwardNormal h₁ (periodicProjection L x).1 (x 2)) = g₁ x := fun x hx => by
    simpa only [g₁, neg_one_mul] using hS₁.traction x hx
  have hTr₂ : ∀ x ∈ liftedSurface h₂,
      stress 1 (p₂ x) (fderivWithin ℝ v₂ (liftedClosedTube h₂) x)
        (outwardNormal h₂ (periodicProjection L x).1 (x 2)) = g₂ x := fun x hx => by
    simpa only [g₂, neg_one_mul] using hS₂.traction x hx
  have hIBP₁ := stress_ibp_on_volumeCut (hh₁.of_le (by norm_num)) hp₁ hS₁.velocityInterior
    hS₁.velocityClosure hS₁.pressureInterior hS₁.pressureClosure continuousOn_const
    hMom₁ hS₁.incompressible hg₁_cont hTr₁ hc₁₂ (hψ.of_le (by norm_num)).contDiffOn hψ_vanish₁
  have hIBP₂ := stress_ibp_on_volumeCut (hh₂.of_le (by norm_num)) hp₂ hS₂.velocityInterior
    hS₂.velocityClosure hS₂.pressureInterior hS₂.pressureClosure continuousOn_const
    hMom₂ hS₂.incompressible hg₂_cont hTr₂ hc₁₂ (hψ.of_le (by norm_num)).contDiffOn hψ_vanish₂
  have hWallMeasEq :
      (globalWallMeasure (liftCircle L h₁)).restrict (Ioo c₁ c₂ ×ˢ univ) =
        (globalWallMeasure (liftCircle L h₂)).restrict (Ioo c₁ c₂ ×ˢ univ) := by
    unfold globalWallMeasure
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
      restrict_withDensity measurableSet_Ioo, restrict_withDensity measurableSet_Ioo]
    congr 1
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    dsimp only [AppB.Lemma01WeakSymmetry.lateralAreaDensity]
    rw [hAgree z (Ioo_subset_Icc_self hz), hDerivEq z hz]
  have hWallPtEq : ∀ q ∈ Ioo c₁ c₂ ×ˢ (univ : Set Real.Angle),
      wallPoint (liftCircle L h₁) q.2 q.1 = wallPoint (liftCircle L h₂) q.2 q.1 := by
    intro q hq
    simp only [wallPoint, meridianPoint, hAgree q.1 (Ioo_subset_Icc_self hq.1)]
  have hWallZ : ∀ (b : ℝ → ℝ) (q : ℝ × Real.Angle), (wallPoint b q.2 q.1) 2 = q.1 := fun b q =>
    AppB.Lemma01OrthogonalAction.rotation_axial q.2 (meridianPoint (b q.1) q.1)
  have hWallIntEq :
      (∫ q in Ioo c₁ c₂ ×ˢ univ,
        ⟪g₁ (wallPoint (liftCircle L h₁) q.2 q.1), ψ (wallPoint (liftCircle L h₁) q.2 q.1)⟫_ℝ
          ∂globalWallMeasure (liftCircle L h₁)) =
      (∫ q in Ioo c₁ c₂ ×ˢ univ,
        ⟪g₂ (wallPoint (liftCircle L h₂) q.2 q.1), ψ (wallPoint (liftCircle L h₂) q.2 q.1)⟫_ℝ
          ∂globalWallMeasure (liftCircle L h₂)) := by
    rw [hWallMeasEq]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq => ?_
    have hqIoo : q.1 ∈ Ioo c₁ c₂ := hq.1
    rw [hWallPtEq q hq]
    have hG_eq : g₁ (wallPoint (liftCircle L h₂) q.2 q.1) = g₂ (wallPoint (liftCircle L h₂) q.2 q.1) := by
      dsimp only [g₁, g₂]
      rw [hWallZ (liftCircle L h₂) q]
      have hCurv_eq : curvature h₁ q.1 = curvature h₂ q.1 := by
        simp only [curvature, hAgree q.1 (Ioo_subset_Icc_self hqIoo), hDerivEq q.1 hqIoo,
          hDeriv2Eq q.1 hqIoo]
      have hOut_eq : outwardNormal h₁ (periodicProjection L (wallPoint (liftCircle L h₂) q.2 q.1)).1 q.1 =
          outwardNormal h₂ (periodicProjection L (wallPoint (liftCircle L h₂) q.2 q.1)).1 q.1 := by
        simp only [outwardNormal, hAgree q.1 (Ioo_subset_Icc_self hqIoo), hDerivEq q.1 hqIoo]
      rw [hCurv_eq, hOut_eq]
    rw [hG_eq]
  have hBulkEq : ∀ {h : AddCircle L → ℝ} (hh : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L h))
      (hp : ∀ z : AddCircle L, 0 < h z)
      (hSubB : ∀ x ∈ Metric.ball c' R₀, x ∈ liftedTube h ↔ x ∈ Q)
      {u : Velocity L} (hu : ContDiffOn ℝ 2 (liftField L u) (liftedTube h)) {π : Pressure L},
      (∫ x in Q, frobeniusPairing (stress 1 (liftField L π x) (fderiv ℝ (liftField L u) x))
        (fderiv ℝ ψ x)) =
      ∫ x in volumeCut (liftCircle L h) (Ico c₁ c₂),
        frobeniusPairing (stress 1 (liftField L π x) (fderivWithin ℝ (liftField L u) (liftedTube h) x))
          (fderivWithin ℝ ψ (liftedTube h) x) := by
    intro h hh hp hSubB u hu π
    have hOpenU := isOpen_liftedTube (continuous_coinduced_dom.mpr hh.continuous)
    have hMeasVC : MeasurableSet (volumeCut (liftCircle L h) (Ico c₁ c₂)) :=
      measurableSet_rampSlab hh.continuous.measurable measurableSet_Ico
    rw [← integral_indicator hOpenQ.measurableSet, ← integral_indicator hMeasVC]
    congr 1
    ext x
    by_cases hxB : x ∈ Metric.ball c' R₀
    · have hAx : x 2 ∈ Ico c₁ c₂ := Ioo_subset_Ico_self (hBallZ x (Metric.ball_subset_closedBall hxB))
      have hMem1 : x ∈ Q ↔ x ∈ volumeCut (liftCircle L h) (Ico c₁ c₂) := by
        rw [← hSubB x hxB]
        change x ∈ liftedTube h ↔ x 2 ∈ Ico c₁ c₂ ∧ ‖WithLp.toLp 2 ![x 0, x 1]‖ < liftCircle L h (x 2)
        rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp]
        exact ⟨fun hN => ⟨hAx, hN⟩, fun hN => hN.2⟩
      by_cases hxQ : x ∈ Q
      · have hxVC : x ∈ volumeCut (liftCircle L h) (Ico c₁ c₂) := hMem1.mp hxQ
        have hxU : x ∈ liftedTube h := (hSubB x hxB).mpr hxQ
        simp only [Set.indicator_of_mem hxQ, Set.indicator_of_mem hxVC,
          fderivWithin_of_isOpen hOpenU hxU]
      · have hxVC : x ∉ volumeCut (liftCircle L h) (Ico c₁ c₂) := fun h => hxQ (hMem1.mpr h)
        simp only [Set.indicator_of_notMem hxQ, Set.indicator_of_notMem hxVC]
    · have hxQ : x ∉ Q := fun h => hxB h.2
      have hDψ0 : fderiv ℝ ψ x = 0 := by
        have hxT : x ∉ tsupport ψ := fun h => hxB (hψ_ball h)
        have hEv : ψ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hxT] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        simp [hEv.fderiv_eq]
      by_cases hxVC : x ∈ volumeCut (liftCircle L h) (Ico c₁ c₂)
      · have hxU : x ∈ liftedTube h := by
          rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp]
          exact hxVC.2
        simp only [Set.indicator_of_notMem hxQ, Set.indicator_of_mem hxVC,
          fderivWithin_of_isOpen hOpenU hxU, hDψ0]
        unfold frobeniusPairing
        simp
      · simp only [Set.indicator_of_notMem hxQ, Set.indicator_of_notMem hxVC]
  have hB₁ := hBulkEq hh₁ hp₁
    (fun x hx => ⟨fun h1 => ⟨(hTubeEq x (Metric.ball_subset_closedBall hx)).mp h1, hx⟩,
      fun hq => (hTubeEq x (Metric.ball_subset_closedBall hx)).mpr hq.1⟩)
    hS₁.velocityInterior (π := π₁)
  have hB₂ := hBulkEq hh₂ hp₂
    (fun x hx => ⟨fun h2 => ⟨h2, hx⟩, fun hq => hq.1⟩)
    hS₂.velocityInterior (π := π₂)
  have hDiffInt :
      (∫ x in Q, frobeniusPairing (stress 1 (p_diff x) (fderiv ℝ v_diff x) + (0 : Tensor)) (fderiv ℝ ψ x)) =
      (∫ x in Q, frobeniusPairing (stress 1 (p₁ x) (fderiv ℝ v₁ x)) (fderiv ℝ ψ x)) -
        ∫ x in Q, frobeniusPairing (stress 1 (p₂ x) (fderiv ℝ v₂ x)) (fderiv ℝ ψ x) := by
    have hDψ_cont : Continuous (fderiv ℝ ψ) := (hψ.of_le (by norm_num)).continuous_fderiv one_ne_zero
    have hInt_of_cont : ∀ {p : Cartesian → ℝ} {G G_cl : Cartesian → Tensor},
        ContinuousOn p K_cl → ContinuousOn G_cl K_cl → EqOn G G_cl Q →
        IntegrableOn (fun x => frobeniusPairing (stress 1 (p x) (G x)) (fderiv ℝ ψ x)) Q volume := by
      intro p G G_cl hpC hGC hEqG
      have hContCl : ContinuousOn
          (fun x => frobeniusPairing (stress 1 (p x) (G_cl x)) (fderiv ℝ ψ x)) K_cl := by
        unfold frobeniusPairing
        refine continuousOn_finsetSum Finset.univ fun j _ => ?_
        simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply,
          inner_add_left, inner_smul_left]
        refine ContinuousOn.add ?_ ?_
        · exact hpC.neg.mul (continuousOn_const.inner
            (hDψ_cont.continuousOn.clm_apply continuousOn_const))
        · refine continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.add ?_ ?_))
          · exact (hGC.clm_apply continuousOn_const).inner
              (hDψ_cont.continuousOn.clm_apply continuousOn_const)
          · exact ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hGC).clm_apply
              continuousOn_const).inner
              (hDψ_cont.continuousOn.clm_apply continuousOn_const)
      have hIntCl : IntegrableOn
          (fun x => frobeniusPairing (stress 1 (p x) (G_cl x)) (fderiv ℝ ψ x)) K_cl volume :=
        hContCl.integrableOn_compact hK_cl
      refine (hIntCl.mono_set hQ_subK).congr_fun (fun x hx => ?_) hOpenQ.measurableSet
      rw [hEqG hx]
    have hFw₁_cont : ContinuousOn (fderivWithin ℝ v₁ (liftedClosedTube h₁)) K_cl :=
      (hS₁.velocityClosure.continuousOn_fderivWithin hUniqueCl₁ le_rfl).mono hK_sub₁
    have hFw₂_cont : ContinuousOn (fderivWithin ℝ v₂ (liftedClosedTube h₂)) K_cl :=
      (hS₂.velocityClosure.continuousOn_fderivWithin hUniqueCl₂ le_rfl).mono Set.inter_subset_left
    have hFw₁_eq : EqOn (fderiv ℝ v₁) (fderivWithin ℝ v₁ (liftedClosedTube h₁)) Q := fun x hx => by
      have hx₁ := hQ_sub₁ hx
      rw [← fderivWithin_subset hSubCl₁ (hOpen₁.uniqueDiffWithinAt hx₁)
        (hS₁.velocityClosure.differentiableOn one_ne_zero _ (hSubCl₁ hx₁)),
        fderivWithin_of_isOpen hOpen₁ hx₁]
    have hFw₂_eq : EqOn (fderiv ℝ v₂) (fderivWithin ℝ v₂ (liftedClosedTube h₂)) Q := fun x hx => by
      have hx₂ := hQ_sub₂ hx
      rw [← fderivWithin_subset hSubCl₂ (hOpen₂.uniqueDiffWithinAt hx₂)
        (hS₂.velocityClosure.differentiableOn one_ne_zero _ (hSubCl₂ hx₂)),
        fderivWithin_of_isOpen hOpen₂ hx₂]
    have hInt₁ := hInt_of_cont (hS₁.pressureClosure.mono hK_sub₁) hFw₁_cont hFw₁_eq
    have hInt₂ := hInt_of_cont (hS₂.pressureClosure.mono Set.inter_subset_left) hFw₂_cont hFw₂_eq
    rw [← integral_sub hInt₁ hInt₂]
    refine setIntegral_congr_fun hOpenQ.measurableSet fun x hx => ?_
    have hD₁ : DifferentiableAt ℝ v₁ x :=
      (hS₁.velocityInterior.differentiableOn (by norm_num)).differentiableAt (hOpen₁.mem_nhds (hQ_sub₁ hx))
    have hD₂ : DifferentiableAt ℝ v₂ x :=
      (hS₂.velocityInterior.differentiableOn (by norm_num)).differentiableAt (hOpen₂.mem_nhds (hQ_sub₂ hx))
    have hD_sub : fderiv ℝ v_diff x = fderiv ℝ v₁ x - fderiv ℝ v₂ x := fderiv_sub hD₁ hD₂
    rw [add_zero, hD_sub, stress_sub_linear]
    dsimp only [p₁, p₂]
    simp only [frobeniusPairing, sub_apply, inner_sub_left, Finset.sum_sub_distrib]
  simp only [Pi.zero_apply]
  rw [hDiffInt, hB₁, hB₂, hIBP₁, hIBP₂]
  simp only [inner_zero_left, integral_zero, zero_add]
  rw [hWallIntEq, sub_self, hWallZero ψ]

private lemma closedPatchJets_cast_order {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k₁ k₂ : ℕ}
    (h : k₁ = k₂) (J : ClosedPatchJets U f k₁) {β B : ℝ} (hB : HolderBudget J β B) :
    ∃ J' : ClosedPatchJets U f k₂, HolderBudget J' β B := by
  subst h; exact ⟨J, hB⟩

private lemma localChart_cast_order {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j₁ j₂ : ℕ}
    {β K : ℝ} (h : j₁ = j₂) (χ : LocalChart U c R j₁ β K) :
    ∃ χ' : LocalChart U c R j₂ β K,
      χ'.wallPairing = χ.wallPairing ∧
      (∀ b k β' Bb, χ'.TractionData b k β' Bb ↔ χ.TractionData b k β' Bb) := by
  subst h; exact ⟨χ, rfl, fun _ _ _ _ => Iff.rfl⟩

private lemma closedPatchJets_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f g : E → F} {k : ℕ} {β B : ℝ}
    (hEq : f = g) (J : ClosedPatchJets U f k) (hB : HolderBudget J β B) :
    ∃ J' : ClosedPatchJets U g k, HolderBudget J' β B := by
  subst hEq
  exact ⟨J, hB⟩

private lemma affine_transverse_jets (R₀ B_z c : ℝ) (hR₀ : 0 < R₀) (hc : |c| ≤ B_z)
    (idx : Fin 2) (m : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ J : ClosedPatchJets (Metric.ball (0 : Transverse) R₀) (fun w => c + w.ofLp idx) m,
      HolderBudget J β (B_z + 4 * (R₀ + 1)) := by
  let T : Transverse →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) idx
  have hT_norm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    change |w.ofLp idx| ≤ 1 * ‖w‖
    simpa only [Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le w idx
  let Jc : ClosedPatchJets (Metric.ball (0 : Transverse) R₀) (fun _ : Transverse => T) m :=
    AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsConst Metric.isOpen_ball T m
  have hJc : HolderBudget Jc β ‖T‖ :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsConst Metric.isOpen_ball T m
  have hCont : ContinuousOn T (closure (Metric.ball (0 : Transverse) R₀)) := T.continuous.continuousOn
  have hDeriv : ∀ x ∈ Metric.ball (0 : Transverse) R₀,
      HasFDerivWithinAt T T (Metric.ball (0 : Transverse) R₀) x := fun _ _ =>
    T.hasFDerivAt.hasFDerivWithinAt
  let J_up : ClosedPatchJets (Metric.ball (0 : Transverse) R₀) T (m + 1) :=
    AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsOfFDeriv hCont (fun _ _ => rfl) hDeriv Jc
  obtain ⟨M, H, hB, _hSum⟩ := hJc
  have hM0 : ∀ x ∈ closure (Metric.ball (0 : Transverse) R₀), ‖T x‖ ≤ ‖T‖ * R₀ := fun x hx => by
    rw [closure_ball (0 : Transverse) hR₀.ne', Metric.mem_closedBall, dist_zero_right] at hx
    exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg T))
  have hBup : J_up.HolderBound β (fun n => match n with | 0 => ‖T‖ * R₀ | n + 1 => M n) H :=
    AppA.Lemma05ClosedPatchAlgebra.holderBound_closedPatchJetsOfFDeriv hCont (fun _ _ => rfl) hDeriv hB
      (mul_nonneg (norm_nonneg T) hR₀.le) hM0
  have hBudgetUp : HolderBudget J_up β (‖T‖ * R₀ + ‖T‖) := by
    refine ⟨_, H, hBup, ?_⟩
    rw [Finset.sum_range_succ']
    dsimp only
    linarith
  have hConv := convex_ball (0 : Transverse) R₀
  let J_T : ClosedPatchJets (Metric.ball (0 : Transverse) R₀) T m :=
    AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsOfLe J_up (Nat.le_succ m)
  have hJT : HolderBudget J_T β (4 * (‖T‖ * R₀ + ‖T‖)) :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_ofLe_convex hConv J_up hβ₀ hβ₁ hBudgetUp (Nat.le_succ m)
  let J_c : ClosedPatchJets (Metric.ball (0 : Transverse) R₀) (fun _ : Transverse => c) m :=
    AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsConst Metric.isOpen_ball c m
  have hJc_b : HolderBudget J_c β |c| := by
    simpa only [Real.norm_eq_abs] using
      AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsConst Metric.isOpen_ball c m
  have hBudget_sum : HolderBudget (AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd J_c J_T) β (B_z + 4 * (R₀ + 1)) := by
    refine AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsAdd hJc_b hJT) ?_
    have h1 : ‖T‖ * R₀ + ‖T‖ ≤ 1 * R₀ + 1 :=
      add_le_add (mul_le_mul_of_nonneg_right hT_norm hR₀.le) hT_norm
    linarith only [hc, h1, hR₀]
  exact ⟨AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd J_c J_T, hBudget_sum⟩

private lemma uniform_tubeChartHeight_budget {L : ℝ} (hL : 0 < L)
    {c_min R_max R₀ B_f : ℝ} (hc_min : 0 < c_min) (hc_le : c_min ≤ R_max)
    (hR₀ : 0 < R₀) (hRh : R₀ ≤ c_min / 4) (hBf : 0 ≤ B_f) {k : ℕ} (_hk : 1 ≤ k) :
    ∃ K_chart ≥ 0,
      ∀ (h : AddCircle L → ℝ) (Jh : ClosedPatchJets Set.univ (liftCircle L h) k),
        HolderBudget Jh (1 / 2) B_f →
        (∀ z : AddCircle L, c_min ≤ h z ∧ h z ≤ R_max) →
        ∀ z₀ ∈ Icc 0 L,
          ∃ J_a : ClosedPatchJets (Metric.ball (0 : Transverse) R₀) (tubeChartHeight h z₀) k,
            HolderBudget J_a (1 / 2) K_chart := by
  let K_aff : ℝ := L + 4 * (R₀ + 1)
  have hKaff : 0 ≤ K_aff := by positivity
  obtain ⟨C_comp, hCcomp0, hComp⟩ :=
    AppA.Lemma05ClosedPatchAlgebra.exists_closedPatchJets_comp (E := Transverse) (V := ℝ)
      k (1 / 2) K_aff (by norm_num) (by norm_num) hKaff
  obtain ⟨C_bil, hCbil0, hBil⟩ :=
    AppA.Lemma05ClosedPatchAlgebra.exists_closedPatchJets_bilinear (E := Transverse) k
  let B_h_shift : ℝ := C_comp * B_f
  let B_w0 : ℝ := 0 + 4 * (R₀ + 1)
  let B_h_sq : ℝ := C_bil * 1 * B_h_shift * B_h_shift
  let B_w0_sq : ℝ := C_bil * 1 * B_w0 * B_w0
  let B_rad : ℝ := B_h_sq + ‖-ContinuousLinearMap.id ℝ ℝ‖ * B_w0_sq
  have hBrad0 : 0 ≤ B_rad := by
    have h1 : 0 ≤ B_h_shift := mul_nonneg hCcomp0 hBf
    have h2 : 0 ≤ B_w0 := by positivity
    have h3 : 0 ≤ B_h_sq := mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) h1) h1
    have h4 : 0 ≤ B_w0_sq := mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) h2) h2
    exact add_nonneg h3 (mul_nonneg (norm_nonneg _) h4)
  have hc₀_pos : 0 < (c_min / 2) ^ 2 := by positivity
  obtain ⟨B_sq, hBsq0, hSqrt⟩ :=
    AppA.Lemma05ClosedPatchAlgebra.exists_closedPatchJets_sqrt (E := Transverse) k (1 / 2)
      ((c_min / 2) ^ 2) B_rad (by norm_num) (by norm_num) hc₀_pos hBrad0
  let K_chart : ℝ := R_max + ‖-ContinuousLinearMap.id ℝ ℝ‖ * B_sq
  refine ⟨K_chart, add_nonneg (hc_min.le.trans hc_le) (mul_nonneg (norm_nonneg _) hBsq0), ?_⟩
  intro h Jh hJh hBand z₀ hz₀
  have hz₀_abs : |z₀| ≤ L := abs_le.mpr ⟨by linarith only [hz₀.1, hL], hz₀.2⟩
  obtain ⟨J_aff, hJaff⟩ := affine_transverse_jets (β := 1 / 2) R₀ L z₀ hR₀ hz₀_abs 1 (max 1 k)
    (by norm_num) (by norm_num)
  have hConv := convex_ball (0 : Transverse) R₀
  obtain ⟨J_hs, hJhs⟩ := hComp (U := Metric.ball (0 : Transverse) R₀) (W := Set.univ)
    hConv (fun _ _ => Set.mem_univ _) J_aff Jh hJaff hJh
  have hMulNorm : ∀ u v : ℝ, ‖(ContinuousLinearMap.mul ℝ ℝ u) v‖ ≤ 1 * ‖u‖ * ‖v‖ := by
    intro u v
    simp only [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, one_mul, abs_mul, le_rfl]
  obtain ⟨J_hsq, hJhsq⟩ := hBil (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hMulNorm
    hConv J_hs J_hs (by norm_num) (by norm_num) hJhs hJhs
  obtain ⟨J_w0_raw, hJw0⟩ := affine_transverse_jets (β := 1 / 2) R₀ 0 0 hR₀ (by simp) 0 k (by norm_num) (by norm_num)
  obtain ⟨J_w0, hJw0'⟩ := closedPatchJets_congr
    (show (fun w : Transverse => 0 + w.ofLp 0) = fun w => w.ofLp 0 by ext w; simp)
    J_w0_raw hJw0
  obtain ⟨J_wsq, hJwsq⟩ := hBil (ContinuousLinearMap.mul ℝ ℝ) 1 zero_le_one hMulNorm
    hConv J_w0 J_w0 (by norm_num) (by norm_num) hJw0' hJw0'
  let J_neg_wsq := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) J_wsq
  have hJneg : HolderBudget J_neg_wsq (1 / 2) (‖-ContinuousLinearMap.id ℝ ℝ‖ * B_w0_sq) :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) hJwsq
  let J_rad_raw := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd J_hsq J_neg_wsq
  have hJrad_raw : HolderBudget J_rad_raw (1 / 2) B_rad :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsAdd hJhsq hJneg
  have hEqRad : (fun w : Transverse =>
      (ContinuousLinearMap.mul ℝ ℝ (liftCircle L h (z₀ + w.ofLp 1))) (liftCircle L h (z₀ + w.ofLp 1)) +
      (-ContinuousLinearMap.id ℝ ℝ) ((ContinuousLinearMap.mul ℝ ℝ (w.ofLp 0)) (w.ofLp 0))) =
      fun w : Transverse => liftCircle L h (z₀ + w.ofLp 1) ^ 2 - w.ofLp 0 ^ 2 := by
    ext w
    simp [ContinuousLinearMap.mul_apply', sq, sub_eq_add_neg]
  obtain ⟨J_rad, hJrad⟩ := closedPatchJets_congr hEqRad J_rad_raw hJrad_raw
  have hRad_lower : ∀ w ∈ closure (Metric.ball (0 : Transverse) R₀),
      (c_min / 2) ^ 2 ≤ J_rad.value w := by
    intro w hw
    have hwCl : w ∈ Metric.closedBall (0 : Transverse) R₀ := by
      rwa [closure_ball (0 : Transverse) hR₀.ne'] at hw
    rw [Metric.mem_closedBall, dist_zero_right] at hwCl
    have hVal : J_rad.value w = liftCircle L h (z₀ + w.ofLp 1) ^ 2 - w.ofLp 0 ^ 2 := by
      have hContVal : ContinuousOn J_rad.value (closure (Metric.ball (0 : Transverse) R₀)) :=
        AppA.Lemma05ClosedPatchAlgebra.closedPatchJets_value_continuousOn J_rad
      have hContRHS : ContinuousOn (fun y : Transverse => liftCircle L h (z₀ + y.ofLp 1) ^ 2 - y.ofLp 0 ^ 2)
          (closure (Metric.ball (0 : Transverse) R₀)) := by
        have hHc : Continuous (liftCircle L h) := by
          have := AppA.Lemma05ClosedPatchAlgebra.closedPatchJets_value_continuousOn Jh
          rw [closure_univ] at this
          exact continuousOn_univ.mp (this.congr fun x _ => (Jh.value_eq (Set.mem_univ x)).symm)
        exact ((hHc.comp (continuous_const.add (PiLp.continuous_apply 2 _ 1))).pow 2).sub
          ((PiLp.continuous_apply 2 _ 0).pow 2) |>.continuousOn
      have hEqBall : EqOn J_rad.value
          (fun y : Transverse => liftCircle L h (z₀ + y.ofLp 1) ^ 2 - y.ofLp 0 ^ 2)
          (Metric.ball (0 : Transverse) R₀) := fun y hy => J_rad.value_eq hy
      exact hEqBall.of_subset_closure hContVal hContRHS subset_closure Subset.rfl hw
    rw [hVal]
    have hW0 : |w.ofLp 0| ≤ c_min / 4 := (PiLp.norm_apply_le w 0).trans (hwCl.trans hRh)
    have hW0_sq : w.ofLp 0 ^ 2 ≤ (c_min / 4) ^ 2 := by
      nlinarith only [abs_le.mp hW0, hc_min]
    have hHz : c_min ≤ liftCircle L h (z₀ + w.ofLp 1) := (hBand ((z₀ + w.ofLp 1 : ℝ) : AddCircle L)).1
    have hHz_sq : c_min ^ 2 ≤ liftCircle L h (z₀ + w.ofLp 1) ^ 2 := by
      nlinarith only [hHz, hc_min]
    nlinarith only [hW0_sq, hHz_sq, hc_min]
  obtain ⟨J_sqrt, hJsqrt⟩ := hSqrt hConv J_rad hRad_lower hJrad
  have hBallOpen : IsOpen (Metric.ball (0 : Transverse) R₀) := Metric.isOpen_ball
  let J_const := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsConst hBallOpen (liftCircle L h z₀) k
  have hJconst : HolderBudget J_const (1 / 2) R_max := by
    refine AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsConst hBallOpen (liftCircle L h z₀) k) ?_
    rw [Real.norm_eq_abs]
    have hb := hBand (z₀ : AddCircle L)
    change c_min ≤ liftCircle L h z₀ ∧ liftCircle L h z₀ ≤ R_max at hb
    exact abs_le.mpr ⟨by linarith only [hb.1, hc_min, hc_le], hb.2⟩
  let J_neg_sqrt := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) J_sqrt
  have hJneg_sqrt : HolderBudget J_neg_sqrt (1 / 2) (‖-ContinuousLinearMap.id ℝ ℝ‖ * B_sq) :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) hJsqrt
  let J_a_raw := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd J_const J_neg_sqrt
  have hJa_raw : HolderBudget J_a_raw (1 / 2) K_chart :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsAdd hJconst hJneg_sqrt
  have hEqTube : (fun w : Transverse => liftCircle L h z₀ + (-ContinuousLinearMap.id ℝ ℝ) (Real.sqrt (liftCircle L h (z₀ + w.ofLp 1) ^ 2 - w.ofLp 0 ^ 2))) =
      tubeChartHeight h z₀ := by
    ext w
    simp [tubeChartHeight, sub_eq_add_neg]
  exact closedPatchJets_congr hEqTube J_a_raw hJa_raw

private lemma l2Norm_sub_le_of_memLp {E : Type*} [NormedAddCommGroup E]
    {Q : Set Cartesian} {f g : Cartesian → E}
    (hf : MemLp f 2 (volume.restrict Q)) (hg : MemLp g 2 (volume.restrict Q)) :
    l2Norm Q (fun x => f x - g x) ≤ l2Norm Q f + l2Norm Q g := by
  unfold l2Norm
  have h1 : eLpNorm (f - g) 2 (volume.restrict Q) ≤
      eLpNorm f 2 (volume.restrict Q) + eLpNorm g 2 (volume.restrict Q) :=
    eLpNorm_sub_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by norm_num)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) h1
  simpa only [Pi.sub_def, ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using h2

private lemma l2Norm_le_bound_ball {E : Type*} [NormedAddCommGroup E]
    {Q : Set Cartesian} {c : Cartesian} {R B : ℝ} (hB : 0 ≤ B)
    (hQB : Q ⊆ Metric.ball c R) {f : Cartesian → E}
    (hf_bd : ∀ x ∈ Q, ‖f x‖ ≤ B) (hQ_meas : MeasurableSet Q) :
    l2Norm Q f ≤ B * (volume (Metric.ball (0 : Cartesian) R)).toReal ^ (1 / 2 : ℝ) := by
  unfold l2Norm
  have hFin : volume Q < ⊤ := (measure_mono hQB).trans_lt measure_ball_lt_top
  have hAE : ∀ᵐ x ∂(volume.restrict Q), ‖f x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hQ_meas] with x hx
    exact hf_bd x hx
  have hLe := eLpNorm_le_of_ae_bound (p := 2) hAE
  rw [show (ENNReal.toReal 2)⁻¹ = (1 / 2 : ℝ) by norm_num] at hLe
  have hBallEq : volume (Metric.ball c R) = volume (Metric.ball (0 : Cartesian) R) := by
    have hPres : MeasurePreserving (fun x : Cartesian => x - c) volume volume :=
      measurePreserving_sub_right volume c
    have hPre : (fun x : Cartesian => x - c) ⁻¹' Metric.ball (0 : Cartesian) R = Metric.ball c R := by
      ext x; simp [Metric.mem_ball, dist_eq_norm]
    rw [← hPre, hPres.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  have hVol : (volume.restrict Q) Set.univ ≤ volume (Metric.ball (0 : Cartesian) R) := by
    rw [Measure.restrict_apply_univ, ← hBallEq]
    exact measure_mono hQB
  have hVolEq : (volume.restrict Q Set.univ) ^ (1 / (2 : ℝ)) ≤
      (volume (Metric.ball (0 : Cartesian) R)) ^ (1 / (2 : ℝ)) :=
    ENNReal.rpow_le_rpow hVol (by norm_num)
  have hMul : ENNReal.ofReal B * (volume.restrict Q Set.univ) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal B * (volume (Metric.ball (0 : Cartesian) R)) ^ (1 / (2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hVolEq zero_le
  have hNeTop : ENNReal.ofReal B * (volume (Metric.ball (0 : Cartesian) R)) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)
  have hToReal := ENNReal.toReal_mono hNeTop ((hLe.trans_eq (mul_comm _ _)).trans hMul)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ← ENNReal.toReal_rpow] at hToReal
  exact hToReal

private lemma closedPatchJets_liftCircle_coord_vec {L : ℝ} (_hL : 0 < L)
    {f_t : ℝ → ℝ} (hf_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) f_t)
    {k : ℕ} (hk : 5 ≤ k) {B_f : ℝ} (hBf : 0 ≤ B_f)
    (hJetBd : ∀ i ≤ k, ∀ z : ℝ, |iteratedDeriv i f_t z| ≤ B_f)
    (hHol : ∀ z w : ℝ, |iteratedDeriv k f_t z - iteratedDeriv k f_t w| ≤ B_f * dist z w ^ (1 / 2 : ℝ))
    {a b : ℝ} (hab : a < b) {B_z : ℝ} (hz_bd : ∀ z ∈ Icc a b, |z| ≤ B_z)
    {c_scale : ℝ} (hc0 : 0 ≤ c_scale) (hc1 : c_scale ≤ 1) :
    ∃ J : ClosedPatchJets (Ioo a b) (fun z => !₂[c_scale * f_t z, 0, z]) k,
      HolderBudget J (1 / 2) (((k : ℝ) + 2) * (B_f + B_z + 1)) := by
  let φ : ℝ → Cartesian := fun z => !₂[c_scale * f_t z, 0, z]
  have hφ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp ?_
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_const.mul hf_cd
    · exact contDiff_const
    · exact contDiff_id
  let J : ClosedPatchJets (Ioo a b) φ k :=
    { isOpen := isOpen_Ioo
      contDiffOn := (hφ_cd.of_le (by exact_mod_cast le_top)).contDiffOn
      jet := fun j => iteratedFDeriv ℝ j φ
      agree := fun j _ x hx => (iteratedFDerivWithin_of_isOpen (n := j) isOpen_Ioo hx).symm
      continuous := fun j _ => (hφ_cd.continuous_iteratedFDeriv (by simp)).continuousOn }
  have hIter_eq : ∀ j : ℕ, ∀ z : ℝ,
      iteratedDeriv j φ z =
        !₂[c_scale * iteratedDeriv j f_t z, 0,
          if j = 0 then z else if j = 1 then 1 else 0] := by
    intro j
    induction j with
    | zero => intro z; simp [φ]
    | succ j ih =>
      intro z
      rw [iteratedDeriv_succ]
      have hFun : iteratedDeriv j φ = fun y =>
          !₂[c_scale * iteratedDeriv j f_t y, 0,
            if j = 0 then y else if j = 1 then 1 else 0] := funext ih
      rw [hFun]
      have hD0 : HasDerivAt (fun y => c_scale * iteratedDeriv j f_t y)
          (c_scale * iteratedDeriv (j + 1) f_t z) z := by
        rw [iteratedDeriv_succ]
        exact (ContDiff.differentiable_iteratedDeriv j hf_cd
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) z).hasDerivAt.const_mul c_scale
      have hD2 : HasDerivAt (fun y : ℝ => if j = 0 then y else if j = 1 then 1 else 0)
          (if j + 1 = 0 then z else if j + 1 = 1 then 1 else 0) z := by
        cases j with
        | zero =>
          change HasDerivAt (fun y : ℝ => y) 1 z
          exact hasDerivAt_id z
        | succ j' =>
          cases j' with
          | zero => simp [hasDerivAt_const]
          | succ j'' => simp [hasDerivAt_const]
      have hAll : HasDerivAt (fun y => !₂[c_scale * iteratedDeriv j f_t y, 0,
          if j = 0 then y else if j = 1 then 1 else 0])
          !₂[c_scale * iteratedDeriv (j + 1) f_t z, 0,
            if j + 1 = 0 then z else if j + 1 = 1 then 1 else 0] z := by
        have hEq : (fun y => !₂[c_scale * iteratedDeriv j f_t y, (0 : ℝ),
            if j = 0 then y else if j = 1 then 1 else 0]) =
            fun y => (WithLp.toLp 2 : (Fin 3 → ℝ) → Cartesian)
              ![c_scale * iteratedDeriv j f_t y, 0, if j = 0 then y else if j = 1 then 1 else 0] := rfl
        have hPi : HasDerivAt (fun y => ![c_scale * iteratedDeriv j f_t y, (0 : ℝ),
            if j = 0 then y else if j = 1 then 1 else 0])
            ![c_scale * iteratedDeriv (j + 1) f_t z, 0,
              if j + 1 = 0 then z else if j + 1 = 1 then 1 else 0] z := by
          rw [hasDerivAt_pi]
          intro i
          fin_cases i
          · exact hD0
          · exact hasDerivAt_const z (0 : ℝ)
          · exact hD2
        exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt z hPi)
      exact hAll.deriv
  let M : ℝ := B_f + B_z + 1
  have hBz0 : 0 ≤ B_z := by
    have hz := hz_bd a (left_mem_Icc.mpr hab.le)
    exact (abs_nonneg _).trans hz
  have hM0 : 0 ≤ M := by positivity
  have hJetLe : ∀ j ≤ k, ∀ z ∈ closure (Ioo a b), ‖J.jet j z‖ ≤ M := by
    intro j hj z hz
    have hzIcc : z ∈ Icc a b := by rwa [closure_Ioo hab.ne] at hz
    change ‖iteratedFDeriv ℝ j φ z‖ ≤ M
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hIter_eq j z]
    have hNorm3 : ∀ u v w : ℝ, ‖(!₂[u, v, w] : Cartesian)‖ ≤ |u| + |v| + |w| := by
      intro u v w
      have hSq : ‖(!₂[u, v, w] : Cartesian)‖ ^ 2 ≤ (|u| + |v| + |w|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        change u ^ 2 + v ^ 2 + w ^ 2 ≤ (|u| + |v| + |w|) ^ 2
        nlinarith only [sq_abs u, sq_abs v, sq_abs w, abs_nonneg u, abs_nonneg v, abs_nonneg w]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq
    have hT0 : |c_scale * iteratedDeriv j f_t z| ≤ B_f := by
      rw [abs_mul, abs_of_nonneg hc0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans (hJetBd j hj z)
    have hT2 : |if j = 0 then z else if j = 1 then 1 else 0| ≤ B_z + 1 := by
      split_ifs
      · exact (hz_bd z hzIcc).trans (by linarith)
      · simp [hBz0]
      · simp; linarith
    exact (hNorm3 _ _ _).trans (by simp only [abs_zero, add_zero]; linarith only [hT0, hT2])
  have hInc : ∀ z ∈ closure (Ioo a b), ∀ w ∈ closure (Ioo a b), z ≠ w →
      ‖J.jet k z - J.jet k w‖ ≤ M * dist z w ^ (1 / 2 : ℝ) := fun z _ w _ _ => by
    change ‖iteratedFDeriv ℝ k φ z - iteratedFDeriv ℝ k φ w‖ ≤ M * dist z w ^ (1 / 2 : ℝ)
    have hOp : ‖iteratedFDeriv ℝ k φ z - iteratedFDeriv ℝ k φ w‖ ≤
        ‖iteratedDeriv k φ z - iteratedDeriv k φ w‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
      change ‖iteratedFDeriv ℝ k φ z m - iteratedFDeriv ℝ k φ w m‖ ≤
        ‖iteratedDeriv k φ z - iteratedDeriv k φ w‖ * ∏ i : Fin k, ‖m i‖
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
        iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, ← smul_sub, norm_smul,
        Real.norm_eq_abs, Finset.abs_prod, mul_comm]
      simp only [Real.norm_eq_abs, le_rfl]
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    have hSubVec : ‖iteratedDeriv k φ z - iteratedDeriv k φ w‖ =
        c_scale * |iteratedDeriv k f_t z - iteratedDeriv k f_t w| := by
      rw [hIter_eq k z, hIter_eq k w]
      simp only [hk0, hk1, ↓reduceIte]
      have hEqV : !₂[c_scale * iteratedDeriv k f_t z, 0, 0] -
          !₂[c_scale * iteratedDeriv k f_t w, 0, 0] =
          (c_scale * (iteratedDeriv k f_t z - iteratedDeriv k f_t w)) •
            PiLp.single 2 (0 : Fin 3) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [mul_sub]
      rw [hEqV, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg hc0]
    refine hOp.trans (hSubVec.le.trans ?_)
    have h1 : c_scale * |iteratedDeriv k f_t z - iteratedDeriv k f_t w| ≤
        B_f * dist z w ^ (1 / 2 : ℝ) :=
      (mul_le_of_le_one_left (abs_nonneg _) hc1).trans (hHol z w)
    have h2 : B_f ≤ M := by dsimp only [M]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg dist_nonneg _))
  refine ⟨J, fun _ => M, M, ⟨fun _ _ => hM0, hM0, fun j hj z hz => hJetLe j hj z hz, hInc⟩, ?_⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  dsimp only [M]
  ring_nf
  exact le_rfl

private lemma iteratedDeriv_ofLp_comp (g : ℝ → Cartesian) (i : Fin 3) (n : ℕ) (z : ℝ)
    (hg : ContDiffAt ℝ n g z) :
    iteratedDeriv n (fun y => (g y).ofLp i) z = (iteratedDeriv n g z).ofLp i := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  have hComp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).iteratedFDeriv_comp_left hg le_rfl
  change (iteratedFDeriv ℝ n (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i ∘ g) z) (fun _ => 1) = _
  rw [hComp]
  rfl

private lemma exterior_local_meridian_bounds_core {s : ℝ}
    (setup : BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s} (b : TerminalBundle setup f)
    (hA05 : AppA.Lemma05Statement.statement)
    (hS07_2 : S07.Lemma02Statement.statement)
    (hS07_3 : S07.Lemma03Statement.statement)
    {G : LittleHolder (1 / setup.ε) 3 (1 / 2) → LittleHolder (1 / setup.ε) 2 (1 / 2)}
    (hG_rep : S07.Lemma03Statement.RepresentsStokesGraphVelocity 1 1 (1 / 2) G)
    (hG_ana : ∀ v : LittleHolder (1 / setup.ε) 3 (1 / 2), (∀ z : AddCircle (1 / setup.ε), 0 < v z) →
      AnalyticAt ℝ G v)
    {a₀ b₀ a_in b_in c_min R_max M_k L_u L_p t₀ : ℝ}
    (ha : a₀ < a_in) (hab_in : a_in < b_in) (hb : b_in < b₀)
    (hLen : b₀ - a₀ < (1 / setup.ε) / 2)
    (ht₀ : t₀ ∈ Ioo 0 b.T₁)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ R_max) (hMk : 0 ≤ M_k) (hLu : 0 ≤ L_u) (hLp : 0 ≤ L_p)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hh_band : ∀ t ∈ Ico t₀ b.T₁, ∀ z ∈ Icc a₀ b₀,
      c_min ≤ liftCircle (1 / setup.ε) (b.h t) z ∧ liftCircle (1 / setup.ε) (b.h t) z ≤ R_max)
    (hh_bd : ∀ t ∈ Ico t₀ b.T₁, ∀ i ≤ k, ∀ z ∈ Icc a₀ b₀,
      |iteratedDeriv i (liftCircle (1 / setup.ε) (b.h t)) z| ≤ M_k)
    (hh_hol : ∀ t ∈ Ico t₀ b.T₁, ∀ z ∈ Icc a₀ b₀, ∀ w ∈ Icc a₀ b₀,
      |iteratedDeriv k (liftCircle (1 / setup.ε) (b.h t)) z -
        iteratedDeriv k (liftCircle (1 / setup.ε) (b.h t)) w| ≤ M_k * dist z w ^ (1 / 2 : ℝ))
    (hh_l2 : ∀ t ∈ Ico t₀ b.T₁, ∀ (c : Cartesian) (R₀ : ℝ),
      c 2 ∈ Icc a₀ b₀ → 0 < R₀ → R₀ ≤ c_min →
        l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField (1 / setup.ε) (b.u t)) ≤ L_u ∧
        l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField (1 / setup.ε) (b.π t)) ≤ L_p) :
    ∃ (δ : ℝ) (χ : ℝ → ℝ) (K_prof : Set (LittleHolder (1 / setup.ε) 3 (1 / 2)))
      (B_f M_w B_u B_p : ℝ),
      0 < δ ∧ a₀ + δ < a_in - 2 * δ ∧ b_in + 2 * δ < b₀ - δ ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧ Function.Periodic χ (1 / setup.ε) ∧
      (∀ z : ℝ, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ Icc (a_in - δ) (b_in + δ), χ z = 1) ∧
      (∀ z ∈ Icc a₀ (a₀ + (1 / setup.ε)), z ∉ Ioo (a_in - 2 * δ) (b_in + 2 * δ) → χ z = 0) ∧
      IsCompact K_prof ∧
      (∀ v ∈ K_prof, ∀ z : AddCircle (1 / setup.ε), c_min ≤ v z ∧ v z ≤ R_max) ∧
      0 ≤ B_f ∧ 0 ≤ M_w ∧ 0 ≤ B_u ∧ 0 ≤ B_p ∧
      ∃ (f_cut : ℝ → LittleHolder (1 / setup.ε) 3 (1 / 2))
        (u_f : ℝ → Velocity (1 / setup.ε)) (π_f : ℝ → Pressure (1 / setup.ε))
        (w_r w_z : ℝ → ℝ → ℝ),
        (∀ t ∈ Ico t₀ b.T₁,
          f_cut t ∈ K_prof ∧
          ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle (1 / setup.ε) (f_cut t).val) ∧
          (∀ z : AddCircle (1 / setup.ε), c_min ≤ f_cut t z ∧ f_cut t z ≤ R_max) ∧
          (∀ z : ℝ, liftCircle (1 / setup.ε) (f_cut t).val z =
            liftCircle (1 / setup.ε) (b.h t) z * χ z + c_min * (1 - χ z)) ∧
          (∀ z ∈ Icc (a_in - δ) (b_in + δ),
            liftCircle (1 / setup.ε) (f_cut t).val z = liftCircle (1 / setup.ε) (b.h t) z) ∧
          (∀ j ≤ 4, ∀ z : ℝ, |circleJet (1 / setup.ε) j (f_cut t).val z| ≤ B_f) ∧
          (∃ J_f : ClosedPatchJets Set.univ (liftCircle (1 / setup.ε) (f_cut t).val) k,
            HolderBudget J_f (1 / 2) B_f) ∧
          ClassicalStokes 1 1 (f_cut t).val.val (u_f t) (π_f t) ∧
          (∀ y ∈ liftedClosedTube (f_cut t).val.val,
            ‖liftField (1 / setup.ε) (u_f t) y‖ ≤ B_u ∧
            |liftField (1 / setup.ε) (π_f t) y| ≤ B_p) ∧
          (∀ z : ℝ, liftCircle (1 / setup.ε) (G (f_cut t)).val z =
            kinematicVelocity (f_cut t).val.val (u_f t) z) ∧
          (∀ z : ℝ,
            w_r t z = (liftField (1 / setup.ε) (b.u t) !₂[liftCircle (1 / setup.ε) (b.h t) z, 0, z] -
              liftField (1 / setup.ε) (u_f t) !₂[liftCircle (1 / setup.ε) (b.h t) z, 0, z]).ofLp 0 ∧
            w_z t z = (liftField (1 / setup.ε) (b.u t) !₂[liftCircle (1 / setup.ε) (b.h t) z, 0, z] -
              liftField (1 / setup.ε) (u_f t) !₂[liftCircle (1 / setup.ε) (b.h t) z, 0, z]).ofLp 2) ∧
          ContDiffOn ℝ k (w_r t) (Ioo a_in b_in) ∧
          ContDiffOn ℝ k (w_z t) (Ioo a_in b_in) ∧
          (∀ i ≤ k, ∀ z ∈ Icc a_in b_in, |iteratedDeriv i (w_r t) z| ≤ M_w) ∧
          (∀ i ≤ k, ∀ z ∈ Icc a_in b_in, |iteratedDeriv i (w_z t) z| ≤ M_w) ∧
          (∀ z ∈ Icc a_in b_in, ∀ w ∈ Icc a_in b_in,
            |iteratedDeriv k (w_r t) z - iteratedDeriv k (w_r t) w| ≤ M_w * dist z w ^ (1 / 2 : ℝ)) ∧
          (∀ z ∈ Icc a_in b_in, ∀ w ∈ Icc a_in b_in,
            |iteratedDeriv k (w_z t) z - iteratedDeriv k (w_z t) w| ≤ M_w * dist z w ^ (1 / 2 : ℝ)) ∧
          (∀ z ∈ Icc a_in b_in,
            HasDerivWithinAt (fun τ => liftCircle (1 / setup.ε) (b.h τ) z)
              (liftCircle (1 / setup.ε) (G (f_cut t)).val z + w_r t z -
                w_z t z * deriv (liftCircle (1 / setup.ε) (b.h t)) z)
              (Ico t₀ b.T₁) t)) := by
  let L : ℝ := 1 / setup.ε
  have hL : 0 < L := Fact.out
  obtain ⟨δ, χ, hδ, hδL_left, hδL_right, hχ_cd, hχ_per, hχ_bd, hχ_one, hχ_zero⟩ :=
    periodic_cutoff_of_interval hL ha hab_in hb hLen
  obtain ⟨B_f, hBf0, hCut⟩ :=
    cutoff_profile_of_exterior_jets hL ha hab_in hb hLen hδ hδL_left hδL_right
      hχ_cd hχ_per hχ_bd hχ_one hχ_zero hc_min hc_le hMk hk5
  have ht_pos_range : ∀ t ∈ Ico t₀ b.T₁,
      ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (b.h t)) := fun t ht => by
    have hSmoothT : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z => liftCircle L (b.h t) z) Set.univ := by
      have hSub : Set.MapsTo (fun z : ℝ => (t, z)) Set.univ {tz : ℝ × ℝ | 0 < tz.1 ∧ tz.1 < b.T₁} :=
        fun _ _ => ⟨lt_of_lt_of_le ht₀.1 ht.1, ht.2⟩
      exact b.hSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn hSub
    exact contDiffOn_univ.mp hSmoothT
  have hCut_t : ∀ t : ℝ,
      ∃ f_lh : LittleHolder L 3 (1 / 2),
        (t ∈ Ico t₀ b.T₁ →
          ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f_lh.val) ∧
          (∀ z : AddCircle L, c_min ≤ f_lh z ∧ f_lh z ≤ R_max) ∧
          (∀ z : ℝ, liftCircle L f_lh.val.val z = liftCircle L (b.h t) z * χ z + c_min * (1 - χ z)) ∧
          (∀ z ∈ Icc (a_in - δ) (b_in + δ), liftCircle L f_lh.val.val z = liftCircle L (b.h t) z) ∧
          (∀ j ≤ 4, ∀ z : ℝ, |circleJet L j f_lh.val.val z| ≤ B_f) ∧
          ∃ J : ClosedPatchJets Set.univ (liftCircle L f_lh.val.val) k, HolderBudget J (1 / 2) B_f) := by
    intro t
    by_cases ht : t ∈ Ico t₀ b.T₁
    · obtain ⟨f_lh, h1, h2, h3, h4, h5, J, h6⟩ := hCut (ht_pos_range t ht) (hh_band t ht) (hh_bd t ht) (hh_hol t ht)
      exact ⟨f_lh, fun _ => ⟨h1, h2, h3, h4, h5, J, h6⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose f_cut hf_cut_spec using hCut_t
  let F_img : Set (LittleHolder L 3 (1 / 2)) := f_cut '' Ico t₀ b.T₁
  let K_prof : Set (LittleHolder L 3 (1 / 2)) := closure F_img
  have hK_comp : IsCompact K_prof := by
    refine S08.PrecompactHolder.isCompact_closure_of_uniform_circleJet_bounds
      (L := L) (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num) ?_ ⟨B_f, ?_⟩
    · rintro v ⟨t, ht, rfl⟩
      exact ((hf_cut_spec t ht).1).of_le (by simp)
    · rintro v ⟨t, ht, rfl⟩ j hj z
      exact (hf_cut_spec t ht).2.2.2.2.1 j hj z
  have hEvalCont : ∀ z : AddCircle L, Continuous (fun v : LittleHolder L 3 (1 / 2) => v z) := by
    intro z
    refine Metric.continuous_iff.mpr fun v ε hε => ⟨ε, hε, fun w hw => ?_⟩
    induction z using Quotient.inductionOn with
    | _ x =>
      have hed : edist (w.val.val (x : AddCircle L)) (v.val.val (x : AddCircle L)) ≤ edist w v := by
        calc
          edist (w.val.val (x : AddCircle L)) (v.val.val (x : AddCircle L))
              = edist (circleJet L 0 w.val.val x) (circleJet L 0 v.val.val x) := rfl
          _ ≤ ⨆ y : ℝ, edist (circleJet L 0 w.val.val y) (circleJet L 0 v.val.val y) :=
              le_iSup (fun y : ℝ => edist (circleJet L 0 w.val.val y) (circleJet L 0 v.val.val y)) x
          _ ≤ holderJetEDist L 3 w.val.val v.val.val := by
              unfold holderJetEDist
              exact Finset.single_le_sum
                (f := fun i => ⨆ y : ℝ, edist (circleJet L i w.val.val y) (circleJet L i v.val.val y))
                (fun _ _ => zero_le) (Finset.mem_range.mpr (by decide : 0 < 3 + 1))
          _ ≤ holderEDist L 3 (1 / 2) w.val.val v.val.val := le_self_add
          _ = edist w v := rfl
      rw [edist_dist, edist_dist] at hed
      change dist (w.val.val (x : AddCircle L)) (v.val.val (x : AddCircle L)) < ε
      exact ((ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed).trans_lt hw
  have hK_band : ∀ v ∈ K_prof, ∀ z : AddCircle L, c_min ≤ v z ∧ v z ≤ R_max := by
    intro v hv z
    have hClosedBand : IsClosed {u : LittleHolder L 3 (1 / 2) | c_min ≤ u z ∧ u z ≤ R_max} :=
      (isClosed_Icc (a := c_min) (b := R_max)).preimage (hEvalCont z)
    have hSub : F_img ⊆ {u : LittleHolder L 3 (1 / 2) | c_min ≤ u z ∧ u z ≤ R_max} := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hf_cut_spec t ht).2.1 z
    exact hClosedBand.closure_subset_iff.mpr hSub hv
  obtain ⟨_, _, B_u, B_p, hBu0, hBp0, hStokesPkg⟩ :=
    compact_profile_package hS07_2 hS07_3 hG_rep hG_ana hK_comp hc_min
      (fun v hv z => (hK_band v hv z).1)
  let R₀ : ℝ := min (δ / 2) (min (c_min / 4) (L / 4))
  have hR₀ : 0 < R₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hR₀_δ : R₀ ≤ δ / 2 := min_le_left _ _
  have hR₀_cmin4 : R₀ ≤ c_min / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hR₀_L4 : R₀ ≤ L / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hR₀_cmin : R₀ ≤ c_min := hR₀_cmin4.trans (by linarith only [hc_min])
  have h2R₀_L2 : 2 * R₀ ≤ L / 2 := by linarith only [hR₀_L4]
  let r₀ : ℝ := R₀ / 2
  have hr₀ : 0 < r₀ := by positivity
  have hrR : r₀ < R₀ := by dsimp only [r₀]; linarith only [hR₀]
  obtain ⟨K_chart, hKchart0, hChart⟩ :=
    uniform_tubeChartHeight_budget hL hc_min hc_le hR₀ hR₀_cmin4 hBf0 (by omega : 1 ≤ k)
  obtain ⟨C_loc, hCloc0, hLocReg⟩ := hA05.2 1 (1 / 2) zero_lt_one (by norm_num) (by norm_num)
    (k - 1) r₀ R₀ K_chart hr₀ hrR
  have hk_loc : max 2 ((k - 1) + 1) = k := by omega
  let η_loc : ℝ := min (r₀ / (4 * (B_f + 1))) (r₀ / 4)
  have hη_loc : 0 < η_loc := lt_min (by positivity) (by positivity)
  have hRmax0 : 0 < R_max := lt_of_lt_of_le hc_min hc_le
  let δ_ε : ℝ := min (1 / 2) (r₀ / (4 * (R_max + 1)))
  have hδε : 0 < δ_ε := lt_min (by norm_num) (by positivity)
  have hδε_le : δ_ε ≤ 1 / 2 := min_le_left _ _
  let Kφ : ℝ := ((k : ℝ) + 2) * (B_f + (L + η_loc) + 1)
  have hKφ : 0 ≤ Kφ := mul_nonneg (by positivity) (by linarith only [hBf0, hL, hη_loc])
  obtain ⟨C_alg, hCalg0, hAlg⟩ :=
    AppA.Lemma05ClosedPatchAlgebra.exists_closedPatchJets_comp (E := ℝ) (V := Cartesian)
      k (1 / 2) Kφ (by norm_num) (by norm_num) hKφ
  let volBall : ℝ := (volume (Metric.ball (0 : Cartesian) R₀)).toReal ^ (1 / 2 : ℝ)
  let B_l2u : ℝ := L_u + B_u * volBall
  let B_l2p : ℝ := L_p + B_p * volBall
  let M_base : ℝ := C_alg * (C_loc * (B_l2u + B_l2p))
  have hMbase : 0 ≤ M_base :=
    mul_nonneg hCalg0 (mul_nonneg hCloc0 (add_nonneg
      (add_nonneg hLu (mul_nonneg hBu0 (Real.rpow_nonneg ENNReal.toReal_nonneg _)))
      (add_nonneg hLp (mul_nonneg hBp0 (Real.rpow_nonneg ENNReal.toReal_nonneg _)))))
  let η_use : ℝ := min (η_loc / 2) (δ / 2)
  have hη_use : 0 < η_use := lt_min (by positivity) (by positivity)
  let M_w : ℝ := max M_base (2 * M_base / Real.sqrt η_use)
  have hMw0 : 0 ≤ M_w := le_max_of_le_left hMbase
  have hPkg_t : ∀ t ∈ Ico t₀ b.T₁,
      ∃ u_t π_t, ClassicalStokes 1 1 (f_cut t).val.val u_t π_t ∧
        (∀ y ∈ liftedClosedTube (f_cut t).val.val,
          ‖liftField L u_t y‖ ≤ B_u ∧ |liftField L π_t y| ≤ B_p) ∧
        (∀ z : ℝ, liftCircle L (G (f_cut t)).val.val z =
          kinematicVelocity (f_cut t).val.val u_t z) := fun t ht =>
    hStokesPkg (f_cut t) (subset_closure ⟨t, ht, rfl⟩)
  -- Define w_r, w_z canonically from v_diff using Classical.choose on hPkg_t!
  let u_f : ℝ → Velocity L := fun t => if ht : t ∈ Ico t₀ b.T₁ then (hPkg_t t ht).choose else fun _ => 0
  let π_f : ℝ → Pressure L := fun t => if ht : t ∈ Ico t₀ b.T₁ then (hPkg_t t ht).choose_spec.choose else fun _ => 0
  let w_r : ℝ → ℝ → ℝ := fun t z =>
    (liftField L (b.u t) !₂[liftCircle L (b.h t) z, 0, z] -
      liftField L (u_f t) !₂[liftCircle L (b.h t) z, 0, z]).ofLp 0
  let w_z : ℝ → ℝ → ℝ := fun t z =>
    (liftField L (b.u t) !₂[liftCircle L (b.h t) z, 0, z] -
      liftField L (u_f t) !₂[liftCircle L (b.h t) z, 0, z]).ofLp 2
  refine ⟨δ, χ, K_prof, B_f, M_w, B_u, B_p,
    hδ, hδL_left, hδL_right, hχ_cd, hχ_per, hχ_bd, hχ_one, hχ_zero,
    hK_comp, hK_band, hBf0, hMw0, hBu0, hBp0,
    f_cut, u_f, π_f, w_r, w_z, fun t ht => ?_⟩
  have hut_spec := (hPkg_t t ht).choose_spec.choose_spec
  have hUf_eq : u_f t = (hPkg_t t ht).choose := by dsimp only [u_f]; split_ifs; rfl
  have hPf_eq : π_f t = (hPkg_t t ht).choose_spec.choose := by dsimp only [π_f]; split_ifs; rfl
  have hStokes_f : ClassicalStokes 1 1 (f_cut t).val.val (u_f t) (π_f t) := by
    rw [hUf_eq, hPf_eq]; exact hut_spec.1
  have hBd_f : ∀ y ∈ liftedClosedTube (f_cut t).val.val,
      ‖liftField L (u_f t) y‖ ≤ B_u ∧ |liftField L (π_f t) y| ≤ B_p := by
    rw [hUf_eq, hPf_eq]; exact hut_spec.2.1
  have hG_eq : ∀ z : ℝ, liftCircle L (G (f_cut t)).val.val z =
      kinematicVelocity (f_cut t).val.val (u_f t) z := by
    rw [hUf_eq]; exact hut_spec.2.2
  obtain ⟨hf_cd, hf_bd_add, hf_formula, hf_agree, hf_jet4, J_f, hJf_bd⟩ := hf_cut_spec t ht
  have ht_life : t ∈ S08.BootstrapContinuation.lifespan (b.T₁ : WithTop ℝ) :=
    ⟨le_trans ht₀.1.le ht.1, WithTop.coe_lt_coe.mpr ht.2⟩
  have hStokes_b : ClassicalStokes 1 1 (b.h t) (b.u t) (b.π t) := b.hS08Evo.stokes t ht_life
  have hp_b : ∀ z : AddCircle L, 0 < b.h t z := b.hS08Evo.positive t ht_life
  have hp_f : ∀ z : AddCircle L, 0 < (f_cut t).val.val z := fun z =>
    lt_of_lt_of_le hc_min (hf_bd_add z).1
  have hb_cd := ht_pos_range t ht
  let v_diff : Cartesian → Cartesian := fun x => liftField L (b.u t) x - liftField L (u_f t) x
  let p_diff : Cartesian → ℝ := fun x => liftField L (b.π t) x - liftField L (π_f t) x
  have hPer_vdiff : ∀ (m : ℤ) (x : Cartesian), v_diff (x + m • !₂[0, 0, L]) = v_diff x := by
    intro m x
    have hProj : periodicProjection L (x + m • !₂[0, 0, L]) = periodicProjection L x := by
      refine Prod.ext ?_ ?_
      · ext i; fin_cases i <;> simp [periodicProjection]
      · simp only [periodicProjection]
        rw [PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul]
        simp only [Matrix.cons_val_two]
        change (((x 2 + (m : ℝ) * L : ℝ) : AddCircle L)) = (x 2 : AddCircle L)
        rw [← zsmul_eq_mul, QuotientAddGroup.eq]
        simp only [AddSubgroup.mem_zmultiples_iff]
        exact ⟨-m, by simp [zsmul_eq_mul]⟩
    simp only [v_diff, liftField, Function.comp_apply, hProj]
  have hLocComp : ∀ (comp_idx : Fin 3),
      ContDiffOn ℝ k (fun z => (v_diff !₂[liftCircle L (b.h t) z, 0, z]).ofLp comp_idx) (Ioo a_in b_in) ∧
      (∀ i ≤ k, ∀ z ∈ Icc a_in b_in,
        |iteratedDeriv i (fun y => (v_diff !₂[liftCircle L (b.h t) y, 0, y]).ofLp comp_idx) z| ≤ M_w) ∧
      (∀ z ∈ Icc a_in b_in, ∀ w ∈ Icc a_in b_in,
        |iteratedDeriv k (fun y => (v_diff !₂[liftCircle L (b.h t) y, 0, y]).ofLp comp_idx) z -
          iteratedDeriv k (fun y => (v_diff !₂[liftCircle L (b.h t) y, 0, y]).ofLp comp_idx) w| ≤
          M_w * dist z w ^ (1 / 2 : ℝ)) := by
    intro comp_idx
    have hLocalAt : ∀ z₀ ∈ Icc a_in b_in,
        ContDiffOn ℝ k (fun y => (v_diff !₂[liftCircle L (b.h t) y, 0, y]).ofLp comp_idx)
          (Ioo (z₀ - η_use) (z₀ + η_use)) ∧
        (∀ i ≤ k, ∀ y ∈ Ioo (z₀ - η_use) (z₀ + η_use),
          |iteratedDeriv i (fun y' => (v_diff !₂[liftCircle L (b.h t) y', 0, y']).ofLp comp_idx) y| ≤ M_base) ∧
        (∀ y₁ ∈ Ioo (z₀ - η_use) (z₀ + η_use), ∀ y₂ ∈ Ioo (z₀ - η_use) (z₀ + η_use),
          |iteratedDeriv k (fun y' => (v_diff !₂[liftCircle L (b.h t) y', 0, y']).ofLp comp_idx) y₁ -
            iteratedDeriv k (fun y' => (v_diff !₂[liftCircle L (b.h t) y', 0, y']).ofLp comp_idx) y₂| ≤
            M_base * dist y₁ y₂ ^ (1 / 2 : ℝ)) := by
      intro z₀ hz₀
      let m₀ : ℤ := toIcoDiv hL 0 z₀
      let z₀' : ℝ := toIcoMod hL 0 z₀
      have hz₀'_mem : z₀' ∈ Ico 0 L := toIcoMod_mem_Ico' hL z₀
      have hz₀_eq : z₀' + m₀ • L = z₀ := toIcoMod_add_toIcoDiv_zsmul hL 0 z₀
      obtain ⟨J_a, hJa_bd⟩ := hChart (f_cut t).val.val J_f hJf_bd hf_bd_add z₀' (Ico_subset_Icc_self hz₀'_mem)
      let χ_b : BoundaryChart (liftedTube (f_cut t).val.val)
          (tubeWallPoint L (f_cut t).val.val !₂[0, z₀']) R₀ k (1 / 2) K_chart :=
        tubeBoundaryChart hc_min (fun z => (hf_bd_add z).1) hR₀_cmin4 0 z₀' J_a hJa_bd
      let c' : Cartesian := tubeWallPoint L (f_cut t).val.val !₂[0, z₀']
      have hc'_eq : c' = !₂[liftCircle L (f_cut t).val.val z₀', 0, z₀'] := by
        simp [c', tubeWallPoint]
      let c₁ : ℝ := a_in - δ - m₀ • L
      let c₂ : ℝ := b_in + δ - m₀ • L
      have hc₁₂ : c₁ ≤ c₂ := by dsimp only [c₁, c₂]; linarith only [hab_in, hδ]
      have hAgreeShift : ∀ z ∈ Icc c₁ c₂, liftCircle L (b.h t) z = liftCircle L (f_cut t).val.val z := by
        intro z hz
        have hShiftMem : z + m₀ • L ∈ Icc (a_in - δ) (b_in + δ) :=
          ⟨by dsimp only [c₁] at hz; linarith only [hz.1],
           by dsimp only [c₂] at hz; linarith only [hz.2]⟩
        have hPerB := (liftCircle_periodic (b.h t)).zsmul m₀ z
        have hPerF := (liftCircle_periodic (f_cut t).val.val).zsmul m₀ z
        rw [← hPerB, ← hPerF]
        exact (hf_agree (z + m₀ • L) hShiftMem).symm
      have hBallZ : ∀ x ∈ Metric.closedBall c' R₀, x 2 ∈ Ioo c₁ c₂ := by
        intro x hx
        have hx2 : |x 2 - z₀'| ≤ R₀ := by
          have : |x 2 - c' 2| ≤ dist x c' := by
            rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
            exact (PiLp.norm_apply_le (x - c') 2).trans_eq (dist_eq_norm x c').symm
          have hc'2 : c' 2 = z₀' := by rw [hc'_eq]; rfl
          rw [hc'2] at this
          exact this.trans (Metric.mem_closedBall.mp hx)
        rw [abs_le] at hx2
        dsimp only [c₁, c₂]
        exact ⟨by linarith only [hx2.1, hz₀_eq, hz₀.1, hR₀_δ, hδ],
               by linarith only [hx2.2, hz₀_eq, hz₀.2, hR₀_δ, hδ]⟩
      have hLocSol := localWeakSolution_diff_on_agree_ball hb_cd hf_cd hp_b hp_f hStokes_b hStokes_f
        hc₁₂ hAgreeShift hBallZ (wall := χ_b.wallPairing) fun ψ => by
          simp [BoundaryChart.wallPairing]
      let g_t : AddCircle L → ℝ := (f_cut t).val.val
      have hTr0 : (LocalChart.boundary χ_b).TractionData 0 (k - 1) (1 / 2) 0 := by
        dsimp only [LocalChart.TractionData, LocalChart.boundary]
        have hEq0 : ((0 : Cartesian → Cartesian) ∘ χ_b.graphPoint) = 0 := rfl
        rw [hEq0]
        have hWpOpen : IsOpen χ_b.wallPatch := by
          have haCont : ContinuousOn χ_b.a (Metric.ball (0 : Transverse) R₀) :=
            (AppA.Lemma05ClosedPatchAlgebra.closedPatchJets_value_continuousOn χ_b.jets |>.mono
              subset_closure).congr fun w hw => (χ_b.jets.value_eq hw).symm
          have hGpCont : ContinuousOn χ_b.graphPoint (Metric.ball (0 : Transverse) R₀) := by
            refine continuousOn_const.add (χ_b.e.symm.continuous.comp_continuousOn ?_)
            refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn ?_
            refine continuousOn_pi.mpr fun i => ?_
            fin_cases i
            · exact (PiLp.continuous_apply 2 _ 0).continuousOn
            · exact (PiLp.continuous_apply 2 _ 1).continuousOn
            · exact haCont
          exact hGpCont.isOpen_inter_preimage
            (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Transverse) R₀)) Metric.isOpen_ball
        exact S07.Lemma02HolderBridge.holderData_zero hWpOpen (k - 1) (β := 1 / 2) (by norm_num)
      have hPhi0 : HolderData (liftedTube g_t ∩ Metric.ball c' R₀)
          (0 : Cartesian → Tensor) (k - 1) (1 / 2) 0 :=
        S07.Lemma02HolderBridge.holderData_zero
          ((isOpen_liftedTube (continuous_coinduced_dom.mpr hf_cd.continuous)).inter Metric.isOpen_ball)
          (k - 1) (by norm_num)
      have hd0 : HolderData (liftedTube g_t ∩ Metric.ball c' R₀)
          (0 : Cartesian → ℝ) (k - 1) (1 / 2) 0 :=
        S07.Lemma02HolderBridge.holderData_zero
          ((isOpen_liftedTube (continuous_coinduced_dom.mpr hf_cd.continuous)).inter Metric.isOpen_ball)
          (k - 1) (by norm_num)
      have hF0 : ForceBound (liftedTube g_t ∩ Metric.ball c' R₀) (1 / 2) 0 0 (k - 1) := by
        rw [show k - 1 = (k - 2) + 1 by omega]
        exact S07.Lemma02HolderBridge.forceBound_of_holderData
          (S07.Lemma02HolderBridge.holderData_zero
            ((isOpen_liftedTube (continuous_coinduced_dom.mpr hf_cd.continuous)).inter Metric.isOpen_ball)
            (k - 2) (by norm_num))
      obtain ⟨χ_loc, hχ_wall, hχ_tr⟩ := localChart_cast_order hk_loc.symm (LocalChart.boundary χ_b)
      have hLWS_cast : LocalWeakSolution 1 (liftedTube g_t ∩ Metric.ball c' R₀)
          (Metric.ball c' R₀) χ_loc.wallPairing v_diff (fderiv ℝ v_diff)
          p_diff 0 0 0 0 := by
        rw [hχ_wall]; exact hLocSol
      obtain ⟨ur, pr, Bu, Bp, hur_ae, _hpr_ae, hur_hd, _hpr_hd, hBuBp_bd, _⟩ :=
        hLocReg (liftedTube g_t) c' χ_loc
          v_diff (fderiv ℝ v_diff) p_diff 0 0 0 0 0 0 0 0 hLWS_cast hF0 hPhi0 hd0
          ((hχ_tr 0 (k - 1) (1 / 2) 0).mpr hTr0)
      let Q_r := liftedTube g_t ∩ Metric.ball c' r₀
      have hur_hd_k : HolderData Q_r ur k (1 / 2) Bu := by
        obtain ⟨J_u0, hJu0⟩ := hur_hd
        exact closedPatchJets_cast_order (by omega : (k - 1) + 1 = k) J_u0 hJu0
      have hQr_open : IsOpen Q_r :=
        (isOpen_liftedTube (continuous_coinduced_dom.mpr hf_cd.continuous)).inter Metric.isOpen_ball
      have hTubeEqQr : Q_r ⊆ liftedTube (b.h t) := fun x hx => by
        have hxCl : x ∈ Metric.closedBall c' R₀ := Metric.ball_subset_closedBall (hx.2.trans_le hrR.le)
        have hz := hAgreeShift (x 2) (Ioo_subset_Icc_self (hBallZ x hxCl))
        have hx1 := hx.1
        rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp_f] at hx1
        rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp_b]
        simpa only [hz] using hx1
      have hur_eqOn : EqOn ur v_diff Q_r := by
        intro x hx
        by_contra hne
        obtain ⟨J_ur, _⟩ := hur_hd_k
        have hur_cont : ContinuousOn ur Q_r :=
          (AppA.Lemma05ClosedPatchAlgebra.closedPatchJets_value_continuousOn J_ur |>.mono subset_closure).congr
            fun y hy => (J_ur.value_eq hy).symm
        have hv_cont : ContinuousOn v_diff Q_r :=
          ((hStokes_b.velocityInterior.continuousOn.mono hTubeEqQr).sub
            (hStokes_f.velocityInterior.continuousOn.mono Set.inter_subset_left))
        have hOpenDiff : IsOpen {y ∈ Q_r | ur y ≠ v_diff y} := by
          have hSetEq : {y ∈ Q_r | ur y ≠ v_diff y} =
              Q_r ∩ (fun y => ur y - v_diff y) ⁻¹' ({0} : Set Cartesian)ᶜ := by
            ext y; simp [sub_eq_zero]
          rw [hSetEq]
          exact (hur_cont.sub hv_cont).isOpen_inter_preimage hQr_open isClosed_singleton.isOpen_compl
        have hPosVol : 0 < volume {y ∈ Q_r | ur y ≠ v_diff y} :=
          hOpenDiff.measure_pos volume ⟨x, hx, hne⟩
        have hZeroVol : volume {y ∈ Q_r | ur y ≠ v_diff y} = 0 := by
          have hSubAe : {y ∈ Q_r | ur y ≠ v_diff y} ⊆ Q_r := fun _ hy => hy.1
          have hEqR : (volume.restrict Q_r) {y ∈ Q_r | ur y ≠ v_diff y} =
              volume {y ∈ Q_r | ur y ≠ v_diff y} := by
            rw [Measure.restrict_apply hOpenDiff.measurableSet, Set.inter_eq_left.mpr hSubAe]
          rw [← hEqR]
          have h1 : volume.restrict Q_r {y ∈ Q_r | ur y ≠ v_diff y} ≤ volume.restrict Q_r {y | ur y ≠ v_diff y} :=
            measure_mono fun _ hy => hy.2
          exact le_antisymm (h1.trans_eq (ae_iff.mp hur_ae)) zero_le
        exact hPosVol.ne' hZeroVol
      let Q_R := liftedTube g_t ∩ Metric.ball c' R₀
      have hQR_open : IsOpen Q_R :=
        (isOpen_liftedTube (continuous_coinduced_dom.mpr hf_cd.continuous)).inter Metric.isOpen_ball
      have hQR_sub_b : Q_R ⊆ liftedTube (b.h t) := fun x hx => by
        have hz := hAgreeShift (x 2) (Ioo_subset_Icc_self (hBallZ x (Metric.ball_subset_closedBall hx.2)))
        have hx1 := hx.1
        rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp_f] at hx1
        rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp_b]
        simpa only [hz] using hx1
      have hc'_per : c' + m₀ • !₂[0, 0, L] = tubeWallPoint L (b.h t) !₂[0, z₀] := by
        have hz0' := hf_agree z₀ ⟨by linarith only [hz₀.1, hδ], by linarith only [hz₀.2, hδ]⟩
        have hPerF : liftCircle L g_t z₀' = liftCircle L g_t z₀ := by
          rw [← hz₀_eq]; exact ((liftCircle_periodic _).zsmul m₀ z₀').symm
        ext i; fin_cases i
        · simp [hc'_eq, tubeWallPoint]
          exact hPerF.trans hz0'
        · simp [hc'_eq, tubeWallPoint]
        · simp [hc'_eq, tubeWallPoint]
          simpa only [zsmul_eq_mul] using hz₀_eq
      have hL2_shift_eq : ∀ {E : Type} [NormedAddCommGroup E] (g : PeriodicSpace L → E),
          AEStronglyMeasurable (liftField L g) (volume.restrict (liftedTube (b.h t) ∩
            Metric.ball (tubeWallPoint L (b.h t) !₂[0, z₀]) R₀)) →
          l2Norm (liftedTube (b.h t) ∩ Metric.ball c' R₀) (liftField L g) =
            l2Norm (liftedTube (b.h t) ∩ Metric.ball (tubeWallPoint L (b.h t) !₂[0, z₀]) R₀) (liftField L g) := by
        intro E _ g hg_meas
        unfold l2Norm
        let vShift : Cartesian := m₀ • !₂[0, 0, L]
        have hPres : MeasurePreserving (fun x : Cartesian => x + vShift) volume volume :=
          measurePreserving_add_right volume vShift
        have hSet : (fun x : Cartesian => x + vShift) ⁻¹'
            (liftedTube (b.h t) ∩ Metric.ball (tubeWallPoint L (b.h t) !₂[0, z₀]) R₀) =
            liftedTube (b.h t) ∩ Metric.ball c' R₀ := by
          ext x
          have hPerT : x + vShift ∈ liftedTube (b.h t) ↔ x ∈ liftedTube (b.h t) := by
            simp only [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp_b]
            have hPer1 : liftCircle L (b.h t) ((x + vShift) 2) = liftCircle L (b.h t) (x 2) := by
              rw [PiLp.add_apply, PiLp.smul_apply]
              change liftCircle L (b.h t) (x 2 + m₀ • L) = _
              exact (liftCircle_periodic _).zsmul m₀ (x 2)
            have hT0 : ((periodicProjection L (x + vShift)).1) = (periodicProjection L x).1 := by
              ext j; fin_cases j <;> simp [periodicProjection, vShift]
            rw [hT0, hPer1]
          have hBall : x + vShift ∈ Metric.ball (tubeWallPoint L (b.h t) !₂[0, z₀]) R₀ ↔
              x ∈ Metric.ball c' R₀ := by
            rw [← hc'_per, Metric.mem_ball, Metric.mem_ball, dist_add_right]
          exact hPerT.and hBall
        have hFunEq : (fun x => liftField L g (x + vShift)) = liftField L g := by
          ext x
          have hProj : periodicProjection L (x + vShift) = periodicProjection L x := by
            refine Prod.ext ?_ ?_
            · ext j; fin_cases j <;> simp [periodicProjection, vShift]
            · simp only [periodicProjection]
              rw [PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul]
              simp only [Matrix.cons_val_two]
              change (((x 2 + (m₀ : ℝ) * L : ℝ) : AddCircle L)) = (x 2 : AddCircle L)
              rw [← zsmul_eq_mul, QuotientAddGroup.eq]
              simp only [AddSubgroup.mem_zmultiples_iff]
              exact ⟨-m₀, by simp [zsmul_eq_mul]⟩
          simp [liftField, hProj]
        have hMp := hPres.restrict_preimage_emb (measurableEmbedding_addRight vShift)
          (liftedTube (b.h t) ∩ Metric.ball (tubeWallPoint L (b.h t) !₂[0, z₀]) R₀)
        rw [hSet] at hMp
        have hCompEq := eLpNorm_comp_measurePreserving (p := 2) hg_meas hMp
        conv_lhs => rw [← hFunEq]
        exact congrArg ENNReal.toReal hCompEq
      have hQR_eq : Q_R = liftedTube (b.h t) ∩ Metric.ball c' R₀ := by
        ext x
        constructor
        · intro hx; exact ⟨hQR_sub_b hx, hx.2⟩
        · intro hx
          have hz := hAgreeShift (x 2) (Ioo_subset_Icc_self (hBallZ x (Metric.ball_subset_closedBall hx.2)))
          have hx1 := hx.1
          rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp_b] at hx1
          refine ⟨?_, hx.2⟩
          rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp_f]
          simpa only [← hz] using hx1
      have hBallBd := hh_l2 t ht (tubeWallPoint L (b.h t) !₂[0, z₀]) R₀
        (by simp [tubeWallPoint]; exact ⟨by linarith only [ha, hz₀.1], by linarith only [hb, hz₀.2]⟩)
        hR₀ hR₀_cmin
      have hL2_vdiff : l2Norm Q_R v_diff ≤ B_l2u := by
        have hMb : MemLp (liftField L (b.u t)) 2 (volume.restrict Q_R) := by
          rw [hQR_eq]
          let K_b := liftedClosedTube (b.h t) ∩ Metric.closedBall c' R₀
          have hKb : IsCompact K_b := (isCompact_closedBall c' R₀).inter_left
            (isClosed_closure.preimage (continuous_periodicProjection L))
          exact memLp_two_of_compact_superset
            ((isOpen_liftedTube (continuous_coinduced_dom.mpr hb_cd.continuous)).inter Metric.isOpen_ball).measurableSet
            (K := K_b)
            (fun x hx => ⟨subset_closure hx.1, Metric.ball_subset_closedBall hx.2⟩)
            hKb Set.inter_subset_right (hStokes_b.velocityClosure.continuousOn.mono Set.inter_subset_left)
            (fun _ _ => rfl)
        have hMb_orig : AEStronglyMeasurable (liftField L (b.u t))
            (volume.restrict (liftedTube (b.h t) ∩ Metric.ball (tubeWallPoint L (b.h t) !₂[0, z₀]) R₀)) :=
          (hStokes_b.velocityInterior.continuousOn.mono Set.inter_subset_left).aestronglyMeasurable
            ((isOpen_liftedTube (continuous_coinduced_dom.mpr hb_cd.continuous)).inter Metric.isOpen_ball).measurableSet
        have hMf : MemLp (liftField L (u_f t)) 2 (volume.restrict Q_R) := by
          let K_f := liftedClosedTube g_t ∩ Metric.closedBall c' R₀
          have hKf : IsCompact K_f := (isCompact_closedBall c' R₀).inter_left
            (isClosed_closure.preimage (continuous_periodicProjection L))
          exact memLp_two_of_compact_superset hQR_open.measurableSet (K := K_f)
            (fun x hx => ⟨subset_closure hx.1, Metric.ball_subset_closedBall hx.2⟩)
            hKf Set.inter_subset_right (hStokes_f.velocityClosure.continuousOn.mono Set.inter_subset_left)
            (fun _ _ => rfl)
        have hSub := l2Norm_sub_le_of_memLp hMb hMf
        have hB1 : l2Norm Q_R (liftField L (b.u t)) ≤ L_u := by
          have hSh := hL2_shift_eq (E := Cartesian) (b.u t) hMb_orig
          rw [hQR_eq, hSh]; exact hBallBd.1
        have hB2 : l2Norm Q_R (liftField L (u_f t)) ≤ B_u * volBall :=
          l2Norm_le_bound_ball hBu0 Set.inter_subset_right
            (fun y hy => (hBd_f y (subset_closure hy.1)).1) hQR_open.measurableSet
        exact hSub.trans (add_le_add hB1 hB2)
      have hL2_pdiff : l2Norm Q_R p_diff ≤ B_l2p := by
        have hMb : MemLp (liftField L (b.π t)) 2 (volume.restrict Q_R) := by
          rw [hQR_eq]
          let K_b := liftedClosedTube (b.h t) ∩ Metric.closedBall c' R₀
          have hKb : IsCompact K_b := (isCompact_closedBall c' R₀).inter_left
            (isClosed_closure.preimage (continuous_periodicProjection L))
          exact memLp_two_of_compact_superset
            ((isOpen_liftedTube (continuous_coinduced_dom.mpr hb_cd.continuous)).inter Metric.isOpen_ball).measurableSet
            (K := K_b)
            (fun x hx => ⟨subset_closure hx.1, Metric.ball_subset_closedBall hx.2⟩)
            hKb Set.inter_subset_right (hStokes_b.pressureClosure.mono Set.inter_subset_left) (fun _ _ => rfl)
        have hMb_orig : AEStronglyMeasurable (liftField L (b.π t))
            (volume.restrict (liftedTube (b.h t) ∩ Metric.ball (tubeWallPoint L (b.h t) !₂[0, z₀]) R₀)) :=
          (hStokes_b.pressureInterior.continuousOn.mono Set.inter_subset_left).aestronglyMeasurable
            ((isOpen_liftedTube (continuous_coinduced_dom.mpr hb_cd.continuous)).inter Metric.isOpen_ball).measurableSet
        have hMf : MemLp (liftField L (π_f t)) 2 (volume.restrict Q_R) := by
          let K_f := liftedClosedTube g_t ∩ Metric.closedBall c' R₀
          have hKf : IsCompact K_f := (isCompact_closedBall c' R₀).inter_left
            (isClosed_closure.preimage (continuous_periodicProjection L))
          exact memLp_two_of_compact_superset hQR_open.measurableSet (K := K_f)
            (fun x hx => ⟨subset_closure hx.1, Metric.ball_subset_closedBall hx.2⟩)
            hKf Set.inter_subset_right (hStokes_f.pressureClosure.mono Set.inter_subset_left) (fun _ _ => rfl)
        have hSub := l2Norm_sub_le_of_memLp hMb hMf
        have hB1 : l2Norm Q_R (liftField L (b.π t)) ≤ L_p := by
          have hSh := hL2_shift_eq (E := ℝ) (b.π t) hMb_orig
          rw [hQR_eq, hSh]; exact hBallBd.2
        have hB2 : l2Norm Q_R (liftField L (π_f t)) ≤ B_p * volBall :=
          l2Norm_le_bound_ball hBp0 Set.inter_subset_right
            (fun y hy => (hBd_f y (subset_closure hy.1)).2) hQR_open.measurableSet
        exact hSub.trans (add_le_add hB1 hB2)
      have hBu_le : Bu ≤ C_loc * (B_l2u + B_l2p) := by
        obtain ⟨J_ur, M_u, H_u, ⟨hMu_nn, hHu_nn, _, _⟩, hSum_u⟩ := hur_hd_k
        have hBu0 : 0 ≤ Bu := by
          have hMnn : ∀ j ∈ Finset.range (k + 1), 0 ≤ M_u j := fun j hj =>
            hMu_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          linarith only [Finset.sum_nonneg hMnn, hHu_nn, hSum_u]
        obtain ⟨J_pr, M_p, H_p, ⟨hMp_nn, hHp_nn, _, _⟩, hSum_p⟩ := _hpr_hd
        have hBp0_ur : 0 ≤ Bp := by
          have hMnn : ∀ j ∈ Finset.range ((k - 1) + 1), 0 ≤ M_p j := fun j hj =>
            hMp_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          linarith only [Finset.sum_nonneg hMnn, hHp_nn, hSum_p]
        have hSum := hBuBp_bd
        simp only [zero_add] at hSum
        calc
          Bu ≤ Bu + Bp := le_add_of_nonneg_right hBp0_ur
          _ ≤ C_loc * (l2Norm Q_R v_diff + l2Norm Q_R p_diff) := hSum
          _ ≤ C_loc * (B_l2u + B_l2p) :=
              mul_le_mul_of_nonneg_left (add_le_add hL2_vdiff hL2_pdiff) hCloc0
      let φ_eps : ℝ → ℝ → Cartesian := fun ε z' =>
        !₂[(1 - δ_ε * ε) * liftCircle L g_t z', 0, z']
      let f_eps_comp : ℝ → ℝ → ℝ := fun ε z' => (v_diff (φ_eps ε z')).ofLp comp_idx
      let f_lim_comp : ℝ → ℝ := fun z' =>
        (v_diff !₂[liftCircle L g_t z', 0, z']).ofLp comp_idx
      have hMapsTo : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
          Set.MapsTo (φ_eps ε) (Ioo (z₀' - η_loc) (z₀' + η_loc)) Q_r := by
        intro ε hε z' hz'
        have hScale : 0 < 1 - δ_ε * ε := by nlinarith only [hε.1, hε.2, hδε, hδε_le]
        have hScale_lt : 1 - δ_ε * ε < 1 := by nlinarith only [hε.1, hδε]
        have hPos_gt : 0 < liftCircle L g_t z' := hp_f (z' : AddCircle L)
        have hTube : φ_eps ε z' ∈ liftedTube g_t := by
          rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp_f]
          have hT0 : ((periodicProjection L (φ_eps ε z')).1) =
              !₂[(1 - δ_ε * ε) * liftCircle L g_t z', 0] := rfl
          have hNorm0 : ‖((periodicProjection L (φ_eps ε z')).1)‖ =
              (1 - δ_ε * ε) * liftCircle L g_t z' := by
            rw [hT0]
            have hEq : !₂[(1 - δ_ε * ε) * liftCircle L g_t z', (0 : ℝ)] =
                ((1 - δ_ε * ε) * liftCircle L g_t z') •
                  PiLp.single 2 (0 : Fin 2) (1 : ℝ) := by
              ext i; fin_cases i <;> simp
            rw [hEq, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
              abs_of_pos (mul_pos hScale hPos_gt)]
          rw [hNorm0]
          change (1 - δ_ε * ε) * liftCircle L g_t z' < liftCircle L g_t z'
          nlinarith only [hScale_lt, hPos_gt]
        have hBall : φ_eps ε z' ∈ Metric.ball c' r₀ := by
          rw [Metric.mem_ball, dist_eq_norm, hc'_eq]
          have hDerivF : ∀ y : ℝ, |deriv (liftCircle L g_t) y| ≤ B_f := fun y => by
            obtain ⟨M_f, _, ⟨hMf_nn, hHf_nn, hJet_le, _⟩, hSum_f⟩ := hJf_bd
            have h1 := hJet_le 1 (by omega) y (by rw [closure_univ]; exact Set.mem_univ y)
            rw [J_f.agree 1 (by omega) (Set.mem_univ y), iteratedFDerivWithin_univ,
              norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, Real.norm_eq_abs] at h1
            have hM1_le : M_f 1 ≤ B_f := by
              have hS := Finset.single_le_sum (f := M_f)
                (fun j hj => hMf_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
                (Finset.mem_range.mpr (by omega : 1 < k + 1))
              linarith only [hS, hSum_f, hHf_nn]
            exact h1.trans hM1_le
          have hLipF : |liftCircle L g_t z' - liftCircle L g_t z₀'| ≤ B_f * |z' - z₀'| := by
            have hLip : LipschitzWith (Real.toNNReal B_f) (liftCircle L g_t) := by
              refine lipschitzWith_of_nnnorm_deriv_le (hf_cd.differentiable (by simp)) fun y => ?_
              rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal B_f hBf0]
              exact hDerivF y
            simpa only [Real.dist_eq, Real.coe_toNNReal B_f hBf0] using hLip.dist_le_mul z' z₀'
          have hDistZ : |z' - z₀'| < η_loc := abs_lt.mpr ⟨by linarith only [hz'.1], by linarith only [hz'.2]⟩
          have hPart1 : |liftCircle L g_t z' - liftCircle L g_t z₀'| < r₀ / 4 := by
            have h1 : B_f * |z' - z₀'| ≤ B_f * (r₀ / (4 * (B_f + 1))) :=
              mul_le_mul_of_nonneg_left (hDistZ.le.trans (min_le_left _ _)) hBf0
            have h2 : B_f * (r₀ / (4 * (B_f + 1))) < r₀ / 4 := by
              rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
              nlinarith only [hBf0, hr₀]
            exact hLipF.trans_lt (h1.trans_lt h2)
          have hPart2 : |δ_ε * ε * liftCircle L g_t z'| < r₀ / 4 := by
            have hBnd : liftCircle L g_t z' ≤ R_max := (hf_bd_add (z' : AddCircle L)).2
            rw [abs_of_nonneg (mul_nonneg (mul_nonneg hδε.le hε.1.le) hPos_gt.le)]
            have h1 : δ_ε * ε * liftCircle L g_t z' ≤
                (r₀ / (4 * (R_max + 1))) * (1 / 2) * R_max := by
              refine mul_le_mul (mul_le_mul (min_le_right _ _) hε.2.le hε.1.le (by positivity))
                hBnd hPos_gt.le (by positivity)
            have h2 : (r₀ / (4 * (R_max + 1))) * (1 / 2) * R_max < r₀ / 4 := by
              calc
                (r₀ / (4 * (R_max + 1))) * (1 / 2) * R_max
                    ≤ (r₀ / (4 * (R_max + 1))) * 1 * R_max := by gcongr; norm_num
                _ = r₀ * R_max / (4 * (R_max + 1)) := by ring
                _ < r₀ / 4 := by
                    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
                    nlinarith only [hc_min, hc_le, hr₀]
            exact h1.trans_lt h2
          have hPart3 : |z' - z₀'| < r₀ / 4 := hDistZ.trans_le (min_le_right _ _)
          have hNormV : ‖φ_eps ε z' - !₂[liftCircle L g_t z₀', 0, z₀']‖ ≤
              |(1 - δ_ε * ε) * liftCircle L g_t z' - liftCircle L g_t z₀'| + |z' - z₀'| := by
            have hEqD : φ_eps ε z' - !₂[liftCircle L g_t z₀', 0, z₀'] =
                ((1 - δ_ε * ε) * liftCircle L g_t z' - liftCircle L g_t z₀') •
                  PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
                  (z' - z₀') • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
              ext i; fin_cases i <;> simp [φ_eps]
            rw [hEqD]
            refine (norm_add_le _ _).trans_eq ?_
            simp [norm_smul, PiLp.norm_single]
          have hTri : |(1 - δ_ε * ε) * liftCircle L g_t z' - liftCircle L g_t z₀'| ≤
              |liftCircle L g_t z' - liftCircle L g_t z₀'| + |δ_ε * ε * liftCircle L g_t z'| := by
            rw [show (1 - δ_ε * ε) * liftCircle L g_t z' - liftCircle L g_t z₀' =
                (liftCircle L g_t z' - liftCircle L g_t z₀') - δ_ε * ε * liftCircle L g_t z' by ring]
            exact abs_sub _ _
          linarith only [hNormV, hTri, hPart1, hPart2, hPart3, hr₀]
        exact ⟨hTube, hBall⟩
      have hF_bd_real : ∀ i ≤ k, ∀ z : ℝ, |iteratedDeriv i (liftCircle L g_t) z| ≤ B_f := by
        intro i hi z
        obtain ⟨M_f, _, ⟨hMf_nn, hHf_nn, hJet_le, _⟩, hSum_f⟩ := hJf_bd
        have h1 := hJet_le i hi z (by rw [closure_univ]; exact Set.mem_univ z)
        rw [J_f.agree i hi (Set.mem_univ z), iteratedFDerivWithin_univ,
          norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h1
        have hMi_le : M_f i ≤ B_f := by
          have hS := Finset.single_le_sum (f := M_f)
            (fun j hj => hMf_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
            (Finset.mem_range.mpr (by omega : i < k + 1))
          linarith only [hS, hSum_f, hHf_nn]
        exact h1.trans hMi_le
      have hF_hol_real : ∀ z w : ℝ,
          |iteratedDeriv k (liftCircle L g_t) z - iteratedDeriv k (liftCircle L g_t) w| ≤
            B_f * dist z w ^ (1 / 2 : ℝ) := by
        intro z w
        by_cases hzw : z = w
        · subst hzw; simp
        obtain ⟨M_f, H_f, ⟨hMf_nn, _, _, hHol_le⟩, hSum_f⟩ := hJf_bd
        have hInc := hHol_le z (by rw [closure_univ]; exact Set.mem_univ z)
          w (by rw [closure_univ]; exact Set.mem_univ w) hzw
        rw [J_f.agree k le_rfl (Set.mem_univ z), J_f.agree k le_rfl (Set.mem_univ w),
          iteratedFDerivWithin_univ] at hInc
        have hOp : |iteratedDeriv k (liftCircle L g_t) z - iteratedDeriv k (liftCircle L g_t) w| ≤
            ‖iteratedFDeriv ℝ k (liftCircle L g_t) z - iteratedFDeriv ℝ k (liftCircle L g_t) w‖ := by
          have hEv := ContinuousMultilinearMap.le_opNorm
            (iteratedFDeriv ℝ k (liftCircle L g_t) z - iteratedFDeriv ℝ k (liftCircle L g_t) w)
            (fun _ : Fin k => (1 : ℝ))
          simpa only [sub_apply, ← iteratedDeriv_eq_iteratedFDeriv,
            Real.norm_eq_abs, norm_one, Finset.prod_const_one, mul_one] using hEv
        have hH_le : H_f ≤ B_f := by
          have hS := Finset.sum_nonneg fun j hj =>
            hMf_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          linarith only [hS, hSum_f]
        exact hOp.trans (hInc.trans (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg _)))
      have hk_max : k = max 1 k := (max_eq_right (by omega : 1 ≤ k)).symm
      have hCd_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
          ContDiffOn ℝ k (f_eps_comp ε) (Ioo (z₀' - η_loc) (z₀' + η_loc)) := by
        intro ε hε
        have hScale : 0 < 1 - δ_ε * ε := by nlinarith only [hε.1, hε.2, hδε, hδε_le]
        have hScale1 : 1 - δ_ε * ε ≤ 1 := by nlinarith only [hε.1, hδε]
        obtain ⟨Jφ0, hJφ0⟩ := closedPatchJets_liftCircle_coord_vec hL hf_cd hk5 hBf0 hF_bd_real hF_hol_real
          (by linarith only [hη_loc] : z₀' - η_loc < z₀' + η_loc)
          (B_z := L + η_loc)
          (fun z hz => abs_le.mpr ⟨by linarith only [hz.1, hz₀'_mem.1, hη_loc, hL],
            by linarith only [hz.2, hz₀'_mem.2, hη_loc, hL]⟩)
          hScale.le hScale1
        obtain ⟨Jφ, hJφ⟩ := closedPatchJets_cast_order hk_max Jφ0 hJφ0
        obtain ⟨J_ur, hJur_bd⟩ := hur_hd_k
        obtain ⟨J_comp, _⟩ := hAlg (convex_Ioo _ _) (hMapsTo ε hε) Jφ J_ur hJφ hJur_bd
        have hCd_ur : ContDiffOn ℝ k (ur ∘ φ_eps ε) (Ioo (z₀' - η_loc) (z₀' + η_loc)) :=
          J_comp.contDiffOn
        have hCd_eq : ContDiffOn ℝ k (v_diff ∘ φ_eps ε) (Ioo (z₀' - η_loc) (z₀' + η_loc)) :=
          hCd_ur.congr fun z hz => (hur_eqOn (hMapsTo ε hε hz)).symm
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) comp_idx).contDiff (n := (k : ℕ))).comp_contDiffOn hCd_eq
      have hBd_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ i ≤ k, ∀ z ∈ Ioo (z₀' - η_loc) (z₀' + η_loc),
          |iteratedDeriv i (f_eps_comp ε) z| ≤ M_base := by
        intro ε hε i hi z hz
        have hScale : 0 < 1 - δ_ε * ε := by nlinarith only [hε.1, hε.2, hδε, hδε_le]
        have hScale1 : 1 - δ_ε * ε ≤ 1 := by nlinarith only [hε.1, hδε]
        obtain ⟨Jφ0, hJφ0⟩ := closedPatchJets_liftCircle_coord_vec hL hf_cd hk5 hBf0 hF_bd_real hF_hol_real
          (by linarith only [hη_loc] : z₀' - η_loc < z₀' + η_loc)
          (B_z := L + η_loc)
          (fun z hz => abs_le.mpr ⟨by linarith only [hz.1, hz₀'_mem.1, hη_loc, hL],
            by linarith only [hz.2, hz₀'_mem.2, hη_loc, hL]⟩)
          hScale.le hScale1
        obtain ⟨Jφ, hJφ⟩ := closedPatchJets_cast_order hk_max Jφ0 hJφ0
        obtain ⟨J_ur, hJur_bd⟩ := hur_hd_k
        obtain ⟨J_comp, hJcomp_bd⟩ := hAlg (convex_Ioo _ _) (hMapsTo ε hε) Jφ J_ur hJφ hJur_bd
        obtain ⟨M_c, H_c, ⟨hMc_nn, hHc_nn, hJet_c, _⟩, hSum_c⟩ := hJcomp_bd
        have hJ_le : ‖J_comp.jet i z‖ ≤ C_alg * Bu := by
          have h1 := hJet_c i hi z (subset_closure hz)
          have hMi : M_c i ≤ C_alg * Bu := by
            have hS := Finset.single_le_sum (f := M_c)
              (fun j hj => hMc_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
              (Finset.mem_range.mpr (by omega : i < k + 1))
            linarith only [hS, hSum_c, hHc_nn]
          exact h1.trans hMi
        have hEq_f : EqOn (ur ∘ φ_eps ε) (v_diff ∘ φ_eps ε) (Ioo (z₀' - η_loc) (z₀' + η_loc)) :=
          fun y hy => hur_eqOn (hMapsTo ε hε hy)
        have hIter_eq_f : iteratedDeriv i (ur ∘ φ_eps ε) z = iteratedDeriv i (v_diff ∘ φ_eps ε) z :=
          (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) hEq_f).iteratedDeriv_eq i
        have hProj_iter : iteratedDeriv i (f_eps_comp ε) z =
            (iteratedDeriv i (v_diff ∘ φ_eps ε) z).ofLp comp_idx := by
          have hCdV : ContDiffAt ℝ i (v_diff ∘ φ_eps ε) z :=
            (((J_comp.contDiffOn.congr (fun y hy => (hEq_f hy).symm)).contDiffAt
              (isOpen_Ioo.mem_nhds hz)).of_le (by exact_mod_cast hi))
          exact iteratedDeriv_ofLp_comp (v_diff ∘ φ_eps ε) comp_idx i z hCdV
        rw [hProj_iter, ← hIter_eq_f]
        have hCoord_le : |(iteratedDeriv i (ur ∘ φ_eps ε) z).ofLp comp_idx| ≤
            ‖iteratedDeriv i (ur ∘ φ_eps ε) z‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (iteratedDeriv i (ur ∘ φ_eps ε) z) comp_idx
        have hNorm_eq : ‖iteratedDeriv i (ur ∘ φ_eps ε) z‖ = ‖J_comp.jet i z‖ := by
          rw [J_comp.agree i hi hz, iteratedFDerivWithin_of_isOpen (n := i) isOpen_Ioo hz,
            norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          rfl
        exact hCoord_le.trans (hNorm_eq.le.trans (hJ_le.trans (mul_le_mul_of_nonneg_left hBu_le hCalg0)))
      have hHol_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ z₁ ∈ Ioo (z₀' - η_loc) (z₀' + η_loc),
          ∀ z₂ ∈ Ioo (z₀' - η_loc) (z₀' + η_loc),
          |iteratedDeriv k (f_eps_comp ε) z₁ - iteratedDeriv k (f_eps_comp ε) z₂| ≤
            M_base * dist z₁ z₂ ^ (1 / 2 : ℝ) := by
        intro ε hε z₁ hz₁ z₂ hz₂
        by_cases h12 : z₁ = z₂
        · subst h12; simp
        have hScale : 0 < 1 - δ_ε * ε := by nlinarith only [hε.1, hε.2, hδε, hδε_le]
        have hScale1 : 1 - δ_ε * ε ≤ 1 := by nlinarith only [hε.1, hδε]
        obtain ⟨Jφ0, hJφ0⟩ := closedPatchJets_liftCircle_coord_vec hL hf_cd hk5 hBf0 hF_bd_real hF_hol_real
          (by linarith only [hη_loc] : z₀' - η_loc < z₀' + η_loc)
          (B_z := L + η_loc)
          (fun z hz => abs_le.mpr ⟨by linarith only [hz.1, hz₀'_mem.1, hη_loc, hL],
            by linarith only [hz.2, hz₀'_mem.2, hη_loc, hL]⟩)
          hScale.le hScale1
        obtain ⟨Jφ, hJφ⟩ := closedPatchJets_cast_order hk_max Jφ0 hJφ0
        obtain ⟨J_ur, hJur_bd⟩ := hur_hd_k
        obtain ⟨J_comp, hJcomp_bd⟩ := hAlg (convex_Ioo _ _) (hMapsTo ε hε) Jφ J_ur hJφ hJur_bd
        obtain ⟨M_c, H_c, ⟨hMc_nn, _, _, hHol_c⟩, hSum_c⟩ := hJcomp_bd
        have hH_le : H_c ≤ C_alg * Bu := by
          have hS := Finset.sum_nonneg fun j hj =>
            hMc_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          linarith only [hS, hSum_c]
        have hInc := (hHol_c z₁ (subset_closure hz₁) z₂ (subset_closure hz₂) h12).trans
          (mul_le_mul_of_nonneg_right (hH_le.trans (mul_le_mul_of_nonneg_left hBu_le hCalg0))
            (Real.rpow_nonneg dist_nonneg _))
        have hEq_f : EqOn (ur ∘ φ_eps ε) (v_diff ∘ φ_eps ε) (Ioo (z₀' - η_loc) (z₀' + η_loc)) :=
          fun y hy => hur_eqOn (hMapsTo ε hε hy)
        have hProj_eq : ∀ z ∈ Ioo (z₀' - η_loc) (z₀' + η_loc),
            iteratedDeriv k (f_eps_comp ε) z = (iteratedDeriv k (ur ∘ φ_eps ε) z).ofLp comp_idx := fun z hz => by
          have hIter_eq_f := (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) hEq_f).iteratedDeriv_eq k
          have hCdV : ContDiffAt ℝ k (v_diff ∘ φ_eps ε) z :=
            (J_comp.contDiffOn.congr (fun y hy => (hEq_f hy).symm)).contDiffAt (isOpen_Ioo.mem_nhds hz)
          change iteratedDeriv k (fun y => ((v_diff ∘ φ_eps ε) y).ofLp comp_idx) z = _
          rw [iteratedDeriv_ofLp_comp (v_diff ∘ φ_eps ε) comp_idx k z hCdV, hIter_eq_f]
        rw [hProj_eq z₁ hz₁, hProj_eq z₂ hz₂]
        have hCoord : |((iteratedDeriv k (ur ∘ φ_eps ε) z₁ -
            iteratedDeriv k (ur ∘ φ_eps ε) z₂)).ofLp comp_idx| ≤
            ‖iteratedDeriv k (ur ∘ φ_eps ε) z₁ - iteratedDeriv k (ur ∘ φ_eps ε) z₂‖ := by
          simpa only [Real.norm_eq_abs] using
            PiLp.norm_apply_le (iteratedDeriv k (ur ∘ φ_eps ε) z₁ - iteratedDeriv k (ur ∘ φ_eps ε) z₂) comp_idx
        have hOp : ‖iteratedDeriv k (ur ∘ φ_eps ε) z₁ - iteratedDeriv k (ur ∘ φ_eps ε) z₂‖ ≤
            ‖J_comp.jet k z₁ - J_comp.jet k z₂‖ := by
          rw [J_comp.agree k le_rfl hz₁, J_comp.agree k le_rfl hz₂,
            iteratedFDerivWithin_of_isOpen (n := k) isOpen_Ioo hz₁,
            iteratedFDerivWithin_of_isOpen (n := k) isOpen_Ioo hz₂]
          have hEv := ContinuousMultilinearMap.le_opNorm
            (iteratedFDeriv ℝ k (ur ∘ φ_eps ε) z₁ - iteratedFDeriv ℝ k (ur ∘ φ_eps ε) z₂)
            (fun _ : Fin k => (1 : ℝ))
          change ‖iteratedDeriv k (ur ∘ φ_eps ε) z₁ - iteratedDeriv k (ur ∘ φ_eps ε) z₂‖ ≤
            ‖iteratedFDeriv ℝ k (ur ∘ φ_eps ε) z₁ - iteratedFDeriv ℝ k (ur ∘ φ_eps ε) z₂‖
          simpa only [sub_apply, ← iteratedDeriv_eq_iteratedFDeriv,
            norm_one, Finset.prod_const_one, mul_one] using hEv
        simpa only [PiLp.sub_apply] using hCoord.trans (hOp.trans hInc)
      have hLim_eps : ∀ z' ∈ Ioo (z₀' - η_loc) (z₀' + η_loc),
          Tendsto (fun ε => f_eps_comp ε z') (nhdsWithin 0 (Ioi 0)) (𝓝 (f_lim_comp z')) := by
        intro z' hz'
        have hZ'_mem : z' ∈ Ioo c₁ c₂ := by
          have : |z' - z₀'| < η_loc := abs_lt.mpr ⟨by linarith only [hz'.1], by linarith only [hz'.2]⟩
          have hR0' : |z' - z₀'| ≤ R₀ :=
            (this.le.trans (min_le_right _ _)).trans (by dsimp only [r₀]; linarith only [hR₀])
          have hC0 : !₂[liftCircle L g_t z₀', 0, z'] ∈ Metric.closedBall c' R₀ := by
            rw [hc'_eq, Metric.mem_closedBall, dist_eq_norm]
            have hEq : !₂[liftCircle L g_t z₀', 0, z'] - !₂[liftCircle L g_t z₀', 0, z₀'] =
                (z' - z₀') • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
              ext i; fin_cases i <;> simp
            rw [hEq, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
            exact hR0'
          exact hBallZ _ hC0
        have hLimPt : Tendsto (fun ε => φ_eps ε z') (𝓝 0) (𝓝 !₂[liftCircle L g_t z', 0, z']) := by
          have h0 : Tendsto (fun ε : ℝ => (1 - δ_ε * ε) * liftCircle L g_t z') (𝓝 0)
              (𝓝 (liftCircle L g_t z')) := by
            have h1 : Tendsto (fun ε : ℝ => (1 - δ_ε * ε) * liftCircle L g_t z') (𝓝 0)
                (𝓝 ((1 - δ_ε * 0) * liftCircle L g_t z')) :=
              ((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).mul tendsto_const_nhds)
            simpa only [mul_zero, sub_zero, one_mul] using h1
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp ?_
          rw [tendsto_pi_nhds]
          intro i; fin_cases i
          · exact h0
          · exact tendsto_const_nhds
          · exact tendsto_const_nhds
        have hContV_at : ContinuousWithinAt v_diff (liftedClosedTube g_t)
            !₂[liftCircle L g_t z', 0, z'] := by
          have hPos_f : 0 < liftCircle L g_t z' := hp_f (z' : AddCircle L)
          have hPtCl_f : !₂[liftCircle L g_t z', 0, z'] ∈ liftedClosedTube g_t := by
            rw [S05.Prop01ScreenedIdentity.mem_liftedClosedTube_iff_transverse
              (continuous_coinduced_dom.mpr hf_cd.continuous) hp_f]
            have hT : ‖AppB.ScreenedPressureSlab.transversePart
                (!₂[liftCircle L g_t z', 0, z'] : Cartesian)‖ = |liftCircle L g_t z'| := by
              have hEq : AppB.ScreenedPressureSlab.transversePart
                  (!₂[liftCircle L g_t z', 0, z'] : Cartesian) =
                  (liftCircle L g_t z') • PiLp.single 2 (0 : Fin 2) (1 : ℝ) := by
                ext i; fin_cases i <;> simp [AppB.ScreenedPressureSlab.transversePart]
              rw [hEq, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
            rw [hT, abs_of_pos hPos_f]
            exact le_rfl
          have hPtCl_b : !₂[liftCircle L g_t z', 0, z'] ∈ liftedClosedTube (b.h t) := by
            rw [S05.Prop01ScreenedIdentity.mem_liftedClosedTube_iff_transverse
              (continuous_coinduced_dom.mpr hb_cd.continuous) hp_b,
              ← hAgreeShift z' (Ioo_subset_Icc_self hZ'_mem)]
            change ‖AppB.ScreenedPressureSlab.transversePart
                (!₂[liftCircle L (b.h t) z', 0, z'] : Cartesian)‖ ≤ liftCircle L (b.h t) z'
            have hT : ‖AppB.ScreenedPressureSlab.transversePart
                (!₂[liftCircle L (b.h t) z', 0, z'] : Cartesian)‖ = |liftCircle L (b.h t) z'| := by
              have hEq : AppB.ScreenedPressureSlab.transversePart
                  (!₂[liftCircle L (b.h t) z', 0, z'] : Cartesian) =
                  (liftCircle L (b.h t) z') • PiLp.single 2 (0 : Fin 2) (1 : ℝ) := by
                ext i; fin_cases i <;> simp [AppB.ScreenedPressureSlab.transversePart]
              rw [hEq, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
            have hPos_b : 0 < liftCircle L (b.h t) z' := hp_b (z' : AddCircle L)
            rw [hT, abs_of_pos hPos_b]
          have hSubB : liftedClosedTube g_t ∩ Metric.ball !₂[liftCircle L g_t z', 0, z'] (δ / 4) ⊆
              liftedClosedTube (b.h t) := by
            intro y hy
            have hy2 : y 2 ∈ Ioo c₁ c₂ := by
              have hD : |y 2 - z'| < δ / 4 := by
                have := (PiLp.norm_apply_le (y - !₂[liftCircle L g_t z', 0, z']) 2).trans_lt hy.2
                simpa [Real.norm_eq_abs] using this
              rw [abs_lt] at hD
              have hz_d : |z' - z₀'| < δ / 8 := by
                have h1 : η_loc ≤ r₀ / 4 := min_le_right _ _
                have h2 : r₀ / 4 ≤ δ / 8 := by dsimp only [r₀]; linarith only [hR₀_δ, hδ]
                exact (abs_lt.mpr ⟨by linarith only [hz'.1], by linarith only [hz'.2]⟩).trans_le
                  (h1.trans h2)
              rw [abs_lt] at hz_d
              dsimp only [c₁, c₂]
              exact ⟨by linarith only [hD.1, hz_d.1, hz₀_eq, hz₀.1, hδ],
                     by linarith only [hD.2, hz_d.2, hz₀_eq, hz₀.2, hδ]⟩
            have hzEq := hAgreeShift (y 2) (Ioo_subset_Icc_self hy2)
            have hy1 := hy.1
            rw [S05.Prop01ScreenedIdentity.mem_liftedClosedTube_iff_transverse
              (continuous_coinduced_dom.mpr hf_cd.continuous) hp_f] at hy1
            rw [S05.Prop01ScreenedIdentity.mem_liftedClosedTube_iff_transverse
              (continuous_coinduced_dom.mpr hb_cd.continuous) hp_b]
            simpa only [hzEq] using hy1
          have hCb := hStokes_b.velocityClosure.continuousOn !₂[liftCircle L g_t z', 0, z'] hPtCl_b
          have hCf := hStokes_f.velocityClosure.continuousOn !₂[liftCircle L g_t z', 0, z'] hPtCl_f
          have hCb' : ContinuousWithinAt (liftField L (b.u t)) (liftedClosedTube g_t)
              !₂[liftCircle L g_t z', 0, z'] :=
            (continuousWithinAt_inter (Metric.ball_mem_nhds _ (by positivity))).mp (hCb.mono hSubB)
          exact hCb'.sub hCf
        have hTendMem : Tendsto (fun ε => φ_eps ε z') (nhdsWithin 0 (Ioi 0))
            (𝓝[liftedClosedTube g_t] !₂[liftCircle L g_t z', 0, z']) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨hLimPt.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
          exact subset_closure (hMapsTo ε hε hz').1
        exact ((PiLp.continuous_apply 2 _ comp_idx).continuousAt.tendsto.comp
          (hContV_at.tendsto.comp hTendMem))
      have hSubIcc : Icc (z₀' - η_use) (z₀' + η_use) ⊆ Ioo (z₀' - η_loc) (z₀' + η_loc) := fun x hx =>
        ⟨by linarith only [hx.1, hη_loc, show η_use ≤ η_loc / 2 from min_le_left _ _],
         by linarith only [hx.2, hη_loc, show η_use ≤ η_loc / 2 from min_le_left _ _]⟩
      obtain ⟨hLimCd, hLimBd, hLimHol⟩ := holder_limit_iteratedDeriv (by linarith only [hη_loc])
        (by linarith only [hη_use]) hSubIcc hMbase (by omega : 1 ≤ k) hCd_eps hBd_eps hHol_eps hLim_eps
      have hEqShift : EqOn (fun y => (v_diff !₂[liftCircle L (b.h t) y, 0, y]).ofLp comp_idx)
          (fun y => f_lim_comp (y - m₀ • L)) (Ioo (z₀ - η_use) (z₀ + η_use)) := by
        intro y hy
        have hy_in : y ∈ Icc (a_in - δ) (b_in + δ) :=
          ⟨by linarith only [hy.1, hz₀.1, show η_use ≤ δ / 2 from min_le_right _ _, hδ],
           by linarith only [hy.2, hz₀.2, show η_use ≤ δ / 2 from min_le_right _ _, hδ]⟩
        have hHB : liftCircle L (b.h t) y = liftCircle L g_t (y - m₀ • L) := by
          rw [(hf_agree y hy_in).symm]
          have hPer := (liftCircle_periodic g_t).zsmul m₀ (y - m₀ • L)
          simpa only [sub_add_cancel] using hPer
        have hPt : (!₂[liftCircle L (b.h t) y, 0, y] : Cartesian) =
            !₂[liftCircle L g_t (y - m₀ • L), 0, y - m₀ • L] + m₀ • !₂[0, 0, L] := by
          ext i; fin_cases i
          · simp [hHB]
          · simp
          · simp [zsmul_eq_mul]
        dsimp only [f_lim_comp]
        rw [hPt, hPer_vdiff]
      have hCd_shifted : ContDiffOn ℝ k (fun y => f_lim_comp (y - m₀ • L))
          (Ioo (z₀ - η_use) (z₀ + η_use)) := by
        refine hLimCd.comp (contDiff_id.sub contDiff_const).contDiffOn fun y hy => ?_
        exact ⟨by linarith only [hy.1, hz₀_eq], by linarith only [hy.2, hz₀_eq]⟩
      refine ⟨hCd_shifted.congr hEqShift, fun i hi y hy => ?_, fun y₁ hy₁ y₂ hy₂ => ?_⟩
      · have hy' : y - m₀ • L ∈ Ioo (z₀' - η_use) (z₀' + η_use) :=
          ⟨by linarith only [hy.1, hz₀_eq], by linarith only [hy.2, hz₀_eq]⟩
        have hIterEv := (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) hEqShift).iteratedDeriv_eq i
        have hComp : iteratedDeriv i (fun z => f_lim_comp (z - m₀ • L)) y =
            iteratedDeriv i f_lim_comp (y - m₀ • L) := by
          simpa only [sub_eq_add_neg] using
            congrFun (iteratedDeriv_comp_add_const i f_lim_comp (-(m₀ • L))) y
        rw [hIterEv, hComp]
        exact hLimBd i hi (y - m₀ • L) hy'
      · have hy₁' : y₁ - m₀ • L ∈ Ioo (z₀' - η_use) (z₀' + η_use) :=
          ⟨by linarith only [hy₁.1, hz₀_eq], by linarith only [hy₁.2, hz₀_eq]⟩
        have hy₂' : y₂ - m₀ • L ∈ Ioo (z₀' - η_use) (z₀' + η_use) :=
          ⟨by linarith only [hy₂.1, hz₀_eq], by linarith only [hy₂.2, hz₀_eq]⟩
        have hIter1 := (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy₁) hEqShift).iteratedDeriv_eq k
        have hIter2 := (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy₂) hEqShift).iteratedDeriv_eq k
        have hComp1 : iteratedDeriv k (fun z => f_lim_comp (z - m₀ • L)) y₁ =
            iteratedDeriv k f_lim_comp (y₁ - m₀ • L) := by
          simpa only [sub_eq_add_neg] using
            congrFun (iteratedDeriv_comp_add_const k f_lim_comp (-(m₀ • L))) y₁
        have hComp2 : iteratedDeriv k (fun z => f_lim_comp (z - m₀ • L)) y₂ =
            iteratedDeriv k f_lim_comp (y₂ - m₀ • L) := by
          simpa only [sub_eq_add_neg] using
            congrFun (iteratedDeriv_comp_add_const k f_lim_comp (-(m₀ • L))) y₂
        rw [hIter1, hIter2, hComp1, hComp2]
        simpa only [Real.dist_eq, show (y₁ - m₀ • L) - (y₂ - m₀ • L) = y₁ - y₂ by ring] using
          hLimHol (y₁ - m₀ • L) hy₁' (y₂ - m₀ • L) hy₂'
    refine ⟨?_, ?_, ?_⟩
    · rw [isOpen_Ioo.contDiffOn_iff]
      intro z hz
      exact (hLocalAt z (Ioo_subset_Icc_self hz)).1.contDiffAt
        (isOpen_Ioo.mem_nhds ⟨by linarith only [hη_use], by linarith only [hη_use]⟩)
    · intro i hi z hz
      exact ((hLocalAt z hz).2.1 i hi z
        ⟨by linarith only [hη_use], by linarith only [hη_use]⟩).trans (le_max_left _ _)
    · intro z hz w hw
      by_cases hNear : dist z w < η_use
      · have hw_in : w ∈ Ioo (z - η_use) (z + η_use) := by
          rw [Real.dist_eq, abs_lt] at hNear
          exact ⟨by linarith only [hNear.2], by linarith only [hNear.1]⟩
        exact ((hLocalAt z hz).2.2 z ⟨by linarith only [hη_use], by linarith only [hη_use]⟩ w hw_in).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
      · have hFar : η_use ≤ dist z w := le_of_not_gt hNear
        have hSqrt : Real.sqrt η_use ≤ dist z w ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow hη_use.le hFar (by norm_num)
        have hB1 := (hLocalAt z hz).2.1 k le_rfl z ⟨by linarith only [hη_use], by linarith only [hη_use]⟩
        have hB2 := (hLocalAt w hw).2.1 k le_rfl w ⟨by linarith only [hη_use], by linarith only [hη_use]⟩
        have hDiv : (2 * M_base / Real.sqrt η_use) * Real.sqrt η_use = 2 * M_base :=
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr hη_use).ne'
        calc
          |iteratedDeriv k (fun y => (v_diff !₂[liftCircle L (b.h t) y, 0, y]).ofLp comp_idx) z -
              iteratedDeriv k (fun y => (v_diff !₂[liftCircle L (b.h t) y, 0, y]).ofLp comp_idx) w|
              ≤ |iteratedDeriv k (fun y => (v_diff !₂[liftCircle L (b.h t) y, 0, y]).ofLp comp_idx) z| +
                |iteratedDeriv k (fun y => (v_diff !₂[liftCircle L (b.h t) y, 0, y]).ofLp comp_idx) w| :=
            abs_sub _ _
          _ ≤ M_base + M_base := add_le_add hB1 hB2
          _ = (2 * M_base / Real.sqrt η_use) * Real.sqrt η_use := by linarith only [hDiv]
          _ ≤ M_w * dist z w ^ (1 / 2 : ℝ) :=
            mul_le_mul (le_max_right _ _) hSqrt (Real.sqrt_nonneg _) hMw0
  have hWr := hLocComp 0
  have hWz := hLocComp 2
  refine ⟨subset_closure ⟨t, ht, rfl⟩,
    hf_cd, hf_bd_add, hf_formula, hf_agree, hf_jet4, ⟨J_f, hJf_bd⟩, hStokes_f, hBd_f, hG_eq,
    fun z => ⟨rfl, rfl⟩, hWr.1, hWz.1, hWr.2.1, hWz.2.1, hWr.2.2, hWz.2.2, fun z hz => ?_⟩
  -- Meridian PDE from kinematicVelocity
  have hKin := (b.hS08Evo.kinematic t ht_life z).mono
    (fun τ (hτ : τ ∈ Ico t₀ b.T₁) => ⟨le_trans ht₀.1.le hτ.1, WithTop.coe_lt_coe.mpr hτ.2⟩)
  have hZ_in : z ∈ Icc (a_in - δ) (b_in + δ) :=
    ⟨by linarith only [hz.1, hδ], by linarith only [hz.2, hδ]⟩
  have hZ_oo : z ∈ Ioo (a_in - δ) (b_in + δ) :=
    ⟨by linarith only [hz.1, hδ], by linarith only [hz.2, hδ]⟩
  have hFz : liftCircle L (f_cut t).val.val z = liftCircle L (b.h t) z := hf_agree z hZ_in
  have hDFz : deriv (liftCircle L (f_cut t).val.val) z = deriv (liftCircle L (b.h t)) z :=
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hZ_oo)
      fun y hy => hf_agree y (Ioo_subset_Icc_self hy)).deriv_eq
  have hRad_eq : ∀ u : Velocity L,
      radialVelocity u (!₂[liftCircle L (b.h t) z, 0], (z : AddCircle L)) =
        (liftField L u !₂[liftCircle L (b.h t) z, 0, z]).ofLp 0 := fun u => by
    have hPos : 0 < liftCircle L (b.h t) z := hp_b (z : AddCircle L)
    have hNorm : ‖(!₂[liftCircle L (b.h t) z, (0 : ℝ)] : Transverse)‖ = liftCircle L (b.h t) z := by
      have hEq : !₂[liftCircle L (b.h t) z, (0 : ℝ)] =
          liftCircle L (b.h t) z • PiLp.single 2 (0 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      rw [hEq, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hPos]
    simp only [radialVelocity, liftField, Function.comp_apply, periodicProjection]
    rw [hNorm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
      mul_div_cancel_left₀ _ hPos.ne']
    rfl
  have hEqKV : liftCircle L (G (f_cut t)).val.val z + w_r t z -
      w_z t z * deriv (liftCircle L (b.h t)) z =
      kinematicVelocity (b.h t) (b.u t) z := by
    rw [hG_eq z]
    dsimp only [kinematicVelocity, w_r, w_z]
    rw [hFz, hDFz]
    change radialVelocity (u_f t) (!₂[liftCircle L (b.h t) z, 0], (z : AddCircle L)) -
        deriv (liftCircle L (b.h t)) z * axialVelocity (u_f t) (!₂[liftCircle L (b.h t) z, 0], (z : AddCircle L)) +
        ((liftField L (b.u t) !₂[liftCircle L (b.h t) z, 0, z] -
          liftField L (u_f t) !₂[liftCircle L (b.h t) z, 0, z]).ofLp 0) -
        ((liftField L (b.u t) !₂[liftCircle L (b.h t) z, 0, z] -
          liftField L (u_f t) !₂[liftCircle L (b.h t) z, 0, z]).ofLp 2) *
          deriv (liftCircle L (b.h t)) z =
      radialVelocity (b.u t) (!₂[liftCircle L (b.h t) z, 0], (z : AddCircle L)) -
        deriv (liftCircle L (b.h t)) z * axialVelocity (b.u t) (!₂[liftCircle L (b.h t) z, 0], (z : AddCircle L))
    rw [hRad_eq (u_f t), hRad_eq (b.u t)]
    have hPtZ : periodicProjection L !₂[liftCircle L (b.h t) z, 0, z] =
        (!₂[liftCircle L (b.h t) z, 0], (z : AddCircle L)) := by
      refine Prod.ext (by ext i; fin_cases i <;> simp [periodicProjection]) (by simp [periodicProjection])
    simp only [axialVelocity, liftField, Function.comp_apply, hPtZ, PiLp.sub_apply]
    ring
  rwa [hEqKV]

theorem exterior_local_meridian_bounds {s : ℝ}
    (setup : BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s} (b : TerminalBundle setup f)
    (hA05 : AppA.Lemma05Statement.statement)
    (hS07_2 : S07.Lemma02Statement.statement)
    (hS07_3 : S07.Lemma03Statement.statement)
    {G : LittleHolder (1 / setup.ε) 3 (1 / 2) → LittleHolder (1 / setup.ε) 2 (1 / 2)}
    (hG_rep : S07.Lemma03Statement.RepresentsStokesGraphVelocity 1 1 (1 / 2) G)
    (hG_ana : ∀ v : LittleHolder (1 / setup.ε) 3 (1 / 2), (∀ z : AddCircle (1 / setup.ε), 0 < v z) →
      AnalyticAt ℝ G v)
    {a₀ b₀ a_in b_in c_min R_max M_k L_u L_p t₀ : ℝ}
    (ha : a₀ < a_in) (hab_in : a_in < b_in) (hb : b_in < b₀)
    (hLen : b₀ - a₀ < (1 / setup.ε) / 2)
    (ht₀ : t₀ ∈ Ioo 0 b.T₁)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ R_max) (hMk : 0 ≤ M_k) (hLu : 0 ≤ L_u) (hLp : 0 ≤ L_p)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hh_band : ∀ t ∈ Ico t₀ b.T₁, ∀ z ∈ Icc a₀ b₀,
      c_min ≤ liftCircle (1 / setup.ε) (b.h t) z ∧ liftCircle (1 / setup.ε) (b.h t) z ≤ R_max)
    (hh_bd : ∀ t ∈ Ico t₀ b.T₁, ∀ i ≤ k, ∀ z ∈ Icc a₀ b₀,
      |iteratedDeriv i (liftCircle (1 / setup.ε) (b.h t)) z| ≤ M_k)
    (hh_hol : ∀ t ∈ Ico t₀ b.T₁, ∀ z ∈ Icc a₀ b₀, ∀ w ∈ Icc a₀ b₀,
      |iteratedDeriv k (liftCircle (1 / setup.ε) (b.h t)) z -
        iteratedDeriv k (liftCircle (1 / setup.ε) (b.h t)) w| ≤ M_k * dist z w ^ (1 / 2 : ℝ))
    (hh_l2 : ∀ t ∈ Ico t₀ b.T₁, ∀ (c : Cartesian) (R₀ : ℝ),
      c 2 ∈ Icc a₀ b₀ → 0 < R₀ → R₀ ≤ c_min →
        l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField (1 / setup.ε) (b.u t)) ≤ L_u ∧
        l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField (1 / setup.ε) (b.π t)) ≤ L_p) :
    ∃ (δ : ℝ) (K_prof : Set (LittleHolder (1 / setup.ε) 3 (1 / 2))) (B_f M_w : ℝ),
      0 < δ ∧ a₀ + δ < a_in - 2 * δ ∧ b_in + 2 * δ < b₀ - δ ∧
      IsCompact K_prof ∧
      (∀ v ∈ K_prof, ∀ z : AddCircle (1 / setup.ε), c_min ≤ v z ∧ v z ≤ R_max) ∧
      0 ≤ B_f ∧ 0 ≤ M_w ∧
      ∃ (f_cut : ℝ → LittleHolder (1 / setup.ε) 3 (1 / 2)) (w_r w_z : ℝ → ℝ → ℝ),
        (∀ t ∈ Ico t₀ b.T₁,
          f_cut t ∈ K_prof ∧
          (∀ z ∈ Icc (a_in - δ) (b_in + δ), liftCircle (1 / setup.ε) (f_cut t).val z = liftCircle (1 / setup.ε) (b.h t) z) ∧
          (∀ j ≤ 4, ∀ z : ℝ, |circleJet (1 / setup.ε) j (f_cut t).val z| ≤ B_f) ∧
          ContDiffOn ℝ k (w_r t) (Ioo a_in b_in) ∧
          ContDiffOn ℝ k (w_z t) (Ioo a_in b_in) ∧
          (∀ i ≤ k, ∀ z ∈ Icc a_in b_in, |iteratedDeriv i (w_r t) z| ≤ M_w) ∧
          (∀ i ≤ k, ∀ z ∈ Icc a_in b_in, |iteratedDeriv i (w_z t) z| ≤ M_w) ∧
          (∀ z ∈ Icc a_in b_in, ∀ w ∈ Icc a_in b_in,
            |iteratedDeriv k (w_r t) z - iteratedDeriv k (w_r t) w| ≤ M_w * dist z w ^ (1 / 2 : ℝ)) ∧
          (∀ z ∈ Icc a_in b_in, ∀ w ∈ Icc a_in b_in,
            |iteratedDeriv k (w_z t) z - iteratedDeriv k (w_z t) w| ≤ M_w * dist z w ^ (1 / 2 : ℝ)) ∧
          (∀ z ∈ Icc a_in b_in,
            HasDerivWithinAt (fun τ => liftCircle (1 / setup.ε) (b.h τ) z)
              (liftCircle (1 / setup.ε) (G (f_cut t)).val z + w_r t z -
                w_z t z * deriv (liftCircle (1 / setup.ε) (b.h t)) z)
              (Ico t₀ b.T₁) t)) := by
  obtain ⟨δ, _, K_prof, B_f, M_w, _, _, hδ, hδL_left, hδL_right, _, _, _, _, _,
    hK_comp, hK_band, hBf0, hMw0, _, _, f_cut, _, _, w_r, w_z, hSpec⟩ :=
    exterior_local_meridian_bounds_core setup b hA05 hS07_2 hS07_3 hG_rep hG_ana
      ha hab_in hb hLen ht₀ hc_min hc_le hMk hLu hLp hk5 hh_band hh_bd hh_hol hh_l2
  exact ⟨δ, K_prof, B_f, M_w, hδ, hδL_left, hδL_right, hK_comp, hK_band, hBf0, hMw0,
    f_cut, w_r, w_z, fun t ht =>
      let s := hSpec t ht
      ⟨s.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.1,
       s.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-! ## Section 5: Time-Lipschitz cutoff profile and axial drift continuity -/

private noncomputable def capillaryWallLocal {L : ℝ} (γ : ℝ) (h : AddCircle L → ℝ) :
    PeriodicSpace L → Cartesian :=
  fun q => Quotient.liftOn q.2
    (fun z => (-γ * curvature h z) • outwardNormal h q.1 z)
    (fun a b hab => by
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
      have hba : b = a + (m : ℝ) * L := by
        have hsm : m • L = -a + b := hm
        linarith [show (m • L : ℝ) = (m : ℝ) * L from by rw [zsmul_eq_mul]]
      have hKap : curvature h (a + m • L) = curvature h a := (curvature_periodic h).zsmul m a
      have hNorm : outwardNormal h q.1 (a + m • L) = outwardNormal h q.1 a :=
        (outwardNormal_periodic h q.1).zsmul m a
      rw [zsmul_eq_mul] at hKap hNorm
      rw [hba, hKap, hNorm])

private def derivClosedPatchJetsUniv {g : ℝ → ℝ} {k : ℕ}
    (J : ClosedPatchJets (Set.univ : Set ℝ) g (k + 1)) :
    ClosedPatchJets (Set.univ : Set ℝ) (deriv g) k :=
  let eval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  let Jf := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM eval1 J.derivative
  Jf.transfer fun x _ => by
    change eval1 (fderivWithin ℝ g Set.univ x) = deriv g x
    rw [fderivWithin_univ]
    rfl

private lemma holderBudget_derivClosedPatchJetsUniv {g : ℝ → ℝ} {k : ℕ} {ν B : ℝ}
    {J : ClosedPatchJets (Set.univ : Set ℝ) g (k + 1)} (hJ : HolderBudget J ν B) :
    HolderBudget (derivClosedPatchJetsUniv J) ν B := by
  let eval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hJd : HolderBudget J.derivative ν B := by
    obtain ⟨M, H, hB, hSum⟩ := hJ
    refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
    rw [Finset.sum_range_succ'] at hSum
    linarith [hB.M_nonneg 0 (Nat.zero_le _)]
  have hJf : HolderBudget (AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM eval1 J.derivative) ν B := by
    refine AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM eval1 hJd) ?_
    have hEval1 : ‖eval1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
      simpa [eval1] using T.le_opNorm (1 : ℝ)
    calc
      ‖eval1‖ * B ≤ 1 * B := mul_le_mul_of_nonneg_right hEval1
        (AppA.Lemma05ClosedPatchAlgebra.holderBudget_nonneg hJd)
      _ = B := one_mul B
  obtain ⟨M, H, hB, hSum⟩ := hJf
  exact ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩

private lemma uniform_capillary_traction_data {L c_min R_max R₀ B_f K_chart : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ R_max)
    (hR₀ : 0 < R₀) (hRh : R₀ ≤ c_min / 4) (hBf : 0 ≤ B_f) (hKc : 0 ≤ K_chart)
    {k_reg : ℕ} (hk_reg : 1 ≤ k_reg) :
    ∃ B_tr ≥ 0,
      ∀ (h : AddCircle L → ℝ) (J_h : ClosedPatchJets Set.univ (liftCircle L h) (k_reg + 2)),
        HolderBudget J_h (1 / 2) B_f →
        (hhmin : ∀ z : AddCircle L, c_min ≤ h z) →
        (∀ z : AddCircle L, h z ≤ R_max) →
        ∀ z₀ ∈ Icc 0 L,
          ∀ (J_a : ClosedPatchJets (Metric.ball (0 : Transverse) R₀) (tubeChartHeight h z₀) (k_reg + 1))
            (hBudget : HolderBudget J_a (1 / 2) K_chart),
            (LocalChart.boundary
              (AppA.Lemma05TubeCover.tubeBoundaryChart hc_min hhmin hRh 0 z₀ J_a hBudget)).TractionData
                (liftField L (capillaryWallLocal 1 h)) k_reg (1 / 2) B_tr := by
  let B_3 : ℝ := 4 * B_f
  have hB3_nn : 0 ≤ B_3 := by positivity
  let B_w : ℝ := 0 + 4 * (R₀ + 1)
  have hBw_nn : 0 ≤ B_w := by positivity
  let B_gp : ℝ := (R_max + L) + (B_w + (B_w + 4 * K_chart))
  have hBgp_nn : 0 ≤ B_gp := by
    have hRmax0 : 0 ≤ R_max := hc_min.le.trans hc_le
    linarith only [hRmax0, hL, hBw_nn, hKc]
  obtain ⟨C_comp, hCcomp0, hComp⟩ :=
    AppA.Lemma05ClosedPatchAlgebra.exists_closedPatchJets_comp (E := Transverse) (V := ℝ)
      k_reg (1 / 2) B_gp (by norm_num) (by norm_num) hBgp_nn
  rw [Nat.max_eq_right hk_reg] at hComp
  obtain ⟨C_bil, hCbil0, hBil⟩ :=
    AppA.Lemma05ClosedPatchAlgebra.exists_closedPatchJets_bilinear (E := Transverse) k_reg
  let B_hz : ℝ := C_comp * B_3
  have hBhz_nn : 0 ≤ B_hz := mul_nonneg hCcomp0 hB3_nn
  let B_h1sq : ℝ := C_bil * 1 * B_hz * B_hz
  let B_normSq : ℝ := 1 + B_h1sq
  have hBnormSq_nn : 0 ≤ B_normSq := by
    have : 0 ≤ B_h1sq := mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBhz_nn) hBhz_nn
    linarith only [this]
  obtain ⟨B_sq, hBsq0, hSqrt⟩ :=
    AppA.Lemma05ClosedPatchAlgebra.exists_closedPatchJets_sqrt (E := Transverse) k_reg (1 / 2)
      1 B_normSq (by norm_num) (by norm_num) zero_lt_one hBnormSq_nn
  obtain ⟨B_invN, hBinvN0, hInvN⟩ :=
    AppA.Lemma05ClosedPatchAlgebra.exists_closedPatchJets_inv (E := Transverse) k_reg (1 / 2)
      1 B_sq (by norm_num) (by norm_num) zero_lt_one hBsq0
  obtain ⟨B_invH, hBinvH0, hInvH⟩ :=
    AppA.Lemma05ClosedPatchAlgebra.exists_closedPatchJets_inv (E := Transverse) k_reg (1 / 2)
      c_min B_hz (by norm_num) (by norm_num) hc_min hBhz_nn
  let B_invN2 : ℝ := C_bil * 1 * B_invN * B_invN
  let B_invN3 : ℝ := C_bil * 1 * B_invN * B_invN2
  let B_invHN : ℝ := C_bil * 1 * B_invH * B_invN
  let B_k2 : ℝ := C_bil * 1 * B_hz * B_invN3
  let B_kap : ℝ := B_invHN + B_k2
  let B_c0 : ℝ := C_bil * 1 * B_kap * (C_bil * 1 * B_gp * B_invHN)
  let B_c1 : ℝ := C_bil * 1 * B_kap * (C_bil * 1 * B_gp * B_invHN)
  let B_c2 : ℝ := C_bil * 1 * B_kap * (C_bil * 1 * B_hz * B_invN)
  let B_tr : ℝ := B_c0 + B_c1 + B_c2
  have hBtr_nn : 0 ≤ B_tr := by
    have h1 : 0 ≤ B_invN2 := mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBinvN0) hBinvN0
    have h2 : 0 ≤ B_invN3 := mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBinvN0) h1
    have h3 : 0 ≤ B_invHN := mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBinvH0) hBinvN0
    have h4 : 0 ≤ B_k2 := mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBhz_nn) h2
    have h5 : 0 ≤ B_kap := add_nonneg h3 h4
    have h6 : 0 ≤ B_c0 := mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) h5)
      (mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBgp_nn) h3)
    have h7 : 0 ≤ B_c2 := mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) h5)
      (mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBhz_nn) hBinvN0)
    linarith only [h6, h7]
  refine ⟨B_tr, hBtr_nn, ?_⟩
  intro h J_h hJh hhmin hhmax z₀ hz₀ J_a hBudget
  let χ_b := AppA.Lemma05TubeCover.tubeBoundaryChart hc_min hhmin hRh 0 z₀ J_a hBudget
  let U : Set Transverse := Metric.ball 0 R₀
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hConvU : Convex ℝ U := convex_ball 0 R₀
  let J_h0 := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsOfLe J_h (by omega : k_reg ≤ k_reg + 2)
  let J_h1 := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsOfLe
    (derivClosedPatchJetsUniv J_h) (by omega : k_reg ≤ k_reg + 1)
  let J_h2 := derivClosedPatchJetsUniv (derivClosedPatchJetsUniv J_h)
  have hJh0 : HolderBudget J_h0 (1 / 2) B_3 :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_ofLe_convex convex_univ J_h
      (by norm_num) (by norm_num) hJh (by omega : k_reg ≤ k_reg + 2)
  have hJh1 : HolderBudget J_h1 (1 / 2) B_3 :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_ofLe_convex convex_univ (derivClosedPatchJetsUniv J_h)
      (by norm_num) (by norm_num) (holderBudget_derivClosedPatchJetsUniv hJh) (by omega : k_reg ≤ k_reg + 1)
  have hJh2 : HolderBudget J_h2 (1 / 2) B_3 :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (holderBudget_derivClosedPatchJetsUniv (holderBudget_derivClosedPatchJetsUniv hJh))
      (by dsimp only [B_3]; linarith only [hBf])
  let J_a3 := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsOfLe J_a (by omega : k_reg ≤ k_reg + 1)
  have hJa3 : HolderBudget J_a3 (1 / 2) (4 * K_chart) :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_ofLe_convex hConvU J_a
      (by norm_num) (by norm_num) hBudget (by omega : k_reg ≤ k_reg + 1)
  obtain ⟨J_w0_raw, hJw0_raw⟩ :=
    affine_transverse_jets (β := 1 / 2) R₀ 0 0 hR₀ (by simp) 0 k_reg (by norm_num) (by norm_num)
  obtain ⟨J_w0, hJw0⟩ := closedPatchJets_congr
    (show (fun w : Transverse => 0 + w.ofLp 0) = fun w => w.ofLp 0 by ext w; simp)
    J_w0_raw hJw0_raw
  obtain ⟨J_w1_raw, hJw1_raw⟩ :=
    affine_transverse_jets (β := 1 / 2) R₀ 0 0 hR₀ (by simp) 1 k_reg (by norm_num) (by norm_num)
  obtain ⟨J_w1, hJw1⟩ := closedPatchJets_congr
    (show (fun w : Transverse => 0 + w.ofLp 1) = fun w => w.ofLp 1 by ext w; simp)
    J_w1_raw hJw1_raw
  let emb (i : Fin 3) : ℝ →L[ℝ] Cartesian :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 i (1 : ℝ) : Cartesian)
  have hEmb (i : Fin 3) : ‖emb i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    change ‖r • (PiLp.single 2 i (1 : ℝ) : Cartesian)‖ ≤ 1 * ‖r‖
    rw [one_mul, norm_smul, PiLp.norm_single, norm_one, mul_one]
  let J_v0 := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM (emb 0) J_w0
  let J_v1 := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM (emb 1) J_w1
  let J_v2 := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM (emb 2) J_a3
  have hJv0 : HolderBudget J_v0 (1 / 2) B_w :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM (emb 0) hJw0)
      (mul_le_of_le_one_left hBw_nn (hEmb 0))
  have hJv1 : HolderBudget J_v1 (1 / 2) B_w :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM (emb 1) hJw1)
      (mul_le_of_le_one_left hBw_nn (hEmb 1))
  have hJv2 : HolderBudget J_v2 (1 / 2) (4 * K_chart) :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM (emb 2) hJa3)
      (mul_le_of_le_one_left (by positivity) (hEmb 2))
  let J_locVec := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd J_v0
    (AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd J_v1 J_v2)
  have hJlocVec : HolderBudget J_locVec (1 / 2) (B_w + (B_w + 4 * K_chart)) :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsAdd hJv0
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsAdd hJv1 hJv2)
  let c' : Cartesian := tubeWallPoint L h !₂[0, z₀]
  have hc'_norm : ‖c'‖ ≤ R_max + L := by
    have hEqC : c' = !₂[liftCircle L h z₀, 0, z₀] := by simp [c', tubeWallPoint]
    have hSum : c' = liftCircle L h z₀ • PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
        z₀ • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
      rw [hEqC]; ext i; fin_cases i <;> simp
    rw [hSum]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    have hH0 : |liftCircle L h z₀| ≤ R_max := by
      have hp0 : 0 < liftCircle L h z₀ := hc_min.trans_le (hhmin _)
      rw [abs_of_pos hp0]
      exact hhmax (z₀ : AddCircle L)
    have hZ0 : |z₀| ≤ L := abs_of_nonneg hz₀.1 |>.trans_le hz₀.2
    linarith only [hH0, hZ0]
  let J_c := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsConst hU_open c' k_reg
  have hJc : HolderBudget J_c (1 / 2) (R_max + L) :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsConst hU_open c' k_reg) hc'_norm
  let J_rot := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM
    χ_b.e.symm.toContinuousLinearMap J_locVec
  have hJrot : HolderBudget J_rot (1 / 2) (B_w + (B_w + 4 * K_chart)) := by
    refine AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM
        χ_b.e.symm.toContinuousLinearMap hJlocVec) ?_
    have hIso : ‖χ_b.e.symm.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        change ‖χ_b.e.symm v‖ ≤ 1 * ‖v‖
        rw [one_mul, LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (by positivity) hIso
  let J_gp_raw := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd J_c J_rot
  have hJgp_raw : HolderBudget J_gp_raw (1 / 2) B_gp :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsAdd hJc hJrot
  have hEqGp : (fun w : Transverse => c' + χ_b.e.symm.toContinuousLinearMap
      (emb 0 (w.ofLp 0) + (emb 1 (w.ofLp 1) + emb 2 (χ_b.a w)))) = χ_b.graphPoint := by
    ext w i
    change (c' + χ_b.e.symm (emb 0 (w.ofLp 0) + (emb 1 (w.ofLp 1) + emb 2 (χ_b.a w)))).ofLp i =
      (χ_b.graphPoint w).ofLp i
    dsimp only [BoundaryChart.graphPoint, c', χ_b]
    have hVecEq : emb 0 (w.ofLp 0) + (emb 1 (w.ofLp 1) + emb 2 (χ_b.a w)) =
        !₂[w.ofLp 0, w.ofLp 1, χ_b.a w] := by
      ext j; fin_cases j <;> simp [emb]
    rw [hVecEq]
  obtain ⟨J_gp, hJgp⟩ := closedPatchJets_congr hEqGp J_gp_raw hJgp_raw
  let proj (i : Fin 3) : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  have hProj (i : Fin 3) : ‖proj i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [proj, one_mul] using PiLp.norm_apply_le v i
  let J_x0 := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM (proj 0) J_gp
  let J_x1 := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM (proj 1) J_gp
  let J_z := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM (proj 2) J_gp
  have hJx0 : HolderBudget J_x0 (1 / 2) B_gp :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM (proj 0) hJgp)
      (mul_le_of_le_one_left hBgp_nn (hProj 0))
  have hJx1 : HolderBudget J_x1 (1 / 2) B_gp :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM (proj 1) hJgp)
      (mul_le_of_le_one_left hBgp_nn (hProj 1))
  have hJz : HolderBudget J_z (1 / 2) B_gp :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM (proj 2) hJgp)
      (mul_le_of_le_one_left hBgp_nn (hProj 2))
  obtain ⟨J_h0z, hJh0z⟩ := hComp (U := U) (W := Set.univ) hConvU (fun _ _ => Set.mem_univ _)
    J_z J_h0 hJz hJh0
  obtain ⟨J_h1z, hJh1z⟩ := hComp (U := U) (W := Set.univ) hConvU (fun _ _ => Set.mem_univ _)
    J_z J_h1 hJz hJh1
  obtain ⟨J_h2z, hJh2z⟩ := hComp (U := U) (W := Set.univ) hConvU (fun _ _ => Set.mem_univ _)
    J_z J_h2 hJz hJh2
  let mulBilin : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hMulNorm : ∀ u v : ℝ, ‖mulBilin u v‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v => by
    simp [mulBilin, Real.norm_eq_abs]
  obtain ⟨J_h1sq, hJh1sq⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConvU J_h1z J_h1z
    (by norm_num) (by norm_num) hJh1z hJh1z
  let J_one := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsConst hU_open (1 : ℝ) k_reg
  have hJone : HolderBudget J_one (1 / 2) 1 :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsConst hU_open (1 : ℝ) k_reg)
      (by simp)
  let J_normSq := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd J_one J_h1sq
  have hJnormSq : HolderBudget J_normSq (1 / 2) B_normSq :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsAdd hJone hJh1sq
  have hLowerOn : ∀ {g : Transverse → ℝ} (J : ClosedPatchJets U g k_reg) {c₀ : ℝ},
      (∀ w ∈ U, c₀ ≤ g w) → ∀ w ∈ closure U, c₀ ≤ J.value w := by
    intro g J c₀ hG w hw
    have hContJ := AppA.Lemma05ClosedPatchAlgebra.closedPatchJets_value_continuousOn J
    have hClosedSet : IsClosed (closure U ∩ J.value ⁻¹' Set.Ici c₀) :=
      hContJ.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    have hSubU : U ⊆ closure U ∩ J.value ⁻¹' Set.Ici c₀ := fun y hy =>
      ⟨subset_closure hy, by show c₀ ≤ J.value y; rw [J.value_eq hy]; exact hG y hy⟩
    exact (hClosedSet.closure_subset_iff.mpr hSubU hw).2
  have hHz_lower : ∀ w ∈ closure U, c_min ≤ J_h0z.value w :=
    hLowerOn J_h0z fun w _ => hhmin _
  have hNormSq_lower : ∀ w ∈ closure U, 1 ≤ J_normSq.value w :=
    hLowerOn J_normSq fun w _ => by
      change 1 ≤ (1 : ℝ) + mulBilin (deriv (liftCircle L h) ((χ_b.graphPoint w) 2))
        (deriv (liftCircle L h) ((χ_b.graphPoint w) 2))
      have hSq : 0 ≤ deriv (liftCircle L h) ((χ_b.graphPoint w) 2) *
          deriv (liftCircle L h) ((χ_b.graphPoint w) 2) := mul_self_nonneg _
      simpa only [mulBilin, ContinuousLinearMap.mul_apply'] using le_add_of_nonneg_right hSq
  obtain ⟨J_sqrt, hJsqrt⟩ := hSqrt hConvU J_normSq hNormSq_lower hJnormSq
  have hSqrt_lower : ∀ w ∈ closure U, 1 ≤ J_sqrt.value w :=
    hLowerOn J_sqrt fun w _ => by
      change 1 ≤ Real.sqrt (1 + deriv (liftCircle L h) ((χ_b.graphPoint w) 2) *
        deriv (liftCircle L h) ((χ_b.graphPoint w) 2))
      rw [Real.one_le_sqrt]
      nlinarith [mul_self_nonneg (deriv (liftCircle L h) ((χ_b.graphPoint w) 2))]
  obtain ⟨J_invN, hJinvN⟩ := hInvN hConvU J_sqrt hSqrt_lower hJsqrt
  obtain ⟨J_invH, hJinvH⟩ := hInvH hConvU J_h0z hHz_lower hJh0z
  obtain ⟨J_invN2, hJinvN2⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConvU J_invN J_invN
    (by norm_num) (by norm_num) hJinvN hJinvN
  obtain ⟨J_invN3, hJinvN3⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConvU J_invN J_invN2
    (by norm_num) (by norm_num) hJinvN hJinvN2
  obtain ⟨J_invHN, hJinvHN⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConvU J_invH J_invN
    (by norm_num) (by norm_num) hJinvH hJinvN
  obtain ⟨J_k2, hJk2⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConvU J_h2z J_invN3
    (by norm_num) (by norm_num) hJh2z hJinvN3
  let J_k2neg := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM
    (-ContinuousLinearMap.id ℝ ℝ) J_k2
  have hJk2neg : HolderBudget J_k2neg (1 / 2) B_k2 :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM
        (-ContinuousLinearMap.id ℝ ℝ) hJk2)
      (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBhz_nn)
        (mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBinvN0)
          (mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBinvN0) hBinvN0)))
        (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
  let J_kap := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd J_invHN J_k2neg
  have hJkap : HolderBudget J_kap (1 / 2) B_kap :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsAdd hJinvHN hJk2neg
  let J_negKap := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM
    (-ContinuousLinearMap.id ℝ ℝ) J_kap
  have hJnegKap : HolderBudget J_negKap (1 / 2) B_kap :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM
        (-ContinuousLinearMap.id ℝ ℝ) hJkap)
      (mul_le_of_le_one_left (AppA.Lemma05ClosedPatchAlgebra.holderBudget_nonneg hJkap)
        (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
  obtain ⟨J_x0_h, hJx0_h⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConvU J_x0 J_invHN
    (by norm_num) (by norm_num) hJx0 hJinvHN
  obtain ⟨J_x1_h, hJx1_h⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConvU J_x1 J_invHN
    (by norm_num) (by norm_num) hJx1 hJinvHN
  obtain ⟨J_h1n, hJh1n⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConvU J_h1z J_invN
    (by norm_num) (by norm_num) hJh1z hJinvN
  let J_n2 := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM
    (-ContinuousLinearMap.id ℝ ℝ) J_h1n
  have hJn2 : HolderBudget J_n2 (1 / 2) (C_bil * 1 * B_hz * B_invN) :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM
        (-ContinuousLinearMap.id ℝ ℝ) hJh1n)
      (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBhz_nn) hBinvN0)
        (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
  obtain ⟨J_c0, hJc0⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConvU J_negKap J_x0_h
    (by norm_num) (by norm_num) hJnegKap hJx0_h
  obtain ⟨J_c1, hJc1⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConvU J_negKap J_x1_h
    (by norm_num) (by norm_num) hJnegKap hJx1_h
  obtain ⟨J_c2, hJc2⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConvU J_negKap J_n2
    (by norm_num) (by norm_num) hJnegKap hJn2
  let J_v0' := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM (emb 0) J_c0
  let J_v1' := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM (emb 1) J_c1
  let J_v2' := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM (emb 2) J_c2
  have hJv0' : HolderBudget J_v0' (1 / 2) B_c0 :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM (emb 0) hJc0)
      (mul_le_of_le_one_left (by positivity) (hEmb 0))
  have hJv1' : HolderBudget J_v1' (1 / 2) B_c1 :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM (emb 1) hJc1)
      (mul_le_of_le_one_left (by positivity) (hEmb 1))
  have hJv2' : HolderBudget J_v2' (1 / 2) B_c2 :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM (emb 2) hJc2)
      (mul_le_of_le_one_left (by positivity) (hEmb 2))
  let J_tot := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd
    (AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd J_v0' J_v1') J_v2'
  have hJtot : HolderBudget J_tot (1 / 2) B_tr :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsAdd
      (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsAdd hJv0' hJv1') hJv2'
  have hWpOpen : IsOpen χ_b.wallPatch := AppA.Lemma05TubeCover.isOpen_wallPatch χ_b
  have hWpSub : χ_b.wallPatch ⊆ U := fun _ hw => hw.1
  let J_wall : ClosedPatchJets χ_b.wallPatch (fun w => liftField L (capillaryWallLocal 1 h) (χ_b.graphPoint w)) k_reg :=
    (J_tot.restrict hWpOpen hWpSub).transfer (fun w _ => by
    have hWallEq : liftField L (capillaryWallLocal 1 h) (χ_b.graphPoint w) =
        (-1 * curvature h ((χ_b.graphPoint w) 2)) •
          outwardNormal h (periodicProjection L (χ_b.graphPoint w)).1 ((χ_b.graphPoint w) 2) := rfl
    rw [hWallEq]
    have hHwPos : 0 < liftCircle L h ((χ_b.graphPoint w) 2) := hc_min.trans_le (hhmin _)
    have hNwPos : 0 < Real.sqrt (1 + deriv (liftCircle L h) ((χ_b.graphPoint w) 2) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    ext i
    dsimp only [J_tot, J_v0', J_v1', J_v2', J_negKap, J_kap, J_k2neg, J_n2, J_x0, J_x1, J_z,
      emb, proj, mulBilin]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.mul_apply', neg_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      outwardNormal, curvature, periodicProjection, neg_one_mul]
    simp_rw [← sq]
    fin_cases i <;>
      · simp [EuclideanSpace.proj]
        field_simp [hHwPos.ne', hNwPos.ne']
        ring)
  obtain ⟨M, H, hB, hSum⟩ := hJtot
  have hBr := hB.restrict hWpOpen hWpSub
  exact ⟨J_wall, M, H, ⟨hBr.M_nonneg, hBr.H_nonneg, hBr.jet_le, hBr.increment_le⟩, hSum⟩

private lemma tubeWeakSolution_of_classicalStokes {L R_max : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L h))
    (hp : ∀ z : AddCircle L, 0 < h z) (hhmax : ∀ z : AddCircle L, h z ≤ R_max)
    {u : Velocity L} {π : Pressure L} (hSol : ClassicalStokes 1 1 h u π) :
    ∃ G_fn : PeriodicSpace L → Tensor,
      AppA.Lemma05Statement.TubeWeakSolution 1 h u G_fn π 0 0 0
        (capillaryWallLocal 1 h) := by
  classical
  have hL : 0 < L := Fact.out
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc0
  have hClosedU : IsClosed (liftedClosedTube h) :=
    isClosed_closure.preimage (continuous_periodicProjection L)
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc0 hp ((hh.of_le (by norm_num)).differentiable one_ne_zero)
  let G_fn : PeriodicSpace L → Tensor := fun q =>
    if _hq : q ∈ closure (tube h) then
      fderivWithin ℝ (liftField L u) (liftedClosedTube h)
        (WithLp.toLp 2 ![q.1.ofLp 0, q.1.ofLp 1, Quotient.out q.2])
    else 0
  have hProjShift : ∀ (m : ℤ) (y : Cartesian),
      periodicProjection L (y + m • !₂[0, 0, L]) = periodicProjection L y := fun m y => by
    refine Prod.ext (by ext j; fin_cases j <;> simp [periodicProjection]) ?_
    simp only [periodicProjection, PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul,
      Matrix.cons_val_two]
    change (((y 2 + (m : ℝ) * L : ℝ) : AddCircle L)) = (y 2 : AddCircle L)
    rw [← zsmul_eq_mul, QuotientAddGroup.eq]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-m, by simp [zsmul_eq_mul]⟩
  have hG_per : ∀ (m : ℤ) (x : Cartesian),
      x ∈ liftedClosedTube h →
      fderivWithin ℝ (liftField L u) (liftedClosedTube h) (x + m • !₂[0, 0, L]) =
        fderivWithin ℝ (liftField L u) (liftedClosedTube h) x := fun m x hx => by
    have hMaps : Set.MapsTo (fun y : Cartesian => y + m • !₂[0, 0, L])
        (liftedClosedTube h) (liftedClosedTube h) := by
      intro y hy
      change periodicProjection L (y + m • !₂[0, 0, L]) ∈ closure (tube h)
      rw [hProjShift]; exact hy
    have hEqComp : (liftField L u ∘ (fun y : Cartesian => y + m • !₂[0, 0, L])) = liftField L u :=
      funext fun y => by simp only [Function.comp_apply, liftField, hProjShift]
    have hDiffAt : DifferentiableWithinAt ℝ (liftField L u) (liftedClosedTube h)
        (x + m • !₂[0, 0, L]) :=
      hSol.velocityClosure.differentiableOn one_ne_zero _ (hMaps hx)
    have hHasS : HasFDerivWithinAt (fun y : Cartesian => y + m • !₂[0, 0, L])
        (ContinuousLinearMap.id ℝ Cartesian) (liftedClosedTube h) x :=
      ((hasFDerivAt_id x).add_const (m • !₂[0, 0, L])).hasFDerivWithinAt
    have hChain := (hDiffAt.hasFDerivWithinAt.comp x hHasS hMaps).congr
      (fun y _ => (congrFun hEqComp y).symm) (congrFun hEqComp x).symm
    rw [ContinuousLinearMap.comp_id] at hChain
    exact (hChain.fderivWithin (hUniqueCl x hx)).symm
  have hG_eq_cl : ∀ x ∈ liftedClosedTube h,
      liftField L G_fn x = fderivWithin ℝ (liftField L u) (liftedClosedTube h) x := by
    intro x hx
    have hMem : periodicProjection L x ∈ closure (tube h) := hx
    let x₀ : Cartesian := WithLp.toLp 2 ![x 0, x 1, Quotient.out (x 2 : AddCircle L)]
    have hLiftVal : liftField L G_fn x =
        (if _hq : periodicProjection L x ∈ closure (tube h) then
          fderivWithin ℝ (liftField L u) (liftedClosedTube h) x₀ else 0) := rfl
    rw [hLiftVal, dite_eq_left hMem]
    have hQuot : ((Quotient.out (x 2 : AddCircle L) : ℝ) : AddCircle L) = (x 2 : AddCircle L) :=
      Quotient.out_eq _
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hQuot)
    have hxEq : x₀ + m • !₂[0, 0, L] = x := by
      ext i; fin_cases i
      · simp [x₀]
      · simp [x₀]
      · simp only [x₀, PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul]
        have hm' : (m : ℝ) * L = -(Quotient.out (x 2 : AddCircle L)) + x 2 := by
          simpa [zsmul_eq_mul] using hm
        change Quotient.out (x 2 : AddCircle L) + (m : ℝ) * (!₂[0, 0, L] : Cartesian) 2 = x 2
        rw [show (!₂[0, 0, L] : Cartesian) 2 = L from rfl]
        linarith only [hm']
    have hBaseMem : x₀ ∈ liftedClosedTube h := by
      rw [← hxEq] at hx
      change periodicProjection L (x₀ + m • !₂[0, 0, L]) ∈ closure (tube h) at hx
      rwa [hProjShift] at hx
    rw [← hxEq, hG_per m x₀ hBaseMem]
  have hG_eq_open : EqOn (liftField L G_fn) (fderiv ℝ (liftField L u)) (liftedTube h) := fun x hx => by
    have hSub : liftedTube h ⊆ liftedClosedTube h := fun _ hy => subset_closure hy
    rw [hG_eq_cl x (hSub hx), ← fderivWithin_subset hSub (hOpenU.uniqueDiffWithinAt hx)
      (hSol.velocityClosure.differentiableOn one_ne_zero _ (hSub hx)),
      fderivWithin_of_isOpen hOpenU hx]
  have hRpos : 0 < R_max := (hp (0 : AddCircle L)).trans_le (hhmax _)
  have hFundSub : fundamentalTube h ⊆ Metric.closedBall (0 : Cartesian) (R_max + L) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hxU : x ∈ liftedTube h := hx.1
    rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp] at hxU
    have hxT : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ R_max := hxU.le.trans (hhmax _)
    have hx0 : |x 0| ≤ R_max := (PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1]) 0).trans hxT
    have hx1 : |x 1| ≤ R_max := (PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1]) 1).trans hxT
    have hx2 : |x 2| ≤ L := abs_of_nonneg hx.2.1 |>.trans_le hx.2.2.le
    have hVec : x = x 0 • PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
        x 1 • PiLp.single 2 (1 : Fin 3) (1 : ℝ) +
        x 2 • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    have hNorm3 : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
      rw [hVec]
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans ?_) (by simp [norm_smul, PiLp.norm_single, Real.norm_eq_abs])
      simp [norm_smul, PiLp.norm_single, Real.norm_eq_abs]
    have hBetter : ‖x‖ ≤ R_max + L := by
      have hSq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hTsq : x 0 ^ 2 + x 1 ^ 2 ≤ R_max ^ 2 := by
        have := (sq_le_sq₀ (norm_nonneg _) hRpos.le).mpr hxT
        rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at this
      have hZsq : x 2 ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs (x 2)]
        exact (sq_le_sq₀ (abs_nonneg _) hL.le).mpr hx2
      have hSumSq : ‖x‖ ^ 2 ≤ (R_max + L) ^ 2 := by
        nlinarith only [hSq, hTsq, hZsq, hRpos, hL]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSumSq
    exact hBetter
  let K_fund : Set Cartesian := closure (fundamentalTube h)
  have hKfund : IsCompact K_fund :=
    (isCompact_closedBall (0 : Cartesian) (R_max + L)).of_isClosed_subset isClosed_closure
      (closure_minimal hFundSub Metric.isClosed_closedBall)
  have hMeasFund : MeasurableSet (fundamentalTube h) := measurableSet_fundamentalTube hc0
  have hFundSubK : fundamentalTube h ⊆ K_fund := subset_closure
  have hKfundSubCl : K_fund ⊆ liftedClosedTube h :=
    closure_minimal (fun _ hx => subset_closure hx.1) hClosedU
  have hFundBall : fundamentalTube h ⊆ Metric.ball (0 : Cartesian) (R_max + L + 1) :=
    fun _ hx => Metric.closedBall_subset_ball (by linarith) (hFundSub hx)
  have hMemU : MemLp (liftField L u) 2 (volume.restrict (fundamentalTube h)) :=
    memLp_two_of_compact_superset hMeasFund hFundSubK hKfund hFundBall
      (hSol.velocityClosure.continuousOn.mono hKfundSubCl) (fun _ _ => rfl)
  have hMemG : MemLp (liftField L G_fn) 2 (volume.restrict (fundamentalTube h)) :=
    memLp_two_of_compact_superset hMeasFund hFundSubK hKfund hFundBall
      ((hSol.velocityClosure.continuousOn_fderivWithin hUniqueCl le_rfl).mono hKfundSubCl)
      (fun x hx => hG_eq_cl x (subset_closure hx.1))
  have hMemP : MemLp (liftField L π) 2 (volume.restrict (fundamentalTube h)) :=
    memLp_two_of_compact_superset hMeasFund hFundSubK hKfund hFundBall
      (hSol.pressureClosure.mono hKfundSubCl) (fun _ _ => rfl)
  have hWeakF := weakDerivative_of_contDiffOn hOpenU (hSol.velocityInterior.of_le (by norm_num))
  have hWeakG : WeakDerivative volume (liftedTube h) (liftField L u) (liftField L G_fn) := by
    intro e ψ hψ1 hψ2 hψ3
    rw [hWeakF e ψ hψ1 hψ2 hψ3]
    congr 1
    refine setIntegral_congr_fun hOpenU.measurableSet fun x hx => ?_
    dsimp only
    rw [hG_eq_open hx]
  have hDiv : ∀ᵐ x ∂volume.restrict (liftedTube h),
      divergenceOf (liftField L G_fn x) = liftField L (0 : Pressure L) x := by
    filter_upwards [ae_restrict_mem hOpenU.measurableSet] with x hx
    have h1 := hSol.incompressible x hx
    rw [fderivWithin_of_isOpen hOpenU hx] at h1
    rw [hG_eq_open hx, h1]
    rfl
  refine ⟨G_fn, hMemU, hMemG, hMemP, hWeakG, hDiv, fun ψ hψ => ?_⟩
  have hbCont : ContinuousOn (S07.Lemma02Statement.wallPullback L h (capillaryWallLocal 1 h))
      Set.univ := by
    have hh1 := hh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))
    have hh2 := hh.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))
    have hD1 : Continuous (deriv (liftCircle L h)) := hh.continuous_deriv (by simp)
    have hD2 : Continuous (deriv (deriv (liftCircle L h))) := by
      have := hh.continuous_iteratedDeriv 2 (by simp)
      simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using this
    have hN : Continuous (fun z : ℝ => Real.sqrt (1 + deriv (liftCircle L h) z ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add (hD1.pow 2))
    have hNne : ∀ z : ℝ, Real.sqrt (1 + deriv (liftCircle L h) z ^ 2) ≠ 0 := fun z =>
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hKap : Continuous (curvature h) := by
      refine Continuous.sub ?_ ?_
      · exact continuous_const.div (hh1.continuous.mul hN)
          fun z => mul_ne_zero (hp (z : AddCircle L)).ne' (hNne z)
      · exact hD2.div (hN.pow 3) fun z => pow_ne_zero 3 (hNne z)
    have hEqWall : S07.Lemma02Statement.wallPullback L h (capillaryWallLocal 1 h) = fun q : ℝ × ℝ =>
        (-1 * curvature h q.2) • WithLp.toLp 2 ![
          Real.cos q.1 / Real.sqrt (1 + deriv (liftCircle L h) q.2 ^ 2),
          Real.sin q.1 / Real.sqrt (1 + deriv (liftCircle L h) q.2 ^ 2),
          -deriv (liftCircle L h) q.2 / Real.sqrt (1 + deriv (liftCircle L h) q.2 ^ 2)] := by
      ext q i
      change (liftField L (capillaryWallLocal 1 h)
        (tubeWallPoint L h !₂[q.1, q.2])).ofLp i = _
      have hTz : (tubeWallPoint L h !₂[q.1, q.2]) 2 = q.2 := by simp [tubeWallPoint]
      have hTp0 : (periodicProjection L (tubeWallPoint L h !₂[q.1, q.2])).1.ofLp 0 =
          liftCircle L h q.2 * Real.cos q.1 := by simp [tubeWallPoint, periodicProjection]
      have hTp1 : (periodicProjection L (tubeWallPoint L h !₂[q.1, q.2])).1.ofLp 1 =
          liftCircle L h q.2 * Real.sin q.1 := by simp [tubeWallPoint, periodicProjection]
      have hHq : liftCircle L h q.2 ≠ 0 := (hp (q.2 : AddCircle L)).ne'
      change ((-1 * curvature h ((tubeWallPoint L h !₂[q.1, q.2]) 2)) •
        outwardNormal h (periodicProjection L (tubeWallPoint L h !₂[q.1, q.2])).1
          ((tubeWallPoint L h !₂[q.1, q.2]) 2)).ofLp i = _
      rw [hTz]
      fin_cases i
      · simp [outwardNormal, hTp0, mul_div_cancel_left₀ _ hHq]
      · simp [outwardNormal, hTp1, mul_div_cancel_left₀ _ hHq]
      · simp [outwardNormal]
    rw [hEqWall]
    refine Continuous.continuousOn ?_
    refine (continuous_const.mul (hKap.comp continuous_snd)).smul ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (Real.continuous_cos.comp continuous_fst).div (hN.comp continuous_snd) fun q => hNne q.2
    · exact (Real.continuous_sin.comp continuous_fst).div (hN.comp continuous_snd) fun q => hNne q.2
    · exact (hD1.comp continuous_snd).neg.div (hN.comp continuous_snd) fun q => hNne q.2
  have hMom : ∀ x ∈ liftedTube h,
      (-1 : ℝ) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
        gradientWithin (liftField L π) (liftedTube h) x = liftField L (0 : Velocity L) x := fun x hx => by
    change (-1 : ℝ) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
      gradientWithin (liftField L π) (liftedTube h) x = 0
    simpa only [one_smul] using hSol.momentum x hx
  have hTr : ∀ x ∈ liftedSurface h,
      stress 1 (liftField L π x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) =
      liftField L (capillaryWallLocal 1 h) x := fun x hx => by
    rw [hSol.traction x hx]
    dsimp only [liftField, Function.comp_apply, capillaryWallLocal, periodicProjection]
    rw [Quotient.liftOn_mk]
  have hIBP := S07.Lemma02ClassicalWeak.stress_ibp_on_fundamentalTube
    (hh.of_le (by norm_num)) hp 1 hSol.velocityInterior hSol.velocityClosure
    hSol.pressureInterior hSol.pressureClosure (d := (0 : Pressure L)) contDiffOn_const
    (dGrad := fun _ => (0 : Cartesian)) continuousOn_const
    (fun x hx => by
      have hd : HasFDerivWithinAt (fun _ : Cartesian => (0 : ℝ)) 0 (liftedTube h) x :=
        hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℝ) x (liftedTube h)
      change (InnerProductSpace.toDual ℝ Cartesian).symm
        (fderivWithin ℝ (fun _ : Cartesian => (0 : ℝ)) (liftedTube h) x) = 0
      rw [hd.fderivWithin (hOpenU.uniqueDiffWithinAt hx), map_zero])
    (f_tot := (0 : Velocity L)) continuousOn_const hMom hSol.incompressible hbCont hTr
    ((hψ.of_le (by norm_num)).contDiffOn)
  have hLHS :
      (∫ x in fundamentalTube h,
        frobeniusPairing (stress 1 (liftField L π x) (liftField L G_fn x) + liftField L (0 : PeriodicSpace L → Tensor) x)
          (fderiv ℝ (liftField L ψ) x)) =
      ∫ x in fundamentalTube h,
        frobeniusPairing (stress 1 (liftField L π x) (fderivWithin ℝ (liftField L u) (liftedTube h) x))
          (fderivWithin ℝ (liftField L ψ) (liftedTube h) x) := by
    refine setIntegral_congr_fun hMeasFund fun x hx => ?_
    have hxU : x ∈ liftedTube h := hx.1
    rw [hG_eq_open hxU]
    simp_rw [← fderivWithin_of_isOpen hOpenU hxU]
    simp only [liftField, Function.comp_apply, Pi.zero_apply, add_zero]
  rw [hLHS, hIBP]
  simp only [one_smul, sub_zero]

private lemma wall_trace_cm_of_classicalStokes {L c_min R_max B_f B_u B_p : ℝ}
    [Fact (0 < L)]
    (hA05 : AppA.Lemma05Statement.statement)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ R_max) (hBf : 0 ≤ B_f) (hBu : 0 ≤ B_u) (hBp : 0 ≤ B_p)
    {k_reg : ℕ} (hk_reg : 3 ≤ k_reg) :
    ∃ M_u4 ≥ 0,
      ∀ (h : AddCircle L → ℝ) (_hh_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L h))
        (J_h : ClosedPatchJets Set.univ (liftCircle L h) (k_reg + 2)),
        HolderBudget J_h (1 / 2) B_f →
        (∀ z : AddCircle L, c_min ≤ h z ∧ h z ≤ R_max) →
        ∀ {u : Velocity L} {π : Pressure L},
          ClassicalStokes 1 1 h u π →
          (∀ y ∈ liftedClosedTube h, ‖liftField L u y‖ ≤ B_u ∧ |liftField L π y| ≤ B_p) →
          ∀ (comp_idx : Fin 3),
            ContDiff ℝ (k_reg + 1 : ℕ) (fun y => (liftField L u !₂[liftCircle L h y, 0, y]).ofLp comp_idx) ∧
            ∀ (i : ℕ), i ≤ k_reg + 1 → ∀ z : ℝ,
              |iteratedDeriv i (fun y => (liftField L u !₂[liftCircle L h y, 0, y]).ofLp comp_idx) z| ≤ M_u4 := by
  have hL : 0 < L := Fact.out
  let R₀ : ℝ := min (c_min / 4) (L / 4)
  have hR₀ : 0 < R₀ := lt_min (by positivity) (by positivity)
  have hR₀_cmin4 : R₀ ≤ c_min / 4 := min_le_left _ _
  have hR₀_L4 : R₀ ≤ L / 4 := min_le_right _ _
  have h2R₀_L2 : 2 * R₀ ≤ L / 2 := by linarith only [hR₀_L4]
  let r₀ : ℝ := R₀ / 2
  have hr₀ : 0 < r₀ := by positivity
  have hrR : r₀ < R₀ := by dsimp only [r₀]; linarith only [hR₀]
  obtain ⟨K_chart, hKchart0, hChart⟩ :=
    uniform_tubeChartHeight_budget hL hc_min hc_le hR₀ hR₀_cmin4 (by positivity : 0 ≤ 4 * B_f)
      (by omega : 1 ≤ k_reg + 1)
  obtain ⟨B_tr, hBtr0, hTrData⟩ :=
    uniform_capillary_traction_data hL hc_min hc_le hR₀ hR₀_cmin4 hBf hKchart0 (by omega : 1 ≤ k_reg)
  obtain ⟨C_loc, hCloc0, hLocReg⟩ := hA05.2 1 (1 / 2) zero_lt_one (by norm_num) (by norm_num)
    k_reg r₀ R₀ K_chart hr₀ hrR
  rw [show max 2 (k_reg + 1) = k_reg + 1 by omega] at hLocReg
  let η_loc : ℝ := min (r₀ / (4 * (B_f + 1))) (r₀ / 4)
  have hη_loc : 0 < η_loc := lt_min (by positivity) (by positivity)
  have hRmax0 : 0 < R_max := lt_of_lt_of_le hc_min hc_le
  let δ_ε : ℝ := min (1 / 2) (r₀ / (4 * (R_max + 1)))
  have hδε : 0 < δ_ε := lt_min (by norm_num) (by positivity)
  have hδε_le : δ_ε ≤ 1 / 2 := min_le_left _ _
  let Kφ : ℝ := 4 * ((((k_reg + 2 : ℕ) : ℝ) + 2) * (B_f + (L + η_loc) + 1))
  have hKφ : 0 ≤ Kφ := mul_nonneg (by positivity) (by positivity)
  obtain ⟨C_alg, hCalg0, hAlg⟩ :=
    AppA.Lemma05ClosedPatchAlgebra.exists_closedPatchJets_comp (E := ℝ) (V := Cartesian)
      (k_reg + 1) (1 / 2) Kφ (by norm_num) (by norm_num) hKφ
  rw [show max 1 (k_reg + 1) = k_reg + 1 by omega] at hAlg
  let volBall : ℝ := (volume (Metric.ball (0 : Cartesian) R₀)).toReal ^ (1 / 2 : ℝ)
  let B_l2u : ℝ := B_u * volBall
  let B_l2p : ℝ := B_p * volBall
  let M_u4 : ℝ := C_alg * (C_loc * (B_tr + B_l2u + B_l2p))
  have hMu4_nn : 0 ≤ M_u4 :=
    mul_nonneg hCalg0 (mul_nonneg hCloc0 (add_nonneg (add_nonneg hBtr0
      (mul_nonneg hBu (Real.rpow_nonneg ENNReal.toReal_nonneg _)))
      (mul_nonneg hBp (Real.rpow_nonneg ENNReal.toReal_nonneg _))))
  refine ⟨M_u4, hMu4_nn, ?_⟩
  intro h hh_cd J_h hJh hBand u π hStokes hBd comp_idx
  have hp : ∀ z' : AddCircle L, 0 < h z' := fun z' => lt_of_lt_of_le hc_min (hBand z').1
  have hhmin : ∀ z' : AddCircle L, c_min ≤ h z' := fun z' => (hBand z').1
  have hhmax : ∀ z' : AddCircle L, h z' ≤ R_max := fun z' => (hBand z').2
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh_cd.continuous
  let J_h4 := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsOfLe J_h (by omega : k_reg + 1 ≤ k_reg + 2)
  have hJh4 : HolderBudget J_h4 (1 / 2) (4 * B_f) :=
    AppA.Lemma05ClosedPatchAlgebra.holderBudget_ofLe_convex convex_univ J_h
      (by norm_num) (by norm_num) hJh (by omega : k_reg + 1 ≤ k_reg + 2)
  have hAtZ : ∀ z : ℝ,
      ContDiffAt ℝ (k_reg + 1 : ℕ) (fun y => (liftField L u !₂[liftCircle L h y, 0, y]).ofLp comp_idx) z ∧
      ∀ (i : ℕ), i ≤ k_reg + 1 →
        |iteratedDeriv i (fun y => (liftField L u !₂[liftCircle L h y, 0, y]).ofLp comp_idx) z| ≤ M_u4 := by
    intro z
    let m₀ : ℤ := toIcoDiv hL 0 z
    let z₀' : ℝ := toIcoMod hL 0 z
    have hz₀'_mem : z₀' ∈ Ico 0 L := toIcoMod_mem_Ico' hL z
    have hz₀_eq : z₀' + m₀ • L = z := toIcoMod_add_toIcoDiv_zsmul hL 0 z
    obtain ⟨J_a, hJa_bd⟩ := hChart h J_h4 hJh4 hBand z₀' (Ico_subset_Icc_self hz₀'_mem)
    let χ_b := AppA.Lemma05TubeCover.tubeBoundaryChart hc_min hhmin hR₀_cmin4 0 z₀' J_a hJa_bd
    let c' : Cartesian := tubeWallPoint L h !₂[0, z₀']
    have hc'_eq : c' = !₂[liftCircle L h z₀', 0, z₀'] := by simp [c', tubeWallPoint]
    obtain ⟨G_fn, hTubeSol⟩ := tubeWeakSolution_of_classicalStokes hh_cd hp hhmax hStokes
    have hDiffH : Differentiable ℝ (liftCircle L h) := hh_cd.differentiable (by simp)
    have hContDerivH : Continuous (deriv (liftCircle L h)) := hh_cd.continuous_deriv (by simp)
    let b_cap : PeriodicSpace L → Cartesian := capillaryWallLocal 1 h
    have hbCont_wall : Continuous (liftField L b_cap ∘ tubeWallPoint L h) := by
      have hD1 : Continuous (deriv (liftCircle L h)) := hContDerivH
      have hD2 : Continuous (deriv (deriv (liftCircle L h))) := by
        have := hh_cd.continuous_iteratedDeriv 2 (by simp)
        simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using this
      have hN : Continuous (fun z' : ℝ => Real.sqrt (1 + deriv (liftCircle L h) z' ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.add (hD1.pow 2))
      have hNne : ∀ z' : ℝ, Real.sqrt (1 + deriv (liftCircle L h) z' ^ 2) ≠ 0 := fun z' =>
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hKap : Continuous (curvature h) := by
        refine Continuous.sub ?_ ?_
        · exact continuous_const.div (hh_cd.continuous.mul hN)
            fun z' => mul_ne_zero (hp (z' : AddCircle L)).ne' (hNne z')
        · exact hD2.div (hN.pow 3) fun z' => pow_ne_zero 3 (hNne z')
      have hEqWall : (liftField L b_cap ∘ tubeWallPoint L h) = fun q : Transverse =>
          (-1 * curvature h (q.ofLp 1)) • WithLp.toLp 2 ![
            Real.cos (q.ofLp 0) / Real.sqrt (1 + deriv (liftCircle L h) (q.ofLp 1) ^ 2),
            Real.sin (q.ofLp 0) / Real.sqrt (1 + deriv (liftCircle L h) (q.ofLp 1) ^ 2),
            -deriv (liftCircle L h) (q.ofLp 1) / Real.sqrt (1 + deriv (liftCircle L h) (q.ofLp 1) ^ 2)] := by
        ext q j
        change (liftField L b_cap (tubeWallPoint L h q)).ofLp j = _
        have hTz : (tubeWallPoint L h q) 2 = q.ofLp 1 := by simp [tubeWallPoint]
        have hTp0 : (periodicProjection L (tubeWallPoint L h q)).1.ofLp 0 =
            liftCircle L h (q.ofLp 1) * Real.cos (q.ofLp 0) := by simp [tubeWallPoint, periodicProjection]
        have hTp1 : (periodicProjection L (tubeWallPoint L h q)).1.ofLp 1 =
            liftCircle L h (q.ofLp 1) * Real.sin (q.ofLp 0) := by simp [tubeWallPoint, periodicProjection]
        have hHq : liftCircle L h (q.ofLp 1) ≠ 0 := (hp (q.ofLp 1 : AddCircle L)).ne'
        change ((-1 * curvature h ((tubeWallPoint L h q) 2)) •
          outwardNormal h (periodicProjection L (tubeWallPoint L h q)).1
            ((tubeWallPoint L h q) 2)).ofLp j = _
        rw [hTz]
        fin_cases j
        · simp [outwardNormal, hTp0, mul_div_cancel_left₀ _ hHq]
        · simp [outwardNormal, hTp1, mul_div_cancel_left₀ _ hHq]
        · simp [outwardNormal]
      rw [hEqWall]
      refine (continuous_const.mul (hKap.comp (PiLp.continuous_apply 2 _ 1))).smul ?_
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
      fin_cases j
      · exact (Real.continuous_cos.comp (PiLp.continuous_apply 2 _ 0)).div
          (hN.comp (PiLp.continuous_apply 2 _ 1)) fun q => hNne (q.ofLp 1)
      · exact (Real.continuous_sin.comp (PiLp.continuous_apply 2 _ 0)).div
          (hN.comp (PiLp.continuous_apply 2 _ 1)) fun q => hNne (q.ofLp 1)
      · exact (hD1.comp (PiLp.continuous_apply 2 _ 1)).neg.div
          (hN.comp (PiLp.continuous_apply 2 _ 1)) fun q => hNne (q.ofLp 1)
    have hWallEq : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Metric.ball c' R₀ →
        χ_b.wallPairing (liftField L b_cap) ψ =
          AppA.Lemma05Statement.tubeWallPairing L h (liftField L b_cap)
            (liftField L (AppA.Lemma05TubeCover.periodizeBallTest c' ψ)) :=
      fun ψ hψ hψc hψs => AppA.Lemma05TubeCover.tubeBoundaryChart_wallPairing_eq
        hc_min hhmin hR₀_cmin4 hR₀ h2R₀_L2 hDiffH hContDerivH 0 z₀' J_a hJa_bd
        b_cap hbCont_wall ψ hψ hψc hψs
    let Q_R : Set Cartesian := liftedTube h ∩ Metric.ball c' R₀
    have hQR_open : IsOpen Q_R := (isOpen_liftedTube hc0).inter Metric.isOpen_ball
    have hF0 : ForceBound (liftedTube h) (1 / 2) (liftField L (0 : Velocity L)) 0 k_reg := by
      have h0 := S07.Lemma02HolderBridge.forceBound_of_holderData
        (S07.Lemma02HolderBridge.holderData_zero (β := 1 / 2) (isOpen_liftedTube hc0) (k_reg - 1) (by norm_num))
      rwa [show (k_reg - 1) + 1 = k_reg by omega] at h0
    have hPhi0 : HolderData (liftedTube h) (liftField L (0 : PeriodicSpace L → Tensor)) k_reg (1 / 2) 0 :=
      S07.Lemma02HolderBridge.holderData_zero (β := 1 / 2) (isOpen_liftedTube hc0) k_reg (by norm_num)
    have hLocSol := AppA.Lemma05TubeCover.localWeakSolution_of_tube hc0 h2R₀_L2 hTubeSol hF0 hPhi0 hWallEq
    have hF0_R : ForceBound Q_R (1 / 2) (liftField L (0 : Velocity L)) 0 k_reg := by
      have h0 := S07.Lemma02HolderBridge.forceBound_of_holderData
        (S07.Lemma02HolderBridge.holderData_zero (β := 1 / 2) hQR_open (k_reg - 1) (by norm_num))
      rwa [show (k_reg - 1) + 1 = k_reg by omega] at h0
    have hPhi0_R : HolderData Q_R (liftField L (0 : PeriodicSpace L → Tensor)) k_reg (1 / 2) 0 :=
      S07.Lemma02HolderBridge.holderData_zero (β := 1 / 2) hQR_open k_reg (by norm_num)
    have hd0_R : HolderData Q_R (liftField L (0 : Pressure L)) k_reg (1 / 2) 0 :=
      S07.Lemma02HolderBridge.holderData_zero (β := 1 / 2) hQR_open k_reg (by norm_num)
    have hTr_cap := hTrData h J_h hJh hhmin hhmax z₀' (Ico_subset_Icc_self hz₀'_mem) J_a hJa_bd
    obtain ⟨ur, _pr, Bu, _Bp, hur_ae, _hpr_ae, hur_hd, _hpr_hd, hBuBp_bd, _⟩ :=
      hLocReg (liftedTube h) c' (LocalChart.boundary χ_b)
        (liftField L u) (liftField L G_fn) (liftField L π)
        (liftField L 0) (liftField L 0) (liftField L 0) (liftField L b_cap)
        0 0 0 B_tr hLocSol hF0_R hPhi0_R hd0_R hTr_cap
    let Q_r : Set Cartesian := liftedTube h ∩ Metric.ball c' r₀
    have hQr_open : IsOpen Q_r := (isOpen_liftedTube hc0).inter Metric.isOpen_ball
    have hur_eqOn : EqOn ur (liftField L u) Q_r := by
      intro x hx
      by_contra hne
      obtain ⟨J_ur, _⟩ := hur_hd
      have hur_cont : ContinuousOn ur Q_r :=
        (AppA.Lemma05ClosedPatchAlgebra.closedPatchJets_value_continuousOn J_ur |>.mono subset_closure).congr
          fun y hy => (J_ur.value_eq hy).symm
      have hu_cont : ContinuousOn (liftField L u) Q_r :=
        hStokes.velocityInterior.continuousOn.mono Set.inter_subset_left
      have hOpenDiff : IsOpen {y ∈ Q_r | ur y ≠ liftField L u y} := by
        have hSetEq : {y ∈ Q_r | ur y ≠ liftField L u y} =
            Q_r ∩ (fun y => ur y - liftField L u y) ⁻¹' ({0} : Set Cartesian)ᶜ := by
          ext y; simp [sub_eq_zero]
        rw [hSetEq]
        exact (hur_cont.sub hu_cont).isOpen_inter_preimage hQr_open isClosed_singleton.isOpen_compl
      have hPosVol : 0 < volume {y ∈ Q_r | ur y ≠ liftField L u y} :=
        hOpenDiff.measure_pos volume ⟨x, hx, hne⟩
      have hZeroVol : volume {y ∈ Q_r | ur y ≠ liftField L u y} = 0 := by
        have hSubAe : {y ∈ Q_r | ur y ≠ liftField L u y} ⊆ Q_r := fun _ hy => hy.1
        have hEqR : (volume.restrict Q_r) {y ∈ Q_r | ur y ≠ liftField L u y} =
            volume {y ∈ Q_r | ur y ≠ liftField L u y} := by
          rw [Measure.restrict_apply hOpenDiff.measurableSet, Set.inter_eq_left.mpr hSubAe]
        rw [← hEqR]
        have h1 : volume.restrict Q_r {y ∈ Q_r | ur y ≠ liftField L u y} ≤
            volume.restrict Q_r {y | ur y ≠ liftField L u y} :=
          measure_mono fun _ hy => hy.2
        exact le_antisymm (h1.trans_eq (ae_iff.mp hur_ae)) zero_le
      exact hPosVol.ne' hZeroVol
    have hL2_u : l2Norm Q_R (liftField L u) ≤ B_l2u :=
      l2Norm_le_bound_ball hBu Set.inter_subset_right
        (fun y hy => (hBd y (subset_closure hy.1)).1) hQR_open.measurableSet
    have hL2_p : l2Norm Q_R (liftField L π) ≤ B_l2p :=
      l2Norm_le_bound_ball hBp Set.inter_subset_right
        (fun y hy => (hBd y (subset_closure hy.1)).2) hQR_open.measurableSet
    have hBu_le : Bu ≤ C_loc * (B_tr + B_l2u + B_l2p) := by
      obtain ⟨J_pr, hJpr⟩ := _hpr_hd
      have hBp_nn : 0 ≤ _Bp := AppA.Lemma05ClosedPatchAlgebra.holderBudget_nonneg hJpr
      have h1 : Bu ≤ Bu + _Bp := le_add_of_nonneg_right hBp_nn
      have h2 : C_loc * (0 + 0 + 0 + B_tr + l2Norm Q_R (liftField L u) + l2Norm Q_R (liftField L π)) ≤
          C_loc * (B_tr + B_l2u + B_l2p) :=
        mul_le_mul_of_nonneg_left (by linarith only [hL2_u, hL2_p]) hCloc0
      exact h1.trans (hBuBp_bd.trans h2)
    have hF_bd_real : ∀ j ≤ k_reg + 2, ∀ z' : ℝ, |iteratedDeriv j (liftCircle L h) z'| ≤ B_f := by
      intro j hj z'
      obtain ⟨M_f, _, ⟨hMf_nn, hHf_nn, hJet_le, _⟩, hSum_f⟩ := hJh
      have h1 := hJet_le j hj z' (by rw [closure_univ]; exact Set.mem_univ z')
      rw [J_h.agree j hj (Set.mem_univ z'), iteratedFDerivWithin_univ,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h1
      have hMi_le : M_f j ≤ B_f := by
        have hS := Finset.single_le_sum (f := M_f)
          (fun l hl => hMf_nn l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
          (Finset.mem_range.mpr (by omega : j < (k_reg + 2) + 1))
        linarith only [hS, hSum_f, hHf_nn]
      exact h1.trans hMi_le
    have hF_hol_real : ∀ z₁ z₂ : ℝ,
        |iteratedDeriv (k_reg + 2) (liftCircle L h) z₁ - iteratedDeriv (k_reg + 2) (liftCircle L h) z₂| ≤
          B_f * dist z₁ z₂ ^ (1 / 2 : ℝ) := by
      intro z₁ z₂
      by_cases hzw : z₁ = z₂
      · subst hzw; simp
      obtain ⟨M_f, H_f, ⟨hMf_nn, _, _, hHol_le⟩, hSum_f⟩ := hJh
      have hInc := hHol_le z₁ (by rw [closure_univ]; exact Set.mem_univ z₁)
        z₂ (by rw [closure_univ]; exact Set.mem_univ z₂) hzw
      rw [J_h.agree (k_reg + 2) le_rfl (Set.mem_univ z₁),
        J_h.agree (k_reg + 2) le_rfl (Set.mem_univ z₂),
        iteratedFDerivWithin_univ] at hInc
      have hOp : |iteratedDeriv (k_reg + 2) (liftCircle L h) z₁ -
          iteratedDeriv (k_reg + 2) (liftCircle L h) z₂| ≤
          ‖iteratedFDeriv ℝ (k_reg + 2) (liftCircle L h) z₁ -
            iteratedFDeriv ℝ (k_reg + 2) (liftCircle L h) z₂‖ := by
        have hEv := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ (k_reg + 2) (liftCircle L h) z₁ -
            iteratedFDeriv ℝ (k_reg + 2) (liftCircle L h) z₂)
          (fun _ : Fin (k_reg + 2) => (1 : ℝ))
        simpa only [sub_apply, ← iteratedDeriv_eq_iteratedFDeriv,
          Real.norm_eq_abs, norm_one, Finset.prod_const_one, mul_one] using hEv
      have hH_le : H_f ≤ B_f := by
        have hS := Finset.sum_nonneg fun l hl =>
          hMf_nn l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
        linarith only [hS, hSum_f]
      exact hOp.trans (hInc.trans (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg _)))
    let φ_eps : ℝ → ℝ → Cartesian := fun ε z' => !₂[(1 - δ_ε * ε) * liftCircle L h z', 0, z']
    let f_eps_comp : ℝ → ℝ → ℝ := fun ε z' => (liftField L u (φ_eps ε z')).ofLp comp_idx
    let f_lim_comp : ℝ → ℝ := fun z' => (liftField L u !₂[liftCircle L h z', 0, z']).ofLp comp_idx
    have hMapsTo : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
        Set.MapsTo (φ_eps ε) (Ioo (z₀' - η_loc) (z₀' + η_loc)) Q_r := by
      intro ε hε z' hz'
      have hPos_gt : 0 < liftCircle L h z' := hp (z' : AddCircle L)
      have hFac : 0 < 1 - δ_ε * ε := by nlinarith only [hε.1, hε.2, hδε, hδε_le]
      have hFac1 : 1 - δ_ε * ε < 1 := by nlinarith only [hε.1, hδε]
      have hTube : φ_eps ε z' ∈ liftedTube h := by
        rw [S05.Prop01ScreenedIdentity.mem_liftedTube_iff hp]
        have hEq : (periodicProjection L (φ_eps ε z')).1 =
            ((1 - δ_ε * ε) * liftCircle L h z') • PiLp.single 2 (0 : Fin 2) (1 : ℝ) := by
          ext j; fin_cases j <;> simp [periodicProjection, φ_eps]
        rw [hEq, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
          abs_of_pos (mul_pos hFac hPos_gt)]
        change (1 - δ_ε * ε) * liftCircle L h z' < liftCircle L h z'
        nlinarith only [hFac1, hPos_gt]
      have hBall : φ_eps ε z' ∈ Metric.ball c' r₀ := by
        rw [hc'_eq, Metric.mem_ball, dist_eq_norm]
        have hDerivH : ∀ y : ℝ, |deriv (liftCircle L h) y| ≤ B_f := fun y => by
          simpa only [iteratedDeriv_one] using hF_bd_real 1 (by omega) y
        have hLipH : |liftCircle L h z' - liftCircle L h z₀'| ≤ B_f * |z' - z₀'| := by
          have hLip : LipschitzWith (Real.toNNReal B_f) (liftCircle L h) := by
            refine lipschitzWith_of_nnnorm_deriv_le (hh_cd.differentiable (by simp)) fun y => ?_
            rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal B_f hBf]
            exact hDerivH y
          simpa only [Real.dist_eq, Real.coe_toNNReal B_f hBf] using hLip.dist_le_mul z' z₀'
        have hDistZ : |z' - z₀'| < η_loc := abs_lt.mpr ⟨by linarith only [hz'.1], by linarith only [hz'.2]⟩
        have hPart1 : |liftCircle L h z' - liftCircle L h z₀'| < r₀ / 4 := by
          have h1 : B_f * |z' - z₀'| ≤ B_f * (r₀ / (4 * (B_f + 1))) :=
            mul_le_mul_of_nonneg_left (hDistZ.le.trans (min_le_left _ _)) hBf
          have h2 : B_f * (r₀ / (4 * (B_f + 1))) < r₀ / 4 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hBf, hr₀]
          exact hLipH.trans_lt (h1.trans_lt h2)
        have hPart2 : |δ_ε * ε * liftCircle L h z'| < r₀ / 4 := by
          have hBnd : liftCircle L h z' ≤ R_max := hhmax (z' : AddCircle L)
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg hδε.le hε.1.le) hPos_gt.le)]
          have h1 : δ_ε * ε * liftCircle L h z' ≤ (r₀ / (4 * (R_max + 1))) * (1 / 2) * R_max :=
            mul_le_mul (mul_le_mul (min_le_right _ _) hε.2.le hε.1.le (by positivity))
              hBnd hPos_gt.le (by positivity)
          have h2 : (r₀ / (4 * (R_max + 1))) * (1 / 2) * R_max < r₀ / 4 := by
            calc
              (r₀ / (4 * (R_max + 1))) * (1 / 2) * R_max
                  ≤ (r₀ / (4 * (R_max + 1))) * 1 * R_max := by gcongr; norm_num
              _ = r₀ * R_max / (4 * (R_max + 1)) := by ring
              _ < r₀ / 4 := by
                  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
                  nlinarith only [hc_min, hc_le, hr₀]
          exact h1.trans_lt h2
        have hPart3 : |z' - z₀'| < r₀ / 4 := hDistZ.trans_le (min_le_right _ _)
        have hNormV : ‖φ_eps ε z' - !₂[liftCircle L h z₀', 0, z₀']‖ ≤
            |(1 - δ_ε * ε) * liftCircle L h z' - liftCircle L h z₀'| + |z' - z₀'| := by
          have hEqD : φ_eps ε z' - !₂[liftCircle L h z₀', 0, z₀'] =
              ((1 - δ_ε * ε) * liftCircle L h z' - liftCircle L h z₀') •
                PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
                (z' - z₀') • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
            ext j; fin_cases j <;> simp [φ_eps]
          rw [hEqD]
          refine (norm_add_le _ _).trans_eq ?_
          simp [norm_smul, PiLp.norm_single]
        have hTri : |(1 - δ_ε * ε) * liftCircle L h z' - liftCircle L h z₀'| ≤
            |liftCircle L h z' - liftCircle L h z₀'| + |δ_ε * ε * liftCircle L h z'| := by
          rw [show (1 - δ_ε * ε) * liftCircle L h z' - liftCircle L h z₀' =
              (liftCircle L h z' - liftCircle L h z₀') - δ_ε * ε * liftCircle L h z' by ring]
          exact abs_sub _ _
        linarith only [hNormV, hTri, hPart1, hPart2, hPart3, hr₀]
      exact ⟨hTube, hBall⟩
    have hCompJet : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
        ∃ J_comp : ClosedPatchJets (Ioo (z₀' - η_loc) (z₀' + η_loc)) (ur ∘ φ_eps ε) (k_reg + 1),
          HolderBudget J_comp (1 / 2) (C_alg * Bu) := by
      intro ε hε
      have hScale : 0 < 1 - δ_ε * ε := by nlinarith only [hε.1, hε.2, hδε, hδε_le]
      have hScale1 : 1 - δ_ε * ε ≤ 1 := by nlinarith only [hε.1, hδε]
      obtain ⟨Jφ5, hJφ5⟩ := closedPatchJets_liftCircle_coord_vec hL hh_cd (by omega : 5 ≤ k_reg + 2) hBf
        hF_bd_real hF_hol_real (by linarith only [hη_loc] : z₀' - η_loc < z₀' + η_loc)
        (B_z := L + η_loc)
        (fun z' hz' => abs_le.mpr ⟨by linarith only [hz'.1, hz₀'_mem.1, hη_loc, hL],
          by linarith only [hz'.2, hz₀'_mem.2, hη_loc, hL]⟩)
        hScale.le hScale1
      let Jφ4 := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsOfLe Jφ5
        (by omega : k_reg + 1 ≤ k_reg + 2)
      have hJφ4 : HolderBudget Jφ4 (1 / 2) Kφ :=
        AppA.Lemma05ClosedPatchAlgebra.holderBudget_ofLe_convex (convex_Ioo _ _) Jφ5
          (by norm_num) (by norm_num) hJφ5 (by omega : k_reg + 1 ≤ k_reg + 2)
      obtain ⟨J_ur, hJur_bd⟩ := hur_hd
      exact hAlg (convex_Ioo _ _) (hMapsTo ε hε) Jφ4 J_ur hJφ4 hJur_bd
    have hCd_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
        ContDiffOn ℝ (k_reg + 1 : ℕ) (f_eps_comp ε) (Ioo (z₀' - η_loc) (z₀' + η_loc)) := by
      intro ε hε
      obtain ⟨J_comp, _⟩ := hCompJet ε hε
      have hCd_eq : ContDiffOn ℝ (k_reg + 1 : ℕ) (liftField L u ∘ φ_eps ε) (Ioo (z₀' - η_loc) (z₀' + η_loc)) :=
        J_comp.contDiffOn.congr fun y hy => (hur_eqOn (hMapsTo ε hε hy)).symm
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) comp_idx).contDiff (n := (k_reg + 1 : ℕ))).comp_contDiffOn hCd_eq
    have hBd_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ j ≤ k_reg + 1, ∀ z' ∈ Ioo (z₀' - η_loc) (z₀' + η_loc),
        |iteratedDeriv j (f_eps_comp ε) z'| ≤ M_u4 := by
      intro ε hε j hj z' hz'
      obtain ⟨J_comp, hJcomp_bd⟩ := hCompJet ε hε
      obtain ⟨M_c, H_c, ⟨hMc_nn, hHc_nn, hJet_c, _⟩, hSum_c⟩ := hJcomp_bd
      have hJ_le : ‖J_comp.jet j z'‖ ≤ C_alg * Bu := by
        have h1 := hJet_c j hj z' (subset_closure hz')
        have hMi : M_c j ≤ C_alg * Bu := by
          have hS := Finset.single_le_sum (f := M_c)
            (fun l hl => hMc_nn l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
            (Finset.mem_range.mpr (by omega : j < (k_reg + 1) + 1))
          linarith only [hS, hSum_c, hHc_nn]
        exact h1.trans hMi
      have hEq_f : EqOn (ur ∘ φ_eps ε) (liftField L u ∘ φ_eps ε) (Ioo (z₀' - η_loc) (z₀' + η_loc)) :=
        fun y hy => hur_eqOn (hMapsTo ε hε hy)
      have hIter_eq_f : iteratedDeriv j (ur ∘ φ_eps ε) z' = iteratedDeriv j (liftField L u ∘ φ_eps ε) z' :=
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz') hEq_f).iteratedDeriv_eq j
      have hProj_iter : iteratedDeriv j (f_eps_comp ε) z' =
          (iteratedDeriv j (liftField L u ∘ φ_eps ε) z').ofLp comp_idx := by
        have hCdV : ContDiffAt ℝ j (liftField L u ∘ φ_eps ε) z' :=
          (((J_comp.contDiffOn.congr (fun y hy => (hEq_f hy).symm)).contDiffAt
            (isOpen_Ioo.mem_nhds hz')).of_le (by exact_mod_cast hj))
        exact iteratedDeriv_ofLp_comp (liftField L u ∘ φ_eps ε) comp_idx j z' hCdV
      rw [hProj_iter, ← hIter_eq_f]
      have hCoord_le : |(iteratedDeriv j (ur ∘ φ_eps ε) z').ofLp comp_idx| ≤
          ‖iteratedDeriv j (ur ∘ φ_eps ε) z'‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (iteratedDeriv j (ur ∘ φ_eps ε) z') comp_idx
      have hNorm_eq : ‖iteratedDeriv j (ur ∘ φ_eps ε) z'‖ = ‖J_comp.jet j z'‖ := by
        rw [J_comp.agree j hj hz', iteratedFDerivWithin_of_isOpen (n := j) isOpen_Ioo hz',
          norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hCoord_le.trans (hNorm_eq.le.trans (hJ_le.trans (mul_le_mul_of_nonneg_left hBu_le hCalg0)))
    have hHol_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ z₁ ∈ Ioo (z₀' - η_loc) (z₀' + η_loc),
        ∀ z₂ ∈ Ioo (z₀' - η_loc) (z₀' + η_loc),
        |iteratedDeriv (k_reg + 1) (f_eps_comp ε) z₁ - iteratedDeriv (k_reg + 1) (f_eps_comp ε) z₂| ≤
          M_u4 * dist z₁ z₂ ^ (1 / 2 : ℝ) := by
      intro ε hε z₁ hz₁ z₂ hz₂
      by_cases h12 : z₁ = z₂
      · subst h12; simp
      obtain ⟨J_comp, hJcomp_bd⟩ := hCompJet ε hε
      obtain ⟨M_c, H_c, ⟨hMc_nn, _, _, hHol_c⟩, hSum_c⟩ := hJcomp_bd
      have hInc := hHol_c z₁ (subset_closure hz₁) z₂ (subset_closure hz₂) h12
      have hHc_le : H_c ≤ C_alg * Bu := by
        have hS := Finset.sum_nonneg fun l hl =>
          hMc_nn l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
        linarith only [hS, hSum_c]
      have hEq_f : EqOn (ur ∘ φ_eps ε) (liftField L u ∘ φ_eps ε) (Ioo (z₀' - η_loc) (z₀' + η_loc)) :=
        fun y hy => hur_eqOn (hMapsTo ε hε hy)
      have hIter1 : iteratedDeriv (k_reg + 1) (ur ∘ φ_eps ε) z₁ =
          iteratedDeriv (k_reg + 1) (liftField L u ∘ φ_eps ε) z₁ :=
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz₁) hEq_f).iteratedDeriv_eq (k_reg + 1)
      have hIter2 : iteratedDeriv (k_reg + 1) (ur ∘ φ_eps ε) z₂ =
          iteratedDeriv (k_reg + 1) (liftField L u ∘ φ_eps ε) z₂ :=
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz₂) hEq_f).iteratedDeriv_eq (k_reg + 1)
      have hProj1 : iteratedDeriv (k_reg + 1) (f_eps_comp ε) z₁ =
          (iteratedDeriv (k_reg + 1) (liftField L u ∘ φ_eps ε) z₁).ofLp comp_idx :=
        iteratedDeriv_ofLp_comp (liftField L u ∘ φ_eps ε) comp_idx (k_reg + 1) z₁
          ((J_comp.contDiffOn.congr (fun y hy => (hEq_f hy).symm)).contDiffAt (isOpen_Ioo.mem_nhds hz₁))
      have hProj2 : iteratedDeriv (k_reg + 1) (f_eps_comp ε) z₂ =
          (iteratedDeriv (k_reg + 1) (liftField L u ∘ φ_eps ε) z₂).ofLp comp_idx :=
        iteratedDeriv_ofLp_comp (liftField L u ∘ φ_eps ε) comp_idx (k_reg + 1) z₂
          ((J_comp.contDiffOn.congr (fun y hy => (hEq_f hy).symm)).contDiffAt (isOpen_Ioo.mem_nhds hz₂))
      rw [hProj1, hProj2, ← hIter1, ← hIter2]
      have hCoord : |(iteratedDeriv (k_reg + 1) (ur ∘ φ_eps ε) z₁).ofLp comp_idx -
          (iteratedDeriv (k_reg + 1) (ur ∘ φ_eps ε) z₂).ofLp comp_idx| ≤
          ‖iteratedDeriv (k_reg + 1) (ur ∘ φ_eps ε) z₁ -
            iteratedDeriv (k_reg + 1) (ur ∘ φ_eps ε) z₂‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
          PiLp.norm_apply_le (iteratedDeriv (k_reg + 1) (ur ∘ φ_eps ε) z₁ -
            iteratedDeriv (k_reg + 1) (ur ∘ φ_eps ε) z₂) comp_idx
      have hOp : ‖iteratedDeriv (k_reg + 1) (ur ∘ φ_eps ε) z₁ -
            iteratedDeriv (k_reg + 1) (ur ∘ φ_eps ε) z₂‖ ≤
          ‖J_comp.jet (k_reg + 1) z₁ - J_comp.jet (k_reg + 1) z₂‖ := by
        rw [J_comp.agree (k_reg + 1) le_rfl hz₁, J_comp.agree (k_reg + 1) le_rfl hz₂,
          iteratedFDerivWithin_of_isOpen (n := k_reg + 1) isOpen_Ioo hz₁,
          iteratedFDerivWithin_of_isOpen (n := k_reg + 1) isOpen_Ioo hz₂]
        have hEv := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ (k_reg + 1) (ur ∘ φ_eps ε) z₁ -
            iteratedFDeriv ℝ (k_reg + 1) (ur ∘ φ_eps ε) z₂)
          (fun _ : Fin (k_reg + 1) => (1 : ℝ))
        change ‖iteratedDeriv (k_reg + 1) (ur ∘ φ_eps ε) z₁ -
            iteratedDeriv (k_reg + 1) (ur ∘ φ_eps ε) z₂‖ ≤
          ‖iteratedFDeriv ℝ (k_reg + 1) (ur ∘ φ_eps ε) z₁ -
            iteratedFDeriv ℝ (k_reg + 1) (ur ∘ φ_eps ε) z₂‖
        simpa only [sub_apply, ← iteratedDeriv_eq_iteratedFDeriv,
          norm_one, Finset.prod_const_one, mul_one] using hEv
      have hIncM : ‖J_comp.jet (k_reg + 1) z₁ - J_comp.jet (k_reg + 1) z₂‖ ≤ M_u4 * dist z₁ z₂ ^ (1 / 2 : ℝ) :=
        hInc.trans (mul_le_mul_of_nonneg_right
          (hHc_le.trans (mul_le_mul_of_nonneg_left hBu_le hCalg0)) (Real.rpow_nonneg dist_nonneg _))
      exact hCoord.trans (hOp.trans hIncM)
    have hLim_eps : ∀ z' ∈ Ioo (z₀' - η_loc) (z₀' + η_loc),
        Tendsto (fun ε => f_eps_comp ε z') (nhdsWithin 0 (Ioi 0)) (𝓝 (f_lim_comp z')) := by
      intro z' hz'
      have hLimPt : Tendsto (fun ε => φ_eps ε z') (𝓝 0) (𝓝 !₂[liftCircle L h z', 0, z']) := by
        have h0 : Tendsto (fun ε : ℝ => (1 - δ_ε * ε) * liftCircle L h z') (𝓝 0)
            (𝓝 (liftCircle L h z')) := by
          have h1 : Tendsto (fun ε : ℝ => (1 - δ_ε * ε) * liftCircle L h z') (𝓝 0)
              (𝓝 ((1 - δ_ε * 0) * liftCircle L h z')) :=
            ((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).mul tendsto_const_nhds)
          simpa only [mul_zero, sub_zero, one_mul] using h1
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp ?_
        rw [tendsto_pi_nhds]
        intro j; fin_cases j
        · exact h0
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
      have hPtCl : !₂[liftCircle L h z', 0, z'] ∈ liftedClosedTube h := by
        rw [S05.Prop01ScreenedIdentity.mem_liftedClosedTube_iff_transverse hc0 hp]
        have hT : ‖AppB.ScreenedPressureSlab.transversePart (!₂[liftCircle L h z', 0, z'] : Cartesian)‖ =
            liftCircle L h z' := by
          have hEq : AppB.ScreenedPressureSlab.transversePart (!₂[liftCircle L h z', 0, z'] : Cartesian) =
              (liftCircle L h z') • PiLp.single 2 (0 : Fin 2) (1 : ℝ) := by
            ext j; fin_cases j <;> simp [AppB.ScreenedPressureSlab.transversePart]
          rw [hEq, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
            abs_of_pos (show 0 < liftCircle L h z' from hp _)]
        rw [hT]
        exact le_rfl
      have hContU := hStokes.velocityClosure.continuousOn !₂[liftCircle L h z', 0, z'] hPtCl
      have hTendMem : Tendsto (fun ε => φ_eps ε z') (nhdsWithin 0 (Ioi 0))
          (𝓝[liftedClosedTube h] !₂[liftCircle L h z', 0, z']) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hLimPt.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        exact subset_closure (hMapsTo ε hε hz').1
      exact ((PiLp.continuous_apply 2 _ comp_idx).continuousAt.tendsto.comp (hContU.tendsto.comp hTendMem))
    let η_use : ℝ := η_loc / 2
    have hSubIcc : Icc (z₀' - η_use) (z₀' + η_use) ⊆ Ioo (z₀' - η_loc) (z₀' + η_loc) := fun x hx =>
      ⟨by dsimp only [η_use] at hx; linarith only [hx.1, hη_loc],
       by dsimp only [η_use] at hx; linarith only [hx.2, hη_loc]⟩
    obtain ⟨hLimCd, hLimBd, _⟩ := holder_limit_iteratedDeriv (by linarith only [hη_loc])
      (by dsimp only [η_use]; linarith only [hη_loc] : z₀' - η_use < z₀' + η_use)
      hSubIcc hMu4_nn (by omega : 1 ≤ k_reg + 1) hCd_eps hBd_eps hHol_eps hLim_eps
    have hPerComp : (fun y => f_lim_comp (y - m₀ • L)) =
        (fun y => (liftField L u !₂[liftCircle L h y, 0, y]).ofLp comp_idx) := by
      ext y
      have hHB : liftCircle L h (y - m₀ • L) = liftCircle L h y := by
        simpa only [sub_add_cancel] using ((liftCircle_periodic h).zsmul m₀ (y - m₀ • L)).symm
      have hProj : periodicProjection L !₂[liftCircle L h y, 0, y] =
          periodicProjection L !₂[liftCircle L h (y - m₀ • L), 0, y - m₀ • L] := by
        refine Prod.ext ?_ ?_
        · ext j; fin_cases j
          · exact hHB.symm
          · rfl
        · simp only [periodicProjection, Matrix.cons_val_two]
          rw [QuotientAddGroup.eq]
          exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-m₀, by simp [zsmul_eq_mul, sub_eq_add_neg]⟩
      simp only [f_lim_comp, liftField, Function.comp_apply, hProj]
    have hCdZ : ContDiffAt ℝ (k_reg + 1 : ℕ)
        (fun y => (liftField L u !₂[liftCircle L h y, 0, y]).ofLp comp_idx) z := by
      rw [← hPerComp]
      have hShCd : ContDiffOn ℝ (k_reg + 1 : ℕ) (fun y => f_lim_comp (y - m₀ • L))
          (Ioo (z - η_use) (z + η_use)) :=
        hLimCd.comp (contDiff_id.sub contDiff_const).contDiffOn fun y hy =>
          ⟨by linarith only [hy.1, hz₀_eq], by linarith only [hy.2, hz₀_eq]⟩
      exact hShCd.contDiffAt (isOpen_Ioo.mem_nhds
        ⟨by dsimp only [η_use]; linarith only [hη_loc], by dsimp only [η_use]; linarith only [hη_loc]⟩)
    refine ⟨hCdZ, fun i hi => ?_⟩
    have hIterShift : iteratedDeriv i (fun y => (liftField L u !₂[liftCircle L h y, 0, y]).ofLp comp_idx) z =
        iteratedDeriv i f_lim_comp z₀' := by
      rw [← hPerComp]
      have hEqC : (fun y => f_lim_comp (y - m₀ • L)) = fun y => f_lim_comp (y + -(m₀ • L)) := by
        ext y; simp [sub_eq_add_neg]
      rw [hEqC, congrFun (iteratedDeriv_comp_add_const i f_lim_comp (-(m₀ • L))) z]
      have hSubEq : z + -(m₀ • L) = z₀' := by linarith only [hz₀_eq]
      rw [hSubEq]
    rw [hIterShift]
    exact hLimBd i hi z₀'
      ⟨by dsimp only [η_use]; linarith only [hη_loc], by dsimp only [η_use]; linarith only [hη_loc]⟩
  exact ⟨contDiff_iff_contDiffAt.mpr fun z => (hAtZ z).1, fun i hi z => (hAtZ z).2 i hi⟩

private lemma wall_trace_c4_of_classicalStokes {L c_min R_max B_f B_u B_p : ℝ}
    [Fact (0 < L)]
    (hA05 : AppA.Lemma05Statement.statement)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ R_max) (hBf : 0 ≤ B_f) (hBu : 0 ≤ B_u) (hBp : 0 ≤ B_p) :
    ∃ M_u4 ≥ 0,
      ∀ (h : AddCircle L → ℝ) (_hh_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L h))
        (J_h : ClosedPatchJets Set.univ (liftCircle L h) 5),
        HolderBudget J_h (1 / 2) B_f →
        (∀ z : AddCircle L, c_min ≤ h z ∧ h z ≤ R_max) →
        ∀ {u : Velocity L} {π : Pressure L},
          ClassicalStokes 1 1 h u π →
          (∀ y ∈ liftedClosedTube h, ‖liftField L u y‖ ≤ B_u ∧ |liftField L π y| ≤ B_p) →
          ∀ (comp_idx : Fin 3),
            ContDiff ℝ 4 (fun y => (liftField L u !₂[liftCircle L h y, 0, y]).ofLp comp_idx) ∧
            ∀ (i : ℕ), i ≤ 4 → ∀ z : ℝ,
              |iteratedDeriv i (fun y => (liftField L u !₂[liftCircle L h y, 0, y]).ofLp comp_idx) z| ≤ M_u4 :=
  wall_trace_cm_of_classicalStokes hA05 hc_min hc_le hBf hBu hBp (k_reg := 3) le_rfl

private lemma deriv_iteratedDeriv_comm {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    ∀ (i : ℕ) {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ (↑(⊤ : ℕ∞)) F Ω →
      ∀ {t z : ℝ}, (t, z) ∈ Ω →
        deriv (fun r => iteratedDeriv i (fun y => F (r, y)) z) t =
          iteratedDeriv i (fun y => deriv (fun r => F (r, y)) t) z := by
  intro i
  induction i with
  | zero =>
    intro F _ t z _; rfl
  | succ i ih =>
    intro F hF t z htz
    let Df_y : ℝ × ℝ → ℝ := fun p => (fderiv ℝ F p) (0, 1)
    have hF_diff : ∀ p ∈ Ω, DifferentiableAt ℝ F p := fun p hp =>
      (hF.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hp)
    have hF_fderiv_cd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ F) Ω := by
      have h1 : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fderivWithin ℝ F Ω) Ω :=
        hF.fderivWithin hΩ.uniqueDiffOn (by simp)
      exact h1.congr fun p hp => (fderivWithin_of_isOpen hΩ hp).symm
    have hDf_y_cd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) Df_y Ω :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hF_fderiv_cd
    have hDerivY : ∀ p ∈ Ω, deriv (fun y' => F (p.1, y')) p.2 = Df_y p := by
      intro p hp
      have hLine : HasDerivAt (fun y' : ℝ => ((p.1, y') : ℝ × ℝ)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact ((hF_diff p hp).hasFDerivAt.comp_hasDerivAt p.2 hLine).deriv
    have hDerivT : ∀ p ∈ Ω, deriv (fun r => F (r, p.2)) p.1 = (fderiv ℝ F p) (1, 0) := by
      intro p hp
      have hLine : HasDerivAt (fun r : ℝ => ((r, p.2) : ℝ × ℝ)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hF_diff p hp).hasFDerivAt.comp_hasDerivAt p.1 hLine).deriv
    have hLHS_ev : (fun r => iteratedDeriv (i + 1) (fun y => F (r, y)) z) =ᶠ[𝓝 t]
        fun r => iteratedDeriv i (fun y => Df_y (r, y)) z := by
      have hInR : ∀ᶠ r in 𝓝 t, (r, z) ∈ Ω :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds htz)
      filter_upwards [hInR] with r hr
      have hInY : ∀ᶠ y in 𝓝 z, (r, y) ∈ Ω :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hr)
      have hEqY : (deriv fun y => F (r, y)) =ᶠ[𝓝 z] fun y => Df_y (r, y) := by
        filter_upwards [hInY] with y hy
        exact hDerivY (r, y) hy
      rw [iteratedDeriv_succ']
      exact hEqY.iteratedDeriv_eq i
    have hSymm : ∀ p ∈ Ω,
        deriv (fun r => Df_y (r, p.2)) p.1 =
          deriv (fun y' => deriv (fun r => F (r, y')) p.1) p.2 := by
      intro p hp
      have hF_at : ContDiffAt ℝ 2 F p := (hF.contDiffAt (hΩ.mem_nhds hp)).of_le (by simp)
      have hSymmAt := hF_at.isSymmSndFDerivAt (by simp)
      have hFd_diff : DifferentiableAt ℝ (fderiv ℝ F) p :=
        (hF_fderiv_cd.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hp)
      have hLineT : HasDerivAt (fun r : ℝ => ((r, p.2) : ℝ × ℝ)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hDf_y_T : HasDerivAt (fun r => Df_y (r, p.2))
          ((fderiv ℝ (fderiv ℝ F) p (1, 0)) (0, 1)) p.1 := by
        have h1 : HasFDerivAt Df_y ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hFd_diff.hasFDerivAt)
        exact h1.comp_hasDerivAt p.1 hLineT
      have hInY : ∀ᶠ y' in 𝓝 p.2, (p.1, y') ∈ Ω :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
      have hEqY : (fun y' => deriv (fun r => F (r, y')) p.1) =ᶠ[𝓝 p.2]
          fun y' => (fderiv ℝ F (p.1, y')) (1, 0) := by
        filter_upwards [hInY] with y' hy'
        exact hDerivT (p.1, y') hy'
      have hLineY : HasDerivAt (fun y' : ℝ => ((p.1, y') : ℝ × ℝ)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have hDf_t_Y : HasDerivAt (fun y' => (fderiv ℝ F (p.1, y')) (1, 0))
          ((fderiv ℝ (fderiv ℝ F) p (0, 1)) (1, 0)) p.2 := by
        have h1 : HasFDerivAt (fun q : ℝ × ℝ => (fderiv ℝ F q) (1, 0))
            ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hFd_diff.hasFDerivAt)
        exact h1.comp_hasDerivAt p.2 hLineY
      rw [hDf_y_T.deriv, hEqY.deriv_eq, hDf_t_Y.deriv]
      exact hSymmAt.eq (1, 0) (0, 1)
    have hRHS_ev : (fun y => deriv (fun r => Df_y (r, y)) t) =ᶠ[𝓝 z]
        deriv (fun y' => deriv (fun r => F (r, y')) t) := by
      have hInY : ∀ᶠ y in 𝓝 z, (t, y) ∈ Ω :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds htz)
      filter_upwards [hInY] with y hy
      exact hSymm (t, y) hy
    rw [hLHS_ev.deriv_eq, ih hDf_y_cd htz, hRHS_ev.iteratedDeriv_eq i, ← iteratedDeriv_succ']

private lemma contDiffOn_partialZ {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    ∀ (i : ℕ) {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ (↑(⊤ : ℕ∞)) F Ω →
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => iteratedDeriv i (fun y => F (p.1, y)) p.2) Ω := by
  intro i
  induction i with
  | zero =>
    intro F hF; exact hF
  | succ i ih =>
    intro F hF
    let Df_y : ℝ × ℝ → ℝ := fun p => (fderiv ℝ F p) (0, 1)
    have hF_fderiv_cd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ F) Ω := by
      have h1 : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fderivWithin ℝ F Ω) Ω :=
        hF.fderivWithin hΩ.uniqueDiffOn (by simp)
      exact h1.congr fun p hp => (fderivWithin_of_isOpen hΩ hp).symm
    have hDf_y_cd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) Df_y Ω :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hF_fderiv_cd
    have hIH := ih hDf_y_cd
    refine hIH.congr fun p hp => ?_
    have hInY : ∀ᶠ y in 𝓝 p.2, (p.1, y) ∈ Ω :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
    have hEqY : (deriv fun y => F (p.1, y)) =ᶠ[𝓝 p.2] fun y => Df_y (p.1, y) := by
      filter_upwards [hInY] with y hy
      have hDiff : DifferentiableAt ℝ F (p.1, y) :=
        (hF.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hy)
      have hLine : HasDerivAt (fun y' : ℝ => ((p.1, y') : ℝ × ℝ)) (0, 1) y :=
        (hasDerivAt_const y p.1).prodMk (hasDerivAt_id y)
      exact (hDiff.hasFDerivAt.comp_hasDerivAt y hLine).deriv
    change iteratedDeriv (i + 1) (fun y => F (p.1, y)) p.2 =
      iteratedDeriv i (fun y => Df_y (p.1, y)) p.2
    rw [iteratedDeriv_succ']
    exact hEqY.iteratedDeriv_eq i

private lemma continuousOn_b_h_littleHolder {s : ℝ}
    (setup : BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s} (b : TerminalBundle setup f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 b.T₁) :
    ∃ h_lh : ↥(Ico t₀ b.T₁) → LittleHolder (1 / setup.ε) 3 (1 / 2),
      Continuous h_lh ∧ ∀ t' : ↥(Ico t₀ b.T₁), (h_lh t').val.val = b.h t'.1 := by
  let L : ℝ := 1 / setup.ε
  have hL : 0 < L := Fact.out
  let Ω : Set (ℝ × ℝ) := {tz : ℝ × ℝ | 0 < tz.1 ∧ tz.1 < b.T₁}
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hBH_cd : ∀ t ∈ Ioo 0 b.T₁, ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (b.h t)) := fun t ht =>
    contDiffOn_univ.mp (b.hSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => ht)
  obtain ⟨h_lh, h_lh_val⟩ :
      ∃ h_lh : ↥(Ico t₀ b.T₁) → LittleHolder L 3 (1 / 2), ∀ t' : ↥(Ico t₀ b.T₁), (h_lh t').val.val = b.h t'.1 := by
    refine ⟨fun ⟨t, ht⟩ =>
      let ht_open : t ∈ Ioo 0 b.T₁ := ⟨lt_of_lt_of_le ht₀.1 ht.1, ht.2⟩
      ⟨HolderProfile.ofContDiffSucc hL (by norm_num) (by norm_num) ((hBH_cd t ht_open).of_le (by simp)),
       subset_closure (hBH_cd t ht_open)⟩, fun ⟨t, ht⟩ => ?_⟩
    exact HolderProfile.ofContDiffSucc_val hL (by norm_num) (by norm_num)
      ((hBH_cd t ⟨lt_of_lt_of_le ht₀.1 ht.1, ht.2⟩).of_le (by simp))
  refine ⟨h_lh, ?_, h_lh_val⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨t, ht⟩
  let δ_t : ℝ := min (t / 2) ((b.T₁ - t) / 2)
  have hδt : 0 < δ_t := lt_min (by linarith only [ht₀.1, ht.1]) (by linarith only [ht.2])
  let K_t : Set (ℝ × ℝ) := Icc (t - δ_t) (t + δ_t) ×ˢ Icc 0 L
  have hKt_sub : K_t ⊆ Ω := fun p hp =>
    ⟨by linarith only [hp.1.1, ht₀.1, ht.1, show δ_t ≤ t / 2 from min_le_left _ _],
     by linarith only [hp.1.2, ht.2, show δ_t ≤ (b.T₁ - t) / 2 from min_le_right _ _]⟩
  have hKt_comp : IsCompact K_t := isCompact_Icc.prod isCompact_Icc
  have hDt_loc : ∃ M_t ≥ 0, ∀ j ≤ 4, ∀ τ ∈ Icc (t - δ_t) (t + δ_t), ∀ y : ℝ,
      |deriv (fun r => iteratedDeriv j (liftCircle L (b.h r)) y) τ| ≤ M_t := by
    have hEach : ∀ j : ℕ, ∃ Mj ≥ 0, ∀ τ ∈ Icc (t - δ_t) (t + δ_t), ∀ y : ℝ,
        |deriv (fun r => iteratedDeriv j (liftCircle L (b.h r)) y) τ| ≤ Mj := by
      intro j
      let g_j : ℝ × ℝ → ℝ := fun p => iteratedDeriv j (fun y => liftCircle L (b.h p.1) y) p.2
      have hGj_cd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) g_j Ω := contDiffOn_partialZ hΩ j b.hSmooth
      have hGj_deriv_cont : ContinuousOn (fun p : ℝ × ℝ => (fderiv ℝ g_j p) (1, 0)) K_t := by
        have h1 : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ g_j) Ω := by
          have h0 : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fderivWithin ℝ g_j Ω) Ω :=
            hGj_cd.fderivWithin hΩ.uniqueDiffOn (by simp)
          exact h0.congr fun p hp => (fderivWithin_of_isOpen hΩ hp).symm
        exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
          (h1.continuousOn.mono hKt_sub))
      obtain ⟨Mj, hMj⟩ := hKt_comp.exists_bound_of_continuousOn hGj_deriv_cont
      refine ⟨max Mj 0, le_max_right _ _, fun τ hτ y => ?_⟩
      let y₀ : ℝ := toIcoMod hL 0 y
      have hy₀ : y₀ ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL y)
      have hy_eq : y₀ + toIcoDiv hL 0 y • L = y := toIcoMod_add_toIcoDiv_zsmul hL 0 y
      have hPer_j : ∀ r ∈ Ioo 0 b.T₁, iteratedDeriv j (liftCircle L (b.h r)) y =
          iteratedDeriv j (liftCircle L (b.h r)) y₀ := fun r _ => by
        have hp : Function.Periodic (iteratedDeriv j (liftCircle L (b.h r))) L := fun w => by
          have hEq : (fun x => liftCircle L (b.h r) (x + L)) = liftCircle L (b.h r) :=
            funext (liftCircle_periodic _)
          change iteratedDeriv j (liftCircle L (b.h r)) (w + L) =
            iteratedDeriv j (liftCircle L (b.h r)) w
          rw [← congrFun (iteratedDeriv_comp_add_const j (liftCircle L (b.h r)) L) w, hEq]
        rw [← hy_eq, hp.zsmul]
      have hτ_open : τ ∈ Ioo 0 b.T₁ :=
        ⟨by linarith only [hτ.1, ht₀.1, ht.1, show δ_t ≤ t / 2 from min_le_left _ _],
         by linarith only [hτ.2, ht.2, show δ_t ≤ (b.T₁ - t) / 2 from min_le_right _ _]⟩
      have hEvR : (fun r => iteratedDeriv j (liftCircle L (b.h r)) y) =ᶠ[𝓝 τ]
          fun r => g_j (r, y₀) := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ_open] with r hr
        exact hPer_j r hr
      rw [hEvR.deriv_eq]
      have hLineT : HasDerivAt (fun r : ℝ => ((r, y₀) : ℝ × ℝ)) (1, 0) τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ y₀)
      have hDiffG : DifferentiableAt ℝ g_j (τ, y₀) :=
        (hGj_cd.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds (hKt_sub ⟨hτ, hy₀⟩))
      change |deriv (g_j ∘ fun r => (r, y₀)) τ| ≤ max Mj 0
      rw [(hDiffG.hasFDerivAt.comp_hasDerivAt τ hLineT).deriv]
      have hBd := hMj (τ, y₀) ⟨hτ, hy₀⟩
      rw [Real.norm_eq_abs] at hBd
      exact hBd.trans (le_max_left _ _)
    choose Mj hMj0 hMj_le using hEach
    let M_t : ℝ := (insert (0 : ℝ) ((Finset.range 5).image Mj)).max' (Finset.insert_nonempty _ _)
    refine ⟨M_t, Finset.le_max' _ 0 (Finset.mem_insert_self _ _), fun j hj τ hτ y => ?_⟩
    exact (hMj_le j τ hτ y).trans (Finset.le_max' _ (Mj j)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))))
  obtain ⟨M_t, hMt0, hMt_le⟩ := hDt_loc
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  let r_ε : ℝ := min (δ_t / 2) (ε / (6 * (M_t + 1)))
  have hrε : 0 < r_ε := lt_min (by positivity) (by positivity)
  refine ⟨r_ε, hrε, fun ⟨s, hs⟩ hdist => ?_⟩
  change dist s t < r_ε at hdist
  rw [Real.dist_eq, abs_lt] at hdist
  have hs_sub : s ∈ Icc (t - δ_t) (t + δ_t) :=
    ⟨by linarith only [hdist.1, show r_ε ≤ δ_t / 2 from min_le_left _ _, hδt],
     by linarith only [hdist.2, show r_ε ≤ δ_t / 2 from min_le_left _ _, hδt]⟩
  have ht_sub : t ∈ Icc (t - δ_t) (t + δ_t) := ⟨by linarith only [hδt], by linarith only [hδt]⟩
  have hJet_st : ∀ j ≤ 4, ∀ y : ℝ, |circleJet L j (h_lh ⟨s, hs⟩).val y -
      circleJet L j (h_lh ⟨t, ht⟩).val y| ≤ M_t * |s - t| := by
    intro j hj y
    change |iteratedDeriv j (liftCircle L (h_lh ⟨s, hs⟩).val.val) y -
        iteratedDeriv j (liftCircle L (h_lh ⟨t, ht⟩).val.val) y| ≤ M_t * |s - t|
    rw [h_lh_val ⟨s, hs⟩, h_lh_val ⟨t, ht⟩]
    let ψ : ℝ → ℝ := fun τ => iteratedDeriv j (liftCircle L (b.h τ)) y
    have hMapIcc : Set.MapsTo (fun τ : ℝ => (τ, y)) (Ioo 0 b.T₁) Ω := fun τ hτ => hτ
    have hCd_ψ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) ψ (Ioo 0 b.T₁) :=
      (contDiffOn_partialZ hΩ j b.hSmooth).comp (contDiff_id.prodMk contDiff_const).contDiffOn hMapIcc
    have hMVT := (convex_Icc (t - δ_t) (t + δ_t)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ => ((hCd_ψ.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds
        ⟨by linarith only [hτ.1, ht₀.1, ht.1, show δ_t ≤ t / 2 from min_le_left _ _],
         by linarith only [hτ.2, ht.2, show δ_t ≤ (b.T₁ - t) / 2 from min_le_right _ _]⟩)).hasDerivAt.hasDerivWithinAt)
      (fun τ hτ => by rw [Real.norm_eq_abs]; exact hMt_le j hj τ hτ y)
      ht_sub hs_sub
    simpa only [Real.norm_eq_abs] using hMVT
  have hs_open' : s ∈ Ioo 0 b.T₁ := ⟨lt_of_lt_of_le ht₀.1 hs.1, hs.2⟩
  have ht_open' : t ∈ Ioo 0 b.T₁ := ⟨lt_of_lt_of_le ht₀.1 ht.1, ht.2⟩
  have hCdS4 : ContDiff ℝ 4 (liftCircle L (h_lh ⟨s, hs⟩).val) := by
    rw [h_lh_val ⟨s, hs⟩]
    exact (hBH_cd s hs_open').of_le (by simp)
  have hCdT4 : ContDiff ℝ 4 (liftCircle L (h_lh ⟨t, ht⟩).val) := by
    rw [h_lh_val ⟨t, ht⟩]
    exact (hBH_cd t ht_open').of_le (by simp)
  have hed := holderEDist_le_of_jet_bounds (L := L) (k := 3) (α := 1 / 2)
    (f := (h_lh ⟨s, hs⟩).val) (g := (h_lh ⟨t, ht⟩).val)
    (by norm_num) (by norm_num)
    hCdS4 hCdT4
    (mul_nonneg hMt0 (abs_nonneg _)) hJet_st
  change dist (h_lh ⟨s, hs⟩) (h_lh ⟨t, ht⟩) < ε
  have hDistEq : dist (h_lh ⟨s, hs⟩) (h_lh ⟨t, ht⟩) =
      (holderEDist L 3 (1 / 2) (h_lh ⟨s, hs⟩).val (h_lh ⟨t, ht⟩).val).toReal := rfl
  rw [hDistEq]
  have hLe := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (mul_nonneg hMt0 (abs_nonneg _)))] at hLe
  have hAbs_st : |s - t| < r_ε := abs_lt.mpr hdist
  have hLtEps : ((3 : ℝ) + 3) * (M_t * |s - t|) < ε := by
    calc
      ((3 : ℝ) + 3) * (M_t * |s - t|) ≤ 6 * ((M_t + 1) * |s - t|) := by
        nlinarith only [hMt0, abs_nonneg (s - t)]
      _ < 6 * ((M_t + 1) * (ε / (6 * (M_t + 1)))) := by
        have := hAbs_st.trans_le (min_le_right _ _)
        nlinarith only [this, hMt0]
      _ = ε := by field_simp [(by positivity : 6 * (M_t + 1) ≠ 0)]
  exact lt_of_le_of_lt hLe hLtEps

private lemma closedPatchJetsUniv_of_smooth_deriv_bounds
    {g : ℝ → ℝ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) {m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hBd : ∀ j ≤ m + 1, ∀ z : ℝ, |iteratedDeriv j g z| ≤ M) :
    ∃ J : ClosedPatchJets Set.univ g m, HolderBudget J (1 / 2) (((m : ℝ) + 1) * M + 2 * M) := by
  let J : ClosedPatchJets Set.univ g m :=
    { isOpen := isOpen_univ
      contDiffOn := (hg.of_le (by exact_mod_cast le_top)).contDiffOn
      jet := fun j => iteratedFDeriv ℝ j g
      agree := fun j _ x _ => congrFun iteratedFDerivWithin_univ.symm x
      continuous := fun j _ => (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn }
  have hJetLe : ∀ j ≤ m, ∀ z : ℝ, ‖J.jet j z‖ ≤ M := fun j hj z => by
    change ‖iteratedFDeriv ℝ j g z‖ ≤ M
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hBd j (by omega) z
  have hInc : ∀ z ∈ closure (Set.univ : Set ℝ), ∀ w ∈ closure (Set.univ : Set ℝ), z ≠ w →
      ‖J.jet m z - J.jet m w‖ ≤ (2 * M) * dist z w ^ (1 / 2 : ℝ) := fun z _ w _ _ => by
    change ‖iteratedFDeriv ℝ m g z - iteratedFDeriv ℝ m g w‖ ≤ (2 * M) * dist z w ^ (1 / 2 : ℝ)
    have hNorm : ‖iteratedFDeriv ℝ m g z - iteratedFDeriv ℝ m g w‖ ≤
        |iteratedDeriv m g z - iteratedDeriv m g w| := by
      refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun v => ?_
      change ‖iteratedFDeriv ℝ m g z v - iteratedFDeriv ℝ m g w v‖ ≤
        |iteratedDeriv m g z - iteratedDeriv m g w| * ∏ i : Fin m, ‖v i‖
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
        iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, smul_eq_mul,
        ← mul_sub, Real.norm_eq_abs, abs_mul, mul_comm, Finset.abs_prod]
      simp only [Real.norm_eq_abs, le_rfl]
    have hDiffAbs : |iteratedDeriv m g z - iteratedDeriv m g w| ≤ (2 * M) * dist z w ^ (1 / 2 : ℝ) := by
      rcases le_or_gt (1 : ℝ) (dist z w) with hBig | hSmall
      · have hRpow : (1 : ℝ) ≤ dist z w ^ (1 / 2 : ℝ) := Real.one_le_rpow hBig (by norm_num)
        have hTri : |iteratedDeriv m g z - iteratedDeriv m g w| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith only [hBd m (by omega) z, hBd m (by omega) w])
        nlinarith only [hTri, hRpow, hM]
      · have hLip : LipschitzWith (Real.toNNReal M) (iteratedDeriv m g) := by
          have hg_cd : ContDiff ℝ (m + 1 : ℕ) g := hg.of_le (by exact_mod_cast le_top)
          refine lipschitzWith_of_nnnorm_deriv_le
            (ContDiff.differentiable_iteratedDeriv m hg_cd (by exact_mod_cast Nat.lt_succ_self m)) fun y => ?_
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal M hM,
            ← iteratedDeriv_succ]
          exact hBd (m + 1) (by omega) y
        have hD := hLip.dist_le_mul z w
        rw [Real.dist_eq, Real.coe_toNNReal M hM] at hD
        have hSqrtLe : Real.sqrt (dist z w) ≤ 1 := Real.sqrt_le_one.mpr hSmall.le
        have hDistLe : dist z w ≤ dist z w ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          calc
            dist z w = Real.sqrt (dist z w) * Real.sqrt (dist z w) :=
              (Real.mul_self_sqrt dist_nonneg).symm
            _ ≤ 1 * Real.sqrt (dist z w) :=
              mul_le_mul_of_nonneg_right hSqrtLe (Real.sqrt_nonneg _)
            _ = Real.sqrt (dist z w) := one_mul _
        have hRpow_nn : 0 ≤ dist z w ^ (1 / 2 : ℝ) := Real.rpow_nonneg dist_nonneg _
        nlinarith only [hD, hDistLe, hM, hRpow_nn]
    exact hNorm.trans hDiffAbs
  refine ⟨J, fun _ => M, 2 * M, ⟨fun _ _ => hM, by positivity, fun j hj z _ => hJetLe j hj z, hInc⟩, ?_⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, le_rfl]

private lemma exterior_local_w_succ_bound {s : ℝ}
    (setup : BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s} (b : TerminalBundle setup f)
    (hA05 : AppA.Lemma05Statement.statement)
    (hS07_2 : S07.Lemma02Statement.statement)
    (hS07_3 : S07.Lemma03Statement.statement)
    {G : LittleHolder (1 / setup.ε) 3 (1 / 2) → LittleHolder (1 / setup.ε) 2 (1 / 2)}
    (hG_rep : S07.Lemma03Statement.RepresentsStokesGraphVelocity 1 1 (1 / 2) G)
    (hG_ana : ∀ v : LittleHolder (1 / setup.ε) 3 (1 / 2), (∀ z : AddCircle (1 / setup.ε), 0 < v z) →
      AnalyticAt ℝ G v)
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_per : Function.Periodic χ (1 / setup.ε))
    {δ a_in b_in c_min R_max B_u B_p t₀ : ℝ}
    (hδ : 0 < δ) (ht₀ : t₀ ∈ Ioo 0 b.T₁)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ R_max) (hBu0 : 0 ≤ B_u) (hBp0 : 0 ≤ B_p)
    {k : ℕ} (hk3 : 3 ≤ k)
    {h_lh : ↥(Ico t₀ b.T₁) → LittleHolder (1 / setup.ε) 3 (1 / 2)}
    (hH_lh_cont : Continuous h_lh)
    (h_lh_val : ∀ t' : ↥(Ico t₀ b.T₁), (h_lh t').val.val = b.h t'.1)
    {f_cut : ℝ → LittleHolder (1 / setup.ε) 3 (1 / 2)}
    {u_f : ℝ → Velocity (1 / setup.ε)} {π_f : ℝ → Pressure (1 / setup.ε)}
    {w_r w_z : ℝ → ℝ → ℝ}
    (hSpec_loc : ∀ t ∈ Ico t₀ b.T₁,
      ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle (1 / setup.ε) (f_cut t).val) ∧
      (∀ z : AddCircle (1 / setup.ε), c_min ≤ f_cut t z ∧ f_cut t z ≤ R_max) ∧
      (∀ z : ℝ, liftCircle (1 / setup.ε) (f_cut t).val z = liftCircle (1 / setup.ε) (b.h t) z * χ z + c_min * (1 - χ z)) ∧
      (∀ z ∈ Icc (a_in - δ) (b_in + δ), liftCircle (1 / setup.ε) (f_cut t).val z = liftCircle (1 / setup.ε) (b.h t) z) ∧
      ClassicalStokes 1 1 (f_cut t).val.val (u_f t) (π_f t) ∧
      (∀ y ∈ liftedClosedTube (f_cut t).val.val,
        ‖liftField (1 / setup.ε) (u_f t) y‖ ≤ B_u ∧ |liftField (1 / setup.ε) (π_f t) y| ≤ B_p) ∧
      (∀ z : ℝ,
        w_r t z = (liftField (1 / setup.ε) (b.u t) !₂[liftCircle (1 / setup.ε) (b.h t) z, 0, z] -
          liftField (1 / setup.ε) (u_f t) !₂[liftCircle (1 / setup.ε) (b.h t) z, 0, z]).ofLp 0 ∧
        w_z t z = (liftField (1 / setup.ε) (b.u t) !₂[liftCircle (1 / setup.ε) (b.h t) z, 0, z] -
          liftField (1 / setup.ε) (u_f t) !₂[liftCircle (1 / setup.ε) (b.h t) z, 0, z]).ofLp 2)) :
    ∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ → t₂ < b.T₁ →
      ∃ M_loc ≥ 0, ∀ s ∈ Icc t₁ t₂,
        ContDiffOn ℝ (k + 1 : ℕ) (w_r s) (Ioo a_in b_in) ∧
        ContDiffOn ℝ (k + 1 : ℕ) (w_z s) (Ioo a_in b_in) ∧
        ∀ z ∈ Icc a_in b_in,
          |iteratedDeriv (k + 1) (w_r s) z| ≤ M_loc ∧
          |iteratedDeriv (k + 1) (w_z s) z| ≤ M_loc := by
  let L : ℝ := 1 / setup.ε
  have hL : 0 < L := Fact.out
  have hχ_per_deriv : ∀ m : ℕ, Function.Periodic (iteratedDeriv m χ) L := fun m z => by
    have hEq : (fun w => χ (w + L)) = χ := funext hχ_per
    change iteratedDeriv m χ (z + L) = iteratedDeriv m χ z
    rw [← congrFun (iteratedDeriv_comp_add_const m χ L) z, hEq]
  intro t₁ t₂ ht₁ ht₁₂ ht₂
  let I_t : Set ℝ := Icc t₁ t₂
  have hIt_sub : I_t ⊆ Ico t₀ b.T₁ := fun s hs => ⟨ht₁.trans hs.1, hs.2.trans_lt ht₂⟩
  have hIt_open : ∀ s ∈ I_t, s ∈ Ioo 0 b.T₁ := fun s hs =>
    ⟨ht₀.1.trans_le (hIt_sub hs).1, (hIt_sub hs).2⟩
  let Ω : Set (ℝ × ℝ) := {tz : ℝ × ℝ | 0 < tz.1 ∧ tz.1 < b.T₁}
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  let K_tz : Set (ℝ × ℝ) := I_t ×ˢ Icc 0 L
  have hKtz_comp : IsCompact K_tz := isCompact_Icc.prod isCompact_Icc
  have hKtz_ne : K_tz.Nonempty := ⟨(t₁, 0), ⟨le_rfl, ht₁₂⟩, left_mem_Icc.mpr hL.le⟩
  have hKtz_sub : K_tz ⊆ Ω := fun p hp => hIt_open p.1 hp.1
  have hG0_cont : ContinuousOn (fun p : ℝ × ℝ => liftCircle L (b.h p.1) p.2) K_tz :=
    b.hSmooth.continuousOn.mono hKtz_sub
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hKtz_comp.exists_isMinOn hKtz_ne hG0_cont
  obtain ⟨R_b_raw, hRb_raw⟩ := hKtz_comp.exists_bound_of_continuousOn hG0_cont
  let c_b_loc : ℝ := liftCircle L (b.h p₀.1) p₀.2
  have hcb_pos : 0 < c_b_loc := by
    have hp₀_life : p₀.1 ∈ S08.BootstrapContinuation.lifespan (b.T₁ : WithTop ℝ) :=
      ⟨(hIt_open p₀.1 hp₀_mem.1).1.le, WithTop.coe_lt_coe.mpr (hIt_open p₀.1 hp₀_mem.1).2⟩
    exact b.hS08Evo.positive p₀.1 hp₀_life (p₀.2 : AddCircle L)
  let R_b_loc : ℝ := max R_b_raw c_b_loc
  have hcb_le_Rb : c_b_loc ≤ R_b_loc := le_max_right _ _
  have hBand_b : ∀ s ∈ I_t, ∀ z : AddCircle L, c_b_loc ≤ b.h s z ∧ b.h s z ≤ R_b_loc := by
    intro s hs z
    obtain ⟨y, rfl⟩ := Quotient.exists_rep z
    let y₀ : ℝ := toIcoMod hL 0 y
    have hy₀ : y₀ ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL y)
    have hy_eq : y₀ + toIcoDiv hL 0 y • L = y := toIcoMod_add_toIcoDiv_zsmul hL 0 y
    have hEqH : b.h s (y : AddCircle L) = liftCircle L (b.h s) y₀ := by
      change liftCircle L (b.h s) y = liftCircle L (b.h s) y₀
      rw [← hy_eq, (liftCircle_periodic (b.h s)).zsmul]
    rw [hEqH]
    have hMin : (fun p : ℝ × ℝ => liftCircle L (b.h p.1) p.2) p₀ ≤
        (fun p : ℝ × ℝ => liftCircle L (b.h p.1) p.2) (s, y₀) := hp₀_min ⟨hs, hy₀⟩
    have hMax : liftCircle L (b.h s) y₀ ≤ R_b_loc := by
      have h1 := hRb_raw (s, y₀) ⟨hs, hy₀⟩
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
    exact ⟨hMin, hMax⟩
  have hBH_cd : ∀ s ∈ I_t, ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (b.h s)) := fun s hs =>
    contDiffOn_univ.mp (b.hSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ _ => hIt_open s hs)
  have hBH_bd : ∃ M_bh ≥ 0, ∀ s ∈ I_t, ∀ j ≤ k + 3, ∀ y : ℝ,
      |iteratedDeriv j (liftCircle L (b.h s)) y| ≤ M_bh := by
    have hEach : ∀ j : ℕ, ∃ Mj ≥ 0, ∀ s ∈ I_t, ∀ y : ℝ,
        |iteratedDeriv j (liftCircle L (b.h s)) y| ≤ Mj := fun j => by
      let g_j : ℝ × ℝ → ℝ := fun p => iteratedDeriv j (fun y => liftCircle L (b.h p.1) y) p.2
      have hGj_cont : ContinuousOn g_j K_tz :=
        (contDiffOn_partialZ hΩ j b.hSmooth).continuousOn.mono hKtz_sub
      obtain ⟨Mj, hMj⟩ := hKtz_comp.exists_bound_of_continuousOn hGj_cont
      refine ⟨max Mj 0, le_max_right _ _, fun s hs y => ?_⟩
      let y₀ : ℝ := toIcoMod hL 0 y
      have hy₀ : y₀ ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL y)
      have hy_eq : y₀ + toIcoDiv hL 0 y • L = y := toIcoMod_add_toIcoDiv_zsmul hL 0 y
      have hp : Function.Periodic (iteratedDeriv j (liftCircle L (b.h s))) L := fun w => by
        have hEq : (fun x => liftCircle L (b.h s) (x + L)) = liftCircle L (b.h s) :=
          funext (liftCircle_periodic _)
        change iteratedDeriv j (liftCircle L (b.h s)) (w + L) =
          iteratedDeriv j (liftCircle L (b.h s)) w
        rw [← congrFun (iteratedDeriv_comp_add_const j (liftCircle L (b.h s)) L) w, hEq]
      rw [← hy_eq, hp.zsmul]
      have h1 := hMj (s, y₀) ⟨hs, hy₀⟩
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    choose Mj hMj0 hMj_le using hEach
    let M_bh : ℝ := (insert (0 : ℝ) ((Finset.range (k + 4)).image Mj)).max'
      (Finset.insert_nonempty _ _)
    refine ⟨M_bh, Finset.le_max' _ 0 (Finset.mem_insert_self _ _), fun s hs j hj y => ?_⟩
    exact (hMj_le j s hs y).trans (Finset.le_max' _ (Mj j)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))))
  obtain ⟨M_bh, hMbh_nn, hBH_bd_le⟩ := hBH_bd
  let B_bh_loc : ℝ := (((k + 2 : ℕ) : ℝ) + 1) * M_bh + 2 * M_bh
  have hBbh_nn : 0 ≤ B_bh_loc := by positivity
  have hJ_bh_all : ∀ s ∈ I_t,
      ∃ J_bh : ClosedPatchJets Set.univ (liftCircle L (b.h s)) (k + 2),
        HolderBudget J_bh (1 / 2) B_bh_loc := fun s hs =>
    closedPatchJetsUniv_of_smooth_deriv_bounds (hBH_cd s hs) hMbh_nn (hBH_bd_le s hs)
  have hχ_bd_k : ∃ B_χk ≥ 0, ∀ m ≤ k + 3, ∀ y : ℝ, |iteratedDeriv m χ y| ≤ B_χk := by
    have hEach : ∀ m : ℕ, ∃ Bm ≥ 0, ∀ y : ℝ, |iteratedDeriv m χ y| ≤ Bm := fun m => by
      have hCont : Continuous (iteratedDeriv m χ) := hχ_cd.continuous_iteratedDeriv m (by simp)
      obtain ⟨Bm, hBm⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hCont.continuousOn (s := Icc 0 L))
      refine ⟨max Bm 0, le_max_right _ _, fun y => ?_⟩
      let r : ℝ := toIcoMod hL 0 y
      have hr : r ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL y)
      have hy_eq : r + toIcoDiv hL 0 y • L = y := toIcoMod_add_toIcoDiv_zsmul hL 0 y
      rw [← hy_eq, (hχ_per_deriv m).zsmul (toIcoDiv hL 0 y) r]
      have h1 := hBm r hr
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    choose Bm hBm0 hBm_le using hEach
    let B_χk : ℝ := (insert (0 : ℝ) ((Finset.range (k + 4)).image Bm)).max'
      (Finset.insert_nonempty _ _)
    refine ⟨B_χk, Finset.le_max' _ 0 (Finset.mem_insert_self _ _), fun m hm y => ?_⟩
    exact (hBm_le m y).trans (Finset.le_max' _ (Bm m)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))))
  obtain ⟨B_χk, hBχk_nn, hBχk_le⟩ := hχ_bd_k
  obtain ⟨J_χ, hJχ⟩ := closedPatchJetsUniv_of_smooth_deriv_bounds hχ_cd hBχk_nn hBχk_le
  let B_χ_bud : ℝ := (((k + 2 : ℕ) : ℝ) + 1) * B_χk + 2 * B_χk
  have hBχbud_nn : 0 ≤ B_χ_bud := by positivity
  obtain ⟨C_bil, hCbil0, hBil⟩ :=
    AppA.Lemma05ClosedPatchAlgebra.exists_closedPatchJets_bilinear (E := ℝ) (k + 2)
  let mulBilin : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hMulNorm : ∀ u v : ℝ, ‖mulBilin u v‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v => by
    simp [mulBilin, Real.norm_eq_abs]
  let B_f_loc : ℝ := C_bil * 1 * B_bh_loc * B_χ_bud + C_bil * 1 * (max c_min 1) * (1 + B_χ_bud)
  have hBf_loc_nn : 0 ≤ B_f_loc :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBbh_nn) hBχbud_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) (by positivity)) (by positivity))
  have hJ_f_all : ∀ s ∈ I_t,
      ∃ J_f : ClosedPatchJets Set.univ (liftCircle L (f_cut s).val) (k + 2),
        HolderBudget J_f (1 / 2) B_f_loc := fun s hs => by
    obtain ⟨J_bh, hJbh⟩ := hJ_bh_all s hs
    obtain ⟨J_p1, hJp1⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ J_bh J_χ
      (by norm_num) (by norm_num) hJbh hJχ
    let J_cmin := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsConst
      (isOpen_univ : IsOpen (Set.univ : Set ℝ)) c_min (k + 2)
    have hJcmin : HolderBudget J_cmin (1 / 2) (max c_min 1) :=
      AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
        (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsConst
          (isOpen_univ : IsOpen (Set.univ : Set ℝ)) c_min (k + 2))
        (by rw [Real.norm_eq_abs, abs_of_pos hc_min]; exact le_max_left _ _)
    let J_one := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsConst
      (isOpen_univ : IsOpen (Set.univ : Set ℝ)) (1 : ℝ) (k + 2)
    have hJone : HolderBudget J_one (1 / 2) 1 :=
      AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
        (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsConst
          (isOpen_univ : IsOpen (Set.univ : Set ℝ)) (1 : ℝ) (k + 2))
        (by simp)
    let J_negχ := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsCompCLM
      (-ContinuousLinearMap.id ℝ ℝ) J_χ
    have hJnegχ : HolderBudget J_negχ (1 / 2) B_χ_bud := by
      refine AppA.Lemma05ClosedPatchAlgebra.holderBudget_mono
        (AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsCompCLM _ hJχ) ?_
      have hId : ‖(-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp
      exact mul_le_of_le_one_left hBχbud_nn hId
    let J_1subχ := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd J_one J_negχ
    have hJ1subχ : HolderBudget J_1subχ (1 / 2) (1 + B_χ_bud) :=
      AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsAdd hJone hJnegχ
    obtain ⟨J_p2, hJp2⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ J_cmin J_1subχ
      (by norm_num) (by norm_num) hJcmin hJ1subχ
    let J_sum := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsAdd J_p1 J_p2
    have hJsum : HolderBudget J_sum (1 / 2) B_f_loc :=
      AppA.Lemma05ClosedPatchAlgebra.holderBudget_closedPatchJetsAdd hJp1 hJp2
    have hEqF : (fun y => mulBilin (liftCircle L (b.h s) y) (χ y) +
          mulBilin c_min (1 + (-ContinuousLinearMap.id ℝ ℝ) (χ y))) =
        liftCircle L (f_cut s).val := funext fun y => by
      have h1 := (hSpec_loc s (hIt_sub hs)).2.2.1 y
      change (liftCircle L (b.h s) y * χ y + c_min * (1 + -χ y)) = liftCircle L (f_cut s).val y
      linarith only [h1]
    exact closedPatchJets_congr hEqF J_sum hJsum
  let bProfMap : ↥I_t → LittleHolder L 3 (1 / 2) := fun t => h_lh ⟨t.1, hIt_sub t.2⟩
  have hbProfCont : Continuous bProfMap :=
    hH_lh_cont.comp (Continuous.subtype_mk continuous_subtype_val fun t => hIt_sub t.2)
  have : CompactSpace ↥I_t := isCompact_iff_compactSpace.mp isCompact_Icc
  let K_b_loc : Set (LittleHolder L 3 (1 / 2)) := Set.range bProfMap
  have hKb_comp : IsCompact K_b_loc := isCompact_range hbProfCont
  have hKb_band : ∀ v ∈ K_b_loc, ∀ z : AddCircle L, c_b_loc ≤ v z := by
    rintro v ⟨⟨s, hs⟩, rfl⟩ z
    change c_b_loc ≤ (h_lh ⟨s, hIt_sub hs⟩) z
    rw [h_lh_val ⟨s, hIt_sub hs⟩]
    exact (hBand_b s hs z).1
  obtain ⟨_, _, B_u_loc, B_p_loc, hBuLoc0, hBpLoc0, hStokesLoc⟩ :=
    compact_profile_package hS07_2 hS07_3 hG_rep hG_ana hKb_comp hcb_pos hKb_band
  have hContProj : Continuous (periodicProjection L) := by
    refine Continuous.prodMk ?_
      (QuotientAddGroup.continuous_mk.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
  have hBd_b : ∀ s ∈ I_t, ∀ y ∈ liftedClosedTube (b.h s),
      ‖liftField L (b.u s) y‖ ≤ B_u_loc ∧ |liftField L (b.π s) y| ≤ B_p_loc := by
    intro s hs y hy
    have hMem : h_lh ⟨s, hIt_sub hs⟩ ∈ K_b_loc := ⟨⟨s, hs⟩, rfl⟩
    obtain ⟨u_s, p_s, hStk_s, hBd_s⟩ := hStokesLoc _ hMem
    have hs_life : s ∈ S08.BootstrapContinuation.lifespan (b.T₁ : WithTop ℝ) :=
      ⟨(hIt_open s hs).1.le, WithTop.coe_lt_coe.mpr (hIt_open s hs).2⟩
    have hp_s : ∀ z : AddCircle L, 0 < b.h s z := b.hS08Evo.positive s hs_life
    rw [h_lh_val ⟨s, hIt_sub hs⟩] at hStk_s hBd_s
    have hSame := S07.Lemma02ClassicalWeak.sameStokesFields_of_classicalStokes_eq
      ((hBH_cd s hs).of_le (by norm_num)) hp_s (by norm_num) (b.hS08Evo.stokes s hs_life) hStk_s
    have hProjMem : periodicProjection L y ∈ closure (tube (b.h s)) := hy
    have hEqU : b.u s (periodicProjection L y) = u_s (periodicProjection L y) := hSame.1 hProjMem
    have hEqP : b.π s (periodicProjection L y) = p_s (periodicProjection L y) := hSame.2 hProjMem
    simpa only [liftField, Function.comp_apply, hEqU, hEqP] using hBd_s.1 y hy
  obtain ⟨M_bw, hMbw_nn, hWall_bw⟩ :=
    wall_trace_cm_of_classicalStokes (L := L) hA05 hcb_pos hcb_le_Rb hBbh_nn hBuLoc0 hBpLoc0
      (k_reg := k) hk3
  obtain ⟨M_fw, hMfw_nn, hWall_fw⟩ :=
    wall_trace_cm_of_classicalStokes (L := L) hA05 hc_min hc_le hBf_loc_nn hBu0 hBp0
      (k_reg := k) hk3
  refine ⟨M_bw + M_fw, add_nonneg hMbw_nn hMfw_nn, fun s hs => ?_⟩
  have hs_co := hIt_sub hs
  have hs_life : s ∈ S08.BootstrapContinuation.lifespan (b.T₁ : WithTop ℝ) :=
    ⟨(hIt_open s hs).1.le, WithTop.coe_lt_coe.mpr (hIt_open s hs).2⟩
  obtain ⟨J_bh, hJbh⟩ := hJ_bh_all s hs
  obtain ⟨J_f, hJf⟩ := hJ_f_all s hs
  have hSpec_s := hSpec_loc s hs_co
  have hW_bw0 := hWall_bw (b.h s) (hBH_cd s hs) J_bh hJbh (hBand_b s hs)
    (b.hS08Evo.stokes s hs_life) (hBd_b s hs) 0
  have hW_bw2 := hWall_bw (b.h s) (hBH_cd s hs) J_bh hJbh (hBand_b s hs)
    (b.hS08Evo.stokes s hs_life) (hBd_b s hs) 2
  have hW_fw0 := hWall_fw (f_cut s).val.val hSpec_s.1 J_f hJf hSpec_s.2.1
    hSpec_s.2.2.2.2.1 hSpec_s.2.2.2.2.2.1 0
  have hW_fw2 := hWall_fw (f_cut s).val.val hSpec_s.1 J_f hJf hSpec_s.2.1
    hSpec_s.2.2.2.2.1 hSpec_s.2.2.2.2.2.1 2
  let trace_b0 : ℝ → ℝ := fun y => (liftField L (b.u s) !₂[liftCircle L (b.h s) y, 0, y]).ofLp 0
  let trace_b2 : ℝ → ℝ := fun y => (liftField L (b.u s) !₂[liftCircle L (b.h s) y, 0, y]).ofLp 2
  let trace_f0 : ℝ → ℝ := fun y => (liftField L (u_f s) !₂[liftCircle L (f_cut s).val y, 0, y]).ofLp 0
  let trace_f2 : ℝ → ℝ := fun y => (liftField L (u_f s) !₂[liftCircle L (f_cut s).val y, 0, y]).ofLp 2
  have hSubOpen : Icc a_in b_in ⊆ Ioo (a_in - δ) (b_in + δ) := fun y hy =>
    ⟨by linarith only [hy.1, hδ], by linarith only [hy.2, hδ]⟩
  have hInOpen : Ioo a_in b_in ⊆ Ioo (a_in - δ) (b_in + δ) := fun y hy =>
    ⟨by linarith only [hy.1, hδ], by linarith only [hy.2, hδ]⟩
  have hEqWr : EqOn (w_r s) (fun y => trace_b0 y - trace_f0 y) (Ioo (a_in - δ) (b_in + δ)) := by
    intro y hy
    have hAg : liftCircle L (f_cut s).val y = liftCircle L (b.h s) y :=
      hSpec_s.2.2.2.1 y ⟨hy.1.le, hy.2.le⟩
    rw [(hSpec_s.2.2.2.2.2.2 y).1]
    change (liftField L (b.u s) !₂[liftCircle L (b.h s) y, 0, y] -
        liftField L (u_f s) !₂[liftCircle L (b.h s) y, 0, y]).ofLp 0 =
      trace_b0 y - trace_f0 y
    dsimp only [trace_b0, trace_f0]
    rw [PiLp.sub_apply, hAg]
  have hEqWz : EqOn (w_z s) (fun y => trace_b2 y - trace_f2 y) (Ioo (a_in - δ) (b_in + δ)) := by
    intro y hy
    have hAg : liftCircle L (f_cut s).val y = liftCircle L (b.h s) y :=
      hSpec_s.2.2.2.1 y ⟨hy.1.le, hy.2.le⟩
    rw [(hSpec_s.2.2.2.2.2.2 y).2]
    change (liftField L (b.u s) !₂[liftCircle L (b.h s) y, 0, y] -
        liftField L (u_f s) !₂[liftCircle L (b.h s) y, 0, y]).ofLp 2 =
      trace_b2 y - trace_f2 y
    dsimp only [trace_b2, trace_f2]
    rw [PiLp.sub_apply, hAg]
  have hCdWr : ContDiffOn ℝ (k + 1 : ℕ) (w_r s) (Ioo a_in b_in) :=
    ((hW_bw0.1.sub hW_fw0.1).contDiffOn.congr (fun y hy => hEqWr hy)).mono hInOpen
  have hCdWz : ContDiffOn ℝ (k + 1 : ℕ) (w_z s) (Ioo a_in b_in) :=
    ((hW_bw2.1.sub hW_fw2.1).contDiffOn.congr (fun y hy => hEqWz hy)).mono hInOpen
  refine ⟨hCdWr, hCdWz, fun z hz => ⟨?_, ?_⟩⟩
  · have hEv := (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (hSubOpen hz)) hEqWr).iteratedDeriv_eq (k + 1)
    have hSub1 : iteratedDeriv (k + 1) (fun y => trace_b0 y - trace_f0 y) z =
        iteratedDeriv (k + 1) trace_b0 z - iteratedDeriv (k + 1) trace_f0 z :=
      iteratedDeriv_sub hW_bw0.1.contDiffAt hW_fw0.1.contDiffAt
    rw [hEv, hSub1]
    exact (abs_sub _ _).trans (add_le_add (hW_bw0.2 (k + 1) le_rfl z) (hW_fw0.2 (k + 1) le_rfl z))
  · have hEv := (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (hSubOpen hz)) hEqWz).iteratedDeriv_eq (k + 1)
    have hSub2 : iteratedDeriv (k + 1) (fun y => trace_b2 y - trace_f2 y) z =
        iteratedDeriv (k + 1) trace_b2 z - iteratedDeriv (k + 1) trace_f2 z :=
      iteratedDeriv_sub hW_bw2.1.contDiffAt hW_fw2.1.contDiffAt
    rw [hEv, hSub2]
    exact (abs_sub _ _).trans (add_le_add (hW_bw2.2 (k + 1) le_rfl z) (hW_fw2.2 (k + 1) le_rfl z))

private lemma exterior_local_G_contDiff {L c_min R_max B_f B_u B_p : ℝ}
    [Fact (0 < L)]
    (hA05 : AppA.Lemma05Statement.statement)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ R_max) (hBf : 0 ≤ B_f) (hBu : 0 ≤ B_u) (hBp : 0 ≤ B_p)
    {k : ℕ} (hk5 : 5 ≤ k)
    {v : LittleHolder L 3 (1 / 2)} {u : Velocity L} {π : Pressure L} {G_v : LittleHolder L 2 (1 / 2)}
    (hv_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L v.val))
    (hJ : ∃ J_f : ClosedPatchJets Set.univ (liftCircle L v.val) k, HolderBudget J_f (1 / 2) B_f)
    (hBand : ∀ z : AddCircle L, c_min ≤ v z ∧ v z ≤ R_max)
    (hStokes : ClassicalStokes 1 1 v.val.val u π)
    (hBd : ∀ y ∈ liftedClosedTube v.val.val, ‖liftField L u y‖ ≤ B_u ∧ |liftField L π y| ≤ B_p)
    (hKin : ∀ z : ℝ, liftCircle L G_v.val z = kinematicVelocity v.val.val u z) :
    ContDiff ℝ (k - 1 : ℕ) (liftCircle L G_v.val) := by
  obtain ⟨_M_gw, _hMgw_nn, hWall_gw⟩ :=
    wall_trace_cm_of_classicalStokes (L := L) hA05 hc_min hc_le hBf hBu hBp
      (k_reg := k - 2) (by omega)
  rw [show (k - 2) + 2 = k by omega, show (k - 2) + 1 = k - 1 by omega] at hWall_gw
  obtain ⟨J_f, hJf⟩ := hJ
  have hW0 := hWall_gw v.val.val hv_cd J_f hJf hBand hStokes hBd 0
  have hW2 := hWall_gw v.val.val hv_cd J_f hJf hBand hStokes hBd 2
  have hEqG : liftCircle L G_v.val = fun z =>
      (liftField L u !₂[liftCircle L v.val z, 0, z]).ofLp 0 -
        deriv (liftCircle L v.val) z *
          (liftField L u !₂[liftCircle L v.val z, 0, z]).ofLp 2 := by
    ext z
    rw [hKin z]
    have hPos : 0 < liftCircle L v.val z := lt_of_lt_of_le hc_min (hBand (z : AddCircle L)).1
    have hNorm : ‖(!₂[liftCircle L v.val z, (0 : ℝ)] : Transverse)‖ = liftCircle L v.val z := by
      have hEq : !₂[liftCircle L v.val z, (0 : ℝ)] =
          liftCircle L v.val z • PiLp.single 2 (0 : Fin 2) (1 : ℝ) := by
        ext j; fin_cases j <;> simp
      rw [hEq, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hPos]
    have hPtZ : periodicProjection L !₂[liftCircle L v.val z, 0, z] =
        (!₂[liftCircle L v.val z, 0], (z : AddCircle L)) := by
      refine Prod.ext (by ext j; fin_cases j <;> simp [periodicProjection]) (by simp [periodicProjection])
    dsimp only [kinematicVelocity, radialVelocity, axialVelocity, liftField, Function.comp_apply]
    rw [hNorm, hPtZ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
    rw [mul_div_cancel_left₀ _ hPos.ne']
  rw [hEqG]
  have hKf : ContDiff ℝ (↑(k - 1) + 1 : ℕ∞ω) (liftCircle L v.val) := hv_cd.of_le (by simp)
  have hDerivF : ContDiff ℝ (k - 1 : ℕ) (deriv (liftCircle L v.val)) := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ k)] using hKf.deriv'
  exact hW0.1.sub (hDerivF.mul hW2.1)

theorem exterior_local_time_package {s : ℝ}
    (setup : BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s} (b : TerminalBundle setup f)
    (hA05 : AppA.Lemma05Statement.statement)
    (hS07_2 : S07.Lemma02Statement.statement)
    (hS07_3 : S07.Lemma03Statement.statement)
    {G : LittleHolder (1 / setup.ε) 3 (1 / 2) → LittleHolder (1 / setup.ε) 2 (1 / 2)}
    (hG_rep : S07.Lemma03Statement.RepresentsStokesGraphVelocity 1 1 (1 / 2) G)
    (hG_ana : ∀ v : LittleHolder (1 / setup.ε) 3 (1 / 2), (∀ z : AddCircle (1 / setup.ε), 0 < v z) →
      AnalyticAt ℝ G v)
    {a₀ b₀ a_in b_in c_min R_max M_k L_u L_p t₀ : ℝ}
    (ha : a₀ < a_in) (hab_in : a_in < b_in) (hb : b_in < b₀)
    (hLen : b₀ - a₀ < (1 / setup.ε) / 2)
    (ht₀ : t₀ ∈ Ioo 0 b.T₁)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ R_max) (hMk : 0 ≤ M_k) (hLu : 0 ≤ L_u) (hLp : 0 ≤ L_p)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hh_band : ∀ t ∈ Ico t₀ b.T₁, ∀ z ∈ Icc a₀ b₀,
      c_min ≤ liftCircle (1 / setup.ε) (b.h t) z ∧ liftCircle (1 / setup.ε) (b.h t) z ≤ R_max)
    (hh_bd : ∀ t ∈ Ico t₀ b.T₁, ∀ i ≤ k, ∀ z ∈ Icc a₀ b₀,
      |iteratedDeriv i (liftCircle (1 / setup.ε) (b.h t)) z| ≤ M_k)
    (hh_hol : ∀ t ∈ Ico t₀ b.T₁, ∀ z ∈ Icc a₀ b₀, ∀ w ∈ Icc a₀ b₀,
      |iteratedDeriv k (liftCircle (1 / setup.ε) (b.h t)) z -
        iteratedDeriv k (liftCircle (1 / setup.ε) (b.h t)) w| ≤ M_k * dist z w ^ (1 / 2 : ℝ))
    (hh_l2 : ∀ t ∈ Ico t₀ b.T₁, ∀ (c : Cartesian) (R₀ : ℝ),
      c 2 ∈ Icc a₀ b₀ → 0 < R₀ → R₀ ≤ c_min →
        l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField (1 / setup.ε) (b.u t)) ≤ L_u ∧
        l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField (1 / setup.ε) (b.π t)) ≤ L_p) :
    ∃ (δ : ℝ) (K_prof : Set (LittleHolder (1 / setup.ε) 3 (1 / 2))) (B_f M_w C_f : ℝ),
      0 < δ ∧ a₀ + δ < a_in - 2 * δ ∧ b_in + 2 * δ < b₀ - δ ∧
      IsCompact K_prof ∧
      (∀ v ∈ K_prof, ∀ z : AddCircle (1 / setup.ε), c_min ≤ v z ∧ v z ≤ R_max) ∧
      0 ≤ B_f ∧ 0 ≤ M_w ∧ 0 ≤ C_f ∧
      ∃ (f_cut : ℝ → LittleHolder (1 / setup.ε) 3 (1 / 2)) (w_r w_z : ℝ → ℝ → ℝ),
        (∀ s ∈ Ico t₀ b.T₁, ∀ t ∈ Ico t₀ b.T₁, ‖f_cut s - f_cut t‖ ≤ C_f * |s - t|) ∧
        (∀ z ∈ Icc a_in b_in, ContinuousOn (fun t => w_r t z) (Ico t₀ b.T₁)) ∧
        (∀ z ∈ Icc a_in b_in, ContinuousOn (fun t => w_z t z) (Ico t₀ b.T₁)) ∧
        (∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ → t₂ < b.T₁ →
          ∃ M_loc ≥ 0, ∀ s ∈ Icc t₁ t₂,
            ContDiffOn ℝ (k + 1 : ℕ) (w_r s) (Ioo a_in b_in) ∧
            ContDiffOn ℝ (k + 1 : ℕ) (w_z s) (Ioo a_in b_in) ∧
            ∀ z ∈ Icc a_in b_in,
              |iteratedDeriv (k + 1) (w_r s) z| ≤ M_loc ∧
              |iteratedDeriv (k + 1) (w_z s) z| ≤ M_loc) ∧
        (∀ t ∈ Ico t₀ b.T₁,
          f_cut t ∈ K_prof ∧
          ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle (1 / setup.ε) (f_cut t).val) ∧
          ContDiff ℝ (k - 1 : ℕ) (liftCircle (1 / setup.ε) (G (f_cut t)).val) ∧
          (∃ J_f : ClosedPatchJets Set.univ (liftCircle (1 / setup.ε) (f_cut t).val) k,
            HolderBudget J_f (1 / 2) B_f) ∧
          (∀ z ∈ Icc (a_in - δ) (b_in + δ), liftCircle (1 / setup.ε) (f_cut t).val z = liftCircle (1 / setup.ε) (b.h t) z) ∧
          (∀ j ≤ 4, ∀ z : ℝ, |circleJet (1 / setup.ε) j (f_cut t).val z| ≤ B_f) ∧
          ContDiffOn ℝ k (w_r t) (Ioo a_in b_in) ∧
          ContDiffOn ℝ k (w_z t) (Ioo a_in b_in) ∧
          (∀ i ≤ k, ∀ z ∈ Icc a_in b_in, |iteratedDeriv i (w_r t) z| ≤ M_w) ∧
          (∀ i ≤ k, ∀ z ∈ Icc a_in b_in, |iteratedDeriv i (w_z t) z| ≤ M_w) ∧
          (∀ z ∈ Icc a_in b_in, ∀ w ∈ Icc a_in b_in,
            |iteratedDeriv k (w_r t) z - iteratedDeriv k (w_r t) w| ≤ M_w * dist z w ^ (1 / 2 : ℝ)) ∧
          (∀ z ∈ Icc a_in b_in, ∀ w ∈ Icc a_in b_in,
            |iteratedDeriv k (w_z t) z - iteratedDeriv k (w_z t) w| ≤ M_w * dist z w ^ (1 / 2 : ℝ)) ∧
          (∀ z ∈ Icc a_in b_in,
            HasDerivWithinAt (fun τ => liftCircle (1 / setup.ε) (b.h τ) z)
              (liftCircle (1 / setup.ε) (G (f_cut t)).val z + w_r t z -
                w_z t z * deriv (liftCircle (1 / setup.ε) (b.h t)) z)
              (Ico t₀ b.T₁) t)) := by
  let L : ℝ := 1 / setup.ε
  have hL : 0 < L := Fact.out
  obtain ⟨δ, χ, K_prof, B_f, M_w, B_u, B_p, hδ, hδL_left, hδL_right, hχ_cd, hχ_per, hχ_bd, hχ_one, hχ_zero,
    hK_comp, hK_band, hBf0, hMw0, hBu0, hBp0, f_cut, u_f, π_f, w_r, w_z, hSpec⟩ :=
    exterior_local_meridian_bounds_core setup b hA05 hS07_2 hS07_3 hG_rep hG_ana
      ha hab_in hb hLen ht₀ hc_min hc_le hMk hLu hLp hk5 hh_band hh_bd hh_hol hh_l2
  let a_buf : ℝ := (a₀ + (a_in - 2 * δ)) / 2
  let b_buf : ℝ := ((b_in + 2 * δ) + b₀) / 2
  have ha_buf : a₀ < a_buf := by dsimp only [a_buf]; linarith only [hδL_left, hδ]
  have hab_buf : a_buf < b_buf := by dsimp only [a_buf, b_buf]; linarith only [hδL_left, hδL_right, hab_in, hδ]
  have hb_buf : b_buf < b₀ := by dsimp only [b_buf]; linarith only [hδL_right, hδ]
  have ha_in_buf : a_buf < a_in - 2 * δ := by dsimp only [a_buf]; linarith only [hδL_left, hδ]
  have hb_in_buf : b_in + 2 * δ < b_buf := by dsimp only [b_buf]; linarith only [hδL_right, hδ]
  let a_wide : ℝ := (a₀ + a_buf) / 2
  let b_wide : ℝ := (b_buf + b₀) / 2
  have ha_wide : a₀ < a_wide := by dsimp only [a_wide]; linarith only [ha_buf]
  have hab_wide : a_wide < b_wide := by dsimp only [a_wide, b_wide]; linarith only [ha_buf, hab_buf, hb_buf]
  have hb_wide : b_wide < b₀ := by dsimp only [b_wide]; linarith only [hb_buf]
  have ha_buf_wide : a_wide < a_buf := by dsimp only [a_wide]; linarith only [ha_buf]
  have hb_buf_wide : b_buf < b_wide := by dsimp only [b_wide]; linarith only [hb_buf]
  obtain ⟨δ_buf, _, _, B_f_buf, M_w_buf, B_u_buf, B_p_buf, hδ_buf, _, _, _, _, _, _, _,
    _, _, hBf0_buf, hMw0_buf, hBu0_buf, hBp0_buf, f_buf, u_buf, π_buf, w_r_buf, w_z_buf, hSpec_buf⟩ :=
    exterior_local_meridian_bounds_core setup b hA05 hS07_2 hS07_3 hG_rep hG_ana
      ha_wide hab_wide hb_wide hLen ht₀ hc_min hc_le hMk hLu hLp hk5 hh_band hh_bd hh_hol hh_l2
  obtain ⟨M_ubuf, hMubuf_nn, hWall_ubuf⟩ :=
    wall_trace_c4_of_classicalStokes (L := L) hA05 hc_min hc_le
      (by positivity : 0 ≤ 4 * B_f_buf) hBu0_buf hBp0_buf
  let M_bwall : ℝ := M_w_buf + M_ubuf
  have hMbwall_nn : 0 ≤ M_bwall := add_nonneg hMw0_buf hMubuf_nn
  let M_dt : ℝ := M_bwall + ∑ j ∈ Finset.range 5, ((4 : ℕ).choose j : ℝ) * M_k * M_bwall
  have hMdt_nn : 0 ≤ M_dt := add_nonneg hMbwall_nn (Finset.sum_nonneg fun _ _ => by positivity)
  have hχ_per_deriv : ∀ m : ℕ, Function.Periodic (iteratedDeriv m χ) L := fun m z => by
    have hEq : (fun w => χ (w + L)) = χ := funext hχ_per
    change iteratedDeriv m χ (z + L) = iteratedDeriv m χ z
    rw [← congrFun (iteratedDeriv_comp_add_const m χ L) z, hEq]
  have hχ_bd_all : ∃ B_χ : ℝ, 0 ≤ B_χ ∧ ∀ m ≤ 4, ∀ z : ℝ, |iteratedDeriv m χ z| ≤ B_χ := by
    have hEach : ∀ m : ℕ, ∃ Bm ≥ 0, ∀ z : ℝ, |iteratedDeriv m χ z| ≤ Bm := fun m => by
      have hCont : Continuous (iteratedDeriv m χ) := hχ_cd.continuous_iteratedDeriv m (by simp)
      obtain ⟨Bm, hBm⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hCont.continuousOn (s := Icc a₀ (a₀ + L)))
      refine ⟨max Bm 0, le_max_right _ _, fun z => ?_⟩
      let r : ℝ := toIcoMod hL a₀ z
      have hr : r ∈ Icc a₀ (a₀ + L) := Ico_subset_Icc_self (toIcoMod_mem_Ico hL a₀ z)
      have hz_eq : r + toIcoDiv hL a₀ z • L = z := toIcoMod_add_toIcoDiv_zsmul hL a₀ z
      rw [← hz_eq, (hχ_per_deriv m).zsmul (toIcoDiv hL a₀ z) r]
      have h1 := hBm r hr
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    choose Bm hBm0 hBm_le using hEach
    let B_χ : ℝ := (insert (0 : ℝ) ((Finset.range 5).image Bm)).max'
      (Finset.insert_nonempty _ _)
    refine ⟨B_χ, Finset.le_max' _ 0 (Finset.mem_insert_self _ _), fun m hm z => ?_⟩
    have hmR : m ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
    exact (hBm_le m z).trans (Finset.le_max' _ (Bm m)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmR)))
  obtain ⟨B_χ, hBχ_nn, hBχ_le⟩ := hχ_bd_all
  let C_jet : ℝ := ∑ l ∈ Finset.range 5, ((4 : ℕ).choose l : ℝ) * M_dt * B_χ
  have hCjet_nn : 0 ≤ C_jet := Finset.sum_nonneg fun _ _ => by positivity
  let C_f : ℝ := 6 * C_jet
  have hCf_nn : 0 ≤ C_f := mul_nonneg (by norm_num) hCjet_nn
  have hDt_jet_bd : ∀ t ∈ Ico t₀ b.T₁, ∀ i ≤ 4, ∀ z ∈ Icc a_buf b_buf,
      |deriv (fun τ => iteratedDeriv i (liftCircle L (b.h τ)) z) t| ≤ M_dt := by
    intro t ht i hi z hz
    have ht_life : t ∈ S08.BootstrapContinuation.lifespan (b.T₁ : WithTop ℝ) :=
      ⟨le_trans ht₀.1.le ht.1, WithTop.coe_lt_coe.mpr ht.2⟩
    have ht_open : t ∈ Ioo 0 b.T₁ := ⟨lt_of_lt_of_le ht₀.1 ht.1, ht.2⟩
    let Ω : Set (ℝ × ℝ) := {tz : ℝ × ℝ | 0 < tz.1 ∧ tz.1 < b.T₁}
    have hΩ : IsOpen Ω :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    have hComm := deriv_iteratedDeriv_comm hΩ i b.hSmooth (t := t) (z := z) ht_open
    rw [hComm]
    have hKin_near : (fun y => deriv (fun τ => liftCircle L (b.h τ) y) t) =
        kinematicVelocity (b.h t) (b.u t) := by
      ext y
      have hKinOpen : HasDerivWithinAt (fun τ => liftCircle L (b.h τ) y)
          (kinematicVelocity (b.h t) (b.u t) y) (Ioo 0 b.T₁) t :=
        (b.hS08Evo.kinematic t ht_life y).mono fun τ (hτ : τ ∈ Ioo 0 b.T₁) =>
          ⟨hτ.1.le, WithTop.coe_lt_coe.mpr hτ.2⟩
      exact (hKinOpen.hasDerivAt (isOpen_Ioo.mem_nhds ht_open)).deriv
    rw [hKin_near]
    let u₀ : ℝ → ℝ := fun y => (liftField L (b.u t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp 0
    let u₂ : ℝ → ℝ := fun y => (liftField L (b.u t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp 2
    have hKinEq : kinematicVelocity (b.h t) (b.u t) = fun y => u₀ y - deriv (liftCircle L (b.h t)) y * u₂ y := by
      ext y
      have hPos : 0 < liftCircle L (b.h t) y := b.hS08Evo.positive t ht_life (y : AddCircle L)
      have hNorm : ‖(!₂[liftCircle L (b.h t) y, (0 : ℝ)] : Transverse)‖ = liftCircle L (b.h t) y := by
        have hEq : !₂[liftCircle L (b.h t) y, (0 : ℝ)] =
            liftCircle L (b.h t) y • PiLp.single 2 (0 : Fin 2) (1 : ℝ) := by
          ext j; fin_cases j <;> simp
        rw [hEq, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hPos]
      have hPtZ : periodicProjection L !₂[liftCircle L (b.h t) y, 0, y] =
          (!₂[liftCircle L (b.h t) y, 0], (y : AddCircle L)) := by
        refine Prod.ext (by ext j; fin_cases j <;> simp [periodicProjection]) (by simp [periodicProjection])
      dsimp only [kinematicVelocity, radialVelocity, axialVelocity, u₀, u₂, liftField, Function.comp_apply, L]
      rw [show ‖(!₂[liftCircle (1 / setup.ε) (b.h t) y, (0 : ℝ)] : Transverse)‖ =
          liftCircle (1 / setup.ε) (b.h t) y from hNorm]
      rw [show periodicProjection (1 / setup.ε) !₂[liftCircle (1 / setup.ε) (b.h t) y, 0, y] =
          (!₂[liftCircle (1 / setup.ε) (b.h t) y, 0], (y : AddCircle (1 / setup.ε))) from hPtZ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
      rw [mul_div_cancel_left₀ _ (show liftCircle (1 / setup.ε) (b.h t) y ≠ 0 from hPos.ne')]
    rw [hKinEq]
    have hSpecB := hSpec_buf t ht
    let s_buf := hSpecB
    have hFBuf_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (f_buf t).val) := s_buf.2.1
    have hFBuf_band : ∀ z' : AddCircle L, c_min ≤ f_buf t z' ∧ f_buf t z' ≤ R_max := s_buf.2.2.1
    have hFBuf_agree : ∀ z' ∈ Icc (a_wide - δ_buf) (b_wide + δ_buf),
        liftCircle L (f_buf t).val z' = liftCircle L (b.h t) z' := s_buf.2.2.2.2.1
    obtain ⟨J_f_buf, hJf_buf⟩ := s_buf.2.2.2.2.2.2.1
    have hStokes_ubuf : ClassicalStokes 1 1 (f_buf t).val.val (u_buf t) (π_buf t) :=
      s_buf.2.2.2.2.2.2.2.1
    have hBd_ubuf := s_buf.2.2.2.2.2.2.2.2.1
    let J_buf5 := AppA.Lemma05ClosedPatchAlgebra.closedPatchJetsOfLe J_f_buf hk5
    have hJbuf5 : HolderBudget J_buf5 (1 / 2) (4 * B_f_buf) :=
      AppA.Lemma05ClosedPatchAlgebra.holderBudget_ofLe_convex convex_univ J_f_buf
        (by norm_num) (by norm_num) hJf_buf hk5
    have hZ_buf : z ∈ Ioo a_wide b_wide := ⟨lt_of_lt_of_le ha_buf_wide hz.1, lt_of_le_of_lt hz.2 hb_buf_wide⟩
    have hZ_agree_open : Ioo a_wide b_wide ⊆ Icc (a_wide - δ_buf) (b_wide + δ_buf) := fun y hy =>
      ⟨by linarith only [hy.1, hδ_buf], by linarith only [hy.2, hδ_buf]⟩
    have hWr_cd : ContDiffOn ℝ k (w_r_buf t) (Ioo a_wide b_wide) := s_buf.2.2.2.2.2.2.2.2.2.2.2.1
    have hWz_cd : ContDiffOn ℝ k (w_z_buf t) (Ioo a_wide b_wide) := s_buf.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hWr_bd : ∀ j ≤ k, ∀ z' ∈ Icc a_wide b_wide, |iteratedDeriv j (w_r_buf t) z'| ≤ M_w_buf :=
      s_buf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hWz_bd : ∀ j ≤ k, ∀ z' ∈ Icc a_wide b_wide, |iteratedDeriv j (w_z_buf t) z'| ≤ M_w_buf :=
      s_buf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hUbuf_trace : ∀ (comp_idx : Fin 3),
        ContDiffOn ℝ 4 (fun y => (liftField L (u_buf t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp comp_idx)
          (Ioo a_wide b_wide) ∧
        ∀ j ≤ 4, |iteratedDeriv j (fun y => (liftField L (u_buf t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp comp_idx) z| ≤
          M_ubuf := by
      intro comp_idx
      obtain ⟨hU_cd_f, hU_on_f⟩ := hWall_ubuf (f_buf t).val.val hFBuf_cd J_buf5 hJbuf5 hFBuf_band
        hStokes_ubuf hBd_ubuf comp_idx
      have hEqU : EqOn (fun y => (liftField L (u_buf t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp comp_idx)
          (fun y => (liftField L (u_buf t) !₂[liftCircle L (f_buf t).val.val y, 0, y]).ofLp comp_idx)
          (Ioo a_wide b_wide) := fun y hy => by
        have hY : liftCircle L (b.h t) y = liftCircle L (f_buf t).val.val y :=
          (hFBuf_agree y (hZ_agree_open hy)).symm
        dsimp only
        rw [hY]
      refine ⟨hU_cd_f.contDiffOn.congr hEqU, fun j hj => ?_⟩
      have hEv := (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hZ_buf) hEqU).iteratedDeriv_eq j
      rw [hEv]
      exact hU_on_f j hj z
    have hB_trace_u0 : ContDiffOn ℝ 4 u₀ (Ioo a_wide b_wide) ∧ ∀ j ≤ 4, |iteratedDeriv j u₀ z| ≤ M_bwall := by
      have hEq0 : EqOn u₀ (fun y => w_r_buf t y +
          (liftField L (u_buf t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp 0) (Ioo a_wide b_wide) := by
        intro y _
        dsimp only [u₀]
        rw [(s_buf.2.2.2.2.2.2.2.2.2.2.1 y).1, PiLp.sub_apply]
        dsimp only [L]
        ring
      have hSumCd : ContDiffOn ℝ 4 (fun y => w_r_buf t y +
          (liftField L (u_buf t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp 0) (Ioo a_wide b_wide) :=
        (hWr_cd.of_le (by exact_mod_cast (by omega : 4 ≤ k) : ((4 : ℕ) : WithTop ℕ∞) ≤ k)).add (hUbuf_trace 0).1
      refine ⟨hSumCd.congr hEq0, fun j hj => ?_⟩
      have hEv := (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hZ_buf) hEq0).iteratedDeriv_eq j
      rw [hEv]
      have hAdd : iteratedDeriv j (fun y => w_r_buf t y +
          (liftField L (u_buf t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp 0) z =
          iteratedDeriv j (w_r_buf t) z +
            iteratedDeriv j (fun y => (liftField L (u_buf t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp 0) z := by
        exact iteratedDeriv_add
          (((hWr_cd.of_le (by exact_mod_cast (by omega : 4 ≤ k) : ((4 : ℕ) : WithTop ℕ∞) ≤ k)).contDiffAt
            (isOpen_Ioo.mem_nhds hZ_buf)).of_le (by exact_mod_cast hj : ((j : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞)))
          (((hUbuf_trace 0).1.contDiffAt (isOpen_Ioo.mem_nhds hZ_buf)).of_le
            (by exact_mod_cast hj : ((j : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞)))
      rw [hAdd]
      exact (abs_add_le _ _).trans (add_le_add (hWr_bd j (by omega) z (Ioo_subset_Icc_self hZ_buf))
        ((hUbuf_trace 0).2 j hj))
    have hB_trace_u2 : ContDiffOn ℝ 4 u₂ (Ioo a_wide b_wide) ∧ ∀ j ≤ 4, |iteratedDeriv j u₂ z| ≤ M_bwall := by
      have hEq2 : EqOn u₂ (fun y => w_z_buf t y +
          (liftField L (u_buf t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp 2) (Ioo a_wide b_wide) := by
        intro y _
        dsimp only [u₂]
        rw [(s_buf.2.2.2.2.2.2.2.2.2.2.1 y).2, PiLp.sub_apply]
        dsimp only [L]
        ring
      have hSumCd : ContDiffOn ℝ 4 (fun y => w_z_buf t y +
          (liftField L (u_buf t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp 2) (Ioo a_wide b_wide) :=
        (hWz_cd.of_le (by exact_mod_cast (by omega : 4 ≤ k) : ((4 : ℕ) : WithTop ℕ∞) ≤ k)).add (hUbuf_trace 2).1
      refine ⟨hSumCd.congr hEq2, fun j hj => ?_⟩
      have hEv := (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hZ_buf) hEq2).iteratedDeriv_eq j
      rw [hEv]
      have hAdd : iteratedDeriv j (fun y => w_z_buf t y +
          (liftField L (u_buf t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp 2) z =
          iteratedDeriv j (w_z_buf t) z +
            iteratedDeriv j (fun y => (liftField L (u_buf t) !₂[liftCircle L (b.h t) y, 0, y]).ofLp 2) z := by
        exact iteratedDeriv_add
          (((hWz_cd.of_le (by exact_mod_cast (by omega : 4 ≤ k) : ((4 : ℕ) : WithTop ℕ∞) ≤ k)).contDiffAt
            (isOpen_Ioo.mem_nhds hZ_buf)).of_le (by exact_mod_cast hj : ((j : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞)))
          (((hUbuf_trace 2).1.contDiffAt (isOpen_Ioo.mem_nhds hZ_buf)).of_le
            (by exact_mod_cast hj : ((j : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞)))
      rw [hAdd]
      exact (abs_add_le _ _).trans (add_le_add (hWz_bd j (by omega) z (Ioo_subset_Icc_self hZ_buf))
        ((hUbuf_trace 2).2 j hj))
    have hb_smooth_t : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (b.h t)) := by
      have hSub : Set.MapsTo (fun y : ℝ => (t, y)) Set.univ Ω := fun _ _ => ht_open
      exact contDiffOn_univ.mp (b.hSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn hSub)
    have hCd_dh : ContDiff ℝ 4 (deriv (liftCircle L (b.h t))) :=
      ((contDiff_succ_iff_deriv (n := 4)).mp (hb_smooth_t.of_le (by norm_num))).2.2
    have hCd_prod : ContDiffAt ℝ i (fun y => deriv (liftCircle L (b.h t)) y * u₂ y) z :=
      ((hCd_dh.contDiffAt).mul (hB_trace_u2.1.contDiffAt (isOpen_Ioo.mem_nhds hZ_buf))).of_le
        (by exact_mod_cast hi)
    have hCd_u0_at : ContDiffAt ℝ i u₀ z :=
      (hB_trace_u0.1.contDiffAt (isOpen_Ioo.mem_nhds hZ_buf)).of_le (by exact_mod_cast hi)
    change |iteratedDeriv i (u₀ - fun y => deriv (liftCircle L (b.h t)) y * u₂ y) z| ≤ M_dt
    rw [iteratedDeriv_sub hCd_u0_at hCd_prod]
    refine (abs_sub _ _).trans (add_le_add (hB_trace_u0.2 i hi) ?_)
    change |iteratedDeriv i (deriv (liftCircle L (b.h t)) * u₂) z| ≤ _
    rw [iteratedDeriv_mul ((hCd_dh.contDiffAt).of_le (by exact_mod_cast hi))
      ((hB_trace_u2.1.contDiffAt (isOpen_Ioo.mem_nhds hZ_buf)).of_le (by exact_mod_cast hi))]
    have hProdLe : |∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        iteratedDeriv j (deriv (liftCircle L (b.h t))) z * iteratedDeriv (i - j) u₂ z| ≤
        ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M_k * M_bwall := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← iteratedDeriv_succ']
      have hZ_ab : z ∈ Icc a₀ b₀ := ⟨by linarith only [ha_buf, hz.1], by linarith only [hb_buf, hz.2]⟩
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hh_bd t ht (j + 1) (by omega) z hZ_ab) (Nat.cast_nonneg _))
        (hB_trace_u2.2 (i - j) (by omega)) (abs_nonneg _) (by positivity)
    refine hProdLe.trans ?_
    have hRangeSub : Finset.range (i + 1) ⊆ Finset.range 5 := by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hRangeSub fun _ _ _ => by positivity).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    have hCh : (i.choose j : ℝ) ≤ ((4 : ℕ).choose j : ℝ) := by
      exact_mod_cast Nat.choose_le_choose j hi
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCh hMk) hMbwall_nn
  let Ω : Set (ℝ × ℝ) := {tz : ℝ × ℝ | 0 < tz.1 ∧ tz.1 < b.T₁}
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hDiff_h_bd : ∀ s ∈ Ico t₀ b.T₁, ∀ t ∈ Ico t₀ b.T₁, ∀ i ≤ 4, ∀ z ∈ Icc a_buf b_buf,
      |iteratedDeriv i (liftCircle L (b.h s)) z - iteratedDeriv i (liftCircle L (b.h t)) z| ≤
        M_dt * |s - t| := by
    intro s hs t ht i hi z hz
    let φ : ℝ → ℝ := fun τ => iteratedDeriv i (liftCircle L (b.h τ)) z
    have hMapOpen : Set.MapsTo (fun τ : ℝ => (τ, z)) (Ioo 0 b.T₁) Ω :=
      fun τ hτ => hτ
    have hCd_φ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) φ (Ioo 0 b.T₁) :=
      (contDiffOn_partialZ hΩ i b.hSmooth).comp (contDiff_id.prodMk contDiff_const).contDiffOn hMapOpen
    have hDerivBd : ∀ τ ∈ Ico t₀ b.T₁, ‖deriv φ τ‖ ≤ M_dt := fun τ hτ => by
      rw [Real.norm_eq_abs]
      exact hDt_jet_bd τ hτ i hi z hz
    have hMVT := (convex_Ico t₀ b.T₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ => ((hCd_φ.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds ⟨lt_of_lt_of_le ht₀.1 hτ.1, hτ.2⟩)).hasDerivAt.hasDerivWithinAt)
      (fun τ hτ => hDerivBd τ hτ) ht hs
    simpa only [Real.norm_eq_abs] using hMVT
  have hJet_f_diff : ∀ s ∈ Ico t₀ b.T₁, ∀ t ∈ Ico t₀ b.T₁, ∀ j ≤ 4, ∀ z : ℝ,
      |circleJet L j (f_cut s).val z - circleJet L j (f_cut t).val z| ≤ C_jet * |s - t| := by
    intro s hs t ht j hj z
    let r : ℝ := toIcoMod hL a₀ z
    have hr_mem : r ∈ Ico a₀ (a₀ + L) := toIcoMod_mem_Ico hL a₀ z
    have hz_eq : r + toIcoDiv hL a₀ z • L = z := toIcoMod_add_toIcoDiv_zsmul hL a₀ z
    have hPerS : circleJet L j (f_cut s).val z = circleJet L j (f_cut s).val r := by
      have hp : Function.Periodic (circleJet L j (f_cut s).val) L := fun y => by
        have hEq : (fun w => liftCircle L (f_cut s).val (w + L)) = liftCircle L (f_cut s).val :=
          funext (liftCircle_periodic _)
        change iteratedDeriv j (liftCircle L (f_cut s).val) (y + L) =
          iteratedDeriv j (liftCircle L (f_cut s).val) y
        rw [← congrFun (iteratedDeriv_comp_add_const j (liftCircle L (f_cut s).val) L) y, hEq]
      rw [← hz_eq, hp.zsmul]
    have hPerT : circleJet L j (f_cut t).val z = circleJet L j (f_cut t).val r := by
      have hp : Function.Periodic (circleJet L j (f_cut t).val) L := fun y => by
        have hEq : (fun w => liftCircle L (f_cut t).val (w + L)) = liftCircle L (f_cut t).val :=
          funext (liftCircle_periodic _)
        change iteratedDeriv j (liftCircle L (f_cut t).val) (y + L) =
          iteratedDeriv j (liftCircle L (f_cut t).val) y
        rw [← congrFun (iteratedDeriv_comp_add_const j (liftCircle L (f_cut t).val) L) y, hEq]
      rw [← hz_eq, hp.zsmul]
    rw [hPerS, hPerT]
    let d_h : ℝ → ℝ := fun y => liftCircle L (b.h s) y - liftCircle L (b.h t) y
    have hCd_hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (b.h s)) :=
      contDiffOn_univ.mp (b.hSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ _ => ⟨lt_of_lt_of_le ht₀.1 hs.1, hs.2⟩)
    have hCd_ht : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (b.h t)) :=
      contDiffOn_univ.mp (b.hSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ _ => ⟨lt_of_lt_of_le ht₀.1 ht.1, ht.2⟩)
    have hCd_dh : ContDiff ℝ (↑(⊤ : ℕ∞)) d_h := hCd_hs.sub hCd_ht
    have hEqDiff : (fun y => liftCircle L (f_cut s).val y - liftCircle L (f_cut t).val y) =
        fun y => d_h y * χ y := by
      ext y
      rw [(hSpec s hs).2.2.2.1 y, (hSpec t ht).2.2.2.1 y]
      dsimp only [d_h]
      ring
    have hCd_fs := (hSpec s hs).2.1
    have hCd_ft := (hSpec t ht).2.1
    have hIterSub : circleJet L j (f_cut s).val r - circleJet L j (f_cut t).val r =
        iteratedDeriv j (fun y => d_h y * χ y) r := by
      change iteratedDeriv j (liftCircle L (f_cut s).val) r -
          iteratedDeriv j (liftCircle L (f_cut t).val) r = _
      rw [← iteratedDeriv_sub ((hCd_fs.contDiffAt).of_le (by exact_mod_cast le_top))
        ((hCd_ft.contDiffAt).of_le (by exact_mod_cast le_top))]
      exact congrFun (congrArg (iteratedDeriv j) hEqDiff) r
    rw [hIterSub]
    by_cases hrIn : r ∈ Icc a_buf b_buf
    · change |iteratedDeriv j (d_h * χ) r| ≤ C_jet * |s - t|
      rw [iteratedDeriv_mul ((hCd_dh.of_le (by exact_mod_cast le_top)).contDiffAt)
        ((hχ_cd.of_le (by exact_mod_cast le_top)).contDiffAt)]
      have hSum : |∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) *
          iteratedDeriv l d_h r * iteratedDeriv (j - l) χ r| ≤
          ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * (M_dt * |s - t|) * B_χ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
        have hl_le : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hIterD : iteratedDeriv l d_h r =
            iteratedDeriv l (liftCircle L (b.h s)) r - iteratedDeriv l (liftCircle L (b.h t)) r :=
          iteratedDeriv_sub ((hCd_hs.of_le (by exact_mod_cast le_top)).contDiffAt)
            ((hCd_ht.of_le (by exact_mod_cast le_top)).contDiffAt)
        rw [hIterD]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hDiff_h_bd s hs t ht l (by omega) r hrIn)
          (Nat.cast_nonneg _)) (hBχ_le (j - l) (by omega) r) (abs_nonneg _)
          (by positivity)
      refine hSum.trans ?_
      have hSubR : Finset.range (j + 1) ⊆ Finset.range 5 := by
        intro x hx
        rw [Finset.mem_range] at hx ⊢
        omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hSubR fun _ _ _ => by positivity).trans ?_
      dsimp only [C_jet]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => ?_
      have hCh : (j.choose l : ℝ) ≤ ((4 : ℕ).choose l : ℝ) := by exact_mod_cast Nat.choose_le_choose l hj
      have hMul : (j.choose l : ℝ) * (M_dt * |s - t|) * B_χ ≤
          ((4 : ℕ).choose l : ℝ) * M_dt * B_χ * |s - t| := by
        have h1 : (j.choose l : ℝ) * (M_dt * |s - t|) * B_χ ≤
            ((4 : ℕ).choose l : ℝ) * (M_dt * |s - t|) * B_χ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCh (by positivity)) hBχ_nn
        linarith only [h1]
      exact hMul
    · let δ_out : ℝ := min (δ / 2) (min (a_in - 2 * δ - a_buf) (b_buf - (b_in + 2 * δ)))
      have hδ_out : 0 < δ_out := lt_min (by positivity)
        (lt_min (by linarith only [ha_in_buf]) (by linarith only [hb_in_buf]))
      have hChiZero : ∀ y ∈ Metric.ball r δ_out, χ y = 0 := by
        intro y hy
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        have h1 : δ_out ≤ δ / 2 := min_le_left _ _
        have h2 : δ_out ≤ a_in - 2 * δ - a_buf := (min_le_right _ _).trans (min_le_left _ _)
        have h3 : δ_out ≤ b_buf - (b_in + 2 * δ) := (min_le_right _ _).trans (min_le_right _ _)
        have hr1 : a₀ ≤ r := hr_mem.1
        have hr2 : r < a₀ + L := hr_mem.2
        have hLenL : b₀ - a₀ < L / 2 := hLen
        have hδ_lt : 3 * δ < L / 2 := by linarith only [hδL_left, hab_in, hδL_right, hLenL, hδ]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hrIn
        rcases hrIn with hLt | hGt
        · rcases le_or_gt a₀ y with hya | hya
          · have hy_mem : y ∈ Icc a₀ (a₀ + L) :=
              ⟨hya, by linarith only [hy.2, h2, hLt, hδL_right, hb, hab_in, hLenL, hδ, hL]⟩
            have hy_out : y ∉ Ioo (a_in - 2 * δ) (b_in + 2 * δ) := fun h => by
              linarith only [h.1, hy.2, h2, hLt]
            exact hχ_zero y hy_mem hy_out
          · have hPer : χ y = χ (y + L) := (hχ_per y).symm
            rw [hPer]
            have hyL_mem : y + L ∈ Icc a₀ (a₀ + L) :=
              ⟨by linarith only [hy.1, hr1, h1, hδ_lt, hδ, hL], by linarith only [hya]⟩
            have hyL_out : y + L ∉ Ioo (a_in - 2 * δ) (b_in + 2 * δ) := fun h => by
              have hbL : b₀ < a₀ + L := by linarith only [hLenL, hL]
              linarith only [h.2, hy.1, h1, hr1, hδL_right, hbL, hδ]
            exact hχ_zero (y + L) hyL_mem hyL_out
        · rcases le_or_gt y (a₀ + L) with hyL | hyL
          · have hy_mem : y ∈ Icc a₀ (a₀ + L) :=
              ⟨by linarith only [hy.1, h3, hGt, ha, hab_in, hδ], hyL⟩
            have hy_out : y ∉ Ioo (a_in - 2 * δ) (b_in + 2 * δ) := fun h => by
              linarith only [h.2, hy.1, h3, hGt]
            exact hχ_zero y hy_mem hy_out
          · have hPer : χ y = χ (y - L) := by
              simpa only [L, sub_add_cancel] using hχ_per (y - L)
            rw [hPer]
            have hyl_mem : y - L ∈ Icc a₀ (a₀ + L) :=
              ⟨by linarith only [hyL], by linarith only [hy.2, hr2, h1, hδ_lt, hδ, hL]⟩
            have hyl_out : y - L ∉ Ioo (a_in - 2 * δ) (b_in + 2 * δ) := fun h => by
              linarith only [h.1, hy.2, hr2, h1, hδL_left, hδ]
            exact hχ_zero (y - L) hyl_mem hyl_out
      have hZeroEv : (fun y => d_h y * χ y) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds r hδ_out] with y hy
        simp [hChiZero y hy]
      rw [hZeroEv.iteratedDeriv_eq j, iteratedDeriv_const]
      simp [mul_nonneg hCjet_nn (abs_nonneg _)]
  have hLip_f : ∀ s ∈ Ico t₀ b.T₁, ∀ t ∈ Ico t₀ b.T₁, ‖f_cut s - f_cut t‖ ≤ C_f * |s - t| := by
    intro s hs t ht
    have hed := holderEDist_le_of_jet_bounds (L := L) (k := 3) (α := 1 / 2)
      (f := (f_cut s).val) (g := (f_cut t).val)
      (by norm_num) (by norm_num)
      ((hSpec s hs).2.1.of_le (by simp))
      ((hSpec t ht).2.1.of_le (by simp))
      (mul_nonneg hCjet_nn (abs_nonneg (s - t)))
      (hJet_f_diff s hs t ht)
    have hDist : dist (f_cut s) (f_cut t) = (holderEDist L 3 (1 / 2) (f_cut s).val (f_cut t).val).toReal := by
      rfl
    have hNorm : ‖f_cut s - f_cut t‖ = dist (f_cut s) (f_cut t) := dist_eq_norm _ _ |>.symm
    rw [hNorm, hDist]
    have hLe := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    rw [ENNReal.toReal_ofReal (by positivity)] at hLe
    refine hLe.trans_eq ?_
    dsimp only [C_f]
    ring
  obtain ⟨h_lh, hH_lh_cont, h_lh_val⟩ := continuousOn_b_h_littleHolder setup b ht₀
  have hCont_w_comp : ∀ (comp_idx : Fin 3) (z : ℝ), z ∈ Icc a_in b_in →
      ContinuousOn (fun t =>
        (liftField L (b.u t) !₂[liftCircle L (b.h t) z, 0, z] -
          liftField L (u_f t) !₂[liftCircle L (b.h t) z, 0, z]).ofLp comp_idx) (Ico t₀ b.T₁) := by
    intro comp_idx z hz
    let solVel : LittleHolder L 3 (1 / 2) → ℝ → ℝ := fun v y =>
      liftCircle L (S07.Prop01GraphVelocityAnalytic.wallVelCompCLM L (ν := 1 / 2) (by norm_num) (by norm_num) comp_idx
        (S07.Prop01GraphVelocityAnalytic.stokesSolutionHolder (η := 1) (ν := 1 / 2) hS07_2
          (by norm_num) (by norm_num) (by norm_num) 1 v).1) y
    have hSolVel_eq : ∀ (v : LittleHolder L 3 (1 / 2)) (hpv : ∀ y : AddCircle L, 0 < v y)
        (u : Velocity L) (π : Pressure L), ClassicalStokes 1 1 v.val.val u π →
        ∀ y : ℝ, (liftField L u !₂[liftCircle L v.val.val y, 0, y]).ofLp comp_idx = solVel v y := by
      intro v hpv u π hStokes y
      let sSol := S07.Prop01GraphVelocityAnalytic.stokesSolutionHolder (η := 1) (ν := 1 / 2)
        hS07_2 (by norm_num) (by norm_num) (by norm_num) 1 v
      have hsEq : sSol = (S07.Prop01PullbackStokesOp.stokesOpEquiv (η := 1) hS07_2 (by norm_num) (by norm_num)
          (by norm_num) v hpv).symm (S07.Prop01PullbackStokesOp.capillaryLoad L 1 (1 / 2) (by norm_num)
          (by norm_num) v hpv) := by
        dsimp only [sSol, S07.Prop01GraphVelocityAnalytic.stokesSolutionHolder]
        exact dite_eq_left hpv
      have hsOp : S07.Prop01PullbackStokesOp.stokesOp L 1 (1 / 2) (by norm_num) (by norm_num) v hpv sSol =
          S07.Prop01PullbackStokesOp.capillaryLoad L 1 (1 / 2) (by norm_num) (by norm_num) v hpv := by
        rw [hsEq]
        exact (S07.Prop01PullbackStokesOp.stokesOpEquiv (η := 1) hS07_2 (by norm_num) (by norm_num)
          (by norm_num) v hpv).apply_symm_apply _
      let u_sol := S07.Lemma03CylinderSpaces.pushPeriodicField L v.val v.val.property.1 hpv sSol.1.1
      let p_sol := S07.Lemma03CylinderSpaces.pushPeriodicField L v.val v.val.property.1 hpv sSol.2.1.1
      have hStokes_sol : ClassicalStokes 1 1 v.val.val u_sol p_sol :=
        S07.Prop01PullbackStokesOp.classicalStokes_of_stokesOp (by norm_num) (by norm_num) hpv sSol hsOp
      have hSame := S07.Lemma02ClassicalWeak.sameStokesFields_of_classicalStokes_eq
        (v.val.property.1.of_le (by norm_num)) hpv (by norm_num) hStokes hStokes_sol
      have hWall := S07.Prop01LinearOperators.wall_mem_closure_tube hpv y
      have hU_eq : u (!₂[liftCircle L v.val.val y, 0], (y : AddCircle L)) =
          u_sol (!₂[liftCircle L v.val.val y, 0], (y : AddCircle L)) := hSame.1 hWall
      have hProj : periodicProjection L !₂[liftCircle L v.val.val y, 0, y] =
          (!₂[liftCircle L v.val.val y, 0], (y : AddCircle L)) := by
        refine Prod.ext (by ext j; fin_cases j <;> simp [periodicProjection]) (by simp [periodicProjection])
      have hPush : liftField L u_sol (S07.Lemma03CylinderSpaces.cylWallPt (liftCircle L v.val.val y) y) =
          S07.Lemma03CylinderSpaces.tubeVal sSol.1.1
            ⟨S07.Lemma03CylinderSpaces.cylWallPt 1 y,
              S07.Lemma03CylinderSpaces.cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ := by
        let x₀ := S07.Lemma03CylinderSpaces.cylWallPt (liftCircle L v.val.val y) y
        let y₀ : ↥AppC.Prop01CylinderHolder.cylinderClosure :=
          ⟨S07.Lemma03CylinderSpaces.cylWallPt 1 y,
            S07.Lemma03CylinderSpaces.cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
        have hPCont : Continuous (liftCircle L v.val) := v.val.property.1.continuous
        have hx₀Eq : x₀ = S07.Lemma03CylinderSpaces.graphMap v.val hPCont hpv
            (S07.Lemma03CylinderSpaces.cylWallPt 1 y) := by
          ext j; fin_cases j <;> simp [x₀, S07.Lemma03CylinderSpaces.graphMap,
            AppC.Prop01GraphChange.graphChart, AppC.Prop01GraphChange.radialMap,
            S07.Lemma03CylinderSpaces.cylWallPt]
        have hx₀Cl : x₀ ∈ liftedClosedTube v.val := by
          rw [hx₀Eq]
          exact (S07.Lemma03CylinderSpaces.graphMap_mem_liftedClosedTube_iff hPCont hpv _).mpr y₀.2
        have hy₀Eq : (S07.Lemma03CylinderSpaces.graphMap v.val hPCont hpv).symm x₀ = y₀.1 := by
          apply (S07.Lemma03CylinderSpaces.graphMap v.val hPCont hpv).injective
          simp only [Homeomorph.apply_symm_apply]
          exact hx₀Eq
        rw [S07.Lemma03CylinderSpaces.liftField_pushPeriodicField v.val.property.1 hpv sSol.1.1 hx₀Cl]
        exact congrArg (S07.Lemma03CylinderSpaces.tubeVal sSol.1.1) (Subtype.ext hy₀Eq)
      have hPtEq : !₂[liftCircle L v.val.val y, 0, y] =
          S07.Lemma03CylinderSpaces.cylWallPt (liftCircle L v.val.val y) y := by
        ext j; fin_cases j <;> rfl
      calc
        (liftField L u !₂[liftCircle L v.val.val y, 0, y]).ofLp comp_idx
            = (u (!₂[liftCircle L v.val.val y, 0], (y : AddCircle L))).ofLp comp_idx := by
              simp [liftField, hProj]
        _ = (u_sol (!₂[liftCircle L v.val.val y, 0], (y : AddCircle L))).ofLp comp_idx := by rw [hU_eq]
        _ = (liftField L u_sol (S07.Lemma03CylinderSpaces.cylWallPt (liftCircle L v.val.val y) y)).ofLp comp_idx := by
              rw [← hPtEq]; simp [liftField, hProj]
        _ = (S07.Lemma03CylinderSpaces.tubeVal sSol.1.1
              ⟨S07.Lemma03CylinderSpaces.cylWallPt 1 y,
                S07.Lemma03CylinderSpaces.cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩).ofLp comp_idx := by
              rw [hPush]
        _ = solVel v y := by
              symm
              exact S07.Prop01GraphVelocityAnalytic.liftCircle_wallVelCompCLM (by norm_num) (by norm_num)
                comp_idx sSol.1 y
    have hSolVel_cont : ∀ {v₀ : LittleHolder L 3 (1 / 2)}, (∀ y : AddCircle L, 0 < v₀ y) →
        ContinuousAt (fun v => solVel v z) v₀ := by
      intro v₀ hv₀
      have hAna := S07.Prop01GraphVelocityAnalytic.analyticAt_stokesSolutionHolder (η := 1) (ν := 1 / 2)
        hS07_2 (by norm_num) (by norm_num) (by norm_num) 1 hv₀
      have hEvalCont : Continuous (fun p : HolderProfile L 2 (1 / 2) => liftCircle L p z) := by
        refine Metric.continuous_iff.mpr fun p ε hε => ⟨ε, hε, fun q hq => ?_⟩
        have hLip := (lipschitzWith_holderProfile_eval (L := L) (k := 2) (α := 1 / 2)
          (z : AddCircle L)).dist_le_mul q p
        change dist (liftCircle L q z) (liftCircle L p z) ≤ 1 * dist q p at hLip
        linarith only [hLip, hq]
      exact hEvalCont.continuousAt.comp
        ((S07.Prop01GraphVelocityAnalytic.wallVelCompCLM L (ν := 1 / 2) (by norm_num) (by norm_num) comp_idx).continuous.continuousAt.comp
          (continuous_fst.continuousAt.comp hAna.continuousAt))
    have hFcut_cont : Continuous (fun t : ↥(Ico t₀ b.T₁) => f_cut t.1) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      refine Metric.continuousAt_iff.mpr fun ε hε =>
        ⟨ε / (C_f + 1), by positivity, fun ⟨s, hs⟩ hdist => ?_⟩
      change dist s t < ε / (C_f + 1) at hdist
      rw [Real.dist_eq] at hdist
      change dist (f_cut s) (f_cut t) < ε
      rw [dist_eq_norm]
      calc
        ‖f_cut s - f_cut t‖ ≤ C_f * |s - t| := hLip_f s hs t ht
        _ ≤ (C_f + 1) * |s - t| := by nlinarith only [abs_nonneg (s - t)]
        _ < (C_f + 1) * (ε / (C_f + 1)) := by nlinarith only [hdist, hCf_nn]
        _ = ε := by field_simp [(by positivity : C_f + 1 ≠ 0)]
    have hDiff_eq : ∀ t : ↥(Ico t₀ b.T₁),
        (liftField L (b.u t.1) !₂[liftCircle L (b.h t.1) z, 0, z] -
          liftField L (u_f t.1) !₂[liftCircle L (b.h t.1) z, 0, z]).ofLp comp_idx =
        solVel (h_lh t) z - solVel (f_cut t.1) z := by
      rintro ⟨t, ht⟩
      have ht_life : t ∈ S08.BootstrapContinuation.lifespan (b.T₁ : WithTop ℝ) :=
        ⟨le_trans ht₀.1.le ht.1, WithTop.coe_lt_coe.mpr ht.2⟩
      have hPosB : ∀ y : AddCircle L, 0 < (h_lh ⟨t, ht⟩) y := fun y => by
        rw [h_lh_val ⟨t, ht⟩]
        exact b.hS08Evo.positive t ht_life y
      have hStokesB : ClassicalStokes 1 1 (h_lh ⟨t, ht⟩).val.val (b.u t) (b.π t) := by
        rw [h_lh_val ⟨t, ht⟩]
        exact b.hS08Evo.stokes t ht_life
      have hSolB := hSolVel_eq (h_lh ⟨t, ht⟩) hPosB (b.u t) (b.π t) hStokesB z
      rw [h_lh_val ⟨t, ht⟩] at hSolB
      have hPosF : ∀ y : AddCircle L, 0 < (f_cut t) y := fun y =>
        lt_of_lt_of_le hc_min ((hSpec t ht).2.2.1 y).1
      have hSolF := hSolVel_eq (f_cut t) hPosF (u_f t) (π_f t) (hSpec t ht).2.2.2.2.2.2.2.1 z
      have hAgreeZ : liftCircle L (f_cut t).val.val z = liftCircle L (b.h t) z :=
        (hSpec t ht).2.2.2.2.1 z ⟨by linarith only [hz.1, hδ], by linarith only [hz.2, hδ]⟩
      rw [hAgreeZ] at hSolF
      rw [PiLp.sub_apply, hSolB, hSolF]
    have hComp1 : Continuous (fun t : ↥(Ico t₀ b.T₁) => solVel (h_lh t) z) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      have ht_life : t ∈ S08.BootstrapContinuation.lifespan (b.T₁ : WithTop ℝ) :=
        ⟨le_trans ht₀.1.le ht.1, WithTop.coe_lt_coe.mpr ht.2⟩
      exact (hSolVel_cont fun y => by
        change 0 < (h_lh ⟨t, ht⟩).val.val y
        rw [h_lh_val ⟨t, ht⟩]
        exact b.hS08Evo.positive t ht_life y).comp hH_lh_cont.continuousAt
    have hComp2 : Continuous (fun t : ↥(Ico t₀ b.T₁) => solVel (f_cut t.1) z) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      exact ContinuousAt.comp (g := fun v => solVel v z) (f := fun t : ↥(Ico t₀ b.T₁) => f_cut t.1)
        (hSolVel_cont fun y => lt_of_lt_of_le hc_min ((hSpec t ht).2.2.1 y).1)
        (hFcut_cont.continuousAt (x := ⟨t, ht⟩))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hComp1.sub hComp2).congr fun t => (hDiff_eq t).symm
  have hCont_wr : ∀ z ∈ Icc a_in b_in, ContinuousOn (fun t => w_r t z) (Ico t₀ b.T₁) := fun z hz =>
    (hCont_w_comp 0 z hz).congr fun t ht => ((hSpec t ht).2.2.2.2.2.2.2.2.2.2.1 z).1
  have hCont_wz : ∀ z ∈ Icc a_in b_in, ContinuousOn (fun t => w_z t z) (Ico t₀ b.T₁) := fun z hz =>
    (hCont_w_comp 2 z hz).congr fun t ht => ((hSpec t ht).2.2.2.2.2.2.2.2.2.2.1 z).2
  have hLoc_succ : ∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ → t₂ < b.T₁ →
      ∃ M_loc ≥ 0, ∀ s ∈ Icc t₁ t₂,
        ContDiffOn ℝ (k + 1 : ℕ) (w_r s) (Ioo a_in b_in) ∧
        ContDiffOn ℝ (k + 1 : ℕ) (w_z s) (Ioo a_in b_in) ∧
        ∀ z ∈ Icc a_in b_in,
          |iteratedDeriv (k + 1) (w_r s) z| ≤ M_loc ∧
          |iteratedDeriv (k + 1) (w_z s) z| ≤ M_loc :=
    exterior_local_w_succ_bound setup b hA05 hS07_2 hS07_3 hG_rep hG_ana
      hχ_cd hχ_per hδ ht₀ hc_min hc_le hBu0 hBp0 (by omega) hH_lh_cont h_lh_val
      fun t ht =>
        let s := hSpec t ht
        ⟨s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1,
         s.2.2.2.2.2.2.2.2.2.2.1⟩
  have hG_cd : ∀ t ∈ Ico t₀ b.T₁, ContDiff ℝ (k - 1 : ℕ) (liftCircle L (G (f_cut t)).val) :=
    fun t ht =>
      let s := hSpec t ht
      exterior_local_G_contDiff hA05 hc_min hc_le hBf0 hBu0 hBp0 hk5
        s.2.1 s.2.2.2.2.2.2.1 s.2.2.1 s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.1
        s.2.2.2.2.2.2.2.2.2.1
  refine ⟨δ, K_prof, B_f, M_w, C_f, hδ, hδL_left, hδL_right, hK_comp, hK_band, hBf0, hMw0, hCf_nn,
    f_cut, w_r, w_z, hLip_f, hCont_wr, hCont_wz, hLoc_succ, fun t ht =>
      let s := hSpec t ht
      ⟨s.1, s.2.1, hG_cd t ht, s.2.2.2.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.1,
       s.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end DropFormation.Manuscript.S01.Theorem01ExteriorLocal
