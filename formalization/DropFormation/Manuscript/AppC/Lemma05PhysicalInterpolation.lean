import DropFormation.Manuscript.AppC.Lemma04HolderInput
import DropFormation.Manuscript.AppC.Lemma04LineBernstein
import DropFormation.Manuscript.AppC.Lemma04LineReconstruction
import DropFormation.Manuscript.AppC.Lemma05BlockInterpolation
import DropFormation.Manuscript.S07.Lemma03RealLineSynthesis

/-!
# Physical Hölder interpolation in the moving-window argument

Interpolation of the actual line multiplier blocks gives the pointwise
intermediate derivative bounds after their smooth representatives are
summed and identified with the original profile.
-/

namespace DropFormation.Manuscript.AppC.Lemma05PhysicalInterpolation

open Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal FourierTransform SchwartzMap
open AppC.Lemma04DyadicMultiplier AppC.Lemma04HolderInput AppC.Lemma04LineBernstein
  AppC.Lemma04LineReconstruction AppC.Lemma05BlockInterpolation AppD.Lemma01Convolution
open S07.Lemma03DyadicCutoff S07.Lemma03DyadicHolder S07.Lemma03DyadicSum
  S07.Lemma03LineDyadicHolder S07.Lemma03RealLineSynthesis

noncomputable section

private def lineEnlargedDyadicCutoff : ℕ → 𝓢(ℝ, ℂ)
  | 0 => lineEnlargedLowCutoff
  | n + 1 => lineEnlargedHighCutoff ((2 : ℝ) ^ n) (by positivity)

private theorem dyadicCutoff_mul_enlarged (n : ℕ) :
    (lineDyadicCutoff n : ℝ → ℂ) * (lineEnlargedDyadicCutoff n : ℝ → ℂ) =
      (lineDyadicCutoff n : ℝ → ℂ) := by
  funext ξ
  cases n with
  | zero =>
    change (low (ξ / 1) : ℂ) * (low (ξ / 2) : ℂ) = (low (ξ / 1) : ℂ)
    rw [div_one, mul_comm]
    simpa only [mul_one, one_mul] using low_block_enlargement_product (fun _ => 1) ξ
  | succ n =>
    let N : ℝ := (2 : ℝ) ^ n
    change (high (ξ / N) : ℂ) * (enlarged (ξ / N) : ℂ) = (high (ξ / N) : ℂ)
    rw [mul_comm]
    simpa only [mul_one, one_mul] using high_block_enlargement_product (fun _ => 1) N ξ

private theorem cutoffKernelIntegrable (q : 𝓢(ℝ, ℂ)) :
    Integrable (𝓕⁻ (q : ℝ → ℂ)) := by
  rw [← SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ q).integrable

private def physicalBlock (g : LInf) (n : ℕ) : LInf :=
  convolveLInf (𝓕⁻ (lineDyadicCutoff n : ℝ → ℂ))
    (cutoffKernelIntegrable (lineDyadicCutoff n)) g

private def physicalRep (g : LInf) (n : ℕ) : ℝ → ℂ :=
  smoothKernelRep (lineEnlargedDyadicCutoff n) (physicalBlock g n)

private theorem physicalBlock_distribution (g : LInf) (n : ℕ) :
    lineMultiplier (lineDyadicCutoff n) (Lp.toTemperedDistribution g) =
      Lp.toTemperedDistribution (physicalBlock g n) :=
  lineMultiplier_schwartz_eq_convolution (lineDyadicCutoff n) g

private theorem physicalBlock_ae_rep (g : LInf) (n : ℕ) :
    (physicalBlock g n : ℝ → ℂ) =ᵐ[volume] physicalRep g n := by
  apply ae_eq_smoothKernelRep_of_lineMultiplier_fixed
  rw [← physicalBlock_distribution, lineMultiplier_compose
    (lineDyadicCutoff n).hasTemperateGrowth (lineEnlargedDyadicCutoff n).hasTemperateGrowth,
    dyadicCutoff_mul_enlarged]

private theorem physicalRep_contDiff (g : LInf) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalRep g n) :=
  contDiff_convolve_schwartz _ _

private def highJetMass (j : ℕ) : ℝ :=
  ∫ y : ℝ, ‖kernelJet (𝓕⁻ (lineEnlargedHighCutoff 1 one_pos)) j y‖

private def lowJetMass (j : ℕ) : ℝ :=
  ∫ y : ℝ, ‖kernelJet (𝓕⁻ lineEnlargedLowCutoff) j y‖

private theorem highJetMass_nonneg (j : ℕ) : 0 ≤ highJetMass j :=
  integral_nonneg fun _ => norm_nonneg _

private theorem lowJetMass_nonneg (j : ℕ) : 0 ≤ lowJetMass j :=
  integral_nonneg fun _ => norm_nonneg _

private def jetMass (p : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (p + 2), (highJetMass j + lowJetMass j)

private theorem jetMass_pos (p : ℕ) : 0 < jetMass p := by
  unfold jetMass
  linarith only [Finset.sum_nonneg (s := Finset.range (p + 2)) (fun j _ =>
    add_nonneg (highJetMass_nonneg j) (lowJetMass_nonneg j))]

private theorem jetMass_le (p j : ℕ) (hj : j ≤ p + 1) :
    highJetMass j ≤ jetMass p ∧ lowJetMass j ≤ jetMass p := by
  have hs : highJetMass j + lowJetMass j ≤
      ∑ i ∈ Finset.range (p + 2), (highJetMass i + lowJetMass i) :=
    Finset.single_le_sum (fun i _ => add_nonneg (highJetMass_nonneg i) (lowJetMass_nonneg i))
      (Finset.mem_range.mpr (by omega))
  unfold jetMass
  constructor <;> linarith only [hs, highJetMass_nonneg j, lowJetMass_nonneg j]

private theorem complex_iteratedDeriv {f : ℝ → ℝ} {j : ℕ} (hf : ContDiff ℝ 10 f)
    (hj : j ≤ 10) (x : ℝ) :
    iteratedDeriv j (fun y => (f y : ℂ)) x = Complex.ofReal (iteratedDeriv j f x) := by
  have horder : (j : ℕ∞ω) ≤ 10 := by exact_mod_cast hj
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ j (Complex.ofRealCLM ∘ f) x (fun _ => 1) =
    Complex.ofRealCLM (iteratedFDeriv ℝ j f x (fun _ => 1))
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt horder]
  rfl

set_option maxHeartbeats 1500000 in
/-- The compactly supported profiles in the moving-window proof may be
interpolated on the entire line. The hypotheses retain the exact boundedness
and top Hölder increments used by the line Taylor-cancellation argument. -/
theorem exists_physical_holder_interpolation {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ < 1)
    {k : ℕ} (hk₀ : 1 ≤ k) (hk₁ : k ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℝ} {H₄ H₁₀ : ℝ},
      ContDiff ℝ 10 f → 0 ≤ H₄ → 0 ≤ H₁₀ →
      (∀ x, |f x| ≤ H₄) → (∀ x, |f x| ≤ H₁₀) →
      (∀ x y, |iteratedDeriv 4 f x - iteratedDeriv 4 f y| ≤ H₄ * |x - y| ^ σ) →
      (∀ x y, |iteratedDeriv 10 f x - iteratedDeriv 10 f y| ≤ H₁₀ * |x - y| ^ σ) →
      (∀ j ≤ 4 + k, ∀ x, |iteratedDeriv j f x| ≤
        C * (H₄ ^ (1 - (k : ℝ) / 6) * H₁₀ ^ ((k : ℝ) / 6))) ∧
      ∀ x y, |iteratedDeriv (4 + k) f x - iteratedDeriv (4 + k) f y| ≤
        C * (H₄ ^ (1 - (k : ℝ) / 6) * H₁₀ ^ ((k : ℝ) / 6)) * |x - y| ^ σ := by
  let p : ℕ := 4 + k
  let θ : ℝ := (k : ℝ) / 6
  let q : ℝ := (2 : ℝ) ^ (-σ)
  let R : ℝ := (2 : ℝ) ^ (1 - σ)
  let G : ℝ := (1 - q)⁻¹
  let T : ℝ := R / (R - 1) + G
  let M : ℝ := 1 + highKernelMoment (4 + σ) + highKernelMoment (10 + σ)
  let L : ℝ := ∫ x : ℝ, ‖𝓕⁻ (lineLowCutoff : ℝ → ℂ) x‖
  let D : ℝ := M + L
  let J : ℝ := jetMass p
  let F : ℝ := (2 : ℝ) ^ σ * (J * D)
  have hp : p ≤ 10 := by dsimp only [p]; omega
  have hθ₀ : 0 < θ := div_pos (by exact_mod_cast (show 0 < k by omega)) (by norm_num)
  have hθ₁ : θ < 1 := by
    have hk : (k : ℝ) ≤ 5 := by exact_mod_cast hk₁
    dsimp only [θ]
    linarith
  have hq₀ : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hσ)
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hσ₁)
  have hG : 0 < G := inv_pos.mpr (sub_pos.mpr hq₁)
  have hT : G ≤ T := le_add_of_nonneg_left (div_nonneg (by linarith) (by linarith))
  have hM₄ : highKernelMoment (4 + σ) ≤ M := by
    dsimp only [M]
    linarith only [highKernelMoment_nonneg (10 + σ)]
  have hM₁₀ : highKernelMoment (10 + σ) ≤ M := by
    dsimp only [M]
    linarith only [highKernelMoment_nonneg (4 + σ)]
  have hM : 0 < M := by
    dsimp only [M]
    linarith only [highKernelMoment_nonneg (4 + σ), highKernelMoment_nonneg (10 + σ)]
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hD : 0 < D := add_pos_of_pos_of_nonneg hM hL
  have hJ : 0 < J := jetMass_pos p
  have hpow : 0 < (2 : ℝ) ^ σ := Real.rpow_pos_of_pos (by norm_num) _
  have hF : 0 < F := mul_pos hpow (mul_pos hJ hD)
  refine ⟨2 * F * T, mul_pos (mul_pos zero_lt_two hF) (hG.trans_le hT), ?_⟩
  intro f H₄ H₁₀ hf hH₄ hH₁₀ hbounded₄ hbounded₁₀ hholder₄ hholder₁₀
  let A : ℝ := H₄ ^ (1 - θ) * H₁₀ ^ θ
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hH₄ _) (Real.rpow_nonneg hH₁₀ _)
  have hbound (x : ℝ) : |f x| ≤ A := by
    simpa only [Real.one_rpow, one_mul] using weighted_block_le_geometric
      (N := 1) (s₀ := 0) (s₁ := 0) (C₀ := H₄) (C₁ := H₁₀)
      one_pos (abs_nonneg (f x)) hθ₀ hθ₁
      (by simpa only [Real.one_rpow, one_mul] using hbounded₄ x)
      (by simpa only [Real.one_rpow, one_mul] using hbounded₁₀ x)
  let g := realProfileLInf hf.continuous hbound
  let u := physicalRep g
  have hlow : ‖physicalBlock g 0‖ ≤ D * A :=
    (norm_realProfileLowBlock_le hf.continuous hA hbound).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM.le) hA)
  have hmoment :
      (highKernelMoment (4 + σ) * H₄) ^ (1 - θ) *
        (highKernelMoment (10 + σ) * H₁₀) ^ θ ≤ M * A := by
    rw [Real.mul_rpow (highKernelMoment_nonneg _) hH₄,
      Real.mul_rpow (highKernelMoment_nonneg _) hH₁₀]
    calc
      _ = (highKernelMoment (4 + σ) ^ (1 - θ) *
          highKernelMoment (10 + σ) ^ θ) * A := by dsimp only [A]; ring
      _ ≤ (M ^ (1 - θ) * M ^ θ) * A := by
        apply mul_le_mul_of_nonneg_right _ hA
        exact mul_le_mul
          (Real.rpow_le_rpow (highKernelMoment_nonneg _) hM₄ (sub_nonneg.mpr hθ₁.le))
          (Real.rpow_le_rpow (highKernelMoment_nonneg _) hM₁₀ hθ₀.le)
          (Real.rpow_nonneg (highKernelMoment_nonneg _) _) (Real.rpow_nonneg hM.le _)
      _ = _ := by rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_one]
  have hhigh (n : ℕ) :
      ‖physicalBlock g (n + 1)‖ ≤ D * A * ((2 : ℝ) ^ n) ^ (-((p : ℝ) + σ)) := by
    let N : ℝ := (2 : ℝ) ^ n
    have hN : 0 < N := by positivity
    apply norm_LInf_le_of_ae (mul_nonneg (mul_nonneg hD.le hA) (Real.rpow_nonneg hN.le _))
    filter_upwards [realProfileHighBlock_ae hN hf.continuous hbound] with x hx
    have hablock : physicalBlock g (n + 1) x = lineHighBlock N f x := hx
    rw [hablock]
    have hexp : 4 + σ + (k : ℝ) = (p : ℝ) + σ := by dsimp only [p]; push_cast; ring
    have hh := scaled_lineHighBlock_le_interpolated hN hσ.le hk₀ hk₁ hH₄ hH₁₀ hf
      hbounded₄ hbounded₁₀ hholder₄ hholder₁₀ x
    rw [hexp] at hh
    have hhD : N ^ ((p : ℝ) + σ) * ‖lineHighBlock N f x‖ ≤ D * A :=
      (hh.trans hmoment).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hA)
    calc
      _ = (N ^ ((p : ℝ) + σ) * ‖lineHighBlock N f x‖) * N ^ (-((p : ℝ) + σ)) := by
        rw [mul_right_comm, ← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hhD (Real.rpow_nonneg hN.le _)
  have hu (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (u n) := physicalRep_contDiff g n
  have hjetLow (j : ℕ) (hj : j ≤ p + 1) (x : ℝ) :
      ‖iteratedDeriv j (u 0) x‖ ≤ J * D * A := by
    calc
      _ ≤ lowJetMass j * ‖physicalBlock g 0‖ :=
        norm_iteratedDeriv_enlargedLowRep_le _ _ _
      _ ≤ J * (D * A) := mul_le_mul (jetMass_le p j hj).2 hlow
        (norm_nonneg _) hJ.le
      _ = _ := by ring
  have hjetHigh (j : ℕ) (hj : j ≤ p + 1) (n : ℕ) (x : ℝ) :
      ‖iteratedDeriv j (u (n + 1)) x‖ ≤
        J * D * A * ((2 : ℝ) ^ n) ^ ((j : ℝ) - ((p : ℝ) + σ)) := by
    let N : ℝ := (2 : ℝ) ^ n
    have hN : 0 < N := by positivity
    calc
      _ ≤ N ^ j * highJetMass j * ‖physicalBlock g (n + 1)‖ :=
        norm_iteratedDeriv_enlargedHighRep_le _ hN _ _
      _ ≤ N ^ j * J * (D * A * N ^ (-((p : ℝ) + σ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (jetMass_le p j hj).1 (pow_nonneg hN.le _))
          (hhigh n) (norm_nonneg _) (mul_nonneg (pow_nonneg hN.le _) hJ.le)
      _ = (J * D * A) * (N ^ j * N ^ (-((p : ℝ) + σ))) := by ring
      _ = _ := by rw [← Real.rpow_natCast N j, ← Real.rpow_add hN, sub_eq_add_neg]
  have hqShift (n : ℕ) : ((2 : ℝ) ^ n) ^ (-σ) = (2 : ℝ) ^ σ * q ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    change q ^ n = (2 : ℝ) ^ σ * q ^ (n + 1)
    rw [pow_succ, mul_left_comm, show (2 : ℝ) ^ σ * q = 1 by
      dsimp only [q]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero], mul_one]
  have hFsmall : J * D * A ≤ F * A := by
    have hpows : 1 ≤ (2 : ℝ) ^ σ := (Real.one_lt_rpow (by norm_num) hσ).le
    dsimp only [F]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpows (mul_nonneg hJ.le hD.le)) hA
  have hjet (j : ℕ) (hj : j ≤ p) (n : ℕ) (x : ℝ) :
      ‖iteratedDeriv j (u n) x‖ ≤ F * A * q ^ n := by
    cases n with
    | zero => simpa only [pow_zero, mul_one] using
        (hjetLow j (by omega) x).trans hFsmall
    | succ n =>
      have hN : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hjR : (j : ℝ) ≤ (p : ℝ) := by exact_mod_cast hj
      calc
        _ ≤ J * D * A * ((2 : ℝ) ^ n) ^ ((j : ℝ) - ((p : ℝ) + σ)) :=
          hjetHigh j (by omega) n x
        _ ≤ J * D * A * ((2 : ℝ) ^ n) ^ (-σ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hjR]))
          (mul_nonneg (mul_nonneg hJ.le hD.le) hA)
        _ = _ := by rw [hqShift]; dsimp only [F]; ring
  have hslope (n : ℕ) (x : ℝ) :
      ‖iteratedDeriv (p + 1) (u n) x‖ ≤ F * A * q ^ n * (2 : ℝ) ^ n := by
    cases n with
    | zero => simpa only [pow_zero, mul_one] using (hjetLow (p + 1) le_rfl x).trans hFsmall
    | succ n =>
      let N : ℝ := (2 : ℝ) ^ n
      have hN : 0 < N := by positivity
      have hExp : ((p + 1 : ℕ) : ℝ) - ((p : ℝ) + σ) = 1 + -σ := by push_cast; ring
      calc
        _ ≤ J * D * A * N ^ (((p + 1 : ℕ) : ℝ) - ((p : ℝ) + σ)) :=
          hjetHigh (p + 1) le_rfl n x
        _ = F * A * q ^ (n + 1) * N := by
          rw [hExp, Real.rpow_add hN, Real.rpow_one, show N ^ (-σ) = (2 : ℝ) ^ σ * q ^ (n + 1)
            from hqShift n]
          dsimp only [F]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by rw [pow_succ]; change N ≤ N * 2; linarith only [hN])
          (mul_nonneg (mul_nonneg hF.le hA) (pow_nonneg hq₀.le _))
  have hjet' (j : ℕ) (hj : j ≤ p) (n : ℕ) (x : ℝ) :
      ‖iteratedDeriv j (u n) x‖ ≤ (2 * (F * A)) * q ^ n :=
    (hjet j hj n x).trans (mul_le_mul_of_nonneg_right
      (by linarith only [mul_nonneg hF.le hA]) (pow_nonneg hq₀.le _))
  have hinc (n : ℕ) (x y : ℝ) :
      ‖iteratedDeriv p (u n) x - iteratedDeriv p (u n) y‖ ≤
        (2 * (F * A)) * (q ^ n * min 1 ((2 : ℝ) ^ n * |x - y|)) := by
    have hd := (hu n).differentiable_iteratedDeriv p
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top p))
    have hs (z : ℝ) : ‖deriv (iteratedDeriv p (u n)) z‖ ≤ F * A * q ^ n * (2 : ℝ) ^ n := by
      rw [← iteratedDeriv_succ]
      exact hslope n z
    have h := norm_sub_le_dyadic_of_jet_and_slope
      (mul_nonneg (mul_nonneg hF.le hA) (pow_nonneg hq₀.le n))
      (pow_nonneg (by norm_num) n) hd (hjet p le_rfl n) hs x y
    convert h using 1
    ring
  have hSynth := holder_tsum_of_dyadic_jets (k := p) hσ hσ₁
    (by positivity : 0 ≤ 2 * (F * A)) u (fun n => (hu n).of_le (by simp)) hjet' hinc
  have hSum : Summable (fun n : ℕ => F * A * q ^ n) :=
    (summable_geometric_of_lt_one hq₀.le hq₁).mul_left _
  obtain ⟨hMem, hDist⟩ := exists_memLp_tsum_eq_lineDyadic_reconstruction
    (Lp.toTemperedDistribution g) (physicalBlock g) u
    (fun n => (hu n).continuous) hSum
    (fun n x => by simpa only [iteratedDeriv_zero] using hjet 0 (Nat.zero_le _) n x)
    (physicalBlock_ae_rep g) (physicalBlock_distribution g)
  have hLp : hMem.toLp (fun x => ∑' n, u n x) = g :=
    LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
        (μ := (volume : Measure ℝ)) (p := ∞)) hDist
  have hpoint : (fun x => ∑' n, u n x) = fun x => (f x : ℂ) := by
    have hAE := hMem.coeFn_toLp
    rw [hLp] at hAE
    have hAE' : (fun x => ∑' n, u n x) =ᵐ[(volume : Measure ℝ)] fun x => (f x : ℂ) :=
      hAE.symm.trans (realProfileLInf_ae hf.continuous hbound)
    exact Measure.eq_of_ae_eq hAE' hSynth.1.continuous (Complex.continuous_ofReal.comp hf.continuous)
  have hpointBound (j : ℕ) (hj : j ≤ p) (x : ℝ) :
      |iteratedDeriv j f x| ≤ (2 * (F * A)) * G := by
    have h := hSynth.2.1 j hj x
    rw [hpoint, complex_iteratedDeriv hf (hj.trans hp)] at h
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h
  change (∀ j ≤ p, ∀ x, |iteratedDeriv j f x| ≤ (2 * F * T) * A) ∧
    ∀ x y, |iteratedDeriv p f x - iteratedDeriv p f y| ≤ (2 * F * T) * A * |x - y| ^ σ
  refine ⟨?_, ?_⟩
  · intro j hj x
    calc
      _ ≤ (2 * (F * A)) * G := hpointBound j hj x
      _ ≤ (2 * (F * A)) * T := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by ring
  · intro x y
    have h := hSynth.2.2 x y
    rw [hpoint, complex_iteratedDeriv hf hp x, complex_iteratedDeriv hf hp y, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h
    calc
      _ ≤ (2 * (F * A)) * T * |x - y| ^ σ := h
      _ = (2 * F * T) * A * |x - y| ^ σ := by ring

end

end DropFormation.Manuscript.AppC.Lemma05PhysicalInterpolation
