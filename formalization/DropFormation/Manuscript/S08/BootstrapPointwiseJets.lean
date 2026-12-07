import DropFormation.Manuscript.AppF.Lemma02RawChart

/-!
# Pointwise jet constants chosen before the pair and window targets

The relaxed signed and core chart estimates supply the neck target before
any global jet, pair, or window target is chosen. The material improvement
outside the neck uses the initial exterior target and a later age bound.
-/

open Set MeasureTheory

namespace DropFormation.Manuscript.S08.BootstrapPointwiseJets

open AppF.Lemma02RawChart (ProvisionalNeckChart shape_chart_of_provisional_bounds)
open AppF.Lemma02ChartBridge (neck_estimates_of_chart)
open AppF.Lemma03 (jet)

/-- The initial upper scale constant propagated using the provisional
integrals of tension and modulation. -/
noncomputable def neckScaleCoefficient (δ CLambda : ℝ) : ℝ :=
  CLambda * Real.exp ((δ - 1) * (3 / 20) + 1 / 2)

/-- The upper curvature scale on a closed logarithmic-time prefix. -/
theorem neck_scale_upper_on_prefix {m l p M₁ : ℝ → ℝ} {δ χ σ ε CLambda : ℝ}
    (hδ : 1 ≤ δ) (hσ : 0 ≤ σ) (hε : 0 < ε)
    (hm : ∀ t ∈ Icc 0 σ, 0 < m t) (hl : ∀ t ∈ Icc 0 σ, 0 < l t)
    (hmc : ContinuousOn m (Icc 0 σ)) (hlc : ContinuousOn l (Icc 0 σ))
    (hmlog : ∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (m u)) (-χ - p t) t)
    (hllog : ∀ t ∈ Ioo 0 σ,
      HasDerivAt (fun u => Real.log (l u)) (-(δ * χ) - p t - M₁ t) t)
    (hp : IntervalIntegrable p volume 0 σ) (hM₁ : IntervalIntegrable M₁ volume 0 σ)
    (hpBudget : (∫ t in (0 : ℝ)..σ, |p t|) ≤ 3 / 20)
    (hMBudget : (∫ t in (0 : ℝ)..σ, |M₁ t|) ≤ 1 / 2)
    (hInitial : m 0 ^ δ / l 0 ≤ CLambda * ε) :
    m σ ^ δ / l σ ≤ neckScaleCoefficient δ CLambda * ε := by
  have hInitialNonneg : 0 ≤ m 0 ^ δ / l 0 :=
    div_nonneg (Real.rpow_nonneg (hm 0 ⟨le_rfl, hσ⟩).le _) (hl 0 ⟨le_rfl, hσ⟩).le
  exact (AppF.Lemma02.scale_ratio_bounds hσ hδ hε (cLow := 0) le_rfl hm hl
    hmc hlc hmlog hllog hp hM₁ hpBudget hMBudget ⟨by simpa only [zero_mul] using hInitialNonneg,
      hInitial⟩).2

/-- A single neck coefficient for the four unweighted pointwise bounds. -/
noncomputable def neckJetTarget (δ N F Hout : ℝ) : ℝ :=
  N * (max 1 (F * Hout ^ (3 - δ))) ^ (4 : ℕ)

/-- The relaxed core and signed chart bounds give the actual Eulerian
jets, both in the scale `ε H^(3−δ)` of Appendix E and at the neck target
in §8. The witnesses are fixed by the profile, chart targets and initial
upper scale constant. -/
theorem exists_neck_jet_constants {δ ζc xstar V CLambda : ℝ}
    (hδ : 2 < δ) (hδ₃ : δ ≤ 3) (hζc : 0 < ζc) (hζc₁ : ζc ≤ 1)
    (hxstar : 0 ≤ xstar) (hV : 0 ≤ V) (hCLambda : 0 < CLambda) :
    ∃ N F : ℝ, 1 ≤ N ∧ 0 < F ∧
      ∀ (h X ζ : ℝ → ℝ) (neck : Set ℝ) (m l ε : ℝ),
        ContDiff ℝ 4 h → 0 < m → 0 < l → 0 < ε →
        m ^ δ / l ≤ neckScaleCoefficient δ CLambda * ε →
        ProvisionalNeckChart δ hδ ζc xstar V m l h X ζ neck →
        ∀ z ∈ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
          |jet h j z| ≤ (N * F ^ j) * (ε * h z ^ (3 - δ)) ^ j ∧
          ∀ Hout : ℝ, h z ≤ Hout → |jet h j z| ≤ neckJetTarget δ N F Hout * ε ^ j := by
  obtain ⟨D, _, hShapeChart⟩ := shape_chart_of_provisional_bounds δ hδ hζc hζc₁ hxstar hV
  obtain ⟨P, hP, N, hN, hNeck⟩ := neck_estimates_of_chart δ hδ D
  let A := neckScaleCoefficient δ CLambda
  let F := A * P
  have hA : 0 < A := mul_pos hCLambda (Real.exp_pos _)
  have hF : 0 < F := mul_pos hA hP
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  refine ⟨N, F, hN, hF, ?_⟩
  intro h X ζ neck m l ε hh hm hl hε hRatio hChart
  obtain ⟨C⟩ := hShapeChart h X ζ neck m l hChart
  obtain ⟨hShape, hJet⟩ := hNeck h X ζ neck m l hh hm hl C
  intro z hz j hj hj₄
  obtain ⟨hX, hGraph, hGrowth⟩ := hShape z hz
  have hHeight : 0 < h z := by rw [hGraph]; exact mul_pos hm hX
  let W := Real.sqrt (1 + (ζ z) ^ 2)
  have hW : 0 < W := Real.sqrt_pos.mpr (by positivity)
  have hShapeDiv : X z ^ δ / W ≤ P := (div_le_iff₀ hW).2 hGrowth
  have hShapeDiv₀ : 0 ≤ X z ^ δ / W := div_nonneg (Real.rpow_nonneg hX.le _) hW.le
  have hRaw₀ : 0 ≤ h z ^ (3 : ℕ) / (l * W) :=
    div_nonneg (pow_nonneg hHeight.le _) (mul_nonneg hl.le hW.le)
  have hHPow : 0 ≤ h z ^ (3 - δ) := Real.rpow_nonneg hHeight.le _
  have hScale : h z ^ (3 : ℕ) / (l * W) =
      (m ^ δ / l * h z ^ (3 - δ)) * (X z ^ δ / W) := by
    rw [hGraph]
    exact (AppF.Lemma02.neck_scale_identity (δ := δ) hm hX hl hW).2
  have hRaw : h z ^ (3 : ℕ) / (l * W) ≤ F * (ε * h z ^ (3 - δ)) := by
    rw [hScale]
    calc
      _ ≤ (A * ε * h z ^ (3 - δ)) * P :=
        mul_le_mul (mul_le_mul_of_nonneg_right hRatio hHPow) hShapeDiv hShapeDiv₀
          (mul_nonneg (mul_nonneg hA.le hε.le) hHPow)
      _ = _ := by dsimp only [F]; ring
  have hNatural : |jet h j z| ≤ (N * F ^ j) * (ε * h z ^ (3 - δ)) ^ j := by
    calc
      _ ≤ N * (h z ^ (3 : ℕ) / (l * W)) ^ j := hJet z hz j hj hj₄
      _ ≤ N * (F * (ε * h z ^ (3 - δ))) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRaw₀ hRaw j) hN₀
      _ = _ := by rw [mul_pow, mul_assoc]
  refine ⟨hNatural, ?_⟩
  intro Hout hOut
  let Q := F * Hout ^ (3 - δ)
  have hQ₀ : 0 ≤ Q := mul_nonneg hF.le (Real.rpow_nonneg (hHeight.le.trans hOut) _)
  have hPow : h z ^ (3 - δ) ≤ Hout ^ (3 - δ) :=
    Real.rpow_le_rpow hHeight.le hOut (sub_nonneg.mpr hδ₃)
  have hBase : F * (ε * h z ^ (3 - δ)) ≤ Q * ε := by
    calc
      _ ≤ F * (ε * Hout ^ (3 - δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow hε.le) hF.le
      _ = _ := by dsimp only [Q]; ring
  have hQPow : Q ^ j ≤ (max 1 Q) ^ (4 : ℕ) :=
    (pow_le_pow_left₀ hQ₀ (le_max_right 1 Q) j).trans
      (pow_le_pow_right₀ (le_max_left 1 Q) hj₄)
  calc
    _ ≤ N * (F * (ε * h z ^ (3 - δ))) ^ j := by
      simpa only [mul_pow, mul_assoc] using hNatural
    _ ≤ N * (Q * ε) ^ j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hF.le (mul_nonneg hε.le hHPow)) hBase j) hN₀
    _ = (N * Q ^ j) * ε ^ j := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQPow hN₀) (pow_nonneg hε.le _)

/-- One choice of the global pointwise target in §8. -/
noncomputable def globalJetTarget (Bn Bd : ℝ) : ℝ := max Bn (max (Bd + 1) 1)

theorem globalJetTarget_bounds (Bn Bd : ℝ) :
    Bn ≤ globalJetTarget Bn Bd ∧ Bd + 1 ≤ globalJetTarget Bn Bd ∧ 1 ≤ globalJetTarget Bn Bd :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- The pointwise coefficients supplied to the fourth-jet pair estimate.
They depend on the neck estimates and the improved exterior bound. -/
noncomputable def pairJetCoefficient (δ N F c₀ Bd : ℝ) (j : ℕ) : ℝ :=
  max (N * F ^ j) ((Bd + 1) * ((c₀ ^ (3 - δ))⁻¹) ^ j)

theorem pairJetCoefficient_pos {δ N F c₀ Bd : ℝ} (hN : 1 ≤ N) (hF : 0 < F) (j : ℕ) :
    0 < pairJetCoefficient δ N F c₀ Bd j :=
  (mul_pos (zero_lt_one.trans_le hN) (pow_pos hF j)).trans_le (le_max_left _ _)

/-- The undoubled pointwise target on the whole period, together with the
height-weighted coefficients used to choose the pair target. -/
theorem whole_period_jet_bounds {X : Type*} {neck : Set X} {H : X → ℝ}
    {a : ℕ → X → ℝ} {δ N F Hout B Bd c₀ ε : ℝ}
    (hδ₃ : δ ≤ 3) (hε : 0 < ε) (hc₀ : 0 < c₀) (hBd : 0 ≤ Bd)
    (hPositive : ∀ x, 0 < H x)
    (hBn : neckJetTarget δ N F Hout ≤ B) (hExteriorTarget : Bd + 1 ≤ B)
    (hNeck : ∀ x ∈ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      |a j x| ≤ (N * F ^ j) * (ε * H x ^ (3 - δ)) ^ j ∧
      |a j x| ≤ neckJetTarget δ N F Hout * ε ^ j)
    (hOutsideHeight : ∀ x ∉ neck, c₀ ≤ H x)
    (hOutsideJets : ∀ x ∉ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |a j x| ≤ (Bd + 1) * ε ^ j) :
    ∀ x j, 1 ≤ j → j ≤ 4 →
      |a j x| ≤ B * ε ^ j ∧ |a j x| ≤ pairJetCoefficient δ N F c₀ Bd j * (ε * H x ^ (3 - δ)) ^ j := by
  intro x j hj hj₄
  have hεPow : 0 ≤ ε ^ j := pow_nonneg hε.le _
  by_cases h : x ∈ neck
  · obtain ⟨hNatural, hUniform⟩ := hNeck x h j hj hj₄
    have hHPow : 0 ≤ H x ^ (3 - δ) := Real.rpow_nonneg (hPositive x).le _
    exact ⟨hUniform.trans (mul_le_mul_of_nonneg_right hBn hεPow),
      hNatural.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (mul_nonneg hε.le hHPow) _))⟩
  · have hExt := hOutsideJets x h j hj hj₄
    have hC : 0 < c₀ ^ (3 - δ) := Real.rpow_pos_of_pos hc₀ _
    have hHeight : 0 < H x := hc₀.trans_le (hOutsideHeight x h)
    have hHPow : 0 ≤ H x ^ (3 - δ) := Real.rpow_nonneg hHeight.le _
    have hBase : ε ≤ (c₀ ^ (3 - δ))⁻¹ * (ε * H x ^ (3 - δ)) := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hC).2 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hc₀.le (hOutsideHeight x h) (sub_nonneg.mpr hδ₃)) hε.le)
    refine ⟨hExt.trans (mul_le_mul_of_nonneg_right hExteriorTarget hεPow), ?_⟩
    calc
      _ ≤ (Bd + 1) * ε ^ j := hExt
      _ ≤ (Bd + 1) * ((c₀ ^ (3 - δ))⁻¹ * (ε * H x ^ (3 - δ))) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hBase j) (by linarith only [hBd])
      _ = ((Bd + 1) * ((c₀ ^ (3 - δ))⁻¹) ^ j) * (ε * H x ^ (3 - δ)) ^ j :=
        by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg (mul_nonneg hε.le hHPow) _)

end DropFormation.Manuscript.S08.BootstrapPointwiseJets
