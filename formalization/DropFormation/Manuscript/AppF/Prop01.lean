import DropFormation.Manuscript.AppF.Prop01InitialNeighborhood

/-!
# Proposition F.1

An explicit model at each sufficiently small height gives a nonempty open
set of positive periodic Sobolev data. The jet, scale, and budget constants
are fixed before the two small parameters are chosen.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01

open Set Similarity Prop01Model Prop01InitialTensionOpen
open DropFormation.Manuscript.S03.Prop01 (deltaZero deltaZero_bounds two_lt_deltaZero selectedTension)

/-- The open initial data of Proposition F.1. The positive thresholds
are fixed by the subsequent scalar and bootstrap estimates, and the
forcing coefficient applies to the physical hypotheses of Proposition 6.1. -/
theorem result {L₁ s η dStar μ : ℝ}
    (hL₁ : 0 < L₁) (hs : 23 / 2 < s) (hη : 0 < η) (hdStar : 0 < dStar) (hμ : μ ≤ 1 / 100) :
    ∃ c Bd cLambda CLambda bEnd BEnd : ℝ,
      0 < c ∧ c ≤ 1 ∧ 0 < Bd ∧ 0 < cLambda ∧ 0 < CLambda ∧ 0 < bEnd ∧ 0 < BEnd ∧
      ∀ forcingBound forcingFloor : ℝ, 0 ≤ forcingBound → ∃ CF : ℝ, 0 < CF ∧ forcingFloor ≤ CF ∧
        (let Hout := c + Bd * L₁ / 2 + 1
         UniformInitialForcingCoefficient forcingBound c Hout (L₁ * Hout ^ (2 : ℕ)) CLambda BEnd CF) ∧
        ∀ stage : ℝ, 0 < stage → ∃ mStar > 0,
          ∀ (m : ℝ) (hm : 0 < m), m < mStar → ∃ εStar > 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < εStar →
            let _ : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
            ∃ U : Set (PeriodicSobolev (L₁ / ε) s), IsOpen U ∧ U.Nonempty ∧
              modelSobolev (L := L₁ / ε) hm deltaZero two_lt_deltaZero s ∈ U ∧
              ∃ b d κ : ℝ, 0 < κ ∧ ∀ f ∈ U,
                ∃ p : PositiveInitialNeckClass (L₁ / ε) s c κ (-((L₁ / ε) / 2)) (-b) (-d) d b ((L₁ / ε) / 2),
                  p.val.val = f ∧ ∃ e : ℝ ≃o ℝ,
                    InitialBounds (L₁ := L₁) (modelScalarParameters μ hμ) p e ε Bd CF
                      cLambda CLambda bEnd BEnd η stage dStar := by
  let δ := deltaZero
  let hδ := two_lt_deltaZero
  have hδ₃ : δ < 3 := by dsimp only [δ]; linarith only [deltaZero_bounds.2]
  obtain ⟨c, hc, hc₁, hNeck⟩ := exists_modelLabelNeck δ hδ
  obtain ⟨Bd, hBd, hJets⟩ := modelGraph_strict_initial_jets δ hδ hδ₃ hL₁ (by norm_num : (9 / 2 : ℝ) ≤ 6)
  obtain ⟨cLambda, CLambda, hcLambda, hCLambda, hScale⟩ := model_inverse_neck_scale_bounds δ hδ hL₁
  obtain ⟨bEnd, BEnd, rEnd, hbEnd, hBEnd, hrEnd, hEnd⟩ := exists_modelEndpoint_power_bounds hδ hc
  let Hout := c + Bd * L₁ / 2 + 1
  have hHout : 0 ≤ Hout := by dsimp only [Hout]; positivity
  obtain ⟨rLarge, hrLarge, hLarge⟩ := exists_modelEndpoint_gt δ hδ hc
    (max (Real.exp (3 * δ / 20 + 1)) 8)
  obtain ⟨rQ, hrQ, hQ⟩ := Prop01ModelTension.selected_initialTension_close hη
  refine ⟨c, Bd, cLambda, CLambda, bEnd, BEnd, hc, hc₁, hBd, hcLambda, hCLambda, hbEnd, hBEnd, ?_⟩
  intro forcingBound forcingFloor hForce
  obtain ⟨CF₀, hCF₀, hCFforce⟩ := exists_uniform_initial_forcing_coefficient hForce hc hHout
    (show 0 ≤ L₁ * Hout ^ (2 : ℕ) by positivity) hCLambda hBEnd
  let CF := max CF₀ forcingFloor
  have hCF : 0 < CF := hCF₀.trans_le (le_max_left _ _)
  refine ⟨CF, hCF, le_max_right _ _, hCFforce.mono (le_max_left _ _), ?_⟩
  intro stage hStage
  obtain ⟨rB, hrB, hB⟩ := exists_model_initial_scalar_bounds hμ hc hCF.le hCLambda hdStar
  let mStar := min 1 (min c (min stage (min rEnd (min rLarge (min rQ rB)))))
  have hmStar : 0 < mStar := lt_min zero_lt_one (lt_min hc (lt_min hStage
    (lt_min hrEnd (lt_min hrLarge (lt_min hrQ hrB)))))
  refine ⟨mStar, hmStar, ?_⟩
  intro m hm hmSmall
  change m < min 1 (min c (min stage (min rEnd (min rLarge (min rQ rB))))) at hmSmall
  simp only [lt_min_iff] at hmSmall
  obtain ⟨hm₁, hmc, hmStage, hmEnd, hmLarge, hmQ, hmB⟩ := hmSmall
  refine ⟨1, zero_lt_one, ?_⟩
  intro ε hε hε₁
  let L := L₁ / ε
  let hL : 0 < L := div_pos hL₁ hε
  let _ : Fact (0 < L) := ⟨hL⟩
  let model := modelSobolev (L := L) hm δ hδ s
  let S := volumePeriod L (modelRadius m δ hδ)
  have hS : 0 < S := volumePeriod_pos hL _ (modelRadius_pos hm δ hδ)
  have hRadius : ModelLabelNeck m δ hδ c := hNeck hm hmc
  have hModelScale := hScale hm hm₁.le hε
  have hSI : S⁻¹ ≤ CLambda * ε := by
    have h := hModelScale.2
    rw [neckScale_ratio hS hm] at h
    exact h.le
  have hJ₀ : model ∈ strictInitialJetProfiles L s Bd ε (3 - δ) (9 / 2) := by
    have hRep : model.continuousProfile = modelGraph hL hm δ hδ :=
      continuousProfile_modelSobolev hm δ hδ (by linarith)
    rw [strictInitialJetProfiles, mem_ofPred_eq, hRep]
    exact ⟨fun z => modelGraph_pos hL hm δ hδ (z : AddCircle L),
      fun j hj hj₁ z => hJets m ε hm hm₁.le hε hε₁.le j hj hj₁ z⟩
  have hT₀ : |eulerianTension (modelGraph hL hm δ hδ) - selectedTension| < η / 4 := by
    rw [eulerianTension_modelGraph hL hm hδ]
    exact hQ hm hmQ hS
  have hB₀ : InitialScalarBounds (modelScalarParameters μ hμ) c CF ε S m (neckScale S m δ)
      (modelEndpoint δ c m) 0 dStar := hB hm hmB hS hε hε₁.le hSI
  obtain ⟨U, hU, hU₀, b, d, κ, hκ, hBounds⟩ := exists_open_initialBounds_near_model
    (modelScalarParameters μ hμ) hL₁ hs hε hm hc hBd.le hRadius (hLarge m hm hmLarge)
    hModelScale hEnd (lt_min hmStage hmEnd) hJ₀ hT₀ hB₀
  exact ⟨U, hU, ⟨model, hU₀⟩, hU₀, b, d, κ, hκ, hBounds⟩

end DropFormation.Manuscript.AppF.Prop01
