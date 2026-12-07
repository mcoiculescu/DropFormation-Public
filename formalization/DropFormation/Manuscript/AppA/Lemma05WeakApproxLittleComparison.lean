import DropFormation.Manuscript.AppA.Lemma05WeakApproxCapLittleLimit
import DropFormation.Manuscript.AppA.Lemma05WeakApproxPhysicalLittlePullback
import DropFormation.Manuscript.AppA.Lemma05WeakApproxReference
import DropFormation.Manuscript.AppA.Lemma05WeakApproxWallError

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

open Filter MeasureTheory Metric Set
open Lemma05Statement Lemma05CapHilbert Lemma05ClosedPatchAlgebra Lemma05CurvedFlattening
open Lemma05NormalShear Lemma05HalfSpaceTraction Lemma05WeakApproxCauchy
open scoped ContDiff ENNReal Topology

noncomputable section

set_option maxHeartbeats 15000000 in
/-- Compare the mixed cap approximants on one reference graph for each pair.
The reference may vary with the pair; all geometric bounds are uniform. -/
theorem normalized_wall_patch_weak_little_of_cap_sequence
    (hSequence : NormalizedLittleWallCapSequenceInput) : NormalizedWallPatchWeakLittleInput := by
  intro η β hη hβ₀ hβ₁ k hk r_mid R K hMid hMidR hK
  have hj : max 2 (k + 1) = k + 1 := max_eq_right (by omega)
  obtain ⟨δ, r_core, r_flat, K_ext, hδ, hCore, hFlat, hKext, hSequence⟩ :=
    hSequence η β hη hβ₀ hβ₁ k hk r_mid R K hMid hMidR hK
  let ℓ := min ((R - r_mid) / 2) (min δ (min r_core r_flat))
  have hℓ : 0 < ℓ := lt_min (half_pos (sub_pos.mpr hMidR)) (lt_min hδ (lt_min hCore hFlat))
  have hℓR : ℓ ≤ (R - r_mid) / 2 := min_le_left _ _
  have hℓδ : ℓ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hℓcore : ℓ ≤ r_core := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hℓflat : ℓ ≤ r_flat := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R', t, KT, Kφ, hR', hRℓ, ht, htℓ, hKT, hKφ, hCharts⟩ :=
    exists_cap_comparison_charts hMidR hMid.le hℓ hℓ hβ₀.le hβ₁.le hKext (j := max 2 (k + 1)) (by omega)
  let s := t / 2
  have hs : 0 < s := half_pos ht
  have hst : s < t := half_lt_self ht
  obtain ⟨r_sub, hrsub, hBack⟩ := exists_wallPatch_little_of_flat_limits hMidR hs hδ hβ₀ hβ₁ hK k
  refine ⟨r_sub, hrsub, ?_⟩
  intro a ha haL u G p f Φ d b Bf BΦ Bd Bb Bu Bp Q hSol hu hp hf hΦ hd hb hfL hΦL hdL hbL w hw hwp V
  obtain ⟨B, hB, S, hSδ, hScore, hGraph, ⟨CΦ, Cb, hCΦ, hCb, hVol, hWall⟩, hPair⟩ :=
    hSequence a ha haL u G p f Φ d b Bf BΦ Bd Bb hSol hf hΦ hd hb hfL hΦL hdL hbL w hw hwp
  have hwNorm : ‖w‖ ≤ r_mid := by
    have hproj : Lemma05NormalShear.horizontal (normGraphPoint a w) = w := by
      ext i
      fin_cases i <;> rfl
    rw [← hproj]
    have hHor : Lemma05NormalShear.horizontal = Lemma05CurvedFlattening.horizontalCLM := by
      ext x i
      fin_cases i <;> rfl
    rw [hHor]
    exact ((Lemma05CurvedFlattening.horizontalCLM.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) Lemma05CurvedFlattening.norm_horizontalCLM_le)).trans
        (mem_closedBall_zero_iff.mp hwp)
  have hwcap : Lemma05NormalShear.horizontal S.z₀ ∈ closedBall (0 : Transverse) r_mid := by
    rw [S.wall_parameter, mem_closedBall_zero_iff]; exact hwNorm
  let W := ball w ℓ
  let Flat := ball S.z₀ ℓ ∩ halfSpace
  let Cap := ball S.z₀ S.r_cap ∩ halfSpace
  let Core := ball S.z₀ S.r_core ∩ halfSpace
  let Bigger := ball S.z₀ r_flat ∩ halfSpace
  have hW : IsOpen W := isOpen_ball
  have hWConv : Convex ℝ W := convex_ball _ _
  have hFlatOpen : IsOpen Flat := isOpen_ball.inter isOpen_halfSpace
  have hFlatBounded : Bornology.IsBounded Flat := isBounded_ball.subset inter_subset_left
  have hFlatConv : Convex ℝ Flat := (convex_ball _ _).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).isLinear 0)
  have hW₀ : W ⊆ ball (0 : Transverse) R := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    have hzw : ‖z - w‖ < ℓ := by simpa only [W, mem_ball, dist_eq_norm] using hz
    exact (norm_le_norm_sub_add z w).trans_lt (by linarith [hzw, hℓR, hwNorm, hMidR])
  have hℓcoreS : ℓ ≤ S.r_core := by rwa [hScore]
  have hℓcap : ℓ ≤ S.r_cap := by
    have h := S.core_wall_gap
    have h₁ := S.r_cap_pos
    linarith
  have hFlatCore : Flat ⊆ Core := inter_subset_inter_left _ (ball_subset_ball hℓcoreS)
  have hFlatCap : Flat ⊆ Cap := inter_subset_inter_left _ (ball_subset_ball hℓcap)
  have hFlatBig : Flat ⊆ Bigger := inter_subset_inter_left _ (ball_subset_ball hℓflat)
  have hCapOpen : IsOpen Cap := isOpen_ball.inter isOpen_halfSpace
  have hG1 (n : ℕ) : ContDiff ℝ 1 (S.a_n n) := (S.graph_smooth n).of_le (by simp)
  have hSlope (n : ℕ) : HolderData W (fderiv ℝ (S.a_n n)) k β K_ext := by
    apply Lemma05CurvedFlattening.holderData_graph_slope hW (hG1 n)
    exact Lemma05CurvedFlattening.holderData_restrict hW hW₀ (by simpa only [hj] using hGraph n)
  let eNM : ℕ → ℕ → ℝ := fun n m => 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)
  have hENM (n m : ℕ) : 0 ≤ eNM n m := by dsimp [eNM]; positivity
  have hSlopeDiff (n m : ℕ) : HolderData W (fun w => fderiv ℝ (S.a_n n) w - fderiv ℝ (S.a_n m) w)
      k β (eNM n m) := by
    apply Lemma05CurvedFlattening.holderData_graph_slope_sub hW (hG1 n) (hG1 m)
    exact Lemma05CurvedFlattening.holderData_restrict hW (ball_subset_ball hℓδ)
      (by simpa only [hj, eNM] using (hPair n m).1)
  obtain ⟨Cwall, hCwall, hWallError⟩ := holderData_fixed_reference_normAreaDensity_error
    (U := W) k hWConv hW hβ₀.le hβ₁.le hKext hCb
  obtain ⟨Cvol, hCvol, hVolError⟩ := Lemma05CurvedApriori.raw_jacobian_defect_holder
    (S := Flat) (k := k) (BJ := 1 + K_ext) (BJ0 := 1 + K_ext)
    (BG := B) (Bp := B) (BΦ := CΦ) (BK0 := 1 + K_ext)
    (η := η) hη.le hFlatConv hβ₀.le hβ₁.le (by positivity) (by positivity) hB hB hCΦ (by positivity)
  obtain ⟨Cpull, hCpull, hPullData⟩ := holderData_reference_difference_pullback
    (R := R') hk hβ₀.le hβ₁.le hKT hFlatConv
  have hCompTail (ur : ℕ → Cartesian → Cartesian) (pr : ℕ → Cartesian → ℝ)
      (hReg : ∀ᶠ n in atTop, ur n =ᵐ[volume.restrict (flatCapPatch r_flat)] (fun x => S.u_n n (x + S.z₀)) ∧
        pr n =ᵐ[volume.restrict (flatCapPatch r_flat)] (fun x => S.p_n n (x + S.z₀)) ∧
        HolderData (flatCapPatch r_flat) (ur n) (k + 1) β B ∧ HolderData (flatCapPatch r_flat) (pr n) k β B) :
      CurvedReferenceDifferenceTail η β k (R' / 2) R' (2 * K_ext) Kφ (flatCapPatch t) ur pr := by
    have hRegOpen : IsOpen (flatCapPatch r_flat) := isOpen_halfSpace.inter isOpen_ball
    have hRegBound : Bornology.IsBounded (flatCapPatch r_flat) := isBounded_ball.subset inter_subset_right
    obtain ⟨Nraw, hNraw⟩ := eventually_atTop.mp S.raw_mixed_equation
    obtain ⟨Nrep, hNrep⟩ := eventually_atTop.mp hReg
    let N₀ := max Nraw Nrep
    have hRaw (n : ℕ) (hn : N₀ ≤ n) := hNraw n ((le_max_left _ _).trans hn)
    have hRegAt (n : ℕ) (hn : N₀ ≤ n) := hNrep n ((le_max_right _ _).trans hn)
    let uAbs := fun n z => ur n (z - S.z₀)
    let pAbs := fun n z => pr n (z - S.z₀)
    have hShift := shiftedHalfBall_measurePreserving S.wall_height r_flat
    have hTO : Measure.QuasiMeasurePreserving (fun z : Cartesian => z - S.z₀)
        (volume.restrict Flat) (volume.restrict (flatCapPatch r_flat)) :=
      hShift.quasiMeasurePreserving.mono_left (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hFlatBig le_rfl))
    have hFlat_u (n : ℕ) (hn : N₀ ≤ n) :
        HolderData Flat (uAbs n) (k + 1) β B ∧
          uAbs n =ᵐ[volume.restrict Flat] velocityProjection Cap (S.u_raw n) := by
      obtain ⟨hAe, _, hUH, _⟩ := hRegAt n hn
      refine ⟨Lemma05CurvedFlattening.holderData_restrict hFlatOpen hFlatBig
        (shiftedHalfBall_holderData S.wall_height hUH), ?_⟩
      refine (hTO.ae_eq_comp hAe).mono fun z hz => ?_
      change ur n (z - S.z₀) = S.u_n n (z - S.z₀ + S.z₀) at hz
      change ur n (z - S.z₀) =
        velocityProjection (ball S.z₀ S.r_cap ∩ {x : Cartesian | 0 < x 2}) (S.u_raw n) z
      rw [sub_add_cancel] at hz
      exact hz.trans (congrFun (S.velocity_representation n) z)
    have hFlat_p (n : ℕ) (hn : N₀ ≤ n) :
        HolderData Flat (pAbs n) k β B ∧ pAbs n =ᵐ[volume.restrict Flat] (S.p_raw n : Cartesian → ℝ) := by
      obtain ⟨_, hAe, _, hPH⟩ := hRegAt n hn
      refine ⟨Lemma05CurvedFlattening.holderData_restrict hFlatOpen hFlatBig
        (shiftedHalfBall_holderData S.wall_height hPH), ?_⟩
      refine (hTO.ae_eq_comp hAe).mono fun z hz => ?_
      change pr n (z - S.z₀) = S.p_n n (z - S.z₀ + S.z₀) at hz
      change pr n (z - S.z₀) = _
      simpa only [sub_add_cancel, S.pressure_representation n] using hz
    have hGrad (n : ℕ) (hn : N₀ ≤ n) := capGradient_ae_of_holderRepresentative hFlatOpen hCapOpen
      hFlatCap hFlatBounded (hFlat_u n hn).1 (hFlat_u n hn).2
    have hL2 {F : Type} [NormedAddCommGroup F] {g : ℕ → Cartesian → F}
        {raw : ℕ → Cartesian → F} {lim : Cartesian → F}
        (hMem : ∀ n ≥ N₀, MemLp (g n) 2 (volume.restrict (flatCapPatch r_flat)))
        (hLim : MemLp lim 2 (volume.restrict (flatCapPatch r_flat)))
        (hStrong : Tendsto (fun n => eLpNorm (fun x => raw n x - lim x) 2
          (volume.restrict (flatCapPatch r_flat))) atTop (𝓝 0))
        (hAe : ∀ n ≥ N₀, g n =ᵐ[volume.restrict (flatCapPatch r_flat)] raw n) :
        ∀ ε > 0, ∃ N ≥ N₀, ∀ n ≥ N, ∀ m ≥ N,
          l2Norm Flat (fun z => g n (z - S.z₀) - g m (z - S.z₀)) ≤ ε := by
      let g₀ : ℕ → Cartesian → F := fun n => g (n + N₀)
      have hG (n : ℕ) : MemLp (g₀ n) 2 (volume.restrict (flatCapPatch r_flat)) := hMem _ (by omega)
      have hConv : Tendsto (fun n => eLpNorm (fun x => g₀ n x - lim x) 2
          (volume.restrict (flatCapPatch r_flat))) atTop (𝓝 0) := by
        refine (hStrong.comp (tendsto_add_atTop_nat N₀)).congr fun n => ?_
        exact eLpNorm_congr_ae ((hAe (n + N₀) (by omega)).mono fun x hx => congrArg (fun y => y - lim x) hx.symm)
      intro ε hε
      obtain ⟨M, hM⟩ := Lemma05WeakApproxLimit.l2Norm_cauchy_of_tendsto_eLpNorm
        (flatCapPatch r_flat) g₀ lim hG hLim hConv ε hε
      refine ⟨M + N₀, by omega, fun n hn m hm => ?_⟩
      have hSM : MeasurePreserving (fun z : Cartesian => z - S.z₀) (volume.restrict Flat)
          (volume.restrict (flatCapPatch ℓ)) := shiftedHalfBall_measurePreserving S.wall_height ℓ
      have hSmall : flatCapPatch ℓ ⊆ flatCapPatch r_flat := inter_subset_inter_right _ (ball_subset_ball hℓflat)
      have hC := Lemma05WeakApproxLimit.l2Norm_comp_le_of_measurePreserving hSmall hSM
        ((hMem n (by omega)).sub (hMem m (by omega)))
      have hNM := hM (n - N₀) (by omega) (m - N₀) (by omega)
      have hNM' : l2Norm (flatCapPatch r_flat) (fun x => g n x - g m x) ≤ ε := by
        simpa only [g₀, Nat.sub_add_cancel (show N₀ ≤ n by omega), Nat.sub_add_cancel (show N₀ ≤ m by omega)] using hNM
      exact hC.trans hNM'
    have hL2u := hL2 (fun n hn => memLp_of_holderData hRegOpen hRegBound (hRegAt n hn).2.2.1)
      S.velocity_limit_memLp S.velocity_convergence (fun n hn => (hRegAt n hn).1)
    have hL2p := hL2 (fun n hn => memLp_of_holderData hRegOpen hRegBound (hRegAt n hn).2.2.2)
      S.pressure_limit_memLp S.pressure_convergence (fun n hn => (hRegAt n hn).2.1)
    intro ε hε
    let C := Cpull * (1 + (1 + Cvol) + (1 + Cvol) + 2 * Cwall)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    let q := ε / (4 * (C + 1))
    have hq : 0 < q := div_pos hε (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) (isOpen_Iio.mem_nhds hq))
    obtain ⟨Mu, hMu, hU⟩ := hL2u (ε / 4) (by positivity)
    obtain ⟨Mp, hMp, hP⟩ := hL2p (ε / 4) (by positivity)
    refine ⟨max M (max Mu Mp), fun n hn m hm => ?_⟩
    have hn₀ : N₀ ≤ n := by omega
    have hm₀ : N₀ ≤ m := by omega
    have hRate : eNM n m ≤ 2 * q := by
      have hnq : 1 / ((n : ℝ) + 1) < q := hM n (by omega)
      have hmq : 1 / ((m : ℝ) + 1) < q := hM m (by omega)
      dsimp [eNM]; linarith
    have hCauchyU := hU n (by omega) m (by omega)
    have hCauchyP := hP n (by omega) m (by omega)
    obtain ⟨χ, hχe, hχa, hFit, hTH, hMapT, hMP, hMapφ, hφH, hId⟩ :=
      hCharts S.wall_height (S.graph_smooth m).continuous (hGraph m) hwcap
    let a₀ := S.a_n m
    let wZ := Lemma05NormalShear.horizontal S.z₀
    let Qm := recenteredWallPatch a₀ wZ R'
    let T := recenteredWallUnshear a₀ wZ
    let φ := recenteredWallShear a₀ wZ S.z₀
    change BoundaryChart Qm 0 R' (max 2 (k + 1)) β (2 * K_ext) at χ
    have hCut : Qm ∩ ball 0 R' = Qm := inter_eq_left.mpr (fun _ hy => hy.1)
    have hPoint (y : Transverse) : χ.graphPoint y = normGraphPoint (recenteredWallGraph a₀ wZ) y := by
      rw [BoundaryChart.graphPoint, hχe, hχa, zero_add]
      rfl
    have hWallPair : χ.wallPairing = normWallPairing (recenteredWallGraph a₀ wZ) R' := by
      unfold BoundaryChart.wallPairing BoundaryChart.areaDensity BoundaryChart.wallPatch
      simp only [hPoint, hχa]
      rfl
    have hCoreFit : R' ≤ S.r_core := hRℓ.trans hℓcoreS
    have hFitW : ∀ y ∈ ball (0 : Cartesian) R',
        ‖y‖ + |a₀ (Lemma05NormalShear.horizontal y + wZ) - a₀ wZ| < S.r_core :=
      fun y hy => (hFit y hy).trans_le hℓcoreS
    have hRefn := S.weak_on_reference_chart (m := m) (hRaw n hn₀) hCoreFit hFitW
    have hRefm := S.weak_on_reference_chart (m := m) (hRaw m hm₀) hCoreFit hFitW
    obtain ⟨ΦrawN, drawN, hΦrawN, hdrawN, hSolN⟩ := hRefn
    obtain ⟨ΦrawM, drawM, hΦrawM, hdrawM, hSolM⟩ := hRefm
    let Jn := fun z => fderiv ℝ (unshear (S.a_n n)) (shear (S.a_n n) z)
    let Jm := fun z => fderiv ℝ (unshear a₀) (shear a₀ z)
    let Km := fderiv ℝ (shear a₀)
    let G := fderiv ℝ (uAbs n)
    let bN := wallTraction_on_reference (S.a_n n) a₀ (S.wall_n n)
    let fluxN := fun z => S.flux_n n z + graphChangeFlux η (pAbs n z) (G z)
      (S.flux_n n z) (Jn z) (Jm z) (Km z)
    let dN := fun z => S.div_n n z + (divergenceOf ((G z).comp (Jm z)) - divergenceOf ((G z).comp (Jn z)))
    have hJ := holderData_reference_graph_jacobians (z₀ := S.z₀) hℓ hβ₀.le (hG1 n) (hG1 m)
      (by simpa only [S.wall_parameter] using hSlope n)
      (by simpa only [S.wall_parameter] using hSlope m)
      (by simpa only [S.wall_parameter] using hSlopeDiff n m)
    have hJₙ : HolderData Flat Jn k β (1 + K_ext) :=
      holderData_restrict hFlatOpen inter_subset_left hJ.1
    have hJₘ : HolderData Flat Jm k β (1 + K_ext) :=
      holderData_restrict hFlatOpen inter_subset_left hJ.2.1
    have hKₘ : HolderData Flat Km k β (1 + K_ext) :=
      holderData_restrict hFlatOpen inter_subset_left hJ.2.2.1
    have hJdiff : HolderData Flat (fun z => Jn z - Jm z) k β (eNM n m) :=
      holderData_restrict hFlatOpen inter_subset_left hJ.2.2.2
    have hΦₙ : HolderData Flat (S.flux_n n) k β CΦ :=
      holderData_restrict hFlatOpen (hFlatCore.trans inter_subset_left) (hVol n)
    have hΦₘ : HolderData Flat (S.flux_n m) k β CΦ :=
      holderData_restrict hFlatOpen (hFlatCore.trans inter_subset_left) (hVol m)
    obtain ⟨hFluxDef, hDivDef⟩ := hVolError (hENM n m) (hFlat_p n hn₀).1 (hGrad n hn₀).1
      hΦₙ hJₙ hJₘ hKₘ hJdiff
    have hRegFluxN : HolderData Flat fluxN k β (CΦ + Cvol * eNM n m) :=
      holderData_congr (fun _ _ => rfl) (holderData_add hΦₙ hFluxDef)
    have hFlatQMP : Measure.QuasiMeasurePreserving T (volume.restrict Qm) (volume.restrict Flat) :=
      hMP.quasiMeasurePreserving.mono_right
        (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hMapT.image_subset le_rfl))
    have hSolN' := referenceVolumeData_of_flatRepresentatives hFlatQMP hFlatCap (hGrad n hn₀).2
      (hFlat_p n hn₀).2 hΦrawN hdrawN hSolN
    have hΦrawM' : ΦrawM =ᵐ[volume.restrict Cap] S.flux_n m := by
      filter_upwards [hΦrawM] with z hz
      simpa only [graphChangeFlux, sub_self, ContinuousLinearMap.zero_comp, add_zero] using hz
    have hdrawM' : drawM =ᵐ[volume.restrict Cap] S.div_n m := by
      filter_upwards [hdrawM] with z hz
      simpa only [sub_self, add_zero] using hz
    have hCT : Continuous T := (contDiff_unshear (S.graph_smooth m)).continuous.comp
      (continuous_id.add continuous_const)
    have hbM (z : Transverse) : wallTraction_on_reference a₀ a₀ (S.wall_n m) z = S.wall_n m z := by
      have hpos : 0 < normAreaDensity a₀ z := Real.sqrt_pos.2 (by positivity)
      simp only [wallTraction_on_reference, div_self hpos.ne', one_smul]
    have hSolM' := localWeakSolution_volume_data_ae hSolM Filter.EventuallyEq.rfl
      (hFlatQMP.ae_eq_comp (ae_mono (Measure.restrict_mono hFlatCap le_rfl) hΦrawM'))
      (hFlatQMP.ae_eq_comp (ae_mono (Measure.restrict_mono hFlatCap le_rfl) hdrawM'))
    let ftN := S.vol_force_n n ∘ T
    let ftM := S.vol_force_n m ∘ T
    let BtN := fun y => bN (Lemma05Statement.horizontal y + wZ)
    let BtM := fun y => S.wall_n m (Lemma05Statement.horizontal y + wZ)
    have hBtM : (fun y : Cartesian => wallTraction_on_reference a₀ a₀ (S.wall_n m)
        (Lemma05Statement.horizontal y + wZ)) = BtM :=
      funext fun y => hbM (Lemma05Statement.horizontal y + wZ)
    let gNPhys : Cartesian → Tensor := fun y =>
      (operatorGradientProjection (ball S.z₀ S.r_cap ∩ {x : Cartesian | 0 < x 2}) (S.u_raw n) (T y)).comp
        (fderiv ℝ (unshear a₀) (y + normGraphPoint a₀ wZ))
    let gMPhys : Cartesian → Tensor := fun y =>
      (operatorGradientProjection (ball S.z₀ S.r_cap ∩ {x : Cartesian | 0 < x 2}) (S.u_raw m) (T y)).comp
        (fderiv ℝ (unshear a₀) (y + normGraphPoint a₀ wZ))
    have hSolQₙ : LocalWeakSolution η (Qm ∩ ball 0 R') (ball 0 R') χ.wallPairing
        (velocityProjection Cap (S.u_raw n) ∘ T) gNPhys ((S.p_raw n : Cartesian → ℝ) ∘ T)
        ftN (fluxN ∘ T) (dN ∘ T) BtN := by
      rw [hCut, hWallPair]
      exact hSolN'
    have hSolQₘ : LocalWeakSolution η (Qm ∩ ball 0 R') (ball 0 R') χ.wallPairing
        (velocityProjection Cap (S.u_raw m) ∘ T) gMPhys ((S.p_raw m : Cartesian → ℝ) ∘ T)
        ftM (S.flux_n m ∘ T) (S.div_n m ∘ T) BtM := by
      rw [hCut, hWallPair, ← hBtM]
      exact hSolM'
    let fΔ := fun z => S.vol_force_n n z - S.vol_force_n m z
    let ΦΔ := fun z => fluxN z - S.flux_n m z
    let dΔ := fun z => dN z - S.div_n m z
    let bΔ := fun z => bN z - S.wall_n m z
    have hfDiff : HolderData Flat fΔ (k - 1) β (eNM n m) :=
      holderData_restrict hFlatOpen hFlatCore (hPair n m).2.1
    have hΦDiff₀ := holderData_restrict hFlatOpen hFlatCore (hPair n m).2.2.1
    have hΦDiff : HolderData Flat ΦΔ k β ((1 + Cvol) * eNM n m) := by
      rw [add_mul, one_mul]
      refine holderData_congr (fun z _ => ?_) (holderData_add hΦDiff₀ hFluxDef)
      dsimp only [ΦΔ, fluxN, Pi.add_apply]
      abel
    have hdDiff₀ := holderData_restrict hFlatOpen hFlatCore (hPair n m).2.2.2.1
    have hdDiff : HolderData Flat dΔ k β ((1 + Cvol) * eNM n m) := by
      rw [add_mul, one_mul]
      refine holderData_congr (fun z _ => ?_) (holderData_sub hdDiff₀ hDivDef)
      dsimp only [dΔ, dN, Pi.sub_apply]
      abel
    have hbDiff₀ := holderData_restrict hW (ball_subset_ball hℓcap) (hPair n m).2.2.2.2
    have hbn := holderData_restrict hW (ball_subset_ball hℓcap) (hWall n)
    have hbDiff : HolderData W bΔ k β (Cwall * (eNM n m + eNM n m)) := by
      apply hWallError (hENM n m) (hENM n m) (hSlope n) (hSlope m) hbn
      · exact holderData_congr (fun _ _ => rfl) (hSlopeDiff n m)
      · exact holderData_congr (fun _ _ => rfl) hbDiff₀
    have hMapT' : MapsTo T (Qm ∩ ball 0 R') Flat := by rwa [hCut]
    have hTHk : HolderData (ball (0 : Cartesian) R') T (k + 1) β KT := by
      rw [← hj]
      exact hTH
    have hbDiff' : HolderData (ball wZ ℓ) bΔ k β (Cwall * (eNM n m + eNM n m)) := by
      change HolderData (ball (Lemma05NormalShear.horizontal S.z₀) ℓ) bΔ k β _
      rw [S.wall_parameter]
      exact hbDiff
    obtain ⟨hfC, hΦC, hdC, hbC⟩ := hPullData χ hχe hχa hRℓ hCT hMapT' hTHk hfDiff hΦDiff hdDiff hbDiff'
    have hQOpen : IsOpen (Qm ∩ ball 0 R') := isOpen_boundaryChart χ
    have hQBound : Bornology.IsBounded (Qm ∩ ball 0 R') := isBounded_ball.subset inter_subset_right
    obtain ⟨CΦC, _, hΦComp⟩ := Lemma05WeakApproxLimit.holderData_comp_of_convex_ambient
      (E := Cartesian) (V := Cartesian) k β (4 * KT) hβ₀.le hβ₁.le (by positivity)
    have hTHΦ : HolderData (ball (0 : Cartesian) R') T (max 1 k) β (4 * KT) :=
      holderData_ofLe_convex (convex_ball _ _) (by omega) hβ₀.le hβ₁.le hTHk
    have hMemN : MemLp (fluxN ∘ T) 2 (volume.restrict (Qm ∩ ball 0 R')) :=
      memLp_of_holderData hQOpen hQBound
        (hΦComp hQOpen inter_subset_right (convex_ball _ _) hFlatConv hCT hMapT' hTHΦ hRegFluxN)
    have hMemM : MemLp (S.flux_n m ∘ T) 2 (volume.restrict (Qm ∩ ball 0 R')) :=
      memLp_of_holderData hQOpen hQBound
        (hΦComp hQOpen inter_subset_right (convex_ball _ _) hFlatConv hCT hMapT' hTHΦ hΦₘ)
    have hMFN : MemLp ftN 2 (volume.restrict (Qm ∩ ball 0 R')) :=
      memLp_continuousOn_bounded hQOpen hQBound ((S.force_smooth n).continuous.comp hCT)
    have hMFM : MemLp ftM 2 (volume.restrict (Qm ∩ ball 0 R')) :=
      memLp_continuousOn_bounded hQOpen hQBound ((S.force_smooth m).continuous.comp hCT)
    have hDens {g : Transverse → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (normAreaDensity g) :=
      (continuous_const.add ((hg.continuous_fderiv one_ne_zero).norm.pow 2)).sqrt
    have hDensPos (w : Transverse) : 0 < normAreaDensity a₀ w := Real.sqrt_pos.2 (by positivity)
    have hBt₀ : Continuous (fun y : Cartesian => Lemma05Statement.horizontal y + wZ) := by
      have hc : Continuous (fun y : Cartesian => horizontalCLM y + wZ) :=
        horizontalCLM.continuous.add (continuous_const : Continuous (fun _ : Cartesian => wZ))
      simpa only [horizontalCLM_apply] using hc
    have hBN : Continuous BtN := (((hDens (hG1 n)).div (hDens (hG1 m)) (fun x => (hDensPos x).ne')).smul
      (S.wall_smooth n).continuous).comp hBt₀
    have hBM : Continuous BtM := (S.wall_smooth m).continuous.comp hBt₀
    have hGa : ContDiff ℝ 1 (recenteredWallGraph a₀ wZ) :=
      ((hG1 m).comp (contDiff_id.add contDiff_const)).sub contDiff_const
    have hLin (ψ : Cartesian → Cartesian) (hψ : ContDiff ℝ ∞ ψ) (_ : HasCompactSupport ψ)
        (_ : tsupport ψ ⊆ ball 0 R') : χ.wallPairing (fun x => BtN x - BtM x) ψ =
          χ.wallPairing BtN ψ - χ.wallPairing BtM ψ := by
      rw [hWallPair]
      exact normWallPairing_sub hGa R' hBN hBM hψ.continuous
    have hMp : MeasurePreserving T (volume.restrict (Qm ∩ ball 0 R')) (volume.restrict (T '' Qm)) := by
      rwa [hCut]
    obtain ⟨hWeakDiff, ⟨Bu₀, Bp₀, hUR, hPR⟩, hLu, hLp⟩ :=
      referenceDifference_of_flatRepresentatives χ hFlatOpen hFlatBounded hFlatConv hβ₀.le hβ₁.le
        hKT hCT hMapT' hMapT.image_subset hMp hTHk hSolQₙ hSolQₘ hMFN hMFM hMemN hMemM hLin
        (hFlat_u n hn₀).2 (hFlat_u m hm₀).2 (hFlat_p n hn₀).2 (hFlat_p m hm₀).2
        (holderData_sub (hFlat_u n hn₀).1 (hFlat_u m hm₀).1)
        (holderData_sub (hFlat_p n hn₀).1 (hFlat_p m hm₀).1)
    let uΔ := (fun z => uAbs n z - uAbs m z) ∘ T
    let pΔ := (fun z => pAbs n z - pAbs m z) ∘ T
    let BtΔ := fun y => bΔ (Lemma05Statement.horizontal y + wZ)
    have hφData := holderData_restrict (isOpen_halfSpace.inter isOpen_ball) inter_subset_right hφH
    have hφMaps : MapsTo φ (flatCapPatch t) (Qm ∩ ball 0 (R' / 2)) := by
      intro x hx
      have h := hMapφ hx
      exact ⟨⟨ball_subset_ball (half_le_self hR'.le) h.1, h.2⟩, h.1⟩
    have hId' (x : Cartesian) : T (φ x) = x + S.z₀ := hId x
    refine ⟨Qm, 0, χ, φ, uΔ, pΔ, fΔ ∘ T, ΦΔ ∘ T, dΔ ∘ T, BtΔ,
      Cpull * eNM n m, Cpull * ((1 + Cvol) * eNM n m), Cpull * ((1 + Cvol) * eNM n m),
      Cpull * (Cwall * (eNM n m + eNM n m)), Bu₀, Bp₀, hφMaps, ?_, ?_, ?_,
      hWeakDiff, hUR, hPR, hfC, hΦC, hdC, hbC, ?_⟩
    · rw [← hj]
      exact hφData
    · intro x _
      change ur n (T (φ x) - S.z₀) - ur m (T (φ x) - S.z₀) = _
      rw [hId' x, add_sub_cancel_right]
    · intro x _
      change pr n (T (φ x) - S.z₀) - pr m (T (φ x) - S.z₀) = _
      rw [hId' x, add_sub_cancel_right]
    · have hBudget : C * eNM n m ≤ ε / 2 := by
        calc
          C * eNM n m ≤ C * (2 * q) := mul_le_mul_of_nonneg_left hRate hC
          _ ≤ (C + 1) * (2 * q) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε / 2 := by
            dsimp only [q]
            field_simp
            ring
      have hVolWall : Cpull * eNM n m + Cpull * ((1 + Cvol) * eNM n m) +
          Cpull * ((1 + Cvol) * eNM n m) + Cpull * (Cwall * (eNM n m + eNM n m)) = C * eNM n m := by
        dsimp only [C]; ring
      rw [hVolWall]
      exact (add_le_add (add_le_add hBudget (hLu.trans hCauchyU)) (hLp.trans hCauchyP)).trans (by linarith)
  obtain ⟨ur, pr, Bur, Bpr, hur, hpr, hUr, hPr, hul, hpl⟩ :=
    S.littleLimits_of_comparison hη hβ₀ hβ₁ (half_pos hR') (half_lt_self hR')
      (by positivity : 0 ≤ 2 * K_ext) hKφ hs hst (htℓ.le.trans hℓflat) hCompTail
  have hExtAgree : EqOn S.a_ext a (closedBall (Lemma05NormalShear.horizontal S.z₀) δ) := by
    rw [S.wall_parameter, ← hSδ]
    exact S.graph_agree.mono (closedBall_subset_closedBall (by linarith [S.delta_pos]))
  simpa only [V, S.wall_parameter] using
    hBack S.wall_height S.graph_regularity.continuous ha haL hwcap hExtAgree hu hp hur hpr hUr hPr hul hpl


end

end DropFormation.Manuscript.AppA.Lemma05WeakApprox
