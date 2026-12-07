import DropFormation.Manuscript.AppA.Lemma05WeakApprox
import DropFormation.Manuscript.AppA.Lemma05WeakApproxLimit
import DropFormation.Manuscript.AppA.Lemma05WeakApproxSmoothEstimate
import DropFormation.Manuscript.AppA.Lemma05WeakApproxAssembly

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

open Filter Function MeasureTheory Metric Set TopologicalSpace
open DropFormation
open DropFormation.Manuscript.AppA.Lemma03AffineTransport
open DropFormation.Manuscript.AppA.Lemma03GraphChart
open DropFormation.Manuscript.AppA.Lemma03LocalMollify
open DropFormation.Manuscript.AppA.Lemma03LocalizedDensity
open DropFormation.Manuscript.AppA.Lemma03WeakClosure
open DropFormation.Manuscript.AppA.Lemma03WeakCutoff
open DropFormation.Manuscript.AppA.Lemma03WeakExtension
open DropFormation.Manuscript.AppA.Lemma03WeakUniqueness
open DropFormation.Manuscript.AppA.Lemma05CapCompact
open DropFormation.Manuscript.AppA.Lemma05CapDivergence
open DropFormation.Manuscript.AppA.Lemma05CapFirstKorn
open DropFormation.Manuscript.AppA.Lemma05CapHilbert
open DropFormation.Manuscript.AppA.Lemma05CapMixedSolve
open DropFormation.Manuscript.AppA.Lemma05ChartCovariance
open DropFormation.Manuscript.AppA.Lemma05ChartMixedOperator
open DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
open DropFormation.Manuscript.AppA.Lemma05CurvedFlattening
open DropFormation.Manuscript.AppA.Lemma05Hestenes
open DropFormation.Manuscript.AppA.Lemma05MixedInverse
open DropFormation.Manuscript.AppA.Lemma05NormalShear
open DropFormation.Manuscript.AppA.Lemma05ShiftedWeakForm
open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppA.Lemma05TubeCover
open DropFormation.Manuscript.AppC.Lemma02Stress
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

noncomputable section

private lemma memLp_add_fun {E : Type} [NormedAddCommGroup E] {μ : Measure Cartesian}
    {f g : Cartesian → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun z => f z + g z) 2 μ :=
  hf.add hg

private lemma memLp_sub_fun {E : Type} [NormedAddCommGroup E] {μ : Measure Cartesian}
    {f g : Cartesian → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun z => f z - g z) 2 μ :=
  hf.sub hg


set_option maxHeartbeats 15000000 in
/-- The weak Hölder estimate on a normalized wall patch, obtained by
localization on a fixed flat cap and smooth graph and data approximation. -/
theorem normalized_wall_patch_weak_holder_of_inputs
    (hSmooth : SmoothCapRegularityInput) (hApriori : CurvedAprioriBoundaryHolderInput) :
    NormalizedWallPatchWeakHolderInput := by
  classical
  intro η β hη hβ₀ hβ₁ k r_mid R K hMid hMidR hK
  let j := max 2 (k + 1)
  have hj1 : 1 ≤ j := by dsimp [j]; omega
  have hj2 : 2 ≤ j := le_max_left _ _
  let m := k - 1
  have hmj : max 1 m ≤ j := by dsimp [m, j]; omega
  have hkj : max 1 k ≤ j := by dsimp [j]; omega
  have hku : max 1 (k + 1) ≤ j := by dsimp [j]; omega
  obtain ⟨δ, r_graph, K_ext, hδ, hGraphRad, hGraphRadδ, hKext, hGraph⟩ :=
    exists_uniform_wall_cap_graph hMid hMidR hβ₀ hβ₁.le hK hj1
  let r_cap := min r_graph ((R - r_mid) / 2)
  have hCap : 0 < r_cap := lt_min hGraphRad (half_pos (sub_pos.mpr hMidR))
  have hCapGraph : r_cap ≤ r_graph := min_le_left _ _
  have hCapδ : r_cap ≤ δ := hCapGraph.trans hGraphRadδ
  let r_cut := r_cap / 8
  let r_core := r_cut / 2
  have hCut : 0 < r_cut := by dsimp [r_cut]; positivity
  have hCore : 0 < r_core := half_pos hCut
  have hCutCap : r_cut ≤ r_cap / 2 := by dsimp [r_cut]; linarith
  have hCoreWall : r_core + r_cap / 16 < r_cap := by dsimp [r_core, r_cut]; linarith
  let χ₀ : ContDiffBump (0 : Cartesian) :=
    ⟨r_cut, r_cap / 4, hCut, by dsimp [r_cut]; linarith⟩
  let χ₁ : ContDiffBump (0 : Cartesian) :=
    ⟨r_cap / 2, 3 * r_cap / 4, half_pos hCap, by linarith⟩
  let ψ₀ : ContDiffBump (0 : Transverse) :=
    ⟨r_cut, r_cap / 4, hCut, by dsimp [r_cut]; linarith⟩
  let b₁ : ContDiffBump (0 : ℝ) :=
    ⟨r_cap / 64, r_cap / 32, by positivity, by linarith⟩
  have hχ₀ : χ₀.rOut < r_cap := by change r_cap / 4 < r_cap; linarith
  have hψ₀ : ψ₀.rOut < r_cap := by change r_cap / 4 < r_cap; linarith
  have hb₁ : b₁.rOut < r_cap / 16 := by change r_cap / 32 < r_cap / 16; linarith
  obtain ⟨K_ext_map, hK_ext_map, hCapShear⟩ :=
    exists_wall_cap_shear_map hCap hMid.le hβ₀.le hβ₁.le hK hj1
  obtain ⟨C_com_k, hC_com_k, hCapComK⟩ :=
    Lemma05CurvedFlattening.holderData_comp (E := Cartesian) (V := Cartesian)
      k β (4 * K_ext_map) hβ₀.le hβ₁.le (by positivity)
  obtain ⟨C_com_m, hC_com_m, hCapComM⟩ :=
    Lemma05CurvedFlattening.holderData_comp (E := Cartesian) (V := Cartesian)
      m β (4 * K_ext_map) hβ₀.le hβ₁.le (by positivity)
  obtain ⟨C_VΦ, hC_VΦ, hMΦ⟩ := holder_capData_mollify (F := Tensor) k hCap hCut hCutCap hβ₀ hβ₁ χ₀ hχ₀
  obtain ⟨C_Vf, hC_Vf, hMf⟩ := holder_capData_mollify (F := Cartesian) m hCap hCut hCutCap hβ₀ hβ₁ χ₀ hχ₀
  obtain ⟨C_Vd, hC_Vd, hMd⟩ := holder_capData_mollify (F := ℝ) k hCap hCut hCutCap hβ₀ hβ₁ χ₀ hχ₀
  obtain ⟨C_w, hC_w, hMw⟩ :=
    transverse_mollify (F := Cartesian) (k := k) hCap hβ₀ hβ₁ ψ₀ hψ₀
  obtain ⟨r_sm, K_inv, hSm, hSmCore, hSmRoom, hK_inv, hInv⟩ :=
    exists_cap_approximation_unshear hMidR hMid.le hCore hβ₀.le hβ₁.le hKext hj1
  obtain ⟨C_ik, hC_ik, hInvComK⟩ :=
    Lemma05WeakApproxLimit.holderData_comp_of_convex_ambient (E := Cartesian) (V := Cartesian)
      k β (4 * K_inv) hβ₀.le hβ₁.le (by positivity)
  obtain ⟨C_im, hC_im, hInvComM⟩ :=
    Lemma05WeakApproxLimit.holderData_comp_of_convex_ambient (E := Cartesian) (V := Cartesian)
      m β (4 * K_inv) hβ₀.le hβ₁.le (by positivity)
  let C_f := max 1 (C_im * C_Vf * C_com_m)
  let C_Φ := C_ik * C_VΦ * C_com_k
  let C_d := C_ik * C_Vd * C_com_k
  let D_mult := C_f + C_Φ + C_d + C_w + 2
  have hCf : 0 ≤ C_f := le_trans zero_le_one (le_max_left _ _)
  have hCΦ : 0 ≤ C_Φ := mul_nonneg (mul_nonneg hC_ik hC_VΦ) hC_com_k
  have hCd : 0 ≤ C_d := mul_nonneg (mul_nonneg hC_ik hC_Vd) hC_com_k
  have hD_mult : 0 ≤ D_mult := by dsimp only [D_mult]; positivity
  let r_est := r_sm / 2
  have hEst : 0 < r_est := half_pos hSm
  obtain ⟨C_est, hC_est, hEstimate⟩ :=
    Lemma05WeakApproxSmoothEstimate.smooth_weak_boundary_holder_of_inputs hSmooth hApriori
      η β hη hβ₀ hβ₁ k r_est r_sm (2 * K_ext) hEst (half_lt_self hSm) (by positivity)
  obtain ⟨r_flat, K_fwd, hFlat, hK_fwd, hFwd⟩ :=
    exists_halfBall_shear_into_recentered_chart hMidR hEst hβ₀.le hβ₁.le hKext hj1
  let r_limit := min (r_flat / 2) (r_cut / 2)
  have hLimit : 0 < r_limit := lt_min (half_pos hFlat) (half_pos hCut)
  have hLimitFlat : r_limit < r_flat := (min_le_left _ _).trans_lt (half_lt_self hFlat)
  have hLimitCut : r_limit ≤ r_cut := (min_le_right _ _).trans (half_lt_self hCut).le
  obtain ⟨C_u, hC_u, hLimitU⟩ :=
    Lemma05WeakApproxLimit.halfBall_holderData_of_tendsto_physical_pullbacks (F := Cartesian)
      hLimit hLimitFlat hβ₀ hβ₁ (by positivity : 0 ≤ 4 * K_fwd) (k + 1)
  obtain ⟨C_p, hC_p, hLimitP⟩ :=
    Lemma05WeakApproxLimit.halfBall_holderData_of_tendsto_physical_pullbacks (F := ℝ)
      hLimit hLimitFlat hβ₀ hβ₁ (by positivity : 0 ≤ 4 * K_fwd) k
  obtain ⟨r_sub, K_back, hSub, hK_back, hBack⟩ :=
    exists_wallPatch_unshear_holder hMidR hLimit hδ hβ₀.le hβ₁.le hK hj1
  obtain ⟨C_bu, hC_bu, hBackU⟩ :=
    Lemma05WeakApproxLimit.holderData_comp_of_convex_ambient (E := Cartesian) (V := Cartesian)
      (k + 1) β (4 * K_back) hβ₀.le hβ₁.le (by positivity)
  obtain ⟨C_bp, hC_bp, hBackP⟩ :=
    Lemma05WeakApproxLimit.holderData_comp_of_convex_ambient (E := Cartesian) (V := Cartesian)
      k β (4 * K_back) hβ₀.le hβ₁.le (by positivity)
  let C := max (C_bu * C_u) (C_bp * C_p) * (C_est * D_mult)
  have hC : 0 ≤ C := mul_nonneg
    (le_trans (mul_nonneg hC_bu hC_u) (le_max_left _ _)) (mul_nonneg hC_est hD_mult)
  refine ⟨r_sub, C, hSub, hC, ?_⟩
  intro a ha u G p f Φ d b Bf BΦ Bd Bb Q hSol hf hΦ hd hb w hw hwMid V D_bound
  let D := Bf + BΦ + Bd + Bb + l2Norm Q u + l2Norm Q p
  have hBf : 0 ≤ Bf := by
    cases k with
    | zero => exact hf.1
    | succ _ => exact holderBudget_nonneg hf.choose_spec
  have hBΦ : 0 ≤ BΦ := holderBudget_nonneg hΦ.choose_spec
  have hBd : 0 ≤ Bd := holderBudget_nonneg hd.choose_spec
  have hBb : 0 ≤ Bb := holderBudget_nonneg hb.choose_spec
  have hLu : 0 ≤ l2Norm Q u := ENNReal.toReal_nonneg
  have hLp : 0 ≤ l2Norm Q p := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hD_bound : D_bound = C * D := rfl
  have hQ : IsOpen Q := hΦ.choose.isOpen
  have hQb : Bornology.IsBounded Q := isBounded_ball.subset fun _ hy => hy.1
  have hV : IsOpen V := hQ.inter isOpen_ball
  by_cases hD_zero : D = 0
  · have hu0 : l2Norm Q u = 0 := by dsimp only [D] at hD_zero; linarith
    have hp0 : l2Norm Q p = 0 := by dsimp only [D] at hD_zero; linarith
    obtain ⟨hU0, hUH⟩ := Lemma05WeakApproxLimit.zero_holderRepresentative_of_l2Norm_zero
      hV (show V ⊆ Q from inter_subset_left) hSol.velocity_memLp hu0 (k + 1) β
    obtain ⟨hP0, hPH⟩ := Lemma05WeakApproxLimit.zero_holderRepresentative_of_l2Norm_zero
      hV (show V ⊆ Q from inter_subset_left) hSol.pressure_memLp hp0 k β
    rw [hD_bound, hD_zero, mul_zero]
    exact ⟨0, 0, hU0, hP0, hUH, hPH⟩
  have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD_zero)
  let z₀ := normGraphPoint (fun _ => 0) w
  have hz₀ : z₀ 2 = 0 := rfl
  let w₀ := Lemma05NormalShear.horizontal z₀
  have hw₀_eq : w₀ = w := by ext i; fin_cases i <;> rfl
  have hwNorm : normGraphPoint a w₀ ∈ closedBall (0 : Cartesian) r_mid := hw₀_eq.symm ▸ hwMid
  obtain ⟨a_ext, a_n, hAext, _, hGraphEq, hAn, hAnHold, hAnLim, hFitGraph, hwNormTrans⟩ :=
    hGraph ha hz₀ hwNorm
  have ha₁ : ContDiff ℝ 1 a_ext := hAext.of_le (by exact_mod_cast hj1)
  have ha₂ : ContDiff ℝ 2 a_ext := hAext.of_le (by exact_mod_cast hj2)
  have hAgreeCap : EqOn a_ext a (closedBall w₀ r_cap) :=
    hGraphEq.mono (closedBall_subset_closedBall (by linarith))
  have hWRoom : ‖w₀‖ + r_cap ≤ R := by
    have hw := mem_closedBall_zero_iff.mp hwNormTrans
    have hwCap : r_cap ≤ (R - r_mid) / 2 := min_le_right _ _
    linarith
  have hFitCap : shear a_ext '' closedBall z₀ r_cap ⊆ ball (0 : Cartesian) R :=
    (image_mono (closedBall_subset_closedBall hCapGraph)).trans hFitGraph
  obtain ⟨hShearJets, hShearMap, hShearMP, hWallPatch, hWallEq⟩ :=
    hCapShear hz₀ hAext.continuous ha hWRoom (mem_closedBall_zero_iff.mp hwNorm) hAgreeCap hFitCap
  let U := ball z₀ r_cap ∩ {z : Cartesian | 0 < z 2}
  have hU : IsOpen U := isOpen_ball.inter Lemma05HalfSpaceTraction.isOpen_halfSpace
  have hUb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_left
  have hUC : Convex ℝ U := (convex_ball z₀ r_cap).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).isLinear 0)
  have hMapsCap : MapsTo (shear a_ext) U Q := hShearMap
  have hMapsImg : shear a_ext '' U ⊆ Q := hMapsCap.image_subset
  have hHor_le (z : Cartesian) :
      ‖Lemma05NormalShear.horizontal z - w₀‖ ≤ ‖z - z₀‖ := by
    rw [show w₀ = Lemma05NormalShear.horizontal z₀ from rfl, ← map_sub]
    exact (Lemma05CurvedFlattening.horizontalCLM.le_opNorm (z - z₀)).trans
      (mul_le_of_le_one_left (norm_nonneg _) Lemma05CurvedFlattening.norm_horizontalCLM_le)
  have hHorCap : MapsTo Lemma05NormalShear.horizontal (closedBall z₀ r_cap)
      (closedBall w₀ r_cap) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    exact (hHor_le z).trans hz
  have hHorGraph : MapsTo Lemma05NormalShear.horizontal (closedBall z₀ r_cap)
      (closedBall w₀ δ) := hHorCap.mono_right (closedBall_subset_closedBall hCapδ)
  let b_g := fun w => b (normGraphPoint a_ext w)
  have hb_g : HolderData (ball w₀ r_cap) b_g k β Bb :=
    Lemma05CurvedFlattening.holderData_congr
      (fun w hw => by simp only [Function.comp_apply, b_g, hWallEq hw])
      (Lemma05CurvedFlattening.holderData_restrict isOpen_ball hWallPatch hb)
  let ψ := recenterContDiffBump ψ₀ w₀
  let b_cut := fun w => ψ w • b_g w
  obtain ⟨b_n, hb_n, hb_n_hold, hb_n_lim⟩ := hMw w₀ hb_g
  have hb_cut_cont : Continuous b_cut :=
    (tendstoUniformlyOn_univ.mp hb_n_lim).continuous (Eventually.of_forall fun n => (hb_n n).continuous).frequently
  let χ_rad := recenterContDiffBump χ₀ z₀
  let χ_outer := recenterContDiffBump χ₁ z₀
  have hχ_rad_out : χ_rad.rOut < χ_outer.rIn := by change r_cap / 4 < r_cap / 2; linarith
  have hχ_outer_out : χ_outer.rOut < 7 * r_cap / 8 := by change 3 * r_cap / 4 < 7 * r_cap / 8; linarith
  obtain ⟨ρ, O, hρ, hρc, hρnn, hρzero, hO, hOne, hOU, hρPos⟩ :=
    exists_capShift_halfBall hz₀ hCap
  have hρdisj : ∀ z ∈ U, χ_rad z ≠ 0 → ρ z = 0 := by
    intro z _ hz
    have hs : z ∈ Function.support (χ_rad : Cartesian → ℝ) := hz
    rw [χ_rad.support_eq] at hs
    exact hρzero z (ball_subset_ball (show χ_rad.rOut ≤ r_cap / 2 by change r_cap / 4 ≤ r_cap / 2; linarith) hs)
  let χ_norm : BoundaryChart Q 0 R j β K :=
    ⟨LinearIsometryEquiv.refl ℝ Cartesian, a, ha.choose, ha.choose_spec, by
      rw [inter_eq_left.mpr fun _ hy => hy.1]
      simp [Q]⟩
  have hΦM := memLp_of_holderData hQ hQb hΦ
  have hfM := memLp_of_forceBound hQ hQb hf
  have hdM := memLp_of_holderData hQ hQb hd
  obtain ⟨u₀, p₀, F₀, g₀, d₀, hu_cut, hp_cut, hF₀eq, hg₀eq, hd₀eq, hCutSol⟩ :=
    capCutoffSol_identity hj1 hAext hz₀ hCap hCapδ hGraphEq hFitCap χ_norm rfl rfl
      hSol hΦM hfM hdM hb χ_rad χ_outer hχ_rad_out hχ_outer_out b₁ hb₁ b₁.rIn_pos
      hρ.continuous hρc hρdisj
  let J := fun z => fderiv ℝ (unshear a_ext) (shear a_ext z)
  let E_u := fun z => ((fderiv ℝ χ_rad z).comp (J z)).smulRight (u (shear a_ext z))
  let f_chi := fun z => - ∑ i : Fin 3,
    ((fderiv ℝ χ_rad z) (J z (EuclideanSpace.single i 1))) •
      ((stress η (p (shear a_ext z)) (G (shear a_ext z)) + Φ (shear a_ext z) -
        wallTensorFlat b₁ a_ext b_g z) (EuclideanSpace.single i 1))
  let F_collar := fun z => (2 * η) • strain (E_u z) +
    (χ_rad z • wallTensorFlat b₁ a_ext b_g z - wallTensorFlat b₁ a_ext b_cut z)
  let g_collar := fun z =>
    (χ_rad z • wallForceFlat b₁ a_ext b_g z - wallForceFlat b₁ a_ext b_cut z) + f_chi z
  let d_collar := fun z => divergenceOf (E_u z)
  obtain ⟨hFluxSplit, hForceSplit, hDivSplit, hCollarZero⟩ :=
    capCutoffData_collar_split η b₁ a_ext b_g ψ χ_rad J u f G Φ p d E_u f_chi
      (fun _ => rfl) (fun _ => rfl)
  have hCollars (z : Cartesian) (hz : z ∈ ball z₀ r_cut ∩ {z : Cartesian | 0 < z 2}) :
      F_collar z = 0 ∧ g_collar z = 0 ∧ d_collar z = 0 := by
    refine hCollarZero (S := ball z₀ r_cut ∩ {z : Cartesian | 0 < z 2}) ?_ z hz
    intro y hy
    have hχrad1 : ∀ y ∈ ball z₀ r_cut, χ_rad y = 1 :=
      fun y hy => χ_rad.one_of_mem_closedBall (ball_subset_closedBall hy)
    refine ⟨hχrad1 y hy.1, ?_, ?_⟩
    · have hEv : (fun z => χ_rad z) =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hy.1) hχrad1
      rw [hEv.fderiv_eq]
      simp
    · apply ψ.one_of_mem_closedBall
      rw [mem_closedBall, dist_eq_norm]
      change ‖Lemma05NormalShear.horizontal y - w₀‖ ≤ r_cut
      exact (hHor_le y).trans (by simpa only [dist_eq_norm] using (mem_ball.mp hy.1).le)
  let Φ_s := Φ ∘ shear a_ext
  let f_s := f ∘ shear a_ext
  let d_s := d ∘ shear a_ext
  have hΦ_s_M : MemLp Φ_s 2 (volume.restrict U) :=
    (hΦM.mono_measure (Measure.restrict_mono hMapsImg le_rfl)).comp_measurePreserving hShearMP
  have hf_s_M : MemLp f_s 2 (volume.restrict U) :=
    (hfM.mono_measure (Measure.restrict_mono hMapsImg le_rfl)).comp_measurePreserving hShearMP
  have hd_s_M : MemLp d_s 2 (volume.restrict U) :=
    (hdM.mono_measure (Measure.restrict_mono hMapsImg le_rfl)).comp_measurePreserving hShearMP
  have hχbound : ∀ᵐ z ∂volume.restrict U, ‖χ_rad z‖ ≤ 1 := Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg χ_rad.nonneg]
    exact χ_rad.le_one
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  have hχM : MemLp (χ_rad : Cartesian → ℝ) ⊤ (volume.restrict U) :=
    MemLp.of_bound χ_rad.continuous.aestronglyMeasurable 1 hχbound
  have hΦcut_M : MemLp (fun z => χ_rad z • Φ_s z) 2 (volume.restrict U) := hΦ_s_M.smul hχM
  have hfcut_M : MemLp (fun z => χ_rad z • f_s z) 2 (volume.restrict U) := hf_s_M.smul hχM
  have hdcut_M : MemLp (fun z => χ_rad z * d_s z) 2 (volume.restrict U) := hd_s_M.smul hχM
  have hwTensorM := memLp_wallTensorFlat hCap b₁ ha₁ hb_cut_cont.continuousOn hHor_le
  have hwForceM := memLp_wallForceFlat hCap b₁ ha₁ hb_cut_cont.continuousOn hHor_le
  have hF₀split : (F₀ : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict U]
      fun z => Lemma03PhysicalGradient.cartesianFrobenius
        (- (χ_rad z • Φ_s z) + wallTensorFlat b₁ a_ext b_cut z + F_collar z) := by
    exact hF₀eq.mono fun z hz => hz.trans (congrArg Lemma03PhysicalGradient.cartesianFrobenius (hFluxSplit z))
  have hg₀split : (g₀ : Cartesian → Cartesian) =ᵐ[volume.restrict U]
      fun z => χ_rad z • f_s z + wallForceFlat b₁ a_ext b_cut z + g_collar z :=
    hg₀eq.mono fun z hz => hz.trans (hForceSplit z)
  have hd₀split : (d₀ : Cartesian → ℝ) =ᵐ[volume.restrict U]
      fun z => χ_rad z * d_s z + d_collar z :=
    hd₀eq.mono fun z hz => hz.trans (hDivSplit z)
  have hFcollarM : MemLp F_collar 2 (volume.restrict U) := by
    have hFM₀ := Lemma03PhysicalGradient.cartesianFrobenius.symm.toContinuousLinearMap.comp_memLp'
      (Lp.memLp F₀)
    have hFM : MemLp (fun z => - (χ_rad z • Φ_s z) + wallTensorFlat b₁ a_ext b_cut z + F_collar z)
        2 (volume.restrict U) :=
      hFM₀.ae_eq (hF₀split.mono fun z hz => by change
          Lemma03PhysicalGradient.cartesianFrobenius.symm (F₀ z) = _; rw [hz]; simp)
    exact (memLp_sub_fun hFM (memLp_add_fun hΦcut_M.neg hwTensorM)).ae_eq
      (Eventually.of_forall fun z => by
        change (- (χ_rad z • Φ_s z) + wallTensorFlat b₁ a_ext b_cut z + F_collar z) -
          (- (χ_rad z • Φ_s z) + wallTensorFlat b₁ a_ext b_cut z) = F_collar z
        abel)
  have hgcollarM : MemLp g_collar 2 (volume.restrict U) := by
    exact (memLp_sub_fun ((Lp.memLp g₀).ae_eq hg₀split) (memLp_add_fun hfcut_M hwForceM)).ae_eq
      (Eventually.of_forall fun z => by simp only [add_sub_cancel_left])
  have hdcollarM : MemLp d_collar 2 (volume.restrict U) := by
    exact (memLp_sub_fun ((Lp.memLp d₀).ae_eq hd₀split) hdcut_M).ae_eq
      (Eventually.of_forall fun z => by simp only [add_sub_cancel_left])
  have hShearU := Lemma05CurvedFlattening.holderData_restrict hU
    (show U ⊆ ball z₀ r_cap from inter_subset_left) hShearJets
  have hShearK := Lemma05CurvedFlattening.holderData_ofLe_convex hUC hkj hβ₀.le hβ₁.le hShearU
  have hShearM := Lemma05CurvedFlattening.holderData_ofLe_convex hUC hmj hβ₀.le hβ₁.le hShearU
  have hΦ_s_H := hCapComK hUC hMapsCap hShearK hΦ
  have hd_s_H := hCapComK hUC hMapsCap hShearK hd
  obtain ⟨Φ_n, hΦn, hΦnH, hΦnT⟩ := hMΦ hz₀ hΦ_s_H hFcollarM.neg
    (fun z hz => by change - F_collar z = 0; rw [(hCollars z hz).1, neg_zero])
  obtain ⟨d_n, hdn, hdnH, hdnT⟩ := hMd hz₀ hd_s_H hdcollarM (fun z hz => (hCollars z hz).2.2)
  have hForceApprox : ∃ f_n : ℕ → Cartesian → Cartesian,
      (∀ n, ContDiff ℝ ∞ (f_n n)) ∧
      (∀ n, if k = 0 then ∀ z ∈ ball z₀ r_core, ‖f_n n z‖ ≤ Bf
        else HolderData (ball z₀ r_core) (f_n n) m β (C_Vf * (C_com_m * Bf))) ∧
      Tendsto (fun n => eLpNorm (fun z => f_n n z - (χ_rad z • f_s z + g_collar z)) 2
        (volume.restrict U)) atTop (𝓝 0) := by
    cases k with
    | zero =>
      obtain ⟨_, hMeas, hB⟩ := bounded_force_order_zero_shear hAext.continuous hMapsCap hf.1 hf.2.1 hf.2.2
      obtain ⟨f_n, hf_n, hfBd, hfT⟩ :=
        bounded_capForce_mollify_zero hz₀ hCap hCut hBf hU (show U ⊆ _ from inter_subset_right)
          hMeas hB χ_rad hχ₀ hgcollarM (fun z hz => (hCollars z hz).2.1)
      exact ⟨f_n, hf_n, fun n => by simpa using hfBd n, hfT⟩
    | succ k =>
      have hf_s_H := hCapComM hUC hMapsCap hShearM hf
      obtain ⟨f_n, hf_n, hfH, hfT⟩ :=
        hMf hz₀ hf_s_H hgcollarM (fun z hz => (hCollars z hz).2.1)
      exact ⟨f_n, hf_n, fun n => by simpa using hfH n, hfT⟩
  obtain ⟨f_n, hfn, hfnH, hfnT⟩ := hForceApprox
  have hAnDeriv : TendstoUniformlyOn (fun n => fderiv ℝ (a_n n)) (fderiv ℝ a_ext) atTop
      (closedBall w₀ δ) := by
    let curry1 := continuousMultilinearCurryFin1 ℝ Transverse ℝ
    have hCurry (a : Transverse → ℝ) (z : Transverse) :
        curry1 (iteratedFDeriv ℝ 1 a z) = fderiv ℝ a z := by
      ext y
      simp [curry1, iteratedFDeriv_one_apply]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine (Metric.tendstoUniformlyOn_iff.mp (hAnLim 1 hj1) ε hε).mono fun n hn z hz => ?_
    have hx := hn z hz
    rw [dist_eq_norm] at hx
    rw [dist_eq_norm, ← hCurry a_ext z, ← hCurry (a_n n) z, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hx
  obtain ⟨hWΦLim, hWfLim⟩ :=
    tendstoUniformlyOn_wallLift b₁ (isCompact_closedBall z₀ r_cap) hHorCap ha₁
      hb_cut_cont.continuousOn (hAnDeriv.mono (closedBall_subset_closedBall hCapδ))
      (hb_n_lim.mono (subset_univ _))
  have hWΦnM (n : ℕ) : MemLp (wallTensorFlat b₁ (a_n n) (b_n n)) 2 (volume.restrict U) :=
    memLp_wallTensorFlat hCap b₁ ((hAn n).of_le (by simp)) (hb_n n).continuous.continuousOn hHor_le
  have hWfnM (n : ℕ) : MemLp (wallForceFlat b₁ (a_n n) (b_n n)) 2 (volume.restrict U) :=
    memLp_wallForceFlat hCap b₁ ((hAn n).of_le (by simp)) (hb_n n).continuous.continuousOn hHor_le
  have hWΦT := tendsto_eLpNorm_of_tendstoUniformlyOn hU.measurableSet hUb
    (fun n => (hWΦnM n).aestronglyMeasurable) hwTensorM.aestronglyMeasurable
    (hWΦLim.mono (show U ⊆ closedBall z₀ r_cap from inter_subset_left.trans ball_subset_closedBall))
  have hWfT := tendsto_eLpNorm_of_tendstoUniformlyOn hU.measurableSet hUb
    (fun n => (hWfnM n).aestronglyMeasurable) hwForceM.aestronglyMeasurable
    (hWfLim.mono (show U ⊆ closedBall z₀ r_cap from inter_subset_left.trans ball_subset_closedBall))
  let Φ_lim := fun z => χ_rad z • Φ_s z + (- F_collar z)
  let f_lim := fun z => χ_rad z • f_s z + g_collar z
  let d_lim := fun z => χ_rad z * d_s z + d_collar z
  have hFtarget : (F₀ : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict U]
      fun z => Lemma03PhysicalGradient.cartesianFrobenius (- Φ_lim z + wallTensorFlat b₁ a_ext b_cut z) := by
    exact hF₀split.mono fun z hz => hz.trans (congrArg Lemma03PhysicalGradient.cartesianFrobenius
      (by dsimp only [Φ_lim]; abel))
  have hgtarget : (g₀ : Cartesian → Cartesian) =ᵐ[volume.restrict U]
      fun z => f_lim z + wallForceFlat b₁ a_ext b_cut z :=
    hg₀split.mono fun z hz => hz.trans (by dsimp only [f_lim]; abel)
  obtain ⟨hFconv, hgconv, hdconv⟩ := tendsto_smooth_cap_rhs_of_slot_limits b₁
    (memLp_add_fun hΦcut_M hFcollarM.neg) (memLp_add_fun hfcut_M hgcollarM)
    hwTensorM hwForceM
    (fun n => memLp_continuousOn_bounded hU hUb (hΦn n).continuous)
    (fun n => memLp_continuousOn_bounded hU hUb (hfn n).continuous)
    hWΦnM hWfnM hΦnT hfnT (show Tendsto (fun n => eLpNorm (fun z => d_n n z - d_lim z) 2
      (volume.restrict U)) atTop (𝓝 0) from hdnT)
    hWΦT hWfT hFtarget hgtarget hd₀split
  let g_n : ℕ → Transverse → ℝ := fun n w => a_n n (w + w₀) - a_n n w₀
  let y_n : ℕ → Cartesian := fun n => normGraphPoint (a_n n) w₀
  let Q_n : ℕ → Set Cartesian :=
    fun n => {y | y ∈ ball 0 r_sm ∧ g_n n (Lemma05Statement.horizontal y) < y 2}
  let T_n : ℕ → Cartesian → Cartesian := fun n y => unshear (a_n n) (y + y_n n)
  let U_core := ball z₀ r_core ∩ Lemma05HalfSpaceTraction.halfSpace
  have hInvAll (n : ℕ) :
      (∀ y ∈ ball (0 : Cartesian) r_sm,
        ‖y‖ + |a_n n (Lemma05NormalShear.horizontal y + w₀) - a_n n w₀| < r_core) ∧
      HolderData (ball (0 : Cartesian) r_sm) (T_n n) j β K_inv ∧
        MapsTo (T_n n) (Q_n n) U_core ∧
        MeasurePreserving (T_n n) (volume.restrict (Q_n n)) (volume.restrict (T_n n '' Q_n n)) :=
    hInv hz₀ (hAn n).continuous (hAnHold n) hwNormTrans
  have hCoreCap : r_core < r_cap := by dsimp only [r_core, r_cut]; linarith
  have hρ_core : ∀ z ∈ ball z₀ r_core, ρ z = 0 :=
    fun z hz => hρzero z (ball_subset_ball (by dsimp [r_core, r_cut]; linarith) hz)
  obtain ⟨u_n, p_n, _, hu_n_T, hp_n_T, hPDE⟩ :=
    exists_smooth_mixed_cap_sequence hη hCap hCore hSmCore hCoreWall hz₀ ha₂ hAn
      (fun n => (hInvAll n).1) hAnDeriv b₁ hb₁ hρ.continuous hρc hρnn hρ_core hO hOne hρPos
      hΦn hfn hdn hb_n
      (fun z hz => hHorGraph (ball_subset_closedBall hz.1)) hOU u₀ p₀ F₀ g₀ d₀
      (fun _ _ => hCutSol) hFconv hgconv hdconv
  have hU₀Bound : ‖velocityProjection U u₀‖ ≤ l2Norm Q u := by
    rw [Lp.norm_def]
    exact Lemma05WeakApproxLimit.l2Norm_cutoff_comp_le hMapsImg hShearMP hSol.velocity_memLp hu_cut hχbound
  have hP₀Bound : ‖p₀‖ ≤ l2Norm Q p := by
    rw [Lp.norm_def]
    exact Lemma05WeakApproxLimit.l2Norm_cutoff_comp_le hMapsImg hShearMP hSol.pressure_memLp hp_cut hχbound
  have hPair : ∀ᶠ n in atTop, ‖velocityProjection U (u_n n)‖ + ‖p_n n‖ ≤ 2 * D :=
    Lemma05WeakApproxLimit.eventually_norm_pair_le hu_n_T hp_n_T hDpos
      (by dsimp only [D]; linarith)
  have hChartExists (n : ℕ) : ∃ χ : BoundaryChart (Q_n n) 0 r_sm j β (2 * K_ext),
      χ.e = LinearIsometryEquiv.refl ℝ Cartesian ∧ χ.a = g_n n := by
    have hRoom : ‖w₀‖ + r_sm ≤ R := by
      have hw := mem_closedBall_zero_iff.mp hwNormTrans
      linarith
    exact shiftedGraph_boundaryChart hSm hRoom (hAnHold n)
  choose χ_n hχe hχa using hChartExists
  let u_phys := fun n y => velocityProjection U (u_n n) (T_n n y)
  let p_phys := fun n y => p_n n (T_n n y)
  let G_phys := fun n y => (operatorGradientProjection U (u_n n) (T_n n y)).comp
    (fderiv ℝ (unshear (a_n n)) (y + y_n n))
  let f_phys := fun n y => f_n n (T_n n y)
  let Φ_phys := fun n y => Φ_n n (T_n n y)
  let d_phys := fun n y => d_n n (T_n n y)
  let b_phys := fun n y => b_n n (Lemma05Statement.horizontal y + w₀)
  have hOuterInter (n : ℕ) : Q_n n ∩ ball 0 r_sm = Q_n n := inter_eq_left.mpr fun _ hy => hy.1
  have hQopen (n : ℕ) : IsOpen (Q_n n) := by
    rw [← hOuterInter n]
    exact isOpen_boundaryChart (χ_n n)
  have hTC (n : ℕ) : ContDiff ℝ ∞ (T_n n) :=
    (contDiff_unshear (hAn n)).comp (contDiff_id.add contDiff_const)
  have hGnc (n : ℕ) : ContDiff ℝ ∞ (g_n n) :=
    ((hAn n).comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have hT_n_downgrade (n : ℕ) := (hInvAll n).2.1
  have hCoreSub : U_core ⊆ U := inter_subset_inter_left _ (ball_subset_ball hCoreCap.le)
  have hf_bound (n : ℕ) : ForceBound (Q_n n) β (f_phys n) (C_f * Bf) k := by
    cases k with
    | zero =>
      have hBd : ∀ z ∈ ball z₀ r_core, ‖f_n n z‖ ≤ Bf := by simpa using hfnH n
      have hBase := bounded_force_order_zero_comp (hQopen n).measurableSet hBf (hfn n).continuous
        hBd (hTC n).continuous ((hInvAll n).2.2.1.mono_right inter_subset_left)
      exact ⟨mul_nonneg hCf hBf, hBase.2.1, hBase.2.2.mono fun y hy =>
        hy.trans (by convert mul_le_mul_of_nonneg_right (le_max_left 1 (C_im * C_Vf * C_com_m)) hBf using 1; ring)⟩
    | succ k =>
      have hT := Lemma05CurvedFlattening.holderData_ofLe_convex (convex_ball 0 r_sm) hmj hβ₀.le hβ₁.le
        (hT_n_downgrade n)
      have hB := hInvComM (hQopen n) (show Q_n n ⊆ ball 0 r_sm from fun _ hy => hy.1)
        (convex_ball 0 r_sm) (convex_ball z₀ r_core) (hTC n).continuous
        ((hInvAll n).2.2.1.mono_right inter_subset_left) (hT)
        (by simpa using hfnH n)
      refine Lemma05CurvedFlattening.holderData_mono hB ?_
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hBf
  have hVolumeH (n : ℕ) :
      HolderData (Q_n n) (Φ_phys n) k β (C_Φ * BΦ) ∧
      HolderData (Q_n n) (d_phys n) k β (C_d * Bd) := by
    have hT := Lemma05CurvedFlattening.holderData_ofLe_convex (convex_ball 0 r_sm) hkj hβ₀.le hβ₁.le
      (hT_n_downgrade n)
    have hSubQ : Q_n n ⊆ ball 0 r_sm := fun _ hy => hy.1
    have hSubCore : MapsTo (T_n n) (Q_n n) (ball z₀ r_core) :=
      (hInvAll n).2.2.1.mono_right inter_subset_left
    have hΦ_comp := hInvComK (F := Tensor) (hQopen n) hSubQ (convex_ball 0 r_sm)
      (convex_ball z₀ r_core) (hTC n).continuous hSubCore hT (hΦnH n)
    have hd_comp := hInvComK (F := ℝ) (hQopen n) hSubQ (convex_ball 0 r_sm)
      (convex_ball z₀ r_core) (hTC n).continuous hSubCore hT (hdnH n)
    exact ⟨by simpa only [C_Φ, mul_assoc, Φ_phys, Function.comp_def] using hΦ_comp,
      by simpa only [C_d, mul_assoc, d_phys, Function.comp_def] using hd_comp⟩
  have hGraphPoint (n : ℕ) : (χ_n n).graphPoint = normGraphPoint (g_n n) := by
    funext w
    rw [BoundaryChart.graphPoint, hχe n, hχa n, zero_add]
    rfl
  have hWallPDE (n : ℕ) : (χ_n n).wallPairing = normWallPairing (g_n n) r_sm := by
    unfold BoundaryChart.wallPairing BoundaryChart.areaDensity BoundaryChart.wallPatch
    simp only [hGraphPoint n, hχa n]
    rfl
  have hTraction (n : ℕ) : (LocalChart.boundary (χ_n n)).TractionData (b_phys n) k β (C_w * Bb) := by
    change HolderData (χ_n n).wallPatch (b_phys n ∘ (χ_n n).graphPoint) k β (C_w * Bb)
    have hSub : (χ_n n).wallPatch ⊆ Lemma05CurvedFlattening.translatePreimage w₀ (ball w₀ (r_cap / 4)) := by
      intro w hw
      change w₀ + w ∈ ball w₀ (r_cap / 4)
      have hwBall : w ∈ ball (0 : Transverse) r_sm := hw.1
      have hSmCap : r_sm ≤ r_cap / 4 := hSmCore.trans (by dsimp [r_core, r_cut]; linarith)
      simpa [mem_ball, dist_eq_norm] using ball_subset_ball hSmCap hwBall
    refine Lemma05CurvedFlattening.holderData_congr (fun w _ => ?_)
      (Lemma05CurvedFlattening.holderData_restrict (Lemma05TubeCover.isOpen_wallPatch (χ_n n)) hSub
        (Lemma05CurvedFlattening.holderData_translate w₀ (hb_n_hold n)))
    have hHor : Lemma05Statement.horizontal (normGraphPoint (g_n n) w) = w := by
      ext i
      fin_cases i <;> rfl
    change b_n n (w₀ + w) = b_n n (Lemma05Statement.horizontal ((χ_n n).graphPoint w) + w₀)
    rw [hGraphPoint, hHor, add_comm]
  let B_est := C_est * (D_mult * D)
  have hB_est : 0 ≤ B_est := mul_nonneg hC_est (mul_nonneg hD_mult hD)
  let Q_est : ℕ → Set Cartesian := fun n => Q_n n ∩ ball 0 r_est
  have hPhysicalEst : ∀ᶠ n in atTop, ∃ ur pr,
      ur =ᵐ[volume.restrict (Q_est n)] u_phys n ∧ pr =ᵐ[volume.restrict (Q_est n)] p_phys n ∧
      HolderData (Q_est n) ur (k + 1) β B_est ∧ HolderData (Q_est n) pr k β B_est := by
    filter_upwards [hPDE, hPair] with n hSol_n hPair_n
    have hSol_n' : LocalWeakSolution η (Q_n n ∩ ball 0 r_sm) (ball 0 r_sm) (χ_n n).wallPairing
        (u_phys n) (G_phys n) (p_phys n) (f_phys n) (Φ_phys n) (d_phys n) (b_phys n) := by
      rw [hOuterInter, hWallPDE]
      exact hSol_n
    have hfb := hf_bound n
    have hΦb := (hVolumeH n).1
    have hdb := (hVolumeH n).2
    have hUest : l2Norm (Q_n n) (u_phys n) ≤ ‖velocityProjection U (u_n n)‖ := by
      rw [Lp.norm_def]
      exact Lemma05WeakApproxLimit.l2Norm_comp_le_of_measurePreserving
        ((hInvAll n).2.2.1.image_subset.trans hCoreSub) (hInvAll n).2.2.2
        (Lp.memLp (velocityProjection U (u_n n)))
    have hPest : l2Norm (Q_n n) (p_phys n) ≤ ‖p_n n‖ := by
      rw [Lp.norm_def]
      exact Lemma05WeakApproxLimit.l2Norm_comp_le_of_measurePreserving
        ((hInvAll n).2.2.1.image_subset.trans hCoreSub) (hInvAll n).2.2.2 (Lp.memLp (p_n n))
    obtain ⟨ur, pr, Bu, Bp, hUae, hPae, hUHold, hPHold, hB⟩ :=
      hEstimate (Q_n n) (g_n n) (χ_n n) (u_phys n) (G_phys n) (p_phys n)
        (f_phys n) (Φ_phys n) (d_phys n) (b_phys n)
        (C_f * Bf) (C_Φ * BΦ) (C_d * Bd) (C_w * Bb)
        (hχe n) (hχa n) (hGnc n) hSol_n'
        ((hfn n).comp (hTC n)).contDiffOn ((hΦn n).comp (hTC n)).contDiffOn
        ((hdn n).comp (hTC n)).contDiffOn
        (by
          have hHor : ContDiff ℝ ∞ (fun y : Cartesian => Lemma05Statement.horizontal y + w₀) := by
            simpa only [Lemma05CurvedFlattening.horizontalCLM_apply] using
              (Lemma05CurvedFlattening.horizontalCLM.contDiff.add
                (contDiff_const : ContDiff ℝ ∞ (fun _ : Cartesian => w₀)))
          exact ((hb_n n).comp hHor).contDiffOn)
        (by rwa [hOuterInter n]) (by rwa [hOuterInter n]) (by rwa [hOuterInter n]) (hTraction n)
    rw [hOuterInter] at hB
    have hBu_nn : 0 ≤ Bu := holderBudget_nonneg hUHold.choose_spec
    have hBp_nn : 0 ≤ Bp := holderBudget_nonneg hPHold.choose_spec
    have hDcomp : C_f * Bf + C_Φ * BΦ + C_d * Bd + C_w * Bb +
        l2Norm (Q_n n) (u_phys n) + l2Norm (Q_n n) (p_phys n) ≤ D_mult * D := by
      have h₁ := mul_le_mul_of_nonneg_left (show Bf ≤ D by dsimp only [D]; linarith) hCf
      have h₂ := mul_le_mul_of_nonneg_left (show BΦ ≤ D by dsimp only [D]; linarith) hCΦ
      have h₃ := mul_le_mul_of_nonneg_left (show Bd ≤ D by dsimp only [D]; linarith) hCd
      have h₄ := mul_le_mul_of_nonneg_left (show Bb ≤ D by dsimp only [D]; linarith) hC_w
      calc _ ≤ C_f * D + C_Φ * D + C_d * D + C_w * D + 2 * D := by
                linarith only [h₁, h₂, h₃, h₄, hUest, hPest, hPair_n]
        _ = D_mult * D := by dsimp only [D_mult]; ring
    have hBsum : Bu + Bp ≤ B_est := hB.trans (mul_le_mul_of_nonneg_left hDcomp hC_est)
    exact ⟨ur, pr, hUae, hPae,
      Lemma05CurvedFlattening.holderData_mono hUHold ((le_add_of_nonneg_right hBp_nn).trans hBsum),
      Lemma05CurvedFlattening.holderData_mono hPHold ((le_add_of_nonneg_left hBu_nn).trans hBsum)⟩
  let S := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r_flat
  let W := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r_limit
  let φ_n := fun n z => shear (a_n n) (z + z₀) - y_n n
  have hFwdAll (n : ℕ) :
      HolderData (ball (0 : Cartesian) r_flat) (φ_n n) j β K_fwd ∧ MapsTo (φ_n n) S (Q_est n) ∧
        Measure.QuasiMeasurePreserving (φ_n n) (volume.restrict S) (volume.restrict (Q_est n)) ∧
        (∀ z, T_n n (φ_n n z) = z + z₀) := by
    have hEqQ : Q_est n =
        {y : Cartesian | y ∈ ball 0 r_est ∧ g_n n (Lemma05Statement.horizontal y) < y 2} := by
      ext y
      exact ⟨fun hy => ⟨hy.2, hy.1.2⟩,
        fun hy => ⟨⟨ball_subset_ball (half_lt_self hSm).le hy.1, hy.2⟩, hy.1⟩⟩
    rw [hEqQ]
    exact hFwd hz₀ (hAn n).continuous (hAnHold n) hwNormTrans
  have hShiftSub : (fun z : Cartesian => z + z₀) '' S ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    have hIn : φ_n 0 z ∈ Q_n 0 := ((hFwdAll 0).2.1 hz).1
    have hSub := hCoreSub ((hInvAll 0).2.2.1 hIn)
    rwa [(hFwdAll 0).2.2.2] at hSub
  have hShiftMP : MeasurePreserving (fun z : Cartesian => z + z₀) (volume.restrict S)
      (volume.restrict ((fun z : Cartesian => z + z₀) '' S)) :=
    (measurePreserving_add_right volume z₀).restrict_image_emb
      (Homeomorph.addRight z₀).toMeasurableEquiv.measurableEmbedding S
  let u_flat := fun z => velocityProjection U u₀ (z + z₀)
  let p_flat := fun z => p₀ (z + z₀)
  have hShiftMeasure := Measure.restrict_mono hShiftSub (le_refl (volume : Measure Cartesian))
  have hu_flat : MemLp u_flat 2 (volume.restrict S) :=
    ((Lp.memLp (velocityProjection U u₀)).mono_measure hShiftMeasure).comp_measurePreserving hShiftMP
  have hp_flat : MemLp p_flat 2 (volume.restrict S) :=
    ((Lp.memLp p₀).mono_measure hShiftMeasure).comp_measurePreserving hShiftMP
  have hTFlat {F : Type} [NormedAddCommGroup F] {v_n : ℕ → Lp F 2 (volume.restrict U)}
      {v : Lp F 2 (volume.restrict U)} (hT : Tendsto v_n atTop (𝓝 v)) :
      Tendsto (fun n => eLpNorm (fun z => v_n n (z + z₀) - v (z + z₀)) 2 (volume.restrict S))
        atTop (𝓝 0) := by
    refine (Lemma05WeakApproxLimit.tendsto_eLpNorm_sub_of_tendsto_Lp hShiftMeasure hT).congr fun n => ?_
    have hM := (((Lp.memLp (v_n n)).sub (Lp.memLp v)).mono_measure hShiftMeasure).aestronglyMeasurable
    exact (eLpNorm_comp_measurePreserving hM hShiftMP).symm
  have hu_pull : Tendsto (fun n => eLpNorm (fun z => u_phys n (φ_n n z) - u_flat z) 2
      (volume.restrict S)) atTop (𝓝 0) := by
    refine (hTFlat hu_n_T).congr fun n => eLpNorm_congr_ae ?_
    have hSO : IsOpen S := Lemma05HalfSpaceTraction.isOpen_halfSpace.inter isOpen_ball
    exact (ae_restrict_mem hSO.measurableSet).mono fun z _ => by
      simp only [u_phys, u_flat, (hFwdAll n).2.2.2]
      rfl
  have hp_pull : Tendsto (fun n => eLpNorm (fun z => p_phys n (φ_n n z) - p_flat z) 2
      (volume.restrict S)) atTop (𝓝 0) := by
    refine (hTFlat hp_n_T).congr fun n => eLpNorm_congr_ae ?_
    have hSO : IsOpen S := Lemma05HalfSpaceTraction.isOpen_halfSpace.inter isOpen_ball
    exact (ae_restrict_mem hSO.measurableSet).mono fun z _ => by
      simp only [p_phys, p_flat, (hFwdAll n).2.2.2]
  have hFwdH {t : ℕ} (ht : max 1 t ≤ j) (n : ℕ) : HolderData S (φ_n n) (max 1 t) β (4 * K_fwd) :=
    Lemma05CurvedFlattening.holderData_restrict
      (Lemma05HalfSpaceTraction.isOpen_halfSpace.inter isOpen_ball) inter_subset_right
      (Lemma05CurvedFlattening.holderData_ofLe_convex (convex_ball 0 r_flat) ht hβ₀.le hβ₁.le (hFwdAll n).1)
  obtain ⟨u_rep, hu_rep, hu_repH⟩ := hLimitU
    (Eventually.of_forall fun n => ⟨(hFwdAll n).2.1, hFwdH hku n, (hFwdAll n).2.2.1⟩)
    (hPhysicalEst.mono fun n ⟨ur, _, hu, _, hHU, _⟩ => ⟨ur, hu, hHU⟩) hu_flat hu_pull
  obtain ⟨p_rep, hp_rep, hp_repH⟩ := hLimitP
    (Eventually.of_forall fun n => ⟨(hFwdAll n).2.1, hFwdH hkj n, (hFwdAll n).2.2.1⟩)
    (hPhysicalEst.mono fun n ⟨_, pr, _, hp, _, hHP⟩ => ⟨pr, hp, hHP⟩) hp_flat hp_pull
  let τ : Cartesian → Cartesian := fun y => unshear a_ext y - z₀
  have hBackMatch : (Q ∩ ball (normGraphPoint a w₀) r_sub) = V := by rw [hw₀_eq]
  obtain ⟨hτJ, hτMap, hτMP⟩ := hBack hz₀ hAext.continuous ha hwNormTrans
    (hGraphEq.mono (closedBall_subset_closedBall (by linarith : δ ≤ 2 * δ)))
  rw [hBackMatch] at hτMap hτMP
  have hVball : V ⊆ ball (normGraphPoint a w₀) r_sub := by rw [hw₀_eq]; exact inter_subset_right
  have hτC : Continuous τ := (contDiff_unshear ha₁).continuous.sub continuous_const
  have hWconv : Convex ℝ W := Lemma05CurvedFlattening.convex_flatQ r_limit
  have hUv := hBackU hV hVball (convex_ball _ _) hWconv hτC hτMap
    (Lemma05CurvedFlattening.holderData_ofLe_convex (convex_ball _ _) hku hβ₀.le hβ₁.le hτJ) hu_repH
  have hPv := hBackP hV hVball (convex_ball _ _) hWconv hτC hτMap
    (Lemma05CurvedFlattening.holderData_ofLe_convex (convex_ball _ _) hkj hβ₀.le hβ₁.le hτJ) hp_repH
  have hFlatMap : MapsTo (unshear a_ext) V U := by
    intro y hy
    have hτ := hτMap hy
    have hRad : ‖unshear a_ext y - z₀‖ < r_limit := mem_ball_zero_iff.mp hτ.2
    have hPos : 0 < (unshear a_ext y) 2 := by
      have hPos' : 0 < (τ y) 2 := hτ.1
      simpa only [τ, PiLp.sub_apply, hz₀, sub_zero] using hPos'
    exact ⟨mem_ball.mpr (by rw [dist_eq_norm]; linarith [hLimitCut, hCutCap]), hPos⟩
  have hMPU := measurePreserving_unshear_restrict_image hAext.continuous V
  have hCutOne : EqOn (χ_rad : Cartesian → ℝ) 1 (unshear a_ext '' V) := by
    rintro _ ⟨y, hy, rfl⟩
    apply χ_rad.one_of_mem_closedBall
    have hτ := hτMap hy
    have hRad : ‖unshear a_ext y - z₀‖ < r_limit := mem_ball_zero_iff.mp hτ.2
    rw [mem_closedBall, dist_eq_norm]
    exact hRad.le.trans hLimitCut
  have huCutBack := Lemma05WeakApproxLimit.eventuallyEq_pull_cutoff hFlatMap.image_subset hMPU
    (shear_unshear a_ext) hCutOne hV.measurableSet (mapsTo_image _ _) hu_cut
  have hpCutBack := Lemma05WeakApproxLimit.eventuallyEq_pull_cutoff hFlatMap.image_subset hMPU
    (shear_unshear a_ext) hCutOne hV.measurableSet (mapsTo_image _ _) hp_cut
  have huFlatBack : u_flat ∘ τ =ᵐ[volume.restrict V] u := by
    refine huCutBack.mono fun y hy => ?_
    change velocityProjection U u₀ (unshear a_ext y) = u y at hy
    change velocityProjection U u₀ (unshear a_ext y - z₀ + z₀) = u y
    rwa [sub_add_cancel]
  have hpFlatBack : p_flat ∘ τ =ᵐ[volume.restrict V] p := by
    refine hpCutBack.mono fun y hy => ?_
    change p₀ (unshear a_ext y) = p y at hy
    change p₀ (unshear a_ext y - z₀ + z₀) = p y
    rwa [sub_add_cancel]
  refine ⟨u_rep ∘ τ, p_rep ∘ τ, (hτMP.ae_eq_comp hu_rep).trans huFlatBack,
    (hτMP.ae_eq_comp hp_rep).trans hpFlatBack,
    Lemma05CurvedFlattening.holderData_mono hUv ?_, Lemma05CurvedFlattening.holderData_mono hPv ?_⟩
  · rw [hD_bound]
    calc C_bu * (C_u * B_est) = (C_bu * C_u) * ((C_est * D_mult) * D) := by dsimp only [B_est]; ring
      _ ≤ max (C_bu * C_u) (C_bp * C_p) * ((C_est * D_mult) * D) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = C * D := by dsimp only [C]; ring
  · rw [hD_bound]
    calc C_bp * (C_p * B_est) = (C_bp * C_p) * ((C_est * D_mult) * D) := by dsimp only [B_est]; ring
      _ ≤ max (C_bu * C_u) (C_bp * C_p) * ((C_est * D_mult) * D) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = C * D := by dsimp only [C]; ring

/-- Weak Hölder regularity on the full smaller boundary chart. -/
theorem weak_approx_boundary_holder_of_inputs
    (hSmooth : SmoothCapRegularityInput)
    (hApriori : CurvedAprioriBoundaryHolderInput)
    (hInterior : InteriorWeakHolderInput) :
    Lemma05LittleHolderLocal.BoundaryWeakApproxInput :=
  Lemma05WeakApproxAssembly.weak_approx_boundary_holder_of_wallPatches
    (wall_patch_weak_holder_of_normalized (normalized_wall_patch_weak_holder_of_inputs hSmooth hApriori))
    hInterior

theorem weak_approx_boundary_holder : Lemma05LittleHolderLocal.BoundaryWeakApproxInput :=
  weak_approx_boundary_holder_of_inputs smoothCapRegularity_input
    Lemma05CurvedApriori.curved_apriori_boundary_holder
    Lemma05WeakApproxAssembly.interiorWeakHolder_input

end

end DropFormation.Manuscript.AppA.Lemma05WeakApprox

#print axioms DropFormation.Manuscript.AppA.Lemma05WeakApprox.weak_approx_boundary_holder
