import DropFormation.Manuscript.AppA.Lemma05WeakApprox
import DropFormation.Manuscript.AppA.Lemma05WeakApproxLimit
import DropFormation.Manuscript.AppA.Lemma05WeakApproxSmoothEstimate
import DropFormation.Manuscript.AppA.Lemma05WeakApproxLittleData
import DropFormation.Manuscript.AppA.Lemma05WeakApproxCapSequence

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

/-- Little Hölder graph approximation on the same fitted cap geometry as
weak Hölder approximation. The convergence also controls the full norm. -/
theorem exists_uniform_little_wall_cap_graph
    {R r_mid β K : ℝ} (hMid : 0 < r_mid) (hMidR : r_mid < R)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hK : 0 ≤ K) {j : ℕ} (hj : 1 ≤ j) :
    ∃ δ r_cap K_ext : ℝ, 0 < δ ∧ 0 < r_cap ∧ r_cap ≤ δ ∧ r_cap ≤ 3 ∧ 0 ≤ K_ext ∧
      ∀ {a : Transverse → ℝ}, HolderData (ball (0 : Transverse) R) a j β K →
      LittleData (ball (0 : Transverse) R) a j β →
      ∀ {z₀ : Cartesian}, z₀ 2 = 0 →
      let w₀ := Lemma05NormalShear.horizontal z₀
      normGraphPoint a w₀ ∈ closedBall (0 : Cartesian) r_mid →
      ∃ (a_ext : Transverse → ℝ) (a_n : ℕ → Transverse → ℝ),
        ContDiff ℝ j a_ext ∧ HasCompactSupport a_ext ∧
        EqOn a_ext a (closedBall w₀ (2 * δ)) ∧
        LittleData (ball w₀ δ) a_ext j β ∧
        (∀ n, ContDiff ℝ ∞ (a_n n)) ∧
        (∀ n, HolderData (ball (0 : Transverse) R) (a_n n) j β K_ext) ∧
        (∀ n, HolderData (ball w₀ δ) (fun w => a_ext w - a_n n w) j β
          (1 / ((n : ℝ) + 1))) ∧
        (∀ m ≤ j, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (a_n n))
          (iteratedFDeriv ℝ m a_ext) atTop (closedBall w₀ δ)) ∧
        shear a_ext '' closedBall z₀ r_cap ⊆ ball (0 : Cartesian) R ∧
        w₀ ∈ closedBall (0 : Transverse) r_mid := by
  let ρ := min 3 ((R - r_mid) / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (half_pos (sub_pos.mpr hMidR))
  have hρ₃ : ρ ≤ 3 := min_le_left _ _
  let δ := ρ / 6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let r_control := min ((R - r_mid) / 2) ((R - r_mid) / (2 * (1 + K)))
  have hGeometry : 0 < r_control ∧ r_control ≤ R - r_mid ∧ r_mid + r_control < R ∧
      ∀ (g : Transverse → ℝ) (w₀ : Transverse),
        HolderData (ball (0 : Transverse) R) g j β K →
        w₀ ∈ closedBall (0 : Transverse) r_mid →
        ∀ y ∈ ball (0 : Cartesian) r_control,
          ‖y‖ + |g (Lemma05NormalShear.horizontal y + w₀) - g w₀| < R - r_mid :=
    capChart_smallRadius_lip hj hMidR (sub_pos.mpr hMidR) hK
  let r_cap := min (r_control / 2) δ
  have hCap : 0 < r_cap := lt_min (half_pos hGeometry.1) hδ
  have hCapδ : r_cap ≤ δ := min_le_right _ _
  have hCap₃ : r_cap ≤ 3 := by dsimp only [δ] at hCapδ; linarith
  have hCapControl : r_cap < r_control := (min_le_left _ _).trans_lt (half_lt_self hGeometry.1)
  obtain ⟨K_ext, hKe, hExtension⟩ := Lemma05CurvedApriori.exists_wall_centered_little_graph
    (hMid.trans hMidR) hρ hρ₃ hβ₀ hβ₁ hK j
  refine ⟨δ, r_cap, K_ext, hδ, hCap, hCapδ, hCap₃, hKe, ?_⟩
  intro a ha haL z₀ hz₀ w₀ hw
  have hw₀ : w₀ ∈ closedBall (0 : Transverse) r_mid := by
    have hHoriz : Lemma05NormalShear.horizontal (normGraphPoint a w₀) = w₀ := by
      ext i
      fin_cases i <;> rfl
    rw [mem_closedBall_zero_iff, ← hHoriz]
    exact ((Lemma05CurvedFlattening.horizontalCLM.le_opNorm (normGraphPoint a w₀)).trans
      (mul_le_of_le_one_left (norm_nonneg _) Lemma05CurvedFlattening.norm_horizontalCLM_le)).trans
        (mem_closedBall_zero_iff.mp hw)
  have hWallRoom : ball w₀ ρ ⊆ ball (0 : Transverse) R := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have hwNorm := mem_closedBall_zero_iff.mp hw₀
    have hρ_le : ρ ≤ (R - r_mid) / 2 := min_le_right _ _
    apply mem_ball_zero_iff.mpr
    have hNear : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_le_norm_sub_add _ _
    linarith
  obtain ⟨a_ext, a_n, hExt, hExtCpt, hEq, hExtL, hAn, hAnHold, hAnDiff⟩ :=
    hExtension hWallRoom ha haL
  have hEq' : EqOn a_ext a (closedBall w₀ (2 * δ)) :=
    hEq.mono (closedBall_subset_closedBall (by dsimp [δ]; linarith))
  have hSub : ball w₀ δ ⊆ ball w₀ ρ := ball_subset_ball (by dsimp [δ]; linarith)
  refine ⟨a_ext, a_n, hExt, hExtCpt, hEq',
    Lemma05CurvedFlattening.littleData_restrict isOpen_ball hSub hExtL, hAn, hAnHold,
    fun n => Lemma05CurvedFlattening.holderData_restrict isOpen_ball hSub (hAnDiff n), ?_, ?_, hw₀⟩
  · intro m hm
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hErr : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hε)
    refine hErr.mono fun n hn x hx => ?_
    have hx' : x ∈ ball w₀ ρ := closedBall_subset_ball (by dsimp [δ]; linarith) hx
    obtain ⟨J, hJ⟩ := hAnDiff n
    have hExt_m : ContDiffAt ℝ m a_ext x := hExt.contDiffAt.of_le (by exact_mod_cast hm)
    have hAn_m : ContDiffAt ℝ m (a_n n) x := (hAn n).contDiffAt.of_le (by simp)
    have hSub_m : ContDiffAt ℝ m (fun w => a_ext w - a_n n w) x := hExt_m.sub hAn_m
    have hJet : J.jet m x = iteratedFDeriv ℝ m (fun w => a_ext w - a_n n w) x :=
      (J.agree m hm hx').trans
        (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn hSub_m hx')
    have hz : iteratedFDeriv ℝ m (fun w => a_ext w - a_n n w) x =
        iteratedFDeriv ℝ m a_ext x - iteratedFDeriv ℝ m (a_n n) x :=
      iteratedFDeriv_sub_apply hExt_m hAn_m
    rw [dist_eq_norm, ← hz, ← hJet]
    exact (Lemma05CurvedFlattening.norm_jet_le_of_holderBudget hJ hm (subset_closure hx')).trans_lt hn
  · apply shear_closedBall_subset_of_local_graph_control hz₀ hCapControl hCapδ hw
    · exact hEq'.mono (closedBall_subset_closedBall (by linarith))
    · exact hGeometry.2.2.2 a w₀ ha hw₀

private lemma memLp_cap_add {E : Type} [NormedAddCommGroup E] {μ : Measure Cartesian}
    {f g : Cartesian → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun z => f z + g z) 2 μ := hf.add hg

private lemma forceBound_iff_holderData_of_pos {Q : Set Cartesian} {β B : ℝ}
    {f : Cartesian → Cartesian} {k : ℕ} (hk : 1 ≤ k) :
    ForceBound Q β f B k ↔ HolderData Q f (k - 1) β B := by
  cases k with
  | zero => omega
  | succ k => rfl

private lemma forceLittle_iff_littleData_of_pos {Q : Set Cartesian} {β : ℝ}
    {f : Cartesian → Cartesian} {k : ℕ} (hk : 1 ≤ k) :
    ForceLittle Q β f k ↔ LittleData Q f (k - 1) β := by
  cases k with
  | zero => omega
  | succ k => rfl

set_option maxHeartbeats 15000000 in
/-- Construct exact smooth cap solutions from little Hölder data, with full
Hölder convergence of their chart and data on common inner patches. -/
theorem normalized_little_wall_cap_sequence_of_inputs
    (hSmooth : SmoothCapRegularityInput) (hApriori : CurvedAprioriBoundaryHolderInput) :
    NormalizedLittleWallCapSequenceInput := by
  classical
  intro η β hη hβ₀ hβ₁ k hk r_mid R K hMid hMidR hK
  let j := max 2 (k + 1)
  have hj1 : 1 ≤ j := by dsimp [j]; omega
  have hj2 : 2 ≤ j := le_max_left _ _
  let m := k - 1
  have hmj : max 1 m ≤ j := by dsimp [m, j]; omega
  have hkj : max 1 k ≤ j := by dsimp [j]; omega
  have hku : max 1 (k + 1) ≤ j := by dsimp [j]; omega
  obtain ⟨δ, r_graph, K_ext, hδ, hGraphRad, hGraphRadδ, hGraphRad₃, hKext, hGraph⟩ :=
    exists_uniform_little_wall_cap_graph hMid hMidR hβ₀ hβ₁ hK hj1
  let r_cap := min r_graph ((R - r_mid) / 2)
  have hCap : 0 < r_cap := lt_min hGraphRad (half_pos (sub_pos.mpr hMidR))
  have hCapGraph : r_cap ≤ r_graph := min_le_left _ _
  have hCap₃ : r_cap ≤ 3 := hCapGraph.trans hGraphRad₃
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
  have hψ₀ : ψ₀.rOut ≤ 2 * r_cap / 3 := by change r_cap / 4 ≤ 2 * r_cap / 3; linarith
  have hχ₂ : χ₀.rOut < 2 := by change r_cap / 4 < 2; linarith
  have hb₁ : b₁.rOut < r_cap / 16 := by change r_cap / 32 < r_cap / 16; linarith
  obtain ⟨K_ext_map, hK_ext_map, hCapShear⟩ :=
    exists_wall_cap_shear_map hCap hMid.le hβ₀.le hβ₁.le hK hj1
  obtain ⟨C_com_k, hC_com_k, hCapComK⟩ :=
    Lemma05CurvedFlattening.holderData_comp (E := Cartesian) (V := Cartesian)
      k β (4 * K_ext_map) hβ₀.le hβ₁.le (by positivity)
  obtain ⟨C_com_m, hC_com_m, hCapComM⟩ :=
    Lemma05CurvedFlattening.holderData_comp (E := Cartesian) (V := Cartesian)
      m β (4 * K_ext_map) hβ₀.le hβ₁.le (by positivity)
  obtain ⟨r_sm, K_inv, hSm, hSmCore, hSmRoom, hK_inv, hInv⟩ :=
    exists_cap_approximation_unshear hMidR hMid.le hCore hβ₀.le hβ₁.le hKext hj1
  obtain ⟨C_ik, hC_ik, hInvComK⟩ :=
    Lemma05WeakApproxLimit.holderData_comp_of_convex_ambient (E := Cartesian) (V := Cartesian)
      k β (4 * K_inv) hβ₀.le hβ₁.le (by positivity)
  obtain ⟨C_im, hC_im, hInvComM⟩ :=
    Lemma05WeakApproxLimit.holderData_comp_of_convex_ambient (E := Cartesian) (V := Cartesian)
      m β (4 * K_inv) hβ₀.le hβ₁.le (by positivity)
  let r_est := r_sm / 2
  have hEst : 0 < r_est := half_pos hSm
  obtain ⟨C_est, hC_est, hEstimate⟩ :=
    Lemma05WeakApproxSmoothEstimate.smooth_weak_boundary_holder_of_inputs hSmooth hApriori
      η β hη hβ₀ hβ₁ k r_est r_sm (2 * K_ext) hEst (half_lt_self hSm) (by positivity)
  obtain ⟨r_flat, K_fwd, hFlat, hK_fwd, hFwd⟩ :=
    exists_halfBall_shear_into_recentered_chart hMidR hEst hβ₀.le hβ₁.le hKext hj1
  obtain ⟨C_u, hC_u, hCompU⟩ :=
    Lemma05CurvedFlattening.holderData_comp (E := Cartesian) (V := Cartesian)
      (k + 1) β (4 * K_fwd) hβ₀.le hβ₁.le (by positivity)
  obtain ⟨C_p, hC_p, hCompP⟩ :=
    Lemma05CurvedFlattening.holderData_comp (E := Cartesian) (V := Cartesian)
      k β (4 * K_fwd) hβ₀.le hβ₁.le (by positivity)
  refine ⟨δ, r_core, r_flat, K_ext, hδ, hCore, hFlat, hKext, ?_⟩
  intro a ha haL u G p f Φ d b Bf BΦ Bd Bb Q hSol hf hΦ hd hb hfL hΦL hdL hbL w hw hwMid
  let D := 1 + l2Norm Q u + l2Norm Q p
  have hLu : 0 ≤ l2Norm Q u := ENNReal.toReal_nonneg
  have hLp : 0 ≤ l2Norm Q p := ENNReal.toReal_nonneg
  have hDpos : 0 < D := by dsimp [D]; linarith
  have hQ : IsOpen Q := hΦ.choose.isOpen
  have hQb : Bornology.IsBounded Q := isBounded_ball.subset fun _ hy => hy.1
  let z₀ := normGraphPoint (fun _ => 0) w
  have hz₀ : z₀ 2 = 0 := rfl
  let w₀ := Lemma05NormalShear.horizontal z₀
  have hw₀_eq : w₀ = w := by ext i; fin_cases i <;> rfl
  have hwNorm : normGraphPoint a w₀ ∈ closedBall (0 : Cartesian) r_mid := hw₀_eq.symm ▸ hwMid
  obtain ⟨a_ext, a_n, hAext, _, hGraphEq, hGraphL, hAn, hAnHold, hGraphDiff, hAnLim, hFitGraph, hwNormTrans⟩ :=
    hGraph ha haL hz₀ hwNorm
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
  have hb_g_L : LittleData (ball w₀ r_cap) b_g k β :=
    Lemma05CurvedFlattening.littleData_congr
      (fun w hw => by simp only [Function.comp_apply, b_g, hWallEq hw])
      (Lemma05CurvedFlattening.littleData_restrict isOpen_ball hWallPatch hbL)
  let ψ := recenterContDiffBump ψ₀ w₀
  let b_cut := fun w => ψ w • b_g w
  obtain ⟨C_w, hC_w, b_n, hb_n, hb_n_hold, hb_n_diff, hb_n_lim⟩ :=
    Lemma05CurvedApriori.exists_little_transverse_cutoff_approximation k hCap hCap₃ hβ₀ hβ₁ ψ₀ hψ₀ hb_g hb_g_L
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
    exact (MemLp.sub hFM (MemLp.add hΦcut_M.neg hwTensorM)).ae_eq
      (Eventually.of_forall fun z => by
        change (- (χ_rad z • Φ_s z) + wallTensorFlat b₁ a_ext b_cut z + F_collar z) -
          (- (χ_rad z • Φ_s z) + wallTensorFlat b₁ a_ext b_cut z) = F_collar z
        abel)
  have hgcollarM : MemLp g_collar 2 (volume.restrict U) := by
    exact (MemLp.sub ((Lp.memLp g₀).ae_eq hg₀split) (MemLp.add hfcut_M hwForceM)).ae_eq
      (Eventually.of_forall fun z => by
        change (χ_rad z • f_s z + wallForceFlat b₁ a_ext b_cut z + g_collar z) -
          (χ_rad z • f_s z + wallForceFlat b₁ a_ext b_cut z) = g_collar z
        exact add_sub_cancel_left _ _)
  have hdcollarM : MemLp d_collar 2 (volume.restrict U) := by
    exact (MemLp.sub ((Lp.memLp d₀).ae_eq hd₀split) hdcut_M).ae_eq
      (Eventually.of_forall fun z => by
        change (χ_rad z * d_s z + d_collar z) - χ_rad z * d_s z = d_collar z
        exact add_sub_cancel_left _ _)
  have hShearU := Lemma05CurvedFlattening.holderData_restrict hU
    (show U ⊆ ball z₀ r_cap from inter_subset_left) hShearJets
  have hShearK := Lemma05CurvedFlattening.holderData_ofLe_convex hUC hkj hβ₀.le hβ₁.le hShearU
  have hShearM := Lemma05CurvedFlattening.holderData_ofLe_convex hUC hmj hβ₀.le hβ₁.le hShearU
  have hΦ_s_H := hCapComK hUC hMapsCap hShearK hΦ
  have hd_s_H := hCapComK hUC hMapsCap hShearK hd
  have hShearL : LittleData U (shear a_ext) j β :=
    Lemma05CurvedFlattening.littleData_restrict hU inter_subset_left
      ((littleData_normalShears_on_ball hCap hβ₀.le hβ₁
        (Lemma05CurvedFlattening.littleData_restrict isOpen_ball (ball_subset_ball hCapδ) hGraphL)).1)
  have hShearL' {ℓ : ℕ} (hℓ : ℓ ≤ j) : LittleData U (shear a_ext) ℓ β := by
    obtain ⟨J, hJ⟩ := hShearU
    obtain ⟨JL, hJL⟩ := hShearL
    have hL := Lemma05CurvedFlattening.littleTop_congr JL J (fun _ _ => rfl) hJL
    exact ⟨closedPatchJetsOfLe J hℓ,
      Lemma05CurvedFlattening.littleTop_of_le_convex hUC J hβ₀.le hβ₁ hJ hL hℓ⟩
  have hShearKL := hShearL' hkj
  have hShearML := hShearL' hmj
  have hΦ_s_L : LittleData U Φ_s k β :=
    Lemma05CurvedFlattening.littleData_comp k hUC hMapsCap hβ₀.le hβ₁ hShearK hΦ hShearKL hΦL
  have hd_s_L : LittleData U d_s k β :=
    Lemma05CurvedFlattening.littleData_comp k hUC hMapsCap hβ₀.le hβ₁ hShearK hd hShearKL hdL
  have hCutCap' : r_cut ≤ r_cap := by dsimp [r_cut]; linarith
  obtain ⟨C_VΦ, hC_VΦ, Φ_n, hΦn, hΦnH, hΦnD, hΦnT⟩ :=
    Lemma05CurvedApriori.exists_translated_little_cap_volume_approximation
      hz₀ hCap hCap₃ hCut hCutCap' hβ₀ hβ₁ χ₀ hχ₀ hχ₂ hΦ_s_H hΦ_s_L hFcollarM.neg
      (fun z hz => by change - F_collar z = 0; rw [(hCollars z hz).1, neg_zero])
  obtain ⟨C_Vd, hC_Vd, d_n, hdn, hdnH, hdnD, hdnT⟩ :=
    Lemma05CurvedApriori.exists_translated_little_cap_volume_approximation
      hz₀ hCap hCap₃ hCut hCutCap' hβ₀ hβ₁ χ₀ hχ₀ hχ₂ hd_s_H hd_s_L hdcollarM
      (fun z hz => (hCollars z hz).2.2)
  have hf' : HolderData Q f m β Bf := (forceBound_iff_holderData_of_pos hk).1 hf
  have hfL' : LittleData Q f m β := (forceLittle_iff_littleData_of_pos hk).1 hfL
  have hf_s_H := hCapComM hUC hMapsCap hShearM hf'
  have hf_s_L : LittleData U f_s m β :=
    Lemma05CurvedFlattening.littleData_comp m hUC hMapsCap hβ₀.le hβ₁ hShearM hf' hShearML hfL'
  obtain ⟨C_Vf, hC_Vf, f_n, hfn, hfnH, hfnD, hfnT⟩ :=
    Lemma05CurvedApriori.exists_translated_little_cap_volume_approximation
      hz₀ hCap hCap₃ hCut hCutCap' hβ₀ hβ₁ χ₀ hχ₀ hχ₂ hf_s_H hf_s_L hgcollarM
      (fun z hz => (hCollars z hz).2.1)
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
  have hΦlimM : MemLp Φ_lim 2 (volume.restrict U) := memLp_cap_add hΦcut_M hFcollarM.neg
  have hflimM : MemLp f_lim 2 (volume.restrict U) := memLp_cap_add hfcut_M hgcollarM
  have hΦT : Tendsto (fun n => eLpNorm (fun z => Φ_n n z - Φ_lim z) 2 (volume.restrict U)) atTop (𝓝 0) := by
    simpa only [Φ_lim, χ_rad, recenterContDiffBump, Φ_s, Function.comp_apply, U,
      Lemma05HalfSpaceTraction.halfSpace, Pi.neg_apply] using hΦnT
  have hfT : Tendsto (fun n => eLpNorm (fun z => f_n n z - f_lim z) 2 (volume.restrict U)) atTop (𝓝 0) := by
    simpa only [f_lim, χ_rad, recenterContDiffBump, f_s, Function.comp_apply, U,
      Lemma05HalfSpaceTraction.halfSpace] using hfnT
  have hdT : Tendsto (fun n => eLpNorm (fun z => d_n n z - d_lim z) 2 (volume.restrict U)) atTop (𝓝 0) := by
    simpa only [d_lim, χ_rad, recenterContDiffBump, d_s, Function.comp_apply, U,
      Lemma05HalfSpaceTraction.halfSpace, smul_eq_mul] using hdnT
  obtain ⟨hFconv, hgconv, hdconv⟩ := tendsto_smooth_cap_rhs_of_slot_limits
    (U := U) (a_ext := a_ext) (a_n := a_n) b₁ (Φ_n := Φ_n) (f_n := f_n) (d_n := d_n) (b_n := b_n)
    (Φ := Φ_lim) (f := f_lim) (d := d_lim) (b := b_cut) hΦlimM hflimM hwTensorM hwForceM
    (fun n => memLp_continuousOn_bounded hU hUb (hΦn n).continuous)
    (fun n => memLp_continuousOn_bounded hU hUb (hfn n).continuous)
    hWΦnM hWfnM hΦT hfT hdT hWΦT hWfT hFtarget hgtarget hd₀split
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
  obtain ⟨u_n, p_n, _, hu_n_T, hp_n_T, hRaw, hPDE⟩ :=
    exists_smooth_mixed_cap_sequence_with_witnesses hη hCap hCore hSmCore hCoreWall hz₀ ha₂ hAn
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
  let C_f := C_im * C_Vf
  let C_Φ := C_ik * C_VΦ
  let C_d := C_ik * C_Vd
  have hCf : 0 ≤ C_f := mul_nonneg hC_im hC_Vf
  have hCΦ : 0 ≤ C_Φ := mul_nonneg hC_ik hC_VΦ
  have hCd : 0 ≤ C_d := mul_nonneg hC_ik hC_Vd
  have hf_bound (n : ℕ) : ForceBound (Q_n n) β (f_phys n) C_f k := by
    have hT := Lemma05CurvedFlattening.holderData_ofLe_convex (convex_ball 0 r_sm) hmj hβ₀.le hβ₁.le
      (hT_n_downgrade n)
    have hB := hInvComM (hQopen n) (show Q_n n ⊆ ball 0 r_sm from fun _ hy => hy.1)
      (convex_ball 0 r_sm) (convex_ball z₀ r_core) (hTC n).continuous
      ((hInvAll n).2.2.1.mono_right inter_subset_left) hT (hfnH n)
    exact (forceBound_iff_holderData_of_pos hk).2 hB
  have hVolumeH (n : ℕ) :
      HolderData (Q_n n) (Φ_phys n) k β C_Φ ∧
      HolderData (Q_n n) (d_phys n) k β C_d := by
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
  have hTraction (n : ℕ) : (LocalChart.boundary (χ_n n)).TractionData (b_phys n) k β C_w := by
    change HolderData (χ_n n).wallPatch (b_phys n ∘ (χ_n n).graphPoint) k β C_w
    have hSub : (χ_n n).wallPatch ⊆ Lemma05CurvedFlattening.translatePreimage w₀ (ball w₀ r_cap) := by
      intro w hw
      change w₀ + w ∈ ball w₀ r_cap
      have hwBall : w ∈ ball (0 : Transverse) r_sm := hw.1
      have hSmCap : r_sm ≤ r_cap := hSmCore.trans hCoreCap.le
      simpa [mem_ball, dist_eq_norm] using ball_subset_ball hSmCap hwBall
    refine Lemma05CurvedFlattening.holderData_congr (fun w _ => ?_)
      (Lemma05CurvedFlattening.holderData_restrict (Lemma05TubeCover.isOpen_wallPatch (χ_n n)) hSub
        (Lemma05CurvedFlattening.holderData_translate w₀ (hb_n_hold n)))
    have hHor : Lemma05Statement.horizontal (normGraphPoint (g_n n) w) = w := by
      ext i
      fin_cases i <;> rfl
    change b_n n (w₀ + w) = b_n n (Lemma05Statement.horizontal ((χ_n n).graphPoint w) + w₀)
    rw [hGraphPoint, hHor, add_comm]
  let D_est := C_f + C_Φ + C_d + C_w + 2 * D
  have hD_est : 0 ≤ D_est := by dsimp only [D_est]; positivity
  let B_est := C_est * D_est
  have hB_est : 0 ≤ B_est := mul_nonneg hC_est hD_est
  let C_seq := max C_u C_p * B_est
  have hC_seq : 0 ≤ C_seq := mul_nonneg (hC_u.trans (le_max_left _ _)) hB_est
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
        C_f C_Φ C_d C_w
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
    have hDcomp : C_f + C_Φ + C_d + C_w +
        l2Norm (Q_n n) (u_phys n) + l2Norm (Q_n n) (p_phys n) ≤ D_est := by
      dsimp only [D_est]
      linarith only [hUest, hPest, hPair_n]
    have hBsum : Bu + Bp ≤ B_est := hB.trans (mul_le_mul_of_nonneg_left hDcomp hC_est)
    exact ⟨ur, pr, hUae, hPae,
      Lemma05CurvedFlattening.holderData_mono hUHold ((le_add_of_nonneg_right hBp_nn).trans hBsum),
      Lemma05CurvedFlattening.holderData_mono hPHold ((le_add_of_nonneg_left hBu_nn).trans hBsum)⟩
  let S := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r_flat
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
  have hTFlat {F : Type} [NormedAddCommGroup F] {v_n : ℕ → Lp F 2 (volume.restrict U)}
      {v : Lp F 2 (volume.restrict U)} (hT : Tendsto v_n atTop (𝓝 v)) :
      Tendsto (fun n => eLpNorm (fun z => v_n n (z + z₀) - v (z + z₀)) 2 (volume.restrict S))
        atTop (𝓝 0) := by
    refine (Lemma05WeakApproxLimit.tendsto_eLpNorm_sub_of_tendsto_Lp hShiftMeasure hT).congr fun n => ?_
    have hM := (((Lp.memLp (v_n n)).sub (Lp.memLp v)).mono_measure hShiftMeasure).aestronglyMeasurable
    exact (eLpNorm_comp_measurePreserving hM hShiftMP).symm
  have hFwdH {t : ℕ} (ht : max 1 t ≤ j) (n : ℕ) : HolderData S (φ_n n) (max 1 t) β (4 * K_fwd) :=
    Lemma05CurvedFlattening.holderData_restrict
      (Lemma05HalfSpaceTraction.isOpen_halfSpace.inter isOpen_ball) inter_subset_right
      (Lemma05CurvedFlattening.holderData_ofLe_convex (convex_ball 0 r_flat) ht hβ₀.le hβ₁.le (hFwdAll n).1)
  let u_cap := fun n => (velocityProjection U (u_n n) : Cartesian → Cartesian)
  let p_cap := fun n => (p_n n : Cartesian → ℝ)
  have hFlatRep : ∀ᶠ n in atTop, ∃ ur : Cartesian → Cartesian, ∃ pr : Cartesian → ℝ,
      ur =ᵐ[volume.restrict S] (fun x => u_cap n (x + z₀)) ∧
      pr =ᵐ[volume.restrict S] (fun x => p_cap n (x + z₀)) ∧
      HolderData S ur (k + 1) β C_seq ∧ HolderData S pr k β C_seq := by
    filter_upwards [hPhysicalEst] with n hn
    obtain ⟨ur, pr, hur, hpr, hUH, hPH⟩ := hn
    have hM := (hFwdAll n).2.2.1
    have hFit := (hFwdAll n).2.1
    have hConvS : Convex ℝ S := Lemma05CurvedFlattening.convex_flatQ r_flat
    have hU := hCompU hConvS hFit (hFwdH hku n) hUH
    have hP := hCompP hConvS hFit (hFwdH hkj n) hPH
    refine ⟨ur ∘ φ_n n, pr ∘ φ_n n, ?_, ?_, ?_, ?_⟩
    · exact (hM.ae_eq_comp hur).mono fun x hx => by
        change ur (φ_n n x) = u_phys n (φ_n n x) at hx
        change ur (φ_n n x) = u_cap n (x + z₀)
        simpa only [u_phys, u_cap, (hFwdAll n).2.2.2] using hx
    · exact (hM.ae_eq_comp hpr).mono fun x hx => by
        change pr (φ_n n x) = p_phys n (φ_n n x) at hx
        change pr (φ_n n x) = p_cap n (x + z₀)
        simpa only [p_phys, p_cap, (hFwdAll n).2.2.2] using hx
    · refine Lemma05CurvedFlattening.holderData_mono hU ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB_est
    · refine Lemma05CurvedFlattening.holderData_mono hP ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB_est
  have hShiftCore : (fun z : Cartesian => z + z₀) '' S ⊆ U_core := by
    rintro _ ⟨z, hz, rfl⟩
    have hIn : φ_n 0 z ∈ Q_n 0 := ((hFwdAll 0).2.1 hz).1
    have hSub := (hInvAll 0).2.2.1 hIn
    rwa [(hFwdAll 0).2.2.2] at hSub
  have hShiftOne : ∀ᵐ x ∂volume.restrict S, χ_rad (x + z₀) = 1 := by
    have hS_open : IsOpen S := Lemma05HalfSpaceTraction.isOpen_halfSpace.inter isOpen_ball
    refine (ae_restrict_mem hS_open.measurableSet).mono fun x hx => ?_
    have hCoreBall := (hShiftCore (mem_image_of_mem _ hx)).1
    exact χ_rad.one_of_mem_closedBall (ball_subset_closedBall
      (ball_subset_ball (show r_core ≤ r_cut from (half_lt_self hCut).le) hCoreBall))
  have hUTarget : u_flat =ᵐ[volume.restrict S] fun x => u (shear a_ext (x + z₀)) := by
    have hU := hShiftMP.quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae_restrict_of_subset hShiftSub hu_cut)
    filter_upwards [hU, hShiftOne] with x hx hχ
    change velocityProjection U u₀ (x + z₀) = χ_rad (x + z₀) • u (shear a_ext (x + z₀)) at hx
    simpa only [u_flat, hχ, one_smul] using hx
  have hPTarget : p_flat =ᵐ[volume.restrict S] fun x => p (shear a_ext (x + z₀)) := by
    have hP := hShiftMP.quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae_restrict_of_subset hShiftSub hp_cut)
    filter_upwards [hP, hShiftOne] with x hx hχ
    change p₀ (x + z₀) = χ_rad (x + z₀) * p (shear a_ext (x + z₀)) at hx
    simpa only [p_flat, hχ, one_mul] using hx
  have hUTargetM : MemLp (fun x => u (shear a_ext (x + z₀))) 2 (volume.restrict S) := by
    have hUflatM : MemLp u_flat 2 (volume.restrict S) :=
      ((Lp.memLp (velocityProjection U u₀)).mono_measure
        (Measure.restrict_mono hShiftSub le_rfl)).comp_measurePreserving hShiftMP
    exact hUflatM.ae_eq hUTarget
  have hPTargetM : MemLp (fun x => p (shear a_ext (x + z₀))) 2 (volume.restrict S) := by
    have hPflatM : MemLp p_flat 2 (volume.restrict S) :=
      ((Lp.memLp p₀).mono_measure (Measure.restrict_mono hShiftSub le_rfl)).comp_measurePreserving hShiftMP
    exact hPflatM.ae_eq hPTarget
  let seq : NormalizedWallCapSequence η β k R r_flat C_seq a w u p := {
    z₀ := z₀
    wall_height := hz₀
    wall_parameter := hw₀_eq
    δ := δ
    delta_pos := hδ
    r_cap := r_cap
    r_cap_pos := hCap
    r_core := r_core
    r_core_pos := hCore
    core_wall_gap := hCoreWall
    r_sm := r_sm
    r_sm_pos := hSm
    r_sm_core := hSmCore
    r_est := r_est
    r_est_pos := hEst
    r_est_lt := half_lt_self hSm
    a_ext := a_ext
    graph_regularity := hAext
    graph_agree := hw₀_eq ▸ hGraphEq
    a_n := a_n
    graph_smooth := hAn
    graph_uniform := ⟨K_ext, hKext, hAnHold⟩
    graph_convergence := hw₀_eq ▸ hAnLim
    chart_fit := by
      rw [← hw₀_eq]
      exact fun n => (hInvAll n).1
    b₁ := b₁
    wall_lift_support := hb₁
    ρ := ρ
    shift_continuous := hρ.continuous
    shift_compact := hρc
    shift_zero_core := hρ_core
    u_raw := u_n
    p_raw := p_n
    u_n := u_cap
    p_n := p_cap
    grad_n := G_phys
    velocity_representation := fun _ => rfl
    pressure_representation := fun _ => rfl
    physical_gradient_representation := by
      rw [← hw₀_eq]
      exact fun _ _ => rfl
    vol_force_n := f_n
    flux_n := Φ_n
    div_n := d_n
    wall_n := b_n
    force_smooth := hfn
    flux_smooth := hΦn
    div_smooth := hdn
    wall_smooth := hb_n
    raw_mixed_equation := hRaw
    physical_weak := by
      rw [← hw₀_eq]
      exact hPDE
    flat_fits_physical := by
      intro n x hx
      have hFit := (hFwdAll n).2.1 hx
      change φ_n n x ∈ Q_n n ∩ ball 0 r_est at hFit
      rw [← hw₀_eq]
      exact ⟨hFit.2, hFit.1.2⟩
    flat_rep := hFlatRep
    velocity_limit_memLp := hUTargetM
    pressure_limit_memLp := hPTargetM
    velocity_convergence := by
      refine (hTFlat hu_n_T).congr fun n => eLpNorm_congr_ae ?_
      exact hUTarget.mono fun x hx => by
        change u_cap n (x + z₀) - u_flat x = u_cap n (x + z₀) - u (shear a_ext (x + z₀))
        rw [hx]
    pressure_convergence := by
      refine (hTFlat hp_n_T).congr fun n => eLpNorm_congr_ae ?_
      exact hPTarget.mono fun x hx => by
        change p_cap n (x + z₀) - p_flat x = p_cap n (x + z₀) - p (shear a_ext (x + z₀))
        rw [hx]
  }

  have hWallUniform : ∀ n, HolderData (ball w r_cap) (b_n n) k β C_w := by
    rw [← hw₀_eq]
    exact hb_n_hold
  refine ⟨C_seq, hC_seq, seq, rfl, rfl, hAnHold, ⟨C_VΦ, C_w, hC_VΦ, hC_w, hΦnH, hWallUniform⟩, ?_⟩
  intro n m'
  have hDiff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E} {ℓ : ℕ} {v vₙ vₘ : E → F}
      (hvn : HolderData V (fun x => v x - vₙ x) ℓ β (1 / ((n : ℝ) + 1)))
      (hvm : HolderData V (fun x => v x - vₘ x) ℓ β (1 / ((m' : ℝ) + 1))) :
      HolderData V (fun x => vₙ x - vₘ x) ℓ β (1 / ((n : ℝ) + 1) + 1 / ((m' : ℝ) + 1)) := by
    have h := Lemma05CurvedFlattening.holderData_sub hvm hvn
    rw [add_comm] at h
    refine Lemma05CurvedFlattening.holderData_congr (fun x _ => ?_) h
    change (v x - vₘ x) - (v x - vₙ x) = vₙ x - vₘ x
    abel
  refine ⟨?_, hDiff (hfnD n) (hfnD m'), hDiff (hΦnD n) (hΦnD m'),
    hDiff (hdnD n) (hdnD m'), ?_⟩
  · change HolderData (ball w δ) (fun x => a_n n x - a_n m' x) j β _
    rw [← hw₀_eq]
    exact hDiff (hGraphDiff n) (hGraphDiff m')
  · change HolderData (ball w r_cap) (fun x => b_n n x - b_n m' x) k β _
    rw [← hw₀_eq]
    exact hDiff (hb_n_diff n) (hb_n_diff m')

end
end DropFormation.Manuscript.AppA.Lemma05WeakApprox
