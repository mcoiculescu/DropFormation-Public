import DropFormation.Manuscript.AppA.Lemma05
import DropFormation.Manuscript.AppB.Lemma01LocalBridge

/-!
# Proof of Lemma B.1 from Appendix A.5

Reduces `AppB.Lemma01Statement` (`el:c51`) to `AppA.Lemma05Statement.localStatement`:
1. Subtracting the physical axial mean and averaging orthogonally reduces the
   weak formulation of `SlabWeakSolution` on `S₁` to local weak solutions
   on interior balls and side boundary charts (`Lemma01LocalBridge`).
2. Applying `localStatement` on a uniform cover of `S_{1/2}` produces local
   `C^{s,β}` velocity and `C^{s-1,β}` pressure representatives whose norms are
   bounded by the local data and `L²` remainders.
3. Gluing via `Lemma01PatchRepresentatives` and discharging the velocity and
   pressure `L²` remainders via `Lemma01Remainders` closes `Lemma B.1`.
-/

namespace DropFormation.Manuscript.AppB.Lemma01

open Bornology Filter MeasureTheory Set
open AppA.Lemma02SlabSymmetry AppA.Lemma02ZeroTrace AppA.Lemma03LocalMollify
open AppA.Lemma05ClosedPatchAlgebra AppA.Lemma05Statement
open AppC.Lemma02LpPressure AppC.Lemma02RadiusSlab
open AppC.Lemma02Stress AppC.Lemma03StrainHilbert
open Lemma01AverageEssentialSup Lemma01AverageL2 Lemma01Estimate Lemma01LateralMeasure
open Lemma01LocalBridge
open Lemma01MeanSubtraction Lemma01OrthogonalAction Lemma01OrthogonalJetAverage
open Lemma01PatchRepresentatives Lemma01PhysicalPressure Lemma01PolarAverage
open Lemma01PolarJets Lemma01ProfileHolder
open Lemma01Remainders Lemma01SideChart Lemma01Statement Lemma01TensorAverage
open Lemma01VectorAverage Lemma01WeakSymmetry ScreenedPressureSlab
open scoped BigOperators ContDiff InnerProductSpace Topology

noncomputable section

private theorem l2Norm_mono {G : Type*} [NormedAddCommGroup G] {Q₁ Q₂ : Set Cartesian}
    (hSub : Q₁ ⊆ Q₂) {f : Cartesian → G} (hf : MemLp f 2 (volume.restrict Q₂)) :
    l2Norm Q₁ f ≤ l2Norm Q₂ f :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f (Measure.restrict_mono hSub le_rfl))

private theorem strainEnergy_sqrt_le_two_l2Norm {U : Set Cartesian} {G : Cartesian → AppA.Lemma05Statement.Tensor}
    (hG : MemLp G 2 (volume.restrict U)) :
    Real.sqrt (∫ x in U, strainDensity (G x)) ≤ 2 * l2Norm U (fun x => strain (G x)) := by
  have hSG : MemLp (fun x => strain (G x)) 2 (volume.restrict U) :=
    Lemma01StressAction.memLp_strain hG
  have h0 : 0 ≤ ∫ x in U, strainDensity (G x) :=
    integral_nonneg fun x => strainDensity_nonneg (G x)
  have hBound : ∫ x in U, strainDensity (G x) ≤ 3 * ‖hSG.toLp (fun x => strain (G x))‖ ^ 2 := by
    change ∫ x in U, gradientDensity (strain (G x)) ≤ _
    exact (integral_gradientDensity_le_three_sq_norm hSG).2
  have hNorm : ‖hSG.toLp (fun x => strain (G x))‖ = l2Norm U (fun x => strain (G x)) := by
    rw [l2Norm, Lp.norm_def, ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) hSG.eLpNorm_ne_top]
    exact eLpNorm_congr_ae hSG.coeFn_toLp
  rw [hNorm, l2Norm] at hBound
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)).mp
  rw [Real.sq_sqrt h0, mul_pow]
  nlinarith [hBound, sq_nonneg (eLpNorm (fun x => strain (G x)) 2 (volume.restrict U)).toReal]

private theorem l2Norm_le_sqrt_integral {G : Type*} [NormedAddCommGroup G] {U : Set Cartesian}
    {f : Cartesian → G} (hf : MemLp f 2 (volume.restrict U)) :
    l2Norm U f ≤ Real.sqrt (∫ x in U, ‖f x‖ ^ 2) := by
  have hNorm : ‖hf.toLp f‖ = l2Norm U f := by
    rw [l2Norm, Lp.norm_def, ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) hf.eLpNorm_ne_top]
    exact eLpNorm_congr_ae hf.coeFn_toLp
  rw [← hNorm, ← sq_norm_toLp_eq_integral hf, Real.sqrt_sq (norm_nonneg _)]

private theorem holderData_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ} {β B : ℝ}
    (h : HolderData U f k β B) : 0 ≤ B := by
  obtain ⟨J, M, H, hBd, hSum⟩ := h
  exact (add_nonneg (Finset.sum_nonneg fun i hi =>
    hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) hBd.H_nonneg).trans hSum

private theorem forceBound_nonneg {Q : Set Cartesian} {β : ℝ} {f : Cartesian → Cartesian} {B : ℝ}
    (_hPos : 0 < volume Q) : ∀ {k : ℕ}, ForceBound Q β f B k → 0 ≤ B
  | 0, h => h.1
  | _ + 1, h => holderData_nonneg h

private theorem holderData_restrict {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U₁ U₂ : Set E} (hOpen : IsOpen U₁) (hSub : U₁ ⊆ U₂)
    {f : E → F} {k : ℕ} {β B : ℝ} (h : HolderData U₂ f k β B) : HolderData U₁ f k β B := by
  obtain ⟨J, M, H, hBd, hSum⟩ := h
  exact ⟨J.restrict hOpen hSub, M, H, hBd.restrict hOpen hSub, hSum⟩

private theorem forceBound_restrict {Q₁ Q₂ : Set Cartesian} (hOpen : IsOpen Q₁) (hSub : Q₁ ⊆ Q₂)
    {β : ℝ} {f : Cartesian → Cartesian} {B : ℝ} :
    ∀ {k : ℕ}, ForceBound Q₂ β f B k → ForceBound Q₁ β f B k
  | 0, h => ⟨h.1, h.2.1.mono_measure (Measure.restrict_mono hSub le_rfl),
      ae_restrict_of_ae_restrict_of_subset hSub h.2.2⟩
  | _ + 1, h => holderData_restrict hOpen hSub h

private theorem holderNorm_le_of_holderBudget {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ} {β B : ℝ}
    (hNon : (closure U).Nonempty) {J : ClosedPatchJets U f k} (hBud : HolderBudget J β B) :
    J.holderNorm β ≤ B := by
  obtain ⟨M, H, hBd, hSum⟩ := hBud
  have hSup (j : ℕ) (hj : j ≤ k) : J.jetSup j ≤ M j := by
    have hIm : ((fun x => ‖J.jet j x‖) '' closure U).Nonempty := hNon.image _
    exact csSup_le hIm (by rintro _ ⟨x, hx, rfl⟩; exact hBd.jet_le j hj x hx)
  have hSemi : J.holderSeminorm β ≤ H := by
    unfold ClosedPatchJets.holderSeminorm
    by_cases hQ : (J.highestQuotients β).Nonempty
    · refine csSup_le hQ ?_
      rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) β)).mpr
        (hBd.increment_le x hx y hy hxy)
    · rw [not_nonempty_iff_eq_empty.mp hQ, Real.sSup_empty]
      exact hBd.H_nonneg
  unfold ClosedPatchJets.holderNorm
  exact (add_le_add (Finset.sum_le_sum fun j hj =>
    hSup j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hSemi).trans hSum

private theorem closedPatchJets_add_const_holderBound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {v : E → F} {s : ℕ} (hs : 1 ≤ s) {β : ℝ}
    {M : ℕ → ℝ} {H B : ℝ} (hB : 0 ≤ B) {J : ClosedPatchJets U v s} (hJ : J.HolderBound β M H)
    (hM_le : ∀ j ≤ s, M j ≤ B) (hH_le : H ≤ B) (c : F) :
    (closedPatchJetsAdd J (closedPatchJetsConst hU c s)).HolderBound β
      (fun j => if j = 0 then B + ‖c‖ else B) B := by
  refine ⟨fun j _ => by split_ifs <;> positivity, hB, ?_, ?_⟩
  · intro j hj x hx
    change ‖J.jet j x + (closedPatchJetsConst hU c s).jet j x‖ ≤ _
    cases j with
    | zero =>
      simp only [ite_true]
      have hConst0 : ‖(closedPatchJetsConst hU c s).jet 0 x‖ = ‖c‖ := by
        change ‖(continuousMultilinearCurryFin0 ℝ E F).symm c‖ = ‖c‖
        exact (continuousMultilinearCurryFin0 ℝ E F).symm.norm_map c
      exact (norm_add_le _ _).trans
        (add_le_add ((hJ.jet_le 0 hj x hx).trans (hM_le 0 hj)) hConst0.le)
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      have hConst0 : (closedPatchJetsConst hU c s).jet (m + 1) x = 0 := rfl
      rw [hConst0, add_zero]
      exact (hJ.jet_le (m + 1) hj x hx).trans (hM_le (m + 1) hj)
  · intro x hx y hy hxy
    have hsPos : s ≠ 0 := Nat.pos_iff_ne_zero.mp hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hsPos
    change ‖(J.jet (m + 1) x + (closedPatchJetsConst hU c (m + 1)).jet (m + 1) x) -
        (J.jet (m + 1) y + (closedPatchJetsConst hU c (m + 1)).jet (m + 1) y)‖ ≤
      B * dist x y ^ β
    have hZero : ∀ z, (closedPatchJetsConst hU c (m + 1)).jet (m + 1) z = 0 := fun _ => rfl
    rw [hZero x, hZero y, add_zero, add_zero]
    exact (hJ.increment_le x hx y hy hxy).trans
      (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg _))

private theorem holderBudget_norm_value_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ} {β B : ℝ}
    {J : ClosedPatchJets U f k} (hBud : HolderBudget J β B) {x : E} (hx : x ∈ U) :
    ‖J.value x‖ ≤ B := by
  obtain ⟨M, H, hBd, hSum⟩ := hBud
  have h0 : ‖J.jet 0 x‖ ≤ M 0 := hBd.jet_le 0 (Nat.zero_le k) x (subset_closure hx)
  have hVal : ‖J.value x‖ ≤ ‖J.jet 0 x‖ := by
    simpa only [ClosedPatchJets.value, Fintype.prod_empty, mul_one] using
      (J.jet 0 x).le_opNorm Fin.elim0
  have hM0Le : M 0 ≤ B :=
    ((Finset.single_le_sum (fun i hi =>
      hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (Finset.mem_range.mpr (Nat.zero_lt_succ k))).trans
      (le_add_of_nonneg_right hBd.H_nonneg)).trans hSum
  exact (hVal.trans h0).trans hM0Le

private theorem orthogonalAverage_forceBound {h : ℝ → ℝ}
    (hD : MeasurableSet (unitSlab h 1)) (hFinite : volume (unitSlab h 1) < ⊤)
    {β : ℝ} {F : Cartesian → Cartesian} {BF : ℝ} :
    ∀ {k : ℕ}, ForceBound (unitSlab h 1) β F BF k →
      ForceBound (unitSlab h 1) β (orthogonalAverage F) BF k ∧
      MemLp (orthogonalAverage F) 2 (volume.restrict (unitSlab h 1)) ∧
      ∀ᵐ x ∂volume.restrict (unitSlab h 1), ‖orthogonalAverage F x‖ ≤ BF
  | 0, hF => by
    have _ : IsFiniteMeasure (volume.restrict (unitSlab h 1)) :=
      isFiniteMeasure_restrict.mpr hFinite.ne
    have hF₂ : MemLp F 2 (volume.restrict (unitSlab h 1)) := MemLp.of_bound hF.2.1 BF hF.2.2
    have hAvg₂ : MemLp (orthogonalAverage F) 2 (volume.restrict (unitSlab h 1)) :=
      (orthogonalAverage_memLp_sq_le hD hF₂).1
    have hBd := orthogonalAverage_ae_bound hD hF.2.2
    exact ⟨⟨hF.1, hAvg₂.aestronglyMeasurable, hBd⟩, hAvg₂, hBd⟩
  | n + 1, hF => by
    obtain ⟨J, M, H, hBd, hSum⟩ := hF
    obtain ⟨J_avg, hBd_avg⟩ := exists_holderBound_orthogonalAverage hBd
    have hHolder : HolderData (unitSlab h 1) (orthogonalAverage F) n β BF :=
      ⟨J_avg, M, H, hBd_avg, hSum⟩
    have hMeas : AEStronglyMeasurable (orthogonalAverage F) (volume.restrict (unitSlab h 1)) :=
      J_avg.contDiffOn.continuousOn.aestronglyMeasurable hD
    have hPtBd : ∀ x ∈ unitSlab h 1, ‖orthogonalAverage F x‖ ≤ BF := fun x hx => by
      rw [← J_avg.value_eq hx]
      exact holderBudget_norm_value_le ⟨M, H, hBd_avg, hSum⟩ hx
    have _ : IsFiniteMeasure (volume.restrict (unitSlab h 1)) :=
      isFiniteMeasure_restrict.mpr hFinite.ne
    have hAeBd : ∀ᵐ x ∂volume.restrict (unitSlab h 1), ‖orthogonalAverage F x‖ ≤ BF :=
      ae_restrict_of_forall_mem hD hPtBd
    exact ⟨hHolder, MemLp.of_bound hMeas BF hAeBd, hAeBd⟩

private theorem holderData_continuousOn_and_memLp {U : Set Cartesian} (hU : MeasurableSet U)
    (hFinite : volume U < ⊤) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cartesian → E} {k : ℕ} {β B : ℝ} (hf : HolderData U f k β B) :
    ContinuousOn f U ∧ MemLp f 2 (volume.restrict U) ∧ ∀ x ∈ U, ‖f x‖ ≤ B := by
  obtain ⟨J, M, H, hBd, hSum⟩ := hf
  have hCont : ContinuousOn f U := J.contDiffOn.continuousOn
  have hPt : ∀ x ∈ U, ‖f x‖ ≤ B := fun x hx => by
    rw [← J.value_eq hx]
    exact holderBudget_norm_value_le ⟨M, H, hBd, hSum⟩ hx
  have _ : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hFinite.ne
  exact ⟨hCont, MemLp.of_bound (hCont.aestronglyMeasurable hU) B (ae_restrict_of_forall_mem hU hPt), hPt⟩

private theorem wall_continuous_of_polarTraction {h : ℝ → ℝ} {g : Cartesian → Cartesian}
    {k : ℕ} {β Bg : ℝ} (hHold : HolderData lateralParameters (polarTraction h g) k β Bg) :
    ∀ z ∈ Ioo (-1 : ℝ) 1, Continuous (fun φ => g (wallPoint h φ z)) := by
  obtain ⟨Jg, _⟩ := hHold
  have hContLat : ContinuousOn (polarTraction h g) lateralParameters := Jg.contDiffOn.continuousOn
  intro z hz
  have hRealCont : Continuous (fun t : ℝ => polarPullback h g (t : Real.Angle) z) := by
    have hMap : MapsTo (fun t : ℝ => WithLp.toLp 2 ![t, z]) univ lateralParameters := fun t _ => by
      change |z| < 1
      exact abs_lt.mpr hz
    have hSlice : Continuous (fun t : ℝ => polarTraction h g (WithLp.toLp 2 ![t, z])) :=
      continuousOn_univ.mp <| hContLat.comp
        ((PiLp.continuous_toLp 2 _).continuousOn.comp
          (continuousOn_pi.mpr fun i => by
            fin_cases i
            · exact continuous_id.continuousOn
            · exact continuousOn_const)
          (mapsTo_univ _ _))
        hMap
    simpa only [polarTraction, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hSlice
  have hAngCont : Continuous (fun φ : Real.Angle => polarPullback h g φ z) :=
    continuous_coinduced_dom.mpr hRealCont
  have hEq : (fun φ : Real.Angle => g (wallPoint h φ z)) =
      fun φ => rotation φ (polarPullback h g φ z) := by
    ext φ
    simp only [polarPullback, ← rotation_add, add_neg_cancel, rotation_zero]
  rw [hEq]
  exact continuous_rotation_uncurry.comp (continuous_id.prodMk hAngCont)

private theorem forceBound_memLp {h : ℝ → ℝ}
    (hD : MeasurableSet (unitSlab h 1)) (hFinite : volume (unitSlab h 1) < ⊤)
    {β : ℝ} {F : Cartesian → Cartesian} {BF : ℝ} :
    ∀ {k : ℕ}, ForceBound (unitSlab h 1) β F BF k →
      MemLp F 2 (volume.restrict (unitSlab h 1))
  | 0, hF => by
    have _ : IsFiniteMeasure (volume.restrict (unitSlab h 1)) :=
      isFiniteMeasure_restrict.mpr hFinite.ne
    exact MemLp.of_bound hF.2.1 BF hF.2.2
  | _ + 1, hF =>
    (holderData_continuousOn_and_memLp hD hFinite hF).2.1

set_option maxHeartbeats 600000 in
private theorem wallOrbitMean_ae_measurable_and_bound {h : ℝ → ℝ} {g : Cartesian → Cartesian}
    {k : ℕ} {β Bg : ℝ}
    (hg_cont : ∀ z ∈ Ioo (-1 : ℝ) 1, Continuous (fun φ => g (wallPoint h φ z)))
    (K_mean : ClosedPatchJets (Ioo (-1 : ℝ) 1) (polarMean (polarPullback h g)) k)
    (hBud : HolderBudget K_mean β Bg) :
    AEStronglyMeasurable (fun q : ℝ × Real.Angle => wallOrbitMean h g q.2 q.1)
      (lateralMeasure h 1) ∧
    ∀ᵐ q : ℝ × Real.Angle ∂lateralMeasure h 1, ‖wallOrbitMean h g q.2 q.1‖ ≤ Bg := by
  have hKCont : ContinuousOn K_mean.value (Ioo (-1 : ℝ) 1) :=
    (closedPatchJets_value_continuousOn K_mean).mono subset_closure
  have hK_bd : ∀ z ∈ Ioo (-1 : ℝ) 1, ‖K_mean.value z‖ ≤ Bg := fun z hz =>
    holderBudget_norm_value_le hBud hz
  have hWallMem : ∀ᵐ q : ℝ × Real.Angle ∂lateralMeasure h 1, q.1 ∈ Ioo (-1 : ℝ) 1 :=
    lateralMeasure_ae_mem_axial (h := h) (a := 1)
  let S_lat : Set (ℝ × Real.Angle) := Ioo (-1 : ℝ) 1 ×ˢ univ
  have hSOpen : IsOpen S_lat := isOpen_Ioo.prod isOpen_univ
  have hAeS : ∀ᵐ q ∂lateralMeasure h 1, q ∈ S_lat := hWallMem.mono fun q hq => ⟨hq, mem_univ _⟩
  have hRestr : (lateralMeasure h 1).restrict S_lat = lateralMeasure h 1 :=
    Measure.restrict_eq_self_of_ae_mem hAeS
  have hContProd : ContinuousOn (fun q : ℝ × Real.Angle => (q.2, K_mean.value q.1)) S_lat :=
    continuousOn_snd.prodMk (hKCont.comp continuousOn_fst (fun _ hq => hq.1))
  have hContLat : ContinuousOn (fun q : ℝ × Real.Angle => rotation q.2 (K_mean.value q.1)) S_lat :=
    continuous_rotation_uncurry.comp_continuousOn hContProd
  have hMeasKm : AEStronglyMeasurable
      (fun q : ℝ × Real.Angle => rotation q.2 (K_mean.value q.1)) (lateralMeasure h 1) := by
    rw [← hRestr]
    exact hContLat.aestronglyMeasurable hSOpen.measurableSet
  have hAeEq : (fun q : ℝ × Real.Angle => rotation q.2 (K_mean.value q.1)) =ᵐ[lateralMeasure h 1]
      fun q : ℝ × Real.Angle => wallOrbitMean h g q.2 q.1 := by
    filter_upwards [hWallMem] with q hq
    rw [K_mean.value_eq hq, wallOrbitMean_eq q.2 (hg_cont q.1 hq)]
  have hAeBd : ∀ᵐ q : ℝ × Real.Angle ∂lateralMeasure h 1, ‖wallOrbitMean h g q.2 q.1‖ ≤ Bg := by
    filter_upwards [hWallMem] with q hq
    rw [wallOrbitMean_eq q.2 (hg_cont q.1 hq), (rotation q.2).norm_map, ← K_mean.value_eq hq]
    exact hK_bd q.1 hq
  exact ⟨hMeasKm.congr hAeEq, hAeBd⟩

private theorem integrableOn_frobeniusPairing_of_memLp {U : Set Cartesian} (hUMeas : MeasurableSet U)
    (hBound : Bornology.IsBounded U) {S : Cartesian → AppA.Lemma05Statement.Tensor}
    (hS : MemLp S 2 (volume.restrict U))
    {v : Cartesian → Cartesian} (hv : ContDiff ℝ 1 v) :
    Integrable (fun x => frobeniusPairing (S x) (fderiv ℝ v x)) (volume.restrict U) := by
  obtain ⟨R, hSub⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Cartesian)).mp hBound
  obtain ⟨Cv, hCv⟩ := (isCompact_closedBall (0 : Cartesian) R).exists_bound_of_continuousOn
    (hv.continuous_fderiv one_ne_zero).continuousOn
  let C := max Cv 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hFderivBd : ∀ x ∈ U, ‖fderiv ℝ v x‖ ≤ C := fun x hx =>
    (hCv x (hSub hx)).trans (le_max_left _ _)
  have hFrobDef : (fun x => frobeniusPairing (S x) (fderiv ℝ v x)) =
      fun x => ∑ i : Fin 3,
        ⟪S x (EuclideanSpace.single i (1 : ℝ)), fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := rfl
  have hMeas : AEStronglyMeasurable (fun x => frobeniusPairing (S x) (fderiv ℝ v x))
      (volume.restrict U) := by
    have hTerm : ∀ i : Fin 3, AEStronglyMeasurable
        (fun x => ⟪S x (EuclideanSpace.single i (1 : ℝ)),
          fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ)
        (volume.restrict U) := fun i =>
      ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ))).continuous.comp_aestronglyMeasurable
          hS.aestronglyMeasurable).inner
        ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ))).continuous.comp
          (hv.continuous_fderiv one_ne_zero)).aestronglyMeasurable
    rw [hFrobDef, show (fun x => ∑ i : Fin 3, ⟪S x (EuclideanSpace.single i (1 : ℝ)),
          fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ) =
        fun x => ⟪S x (EuclideanSpace.single 0 (1 : ℝ)), fderiv ℝ v x (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ +
          ⟪S x (EuclideanSpace.single 1 (1 : ℝ)), fderiv ℝ v x (EuclideanSpace.single 1 (1 : ℝ))⟫_ℝ +
          ⟪S x (EuclideanSpace.single 2 (1 : ℝ)), fderiv ℝ v x (EuclideanSpace.single 2 (1 : ℝ))⟫_ℝ from
      funext fun x => Fin.sum_univ_three _]
    exact ((hTerm 0).add (hTerm 1)).add (hTerm 2)
  have _ : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr (hBound.measure_lt_top (μ := volume)).ne
  have hDom : Integrable (fun x => (3 * C) * ‖S x‖) (volume.restrict U) :=
    (hS.integrable one_le_two).norm.const_mul (3 * C)
  refine hDom.mono' hMeas (ae_restrict_of_forall_mem hUMeas fun x hx => ?_)
  have hBasisNorm : ∀ i : Fin 3, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i => by
    simp [PiLp.norm_single]
  have hFrobBd : ‖frobeniusPairing (S x) (fderiv ℝ v x)‖ ≤ 3 * ‖S x‖ * ‖fderiv ℝ v x‖ := by
    change ‖∑ i : Fin 3,
        ⟪S x (EuclideanSpace.single i (1 : ℝ)), fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ‖ ≤
      3 * ‖S x‖ * ‖fderiv ℝ v x‖
    rw [Real.norm_eq_abs]
    calc
      |∑ i : Fin 3, ⟪S x (EuclideanSpace.single i (1 : ℝ)),
          fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ|
          ≤ ∑ i : Fin 3, ‖S x (EuclideanSpace.single i (1 : ℝ))‖ *
              ‖fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))‖ :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _)
      _ ≤ ∑ _i : Fin 3, ‖S x‖ * ‖fderiv ℝ v x‖ := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
            · simpa only [hBasisNorm i, mul_one] using
                (S x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
            · simpa only [hBasisNorm i, mul_one] using
                (fderiv ℝ v x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
      _ = 3 * ‖S x‖ * ‖fderiv ℝ v x‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc
    ‖frobeniusPairing (S x) (fderiv ℝ v x)‖ ≤ 3 * ‖S x‖ * ‖fderiv ℝ v x‖ := hFrobBd
    _ ≤ 3 * ‖S x‖ * C :=
        mul_le_mul_of_nonneg_left (hFderivBd x hx) (mul_nonneg (by norm_num) (norm_nonneg _))
    _ = 3 * C * ‖S x‖ := by ring

private theorem slabWeakIdentity_of_slabWeakSolution {h : ℝ → ℝ}
    {W F g : Cartesian → Cartesian} {G Φ : Cartesian → AppA.Lemma05Statement.Tensor}
    {p q : Cartesian → ℝ}
    (hSol : SlabWeakSolution h W G p F Φ q g)
    (hOpen : IsOpen (unitSlab h 1)) (hBound : Bornology.IsBounded (unitSlab h 1))
    (hΦCont : ContinuousOn Φ (unitSlab h 1)) (hΦ₂ : MemLp Φ 2 (volume.restrict (unitSlab h 1)))
    (hF₂ : MemLp F 2 (volume.restrict (unitSlab h 1)))
    (hg_cont : ∀ z ∈ Ioo (-1 : ℝ) 1, Continuous (fun φ => g (wallPoint h φ z))) :
    ∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → AxiallySupportedTest v →
      SlabWeakIdentity h 1 (fun x => stress 1 (p x) (G x)) (orthogonalTensorAverage Φ)
        (orthogonalAverage F) (wallOrbitMean h g) v := by
  have hLaw : ∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → AxiallySupportedTest v →
      CartesianAxisymmetricOn (unitSlab h 1) v →
      (∀ x ∈ unitSlab h 1, -x 1 * v x 0 + x 0 * v x 1 = 0) →
      SlabWeakIdentity h 1 (fun x => stress 1 (p x) (G x)) Φ F (fun θ z => g (wallPoint h θ z)) v := by
    intro v hv1 hvAx hvSym hvSwirl
    have hvEnd : EndSupportedTest v := hvAx
    have hMom := hSol.momentum v hv1 hvEnd hvSym hvSwirl
    have hStress₂ : MemLp (fun x => stress 1 (p x) (G x)) 2 (volume.restrict (unitSlab h 1)) :=
      Lemma01StressAction.memLp_stress hSol.gradient_memLp hSol.pressure_memLp
    have hFrobDef : ∀ A B C : AppA.Lemma05Statement.Tensor,
        frobeniusPairing (A + B) C = frobeniusPairing A C + frobeniusPairing B C := by
      intro A B C
      unfold frobeniusPairing
      simp only [add_apply, inner_add_left, Finset.sum_add_distrib]
    have hIntS := integrableOn_frobeniusPairing_of_memLp hOpen.measurableSet hBound hStress₂ hv1
    have hIntΦ := integrableOn_frobeniusPairing_of_memLp hOpen.measurableSet hBound hΦ₂ hv1
    unfold SlabWeakIdentity
    rw [← integral_add hIntS hIntΦ]
    simpa only [hFrobDef] using hMom
  exact Lemma01SymmetricWeakLaw.weakIdentity_of_slabSymmetric hOpen hBound
    hSol.weakGradient hSol.velocity_memLp hSol.gradient_memLp hSol.pressure_memLp
    hSol.symmetric hSol.pressure_axisymmetric hΦCont hΦ₂ hF₂ hg_cont hLaw

set_option maxHeartbeats 1600000 in
/-- Conditional proof of Lemma B.1 from the local part of Lemma A.5. -/
theorem of_inputs (hA5 : AppA.Lemma05Statement.localStatement) :
    AppB.Lemma01Statement.statement := by
  intro s β K hs hβ₀ hβ₁
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hs)
  have hs_succ : k + 1 - 1 = k := Nat.succ_sub_one k
  let K₀ : ℝ := max K 0
  have hK₀ : 0 ≤ K₀ := le_max_right K 0
  obtain ⟨CK, hCK, CP, hCP, hRem⟩ := exists_uniform_closed_slab_remainders K₀ hK₀
  obtain ⟨Cdata, hCdata, hDataL2⟩ := exists_uniform_dataL2_of_ae_bounds K₀ hK₀
  obtain ⟨Kchart, hKchart, Cwall, hCwall, hSideChart⟩ :=
    exists_sideBoundaryChart_and_tractionBudget (k + 1) β K₀ hs hβ₀ hβ₁ hK₀
  let ρ : ℝ := (1 / 8 : ℝ) / (4 * (1 + K₀))
  let ρ₂ : ℝ := ρ / 2
  let R₀ : ℝ := ρ₂ / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₂ : 0 < ρ₂ := by dsimp [ρ₂]; positivity
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hρ₂_lt : ρ₂ < ρ := by dsimp [ρ₂]; linarith
  have hR₀_lt : R₀ < ρ₂ / 2 := by dsimp [R₀]; linarith
  have hρ₂_le : ρ₂ ≤ 1 / 4 := by
    dsimp [ρ₂, ρ]
    have hDen : (4 : ℝ) ≤ 4 * (1 + K₀) := by linarith
    have hLe : (1 / 8 : ℝ) / (4 * (1 + K₀)) ≤ (1 / 8 : ℝ) / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDen
    linarith
  obtain ⟨C_A5, hC_A5, hLocalA5⟩ := hA5 1 β zero_lt_one hβ₀ hβ₁ k (ρ₂ / 2) ρ₂
    Kchart (by positivity) (by linarith)
  let C_local : ℝ := C_A5 * (1 + Cwall + 2 * CK + CP * (2 + Cdata))
  let C_glue : ℝ := ((k + 1 : ℕ) : ℝ) + max 1 (2 / R₀ ^ β)
  let C_final : ℝ := 2 * C_glue * C_local
  have hC_local : 0 ≤ C_local := by dsimp [C_local]; positivity
  have hC_glue : 0 ≤ C_glue := by dsimp [C_glue]; positivity
  refine ⟨C_final, by dsimp [C_final]; positivity, ?_⟩
  intro h Jh hHeight hBud W G p F Φ q g BF BΦ Bq Bg hSol hForceF hHoldΦ hHoldq hHoldg
  have hBud₀ : HolderBudget Jh β K₀ := by
    obtain ⟨M, H, hBd, hSum⟩ := hBud
    exact ⟨M, H, hBd, hSum.trans (le_max_left K 0)⟩
  have ⟨Mh, Hh, hBdh, hSumh⟩ := hBud₀
  have hk_max : 2 ≤ max 2 (k + 1) := le_max_left 2 (k + 1)
  have hNonIoo : (closure (Ioo (-1 : ℝ) 1)).Nonempty := ⟨0, subset_closure (by norm_num)⟩
  have hJhNorm : Jh.holderNorm β ≤ K₀ := holderNorm_le_of_holderBudget hNonIoo ⟨Mh, Hh, hBdh, hSumh⟩
  have hDiffOn_h : DifferentiableOn ℝ h (Ioo (-1 : ℝ) 1) := by
    have hCd1 : ContDiffOn ℝ 1 h (Ioo (-1 : ℝ) 1) :=
      Jh.contDiffOn.of_le (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hk_max))
    exact hCd1.differentiableOn one_ne_zero
  have hDiff_h : ∀ z ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ h z := fun z hz =>
    hDiffOn_h.differentiableAt (isOpen_Ioo.mem_nhds hz)
  have hLip : ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1, |h z - h t| ≤ K₀ * |z - t| := by
    intro z hz t ht
    have hDerivBd : ∀ u ∈ Ioo (-1 : ℝ) 1, ‖deriv h u‖ ≤ K₀ := fun u hu => by
      simpa only [Real.norm_eq_abs] using
        (axial_derivatives_le_of_holderNorm hk_max hBdh hJhNorm hu).1
    simpa only [Real.norm_eq_abs] using
      (convex_Ioo (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hDiff_h hDerivBd ht hz
  have hOpen : IsOpen (unitSlab h 1) :=
    isOpen_unitSlab fun z hz => (hDiff_h z hz).continuousAt
  have hOpenHalf : IsOpen (unitSlab h (1 / 2)) :=
    isOpen_unitSlab fun z hz =>
      (hDiff_h z ⟨by linarith [hz.1], by linarith [hz.2]⟩).continuousAt
  have hBound : Bornology.IsBounded (unitSlab h 1) :=
    isBounded_unitSlab (by norm_num) fun z hz => (hHeight z hz).2
  obtain ⟨hPos, hFinite⟩ := unitSlab_volume_pos_lt_top (h := h) (a := 1)
    (by norm_num) (by norm_num) (fun z hz => (hHeight z hz).1) (fun z hz => (hHeight z hz).2)
  have hBF : 0 ≤ BF := forceBound_nonneg hPos hForceF
  have hBΦ : 0 ≤ BΦ := holderData_nonneg hHoldΦ
  have hBq : 0 ≤ Bq := holderData_nonneg hHoldq
  have hBg : 0 ≤ Bg := holderData_nonneg hHoldg
  obtain ⟨hAvgForceF, hFAvg₂, hFAvgBd⟩ := orthogonalAverage_forceBound hOpen.measurableSet hFinite hForceF
  have hF₂ : MemLp F 2 (volume.restrict (unitSlab h 1)) :=
    forceBound_memLp hOpen.measurableSet hFinite hForceF
  obtain ⟨hΦCont, hΦ₂, _⟩ := holderData_continuousOn_and_memLp hOpen.measurableSet hFinite hHoldΦ
  obtain ⟨JΦ, MΦ, HΦ, hBdΦ, hSumΦ⟩ := hHoldΦ
  obtain ⟨JΦ_avg, hBdΦ_avg⟩ := exists_holderBound_orthogonalTensorAverage hBdΦ
  have hHoldΦ_avg : HolderData (unitSlab h 1) (orthogonalTensorAverage Φ) k β BΦ :=
    ⟨JΦ_avg, MΦ, HΦ, hBdΦ_avg, hSumΦ⟩
  obtain ⟨_, hΦAvg₂, hΦAvgBd⟩ := holderData_continuousOn_and_memLp hOpen.measurableSet hFinite hHoldΦ_avg
  obtain ⟨K_mean, hBud_K_mean⟩ := exists_closedPatchJets_polarMean_of_lateral hHoldg
  have hg_cont : ∀ z ∈ Ioo (-1 : ℝ) 1, Continuous (fun φ => g (wallPoint h φ z)) :=
    wall_continuous_of_polarTraction hHoldg
  have hKCont : ContinuousOn K_mean.value (Ioo (-1 : ℝ) 1) :=
    (closedPatchJets_value_continuousOn K_mean).mono subset_closure
  obtain ⟨hWallMeas, hWallBd⟩ :=
    wallOrbitMean_ae_measurable_and_bound hg_cont K_mean hBud_K_mean
  obtain ⟨_, _, hWall₂, hDataL2_le⟩ := hDataL2 Jh hk_max hBdh hJhNorm hHeight
    (F := orthogonalAverage F) (Φ := orthogonalTensorAverage Φ) (g := wallOrbitMean h g)
    hBF hBΦ hBg hFAvg₂.aestronglyMeasurable hΦAvg₂.aestronglyMeasurable hWallMeas
    hFAvgBd (ae_restrict_of_forall_mem hOpen.measurableSet hΦAvgBd) hWallBd
  have hAvgWeak := slabWeakIdentity_of_slabWeakSolution hSol hOpen hBound hΦCont hΦ₂ hF₂ hg_cont
  obtain ⟨hV₂_mem, _⟩ := weakDerivative_subtractSlabAxialMean hFinite
    hSol.velocity_memLp hSol.gradient_memLp hSol.weakGradient
  obtain ⟨hV_rem, hP_rem⟩ := hRem Jh hk_max hBdh hJhNorm hHeight hSol.weakGradient
    hSol.symmetric hSol.velocity_memLp hSol.gradient_memLp hSol.pressure_memLp
    hΦAvg₂ hFAvg₂ hWall₂ hAvgWeak
  let D₀ : ℝ := l2Norm (unitSlab h 1) (fun x => strain (G x))
  have hD₀_nonneg : 0 ≤ D₀ := ENNReal.toReal_nonneg
  have hStrain_le : Real.sqrt (∫ x in unitSlab h 1, strainDensity (G x)) ≤ 2 * D₀ :=
    strainEnergy_sqrt_le_two_l2Norm hSol.gradient_memLp
  have hV_l2_le : l2Norm (unitSlab h 1) (subtractSlabAxialMean h 1 W) ≤ CK * (2 * D₀) := by
    calc
      l2Norm (unitSlab h 1) (subtractSlabAxialMean h 1 W)
          ≤ Real.sqrt (∫ x in unitSlab h 1, ‖subtractSlabAxialMean h 1 W x‖ ^ 2) :=
            l2Norm_le_sqrt_integral hV₂_mem
      _ ≤ CK * Real.sqrt (∫ x in unitSlab h 1, strainDensity (G x)) := by
            linarith [hV_rem, Real.sqrt_nonneg (∫ x in unitSlab h 1, gradientDensity (G x))]
      _ ≤ CK * (2 * D₀) := mul_le_mul_of_nonneg_left hStrain_le hCK.le
  have hP_l2_le : l2Norm (unitSlab h 1) p ≤ CP * (2 * D₀ + Cdata * (BF + BΦ + Bg)) := by
    calc
      l2Norm (unitSlab h 1) p ≤ Real.sqrt (∫ x in unitSlab h 1, p x ^ 2) := by
        simpa only [Real.norm_eq_abs, sq_abs] using l2Norm_le_sqrt_integral hSol.pressure_memLp
      _ ≤ CP * (Real.sqrt (∫ x in unitSlab h 1, strainDensity (G x)) +
            Real.sqrt (∫ x in unitSlab h 1, gradientDensity (orthogonalTensorAverage Φ x)) +
            Real.sqrt (∫ x in unitSlab h 1, ‖orthogonalAverage F x‖ ^ 2) +
            Real.sqrt (∫ q : ℝ × Real.Angle, ‖wallOrbitMean h g q.2 q.1‖ ^ 2 ∂lateralMeasure h 1)) :=
          hP_rem
      _ ≤ CP * (2 * D₀ + Cdata * (BF + BΦ + Bg)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCP.le
          linarith [hStrain_le, hDataL2_le]
  let B_total : ℝ := C_local * (D₀ + BF + BΦ + Bq + Bg)
  have hB_total : 0 ≤ B_total := by dsimp [B_total]; positivity
  let cW : Cartesian := slabAxialMean h 1 W • axialUnit
  have hLocalCover : ∀ c : closure (unitSlab h (1 / 2)),
      ∃ (ur_c : Cartesian → Cartesian) (pr_c : Cartesian → ℝ)
        (Ju_c : ClosedPatchJets (unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀) ur_c (k + 1))
        (Jp_c : ClosedPatchJets (unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀) pr_c k),
        ur_c =ᵐ[volume.restrict (unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀)] W ∧
        pr_c =ᵐ[volume.restrict (unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀)] p ∧
        Ju_c.HolderBound β (fun j => if j = 0 then B_total + ‖cW‖ else B_total) B_total ∧
        Jp_c.HolderBound β (fun _ => B_total) B_total := by
    intro c
    obtain ⟨x₀, hx₀, hDist_cx₀⟩ := Metric.mem_closure_iff.mp c.2 R₀ hR₀
    have hBallSub : Metric.ball (c : Cartesian) R₀ ⊆ Metric.ball x₀ (ρ₂ / 2) := by
      intro y hy
      have h1 : dist y (c : Cartesian) < R₀ := hy
      have h2 : dist (c : Cartesian) x₀ < R₀ := hDist_cx₀
      exact (dist_triangle y (c : Cartesian) x₀).trans_lt (by dsimp [R₀] at h1 h2 ⊢; linarith only [h1, h2])
    have hHalfSub : unitSlab h (1 / 2) ⊆ unitSlab h 1 := fun x hx =>
      ⟨lt_of_lt_of_le hx.1 (by norm_num), hx.2⟩
    have hPatchSub : unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀ ⊆
        unitSlab h 1 ∩ Metric.ball x₀ (ρ₂ / 2) :=
      inter_subset_inter hHalfSub hBallSub
    have hOpenPc : IsOpen (unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀) :=
      hOpenHalf.inter Metric.isOpen_ball
    have hOpenQ₀ : IsOpen (unitSlab h 1 ∩ Metric.ball x₀ ρ₂) :=
      hOpen.inter Metric.isOpen_ball
    have hAxial : Metric.ball x₀ ρ₂ ⊆ {x : Cartesian | |x 2| < 1} := by
      intro x hx
      have hDist : |x 2 - x₀ 2| ≤ dist x x₀ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs, Real.dist_eq, dist_eq_norm] using
          PiLp.norm_apply_le (x - x₀) 2
      have hxZ : -(1 / 2 : ℝ) < x₀ 2 ∧ x₀ 2 < 1 / 2 := abs_lt.mp hx₀.1
      have hd : dist x x₀ < ρ₂ := hx
      have hDiff : |x 2 - x₀ 2| < 1 / 4 := (hDist.trans_lt hd).trans_le hρ₂_le
      have hDiff' := abs_lt.mp hDiff
      have hLow : (-1 : ℝ) < x 2 := by linarith only [hxZ.1, hDiff'.1]
      have hHigh : x 2 < (1 : ℝ) := by linarith only [hxZ.2, hDiff'.2]
      exact abs_lt.mpr ⟨hLow, hHigh⟩
    have hLocal_res : ∀ (χ : LocalChart (unitSlab h 1) x₀ ρ₂ (max 2 (k + 1)) β Kchart),
        (∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ Metric.ball x₀ ρ₂ →
          χ.wallPairing (orbitVector K_mean.value) ψ = lateralPairing h 1 ψ (wallOrbitMean h g)) →
        χ.TractionData (orbitVector K_mean.value) k β (Cwall * Bg) →
        ∃ (ur_c : Cartesian → Cartesian) (pr_c : Cartesian → ℝ)
          (Ju_c : ClosedPatchJets (unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀) ur_c (k + 1))
          (Jp_c : ClosedPatchJets (unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀) pr_c k),
          ur_c =ᵐ[volume.restrict (unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀)] W ∧
          pr_c =ᵐ[volume.restrict (unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀)] p ∧
          Ju_c.HolderBound β (fun j => if j = 0 then B_total + ‖cW‖ else B_total) B_total ∧
          Jp_c.HolderBound β (fun _ => B_total) B_total := by
      intro χ hWall hTract
      have hLocSol := localWeakSolution_of_slabWeakIdentity hSol hOpen hBound hΦCont hΦ₂ hF₂
        hΦAvg₂ hg_cont hAxial (χ.wallPairing) hWall
      obtain ⟨ur, pr, Bu, Bp, hurAe, hprAe, hHoldUr, hHoldPr, hEst, _⟩ :=
        hLocalA5 (unitSlab h 1) x₀ χ (subtractSlabAxialMean h 1 W) G p
          (orthogonalAverage F) (orthogonalTensorAverage Φ) q (orbitVector K_mean.value)
          BF BΦ Bq (Cwall * Bg) hLocSol
          (forceBound_restrict hOpenQ₀ inter_subset_left hAvgForceF)
          (holderData_restrict hOpenQ₀ inter_subset_left hHoldΦ_avg)
          (holderData_restrict hOpenQ₀ inter_subset_left hHoldq)
          hTract
      have huL2_le : l2Norm (unitSlab h 1 ∩ Metric.ball x₀ ρ₂) (subtractSlabAxialMean h 1 W) ≤
          CK * (2 * D₀) :=
        (l2Norm_mono inter_subset_left hV₂_mem).trans hV_l2_le
      have hpL2_le : l2Norm (unitSlab h 1 ∩ Metric.ball x₀ ρ₂) p ≤
          CP * (2 * D₀ + Cdata * (BF + BΦ + Bg)) :=
        (l2Norm_mono inter_subset_left hSol.pressure_memLp).trans hP_l2_le
      have hBuBp_le : Bu + Bp ≤ B_total := by
        calc
          Bu + Bp ≤ C_A5 * (BF + BΦ + Bq + Cwall * Bg +
              l2Norm (unitSlab h 1 ∩ Metric.ball x₀ ρ₂) (subtractSlabAxialMean h 1 W) +
              l2Norm (unitSlab h 1 ∩ Metric.ball x₀ ρ₂) p) := hEst
          _ ≤ C_A5 * (BF + BΦ + Bq + Cwall * Bg + CK * (2 * D₀) +
              CP * (2 * D₀ + Cdata * (BF + BΦ + Bg))) :=
              mul_le_mul_of_nonneg_left (by linarith only [huL2_le, hpL2_le]) hC_A5
          _ ≤ B_total := by
              dsimp [B_total, C_local]
              have hSum_le : 0 ≤ D₀ + BF + BΦ + Bq + Bg :=
                add_nonneg (add_nonneg (add_nonneg (add_nonneg hD₀_nonneg hBF) hBΦ) hBq) hBg
              have hCwall_term : Cwall * Bg ≤ Cwall * (D₀ + BF + BΦ + Bq + Bg) :=
                mul_le_mul_of_nonneg_left (by linarith only [hD₀_nonneg, hBF, hBΦ, hBq]) hCwall
              have hCdata_term : Cdata * (BF + BΦ + Bg) ≤ Cdata * (D₀ + BF + BΦ + Bq + Bg) :=
                mul_le_mul_of_nonneg_left (by linarith only [hD₀_nonneg, hBq]) hCdata.le
              have h1_term : BF + BΦ + Bq ≤ 1 * (D₀ + BF + BΦ + Bq + Bg) := by
                linarith only [hD₀_nonneg, hBg]
              have hCK_term : CK * (2 * D₀) ≤ (2 * CK) * (D₀ + BF + BΦ + Bq + Bg) := by
                have h2 : 2 * D₀ ≤ 2 * (D₀ + BF + BΦ + Bq + Bg) := by
                  linarith only [hBF, hBΦ, hBq, hBg]
                calc
                  CK * (2 * D₀) ≤ CK * (2 * (D₀ + BF + BΦ + Bq + Bg)) :=
                    mul_le_mul_of_nonneg_left h2 hCK.le
                  _ = (2 * CK) * (D₀ + BF + BΦ + Bq + Bg) := by ring
              have hCP_term : CP * (2 * D₀ + Cdata * (BF + BΦ + Bg)) ≤
                  CP * (2 + Cdata) * (D₀ + BF + BΦ + Bq + Bg) := by
                have h2 : 2 * D₀ ≤ 2 * (D₀ + BF + BΦ + Bq + Bg) := by
                  linarith only [hBF, hBΦ, hBq, hBg]
                calc
                  CP * (2 * D₀ + Cdata * (BF + BΦ + Bg))
                      ≤ CP * (2 * (D₀ + BF + BΦ + Bq + Bg) +
                          Cdata * (D₀ + BF + BΦ + Bq + Bg)) :=
                        mul_le_mul_of_nonneg_left (add_le_add h2 hCdata_term) hCP.le
                  _ = CP * (2 + Cdata) * (D₀ + BF + BΦ + Bq + Bg) := by ring
              have hRest : BF + BΦ + Bq + Cwall * Bg + CK * (2 * D₀) +
                  CP * (2 * D₀ + Cdata * (BF + BΦ + Bg)) ≤
                  (1 + Cwall + 2 * CK + CP * (2 + Cdata)) * (D₀ + BF + BΦ + Bq + Bg) := by
                linarith only [h1_term, hCwall_term, hCK_term, hCP_term]
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hRest hC_A5
      have hBu0 : 0 ≤ Bu := holderData_nonneg hHoldUr
      have hBp0 : 0 ≤ Bp := holderData_nonneg hHoldPr
      have hBu_le : Bu ≤ B_total := by linarith only [hBuBp_le, hBp0]
      have hBp_le : Bp ≤ B_total := by linarith only [hBuBp_le, hBu0]
      obtain ⟨Ju, Mu, Hu, hBdu, hSumu⟩ := hHoldUr
      obtain ⟨Jp, Mp, Hp, hBdp, hSump⟩ := hHoldPr
      have hMu_le : ∀ j ≤ k + 1, Mu j ≤ B_total := fun j hj =>
        (((Finset.single_le_sum (fun i hi =>
          hBdu.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
          (le_add_of_nonneg_right hBdu.H_nonneg)).trans hSumu).trans hBu_le
      have hHu_le : Hu ≤ B_total :=
        ((le_add_of_nonneg_left (Finset.sum_nonneg fun i hi =>
          hBdu.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).trans hSumu).trans hBu_le
      have hMp_le : ∀ j ≤ k, Mp j ≤ B_total := fun j hj =>
        (((Finset.single_le_sum (fun i hi =>
          hBdp.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
          (le_add_of_nonneg_right hBdp.H_nonneg)).trans hSump).trans hBp_le
      have hHp_le : Hp ≤ B_total :=
        ((le_add_of_nonneg_left (Finset.sum_nonneg fun i hi =>
          hBdp.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).trans hSump).trans hBp_le
      let Ju_r := Ju.restrict hOpenPc hPatchSub
      let Jp_r := Jp.restrict hOpenPc hPatchSub
      let Ju_add := closedPatchJetsAdd Ju_r (closedPatchJetsConst hOpenPc cW (k + 1))
      have hJu_bd : Ju_add.HolderBound β (fun j => if j = 0 then B_total + ‖cW‖ else B_total) B_total :=
        closedPatchJets_add_const_holderBound hOpenPc hs hB_total
          (hBdu.restrict hOpenPc hPatchSub) hMu_le hHu_le cW
      have hJp_bd_raw := hBdp.restrict hOpenPc hPatchSub
      have hJp_bd : Jp_r.HolderBound β (fun _ => B_total) B_total :=
        ⟨fun _ _ => hB_total, hB_total,
          fun j hj x hx => (hJp_bd_raw.jet_le j hj x hx).trans (hMp_le j hj),
          fun x hx y hy hxy => (hJp_bd_raw.increment_le x hx y hy hxy).trans
            (mul_le_mul_of_nonneg_right hHp_le (Real.rpow_nonneg dist_nonneg _))⟩
      have hurAe_sub : ur =ᵐ[volume.restrict (unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀)]
          subtractSlabAxialMean h 1 W :=
        ae_restrict_of_ae_restrict_of_subset hPatchSub hurAe
      have hprAe_sub : pr =ᵐ[volume.restrict (unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀)] p :=
        ae_restrict_of_ae_restrict_of_subset hPatchSub hprAe
      have hWAe_sub : (fun x => ur x + cW) =ᵐ[
          volume.restrict (unitSlab h (1 / 2) ∩ Metric.ball (c : Cartesian) R₀)] W := by
        filter_upwards [hurAe_sub] with x hx
        rw [hx]
        change W x - cW + cW = W x
        abel
      exact ⟨fun x => ur x + cW, pr, Ju_add, Jp_r, hWAe_sub, hprAe_sub, hJu_bd, hJp_bd⟩
    rcases halfSlab_local_cover hK₀ (by norm_num : (0 : ℝ) < 1 / 8) le_rfl
        (fun z hz => (hHeight z hz).1) hLip hx₀ with
      hIntBall | ⟨θ, hx₀Rot, hBall1, hBall2⟩
    · have hIntBall₂ : Metric.ball x₀ ρ₂ ⊆ unitSlab h 1 :=
        (Metric.ball_subset_ball hρ₂_lt.le).trans hIntBall
      refine hLocal_res (LocalChart.interior hIntBall₂) ?_ (mul_nonneg hCwall hBg)
      intro ψ _ _ hψBall
      exact (interior_lateralPairing_eq_zero (fun z hz => (by norm_num : (0 : ℝ) < 9 / 10).trans_le
        (hHeight z hz).1) hIntBall₂ hψBall (wallOrbitMean h g)).symm
    · obtain ⟨χ_b, he, ha, hTract_b⟩ := hSideChart Jh hHeight hBud₀ hx₀Rot hBall1 hBall2
      refine hLocal_res (LocalChart.boundary χ_b) ?_ (hTract_b K_mean hBud_K_mean)
      intro ψ hψCont hψSupp hψBall
      exact sideBoundaryChart_wallPairing hρ₂ hρ₂_lt hDiff_h (fun z hz => (hHeight z hz).1)
        hBall1 hBall2 χ_b (le_trans (by norm_num : 1 ≤ 2) hk_max) he ha hg_cont hKCont
        (fun z hz => K_mean.value_eq hz) hψCont.continuous hψSupp hψBall
  choose ur_c pr_c Ju_c Jp_c hCover using hLocalCover
  let M_W : ℕ → ℝ := fun j => if j = 0 then B_total + ‖cW‖ else B_total
  have hMW_nonneg : ∀ j ≤ k + 1, 0 ≤ M_W j := fun j _ => by dsimp [M_W]; split_ifs <;> positivity
  obtain ⟨Wr, KW, hWrAe, hKW_bd, _⟩ := exists_closedPatchRepresentative_of_local (μ := volume)
    hOpenHalf hR₀ hβ₀.le hMW_nonneg hB_total fun c =>
      ⟨ur_c c, Ju_c c, (hCover c).1, (hCover c).2.2.1⟩
  obtain ⟨pr, Kp, hprAe, hKp_bd, _⟩ := exists_closedPatchRepresentative_of_local (μ := volume)
    hOpenHalf hR₀ hβ₀.le (fun _ _ => hB_total) hB_total fun c =>
      ⟨pr_c c, Jp_c c, (hCover c).2.1, (hCover c).2.2.2⟩
  have hMW_s : M_W (k + 1) = B_total := by simp [M_W]
  have hMax_eq : max B_total (2 * B_total / R₀ ^ β) = max 1 (2 / R₀ ^ β) * B_total := by
    calc
      max B_total (2 * B_total / R₀ ^ β)
          = max (1 * B_total) ((2 / R₀ ^ β) * B_total) := by congr 1 <;> ring
      _ = max 1 (2 / R₀ ^ β) * B_total := (max_mul_of_nonneg 1 (2 / R₀ ^ β) hB_total).symm
  have hSum_W : (∑ i ∈ Finset.Ico 1 (k + 1 + 1), M_W i) + max B_total (2 * M_W (k + 1) / R₀ ^ β) ≤
      C_glue * B_total := by
    have hIco : ∑ i ∈ Finset.Ico 1 (k + 1 + 1), M_W i = ∑ _i ∈ Finset.Ico 1 (k + 1 + 1), B_total := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hi).1
      simp [M_W, hi0]
    rw [hIco, hMW_s, hMax_eq, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
    dsimp [C_glue]
    linarith only
  have hSum_p : (∑ _i ∈ Finset.range (k + 1), B_total) + max B_total (2 * B_total / R₀ ^ β) ≤
      C_glue * B_total := by
    rw [hMax_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [C_glue]
    linarith only
  refine ⟨Wr, pr, C_glue * B_total, C_glue * B_total, hWrAe, hprAe,
    ⟨KW, M_W, max B_total (2 * M_W (k + 1) / R₀ ^ β), hKW_bd, hSum_W⟩,
    ⟨Kp, fun _ => B_total, max B_total (2 * B_total / R₀ ^ β), hKp_bd, hSum_p⟩, ?_⟩
  have hFinalEq : C_glue * B_total + C_glue * B_total = C_final * (D₀ + BF + BΦ + Bq + Bg) := by
    dsimp [B_total, C_final]
    ring
  exact hFinalEq.le

/-- Lemma B.1 on geometric-radius slabs. -/
theorem result : Lemma01Statement.statement :=
  of_inputs AppA.Lemma05.result.2

end

end DropFormation.Manuscript.AppB.Lemma01
