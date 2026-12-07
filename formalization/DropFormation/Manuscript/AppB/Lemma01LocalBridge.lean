import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppB.Lemma01AverageEssentialSup
import DropFormation.Manuscript.AppB.Lemma01Estimate
import DropFormation.Manuscript.AppB.Lemma01MeanSubtractionH1
import DropFormation.Manuscript.AppB.Lemma01OrthogonalJetAverage
import DropFormation.Manuscript.AppB.Lemma01PatchRepresentatives
import DropFormation.Manuscript.AppB.Lemma01PolarJets
import DropFormation.Manuscript.AppB.Lemma01Remainders
import DropFormation.Manuscript.AppB.Lemma01SideChart
import DropFormation.Manuscript.AppB.Lemma01SideFlattening
import DropFormation.Manuscript.AppB.Lemma01SideTractionChart
import DropFormation.Manuscript.AppB.Lemma01SideVolume
import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppB.Lemma01SymmetricRepresentative
import DropFormation.Manuscript.AppB.Lemma01SymmetricWeakLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Local chart and traction bridge for Lemma B.1

Transfers the closed Hölder lateral traction data, side flattening charts,
and orthogonally averaged weak formulation of Lemma B.1 into the
`BoundaryChart`, `LocalChart`, `TractionData`, and `LocalWeakSolution`
hypotheses of Appendix A.5 (`Lemma05Statement`).
-/

namespace DropFormation.Manuscript.AppB.Lemma01LocalBridge

open Filter MeasureTheory Set ContinuousLinearMap
open AppA.Lemma03LocalMollify AppA.Lemma05ClosedPatchAlgebra AppA.Lemma05Statement
open AppC.Lemma02Stress
open Lemma01MeanSubtraction Lemma01PhysicalPressure
open Lemma01OrthogonalAction Lemma01OrbitMeasure Lemma01PolarAverage Lemma01PolarJets
open Lemma01SideChart Lemma01SideFlattening Lemma01SideTractionChart Lemma01Statement
open Lemma01TensorAverage Lemma01VectorAverage Lemma01WeakSymmetry ScreenedPressureSlab
open scoped BigOperators ContDiff InnerProductSpace Topology

noncomputable section

section PolarSlice

private def sliceEmbed (θ z : ℝ) : Transverse := WithLp.toLp 2 ![θ, z]

private def sliceDir : Transverse := WithLp.toLp 2 ![0, 1]

private def sliceDirCLM : ℝ →L[ℝ] Transverse :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) sliceDir

private theorem norm_sliceDir : ‖sliceDir‖ = 1 := by
  have hsq : ‖sliceDir‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [sliceDir, Fin.sum_univ_two]
  nlinarith [norm_nonneg sliceDir]

private theorem norm_sliceDirCLM_le : ‖sliceDirCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
  change ‖t • sliceDir‖ ≤ 1 * ‖t‖
  rw [norm_smul, norm_sliceDir, mul_one, one_mul]

private theorem sliceEmbed_mapsTo (θ : ℝ) :
    MapsTo (sliceEmbed θ) (Ioo (-1 : ℝ) 1) lateralParameters := by
  intro z hz
  change |(WithLp.toLp 2 ![θ, z] : Transverse) 1| < 1
  simpa using abs_lt.mpr hz

private theorem continuous_sliceEmbed (θ : ℝ) : Continuous (sliceEmbed θ) := by
  have hAff : sliceEmbed θ = fun t : ℝ => sliceEmbed θ 0 + sliceDirCLM t := by
    funext t
    ext i
    fin_cases i <;> simp [sliceEmbed, sliceDirCLM, sliceDir, smul_eq_mul]
  rw [hAff]
  exact continuous_const.add sliceDirCLM.continuous

private theorem continuous_sliceEmbed_uncurry : Continuous (fun p : ℝ × ℝ => sliceEmbed p.2 p.1) := by
  have hAff : (fun p : ℝ × ℝ => sliceEmbed p.2 p.1) =
      fun p : ℝ × ℝ => p.2 • WithLp.toLp 2 ![1, 0] + p.1 • sliceDir := by
    funext p
    ext i
    fin_cases i <;> simp [sliceEmbed, sliceDir, smul_eq_mul]
  rw [hAff]
  exact (continuous_snd.smul continuous_const).add (continuous_fst.smul continuous_const)

private theorem sliceEmbed_mem_closure (θ : ℝ) {z : ℝ} (hz : z ∈ closure (Ioo (-1 : ℝ) 1)) :
    sliceEmbed θ z ∈ closure lateralParameters := by
  obtain ⟨az, haz_mem, haz_tend⟩ := mem_closure_iff_seq_limit.mp hz
  exact mem_closure_of_tendsto ((continuous_sliceEmbed θ).continuousAt.tendsto.comp haz_tend)
    (Eventually.of_forall fun n => sliceEmbed_mapsTo θ (haz_mem n))

private theorem sliceEmbed_uncurry_mapsTo :
    MapsTo (fun p : ℝ × ℝ => sliceEmbed p.2 p.1) (closure (Ioo (-1 : ℝ) 1) ×ˢ univ)
      (closure lateralParameters) := fun p hp => sliceEmbed_mem_closure p.2 hp.1

private theorem dist_sliceEmbed (θ z₁ z₂ : ℝ) : dist (sliceEmbed θ z₁) (sliceEmbed θ z₂) = dist z₁ z₂ := by
  have hSub : sliceEmbed θ z₁ - sliceEmbed θ z₂ = sliceDirCLM (z₁ - z₂) := by
    ext i
    fin_cases i <;> simp [sliceEmbed, sliceDirCLM, sliceDir, smul_eq_mul]
  rw [dist_eq_norm, hSub]
  change ‖(z₁ - z₂) • sliceDir‖ = dist z₁ z₂
  rw [norm_smul, norm_sliceDir, mul_one, Real.norm_eq_abs, Real.dist_eq]

private theorem hasFDerivWithinAt_sliceEmbed (θ z : ℝ) :
    HasFDerivWithinAt (sliceEmbed θ) sliceDirCLM (Ioo (-1 : ℝ) 1) z := by
  have hAff : sliceEmbed θ = fun t : ℝ => sliceEmbed θ 0 + sliceDirCLM t := by
    funext t
    ext i
    fin_cases i <;> simp [sliceEmbed, sliceDirCLM, sliceDir, smul_eq_mul]
  rw [hAff]
  exact (sliceDirCLM.hasFDerivAt.const_add (sliceEmbed θ 0)).hasFDerivWithinAt

private theorem contDiff_sliceEmbed (θ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (sliceEmbed θ) := by
  have hAff : sliceEmbed θ = fun t : ℝ => sliceEmbed θ 0 + sliceDirCLM t := by
    funext t
    ext i
    fin_cases i <;> simp [sliceEmbed, sliceDirCLM, sliceDir, smul_eq_mul]
  rw [hAff]
  exact contDiff_const.add sliceDirCLM.contDiff

private def slicePostComp (j : ℕ) :
    SpatialJet Transverse Cartesian j →L[ℝ] SpatialJet ℝ Cartesian j :=
  LinearMap.mkContinuous
    { toFun := fun T => T.compContinuousLinearMap (fun _ => sliceDirCLM)
      map_add' := fun T₁ T₂ => by ext v; simp
      map_smul' := fun c T => by ext v; simp }
    1
    (fun T => by
      refine (T.norm_compContinuousLinearMap_le (fun _ => sliceDirCLM)).trans ?_
      have hProd : (∏ _i : Fin j, ‖sliceDirCLM‖) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_sliceDirCLM_le)
      rw [one_mul]
      exact mul_le_of_le_one_right (norm_nonneg T) hProd)

private def sliceJet {h : ℝ → ℝ} {g : Cartesian → Cartesian} {k : ℕ}
    (J : ClosedPatchJets lateralParameters (polarTraction h g) k) (θ : ℝ)
    (j : ℕ) (z : ℝ) : SpatialJet ℝ Cartesian j :=
  slicePostComp j (J.jet j (sliceEmbed θ z))

private theorem norm_sliceJet_le {h : ℝ → ℝ} {g : Cartesian → Cartesian} {k : ℕ}
    (J : ClosedPatchJets lateralParameters (polarTraction h g) k) (θ : ℝ) (j : ℕ) (z : ℝ) :
    ‖sliceJet J θ j z‖ ≤ ‖J.jet j (sliceEmbed θ z)‖ := by
  refine ((J.jet j (sliceEmbed θ z)).norm_compContinuousLinearMap_le (fun _ => sliceDirCLM)).trans ?_
  have hProd : (∏ _i : Fin j, ‖sliceDirCLM‖) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_sliceDirCLM_le)
  exact mul_le_of_le_one_right (norm_nonneg _) hProd

private theorem norm_sliceJet_sub_le {h : ℝ → ℝ} {g : Cartesian → Cartesian} {k : ℕ}
    (J : ClosedPatchJets lateralParameters (polarTraction h g) k) (θ : ℝ) (j : ℕ) (z₁ z₂ : ℝ) :
    ‖sliceJet J θ j z₁ - sliceJet J θ j z₂‖ ≤
      ‖J.jet j (sliceEmbed θ z₁) - J.jet j (sliceEmbed θ z₂)‖ := by
  change ‖(J.jet j (sliceEmbed θ z₁) - J.jet j (sliceEmbed θ z₂)).compContinuousLinearMap
      (fun _ => sliceDirCLM)‖ ≤ _
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hProd : (∏ _i : Fin j, ‖sliceDirCLM‖) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_sliceDirCLM_le)
  exact mul_le_of_le_one_right (norm_nonneg _) hProd

private theorem sliceJet_agree {h : ℝ → ℝ} {g : Cartesian → Cartesian} {k : ℕ}
    (J : ClosedPatchJets lateralParameters (polarTraction h g) k) (θ : ℝ) :
    ∀ j ≤ k, ∀ z ∈ Ioo (-1 : ℝ) 1,
      sliceJet J θ j z = iteratedFDerivWithin ℝ j (polarPullback h g (θ : Real.Angle)) (Ioo (-1 : ℝ) 1) z := by
  intro j
  induction j with
  | zero =>
    intro hj z hz
    apply ContinuousMultilinearMap.ext
    intro m
    have hm : m = 0 := Subsingleton.elim m 0
    subst hm
    have hE : sliceEmbed θ z ∈ lateralParameters := sliceEmbed_mapsTo θ hz
    have hA := congrArg (fun T : SpatialJet Transverse Cartesian 0 => T 0) (J.agree 0 hj hE)
    simp only [iteratedFDerivWithin_zero_eq_comp] at hA ⊢
    change J.jet 0 (sliceEmbed θ z) (fun _ => sliceDirCLM 0) = polarPullback h g (θ : Real.Angle) z
    have hZ0 : (fun _ : Fin 0 => sliceDirCLM 0) = (0 : Fin 0 → Transverse) := Subsingleton.elim _ _
    rw [hZ0, hA]
    rfl
  | succ j ih =>
    intro hj z hz
    have hjk : j ≤ k := Nat.le_of_succ_le hj
    have hEqOpen : EqOn (sliceJet J θ j)
        (iteratedFDerivWithin ℝ j (polarPullback h g (θ : Real.Angle)) (Ioo (-1 : ℝ) 1))
        (Ioo (-1 : ℝ) 1) := fun y hy => ih hjk y hy
    have hJetDeriv := (hasFDerivWithinAt_jet J hj (sliceEmbed_mapsTo θ hz)).comp z
      (hasFDerivWithinAt_sliceEmbed θ z) (sliceEmbed_mapsTo θ)
    have hPost := (slicePostComp j).hasFDerivAt.comp_hasFDerivWithinAt z hJetDeriv
    have hDerivVal : HasFDerivWithinAt (sliceJet J θ j)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ) Cartesian)
          (sliceJet J θ (j + 1) z))
        (Ioo (-1 : ℝ) 1) z := by
      refine hPost.congr_fderiv (ContinuousLinearMap.ext fun t => ?_)
      apply ContinuousMultilinearMap.ext
      intro m
      change J.jet (j + 1) (sliceEmbed θ z)
          (Fin.cons (sliceDirCLM t) (fun i => sliceDirCLM (m i))) =
        J.jet (j + 1) (sliceEmbed θ z)
          (fun i => sliceDirCLM ((Fin.cons t m : Fin (j + 1) → ℝ) i))
      congr 1
      apply funext
      intro i
      cases i using Fin.cases <;> rfl
    have hIter := hDerivVal.congr hEqOpen.symm (hEqOpen hz).symm
    have hFd : fderivWithin ℝ
        (iteratedFDerivWithin ℝ j (polarPullback h g (θ : Real.Angle)) (Ioo (-1 : ℝ) 1))
        (Ioo (-1 : ℝ) 1) z =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ) Cartesian)
          (sliceJet J θ (j + 1) z) :=
      hIter.fderivWithin (isOpen_Ioo.uniqueDiffOn z hz)
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    change sliceJet J θ (j + 1) z =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ) Cartesian).symm
        (fderivWithin ℝ
          (iteratedFDerivWithin ℝ j (polarPullback h g (θ : Real.Angle)) (Ioo (-1 : ℝ) 1))
          (Ioo (-1 : ℝ) 1) z)
    rw [hFd, LinearIsometryEquiv.symm_apply_apply]

private def sliceClosedPatchJets {h : ℝ → ℝ} {g : Cartesian → Cartesian} {k : ℕ}
    (J : ClosedPatchJets lateralParameters (polarTraction h g) k) (θ : ℝ) :
    ClosedPatchJets (Ioo (-1 : ℝ) 1) (polarPullback h g (θ : Real.Angle)) k where
  isOpen := isOpen_Ioo
  contDiffOn := by
    change ContDiffOn ℝ k (polarTraction h g ∘ sliceEmbed θ) (Ioo (-1 : ℝ) 1)
    exact J.contDiffOn.comp ((contDiff_sliceEmbed θ).contDiffOn.of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))) (sliceEmbed_mapsTo θ)
  jet := sliceJet J θ
  agree := sliceJet_agree J θ
  continuous j hj :=
    (slicePostComp j).continuous.comp_continuousOn
      ((J.continuous j hj).comp (continuous_sliceEmbed θ).continuousOn
        fun _ hz => sliceEmbed_mem_closure θ hz)

private theorem isOpen_lateralParameters : IsOpen lateralParameters := by
  change IsOpen {w : Transverse | |w 1| < 1}
  exact isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const

private theorem iteratedFDeriv_comp_add_right {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (f : E → F) (c x : E) :
    iteratedFDeriv ℝ j (fun w => f (w + c)) x = iteratedFDeriv ℝ j f (x + c) := by
  induction j generalizing x with
  | zero => simp [iteratedFDeriv_zero_eq_comp]
  | succ j ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    have hFun : iteratedFDeriv ℝ j (fun w => f (w + c)) = fun w => iteratedFDeriv ℝ j f (w + c) :=
      funext ih
    rw [hFun]
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm
        (fderiv ℝ (fun w => iteratedFDeriv ℝ j f (w + c)) x) = _
    rw [fderiv_comp_add_right]
    rfl

private theorem sliceEmbed_periodic_jet {h : ℝ → ℝ} {g : Cartesian → Cartesian} {k : ℕ}
    (J : ClosedPatchJets lateralParameters (polarTraction h g) k)
    (θ₁ θ₂ : ℝ) (hθ : (θ₁ : Real.Angle) = (θ₂ : Real.Angle))
    (j : ℕ) (hj : j ≤ k) {z : ℝ} (hz : z ∈ closure (Ioo (-1 : ℝ) 1)) :
    J.jet j (sliceEmbed θ₁ z) = J.jet j (sliceEmbed θ₂ z) := by
  let d : ℝ := θ₂ - θ₁
  have hPer : EqOn (fun w : Transverse => polarTraction h g (w + WithLp.toLp 2 ![d, 0]))
      (polarTraction h g) lateralParameters := by
    intro w _hw
    simp only [polarTraction, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    have hAngle : ((w 0 + d : ℝ) : Real.Angle) = (w 0 : Real.Angle) := by
      rw [Real.Angle.coe_add]
      have hd : (d : Real.Angle) = 0 := by
        rw [show d = θ₂ - θ₁ from rfl, Real.Angle.coe_sub, hθ, sub_self]
      rw [hd, add_zero]
    rw [hAngle]
  have hShiftMap : MapsTo (fun w : Transverse => w + WithLp.toLp 2 ![d, 0])
      lateralParameters lateralParameters := by
    intro w hw
    change |(w + WithLp.toLp 2 ![d, 0]) 1| < 1
    change |w 1 + 0| < 1
    rw [add_zero]
    exact hw
  have hOnOpen : EqOn (fun y => J.jet j (sliceEmbed θ₁ y))
      (fun y => J.jet j (sliceEmbed θ₂ y)) (Ioo (-1 : ℝ) 1) := by
    intro y hy
    have hy₁ : sliceEmbed θ₁ y ∈ lateralParameters := sliceEmbed_mapsTo θ₁ hy
    have hy₂ : sliceEmbed θ₂ y ∈ lateralParameters := sliceEmbed_mapsTo θ₂ hy
    dsimp only
    rw [J.agree j hj hy₁, J.agree j hj hy₂]
    have hEqEmbed : sliceEmbed θ₂ y = sliceEmbed θ₁ y + WithLp.toLp 2 ![d, 0] := by
      ext i
      fin_cases i <;> simp [sliceEmbed, d]
    rw [hEqEmbed]
    have hD : iteratedFDerivWithin ℝ j (polarTraction h g) lateralParameters
        (sliceEmbed θ₁ y + WithLp.toLp 2 ![d, 0]) =
        iteratedFDeriv ℝ j (polarTraction h g) (sliceEmbed θ₁ y + WithLp.toLp 2 ![d, 0]) :=
      iteratedFDerivWithin_of_isOpen j isOpen_lateralParameters (hShiftMap hy₁)
    have hD1 : iteratedFDerivWithin ℝ j
        (fun w : Transverse => polarTraction h g (w + WithLp.toLp 2 ![d, 0]))
        lateralParameters (sliceEmbed θ₁ y) =
        iteratedFDeriv ℝ j (fun w : Transverse => polarTraction h g (w + WithLp.toLp 2 ![d, 0]))
          (sliceEmbed θ₁ y) :=
      iteratedFDerivWithin_of_isOpen j isOpen_lateralParameters hy₁
    have hShiftDeriv : iteratedFDerivWithin ℝ j
        (fun w : Transverse => polarTraction h g (w + WithLp.toLp 2 ![d, 0]))
        lateralParameters (sliceEmbed θ₁ y) =
        iteratedFDerivWithin ℝ j (polarTraction h g) lateralParameters
          (sliceEmbed θ₁ y + WithLp.toLp 2 ![d, 0]) := by
      rw [hD, hD1]
      exact iteratedFDeriv_comp_add_right j (polarTraction h g) (WithLp.toLp 2 ![d, 0])
        (sliceEmbed θ₁ y)
    rw [← hShiftDeriv]
    exact (iteratedFDerivWithin_congr hPer hy₁ j).symm
  have hC₁ : ContinuousOn (fun y => J.jet j (sliceEmbed θ₁ y)) (closure (Ioo (-1 : ℝ) 1)) :=
    (J.continuous j hj).comp (continuous_sliceEmbed θ₁).continuousOn fun _ hy =>
      sliceEmbed_mem_closure θ₁ hy
  have hC₂ : ContinuousOn (fun y => J.jet j (sliceEmbed θ₂ y)) (closure (Ioo (-1 : ℝ) 1)) :=
    (J.continuous j hj).comp (continuous_sliceEmbed θ₂).continuousOn fun _ hy =>
      sliceEmbed_mem_closure θ₂ hy
  exact hOnOpen.of_subset_closure hC₁ hC₂ subset_closure Subset.rfl hz

/-- Extracts the closed `k`-th axial Hölder budget for `polarMean (polarPullback h g)` from
the closed lateral `HolderData lateralParameters (polarTraction h g) k β Bg`. -/
theorem exists_closedPatchJets_polarMean_of_lateral {h : ℝ → ℝ} {g : Cartesian → Cartesian}
    {k : ℕ} {β Bg : ℝ}
    (hg : HolderData lateralParameters (polarTraction h g) k β Bg) :
    ∃ K : ClosedPatchJets (Ioo (-1 : ℝ) 1) (polarMean (polarPullback h g)) k,
      HolderBudget K β Bg := by
  obtain ⟨J, M, H, hBound, hSum⟩ := hg
  let Jθ : ∀ θ : Real.Angle, ClosedPatchJets (Ioo (-1 : ℝ) 1) (polarPullback h g θ) k := fun θ =>
    (sliceClosedPatchJets J θ.toReal).transfer (fun z _ => by
      simp only [polarPullback, Real.Angle.coe_toReal])
  have hJθ_eq : ∀ (t : ℝ) (j : ℕ) (hj : j ≤ k) {z : ℝ} (hz : z ∈ closure (Ioo (-1 : ℝ) 1)),
      (Jθ (t : Real.Angle)).jet j z = sliceJet J t j z := by
    intro t j hj z hz
    change sliceJet J (t : Real.Angle).toReal j z = sliceJet J t j z
    unfold sliceJet
    rw [sliceEmbed_periodic_jet J (t : Real.Angle).toReal t (Real.Angle.coe_toReal _) j hj hz]
  have hJoint : ∀ j ≤ k, ContinuousOn (fun p : ℝ × Real.Angle => (Jθ p.2).jet j p.1)
      (closure (Ioo (-1 : ℝ) 1) ×ˢ (univ : Set Real.Angle)) := by
    intro j hj
    rw [continuousOn_iff_continuous_domRestrict]
    let Q : IsOpenQuotientMap (Prod.map (id : ↥(closure (Ioo (-1 : ℝ) 1)) → _)
        (Real.Angle.coe : ℝ → Real.Angle)) :=
      IsOpenQuotientMap.id.prodMap
        (QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ) (N := AddSubgroup.zmultiples (2 * Real.pi)))
    let eHomeo : ↥(closure (Ioo (-1 : ℝ) 1) ×ˢ (univ : Set Real.Angle)) ≃ₜ
        ↥(closure (Ioo (-1 : ℝ) 1)) × Real.Angle :=
      { toFun := fun p => (⟨p.1.1, p.2.1⟩, p.1.2)
        invFun := fun p => ⟨(p.1.1, p.2), ⟨p.1.2, mem_univ _⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
        continuous_invFun :=
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _ }
    suffices hCont : Continuous (fun p : ↥(closure (Ioo (-1 : ℝ) 1)) × Real.Angle =>
        (Jθ p.2).jet j p.1.1) by
      exact hCont.comp eHomeo.continuous
    rw [← Q.continuous_comp_iff]
    let liftMap : ↥(closure (Ioo (-1 : ℝ) 1)) × ℝ → SpatialJet ℝ Cartesian j :=
      fun p => sliceJet J p.2 j p.1.1
    have hEqLift : (fun p : ↥(closure (Ioo (-1 : ℝ) 1)) × Real.Angle => (Jθ p.2).jet j p.1.1) ∘
        Prod.map id Real.Angle.coe = liftMap := by
      funext p
      exact hJθ_eq p.2 j hj p.1.2
    rw [hEqLift]
    have hBase : ContinuousOn (fun p : ℝ × ℝ => sliceJet J p.2 j p.1)
        (closure (Ioo (-1 : ℝ) 1) ×ˢ univ) :=
      (slicePostComp j).continuous.comp_continuousOn
        ((J.continuous j hj).comp continuous_sliceEmbed_uncurry.continuousOn
          sliceEmbed_uncurry_mapsTo)
    rw [continuousOn_iff_continuous_domRestrict] at hBase
    exact hBase.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd |>.subtype_mk
      fun p => ⟨p.1.2, mem_univ _⟩)
  have hBoundθ : ∀ θ : Real.Angle, (Jθ θ).HolderBound β M H := by
    intro θ
    refine ⟨hBound.M_nonneg, hBound.H_nonneg, ?_, ?_⟩
    · intro j hj z hz
      change ‖sliceJet J θ.toReal j z‖ ≤ M j
      exact (norm_sliceJet_le J θ.toReal j z).trans
        (hBound.jet_le j hj _ (sliceEmbed_mem_closure θ.toReal hz))
    · intro z₁ hz₁ z₂ hz₂ hne
      change ‖sliceJet J θ.toReal k z₁ - sliceJet J θ.toReal k z₂‖ ≤ H * dist z₁ z₂ ^ β
      refine (norm_sliceJet_sub_le J θ.toReal k z₁ z₂).trans ?_
      have hSne : sliceEmbed θ.toReal z₁ ≠ sliceEmbed θ.toReal z₂ := by
        intro heq
        apply hne
        have h1 := congrArg (fun v : Transverse => v 1) heq
        simpa [sliceEmbed] using h1
      rw [← dist_sliceEmbed θ.toReal z₁ z₂]
      exact hBound.increment_le _ (sliceEmbed_mem_closure θ.toReal hz₁)
        _ (sliceEmbed_mem_closure θ.toReal hz₂) hSne
  obtain ⟨K, hK⟩ := exists_holderBound_polarMean Jθ hJoint hBoundθ
  exact ⟨K, M, H, hK, hSum⟩

end PolarSlice

section OrbitVector

/-- Axisymmetric extension of an axial polar mean vector field `K : ℝ → Cartesian`
(whose angular component `K z 1` vanishes) to `Cartesian`. -/
def orbitVector (K : ℝ → Cartesian) (x : Cartesian) : Cartesian :=
  let r := ‖transversePart x‖
  if r = 0 then 0 else
    WithLp.toLp 2 ![(x 0 / r) * (K (x 2) 0), (x 1 / r) * (K (x 2) 0), K (x 2) 2]

theorem orbitVector_wallPoint {h : ℝ → ℝ} {g : Cartesian → Cartesian}
    (K : ℝ → Cartesian) (hK : ∀ z ∈ Ioo (-1 : ℝ) 1, K z = polarMean (polarPullback h g) z)
    (hG : ∀ z ∈ Ioo (-1 : ℝ) 1, Continuous (fun φ => g (wallPoint h φ z)))
    (hh : ∀ z ∈ Ioo (-1 : ℝ) 1, 0 < h z)
    (θ : Real.Angle) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    orbitVector K (wallPoint h θ z) = wallOrbitMean h g θ z := by
  have hz_pos : 0 < h z := hh z hz
  have hWall : wallPoint h θ z = WithLp.toLp 2 ![h z * θ.cos, h z * θ.sin, z] := wallPoint_eq h θ z
  have hNorm : ‖transversePart (wallPoint h θ z)‖ = h z := by
    rw [hWall]
    have hSq : ‖transversePart (WithLp.toLp 2 ![h z * θ.cos, h z * θ.sin, z])‖ ^ 2 = h z ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [transversePart, Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      calc
        (h z * θ.cos) ^ 2 + (h z * θ.sin) ^ 2 = h z ^ 2 * (θ.cos ^ 2 + θ.sin ^ 2) := by ring
        _ = h z ^ 2 * 1 := by rw [Real.Angle.cos_sq_add_sin_sq]
        _ = h z ^ 2 := mul_one _
    nlinarith [norm_nonneg (transversePart (WithLp.toLp 2 ![h z * θ.cos, h z * θ.sin, z])), hz_pos]
  have hRot : wallOrbitMean h g θ z = rotation θ (K z) := by
    rw [hK z hz]
    exact wallOrbitMean_eq θ (hG z hz)
  have hRotPolar : Continuous (fun φ => polarPullback h g φ z) := by
    change Continuous (fun φ => rotation (-φ) (g (wallPoint h φ z)))
    exact continuous_rotation_uncurry.comp (continuous_neg.prodMk (hG z hz))
  have hAng0 : K z 1 = 0 := by
    rw [hK z hz, polarMean_components hRotPolar]
    rfl
  rw [hRot, orbitVector, hNorm]
  simp only [hz_pos.ne', ↓reduceIte, hWall]
  induction θ using Real.Angle.induction_on with
  | h φ =>
    rw [rotation_real]
    ext i
    fin_cases i
    · simp only [rotateCartesian, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hAng0, mul_zero, sub_zero, Real.Angle.cos_coe, Real.Angle.sin_coe]
      have hz2 : (![h z * Real.cos φ, h z * Real.sin φ, z] : Fin 3 → ℝ) 2 = z := rfl
      rw [hz2]
      change h z * Real.cos φ / h z * K z 0 = Real.cos φ * K z 0
      field_simp [hz_pos.ne']
    · simp only [rotateCartesian, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hAng0, mul_zero, add_zero, Real.Angle.cos_coe, Real.Angle.sin_coe]
      have hz2 : (![h z * Real.cos φ, h z * Real.sin φ, z] : Fin 3 → ℝ) 2 = z := rfl
      rw [hz2]
      change h z * Real.sin φ / h z * K z 0 = Real.sin φ * K z 0
      field_simp [hz_pos.ne']
    · change K z 2 = K z 2
      rfl

theorem orbitVector_rotation (K : ℝ → Cartesian) (θ : Real.Angle) (x : Cartesian) :
    orbitVector K (rotation θ x) = rotation θ (orbitVector K x) := by
  have hNorm : ‖transversePart (rotation θ x)‖ = ‖transversePart x‖ := by
    induction θ using Real.Angle.induction_on with
    | h φ =>
      have hSq : ‖transversePart (rotation (φ : Real.Angle) x)‖ ^ 2 = ‖transversePart x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, rotation_real]
        simp only [transversePart, rotateCartesian, Fin.sum_univ_two, PiLp.toLp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        calc
          (Real.cos φ * x 0 - Real.sin φ * x 1) ^ 2 + (Real.sin φ * x 0 + Real.cos φ * x 1) ^ 2
              = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
          _ = 1 * (x 0 ^ 2 + x 1 ^ 2) := by rw [Real.cos_sq_add_sin_sq]
          _ = x 0 ^ 2 + x 1 ^ 2 := one_mul _
      nlinarith [norm_nonneg (transversePart (rotation (φ : Real.Angle) x)),
        norm_nonneg (transversePart x)]
  unfold orbitVector
  rw [hNorm]
  by_cases hr : ‖transversePart x‖ = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    induction θ using Real.Angle.induction_on with
    | h φ =>
      have hx2 : (![Real.cos φ * x 0 - Real.sin φ * x 1,
          Real.sin φ * x 0 + Real.cos φ * x 1, x 2] : Fin 3 → ℝ) 2 = x 2 := rfl
      rw [rotation_real, rotation_real]
      ext i
      fin_cases i
      · change (Real.cos φ * x 0 - Real.sin φ * x 1) / ‖transversePart x‖ *
            (K (![Real.cos φ * x 0 - Real.sin φ * x 1, Real.sin φ * x 0 + Real.cos φ * x 1, x 2] 2) 0) =
          Real.cos φ * (x 0 / ‖transversePart x‖ * K (x 2) 0) -
            Real.sin φ * (x 1 / ‖transversePart x‖ * K (x 2) 0)
        rw [hx2]
        ring
      · change (Real.sin φ * x 0 + Real.cos φ * x 1) / ‖transversePart x‖ *
            (K (![Real.cos φ * x 0 - Real.sin φ * x 1, Real.sin φ * x 0 + Real.cos φ * x 1, x 2] 2) 0) =
          Real.sin φ * (x 0 / ‖transversePart x‖ * K (x 2) 0) +
            Real.cos φ * (x 1 / ‖transversePart x‖ * K (x 2) 0)
        rw [hx2]
        ring
      · change K (![Real.cos φ * x 0 - Real.sin φ * x 1,
            Real.sin φ * x 0 + Real.cos φ * x 1, x 2] 2) 2 = K (x 2) 2
        rw [hx2]

theorem orbitVector_sideGraph {h : ℝ → ℝ} (K : ℝ → Cartesian) {y z : ℝ} (hz : 0 < h z)
    (hRad : 0 < h z ^ 2 - y ^ 2) :
    orbitVector K (WithLp.toLp 2 ![sideGraph h y z, y, z]) =
      WithLp.toLp 2 ![(sideGraph h y z / h z) * (K z 0), (y / h z) * (K z 0), K z 2] := by
  have hNorm : ‖transversePart (WithLp.toLp 2 ![sideGraph h y z, y, z])‖ = h z := by
    have hSq : ‖transversePart (WithLp.toLp 2 ![sideGraph h y z, y, z])‖ ^ 2 = h z ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [transversePart, Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sideGraph, Real.sq_sqrt hRad.le]
      ring
    nlinarith [norm_nonneg (transversePart (WithLp.toLp 2 ![sideGraph h y z, y, z])), hz]
  rw [orbitVector]
  simp only [hNorm, hz.ne', ↓reduceIte]
  rfl

end OrbitVector

section BallAffine

/-- Uniform `ClosedPatchJets` and `HolderBudget` for any affine map `w ↦ c₀ + L w` on a ball
`Metric.ball 0 R` (`0 < R`, `0 ≤ β ≤ 1`). -/
theorem exists_closedPatchJets_ballAffine {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R β : ℝ} (hR : 0 < R) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (c₀ : F) (L : E →L[ℝ] F) (k : ℕ) :
    ∃ J : ClosedPatchJets (Metric.ball (0 : E) R) (fun w => c₀ + L w) k,
      HolderBudget J β (‖c₀‖ + ‖L‖ * (R + max 1 (2 * R))) := by
  have hBall : IsOpen (Metric.ball (0 : E) R) := Metric.isOpen_ball
  have hCont : ContinuousOn (fun w : E => c₀ + L w) (closure (Metric.ball (0 : E) R)) :=
    (continuous_const.add L.continuous).continuousOn
  have hBound0 : ∀ w ∈ closure (Metric.ball (0 : E) R), ‖c₀ + L w‖ ≤ ‖c₀‖ + ‖L‖ * R := by
    intro w hw
    have hwClosed : w ∈ Metric.closedBall (0 : E) R :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hw
    have hwR : ‖w‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hwClosed
    calc
      ‖c₀ + L w‖ ≤ ‖c₀‖ + ‖L w‖ := norm_add_le _ _
      _ ≤ ‖c₀‖ + ‖L‖ * ‖w‖ := add_le_add le_rfl (L.le_opNorm w)
      _ ≤ ‖c₀‖ + ‖L‖ * R := add_le_add le_rfl (mul_le_mul_of_nonneg_left hwR (norm_nonneg L))
  cases k with
  | zero =>
    let J := closedPatchJetsZero hBall hCont (fun _ _ => rfl)
    refine ⟨J, fun _ => ‖c₀‖ + ‖L‖ * R, ‖L‖ * max 1 (2 * R),
      holderBound_closedPatchJetsZero hBall hCont (fun _ _ => rfl)
        (by positivity) (mul_nonneg (norm_nonneg L) (le_max_of_le_left zero_le_one))
        hBound0 ?_, ?_⟩
    · intro x hx y hy hxy
      have hxR : dist x 0 ≤ R :=
        closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hx
      have hyR : dist y 0 ≤ R :=
        closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hy
      have hDistMax : dist x y ≤ 2 * R := by
        calc
          dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
          _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
          _ ≤ R + R := add_le_add hxR hyR
          _ = 2 * R := by ring
      have hMap : ‖(c₀ + L x) - (c₀ + L y)‖ ≤ ‖L‖ * dist x y := by
        rw [show (c₀ + L x) - (c₀ + L y) = L (x - y) by simp [map_sub]]
        simpa only [dist_eq_norm] using L.le_opNorm (x - y)
      by_cases hd : dist x y ≤ 1
      · have hPos : 0 < dist x y := dist_pos.mpr hxy
        have hPow : dist x y ≤ dist x y ^ β := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hPos hd hβ₁
        calc
          ‖(c₀ + L x) - (c₀ + L y)‖ ≤ ‖L‖ * dist x y := hMap
          _ ≤ ‖L‖ * dist x y ^ β := mul_le_mul_of_nonneg_left hPow (norm_nonneg L)
          _ ≤ (‖L‖ * max 1 (2 * R)) * dist x y ^ β :=
              mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (norm_nonneg L) (le_max_left 1 (2 * R)))
                (Real.rpow_nonneg dist_nonneg _)
      · have hd1 : 1 ≤ dist x y := (not_le.mp hd).le
        have hPow : 1 ≤ dist x y ^ β := Real.one_le_rpow hd1 hβ₀
        calc
          ‖(c₀ + L x) - (c₀ + L y)‖ ≤ ‖L‖ * dist x y := hMap
          _ ≤ ‖L‖ * (2 * R) := mul_le_mul_of_nonneg_left hDistMax (norm_nonneg L)
          _ ≤ (‖L‖ * max 1 (2 * R)) * 1 := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (le_max_right 1 (2 * R)) (norm_nonneg L)
          _ ≤ (‖L‖ * max 1 (2 * R)) * dist x y ^ β :=
              mul_le_mul_of_nonneg_left hPow (mul_nonneg (norm_nonneg L) (le_max_of_le_left zero_le_one))
    · simp only [Nat.zero_add, Finset.sum_range_one]
      have hLe : ‖L‖ * R + ‖L‖ * max 1 (2 * R) = ‖L‖ * (R + max 1 (2 * R)) := by ring
      linarith
  | succ m =>
    let J' := closedPatchJetsConst hBall L m
    have hDeriv : ∀ w ∈ Metric.ball (0 : E) R, HasFDerivWithinAt (fun y => c₀ + L y) L
        (Metric.ball (0 : E) R) w := fun w _ =>
      (L.hasFDerivAt.const_add c₀).hasFDerivWithinAt
    let J := closedPatchJetsOfFDeriv hCont (fun _ _ => rfl) hDeriv J'
    obtain ⟨M', H', hB', hSum'⟩ := holderBudget_closedPatchJetsConst hBall L m (β := β)
    refine ⟨J, fun j => match j with | 0 => ‖c₀‖ + ‖L‖ * R | n + 1 => M' n, H',
      holderBound_closedPatchJetsOfFDeriv hCont (fun _ _ => rfl) hDeriv hB'
        (add_nonneg (norm_nonneg c₀) (mul_nonneg (norm_nonneg L) hR.le)) hBound0, ?_⟩
    rw [Finset.sum_range_succ']
    dsimp only
    have hMax : 1 ≤ max 1 (2 * R) := le_max_left 1 (2 * R)
    have hL : ‖L‖ * 1 ≤ ‖L‖ * max 1 (2 * R) := mul_le_mul_of_nonneg_left hMax (norm_nonneg L)
    linarith

end BallAffine

section SideChartBridge

/-- Side chart linear isometry combining rotation `θ` with `sideCoordinates`. -/
def sideChartIsometry (θ : Real.Angle) : Cartesian ≃ₗᵢ[ℝ] Cartesian :=
  (rotation θ).trans sideCoordinates

/-- Graph height of the rotated side patch centered at `x₀`. -/
def sideChartHeight (h : ℝ → ℝ) (c_rot : Cartesian) (w : Transverse) : ℝ :=
  sideHeight h (WithLp.toLp 2 ![c_rot 1 + w 0, c_rot 2 + w 1]) + c_rot 0

private theorem sideChartHeight_eq {h : ℝ → ℝ} {c_rot : Cartesian} {w : Transverse} :
    sideChartHeight h c_rot w =
      -sideGraph h (c_rot 1 + w 0) (c_rot 2 + w 1) + c_rot 0 := rfl

private theorem sideChart_ball_mem_positiveSidePatch {h : ℝ → ℝ} {x₀ : Cartesian}
    {θ : Real.Angle} {ρ ρ₂ : ℝ} (hρ₂ : ρ₂ < ρ)
    (hBall1 : Metric.ball (rotation θ x₀) ρ ⊆ Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8))
    (hBall2 : Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8) ⊆ positiveSidePatch)
    {w : Transverse} (hw : w ∈ closure (Metric.ball (0 : Transverse) ρ₂)) :
    WithLp.toLp 2 ![rotation θ x₀ 0, rotation θ x₀ 1 + w 0, rotation θ x₀ 2 + w 1] ∈
      positiveSidePatch := by
  have hwClosed : w ∈ Metric.closedBall (0 : Transverse) ρ₂ :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hw
  have hwNorm : ‖w‖ ≤ ρ₂ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hwClosed
  let c_rot := rotation θ x₀
  let y := WithLp.toLp 2 ![c_rot 0, c_rot 1 + w 0, c_rot 2 + w 1]
  have hDist : dist y c_rot < ρ := by
    have hDiff : y - c_rot = WithLp.toLp 2 ![0, w 0, w 1] := by
      ext i
      fin_cases i <;> simp [y]
    have hSq : ‖y - c_rot‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [hDiff, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_three, Fin.sum_univ_two]
    have hEqNorm : ‖y - c_rot‖ = ‖w‖ := by nlinarith [norm_nonneg (y - c_rot), norm_nonneg w]
    rw [dist_eq_norm, hEqNorm]
    exact hwNorm.trans_lt hρ₂
  exact hBall2 (hBall1 hDist)

private theorem sideChart_domain {h : ℝ → ℝ} {x₀ : Cartesian} {θ : Real.Angle} {ρ : ℝ}
    (hLower : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z)
    (hBall1 : Metric.ball (rotation θ x₀) ρ ⊆ Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8))
    (hBall2 : Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8) ⊆ positiveSidePatch)
    {ρ₂ : ℝ} (hρ₂ : ρ₂ ≤ ρ) :
    unitSlab h 1 ∩ Metric.ball x₀ ρ₂ =
      {x | x ∈ Metric.ball x₀ ρ₂ ∧
        sideChartHeight h (rotation θ x₀) (horizontal (sideChartIsometry θ (x - x₀))) <
          (sideChartIsometry θ (x - x₀)) 2} := by
  ext x
  constructor
  · rintro ⟨hxSlab, hxBall⟩
    refine ⟨hxBall, ?_⟩
    have hxRotBall : rotation θ x ∈ Metric.ball (rotation θ x₀) ρ := by
      have hDist : dist (rotation θ x) (rotation θ x₀) < ρ := by
        simpa only [(rotation θ).isometry.dist_eq] using (hxBall : dist x x₀ < ρ₂).trans_le hρ₂
      exact hDist
    have hxPos : rotation θ x ∈ positiveSidePatch := hBall2 (hBall1 hxRotBall)
    have hxRotSlab : rotation θ x ∈ unitSlab h 1 := (rotation_mem_unitSlab θ h 1 x).mpr hxSlab
    have hGraph := (mem_unitSlab_iff_lt_sideGraph hLower hxPos).mp hxRotSlab
    have hSub : rotation θ (x - x₀) = rotation θ x - rotation θ x₀ := map_sub _ _ _
    have hCoord0 : horizontal (sideChartIsometry θ (x - x₀)) 0 = rotation θ x 1 - rotation θ x₀ 1 := by
      simp [sideChartIsometry, horizontal, sideCoordinates_apply_zero, hSub]
    have hCoord1 : horizontal (sideChartIsometry θ (x - x₀)) 1 = rotation θ x 2 - rotation θ x₀ 2 := by
      simp [sideChartIsometry, horizontal, sideCoordinates_apply_one, hSub]
    have hCoord2 : (sideChartIsometry θ (x - x₀)) 2 = -(rotation θ x 0 - rotation θ x₀ 0) := by
      simp [sideChartIsometry, sideCoordinates_apply_two, hSub]; ring
    rw [sideChartHeight_eq, hCoord0, hCoord1, hCoord2]
    have hY : rotation θ x₀ 1 + (rotation θ x 1 - rotation θ x₀ 1) = rotation θ x 1 := by ring
    have hZ : rotation θ x₀ 2 + (rotation θ x 2 - rotation θ x₀ 2) = rotation θ x 2 := by ring
    rw [hY, hZ]
    linarith
  · rintro ⟨hxBall, hxGraph⟩
    refine ⟨?_, hxBall⟩
    have hxRotBall : rotation θ x ∈ Metric.ball (rotation θ x₀) ρ := by
      have hDist : dist (rotation θ x) (rotation θ x₀) < ρ := by
        simpa only [(rotation θ).isometry.dist_eq] using (hxBall : dist x x₀ < ρ₂).trans_le hρ₂
      exact hDist
    have hxPos : rotation θ x ∈ positiveSidePatch := hBall2 (hBall1 hxRotBall)
    have hSub : rotation θ (x - x₀) = rotation θ x - rotation θ x₀ := map_sub _ _ _
    have hCoord0 : horizontal (sideChartIsometry θ (x - x₀)) 0 = rotation θ x 1 - rotation θ x₀ 1 := by
      simp [sideChartIsometry, horizontal, sideCoordinates_apply_zero, hSub]
    have hCoord1 : horizontal (sideChartIsometry θ (x - x₀)) 1 = rotation θ x 2 - rotation θ x₀ 2 := by
      simp [sideChartIsometry, horizontal, sideCoordinates_apply_one, hSub]
    have hCoord2 : (sideChartIsometry θ (x - x₀)) 2 = -(rotation θ x 0 - rotation θ x₀ 0) := by
      simp [sideChartIsometry, sideCoordinates_apply_two, hSub]; ring
    rw [sideChartHeight_eq, hCoord0, hCoord1, hCoord2] at hxGraph
    have hY : rotation θ x₀ 1 + (rotation θ x 1 - rotation θ x₀ 1) = rotation θ x 1 := by ring
    have hZ : rotation θ x₀ 2 + (rotation θ x 2 - rotation θ x₀ 2) = rotation θ x 2 := by ring
    rw [hY, hZ] at hxGraph
    have hxRotSlab : rotation θ x ∈ unitSlab h 1 :=
      (mem_unitSlab_iff_lt_sideGraph hLower hxPos).mpr (by linarith)
    exact (rotation_mem_unitSlab θ h 1 x).mp hxRotSlab

private theorem sideChart_graphPoint {h : ℝ → ℝ} (x₀ : Cartesian) (θ : Real.Angle) (w : Transverse) :
    x₀ + (sideChartIsometry θ).symm
        (WithLp.toLp 2 ![w 0, w 1, sideChartHeight h (rotation θ x₀) w]) =
      rotation (-θ) (WithLp.toLp 2 ![sideGraph h (rotation θ x₀ 1 + w 0) (rotation θ x₀ 2 + w 1),
        rotation θ x₀ 1 + w 0, rotation θ x₀ 2 + w 1]) := by
  let c_rot := rotation θ x₀
  have hSymm : ∀ v, (sideChartIsometry θ).symm v = rotation (-θ) (sideCoordinates.symm v) := fun v => by
    simp [sideChartIsometry, rotation_symm]
  have hx₀ : x₀ = rotation (-θ) c_rot := by
    dsimp [c_rot]
    rw [← rotation_add, neg_add_cancel, rotation_zero]
  conv_lhs =>
    rw [hSymm]
    lhs
    rw [hx₀]
  change rotation (-θ) c_rot +
      rotation (-θ) (sideCoordinates.symm
        (WithLp.toLp 2 ![w 0, w 1, -sideGraph h (c_rot 1 + w 0) (c_rot 2 + w 1) + c_rot 0])) = _
  rw [← map_add]
  congr 1
  ext i
  fin_cases i
  · simp [sideCoordinates_symm_apply_zero]; ring
  · simp [sideCoordinates_symm_apply_one]; ring
  · simp [sideCoordinates_symm_apply_two]; ring

/-- Uniform boundary chart budget for all unit slabs satisfying the `K₀` profile bound. -/
theorem exists_sideBoundaryChart_and_tractionBudget (s : ℕ) (β K₀ : ℝ)
    (_hs : 1 ≤ s) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hK₀ : 0 ≤ K₀) :
    ∃ Kchart ≥ 0, ∃ Cwall ≥ 0,
      ∀ {h : ℝ → ℝ} (Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) h (max 2 s)),
        (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
        HolderBudget Jh β K₀ →
        ∀ {x₀ : Cartesian} {θ : Real.Angle},
          let ρ := (1 / 8 : ℝ) / (4 * (1 + K₀))
          let ρ₂ := ρ / 2
          rotation θ x₀ ∈ unitSlab h (1 / 2) →
          Metric.ball (rotation θ x₀) ρ ⊆ Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8) →
          Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8) ⊆ positiveSidePatch →
          ∃ χ : BoundaryChart (unitSlab h 1) x₀ ρ₂ (max 2 s) β Kchart,
            χ.e = sideChartIsometry θ ∧
            χ.a = sideChartHeight h (rotation θ x₀) ∧
            ∀ {g : Cartesian → Cartesian} {Bg : ℝ}
              (K : ClosedPatchJets (Ioo (-1 : ℝ) 1) (polarMean (polarPullback h g)) (s - 1)),
              HolderBudget K β Bg →
              HolderData χ.wallPatch (orbitVector K.value ∘ χ.graphPoint) (s - 1) β (Cwall * Bg) := by
  let kChart := max 2 s
  let ρ := (1 / 8 : ℝ) / (4 * (1 + K₀))
  let ρ₂ := ρ / 2
  have hρ₀ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₂ : 0 < ρ₂ := by dsimp [ρ₂]; positivity
  have hρ₂_lt : ρ₂ < ρ := by dsimp [ρ₂]; linarith
  let Baff : ℝ := 11 / 10 + 1 * (ρ₂ + max 1 (2 * ρ₂))
  have hBaff : 0 ≤ Baff := by dsimp [Baff]; positivity
  obtain ⟨C_compC, hC_compC, hCompC⟩ :=
    exists_closedPatchJets_comp (E := Transverse) (V := ℝ) kChart β Baff hβ₀.le hβ₁.le hBaff
  obtain ⟨C_bilC, hC_bilC, hBilC⟩ := exists_closedPatchJets_bilinear (E := Transverse) kChart
  let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hBmul : ∀ a b : ℝ, ‖Bmul a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by simp [Bmul]
  let B_hz := C_compC * (4 * K₀)
  let B_hz_sq := C_bilC * 1 * B_hz * B_hz
  let B_y_sq := C_bilC * 1 * Baff * Baff
  let B_rad := B_hz_sq + B_y_sq
  have hB_rad : 0 ≤ B_rad := by positivity
  obtain ⟨B_sg, hB_sg, hSqrt⟩ :=
    exists_closedPatchJets_sqrt (E := Transverse) kChart β (7 / 10) B_rad hβ₀.le hβ₁.le
      (by norm_num) hB_rad
  let Kchart := B_sg + 11 / 10
  have hKchart : 0 ≤ Kchart := by positivity
  let kW := s - 1
  have hkW_le : kW ≤ kChart := (Nat.sub_le s 1).trans (le_max_right 2 s)
  have hkW_max_le : max 1 kW ≤ max 1 kChart := max_le_max_left 1 hkW_le
  obtain ⟨C_compW, hC_compW, hCompW⟩ :=
    exists_closedPatchJets_comp (E := Transverse) (V := ℝ) kW β (4 * Baff) hβ₀.le hβ₁.le (by positivity)
  obtain ⟨B_inv_hz, hB_inv_hz, hInvW⟩ :=
    exists_closedPatchJets_inv (E := Transverse) kW β (9 / 10) (4 * B_hz) hβ₀.le hβ₁.le
      (by norm_num) (by positivity)
  obtain ⟨C_bilW, hC_bilW, hBilW⟩ := exists_closedPatchJets_bilinear (E := Transverse) kW
  let B_sg_w := 4 * B_sg
  let B_toY_w := 4 * Baff
  let B_ratio_y := C_bilW * 1 * B_toY_w * B_inv_hz
  let B_ratio_sg := C_bilW * 1 * B_sg_w * B_inv_hz
  let C_comp0 := C_bilW * 1 * B_ratio_sg * C_compW
  let C_comp1 := C_bilW * 1 * B_ratio_y * C_compW
  let C_comp2 := C_compW
  let Cwall := C_comp0 + C_comp1 + C_comp2
  refine ⟨Kchart, hKchart, Cwall, by positivity, ?_⟩
  intro h Jh hHeight hBud x₀ θ _ρ _ρ₂ hRotMem hBall1 hBall2
  let c_rot := rotation θ x₀
  have hc_rot_0 : |c_rot 0| ≤ 11 / 10 := by
    have hTrans : ‖transversePart c_rot‖ < h (c_rot 2) := hRotMem.2
    have hzI : c_rot 2 ∈ Ioo (-1 : ℝ) 1 := by
      have hzHalf := abs_lt.mp hRotMem.1
      exact ⟨by linarith, by linarith⟩
    have hc0 : |c_rot 0| ≤ ‖transversePart c_rot‖ := by
      have hSq : |c_rot 0| ^ 2 ≤ ‖transversePart c_rot‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, sq_abs, Fin.sum_univ_two]
        change c_rot 0 ^ 2 ≤ c_rot 0 ^ 2 + c_rot 1 ^ 2
        linarith [sq_nonneg (c_rot 1)]
      nlinarith [abs_nonneg (c_rot 0), norm_nonneg (transversePart c_rot)]
    exact hc0.trans (hTrans.le.trans (hHeight (c_rot 2) hzI).2)
  have hc_rot_1 : |c_rot 1| ≤ 1 / 4 := by
    have hZeroMem : WithLp.toLp 2 ![c_rot 0, c_rot 1 + 0, c_rot 2 + 0] ∈ positiveSidePatch :=
      sideChart_ball_mem_positiveSidePatch hρ₂_lt hBall1 hBall2
        (subset_closure (Metric.mem_ball_self hρ₂))
    simpa [add_zero] using hZeroMem.2.1
  have hc_rot_2 : |c_rot 2| ≤ 1 := by
    have hZeroMem : WithLp.toLp 2 ![c_rot 0, c_rot 1 + 0, c_rot 2 + 0] ∈ positiveSidePatch :=
      sideChart_ball_mem_positiveSidePatch hρ₂_lt hBall1 hBall2
        (subset_closure (Metric.mem_ball_self hρ₂))
    simpa [add_zero] using hZeroMem.2.2.le
  let p₀ : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp₀_norm : ‖p₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    change |w 0| ≤ 1 * ‖w‖
    rw [one_mul]
    exact PiLp.norm_apply_le w 0
  have hp₁_norm : ‖p₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    change |w 1| ≤ 1 * ‖w‖
    rw [one_mul]
    exact PiLp.norm_apply_le w 1
  let toY : Transverse → ℝ := fun w => c_rot 1 + p₀ w
  let toZ : Transverse → ℝ := fun w => c_rot 2 + p₁ w
  obtain ⟨J_toY, hJ_toY_raw⟩ := exists_closedPatchJets_ballAffine hρ₂ hβ₀.le hβ₁.le (c_rot 1) p₀ kChart
  obtain ⟨J_toZ, hJ_toZ_raw⟩ := exists_closedPatchJets_ballAffine hρ₂ hβ₀.le hβ₁.le (c_rot 2) p₁ (max 1 kChart)
  have hJ_toY : HolderBudget J_toY β Baff := by
    refine holderBudget_mono hJ_toY_raw ?_
    have hc1' : ‖c_rot 1‖ ≤ 11 / 10 := by rw [Real.norm_eq_abs]; linarith
    exact add_le_add hc1' (mul_le_mul_of_nonneg_right hp₀_norm (by positivity))
  have hJ_toZ : HolderBudget J_toZ β Baff := by
    refine holderBudget_mono hJ_toZ_raw ?_
    have hc2' : ‖c_rot 2‖ ≤ 11 / 10 := by rw [Real.norm_eq_abs]; linarith
    exact add_le_add hc2' (mul_le_mul_of_nonneg_right hp₁_norm (by positivity))
  have hMap_toZ : MapsTo toZ (Metric.ball (0 : Transverse) ρ₂) (Ioo (-1 : ℝ) 1) := by
    intro w hw
    have hPos := sideChart_ball_mem_positiveSidePatch hρ₂_lt hBall1 hBall2 (subset_closure hw)
    exact abs_lt.mp hPos.2.2
  have hMap_toZ_cl : ∀ w ∈ closure (Metric.ball (0 : Transverse) ρ₂), toZ w ∈ Ioo (-1 : ℝ) 1 := by
    intro w hw
    have hPos := sideChart_ball_mem_positiveSidePatch hρ₂_lt hBall1 hBall2 hw
    exact abs_lt.mp hPos.2.2
  have hY_cl : ∀ w ∈ closure (Metric.ball (0 : Transverse) ρ₂), |toY w| ≤ 1 / 4 := by
    intro w hw
    have hPos := sideChart_ball_mem_positiveSidePatch hρ₂_lt hBall1 hBall2 hw
    exact hPos.2.1
  have hBud4 : HolderBudget Jh β (4 * K₀) := holderBudget_mono hBud (by linarith)
  obtain ⟨J_hz, hJ_hz⟩ := hCompC (convex_ball 0 ρ₂) hMap_toZ J_toZ Jh hJ_toZ hBud4
  obtain ⟨J_hz_sq, hJ_hz_sq⟩ := hBilC Bmul 1 zero_le_one hBmul (convex_ball 0 ρ₂)
    J_hz J_hz hβ₀.le hβ₁.le hJ_hz hJ_hz
  obtain ⟨J_y_sq, hJ_y_sq⟩ := hBilC Bmul 1 zero_le_one hBmul (convex_ball 0 ρ₂)
    J_toY J_toY hβ₀.le hβ₁.le hJ_toY hJ_toY
  let negId : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  have hNegId : ‖negId‖ ≤ 1 := by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
  let J_y_neg := closedPatchJetsCompCLM negId J_y_sq
  have hJ_y_neg : HolderBudget J_y_neg β B_y_sq :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM negId hJ_y_sq)
      (mul_le_of_le_one_left (by positivity) hNegId)
  let J_rad := closedPatchJetsAdd J_hz_sq J_y_neg
  have hJ_rad : HolderBudget J_rad β B_rad := holderBudget_closedPatchJetsAdd hJ_hz_sq hJ_y_neg
  have hRadLower : ∀ w ∈ closure (Metric.ball (0 : Transverse) ρ₂), (7 / 10 : ℝ) ≤ J_rad.value w := by
    intro w hw
    have hContRad : ContinuousOn (fun v => h (toZ v) ^ 2 - toY v ^ 2)
        (closure (Metric.ball (0 : Transverse) ρ₂)) := by
      have hZcont : ContinuousOn (fun v => Jh.value (toZ v))
          (closure (Metric.ball (0 : Transverse) ρ₂)) :=
        (closedPatchJets_value_continuousOn Jh).comp
          (continuous_const.add p₁.continuous).continuousOn
          fun v hv => subset_closure (hMap_toZ_cl v hv)
      have hZEq : EqOn (fun v => Jh.value (toZ v)) (fun v => h (toZ v))
          (closure (Metric.ball (0 : Transverse) ρ₂)) :=
        fun v hv => Jh.value_eq (hMap_toZ_cl v hv)
      exact ((hZcont.congr hZEq.symm).pow 2).sub
        ((continuous_const.add p₀.continuous).continuousOn.pow 2)
    have hEqRad : EqOn J_rad.value (fun v => h (toZ v) ^ 2 - toY v ^ 2)
        (Metric.ball (0 : Transverse) ρ₂) := fun v hv => by
      rw [J_rad.value_eq hv]
      simp [Bmul, negId, toY, sq, sub_eq_add_neg]
      ring
    have hAgree := hEqRad.of_subset_closure (closedPatchJets_value_continuousOn J_rad) hContRad
      subset_closure Subset.rfl hw
    rw [hAgree]
    exact sideGraph_radicand_lower (hHeight (toZ w) (hMap_toZ_cl w hw)).1 (hY_cl w hw)
  obtain ⟨J_sg, hJ_sg⟩ := hSqrt (convex_ball 0 ρ₂) J_rad hRadLower hJ_rad
  let J_a := closedPatchJetsAdd (closedPatchJetsCompCLM negId J_sg)
    (closedPatchJetsConst Metric.isOpen_ball (c_rot 0) kChart)
  have hJ_a : HolderBudget J_a β Kchart := by
    have h1 := holderBudget_mono (holderBudget_closedPatchJetsCompCLM negId hJ_sg)
      (mul_le_of_le_one_left hB_sg hNegId)
    have h2 : HolderBudget (closedPatchJetsConst (Metric.isOpen_ball (x := (0 : Transverse)) (ε := ρ₂))
        (c_rot 0) kChart) β (11 / 10) :=
      holderBudget_mono (holderBudget_closedPatchJetsConst Metric.isOpen_ball (c_rot 0) kChart)
        (by simpa only [Real.norm_eq_abs] using hc_rot_0)
    exact holderBudget_closedPatchJetsAdd h1 h2
  have hJ_a_eq : EqOn
      (fun x => negId (Real.sqrt ((Bmul (h (toZ x))) (h (toZ x)) +
        negId ((Bmul (c_rot 1 + p₀ x)) (c_rot 1 + p₀ x)))) + c_rot 0)
      (sideChartHeight h c_rot) (Metric.ball (0 : Transverse) ρ₂) := fun w _ => by
    simp [negId, Bmul, sideChartHeight_eq, sideGraph, toZ, p₀, p₁, sq, sub_eq_add_neg]
    congr 2
    ring
  let χ : BoundaryChart (unitSlab h 1) x₀ ρ₂ kChart β Kchart :=
    { e := sideChartIsometry θ
      a := sideChartHeight h c_rot
      jets := J_a.transfer hJ_a_eq
      budget := by
        obtain ⟨M, H, hB, hSum⟩ := hJ_a
        exact ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩
      domain := sideChart_domain (fun z hz => (hHeight z hz).1) hBall1 hBall2 hρ₂_lt.le }
  refine ⟨χ, rfl, rfl, ?_⟩
  intro g Bg K hK
  have hBg : 0 ≤ Bg := holderBudget_nonneg hK
  have hJ_toZ_w : HolderBudget (closedPatchJetsOfLe J_toZ hkW_max_le) β (4 * Baff) :=
    holderBudget_ofLe_convex (convex_ball 0 ρ₂) J_toZ hβ₀.le hβ₁.le hJ_toZ hkW_max_le
  obtain ⟨J_Kz, hJ_Kz⟩ := hCompW (convex_ball 0 ρ₂) hMap_toZ (closedPatchJetsOfLe J_toZ hkW_max_le) K
    hJ_toZ_w hK
  let proj0 : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj 0
  let proj2 : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hProj0 : ‖proj0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    change |v 0| ≤ 1 * ‖v‖
    rw [one_mul]
    exact PiLp.norm_apply_le v 0
  have hProj2 : ‖proj2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    change |v 2| ≤ 1 * ‖v‖
    rw [one_mul]
    exact PiLp.norm_apply_le v 2
  let J_K0 := closedPatchJetsCompCLM proj0 J_Kz
  let J_K2 := closedPatchJetsCompCLM proj2 J_Kz
  have hJ_K0 : HolderBudget J_K0 β (C_compW * Bg) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM proj0 hJ_Kz)
      (mul_le_of_le_one_left (mul_nonneg hC_compW hBg) hProj0)
  have hJ_K2 : HolderBudget J_K2 β (C_compW * Bg) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM proj2 hJ_Kz)
      (mul_le_of_le_one_left (mul_nonneg hC_compW hBg) hProj2)
  let J_hz_w := closedPatchJetsOfLe J_hz hkW_le
  have hJ_hz_w : HolderBudget J_hz_w β (4 * B_hz) :=
    holderBudget_ofLe_convex (convex_ball 0 ρ₂) J_hz hβ₀.le hβ₁.le hJ_hz hkW_le
  have hHzLower : ∀ w ∈ closure (Metric.ball (0 : Transverse) ρ₂), (9 / 10 : ℝ) ≤ J_hz_w.value w := by
    intro w hw
    have hContHz : ContinuousOn (fun v => Jh.value (toZ v))
        (closure (Metric.ball (0 : Transverse) ρ₂)) :=
      (closedPatchJets_value_continuousOn Jh).comp
        (continuous_const.add p₁.continuous).continuousOn
        fun v hv => subset_closure (hMap_toZ_cl v hv)
    have hEqHz : EqOn J_hz_w.value (fun v => h (toZ v)) (Metric.ball (0 : Transverse) ρ₂) :=
      fun v hv => J_hz_w.value_eq hv
    have hEqJh : EqOn (fun v => Jh.value (toZ v)) (fun v => h (toZ v))
        (closure (Metric.ball (0 : Transverse) ρ₂)) :=
      fun v hv => Jh.value_eq (hMap_toZ_cl v hv)
    have hAgree := hEqHz.of_subset_closure (closedPatchJets_value_continuousOn J_hz_w)
      (hContHz.congr hEqJh.symm) subset_closure Subset.rfl hw
    rw [hAgree]
    exact (hHeight (toZ w) (hMap_toZ_cl w hw)).1
  obtain ⟨J_inv_hz, hJ_inv_hz⟩ := hInvW (convex_ball 0 ρ₂) J_hz_w hHzLower hJ_hz_w
  let J_sg_w := closedPatchJetsOfLe J_sg hkW_le
  have hJ_sg_w : HolderBudget J_sg_w β B_sg_w :=
    holderBudget_ofLe_convex (convex_ball 0 ρ₂) J_sg hβ₀.le hβ₁.le hJ_sg hkW_le
  let J_toY_w := closedPatchJetsOfLe J_toY hkW_le
  have hJ_toY_w : HolderBudget J_toY_w β B_toY_w :=
    holderBudget_ofLe_convex (convex_ball 0 ρ₂) J_toY hβ₀.le hβ₁.le hJ_toY hkW_le
  obtain ⟨J_ratio_sg, hJ_ratio_sg⟩ := hBilW Bmul 1 zero_le_one hBmul (convex_ball 0 ρ₂)
    J_sg_w J_inv_hz hβ₀.le hβ₁.le hJ_sg_w hJ_inv_hz
  obtain ⟨J_ratio_y, hJ_ratio_y⟩ := hBilW Bmul 1 zero_le_one hBmul (convex_ball 0 ρ₂)
    J_toY_w J_inv_hz hβ₀.le hβ₁.le hJ_toY_w hJ_inv_hz
  obtain ⟨J_c0, hJ_c0⟩ := hBilW Bmul 1 zero_le_one hBmul (convex_ball 0 ρ₂)
    J_ratio_sg J_K0 hβ₀.le hβ₁.le hJ_ratio_sg hJ_K0
  obtain ⟨J_c1, hJ_c1⟩ := hBilW Bmul 1 zero_le_one hBmul (convex_ball 0 ρ₂)
    J_ratio_y J_K0 hβ₀.le hβ₁.le hJ_ratio_y hJ_K0
  let e₀ : ℝ →L[ℝ] Cartesian := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (EuclideanSpace.single 0 (1 : ℝ))
  let e₁ : ℝ →L[ℝ] Cartesian := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (EuclideanSpace.single 1 (1 : ℝ))
  let e₂ : ℝ →L[ℝ] Cartesian := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (EuclideanSpace.single 2 (1 : ℝ))
  have heNorm : ∀ i : Fin 3,
      ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
    change ‖t • EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 * ‖t‖
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, one_mul]
  let J_v0 := closedPatchJetsCompCLM e₀ J_c0
  let J_v1 := closedPatchJetsCompCLM e₁ J_c1
  let J_v2 := closedPatchJetsCompCLM e₂ J_K2
  have hJ_v0 : HolderBudget J_v0 β (C_comp0 * Bg) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e₀ hJ_c0)
      ((mul_le_of_le_one_left (by positivity) (heNorm 0)).trans_eq (by dsimp [C_comp0]; ring))
  have hJ_v1 : HolderBudget J_v1 β (C_comp1 * Bg) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e₁ hJ_c1)
      ((mul_le_of_le_one_left (by positivity) (heNorm 1)).trans_eq (by dsimp [C_comp1]; ring))
  have hJ_v2 : HolderBudget J_v2 β (C_comp2 * Bg) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e₂ hJ_K2)
      (mul_le_of_le_one_left (by positivity) (heNorm 2))
  let J_vec := closedPatchJetsAdd (closedPatchJetsAdd J_v0 J_v1) J_v2
  have hJ_vec : HolderBudget J_vec β (Cwall * Bg) := by
    have hSum := holderBudget_closedPatchJetsAdd (holderBudget_closedPatchJetsAdd hJ_v0 hJ_v1) hJ_v2
    exact holderBudget_mono hSum (by dsimp [Cwall]; ring_nf; rfl)
  let rotCLM : Cartesian →L[ℝ] Cartesian := (rotation (-θ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hRotNorm : ‖rotCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    change ‖rotation (-θ) v‖ ≤ 1 * ‖v‖
    rw [(rotation (-θ)).norm_map, one_mul]
  let J_rot := closedPatchJetsCompCLM rotCLM J_vec
  have hJ_rot : HolderBudget J_rot β (Cwall * Bg) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM rotCLM hJ_vec)
      (mul_le_of_le_one_left (mul_nonneg (by positivity) hBg) hRotNorm)
  have hEqGraph : EqOn
      (fun x => rotCLM
        (e₀ ((Bmul ((Bmul (Real.sqrt ((Bmul (h (toZ x))) (h (toZ x)) +
              negId ((Bmul (c_rot 1 + p₀ x)) (c_rot 1 + p₀ x))))) (h (toZ x))⁻¹))
            (proj0 (polarMean (polarPullback h g) (toZ x)))) +
          e₁ ((Bmul ((Bmul (c_rot 1 + p₀ x)) (h (toZ x))⁻¹))
            (proj0 (polarMean (polarPullback h g) (toZ x)))) +
          e₂ (proj2 (polarMean (polarPullback h g) (toZ x)))))
      (orbitVector K.value ∘ χ.graphPoint) (Metric.ball (0 : Transverse) ρ₂) := by
    intro w hw
    have hwPos := sideChart_ball_mem_positiveSidePatch hρ₂_lt hBall1 hBall2 (subset_closure hw)
    have hzI : toZ w ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hwPos.2.2
    have hHzPos : 0 < h (toZ w) := (by norm_num : (0 : ℝ) < 9 / 10).trans_le (hHeight _ hzI).1
    have hRad : 0 < h (toZ w) ^ 2 - toY w ^ 2 :=
      (by norm_num : (0 : ℝ) < 7 / 10).trans_le (sideGraph_radicand_lower (hHeight _ hzI).1 hwPos.2.1)
    have hGraphEq : χ.graphPoint w =
        rotation (-θ) (WithLp.toLp 2 ![sideGraph h (toY w) (toZ w), toY w, toZ w]) :=
      sideChart_graphPoint x₀ θ w
    dsimp only [Function.comp_def]
    rw [hGraphEq, orbitVector_rotation, orbitVector_sideGraph K.value hHzPos hRad, K.value_eq hzI]
    have hRadRewrite : (Bmul (h (toZ w))) (h (toZ w)) +
        negId ((Bmul (c_rot 1 + p₀ w)) (c_rot 1 + p₀ w)) = h (toZ w) ^ 2 - toY w ^ 2 := by
      simp [Bmul, negId, toY, sq, sub_eq_add_neg]
      ring
    rw [hRadRewrite]
    change rotation (-θ) _ = _
    congr 1
    ext i
    fin_cases i <;>
      · simp [e₀, e₁, e₂, Bmul, proj0, proj2, sideGraph, toY, p₀, sq, sub_eq_add_neg,
          div_eq_mul_inv, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try ring
  have hWallOpen : IsOpen χ.wallPatch := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hContA : ContinuousAt χ.a w :=
      χ.jets.contDiffOn.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hw.1)
    have hContVec : ContinuousAt (fun v : Transverse => WithLp.toLp 2 ![v 0, v 1, χ.a v]) w := by
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp ?_
      rw [continuousAt_pi]
      intro i
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.continuousAt
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.continuousAt
      · exact hContA
    have hContGraph : ContinuousAt χ.graphPoint w :=
      continuousAt_const.add (χ.e.symm.continuous.continuousAt.comp hContVec)
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hw.1)
      (hContGraph.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hw.2))
  let J_wall := (J_rot.transfer hEqGraph).restrict hWallOpen (fun _ hw => hw.1)
  obtain ⟨M, H, hBd, hSum⟩ := hJ_rot
  have hBd_transfer : (J_rot.transfer hEqGraph).HolderBound β M H :=
    ⟨hBd.M_nonneg, hBd.H_nonneg, hBd.jet_le, hBd.increment_le⟩
  exact ⟨J_wall, M, H, hBd_transfer.restrict hWallOpen (fun _ hw => hw.1), hSum⟩

end SideChartBridge

section WeakBridge

private theorem sideChart_areaDensity_eq {h : ℝ → ℝ} {x₀ : Cartesian} {θ : Real.Angle}
    {ρ₂ : ℝ} {kChart : ℕ} {β Kchart : ℝ}
    (χ : BoundaryChart (unitSlab h 1) x₀ ρ₂ kChart β Kchart)
    (ha : χ.a = sideChartHeight h (rotation θ x₀))
    {w : Transverse}
    (hDiff : DifferentiableAt ℝ h (rotation θ x₀ 2 + w 1))
    (hRad : 0 < h (rotation θ x₀ 2 + w 1) ^ 2 - (rotation θ x₀ 1 + w 0) ^ 2) :
    χ.areaDensity w = sideAreaFactor h (rotation θ x₀ 1 + w 0) (rotation θ x₀ 2 + w 1) := by
  let c_rot := rotation θ x₀
  let y₀ := c_rot 1 + w 0
  let z₀ := c_rot 2 + w 1
  let p₀ : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 1
  let sg := sideGraph h y₀ z₀
  have hsgPos : 0 < sg := Real.sqrt_pos.mpr hRad
  let a₀ : ℝ := -(y₀ / sg)
  let a₁ : ℝ := (h z₀ * deriv h z₀) / sg
  have hp₀ : HasFDerivAt (fun v : Transverse => c_rot 1 + p₀ v) p₀ w :=
    p₀.hasFDerivAt.const_add (c_rot 1)
  have hp₁ : HasFDerivAt (fun v : Transverse => c_rot 2 + p₁ v) p₁ w :=
    p₁.hasFDerivAt.const_add (c_rot 2)
  have hHz : HasFDerivAt (fun v : Transverse => h (c_rot 2 + p₁ v)) ((deriv h z₀) • p₁) w :=
    hDiff.hasDerivAt.comp_hasFDerivAt w hp₁
  have hHzSq : HasFDerivAt (fun v : Transverse => h (c_rot 2 + p₁ v) ^ 2)
      ((2 * h z₀ * deriv h z₀) • p₁) w :=
    (hHz.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v => by
      have hp₁w : p₁ w = w 1 := rfl
      simp only [z₀, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hp₁w]
      ring)
  have hYSq : HasFDerivAt (fun v : Transverse => (c_rot 1 + p₀ v) ^ 2) ((2 * y₀) • p₀) w :=
    (hp₀.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v => by
      have hp₀w : p₀ w = w 0 := rfl
      simp only [y₀, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hp₀w]
      ring)
  have hSubSq : HasFDerivAt (fun v : Transverse => h (c_rot 2 + p₁ v) ^ 2 - (c_rot 1 + p₀ v) ^ 2)
      ((2 * h z₀ * deriv h z₀) • p₁ - (2 * y₀) • p₀) w := hHzSq.sub hYSq
  have hSideGraphDeriv : HasFDerivAt
      (fun v : Transverse => sideGraph h (c_rot 1 + p₀ v) (c_rot 2 + p₁ v))
      (a₀ • p₀ + a₁ • p₁) w :=
    (hSubSq.sqrt hRad.ne').congr_fderiv (ContinuousLinearMap.ext fun v => by
      change (1 / (2 * sg)) * ((2 * h z₀ * deriv h z₀) * p₁ v - (2 * y₀) * p₀ v) =
        a₀ * p₀ v + a₁ * p₁ v
      dsimp only [a₀, a₁]
      field_simp [hsgPos.ne']
      ring)
  have hHeightDeriv : HasFDerivAt (sideChartHeight h c_rot) (-(a₀ • p₀ + a₁ • p₁)) w := by
    change HasFDerivAt (fun v : Transverse => -sideGraph h (c_rot 1 + p₀ v) (c_rot 2 + p₁ v) + c_rot 0) _ w
    exact (hSideGraphDeriv.neg).add_const (c_rot 0)
  have hFderiv : fderiv ℝ χ.a w = -(a₀ • p₀ + a₁ • p₁) := by
    rw [ha]
    exact hHeightDeriv.fderiv
  let u : Transverse := WithLp.toLp 2 ![a₀, a₁]
  have hInner : ∀ v : Transverse, (a₀ • p₀ + a₁ • p₁) v = ⟪u, v⟫_ℝ := by
    intro v
    rw [PiLp.inner_apply]
    simp [u, p₀, p₁, Fin.sum_univ_two, mul_comm]
  have hOpNormSq : ‖-(a₀ • p₀ + a₁ • p₁)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 := by
    have hEqNorm : ‖a₀ • p₀ + a₁ • p₁‖ = ‖u‖ := by
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v => ?_
        rw [hInner v, Real.norm_eq_abs]
        exact abs_real_inner_le_norm u v
      · by_cases hu : ‖u‖ = 0
        · rw [hu]
          exact norm_nonneg _
        · have huPos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
          have hSelf : ‖u‖ ^ 2 ≤ ‖a₀ • p₀ + a₁ • p₁‖ * ‖u‖ := by
            calc
              ‖u‖ ^ 2 = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
              _ = ‖(a₀ • p₀ + a₁ • p₁) u‖ := by
                rw [hInner u, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg ‖u‖)]
              _ ≤ ‖a₀ • p₀ + a₁ • p₁‖ * ‖u‖ := (a₀ • p₀ + a₁ • p₁).le_opNorm u
          exact le_of_mul_le_mul_right (by simpa only [sq] using hSelf) huPos
    rw [norm_neg, hEqNorm, EuclideanSpace.real_norm_sq_eq]
    simp [u, Fin.sum_univ_two]
  have ha₀ : a₀ = deriv (fun v => sideGraph h v z₀) y₀ := by
    rw [(hasDerivAt_sideGraph_transverse hRad).deriv]
    dsimp [a₀, sg]
    ring
  have ha₁ : a₁ = deriv (sideGraph h y₀) z₀ :=
    (hasDerivAt_sideGraph_axial hDiff hRad).deriv.symm
  rw [BoundaryChart.areaDensity, sideAreaFactor, hFderiv, hOpNormSq, ha₀, ha₁]
  congr 1
  ring

private theorem ball_of_graphPoint_mem_ball {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) {w : Transverse}
    (hw : χ.graphPoint w ∈ Metric.ball c R) : w ∈ Metric.ball (0 : Transverse) R := by
  have hDiff : χ.e (χ.graphPoint w - c) = WithLp.toLp 2 ![w 0, w 1, χ.a w] := by
    rw [BoundaryChart.graphPoint, add_sub_cancel_left, χ.e.apply_symm_apply]
  have hwSq : ‖w‖ ^ 2 ≤ dist (χ.graphPoint w) c ^ 2 := by
    rw [dist_eq_norm, ← χ.e.norm_map, hDiff, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    change w 0 ^ 2 + w 1 ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2 + χ.a w ^ 2
    linarith [sq_nonneg (χ.a w)]
  have hwLt : ‖w‖ < R := by
    have hDistLt : dist (χ.graphPoint w) c < R := hw
    nlinarith [norm_nonneg w, dist_nonneg (x := χ.graphPoint w) (y := c)]
  simpa only [Metric.mem_ball, dist_zero_right] using hwLt

private theorem mem_subarc_of_wallPoint_mem_ball {h : ℝ → ℝ} {x₀ : Cartesian} {θ : Real.Angle}
    {ρ ρ₂ : ℝ} (hρ₂ : ρ₂ ≤ ρ)
    (hLower : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z)
    (hBall1 : Metric.ball (rotation θ x₀) ρ ⊆ Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8))
    (hBall2 : Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8) ⊆ positiveSidePatch)
    {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) {α : Real.Angle}
    (hMem : wallPoint h (α - θ) z ∈ Metric.ball x₀ ρ₂) :
    α ∈ ((↑) : ℝ → Real.Angle) '' Icc (-(Real.pi / 6)) (Real.pi / 6) := by
  have hRot : rotation θ (wallPoint h (α - θ) z) = wallPoint h α z := by
    rw [wallPoint_rotation, add_sub_cancel]
  have hWallBall : wallPoint h α z ∈ Metric.ball (rotation θ x₀) ρ := by
    have hDist : dist (wallPoint h α z) (rotation θ x₀) < ρ := by
      rw [← hRot, (rotation θ).isometry.dist_eq]
      exact (hMem : dist (wallPoint h (α - θ) z) x₀ < ρ₂).trans_le hρ₂
    exact hDist
  have hPos : wallPoint h α z ∈ positiveSidePatch := hBall2 (hBall1 hWallBall)
  have hzPos : (9 / 10 : ℝ) ≤ h z := hLower z hz
  have hWall0 : (wallPoint h α z) 0 = h z * α.cos := by
    induction α using Real.Angle.induction_on with
    | h φ =>
      rw [wallPoint, rotation_real]
      simp [rotateCartesian, meridianPoint, mul_comm]
  have hWall1 : (wallPoint h α z) 1 = h z * α.sin := by
    induction α using Real.Angle.induction_on with
    | h φ =>
      rw [wallPoint, rotation_real]
      simp [rotateCartesian, meridianPoint, mul_comm]
  have hCosPos : 0 < α.cos := by
    have h0 : 0 < (wallPoint h α z) 0 := hPos.1
    rw [hWall0] at h0
    exact pos_of_mul_pos_right h0 (by linarith)
  have hSinBd : |α.sin| < 1 / 2 := by
    have h1 : |(wallPoint h α z) 1| ≤ 1 / 4 := hPos.2.1
    rw [hWall1, abs_mul, abs_of_pos (by linarith)] at h1
    nlinarith [abs_nonneg α.sin]
  let t : ℝ := α.toReal
  have htCoe : (t : Real.Angle) = α := Real.Angle.coe_toReal α
  have htGt : -Real.pi < t := Real.Angle.neg_pi_lt_toReal α
  have htLe : t ≤ Real.pi := Real.Angle.toReal_le_pi α
  have hCosT : 0 < Real.cos t := by simpa only [← htCoe, Real.Angle.cos_coe] using hCosPos
  have hSinT : |Real.sin t| < 1 / 2 := by simpa only [← htCoe, Real.Angle.sin_coe] using hSinBd
  have htUpper : t < Real.pi / 2 := by
    by_contra hle
    have htGe : Real.pi / 2 ≤ t := not_lt.mp hle
    have hS : 0 ≤ Real.sin (t - Real.pi / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hCosEq : Real.cos t = -Real.sin (t - Real.pi / 2) := by
      rw [Real.sin_sub_pi_div_two]
      ring
    linarith
  have htLower : -(Real.pi / 2) < t := by
    by_contra hle
    have htLeNeg : t ≤ -(Real.pi / 2) := not_lt.mp hle
    have hS : 0 ≤ Real.sin (-t - Real.pi / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hCosEq : Real.cos t = -Real.sin (-t - Real.pi / 2) := by
      rw [← Real.cos_neg t, Real.sin_sub_pi_div_two]
      ring
    linarith
  have hMono := Real.strictMonoOn_sin
  have hSinNeg : Real.sin (-(Real.pi / 6)) = -(1 / 2) := by
    rw [Real.sin_neg, Real.sin_pi_div_six]
  have hSinPos : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hLow : -(Real.pi / 6) < t := by
    rw [← hMono.lt_iff_lt (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
        -(Real.pi / 6) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
      ⟨htLower.le, htUpper.le⟩, hSinNeg]
    linarith [(abs_lt.mp hSinT).1]
  have hUp : t < Real.pi / 6 := by
    rw [← hMono.lt_iff_lt ⟨htLower.le, htUpper.le⟩
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
        Real.pi / 6 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)), hSinPos]
    exact (abs_lt.mp hSinT).2
  exact ⟨t, ⟨hLow.le, hUp.le⟩, htCoe⟩

private theorem wallPoint_sub_angle_eq_sideGraph {h : ℝ → ℝ} (θ : Real.Angle)
    {t z : ℝ} (ht : t ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) (hz : 0 < h z) :
    rotation (-θ) (WithLp.toLp 2 ![sideGraph h (h z * Real.sin t) z, h z * Real.sin t, z]) =
      wallPoint h ((t : Real.Angle) - θ) z := by
  have hCosPos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  have hRad : h z ^ 2 - (h z * Real.sin t) ^ 2 = (h z * Real.cos t) ^ 2 := by
    have hId := Real.sin_sq_add_cos_sq t
    calc
      h z ^ 2 - (h z * Real.sin t) ^ 2 = h z ^ 2 * (1 - Real.sin t ^ 2) := by ring
      _ = h z ^ 2 * Real.cos t ^ 2 := by rw [show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by linarith]
      _ = (h z * Real.cos t) ^ 2 := by ring
  have hSide : sideGraph h (h z * Real.sin t) z = h z * Real.cos t := by
    rw [sideGraph, hRad, Real.sqrt_sq (mul_nonneg hz.le hCosPos.le)]
  have hWall : WithLp.toLp 2 ![sideGraph h (h z * Real.sin t) z, h z * Real.sin t, z] =
      wallPoint h (t : Real.Angle) z := by
    rw [hSide, wallPoint, rotation_real]
    ext i
    fin_cases i <;> simp [rotateCartesian, meridianPoint, mul_comm]
  rw [hWall, wallPoint_rotation, neg_add_eq_sub]

private theorem orbitVector_continuousOn_ball {h : ℝ → ℝ} {x₀ : Cartesian} {θ : Real.Angle}
    {ρ ρ₂ : ℝ} {kChart : ℕ} {β Kchart : ℝ} (hρ₂_lt : ρ₂ < ρ)
    (hLower : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z)
    (hBall1 : Metric.ball (rotation θ x₀) ρ ⊆ Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8))
    (hBall2 : Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8) ⊆ positiveSidePatch)
    (χ : BoundaryChart (unitSlab h 1) x₀ ρ₂ kChart β Kchart)
    (he : χ.e = sideChartIsometry θ) (ha : χ.a = sideChartHeight h (rotation θ x₀))
    {K : ℝ → Cartesian} (hK : ContinuousOn K (Ioo (-1 : ℝ) 1)) :
    ContinuousOn (orbitVector K ∘ χ.graphPoint) (Metric.ball (0 : Transverse) ρ₂) := by
  let c_rot := rotation θ x₀
  have hGraphCont : ContinuousOn χ.graphPoint (Metric.ball (0 : Transverse) ρ₂) := by
    have hVecCont : ContinuousOn (fun w : Transverse => WithLp.toLp 2 ![w 0, w 1, χ.a w])
        (Metric.ball (0 : Transverse) ρ₂) := by
      refine (PiLp.continuous_toLp 2 _).continuousOn.comp ?_ (mapsTo_univ _ _)
      rw [continuousOn_pi]
      intro i
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.continuousOn
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.continuousOn
      · exact χ.jets.contDiffOn.continuousOn
    exact continuousOn_const.add (χ.e.symm.continuous.comp_continuousOn hVecCont)
  have hTransCont : ContinuousOn (fun w : Transverse => transversePart (χ.graphPoint w))
      (Metric.ball (0 : Transverse) ρ₂) := by
    refine (PiLp.continuous_toLp 2 _).continuousOn.comp ?_ (mapsTo_univ _ _)
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp_continuousOn hGraphCont
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous.comp_continuousOn hGraphCont
  have hNormNe : ∀ w ∈ Metric.ball (0 : Transverse) ρ₂,
      ‖transversePart (χ.graphPoint w)‖ ≠ 0 := by
    intro w hw
    have hwPos := sideChart_ball_mem_positiveSidePatch hρ₂_lt hBall1 hBall2 (subset_closure hw)
    have hzI : c_rot 2 + w 1 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hwPos.2.2
    have hHzPos : 0 < h (c_rot 2 + w 1) :=
      (by norm_num : (0 : ℝ) < 9 / 10).trans_le (hLower _ hzI)
    have hRad : 0 < h (c_rot 2 + w 1) ^ 2 - (c_rot 1 + w 0) ^ 2 :=
      (by norm_num : (0 : ℝ) < 7 / 10).trans_le
        (sideGraph_radicand_lower (hLower _ hzI) hwPos.2.1)
    have hPt : χ.graphPoint w = rotation (-θ) (WithLp.toLp 2
        ![sideGraph h (c_rot 1 + w 0) (c_rot 2 + w 1), c_rot 1 + w 0, c_rot 2 + w 1]) := by
      have hG := sideChart_graphPoint (h := h) x₀ θ w
      change x₀ + χ.e.symm (WithLp.toLp 2 ![w 0, w 1, χ.a w]) = _
      rw [he, ha]
      exact hG
    have hSq : ‖transversePart (χ.graphPoint w)‖ ^ 2 = h (c_rot 2 + w 1) ^ 2 := by
      have hRotSq : ‖transversePart (χ.graphPoint w)‖ ^ 2 =
          ‖transversePart (WithLp.toLp 2
            ![sideGraph h (c_rot 1 + w 0) (c_rot 2 + w 1), c_rot 1 + w 0, c_rot 2 + w 1])‖ ^ 2 := by
        rw [hPt]
        induction (-θ) using Real.Angle.induction_on with
        | h φ =>
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, rotation_real]
          simp only [transversePart, rotateCartesian, Fin.sum_univ_two, PiLp.toLp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          calc
            (Real.cos φ * sideGraph h (c_rot 1 + w 0) (c_rot 2 + w 1) -
                Real.sin φ * (c_rot 1 + w 0)) ^ 2 +
              (Real.sin φ * sideGraph h (c_rot 1 + w 0) (c_rot 2 + w 1) +
                Real.cos φ * (c_rot 1 + w 0)) ^ 2
                = (Real.cos φ ^ 2 + Real.sin φ ^ 2) *
                    (sideGraph h (c_rot 1 + w 0) (c_rot 2 + w 1) ^ 2 + (c_rot 1 + w 0) ^ 2) := by
                    ring
            _ = 1 * _ := by rw [Real.cos_sq_add_sin_sq]
            _ = _ := one_mul _
      rw [hRotSq, EuclideanSpace.real_norm_sq_eq]
      simp only [transversePart, Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sideGraph, Real.sq_sqrt hRad.le]
      ring
    have hEqNorm : ‖transversePart (χ.graphPoint w)‖ = h (c_rot 2 + w 1) := by
      nlinarith [norm_nonneg (transversePart (χ.graphPoint w)), hHzPos]
    rw [hEqNorm]
    exact hHzPos.ne'
  have hMapZ : MapsTo (fun w : Transverse => (χ.graphPoint w) 2)
      (Metric.ball (0 : Transverse) ρ₂) (Ioo (-1 : ℝ) 1) := by
    intro w hw
    have hwPos := sideChart_ball_mem_positiveSidePatch hρ₂_lt hBall1 hBall2 (subset_closure hw)
    have hPt : χ.graphPoint w = rotation (-θ) (WithLp.toLp 2
        ![sideGraph h (c_rot 1 + w 0) (c_rot 2 + w 1), c_rot 1 + w 0, c_rot 2 + w 1]) := by
      have hG := sideChart_graphPoint (h := h) x₀ θ w
      change x₀ + χ.e.symm (WithLp.toLp 2 ![w 0, w 1, χ.a w]) = _
      rw [he, ha]
      exact hG
    have hzEq : (χ.graphPoint w) 2 = c_rot 2 + w 1 := by
      rw [hPt]
      induction (-θ) using Real.Angle.induction_on with
      | h φ => rw [rotation_real]; rfl
    dsimp only
    rw [hzEq]
    exact abs_lt.mp hwPos.2.2
  have hEq : EqOn (orbitVector K ∘ χ.graphPoint)
      (fun w => WithLp.toLp 2
        ![(χ.graphPoint w 0 / ‖transversePart (χ.graphPoint w)‖) * K ((χ.graphPoint w) 2) 0,
          (χ.graphPoint w 1 / ‖transversePart (χ.graphPoint w)‖) * K ((χ.graphPoint w) 2) 0,
          K ((χ.graphPoint w) 2) 2])
      (Metric.ball (0 : Transverse) ρ₂) := by
    intro w hw
    dsimp only [Function.comp_def]
    rw [orbitVector]
    split_ifs with h0
    · exact absurd h0 (hNormNe w hw)
    · rfl
  refine ContinuousOn.congr ?_ hEq
  have hZCont : ContinuousOn (fun w : Transverse => (χ.graphPoint w) 2)
      (Metric.ball (0 : Transverse) ρ₂) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn hGraphCont
  have hKComp : ContinuousOn (fun w : Transverse => K ((χ.graphPoint w) 2))
      (Metric.ball (0 : Transverse) ρ₂) := hK.comp hZCont hMapZ
  have hNormCont : ContinuousOn (fun w : Transverse => ‖transversePart (χ.graphPoint w)‖)
      (Metric.ball (0 : Transverse) ρ₂) := continuous_norm.comp_continuousOn hTransCont
  refine (PiLp.continuous_toLp 2 _).continuousOn.comp ?_ (mapsTo_univ _ _)
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp_continuousOn hGraphCont).div
      hNormCont hNormNe).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp_continuousOn hKComp)
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous.comp_continuousOn hGraphCont).div
      hNormCont hNormNe).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp_continuousOn hKComp)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn hKComp

private def transversePair : Transverse ≃ᵐ ℝ × ℝ :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toHomeomorph.toMeasurableEquiv).trans
    MeasurableEquiv.finTwoArrow

private theorem transversePair_symm_apply (p : ℝ × ℝ) :
    transversePair.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  apply transversePair.injective
  rw [transversePair.apply_symm_apply]
  rfl

private theorem measurePreserving_transversePair :
    MeasurePreserving transversePair (volume : Measure Transverse) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem boundaryChart_isOpen_wallPatch {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) : IsOpen χ.wallPatch := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hContA : ContinuousAt χ.a w :=
    χ.jets.contDiffOn.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hw.1)
  have hContVec : ContinuousAt (fun v : Transverse => WithLp.toLp 2 ![v 0, v 1, χ.a v]) w := by
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp ?_
    rw [continuousAt_pi]
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.continuousAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.continuousAt
    · exact hContA
  have hContGraph : ContinuousAt χ.graphPoint w :=
    continuousAt_const.add (χ.e.symm.continuous.continuousAt.comp hContVec)
  exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hw.1)
    (hContGraph.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hw.2))

private theorem mem_wallPatch_iff_graphPoint_mem_ball {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) (w : Transverse) :
    w ∈ χ.wallPatch ↔ χ.graphPoint w ∈ Metric.ball c R :=
  ⟨fun hw => hw.2, fun hw => ⟨ball_of_graphPoint_mem_ball χ hw, hw⟩⟩

private theorem wallPairing_sideBoundaryChart_integrable {h : ℝ → ℝ} {x₀ : Cartesian} {θ : Real.Angle}
    {ρ ρ₂ : ℝ} {kChart : ℕ} {β Kchart : ℝ} (hρ₂_lt : ρ₂ < ρ)
    (hLower : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z)
    (hBall1 : Metric.ball (rotation θ x₀) ρ ⊆ Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8))
    (hBall2 : Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8) ⊆ positiveSidePatch)
    (χ : BoundaryChart (unitSlab h 1) x₀ ρ₂ kChart β Kchart) (hk : 1 ≤ kChart)
    (he : χ.e = sideChartIsometry θ) (ha : χ.a = sideChartHeight h (rotation θ x₀))
    {K : ℝ → Cartesian} (hKCont : ContinuousOn K (Ioo (-1 : ℝ) 1))
    {ψ : Cartesian → Cartesian} (hψCont : Continuous ψ) (hψSupp : HasCompactSupport ψ) :
    Integrable (χ.wallPatch.indicator fun w =>
      ⟪orbitVector K (χ.graphPoint w), ψ (χ.graphPoint w)⟫_ℝ * χ.areaDensity w) := by
  let c_rot := rotation θ x₀
  let g₀ : Transverse → ℝ := fun w =>
    ⟪orbitVector K (χ.graphPoint w), ψ (χ.graphPoint w)⟫_ℝ * χ.areaDensity w
  have hWallOpen : IsOpen χ.wallPatch := boundaryChart_isOpen_wallPatch χ
  have hGraphCont : ContinuousOn χ.graphPoint (Metric.ball (0 : Transverse) ρ₂) := by
    have hVecCont : ContinuousOn (fun w : Transverse => WithLp.toLp 2 ![w 0, w 1, χ.a w])
        (Metric.ball (0 : Transverse) ρ₂) := by
      refine (PiLp.continuous_toLp 2 _).continuousOn.comp ?_ (mapsTo_univ _ _)
      rw [continuousOn_pi]
      intro i
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.continuousOn
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.continuousOn
      · exact χ.jets.contDiffOn.continuousOn
    exact continuousOn_const.add (χ.e.symm.continuous.comp_continuousOn hVecCont)
  have hCd1 : ContDiffOn ℝ 1 χ.a (Metric.ball (0 : Transverse) ρ₂) :=
    χ.jets.contDiffOn.of_le (by exact_mod_cast hk)
  have hFderivWithinCont : ContinuousOn (fderivWithin ℝ χ.a (Metric.ball (0 : Transverse) ρ₂))
      (Metric.ball (0 : Transverse) ρ₂) :=
    hCd1.continuousOn_fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)
  have hFderivCont : ContinuousOn (fderiv ℝ χ.a) (Metric.ball (0 : Transverse) ρ₂) := by
    refine hFderivWithinCont.congr fun w hw => ?_
    exact (fderivWithin_of_isOpen Metric.isOpen_ball hw).symm
  have hAreaCont : ContinuousOn χ.areaDensity (Metric.ball (0 : Transverse) ρ₂) := by
    unfold BoundaryChart.areaDensity
    exact (continuousOn_const.add ((continuous_norm.comp_continuousOn hFderivCont).pow 2)).sqrt
  have hOrbitCont := orbitVector_continuousOn_ball hρ₂_lt hLower hBall1 hBall2 χ he ha hKCont
  have hg₀Cont : ContinuousOn g₀ χ.wallPatch := by
    refine ((hOrbitCont.inner (hψCont.comp_continuousOn hGraphCont)).mul hAreaCont).mono ?_
    exact fun _ hw => hw.1
  have hZIntervalSub : ∀ w ∈ closure (Metric.ball (0 : Transverse) ρ₂),
      c_rot 2 + w 1 ∈ Ioo (-1 : ℝ) 1 := fun w hw =>
    abs_lt.mp (sideChart_ball_mem_positiveSidePatch hρ₂_lt hBall1 hBall2 hw).2.2
  have hBoundψ : ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ x : Cartesian, ‖ψ x‖ ≤ Cψ := by
    obtain ⟨Cψ, hCψ⟩ := hψSupp.isCompact.exists_bound_of_continuousOn hψCont.continuousOn
    refine ⟨max Cψ 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport ψ
    · exact (hCψ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  have hBoundK : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ w ∈ Metric.ball (0 : Transverse) ρ₂,
      ‖K ((χ.graphPoint w) 2)‖ ≤ CK := by
    have hMapCl : MapsTo (fun w : Transverse => c_rot 2 + w 1)
        (Metric.closedBall (0 : Transverse) ρ₂) (Ioo (-1 : ℝ) 1) := by
      intro w hw
      have hSq : ‖w‖ ≤ ρ₂ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
      let y := WithLp.toLp 2 ![c_rot 0, c_rot 1 + w 0, c_rot 2 + w 1]
      have hDist : dist y c_rot < ρ := by
        have hDiff : y - c_rot = WithLp.toLp 2 ![0, w 0, w 1] := by
          ext i; fin_cases i <;> simp [y]
        have hNormSq : ‖y - c_rot‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [hDiff, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          simp [Fin.sum_univ_three, Fin.sum_univ_two]
        have hEqNorm : ‖y - c_rot‖ = ‖w‖ := by nlinarith [norm_nonneg (y - c_rot), norm_nonneg w]
        rw [dist_eq_norm, hEqNorm]
        exact hSq.trans_lt hρ₂_lt
      exact abs_lt.mp (hBall2 (hBall1 hDist)).2.2
    have hCompK : ContinuousOn (fun w : Transverse => K (c_rot 2 + w 1))
        (Metric.closedBall (0 : Transverse) ρ₂) :=
      hKCont.comp (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).continuousOn
        hMapCl
    obtain ⟨CK, hCK⟩ := (isCompact_closedBall (0 : Transverse) ρ₂).exists_bound_of_continuousOn hCompK
    refine ⟨max CK 0, le_max_right _ _, fun w hw => ?_⟩
    have hPt : χ.graphPoint w = rotation (-θ) (WithLp.toLp 2
        ![sideGraph h (c_rot 1 + w 0) (c_rot 2 + w 1), c_rot 1 + w 0, c_rot 2 + w 1]) := by
      have hG := sideChart_graphPoint (h := h) x₀ θ w
      change x₀ + χ.e.symm (WithLp.toLp 2 ![w 0, w 1, χ.a w]) = _
      rw [he, ha]
      exact hG
    have hzEq : (χ.graphPoint w) 2 = c_rot 2 + w 1 := by
      rw [hPt]
      induction (-θ) using Real.Angle.induction_on with
      | h φ => rw [rotation_real]; rfl
    rw [hzEq]
    exact (hCK w (Metric.ball_subset_closedBall hw)).trans (le_max_left _ _)
  obtain ⟨Cψ, hCψ0, hCψ⟩ := hBoundψ
  obtain ⟨CK, hCK0, hCK⟩ := hBoundK
  obtain ⟨M, _, hBd, _⟩ := χ.budget
  have hAreaBd : ∀ w ∈ Metric.ball (0 : Transverse) ρ₂,
      χ.areaDensity w ≤ Real.sqrt (1 + M 1 ^ 2) := by
    intro w hw
    have hEqDeriv : iteratedFDerivWithin ℝ 1 χ.a (Metric.ball (0 : Transverse) ρ₂) w =
        χ.jets.jet 1 w := (χ.jets.agree 1 hk hw).symm
    have hLeJet : ‖fderiv ℝ χ.a w‖ ≤ ‖χ.jets.jet 1 w‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      have hFderivEq : fderiv ℝ χ.a w v =
          iteratedFDerivWithin ℝ 1 χ.a (Metric.ball (0 : Transverse) ρ₂) w (fun _ => v) := by
        rw [iteratedFDerivWithin_one_apply (Metric.isOpen_ball.uniqueDiffWithinAt hw),
          fderivWithin_of_isOpen Metric.isOpen_ball hw]
      rw [hFderivEq, hEqDeriv]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] using
        (χ.jets.jet 1 w).le_opNorm (fun _ : Fin 1 => v)
    have hJet : ‖fderiv ℝ χ.a w‖ ≤ M 1 := hLeJet.trans (hBd.jet_le 1 hk w (subset_closure hw))
    unfold BoundaryChart.areaDensity
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (fderiv ℝ χ.a w), hBd.M_nonneg 1])
  let B : ℝ := CK * Cψ * Real.sqrt (1 + M 1 ^ 2)
  have hBoundInt : Integrable (χ.wallPatch.indicator fun _ : Transverse => B) := by
    refine IntegrableOn.integrable_indicator ?_ hWallOpen.measurableSet
    have hMeasFin : volume χ.wallPatch < ⊤ :=
      (measure_mono (fun _ hw => Metric.ball_subset_closedBall hw.1)).trans_lt
        (isCompact_closedBall (0 : Transverse) ρ₂).measure_lt_top
    exact integrableOn_const (hs := hMeasFin.ne)
  have hMeas : AEStronglyMeasurable (χ.wallPatch.indicator g₀) volume :=
    (aestronglyMeasurable_indicator_iff hWallOpen.measurableSet).mpr
      (hg₀Cont.aestronglyMeasurable hWallOpen.measurableSet)
  refine hBoundInt.mono' hMeas (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ χ.wallPatch
  · rw [indicator_of_mem hw, indicator_of_mem hw]
    have hOrb : ‖orbitVector K (χ.graphPoint w)‖ ≤ CK := by
      have hOrbLe : ‖orbitVector K (χ.graphPoint w)‖ ≤ ‖K ((χ.graphPoint w) 2)‖ := by
        unfold orbitVector
        dsimp only
        split_ifs with hr
        · simp [norm_nonneg]
        · have hNormSq : ‖WithLp.toLp 2
              ![((χ.graphPoint w) 0 / ‖transversePart (χ.graphPoint w)‖) * K ((χ.graphPoint w) 2) 0,
                ((χ.graphPoint w) 1 / ‖transversePart (χ.graphPoint w)‖) * K ((χ.graphPoint w) 2) 0,
                K ((χ.graphPoint w) 2) 2]‖ ^ 2 ≤ ‖K ((χ.graphPoint w) 2)‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
              Fin.sum_univ_three, Fin.sum_univ_three]
            change ((χ.graphPoint w) 0 / ‖transversePart (χ.graphPoint w)‖ *
                  K ((χ.graphPoint w) 2) 0) ^ 2 +
                ((χ.graphPoint w) 1 / ‖transversePart (χ.graphPoint w)‖ *
                  K ((χ.graphPoint w) 2) 0) ^ 2 +
                K ((χ.graphPoint w) 2) 2 ^ 2 ≤
              K ((χ.graphPoint w) 2) 0 ^ 2 + K ((χ.graphPoint w) 2) 1 ^ 2 +
                K ((χ.graphPoint w) 2) 2 ^ 2
            have hTsq : ‖transversePart (χ.graphPoint w)‖ ^ 2 =
                (χ.graphPoint w) 0 ^ 2 + (χ.graphPoint w) 1 ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq]
              simp [transversePart, Fin.sum_univ_two]
            have hPart : ((χ.graphPoint w) 0 / ‖transversePart (χ.graphPoint w)‖ *
                  K ((χ.graphPoint w) 2) 0) ^ 2 +
                ((χ.graphPoint w) 1 / ‖transversePart (χ.graphPoint w)‖ *
                  K ((χ.graphPoint w) 2) 0) ^ 2 =
                K ((χ.graphPoint w) 2) 0 ^ 2 := by
              field_simp [hr]
              nlinarith [hTsq]
            nlinarith [hPart, sq_nonneg (K ((χ.graphPoint w) 2) 1)]
          nlinarith [norm_nonneg (K ((χ.graphPoint w) 2)),
            norm_nonneg (WithLp.toLp 2
              ![((χ.graphPoint w) 0 / ‖transversePart (χ.graphPoint w)‖) * K ((χ.graphPoint w) 2) 0,
                ((χ.graphPoint w) 1 / ‖transversePart (χ.graphPoint w)‖) * K ((χ.graphPoint w) 2) 0,
                K ((χ.graphPoint w) 2) 2])]
      exact hOrbLe.trans (hCK w hw.1)
    have hAreaPos : 0 ≤ χ.areaDensity w := Real.sqrt_nonneg _
    have hNorm : ‖g₀ w‖ ≤ ‖orbitVector K (χ.graphPoint w)‖ * ‖ψ (χ.graphPoint w)‖ * χ.areaDensity w := by
      dsimp only [g₀]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hAreaPos]
      exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) hAreaPos
    exact hNorm.trans (mul_le_mul (mul_le_mul hOrb (hCψ _) (norm_nonneg _) hCK0)
      (hAreaBd w hw.1) hAreaPos (mul_nonneg hCK0 hCψ0))
  · simp [indicator_of_notMem hw]

theorem sideBoundaryChart_wallPairing {h : ℝ → ℝ} {x₀ : Cartesian} {θ : Real.Angle}
    {ρ ρ₂ : ℝ} {kChart : ℕ} {β Kchart : ℝ} (_hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < ρ)
    (hDiff : ∀ z ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ h z)
    (hLower : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z)
    (hBall1 : Metric.ball (rotation θ x₀) ρ ⊆ Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8))
    (hBall2 : Metric.ball (meridianPoint (h (x₀ 2)) (x₀ 2)) (1 / 8) ⊆ positiveSidePatch)
    (χ : BoundaryChart (unitSlab h 1) x₀ ρ₂ kChart β Kchart) (hk : 1 ≤ kChart)
    (he : χ.e = sideChartIsometry θ) (ha : χ.a = sideChartHeight h (rotation θ x₀))
    {g : Cartesian → Cartesian}
    (hg : ∀ z ∈ Ioo (-1 : ℝ) 1, Continuous (fun φ => g (wallPoint h φ z)))
    {K : ℝ → Cartesian} (hKCont : ContinuousOn K (Ioo (-1 : ℝ) 1))
    (hKeq : ∀ z ∈ Ioo (-1 : ℝ) 1, K z = polarMean (polarPullback h g) z)
    {ψ : Cartesian → Cartesian} (hψCont : Continuous ψ)
    (hψSupp : HasCompactSupport ψ) (hψBall : tsupport ψ ⊆ Metric.ball x₀ ρ₂) :
    χ.wallPairing (orbitVector K) ψ = lateralPairing h 1 ψ (wallOrbitMean h g) := by
  let c_rot := rotation θ x₀
  let G_wall : Transverse → ℝ := χ.wallPatch.indicator fun w =>
    ⟪orbitVector K (χ.graphPoint w), ψ (χ.graphPoint w)⟫_ℝ * χ.areaDensity w
  have hWallOpen : IsOpen χ.wallPatch := boundaryChart_isOpen_wallPatch χ
  have hGInt : Integrable G_wall volume :=
    wallPairing_sideBoundaryChart_integrable hρ₂_lt hLower hBall1 hBall2 χ hk he ha hKCont
      hψCont hψSupp
  have hWallEqInt : χ.wallPairing (orbitVector K) ψ = ∫ w : Transverse, G_wall w := by
    rw [BoundaryChart.wallPairing, ← integral_indicator hWallOpen.measurableSet]
  let G_pair : ℝ × ℝ → ℝ := fun p => G_wall (WithLp.toLp 2 ![p.1 - c_rot 1, p.2 - c_rot 2])
  have hTransEq : (∫ w : Transverse, G_wall w) = ∫ p : ℝ × ℝ, G_pair p := by
    have hP1 : (∫ w : Transverse, G_wall w) = ∫ p : ℝ × ℝ, G_wall (WithLp.toLp 2 ![p.1, p.2]) := by
      have hComp := (measurePreserving_transversePair.symm.integral_comp
        transversePair.symm.measurableEmbedding G_wall).symm
      refine hComp.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
      dsimp only
      rw [transversePair_symm_apply]
    have hP2 : (∫ p : ℝ × ℝ, G_wall (WithLp.toLp 2 ![p.1, p.2])) = ∫ p : ℝ × ℝ, G_pair p := by
      have hShift := integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ)))
        (fun p : ℝ × ℝ => G_wall (WithLp.toLp 2 ![p.1, p.2])) (-(c_rot 1, c_rot 2))
      rw [hShift.symm]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp [G_pair, sub_eq_add_neg]
    exact hP1.trans hP2
  have hPairInt : Integrable G_pair volume := by
    have hInt1 : Integrable (fun p : ℝ × ℝ => G_wall (WithLp.toLp 2 ![p.1, p.2])) volume := by
      have hEmb := measurePreserving_transversePair.symm.integrable_comp_emb
        transversePair.symm.measurableEmbedding (g := G_wall)
      exact (hEmb.mpr hGInt).congr (Eventually.of_forall fun p => by
        rw [Function.comp_apply, transversePair_symm_apply])
    have hInt2 := (measurePreserving_add_right (volume : Measure (ℝ × ℝ))
      (-(c_rot 1, c_rot 2))).integrable_comp_of_integrable hInt1
    exact hInt2.congr (Eventually.of_forall fun p => by simp [G_pair, sub_eq_add_neg])
  have hFubini : (∫ p : ℝ × ℝ, G_pair p) = ∫ z : ℝ, ∫ y : ℝ, G_pair (y, z) :=
    integral_prod_symm G_pair hPairInt
  have hZZero : ∀ z : ℝ, z ∉ Ioo (-1 : ℝ) 1 → (∫ y : ℝ, G_pair (y, z)) = 0 := by
    intro z hz
    have hZero : ∀ y : ℝ, G_pair (y, z) = 0 := by
      intro y
      by_cases hw : WithLp.toLp 2 ![y - c_rot 1, z - c_rot 2] ∈ χ.wallPatch
      · have hwPos := sideChart_ball_mem_positiveSidePatch hρ₂_lt hBall1 hBall2 (subset_closure hw.1)
        simp only [c_rot, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel] at hwPos
        exact absurd (abs_lt.mp hwPos.2.2) hz
      · simp [G_pair, G_wall, indicator_of_notMem hw]
    simp [hZero]
  have hOuterIoo : (∫ z : ℝ, ∫ y : ℝ, G_pair (y, z)) =
      ∫ z in Ioo (-1 : ℝ) 1, ∫ y : ℝ, G_pair (y, z) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZZero]
  have hInnerEq : ∀ z ∈ Ioo (-1 : ℝ) 1,
      (∫ y : ℝ, G_pair (y, z)) =
        lateralAreaDensity h z * ∫ θ' : Real.Angle, ⟪ψ (wallPoint h θ' z), wallOrbitMean h g θ' z⟫_ℝ ∂angleHaar := by
    intro z hz
    have hHzPos : 0 < h z := (by norm_num : (0 : ℝ) < 9 / 10).trans_le (hLower z hz)
    let f : ℝ → ℝ := fun y =>
      ⟪orbitVector K (rotation (-θ) (WithLp.toLp 2 ![sideGraph h y z, y, z])),
        ψ (rotation (-θ) (WithLp.toLp 2 ![sideGraph h y z, y, z]))⟫_ℝ
    let arc := (fun t : ℝ => h z * Real.sin t) '' Icc (-(Real.pi / 6)) (Real.pi / 6)
    have hSinLower : h z * Real.sin (-(Real.pi / 6)) ≤ -(1 / 4) := by
      rw [Real.sin_neg, Real.sin_pi_div_six]
      linarith [hLower z hz]
    have hSinUpper : (1 / 4 : ℝ) ≤ h z * Real.sin (Real.pi / 6) := by
      rw [Real.sin_pi_div_six]
      linarith [hLower z hz]
    have hG_eq_arc : ∀ y : ℝ, G_pair (y, z) = arc.indicator (fun y => f y * sideAreaFactor h y z) y := by
      intro y
      let w : Transverse := WithLp.toLp 2 ![y - c_rot 1, z - c_rot 2]
      have hw0 : c_rot 1 + w 0 = y := by dsimp [w]; ring
      have hw1 : c_rot 2 + w 1 = z := by dsimp [w]; ring
      have hGraphPt : χ.graphPoint w = rotation (-θ) (WithLp.toLp 2 ![sideGraph h y z, y, z]) := by
        have hG := sideChart_graphPoint (h := h) x₀ θ w
        change x₀ + χ.e.symm (WithLp.toLp 2 ![w 0, w 1, χ.a w]) = _
        rw [he, ha]
        simpa [c_rot, hw0, hw1] using hG
      by_cases hw : w ∈ χ.wallPatch
      · have hwPos := sideChart_ball_mem_positiveSidePatch hρ₂_lt hBall1 hBall2 (subset_closure hw.1)
        simp only [c_rot, hw0, hw1] at hwPos
        have hyBd : |y| ≤ 1 / 4 := hwPos.2.1
        have hyIcc : y ∈ Icc (h z * Real.sin (-(Real.pi / 6))) (h z * Real.sin (Real.pi / 6)) :=
          ⟨hSinLower.trans (abs_le.mp hyBd).1, (abs_le.mp hyBd).2.trans hSinUpper⟩
        have hyArc : y ∈ arc := by
          have hIm : ContinuousOn (fun t : ℝ => h z * Real.sin t)
              (Icc (-(Real.pi / 6)) (Real.pi / 6)) :=
            (continuous_const.mul Real.continuous_sin).continuousOn
          have hIvt := intermediate_value_Icc (by linarith [Real.pi_pos] : -(Real.pi / 6) ≤ Real.pi / 6) hIm
          exact hIvt hyIcc
        have hRad : 0 < h z ^ 2 - y ^ 2 :=
          (by norm_num : (0 : ℝ) < 7 / 10).trans_le (sideGraph_radicand_lower (hLower z hz) hyBd)
        have hArea : χ.areaDensity w = sideAreaFactor h y z := by
          have hA0 := sideChart_areaDensity_eq χ ha
            (by rw [hw1]; exact hDiff z hz)
            (by rw [hw0, hw1]; exact hRad)
          simpa [c_rot, hw0, hw1] using hA0
        change G_wall w = arc.indicator (fun y => f y * sideAreaFactor h y z) y
        rw [indicator_of_mem hyArc]
        dsimp only [G_wall, f]
        rw [indicator_of_mem hw, hGraphPt, hArea]
      · have hNotBall : χ.graphPoint w ∉ Metric.ball x₀ ρ₂ := by
          intro hMem
          exact hw ((mem_wallPatch_iff_graphPoint_mem_ball χ w).mpr hMem)
        have hNotSupp : χ.graphPoint w ∉ tsupport ψ := fun hMem => hNotBall (hψBall hMem)
        have hZeroψ : ψ (rotation (-θ) (WithLp.toLp 2 ![sideGraph h y z, y, z])) = 0 := by
          rw [← hGraphPt]
          exact image_eq_zero_of_notMem_tsupport hNotSupp
        change G_wall w = arc.indicator (fun y => f y * sideAreaFactor h y z) y
        dsimp only [G_wall]
        rw [indicator_of_notMem hw]
        by_cases hyArc : y ∈ arc
        · rw [indicator_of_mem hyArc]
          simp [f, hZeroψ]
        · rw [indicator_of_notMem hyArc]
    have hArcMeas : MeasurableSet arc :=
      (isCompact_Icc.image (continuous_const.mul Real.continuous_sin)).isClosed.measurableSet
    have hStep1 : (∫ y : ℝ, G_pair (y, z)) =
        ∫ y in arc, f y * sideAreaFactor h y z := by
      simp_rw [hG_eq_arc]
      exact integral_indicator hArcMeas
    have hSubArc : Icc (-(Real.pi / 6)) (Real.pi / 6) ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      intro t ht
      exact ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
    have hStep2 : (∫ y in arc, f y * sideAreaFactor h y z) =
        lateralAreaDensity h z *
          ∫ α in ((↑) : ℝ → Real.Angle) '' Icc (-(Real.pi / 6)) (Real.pi / 6),
            f (h z * α.sin) ∂angleHaar := by
      simpa only [lateralAreaDensity] using
        integral_sideArea_eq_angleHaar (hDiff z hz) hHzPos hSubArc f
    let g_ang : Real.Angle → ℝ := fun α =>
      ⟪orbitVector K (wallPoint h (α - θ) z), ψ (wallPoint h (α - θ) z)⟫_ℝ
    have hg_ang_eq : EqOn (fun α : Real.Angle => f (h z * α.sin)) g_ang
        (((↑) : ℝ → Real.Angle) '' Icc (-(Real.pi / 6)) (Real.pi / 6)) := by
      rintro α ⟨t, ht, rfl⟩
      dsimp only [f, g_ang]
      rw [Real.Angle.sin_coe, wallPoint_sub_angle_eq_sideGraph θ ht hHzPos]
    have hSubZero : ∀ α : Real.Angle,
        α ∉ ((↑) : ℝ → Real.Angle) '' Icc (-(Real.pi / 6)) (Real.pi / 6) → g_ang α = 0 := by
      intro α hNot
      have hNotBall : wallPoint h (α - θ) z ∉ Metric.ball x₀ ρ₂ := by
        intro hMem
        exact hNot (mem_subarc_of_wallPoint_mem_ball hρ₂_lt.le hLower hBall1 hBall2 hz hMem)
      have hNotSupp : wallPoint h (α - θ) z ∉ tsupport ψ := fun hMem => hNotBall (hψBall hMem)
      simp [g_ang, image_eq_zero_of_notMem_tsupport hNotSupp]
    have hAngleSubMeas : MeasurableSet (((↑) : ℝ → Real.Angle) '' Icc (-(Real.pi / 6)) (Real.pi / 6)) :=
      (isCompact_Icc.image (AddCircle.continuous_mk' (2 * Real.pi))).isClosed.measurableSet
    have hStep3 : (∫ α in ((↑) : ℝ → Real.Angle) '' Icc (-(Real.pi / 6)) (Real.pi / 6),
          f (h z * α.sin) ∂angleHaar) = ∫ α : Real.Angle, g_ang α ∂angleHaar := by
      rw [setIntegral_congr_fun hAngleSubMeas hg_ang_eq]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (μ := angleHaar) hSubZero
    have hStep4 : (∫ α : Real.Angle, g_ang α ∂angleHaar) =
        ∫ θ' : Real.Angle, ⟪orbitVector K (wallPoint h θ' z), ψ (wallPoint h θ' z)⟫_ℝ ∂angleHaar := by
      simpa only [g_ang, sub_eq_add_neg] using
        integral_add_right_eq_self (μ := angleHaar)
          (fun θ' : Real.Angle => ⟪orbitVector K (wallPoint h θ' z), ψ (wallPoint h θ' z)⟫_ℝ) (-θ)
    have hStep5 : (∫ θ' : Real.Angle, ⟪orbitVector K (wallPoint h θ' z), ψ (wallPoint h θ' z)⟫_ℝ ∂angleHaar) =
        ∫ θ' : Real.Angle, ⟪ψ (wallPoint h θ' z), wallOrbitMean h g θ' z⟫_ℝ ∂angleHaar := by
      refine integral_congr_ae (Eventually.of_forall fun θ' => ?_)
      have hOrb : orbitVector K (wallPoint h θ' z) = wallOrbitMean h g θ' z :=
        orbitVector_wallPoint K hKeq hg (fun u hu => (by norm_num : (0 : ℝ) < 9 / 10).trans_le (hLower u hu)) θ' hz
      change ⟪orbitVector K (wallPoint h θ' z), ψ (wallPoint h θ' z)⟫_ℝ = _
      rw [hOrb, real_inner_comm]
    rw [hStep1, hStep2, hStep3, hStep4, hStep5]
  rw [hWallEqInt, hTransEq, hFubini, hOuterIoo]
  unfold lateralPairing
  exact setIntegral_congr_fun measurableSet_Ioo hInnerEq

private theorem frobeniusPairing_add_left (A B C : AppA.Lemma05Statement.Tensor) :
    frobeniusPairing (A + B) C = frobeniusPairing A C + frobeniusPairing B C := by
  unfold frobeniusPairing
  simp only [add_apply, inner_add_left, Finset.sum_add_distrib]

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

private theorem weakDerivative_mono {Ω₁ Ω₂ : Set Cartesian} (hSub : Ω₂ ⊆ Ω₁)
    (h₁ : MeasurableSet Ω₁) (h₂ : MeasurableSet Ω₂)
    {u : Cartesian → Cartesian} {D : Cartesian → AppA.Lemma05Statement.Tensor}
    (h : WeakDerivative volume Ω₁ u D) : WeakDerivative volume Ω₂ u D := by
  intro e ψ hψ hc hSupp
  have hEq1 : Ω₂.indicator (fun y => fderiv ℝ ψ y e • u y) =
      Ω₁.indicator (fun y => fderiv ℝ ψ y e • u y) := by
    ext y
    by_cases hy2 : y ∈ Ω₂
    · rw [indicator_of_mem hy2, indicator_of_mem (hSub hy2)]
    · rw [indicator_of_notMem hy2]
      by_cases hy1 : y ∈ Ω₁
      · have hNot : y ∉ tsupport ψ := fun ht => hy2 (hSupp ht)
        have hFz : fderiv ℝ ψ y = 0 := by
          simp [(notMem_tsupport_iff_eventuallyEq.mp hNot).fderiv_eq]
        rw [indicator_of_mem hy1, hFz]
        simp
      · rw [indicator_of_notMem hy1]
  have hEq2 : Ω₂.indicator (fun y => ψ y • D y e) = Ω₁.indicator (fun y => ψ y • D y e) := by
    ext y
    by_cases hy2 : y ∈ Ω₂
    · rw [indicator_of_mem hy2, indicator_of_mem (hSub hy2)]
    · rw [indicator_of_notMem hy2]
      by_cases hy1 : y ∈ Ω₁
      · have hNot : y ∉ tsupport ψ := fun ht => hy2 (hSupp ht)
        rw [indicator_of_mem hy1, image_eq_zero_of_notMem_tsupport hNot, zero_smul]
      · rw [indicator_of_notMem hy1]
  rw [← integral_indicator h₂, hEq1, integral_indicator h₁, h e ψ hψ hc (hSupp.trans hSub),
    ← integral_indicator h₁, ← hEq2, integral_indicator h₂]

private theorem setIntegral_inter_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U B : Set Cartesian} (hU : MeasurableSet U) (hB : MeasurableSet B) {F : Cartesian → E}
    (hZero : ∀ x ∉ B, F x = 0) : (∫ x in U, F x) = ∫ x in U ∩ B, F x := by
  rw [← integral_indicator hU, ← integral_indicator (hU.inter hB)]
  congr 1
  ext x
  by_cases hx : x ∈ U <;> by_cases hxb : x ∈ B <;> simp [hx, hxb, hZero]

/-- An interior ball in `unitSlab h 1` sees zero lateral pairing. -/
theorem interior_lateralPairing_eq_zero {h : ℝ → ℝ}
    (hLower : ∀ z ∈ Ioo (-1 : ℝ) 1, (0 : ℝ) < h z)
    {x₀ : Cartesian} {r₀ : ℝ} (hSub : Metric.ball x₀ r₀ ⊆ unitSlab h 1)
    {ψ : Cartesian → Cartesian} (hψBall : tsupport ψ ⊆ Metric.ball x₀ r₀)
    (G : Real.Angle → ℝ → Cartesian) :
    lateralPairing h 1 ψ G = 0 := by
  unfold lateralPairing
  have hZero : ∀ z ∈ Ioo (-1 : ℝ) 1,
      lateralAreaDensity h z * ∫ θ : Real.Angle, ⟪ψ (wallPoint h θ z), G θ z⟫_ℝ ∂angleHaar = 0 := by
    intro z hz
    have hPos : 0 < h z := hLower z hz
    have hInnerZero : ∀ θ : Real.Angle, ⟪ψ (wallPoint h θ z), G θ z⟫_ℝ = 0 := by
      intro θ
      have hNotSlab : wallPoint h θ z ∉ unitSlab h 1 := by
        intro hMem
        have hNormEq : ‖transversePart (wallPoint h θ z)‖ = h z := by
          have hWall := wallPoint_eq h θ z
          have hSq : ‖transversePart (wallPoint h θ z)‖ ^ 2 = h z ^ 2 := by
            rw [hWall, EuclideanSpace.real_norm_sq_eq]
            simp only [transversePart, Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            calc
              (h z * θ.cos) ^ 2 + (h z * θ.sin) ^ 2 = h z ^ 2 * (θ.cos ^ 2 + θ.sin ^ 2) := by ring
              _ = h z ^ 2 * 1 := by rw [Real.Angle.cos_sq_add_sin_sq]
              _ = h z ^ 2 := mul_one _
          nlinarith [norm_nonneg (transversePart (wallPoint h θ z)), hPos]
        have hLt : ‖transversePart (wallPoint h θ z)‖ < h z := by
          simpa [wallPoint_eq] using hMem.2
        linarith [hNormEq, hLt]
      have hNotSupp : wallPoint h θ z ∉ tsupport ψ := fun ht => hNotSlab (hSub (hψBall ht))
      rw [image_eq_zero_of_notMem_tsupport hNotSupp, inner_zero_left]
    simp [hInnerZero]
  rw [setIntegral_congr_fun measurableSet_Ioo hZero]
  exact integral_zero _ _

/-- Any ball inside `{x | |x 2| < 1}` turns the averaged symmetric slab law of `SlabWeakSolution`
into a `LocalWeakSolution` for `subtractSlabAxialMean h 1 W`. -/
theorem localWeakSolution_of_slabWeakIdentity {h : ℝ → ℝ}
    {W F g : Cartesian → Cartesian} {G Φ : Cartesian → AppA.Lemma05Statement.Tensor}
    {p q : Cartesian → ℝ}
    (hSol : SlabWeakSolution h W G p F Φ q g)
    (hOpen : IsOpen (unitSlab h 1)) (hBound : Bornology.IsBounded (unitSlab h 1))
    (hΦCont : ContinuousOn Φ (unitSlab h 1)) (hΦ₂ : MemLp Φ 2 (volume.restrict (unitSlab h 1)))
    (hF₂ : MemLp F 2 (volume.restrict (unitSlab h 1)))
    (hΦAvg₂ : MemLp (orthogonalTensorAverage Φ) 2 (volume.restrict (unitSlab h 1)))
    (hg : ∀ z ∈ Ioo (-1 : ℝ) 1, Continuous (fun φ => g (wallPoint h φ z)))
    {K : ℝ → Cartesian}
    {x₀ : Cartesian} {r₀ : ℝ}
    (hAxial : Metric.ball x₀ r₀ ⊆ {x : Cartesian | |x 2| < 1})
    (wall : (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ)
    (hWall : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball x₀ r₀ →
      wall (orbitVector K) ψ = lateralPairing h 1 ψ (wallOrbitMean h g)) :
    LocalWeakSolution 1 (unitSlab h 1 ∩ Metric.ball x₀ r₀) (Metric.ball x₀ r₀) wall
      (subtractSlabAxialMean h 1 W) G p (orthogonalAverage F) (orthogonalTensorAverage Φ) q
      (orbitVector K) := by
  have hSub : unitSlab h 1 ∩ Metric.ball x₀ r₀ ⊆ unitSlab h 1 := inter_subset_left
  have hQOpen : IsOpen (unitSlab h 1 ∩ Metric.ball x₀ r₀) := hOpen.inter Metric.isOpen_ball
  obtain ⟨hV, hVWeak⟩ := weakDerivative_subtractSlabAxialMean hBound.measure_lt_top
    hSol.velocity_memLp hSol.gradient_memLp hSol.weakGradient
  have hLaw : ∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → AxiallySupportedTest v →
      CartesianAxisymmetricOn (unitSlab h 1) v →
      (∀ x ∈ unitSlab h 1, -x 1 * v x 0 + x 0 * v x 1 = 0) →
      SlabWeakIdentity h 1 (fun x => stress 1 (p x) (G x)) Φ F (fun θ z => g (wallPoint h θ z)) v := by
    intro v hv1 hvAx hvSym hvSwirl
    have hvEnd : EndSupportedTest v := hvAx
    have hMom := hSol.momentum v hv1 hvEnd hvSym hvSwirl
    have hStress₂ : MemLp (fun x => stress 1 (p x) (G x)) 2 (volume.restrict (unitSlab h 1)) :=
      Lemma01StressAction.memLp_stress hSol.gradient_memLp hSol.pressure_memLp
    have hIntS := integrableOn_frobeniusPairing_of_memLp hOpen.measurableSet hBound hStress₂ hv1
    have hIntΦ := integrableOn_frobeniusPairing_of_memLp hOpen.measurableSet hBound hΦ₂ hv1
    unfold SlabWeakIdentity
    rw [← integral_add hIntS hIntΦ]
    simpa only [frobeniusPairing_add_left] using hMom
  have hAvgWeak := Lemma01SymmetricWeakLaw.weakIdentity_of_slabSymmetric hOpen hBound
    hSol.weakGradient hSol.velocity_memLp hSol.gradient_memLp hSol.pressure_memLp
    hSol.symmetric hSol.pressure_axisymmetric hΦCont hΦ₂ hF₂ hg hLaw
  refine
    { velocity_memLp := hV.mono_measure (Measure.restrict_mono hSub le_rfl)
      gradient_memLp := hSol.gradient_memLp.mono_measure (Measure.restrict_mono hSub le_rfl)
      pressure_memLp := hSol.pressure_memLp.mono_measure (Measure.restrict_mono hSub le_rfl)
      weakGradient := weakDerivative_mono hSub hOpen.measurableSet hQOpen.measurableSet hVWeak
      divergence := ae_restrict_of_ae_restrict_of_subset hSub hSol.divergence
      momentum := ?_ }
  intro ψ hψCont hψSupp hψBall
  have hψ1 : ContDiff ℝ 1 ψ := hψCont.of_le (by simp)
  have hAx : AxiallySupportedTest ψ := by
    refine ⟨(fun x : Cartesian => x 2) '' tsupport ψ,
      hψSupp.isCompact.image (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact abs_lt.mp (hAxial (hψBall hx))
    · intro x hx
      have hNotSupp : x ∉ tsupport ψ := fun ht => hx ⟨x, ht, rfl⟩
      exact ⟨image_eq_zero_of_notMem_tsupport hNotSupp,
        by simp [(notMem_tsupport_iff_eventuallyEq.mp hNotSupp).fderiv_eq]⟩
  have hId := hAvgWeak ψ hψ1 hAx
  have hStress₂ : MemLp (fun x => stress 1 (p x) (G x)) 2 (volume.restrict (unitSlab h 1)) :=
    Lemma01StressAction.memLp_stress hSol.gradient_memLp hSol.pressure_memLp
  have hIntS := integrableOn_frobeniusPairing_of_memLp hOpen.measurableSet hBound hStress₂ hψ1
  have hIntΦAvg := integrableOn_frobeniusPairing_of_memLp hOpen.measurableSet hBound hΦAvg₂ hψ1
  have hIntS_sub := hIntS.mono_measure (Measure.restrict_mono hSub le_rfl)
  have hIntΦ_sub := hIntΦAvg.mono_measure (Measure.restrict_mono hSub le_rfl)
  have hLhsEq : (∫ x in unitSlab h 1 ∩ Metric.ball x₀ r₀,
        frobeniusPairing (stress 1 (p x) (G x) + orthogonalTensorAverage Φ x) (fderiv ℝ ψ x)) =
      (∫ x in unitSlab h 1, frobeniusPairing (stress 1 (p x) (G x)) (fderiv ℝ ψ x)) +
      (∫ x in unitSlab h 1, frobeniusPairing (orthogonalTensorAverage Φ x) (fderiv ℝ ψ x)) := by
    have hAddSub : (∫ x in unitSlab h 1 ∩ Metric.ball x₀ r₀,
          frobeniusPairing (stress 1 (p x) (G x) + orthogonalTensorAverage Φ x) (fderiv ℝ ψ x)) =
        (∫ x in unitSlab h 1 ∩ Metric.ball x₀ r₀,
          frobeniusPairing (stress 1 (p x) (G x)) (fderiv ℝ ψ x)) +
        (∫ x in unitSlab h 1 ∩ Metric.ball x₀ r₀,
          frobeniusPairing (orthogonalTensorAverage Φ x) (fderiv ℝ ψ x)) := by
      simp_rw [frobeniusPairing_add_left]
      exact integral_add hIntS_sub hIntΦ_sub
    have hZ1 : ∀ x ∉ Metric.ball x₀ r₀,
        frobeniusPairing (stress 1 (p x) (G x)) (fderiv ℝ ψ x) = 0 := by
      intro x hx
      have hNotSupp : x ∉ tsupport ψ := fun ht => hx (hψBall ht)
      have hFz : fderiv ℝ ψ x = 0 := by
        simp [(notMem_tsupport_iff_eventuallyEq.mp hNotSupp).fderiv_eq]
      simp [frobeniusPairing, hFz]
    have hZ2 : ∀ x ∉ Metric.ball x₀ r₀,
        frobeniusPairing (orthogonalTensorAverage Φ x) (fderiv ℝ ψ x) = 0 := by
      intro x hx
      have hNotSupp : x ∉ tsupport ψ := fun ht => hx (hψBall ht)
      have hFz : fderiv ℝ ψ x = 0 := by
        simp [(notMem_tsupport_iff_eventuallyEq.mp hNotSupp).fderiv_eq]
      simp [frobeniusPairing, hFz]
    rw [hAddSub,
      setIntegral_inter_eq hOpen.measurableSet Metric.isOpen_ball.measurableSet hZ1,
      setIntegral_inter_eq hOpen.measurableSet Metric.isOpen_ball.measurableSet hZ2]
  have hRhsVol : (∫ x in unitSlab h 1, ⟪orthogonalAverage F x, ψ x⟫_ℝ) =
      ∫ x in unitSlab h 1 ∩ Metric.ball x₀ r₀, ⟪orthogonalAverage F x, ψ x⟫_ℝ := by
    refine setIntegral_inter_eq hOpen.measurableSet Metric.isOpen_ball.measurableSet fun x hx => ?_
    have hNotSupp : x ∉ tsupport ψ := fun ht => hx (hψBall ht)
    rw [image_eq_zero_of_notMem_tsupport hNotSupp, inner_zero_right]
  rw [hLhsEq, hId, hRhsVol, hWall ψ hψCont hψSupp hψBall]

end WeakBridge

end

end DropFormation.Manuscript.AppB.Lemma01LocalBridge