import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import DropFormation.Manuscript.AppC.Lemma03Statement
import DropFormation.Manuscript.AppC.Lemma06SliceStatement
import DropFormation.Manuscript.AppC.Prop01Statement
import DropFormation.Manuscript.AppD.Lemma02FixedForceClosure
import DropFormation.Manuscript.AppD.Lemma02FrameJets
import DropFormation.Manuscript.AppD.Lemma02PhysicalEstimate
import DropFormation.Manuscript.AppD.Lemma02SectionMean
import DropFormation.Manuscript.AppD.Lemma02TranslationEquivariance
import DropFormation.Manuscript.S02.Prop01Balance
import DropFormation.Manuscript.S06.Prop01ClosureJets

/-!
# Single-slice physical frame, Stokes reduction, and translation equivariance

This helper module provides the four physical bridges needed to assemble Lemma D.2
from the single-slice setting (`AppD.Lemma02Statement`):
1. The order isomorphism and `C^4` regularity of the volume-label lift `Z`, `H = h ∘ Z`.
2. Verification of the normalized section-mean gauge (`sectionMean b ũ 0 = 0`),
   radial-flux law, and `normalizedSectionError_eq_frame` on a Stokes `Slice L`.
3. Graded frame jet, global bound `b y ≤ 1 + |y|`, and C.6 `HolderNormLe` bounds for `b`.
4. Translation equivariance of `WindowSetting.graphOperator` and `closureShape` on
   `LineSupportedHolderProfile 2 α (MD + 1)` via §C.1 existence and Lemma C.3 uniqueness.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

namespace DropFormation.Manuscript.AppD.Lemma02SliceTranslate

open AppA.Lemma03AffineTransport
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppB.Lemma01MeanSubtraction (axialUnit)
open AppB.Lemma01OrthogonalAction (rotation rotation_apply rotation_real)
open AppC.Lemma02DecayFromSlabs (stressColumn)
open AppC.Lemma02RampCancellation (rampSlab measurableSet_rampSlab)
open AppC.Lemma02Stress (frobeniusPairing)
open AppC.Lemma06Cutoff (localizedRadius localizedRadius_eq_inner localizedRadius_zero
  contDiff_windowCutoff)
open AppC.Lemma06Kinematics (radialFlux sectionAxialMean sectionAxialMean_eq_disc
  reducedGraphVelocity)
open AppC.Lemma06MovingFrame (wallKinematicVelocity)
open AppC.Lemma06Statement (HolderNormLe)
open AppC.Prop01GraphBoundary (graphCurvature normalFactor wallNormal wallParam)
open AppC.Prop01GraphChange (graphTube isOpen_graphTube)
open AppC.Prop01RemoteGraphVelocity (WindowPerturbation windowGraph)
open AppC.WindowSetting (IsCapillarySolution IsFixedForceSolution
  IsRegularFixedForceSolution IsTubeTest backgroundStrain capillaryWallPairing
  fixedForceVelocity graphOperator sectionMean stretchingGradient stretchingPressure)
open AppF.FrameJet (frame_jet_of_contDiff)
open AppF.Lemma03 (envelope jet radiusFrame frame_height)
open AppF.Lemma03Statement (Slice windowVelocity)
open AppF.Lemma05MeanVelocityFormula (meanVelocity_eq_fixedCylinder_integral)
open Lemma02FixedForceClosure (closureShape closureShape_onReal)
open Lemma02FrameJets (frameDerivative_high_on_band frameSlope_le_of_global_bound)
open Lemma02SectionMean (normalizedSectionError_eq_frame radialMean_dilate_sub_const)
open Lemma02TranslationEquivariance (reducedGraphVelocity_congrAE reducedGraphVelocity_shifted
  shiftedVelocity)
open S02.Prop01 (flux force meanVelocity sectionError tension)
open S02.Prop01Balance (axialForce_eq hasDerivAt_sectionFlux sectionFlux
  sectionFlux_eq_disc sectionPoint)
open S02.Prop01Slab (integral_radialEuclideanDisc)
open S06.Prop01ClosureJets (hasDerivAt_jet)

noncomputable section

/-! ## Part 1: Inverse volume label and smoothness of `H` -/

/-- A positive smooth periodic height is uniformly bounded above on `ℝ`. -/
theorem slice_radius_bddAbove {L : ℝ} [Fact (0 < L)] (S : Slice L) :
    ∃ Rmax : ℝ, 0 < Rmax ∧ ∀ z : ℝ, liftCircle L S.h z ≤ Rmax := by
  have hL : 0 < L := Fact.out
  obtain ⟨Rmax, hRmax⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := L)).bddAbove_image S.smooth.continuous.continuousOn
  have h0 : liftCircle L S.h 0 ≤ Rmax :=
    hRmax (mem_image_of_mem _ ⟨le_rfl, hL.le⟩)
  have hPos : 0 < Rmax := lt_of_lt_of_le (S.pos 0) h0
  refine ⟨Rmax, hPos, fun z => ?_⟩
  let k : ℤ := -⌊z / L⌋
  have hLower : 0 ≤ z + k • L := by
    have hfl := Int.floor_le (z / L)
    have h1 : (⌊z / L⌋ : ℝ) * L ≤ z := (le_div_iff₀ hL).mp hfl
    have hk : (k : ℝ) * L = -((⌊z / L⌋ : ℝ) * L) := by simp [k]
    rw [zsmul_eq_mul, hk]
    linarith only [h1]
  have hUpper : z + k • L ≤ L := by
    have hfl := Int.lt_floor_add_one (z / L)
    have h1 : z < ((⌊z / L⌋ : ℝ) + 1) * L := (div_lt_iff₀ hL).mp hfl
    have hk : (k : ℝ) * L = -((⌊z / L⌋ : ℝ) * L) := by simp [k]
    rw [zsmul_eq_mul, hk]
    linarith only [h1]
  have hPer : liftCircle L S.h (z + k • L) = liftCircle L S.h z :=
    (liftCircle_periodic S.h).zsmul k z
  rw [← hPer]
  exact hRmax (mem_image_of_mem _ ⟨hLower, hUpper⟩)

/-- An everywhere differentiable map with uniformly positive derivative induces an
order isomorphism `ℝ ≃o ℝ` and inherits `C^4` smoothness when `deriv Z = F ∘ Z`. -/
theorem slice_volumeLabel_iso_and_contDiff {L : ℝ} [Fact (0 < L)] (S : Slice L)
    (Z : ℝ → ℝ) (hInf : ContDiff ℝ ∞ (liftCircle L S.h))
    (hInv : ∀ s : ℝ, HasDerivAt Z ((liftCircle L S.h (Z s) ^ 2)⁻¹) s) :
    ∃ (Ziso : ℝ ≃o ℝ), (∀ s, Ziso s = Z s) ∧ ContDiff ℝ 4 Z ∧
      ContDiff ℝ 4 (fun s => liftCircle L S.h (Z s)) := by
  obtain ⟨Rmax, hRmaxPos, hRmax⟩ := slice_radius_bddAbove S
  let c : ℝ := (Rmax ^ 2)⁻¹
  have hcPos : 0 < c := inv_pos.mpr (pow_pos hRmaxPos 2)
  have hdPos (s : ℝ) : c ≤ (liftCircle L S.h (Z s) ^ 2)⁻¹ := by
    have hPosZ : 0 < liftCircle L S.h (Z s) := S.pos _
    exact inv_anti₀ (pow_pos hPosZ 2) (pow_le_pow_left₀ hPosZ.le (hRmax (Z s)) 2)
  have hDiff : Differentiable ℝ Z := fun s => (hInv s).differentiableAt
  have hDeriv (s : ℝ) : deriv Z s = (liftCircle L S.h (Z s) ^ 2)⁻¹ := (hInv s).deriv
  have hStrict : StrictMono Z :=
    strictMono_of_deriv_pos fun s => lt_of_lt_of_le hcPos (hDeriv s ▸ hdPos s)
  have hLower (s : ℝ) (hs : 0 ≤ s) : Z 0 + c * s ≤ Z s := by
    have hMVT := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 s)
      hDiff.continuous.continuousOn (fun x _ => (hInv x).differentiableAt.differentiableWithinAt)
      (fun x _ => by rw [hDeriv x]; exact hdPos x) 0 ⟨le_rfl, hs⟩ s ⟨hs, le_rfl⟩
    linarith only [hMVT hs]
  have hUpper (s : ℝ) (hs : s ≤ 0) : Z s ≤ Z 0 + c * s := by
    have hMVT := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc s 0)
      hDiff.continuous.continuousOn (fun x _ => (hInv x).differentiableAt.differentiableWithinAt)
      (fun x _ => by rw [hDeriv x]; exact hdPos x) s ⟨le_rfl, hs⟩ 0 ⟨hs, le_rfl⟩
    linarith only [hMVT hs]
  have hSurj : Function.Surjective Z := by
    intro y
    let a := min 0 ((y - Z 0) / c - 1)
    let b := max 0 ((y - Z 0) / c + 1)
    have ha0 : a ≤ 0 := min_le_left _ _
    have hb0 : 0 ≤ b := le_max_left _ _
    have hab : a ≤ b := ha0.trans hb0
    have hZa : Z a ≤ y := by
      have ha1 : a ≤ (y - Z 0) / c - 1 := min_le_right _ _
      have h1 := hUpper a ha0
      have h2 : c * a ≤ y - Z 0 - c := by
        calc c * a ≤ c * ((y - Z 0) / c - 1) := mul_le_mul_of_nonneg_left ha1 hcPos.le
          _ = y - Z 0 - c := by field_simp [hcPos.ne']
      linarith only [h1, h2, hcPos]
    have hZb : y ≤ Z b := by
      have hb1 : (y - Z 0) / c + 1 ≤ b := le_max_right _ _
      have h1 := hLower b hb0
      have h2 : y - Z 0 + c ≤ c * b := by
        calc y - Z 0 + c = c * ((y - Z 0) / c + 1) := by field_simp [hcPos.ne']
          _ ≤ c * b := mul_le_mul_of_nonneg_left hb1 hcPos.le
      linarith only [h1, h2, hcPos]
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hab hDiff.continuous.continuousOn ⟨hZa, hZb⟩
    exact ⟨s, hs⟩
  let e : ℝ ≃ ℝ := Equiv.ofBijective Z ⟨hStrict.injective, hSurj⟩
  let Ziso : ℝ ≃o ℝ :=
    { toEquiv := e
      map_rel_iff' := @fun x y => hStrict.le_iff_le }
  have hZ_contDiff (n : ℕ) : ContDiff ℝ n Z := by
    induction n with
    | zero => exact contDiff_zero.mpr hDiff.continuous
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp, contDiff_succ_iff_deriv]
      refine ⟨hDiff, by simp, ?_⟩
      rw [show deriv Z = fun s => (liftCircle L S.h (Z s) ^ 2)⁻¹ from funext hDeriv]
      have hF : ContDiff ℝ n (fun r : ℝ => (liftCircle L S.h r ^ 2)⁻¹) :=
        ((hInf.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))).pow 2).inv (fun r => pow_ne_zero 2 (S.pos _).ne')
      exact hF.comp ih
  refine ⟨Ziso, fun _ => rfl, hZ_contDiff 4, ?_⟩
  exact (hInf.of_le (by norm_num)).comp (hZ_contDiff 4)

/-- Pullback of the volume label `s(x) = Z⁻¹(z₁ + H₁ x)` around base label `s₁`. -/
theorem slice_frame_label {L : ℝ} [Fact (0 < L)] (S : Slice L)
    (Z : ℝ → ℝ) (Ziso : ℝ ≃o ℝ) (hZ : ∀ s, Ziso s = Z s)
    (hInv : ∀ s : ℝ, HasDerivAt Z ((liftCircle L S.h (Z s) ^ 2)⁻¹) s)
    (hInf : ContDiff ℝ ∞ (liftCircle L S.h)) (s₁ s₂ : ℝ) :
    let z₁ := Z s₁
    let H₁ := liftCircle L S.h z₁
    let b := radiusFrame (liftCircle L S.h) z₁ H₁
    let s := fun x => Ziso.symm (z₁ + H₁ * x)
    let τ := (Z s₂ - z₁) / H₁
    0 < H₁ ∧ s 0 = s₁ ∧ s τ = s₂ ∧ b 0 = 1 ∧
      ContDiff ℝ ∞ b ∧ ContDiff ℝ 4 s ∧ Function.Periodic b (L / H₁) ∧
      (∀ x, liftCircle L S.h (Z (s x)) = H₁ * b x) ∧
      (∀ x, HasDerivAt s (H₁ ^ (3 : ℕ) * b x ^ (2 : ℕ)) x) := by
  intro z₁ H₁ b s τ
  have hH₁ : 0 < H₁ := S.pos _
  have hs0 : s 0 = s₁ := by
    dsimp [s, z₁]
    rw [mul_zero, add_zero, ← hZ s₁, Ziso.symm_apply_apply]
  have hsτ : s τ = s₂ := by
    dsimp [s, τ, z₁]
    rw [mul_div_cancel₀ _ hH₁.ne', add_sub_cancel, ← hZ s₂, Ziso.symm_apply_apply]
  have hb0 : b 0 = 1 := by
    change liftCircle L S.h (z₁ + H₁ * 0) / H₁ = 1
    rw [mul_zero, add_zero]
    exact div_self hH₁.ne'
  have hbInf : ContDiff ℝ ∞ b :=
    ((hInf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const H₁)
  have hbPer : Function.Periodic b (L / H₁) := by
    intro x
    change liftCircle L S.h (z₁ + H₁ * (x + L / H₁)) / H₁ =
      liftCircle L S.h (z₁ + H₁ * x) / H₁
    rw [mul_add, mul_div_cancel₀ _ hH₁.ne', ← add_assoc, liftCircle_periodic S.h]
  have hHeight (x : ℝ) : liftCircle L S.h (Z (s x)) = H₁ * b x := by
    have hZs : Z (s x) = z₁ + H₁ * x := by
      rw [← hZ (s x)]
      exact Ziso.apply_symm_apply _
    rw [hZs]
    exact frame_height hH₁ x
  have hLabel (x : ℝ) : HasDerivAt s (H₁ ^ (3 : ℕ) * b x ^ (2 : ℕ)) x := by
    let sx := s x
    have hDerivAtZ : HasDerivAt Z ((liftCircle L S.h (Z sx) ^ 2)⁻¹) sx := hInv sx
    have hRateNe : (liftCircle L S.h (Z sx) ^ 2)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero 2 (S.pos _).ne')
    have hSymmCont : ContinuousAt Ziso.symm (z₁ + H₁ * x) :=
      Ziso.toHomeomorph.continuous_invFun.continuousAt
    have hLeftInv : ∀ᶠ y in 𝓝 (z₁ + H₁ * x), Z (Ziso.symm y) = y :=
      Eventually.of_forall fun y => by rw [← hZ]; exact Ziso.apply_symm_apply y
    have hInvDeriv : HasDerivAt Ziso.symm (((liftCircle L S.h (Z sx) ^ 2)⁻¹)⁻¹) (z₁ + H₁ * x) :=
      HasDerivAt.of_local_left_inverse hSymmCont hDerivAtZ hRateNe hLeftInv
    have hAff : HasDerivAt (fun y => z₁ + H₁ * y) H₁ x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul H₁).const_add z₁
    have hComp := hInvDeriv.comp x hAff
    refine hComp.congr_deriv ?_
    rw [inv_inv, hHeight x]
    ring
  have hsSmooth (n : ℕ) : ContDiff ℝ n s := by
    induction n with
    | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hLabel x).continuousAt)
    | succ n _ =>
      rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hLabel x).differentiableAt, by simp, ?_⟩
      rw [show deriv s = fun x => H₁ ^ (3 : ℕ) * b x ^ (2 : ℕ) from funext fun x => (hLabel x).deriv]
      exact contDiff_const.mul ((hbInf.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))).pow 2)
  exact ⟨hH₁, hs0, hsτ, hb0, hbInf, hsSmooth 4, hbPer, hHeight, hLabel⟩

/-! ## Part 2: Section-mean gauge and Stokes section error on a single `Slice L` -/

private theorem continuous_meridian_radial (z : ℝ) :
    Continuous (fun r : ℝ => meridianPoint r z) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const

private theorem slice_meridianPoint_mem_liftedClosedTube {L : ℝ} [Fact (0 < L)] (S : Slice L)
    {r z : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ liftCircle L S.h z) :
    meridianPoint r z ∈ liftedClosedTube S.h := by
  have hSCont : Continuous S.h := continuous_coinduced_dom.mpr S.smooth.continuous
  rw [mem_liftedClosedTube_iff_definingFunction_le hSCont S.pos]
  have h0 : meridianPoint r z 0 = r := rfl
  have h1 : meridianPoint r z 1 = 0 := rfl
  have h2 : meridianPoint r z 2 = z := rfl
  change meridianPoint r z 0 ^ 2 + meridianPoint r z 1 ^ 2 -
    liftCircle L S.h (meridianPoint r z 2) ^ 2 ≤ 0
  rw [h0, h1, h2]
  have hSq : r ^ 2 ≤ liftCircle L S.h z ^ 2 :=
    (sq_le_sq₀ hr0 (S.pos z).le).2 hr
  linarith only [hSq]

/-- Continuity of the rescaled meridian axial velocity along `[0, b x]`. -/
theorem slice_window_continuousOn_meridian {L : ℝ} [Fact (0 < L)] (S : Slice L)
    (z₁ H₁ c x : ℝ) (hH₁ : 0 < H₁) :
    let b := radiusFrame (liftCircle L S.h) z₁ H₁
    let u := windowVelocity S.v z₁ H₁ c
    ContinuousOn (fun r => u (meridianPoint r x) 2) (Icc 0 (b x)) := by
  intro b u
  let z := z₁ + H₁ * x
  have hbEq : H₁ * b x = liftCircle L S.h z := (frame_height hH₁ x).symm
  have hScale (r : ℝ) :
      H₁ • meridianPoint r x + EuclideanSpace.single (2 : Fin 3) z₁ = meridianPoint (H₁ * r) z := by
    ext i
    fin_cases i <;> simp [meridianPoint, z, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, add_comm]
  have hVel : ContinuousOn (fun r => liftField L S.v (meridianPoint (H₁ * r) z)) (Icc 0 (b x)) := by
    refine S.stokes.velocityClosure.continuousOn.comp
      ((continuous_meridian_radial z).comp (continuous_const.mul continuous_id)).continuousOn ?_
    intro r hr
    exact slice_meridianPoint_mem_liftedClosedTube S
      (mul_nonneg hH₁.le hr.1) (hbEq ▸ mul_le_mul_of_nonneg_left hr.2 hH₁.le)
  have hEq : (fun r => u (meridianPoint r x) 2) =
      fun r => liftField L S.v (meridianPoint (H₁ * r) z) 2 - c := by
    funext r
    simp only [u, windowVelocity, hScale, PiLp.sub_apply, PiLp.single_apply, ↓reduceIte]
  rw [hEq]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn hVel).sub
    continuousOn_const

/-- The frame choice `c := m_v(z₁)` makes `sectionAxialMean b ũ x = m_v(z₁ + H₁ x) - c`. -/
theorem slice_window_sectionMean {L : ℝ} [Fact (0 < L)] (S : Slice L)
    (z₁ H₁ : ℝ) (hH₁ : 0 < H₁) (x : ℝ) :
    let b := radiusFrame (liftCircle L S.h) z₁ H₁
    let c := meanVelocity (fun q _ => liftCircle L S.h q) (flux (fun _ => S.h) (fun _ => S.v)) z₁ 0
    let u := windowVelocity S.v z₁ H₁ c
    sectionAxialMean b u x =
      meanVelocity (fun q _ => liftCircle L S.h q) (flux (fun _ => S.h) (fun _ => S.v))
        (z₁ + H₁ * x) 0 - c := by
  intro b c u
  let z := z₁ + H₁ * x
  let R := liftCircle L S.h z
  have hR : 0 < R := S.pos _
  let f (r : ℝ) := liftField L S.v (meridianPoint r z) 2
  have hCont : ContinuousOn f (Icc 0 R) := by
    refine (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
      (S.stokes.velocityClosure.continuousOn.comp (continuous_meridian_radial z).continuousOn ?_)
    intro r hr
    exact slice_meridianPoint_mem_liftedClosedTube S hr.1 hr.2
  have hScale : H₁ * b x = R := (frame_height hH₁ x).symm
  have hBpos : 0 < b x := by
    change 0 < R / H₁
    exact div_pos hR hH₁
  have hVel (r : ℝ) : u (meridianPoint r x) 2 = f (H₁ * r) - c := by
    have hPoint : H₁ • meridianPoint r x + EuclideanSpace.single (2 : Fin 3) z₁ =
        meridianPoint (H₁ * r) z := by
      ext i
      fin_cases i <;> simp [meridianPoint, z, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, add_comm]
    simp only [u, windowVelocity, hPoint, PiLp.sub_apply, PiLp.single_apply, ↓reduceIte, f]
  have hMean := meanVelocity_eq_fixedCylinder_integral (h := fun _ => S.h) (u := fun _ => S.v) z 0
    hR S.stokes.axisymmetric
  have hMap (r : ℝ) : AppC.Prop01GraphChange.radialMap (liftCircle L S.h) (meridianPoint r z) =
      meridianPoint (R * r) z := by
    ext i
    fin_cases i
    · rfl
    · change R * 0 = 0
      exact mul_zero _
    · rfl
  simp_rw [hMap] at hMean
  unfold sectionAxialMean
  rw [show (fun r => u (meridianPoint r x) 2) = fun r => f (H₁ * r) - c from funext hVel]
  rw [radialMean_dilate_sub_const hH₁ hBpos (by rw [hScale]; exact hCont), hScale]
  have hUnit : AppC.Prop01RadialTrace.radialMean R f =
      2 * ∫ r in (0 : ℝ)..1, r * f (R * r) := by
    unfold AppC.Prop01RadialTrace.radialMean
    have hInt : (∫ r in (0 : ℝ)..R, r * f r) = R ^ (2 : ℕ) * ∫ r in (0 : ℝ)..1, r * f (R * r) := by
      calc
        _ = R * ∫ r in (0 : ℝ)..1, (R * r) * f (R * r) := by
          symm
          simpa only [smul_eq_mul, mul_zero, mul_one] using
            intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun r => r * f r) R
        _ = _ := by simp only [mul_assoc, intervalIntegral.integral_const_mul, pow_two]
    rw [hInt]
    field_simp [hR.ne']
  rw [hUnit]
  exact congrArg (fun a : ℝ => a - c) hMean.symm

/-- Disc section mean zero at the center `ζ = 0`. -/
theorem slice_window_disc_mean_zero {L : ℝ} [Fact (0 < L)] (S : Slice L)
    (z₁ H₁ : ℝ) (hH₁ : 0 < H₁) :
    let b := radiusFrame (liftCircle L S.h) z₁ H₁
    let c := meanVelocity (fun q _ => liftCircle L S.h q) (flux (fun _ => S.h) (fun _ => S.v)) z₁ 0
    let u := windowVelocity S.v z₁ H₁ c
    sectionMean b u 0 = 0 := by
  intro b c u
  let J : Set ℝ := Set.univ
  have hSCont : Continuous S.h := continuous_coinduced_dom.mpr S.smooth.continuous
  have hAxis : CartesianAxisymmetricOn (rampSlab b J) u := by
    intro x hx θ
    let y : Cartesian := H₁ • x + EuclideanSpace.single (2 : Fin 3) z₁
    have hClosed : y ∈ liftedClosedTube S.h := by
      rw [mem_liftedClosedTube_iff_definingFunction_le hSCont S.pos]
      have hx' : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < b (x 2) := by
        simpa [rampSlab, J] using hx.2
      have hPosB : 0 < b (x 2) := by
        change 0 < liftCircle L S.h (z₁ + H₁ * x 2) / H₁
        exact div_pos (S.pos _) hH₁
      have hNorm : x 0 ^ 2 + x 1 ^ 2 < b (x 2) ^ 2 := by
        have := (sq_lt_sq₀ (norm_nonneg _) hPosB.le).2 hx'
        simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using this
      have hy0 : y 0 = H₁ * x 0 := by simp [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hy1 : y 1 = H₁ * x 1 := by simp [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hy2 : y 2 = z₁ + H₁ * x 2 := by
        simp [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm]
      have hRad : H₁ * b (x 2) = liftCircle L S.h (y 2) := by
        rw [hy2]
        exact (frame_height hH₁ (x 2)).symm
      change y 0 ^ 2 + y 1 ^ 2 - liftCircle L S.h (y 2) ^ 2 ≤ 0
      rw [hy0, hy1, ← hRad]
      nlinarith [sq_pos_iff.mpr hH₁.ne']
    have hLift := liftField_cartesianAxisymmetricOn S.stokes.axisymmetric y hClosed θ
    have hRotPoint : H₁ • rotateCartesian θ x + EuclideanSpace.single (2 : Fin 3) z₁ =
        rotateCartesian θ y := by
      ext i
      fin_cases i <;>
        simp [y, ← rotation_real, rotation_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        ring
    have hRotConst : rotateCartesian θ (EuclideanSpace.single (2 : Fin 3) c) =
        EuclideanSpace.single (2 : Fin 3) c := by
      ext i
      fin_cases i <;> simp [← rotation_real, rotation_apply]
    simp only [u, windowVelocity, hRotPoint, hLift]
    rw [← rotation_real θ (liftField L S.v y - EuclideanSpace.single (2 : Fin 3) c),
      (rotation (θ : Real.Angle)).map_sub, rotation_real, rotation_real, hRotConst]
  have hb0 : 0 < b 0 := by
    change 0 < liftCircle L S.h (z₁ + H₁ * 0) / H₁
    rw [mul_zero, add_zero]
    exact div_pos (S.pos _) hH₁
  unfold sectionMean
  rw [← sectionAxialMean_eq_disc (J := J) trivial hb0 hAxis]
  have h := slice_window_sectionMean S z₁ H₁ hH₁ 0
  rw [mul_zero, add_zero] at h
  linarith only [h]

/-- On a Stokes `Slice L`, the physical normalized section error equals the fixed-force
closure expression in the frame `(z₁, H₁, c₁)` at every `x : ℝ`. -/
theorem slice_normalizedSectionError_eq_frame {L : ℝ} [Fact (0 < L)] (S : Slice L)
    (z₁ H₁ x : ℝ) (hH₁ : 0 < H₁) :
    let b := radiusFrame (liftCircle L S.h) z₁ H₁
    let c := meanVelocity (fun q _ => liftCircle L S.h q) (flux (fun _ => S.h) (fun _ => S.v)) z₁ 0
    let u := windowVelocity S.v z₁ H₁ c
    sectionError 1 1 (fun _ => S.h) (fun _ => S.v) (fun _ => S.p) (z₁ + H₁ * x) 0 /
        liftCircle L S.h (z₁ + H₁ * x) =
      (S.tension / H₁) / b x - 1 + 6 * reducedGraphVelocity b u x := by
  intro b c u
  let z := z₁ + H₁ * x
  have hHpos : 0 < liftCircle L S.h z := S.pos _
  have hRadius : b x = liftCircle L S.h z / H₁ := rfl
  have hSCont : Continuous S.h := continuous_coinduced_dom.mpr S.smooth.continuous
  have hForce : force 1 1 (fun _ => S.h) (fun _ => S.v) (fun _ => S.p) z 0 =
      force 1 1 (fun _ => S.h) (fun _ => S.v) (fun _ => S.p) 0 0 :=
    axialForce_eq hSCont S.pos (S.smooth.of_le (by norm_num)) S.stokes z 0
  let Mphys (y : ℝ) := meanVelocity (fun q _ => liftCircle L S.h q) (flux (fun _ => S.h) (fun _ => S.v)) y 0
  have hQ (y : ℝ) : HasDerivAt (sectionFlux S.h S.v)
      (-(2 * Real.pi * liftCircle L S.h y * kinematicVelocity S.h S.v y)) y :=
    hasDerivAt_sectionFlux hSCont S.pos (S.smooth.of_le (by norm_num)) S.stokes y
  have hMdiff (y : ℝ) : DifferentiableAt ℝ Mphys y := by
    change DifferentiableAt ℝ
      (fun q => sectionFlux S.h S.v q / (Real.pi * liftCircle L S.h q ^ 2)) y
    have hden := (((S.smooth.of_le (show (1 : ℕ∞ω) ≤ 4 by norm_num)).differentiable one_ne_zero y).pow 2).const_mul Real.pi
    exact (hQ y).differentiableAt.div hden (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (S.pos _).ne'))
  have hMeanEq : sectionAxialMean b u = fun y => Mphys (z₁ + H₁ * y) - c :=
    funext fun y => slice_window_sectionMean S z₁ H₁ hH₁ y
  have hMeanDeriv : HasDerivAt (sectionAxialMean b u) (H₁ * deriv Mphys z) x := by
    rw [hMeanEq]
    have hAff : HasDerivAt (fun y => z₁ + H₁ * y) H₁ x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul H₁).const_add z₁
    have hComp := ((hMdiff z).hasDerivAt.comp x hAff).sub_const c
    refine hComp.congr_deriv ?_
    ring
  have hLiftAxis : CartesianAxisymmetricOn (liftedClosedTube S.h)
      (liftField L S.v) := fun p hp θ => liftField_cartesianAxisymmetricOn S.stokes.axisymmetric p hp θ
  have hSectionFluxEq (y : ℝ) :
      (∫ r in (0 : ℝ)..liftCircle L S.h y, r * liftField L S.v (meridianPoint r y) 2) =
        sectionFlux S.h S.v y / (2 * Real.pi) := by
    have hHy : 0 < liftCircle L S.h y := S.pos _
    have hDisc : (∫ w in Metric.ball (0 : Transverse) (liftCircle L S.h y),
        axialVelocity S.v (w, (y : AddCircle L))) =
        ∫ w in Metric.ball (0 : Transverse) (liftCircle L S.h y),
          liftField L S.v (meridianPoint ‖w‖ y) 2 := by
      apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro w hw
      have hNorm : ‖w‖ < liftCircle L S.h y := by simpa only [Metric.mem_ball, dist_zero_right] using hw
      have hMer : meridianPoint ‖w‖ y ∈ liftedTube S.h := by
        change ‖(periodicProjection L (meridianPoint ‖w‖ y)).1‖ < liftCircle L S.h y
        rwa [norm_transverse_meridian, abs_of_nonneg (norm_nonneg w)]
      have hProj : periodicProjection L (sectionPoint w y) = (w, (y : AddCircle L)) := by
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · rfl
      have hVal := cartesianAxisymmetric_axial_eq_meridian
        (fun x hx θ => hLiftAxis x (subset_closure hx) θ) hMer
      have hVal' : liftField L S.v (sectionPoint w y) 2 =
          liftField L S.v (meridianPoint ‖w‖ y) 2 := hVal
      unfold axialVelocity
      simpa only [liftField, Function.comp_apply, hProj] using hVal'
    rw [sectionFlux_eq_disc, hDisc, integral_radialEuclideanDisc
      (fun r => liftField L S.v (meridianPoint r y) 2) hHy.le]
    field_simp [Real.pi_ne_zero]
  have hRadialFluxEq : radialFlux b u = fun y =>
      (1 / H₁ ^ (2 : ℕ)) * (sectionFlux S.h S.v (z₁ + H₁ * y) / (2 * Real.pi) -
        c / 2 * liftCircle L S.h (z₁ + H₁ * y) ^ (2 : ℕ)) := by
    funext y
    let zy := z₁ + H₁ * y
    let Ry := liftCircle L S.h zy
    have hRy : 0 < Ry := S.pos _
    have hScale : H₁ * b y = Ry := (frame_height hH₁ y).symm
    have hVel (r : ℝ) : u (meridianPoint r y) 2 =
        liftField L S.v (meridianPoint (H₁ * r) zy) 2 - c := by
      have hPt : H₁ • meridianPoint r y + EuclideanSpace.single (2 : Fin 3) z₁ =
          meridianPoint (H₁ * r) zy := by
        ext i
        fin_cases i <;> simp [meridianPoint, zy, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, add_comm]
      simp only [u, windowVelocity, hPt, PiLp.sub_apply, PiLp.single_apply, ↓reduceIte]
    unfold radialFlux
    rw [show (fun r => r * u (meridianPoint r y) 2) =
        fun r => r * (liftField L S.v (meridianPoint (H₁ * r) zy) 2 - c) from funext fun r => by rw [hVel] ]
    have hIntRescale : (∫ r in (0 : ℝ)..b y,
        r * (liftField L S.v (meridianPoint (H₁ * r) zy) 2 - c)) =
        (1 / H₁ ^ (2 : ℕ)) * ∫ s in (0 : ℝ)..Ry, s * (liftField L S.v (meridianPoint s zy) 2 - c) := by
      have hc := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := b y)
        (fun s => s * (liftField L S.v (meridianPoint s zy) 2 - c)) H₁
      simp only [smul_eq_mul, mul_zero, hScale] at hc
      have h3 : H₁ ^ (2 : ℕ) * ∫ r in (0 : ℝ)..b y, r * (liftField L S.v (meridianPoint (H₁ * r) zy) 2 - c) =
          ∫ s in (0 : ℝ)..Ry, s * (liftField L S.v (meridianPoint s zy) 2 - c) := by
        calc H₁ ^ (2 : ℕ) * ∫ r in (0 : ℝ)..b y, r * (liftField L S.v (meridianPoint (H₁ * r) zy) 2 - c)
            = H₁ * ∫ r in (0 : ℝ)..b y, (H₁ * r) * (liftField L S.v (meridianPoint (H₁ * r) zy) 2 - c) := by
                rw [pow_two, mul_assoc, ← intervalIntegral.integral_const_mul]
                congr 1; congr 1; ext r; ring
          _ = ∫ s in (0 : ℝ)..Ry, s * (liftField L S.v (meridianPoint s zy) 2 - c) := hc
      rw [← h3, ← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hH₁.ne'), one_mul]
    rw [hIntRescale]
    congr 1
    have hfCont : ContinuousOn (fun s => s * liftField L S.v (meridianPoint s zy) 2) (Icc 0 Ry) := by
      refine continuous_id.continuousOn.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
          (S.stokes.velocityClosure.continuousOn.comp (continuous_meridian_radial zy).continuousOn ?_))
      intro s hs
      exact slice_meridianPoint_mem_liftedClosedTube S hs.1 hs.2
    have hSub : (∫ s in (0 : ℝ)..Ry, s * (liftField L S.v (meridianPoint s zy) 2 - c)) =
        (∫ s in (0 : ℝ)..Ry, s * liftField L S.v (meridianPoint s zy) 2) -
          ∫ s in (0 : ℝ)..Ry, s * c := by
      rw [show (fun s : ℝ => s * (liftField L S.v (meridianPoint s zy) 2 - c)) =
          fun s => s * liftField L S.v (meridianPoint s zy) 2 - s * c from funext fun s => mul_sub _ _ _]
      exact intervalIntegral.integral_sub
        (hfCont.intervalIntegrable_of_Icc hRy.le)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 Ry)
    rw [hSub, hSectionFluxEq zy]
    have hConstInt : (∫ s in (0 : ℝ)..Ry, s * c) = c / 2 * Ry ^ (2 : ℕ) := by
      rw [show (fun s : ℝ => s * c) = fun s => c * s from funext fun s => mul_comm s c,
        intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
      ring
    rw [hConstInt]
  have hFluxDeriv : HasDerivAt (radialFlux b u) (-(b x * wallKinematicVelocity b u x)) x := by
    rw [hRadialFluxEq]
    have hAff : HasDerivAt (fun y => z₁ + H₁ * y) H₁ x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul H₁).const_add z₁
    have hFluxZ := ((hQ z).comp x hAff).div_const (2 * Real.pi)
    have hH2 := (((((S.smooth.of_le (show (1 : ℕ∞ω) ≤ 4 by norm_num)).differentiable one_ne_zero z).hasDerivAt).comp x hAff).pow 2).const_mul (c / 2)
    have hd := (hFluxZ.sub hH2).const_mul (1 / H₁ ^ (2 : ℕ))
    refine hd.congr_deriv ?_
    have hDerivB : deriv b x = deriv (liftCircle L S.h) z := by
      have hbDiff := (((S.smooth.of_le (show (1 : ℕ∞ω) ≤ 4 by norm_num)).differentiable one_ne_zero z).hasDerivAt.comp x hAff).div_const H₁
      change HasDerivAt b (deriv (liftCircle L S.h) z * H₁ / H₁) x at hbDiff
      simpa only [mul_div_cancel_right₀ _ hH₁.ne'] using hbDiff.deriv
    have hPt : H₁ • meridianPoint (b x) x + EuclideanSpace.single (2 : Fin 3) z₁ =
        meridianPoint (liftCircle L S.h z) z := by
      ext i
      fin_cases i
      · change H₁ * b x + 0 = liftCircle L S.h z
        rw [add_zero, ← frame_height (Z := z₁) hH₁ x]
      · simp [meridianPoint, PiLp.add_apply, PiLp.smul_apply]
      · simp [meridianPoint, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm]
    have hKin : kinematicVelocity S.h S.v z =
        liftField L S.v (meridianPoint (liftCircle L S.h z) z) 0 -
          deriv (liftCircle L S.h) z * liftField L S.v (meridianPoint (liftCircle L S.h z) z) 2 := by
      change radialVelocity S.v (periodicProjection L (meridianPoint (liftCircle L S.h z) z)) - _ = _
      rw [radialVelocity_meridian S.v hHpos z]
      rfl
    have hWall : wallKinematicVelocity b u x =
        kinematicVelocity S.h S.v z + deriv (liftCircle L S.h) z * c := by
      unfold wallKinematicVelocity u windowVelocity
      dsimp only
      rw [hDerivB, hPt, hKin]
      simp [PiLp.sub_apply]
      ring
    rw [hWall, hRadius]
    dsimp only [Function.comp_apply]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hH₁.ne', Real.pi_ne_zero]
    ring
  have hRegB : DifferentiableAt ℝ b x :=
    (((S.smooth.of_le (show (1 : ℕ∞ω) ≤ 4 by norm_num)).differentiable one_ne_zero z).comp x
      ((differentiableAt_id.const_mul H₁).const_add z₁)).div_const H₁
  have hMain := normalizedSectionError_eq_frame hH₁ hHpos hRadius hForce hMeanDeriv rfl hFluxDeriv hRegB
  simpa only [Slice.tension] using hMain

/-! ## Part 3: Global frame envelope, `b y ≤ 1 + |y|`, and C.6 `HolderNormLe` bounds -/

/-- Under the global first-jet bound `0 ≤ Cσ * ε ≤ 1`, the normalized frame satisfies
`b y ≤ 1 + |y|` globally on `ℝ`. -/
theorem frame_le_one_add_abs {L : ℝ} [Fact (0 < L)] (S : Slice L)
    {omega Cσ ε z₁ H₁ : ℝ} (hω₀ : 0 ≤ omega) (hCε₀ : 0 ≤ Cσ * ε) (hH₁ : 0 < H₁)
    (hH₁Def : H₁ = liftCircle L S.h z₁)
    (hFirst : ∀ z : ℝ, |jet (liftCircle L S.h) 1 z| ≤ envelope (Cσ * ε) omega (liftCircle L S.h z))
    (hSmall : Cσ * ε ≤ 1) :
    let b := radiusFrame (liftCircle L S.h) z₁ H₁
    ∀ y : ℝ, b y ≤ 1 + |y| := by
  intro b y
  have hDeriv (z : ℝ) : |deriv b z| ≤ 1 := by
    have hz := hFirst (z₁ + H₁ * z)
    have hPosZ : 0 < liftCircle L S.h (z₁ + H₁ * z) := S.pos _
    have hEnv : envelope (Cσ * ε) omega (liftCircle L S.h (z₁ + H₁ * z)) ≤ 1 := by
      unfold envelope
      have hMin := Real.rpow_le_one (le_min zero_le_one hPosZ.le) (min_le_left _ _) hω₀
      exact (mul_le_of_le_one_right hCε₀ hMin).trans hSmall
    exact frameSlope_le_of_global_bound S.smooth hH₁ (hz.trans hEnv)
  have hbDiff : Differentiable ℝ b :=
    (((S.smooth.of_le (show (1 : ℕ∞ω) ≤ 4 by norm_num)).differentiable one_ne_zero).comp
      ((differentiable_const _).add ((differentiable_const _).mul differentiable_id))).div_const _
  have hMVT := (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hbDiff z).hasDerivAt.hasDerivWithinAt)
    (fun z _ => by simpa only [Real.norm_eq_abs] using hDeriv z) (mem_univ 0) (mem_univ y)
  have hb0 : b 0 = 1 := by
    change liftCircle L S.h (z₁ + H₁ * 0) / H₁ = 1
    rw [mul_zero, add_zero, ← hH₁Def, div_self hH₁.ne']
  rw [Real.norm_eq_abs, hb0, Real.norm_eq_abs, sub_zero] at hMVT
  have hLe : b y - 1 ≤ |y| := (le_abs_self (b y - 1)).trans (hMVT.trans_eq (one_mul _))
  linarith only [hLe]

/-- On `|x| ≤ M`, the graded jet hypothesis gives `(64 * (2 * C₅)^(4 + α)) * u^(4 + α)`
bounds on derivatives of orders `5..7` of `b`. -/
theorem frame_graded_high_bounds {L : ℝ} [Fact (0 < L)] (S : Slice L)
    (hInf : ContDiff ℝ ∞ (liftCircle L S.h))
    {α omega κ C₅ Cσ ε z₁ H₁ M u : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hω : omega ∈ Icc (0 : ℝ) 1) (hκ : 4 + α ≤ κ)
    (hC₅ : 1 ≤ C₅) (hCε₀ : 0 ≤ Cσ * ε) (hH₁ : 0 < H₁)
    (hSmall : C₅ * (Cσ * ε) ≤ 1)
    (hScale : envelope (Cσ * ε) omega H₁ ≤ u)
    (hGraded : ∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 7,
      |jet (liftCircle L S.h) j z| ≤
        (C₅ * envelope (Cσ * ε) omega (liftCircle L S.h z)) ^ min (j : ℝ) κ)
    (hBand : ∀ x, |x| ≤ M → radiusFrame (liftCircle L S.h) z₁ H₁ x ∈ Icc (1 / 2 : ℝ) 2) :
    ∀ x, |x| ≤ M → ∀ j ∈ Icc (5 : ℕ) 7,
      |iteratedDeriv j (radiusFrame (liftCircle L S.h) z₁ H₁) x| ≤
        (64 * (2 * C₅) ^ (4 + α)) * u ^ (4 + α) := by
  intro x hx j hj
  have hKap : 0 < 4 + α := by linarith only [hα.1]
  have hBandx := hBand x hx
  have hPosZ : 0 < liftCircle L S.h (z₁ + H₁ * x) := S.pos _
  have hGrade : |jet (liftCircle L S.h) j (z₁ + H₁ * x)| ^ (1 / (4 + α)) ≤
      C₅ * envelope (Cσ * ε) omega (liftCircle L S.h (z₁ + H₁ * x)) := by
    have hBasePos : 0 ≤ C₅ * envelope (Cσ * ε) omega (liftCircle L S.h (z₁ + H₁ * x)) := by
      unfold envelope
      have hMin := Real.rpow_nonneg (le_min zero_le_one hPosZ.le) omega
      exact mul_nonneg (zero_le_one.trans hC₅) (mul_nonneg hCε₀ hMin)
    have hBaseLe : C₅ * envelope (Cσ * ε) omega (liftCircle L S.h (z₁ + H₁ * x)) ≤ 1 := by
      unfold envelope
      have hMin := Real.rpow_le_one (le_min zero_le_one hPosZ.le) (min_le_left _ _) hω.1
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hCε₀ hMin) (zero_le_one.trans hC₅)).trans hSmall
    have hExp : 4 + α ≤ min (j : ℝ) κ := le_min (by
      have hj5 : (5 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      linarith only [hα.2, hj5]) hκ
    have hPow := Real.rpow_le_rpow_of_exponent_ge' hBasePos hBaseLe hKap.le hExp
    have hJet := (hGraded (z₁ + H₁ * x) j ⟨Nat.le_trans (by decide) hj.1, hj.2⟩).trans hPow
    calc |jet (liftCircle L S.h) j (z₁ + H₁ * x)| ^ (1 / (4 + α))
        ≤ ((C₅ * envelope (Cσ * ε) omega (liftCircle L S.h (z₁ + H₁ * x))) ^ (4 + α)) ^ (1 / (4 + α)) :=
          Real.rpow_le_rpow (abs_nonneg _) hJet (by positivity)
      _ = _ := by rw [one_div, Real.rpow_rpow_inv hBasePos hKap.ne']
  exact frameDerivative_high_on_band (hInf.of_le (by norm_num)) hCε₀ hω hH₁ (zero_le_one.trans hC₅)
    hα hj hPosZ.le hBandx hScale hGrade

/-- Under `(D1)`, `(D2)`, and high-order derivative bounds `≤ 1` on `|x| ≤ M`, the
normalized frame satisfies `HolderNormLe (Icc (-ρ_I - 4) (ρ_I + 4)) 5 α 2 b`. -/
theorem frame_holderNormLe {b : ℝ → ℝ} {α u M ρ_I : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hInf : ContDiff ℝ ∞ b) (hρ : 0 < ρ_I) (hInt : ρ_I + 4 ≤ M)
    (hBand : ∀ x, |x| ≤ M → b x ∈ Icc (1 / 2 : ℝ) 2)
    (hLow : ∀ x, |x| ≤ M → ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b x| ≤ u ^ j)
    (hHigh : ∀ x, |x| ≤ M → ∀ j ∈ Icc (5 : ℕ) 6, |iteratedDeriv j b x| ≤ 1) :
    HolderNormLe (Icc (-ρ_I - 4) (ρ_I + 4)) (4 + 1) α 2 b := by
  let I : Set ℝ := Icc (-ρ_I - 4) (ρ_I + 4)
  have hSub : ∀ x ∈ I, |x| ≤ M := fun x hx =>
    abs_le.mpr ⟨by linarith only [hx.1, hInt], by linarith only [hx.2, hInt]⟩
  have hLt : -ρ_I - 4 < ρ_I + 4 := by linarith only [hρ]
  have hUnique : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hLt
  have hWithin (j : ℕ) {x : ℝ} (hx : x ∈ I) :
      iteratedDerivWithin j b I x = iteratedDeriv j b x :=
    iteratedDerivWithin_eq_iteratedDeriv hUnique
      ((hInf.of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt) hx
  refine ⟨hInf.contDiffOn.of_le (by norm_num : ((4 + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω)), ?_, ?_⟩
  · intro j hj x hx
    rw [hWithin j hx]
    have hxM := hSub x hx
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [iteratedDeriv_zero]
      have hb := hBand x hxM
      exact abs_le.mpr ⟨by linarith only [hb.1], hb.2⟩
    · rcases le_or_gt j 4 with hj4 | hj5
      · exact (hLow x hxM j hj1 hj4).trans
          ((pow_le_one₀ hu.1 hu.2).trans (by norm_num))
      · have hj6 : j ∈ Icc (5 : ℕ) 6 := ⟨by omega, by omega⟩
        exact (hHigh x hxM j hj6).trans (by norm_num)
  · intro x hx y hy
    rw [hWithin 5 hx, hWithin 5 hy]
    rcases le_total |x - y| 1 with hNear | hFar
    · have hd (z : ℝ) (_ : z ∈ I) :
          HasDerivWithinAt (iteratedDeriv 5 b) (iteratedDeriv 6 b z) I z :=
        (hasDerivAt_jet ((hInf.of_le (by norm_num : ((6 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt)
          (j := 5) (by norm_num)).hasDerivWithinAt
      have hMVT := (convex_Icc (-ρ_I - 4) (ρ_I + 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hd (fun z hz => by simpa only [Real.norm_eq_abs] using hHigh z (hSub z hz) 6 ⟨by decide, le_rfl⟩) hy hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMVT
      have hPow := Real.self_le_rpow_of_le_one (abs_nonneg (x - y)) hNear hα.2.le
      calc |iteratedDeriv 5 b x - iteratedDeriv 5 b y| ≤ 1 * |x - y| := hMVT
        _ = |x - y| := one_mul _
        _ ≤ |x - y| ^ α := hPow
        _ ≤ 2 * |x - y| ^ α := by linarith only [Real.rpow_nonneg (abs_nonneg (x - y)) α]
    · have hPow := Real.one_le_rpow hFar hα.1.le
      have hx5 := hHigh x (hSub x hx) 5 ⟨le_rfl, by decide⟩
      have hy5 := hHigh y (hSub y hy) 5 ⟨le_rfl, by decide⟩
      calc |iteratedDeriv 5 b x - iteratedDeriv 5 b y|
          ≤ |iteratedDeriv 5 b x| + |iteratedDeriv 5 b y| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hx5 hy5
        _ = 2 := by norm_num
        _ ≤ 2 * |x - y| ^ α := by linarith only [hPow]

/-! ## Part 4: Translation equivariance of `graphOperator` and `closureShape` via Lemma C.3 -/

private theorem integral_fderiv_eq_zero {φ : Cartesian → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (e : Cartesian) :
    (∫ y : Cartesian, fderiv ℝ φ y e) = 0 := by
  have hRepr : e = ∑ i : Fin 3, e i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three, PiLp.smul_apply]
  have hDFull : Continuous (fun y : Cartesian => fderiv ℝ φ y) :=
    hφ.continuous_fderiv (by simp)
  have hTermInt (i : Fin 3) : Integrable (fun y : Cartesian => fderiv ℝ φ y (EuclideanSpace.single i 1)) := by
    have hc : Continuous (fun y : Cartesian => fderiv ℝ φ y (EuclideanSpace.single i 1)) :=
      hDFull.clm_apply continuous_const
    have hs : HasCompactSupport (fun y : Cartesian => fderiv ℝ φ y (EuclideanSpace.single i 1)) :=
      HasCompactSupport.of_support_subset_isCompact (hφc.isCompact) fun y hy => by
        by_contra hNot
        exact hy (by simp [fderiv_of_notMem_tsupport ℝ hNot])
    exact hc.integrable_of_hasCompactSupport hs
  have hLin : (fun y : Cartesian => fderiv ℝ φ y e) =
      fun y => ∑ i ∈ Finset.univ, (e i • fun z : Cartesian => fderiv ℝ φ z (EuclideanSpace.single i 1)) y := by
    funext y
    conv_lhs => rw [hRepr]
    simp only [map_sum, map_smul, Pi.smul_apply]
  rw [hLin, integral_finsetSum Finset.univ fun i _ => (hTermInt i).smul (e i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show (fun a : Cartesian => (e i • fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) a) =
      fun a => e i • fderiv ℝ φ a (EuclideanSpace.single i 1) from rfl, integral_smul]
  have hZero : (∫ y : Cartesian, fderiv ℝ φ y (EuclideanSpace.single i 1)) = 0 := by
    let S := (cartesianSplit i).symm
    have hMP : MeasurePreserving S ((volume : Measure Transverse).prod (volume : Measure ℝ))
        (volume : Measure Cartesian) :=
      (measurePreserving_cartesianSplit i).symm (cartesianSplit i).toHomeomorph.toMeasurableEquiv
    rw [← hMP.integral_comp S.toHomeomorph.measurableEmbedding _]
    have hIntProd : Integrable (fun p : Transverse × ℝ =>
        fderiv ℝ φ (S p) (EuclideanSpace.single i 1))
        ((volume : Measure Transverse).prod (volume : Measure ℝ)) :=
      (hMP.integrable_comp_emb S.toHomeomorph.measurableEmbedding).2 (hTermInt i)
    rw [integral_prod _ hIntProd]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    obtain ⟨R₀, hR₀⟩ := (hφc.isCompact).isBounded.subset_closedBall (0 : Cartesian)
    let R := max R₀ 0
    have hR0 : 0 ≤ R := le_max_right _ _
    have hR : tsupport φ ⊆ Metric.closedBall 0 R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    let f (t : ℝ) := φ (S (x, t))
    have hfDeriv (t : ℝ) : HasDerivAt f (fderiv ℝ φ (S (x, t)) (EuclideanSpace.single i 1)) t := by
      have hLine : HasDerivAt (fun t : ℝ => S (x, t)) (EuclideanSpace.single i 1) t := by
        have hEq : (fun t : ℝ => S (x, t)) = fun t => S (x, 0) + t • S (0, 1) := by
          funext s
          rw [← map_smul, ← map_add]
          simp
        have hUnit : S (0, 1) = EuclideanSpace.single i 1 := by
          ext j
          change (WithLp.toLp 2 (i.insertNth (1 : ℝ) (WithLp.ofLp (0 : Transverse))) : Cartesian) j = _
          simp only [WithLp.ofLp_zero, Pi.zero_def]
          rcases eq_or_ne j i with rfl | hji
          · simp
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
            simp [Fin.succAbove_ne]
        rw [hEq, hUnit]
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const _).const_add (S (x, 0))
      exact ((hφ.differentiable (by simp) (S (x, t))).hasFDerivAt).comp_hasDerivAt t hLine
    have hfZero {t : ℝ} (ht : R < |t|) : f t = 0 := by
      change φ (S (x, t)) = 0
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hBall := hR hm
      rw [Metric.mem_closedBall, dist_zero_right] at hBall
      have hCoord : |t| ≤ ‖S (x, t)‖ := by
        have hSi : (S (x, t)) i = t := by simp [S, cartesianSplit_symm_apply]
        simpa only [hSi, Real.norm_eq_abs] using PiLp.norm_apply_le (S (x, t)) i
      linarith only [hBall, hCoord, ht]
    have hOutZero {t : ℝ} (ht : t ∉ Ioc (-(R + 2)) (R + 2)) :
        fderiv ℝ φ (S (x, t)) (EuclideanSpace.single i 1) = 0 := by
      have hGt : R < |t| := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith only [h, hR0])]; linarith only [h, hR0]
        · rw [abs_of_pos (by linarith only [h, hR0])]; linarith only [h, hR0]
      have hZeroN : f =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hGt] with s hs
        exact hfZero hs
      have hDerivZero := (hZeroN.deriv_eq).trans (deriv_const t 0)
      exact (hfDeriv t).deriv.symm.trans hDerivZero
    have hc : Continuous (fun t : ℝ => fderiv ℝ φ (S (x, t)) (EuclideanSpace.single i 1)) :=
      (hDFull.comp (S.continuous.comp (continuous_const.prodMk continuous_id))).clm_apply continuous_const
    dsimp only
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-(R + 2)) (R + 2))
      fun t ht => hOutZero ht]
    rw [← intervalIntegral.integral_of_le (by linarith only [hR0])]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hfDeriv t)
      (hc.intervalIntegrable _ _)]
    rw [hfZero (by rw [abs_of_pos (by linarith only [hR0])]; linarith only [hR0]),
      hfZero (by rw [abs_of_nonpos (by linarith only [hR0])]; linarith only [hR0]), sub_self]
    rfl
  rw [hZero, smul_zero]

private theorem rotation_axialUnit (φ : ℝ) : rotateCartesian φ axialUnit = axialUnit := by
  ext i
  fin_cases i <;> simp [← rotation_real, rotation_apply, axialUnit]

private theorem sectionPoint_mem_closure_graphTube {g : ℝ → ℝ} (_hg : Continuous g)
    {y : Transverse} {z : ℝ} (hy : y ∈ Metric.closedBall (0 : Transverse) (g z))
    (hz : 0 < g z) :
    sectionPoint y z ∈ closure (graphTube g) := by
  have hy' : ‖y‖ ≤ g z := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  let x (n : ℕ) : Cartesian := sectionPoint ((1 - ((n : ℝ) + 2)⁻¹) • y) z
  have hxIn (n : ℕ) : x n ∈ graphTube g := by
    change ‖WithLp.toLp 2 ![(x n) 0, (x n) 1]‖ < g ((x n) 2)
    have hTr : (WithLp.toLp 2 ![(x n) 0, (x n) 1] : Transverse) = (1 - ((n : ℝ) + 2)⁻¹) • y := by
      ext i; fin_cases i <;> rfl
    have hAx : (x n) 2 = z := rfl
    rw [hTr, hAx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
      have : ((n : ℝ) + 2)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        linarith
      linarith)]
    have hLt1 : 1 - ((n : ℝ) + 2)⁻¹ < 1 := by
      have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      linarith
    calc (1 - ((n : ℝ) + 2)⁻¹) * ‖y‖ ≤ (1 - ((n : ℝ) + 2)⁻¹) * g z :=
        mul_le_mul_of_nonneg_left hy' (by
          have : ((n : ℝ) + 2)⁻¹ ≤ 1 := by
            rw [inv_le_one₀ (by positivity)]
            linarith
          linarith)
      _ < 1 * g z := mul_lt_mul_of_pos_right hLt1 hz
      _ = g z := one_mul _
  have hxLim : Tendsto x atTop (𝓝 (sectionPoint y z)) := by
    have hRate : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hC : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 2)⁻¹) • y) atTop (𝓝 y) := by
      simpa only [sub_zero, one_mul, one_smul] using
        (tendsto_const_nhds (x := (1 : ℝ)).sub hRate).smul_const y
    have hCont : Continuous (fun w : Transverse => sectionPoint w z) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
      · exact continuous_const
    exact (hCont.continuousAt.tendsto).comp hC
  exact mem_closure_of_tendsto hxLim (Eventually.of_forall hxIn)

/-- Translating a regular fixed-force capillary solution axially gives a normalized
capillary solution on the translated graph. -/
theorem isCapillarySolution_translate {T a : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hgPos : ∀ z, 0 < g z) {u : Cartesian → Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} {p : Cartesian → ℝ}
    (hFix : IsFixedForceSolution 1 T g u A p) (huCont : ContinuousOn u (closure (graphTube g))) :
    ∃ (c : ℝ),
      let ga := fun z => g (z + a)
      let ua := fun x : Cartesian => u (x + a • axialUnit) - c • axialUnit
      let Aa := fun x : Cartesian => A (x + a • axialUnit)
      let pa := fun x : Cartesian => p (x + a • axialUnit)
      IsCapillarySolution 1 T ga ua Aa pa ∧ ContinuousOn ua (closure (graphTube ga)) := by
  obtain ⟨m, hmCont, _, hmAe⟩ := hFix.centralMean
  refine ⟨m a, ?_⟩
  dsimp only
  let ga := fun z => g (z + a)
  let ua := fun x : Cartesian => u (x + a • axialUnit) - m a • axialUnit
  let Aa := fun x : Cartesian => A (x + a • axialUnit)
  let pa := fun x : Cartesian => p (x + a • axialUnit)
  let B := ContinuousLinearEquiv.refl ℝ Cartesian
  let bVec := a • axialUnit
  have hga : ContDiff ℝ 2 ga := hg.comp (contDiff_id.add contDiff_const)
  have hgaCont : Continuous ga := hga.continuous
  have hMP : MeasurePreserving (affineChart B bVec) volume volume :=
    measurePreserving_affineChart B bVec (MeasurePreserving.id volume)
  have hTransCoord : ∀ y : Cartesian,
      (y + bVec) 0 = y 0 ∧ (y + bVec) 1 = y 1 ∧ (y + bVec) 2 = y 2 + a := by
    intro y
    simp [bVec, axialUnit, PiLp.add_apply, PiLp.smul_apply]
  have hPreTube : affineChart B bVec ⁻¹' graphTube g = graphTube ga := by
    ext x
    change ‖WithLp.toLp 2 ![(x + bVec) 0, (x + bVec) 1]‖ < g ((x + bVec) 2) ↔
      ‖WithLp.toLp 2 ![x 0, x 1]‖ < ga (x 2)
    rw [(hTransCoord x).1, (hTransCoord x).2.1, (hTransCoord x).2.2]
  have hMeasTube : MeasurableSet (graphTube g) := (isOpen_graphTube hg.continuous).measurableSet
  have hWeak0 : WeakDerivative volume (graphTube ga) (fun x => u (x + bVec)) Aa := by
    have hAffEq : affinePullbackDerivative B bVec A = Aa := by ext p v; rfl
    have hW := weakDerivative_affinePullback B bVec hMP hMeasTube hFix.weakGradient
    rw [hPreTube, hAffEq] at hW
    exact hW
  have hWeak : WeakDerivative volume (graphTube ga) ua Aa := by
    intro e φ hφ hφc hφs
    obtain ⟨R, hR⟩ := (hφc.isCompact).isBounded.subset_closedBall (0 : Cartesian)
    have hSlabSub : graphTube ga ∩ tsupport φ ⊆ rampSlab ga (Icc (-R) R) := by
      intro x ⟨hxTube, hxSupp⟩
      have hBx := hR hxSupp
      rw [Metric.mem_closedBall, dist_zero_right] at hBx
      have hx2 : |x 2| ≤ R := (PiLp.norm_apply_le x 2).trans hBx
      exact ⟨abs_le.mp hx2, hxTube⟩
    let S_ga := rampSlab ga (Icc (-R) R)
    have hPreSlab : affineChart B bVec ⁻¹' rampSlab g (Icc (-R + a) (R + a)) = S_ga := by
      ext x
      simp only [mem_preimage, affineChart_apply, B, ContinuousLinearEquiv.refl_apply, rampSlab,
        S_ga, mem_ofPred_eq, mem_Icc, ga]
      rw [(hTransCoord x).1, (hTransCoord x).2.1, (hTransCoord x).2.2]
      constructor <;> rintro ⟨⟨h1, h2⟩, hRad⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hRad⟩
    have hMeasSlabG : MeasurableSet (rampSlab g (Icc (-R + a) (R + a))) :=
      measurableSet_rampSlab hg.continuous.measurable measurableSet_Icc
    have hu0MemLp : MemLp (fun x => u (x + bVec)) 2 (volume.restrict S_ga) := by
      rw [← hPreSlab]
      exact memLp_affinePullback B bVec hMP hMeasSlabG (hFix.locallyH1 (-R + a) (R + a)).1
    have hDFCont : Continuous (fun x => fderiv ℝ φ x e) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDFSupp : HasCompactSupport (fun x => fderiv ℝ φ x e) :=
      HasCompactSupport.of_support_subset_isCompact (hφc.isCompact) fun x hx => by
        by_contra hNot
        exact hx (by simp [fderiv_of_notMem_tsupport ℝ hNot])
    have hDFMemLp : MemLp (fun x => fderiv ℝ φ x e) 2 (volume.restrict S_ga) :=
      (hDFCont.memLp_of_hasCompactSupport hDFSupp).restrict S_ga
    have hProdIntOn : IntegrableOn (fun x => fderiv ℝ φ x e • u (x + bVec)) S_ga volume := by
      change Integrable (fun x => fderiv ℝ φ x e • u (x + bVec)) (volume.restrict S_ga)
      refine (hDFMemLp.norm.integrable_mul hu0MemLp.norm).mono'
        ((hDFCont.aestronglyMeasurable.restrict).smul hu0MemLp.1) (ae_of_all _ fun x => ?_)
      exact le_of_eq (norm_smul _ _)
    have hProdInt : Integrable (fun x => fderiv ℝ φ x e • u (x + bVec))
        (volume.restrict (graphTube ga)) := by
      change IntegrableOn (fun x => fderiv ℝ φ x e • u (x + bVec)) (graphTube ga) volume
      have hInter : IntegrableOn (fun x => fderiv ℝ φ x e • u (x + bVec))
          (graphTube ga ∩ S_ga) volume := hProdIntOn.mono_set inter_subset_right
      have hDiff : IntegrableOn (fun x => fderiv ℝ φ x e • u (x + bVec))
          (graphTube ga \ S_ga) volume := by
        refine (integrableOn_zero (μ := volume) (s := graphTube ga \ S_ga)).congr_fun ?_
          (MeasurableSet.diff (isOpen_graphTube hgaCont).measurableSet
            (measurableSet_rampSlab hgaCont.measurable measurableSet_Icc))
        intro x hx
        have hNotSupp : x ∉ tsupport φ := fun hs => hx.2 (hSlabSub ⟨hx.1, hs⟩)
        simp [fderiv_of_notMem_tsupport ℝ hNotSupp]
      rw [← inter_union_sdiff (graphTube ga) S_ga]
      exact hInter.union hDiff
    have hConstInt : Integrable (fun x => fderiv ℝ φ x e • (m a • axialUnit))
        (volume.restrict (graphTube ga)) :=
      (hDFCont.integrable_of_hasCompactSupport hDFSupp).restrict.smul_const _
    have hConstZero : (∫ x in graphTube ga, fderiv ℝ φ x e • (m a • axialUnit)) = 0 := by
      have hExt : (∫ x in graphTube ga, fderiv ℝ φ x e • (m a • axialUnit)) =
          ∫ x : Cartesian, fderiv ℝ φ x e • (m a • axialUnit) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        have hNotSupp : x ∉ tsupport φ := fun hs => hx (hφs hs)
        simp [fderiv_of_notMem_tsupport ℝ hNotSupp]
      rw [hExt, integral_smul_const, integral_fderiv_eq_zero hφ hφc e, zero_smul]
    calc (∫ x in graphTube ga, fderiv ℝ φ x e • ua x)
        = ∫ x in graphTube ga, (fderiv ℝ φ x e • u (x + bVec) -
            fderiv ℝ φ x e • (m a • axialUnit)) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [ua, bVec, smul_sub]
      _ = (∫ x in graphTube ga, fderiv ℝ φ x e • u (x + bVec)) -
            (∫ x in graphTube ga, fderiv ℝ φ x e • (m a • axialUnit)) :=
          integral_sub hProdInt hConstInt
      _ = -(∫ x in graphTube ga, φ x • Aa x e) := by
          rw [hConstZero, sub_zero]
          exact hWeak0 e φ hφ hφc hφs
  refine ⟨⟨?_, hWeak, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨N, hN⟩ := hFix.straight
    refine ⟨N + |a|, fun z hz => ?_⟩
    apply hN
    rcases le_total 0 z with hzp | hzn
    · rw [abs_of_nonneg hzp] at hz
      have : N ≤ z + a := by linarith [neg_le_abs a]
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos hzn] at hz
      have : z + a ≤ -N := by linarith [le_abs_self a]
      have : N ≤ -(z + a) := by linarith
      exact this.trans (neg_le_abs _)
  · intro a' b'
    have hPreSlab : affineChart B bVec ⁻¹' rampSlab g (Icc (a' + a) (b' + a)) =
        rampSlab ga (Icc a' b') := by
      ext x
      simp only [mem_preimage, affineChart_apply, B, ContinuousLinearEquiv.refl_apply, rampSlab,
        mem_ofPred_eq, mem_Icc, ga]
      rw [(hTransCoord x).1, (hTransCoord x).2.1, (hTransCoord x).2.2]
      constructor <;> rintro ⟨⟨h1, h2⟩, hRad⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hRad⟩
    have hMeas : MeasurableSet (rampSlab g (Icc (a' + a) (b' + a))) :=
      measurableSet_rampSlab hg.continuous.measurable measurableSet_Icc
    have hU0 : MemLp (fun x => u (x + bVec)) 2 (volume.restrict (rampSlab ga (Icc a' b'))) := by
      rw [← hPreSlab]
      exact memLp_affinePullback B bVec hMP hMeas (hFix.locallyH1 (a' + a) (b' + a)).1
    have hA0 : MemLp Aa 2 (volume.restrict (rampSlab ga (Icc a' b'))) := by
      rw [← hPreSlab]
      exact memLp_affinePullback B bVec hMP hMeas (hFix.locallyH1 (a' + a) (b' + a)).2
    have hFin : volume (rampSlab ga (Icc a' b')) < ⊤ := by
      by_cases hab : a' ≤ b'
      · obtain ⟨Rmax, hRmax⟩ := (isCompact_Icc (a := a' + a) (b := b' + a)).bddAbove_image
          hg.continuous.continuousOn
        let R := max Rmax 0 + max |a'| |b'|
        have hSub : rampSlab ga (Icc a' b') ⊆ Metric.closedBall (0 : Cartesian) R := by
          intro x ⟨⟨hx1, hx2⟩, hxRad⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          have hGx : ga (x 2) ≤ max Rmax 0 :=
            (hRmax (mem_image_of_mem _ ⟨by linarith, by linarith⟩)).trans (le_max_left _ _)
          have hTr : ‖WithLp.toLp 2 ![x 0, x 1]‖ ≤ max Rmax 0 := hxRad.le.trans hGx
          have hTrSq : x 0 ^ 2 + x 1 ^ 2 ≤ (max Rmax 0) ^ 2 := by
            have h1 := (sq_le_sq₀ (norm_nonneg _) (le_max_right _ _)).2 hTr
            simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, WithLp.ofLp_toLp,
              Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs] using h1
          have hx2 : |x 2| ≤ max |a'| |b'| := abs_le.mpr
            ⟨by linarith [neg_le_abs a', le_max_left |a'| |b'|],
              by linarith [le_abs_self b', le_max_right |a'| |b'|]⟩
          have h2Sq : x 2 ^ 2 ≤ (max |a'| |b'|) ^ 2 := by
            have h1 := (sq_le_sq₀ (abs_nonneg (x 2)) (by positivity)).2 hx2
            simpa only [sq_abs] using h1
          have hSq : ‖x‖ ^ 2 ≤ R ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
            have hProd : 0 ≤ 2 * max Rmax 0 * max |a'| |b'| := by positivity
            dsimp only [R]
            nlinarith only [hTrSq, h2Sq, hProd]
          exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).1 hSq
        exact (measure_mono hSub).trans_lt (isCompact_closedBall (0 : Cartesian) R).measure_lt_top
      · have hEmpty : rampSlab ga (Icc a' b') = ∅ := by
          ext x; simp only [rampSlab, mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false, not_and]
          intro h1; exact fun _ => hab (h1.1.trans h1.2)
        rw [hEmpty, measure_empty]
        exact ENNReal.zero_lt_top
    have : Fact (volume (rampSlab ga (Icc a' b')) < ⊤) := ⟨hFin⟩
    have hConstMem : MemLp (fun _ : Cartesian => m a • axialUnit) 2
        (volume.restrict (rampSlab ga (Icc a' b'))) :=
      memLp_const _
    exact ⟨hU0.sub hConstMem, hA0⟩
  · rw [← hPreTube]
    exact memLp_affinePullback B bVec hMP hMeasTube hFix.strainL2
  · rw [← hPreTube]
    exact memLp_affinePullback B bVec hMP hMeasTube hFix.pressureL2
  · rw [← hPreTube]
    exact (hMP.restrict_preimage hMeasTube).quasiMeasurePreserving.ae hFix.divergenceFree
  · intro φ
    have hAe := (hMP.restrict_preimage hMeasTube).quasiMeasurePreserving.ae (hFix.axisymmetric φ)
    rw [hPreTube] at hAe
    filter_upwards [hAe] with x hx
    have hRotPt : rotateCartesian φ x + bVec = rotateCartesian φ (x + bVec) := by
      rw [← rotation_real φ (x + bVec), (rotation (φ : Real.Angle)).map_add,
        rotation_real, show bVec = a • axialUnit from rfl,
        (rotation (φ : Real.Angle)).map_smul, rotation_real, rotation_axialUnit]
    have hRotC : rotateCartesian φ (m a • axialUnit) = m a • axialUnit := by
      rw [← rotation_real φ (m a • axialUnit),
        (rotation (φ : Real.Angle)).map_smul, rotation_real, rotation_axialUnit]
    have hEq : u (rotateCartesian φ x + bVec) = rotateCartesian φ (u (x + bVec)) := by
      rw [hRotPt]
      exact hx
    change u (rotateCartesian φ x + bVec) - m a • axialUnit =
      rotateCartesian φ (u (x + bVec) - m a • axialUnit)
    rw [hEq, ← rotation_real φ (u (x + bVec) - m a • axialUnit),
      (rotation (φ : Real.Angle)).map_sub, rotation_real, rotation_real, hRotC]
  · have hAe := (hMP.restrict_preimage hMeasTube).quasiMeasurePreserving.ae hFix.swirlFree
    rw [hPreTube] at hAe
    filter_upwards [hAe] with x hx
    have hc0 : (m a • axialUnit) 0 = 0 := by simp [axialUnit, PiLp.smul_apply]
    have hc1 : (m a • axialUnit) 1 = 0 := by simp [axialUnit, PiLp.smul_apply]
    change -x 1 * (u (x + bVec) 0 - (m a • axialUnit) 0) +
      x 0 * (u (x + bVec) 1 - (m a • axialUnit) 1) = 0
    rw [hc0, hc1, sub_zero, sub_zero, ← (hTransCoord x).1, ← (hTransCoord x).2.1]
    exact hx
  · intro φ ⟨hφ1, N, hN⟩
    let ψ : Cartesian → Cartesian := fun y => φ (y - bVec)
    have hψTest : IsTubeTest ψ := by
      refine ⟨hφ1.comp (contDiff_id.sub contDiff_const), N + |a|, fun y hy => ?_⟩
      apply hN
      have hy2 : (y - bVec) 2 = y 2 - a := by
        simp [bVec, axialUnit, PiLp.sub_apply, PiLp.smul_apply]
      rw [hy2]
      rcases le_total 0 (y 2) with hzp | hzn
      · rw [abs_of_nonneg hzp] at hy
        have : N ≤ y 2 - a := by linarith [le_abs_self a]
        exact this.trans (le_abs_self _)
      · rw [abs_of_nonpos hzn] at hy
        have : y 2 - a ≤ -N := by linarith [neg_le_abs a]
        have : N ≤ -(y 2 - a) := by linarith
        exact this.trans (neg_le_abs _)
    have hDerPhi (x : Cartesian) : fderiv ℝ ψ (x + bVec) = fderiv ℝ φ x := by
      have hψDiff : DifferentiableAt ℝ ψ (x + bVec) :=
        hψTest.1.differentiable one_ne_zero (x + bVec)
      have hComp := (hψDiff.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const bVec)).fderiv
      have hFun : (ψ ∘ fun z : Cartesian => id z + bVec) = φ := by
        funext z; simp [ψ]
      rw [hFun] at hComp
      simpa only [ContinuousLinearMap.comp_id] using hComp.symm
    have hVol : (∫ x in graphTube ga, frobeniusPairing (DropFormation.stress 1 (pa x) (Aa x)) (fderiv ℝ φ x)) =
        ∫ y in graphTube g, frobeniusPairing (DropFormation.stress 1 (p y) (A y)) (fderiv ℝ ψ y) := by
      have hMPSub := hMP.restrict_preimage hMeasTube
      rw [show graphTube ga = affineChart B bVec ⁻¹' graphTube g from hPreTube.symm]
      have hIntegrand : (fun x : Cartesian =>
          frobeniusPairing (DropFormation.stress 1 (pa x) (Aa x)) (fderiv ℝ φ x)) =
          (fun y : Cartesian =>
            frobeniusPairing (DropFormation.stress 1 (p y) (A y)) (fderiv ℝ ψ y)) ∘ affineChart B bVec := by
        funext x
        simp only [Function.comp_apply, affineChart_apply, B, ContinuousLinearEquiv.refl_apply,
          hDerPhi x]
        rfl
      rw [hIntegrand]
      exact hMPSub.integral_comp (affineChart B bVec).measurableEmbedding
        (fun y => frobeniusPairing (DropFormation.stress 1 (p y) (A y)) (fderiv ℝ ψ y))
    have hWall : capillaryWallPairing ga φ = capillaryWallPairing g ψ := by
      have hD1 (z : ℝ) : deriv ga z = deriv g (z + a) := by
        have hAff : HasDerivAt (fun t => t + a) 1 z := (hasDerivAt_id z).add_const a
        have hgD : HasDerivAt g (deriv g (z + a)) (z + a) :=
          (hg.differentiable (by norm_num) (z + a)).hasDerivAt
        change deriv (g ∘ fun t => t + a) z = deriv g (z + a)
        simpa only [mul_one] using (hgD.comp z hAff).deriv
      have hD2 (z : ℝ) : deriv (deriv ga) z = deriv (deriv g) (z + a) := by
        rw [show deriv ga = fun t => deriv g (t + a) from funext hD1]
        have hgD1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv (n := 1)).mp hg |>.2.2
        have hAff : HasDerivAt (fun t => t + a) 1 z := (hasDerivAt_id z).add_const a
        have hd2 := ((hgD1.differentiable (by simp) (z + a)).hasDerivAt).comp z hAff
        change deriv (deriv g ∘ fun t => t + a) z = deriv (deriv g) (z + a)
        simpa only [mul_one] using hd2.deriv
      have hNF (z : ℝ) : normalFactor ga z = normalFactor g (z + a) := by
        simp only [normalFactor, hD1]
      have hKC (z : ℝ) : graphCurvature ga z = graphCurvature g (z + a) := by
        simp only [graphCurvature, ga, hNF, hD2]
      have hWN (θ z : ℝ) : wallNormal ga θ z = wallNormal g θ (z + a) := by
        ext i; fin_cases i <;> simp [AppC.Prop01GraphBoundary.wallNormal, hNF, hD1]
      have hWP (θ z : ℝ) : wallParam ga θ z = wallParam g θ (z + a) - bVec := by
        ext i
        fin_cases i <;> simp [wallParam, ga, bVec, axialUnit, PiLp.sub_apply, PiLp.smul_apply]
      unfold capillaryWallPairing
      have hIntEq : (fun z : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          graphCurvature ga z * ⟪wallNormal ga θ z, φ (wallParam ga θ z)⟫_ℝ * (ga z * normalFactor ga z)) =
          fun z : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
            graphCurvature g (z + a) * ⟪wallNormal g θ (z + a), ψ (wallParam g θ (z + a))⟫_ℝ *
              (g (z + a) * normalFactor g (z + a)) := by
        funext z
        apply intervalIntegral.integral_congr
        intro θ _
        dsimp only
        rw [hKC z, hWN θ z, hWP θ z, hNF z]
      rw [hIntEq]
      exact MeasureTheory.integral_add_right_eq_self
        (fun w => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          graphCurvature g w * ⟪wallNormal g θ w, ψ (wallParam g θ w)⟫_ℝ *
            (g w * normalFactor g w)) a
    rw [hVol, hWall]
    exact hFix.weakTraction ψ hψTest
  · refine ⟨fun z => m (z + a) - m a,
      (hmCont.comp (continuous_id.add continuous_const)).sub continuous_const,
      by simp, ?_⟩
    have hmAeShift := (measurePreserving_add_right (volume : Measure ℝ) a).quasiMeasurePreserving.ae hmAe
    filter_upwards [hmAeShift] with z hz
    have hSecEq : sectionMean ga ua z = sectionMean g u (z + a) - m a := by
      have hPt (y : Transverse) : sectionPoint y z + bVec = sectionPoint y (z + a) := by
        ext i; fin_cases i <;> simp [sectionPoint, bVec, axialUnit, PiLp.add_apply, PiLp.smul_apply]
      have hInt1 : IntegrableOn (fun y : Transverse => u (sectionPoint y (z + a)) 2)
          (Metric.ball (0 : Transverse) (g (z + a))) volume := by
        have hContPt : Continuous (fun y : Transverse => sectionPoint y (z + a)) := by
          apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          apply continuous_pi
          intro i; fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
          · exact continuous_const
        have hContOn : ContinuousOn (fun y : Transverse => u (sectionPoint y (z + a)) 2)
            (Metric.closedBall (0 : Transverse) (g (z + a))) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
            (huCont.comp hContPt.continuousOn fun y hy =>
              sectionPoint_mem_closure_graphTube hg.continuous hy (hgPos (z + a)))
        exact (hContOn.integrableOn_compact
          (isCompact_closedBall (0 : Transverse) (g (z + a)))).mono_set
          Metric.ball_subset_closedBall
      have hInt2 : IntegrableOn (fun _ : Transverse => m a)
          (Metric.ball (0 : Transverse) (g (z + a))) volume :=
        integrableOn_const (hs := (measure_ball_lt_top (x := (0 : Transverse)) (r := g (z + a))).ne)
      have hCInt : (∫ _ in Metric.ball (0 : Transverse) (g (z + a)), m a) =
          (Real.pi * g (z + a) ^ 2) * m a := by
        have hRad := integral_radialEuclideanDisc (fun _ : ℝ => m a) (hgPos (z + a)).le
        rw [hRad, show (fun r : ℝ => r * m a) = fun r => m a * r from funext fun r => mul_comm r _,
          intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
        ring
      unfold sectionMean
      change (∫ y in Metric.ball (0 : Transverse) (g (z + a)),
          (u (sectionPoint y z + bVec) - m a • axialUnit) 2) / (Real.pi * g (z + a) ^ 2) = _
      have hFunEq : (fun y : Transverse => (u (sectionPoint y z + bVec) - m a • axialUnit) 2) =
          fun y => u (sectionPoint y (z + a)) 2 - m a := by
        funext y
        rw [hPt y]
        simp [axialUnit, PiLp.sub_apply, PiLp.smul_apply]
      rw [hFunEq, integral_sub hInt1 hInt2, hCInt, sub_div,
        mul_div_cancel_left₀ _ (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (hgPos (z + a)).ne'))]
    rw [hSecEq, hz]
  · have hMaps : MapsTo (fun x : Cartesian => x + bVec)
        (closure (graphTube ga)) (closure (graphTube g)) := by
      change MapsTo (affineChart B bVec) (closure (graphTube ga)) (closure (graphTube g))
      rw [← hPreTube]
      exact (affineChart B bVec).continuous.closure_preimage_subset (graphTube g)
    exact (huCont.comp (continuous_id.add continuous_const).continuousOn hMaps).sub continuousOn_const

private theorem fixedForceVelocity_spec {R T : ℝ} {g : ℝ → ℝ}
    (h : ∃ u p, IsRegularFixedForceSolution R T g u p) :
    ∃ p, IsRegularFixedForceSolution R T g (fixedForceVelocity R T g) p := by
  rw [fixedForceVelocity, dite_eq_left h]
  exact h.choose_spec

/-- Under Lemma C.3 uniqueness and §C.1 existence, translating the supported profile
`v₁` to `v₂(z) = v₁(z + a)` translates the graph operator `(V v₂)(x) = (V v₁)(x + a)`
and hence translates `closureShape`. -/
theorem closureShape_translation_equivariant
    {α M θ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (_hM1 : 1 ≤ M + 1)
    (V : WindowPerturbation α M → LineHolderProfile 1 α)
    (hUnique : ∀ (h : ℝ → ℝ), ContDiff ℝ 2 h →
      (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z, |deriv h z| ≤ 1 / 40) →
      (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) →
      (∀ z, z ∉ Icc (-(M + 1)) (M + 1) → h z = 1) →
      ∃ (u : Cartesian → Cartesian) (A : Cartesian → Cartesian →L[ℝ] Cartesian) (p : Cartesian → ℝ),
        IsFixedForceSolution 1 θ h u A p ∧
        ∀ (u' : Cartesian → Cartesian) (A' : Cartesian → Cartesian →L[ℝ] Cartesian) (p' : Cartesian → ℝ),
          IsCapillarySolution 1 θ h u' A' p' →
          u' =ᵐ[volume.restrict (graphTube h)] u ∧
          A' =ᵐ[volume.restrict (graphTube h)] A ∧
          p' =ᵐ[volume.restrict (graphTube h)] p)
    {v₁ v₂ : WindowPerturbation α M} {a : ℝ}
    (hv₁ : ‖v₁‖ ≤ 1 / 96) (hv₂ : ‖v₂‖ ≤ 1 / 96)
    (hV₁ : (∃ u p, IsRegularFixedForceSolution 1 θ (fun z => 1 + v₁.onReal z) u p) ∧
      (V v₁).onReal = graphOperator 1 θ (fun z => 1 + v₁.onReal z))
    (hV₂ : (∃ u p, IsRegularFixedForceSolution 1 θ (fun z => 1 + v₂.onReal z) u p) ∧
      (V v₂).onReal = graphOperator 1 θ (fun z => 1 + v₂.onReal z))
    (hShift : ∀ z : ℝ, v₂.onReal z = v₁.onReal (z + a)) (x : ℝ) :
    (V v₂).onReal x = (V v₁).onReal (x + a) ∧
      (closureShape hα₀ hα₁ θ V v₂).onReal x = (closureShape hα₀ hα₁ θ V v₁).onReal (x + a) := by
  have hv₁Lt : ‖v₁‖ < 1 / 48 := hv₁.trans_lt (by norm_num)
  have hv₂Lt : ‖v₂‖ < 1 / 48 := hv₂.trans_lt (by norm_num)
  obtain ⟨hReg₁, hOp₁⟩ := hV₁
  obtain ⟨hReg₂, hOp₂⟩ := hV₂
  let g₁ : ℝ → ℝ := fun z => 1 + v₁.onReal z
  let g₂ : ℝ → ℝ := fun z => 1 + v₂.onReal z
  have hgShift (z : ℝ) : g₂ z = g₁ (z + a) := by
    simp only [g₁, g₂, hShift]
  have hg₁Cont : ContDiff ℝ 2 g₁ := contDiff_const.add v₁.val.contDiff
  have hg₂Cont : ContDiff ℝ 2 g₂ := contDiff_const.add v₂.val.contDiff
  have hBand₂ (z : ℝ) : (9 / 10 : ℝ) ≤ g₂ z ∧ g₂ z ≤ 11 / 10 := by
    have hv := v₂.val.abs_apply_le z
    change |v₂.onReal z| ≤ ‖v₂‖ at hv
    have hv' := abs_le.mp (hv.trans hv₂)
    exact ⟨by dsimp [g₂]; linarith, by dsimp [g₂]; linarith⟩
  have hBand₁Pos (z : ℝ) : 0 < g₁ z := by
    have hv := v₁.val.abs_apply_le z
    change |v₁.onReal z| ≤ ‖v₁‖ at hv
    have hv' := abs_le.mp (hv.trans hv₁)
    dsimp [g₁]; linarith
  have hg₂D1 (z : ℝ) : deriv g₂ z = deriv v₂.onReal z := by
    have hvD := ((v₂.val.contDiff.differentiable (by decide) z).hasDerivAt).const_add (1 : ℝ)
    exact hvD.deriv
  have hg₂D2 (z : ℝ) : deriv (deriv g₂) z = iteratedDeriv 2 v₂.onReal z := by
    rw [show deriv g₂ = deriv v₂.onReal from funext hg₂D1,
      ← iteratedDeriv_one (f := v₂.onReal), ← iteratedDeriv_succ (n := 1) (f := v₂.onReal)]
  have hDeriv₂ (z : ℝ) : |deriv g₂ z| ≤ 1 / 40 := by
    rw [hg₂D1, ← iteratedDeriv_one]
    have hd := v₂.val.abs_iteratedDeriv_le (j := 1) (by decide) z
    change |iteratedDeriv 1 v₂.onReal z| ≤ ‖v₂‖ at hd
    linarith [hd.trans hv₂]
  have hCurv₂ (z : ℝ) : |g₂ z * deriv (deriv g₂) z| ≤ 1 / 40 := by
    rw [hg₂D2, abs_mul]
    have hb := hBand₂ z
    have hAbsG : |g₂ z| ≤ 11 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hd := v₂.val.abs_iteratedDeriv_le (j := 2) le_rfl z
    change |iteratedDeriv 2 v₂.onReal z| ≤ ‖v₂‖ at hd
    have hd' : |iteratedDeriv 2 v₂.onReal z| ≤ 1 / 96 := hd.trans hv₂
    calc |g₂ z| * |iteratedDeriv 2 v₂.onReal z| ≤ (11 / 10) * (1 / 96) :=
        mul_le_mul hAbsG hd' (abs_nonneg _) (by positivity)
      _ ≤ 1 / 40 := by norm_num
  have hSupp₂ (z : ℝ) (hz : z ∉ Icc (-(M + 1)) (M + 1)) : g₂ z = 1 := by
    simp only [g₂, v₂.zero_of_not_mem hz, add_zero]
  obtain ⟨uStar, AStar, pStar, _, hUniq⟩ := hUnique g₂ hg₂Cont hBand₂ hDeriv₂ hCurv₂ hSupp₂
  let u₁ := fixedForceVelocity 1 θ g₁
  let u₂ := fixedForceVelocity 1 θ g₂
  obtain ⟨p₁, A₁, hFix₁, hu₁Cont⟩ := fixedForceVelocity_spec hReg₁
  obtain ⟨p₂, A₂, hFix₂, hu₂Cont⟩ := fixedForceVelocity_spec hReg₂
  obtain ⟨cShift, hCapShift, huShiftCont⟩ :=
    isCapillarySolution_translate (a := a) hg₁Cont hBand₁Pos hFix₁ hu₁Cont
  have hAe₂ := (hUniq u₂ A₂ p₂ hFix₂.toIsCapillarySolution).1
  have hAeShift := (hUniq _ _ _ (show IsCapillarySolution 1 θ g₂ _ _ _ from by
    simpa only [← hgShift] using hCapShift)).1
  have hAeEq : u₂ =ᵐ[volume.restrict (graphTube g₂)]
      (fun p => u₁ (p + a • axialUnit) - cShift • axialUnit) := hAe₂.trans hAeShift.symm
  have hRedEq : reducedGraphVelocity g₂ u₂ x =
      reducedGraphVelocity g₂ (fun p => u₁ (p + a • axialUnit) - cShift • axialUnit) x := by
    refine reducedGraphVelocity_congrAE hg₂Cont.continuous (by linarith [hBand₂ x]) hu₂Cont ?_ hAeEq
    simpa only [show g₂ = fun z => g₁ (z + a) from funext hgShift] using huShiftCont
  have hIntU₁ : IntervalIntegrable (fun r => r * u₁ (meridianPoint r (x + a)) 2) volume 0 (g₁ (x + a)) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (hBand₁Pos (x + a)).le]
    refine continuous_id.continuousOn.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
        (hu₁Cont.comp (continuous_meridian_radial (x + a)).continuousOn ?_))
    intro r hr
    change sectionPoint (WithLp.toLp 2 ![r, 0]) (x + a) ∈ closure (graphTube g₁)
    refine sectionPoint_mem_closure_graphTube hg₁Cont.continuous ?_ (hBand₁Pos (x + a))
    rw [Metric.mem_closedBall, dist_zero_right]
    have hNorm : (WithLp.toLp 2 ![r, 0] : Transverse) = r • EuclideanSpace.single 0 1 := by
      ext i; fin_cases i <;> simp [PiLp.smul_apply]
    simpa only [hNorm, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
      abs_of_nonneg hr.1] using hr.2
  have hRedShift : reducedGraphVelocity g₂ (fun p => u₁ (p + a • axialUnit) - cShift • axialUnit) x =
      reducedGraphVelocity g₁ u₁ (x + a) := by
    have hEqFun : (fun p => u₁ (p + a • axialUnit) - cShift • axialUnit) =
        shiftedVelocity a (-cShift) u₁ := by
      funext p
      simp only [shiftedVelocity, sub_eq_add_neg, neg_smul]
    rw [show g₂ = fun z => g₁ (z + a) from funext hgShift, hEqFun]
    exact reducedGraphVelocity_shifted (hBand₁Pos (x + a)).ne' hIntU₁
  have hVeq : (V v₂).onReal x = (V v₁).onReal (x + a) := by
    rw [hOp₂, hOp₁]
    exact hRedEq.trans hRedShift
  refine ⟨hVeq, ?_⟩
  rw [closureShape_onReal hα₀ hα₁ θ V hv₂Lt, closureShape_onReal hα₀ hα₁ θ V hv₁Lt]
  change θ / g₂ x - 1 + 6 * (V v₂).onReal x = θ / g₁ (x + a) - 1 + 6 * (V v₁).onReal (x + a)
  rw [hgShift x, hVeq]

end

end DropFormation.Manuscript.AppD.Lemma02SliceTranslate
