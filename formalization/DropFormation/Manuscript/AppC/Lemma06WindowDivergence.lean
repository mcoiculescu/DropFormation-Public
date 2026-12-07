import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.AppA.Lemma01Dilation
import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import DropFormation.Manuscript.AppA.Lemma03WeakClosure
import DropFormation.Manuscript.AppC.Lemma02DecayFromSlabs
import DropFormation.Manuscript.AppC.Lemma02RampCancellation
import DropFormation.Manuscript.AppC.Lemma02Stress
import DropFormation.Manuscript.AppC.Lemma03WallPolar
import DropFormation.Manuscript.AppC.Lemma06MatchedStress
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.AppC.WindowSetting
import DropFormation.Manuscript.AppF.Lemma03Statement
import DropFormation.Manuscript.S02.Prop01Balance
import DropFormation.Manuscript.S02.Prop01StressDivergence
import DropFormation.Manuscript.S08.ParameterDilation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rescaled classical Stokes regularity, divergence identity, and axial force in a window

Pulls back a periodic classical Stokes slice `(S.h, S.v, S.p)` under the spatial
window dilation `x ↦ Z + ρ x` to `(b, ũ, Ã, p̃)` and proves:
1. Smoothness up to the closure of `graphTube b`, `fderiv ℝ ũ = Ã`, `divergenceOf Ã = 0`,
   axisymmetry, swirl-freeness, and the weak derivative identity on `graphTube b`.
2. Stress divergence freedom `divergenceOf (fderiv ℝ (stress 1 p̃ Ã e_j)) = 0` inside
   `graphTube b` and exact capillary wall traction `-κ n` at `wallParam b θ z`.
3. Cylindrical divergence integration by parts on `rampSlab b (Icc a c)` giving the
   weak Stokes capillary traction identity against `ContDiff ℝ 1` tests compactly
   supported axially inside `(-M / 2, M / 2)`.
4. Exact constancy `totalAxialForce b p̃ Ã z = Real.pi * (S.tension / ρ)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

namespace DropFormation.Manuscript.AppC.Lemma06WindowDivergence

open AppA.Lemma01Dilation AppA.Lemma03LocalMollify AppA.Lemma03WeakClosure
open AppF.Lemma03Statement AppF.Lemma03WindowEnergyForm
open Lemma02DecayFromSlabs (stressColumn)
open Lemma02RampCancellation Lemma02Stress Lemma03WallPolar Lemma06MatchedStress
open Prop01GraphBoundary Prop01GraphChange
open S02.Prop01Balance (sectionPoint axialStressColumn axialForce axialForce_eq axialSectionIntegral)
open S02.Prop01StressDivergence WindowSetting
open S08.ParameterDilation (strain_smul)

noncomputable section

/-- The pressure in normalized window coordinates `p̃(x) = ρ * p(Z + ρ x)`. -/
def windowPressure {L : ℝ} [Fact (0 < L)] (S : Slice L) (Z ρ : ℝ) (x : Cartesian) : ℝ :=
  ρ * liftField L S.p (ρ • x + EuclideanSpace.single 2 Z)

/-- The velocity gradient in normalized window coordinates
`Ã(x) = ρ • ∇v(Z + ρ x)` (evaluated using `fderivWithin` on `liftedClosedTube S.h`). -/
def windowGradient {L : ℝ} [Fact (0 < L)] (S : Slice L) (Z ρ : ℝ) (x : Cartesian) :
    Cartesian →L[ℝ] Cartesian :=
  ρ • fderivWithin ℝ (liftField L S.v) (liftedClosedTube S.h)
    (ρ • x + EuclideanSpace.single 2 Z)

private theorem continuous_slice_height {L : ℝ} [Fact (0 < L)] (S : Slice L) : Continuous S.h :=
  continuous_coinduced_dom.mpr S.smooth.continuous

private theorem isOpen_liftedTube_slice {L : ℝ} [Fact (0 < L)] (S : Slice L) :
    IsOpen (liftedTube S.h) :=
  isOpen_liftedTube (continuous_slice_height S)

theorem dilation_image_rampSlab {L : ℝ} [Fact (0 < L)] (S : Slice L)
    {Z ρ : ℝ} (hρ : 0 < ρ) {x : Cartesian} :
    let b := radiusFrame (liftCircle L S.h) Z ρ
    (‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < b (x 2) ↔
      dilation (EuclideanSpace.single 2 Z) ρ hρ.ne' x ∈ liftedTube S.h) ∧
    (‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ b (x 2) ↔
      dilation (EuclideanSpace.single 2 Z) ρ hρ.ne' x ∈ liftedClosedTube S.h) := by
  intro b
  let F := dilation (EuclideanSpace.single 2 Z) ρ hρ.ne'
  have hTrans : (periodicProjection L (F x)).1 =
      ρ • (WithLp.toLp 2 ![x 0, x 1] : Transverse) := by
    ext i
    fin_cases i <;> simp [F, dilation_apply, periodicProjection, PiLp.add_apply, PiLp.smul_apply]
  have hAx : F x 2 = Z + ρ * x 2 := by
    simp [F, dilation_apply, PiLp.add_apply, PiLp.smul_apply, add_comm]
  have hB : b (x 2) = liftCircle L S.h (F x 2) / ρ := by
    change liftCircle L S.h (Z + ρ * x 2) / ρ = _
    rw [hAx]
  have hNorm : ‖(periodicProjection L (F x)).1‖ =
      ρ * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    rw [hTrans, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
  have hLt : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < b (x 2) ↔
      F x ∈ liftedTube S.h := by
    rw [hB, lt_div_iff₀ hρ, mul_comm _ ρ, ← hNorm]
    rfl
  refine ⟨hLt, ?_⟩
  have hCl : liftedClosedTube S.h =
      {y : Cartesian | ‖(periodicProjection L y).1‖ ≤ liftCircle L S.h (y 2)} := by
    ext y
    change periodicProjection L y ∈ closure (tube S.h) ↔
      ‖(periodicProjection L y).1‖ ≤ liftCircle L S.h (y 2)
    rw [closure_eq_self_union_frontier, ← surface,
      surface_eq_radiusGraph (continuous_slice_height S) S.pos]
    exact Iff.symm le_iff_lt_or_eq
  rw [hCl]
  change _ ↔ ‖(periodicProjection L (F x)).1‖ ≤ liftCircle L S.h (F x 2)
  rw [hNorm, hB, le_div_iff₀ hρ, mul_comm _ ρ]

theorem closure_graphTube_eq {g : ℝ → ℝ} (hg : Continuous g) (hgPos : ∀ z, 0 < g z) :
    closure (graphTube g) =
      {x : Cartesian | ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ g (x 2)} := by
  let S := {x : Cartesian | ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ g (x 2)}
  have hSClosed : IsClosed S := by
    have hT : Continuous (fun x : Cartesian => ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖) :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <| continuous_pi fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).norm
    exact isClosed_le hT (hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  refine subset_antisymm
    (hSClosed.closure_subset_iff.mpr fun z (hz : ‖(WithLp.toLp 2 ![z 0, z 1] : Transverse)‖ < g (z 2)) =>
      show ‖(WithLp.toLp 2 ![z 0, z 1] : Transverse)‖ ≤ g (z 2) from hz.le) ?_
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := min (ε / 2) (1 / 2) / (‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ + 1)
  have hDen : 0 < ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ + 1 := by positivity
  have hδPos : 0 < δ := by positivity
  have hδLt : δ < 1 := by
    rw [div_lt_one hDen]
    exact (min_le_right _ _).trans_lt
      (by linarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1] : Transverse)])
  let t := max (1 - δ) 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht1 : t < 1 := max_lt (by linarith) zero_lt_one
  let y : Cartesian := WithLp.toLp 2 ![t * x 0, t * x 1, x 2]
  refine ⟨y, ?_, ?_⟩
  · change ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ < g (y 2)
    have hTrans : (WithLp.toLp 2 ![y 0, y 1] : Transverse) =
        t • (WithLp.toLp 2 ![x 0, x 1] : Transverse) := by
      ext i
      fin_cases i <;> simp [y]
    have hy2 : y 2 = x 2 := rfl
    rw [hTrans, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, hy2]
    rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 ![x 0, x 1] : Transverse)) with h0 | hPos
    · rw [← h0, mul_zero]
      exact hgPos _
    · calc
        t * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ <
            1 * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := mul_lt_mul_of_pos_right ht1 hPos
        _ = ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := one_mul _
        _ ≤ g (x 2) := show ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ g (x 2) from hx
  · have hSub : x - y = (1 - t) • WithLp.toLp 2 ![x 0, x 1, 0] := by
      ext i
      fin_cases i <;> simp [y] <;> ring
    rw [dist_eq_norm, hSub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1.le)]
    have hNorm : ‖(WithLp.toLp 2 ![x 0, x 1, 0] : Cartesian)‖ =
        ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp [Fin.sum_univ_three, Fin.sum_univ_two]
    rw [hNorm]
    have h1t : 1 - t ≤ δ := by
      have : 1 - δ ≤ t := le_max_left _ _
      linarith
    calc
      (1 - t) * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤
          δ * (‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ + 1) :=
        mul_le_mul h1t (by linarith) (norm_nonneg _) hδPos.le
      _ = min (ε / 2) (1 / 2) := div_mul_cancel₀ _ hDen.ne'
      _ ≤ ε / 2 := min_le_left _ _
      _ < ε := half_lt_self hε

set_option maxHeartbeats 500000 in
theorem window_fields_regularity {L : ℝ} [Fact (0 < L)] (S : Slice L)
    {Z ρ c : ℝ} (hρ : 0 < ρ) :
    let b := radiusFrame (liftCircle L S.h) Z ρ
    let u := windowVelocity S.v Z ρ c
    let p := windowPressure S Z ρ
    let A := windowGradient S Z ρ
    ContDiff ℝ 4 b ∧ (∀ z, 0 < b z) ∧
      ContDiffOn ℝ 2 u (graphTube b) ∧ ContDiffOn ℝ 1 u (closure (graphTube b)) ∧
      ContDiffOn ℝ 1 p (graphTube b) ∧ ContinuousOn p (closure (graphTube b)) ∧
      ContinuousOn A (closure (graphTube b)) ∧
      (∀ x ∈ graphTube b, fderiv ℝ u x = A x ∧ fderivWithin ℝ u (graphTube b) x = A x) ∧
      (∀ x ∈ graphTube b, divergenceOf (A x) = 0) ∧
      (∀ θ : ℝ, ∀ x ∈ graphTube b, u (rotateCartesian θ x) = rotateCartesian θ (u x)) ∧
      (∀ x ∈ graphTube b, -x 1 * u x 0 + x 0 * u x 1 = 0) := by
  intro b u p A
  have hb4 : ContDiff ℝ 4 b :=
    (S.smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ
  have hbPos (z : ℝ) : 0 < b z := div_pos (S.pos _) hρ
  let F := dilation (EuclideanSpace.single (2 : Fin 3) Z) ρ hρ.ne'
  have hFOpen : Continuous F := F.continuous
  have hFSmooth (n : ℕ∞) : ContDiff ℝ n (F : Cartesian → Cartesian) := by
    have hEqF : (F : Cartesian → Cartesian) = fun x : Cartesian => ρ • x + EuclideanSpace.single (2 : Fin 3) Z := rfl
    rw [hEqF]
    exact ((contDiff_const : ContDiff ℝ n (fun _ : Cartesian => ρ)).smul
      (contDiff_id : ContDiff ℝ n (fun x : Cartesian => x))).add contDiff_const
  have hFMapOpen : MapsTo F (graphTube b) (liftedTube S.h) :=
    fun _ hx => (dilation_image_rampSlab S hρ).1.mp hx
  have hFMapClosed : MapsTo F (closure (graphTube b)) (liftedClosedTube S.h) := by
    intro x hx
    rw [closure_graphTube_eq hb4.continuous hbPos] at hx
    exact (dilation_image_rampSlab S hρ).2.mp hx
  have hu2 : ContDiffOn ℝ 2 u (graphTube b) :=
    (S.stokes.velocityInterior.comp (hFSmooth 2).contDiffOn hFMapOpen).sub contDiffOn_const
  have hu1 : ContDiffOn ℝ 1 u (closure (graphTube b)) :=
    (S.stokes.velocityClosure.comp (hFSmooth 1).contDiffOn hFMapClosed).sub contDiffOn_const
  have hp1 : ContDiffOn ℝ 1 p (graphTube b) :=
    contDiffOn_const.mul (S.stokes.pressureInterior.comp (hFSmooth 1).contDiffOn hFMapOpen)
  have hpC : ContinuousOn p (closure (graphTube b)) :=
    continuousOn_const.mul (S.stokes.pressureClosure.comp hFOpen.continuousOn hFMapClosed)
  have hClosedUnique : UniqueDiffOn ℝ (liftedClosedTube S.h) :=
    DropFormation.uniqueDiffOn_liftedClosedTube (continuous_slice_height S) S.pos
      (S.smooth.differentiable (by norm_num))
  have hAC : ContinuousOn A (closure (graphTube b)) :=
    (continuousOn_const : ContinuousOn (fun _ : Cartesian => ρ) (closure (graphTube b))).smul
      ((S.stokes.velocityClosure.continuousOn_fderivWithin hClosedUnique le_rfl).comp
        hFOpen.continuousOn hFMapClosed)
  have hOpenTube : IsOpen (liftedTube S.h) := isOpen_liftedTube_slice S
  have hOpenGraph : IsOpen (graphTube b) := isOpen_graphTube hb4.continuous
  have hDerivOpen (x : Cartesian) (hx : x ∈ graphTube b) :
      fderiv ℝ u x = A x ∧ fderivWithin ℝ u (graphTube b) x = A x := by
    have hDiff : DifferentiableAt ℝ (liftField L S.v) (F x) :=
      (S.stokes.velocityInterior.contDiffAt (hOpenTube.mem_nhds (hFMapOpen hx))).differentiableAt
        (by simp)
    have hFDerivF : HasFDerivAt F (ρ • ContinuousLinearMap.id ℝ Cartesian) x :=
      ((ContinuousLinearMap.id ℝ Cartesian).hasFDerivAt.const_smul ρ).add_const _
    have hFDerivU : HasFDerivAt u
        ((fderiv ℝ (liftField L S.v) (F x)).comp (ρ • ContinuousLinearMap.id ℝ Cartesian)) x :=
      (hDiff.hasFDerivAt.comp x hFDerivF).sub_const _
    have hWithinTube : fderivWithin ℝ (liftField L S.v) (liftedClosedTube S.h) (F x) =
        fderiv ℝ (liftField L S.v) (F x) :=
      (hDiff.hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (hClosedUnique (F x) (subset_closure (hFMapOpen hx)))
    have hEqA : fderiv ℝ u x = A x := by
      rw [hFDerivU.fderiv]
      ext v i
      dsimp only [A, windowGradient]
      have hFArg : ρ • x + EuclideanSpace.single (2 : Fin 3) Z = F x := rfl
      rw [hFArg, hWithinTube]
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
    exact ⟨hEqA, (fderivWithin_of_isOpen hOpenGraph hx).trans hEqA⟩
  have hDiv (x : Cartesian) (hx : x ∈ graphTube b) : divergenceOf (A x) = 0 := by
    have hDiff : DifferentiableAt ℝ (liftField L S.v) (F x) :=
      (S.stokes.velocityInterior.contDiffAt (hOpenTube.mem_nhds (hFMapOpen hx))).differentiableAt
        (by simp)
    have hWithin : fderivWithin ℝ (liftField L S.v) (liftedClosedTube S.h) (F x) =
        fderivWithin ℝ (liftField L S.v) (liftedTube S.h) (F x) := by
      rw [fderivWithin_of_isOpen hOpenTube (hFMapOpen hx)]
      exact (hDiff.hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (hClosedUnique (F x) (subset_closure (hFMapOpen hx)))
    have hInc := S.stokes.incompressible (F x) (hFMapOpen hx)
    dsimp only [A, windowGradient]
    have hFArg : ρ • x + EuclideanSpace.single (2 : Fin 3) Z = F x := rfl
    rw [hFArg, hWithin]
    dsimp only [divergenceOf] at hInc ⊢
    simp_rw [smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hInc, mul_zero]
  have hRot (θ : ℝ) (x : Cartesian) (hx : x ∈ graphTube b) :
      u (rotateCartesian θ x) = rotateCartesian θ (u x) := by
    have hFRot : F (rotateCartesian θ x) = rotateCartesian θ (F x) := by
      ext i
      fin_cases i <;> simp [F, dilation_apply, rotateCartesian, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] <;> ring
    have hMem : periodicProjection L (F x) ∈ closure (tube S.h) :=
      subset_closure (hFMapOpen hx)
    have hSymm := liftField_cartesianAxisymmetricOn S.stokes.axisymmetric (F x) hMem θ
    change liftField L S.v (F (rotateCartesian θ x)) - EuclideanSpace.single 2 c =
      rotateCartesian θ (liftField L S.v (F x) - EuclideanSpace.single 2 c)
    rw [hFRot, hSymm]
    ext i
    fin_cases i <;> simp [rotateCartesian, PiLp.sub_apply]
  have hSwirl (x : Cartesian) (hx : x ∈ graphTube b) :
      -x 1 * u x 0 + x 0 * u x 1 = 0 := by
    have hMem : periodicProjection L (F x) ∈ closure (tube S.h) :=
      subset_closure (hFMapOpen hx)
    have hSw := S.stokes.swirlFree (periodicProjection L (F x)) hMem
    have h0 : (periodicProjection L (F x)).1 0 = ρ * x 0 := by
      simp [F, dilation_apply, periodicProjection]
    have h1 : (periodicProjection L (F x)).1 1 = ρ * x 1 := by
      simp [F, dilation_apply, periodicProjection]
    change -(periodicProjection L (F x)).1 1 * liftField L S.v (F x) 0 +
      (periodicProjection L (F x)).1 0 * liftField L S.v (F x) 1 = 0 at hSw
    rw [h0, h1] at hSw
    have hu0 : u x 0 = liftField L S.v (F x) 0 := by simp [u, windowVelocity, F]
    have hu1 : u x 1 = liftField L S.v (F x) 1 := by simp [u, windowVelocity, F]
    rw [hu0, hu1]
    have hMul : ρ * (-x 1 * liftField L S.v (F x) 0 + x 0 * liftField L S.v (F x) 1) = 0 := by
      linarith only [hSw]
    exact (mul_eq_zero.mp hMul).resolve_left hρ.ne'
  exact ⟨hb4, hbPos, hu2, hu1, hp1, hpC, hAC, hDerivOpen, hDiv, hRot, hSwirl⟩

theorem weakDerivative_of_contDiffOn {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {u : Cartesian → Cartesian} (hu : ContDiffOn ℝ 1 u Ω) :
    WeakDerivative volume Ω u (fderiv ℝ u) := by
  intro e ψ hψ hψc hψΩ
  let K : Set Cartesian := tsupport ψ
  have hDisj : Disjoint Ωᶜ K := (Set.disjoint_compl_right_iff_subset.mpr hψΩ).symm
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ Cartesian) (n := (1 : ℕ∞)) hΩ.isClosed_compl (isClosed_tsupport ψ) hDisj
  let uExt : Cartesian → Cartesian := fun x => χ x • u x
  have huExt : ContDiff ℝ 1 uExt := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxΩ : x ∈ Ω
    · have hχAt : ContDiffAt ℝ 1 (fun y => (χ y : ℝ)) x :=
        (χ.contMDiff.contDiff.of_le (by simp)).contDiffAt
      exact hχAt.smul (hu.contDiffAt (hΩ.mem_nhds hxΩ))
    · have hNear : ∀ᶠ y in 𝓝 x, uExt y = 0 := by
        filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet (show x ∈ Ωᶜ from hxΩ))] with y hy
        simp [uExt, hy]
      exact (contDiffAt_const (c := (0 : Cartesian))).congr_of_eventuallyEq hNear
  have hWeakExt := weakDerivative_fderiv (μ := volume) (Ω := Ω) huExt e ψ hψ hψc hψΩ
  have hVal : ∀ x ∈ Ω, fderiv ℝ ψ x e • uExt x = fderiv ℝ ψ x e • u x := by
    intro x _
    by_cases hxK : x ∈ K
    · have h1 : χ x = 1 := (hχ1.filter_mono (nhds_le_nhdsSet hxK)).self_of_nhds
      simp [uExt, h1]
    · simp [fderiv_of_notMem_tsupport ℝ hxK]
  have hDer : ∀ x ∈ Ω, ψ x • fderiv ℝ uExt x e = ψ x • fderiv ℝ u x e := by
    intro x _
    by_cases hxK : x ∈ K
    · have hEq : uExt =ᶠ[𝓝 x] u := by
        filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hxK)] with y hy
        simp [uExt, hy]
      rw [hEq.fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hxK]
  rw [← setIntegral_congr_fun hΩ.measurableSet hVal,
    ← setIntegral_congr_fun hΩ.measurableSet hDer]
  exact hWeakExt

theorem volume_restrict_rampSlab_Icc_eq_Ioo (h : ℝ → ℝ) (_hm : Measurable h) (a b : ℝ) :
    (volume : Measure Cartesian).restrict (rampSlab h (Icc a b)) =
      (volume : Measure Cartesian).restrict (rampSlab h (Ioo a b)) := by
  have hNull (c : ℝ) : (volume : Measure Cartesian) {x : Cartesian | x 2 = c} = 0 := by
    let f : Cartesian → ℝ × (Fin 2 → ℝ) :=
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) ∘ WithLp.ofLp
    have P : MeasurePreserving f volume volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
        (PiLp.volume_preserving_ofLp (Fin 3))
    have hPre : f ⁻¹' ({c} ×ˢ univ) = {x : Cartesian | x 2 = c} := by
      ext x
      simp [f]
    rw [← hPre, P.measure_preimage (MeasurableSet.singleton c |>.prod MeasurableSet.univ).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have hZero : ∀ᵐ x : Cartesian ∂volume, x 2 ≠ a ∧ x 2 ≠ b :=
    (ae_iff.mpr (by simpa using hNull a)).and (ae_iff.mpr (by simpa using hNull b))
  apply Measure.restrict_congr_set
  filter_upwards [hZero] with x ⟨ha, hb⟩
  exact propext ⟨fun ⟨⟨hx1, hx2⟩, hxT⟩ => ⟨⟨lt_of_le_of_ne hx1 ha.symm, lt_of_le_of_ne hx2 hb⟩, hxT⟩,
    fun ⟨⟨hx1, hx2⟩, hxT⟩ => ⟨⟨hx1.le, hx2.le⟩, hxT⟩⟩

private theorem stress_symmetric (p : ℝ) (A : Cartesian →L[ℝ] Cartesian) (x y : Cartesian) :
    ⟪stress 1 p A x, y⟫_ℝ = ⟪x, stress 1 p A y⟫_ℝ := by
  simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

private theorem window_stress_symmetry {p : ℝ} {A : Cartesian →L[ℝ] Cartesian} (i j : Fin 3) :
    stress 1 p A (EuclideanSpace.single j 1) i =
      stress 1 p A (EuclideanSpace.single i 1) j := by
  have hSym := stress_symmetric p A (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  simpa only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, one_mul] using hSym

theorem stress_smul_scaling (r p : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    stress 1 (r * p) (r • A) = r • stress 1 p A := by
  ext v i
  have hS : strain (r • A) = r • strain A := by
    simpa only [smul_eq_mul] using strain_smul r A
  simp only [stress, hS, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem divergenceOf_smul_clm (c : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    divergenceOf (c • A) = c * divergenceOf A := by
  simp [divergenceOf, Finset.mul_sum]

private theorem window_stress_divergence_free {L : ℝ} [Fact (0 < L)] (S : Slice L)
    {Z ρ : ℝ} (hρ : 0 < ρ) :
    let b := radiusFrame (liftCircle L S.h) Z ρ
    let p := windowPressure S Z ρ
    let A := windowGradient S Z ρ
    ∀ x ∈ graphTube b, ∀ j : Fin 3,
      divergenceOf (fderiv ℝ (fun y => stress 1 (p y) (A y) (EuclideanSpace.single j 1)) x) = 0 := by
  intro b p A x hx j
  let F := dilation (EuclideanSpace.single (2 : Fin 3) Z) ρ hρ.ne'
  have hOpenTube : IsOpen (liftedTube S.h) := isOpen_liftedTube_slice S
  have hOpenGraph : IsOpen (graphTube b) := isOpen_graphTube
    ((S.smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ).continuous
  have hFx : F x ∈ liftedTube S.h := (dilation_image_rampSlab S hρ).1.mp hx
  have hMom := S.stokes.momentum (F x) hFx
  have hEq0 : (InnerProductSpace.laplacianWithin (liftField L S.v) (liftedTube S.h) (F x)) j -
      (gradientWithin (liftField L S.p) (liftedTube S.h) (F x)) j = 0 := by
    have hj := congrArg (fun v : Cartesian => v j) hMom
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hj
    linarith only [hj]
  have hDivTube := stressColumn_divergence_eq hOpenTube hFx S.stokes.velocityInterior
    S.stokes.pressureInterior S.stokes.incompressible 1 j
  rw [one_mul, hEq0] at hDivTube
  let G : Cartesian → Cartesian := fun y =>
    stress 1 (liftField L S.p y) (fderivWithin ℝ (liftField L S.v) (liftedTube S.h) y)
      (EuclideanSpace.single j 1)
  have hGDiff : DifferentiableAt ℝ G (F x) := by
    have hpDiff : ContDiffAt ℝ 1 (liftField L S.p) (F x) :=
      S.stokes.pressureInterior.contDiffAt (hOpenTube.mem_nhds hFx)
    have hvDiff : ContDiffAt ℝ 2 (liftField L S.v) (F x) :=
      S.stokes.velocityInterior.contDiffAt (hOpenTube.mem_nhds hFx)
    have hADiff : ContDiffAt ℝ 1 (fderivWithin ℝ (liftField L S.v) (liftedTube S.h)) (F x) := by
      have hNear : fderivWithin ℝ (liftField L S.v) (liftedTube S.h) =ᶠ[𝓝 (F x)]
          fderiv ℝ (liftField L S.v) := by
        filter_upwards [hOpenTube.mem_nhds hFx] with y hy
        exact fderivWithin_of_isOpen hOpenTube hy
      exact (hvDiff.fderiv_right (by norm_num)).congr_of_eventuallyEq hNear
    have hCol1 : ContDiffAt ℝ 1 (fun y => (-liftField L S.p y) • EuclideanSpace.single j (1 : ℝ)) (F x) :=
      hpDiff.neg.smul contDiffAt_const
    let Adj : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Cartesian) (F := Cartesian)).toContinuousLinearEquiv.toContinuousLinearMap
    let StrainL : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian :=
      (2 : ℝ) • ((1 / 2 : ℝ) • (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single j 1) +
        (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single j 1)).comp Adj))
    have hCol2 : ContDiffAt ℝ 1 (fun y => (2 : ℝ) • strain
        (fderivWithin ℝ (liftField L S.v) (liftedTube S.h) y) (EuclideanSpace.single j 1)) (F x) := by
      have hEqG : (fun y => (2 : ℝ) • strain (fderivWithin ℝ (liftField L S.v) (liftedTube S.h) y)
          (EuclideanSpace.single j 1)) =
          fun y => StrainL (fderivWithin ℝ (liftField L S.v) (liftedTube S.h) y) := by
        ext y i
        simp [StrainL, strain, Adj]
      rw [hEqG]
      exact StrainL.contDiff.contDiffAt.comp (F x) hADiff
    have hGCont : ContDiffAt ℝ 1 G (F x) := by
      have hGEq : G = fun y => (-liftField L S.p y) • EuclideanSpace.single j (1 : ℝ) +
          (2 : ℝ) • strain (fderivWithin ℝ (liftField L S.v) (liftedTube S.h) y)
            (EuclideanSpace.single j 1) := by
        ext y i
        simp [G, stress]
      rw [hGEq]
      exact hCol1.add hCol2
    exact hGCont.differentiableAt (by simp)
  have hNearG : (fun y => stress 1 (p y) (A y) (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y => ρ • G (F y) := by
    have hClosedUnique : UniqueDiffOn ℝ (liftedClosedTube S.h) :=
      DropFormation.uniqueDiffOn_liftedClosedTube (continuous_slice_height S) S.pos
        (S.smooth.differentiable (by norm_num))
    filter_upwards [hOpenGraph.mem_nhds hx] with y hy
    have hFy : F y ∈ liftedTube S.h := (dilation_image_rampSlab S hρ).1.mp hy
    have hDiffV : DifferentiableAt ℝ (liftField L S.v) (F y) :=
      (S.stokes.velocityInterior.contDiffAt (hOpenTube.mem_nhds hFy)).differentiableAt (by simp)
    have hFCl : fderivWithin ℝ (liftField L S.v) (liftedClosedTube S.h) (F y) =
        fderivWithin ℝ (liftField L S.v) (liftedTube S.h) (F y) := by
      rw [fderivWithin_of_isOpen hOpenTube hFy]
      exact (hDiffV.hasFDerivAt.hasFDerivWithinAt).fderivWithin (hClosedUnique (F y) (subset_closure hFy))
    dsimp only [p, A, windowPressure, windowGradient]
    have hFArg : ρ • y + EuclideanSpace.single (2 : Fin 3) Z = F y := rfl
    rw [hFArg, hFCl, stress_smul_scaling]
    rfl
  rw [hNearG.fderiv_eq]
  have hFDerivF : HasFDerivAt F (ρ • ContinuousLinearMap.id ℝ Cartesian) x :=
    ((ContinuousLinearMap.id ℝ Cartesian).hasFDerivAt.const_smul ρ).add_const _
  have hComp : HasFDerivAt (fun y => ρ • G (F y))
      (ρ ^ 2 • fderiv ℝ G (F x)) x := by
    have hCLM : ρ • ((fderiv ℝ G (F x)).comp (ρ • ContinuousLinearMap.id ℝ Cartesian)) =
        ρ ^ 2 • fderiv ℝ G (F x) := by
      ext v i
      simp [sq, smul_eq_mul]
      ring
    rw [← hCLM]
    exact (hGDiff.hasFDerivAt.comp x hFDerivF).const_smul ρ
  rw [hComp.fderiv, divergenceOf_smul_clm, ← fderivWithin_of_isOpen hOpenTube hFx,
    hDivTube, mul_zero]

private theorem window_wall_traction {L : ℝ} [Fact (0 < L)] (S : Slice L)
    {Z ρ : ℝ} (hρ : 0 < ρ) (θ z : ℝ) :
    let b := radiusFrame (liftCircle L S.h) Z ρ
    let p := windowPressure S Z ρ
    let A := windowGradient S Z ρ
    stress 1 (p (wallParam b θ z)) (A (wallParam b θ z)) (wallNormal b θ z) =
      (-graphCurvature b z) • wallNormal b θ z := by
  intro b p A
  let F := dilation (EuclideanSpace.single (2 : Fin 3) Z) ρ hρ.ne'
  let w := wallParam b θ z
  have hAx : F w 2 = Z + ρ * z := by
    simp [F, w, wallParam, dilation_apply, PiLp.add_apply, PiLp.smul_apply, add_comm]
  have hB : ρ * b z = liftCircle L S.h (F w 2) := by
    change ρ * (liftCircle L S.h (Z + ρ * z) / ρ) = _
    rw [hAx, mul_div_cancel₀ _ hρ.ne']
  have hProj : (periodicProjection L (F w)).1 =
      WithLp.toLp 2 ![liftCircle L S.h (F w 2) * Real.cos θ,
        liftCircle L S.h (F w 2) * Real.sin θ] := by
    ext i
    fin_cases i
    · change ρ * (b z * Real.cos θ) + 0 = liftCircle L S.h (F w 2) * Real.cos θ
      rw [add_zero, ← mul_assoc, hB]
    · change ρ * (b z * Real.sin θ) + 0 = liftCircle L S.h (F w 2) * Real.sin θ
      rw [add_zero, ← mul_assoc, hB]
  have hProjNorm : ‖(periodicProjection L (F w)).1‖ = liftCircle L S.h (F w 2) := by
    rw [hProj, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hPos : 0 < liftCircle L S.h (F w 2) := S.pos _
    calc
      Real.sqrt (‖liftCircle L S.h (F w 2) * Real.cos θ‖ ^ 2 +
          ‖liftCircle L S.h (F w 2) * Real.sin θ‖ ^ 2)
        = Real.sqrt (liftCircle L S.h (F w 2) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by
            simp only [Real.norm_eq_abs, sq_abs]; congr 1; ring
      _ = liftCircle L S.h (F w 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hPos.le]
  have hWall : F w ∈ liftedSurface S.h := by
    change periodicProjection L (F w) ∈ surface S.h
    rw [surface_eq_radiusGraph (continuous_slice_height S) S.pos]
    exact hProjNorm
  have hbDeriv : deriv b z = deriv (liftCircle L S.h) (F w 2) := by
    have hH : HasDerivAt (liftCircle L S.h) (deriv (liftCircle L S.h) (F w 2)) (Z + ρ * z) :=
      ((S.smooth.differentiable (by norm_num) (Z + ρ * z)).hasDerivAt).congr_deriv (by rw [hAx])
    have hArg : HasDerivAt (fun t => Z + ρ * t) ρ z :=
      (((hasDerivAt_id z).const_mul ρ).const_add Z).congr_deriv (mul_one ρ)
    have hF : HasDerivAt (fun t => liftCircle L S.h (Z + ρ * t) / ρ) (deriv (liftCircle L S.h) (F w 2)) z := by
      simpa [Function.comp_def, mul_div_cancel_right₀ _ hρ.ne'] using (hH.comp z hArg).div_const ρ
    exact hF.deriv
  have hbSecond : deriv (deriv b) z = ρ * deriv (deriv (liftCircle L S.h)) (F w 2) := by
    have hDerivEq : deriv b = fun t => deriv (liftCircle L S.h) (Z + ρ * t) := by
      funext t
      have hH : HasDerivAt (liftCircle L S.h) (deriv (liftCircle L S.h) (Z + ρ * t)) (Z + ρ * t) :=
        (S.smooth.differentiable (by norm_num) (Z + ρ * t)).hasDerivAt
      have hArg : HasDerivAt (fun s => Z + ρ * s) ρ t :=
        (((hasDerivAt_id t).const_mul ρ).const_add Z).congr_deriv (mul_one ρ)
      have hF : HasDerivAt (fun s => liftCircle L S.h (Z + ρ * s) / ρ) (deriv (liftCircle L S.h) (Z + ρ * t)) t := by
        simpa [Function.comp_def, mul_div_cancel_right₀ _ hρ.ne'] using (hH.comp t hArg).div_const ρ
      exact hF.deriv
    rw [hDerivEq]
    have hD1 : ContDiff ℝ 3 (deriv (liftCircle L S.h)) :=
      (contDiff_succ_iff_deriv (n := 3)).mp S.smooth |>.2.2
    have hH2 : HasDerivAt (deriv (liftCircle L S.h)) (deriv (deriv (liftCircle L S.h)) (F w 2))
        (Z + ρ * z) :=
      ((hD1.differentiable (by norm_num) (Z + ρ * z)).hasDerivAt).congr_deriv (by rw [hAx])
    have hArg : HasDerivAt (fun t => Z + ρ * t) ρ z :=
      (((hasDerivAt_id z).const_mul ρ).const_add Z).congr_deriv (mul_one ρ)
    have hEq2 := (hH2.comp z hArg).deriv
    dsimp only [Function.comp_def] at hEq2
    rw [hEq2, mul_comm]
  have hNormalEq : outwardNormal S.h (periodicProjection L (F w)).1 (F w 2) = wallNormal b θ z := by
    have hPos : 0 < liftCircle L S.h (F w 2) := S.pos _
    have hCos : (periodicProjection L (F w)).1 0 / liftCircle L S.h (F w 2) = Real.cos θ := by
      rw [hProj]
      simp [mul_div_cancel_left₀ _ hPos.ne']
    have hSin : (periodicProjection L (F w)).1 1 / liftCircle L S.h (F w 2) = Real.sin θ := by
      rw [hProj]
      simp [mul_div_cancel_left₀ _ hPos.ne']
    have hFac : Real.sqrt (1 + deriv (liftCircle L S.h) (F w 2) ^ 2) = normalFactor b z := by
      rw [normalFactor, hbDeriv]
    ext i
    fin_cases i <;> simp [outwardNormal, wallNormal, hCos, hSin, hbDeriv, normalFactor]
  have hCurvEq : ρ * curvature S.h (F w 2) = graphCurvature b z := by
    have hFac : Real.sqrt (1 + deriv (liftCircle L S.h) (F w 2) ^ 2) = normalFactor b z := by
      rw [normalFactor, hbDeriv]
    have hB' : liftCircle L S.h (F w 2) = ρ * b z := hB.symm
    change ρ * (1 / (liftCircle L S.h (F w 2) * Real.sqrt (1 + deriv (liftCircle L S.h) (F w 2) ^ 2)) -
      deriv (deriv (liftCircle L S.h)) (F w 2) / Real.sqrt (1 + deriv (liftCircle L S.h) (F w 2) ^ 2) ^ 3) =
      1 / (b z * normalFactor b z) - deriv (deriv b) z / normalFactor b z ^ 3
    rw [hFac, hB', hbSecond]
    field_simp [hρ.ne', (div_pos (S.pos _) hρ).ne', (normalFactor_pos b z).ne']
  have hTr := S.stokes.traction (F w) hWall
  dsimp only at hTr
  rw [hNormalEq] at hTr
  dsimp only [p, A, windowPressure, windowGradient]
  rw [stress_smul_scaling, smul_apply]
  change ρ • (stress 1 (liftField L S.p (F w))
    (fderivWithin ℝ (liftField L S.v) (liftedClosedTube S.h) (F w))) (wallNormal b θ z) = _
  rw [hTr, smul_smul]
  congr 1
  linarith only [hCurvEq]

private def radialLiftPoint (b : ℝ → ℝ) (r θ z : ℝ) : Cartesian :=
  wallParam (fun w => r * b w) θ z

private theorem radialLiftPoint_mem_graphTube {b : ℝ → ℝ} (hbPos : ∀ z, 0 < b z)
    {r θ z : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : radialLiftPoint b r θ z ∈ graphTube b := by
  change ‖(WithLp.toLp 2 ![r * b z * Real.cos θ, r * b z * Real.sin θ] : Transverse)‖ < b z
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  calc
    Real.sqrt (‖r * b z * Real.cos θ‖ ^ 2 + ‖r * b z * Real.sin θ‖ ^ 2)
      = Real.sqrt ((r * b z) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by
          simp only [Real.norm_eq_abs, sq_abs]; congr 1; ring
    _ = r * b z := by
          rw [Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq (mul_nonneg hr.1.le (hbPos z).le)]
    _ < 1 * b z := mul_lt_mul_of_pos_right hr.2 (hbPos z)
    _ = b z := one_mul _

private theorem radialLiftPoint_mem_closure {b : ℝ → ℝ} (hb : Continuous b) (hbPos : ∀ z, 0 < b z)
    {r θ z : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : radialLiftPoint b r θ z ∈ closure (graphTube b) := by
  rw [closure_graphTube_eq hb hbPos]
  change ‖(WithLp.toLp 2 ![r * b z * Real.cos θ, r * b z * Real.sin θ] : Transverse)‖ ≤ b z
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  calc
    Real.sqrt (‖r * b z * Real.cos θ‖ ^ 2 + ‖r * b z * Real.sin θ‖ ^ 2)
      = Real.sqrt ((r * b z) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by
          simp only [Real.norm_eq_abs, sq_abs]; congr 1; ring
    _ = r * b z := by
          rw [Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq (mul_nonneg hr.1 (hbPos z).le)]
    _ ≤ 1 * b z := mul_le_mul_of_nonneg_right hr.2 (hbPos z).le
    _ = b z := one_mul _

private theorem hasDerivAt_radialLiftPoint_r (b : ℝ → ℝ) (r θ z : ℝ) :
    HasDerivAt (fun t => radialLiftPoint b t θ z)
      (WithLp.toLp 2 ![b z * Real.cos θ, b z * Real.sin θ, 0]) r := by
  have hd : HasDerivAt
      (fun t : ℝ => (![t * b z * Real.cos θ, t * b z * Real.sin θ, z] : Fin 3 → ℝ))
      (![b z * Real.cos θ, b z * Real.sin θ, 0] : Fin 3 → ℝ) r := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using ((hasDerivAt_id r).mul_const (b z)).mul_const (Real.cos θ)
    · simpa using ((hasDerivAt_id r).mul_const (b z)).mul_const (Real.sin θ)
    · exact hasDerivAt_const r z
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hd

private theorem hasDerivAt_radialLiftPoint_theta (b : ℝ → ℝ) (r θ z : ℝ) :
    HasDerivAt (fun t => radialLiftPoint b r t z)
      (WithLp.toLp 2 ![-(r * b z * Real.sin θ), r * b z * Real.cos θ, 0]) θ := by
  simpa only [radialLiftPoint, angularTangent] using hasDerivAt_wallParam_angle (fun w => r * b w) θ z

private theorem hasDerivAt_radialLiftPoint_z {b : ℝ → ℝ} {z : ℝ} (hb : DifferentiableAt ℝ b z)
    (r θ : ℝ) :
    HasDerivAt (fun t => radialLiftPoint b r θ t)
      (WithLp.toLp 2 ![r * deriv b z * Real.cos θ, r * deriv b z * Real.sin θ, 1]) z := by
  have hProd : DifferentiableAt ℝ (fun w => r * b w) z := hb.const_mul r
  have hd := hasDerivAt_wallParam_axial hProd θ
  have hDeriv : deriv (fun w => r * b w) z = r * deriv b z := (hb.hasDerivAt.const_mul r).deriv
  simpa only [radialLiftPoint, axialTangent, hDeriv] using hd

private theorem clm_apply_piLp2 (M : Cartesian →L[ℝ] Cartesian) (a b c : ℝ) (j : Fin 3) :
    M (WithLp.toLp 2 ![a, b, c]) j =
      a * M (EuclideanSpace.single 0 1) j + b * M (EuclideanSpace.single 1 1) j +
        c * M (EuclideanSpace.single 2 1) j := by
  have hDecomp : (WithLp.toLp 2 ![a, b, c] : Cartesian) =
      a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  rw [hDecomp, map_add, map_add, map_smul, map_smul, map_smul]
  simp [smul_eq_mul]

set_option maxHeartbeats 800000 in
private theorem integral_rampSlab_divergenceOf_eq_wall {b : ℝ → ℝ}
    (hb : ContDiff ℝ 2 b) (hbPos : ∀ z, 0 < b z) {a c : ℝ} (hac : a < c)
    {W : Cartesian → Cartesian}
    (hWOpen : ∀ x ∈ graphTube b, DifferentiableAt ℝ W x)
    (hWFDeriv : ContinuousOn (fderiv ℝ W) (graphTube b))
    (hWClosed : ContinuousOn W (closure (graphTube b)))
    (hWSupp : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a c ∧ ∀ x, x 2 ∉ K → W x = 0)
    (hDivInt : IntegrableOn (fun x => divergenceOf (fderiv ℝ W x)) (rampSlab b (Icc a c))) :
    (∫ x in rampSlab b (Icc a c), divergenceOf (fderiv ℝ W x)) =
      ∫ z, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        b z * normalFactor b z * ⟪wallNormal b θ z, W (wallParam b θ z)⟫_ℝ := by
  obtain ⟨K, _, hKSub, hZero⟩ := hWSupp
  have haK : a ∉ K := fun ha => (hKSub ha).1.ne rfl
  have hcK : c ∉ K := fun hc => (hKSub hc).2.ne rfl
  let P := radialLiftPoint b
  let Fr (r θ z : ℝ) : ℝ :=
    r * b z * (W (P r θ z) 0 * Real.cos θ + W (P r θ z) 1 * Real.sin θ -
      r * deriv b z * W (P r θ z) 2)
  let Fθ (r θ z : ℝ) : ℝ :=
    b z * (-W (P r θ z) 0 * Real.sin θ + W (P r θ z) 1 * Real.cos θ)
  let Fz (r θ z : ℝ) : ℝ := r * b z ^ 2 * W (P r θ z) 2
  let dFr (r θ z : ℝ) : ℝ :=
    let M := fderiv ℝ W (P r θ z)
    let u := W (P r θ z)
    let dr_u0 := b z * Real.cos θ * M (EuclideanSpace.single 0 1) 0 +
      b z * Real.sin θ * M (EuclideanSpace.single 1 1) 0
    let dr_u1 := b z * Real.cos θ * M (EuclideanSpace.single 0 1) 1 +
      b z * Real.sin θ * M (EuclideanSpace.single 1 1) 1
    let dr_u2 := b z * Real.cos θ * M (EuclideanSpace.single 0 1) 2 +
      b z * Real.sin θ * M (EuclideanSpace.single 1 1) 2
    b z * (u 0 * Real.cos θ + u 1 * Real.sin θ - r * deriv b z * u 2) +
      r * b z * (dr_u0 * Real.cos θ + dr_u1 * Real.sin θ -
        (deriv b z * u 2 + r * deriv b z * dr_u2))
  let dFθ (r θ z : ℝ) : ℝ :=
    let M := fderiv ℝ W (P r θ z)
    let u := W (P r θ z)
    let dθ_u0 := -(r * b z * Real.sin θ) * M (EuclideanSpace.single 0 1) 0 +
      r * b z * Real.cos θ * M (EuclideanSpace.single 1 1) 0
    let dθ_u1 := -(r * b z * Real.sin θ) * M (EuclideanSpace.single 0 1) 1 +
      r * b z * Real.cos θ * M (EuclideanSpace.single 1 1) 1
    b z * (-(dθ_u0 * Real.sin θ + u 0 * Real.cos θ) +
      (dθ_u1 * Real.cos θ - u 1 * Real.sin θ))
  let dFz (r θ z : ℝ) : ℝ :=
    let M := fderiv ℝ W (P r θ z)
    let u := W (P r θ z)
    let dz_u2 := r * deriv b z * Real.cos θ * M (EuclideanSpace.single 0 1) 2 +
      r * deriv b z * Real.sin θ * M (EuclideanSpace.single 1 1) 2 +
      M (EuclideanSpace.single 2 1) 2
    2 * r * b z * deriv b z * u 2 + r * b z ^ 2 * dz_u2
  have hSumEq (r θ z : ℝ) :
      dFr r θ z + dFθ r θ z + dFz r θ z =
        r * b z ^ 2 * divergenceOf (fderiv ℝ W (P r θ z)) := by
    dsimp only [dFr, dFθ, dFz]
    set M := fderiv ℝ W (P r θ z)
    set u := W (P r θ z)
    set B := b z
    set Bp := deriv b z
    set cs := Real.cos θ
    set sn := Real.sin θ
    have hTrig : cs ^ 2 + sn ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hDiv : divergenceOf M =
        M (EuclideanSpace.single 0 1) 0 + M (EuclideanSpace.single 1 1) 1 +
          M (EuclideanSpace.single 2 1) 2 := by
      simp [divergenceOf, Fin.sum_univ_three]
    rw [hDiv]
    calc
      _ = r * B ^ 2 * ((cs ^ 2 + sn ^ 2) * M (EuclideanSpace.single 0 1) 0 +
          (cs ^ 2 + sn ^ 2) * M (EuclideanSpace.single 1 1) 1 +
          M (EuclideanSpace.single 2 1) 2) := by ring
      _ = _ := by rw [hTrig, one_mul, one_mul]
  have hDeriv_r {r θ z : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t => Fr t θ z) (dFr r θ z) r := by
    have hW := hWOpen (P r θ z) (radialLiftPoint_mem_graphTube hbPos hr)
    have hComp : HasDerivAt (fun t => W (P t θ z))
        (fderiv ℝ W (P r θ z) (WithLp.toLp 2 ![b z * Real.cos θ, b z * Real.sin θ, 0])) r :=
      hW.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_radialLiftPoint_r b r θ z)
    have hCoord (j : Fin 3) : HasDerivAt (fun t => W (P t θ z) j)
        (b z * Real.cos θ * fderiv ℝ W (P r θ z) (EuclideanSpace.single 0 1) j +
          b z * Real.sin θ * fderiv ℝ W (P r θ z) (EuclideanSpace.single 1 1) j) r := by
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt r hComp
      exact hc.congr_deriv (by
        change (fderiv ℝ W (P r θ z)) (WithLp.toLp 2 ![b z * Real.cos θ, b z * Real.sin θ, 0]) j = _
        rw [clm_apply_piLp2, zero_mul, add_zero])
    have hInner := (((hCoord 0).mul_const (Real.cos θ)).fun_add
      ((hCoord 1).mul_const (Real.sin θ))).fun_sub
      (((hasDerivAt_id r).mul_const (deriv b z)).fun_mul (hCoord 2))
    have hOuter := ((hasDerivAt_id r).mul_const (b z)).fun_mul hInner
    refine hOuter.congr_deriv ?_
    dsimp only [dFr, id_eq]
    ring
  have hDeriv_θ {r θ z : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t => Fθ r t z) (dFθ r θ z) θ := by
    have hW := hWOpen (P r θ z) (radialLiftPoint_mem_graphTube hbPos hr)
    have hComp : HasDerivAt (fun t => W (P r t z))
        (fderiv ℝ W (P r θ z) (WithLp.toLp 2 ![-(r * b z * Real.sin θ), r * b z * Real.cos θ, 0])) θ :=
      hW.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_radialLiftPoint_theta b r θ z)
    have hCoord (j : Fin 3) : HasDerivAt (fun t => W (P r t z) j)
        (-(r * b z * Real.sin θ) * fderiv ℝ W (P r θ z) (EuclideanSpace.single 0 1) j +
          r * b z * Real.cos θ * fderiv ℝ W (P r θ z) (EuclideanSpace.single 1 1) j) θ := by
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt θ hComp
      exact hc.congr_deriv (by
        change (fderiv ℝ W (P r θ z)) (WithLp.toLp 2 ![-(r * b z * Real.sin θ), r * b z * Real.cos θ, 0]) j = _
        rw [clm_apply_piLp2, zero_mul, add_zero])
    have hInner := (((hCoord 0).fun_neg.fun_mul (Real.hasDerivAt_sin θ)).fun_add
      ((hCoord 1).fun_mul (Real.hasDerivAt_cos θ)))
    have hOuter := hInner.const_mul (b z)
    refine hOuter.congr_deriv ?_
    dsimp only [dFθ]
    ring
  have hDeriv_z {r θ z : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t => Fz r θ t) (dFz r θ z) z := by
    have hW := hWOpen (P r θ z) (radialLiftPoint_mem_graphTube hbPos hr)
    have hbDiff : DifferentiableAt ℝ b z := hb.differentiable (by norm_num) z
    have hComp : HasDerivAt (fun t => W (P r θ t))
        (fderiv ℝ W (P r θ z)
          (WithLp.toLp 2 ![r * deriv b z * Real.cos θ, r * deriv b z * Real.sin θ, 1])) z :=
      hW.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_radialLiftPoint_z hbDiff r θ)
    have hCoord2 : HasDerivAt (fun t => W (P r θ t) 2)
        (r * deriv b z * Real.cos θ * fderiv ℝ W (P r θ z) (EuclideanSpace.single 0 1) 2 +
          r * deriv b z * Real.sin θ * fderiv ℝ W (P r θ z) (EuclideanSpace.single 1 1) 2 +
          fderiv ℝ W (P r θ z) (EuclideanSpace.single 2 1) 2) z := by
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt z hComp
      exact hc.congr_deriv (by
        change (fderiv ℝ W (P r θ z))
          (WithLp.toLp 2 ![r * deriv b z * Real.cos θ, r * deriv b z * Real.sin θ, 1]) 2 = _
        rw [clm_apply_piLp2, one_mul])
    have hb2 : HasDerivAt (fun t => r * b t ^ 2) (r * (2 * b z * deriv b z)) z :=
      ((hbDiff.hasDerivAt.pow 2).const_mul r).congr_deriv (by ring)
    have hOuter := hb2.fun_mul hCoord2
    refine hOuter.congr_deriv ?_
    dsimp only [dFz]
    ring
  have hPCont : Continuous (fun q : ℝ × ℝ × ℝ => P q.1 q.2.1 q.2.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact ((continuous_fst.mul (hb.continuous.comp continuous_snd.snd)).mul
        (Real.continuous_cos.comp continuous_snd.fst))
    · exact ((continuous_fst.mul (hb.continuous.comp continuous_snd.snd)).mul
        (Real.continuous_sin.comp continuous_snd.fst))
    · exact continuous_snd.snd
  have hDiffCont : Continuous (deriv b) := (hb.of_le (by norm_num)).continuous_deriv_one
  have hSlabBoxIdentity {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) (hR : R < 1) :
      (∫ z in Ioc a c, ∫ θ in Ioc 0 (2 * Real.pi), ∫ r in Ioc ε R,
        r * b z ^ 2 * divergenceOf (fderiv ℝ W (P r θ z))) =
      ∫ z in Ioc a c, ∫ θ in Ioc 0 (2 * Real.pi), (Fr R θ z - Fr ε θ z) := by
    let Box := Icc ε R ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc a c)
    have hBoxCompact : IsCompact Box :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hBoxMaps : MapsTo (fun q : ℝ × ℝ × ℝ => P q.1 q.2.1 q.2.2) Box (graphTube b) :=
      fun q hq => radialLiftPoint_mem_graphTube hbPos ⟨hε.trans_le hq.1.1, hq.1.2.trans_lt hR⟩
    have hWBox : ContinuousOn (fun q : ℝ × ℝ × ℝ => W (P q.1 q.2.1 q.2.2)) Box :=
      hWClosed.comp hPCont.continuousOn (fun q hq => subset_closure (hBoxMaps hq))
    have hDFBox : ContinuousOn (fun q : ℝ × ℝ × ℝ => fderiv ℝ W (P q.1 q.2.1 q.2.2)) Box :=
      hWFDeriv.comp hPCont.continuousOn hBoxMaps
    have hCoordW (j : Fin 3) : ContinuousOn (fun q : ℝ × ℝ × ℝ => W (P q.1 q.2.1 q.2.2) j) Box :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hWBox
    have hEntryM (i j : Fin 3) : ContinuousOn
        (fun q : ℝ × ℝ × ℝ => fderiv ℝ W (P q.1 q.2.1 q.2.2) (EuclideanSpace.single i 1) j) Box :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i 1)).continuous.comp_continuousOn
          hDFBox)
    have hbC : ContinuousOn (fun q : ℝ × ℝ × ℝ => b q.2.2) Box :=
      (hb.continuous.comp continuous_snd.snd).continuousOn
    have hbpC : ContinuousOn (fun q : ℝ × ℝ × ℝ => deriv b q.2.2) Box :=
      (hDiffCont.comp continuous_snd.snd).continuousOn
    have hcsC : ContinuousOn (fun q : ℝ × ℝ × ℝ => Real.cos q.2.1) Box :=
      (Real.continuous_cos.comp continuous_snd.fst).continuousOn
    have hsnC : ContinuousOn (fun q : ℝ × ℝ × ℝ => Real.sin q.2.1) Box :=
      (Real.continuous_sin.comp continuous_snd.fst).continuousOn
    have hrC : ContinuousOn (fun q : ℝ × ℝ × ℝ => q.1) Box := continuous_fst.continuousOn
    have hdFrCont : ContinuousOn (fun q : ℝ × ℝ × ℝ => dFr q.1 q.2.1 q.2.2) Box := by
      dsimp only [dFr]
      exact (hbC.mul ((((hCoordW 0).mul hcsC).add ((hCoordW 1).mul hsnC)).sub
        ((hrC.mul hbpC).mul (hCoordW 2)))).add
        ((hrC.mul hbC).mul ((((hbC.mul hcsC).mul (hEntryM 0 0)).add ((hbC.mul hsnC).mul (hEntryM 1 0))).mul hcsC |>.add
          ((((hbC.mul hcsC).mul (hEntryM 0 1)).add ((hbC.mul hsnC).mul (hEntryM 1 1))).mul hsnC) |>.sub
          ((hbpC.mul (hCoordW 2)).add ((hrC.mul hbpC).mul
            (((hbC.mul hcsC).mul (hEntryM 0 2)).add ((hbC.mul hsnC).mul (hEntryM 1 2)))))))
    have hdFθCont : ContinuousOn (fun q : ℝ × ℝ × ℝ => dFθ q.1 q.2.1 q.2.2) Box := by
      dsimp only [dFθ]
      exact hbC.mul (((((((hrC.mul hbC).mul hsnC).neg.mul (hEntryM 0 0)).add
        (((hrC.mul hbC).mul hcsC).mul (hEntryM 1 0))).mul hsnC).add ((hCoordW 0).mul hcsC)).neg.add
        ((((((hrC.mul hbC).mul hsnC).neg.mul (hEntryM 0 1)).add
          (((hrC.mul hbC).mul hcsC).mul (hEntryM 1 1))).mul hcsC).sub ((hCoordW 1).mul hsnC)))
    have hdFzCont : ContinuousOn (fun q : ℝ × ℝ × ℝ => dFz q.1 q.2.1 q.2.2) Box := by
      dsimp only [dFz]
      exact (((((continuousOn_const.mul hrC).mul hbC).mul hbpC).mul (hCoordW 2))).add
        ((hrC.mul (hbC.pow 2)).mul
          (((((hrC.mul hbpC).mul hcsC).mul (hEntryM 0 2)).add
            (((hrC.mul hbpC).mul hsnC).mul (hEntryM 1 2))).add (hEntryM 2 2)))
    let μr : Measure ℝ := volume.restrict (Ioc ε R)
    let μθ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
    let μz : Measure ℝ := volume.restrict (Ioc a c)
    have : IsFiniteMeasure μr := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have : IsFiniteMeasure μθ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have : IsFiniteMeasure μz := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have hdFrInt : Integrable (fun q : ℝ × ℝ × ℝ => dFr q.1 q.2.1 q.2.2) (μr.prod (μθ.prod μz)) := by
      dsimp only [μr, μθ, μz]
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact (hdFrCont.integrableOn_compact hBoxCompact).mono_set
        (prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
    have hdFθInt : Integrable (fun q : ℝ × ℝ × ℝ => dFθ q.1 q.2.1 q.2.2) (μr.prod (μθ.prod μz)) := by
      dsimp only [μr, μθ, μz]
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact (hdFθCont.integrableOn_compact hBoxCompact).mono_set
        (prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
    have hdFzInt : Integrable (fun q : ℝ × ℝ × ℝ => dFz q.1 q.2.1 q.2.2) (μr.prod (μθ.prod μz)) := by
      dsimp only [μr, μθ, μz]
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact (hdFzCont.integrableOn_compact hBoxCompact).mono_set
        (prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
    have hSwap3 (f : ℝ × ℝ × ℝ → ℝ) (hf : Integrable f (μr.prod (μθ.prod μz))) :
        (∫ z in Ioc a c, ∫ θ in Ioc 0 (2 * Real.pi), ∫ r in Ioc ε R, f (r, θ, z)) =
          ∫ q, f q ∂(μr.prod (μθ.prod μz)) := by
      have hOuter : (∫ z in Ioc a c, ∫ θ in Ioc 0 (2 * Real.pi), ∫ r in Ioc ε R, f (r, θ, z)) =
          ∫ p : ℝ × ℝ, (fun q : ℝ × ℝ => ∫ r, f (r, q.1, q.2) ∂μr) p ∂(μθ.prod μz) :=
        (MeasureTheory.integral_prod_symm (fun q : ℝ × ℝ => ∫ r, f (r, q.1, q.2) ∂μr)
          hf.integral_prod_right).symm
      rw [hOuter]
      exact (MeasureTheory.integral_prod_symm f hf).symm
    have hI1 : (∫ q, dFr q.1 q.2.1 q.2.2 ∂(μr.prod (μθ.prod μz))) =
        ∫ z in Ioc a c, ∫ θ in Ioc 0 (2 * Real.pi), (Fr R θ z - Fr ε θ z) := by
      rw [← hSwap3 _ hdFrInt]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
      refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
      rw [← intervalIntegral.integral_of_le hεR.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun t => Fr t θ z) (f' := fun t => dFr t θ z) hεR.le
        (fun t ht => (hDeriv_r ⟨hε.trans_le ht.1, ht.2.trans_lt hR⟩).continuousAt.continuousWithinAt)
        (fun t ht => hDeriv_r ⟨hε.trans ht.1, ht.2.trans hR⟩)
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hεR.le]
          exact hdFrCont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
            fun s hs => ⟨hs, ⟨hθ.1.le, hθ.2⟩, ⟨hz.1.le, hz.2⟩⟩))
    have hI2 : (∫ q, dFθ q.1 q.2.1 q.2.2 ∂(μr.prod (μθ.prod μz))) = 0 := by
      rw [MeasureTheory.integral_prod (fun q : ℝ × ℝ × ℝ => dFθ q.1 q.2.1 q.2.2) hdFθInt]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hSubCont : ContinuousOn (fun p : ℝ × ℝ => dFθ r p.1 p.2)
          (Icc 0 (2 * Real.pi) ×ˢ Icc a c) :=
        hdFθCont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun p hp => ⟨⟨hr.1.le, hr.2⟩, hp⟩
      have hSubInt : Integrable (fun p : ℝ × ℝ => dFθ r p.1 p.2) (μθ.prod μz) := by
        dsimp only [μθ, μz]
        rw [Measure.prod_restrict]
        exact (hSubCont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [MeasureTheory.integral_prod_symm (fun p : ℝ × ℝ => dFθ r p.1 p.2) hSubInt]
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have hEqFTC : (∫ θ in (0 : ℝ)..(2 * Real.pi), dFθ r θ z) =
          Fθ r (2 * Real.pi) z - Fθ r 0 z :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (f := fun t => Fθ r t z) (f' := fun t => dFθ r t z) Real.two_pi_pos.le
          (fun t _ => (hDeriv_θ ⟨hε.trans hr.1, hr.2.trans_lt hR⟩).continuousAt.continuousWithinAt)
          (fun t _ => hDeriv_θ ⟨hε.trans hr.1, hr.2.trans_lt hR⟩)
          (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le Real.two_pi_pos.le]
            exact hSubCont.comp (continuous_id.prodMk continuous_const).continuousOn
              fun t ht => ⟨ht, ⟨hz.1.le, hz.2⟩⟩))
      have hPPer : P r (2 * Real.pi) z = P r 0 z := by
        ext i
        fin_cases i <;> simp [P, radialLiftPoint, wallParam, Real.cos_two_pi, Real.sin_two_pi]
      have hPer : Fθ r (2 * Real.pi) z = Fθ r 0 z := by
        simp [Fθ, hPPer, Real.sin_two_pi, Real.cos_two_pi]
      rw [hEqFTC, hPer, sub_self]
    have hI3 : (∫ q, dFz q.1 q.2.1 q.2.2 ∂(μr.prod (μθ.prod μz))) = 0 := by
      rw [MeasureTheory.integral_prod (fun q : ℝ × ℝ × ℝ => dFz q.1 q.2.1 q.2.2) hdFzInt]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hSubCont : ContinuousOn (fun p : ℝ × ℝ => dFz r p.1 p.2)
          (Icc 0 (2 * Real.pi) ×ˢ Icc a c) :=
        hdFzCont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun p hp => ⟨⟨hr.1.le, hr.2⟩, hp⟩
      have hSubInt : Integrable (fun p : ℝ × ℝ => dFz r p.1 p.2) (μθ.prod μz) := by
        dsimp only [μθ, μz]
        rw [Measure.prod_restrict]
        exact (hSubCont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [MeasureTheory.integral_prod (fun p : ℝ × ℝ => dFz r p.1 p.2) hSubInt]
      refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => ?_
      rw [← intervalIntegral.integral_of_le hac.le]
      have hEqFTC : (∫ z in a..c, dFz r θ z) = Fz r θ c - Fz r θ a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (f := fun t => Fz r θ t) (f' := fun t => dFz r θ t) hac.le
          (fun t _ => (hDeriv_z ⟨hε.trans hr.1, hr.2.trans_lt hR⟩).continuousAt.continuousWithinAt)
          (fun t _ => hDeriv_z ⟨hε.trans hr.1, hr.2.trans_lt hR⟩)
          (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le hac.le]
            exact hSubCont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun t ht => ⟨⟨hθ.1.le, hθ.2⟩, ht⟩))
      have haP : (P r θ a) 2 ∉ K := by simpa [P, radialLiftPoint, wallParam] using haK
      have hcP : (P r θ c) 2 ∉ K := by simpa [P, radialLiftPoint, wallParam] using hcK
      have hFa : Fz r θ a = 0 := by simp [Fz, hZero _ haP]
      have hFc : Fz r θ c = 0 := by simp [Fz, hZero _ hcP]
      rw [hEqFTC, hFa, hFc, sub_self]
    let gDiv (q : ℝ × ℝ × ℝ) := q.1 * b q.2.2 ^ 2 * divergenceOf (fderiv ℝ W (P q.1 q.2.1 q.2.2))
    have hgInt : Integrable gDiv (μr.prod (μθ.prod μz)) :=
      ((hdFrInt.add hdFθInt).add hdFzInt).congr (Eventually.of_forall fun q => hSumEq q.1 q.2.1 q.2.2)
    rw [hSwap3 gDiv hgInt]
    have hAdd1 : (∫ q, dFr q.1 q.2.1 q.2.2 ∂(μr.prod (μθ.prod μz))) +
        (∫ q, dFθ q.1 q.2.1 q.2.2 ∂(μr.prod (μθ.prod μz))) =
        ∫ q, (dFr q.1 q.2.1 q.2.2 + dFθ q.1 q.2.1 q.2.2) ∂(μr.prod (μθ.prod μz)) :=
      (integral_add hdFrInt hdFθInt).symm
    have hAdd2 : (∫ q, (dFr q.1 q.2.1 q.2.2 + dFθ q.1 q.2.1 q.2.2) ∂(μr.prod (μθ.prod μz))) +
        (∫ q, dFz q.1 q.2.1 q.2.2 ∂(μr.prod (μθ.prod μz))) =
        ∫ q, ((dFr q.1 q.2.1 q.2.2 + dFθ q.1 q.2.1 q.2.2) + dFz q.1 q.2.1 q.2.2) ∂(μr.prod (μθ.prod μz)) :=
      (integral_add (hdFrInt.add hdFθInt) hdFzInt).symm
    calc
      ∫ q, gDiv q ∂(μr.prod (μθ.prod μz))
        = ∫ q, ((dFr q.1 q.2.1 q.2.2 + dFθ q.1 q.2.1 q.2.2) + dFz q.1 q.2.1 q.2.2) ∂(μr.prod (μθ.prod μz)) :=
            integral_congr_ae (Eventually.of_forall fun q => (hSumEq q.1 q.2.1 q.2.2).symm)
      _ = _ := by rw [← hAdd2, ← hAdd1, hI1, hI2, hI3, add_zero, add_zero]
  let J := Icc a c
  let νBase := radialBaseMeasure b J
  let ν := νBase.prod unitRadialMeasure
  have hMP := measurePreserving_radialLift (hb.of_le (by norm_num)) hbPos (measurableSet_Icc : MeasurableSet J)
  let fDiv (x : Cartesian) : ℝ := divergenceOf (fderiv ℝ W x)
  have hfDivMap : Integrable (fDiv ∘ radialLift b) ν := by
    have hDivVol : Integrable fDiv (Measure.map (radialLift b) ν) := by
      rw [hMP.map_eq]
      exact hDivInt
    exact (integrable_map_measure hDivVol.aestronglyMeasurable hMP.measurable.aemeasurable).mp hDivVol
  have hIntEq : (∫ x in rampSlab b J, fDiv x) = ∫ q, fDiv (radialLift b q) ∂ν := by
    have hDivVol : Integrable fDiv (Measure.map (radialLift b) ν) := by
      rw [hMP.map_eq]
      exact hDivInt
    change ∫ x in volumeCut b J, fDiv x = _
    rw [← hMP.map_eq, integral_map hMP.measurable.aemeasurable hDivVol.aestronglyMeasurable]
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 4)
  let R (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 4)
  have hεPos (n : ℕ) : 0 < ε n := by positivity
  have hεR (n : ℕ) : ε n < R n := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hQuarter : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    dsimp only [ε, R]
    linarith
  have hRLt (n : ℕ) : R n < 1 := by
    have : 0 < 1 / ((n : ℝ) + 4) := by positivity
    dsimp only [R]
    linarith
  have hBoxMeasure (n : ℕ) :
      (∫ q : WallParameter × ℝ, (Ioc (ε n) (R n)).indicator (fun _ => (1 : ℝ)) q.2 *
        fDiv (radialLift b q) ∂ν) =
      ∫ z in Ioc a c, ∫ θ in Ioc 0 (2 * Real.pi), (Fr (R n) θ z - Fr (ε n) θ z) := by
    rw [← hSlabBoxIdentity (hεPos n) (hεR n) (hRLt n)]
    have hIndInt : Integrable (fun q : WallParameter × ℝ =>
        (Ioc (ε n) (R n)).indicator (fun _ => (1 : ℝ)) q.2 * fDiv (radialLift b q)) ν := by
      refine hfDivMap.norm.mono' ?_ (Eventually.of_forall fun q => ?_)
      · refine AEStronglyMeasurable.mul ?_ hfDivMap.aestronglyMeasurable
        exact (aemeasurable_const.indicator measurableSet_Ioc).comp_measurable measurable_snd
          |>.aestronglyMeasurable
      · by_cases hq : q.2 ∈ Ioc (ε n) (R n) <;> simp [hq]
    have : IsFiniteMeasure unitRadialMeasure := by
      refine ⟨?_⟩
      rw [unitRadialMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun r hr =>
        ENNReal.ofReal_le_one.mpr hr.2) ?_
      simp
    have : IsFiniteMeasure νBase := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb.continuous.continuousOn (s := J))
      have hSubFin : IsFiniteMeasure ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict J)) := by
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
          isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
        have : IsFiniteMeasure (volume.restrict J) :=
          isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
        infer_instance
      refine ⟨?_⟩
      dsimp only [νBase, radialBaseMeasure]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hBnd : (∫⁻ p : WallParameter, ENNReal.ofReal (b p.2 ^ 2)
          ∂((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict J))) ≤
          ∫⁻ _ : WallParameter, ENNReal.ofReal (C ^ 2)
            ∂((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict J)) := by
        refine lintegral_mono_ae ?_
        have hAe := (Measure.quasiMeasurePreserving_snd
            (μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) (ν := volume.restrict J)).ae
          (ae_restrict_mem (measurableSet_Icc : MeasurableSet J))
        filter_upwards [hAe] with p hp
        exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by
          simpa only [Real.norm_eq_abs] using (hC p.2 hp).trans (le_abs_self C)))
      refine lt_of_le_of_lt hBnd ?_
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    rw [MeasureTheory.integral_prod _ hIndInt]
    have hBaseEq : νBase =
        ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict J)).withDensity
          (fun p => ENNReal.ofReal (b p.2 ^ 2)) := rfl
    have hRadEq (p : WallParameter) :
        (∫ r, (Ioc (ε n) (R n)).indicator (fun _ => (1 : ℝ)) r * fDiv (radialLift b (p, r)) ∂unitRadialMeasure) =
          ∫ r in Ioc (ε n) (R n), r * fDiv (P r p.1 p.2) := by
      have hWd := integral_withDensity_eq_integral_toReal_smul
        (μ := volume.restrict (Ioc (0 : ℝ) 1)) (f := ENNReal.ofReal)
        measurable_id.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
        (g := fun r => (Ioc (ε n) (R n)).indicator (fun _ => (1 : ℝ)) r * fDiv (radialLift b (p, r)))
      rw [unitRadialMeasure, hWd]
      have hSubIoc : Ioc (ε n) (R n) ⊆ Ioc (0 : ℝ) 1 :=
        fun r hr => ⟨(hεPos n).trans hr.1, hr.2.trans (hRLt n).le⟩
      rw [← integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)),
        ← integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc (ε n) (R n)))]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      by_cases hMem : r ∈ Ioc (ε n) (R n)
      · rw [indicator_of_mem (hSubIoc hMem), indicator_of_mem hMem, indicator_of_mem hMem,
          ENNReal.toReal_ofReal ((hSubIoc hMem).1.le), smul_eq_mul, one_mul]
        rfl
      · by_cases hMem0 : r ∈ Ioc (0 : ℝ) 1 <;> simp [hMem, hMem0]
    simp_rw [hRadEq]
    rw [hBaseEq, integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun p : WallParameter => ENNReal.ofReal (b p.2 ^ 2)) from
        ((hb.continuous.comp continuous_snd).pow 2).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hSubFin : IsFiniteMeasure ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict J)) := by
      have : IsFiniteMeasure (volume.restrict (Ioc 0 (2 * Real.pi))) :=
        isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      have : IsFiniteMeasure (volume.restrict J) :=
        isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
      infer_instance
    have hContBase : ContinuousOn (fun q : ℝ × ℝ × ℝ =>
        q.1 * b q.2.2 ^ 2 * fDiv (P q.1 q.2.1 q.2.2))
        (Icc (ε n) (R n) ×ˢ (Icc 0 (2 * Real.pi) ×ˢ J)) := by
      have hMaps : MapsTo (fun q : ℝ × ℝ × ℝ => P q.1 q.2.1 q.2.2)
          (Icc (ε n) (R n) ×ˢ (Icc 0 (2 * Real.pi) ×ˢ J)) (graphTube b) :=
        fun q hq => radialLiftPoint_mem_graphTube hbPos ⟨(hεPos n).trans_le hq.1.1, hq.1.2.trans_lt (hRLt n)⟩
      have hFD : ContinuousOn (fun q : ℝ × ℝ × ℝ => fderiv ℝ W (P q.1 q.2.1 q.2.2))
          (Icc (ε n) (R n) ×ˢ (Icc 0 (2 * Real.pi) ×ˢ J)) :=
        hWFDeriv.comp hPCont.continuousOn hMaps
      have hDivCont : ContinuousOn (fun q : ℝ × ℝ × ℝ => fDiv (P q.1 q.2.1 q.2.2))
          (Icc (ε n) (R n) ×ˢ (Icc 0 (2 * Real.pi) ×ˢ J)) := by
        dsimp only [fDiv, divergenceOf]
        exact continuousOn_finsetSum Finset.univ fun i _ =>
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i 1)).continuous.comp_continuousOn
              hFD)
      exact (continuous_fst.continuousOn.mul ((hb.continuous.comp continuous_snd.snd).continuousOn.pow 2)).mul
        hDivCont
    have hInt3 : Integrable (fun q : ℝ × ℝ × ℝ => q.1 * b q.2.2 ^ 2 * fDiv (P q.1 q.2.1 q.2.2))
        ((volume.restrict (Ioc (ε n) (R n))).prod
          ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict J))) := by
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact (hContBase.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
        (prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Subset.rfl))
    have hBaseInt : Integrable (fun p : WallParameter =>
        (ENNReal.ofReal (b p.2 ^ 2)).toReal • ∫ r in Ioc (ε n) (R n), r * fDiv (P r p.1 p.2))
        ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict J)) := by
      refine hInt3.integral_prod_right.congr (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      ring
    rw [MeasureTheory.integral_prod_symm
      (fun p : WallParameter => (ENNReal.ofReal (b p.2 ^ 2)).toReal •
        ∫ r in Ioc (ε n) (R n), r * fDiv (P r p.1 p.2)) hBaseInt,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm]
    refine setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    ring
  have hLHS : Tendsto (fun n : ℕ =>
      ∫ q : WallParameter × ℝ, (Ioc (ε n) (R n)).indicator (fun _ => (1 : ℝ)) q.2 *
        fDiv (radialLift b q) ∂ν) atTop (𝓝 (∫ x in rampSlab b J, fDiv x)) := by
    rw [hIntEq]
    refine tendsto_integral_of_dominated_convergence (fun q => ‖fDiv (radialLift b q)‖)
      (fun n => AEStronglyMeasurable.mul
        (((aemeasurable_const.indicator measurableSet_Ioc).comp_measurable measurable_snd).aestronglyMeasurable)
        hfDivMap.aestronglyMeasurable)
      hfDivMap.norm
      (fun n => Eventually.of_forall fun q => by
        by_cases hq : q.2 ∈ Ioc (ε n) (R n) <;> simp [hq])
      ?_
    have hRadAE : ∀ᵐ r ∂unitRadialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
      rw [unitRadialMeasure]
      refine (ae_withDensity_iff measurable_id.ennreal_ofReal).mpr ?_
      have hAeNot1 : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) 1)), r ≠ 1 := by
        rw [ae_iff]
        have hSet : {r : ℝ | ¬ r ≠ 1} = {(1 : ℝ)} := by ext r; simp
        rw [hSet, Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]
        exact measure_mono_null inter_subset_left (measure_singleton (1 : ℝ))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hAeNot1] with r hr hr1 _
      exact ⟨hr.1, lt_of_le_of_ne hr.2 hr1⟩
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hRadAE] with q hq
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hq.1
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (sub_pos.mpr hq.2)
    refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn => ?_
    have hn1 : (1 : ℝ) / ((n : ℝ) + 4) < q.2 := by
      calc
        (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / ((N₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by linarith only [show (N₁ : ℝ) ≤ n from by exact_mod_cast le_trans (le_max_left N₁ N₂) hn])
        _ < q.2 := hN₁
    have hn2 : (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 - q.2 := by
      calc
        (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / ((N₂ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by linarith only [show (N₂ : ℝ) ≤ n from by exact_mod_cast le_trans (le_max_right N₁ N₂) hn])
        _ ≤ 1 - q.2 := hN₂.le
    have hMem : q.2 ∈ Ioc (ε n) (R n) := ⟨hn1, by dsimp [R]; linarith⟩
    simp [hMem]
  have hClosedBox : IsCompact ((Icc (0 : ℝ) 1) ×ˢ (Icc 0 (2 * Real.pi) ×ˢ J)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hClosedImg : MapsTo (fun q : ℝ × ℝ × ℝ => P q.1 q.2.1 q.2.2)
      (Icc 0 1 ×ˢ (Icc 0 (2 * Real.pi) ×ˢ J)) (closure (graphTube b)) :=
    fun q hq => radialLiftPoint_mem_closure hb.continuous hbPos hq.1
  have hWUnif : ContinuousOn (fun q : ℝ × ℝ × ℝ => W (P q.1 q.2.1 q.2.2))
      (Icc 0 1 ×ˢ (Icc 0 (2 * Real.pi) ×ˢ J)) :=
    hWClosed.comp hPCont.continuousOn hClosedImg
  obtain ⟨CW, hCW⟩ := hClosedBox.exists_bound_of_continuousOn hWUnif
  obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb.continuous.continuousOn (s := J))
  obtain ⟨CBp, hCBp⟩ := isCompact_Icc.exists_bound_of_continuousOn (hDiffCont.continuousOn (s := J))
  let Bnd : ℝ := max CW 0 * (max CB 0 * (2 + max CBp 0))
  have hFrLe (r θ z : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hz : z ∈ J) :
      |Fr r θ z| ≤ r * Bnd := by
    have hW := hCW (r, θ, z) ⟨hr, hθ, hz⟩
    have h0 : |W (P r θ z) 0| ≤ max CW 0 := (PiLp.norm_apply_le _ 0).trans (hW.trans (le_max_left _ _))
    have h1 : |W (P r θ z) 1| ≤ max CW 0 := (PiLp.norm_apply_le _ 1).trans (hW.trans (le_max_left _ _))
    have h2 : |W (P r θ z) 2| ≤ max CW 0 := (PiLp.norm_apply_le _ 2).trans (hW.trans (le_max_left _ _))
    have hbB : |b z| ≤ max CB 0 := (hCB z hz).trans (le_max_left _ _)
    have hbpB : |deriv b z| ≤ max CBp 0 := (hCBp z hz).trans (le_max_left _ _)
    have hInner : |W (P r θ z) 0 * Real.cos θ + W (P r θ z) 1 * Real.sin θ -
        r * deriv b z * W (P r θ z) 2| ≤ max CW 0 * (2 + max CBp 0) := by
      calc
        _ ≤ |W (P r θ z) 0 * Real.cos θ| + |W (P r θ z) 1 * Real.sin θ| +
              |r * deriv b z * W (P r θ z) 2| := by
            linarith only [abs_sub (W (P r θ z) 0 * Real.cos θ + W (P r θ z) 1 * Real.sin θ)
                (r * deriv b z * W (P r θ z) 2),
              abs_add_le (W (P r θ z) 0 * Real.cos θ) (W (P r θ z) 1 * Real.sin θ)]
        _ = |W (P r θ z) 0| * |Real.cos θ| + |W (P r θ z) 1| * |Real.sin θ| +
              |r| * |deriv b z| * |W (P r θ z) 2| := by simp [abs_mul]
        _ ≤ max CW 0 * 1 + max CW 0 * 1 + 1 * max CBp 0 * max CW 0 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
            · rw [abs_of_nonneg hr.1]; exact hr.2
        _ = _ := by ring
    dsimp only [Fr]
    rw [abs_mul, abs_mul, abs_of_nonneg hr.1]
    have hProd : |b z| * |W (P r θ z) 0 * Real.cos θ + W (P r θ z) 1 * Real.sin θ -
        r * deriv b z * W (P r θ z) 2| ≤ max CB 0 * (max CW 0 * (2 + max CBp 0)) :=
      mul_le_mul hbB hInner (abs_nonneg _) (le_max_right _ _)
    calc
      r * |b z| * |W (P r θ z) 0 * Real.cos θ + W (P r θ z) 1 * Real.sin θ -
          r * deriv b z * W (P r θ z) 2|
        = r * (|b z| * |W (P r θ z) 0 * Real.cos θ + W (P r θ z) 1 * Real.sin θ -
            r * deriv b z * W (P r θ z) 2|) := by ring
      _ ≤ r * (max CB 0 * (max CW 0 * (2 + max CBp 0))) := mul_le_mul_of_nonneg_left hProd hr.1
      _ = r * Bnd := by dsimp [Bnd]; ring
  have hFrContOn (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ContinuousOn (fun p : ℝ × ℝ => Fr r p.1 p.2) (Icc 0 (2 * Real.pi) ×ˢ J) := by
    have hMaps : MapsTo (fun p : ℝ × ℝ => (r, p.1, p.2))
        (Icc 0 (2 * Real.pi) ×ˢ J) (Icc 0 1 ×ˢ (Icc 0 (2 * Real.pi) ×ˢ J)) :=
      fun p hp => ⟨hr, hp⟩
    have hW1 := hWUnif.comp (continuous_const.prodMk continuous_id).continuousOn hMaps
    have hb1 : ContinuousOn (fun p : ℝ × ℝ => b p.2) (Icc 0 (2 * Real.pi) ×ˢ J) :=
      (hb.continuous.comp continuous_snd).continuousOn
    have hbp1 : ContinuousOn (fun p : ℝ × ℝ => deriv b p.2) (Icc 0 (2 * Real.pi) ×ˢ J) :=
      (hDiffCont.comp continuous_snd).continuousOn
    have hcs1 : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.1) (Icc 0 (2 * Real.pi) ×ˢ J) :=
      (Real.continuous_cos.comp continuous_fst).continuousOn
    have hsn1 : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.1) (Icc 0 (2 * Real.pi) ×ˢ J) :=
      (Real.continuous_sin.comp continuous_fst).continuousOn
    exact (continuousOn_const.mul hb1).mul
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn hW1).mul hcs1).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn hW1).mul hsn1) |>.sub
        ((continuousOn_const.mul hbp1).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hW1)))
  have hRHS : Tendsto (fun n : ℕ =>
      ∫ z in Ioc a c, ∫ θ in Ioc 0 (2 * Real.pi), (Fr (R n) θ z - Fr (ε n) θ z)) atTop
      (𝓝 (∫ z in Ioc a c, ∫ θ in Ioc 0 (2 * Real.pi), Fr 1 θ z)) := by
    let μ2 := (volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc a c))
    have : IsFiniteMeasure (volume.restrict (Ioc 0 (2 * Real.pi))) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (Ioc a c)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have hIntDiff (n : ℕ) : Integrable (fun p : ℝ × ℝ => Fr (R n) p.1 p.2 - Fr (ε n) p.1 p.2) μ2 := by
      have hCont := (hFrContOn (R n) ⟨by linarith [hεPos n, hεR n], (hRLt n).le⟩).sub
        (hFrContOn (ε n) ⟨(hεPos n).le, ((hεR n).trans (hRLt n)).le⟩)
      dsimp only [μ2]
      rw [Measure.prod_restrict]
      exact (hCont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hPack (n : ℕ) :
        (∫ z in Ioc a c, ∫ θ in Ioc 0 (2 * Real.pi), (Fr (R n) θ z - Fr (ε n) θ z)) =
          ∫ p : ℝ × ℝ, (Fr (R n) p.1 p.2 - Fr (ε n) p.1 p.2) ∂μ2 :=
      (MeasureTheory.integral_prod_symm
        (fun p : ℝ × ℝ => Fr (R n) p.1 p.2 - Fr (ε n) p.1 p.2) (hIntDiff n)).symm
    have hInt1 : Integrable (fun p : ℝ × ℝ => Fr 1 p.1 p.2) μ2 := by
      dsimp only [μ2]
      rw [Measure.prod_restrict]
      exact ((hFrContOn 1 ⟨zero_le_one, le_rfl⟩).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hPack1 : (∫ z in Ioc a c, ∫ θ in Ioc 0 (2 * Real.pi), Fr 1 θ z) =
        ∫ p : ℝ × ℝ, Fr 1 p.1 p.2 ∂μ2 :=
      (MeasureTheory.integral_prod_symm (fun p : ℝ × ℝ => Fr 1 p.1 p.2) hInt1).symm
    simp_rw [hPack]
    rw [hPack1]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * Bnd)
      (fun n => (hIntDiff n).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      have hAe : ∀ᵐ p : ℝ × ℝ ∂μ2, p ∈ Ioc 0 (2 * Real.pi) ×ˢ Ioc a c := by
        dsimp only [μ2]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hAe] with p hp
      have hR1 := hFrLe (R n) p.1 p.2 ⟨by linarith [hεPos n, hεR n], (hRLt n).le⟩
        ⟨hp.1.1.le, hp.1.2⟩ ⟨hp.2.1.le, hp.2.2⟩
      have hE1 := hFrLe (ε n) p.1 p.2 ⟨(hεPos n).le, ((hεR n).trans (hRLt n)).le⟩
        ⟨hp.1.1.le, hp.1.2⟩ ⟨hp.2.1.le, hp.2.2⟩
      rw [Real.norm_eq_abs]
      have hB0 : 0 ≤ Bnd := by dsimp [Bnd]; positivity
      calc
        |Fr (R n) p.1 p.2 - Fr (ε n) p.1 p.2| ≤ |Fr (R n) p.1 p.2| + |Fr (ε n) p.1 p.2| := abs_sub _ _
        _ ≤ R n * Bnd + ε n * Bnd := add_le_add hR1 hE1
        _ ≤ 1 * Bnd + 1 * Bnd := by
            gcongr
            · exact (hRLt n).le
            · exact ((hεR n).trans (hRLt n)).le
        _ = 2 * Bnd := by ring
    · have hAe : ∀ᵐ p : ℝ × ℝ ∂μ2, p ∈ Ioc 0 (2 * Real.pi) ×ˢ Ioc a c := by
        dsimp only [μ2]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hAe] with p hp
      have hLimInv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)).congr fun n => by
          simp only [Function.comp_apply, one_div]
          push_cast
          congr 1
          ring
      have hLimR : Tendsto R atTop (𝓝 1) := by
        simpa only [R, sub_zero] using tendsto_const_nhds.sub hLimInv
      have hP1 : Tendsto (fun n : ℕ => P (R n) p.1 p.2) atTop (𝓝 (P 1 p.1 p.2)) :=
        hPCont.continuousAt.tendsto.comp (hLimR.prodMk_nhds tendsto_const_nhds)
      have hWLim : Tendsto (fun n : ℕ => W (P (R n) p.1 p.2)) atTop (𝓝 (W (P 1 p.1 p.2))) := by
        refine (hWClosed (P 1 p.1 p.2) (radialLiftPoint_mem_closure hb.continuous hbPos
          ⟨zero_le_one, le_rfl⟩)).tendsto.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hP1, Eventually.of_forall fun n => ?_⟩
        exact radialLiftPoint_mem_closure hb.continuous hbPos
          ⟨by linarith [hεPos n, hεR n], (hRLt n).le⟩
      have hFrR : Tendsto (fun n : ℕ => Fr (R n) p.1 p.2) atTop (𝓝 (Fr 1 p.1 p.2)) := by
        dsimp only [Fr]
        have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.tendsto _ |>.comp hWLim
        have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto _ |>.comp hWLim
        have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto _ |>.comp hWLim
        exact (hLimR.mul tendsto_const_nhds).mul
          (((h0.mul tendsto_const_nhds).add (h1.mul tendsto_const_nhds)).sub
            ((hLimR.mul tendsto_const_nhds).mul h2))
      have hFrE : Tendsto (fun n : ℕ => Fr (ε n) p.1 p.2) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        have hB0 : 0 ≤ Bnd := by dsimp [Bnd]; positivity
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hLimInv (η / (Bnd + 1)) (by positivity)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero]
        have hE1 := hFrLe (ε n) p.1 p.2 ⟨(hεPos n).le, ((hεR n).trans (hRLt n)).le⟩
          ⟨hp.1.1.le, hp.1.2⟩ ⟨hp.2.1.le, hp.2.2⟩
        have hEN : ε n < η / (Bnd + 1) := by
          simpa only [ε, Real.dist_eq, sub_zero, abs_of_pos (hεPos n)] using hN n hn
        calc
          |Fr (ε n) p.1 p.2| ≤ ε n * Bnd := hE1
          _ ≤ ε n * (Bnd + 1) := by gcongr; linarith
          _ < (η / (Bnd + 1)) * (Bnd + 1) := mul_lt_mul_of_pos_right hEN (by positivity)
          _ = η := div_mul_cancel₀ _ (by positivity)
      simpa only [sub_zero] using hFrR.sub hFrE
  have hFinalEq : (∫ x in rampSlab b J, fDiv x) =
      ∫ z in Ioc a c, ∫ θ in Ioc 0 (2 * Real.pi), Fr 1 θ z :=
    tendsto_nhds_unique (hLHS.congr fun n => hBoxMeasure n) hRHS
  rw [hFinalEq]
  have hWallExpr (θ z : ℝ) :
      Fr 1 θ z = b z * normalFactor b z * ⟪wallNormal b θ z, W (wallParam b θ z)⟫_ℝ := by
    have hNF : normalFactor b z ≠ 0 := (normalFactor_pos b z).ne'
    have hP1 : P 1 θ z = wallParam b θ z := by
      ext i
      fin_cases i <;> simp [P, radialLiftPoint, wallParam]
    have h0 : wallNormal b θ z 0 = Real.cos θ / normalFactor b z := rfl
    have h1 : wallNormal b θ z 1 = Real.sin θ / normalFactor b z := rfl
    have h2 : wallNormal b θ z 2 = -deriv b z / normalFactor b z := rfl
    dsimp only [Fr]
    rw [hP1, one_mul, one_mul]
    simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, h0, h1, h2]
    field_simp [hNF]
    ring
  have hCompl0 : ∀ z ∉ Ioc a c,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        b z * normalFactor b z * ⟪wallNormal b θ z, W (wallParam b θ z)⟫_ℝ) = 0 := by
    intro z hz
    have hzK : z ∉ K := fun hzk => hz ⟨(hKSub hzk).1, (hKSub hzk).2.le⟩
    have hWz (θ : ℝ) : W (wallParam b θ z) = 0 :=
      hZero (wallParam b θ z) (by simpa [wallParam] using hzK)
    simp [hWz]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hCompl0]
  refine setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact setIntegral_congr_fun measurableSet_Ioc fun θ _ => hWallExpr θ z

set_option maxHeartbeats 500000 in
theorem window_weak_stokes_identity {L : ℝ} [Fact (0 < L)] (S : Slice L)
    {Z ρ c M : ℝ} (hρ : 0 < ρ) (hM : 0 < M)
    {ψ : Cartesian → Cartesian} (hψ : ContDiff ℝ 1 ψ)
    (hSupp : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (-(M / 2)) (M / 2) ∧ ∀ x, x 2 ∉ K → ψ x = 0) :
    let b := radiusFrame (liftCircle L S.h) Z ρ
    let p := windowPressure S Z ρ
    let A := windowGradient S Z ρ
    (∫ x in rampSlab b (Icc (-(M / 2)) (M / 2)),
      frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ ψ x)) =
      -capillaryWallPairing b ψ := by
  intro b p A
  obtain ⟨K, hK, hKSub, hZero⟩ := hSupp
  have hReg := window_fields_regularity (Z := Z) (c := c) S hρ
  rcases hReg with ⟨hb4, hbPos, hu2, _, hp1, hpC, hAC, hDerivOpen, _, _, _⟩
  let St (x : Cartesian) : Cartesian →L[ℝ] Cartesian := stress 1 (p x) (A x)
  let W (x : Cartesian) : Cartesian := St x (ψ x)
  have hStCont : ContinuousOn St (closure (graphTube b)) := by
    have hpL : ContinuousOn (fun x => (-p x) • ContinuousLinearMap.id ℝ Cartesian) (closure (graphTube b)) :=
      hpC.neg.smul continuousOn_const
    let Adj : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Cartesian) (F := Cartesian)).toContinuousLinearEquiv.toContinuousLinearMap
    let StrainOp : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      (2 : ℝ) • ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + Adj))
    have hStrainL : ContinuousOn (fun x => StrainOp (A x)) (closure (graphTube b)) :=
      StrainOp.continuous.comp_continuousOn hAC
    refine (hpL.add hStrainL).congr fun x _ => ?_
    ext v i
    simp [St, stress, strain, StrainOp, Adj]
  have hWClosed : ContinuousOn W (closure (graphTube b)) := hStCont.clm_apply hψ.continuous.continuousOn
  have hStDiff {x : Cartesian} (hx : x ∈ graphTube b) : ContDiffAt ℝ 1 St x := by
    have hOpen : IsOpen (graphTube b) := isOpen_graphTube hb4.continuous
    have hpAt : ContDiffAt ℝ 1 p x := hp1.contDiffAt (hOpen.mem_nhds hx)
    have hAAt : ContDiffAt ℝ 1 A x := by
      have huAt : ContDiffAt ℝ 2 (windowVelocity S.v Z ρ c) x := hu2.contDiffAt (hOpen.mem_nhds hx)
      have hNear : A =ᶠ[𝓝 x] fderiv ℝ (windowVelocity S.v Z ρ c) := by
        filter_upwards [hOpen.mem_nhds hx] with y hy
        exact (hDerivOpen y hy).1.symm
      exact (huAt.fderiv_right (by norm_num)).congr_of_eventuallyEq hNear
    have h1 : ContDiffAt ℝ 1 (fun y => (-p y) • ContinuousLinearMap.id ℝ Cartesian) x :=
      hpAt.neg.smul contDiffAt_const
    let Adj : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Cartesian) (F := Cartesian)).toContinuousLinearEquiv.toContinuousLinearMap
    let StrainOp : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      (2 : ℝ) • ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + Adj))
    have h2 : ContDiffAt ℝ 1 (fun y => StrainOp (A y)) x := StrainOp.contDiff.contDiffAt.comp x hAAt
    refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    ext v i
    simp [St, stress, strain, StrainOp, Adj]
  have hWOpen : ∀ x ∈ graphTube b, DifferentiableAt ℝ W x := fun x hx =>
    (hStDiff hx).differentiableAt (by simp) |>.clm_apply (hψ.differentiable (by simp) x)
  have hWFDeriv : ContinuousOn (fderiv ℝ W) (graphTube b) := by
    have hW1 : ContDiffOn ℝ 1 W (graphTube b) :=
      fun x hx => ((hStDiff hx).clm_apply hψ.contDiffAt).contDiffWithinAt
    have hOpenGraph := isOpen_graphTube hb4.continuous
    exact (hW1.continuousOn_fderivWithin hOpenGraph.uniqueDiffOn le_rfl).congr fun x hx =>
      (fderivWithin_of_isOpen hOpenGraph hx).symm
  have hDivMatch (x : Cartesian) (hx : x ∈ graphTube b) :
      divergenceOf (fderiv ℝ W x) = frobeniusPairing (St x) (fderiv ℝ ψ x) := by
    have hStD : DifferentiableAt ℝ St x := (hStDiff hx).differentiableAt (by simp)
    have hψD : DifferentiableAt ℝ ψ x := hψ.differentiable (by simp) x
    have hColD (j : Fin 3) : DifferentiableAt ℝ (fun y => St y (EuclideanSpace.single j 1)) x :=
      hStD.clm_apply (differentiableAt_const _)
    have hψCoordD (j : Fin 3) : DifferentiableAt ℝ (fun y => ψ y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hψD
    have hWSum : W = fun y => ∑ j : Fin 3, ψ y j • St y (EuclideanSpace.single j 1) := by
      funext y
      have hDecomp : ψ y = ∑ j : Fin 3, ψ y j • EuclideanSpace.single j (1 : ℝ) := by
        simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (ψ y)).symm
      calc
        St y (ψ y) = St y (∑ j : Fin 3, ψ y j • EuclideanSpace.single j (1 : ℝ)) :=
          congrArg (St y) hDecomp
        _ = _ := by simp only [map_sum, map_smul]
    have hFDerivSum : fderiv ℝ W x = ∑ j : Fin 3,
        ((fderiv ℝ (fun y => ψ y j) x).smulRight (St x (EuclideanSpace.single j 1)) +
          ψ x j • fderiv ℝ (fun y => St y (EuclideanSpace.single j 1)) x) := by
      have hTerm (j : Fin 3) : HasFDerivAt (fun y => ψ y j • St y (EuclideanSpace.single j 1))
          ((fderiv ℝ (fun y => ψ y j) x).smulRight (St x (EuclideanSpace.single j 1)) +
            ψ x j • fderiv ℝ (fun y => St y (EuclideanSpace.single j 1)) x) x := by
        rw [add_comm]
        exact (hψCoordD j).hasFDerivAt.fun_smul (hColD j).hasFDerivAt
      have hAll := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hTerm j
      rw [← hWSum] at hAll
      exact hAll.fderiv
    rw [hFDerivSum]
    have hDivZero (j : Fin 3) :
        divergenceOf (fderiv ℝ (fun y => St y (EuclideanSpace.single j 1)) x) = 0 :=
      window_stress_divergence_free S hρ x hx j
    change ∑ i : Fin 3, (∑ j : Fin 3,
        ((fderiv ℝ (fun y => ψ y j) x) (EuclideanSpace.single i 1) * St x (EuclideanSpace.single j 1) i +
          ψ x j * fderiv ℝ (fun y => St y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) i)) =
      ∑ i : Fin 3, ⟪St x (EuclideanSpace.single i 1), fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ
    simp_rw [Finset.sum_add_distrib]
    have hZeroTerm : (∑ i : Fin 3, ∑ j : Fin 3,
        ψ x j * fderiv ℝ (fun y => St y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) i) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by
        rw [← Finset.mul_sum]
        have hDJ : (∑ i : Fin 3, fderiv ℝ (fun y => St y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1) i) = 0 := hDivZero j
        rw [hDJ, mul_zero]
    rw [hZeroTerm, add_zero]
    simp_rw [PiLp.inner_apply, Real.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hCoord : fderiv ℝ (fun y => ψ y j) x (EuclideanSpace.single i 1) =
        fderiv ℝ ψ x (EuclideanSpace.single i 1) j := by
      have hD := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hψD.hasFDerivAt
      exact congrArg (fun L : Cartesian →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hD.fderiv
    rw [hCoord, window_stress_symmetry i j, mul_comm]
  have hPairCont : ContinuousOn (fun x => frobeniusPairing (St x) (fderiv ℝ ψ x))
      (closure (graphTube b)) := by
    dsimp only [frobeniusPairing]
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    exact ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i 1)).continuous.comp_continuousOn hStCont).inner
      ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i 1)).continuous.comp
        (hψ.continuous_fderiv (by simp))).continuousOn
  have hSlabCompact : IsCompact (closure (rampSlab b (Icc (-(M / 2)) (M / 2)))) := by
    obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hb4.continuous.continuousOn (s := Icc (-(M / 2)) (M / 2)))
    have hSubBall : rampSlab b (Icc (-(M / 2)) (M / 2)) ⊆
        Metric.closedBall (0 : Cartesian) (max CB 0 + M / 2 + 1) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hSq : ‖x‖ ^ 2 = ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 + (x 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_three, Fin.sum_univ_two]
      have hxT : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ max CB 0 :=
        (le_of_lt hx.2).trans ((Real.le_norm_self _).trans (hCB (x 2) hx.1) |>.trans (le_max_left _ _))
      have hxA : |x 2| ≤ M / 2 := abs_le.mpr hx.1
      have hN1 : 0 ≤ max CB 0 := le_max_right _ _
      have hN2 : 0 ≤ M / 2 := by linarith only [hM]
      nlinarith [sq_nonneg ‖x‖, norm_nonneg x,
        (sq_le_sq₀ (norm_nonneg _) hN1).2 hxT, (sq_le_sq₀ (abs_nonneg (x 2)) hN2).2 hxA,
        sq_abs (x 2)]
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (Metric.isClosed_closedBall.closure_subset_iff.mpr hSubBall)
  have hSlabSub : rampSlab b (Icc (-(M / 2)) (M / 2)) ⊆ graphTube b := fun _ hx => hx.2
  have hPairInt : IntegrableOn (fun x => frobeniusPairing (St x) (fderiv ℝ ψ x))
      (rampSlab b (Icc (-(M / 2)) (M / 2))) :=
    (hPairCont.mono (closure_mono hSlabSub)).integrableOn_compact
      hSlabCompact |>.mono_set subset_closure
  have hDivInt : IntegrableOn (fun x => divergenceOf (fderiv ℝ W x))
      (rampSlab b (Icc (-(M / 2)) (M / 2))) :=
    hPairInt.congr_fun (fun x hx => (hDivMatch x (hSlabSub hx)).symm)
      (measurableSet_rampSlab hb4.continuous.measurable measurableSet_Icc)
  have hLHS : (∫ x in rampSlab b (Icc (-(M / 2)) (M / 2)),
        frobeniusPairing (St x) (fderiv ℝ ψ x)) =
      ∫ x in rampSlab b (Icc (-(M / 2)) (M / 2)), divergenceOf (fderiv ℝ W x) :=
    setIntegral_congr_fun (measurableSet_rampSlab hb4.continuous.measurable measurableSet_Icc)
      fun x hx => (hDivMatch x (hSlabSub hx)).symm
  have hWSupp : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (-(M / 2)) (M / 2) ∧ ∀ x, x 2 ∉ K → W x = 0 :=
    ⟨K, hK, hKSub, fun x hx => by dsimp only [W]; rw [hZero x hx, map_zero]⟩
  have hDivWall := integral_rampSlab_divergenceOf_eq_wall (hb4.of_le (by norm_num)) hbPos
    (by linarith only [hM] : -(M / 2) < M / 2) hWOpen hWFDeriv hWClosed hWSupp hDivInt
  rw [hLHS, hDivWall]
  have hIntegrand (θ z : ℝ) :
      b z * normalFactor b z * ⟪wallNormal b θ z, W (wallParam b θ z)⟫_ℝ =
        -(graphCurvature b z * ⟪wallNormal b θ z, ψ (wallParam b θ z)⟫_ℝ * (b z * normalFactor b z)) := by
    have hInner : ⟪wallNormal b θ z, St (wallParam b θ z) (ψ (wallParam b θ z))⟫_ℝ =
        ⟪St (wallParam b θ z) (wallNormal b θ z), ψ (wallParam b θ z)⟫_ℝ :=
      (stress_symmetric _ _ _ _).symm
    have hTr := window_wall_traction (Z := Z) S hρ θ z
    change St (wallParam b θ z) (wallNormal b θ z) = (-graphCurvature b z) • wallNormal b θ z at hTr
    change b z * normalFactor b z * ⟪wallNormal b θ z, St (wallParam b θ z) (ψ (wallParam b θ z))⟫_ℝ = _
    rw [hInner, hTr, real_inner_smul_left]
    ring
  calc
    (∫ z, ∫ θ in (0 : ℝ)..(2 * Real.pi), b z * normalFactor b z * ⟪wallNormal b θ z, W (wallParam b θ z)⟫_ℝ)
      = ∫ z, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          -(graphCurvature b z * ⟪wallNormal b θ z, ψ (wallParam b θ z)⟫_ℝ * (b z * normalFactor b z)) := by
        congr 1
        ext z
        exact intervalIntegral.integral_congr fun θ _ => hIntegrand θ z
    _ = -capillaryWallPairing b ψ := by
        simp_rw [intervalIntegral.integral_neg]
        exact integral_neg (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          graphCurvature b z * ⟪wallNormal b θ z, ψ (wallParam b θ z)⟫_ℝ * (b z * normalFactor b z))

theorem window_axialForce_eq {L : ℝ} [Fact (0 < L)] (S : Slice L)
    {Z ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    let b := radiusFrame (liftCircle L S.h) Z ρ
    let p := windowPressure S Z ρ
    let A := windowGradient S Z ρ
    totalAxialForce b p A z = Real.pi * (S.tension / ρ) ∧
      IntegrableOn (fun y => stressColumn p A (sectionPoint y z) 2) (Metric.ball 0 (b z)) := by
  intro b p A
  have hReg := window_fields_regularity (Z := Z) (c := 0) S hρ
  rcases hReg with ⟨hb4, hbPos, _, _, _, hpC, hAC, _, _, _, _⟩
  let F := dilation (EuclideanSpace.single (2 : Fin 3) Z) ρ hρ.ne'
  have hContSection : ContinuousOn (fun y : Transverse => stressColumn p A (sectionPoint y z) 2)
      (Metric.closedBall 0 (b z)) := by
    have hMaps : MapsTo (fun y : Transverse => sectionPoint y z)
        (Metric.closedBall 0 (b z)) (closure (graphTube b)) := by
      intro y hy
      rw [closure_graphTube_eq hb4.continuous hbPos]
      have hT : (WithLp.toLp 2 ![sectionPoint y z 0, sectionPoint y z 1] : Transverse) = y := by
        ext i; fin_cases i <;> rfl
      change ‖(WithLp.toLp 2 ![sectionPoint y z 0, sectionPoint y z 1] : Transverse)‖ ≤ b z
      rw [hT]
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hSecCont : Continuous (fun y : Transverse => sectionPoint y z) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      · exact continuous_const
    have hP := hpC.comp hSecCont.continuousOn hMaps
    have hA := hAC.comp hSecCont.continuousOn hMaps
    have hStSec : ContinuousOn (fun y => stress 1 (p (sectionPoint y z)) (A (sectionPoint y z)))
        (Metric.closedBall 0 (b z)) := by
      have hpL : ContinuousOn (fun y => (-p (sectionPoint y z)) • ContinuousLinearMap.id ℝ Cartesian)
          (Metric.closedBall 0 (b z)) := hP.neg.smul continuousOn_const
      let Adj : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
        (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Cartesian) (F := Cartesian)).toContinuousLinearEquiv.toContinuousLinearMap
      let StrainOp : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
        (2 : ℝ) • ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + Adj))
      have hAL : ContinuousOn (fun y => StrainOp (A (sectionPoint y z))) (Metric.closedBall 0 (b z)) :=
        StrainOp.continuous.comp_continuousOn hA
      refine (hpL.add hAL).congr fun y _ => ?_
      ext v i
      simp [stress, strain, StrainOp, Adj]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1)).continuous.comp_continuousOn hStSec)
  have hInt : IntegrableOn (fun y => stressColumn p A (sectionPoint y z) 2) (Metric.ball 0 (b z)) :=
    (hContSection.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  refine ⟨?_, hInt⟩
  have hScale :
      diskStressFlux b p A z =
        ρ⁻¹ * axialSectionIntegral S.h (axialStressColumn 1 S.h S.v S.p) (Z + ρ * z) := by
    let g (w : Transverse) : ℝ :=
      axialStressColumn 1 S.h S.v S.p (sectionPoint w (Z + ρ * z)) 2
    have hPoint (y : Transverse) :
        stressColumn p A (sectionPoint y z) 2 = ρ * g (ρ • y) := by
      have hFSec : F (sectionPoint y z) = sectionPoint (ρ • y) (Z + ρ * z) := by
        ext i
        (fin_cases i <;> simp [F, dilation_apply, sectionPoint, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]); ring
      change stress 1 (p (sectionPoint y z)) (A (sectionPoint y z)) (EuclideanSpace.single 2 1) 2 =
        ρ * stress 1 (liftField L S.p (sectionPoint (ρ • y) (Z + ρ * z)))
          (fderivWithin ℝ (liftField L S.v) (liftedClosedTube S.h)
            (sectionPoint (ρ • y) (Z + ρ * z))) (EuclideanSpace.single 2 1) 2
      dsimp only [p, A, windowPressure, windowGradient]
      have hFArg : ρ • sectionPoint y z + EuclideanSpace.single (2 : Fin 3) Z = F (sectionPoint y z) := rfl
      rw [hFArg, hFSec, stress_smul_scaling]
      rfl
    have hBall : (fun y : Transverse => ρ • y) '' Metric.ball (0 : Transverse) (b z) =
        Metric.ball (0 : Transverse) (liftCircle L S.h (Z + ρ * z)) := by
      have hB : ρ * b z = liftCircle L S.h (Z + ρ * z) := by
        change ρ * (liftCircle L S.h (Z + ρ * z) / ρ) = _
        rw [mul_div_cancel₀ _ hρ.ne']
      rw [Set.image_smul, smul_ball hρ.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hρ, hB]
    have hComp : (∫ y in Metric.ball (0 : Transverse) (b z), g (ρ • y)) =
        (ρ ^ Module.finrank ℝ Transverse)⁻¹ •
          ∫ w in (ρ • Metric.ball (0 : Transverse) (b z)), g w :=
      Measure.setIntegral_comp_smul_of_pos volume g _ hρ
    have hFin : Module.finrank ℝ Transverse = 2 := by
      simp [Transverse]
    have hSmulBall : ρ • Metric.ball (0 : Transverse) (b z) =
        Metric.ball (0 : Transverse) (liftCircle L S.h (Z + ρ * z)) := by
      simpa only [Set.image_smul] using hBall
    rw [hFin, hSmulBall] at hComp
    have hScaleInt : (∫ y in Metric.ball (0 : Transverse) (b z), stressColumn p A (sectionPoint y z) 2) =
        ρ * ∫ y in Metric.ball (0 : Transverse) (b z), g (ρ • y) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ => hPoint y
    rw [diskStressFlux, axialSectionIntegral, hScaleInt, hComp, smul_eq_mul]
    change ρ * ((ρ ^ 2)⁻¹ * ∫ w in Metric.ball 0 (liftCircle L S.h (Z + ρ * z)), g w) =
      ρ⁻¹ * ∫ w in Metric.ball 0 (liftCircle L S.h (Z + ρ * z)), g w
    field_simp [hρ.ne']
  have hbDeriv : deriv b z = deriv (liftCircle L S.h) (Z + ρ * z) := by
    have hH : HasDerivAt (liftCircle L S.h) (deriv (liftCircle L S.h) (Z + ρ * z)) (Z + ρ * z) :=
      (S.smooth.differentiable (by norm_num) (Z + ρ * z)).hasDerivAt
    have hArg : HasDerivAt (fun t => Z + ρ * t) ρ z :=
      (((hasDerivAt_id z).const_mul ρ).const_add Z).congr_deriv (mul_one ρ)
    have hF : HasDerivAt (fun t => liftCircle L S.h (Z + ρ * t) / ρ) (deriv (liftCircle L S.h) (Z + ρ * z)) z := by
      simpa [Function.comp_def, mul_div_cancel_right₀ _ hρ.ne'] using (hH.comp z hArg).div_const ρ
    exact hF.deriv
  have hWallTerm :
      2 * Real.pi * (b z / normalFactor b z) =
        ρ⁻¹ * (2 * Real.pi * 1 *
          (liftCircle L S.h (Z + ρ * z) / Real.sqrt (1 + deriv (liftCircle L S.h) (Z + ρ * z) ^ 2))) := by
    rw [normalFactor, hbDeriv]
    change 2 * Real.pi * ((liftCircle L S.h (Z + ρ * z) / ρ) / _) = _
    ring
  have hConst := axialForce_eq (η := 1) (γ := 1) (continuous_slice_height S)
    S.pos (S.smooth.of_le (by norm_num)) S.stokes (Z + ρ * z) 0
  have hTensionEq : axialForce 1 1 S.h S.v S.p 0 = Real.pi * S.tension := by
    change axialForce 1 1 S.h S.v S.p 0 =
      Real.pi * (axialForce 1 1 S.h S.v S.p 0 / Real.pi)
    rw [mul_div_cancel₀ _ Real.pi_ne_zero]
  calc
    totalAxialForce b p A z
      = diskStressFlux b p A z + 2 * Real.pi * (b z / normalFactor b z) := rfl
    _ = ρ⁻¹ * axialForce 1 1 S.h S.v S.p (Z + ρ * z) := by
        rw [hScale, hWallTerm]
        change ρ⁻¹ * axialSectionIntegral S.h (axialStressColumn 1 S.h S.v S.p) (Z + ρ * z) +
          ρ⁻¹ * (2 * Real.pi * 1 *
            (liftCircle L S.h (Z + ρ * z) / Real.sqrt (1 + deriv (liftCircle L S.h) (Z + ρ * z) ^ 2))) =
          ρ⁻¹ * (axialSectionIntegral S.h (axialStressColumn 1 S.h S.v S.p) (Z + ρ * z) +
            2 * Real.pi * 1 *
              (liftCircle L S.h (Z + ρ * z) / Real.sqrt (1 + deriv (liftCircle L S.h) (Z + ρ * z) ^ 2)))
        ring
    _ = ρ⁻¹ * (Real.pi * S.tension) := by rw [hConst, hTensionEq]
    _ = Real.pi * (S.tension / ρ) := by ring

end

end DropFormation.Manuscript.AppC.Lemma06WindowDivergence
