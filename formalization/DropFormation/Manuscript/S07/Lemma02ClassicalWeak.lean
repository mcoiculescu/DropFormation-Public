import DropFormation.Definitions.Stokes
import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppC.Lemma02Stress
import DropFormation.Manuscript.AppC.Lemma03WallPolar
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppC.Prop01GraphStress
import DropFormation.Manuscript.S07.Lemma02PeriodicWallPolar
import DropFormation.Manuscript.S07.Lemma02Statement
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Classical-to-weak Stokes bridge and uniqueness for Lemma 7.2

Provides the cylindrical radial divergence identity on the periodic tube, weak
derivatives for `C¹` fields, the Cauchy stress integration-by-parts identity
up to the boundary for `C¹` periodic test fields, and uniqueness for both
`IsAugmentedStokesSolution` and `ClassicalStokes`.
-/

namespace DropFormation.Manuscript.S07.Lemma02ClassicalWeak

open ContinuousLinearMap Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology
open AppA.Lemma01Periodization AppA.Lemma03LocalMollify AppA.Lemma05Statement AppC.Lemma02Stress
open AppC.Prop01GraphBoundary AppC.Prop01GraphStress
open Lemma02PeriodicWallPolar Lemma02Statement

noncomputable section

section RadialDivergence

/-- Radial unit vector at angle `θ`. -/
def eRadial (θ : ℝ) : Cartesian := WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0]

/-- Azimuthal unit vector at angle `θ`. -/
def eAngular (θ : ℝ) : Cartesian := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ, 0]

/-- Axial unit vector. -/
def eAxial : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private theorem eRadial_apply (θ : ℝ) :
    eRadial θ 0 = Real.cos θ ∧ eRadial θ 1 = Real.sin θ ∧ eRadial θ 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

private theorem eAngular_apply (θ : ℝ) :
    eAngular θ 0 = -Real.sin θ ∧ eAngular θ 1 = Real.cos θ ∧ eAngular θ 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

private theorem eAxial_eq : eAxial = WithLp.toLp 2 ![(0 : ℝ), 0, 1] := by
  ext i; fin_cases i <;> simp [eAxial]

private theorem continuous_eRadial : Continuous eRadial := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin
  · exact continuous_const

private theorem continuous_eAngular : Continuous eAngular := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_sin.neg
  · exact Real.continuous_cos
  · exact continuous_const

private theorem hasDerivAt_eAngular (θ : ℝ) : HasDerivAt eAngular (-eRadial θ) θ := by
  have hpi : HasDerivAt (fun t ↦ ![-Real.sin t, Real.cos t, (0 : ℝ)])
      ![-Real.cos θ, -Real.sin θ, 0] θ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin θ).neg
    · exact Real.hasDerivAt_cos θ
    · exact hasDerivAt_const θ (0 : ℝ)
  have heq : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
      ![-Real.cos θ, -Real.sin θ, 0] = -eRadial θ := by
    ext i; fin_cases i <;> simp [eRadial]
  rw [← heq]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt θ hpi)

/-- Trace/divergence expressed in the local cylindrical orthonormal frame. -/
theorem divergenceOf_eq_radial_frame (M : Cartesian →L[ℝ] Cartesian) (θ : ℝ) :
    divergenceOf M = ⟪M (eRadial θ), eRadial θ⟫_ℝ + ⟪M (eAngular θ), eAngular θ⟫_ℝ +
      ⟪M eAxial, eAxial⟫_ℝ := by
  let b0 : Cartesian := EuclideanSpace.single 0 1
  let b1 : Cartesian := EuclideanSpace.single 1 1
  let b2 : Cartesian := EuclideanSpace.single 2 1
  have hR : eRadial θ = Real.cos θ • b0 + Real.sin θ • b1 := by
    ext i; fin_cases i <;> simp [eRadial, b0, b1]
  have hA : eAngular θ = (-Real.sin θ) • b0 + Real.cos θ • b1 := by
    ext i; fin_cases i <;> simp [eAngular, b0, b1]
  have hZ : eAxial = b2 := rfl
  have hi0 : ∀ v : Cartesian, ⟪v, b0⟫_ℝ = v 0 := fun v ↦ by
    simp [b0, PiLp.inner_apply]
  have hi1 : ∀ v : Cartesian, ⟪v, b1⟫_ℝ = v 1 := fun v ↦ by
    simp [b1, PiLp.inner_apply]
  have hi2 : ∀ v : Cartesian, ⟪v, b2⟫_ℝ = v 2 := fun v ↦ by
    simp [b2, PiLp.inner_apply]
  rw [hR, hA, hZ, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_right, hi0, hi1, hi2, PiLp.smul_apply]
  have hS := Real.sin_sq_add_cos_sq θ
  unfold divergenceOf
  rw [Fin.sum_univ_three]
  change M b0 0 + M b1 1 + M b2 2 = _
  calc
    M b0 0 + M b1 1 + M b2 2 = (M b0 0 + M b1 1) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + M b2 2 := by
      rw [hS, mul_one]
    _ = _ := by
      simp only [smul_eq_mul]
      ring

/-- Cylindrical parametrization `Φ θ z s = (s h(z) cos θ, s h(z) sin θ, z)`. -/
def cylMap {L : ℝ} (h : AddCircle L → ℝ) (θ z s : ℝ) : Cartesian :=
  radialLift h ((θ, z), s)

private theorem cylMap_eq {L : ℝ} (h : AddCircle L → ℝ) (θ z s : ℝ) :
    cylMap h θ z s = WithLp.toLp 2
      ![s * liftCircle L h z * Real.cos θ, s * liftCircle L h z * Real.sin θ, z] := rfl

private theorem continuous_cylMap {L : ℝ} {h : AddCircle L → ℝ} (hc : Continuous (liftCircle L h)) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylMap h p.1.1 p.1.2 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (continuous_snd.mul (hc.comp continuous_fst.snd)).mul
      (Real.continuous_cos.comp continuous_fst.fst)
  · exact (continuous_snd.mul (hc.comp continuous_fst.snd)).mul
      (Real.continuous_sin.comp continuous_fst.fst)
  · exact continuous_fst.snd

private theorem hasDerivAt_cylMap_s {L : ℝ} (h : AddCircle L → ℝ) (θ z s : ℝ) :
    HasDerivAt (fun s' ↦ cylMap h θ z s') (liftCircle L h z • eRadial θ) s := by
  have hpi : HasDerivAt (fun s' ↦ ![s' * liftCircle L h z * Real.cos θ,
      s' * liftCircle L h z * Real.sin θ, z])
      ![liftCircle L h z * Real.cos θ, liftCircle L h z * Real.sin θ, 0] s := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa using (((hasDerivAt_id s).mul_const (liftCircle L h z)).mul_const (Real.cos θ))
    · simpa using (((hasDerivAt_id s).mul_const (liftCircle L h z)).mul_const (Real.sin θ))
    · exact hasDerivAt_const s z
  have heq : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
      ![liftCircle L h z * Real.cos θ, liftCircle L h z * Real.sin θ, 0] =
      liftCircle L h z • eRadial θ := by
    ext i; fin_cases i <;> simp [eRadial]
  rw [← heq]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s hpi)

private theorem hasDerivAt_cylMap_θ {L : ℝ} (h : AddCircle L → ℝ) (θ z s : ℝ) :
    HasDerivAt (fun θ' ↦ cylMap h θ' z s) ((s * liftCircle L h z) • eAngular θ) θ := by
  have hpi : HasDerivAt (fun θ' ↦ ![s * liftCircle L h z * Real.cos θ',
      s * liftCircle L h z * Real.sin θ', z])
      ![(s * liftCircle L h z) * (-Real.sin θ), (s * liftCircle L h z) * Real.cos θ, 0] θ := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact (Real.hasDerivAt_cos θ).const_mul (s * liftCircle L h z)
    · exact (Real.hasDerivAt_sin θ).const_mul (s * liftCircle L h z)
    · exact hasDerivAt_const θ z
  have heq : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
      ![(s * liftCircle L h z) * (-Real.sin θ), (s * liftCircle L h z) * Real.cos θ, 0] =
      (s * liftCircle L h z) • eAngular θ := by
    ext i; fin_cases i <;> simp [eAngular]
  rw [← heq]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt θ hpi)

private theorem hasDerivAt_cylMap_z {L : ℝ} {h : AddCircle L → ℝ}
    (hh : Differentiable ℝ (liftCircle L h)) (θ z s : ℝ) :
    HasDerivAt (fun z' ↦ cylMap h θ z' s)
      ((s * deriv (liftCircle L h) z) • eRadial θ + eAxial) z := by
  have hz : HasDerivAt (liftCircle L h) (deriv (liftCircle L h) z) z := (hh z).hasDerivAt
  have hpi : HasDerivAt (fun z' ↦ ![s * liftCircle L h z' * Real.cos θ,
      s * liftCircle L h z' * Real.sin θ, z'])
      ![s * deriv (liftCircle L h) z * Real.cos θ,
        s * deriv (liftCircle L h) z * Real.sin θ, 1] z := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact (hz.const_mul s).mul_const (Real.cos θ)
    · exact (hz.const_mul s).mul_const (Real.sin θ)
    · exact hasDerivAt_id z
  have heq : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
      ![s * deriv (liftCircle L h) z * Real.cos θ,
        s * deriv (liftCircle L h) z * Real.sin θ, 1] =
      (s * deriv (liftCircle L h) z) • eRadial θ + eAxial := by
    ext i; fin_cases i <;> simp [eRadial, eAxial]
  rw [← heq]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt z hpi)

/-- Fundamental cylindrical divergence identity over `[0, 2π] × [a, b] × [0, rMax]`. -/
theorem integral_cylMap_divergenceOf_eq {L : ℝ} (h : AddCircle L → ℝ)
    (hh : ContDiff ℝ 1 (liftCircle L h))
    {W : Cartesian → Cartesian} {G : Cartesian → Cartesian →L[ℝ] Cartesian}
    {a b rMax : ℝ} (hab : a ≤ b) (hr : 0 ≤ rMax)
    (hW : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ z ∈ Icc a b, ∀ s ∈ Icc 0 rMax,
      HasFDerivAt W (G (cylMap h θ z s)) (cylMap h θ z s))
    (hWcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ W (cylMap h p.1.1 p.1.2 p.2))
      ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc 0 rMax))
    (hGcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ G (cylMap h p.1.1 p.1.2 p.2))
      ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc 0 rMax)) :
    (∫ z in a..b, ∫ θ in 0..2 * Real.pi, ∫ s in 0..rMax,
      s * (liftCircle L h z) ^ 2 * divergenceOf (G (cylMap h θ z s))) =
      (∫ z in a..b, ∫ θ in 0..2 * Real.pi,
        rMax * liftCircle L h z * ⟪W (cylMap h θ z rMax), eRadial θ⟫_ℝ -
          rMax ^ 2 * liftCircle L h z * deriv (liftCircle L h) z *
            ⟪W (cylMap h θ z rMax), eAxial⟫_ℝ) +
      (∫ θ in 0..2 * Real.pi, ∫ s in 0..rMax,
        s * ((liftCircle L h b) ^ 2 * ⟪W (cylMap h θ b s), eAxial⟫_ℝ -
          (liftCircle L h a) ^ 2 * ⟪W (cylMap h θ a s), eAxial⟫_ℝ)) := by
  have hc : Continuous (liftCircle L h) := hh.continuous
  have hd : Differentiable ℝ (liftCircle L h) := hh.differentiable (by norm_num)
  have hdc : Continuous (deriv (liftCircle L h)) :=
    (hh.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.congr fun z ↦ rfl
  let A (θ z s : ℝ) : ℝ :=
    s * liftCircle L h z * ⟪W (cylMap h θ z s), eRadial θ⟫_ℝ -
      s ^ 2 * liftCircle L h z * deriv (liftCircle L h) z * ⟪W (cylMap h θ z s), eAxial⟫_ℝ
  let B (θ z s : ℝ) : ℝ := liftCircle L h z * ⟪W (cylMap h θ z s), eAngular θ⟫_ℝ
  let C (θ z s : ℝ) : ℝ := s * (liftCircle L h z) ^ 2 * ⟪W (cylMap h θ z s), eAxial⟫_ℝ
  let dA (θ z s : ℝ) : ℝ :=
    liftCircle L h z * ⟪W (cylMap h θ z s), eRadial θ⟫_ℝ +
      s * (liftCircle L h z) ^ 2 * ⟪G (cylMap h θ z s) (eRadial θ), eRadial θ⟫_ℝ -
      2 * s * liftCircle L h z * deriv (liftCircle L h) z * ⟪W (cylMap h θ z s), eAxial⟫_ℝ -
      s ^ 2 * (liftCircle L h z) ^ 2 * deriv (liftCircle L h) z *
        ⟪G (cylMap h θ z s) (eRadial θ), eAxial⟫_ℝ
  let dB (θ z s : ℝ) : ℝ :=
    -(liftCircle L h z * ⟪W (cylMap h θ z s), eRadial θ⟫_ℝ) +
      s * (liftCircle L h z) ^ 2 * ⟪G (cylMap h θ z s) (eAngular θ), eAngular θ⟫_ℝ
  let dC (θ z s : ℝ) : ℝ :=
    2 * s * liftCircle L h z * deriv (liftCircle L h) z * ⟪W (cylMap h θ z s), eAxial⟫_ℝ +
      s ^ 2 * (liftCircle L h z) ^ 2 * deriv (liftCircle L h) z *
        ⟪G (cylMap h θ z s) (eRadial θ), eAxial⟫_ℝ +
      s * (liftCircle L h z) ^ 2 * ⟪G (cylMap h θ z s) eAxial, eAxial⟫_ℝ
  have hSum (θ z s : ℝ) :
      dA θ z s + dB θ z s + dC θ z s =
        s * (liftCircle L h z) ^ 2 * divergenceOf (G (cylMap h θ z s)) := by
    rw [divergenceOf_eq_radial_frame (G (cylMap h θ z s)) θ]
    dsimp only [dA, dB, dC]
    ring
  have hdA_deriv {θ z s : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hz : z ∈ Icc a b)
      (hs : s ∈ Icc 0 rMax) : HasDerivAt (fun s' ↦ A θ z s') (dA θ z s) s := by
    have hWs := (hW θ hθ z hz s hs).comp_hasDerivAt s (hasDerivAt_cylMap_s h θ z s)
    have h1 := ((hasDerivAt_id' s).mul_const (liftCircle L h z)).mul
      (HasDerivAt.inner ℝ hWs (hasDerivAt_const s (eRadial θ)))
    have h2 := ((hasDerivAt_pow 2 s).mul_const
      (liftCircle L h z * deriv (liftCircle L h) z)).mul
      (HasDerivAt.inner ℝ hWs (hasDerivAt_const s eAxial))
    refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ by
      simp only [A, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
      ring)).congr_deriv ?_
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul,
      inner_zero_right, zero_add, map_smul, real_inner_smul_left, dA]
    ring
  have hdB_deriv {θ z s : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hz : z ∈ Icc a b)
      (hs : s ∈ Icc 0 rMax) : HasDerivAt (fun θ' ↦ B θ' z s) (dB θ z s) θ := by
    have hWθ := (hW θ hθ z hz s hs).comp_hasDerivAt θ (hasDerivAt_cylMap_θ h θ z s)
    have hIn := HasDerivAt.inner ℝ hWθ (hasDerivAt_eAngular θ)
    refine (hIn.const_mul (liftCircle L h z)).congr_deriv ?_
    simp only [Function.comp_apply, map_smul, real_inner_smul_left, inner_neg_right, dB]
    ring
  have hdC_deriv {θ z s : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hz : z ∈ Icc a b)
      (hs : s ∈ Icc 0 rMax) : HasDerivAt (fun z' ↦ C θ z' s) (dC θ z s) z := by
    have hWz := (hW θ hθ z hz s hs).comp_hasDerivAt z (hasDerivAt_cylMap_z hd θ z s)
    have hZ : HasDerivAt (fun z' ↦ s * (liftCircle L h z') ^ 2)
        (2 * s * liftCircle L h z * deriv (liftCircle L h) z) z := by
      refine (((hd z).hasDerivAt.pow 2).const_mul s).congr_deriv ?_
      simp only [Nat.add_one_sub_one, pow_one]
      ring
    have h1 := hZ.mul (HasDerivAt.inner ℝ hWz (hasDerivAt_const z eAxial))
    refine h1.congr_deriv ?_
    simp only [Function.comp_apply, inner_zero_right, zero_add, map_add, map_smul, inner_add_left,
      real_inner_smul_left, dC]
    dsimp only [cylMap, radialLift]
    ring
  let Box := (Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc 0 rMax
  have hdAcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ dA p.1.1 p.1.2 p.2) Box := by
    have h1 := ((hc.comp continuous_fst.snd).continuousOn.mul
      (hWcont.inner (continuous_eRadial.comp continuous_fst.fst).continuousOn))
    have h2 := ((continuous_snd.continuousOn.mul ((hc.comp continuous_fst.snd).pow 2).continuousOn).mul
      ((hGcont.clm_apply (continuous_eRadial.comp continuous_fst.fst).continuousOn).inner
        (continuous_eRadial.comp continuous_fst.fst).continuousOn))
    have h3 := ((((continuous_const (y := (2 : ℝ)).mul continuous_snd).mul
      (hc.comp continuous_fst.snd)).mul (hdc.comp continuous_fst.snd)).continuousOn.mul
      (hWcont.inner (continuousOn_const (c := eAxial))))
    have h4 := ((((continuous_snd.pow 2).mul ((hc.comp continuous_fst.snd).pow 2)).mul
      (hdc.comp continuous_fst.snd)).continuousOn.mul
      ((hGcont.clm_apply (continuous_eRadial.comp continuous_fst.fst).continuousOn).inner
        (continuousOn_const (c := eAxial))))
    exact ((h1.add h2).sub h3).sub h4
  have hdBcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ dB p.1.1 p.1.2 p.2) Box := by
    have h1 := ((hc.comp continuous_fst.snd).continuousOn.mul
      (hWcont.inner (continuous_eRadial.comp continuous_fst.fst).continuousOn)).neg
    have h2 := ((continuous_snd.continuousOn.mul ((hc.comp continuous_fst.snd).pow 2).continuousOn).mul
      ((hGcont.clm_apply (continuous_eAngular.comp continuous_fst.fst).continuousOn).inner
        (continuous_eAngular.comp continuous_fst.fst).continuousOn))
    exact h1.add h2
  have hdCcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ dC p.1.1 p.1.2 p.2) Box := by
    have h1 := ((((continuous_const (y := (2 : ℝ)).mul continuous_snd).mul
      (hc.comp continuous_fst.snd)).mul (hdc.comp continuous_fst.snd)).continuousOn.mul
      (hWcont.inner (continuousOn_const (c := eAxial))))
    have h2 := ((((continuous_snd.pow 2).mul ((hc.comp continuous_fst.snd).pow 2)).mul
      (hdc.comp continuous_fst.snd)).continuousOn.mul
      ((hGcont.clm_apply (continuous_eRadial.comp continuous_fst.fst).continuousOn).inner
        (continuousOn_const (c := eAxial))))
    have h3 := ((continuous_snd.continuousOn.mul ((hc.comp continuous_fst.snd).pow 2).continuousOn).mul
      ((hGcont.clm_apply (continuousOn_const (c := eAxial))).inner
        (continuousOn_const (c := eAxial))))
    exact (h1.add h2).add h3
  have hint_s (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContinuousOn f Box) :
      ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ z ∈ Icc a b, IntervalIntegrable (fun s ↦ f ((θ, z), s)) volume 0 rMax := by
    intro θ hθ z hz
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr]
    exact hf.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨⟨hθ, hz⟩, hs⟩)
  have hint_θ (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContinuousOn f Box) :
      ∀ z ∈ Icc a b, ∀ s ∈ Icc 0 rMax, IntervalIntegrable (fun θ ↦ f ((θ, z), s)) volume 0 (2 * Real.pi) := by
    intro z hz s hs
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact hf.comp ((continuousOn_id.prodMk continuousOn_const).prodMk continuousOn_const)
      (fun θ hθ ↦ ⟨⟨hθ, hz⟩, hs⟩)
  have hint_z (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContinuousOn f Box) :
      ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ s ∈ Icc 0 rMax, IntervalIntegrable (fun z ↦ f ((θ, z), s)) volume a b := by
    intro θ hθ s hs
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hf.comp ((continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const)
      (fun z hz ↦ ⟨⟨hθ, hz⟩, hs⟩)
  -- Convert iterated interval integrals via product integrability on Box
  have hBox_compact : IsCompact Box :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let BoxO := (Ioc 0 (2 * Real.pi) ×ˢ Ioc a b) ×ˢ Ioc 0 rMax
  have hBoxO_sub : BoxO ⊆ Box :=
    prod_mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) Ioc_subset_Icc_self
  have hIntBox (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContinuousOn f Box) :
      Integrable f (((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc a b))).prod
        (volume.restrict (Ioc 0 rMax))) := by
    have hOn : IntegrableOn f BoxO volume := (hf.integrableOn_compact hBox_compact).mono_set hBoxO_sub
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact hOn
  have hdA_int := hIntBox (fun p ↦ dA p.1.1 p.1.2 p.2) hdAcont
  have hdB_int := hIntBox (fun p ↦ dB p.1.1 p.1.2 p.2) hdBcont
  have hdC_int := hIntBox (fun p ↦ dC p.1.1 p.1.2 p.2) hdCcont
  have hdA_val {θ z : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hz : z ∈ Icc a b) :
      (∫ s in 0..rMax, dA θ z s) =
        rMax * liftCircle L h z * ⟪W (cylMap h θ z rMax), eRadial θ⟫_ℝ -
          rMax ^ 2 * liftCircle L h z * deriv (liftCircle L h) z * ⟪W (cylMap h θ z rMax), eAxial⟫_ℝ := by
    have h0 : A θ z 0 = 0 := by simp [A]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hdA_deriv hθ hz (by rwa [uIcc_of_le hr] at hs))
      (hint_s _ hdAcont θ hθ z hz), h0, sub_zero]
  have hdB_val {z s : ℝ} (hz : z ∈ Icc a b) (hs : s ∈ Icc 0 rMax) :
      (∫ θ in 0..2 * Real.pi, dB θ z s) = 0 := by
    have hPer : B (2 * Real.pi) z s = B 0 z s := by
      have hΦ : cylMap h (2 * Real.pi) z s = cylMap h 0 z s := by
        ext i; fin_cases i <;> simp [cylMap_eq]
      have hE : eAngular (2 * Real.pi) = eAngular 0 := by
        ext i; fin_cases i <;> simp [eAngular]
      simp only [B, hΦ, hE]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ ↦ hdB_deriv (by rwa [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ) hz hs)
      (hint_θ _ hdBcont z hz s hs), hPer, sub_self]
  have hdC_val {θ s : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hs : s ∈ Icc 0 rMax) :
      (∫ z in a..b, dC θ z s) =
        s * ((liftCircle L h b) ^ 2 * ⟪W (cylMap h θ b s), eAxial⟫_ℝ -
          (liftCircle L h a) ^ 2 * ⟪W (cylMap h θ a s), eAxial⟫_ℝ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz ↦ hdC_deriv hθ (by rwa [uIcc_of_le hab] at hz) hs)
      (hint_z _ hdCcont θ hθ s hs)]
    dsimp only [C]; ring
  -- Helper: evaluate iterated interval integral as product integral on BoxO
  let μθ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let μz : Measure ℝ := volume.restrict (Ioc a b)
  let μs : Measure ℝ := volume.restrict (Ioc 0 rMax)
  have hIter_eq (f : (ℝ × ℝ) × ℝ → ℝ) (hf : Integrable f ((μθ.prod μz).prod μs)) :
      (∫ z in a..b, ∫ θ in 0..2 * Real.pi, ∫ s in 0..rMax, f ((θ, z), s)) =
        ∫ p, f p ∂((μθ.prod μz).prod μs) := by
    have hSwap : ∫ p, f p ∂((μθ.prod μz).prod μs) =
        ∫ z, ∫ θ, ∫ s, f ((θ, z), s) ∂μs ∂μθ ∂μz := by
      rw [integral_prod _ hf, integral_prod_symm _ (hf.integral_prod_left)]
    rw [hSwap, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    exact intervalIntegral.integral_of_le hr
  have hIter_A :
      (∫ p, dA p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) =
        ∫ z in a..b, ∫ θ in 0..2 * Real.pi,
          rMax * liftCircle L h z * ⟪W (cylMap h θ z rMax), eRadial θ⟫_ℝ -
            rMax ^ 2 * liftCircle L h z * deriv (liftCircle L h) z *
              ⟪W (cylMap h θ z rMax), eAxial⟫_ℝ := by
    rw [← hIter_eq (fun p ↦ dA p.1.1 p.1.2 p.2) hdA_int]
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    exact hdA_val (Ioc_subset_Icc_self hθ) (Ioc_subset_Icc_self hz)
  have hIter_B : (∫ p, dB p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) = 0 := by
    rw [integral_prod_symm _ hdB_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hBs : Integrable (fun q : ℝ × ℝ ↦ dB q.1 q.2 s) (μθ.prod μz) := by
      have hOn : IntegrableOn (fun q : ℝ × ℝ ↦ dB q.1 q.2 s) (Ioc 0 (2 * Real.pi) ×ˢ Ioc a b) volume :=
        ((hdBcont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun q hq ↦ ⟨hq, Ioc_subset_Icc_self hs⟩)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [Measure.prod_restrict]
      exact hOn
    rw [integral_prod_symm _ hBs]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact hdB_val (Ioc_subset_Icc_self hz) (Ioc_subset_Icc_self hs)
  have hIter_C :
      (∫ p, dC p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) =
        ∫ θ in 0..2 * Real.pi, ∫ s in 0..rMax,
          s * ((liftCircle L h b) ^ 2 * ⟪W (cylMap h θ b s), eAxial⟫_ℝ -
            (liftCircle L h a) ^ 2 * ⟪W (cylMap h θ a s), eAxial⟫_ℝ) := by
    let gC (θ s : ℝ) : ℝ :=
      s * ((liftCircle L h b) ^ 2 * ⟪W (cylMap h θ b s), eAxial⟫_ℝ -
        (liftCircle L h a) ^ 2 * ⟪W (cylMap h θ a s), eAxial⟫_ℝ)
    have hGCcont : ContinuousOn (fun p : ℝ × ℝ ↦ gC p.1 p.2) (Icc 0 (2 * Real.pi) ×ˢ Icc 0 rMax) := by
      have hW_b : ContinuousOn (fun p : ℝ × ℝ ↦ W (cylMap h p.1 b p.2))
          (Icc 0 (2 * Real.pi) ×ˢ Icc 0 rMax) :=
        hWcont.comp ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
          (fun p hp ↦ ⟨⟨hp.1, right_mem_Icc.2 hab⟩, hp.2⟩)
      have hW_a : ContinuousOn (fun p : ℝ × ℝ ↦ W (cylMap h p.1 a p.2))
          (Icc 0 (2 * Real.pi) ×ˢ Icc 0 rMax) :=
        hWcont.comp ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
          (fun p hp ↦ ⟨⟨hp.1, left_mem_Icc.2 hab⟩, hp.2⟩)
      exact continuousOn_snd.mul
        ((continuousOn_const.mul (hW_b.inner continuousOn_const)).sub
          (continuousOn_const.mul (hW_a.inner continuousOn_const)))
    have hgC_int : Integrable (fun p : ℝ × ℝ ↦ gC p.1 p.2) (μθ.prod μs) := by
      have hOn : IntegrableOn (fun p : ℝ × ℝ ↦ gC p.1 p.2) (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 rMax) volume :=
        (hGCcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [Measure.prod_restrict]
      exact hOn
    have hStep1 :
        (∫ p, dC p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) =
          ∫ s, ∫ θ, gC θ s ∂μθ ∂μs := by
      rw [integral_prod_symm _ hdC_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hCs : Integrable (fun q : ℝ × ℝ ↦ dC q.1 q.2 s) (μθ.prod μz) := by
        have hOn : IntegrableOn (fun q : ℝ × ℝ ↦ dC q.1 q.2 s) (Ioc 0 (2 * Real.pi) ×ˢ Ioc a b) volume :=
          ((hdCcont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun q hq ↦ ⟨hq, Ioc_subset_Icc_self hs⟩)).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        rw [Measure.prod_restrict]
        exact hOn
      rw [integral_prod _ hCs]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
      rw [← intervalIntegral.integral_of_le hab]
      exact hdC_val (Ioc_subset_Icc_self hθ) (Ioc_subset_Icc_self hs)
    rw [hStep1, ← integral_prod_symm _ hgC_int, integral_prod _ hgC_int]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    exact (intervalIntegral.integral_of_le hr).symm
  have hLHS :
      (∫ z in a..b, ∫ θ in 0..2 * Real.pi, ∫ s in 0..rMax,
        s * (liftCircle L h z) ^ 2 * divergenceOf (G (cylMap h θ z s))) =
        (∫ p, dA p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) +
        (∫ p, dB p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) +
        (∫ p, dC p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) := by
    have hDivCont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦
        p.2 * (liftCircle L h p.1.2) ^ 2 * divergenceOf (G (cylMap h p.1.1 p.1.2 p.2))) Box := by
      refine ContinuousOn.congr ?_ fun p _ ↦ (hSum p.1.1 p.1.2 p.2).symm
      exact (hdAcont.add hdBcont).add hdCcont
    rw [hIter_eq _ (hIntBox _ hDivCont)]
    have hEq : (fun p : (ℝ × ℝ) × ℝ ↦
        p.2 * (liftCircle L h p.1.2) ^ 2 * divergenceOf (G (cylMap h p.1.1 p.1.2 p.2))) =
        (fun p ↦ dA p.1.1 p.1.2 p.2 + dB p.1.1 p.1.2 p.2 + dC p.1.1 p.1.2 p.2) := by
      ext p; exact (hSum p.1.1 p.1.2 p.2).symm
    have hdAB_int : Integrable (fun p ↦ dA p.1.1 p.1.2 p.2 + dB p.1.1 p.1.2 p.2)
        ((μθ.prod μz).prod μs) := hdA_int.add hdB_int
    rw [hEq, integral_add hdAB_int hdC_int, integral_add hdA_int hdB_int]
  rw [hLHS, hIter_A, hIter_B, hIter_C, add_zero]

private theorem mem_volumeCut_iff {L : ℝ} {h : AddCircle L → ℝ} {J : Set ℝ} {x : Cartesian} :
    x ∈ AppC.Lemma03WallPolar.volumeCut (liftCircle L h) J ↔
      x 2 ∈ J ∧ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < liftCircle L h (x 2) :=
  Iff.rfl

private theorem mem_fundamentalTube_iff_volumeCut {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hp : ∀ z, 0 < h z) {x : Cartesian} :
    x ∈ fundamentalTube h ↔
      x ∈ AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico 0 L) := by
  rw [mem_volumeCut_iff]
  change (periodicProjection L x ∈ tube h ∧ x 2 ∈ Ico 0 L) ↔ _
  rw [mem_tube_iff (hp _)]
  have hSq : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
  have hCmp : (x 0 ^ 2 + x 1 ^ 2 < liftCircle L h (x 2) ^ 2) ↔
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < liftCircle L h (x 2) := by
    rw [← hSq]
    exact sq_lt_sq₀ (norm_nonneg (WithLp.toLp 2 ![x 0, x 1] : Transverse))
      (hp (x 2 : AddCircle L)).le
  change (x 0 ^ 2 + x 1 ^ 2 < liftCircle L h (x 2) ^ 2 ∧ x 2 ∈ Ico 0 L) ↔ _
  rw [hCmp, and_comm]

private theorem cylMap_mem_liftedTube {L : ℝ} {h : AddCircle L → ℝ} (hp : ∀ z, 0 < h z)
    {θ z s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s < 1) : cylMap h θ z s ∈ liftedTube h := by
  rw [mem_liftedTube_iff_definingFunction_lt hp]
  change (s * liftCircle L h z * Real.cos θ) ^ 2 + (s * liftCircle L h z * Real.sin θ) ^ 2 -
    liftCircle L h z ^ 2 < 0
  have h1 : (s * liftCircle L h z * Real.cos θ) ^ 2 + (s * liftCircle L h z * Real.sin θ) ^ 2 =
      s ^ 2 * liftCircle L h z ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [h1, Real.sin_sq_add_cos_sq, mul_one, sub_neg]
  have hs2 : s ^ 2 < 1 := pow_lt_one₀ hs₀ hs₁ two_ne_zero
  simpa only [one_mul, liftCircle] using mul_lt_mul_of_pos_right hs2 (sq_pos_of_pos (hp (z : AddCircle L)))

private theorem cylMap_mem_liftedClosedTube {L : ℝ} {h : AddCircle L → ℝ} (hc : Continuous h)
    (hp : ∀ z, 0 < h z) {θ z s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    cylMap h θ z s ∈ liftedClosedTube h := by
  rw [mem_liftedClosedTube_iff_definingFunction_le hc hp]
  change (s * liftCircle L h z * Real.cos θ) ^ 2 + (s * liftCircle L h z * Real.sin θ) ^ 2 -
    liftCircle L h z ^ 2 ≤ 0
  have h1 : (s * liftCircle L h z * Real.cos θ) ^ 2 + (s * liftCircle L h z * Real.sin θ) ^ 2 =
      s ^ 2 * liftCircle L h z ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [h1, Real.sin_sq_add_cos_sq, mul_one, sub_nonpos]
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs₀ hs₁
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hs2 (sq_nonneg _)

/-- Integral over an axial cut `volumeCut (liftCircle L h) (Ico a b)` expressed in
cylindrical coordinates `cylMap`. -/
theorem integral_volumeCut_eq_cylMap {L : ℝ} {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z) {a b : ℝ} (hab : a ≤ b)
    {F : Cartesian → ℝ} (hF : ContinuousOn F (liftedClosedTube h)) :
    (∫ x in AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico a b), F x) =
      ∫ z in a..b, ∫ θ in 0..2 * Real.pi, ∫ s in 0..1,
        s * (liftCircle L h z) ^ 2 * F (cylMap h θ z s) := by
  have hcL : Continuous (liftCircle L h) := hh.continuous
  have hc : Continuous h := continuous_coinduced_dom.mpr hcL
  have hBoxC : IsCompact ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hMaps : MapsTo (fun q : (ℝ × ℝ) × ℝ ↦ cylMap h q.1.1 q.1.2 q.2)
      ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1) (liftedClosedTube h) :=
    fun q hq ↦ cylMap_mem_liftedClosedTube hc hp hq.2.1 hq.2.2
  have hFC : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F (cylMap h q.1.1 q.1.2 q.2))
      ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1) :=
    hF.comp (continuous_cylMap hcL).continuousOn hMaps
  obtain ⟨M, hM⟩ := hBoxC.exists_bound_of_continuousOn hFC
  let ρR := AppC.Lemma03WallPolar.unitRadialMeasure
  let ρB := AppC.Lemma03WallPolar.radialBaseMeasure (liftCircle L h) (Ico a b)
  let ρW := AppC.Lemma03WallPolar.wallParameterMeasure (Ico a b)
  have hρW_eq : ρW = volume.restrict (Ioc 0 (2 * Real.pi) ×ˢ Ico a b) := by
    unfold ρW AppC.Lemma03WallPolar.wallParameterMeasure
    rw [Measure.prod_restrict]
    rfl
  have hFiniteW : IsFiniteMeasure ρW := by
    constructor
    rw [hρW_eq, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hBaseM : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (liftCircle L h p.2 ^ 2)) :=
    ((hcL.comp continuous_snd).pow 2).measurable.ennreal_ofReal
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hcL.pow 2).continuousOn : ContinuousOn (fun z ↦ liftCircle L h z ^ 2) (Icc a b))
  have hAE_B : ∀ᵐ p ∂ρW, ENNReal.ofReal (liftCircle L h p.2 ^ 2) ≤ ENNReal.ofReal (max Mh 0) := by
    rw [hρW_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ico)] with p hp
    apply ENNReal.ofReal_le_ofReal
    have hp2 : p.2 ∈ Icc a b := Ico_subset_Icc_self hp.2
    exact ((Real.norm_of_nonneg (sq_nonneg _)).symm.trans_le (hMh p.2 hp2)).trans (le_max_left _ _)
  have hFiniteB : IsFiniteMeasure ρB := by
    constructor
    unfold ρB AppC.Lemma03WallPolar.radialBaseMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      ∫⁻ p, ENNReal.ofReal (liftCircle L h p.2 ^ 2) ∂ρW
        ≤ ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal (max Mh 0) ∂ρW := lintegral_mono_ae hAE_B
      _ = ENNReal.ofReal (max Mh 0) * ρW univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hAE_R : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), ENNReal.ofReal s ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ENNReal.ofReal_le_one.mpr hs.2
  have hFiniteR : IsFiniteMeasure ρR := by
    constructor
    unfold ρR AppC.Lemma03WallPolar.unitRadialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      ∫⁻ s, ENNReal.ofReal s ∂volume.restrict (Ioc (0 : ℝ) 1)
        ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂volume.restrict (Ioc (0 : ℝ) 1) := lintegral_mono_ae hAE_R
      _ = volume (Ioc (0 : ℝ) 1) := by simp
      _ < ⊤ := by simp
  have hAE_Box : ∀ᵐ q ∂(ρB.prod ρR), q ∈ (Ioc 0 (2 * Real.pi) ×ˢ Ico a b) ×ˢ Ioc (0 : ℝ) 1 := by
    let S₁ : Set (ℝ × ℝ) := Ioc 0 (2 * Real.pi) ×ˢ Ico a b
    let S₂ : Set ℝ := Ioc (0 : ℝ) 1
    have h1 : ρB S₁ᶜ = 0 := by
      change ρB {p | ¬ p ∈ S₁} = 0
      rw [← ae_iff]
      refine withDensity_absolutelyContinuous _ _ ?_
      rw [show AppC.Lemma03WallPolar.wallParameterMeasure (Ico a b) = volume.restrict S₁ from hρW_eq]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ico)
    have h2 : ρR S₂ᶜ = 0 := by
      change ρR {s | ¬ s ∈ S₂} = 0
      rw [← ae_iff]
      exact withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ioc)
    rw [ae_iff]
    have hSub : (S₁ ×ˢ S₂)ᶜ ⊆ (S₁ᶜ ×ˢ univ) ∪ (univ ×ˢ S₂ᶜ) := by
      intro q hq
      by_cases hq1 : q.1 ∈ S₁
      · exact Or.inr ⟨trivial, fun hq2 ↦ hq ⟨hq1, hq2⟩⟩
      · exact Or.inl ⟨hq1, trivial⟩
    refine measure_mono_null hSub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, h1, zero_mul]
    · rw [Measure.prod_prod, h2, mul_zero]
  have hAE_Box_Icc : ∀ᵐ q ∂(ρB.prod ρR), q ∈ (Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1 :=
    hAE_Box.mono fun q hq ↦ ⟨⟨Ioc_subset_Icc_self hq.1.1, Ico_subset_Icc_self hq.1.2⟩, Ioc_subset_Icc_self hq.2⟩
  have hBoxM : MeasurableSet ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1) :=
    (measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc
  have hIntProd : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ F (cylMap h q.1.1 q.1.2 q.2)) (ρB.prod ρR) := by
    refine Integrable.of_bound ?_ (max M 0) ?_
    · rw [← Measure.restrict_eq_self_of_ae_mem hAE_Box_Icc]
      exact hFC.aestronglyMeasurable hBoxM
    · filter_upwards [hAE_Box_Icc] with q hq
      exact (hM q hq).trans (le_max_left _ _)
  have hMP := AppC.Lemma03WallPolar.measurePreserving_radialLift hh (fun z ↦ hp (z : AddCircle L))
    (measurableSet_Ico : MeasurableSet (Ico a b))
  have hF_meas : AEStronglyMeasurable F
      (volume.restrict (AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico a b))) := by
    have hSub : AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico a b) ⊆ liftedClosedTube h := by
      intro x hx
      rw [mem_liftedClosedTube_iff_definingFunction_le hc hp]
      have hx2 := (mem_volumeCut_iff.1 hx).2
      change (x 0) ^ 2 + (x 1) ^ 2 - liftCircle L h (x 2) ^ 2 ≤ 0
      have hSq : (x 0) ^ 2 + (x 1) ^ 2 = ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
      rw [hSq, sub_nonpos]
      exact pow_le_pow_left₀ (norm_nonneg _) hx2.le 2
    have hClosed : IsClosed (liftedClosedTube h) :=
      isClosed_closure.preimage (continuous_periodicProjection L)
    exact (hF.aestronglyMeasurable hClosed.measurableSet).mono_measure
      (Measure.restrict_mono hSub le_rfl)
  change (∫ y, F y ∂volume.restrict (AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico a b))) = _
  have hMap : Measure.map (fun q : (ℝ × ℝ) × ℝ ↦ cylMap h q.1.1 q.1.2 q.2) (ρB.prod ρR) =
      volume.restrict (AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico a b)) := hMP.map_eq
  rw [← hMap, integral_map (continuous_cylMap hcL).measurable.aemeasurable (hMap ▸ hF_meas)]
  change (∫ q, F (cylMap h q.1.1 q.1.2 q.2) ∂(ρB.prod ρR)) = _
  rw [integral_prod _ hIntProd]
  have hStepR (p : ℝ × ℝ) :
      (∫ s, F (cylMap h p.1 p.2 s) ∂ρR) =
        ∫ s in Ioc (0 : ℝ) 1, s * F (cylMap h p.1 p.2 s) := by
    have hmR : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal s) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (measurable_id.ennreal_ofReal : Measurable fun s : ℝ ↦ ENNReal.ofReal s).aemeasurable
    change (∫ s, F (cylMap h p.1 p.2 s) ∂(volume.restrict (Ioc 0 1)).withDensity
      (fun s : ℝ ↦ ENNReal.ofReal s)) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmR
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [ENNReal.toReal_ofReal hs.1.le, smul_eq_mul]
  simp_rw [hStepR]
  unfold ρB AppC.Lemma03WallPolar.radialBaseMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ hBaseM.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hPull :
      (∫ p : ℝ × ℝ, (ENNReal.ofReal (liftCircle L h p.2 ^ 2)).toReal •
          (∫ s in Ioc (0 : ℝ) 1, s * F (cylMap h p.1 p.2 s)) ∂ρW) =
        ∫ p : ℝ × ℝ, (∫ s in Ioc (0 : ℝ) 1,
          s * (liftCircle L h p.2) ^ 2 * F (cylMap h p.1 p.2 s)) ∂ρW := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    ring
  rw [hPull]
  let g (q : (ℝ × ℝ) × ℝ) : ℝ :=
    q.2 * (liftCircle L h q.1.2) ^ 2 * F (cylMap h q.1.1 q.1.2 q.2)
  have hgCont : ContinuousOn g ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1) :=
    (continuousOn_snd.mul ((hcL.comp continuous_fst.snd).pow 2).continuousOn).mul hFC
  have hgInt : Integrable g (ρW.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hSub : (Ioc 0 (2 * Real.pi) ×ˢ Ico a b) ×ˢ Ioc (0 : ℝ) 1 ⊆
        (Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1 :=
      prod_mono (prod_mono Ioc_subset_Icc_self Ico_subset_Icc_self) Ioc_subset_Icc_self
    have hOn : IntegrableOn g ((Ioc 0 (2 * Real.pi) ×ˢ Ico a b) ×ˢ Ioc (0 : ℝ) 1) volume :=
      (hgCont.integrableOn_compact hBoxC).mono_set hSub
    rw [hρW_eq, Measure.prod_restrict]
    exact hOn
  have hSwap1 :
      (∫ p, (∫ s in Ioc (0 : ℝ) 1, g (p, s)) ∂ρW) =
        ∫ z in Ico a b, ∫ θ in Ioc 0 (2 * Real.pi), ∫ s in Ioc (0 : ℝ) 1, g ((θ, z), s) := by
    have hgB : Integrable (fun p : ℝ × ℝ ↦ ∫ s in Ioc (0 : ℝ) 1, g (p, s)) ρW :=
      hgInt.integral_prod_left
    change (∫ p, (fun q ↦ ∫ s in Ioc (0 : ℝ) 1, g (q, s)) p ∂AppC.Lemma03WallPolar.wallParameterMeasure (Ico a b)) = _
    unfold AppC.Lemma03WallPolar.wallParameterMeasure at hgB ⊢
    exact integral_prod_symm _ hgB
  change (∫ p, (∫ s in Ioc (0 : ℝ) 1, g (p, s)) ∂ρW) = _
  rw [hSwap1, restrict_Ico_eq_restrict_Ioc, intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  exact (intervalIntegral.integral_of_le zero_le_one).symm

/-- Integral over `fundamentalTube h` expressed in cylindrical coordinates `cylMap`. -/
theorem integral_fundamentalTube_eq_cylMap {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {F : Cartesian → ℝ} (hF : ContinuousOn F (liftedClosedTube h)) :
    (∫ x in fundamentalTube h, F x) =
      ∫ z in 0..L, ∫ θ in 0..2 * Real.pi, ∫ s in 0..1,
        s * (liftCircle L h z) ^ 2 * F (cylMap h θ z s) := by
  have hEq : fundamentalTube h = AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico 0 L) := by
    ext x; exact mem_fundamentalTube_iff_volumeCut hp
  rw [hEq]
  exact integral_volumeCut_eq_cylMap hh hp (Fact.out : 0 < L).le hF

private theorem divergenceOf_smulRight (φ : Cartesian →L[ℝ] ℝ) (e : Cartesian) :
    divergenceOf (φ.smulRight e) = φ e := by
  unfold divergenceOf
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
  have hRep : (∑ i : Fin 3, e i • (EuclideanSpace.single i (1 : ℝ) : Cartesian)) = e := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three]
  calc
    ∑ i : Fin 3, φ (EuclideanSpace.single i 1) * e i
      = ∑ i : Fin 3, e i * φ (EuclideanSpace.single i 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = φ (∑ i : Fin 3, e i • (EuclideanSpace.single i (1 : ℝ) : Cartesian)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ (map_smul φ (e i) _).symm
    _ = φ e := by rw [hRep]

/-- Any `C¹` field on `liftedTube h` has its classical `fderiv` as its weak derivative. -/
theorem weakDerivative_of_contDiffOn {L : ℝ} {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Cartesian → Cartesian} {G : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hu : ∀ x ∈ liftedTube h, HasFDerivAt u (G x) x)
    (hG : ContinuousOn G (liftedTube h)) :
    WeakDerivative volume (liftedTube h) u G := by
  have hcL : Continuous (liftCircle L h) := hh.continuous
  have hc : Continuous h := continuous_coinduced_dom.mpr hcL
  have huCont : ContinuousOn u (liftedTube h) := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  intro e ψ hψ hψK hψU
  let K : Set Cartesian := tsupport ψ
  have hψC1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hψD : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hψFD : Continuous (fderiv ℝ ψ) := hψC1.continuous_fderiv (by simp)
  -- Axial box [a, b] containing K
  obtain ⟨Rz, hRz⟩ := hψK.isBounded.subset_closedBall 0
  let a : ℝ := -(max Rz 0 + 1)
  let b : ℝ := max Rz 0 + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith [le_max_right Rz 0]
  have hK_z {x : Cartesian} (hx : x ∈ K) : x 2 ∈ Ioo a b := by
    have hxNorm : ‖x‖ ≤ Rz := by
      have hM := hRz hx
      rwa [mem_closedBall_zero_iff] at hM
    have hx2 : |x 2| ≤ Rz := by
      have h2 := PiLp.norm_apply_le x 2
      rw [Real.norm_eq_abs] at h2
      exact h2.trans hxNorm
    constructor <;> dsimp [a, b] <;> linarith [abs_le.mp hx2, le_max_left Rz 0]
  -- Radial cut rMax ∈ (0, 1) strictly bounding K
  let ρ : Cartesian → ℝ := fun x ↦
    ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ / liftCircle L h (x 2)
  have hρCont : Continuous ρ := by
    refine Continuous.div ?_ (hcL.comp (PiLp.continuous_apply 2 _ 2))
      (fun x ↦ (hp (x 2 : AddCircle L)).ne')
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)).norm
    fin_cases i
    · exact PiLp.continuous_apply 2 _ 0
    · exact PiLp.continuous_apply 2 _ 1
  have hρ_lt {x : Cartesian} (hx : x ∈ liftedTube h) : ρ x < 1 := by
    dsimp only [ρ]
    rw [div_lt_one (show 0 < liftCircle L h (x 2) from hp (x 2 : AddCircle L))]
    rw [mem_liftedTube_iff_definingFunction_lt hp] at hx
    have hSq : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
    have hlt : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 < liftCircle L h (x 2) ^ 2 := by
      rw [hSq]
      exact sub_neg.mp hx
    exact (sq_lt_sq₀ (norm_nonneg _) (hp (x 2 : AddCircle L)).le).mp hlt
  obtain ⟨rMax, hrMax_pos, hrMax_lt, hrMax_bound⟩ :
      ∃ rMax : ℝ, 0 < rMax ∧ rMax < 1 ∧ ∀ x ∈ K, ρ x < rMax := by
    by_cases hNE : K.Nonempty
    · obtain ⟨x₀, hx₀, hx₀_max⟩ := hψK.exists_isMaxOn hNE hρCont.continuousOn
      have hx₀_lt : ρ x₀ < 1 := hρ_lt (hψU hx₀)
      have hx₀_nonneg : 0 ≤ ρ x₀ := div_nonneg (norm_nonneg _) (hp (x₀ 2 : AddCircle L)).le
      refine ⟨(ρ x₀ + 1) / 2, by linarith, by linarith, fun x hx ↦ ?_⟩
      linarith [show ρ x ≤ ρ x₀ from hx₀_max hx]
    · rw [not_nonempty_iff_eq_empty] at hNE
      refine ⟨1 / 2, by norm_num, by norm_num, fun x hx ↦ by simp [hNE] at hx⟩
  -- For any v₀ : Cartesian, inner product with LHS + RHS vanishes
  have hInner (v₀ : Cartesian) :
      ⟪(∫ x in liftedTube h, fderiv ℝ ψ x e • u x) + ∫ x in liftedTube h, ψ x • G x e, v₀⟫_ℝ = 0 := by
    let u₁ : Cartesian → Cartesian := fun x ↦ fderiv ℝ ψ x e • u x
    let u₂ : Cartesian → Cartesian := fun x ↦ ψ x • G x e
    let F : Cartesian → ℝ := fun x ↦ ⟪u₁ x + u₂ x, v₀⟫_ℝ
    have hu1_zero {x : Cartesian} (hx : x ∉ K) : u₁ x = 0 := by
      simp [u₁, fderiv_of_notMem_tsupport ℝ hx]
    have hu2_zero {x : Cartesian} (hx : x ∉ K) : u₂ x = 0 := by
      simp [u₂, image_eq_zero_of_notMem_tsupport hx]
    have hF_zero {x : Cartesian} (hx : x ∉ K) : F x = 0 := by
      simp [F, hu1_zero hx, hu2_zero hx]
    have hContSupport (g : Cartesian → Cartesian)
        (hgU : ContinuousOn g (liftedTube h)) (hg0 : ∀ {x}, x ∉ K → g x = 0) :
        Continuous g ∧ HasCompactSupport g := by
      refine ⟨continuous_iff_continuousAt.mpr fun x ↦ ?_,
        HasCompactSupport.of_support_subset_isCompact hψK fun x hx ↦ by
          by_contra hxK; exact hx (hg0 hxK)⟩
      by_cases hx : x ∈ liftedTube h
      · exact hgU.continuousAt (hOpenU.mem_nhds hx)
      · have hxK : x ∉ K := fun hxK ↦ hx (hψU hxK)
        refine ContinuousAt.congr (continuousAt_const (y := (0 : Cartesian))) ?_
        filter_upwards [(isClosed_tsupport (f := ψ)).isOpen_compl.mem_nhds hxK] with y hy
        exact (hg0 hy).symm
    have hu1_on : ContinuousOn u₁ (liftedTube h) :=
      ((hψFD.clm_apply continuous_const).continuousOn).smul huCont
    have hu2_on : ContinuousOn u₂ (liftedTube h) :=
      hψ.continuous.continuousOn.smul (hG.clm_apply continuousOn_const)
    obtain ⟨hu1C, hu1K⟩ := hContSupport u₁ hu1_on hu1_zero
    obtain ⟨hu2C, hu2K⟩ := hContSupport u₂ hu2_on hu2_zero
    have hFC : Continuous F := (hu1C.add hu2C).inner continuous_const
    have hu1_int : IntegrableOn u₁ (liftedTube h) volume :=
      (hu1C.integrable_of_hasCompactSupport hu1K).integrableOn
    have hu2_int : IntegrableOn u₂ (liftedTube h) volume :=
      (hu2C.integrable_of_hasCompactSupport hu2K).integrableOn
    have hLHS_eq :
        ⟪(∫ x in liftedTube h, u₁ x) + ∫ x in liftedTube h, u₂ x, v₀⟫_ℝ =
          ∫ x in liftedTube h, F x := by
      have hIntSum : Integrable (fun x ↦ u₁ x + u₂ x) (volume.restrict (liftedTube h)) :=
        hu1_int.add hu2_int
      rw [← integral_add hu1_int hu2_int, real_inner_comm]
      change (innerSL ℝ v₀) (∫ x in liftedTube h, u₁ x + u₂ x) = _
      rw [← (innerSL ℝ v₀).integral_comp_comm hIntSum]
      refine setIntegral_congr_fun hOpenU.measurableSet fun x _ ↦ ?_
      change ⟪v₀, u₁ x + u₂ x⟫_ℝ = ⟪u₁ x + u₂ x, v₀⟫_ℝ
      exact real_inner_comm _ _
    let Cut := AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico a b)
    have hCut_sub : Cut ⊆ liftedTube h := by
      intro x hx
      rw [mem_liftedTube_iff_definingFunction_lt hp]
      have hSq : x 0 ^ 2 + x 1 ^ 2 = ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
      change x 0 ^ 2 + x 1 ^ 2 - liftCircle L h (x 2) ^ 2 < 0
      rw [hSq, sub_neg]
      exact pow_lt_pow_left₀ (mem_volumeCut_iff.1 hx).2 (norm_nonneg _) two_ne_zero
    have hK_sub_Cut : K ⊆ Cut := by
      intro x hx
      refine ⟨⟨(hK_z hx).1.le, (hK_z hx).2⟩, ?_⟩
      have hxU := hψU hx
      rw [mem_liftedTube_iff_definingFunction_lt hp] at hxU
      have hSq : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
      refine (sq_lt_sq₀ (norm_nonneg _) (hp (x 2 : AddCircle L)).le).mp ?_
      rw [hSq]
      exact sub_neg.mp hxU
    have hCut_eq : (∫ x in liftedTube h, F x) = ∫ x in Cut, F x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        hF_zero fun hxK ↦ hx (hψU hxK)).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          hF_zero fun hxK ↦ hx (hK_sub_Cut hxK)).symm
    have hCyl := integral_volumeCut_eq_cylMap hh hp hab hFC.continuousOn
    -- Outside s ≤ rMax, cylMap θ z s ∉ K so F = 0
    have hOutside {θ z s : ℝ} (hs : rMax ≤ s) : cylMap h θ z s ∉ K := by
      intro hxK
      have hlt := hrMax_bound _ hxK
      have hρ : ρ (cylMap h θ z s) = s := by
        have hs0 : 0 ≤ s := hrMax_pos.le.trans hs
        have hNorm : ‖(WithLp.toLp 2 ![cylMap h θ z s 0, cylMap h θ z s 1] : Transverse)‖ =
            s * liftCircle L h z := by
          have hSq : ‖(WithLp.toLp 2 ![cylMap h θ z s 0, cylMap h θ z s 1] : Transverse)‖ ^ 2 =
              (s * liftCircle L h z) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
            change (s * liftCircle L h z * Real.cos θ) ^ 2 +
              (s * liftCircle L h z * Real.sin θ) ^ 2 = _
            calc
              (s * liftCircle L h z * Real.cos θ) ^ 2 + (s * liftCircle L h z * Real.sin θ) ^ 2
                = (s * liftCircle L h z) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
              _ = (s * liftCircle L h z) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
          exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs0 (hp (z : AddCircle L)).le)).mp hSq
        change ‖(WithLp.toLp 2 ![cylMap h θ z s 0, cylMap h θ z s 1] : Transverse)‖ /
          liftCircle L h z = s
        rw [hNorm, mul_div_cancel_right₀ _
          (show liftCircle L h z ≠ 0 from (hp (z : AddCircle L)).ne')]
      linarith
    have hSplitS (z θ : ℝ) :
        (∫ s in 0..1, s * (liftCircle L h z) ^ 2 * F (cylMap h θ z s)) =
          ∫ s in 0..rMax, s * (liftCircle L h z) ^ 2 * F (cylMap h θ z s) := by
      have hZero :
          (∫ s in rMax..1, s * (liftCircle L h z) ^ 2 * F (cylMap h θ z s)) = 0 := by
        rw [intervalIntegral.integral_of_le hrMax_lt.le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        rw [hF_zero (hOutside hs.1.le), mul_zero]
      have hInt01 : IntervalIntegrable (fun s ↦ s * (liftCircle L h z) ^ 2 * F (cylMap h θ z s))
          volume 0 1 := by
        apply Continuous.intervalIntegrable
        exact (continuous_id.mul continuous_const).mul
          (hFC.comp ((continuous_cylMap hcL).comp
            ((continuous_const (y := (θ, z))).prodMk continuous_id)))
      have hrMem : rMax ∈ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le zero_le_one]
        exact ⟨hrMax_pos.le, hrMax_lt.le⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hInt01.mono_set (uIcc_subset_uIcc_left hrMem))
        (hInt01.mono_set (uIcc_subset_uIcc_right hrMem)),
        hZero, add_zero]
    -- Apply integral_cylMap_divergenceOf_eq to W(x) = (ψ x * ⟪u x, v₀⟫) • e
    let W : Cartesian → Cartesian := fun x ↦ (ψ x * ⟪u x, v₀⟫_ℝ) • e
    let DW : Cartesian → Cartesian →L[ℝ] Cartesian := fun x ↦
      (ψ x • ((innerSL ℝ v₀).comp (G x)) + ⟪u x, v₀⟫_ℝ • fderiv ℝ ψ x).smulRight e
    have hW_deriv : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ z ∈ Icc a b, ∀ s ∈ Icc 0 rMax,
        HasFDerivAt W (DW (cylMap h θ z s)) (cylMap h θ z s) := by
      intro θ _ z _ s hs
      have hxU : cylMap h θ z s ∈ liftedTube h :=
        cylMap_mem_liftedTube hp hs.1 (hs.2.trans_lt hrMax_lt)
      have h1 : HasFDerivAt ψ (fderiv ℝ ψ (cylMap h θ z s)) (cylMap h θ z s) :=
        (hψD (cylMap h θ z s)).hasFDerivAt
      have h2 : HasFDerivAt (fun y ↦ ⟪u y, v₀⟫_ℝ)
          ((innerSL ℝ v₀).comp (G (cylMap h θ z s))) (cylMap h θ z s) :=
        ((innerSL ℝ v₀).hasFDerivAt.comp (cylMap h θ z s)
          (hu (cylMap h θ z s) hxU)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ real_inner_comm _ _)
      refine ((h1.mul h2).smul_const e).congr_fderiv ?_
      ext y
      simp [DW, add_comm]
    have hDiv_eq : ∀ x : Cartesian, divergenceOf (DW x) = F x := fun x ↦ by
      rw [divergenceOf_smulRight]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        smul_eq_mul, F, u₁, u₂, inner_add_left, real_inner_smul_left]
      rw [real_inner_comm v₀ (G x e)]
      ring
    let Box := (Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc 0 rMax
    have hMapsBox : MapsTo (fun p : (ℝ × ℝ) × ℝ ↦ cylMap h p.1.1 p.1.2 p.2) Box (liftedTube h) :=
      fun p hpB ↦ cylMap_mem_liftedTube hp hpB.2.1 (hpB.2.2.trans_lt hrMax_lt)
    have hW_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ W (cylMap h p.1.1 p.1.2 p.2)) Box := by
      have huB : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ u (cylMap h p.1.1 p.1.2 p.2)) Box :=
        huCont.comp (continuous_cylMap hcL).continuousOn hMapsBox
      have hψB : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ ψ (cylMap h p.1.1 p.1.2 p.2)) Box :=
        hψ.continuous.continuousOn.comp (continuous_cylMap hcL).continuousOn (mapsTo_univ _ _)
      exact (hψB.mul (huB.inner continuousOn_const)).smul continuousOn_const
    have hG_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ DW (cylMap h p.1.1 p.1.2 p.2)) Box := by
      have hGB : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ G (cylMap h p.1.1 p.1.2 p.2)) Box :=
        hG.comp (continuous_cylMap hcL).continuousOn hMapsBox
      have huB : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ u (cylMap h p.1.1 p.1.2 p.2)) Box :=
        huCont.comp (continuous_cylMap hcL).continuousOn hMapsBox
      have hψB : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ ψ (cylMap h p.1.1 p.1.2 p.2)) Box :=
        hψ.continuous.continuousOn.comp (continuous_cylMap hcL).continuousOn (mapsTo_univ _ _)
      have hdψB : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ fderiv ℝ ψ (cylMap h p.1.1 p.1.2 p.2)) Box :=
        (hψFD.comp (continuous_cylMap hcL)).continuousOn
      let compL : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] ℝ) :=
        ContinuousLinearMap.compL ℝ Cartesian Cartesian ℝ (innerSL ℝ v₀)
      let smulR : (Cartesian →L[ℝ] ℝ) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
        (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian).flip e
      have hInnerB : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ ⟪u (cylMap h p.1.1 p.1.2 p.2), v₀⟫_ℝ) Box :=
        huB.inner (continuousOn_const (c := v₀))
      exact smulR.continuous.comp_continuousOn
        ((hψB.smul (compL.continuous.comp_continuousOn hGB)).add (hInnerB.smul hdψB))
    have hIBP := integral_cylMap_divergenceOf_eq h hh hab hrMax_pos.le hW_deriv hW_cont hG_cont
    have hW_bdry_r : ∀ θ z, W (cylMap h θ z rMax) = 0 := fun θ z ↦ by
      simp [W, image_eq_zero_of_notMem_tsupport (hOutside le_rfl)]
    have hW_bdry_b : ∀ θ s, W (cylMap h θ b s) = 0 := fun θ s ↦ by
      have hbK : cylMap h θ b s ∉ K := fun hxK ↦ by
        have hlt := (hK_z hxK).2
        change b < b at hlt
        exact lt_irrefl b hlt
      simp [W, image_eq_zero_of_notMem_tsupport hbK]
    have hW_bdry_a : ∀ θ s, W (cylMap h θ a s) = 0 := fun θ s ↦ by
      have haK : cylMap h θ a s ∉ K := fun hxK ↦ by
        have hlt := (hK_z hxK).1
        change a < a at hlt
        exact lt_irrefl a hlt
      simp [W, image_eq_zero_of_notMem_tsupport haK]
    simp only [hW_bdry_r, hW_bdry_b, hW_bdry_a, inner_zero_left, mul_zero, sub_self,
      intervalIntegral.integral_zero, add_zero] at hIBP
    rw [hLHS_eq, hCut_eq, hCyl]
    simp_rw [hSplitS, ← hDiv_eq]
    exact hIBP
  have hTot : (∫ x in liftedTube h, fderiv ℝ ψ x e • u x) + ∫ x in liftedTube h, ψ x • G x e = 0 :=
    (@inner_self_eq_zero ℝ Cartesian _ _ _
      ((∫ x in liftedTube h, fderiv ℝ ψ x e • u x) + ∫ x in liftedTube h, ψ x • G x e)).mp
      (hInner _)
  exact eq_neg_of_add_eq_zero_left hTot

end RadialDivergence

section StressIBP

private def realAdjointCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun A B ↦ by
        apply ContinuousLinearMap.ext
        intro v
        apply ext_inner_left ℝ
        intro u
        rw [ContinuousLinearMap.adjoint_inner_right, add_apply, add_apply,
          inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_right]
      map_smul' := fun c A ↦ by
        apply ContinuousLinearMap.ext
        intro v
        apply ext_inner_left ℝ
        intro u
        rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, smul_apply,
          RingHom.id_apply, real_inner_smul_left, real_inner_smul_right,
          ContinuousLinearMap.adjoint_inner_right] }
    1
    fun A ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
      by_cases hv : A.adjoint v = 0
      · change ‖A.adjoint v‖ ≤ ‖A‖ * ‖v‖; rw [hv, norm_zero]; positivity
      have hSq : ‖A.adjoint v‖ ^ 2 ≤ (‖A‖ * ‖v‖) * ‖A.adjoint v‖ := by
        calc
          ‖A.adjoint v‖ ^ 2 = ⟪A.adjoint v, A.adjoint v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪A (A.adjoint v), v⟫_ℝ := ContinuousLinearMap.adjoint_inner_right A (A.adjoint v) v
          _ = ⟪v, A (A.adjoint v)⟫_ℝ := real_inner_comm _ _
          _ ≤ ‖v‖ * ‖A (A.adjoint v)‖ := real_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖A‖ * ‖A.adjoint v‖) := by gcongr; exact A.le_opNorm _
          _ = (‖A‖ * ‖v‖) * ‖A.adjoint v‖ := by ring
      exact le_of_mul_le_mul_right (by simpa [sq] using hSq) (norm_pos_iff.mpr hv)

@[simp] theorem realAdjointCLM_apply (A : Cartesian →L[ℝ] Cartesian) :
    realAdjointCLM A = A.adjoint := rfl

private theorem adjoint_add_clm (A B : Cartesian →L[ℝ] Cartesian) :
    (A + B).adjoint = A.adjoint + B.adjoint :=
  realAdjointCLM.map_add A B

private theorem adjoint_smul_clm (c : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    (c • A).adjoint = c • A.adjoint :=
  realAdjointCLM.map_smul c A

theorem stress_selfAdjoint (η p : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    (stress η p A).adjoint = stress η p A := by
  rw [stress, strain]
  simp only [adjoint_add_clm, adjoint_smul_clm,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_adjoint]
  rw [add_comm A.adjoint A]

private theorem frobeniusPairing_id_left (H : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (ContinuousLinearMap.id ℝ Cartesian) H = divergenceOf H := by
  unfold frobeniusPairing divergenceOf
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪ContinuousLinearMap.id ℝ Cartesian (EuclideanSpace.single i 1),
      H (EuclideanSpace.single i 1)⟫_ℝ = (H (EuclideanSpace.single i 1)).ofLp i
  rw [ContinuousLinearMap.id_apply, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem frobeniusPairing_stress_eq (η p : ℝ) (G H : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (stress η p G) H =
      2 * η * frobeniusPairing (strain G) (strain H) - p * divergenceOf H := by
  have hAdd (A B : Cartesian →L[ℝ] Cartesian) :
      frobeniusPairing (A + B) H = frobeniusPairing A H + frobeniusPairing B H := by
    unfold frobeniusPairing
    simp only [add_apply, inner_add_left, Finset.sum_add_distrib]
  have hSmul (c : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
      frobeniusPairing (c • A) H = c * frobeniusPairing A H := by
    unfold frobeniusPairing
    simp only [smul_apply, real_inner_smul_left, Finset.mul_sum]
  have hStrainEq : frobeniusPairing (strain G) (strain H) = frobeniusPairing (strain G) H := by
    have hG (i j : Fin 3) : strain G (EuclideanSpace.single j 1) i =
        (G (EuclideanSpace.single j 1) i + G (EuclideanSpace.single i 1) j) / 2 :=
      AppA.Lemma02Korn.strain_entry G i j
    have hH (i j : Fin 3) : strain H (EuclideanSpace.single j 1) i =
        (H (EuclideanSpace.single j 1) i + H (EuclideanSpace.single i 1) j) / 2 :=
      AppA.Lemma02Korn.strain_entry H i j
    unfold frobeniusPairing
    change ∑ j : Fin 3, ⟪strain G (EuclideanSpace.single j 1),
        strain H (EuclideanSpace.single j 1)⟫_ℝ =
      ∑ j : Fin 3, ⟪strain G (EuclideanSpace.single j 1), H (EuclideanSpace.single j 1)⟫_ℝ
    simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, hG, hH]
    ring
  rw [stress, hAdd, hSmul, hSmul, frobeniusPairing_id_left, hStrainEq]
  ring

private def divergenceCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ)))

private theorem divergenceCLM_apply (A : Cartesian →L[ℝ] Cartesian) :
    divergenceCLM A = divergenceOf A := by
  simp [divergenceCLM, divergenceOf]

set_option maxHeartbeats 800000 in
/-- Divergence of `y ↦ stress η (p y) (fderiv ℝ u y) (ψ y)` on an open set `U`. -/
theorem div_stress_mul_test {U : Set Cartesian} (hOpen : IsOpen U) {x : Cartesian} (hx : x ∈ U)
    (η : ℝ) {u : Cartesian → Cartesian} (hu2 : ContDiffOn ℝ 2 u U)
    {p : Cartesian → ℝ} (hp1 : ContDiffOn ℝ 1 p U)
    {d : Cartesian → ℝ} (hd1 : ContDiffOn ℝ 1 d U)
    (hd : ∀ y ∈ U, divergenceOf (fderiv ℝ u y) = d y)
    {ψ : Cartesian → Cartesian} (hψ1 : ContDiffOn ℝ 1 ψ U) :
    ∃ DW : Cartesian →L[ℝ] Cartesian,
      HasFDerivAt (fun y ↦ stress η (p y) (fderiv ℝ u y) (ψ y)) DW x ∧
      divergenceOf DW =
        ⟪η • InnerProductSpace.laplacianWithin u U x + η • gradientWithin d U x -
            gradientWithin p U x, ψ x⟫_ℝ +
          frobeniusPairing (stress η (p x) (fderiv ℝ u x)) (fderiv ℝ ψ x) := by
  have hu2At : ContDiffAt ℝ 2 u x := hu2.contDiffAt (hOpen.mem_nhds hx)
  have hp1At : ContDiffAt ℝ 1 p x := hp1.contDiffAt (hOpen.mem_nhds hx)
  have hd1At : ContDiffAt ℝ 1 d x := hd1.contDiffAt (hOpen.mem_nhds hx)
  have hψ1At : ContDiffAt ℝ 1 ψ x := hψ1.contDiffAt (hOpen.mem_nhds hx)
  have huDeriv : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hu2At.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have hpDeriv : HasFDerivAt p (fderiv ℝ p x) x :=
    (hp1At.differentiableAt one_ne_zero).hasFDerivAt
  have hψDeriv : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
    (hψ1At.differentiableAt one_ne_zero).hasFDerivAt
  let Du₁ := fderiv ℝ u x
  let Du₂ := fderiv ℝ (fderiv ℝ u) x
  have hSym : ∀ a b : Cartesian, Du₂ a b = Du₂ b a :=
    fun a b ↦ (hu2At.isSymmSndFDerivAt (by simp)).eq a b
  -- Piece 1: (-p y) • ψ y
  have h1 : HasFDerivAt (fun y ↦ (-p y) • ψ y)
      ((-fderiv ℝ p x).smulRight (ψ x) + (-p x) • fderiv ℝ ψ x) x := by
    refine (hpDeriv.neg.smul hψDeriv).congr_fderiv ?_
    ext y
    simp [add_comm]
  -- Piece 2: fderiv ℝ u y (ψ y)
  have h2 : HasFDerivAt (fun y ↦ (fderiv ℝ u y) (ψ y))
      (Du₂.flip (ψ x) + Du₁.comp (fderiv ℝ ψ x)) x :=
    (huDeriv.clm_apply hψDeriv).congr_fderiv (add_comm _ _)
  -- Piece 3: (fderiv ℝ u y).adjoint (ψ y)
  have h3 : HasFDerivAt (fun y ↦ (fderiv ℝ u y).adjoint (ψ y))
      ((realAdjointCLM.comp Du₂).flip (ψ x) + Du₁.adjoint.comp (fderiv ℝ ψ x)) x :=
    ((realAdjointCLM.hasFDerivAt.comp x huDeriv).clm_apply hψDeriv).congr_fderiv (add_comm _ _)
  let DW : Cartesian →L[ℝ] Cartesian :=
    ((-fderiv ℝ p x).smulRight (ψ x) + (-p x) • fderiv ℝ ψ x) +
      η • ((Du₂.flip (ψ x) + Du₁.comp (fderiv ℝ ψ x)) +
        ((realAdjointCLM.comp Du₂).flip (ψ x) + Du₁.adjoint.comp (fderiv ℝ ψ x)))
  refine ⟨DW, ?_, ?_⟩
  · have hSum : HasFDerivAt
        (fun y ↦ (-p y) • ψ y + η • ((fderiv ℝ u y) (ψ y) + (fderiv ℝ u y).adjoint (ψ y)))
        DW x :=
      h1.add ((h2.add h3).const_smul η)
    refine hSum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [stress, strain, smul_add, smul_smul]
    ring_nf
  -- Compute divergenceOf DW
  have hDiv_add (A B : Cartesian →L[ℝ] Cartesian) :
      divergenceOf (A + B) = divergenceOf A + divergenceOf B := by
    unfold divergenceOf; simp [Finset.sum_add_distrib]
  have hDiv_smul (c : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
      divergenceOf (c • A) = c * divergenceOf A := by
    unfold divergenceOf; simp [Finset.mul_sum]
  -- 1. Pressure term
  have hGrad_p : fderiv ℝ p x (ψ x) = ⟪gradientWithin p U x, ψ x⟫_ℝ := by
    have hEq : gradientWithin p U x = (InnerProductSpace.toDual ℝ Cartesian).symm (fderiv ℝ p x) := by
      unfold gradientWithin
      rw [fderivWithin_of_isOpen hOpen hx]
    rw [hEq, InnerProductSpace.toDual_symm_apply]
  -- 2. Divergence term
  have hGrad_d : divergenceOf (Du₂ (ψ x)) = ⟪gradientWithin d U x, ψ x⟫_ℝ := by
    have hEq : gradientWithin d U x = (InnerProductSpace.toDual ℝ Cartesian).symm (fderiv ℝ d x) := by
      unfold gradientWithin
      rw [fderivWithin_of_isOpen hOpen hx]
    rw [hEq, InnerProductSpace.toDual_symm_apply]
    have hd_deriv : HasFDerivAt d (divergenceCLM.comp Du₂) x := by
      refine (divergenceCLM.hasFDerivAt.comp x huDeriv).congr_of_eventuallyEq ?_
      filter_upwards [hOpen.mem_nhds hx] with y hy
      rw [Function.comp_apply, divergenceCLM_apply, hd y hy]
    have hd_eq : fderiv ℝ d x = divergenceCLM.comp Du₂ := hd_deriv.fderiv
    rw [hd_eq, ContinuousLinearMap.comp_apply, divergenceCLM_apply]
  have hDiv_flip : divergenceOf (Du₂.flip (ψ x)) = divergenceOf (Du₂ (ψ x)) := by
    unfold divergenceOf
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ContinuousLinearMap.flip_apply, hSym]
  -- 3. Laplacian term
  have hInnerL (v : Cartesian) (i : Fin 3) : ⟪EuclideanSpace.single i 1, v⟫_ℝ = v.ofLp i := by
    simp [EuclideanSpace.inner_single_left]
  have hInnerR (v : Cartesian) (i : Fin 3) : ⟪v, EuclideanSpace.single i 1⟫_ℝ = v.ofLp i := by
    simp [EuclideanSpace.inner_single_right]
  have hLap : divergenceOf ((realAdjointCLM.comp Du₂).flip (ψ x)) =
      ⟪InnerProductSpace.laplacianWithin u U x, ψ x⟫_ℝ := by
    have hLapEq : InnerProductSpace.laplacianWithin u U x =
        ∑ i : Fin 3, Du₂ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis u
        hOpen.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedFDerivWithin_of_isOpen 2 hOpen hx, EuclideanSpace.basisFun_apply]
      simp [Du₂, iteratedFDeriv_two_apply]
    rw [hLapEq, sum_inner]
    unfold divergenceOf
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, realAdjointCLM_apply]
    change ((Du₂ (EuclideanSpace.single i 1)).adjoint (ψ x)).ofLp i =
      ⟪Du₂ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1), ψ x⟫_ℝ
    rw [← hInnerL _ i, ← ContinuousLinearMap.adjoint_inner_right]
  -- 4. Test derivative pairing term
  have hTestPair :
      (-p x) * divergenceOf (fderiv ℝ ψ x) +
        η * (divergenceOf (Du₁.comp (fderiv ℝ ψ x)) +
          divergenceOf (Du₁.adjoint.comp (fderiv ℝ ψ x))) =
        frobeniusPairing (stress η (p x) Du₁) (fderiv ℝ ψ x) := by
    have hStress_apply (v : Cartesian) :
        stress η (p x) Du₁ v = (-p x) • v + η • (Du₁ v + Du₁.adjoint v) := by
      simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply]
      rw [smul_smul, show (2 * η) * (1 / 2 : ℝ) = η by ring]
    unfold frobeniusPairing
    have h1_pair : divergenceOf (fderiv ℝ ψ x) =
        ∑ i : Fin 3, ⟪EuclideanSpace.single i 1, fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ := by
      unfold divergenceOf
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (hInnerL (fderiv ℝ ψ x (EuclideanSpace.single i 1)) i).symm
    have h2_pair : divergenceOf (Du₁.comp (fderiv ℝ ψ x)) =
        ∑ i : Fin 3, ⟪Du₁.adjoint (EuclideanSpace.single i 1),
          fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ := by
      unfold divergenceOf
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]
      change (Du₁ (fderiv ℝ ψ x (EuclideanSpace.single i 1))).ofLp i = _
      exact (hInnerL _ i).symm.trans
        (ContinuousLinearMap.adjoint_inner_left Du₁
          (fderiv ℝ ψ x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)).symm
    have h3_pair : divergenceOf (Du₁.adjoint.comp (fderiv ℝ ψ x)) =
        ∑ i : Fin 3, ⟪Du₁ (EuclideanSpace.single i 1),
          fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ := by
      unfold divergenceOf
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]
      change (Du₁.adjoint (fderiv ℝ ψ x (EuclideanSpace.single i 1))).ofLp i = _
      exact (hInnerL _ i).symm.trans
        (ContinuousLinearMap.adjoint_inner_right Du₁
          (EuclideanSpace.single i 1) (fderiv ℝ ψ x (EuclideanSpace.single i 1)))
    rw [h1_pair, h2_pair, h3_pair]
    change _ = ∑ i : Fin 3,
      ⟪stress η (p x) Du₁ (EuclideanSpace.single i 1), fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ
    simp only [hStress_apply, inner_add_left, real_inner_smul_left, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  dsimp only [DW]
  simp only [hDiv_add, hDiv_smul, divergenceOf_smulRight, neg_apply, hGrad_p, hDiv_flip, hGrad_d, hLap]
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith [hTestPair]

private theorem liftField_periodic_axial {α : Type*} {L : ℝ} (F : PeriodicSpace L → α) (x : Cartesian) :
    liftField L F (WithLp.toLp 2 ![x 0, x 1, x 2 + L]) = liftField L F x := by
  change F (periodicProjection L (WithLp.toLp 2 ![x 0, x 1, x 2 + L])) = F (periodicProjection L x)
  have hProj : periodicProjection L (WithLp.toLp 2 ![x 0, x 1, x 2 + L]) = periodicProjection L x := by
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · change ((x 2 + L : ℝ) : AddCircle L) = (x 2 : AddCircle L)
      simp
  rw [hProj]

private theorem liftField_fderiv_periodic_axial {L : ℝ} (F : PeriodicSpace L → Cartesian)
    (x : Cartesian) :
    fderiv ℝ (liftField L F) (WithLp.toLp 2 ![x 0, x 1, x 2 + L]) =
      fderiv ℝ (liftField L F) x := by
  let v : Cartesian := WithLp.toLp 2 ![0, 0, L]
  have hS_eq : (WithLp.toLp 2 ![x 0, x 1, x 2 + L] : Cartesian) = x + v := by
    ext i; fin_cases i <;> simp [v]
  have hF_comp : (fun y ↦ liftField L F (y + v)) = liftField L F := by
    funext y
    have hY : y + v = WithLp.toLp 2 ![y 0, y 1, y 2 + L] := by
      ext i; fin_cases i <;> simp [v]
    rw [hY]
    exact liftField_periodic_axial F y
  rw [hS_eq]
  have hEq : fderiv ℝ (fun y ↦ liftField L F (y + v)) x = fderiv ℝ (liftField L F) (x + v) :=
    fderiv_comp_add_right v
  rw [← hEq, hF_comp]

private theorem cylMap_periodic_axial {L : ℝ} (h : AddCircle L → ℝ) (θ z s : ℝ) :
    cylMap h θ (z + L) s = WithLp.toLp 2 ![cylMap h θ z s 0, cylMap h θ z s 1, cylMap h θ z s 2 + L] := by
  have hPer : liftCircle L h (z + L) = liftCircle L h z := by
    change h ((z + L : ℝ) : AddCircle L) = h (z : AddCircle L)
    simp
  ext i
  fin_cases i <;> simp [cylMap_eq, hPer]

private theorem cylMap_one_eq_wallParam {L : ℝ} (h : AddCircle L → ℝ) (θ z : ℝ) :
    cylMap h θ z 1 = wallParam (liftCircle L h) θ z := by
  ext i; fin_cases i <;> simp [cylMap_eq, wallParam, mul_comm]

set_option maxHeartbeats 1200000 in
/-- Cauchy stress integration by parts on `fundamentalTube h` for any `C¹` periodic
test field `ψ` on `liftedClosedTube h`. -/
theorem stress_ibp_on_fundamentalTube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z) (η : ℝ)
    {u : Velocity L} (hu2 : ContDiffOn ℝ 2 (liftField L u) (liftedTube h))
    (hu1 : ContDiffOn ℝ 1 (liftField L u) (liftedClosedTube h))
    {p : Pressure L} (hp1 : ContDiffOn ℝ 1 (liftField L p) (liftedTube h))
    (hp0 : ContinuousOn (liftField L p) (liftedClosedTube h))
    {d : Pressure L} (hd1 : ContDiffOn ℝ 1 (liftField L d) (liftedTube h))
    {dGrad : Cartesian → Cartesian} (hdGradCont : ContinuousOn dGrad (liftedClosedTube h))
    (hdGradEq : ∀ x ∈ liftedTube h, gradientWithin (liftField L d) (liftedTube h) x = dGrad x)
    {f_tot : Velocity L} (hfCont : ContinuousOn (liftField L f_tot) (liftedClosedTube h))
    (hMom : ∀ x ∈ liftedTube h,
      (-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
        gradientWithin (liftField L p) (liftedTube h) x = liftField L f_tot x)
    (hIncomp : ∀ x ∈ liftedTube h,
      divergenceOf (fderivWithin ℝ (liftField L u) (liftedTube h) x) = liftField L d x)
    {b : PeriodicSpace L → Cartesian} (hbCont : ContinuousOn (wallPullback L h b) univ)
    (hTraction : ∀ x ∈ liftedSurface h,
      stress η (liftField L p x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) = liftField L b x)
    {ψ : PeriodicSpace L → Cartesian} (hψ1 : ContDiffOn ℝ 1 (liftField L ψ) (liftedClosedTube h)) :
    (∫ x in fundamentalTube h,
        frobeniusPairing (stress η (liftField L p x)
            (fderivWithin ℝ (liftField L u) (liftedTube h) x))
          (fderivWithin ℝ (liftField L ψ) (liftedTube h) x)) =
      (∫ x in fundamentalTube h, ⟪liftField L f_tot x - η • dGrad x, liftField L ψ x⟫_ℝ) +
        tubeWallPairing L h (liftField L b) (liftField L ψ) := by
  classical
  have hL : (0 : ℝ) < L := Fact.out
  have hh1 : ContDiff ℝ 1 (liftCircle L h) := hh.of_le (by norm_num)
  have hcL : Continuous (liftCircle L h) := hh1.continuous
  have hc : Continuous h := continuous_coinduced_dom.mpr hcL
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc hp (hh1.differentiable one_ne_zero)
  have hSubCl : liftedTube h ⊆ liftedClosedTube h :=
    fun _ hx ↦ subset_closure hx
  let DuCont := fderivWithin ℝ (liftField L u) (liftedClosedTube h)
  let DψCont := fderivWithin ℝ (liftField L ψ) (liftedClosedTube h)
  have hDuCont : ContinuousOn DuCont (liftedClosedTube h) :=
    hu1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hDψCont : ContinuousOn DψCont (liftedClosedTube h) :=
    hψ1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hDu_eq {x : Cartesian} (hx : x ∈ liftedTube h) :
      fderiv ℝ (liftField L u) x = DuCont x := by
    rw [← fderivWithin_of_isOpen hOpenU hx]
    exact fderivWithin_subset hSubCl (hOpenU.uniqueDiffWithinAt hx)
      (hu1.differentiableOn one_ne_zero x (hSubCl hx))
  have hDu_eq' {x : Cartesian} (hx : x ∈ liftedTube h) :
      fderivWithin ℝ (liftField L u) (liftedTube h) x = DuCont x := by
    rw [fderivWithin_of_isOpen hOpenU hx]
    exact hDu_eq hx
  have hDψ_eq {x : Cartesian} (hx : x ∈ liftedTube h) :
      fderiv ℝ (liftField L ψ) x = DψCont x := by
    rw [← fderivWithin_of_isOpen hOpenU hx]
    exact fderivWithin_subset hSubCl (hOpenU.uniqueDiffWithinAt hx)
      (hψ1.differentiableOn one_ne_zero x (hSubCl hx))
  have hDψ_eq' {x : Cartesian} (hx : x ∈ liftedTube h) :
      fderivWithin ℝ (liftField L ψ) (liftedTube h) x = DψCont x := by
    rw [fderivWithin_of_isOpen hOpenU hx]
    exact hDψ_eq hx
  -- Continuous stress-test function and volume integrand on liftedClosedTube h
  let stressL : ℝ → (Cartesian →L[ℝ] Cartesian) → (Cartesian →L[ℝ] Cartesian) :=
    fun q A ↦ (-q) • ContinuousLinearMap.id ℝ Cartesian + (2 * η) • strain A
  have hStressCont : ContinuousOn
      (fun x ↦ stress η (liftField L p x) (DuCont x)) (liftedClosedTube h) := by
    have h1 := hp0.neg.smul (continuousOn_const (c := ContinuousLinearMap.id ℝ Cartesian))
    have h2 : ContinuousOn (fun x ↦ (2 * η) • strain (DuCont x)) (liftedClosedTube h) := by
      let strainCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
        (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + realAdjointCLM)
      exact (strainCLM.continuous.comp_continuousOn hDuCont).const_smul (2 * η)
    exact h1.add h2
  have hWextCont : ContinuousOn
      (fun x ↦ stress η (liftField L p x) (DuCont x) (liftField L ψ x)) (liftedClosedTube h) :=
    hStressCont.clm_apply (hψ1.continuousOn)
  let H : Cartesian → ℝ := fun x ↦
    frobeniusPairing (stress η (liftField L p x) (DuCont x)) (DψCont x) -
      ⟪liftField L f_tot x - η • dGrad x, liftField L ψ x⟫_ℝ
  have hHcont : ContinuousOn H (liftedClosedTube h) := by
    have hPairCont : ContinuousOn
        (fun x ↦ frobeniusPairing (stress η (liftField L p x) (DuCont x)) (DψCont x))
        (liftedClosedTube h) := by
      unfold frobeniusPairing
      refine continuousOn_finsetSum _ fun i _ ↦ ?_
      exact (hStressCont.clm_apply continuousOn_const).inner
        (hDψCont.clm_apply continuousOn_const)
    exact hPairCont.sub ((hfCont.sub (hdGradCont.const_smul η)).inner hψ1.continuousOn)
  -- Interior W is ContDiffOn ℝ 1 on liftedTube h
  let W : Cartesian → Cartesian := fun x ↦
    stress η (liftField L p x) (fderiv ℝ (liftField L u) x) (liftField L ψ x)
  have hW_c1 : ContDiffOn ℝ 1 W (liftedTube h) := by
    have hDu_c1 : ContDiffOn ℝ 1 (fderiv ℝ (liftField L u)) (liftedTube h) :=
      (hu2.fderivWithin hOpenU.uniqueDiffOn (m := 1) (by decide)).congr fun x hx ↦
        (fderivWithin_of_isOpen hOpenU hx).symm
    have hψ_U : ContDiffOn ℝ 1 (liftField L ψ) (liftedTube h) := hψ1.mono hSubCl
    have hp_U : ContDiffOn ℝ 1 (liftField L p) (liftedTube h) := hp1
    have hTerm1 : ContDiffOn ℝ 1 (fun x ↦ (-liftField L p x) • liftField L ψ x) (liftedTube h) :=
      hp_U.neg.smul hψ_U
    have hTerm2 : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ (liftField L u) x (liftField L ψ x))
        (liftedTube h) := hDu_c1.clm_apply hψ_U
    have hTerm3 : ContDiffOn ℝ 1
        (fun x ↦ (realAdjointCLM (fderiv ℝ (liftField L u) x)) (liftField L ψ x)) (liftedTube h) :=
      (realAdjointCLM.contDiff.comp_contDiffOn hDu_c1).clm_apply hψ_U
    have hAll : ContDiffOn ℝ 1
        (fun x ↦ (-liftField L p x) • liftField L ψ x +
          η • (fderiv ℝ (liftField L u) x (liftField L ψ x) +
            (realAdjointCLM (fderiv ℝ (liftField L u) x)) (liftField L ψ x)))
        (liftedTube h) :=
      hTerm1.add ((hTerm2.add hTerm3).const_smul η)
    refine hAll.congr fun x _ ↦ ?_
    simp [W, stress, strain, smul_add, smul_smul]
    ring_nf
  let GW := fderivWithin ℝ W (liftedTube h)
  have hGW_cont : ContinuousOn GW (liftedTube h) :=
    hW_c1.continuousOn_fderivWithin hOpenU.uniqueDiffOn le_rfl
  have hGW_deriv {x : Cartesian} (hx : x ∈ liftedTube h) : HasFDerivAt W (GW x) x := by
    have hD := ((hW_c1.differentiableOn one_ne_zero).differentiableAt (hOpenU.mem_nhds hx)).hasFDerivAt
    exact hD.congr_fderiv (fderivWithin_of_isOpen hOpenU hx).symm
  have hGW_div {x : Cartesian} (hx : x ∈ liftedTube h) : divergenceOf (GW x) = H x := by
    obtain ⟨DW, hDW, hDW_div⟩ := div_stress_mul_test hOpenU hx η hu2 hp1 hd1
      (fun y hy ↦ by rw [← fderivWithin_of_isOpen hOpenU hy]; exact hIncomp y hy)
      (hψ1.mono hSubCl)
    have hEq : GW x = DW := (hGW_deriv hx).unique hDW
    have hMomNeg : η • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x -
        gradientWithin (liftField L p) (liftedTube h) x = -(liftField L f_tot x) := by
      rw [← hMom x hx]; module
    rw [hEq, hDW_div, hdGradEq x hx, hDu_eq hx, hDψ_eq hx]
    have hVecEq : η • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
        η • dGrad x - gradientWithin (liftField L p) (liftedTube h) x =
        -(liftField L f_tot x - η • dGrad x) := by
      calc
        η • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x + η • dGrad x -
            gradientWithin (liftField L p) (liftedTube h) x
          = (η • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x -
              gradientWithin (liftField L p) (liftedTube h) x) + η • dGrad x := by abel_nf
        _ = -(liftField L f_tot x) + η • dGrad x := by rw [hMomNeg]
        _ = -(liftField L f_tot x - η • dGrad x) := by abel_nf
    rw [hVecEq, inner_neg_left]
    dsimp only [H]
    ring
  -- Sequence c n ↑ 1
  let c : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hc_pos (n : ℕ) : 0 < c n := by
    dsimp [c]; have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hc_lt (n : ℕ) : c n < 1 := by dsimp [c]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    have hEqC : c = fun n : ℕ ↦ (1 : ℝ) - 1 / ((n + 1 : ℕ) + 1 : ℝ) := by
      ext n; dsimp [c]; push_cast; ring
    rw [hEqC]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
  -- Exact identity for each n
  have hBoxIBP (n : ℕ) :
      (∫ z in 0..L, ∫ θ in 0..2 * Real.pi, ∫ s in 0..c n,
        s * (liftCircle L h z) ^ 2 * H (cylMap h θ z s)) =
      (∫ z in 0..L, ∫ θ in 0..2 * Real.pi,
        c n * liftCircle L h z * ⟪stress η (liftField L p (cylMap h θ z (c n)))
            (DuCont (cylMap h θ z (c n))) (liftField L ψ (cylMap h θ z (c n))), eRadial θ⟫_ℝ -
          c n ^ 2 * liftCircle L h z * deriv (liftCircle L h) z *
            ⟪stress η (liftField L p (cylMap h θ z (c n)))
              (DuCont (cylMap h θ z (c n))) (liftField L ψ (cylMap h θ z (c n))), eAxial⟫_ℝ) := by
    let Box := (Icc 0 (2 * Real.pi) ×ˢ Icc 0 L) ×ˢ Icc 0 (c n)
    have hMapsBox : MapsTo (fun q : (ℝ × ℝ) × ℝ ↦ cylMap h q.1.1 q.1.2 q.2) Box (liftedTube h) :=
      fun q hq ↦ cylMap_mem_liftedTube hp hq.2.1 (hq.2.2.trans_lt (hc_lt n))
    have hW_der : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ z ∈ Icc 0 L, ∀ s ∈ Icc 0 (c n),
        HasFDerivAt W (GW (cylMap h θ z s)) (cylMap h θ z s) :=
      fun θ _ z _ s hs ↦ hGW_deriv (cylMap_mem_liftedTube hp hs.1 (hs.2.trans_lt (hc_lt n)))
    have hW_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ W (cylMap h q.1.1 q.1.2 q.2)) Box :=
      (hW_c1.continuousOn).comp (continuous_cylMap hcL).continuousOn hMapsBox
    have hG_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ GW (cylMap h q.1.1 q.1.2 q.2)) Box :=
      hGW_cont.comp (continuous_cylMap hcL).continuousOn hMapsBox
    have hIBP := integral_cylMap_divergenceOf_eq h hh1 hL.le (hc_pos n).le hW_der hW_c hG_c
    have hPerZ (θ s : ℝ) (hs : s ∈ Icc 0 (c n)) :
        W (cylMap h θ L s) = W (cylMap h θ 0 s) := by
      have hZ : cylMap h θ (0 + L) s =
          WithLp.toLp 2 ![cylMap h θ 0 s 0, cylMap h θ 0 s 1, cylMap h θ 0 s 2 + L] :=
        cylMap_periodic_axial h θ 0 s
      rw [zero_add] at hZ
      rw [hZ]
      simp only [W, liftField_periodic_axial, liftField_fderiv_periodic_axial]
    have hHL : liftCircle L h L = liftCircle L h 0 := by
      have hPer0 : ((0 + L : ℝ) : AddCircle L) = ((0 : ℝ) : AddCircle L) := by simp
      rw [zero_add] at hPer0
      exact congrArg h hPer0
    have hZeroZ :
        (∫ θ in 0..2 * Real.pi, ∫ s in 0..c n,
          s * ((liftCircle L h L) ^ 2 * ⟪W (cylMap h θ L s), eAxial⟫_ℝ -
            (liftCircle L h 0) ^ 2 * ⟪W (cylMap h θ 0 s), eAxial⟫_ℝ)) = 0 := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun θ _ ↦ ?_
      rw [intervalIntegral.integral_of_le (hc_pos n).le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [hPerZ θ s (Ioc_subset_Icc_self hs), hHL, sub_self, mul_zero]
    rw [hZeroZ, add_zero] at hIBP
    have hLHS_congr :
        (∫ z in 0..L, ∫ θ in 0..2 * Real.pi, ∫ s in 0..c n,
          s * (liftCircle L h z) ^ 2 * divergenceOf (GW (cylMap h θ z s))) =
        ∫ z in 0..L, ∫ θ in 0..2 * Real.pi, ∫ s in 0..c n,
          s * (liftCircle L h z) ^ 2 * H (cylMap h θ z s) := by
      rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      rw [intervalIntegral.integral_of_le (hc_pos n).le,
        intervalIntegral.integral_of_le (hc_pos n).le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [hGW_div (cylMap_mem_liftedTube hp hs.1.le (hs.2.trans_lt (hc_lt n)))]
    rw [← hLHS_congr, hIBP]
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    have hxU : cylMap h θ z (c n) ∈ liftedTube h :=
      cylMap_mem_liftedTube hp (hc_pos n).le (hc_lt n)
    simp only [W, hDu_eq hxU]
  -- Dominated convergence as n → ∞ for LHS and RHS
  let BoxFull := (Icc 0 (2 * Real.pi) ×ˢ Icc 0 L) ×ˢ Icc (0 : ℝ) 1
  have hBoxFullC : IsCompact BoxFull := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hMapsFull : MapsTo (fun q : (ℝ × ℝ) × ℝ ↦ cylMap h q.1.1 q.1.2 q.2) BoxFull
      (liftedClosedTube h) := fun q hq ↦ cylMap_mem_liftedClosedTube hc hp hq.2.1 hq.2.2
  -- 1. Volume limit
  let μV := (volume.restrict (Ioc 0 L)).prod
    ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc (0 : ℝ) 1)))
  have hH_boxCont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * (liftCircle L h q.1) ^ 2 * H (cylMap h q.2.1 q.1 q.2.2))
      (Icc 0 L ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) := by
    have hSwap : ContinuousOn
        (fun q : ℝ × ℝ × ℝ ↦ cylMap h q.2.1 q.1 q.2.2)
        (Icc 0 L ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_cylMap hcL).comp
        (((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk
          (continuous_snd.comp continuous_snd)) |>.continuousOn
    have hMaps' : MapsTo (fun q : ℝ × ℝ × ℝ ↦ cylMap h q.2.1 q.1 q.2.2)
        (Icc 0 L ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) (liftedClosedTube h) :=
      fun q hq ↦ cylMap_mem_liftedClosedTube hc hp hq.2.2.1 hq.2.2.2
    exact ((continuous_snd.comp continuous_snd).continuousOn.mul
      ((hcL.comp continuous_fst).pow 2).continuousOn).mul (hHcont.comp hSwap hMaps')
  obtain ⟨MV, hMV⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
    hH_boxCont
  let gV (q : ℝ × ℝ × ℝ) : ℝ := q.2.2 * (liftCircle L h q.1) ^ 2 * H (cylMap h q.2.1 q.1 q.2.2)
  let gVn (n : ℕ) (q : ℝ × ℝ × ℝ) : ℝ := if q.2.2 ≤ c n then gV q else 0
  have hBoxV_M : MeasurableSet (Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi) ×ˢ Ioc (0 : ℝ) 1) :=
    measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hμV_eq : μV = volume.restrict (Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi) ×ˢ Ioc (0 : ℝ) 1) := by
    unfold μV; rw [Measure.prod_restrict, Measure.prod_restrict,
      ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
  have hμV_fin : IsFiniteMeasure μV := by
    constructor; rw [hμV_eq, Measure.restrict_apply_univ, Measure.volume_eq_prod,
      Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hAE_V : ∀ᵐ q ∂μV, q ∈ Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi) ×ˢ Ioc (0 : ℝ) 1 := by
    rw [hμV_eq]; exact ae_restrict_mem hBoxV_M
  have hgV_meas : AEStronglyMeasurable gV μV := by
    rw [hμV_eq]
    exact (hH_boxCont.mono (prod_mono Ioc_subset_Icc_self
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))).aestronglyMeasurable hBoxV_M
  have hV_lim : Tendsto (fun n ↦ ∫ q, gVn n q ∂μV) atTop (𝓝 (∫ q, gV q ∂μV)) := by
    have hSetM (n : ℕ) : MeasurableSet {q : ℝ × ℝ × ℝ | q.2.2 ≤ c n} :=
      measurableSet_le (continuous_snd.comp continuous_snd).measurable measurable_const
    have hgVn_eq (n : ℕ) : gVn n = ({q : ℝ × ℝ × ℝ | q.2.2 ≤ c n}).indicator gV := by
      ext q; simp [gVn, Set.indicator]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max MV 0)
      (fun n ↦ ?_) (integrable_const _) (fun n ↦ ?_) ?_
    · rw [hgVn_eq n]
      exact hgV_meas.indicator (hSetM n)
    · filter_upwards [hAE_V] with q hq
      dsimp only [gVn]
      split_ifs
      · exact (hMV q ⟨Ioc_subset_Icc_self hq.1, Ioc_subset_Icc_self hq.2.1,
          Ioc_subset_Icc_self hq.2.2⟩).trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right _ _
    · have hLt1 : ∀ᵐ q ∂μV, q.2.2 < 1 := by
        have hNull : μV {q : ℝ × ℝ × ℝ | q.2.2 = 1} = 0 := by
          have hSub : {q : ℝ × ℝ × ℝ | q.2.2 = 1} = univ ×ˢ (univ ×ˢ ({(1 : ℝ)} : Set ℝ)) := by
            ext q; simp
          rw [hSub]
          unfold μV
          rw [Measure.prod_prod, Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ,
            Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply (measurableSet_singleton 1)]
          simp
        have hNe : ∀ᵐ q ∂μV, q.2.2 ≠ 1 := by
          rw [ae_iff]
          simpa only [ne_eq, not_not] using hNull
        filter_upwards [hAE_V, hNe] with q hq hq1
        exact lt_of_le_of_ne hq.2.2.2 hq1
      filter_upwards [hLt1] with q hq1
      have hEv : ∀ᶠ n in atTop, q.2.2 ≤ c n :=
        (hc_tend.eventually (eventually_gt_nhds hq1)).mono fun n hn ↦ hn.le
      exact tendsto_const_nhds.congr' (hEv.mono fun n hn ↦ by simp [gVn, hn])
  have hgV_int : Integrable gV μV := by
    refine Integrable.of_bound hgV_meas (max MV 0) ?_
    filter_upwards [hAE_V] with q hq
    exact (hMV q ⟨Ioc_subset_Icc_self hq.1, Ioc_subset_Icc_self hq.2.1,
      Ioc_subset_Icc_self hq.2.2⟩).trans (le_max_left _ _)
  have hIter_slice {z : ℝ} (hz : z ∈ Ioc 0 L) (n : ℕ) :
      Integrable (fun p : ℝ × ℝ ↦ gVn n (z, p.1, p.2))
        ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hM2 : MeasurableSet (Ioc 0 (2 * Real.pi) ×ˢ Ioc (0 : ℝ) 1) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    have hCont2 : ContinuousOn (fun p : ℝ × ℝ ↦ gV (z, p.1, p.2))
        (Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) :=
      hH_boxCont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun p hp ↦ ⟨Ioc_subset_Icc_self hz, hp⟩)
    have hMeas2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ gV (z, p.1, p.2))
        ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hCont2.mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable hM2
    refine Integrable.of_bound ?_ (max MV 0) ?_
    · have hEqInd : (fun p : ℝ × ℝ ↦ gVn n (z, p.1, p.2)) =
          ({p : ℝ × ℝ | p.2 ≤ c n}).indicator (fun p ↦ gV (z, p.1, p.2)) := by
        ext p; simp [gVn, Set.indicator]
      rw [hEqInd]
      exact hMeas2.indicator (measurableSet_le continuous_snd.measurable measurable_const)
    · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      filter_upwards [ae_restrict_mem hM2] with p hp
      dsimp only [gVn]
      split_ifs
      · exact (hMV (z, p) ⟨Ioc_subset_Icc_self hz, Ioc_subset_Icc_self hp.1,
          Ioc_subset_Icc_self hp.2⟩).trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right _ _
  have hVn_eq (n : ℕ) :
      (∫ q, gVn n q ∂μV) =
        ∫ z in 0..L, ∫ θ in 0..2 * Real.pi, ∫ s in 0..c n, gV (z, θ, s) := by
    have hgVn_int : Integrable (gVn n) μV := by
      refine Integrable.of_bound ?_ (max MV 0) ?_
      · rw [show gVn n = ({q : ℝ × ℝ × ℝ | q.2.2 ≤ c n}).indicator gV by
          ext q; simp [gVn, Set.indicator]]
        exact hgV_meas.indicator (measurableSet_le (continuous_snd.comp continuous_snd).measurable
          measurable_const)
      · filter_upwards [hAE_V] with q hq
        dsimp only [gVn]
        split_ifs
        · exact (hMV q ⟨Ioc_subset_Icc_self hq.1, Ioc_subset_Icc_self hq.2.1,
            Ioc_subset_Icc_self hq.2.2⟩).trans (le_max_left _ _)
        · rw [norm_zero]; exact le_max_right _ _
    unfold μV
    rw [integral_prod _ hgVn_int, intervalIntegral.integral_of_le hL.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    rw [integral_prod _ (hIter_slice hz n),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    rw [intervalIntegral.integral_of_le (hc_pos n).le]
    have hSubS : Ioc 0 (c n) ⊆ Ioc 0 1 := fun s hs ↦ ⟨hs.1, hs.2.trans (hc_lt n).le⟩
    have hIndS : Set.EqOn (fun s : ℝ ↦ gVn n (z, θ, s))
        ((Ioc 0 (c n)).indicator (fun s ↦ gV (z, θ, s))) (Ioc 0 1) := by
      intro s hs
      by_cases h1 : s ≤ c n <;> simp [gVn, Set.indicator, h1, hs.1]
    rw [setIntegral_congr_fun measurableSet_Ioc hIndS, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hSubS]
  have hV_eq : (∫ q, gV q ∂μV) = ∫ x in fundamentalTube h, H x := by
    rw [integral_fundamentalTube_eq_cylMap hh1 hp hHcont]
    unfold μV
    rw [integral_prod _ hgV_int, intervalIntegral.integral_of_le hL.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    have hgV_z : Integrable (fun p : ℝ × ℝ ↦ gV (z, p.1, p.2))
        ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      have hM2 : MeasurableSet (Ioc 0 (2 * Real.pi) ×ˢ Ioc (0 : ℝ) 1) :=
        measurableSet_Ioc.prod measurableSet_Ioc
      have hOn : IntegrableOn (fun p : ℝ × ℝ ↦ gV (z, p.1, p.2))
          (Ioc 0 (2 * Real.pi) ×ˢ Ioc (0 : ℝ) 1) volume :=
        ((hH_boxCont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun p hp ↦ ⟨Ioc_subset_Icc_self hz, hp⟩)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hOn
    rw [integral_prod _ hgV_z, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    exact (intervalIntegral.integral_of_le zero_le_one).symm
  -- 2. Boundary limit
  let μB := (volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))
  have hμB_eq : μB = volume.restrict (Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi)) := by
    unfold μB; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hμB_fin : IsFiniteMeasure μB := by
    constructor; rw [hμB_eq, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let W_ext : Cartesian → Cartesian := fun x ↦
    stress η (liftField L p x) (DuCont x) (liftField L ψ x)
  have hdc : Continuous (deriv (liftCircle L h)) :=
    ((hh1.continuous_fderiv (by norm_num)).clm_apply continuous_const).congr fun _ ↦ rfl
  let gB_fn (s : ℝ) (z θ : ℝ) : ℝ :=
    s * liftCircle L h z * ⟪W_ext (cylMap h θ z s), eRadial θ⟫_ℝ -
      s ^ 2 * liftCircle L h z * deriv (liftCircle L h) z * ⟪W_ext (cylMap h θ z s), eAxial⟫_ℝ
  have hgB_boxCont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ gB_fn q.2.2 q.1 q.2.1)
      (Icc 0 L ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) := by
    have hSwap : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ cylMap h q.2.1 q.1 q.2.2)
        (Icc 0 L ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) :=
      ((continuous_cylMap hcL).comp
        (((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk
          (continuous_snd.comp continuous_snd))).continuousOn
    have hMaps' : MapsTo (fun q : ℝ × ℝ × ℝ ↦ cylMap h q.2.1 q.1 q.2.2)
        (Icc 0 L ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) (liftedClosedTube h) :=
      fun q hq ↦ cylMap_mem_liftedClosedTube hc hp hq.2.2.1 hq.2.2.2
    have hW_b : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ W_ext (cylMap h q.2.1 q.1 q.2.2))
        (Icc 0 L ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) :=
      hWextCont.comp hSwap hMaps'
    have h1 := ((continuous_snd.comp continuous_snd).mul (hcL.comp continuous_fst)).continuousOn.mul
      (hW_b.inner (continuous_eRadial.comp (continuous_fst.comp continuous_snd)).continuousOn)
    have h2 := ((((continuous_snd.comp continuous_snd).pow 2).mul
      (hcL.comp continuous_fst)).mul (hdc.comp continuous_fst)).continuousOn.mul
      (hW_b.inner (continuousOn_const (c := eAxial)))
    exact h1.sub h2
  obtain ⟨MB, hMB⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
    hgB_boxCont
  let gB_lim (q : ℝ × ℝ) : ℝ :=
    ⟪liftField L b (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1])),
      liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))⟫_ℝ *
      (liftCircle L h q.1 * Real.sqrt (1 + deriv (liftCircle L h) q.1 ^ 2))
  have hAE_B : ∀ᵐ q ∂μB, q ∈ Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi) := by
    rw [hμB_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hgB_contLim : ContinuousOn gB_lim (Icc 0 L ×ˢ Icc 0 (2 * Real.pi)) := by
    have hWallEq (θ z : ℝ) :
        tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) = cylMap h θ z 1 := by
      ext i; fin_cases i <;> simp [tubeWallPoint, cylMap_eq]
    have hWallMap : Continuous (fun q : ℝ × ℝ ↦ tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1])) := by
      simp_rw [hWallEq]
      exact (continuous_cylMap hcL).comp
        (((continuous_snd.prodMk continuous_fst).prodMk (continuous_const (y := (1 : ℝ)))))
    have hWallInCl : MapsTo (fun q : ℝ × ℝ ↦ tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))
        (Icc 0 L ×ˢ Icc 0 (2 * Real.pi)) (liftedClosedTube h) := by
      intro q _
      dsimp only
      rw [hWallEq]
      exact cylMap_mem_liftedClosedTube hc hp zero_le_one le_rfl
    have hb_c : ContinuousOn
        (fun q : ℝ × ℝ ↦ liftField L b (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1])))
        (Icc 0 L ×ˢ Icc 0 (2 * Real.pi)) := by
      have hEqb : (fun q : ℝ × ℝ ↦ liftField L b (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))) =
          fun q ↦ wallPullback L h b (q.2, q.1) := by
        funext q; rw [hWallEq, cylMap_one_eq_wallParam]; rfl
      rw [hEqb]
      exact hbCont.comp (continuous_snd.prodMk continuous_fst).continuousOn (mapsTo_univ _ _)
    have hψ_c : ContinuousOn
        (fun q : ℝ × ℝ ↦ liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1])))
        (Icc 0 L ×ˢ Icc 0 (2 * Real.pi)) :=
      hψ1.continuousOn.comp hWallMap.continuousOn hWallInCl
    have hJac : Continuous (fun q : ℝ × ℝ ↦
        liftCircle L h q.1 * Real.sqrt (1 + deriv (liftCircle L h) q.1 ^ 2)) :=
      (hcL.comp continuous_fst).mul
        ((continuous_const.add ((hdc.comp continuous_fst).pow 2)).sqrt)
    exact (hb_c.inner hψ_c).mul hJac.continuousOn
  have hgB_lim_meas : AEStronglyMeasurable gB_lim μB := by
    rw [hμB_eq]
    exact (hgB_contLim.mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_Ioc)
  have hB_lim : Tendsto (fun n ↦ ∫ q, gB_fn (c n) q.1 q.2 ∂μB) atTop (𝓝 (∫ q, gB_lim q ∂μB)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max MB 0) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ?_) ?_
    · have hContN : ContinuousOn (fun q : ℝ × ℝ ↦ gB_fn (c n) q.1 q.2)
          (Icc 0 L ×ˢ Icc 0 (2 * Real.pi)) :=
        hgB_boxCont.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
          fun q hq ↦ ⟨hq.1, hq.2, (hc_pos n).le, (hc_lt n).le⟩
      rw [hμB_eq]
      exact (hContN.mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_Ioc)
    · filter_upwards [hAE_B] with q hq
      exact (hMB (q.1, q.2, c n) ⟨Ioc_subset_Icc_self hq.1, Ioc_subset_Icc_self hq.2,
        (hc_pos n).le, (hc_lt n).le⟩).trans (le_max_left _ _)
    · filter_upwards [hAE_B] with q _
      have hWallEq : cylMap h q.2 q.1 1 = tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]) := by
        ext i; fin_cases i <;> simp [tubeWallPoint, cylMap_eq]
      have hSurf : tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]) ∈ liftedSurface h := by
        rw [← hWallEq, cylMap_one_eq_wallParam]
        change periodicProjection L (wallParam (liftCircle L h) q.2 q.1) ∈ surface h
        rw [surface_eq_radiusGraph hc hp]
        change ‖(periodicProjection L (wallParam (liftCircle L h) q.2 q.1)).1‖ =
          h (periodicProjection L (wallParam (liftCircle L h) q.2 q.1)).2
        have hNormSq : ‖(periodicProjection L (wallParam (liftCircle L h) q.2 q.1)).1‖ ^ 2 =
            liftCircle L h q.1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          change (liftCircle L h q.1 * Real.cos q.2) ^ 2 + (liftCircle L h q.1 * Real.sin q.2) ^ 2 =
            liftCircle L h q.1 ^ 2
          calc
            (liftCircle L h q.1 * Real.cos q.2) ^ 2 + (liftCircle L h q.1 * Real.sin q.2) ^ 2
              = liftCircle L h q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
            _ = liftCircle L h q.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
            _ = liftCircle L h q.1 ^ 2 := mul_one _
        exact (sq_eq_sq₀ (norm_nonneg _) (hp (q.1 : AddCircle L)).le).mp hNormSq
      have hMaps1 : ∀ᶠ n in atTop, cylMap h q.2 q.1 (c n) ∈ liftedClosedTube h :=
        Eventually.of_forall fun n ↦ cylMap_mem_liftedClosedTube hc hp (hc_pos n).le (hc_lt n).le
      have hLimPt : Tendsto (fun n ↦ cylMap h q.2 q.1 (c n)) atTop
          (𝓝 (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))) := by
        have hContS : Continuous (fun s ↦ cylMap h q.2 q.1 s) :=
          (continuous_cylMap hcL).comp
            ((continuous_const.prodMk continuous_const).prodMk continuous_id)
        rw [← hWallEq]
        exact (hContS.tendsto 1).comp hc_tend
      have hWallInCl' : tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]) ∈ liftedClosedTube h := by
        rw [← hWallEq]
        exact cylMap_mem_liftedClosedTube hc hp zero_le_one le_rfl
      have hW_lim : Tendsto (fun n ↦ W_ext (cylMap h q.2 q.1 (c n))) atTop
          (𝓝 (W_ext (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1])))) :=
        (hWextCont _ hWallInCl').tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hLimPt hMaps1)
      have hVal_lim : Tendsto (fun n ↦ gB_fn (c n) q.1 q.2) atTop
          (𝓝 (liftCircle L h q.1 * ⟪W_ext (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1])),
              eRadial q.2⟫_ℝ -
            liftCircle L h q.1 * deriv (liftCircle L h) q.1 *
              ⟪W_ext (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1])), eAxial⟫_ℝ)) := by
        have h1 := ((hc_tend.mul_const (liftCircle L h q.1)).mul
          (hW_lim.inner (tendsto_const_nhds (x := eRadial q.2))))
        have h2 := (((hc_tend.pow 2).mul_const (liftCircle L h q.1 * deriv (liftCircle L h) q.1)).mul
          (hW_lim.inner (tendsto_const_nhds (x := eAxial))))
        simpa [gB_fn, mul_assoc] using h1.sub h2
      have hPoint :
          liftCircle L h q.1 * ⟪W_ext (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1])),
              eRadial q.2⟫_ℝ -
            liftCircle L h q.1 * deriv (liftCircle L h) q.1 *
              ⟪W_ext (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1])), eAxial⟫_ℝ = gB_lim q := by
        let wall := tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1])
        let N := normalFactor (liftCircle L h) q.1
        have hN_eq : wallNormal (liftCircle L h) q.2 q.1 =
            (1 / N) • (eRadial q.2 - deriv (liftCircle L h) q.1 • eAxial) := by
          ext i; fin_cases i <;> simp [wallNormal, eRadial, eAxial, N, div_eq_inv_mul]
        have hNorm_eq : outwardNormal h (periodicProjection L wall).1 (wall 2) =
            wallNormal (liftCircle L h) q.2 q.1 := by
          have hW : wall = wallParam (liftCircle L h) q.2 q.1 := rfl
          rw [wallNormal_liftCircle h (hp (q.1 : AddCircle L)) q.2]
          rfl
        have hTrac := hTraction wall hSurf
        rw [hNorm_eq] at hTrac
        have hVec : liftCircle L h q.1 • (eRadial q.2 - deriv (liftCircle L h) q.1 • eAxial) =
            (liftCircle L h q.1 * N) • wallNormal (liftCircle L h) q.2 q.1 := by
          rw [hN_eq, smul_smul]
          have hN0 : N ≠ 0 := (normalFactor_pos _ _).ne'
          field_simp [hN0]
        have hAdj := ContinuousLinearMap.adjoint_inner_right
          (stress η (liftField L p wall) (DuCont wall)) (liftField L ψ wall)
          (wallNormal (liftCircle L h) q.2 q.1)
        rw [stress_selfAdjoint, hTrac] at hAdj
        calc
          liftCircle L h q.1 * ⟪W_ext wall, eRadial q.2⟫_ℝ -
              liftCircle L h q.1 * deriv (liftCircle L h) q.1 * ⟪W_ext wall, eAxial⟫_ℝ
            = ⟪W_ext wall, liftCircle L h q.1 • (eRadial q.2 - deriv (liftCircle L h) q.1 • eAxial)⟫_ℝ := by
                rw [inner_smul_right, inner_sub_right, inner_smul_right]
                ring
          _ = (liftCircle L h q.1 * N) * ⟪W_ext wall, wallNormal (liftCircle L h) q.2 q.1⟫_ℝ := by
                rw [hVec, inner_smul_right]
          _ = (liftCircle L h q.1 * N) * ⟪liftField L ψ wall, liftField L b wall⟫_ℝ := by
                rw [← hAdj]
          _ = gB_lim q := by
                rw [real_inner_comm]
                dsimp [gB_lim, wall, N, normalFactor]
                ring
      rwa [hPoint] at hVal_lim
  have hBn_eq (n : ℕ) :
      (∫ q, gB_fn (c n) q.1 q.2 ∂μB) =
        ∫ z in 0..L, ∫ θ in 0..2 * Real.pi, gB_fn (c n) z θ := by
    have hIntN : Integrable (fun q : ℝ × ℝ ↦ gB_fn (c n) q.1 q.2) μB := by
      have hContN : ContinuousOn (fun q : ℝ × ℝ ↦ gB_fn (c n) q.1 q.2)
          (Icc 0 L ×ˢ Icc 0 (2 * Real.pi)) :=
        hgB_boxCont.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
          fun q hq ↦ ⟨hq.1, hq.2, (hc_pos n).le, (hc_lt n).le⟩
      rw [hμB_eq]
      exact (hContN.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    unfold μB
    rw [integral_prod _ hIntN, intervalIntegral.integral_of_le hL.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
    exact (intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).symm
  have hB_eq : (∫ q, gB_lim q ∂μB) = tubeWallPairing L h (liftField L b) (liftField L ψ) := by
    have hIntLim : Integrable gB_lim μB := by
      rw [hμB_eq]
      exact (hgB_contLim.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    unfold μB tubeWallPairing
    rw [integral_prod _ hIntLim]
    simp_rw [restrict_Ico_eq_restrict_Ioc]
    rfl
  -- Combine limits
  have hEqLim : (∫ q, gV q ∂μV) = ∫ q, gB_lim q ∂μB := by
    refine tendsto_nhds_unique (hV_lim.congr' (Eventually.of_forall fun n ↦ ?_)) hB_lim
    rw [hVn_eq n, hBoxIBP n, ← hBn_eq n]
  rw [hV_eq, hB_eq] at hEqLim
  have hIntFund {F : Cartesian → ℝ} (hF : ContinuousOn F (liftedClosedTube h)) :
      IntegrableOn F (fundamentalTube h) volume := by
    obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcL.continuousOn : ContinuousOn (liftCircle L h) (Icc 0 L))
    let R := max Mh 0 + L + 1
    let K_box : Set Cartesian := Metric.closedBall 0 R ∩ liftedClosedTube h
    have hClosed_lifted : IsClosed (liftedClosedTube h) :=
      isClosed_closure.preimage (continuous_periodicProjection L)
    have hK_cpt : IsCompact K_box :=
      (isCompact_closedBall 0 R).inter_right hClosed_lifted
    have hFund_sub : fundamentalTube h ⊆ K_box := by
      intro x hx
      have hxC := (mem_fundamentalTube_iff_volumeCut hp).1 hx
      have hxV := mem_volumeCut_iff.1 hxC
      have hxCl : x ∈ liftedClosedTube h := hSubCl hx.1
      refine ⟨?_, hxCl⟩
      rw [mem_closedBall_zero_iff]
      have hx01 : x 0 ^ 2 + x 1 ^ 2 ≤ (max Mh 0) ^ 2 := by
        have hSq : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
        rw [← hSq]
        have hBd : liftCircle L h (x 2) ≤ max Mh 0 :=
          ((Real.norm_of_nonneg (hp (x 2 : AddCircle L)).le).symm.trans_le
            (hMh (x 2) (Ico_subset_Icc_self hxV.1))).trans (le_max_left _ _)
        exact pow_le_pow_left₀ (norm_nonneg _) (hxV.2.le.trans hBd) 2
      have hx2 : x 2 ^ 2 ≤ L ^ 2 := by
        have hAbs : |x 2| ≤ L := abs_le.mpr ⟨by linarith [hxV.1.1, hL.le], hxV.1.2.le⟩
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      have hSqNorm : ‖x‖ ^ 2 ≤ R ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hR : 0 ≤ max Mh 0 := le_max_right _ _
        nlinarith [sq_nonneg (max Mh 0), sq_nonneg L]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSqNorm
    exact (hF.mono inter_subset_right |>.integrableOn_compact hK_cpt).mono_set hFund_sub
  let F₁ : Cartesian → ℝ := fun x ↦
    frobeniusPairing (stress η (liftField L p x) (DuCont x)) (DψCont x)
  let F₂ : Cartesian → ℝ := fun x ↦ ⟪liftField L f_tot x - η • dGrad x, liftField L ψ x⟫_ℝ
  have hF1cont : ContinuousOn F₁ (liftedClosedTube h) := by
    unfold F₁ frobeniusPairing
    exact continuousOn_finsetSum _ fun i _ ↦
      (hStressCont.clm_apply continuousOn_const).inner (hDψCont.clm_apply continuousOn_const)
  have hF2cont : ContinuousOn F₂ (liftedClosedTube h) :=
    (hfCont.sub (hdGradCont.const_smul η)).inner hψ1.continuousOn
  have hSplitH :
      (∫ x in fundamentalTube h, H x) =
        (∫ x in fundamentalTube h,
          frobeniusPairing (stress η (liftField L p x)
              (fderivWithin ℝ (liftField L u) (liftedTube h) x))
            (fderivWithin ℝ (liftField L ψ) (liftedTube h) x)) -
        ∫ x in fundamentalTube h, ⟪liftField L f_tot x - η • dGrad x, liftField L ψ x⟫_ℝ := by
    have hH_split : (∫ x in fundamentalTube h, H x) =
        (∫ x in fundamentalTube h, F₁ x) - ∫ x in fundamentalTube h, F₂ x :=
      integral_sub (hIntFund hF1cont) (hIntFund hF2cont)
    rw [hH_split]
    congr 1
    refine setIntegral_congr_fun (measurableSet_fundamentalTube hc) fun x hx ↦ ?_
    simp only [F₁, hDu_eq' hx.1, hDψ_eq' hx.1]
  linarith [hEqLim, hSplitH]

end StressIBP

section EquivarianceAndUniqueness

theorem axisymmetricOn_of_velocityO2EquivariantOn {L : ℝ} {s : Set (PeriodicSpace L)}
    {u : Velocity L} (hu : VelocityO2EquivariantOn s u) :
    AxisymmetricOn s u :=
  fun x hx θ ↦ (hu x hx).1 θ

private theorem exists_cos_sin_of_sq_add_sq {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : |a| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
  have haL : -1 ≤ a := (abs_le.mp ha1).1
  have haR : a ≤ 1 := (abs_le.mp ha1).2
  have h1a : 1 - a ^ 2 = b ^ 2 := by linarith
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos haL haR, ?_⟩
    rw [Real.sin_arccos, h1a, Real.sqrt_sq hb]
  · refine ⟨-Real.arccos a, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos haL haR]
    · rw [Real.sin_neg, Real.sin_arccos, h1a, Real.sqrt_sq_eq_abs,
        abs_of_neg (lt_of_not_ge hb), neg_neg]

theorem swirlFreeOn_of_velocityO2EquivariantOn_closure_tube {L : ℝ} {h : AddCircle L → ℝ}
    {u : Velocity L} (hu : VelocityO2EquivariantOn (closure (tube h)) u) :
    SwirlFreeOn (closure (tube h)) u := by
  intro x hx
  by_cases hx1 : x.1 = 0
  · simp [hx1]
  let r : ℝ := ‖x.1‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hx1
  have hr_sq : x.1 0 ^ 2 + x.1 1 ^ 2 = r ^ 2 := by
    dsimp only [r]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hUnit : (x.1 0 / r) ^ 2 + (-x.1 1 / r) ^ 2 = 1 := by
    field_simp [hr_pos.ne']
    linarith [hr_sq]
  obtain ⟨θ, hCos, hSin⟩ := exists_cos_sin_of_sq_add_sq hUnit
  let y : PeriodicSpace L := (rotateTransverse θ x.1, x.2)
  have hy_norm : ‖y.1‖ = ‖x.1‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change (Real.cos θ * x.1 0 - Real.sin θ * x.1 1) ^ 2 +
        (Real.sin θ * x.1 0 + Real.cos θ * x.1 1) ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2
    have hCS := Real.cos_sq_add_sin_sq θ
    calc
      (Real.cos θ * x.1 0 - Real.sin θ * x.1 1) ^ 2 +
          (Real.sin θ * x.1 0 + Real.cos θ * x.1 1) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x.1 0 ^ 2 + x.1 1 ^ 2) := by ring
      _ = 1 * (x.1 0 ^ 2 + x.1 1 ^ 2) := by rw [hCS]
      _ = x.1 0 ^ 2 + x.1 1 ^ 2 := one_mul _
  have hy_mem : y ∈ closure (tube h) := by
    have hRotHomeo : Continuous (fun p : PeriodicSpace L ↦ (rotateTransverse θ p.1, p.2)) := by
      refine Continuous.prodMk ?_ continuous_snd
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)).sub
          (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp continuous_fst))
      · exact (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)).add
          (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp continuous_fst))
    have hRotMaps : MapsTo (fun p : PeriodicSpace L ↦ (rotateTransverse θ p.1, p.2))
        (tube h) (tube h) := by
      intro p hp
      change ‖rotateTransverse θ p.1‖ < h p.2
      have hN : ‖rotateTransverse θ p.1‖ = ‖p.1‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        change (Real.cos θ * p.1 0 - Real.sin θ * p.1 1) ^ 2 +
            (Real.sin θ * p.1 0 + Real.cos θ * p.1 1) ^ 2 = p.1 0 ^ 2 + p.1 1 ^ 2
        nlinarith [Real.cos_sq_add_sin_sq θ]
      rw [hN]; exact hp
    exact hRotMaps.closure hRotHomeo hx
  have hy1 : y.1 1 = 0 := by
    change Real.sin θ * x.1 0 + Real.cos θ * x.1 1 = 0
    rw [hSin, hCos]; ring
  have hyRef : (WithLp.toLp 2 ![y.1 0, -y.1 1], y.2) = y := by
    apply Prod.ext
    · ext i; fin_cases i
      · rfl
      · change -y.1 1 = y.1 1; rw [hy1, neg_zero]
    · rfl
  have hRefEq := (hu y hy_mem).2
  rw [hyRef] at hRefEq
  have huy1 : u y 1 = 0 := by
    have h1 := congrArg (fun v : Cartesian ↦ v 1) hRefEq
    change u y 1 = -(u y 1) at h1
    linarith
  have hRotU := (hu x hx).1 θ
  have hRot1 := congrArg (fun v : Cartesian ↦ v 1) hRotU
  change u y 1 = Real.sin θ * u x 0 + Real.cos θ * u x 1 at hRot1
  rw [huy1, hSin, hCos] at hRot1
  have hScaled : (-x.1 1 * u x 0 + x.1 0 * u x 1) / r = 0 := by
    calc
      (-x.1 1 * u x 0 + x.1 0 * u x 1) / r
        = -x.1 1 / r * u x 0 + x.1 0 / r * u x 1 := by ring
      _ = 0 := hRot1.symm
  exact (div_eq_zero_iff.mp hScaled).resolve_right hr_pos.ne'

theorem velocityO2EquivariantOn_of_axisymmetric_swirlFree_closure_tube {L : ℝ}
    {h : AddCircle L → ℝ} {u : Velocity L}
    (hAxis : AxisymmetricOn (closure (tube h)) u)
    (hSwirl : SwirlFreeOn (closure (tube h)) u) :
    VelocityO2EquivariantOn (closure (tube h)) u := by
  intro x hx
  refine ⟨hAxis x hx, ?_⟩
  by_cases hx1 : x.1 = 0
  · have hZero : (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) = x := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [hx1]
      · rfl
    have hPi := hAxis x hx Real.pi
    have hPi0 : (rotateTransverse Real.pi x.1, x.2) = x := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [rotateTransverse, hx1]
      · rfl
    rw [hPi0] at hPi
    have hu0 : u x 0 = 0 := by
      have h0 := congrArg (fun v : Cartesian ↦ v 0) hPi
      change u x 0 = Real.cos Real.pi * u x 0 - Real.sin Real.pi * u x 1 at h0
      simp only [Real.cos_pi, Real.sin_pi] at h0
      linarith
    have hu1 : u x 1 = 0 := by
      have h1 := congrArg (fun v : Cartesian ↦ v 1) hPi
      change u x 1 = Real.sin Real.pi * u x 0 + Real.cos Real.pi * u x 1 at h1
      simp only [Real.cos_pi, Real.sin_pi] at h1
      linarith
    rw [hZero]
    ext i; fin_cases i <;> simp [hu0, hu1]
  · let r2 : ℝ := x.1 0 ^ 2 + x.1 1 ^ 2
    have hr2_pos : 0 < r2 := by
      have hNorm : 0 < ‖x.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx1)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hNorm
      exact hNorm
    let c : ℝ := (x.1 0 ^ 2 - x.1 1 ^ 2) / r2
    let s : ℝ := -(2 * x.1 0 * x.1 1) / r2
    have hUnit : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]
      field_simp [hr2_pos.ne']
      dsimp only [r2]; ring
    obtain ⟨θ, hCos, hSin⟩ := exists_cos_sin_of_sq_add_sq hUnit
    have hRotX : (rotateTransverse θ x.1, x.2) = (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) := by
      apply Prod.ext
      · ext i; fin_cases i
        · change Real.cos θ * x.1 0 - Real.sin θ * x.1 1 = x.1 0
          rw [hCos, hSin]; dsimp only [c, s]
          field_simp [hr2_pos.ne']; dsimp only [r2]; ring
        · change Real.sin θ * x.1 0 + Real.cos θ * x.1 1 = -x.1 1
          rw [hCos, hSin]; dsimp only [c, s]
          field_simp [hr2_pos.ne']; dsimp only [r2]; ring
      · rfl
    have hAx := hAxis x hx θ
    rw [hRotX] at hAx
    rw [hAx]
    have hSw := hSwirl x hx
    ext i; fin_cases i
    · change Real.cos θ * u x 0 - Real.sin θ * u x 1 = u x 0
      rw [hCos, hSin]; dsimp only [c, s]
      field_simp [hr2_pos.ne']
      dsimp only [r2]
      linear_combination 2 * x.1 1 * hSw
    · change Real.sin θ * u x 0 + Real.cos θ * u x 1 = -u x 1
      rw [hCos, hSin]; dsimp only [c, s]
      field_simp [hr2_pos.ne']
      dsimp only [r2]
      linear_combination 2 * x.1 0 * hSw
    · rfl

private theorem liftField_periodic_zsmul {α : Type*} {L : ℝ} (F : PeriodicSpace L → α)
    (n : ℤ) (x : Cartesian) :
    liftField L F (x + WithLp.toLp 2 ![0, 0, n • L]) = liftField L F x := by
  change F (periodicProjection L (x + WithLp.toLp 2 ![0, 0, n • L])) = F (periodicProjection L x)
  have hProj : periodicProjection L (x + WithLp.toLp 2 ![0, 0, n • L]) = periodicProjection L x := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [periodicProjection]
    · change ((x 2 + n • L : ℝ) : AddCircle L) = (x 2 : AddCircle L)
      exact QuotientAddGroup.eq.mpr ⟨-n, by simp [zsmul_eq_mul]⟩
  rw [hProj]

private theorem liftField_fderiv_periodic_zsmul {L : ℝ} (F : PeriodicSpace L → Cartesian)
    (n : ℤ) (x : Cartesian) :
    fderiv ℝ (liftField L F) (x + WithLp.toLp 2 ![0, 0, n • L]) =
      fderiv ℝ (liftField L F) x := by
  let v : Cartesian := WithLp.toLp 2 ![0, 0, n • L]
  have hF : (fun y ↦ liftField L F (y + v)) = liftField L F :=
    funext fun y ↦ liftField_periodic_zsmul F n y
  have hEq : fderiv ℝ (fun y ↦ liftField L F (y + v)) x = fderiv ℝ (liftField L F) (x + v) :=
    fderiv_comp_add_right v
  rw [← hEq, hF]

private theorem mem_liftedTube_zsmul {L : ℝ} {h : AddCircle L → ℝ} (n : ℤ) (x : Cartesian) :
    x + WithLp.toLp 2 ![0, 0, n • L] ∈ liftedTube h ↔ x ∈ liftedTube h := by
  change periodicProjection L (x + WithLp.toLp 2 ![0, 0, n • L]) ∈ tube h ↔
    periodicProjection L x ∈ tube h
  have hProj : periodicProjection L (x + WithLp.toLp 2 ![0, 0, n • L]) = periodicProjection L x := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [periodicProjection]
    · change ((x 2 + n • L : ℝ) : AddCircle L) = (x 2 : AddCircle L)
      exact QuotientAddGroup.eq.mpr ⟨-n, by simp [zsmul_eq_mul]⟩
  rw [hProj]

private lemma cartesian_eq_sum_single (v : Cartesian) :
    v = ∑ j : Fin 3, (v j) • EuclideanSpace.single j (1 : ℝ) := by
  ext m
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases m <;> simp [EuclideanSpace.single]

private lemma hasDerivAt_line (c v : Cartesian) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s • v + c) v t := by
  have h := ((hasDerivAt_id' t).smul_const v).add_const c
  rwa [one_smul] at h

set_option maxHeartbeats 400000 in
/-- Self-contained classical uniqueness on `closure (tube h)`: any `C²`/`C¹`
axisymmetric swirl-free homogeneous Stokes solution with zero axial flux vanishes. -/
theorem sameStokesFields_of_zero_homogeneous {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z) {η : ℝ} (hη : 0 < η)
    {u : Velocity L} {p : Pressure L} {ℓ : ℝ}
    (hu2 : ContDiffOn ℝ 2 (liftField L u) (liftedTube h))
    (hu1 : ContDiffOn ℝ 1 (liftField L u) (liftedClosedTube h))
    (hp1 : ContDiffOn ℝ 1 (liftField L p) (liftedTube h))
    (hp0 : ContinuousOn (liftField L p) (liftedClosedTube h))
    (hAxis : AxisymmetricOn (closure (tube h)) u)
    (hSwirl : SwirlFreeOn (closure (tube h)) u)
    (hMom : ∀ x ∈ liftedTube h,
      (-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
        gradientWithin (liftField L p) (liftedTube h) x =
        ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (hIncomp : ∀ x ∈ liftedTube h,
      divergenceOf (fderivWithin ℝ (liftField L u) (liftedTube h) x) = 0)
    (hTraction : ∀ x ∈ liftedSurface h,
      stress η (liftField L p x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) = 0)
    (hAxial : (∫ x in fundamentalTube h, liftField L u x 2) = 0) :
    (∀ x ∈ closure (tube h), u x = 0 ∧ p x = 0) ∧ ℓ = 0 := by
  classical
  have hL : (0 : ℝ) < L := Fact.out
  have hh1 : ContDiff ℝ 1 (liftCircle L h) := hh.of_le (by norm_num)
  have hcL : Continuous (liftCircle L h) := hh1.continuous
  have hc : Continuous h := continuous_coinduced_dom.mpr hcL
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc hp (hh1.differentiable one_ne_zero)
  have hSubCl : liftedTube h ⊆ liftedClosedTube h := fun _ hx ↦ subset_closure hx
  -- 1. Energy identity via stress_ibp_on_fundamentalTube tested against ψ = u
  let f_tot : Velocity L := fun _ ↦ ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hIBP := stress_ibp_on_fundamentalTube hh hp η hu2 hu1 hp1 hp0
    (d := (0 : PeriodicSpace L → ℝ)) contDiffOn_const (dGrad := fun _ ↦ (0 : Cartesian))
    continuousOn_const
    (fun x hx ↦ by
      have hd : HasFDerivWithinAt (fun _ : Cartesian ↦ (0 : ℝ)) 0 (liftedTube h) x :=
        hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℝ) x (liftedTube h)
      change (InnerProductSpace.toDual ℝ Cartesian).symm
        (fderivWithin ℝ (fun _ : Cartesian ↦ (0 : ℝ)) (liftedTube h) x) = 0
      rw [hd.fderivWithin (hOpenU.uniqueDiffWithinAt hx), map_zero])
    (f_tot := f_tot) continuousOn_const
    hMom hIncomp (b := 0) continuousOn_const (fun x hx ↦ hTraction x hx) hu1
  have hRHS :
      (∫ x in fundamentalTube h, ⟪liftField L f_tot x - η • (0 : Cartesian), liftField L u x⟫_ℝ) +
        tubeWallPairing L h (liftField L (0 : PeriodicSpace L → Cartesian)) (liftField L u) = 0 := by
    have hWall0 : tubeWallPairing L h (liftField L (0 : PeriodicSpace L → Cartesian))
        (liftField L u) = 0 := by
      unfold tubeWallPairing
      refine setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦
        setIntegral_eq_zero_of_forall_eq_zero fun θ _ ↦ ?_
      simp [liftField]
    have hVol :
        (∫ x in fundamentalTube h, ⟪liftField L f_tot x - η • (0 : Cartesian), liftField L u x⟫_ℝ) =
          ℓ * ∫ x in fundamentalTube h, liftField L u x 2 := by
      have hFun : (fun x : Cartesian ↦
          ⟪liftField L f_tot x - η • (0 : Cartesian), liftField L u x⟫_ℝ) =
          fun x ↦ ℓ * liftField L u x 2 := by
        funext x
        change ⟪ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) - η • (0 : Cartesian),
          liftField L u x⟫_ℝ = ℓ * liftField L u x 2
        simp only [smul_zero, sub_zero, real_inner_smul_left,
          EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [hFun, integral_const_mul]
    rw [hVol, hWall0, hAxial, mul_zero, add_zero]
  have hLHS :
      (∫ x in fundamentalTube h,
        frobeniusPairing (stress η (liftField L p x)
            (fderivWithin ℝ (liftField L u) (liftedTube h) x))
          (fderivWithin ℝ (liftField L u) (liftedTube h) x)) =
        ∫ x in fundamentalTube h,
          2 * η * strainDensity (fderivWithin ℝ (liftField L u) (liftedTube h) x) := by
    refine setIntegral_congr_fun (measurableSet_fundamentalTube hc) fun x hx ↦ ?_
    rw [frobeniusPairing_stress_eq, hIncomp x hx.1, mul_zero, sub_zero]
    have hDiag : frobeniusPairing (strain (fderivWithin ℝ (liftField L u) (liftedTube h) x))
        (strain (fderivWithin ℝ (liftField L u) (liftedTube h) x)) =
        strainDensity (fderivWithin ℝ (liftField L u) (liftedTube h) x) := by
      unfold strainDensity gradientDensity frobeniusPairing
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact real_inner_self_eq_norm_sq _
    rw [hDiag]
  have hEnergy :
      (∫ x in fundamentalTube h,
        2 * η * strainDensity (fderiv ℝ (liftField L u) x)) = 0 := by
    rw [hLHS, hRHS] at hIBP
    rw [← hIBP]
    refine setIntegral_congr_fun (measurableSet_fundamentalTube hc) fun x hx ↦ ?_
    rw [fderivWithin_of_isOpen hOpenU hx.1]
  -- 2. Vanishing of strain(Du) everywhere on liftedTube h
  let DuCont := fderivWithin ℝ (liftField L u) (liftedClosedTube h)
  have hDuCont : ContinuousOn DuCont (liftedClosedTube h) :=
    hu1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hDu_eq {x : Cartesian} (hx : x ∈ liftedTube h) :
      fderiv ℝ (liftField L u) x = DuCont x := by
    rw [← fderivWithin_of_isOpen hOpenU hx]
    exact fderivWithin_subset hSubCl (hOpenU.uniqueDiffWithinAt hx)
      (hu1.differentiableOn one_ne_zero x (hSubCl hx))
  have hStrainDensityCont : ContinuousOn (fun x ↦ 2 * η * strainDensity (DuCont x))
      (liftedClosedTube h) := by
    refine continuousOn_const.mul ?_
    unfold strainDensity gradientDensity
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    let strainCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + realAdjointCLM)
    have hSC : ContinuousOn (fun x ↦ strain (DuCont x)) (liftedClosedTube h) :=
      strainCLM.continuous.comp_continuousOn hDuCont
    exact ((hSC.clm_apply continuousOn_const).norm).pow 2
  have hStrainInt : IntegrableOn (fun x ↦ 2 * η * strainDensity (fderiv ℝ (liftField L u) x))
      (fundamentalTube h) volume := by
    obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcL.continuousOn : ContinuousOn (liftCircle L h) (Icc 0 L))
    let K_box : Set Cartesian := Metric.closedBall 0 (max Mh 0 + L + 1) ∩ liftedClosedTube h
    have hK_cpt : IsCompact K_box :=
      (isCompact_closedBall 0 _).inter_right (isClosed_closure.preimage (continuous_periodicProjection L))
    have hFund_sub : fundamentalTube h ⊆ K_box := by
      intro x hx
      have hxC := (mem_fundamentalTube_iff_volumeCut hp).1 hx
      have hxV := mem_volumeCut_iff.1 hxC
      refine ⟨?_, hSubCl hx.1⟩
      rw [mem_closedBall_zero_iff]
      have hx01 : x 0 ^ 2 + x 1 ^ 2 ≤ (max Mh 0) ^ 2 := by
        have hSq : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
        rw [← hSq]
        have hBd : liftCircle L h (x 2) ≤ max Mh 0 :=
          ((Real.norm_of_nonneg (hp (x 2 : AddCircle L)).le).symm.trans_le
            (hMh (x 2) (Ico_subset_Icc_self hxV.1))).trans (le_max_left _ _)
        exact pow_le_pow_left₀ (norm_nonneg _) (hxV.2.le.trans hBd) 2
      have hx2 : x 2 ^ 2 ≤ L ^ 2 := by
        have hAbs : |x 2| ≤ L := abs_le.mpr ⟨by linarith [hxV.1.1, hL.le], hxV.1.2.le⟩
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      have hSqNorm : ‖x‖ ^ 2 ≤ (max Mh 0 + L + 1) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hR : 0 ≤ max Mh 0 := le_max_right _ _
        nlinarith [sq_nonneg (max Mh 0), sq_nonneg L]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSqNorm
    have hOn : IntegrableOn (fun x ↦ 2 * η * strainDensity (DuCont x)) (fundamentalTube h)
        volume :=
      ((hStrainDensityCont.mono inter_subset_right).integrableOn_compact hK_cpt).mono_set
        hFund_sub
    refine hOn.congr_fun (fun x hx ↦ ?_) (measurableSet_fundamentalTube hc)
    rw [hDu_eq hx.1]
  have hStrainZero_open : ∀ x ∈ fundamentalTube h ∩ {x : Cartesian | 0 < x 2 ∧ x 2 < L},
      strain (fderiv ℝ (liftField L u) x) = 0 := by
    intro x hx
    let interiorF : Set Cartesian := liftedTube h ∩ {y : Cartesian | 0 < y 2 ∧ y 2 < L}
    have hOpenI : IsOpen interiorF :=
      hOpenU.inter ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2)))
    have hxI : x ∈ interiorF := ⟨hx.1.1, hx.2.1, hx.2.2⟩
    have hIntSub : interiorF ⊆ fundamentalTube h := by
      intro y hy; refine ⟨hy.1, ?_⟩
      change y 2 ∈ Ico 0 L
      exact ⟨hy.2.1.le, hy.2.2⟩
    have hNonneg : ∀ y ∈ fundamentalTube h, 0 ≤ 2 * η * strainDensity (fderiv ℝ (liftField L u) y) :=
      fun y _ ↦ mul_nonneg (by positivity) (strainDensity_nonneg _)
    have hDense0 : 2 * η * strainDensity (fderiv ℝ (liftField L u) x) = 0 := by
      by_contra hNe
      have hPos : 0 < 2 * η * strainDensity (fderiv ℝ (liftField L u) x) :=
        lt_of_le_of_ne (hNonneg x hx.1) (Ne.symm hNe)
      have hContI : ContinuousOn (fun y ↦ 2 * η * strainDensity (fderiv ℝ (liftField L u) y))
          interiorF := by
        refine hStrainDensityCont.mono (fun y hy ↦ hSubCl hy.1) |>.congr fun y hy ↦ ?_
        rw [hDu_eq hy.1]
      obtain ⟨r, hr, hrBall⟩ := Metric.mem_nhds_iff.mp (hOpenI.mem_nhds hxI)
      have hTen := (hContI x hxI).tendsto
      obtain ⟨δ, hδ, hδBall⟩ := Metric.tendsto_nhdsWithin_nhds.mp hTen
        (2 * η * strainDensity (fderiv ℝ (liftField L u) x) / 2) (by linarith)
      let ρ := min r δ
      have hρ : 0 < ρ := lt_min hr hδ
      have hBallSub : Metric.ball x ρ ⊆ fundamentalTube h :=
        fun y hy ↦ hIntSub (hrBall (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hy)
          (min_le_left _ _))))
      have hBallLower : ∀ y ∈ Metric.ball x ρ,
          2 * η * strainDensity (fderiv ℝ (liftField L u) x) / 2 ≤
            2 * η * strainDensity (fderiv ℝ (liftField L u) y) := by
        intro y hy
        have hyI : y ∈ interiorF :=
          hrBall (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)))
        have hd : dist y x < δ := lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
        have hDist := hδBall hyI hd
        rw [Real.dist_eq, abs_lt] at hDist
        linarith
      have hIntBall : (2 * η * strainDensity (fderiv ℝ (liftField L u) x) / 2) *
          (volume (Metric.ball x ρ)).toReal ≤
          ∫ y in Metric.ball x ρ, 2 * η * strainDensity (fderiv ℝ (liftField L u) y) := by
        have hMeas : (∫ _ in Metric.ball x ρ,
            (2 * η * strainDensity (fderiv ℝ (liftField L u) x) / 2)) ≤
            ∫ y in Metric.ball x ρ, 2 * η * strainDensity (fderiv ℝ (liftField L u) y) :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
            (hStrainInt.mono_set hBallSub) measurableSet_ball hBallLower
        rwa [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def] at hMeas
      have hVolPos : 0 < (volume (Metric.ball x ρ)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume x hρ).ne' measure_ball_lt_top.ne
      have hBallLeFund : (∫ y in Metric.ball x ρ, 2 * η * strainDensity (fderiv ℝ (liftField L u) y)) ≤
          ∫ y in fundamentalTube h, 2 * η * strainDensity (fderiv ℝ (liftField L u) y) :=
        setIntegral_mono_set hStrainInt (Eventually.of_forall fun y ↦
          mul_nonneg (by positivity) (strainDensity_nonneg _))
          (LE.le.eventuallyLE hBallSub)
      linarith [mul_pos (by linarith : 0 < 2 * η * strainDensity (fderiv ℝ (liftField L u) x) / 2) hVolPos]
    have hSD0 : strainDensity (fderiv ℝ (liftField L u) x) = 0 :=
      (mul_eq_zero.mp hDense0).resolve_left (by positivity)
    ext v i
    have hEach (j : Fin 3) : strain (fderiv ℝ (liftField L u) x) (EuclideanSpace.single j 1) = 0 := by
      have hSum0 : ∑ k : Fin 3, ‖strain (fderiv ℝ (liftField L u) x) (EuclideanSpace.single k 1)‖ ^ 2 = 0 :=
        hSD0
      have hTerm0 := Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _) |>.mp hSum0 j
        (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hTerm0)
    have hRep : v = ∑ j : Fin 3, (v j) • EuclideanSpace.single j (1 : ℝ) :=
      cartesian_eq_sum_single v
    conv_lhs => rw [hRep, map_sum]
    simp only [map_smul, hEach, smul_zero, Finset.sum_const_zero, zero_apply]
  have hStrainZero_tube : ∀ x ∈ liftedTube h, strain (fderiv ℝ (liftField L u) x) = 0 := by
    intro x hx
    let k : ℤ := -⌊x 2 / L⌋
    let shift : Cartesian := WithLp.toLp 2 ![0, 0, k • L]
    let x' : Cartesian := x + shift
    have hx' : x' ∈ fundamentalTube h := by
      refine ⟨(mem_liftedTube_zsmul k x).mpr hx, ?_⟩
      show x' 2 ∈ Ico 0 L
      have hx'2 : x' 2 = x 2 + (k : ℝ) * L := by simp [x', shift, zsmul_eq_mul]
      have hFloor := Int.fract_nonneg (x 2 / L)
      have hFloorLt := Int.fract_lt_one (x 2 / L)
      have hx2 : x 2 + (k : ℝ) * L = L * Int.fract (x 2 / L) := by
        dsimp only [k, Int.fract]; push_cast; field_simp [hL.ne']; ring
      rw [hx'2, hx2]
      exact ⟨mul_nonneg hL.le hFloor, mul_lt_of_lt_one_right hL hFloorLt⟩
    have hEqF : fderiv ℝ (liftField L u) x = fderiv ℝ (liftField L u) x' :=
      (liftField_fderiv_periodic_zsmul u k x).symm
    rw [hEqF]
    by_cases hz0 : x' 2 = 0
    · obtain ⟨δ₀, hδ₀, hBall₀⟩ := Metric.mem_nhds_iff.mp (hOpenU.mem_nhds hx'.1)
      let e2 : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
      have he2_norm : ‖e2‖ = 1 := by simp [e2]
      have hLimStrain : Tendsto (fun t : ℝ ↦ strain (fderiv ℝ (liftField L u) (x' + t • e2)))
          (𝓝[>] (0 : ℝ)) (𝓝 (strain (fderiv ℝ (liftField L u) x'))) := by
        have hContDu : ContinuousOn (fun y ↦ strain (DuCont y)) (liftedClosedTube h) := by
          let strainCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
            (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + realAdjointCLM)
          exact strainCLM.continuous.comp_continuousOn hDuCont
        have hLimPt : Tendsto (fun t : ℝ ↦ x' + t • e2) (𝓝[>] (0 : ℝ)) (𝓝 x') := by
          have hT : Tendsto (fun t : ℝ ↦ x' + t • e2) (𝓝[>] (0 : ℝ)) (𝓝 (x' + (0 : ℝ) • e2)) :=
            tendsto_nhdsWithin_of_tendsto_nhds
              ((continuous_const.add (continuous_id.smul continuous_const)).tendsto (0 : ℝ))
          rwa [zero_smul, add_zero] at hT
        have hEvIn : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), x' + t • e2 ∈ liftedTube h := by
          filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
          refine hBall₀ ?_
          rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, he2_norm, mul_one,
            Real.norm_of_nonneg ht.1.le]
          exact ht.2
        have hTen := ((hContDu x' (hSubCl hx'.1)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ ↦ x' + t • e2)
            hLimPt (hEvIn.mono fun _ hy ↦ hSubCl hy)))
        rw [← hDu_eq hx'.1] at hTen
        refine hTen.congr' (hEvIn.mono fun t ht ↦ ?_)
        change strain (DuCont (x' + t • e2)) = strain (fderiv ℝ (liftField L u) (x' + t • e2))
        rw [hDu_eq ht]
      have hEvZero : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), strain (fderiv ℝ (liftField L u) (x' + t • e2)) = 0 := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ hL)] with t ht
        have hx't : x' + t • e2 ∈ liftedTube h := by
          refine hBall₀ ?_
          rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, he2_norm, mul_one,
            Real.norm_of_nonneg ht.1.le]
          exact ht.2.trans_le (min_le_left _ _)
        have hz_eq : (x' + t • e2) 2 = t := by
          simp [e2, hz0]
        refine hStrainZero_open _ ⟨⟨hx't, ?_⟩, ?_, ?_⟩
        · change (x' + t • e2) 2 ∈ Ico 0 L
          rw [hz_eq]
          exact ⟨ht.1.le, ht.2.trans_le (min_le_right _ _)⟩
        · rw [hz_eq]; exact ht.1
        · rw [hz_eq]; exact ht.2.trans_le (min_le_right _ _)
      exact tendsto_nhds_unique hLimStrain (tendsto_const_nhds.congr' (hEvZero.mono fun _ h ↦ h.symm))
    · exact hStrainZero_open x' ⟨hx', lt_of_le_of_ne hx'.2.1 (Ne.symm hz0), hx'.2.2⟩
  -- 3. Vanishing of the second derivative of liftField L u on liftedTube h
  have hSndZero : ∀ x ∈ liftedTube h, fderiv ℝ (fderiv ℝ (liftField L u)) x = 0 := by
    intro x hx
    have hu2At : ContDiffAt ℝ 2 (liftField L u) x := hu2.contDiffAt (hOpenU.mem_nhds hx)
    have hDuDeriv : HasFDerivAt (fderiv ℝ (liftField L u))
        (fderiv ℝ (fderiv ℝ (liftField L u)) x) x :=
      ((hu2At.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
    let D₂ := fderiv ℝ (fderiv ℝ (liftField L u)) x
    have hSym : ∀ a b : Cartesian, D₂ a b = D₂ b a :=
      fun a b ↦ (hu2At.isSymmSndFDerivAt (by simp)).eq a b
    have hSkew (a b c : Cartesian) : ⟪D₂ a b, c⟫_ℝ + ⟪D₂ a c, b⟫_ℝ = 0 := by
      let Φ : Cartesian → ℝ := fun y ↦
        ⟪fderiv ℝ (liftField L u) y b, c⟫_ℝ + ⟪fderiv ℝ (liftField L u) y c, b⟫_ℝ
      have hΦ0 : ∀ y ∈ liftedTube h, Φ y = 0 := by
        intro y hy
        have hS := congrArg (fun T : Cartesian →L[ℝ] Cartesian ↦ ⟪T b, c⟫_ℝ) (hStrainZero_tube y hy)
        simp only [strain, smul_apply, add_apply, real_inner_smul_left, inner_add_left, zero_apply,
          inner_zero_left] at hS
        have hAdj := ContinuousLinearMap.adjoint_inner_left (fderiv ℝ (liftField L u) y) c b
        dsimp only [Φ]
        linarith [hAdj.trans (real_inner_comm _ _)]
      have hΦev : Φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hOpenU.mem_nhds hx] with y hy
        exact hΦ0 y hy
      have hD_term (v₁ v₂ : Cartesian) :
          HasFDerivAt (fun y ↦ ⟪fderiv ℝ (liftField L u) y v₁, v₂⟫_ℝ)
            ((innerSL ℝ v₂).comp (D₂.flip v₁)) x := by
        have hEq : (fun y ↦ ⟪fderiv ℝ (liftField L u) y v₁, v₂⟫_ℝ) =
            (innerSL ℝ v₂) ∘ fun y ↦ fderiv ℝ (liftField L u) y v₁ :=
          funext fun y ↦ real_inner_comm _ _
        rw [hEq]
        have hC := (innerSL ℝ v₂).hasFDerivAt.comp x
          (hDuDeriv.clm_apply (hasFDerivAt_const v₁ x))
        refine hC.congr_fderiv ?_
        ext w
        simp [D₂]
      have hDerivΦ : HasFDerivAt Φ
          ((innerSL ℝ c).comp (D₂.flip b) + (innerSL ℝ b).comp (D₂.flip c)) x :=
        (hD_term b c).add (hD_term c b)
      have hZeroD : fderiv ℝ Φ x = 0 := by rw [hΦev.fderiv_eq]; simp
      have hEqD := hDerivΦ.fderiv.symm.trans hZeroD
      have hEval := congrArg (fun T : Cartesian →L[ℝ] ℝ ↦ T a) hEqD
      simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        innerSL_apply_apply, real_inner_comm c, real_inner_comm b, zero_apply]
        using hEval
    have hZeroInn (a b c : Cartesian) : ⟪D₂ a b, c⟫_ℝ = 0 := by
      have h1 := hSkew a b c
      have h2 := hSkew b a c
      have h3 := hSkew c a b
      rw [hSym b a] at h2
      rw [hSym c a, hSym c b] at h3
      linarith
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    apply ext_inner_right ℝ
    intro c
    dsimp only [D₂] at hZeroInn
    rw [zero_apply, zero_apply, inner_zero_left]
    exact hZeroInn a b c
  -- 4. fderiv (liftField L u) is constant S on liftedTube h
  let S : Cartesian →L[ℝ] Cartesian := fderiv ℝ (liftField L u) 0
  have hZeroMemU : (0 : Cartesian) ∈ liftedTube h := by
    change ‖(periodicProjection L (0 : Cartesian)).1‖ < h (periodicProjection L (0 : Cartesian)).2
    have hZ0 : (periodicProjection L (0 : Cartesian)).1 = 0 := by ext i; fin_cases i <;> rfl
    rw [hZ0, norm_zero]
    exact hp _
  have hAxisMem (t : ℝ) : WithLp.toLp 2 ![0, 0, t] ∈ liftedTube h := by
    change ‖(periodicProjection L (WithLp.toLp 2 ![0, 0, t])).1‖ < h _
    have hZ0 : (periodicProjection L (WithLp.toLp 2 ![0, 0, t])).1 = 0 := by
      ext i; fin_cases i <;> rfl
    rw [hZ0, norm_zero]
    exact hp _
  have hRadMem {x : Cartesian} (hx : x ∈ liftedTube h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      WithLp.toLp 2 ![t * x 0, t * x 1, x 2] ∈ liftedTube h := by
    rw [mem_liftedTube_iff_definingFunction_lt hp] at hx ⊢
    change (t * x 0) ^ 2 + (t * x 1) ^ 2 - liftCircle L h (x 2) ^ 2 < 0
    have hSq : (t * x 0) ^ 2 + (t * x 1) ^ 2 = t ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
    have hxt : x 0 ^ 2 + x 1 ^ 2 < liftCircle L h (x 2) ^ 2 := sub_neg.mp hx
    have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
    have hNonneg : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right ht2 hNonneg]
  have hDu_const_seg {a b : ℝ} (hab : a ≤ b) {γ : ℝ → Cartesian} {v : Cartesian}
      (hγD : ∀ t, HasDerivAt γ v t) (hγIn : ∀ t ∈ Icc a b, γ t ∈ liftedTube h) :
      fderiv ℝ (liftField L u) (γ b) = fderiv ℝ (liftField L u) (γ a) := by
    have hDer : ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ fderiv ℝ (liftField L u) (γ s)) 0 (Icc a b) t := by
      intro t ht
      have hu2At : ContDiffAt ℝ 2 (liftField L u) (γ t) :=
        hu2.contDiffAt (hOpenU.mem_nhds (hγIn t ht))
      have hDuAt : HasFDerivAt (fderiv ℝ (liftField L u))
          (fderiv ℝ (fderiv ℝ (liftField L u)) (γ t)) (γ t) :=
        ((hu2At.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
      have hComp : HasDerivWithinAt (fun s ↦ fderiv ℝ (liftField L u) (γ s))
          (fderiv ℝ (fderiv ℝ (liftField L u)) (γ t) v) (Icc a b) t :=
        (hDuAt.comp_hasDerivAt t (hγD t)).hasDerivWithinAt
      rw [hSndZero (γ t) (hγIn t ht), zero_apply] at hComp
      exact hComp
    have hSub := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hDer
      (fun _ _ ↦ by rw [norm_zero]) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hSub
    exact hSub
  have hDu_axis (z : ℝ) : fderiv ℝ (liftField L u) (WithLp.toLp 2 ![0, 0, z]) = S := by
    let γ : ℝ → Cartesian := fun t ↦ WithLp.toLp 2 ![0, 0, t]
    have hγD (t : ℝ) : HasDerivAt γ (EuclideanSpace.single (2 : Fin 3) 1) t := by
      have hEq : γ = fun s ↦ s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + 0 := by
        funext s; ext i; fin_cases i <;> simp [γ]
      rw [hEq]
      exact hasDerivAt_line 0 (EuclideanSpace.single (2 : Fin 3) 1) t
    have hγ0 : γ 0 = 0 := by ext i; fin_cases i <;> simp [γ]
    dsimp only [S]
    rcases le_total 0 z with hz | hz
    · rw [← hγ0]; exact hDu_const_seg hz hγD fun t _ ↦ hAxisMem t
    · rw [← hγ0]; exact (hDu_const_seg hz hγD fun t _ ↦ hAxisMem t).symm
  have hDu_eq_S {x : Cartesian} (hx : x ∈ liftedTube h) :
      fderiv ℝ (liftField L u) x = S := by
    let γ : ℝ → Cartesian := fun t ↦ WithLp.toLp 2 ![t * x 0, t * x 1, x 2]
    let v : Cartesian := WithLp.toLp 2 ![x 0, x 1, 0]
    have hγD (t : ℝ) : HasDerivAt γ v t := by
      have hEq : γ = fun s ↦ s • v + WithLp.toLp 2 ![0, 0, x 2] := by
        funext s; ext i; fin_cases i <;> simp [γ, v]
      rw [hEq]
      exact hasDerivAt_line (WithLp.toLp 2 ![0, 0, x 2]) v t
    have hEq1 : γ 1 = x := by ext i; fin_cases i <;> simp [γ]
    have hEq0 : γ 0 = WithLp.toLp 2 ![0, 0, x 2] := by ext i; fin_cases i <;> simp [γ]
    rw [← hEq1, hDu_const_seg zero_le_one hγD fun t ht ↦ hRadMem hx ht, hEq0, hDu_axis]
  -- 5. Integrate Du = S to get liftField L u x = u₀ + S x on liftedClosedTube h
  let u₀ : Cartesian := liftField L u 0
  have hDiff_const_seg {a b : ℝ} (hab : a ≤ b) {γ : ℝ → Cartesian} {v : Cartesian}
      (hγD : ∀ t, HasDerivAt γ v t) (hγIn : ∀ t ∈ Icc a b, γ t ∈ liftedTube h) :
      liftField L u (γ b) - S (γ b) = liftField L u (γ a) - S (γ a) := by
    have hDer : ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ liftField L u (γ s) - S (γ s)) 0 (Icc a b) t := by
      intro t ht
      have hu1At : ContDiffAt ℝ 1 (liftField L u) (γ t) :=
        (hu2.of_le (by norm_num)).contDiffAt (hOpenU.mem_nhds (hγIn t ht))
      have huD : HasFDerivAt (liftField L u) S (γ t) := by
        rw [← hDu_eq_S (hγIn t ht)]
        exact (hu1At.differentiableAt one_ne_zero).hasFDerivAt
      have hS_der : HasDerivAt (fun s ↦ S (γ s)) (S v) t := S.hasFDerivAt.comp_hasDerivAt t (hγD t)
      have hSub := (huD.comp_hasDerivAt t (hγD t)).sub hS_der
      rw [sub_self] at hSub
      exact hSub.hasDerivWithinAt
    have hSub := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hDer
      (fun _ _ ↦ by rw [norm_zero]) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hSub
    exact hSub
  have hU_tube {x : Cartesian} (hx : x ∈ liftedTube h) :
      liftField L u x = u₀ + S x := by
    let γ₁ : ℝ → Cartesian := fun t ↦ WithLp.toLp 2 ![0, 0, t]
    have hγ₁D (t : ℝ) : HasDerivAt γ₁ (EuclideanSpace.single (2 : Fin 3) 1) t := by
      have hEq : γ₁ = fun s ↦ s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + 0 := by
        funext s; ext i; fin_cases i <;> simp [γ₁]
      rw [hEq]
      exact hasDerivAt_line 0 (EuclideanSpace.single (2 : Fin 3) 1) t
    have hγ₁0 : γ₁ 0 = 0 := by ext i; fin_cases i <;> simp [γ₁]
    have hAxisU : liftField L u (γ₁ (x 2)) - S (γ₁ (x 2)) = u₀ := by
      have hSub := match le_total 0 (x 2) with
        | Or.inl hz => hDiff_const_seg hz hγ₁D fun t _ ↦ hAxisMem t
        | Or.inr hz => (hDiff_const_seg hz hγ₁D fun t _ ↦ hAxisMem t).symm
      rw [hγ₁0, map_zero, sub_zero] at hSub
      exact hSub
    let γ₂ : ℝ → Cartesian := fun t ↦ WithLp.toLp 2 ![t * x 0, t * x 1, x 2]
    let v : Cartesian := WithLp.toLp 2 ![x 0, x 1, 0]
    have hγ₂D (t : ℝ) : HasDerivAt γ₂ v t := by
      have hEq : γ₂ = fun s ↦ s • v + WithLp.toLp 2 ![0, 0, x 2] := by
        funext s; ext i; fin_cases i <;> simp [γ₂, v]
      rw [hEq]
      exact hasDerivAt_line (WithLp.toLp 2 ![0, 0, x 2]) v t
    have hEq1 : γ₂ 1 = x := by ext i; fin_cases i <;> simp [γ₂]
    have hEq0 : γ₂ 0 = γ₁ (x 2) := by ext i; fin_cases i <;> simp [γ₂, γ₁]
    have hRadU := hDiff_const_seg zero_le_one hγ₂D fun t ht ↦ hRadMem hx ht
    rw [hEq1, hEq0, hAxisU] at hRadU
    exact eq_add_of_sub_eq hRadU
  have hMemCl {x : Cartesian} (hx : x ∈ liftedClosedTube h) : x ∈ closure (liftedTube h) := by
    have hxLe : x 0 ^ 2 + x 1 ^ 2 ≤ liftCircle L h (x 2) ^ 2 :=
      sub_nonpos.mp ((mem_liftedClosedTube_iff_definingFunction_le hc hp).1 hx)
    let γ : ℝ → Cartesian := fun t ↦ WithLp.toLp 2 ![t * x 0, t * x 1, x 2]
    have hγCont : Continuous γ := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_id.mul continuous_const
      · exact continuous_id.mul continuous_const
      · exact continuous_const
    have hγMaps : MapsTo γ (Ioo (0 : ℝ) 1) (liftedTube h) := by
      intro t ht
      rw [mem_liftedTube_iff_definingFunction_lt hp]
      change (t * x 0) ^ 2 + (t * x 1) ^ 2 - liftCircle L h (x 2) ^ 2 < 0
      have hSq : (t * x 0) ^ 2 + (t * x 1) ^ 2 = t ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
      rw [hSq, sub_neg]
      have ht₁ : t ^ 2 < 1 := pow_lt_one₀ ht.1.le ht.2 two_ne_zero
      exact (mul_le_mul_of_nonneg_left hxLe (sq_nonneg t)).trans_lt
        (mul_lt_of_lt_one_left (sq_pos_of_pos (hp _)) ht₁)
    have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    have hLim : γ 1 ∈ closure (liftedTube h) := hγMaps.closure hγCont h1
    have hEq : γ 1 = x := by ext i; fin_cases i <;> simp [γ]
    rwa [hEq] at hLim
  have hU_cl {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
      liftField L u x = u₀ + S x := by
    have hCont1 : ContinuousOn (liftField L u) (liftedClosedTube h) := hu1.continuousOn
    have hCont2 : ContinuousOn (fun y ↦ u₀ + S y) (liftedClosedTube h) :=
      (continuous_const.add S.continuous).continuousOn
    have hNeBot : (𝓝[liftedTube h] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hMemCl hx)
    have hT1 : Tendsto (liftField L u) (𝓝[liftedTube h] x) (𝓝 (liftField L u x)) :=
      (hCont1 x hx).mono_left (nhdsWithin_mono x hSubCl)
    have hT2 : Tendsto (fun y ↦ u₀ + S y) (𝓝[liftedTube h] x) (𝓝 (u₀ + S x)) :=
      (hCont2 x hx).mono_left (nhdsWithin_mono x hSubCl)
    exact tendsto_nhds_unique_of_eventuallyEq hT1 hT2
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hU_tube hy)
  -- 6. Vanishing of S, u₀, and hence u on closure (tube h)
  have hS_e2 : S (EuclideanSpace.single (2 : Fin 3) 1) = 0 := by
    let xL : Cartesian := WithLp.toLp 2 ![0, 0, L]
    have hxL : xL ∈ liftedClosedTube h := hSubCl (hAxisMem L)
    have hPerU : liftField L u xL = u₀ := by
      have hEqL : xL = (0 : Cartesian) + WithLp.toLp 2 ![0, 0, (1 : ℤ) • L] := by
        ext i; fin_cases i <;> simp [xL]
      rw [hEqL, liftField_periodic_zsmul u 1 0]
    have hEqU : u₀ + S xL = u₀ := (hU_cl hxL).symm.trans hPerU
    have hSxL : S xL = 0 := by
      have h0 : S xL = (u₀ + S xL) - u₀ := by abel
      rw [hEqU, sub_self] at h0
      exact h0
    have hxL_eq : xL = L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [xL]
    rw [hxL_eq, map_smul] at hSxL
    exact (smul_eq_zero.mp hSxL).resolve_left hL.ne'
  have hu0_0 : u₀ 0 = 0 := by
    have h0Mem : (0 : PeriodicSpace L) ∈ closure (tube h) := by
      apply subset_closure
      change ‖(0 : Transverse)‖ < h 0
      rw [norm_zero]
      exact hp 0
    have hAx := hAxis 0 h0Mem Real.pi
    have hRot0 : (rotateTransverse Real.pi (0 : PeriodicSpace L).1, (0 : PeriodicSpace L).2) = 0 := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [rotateTransverse]
      · rfl
    have hu0_eq : u (0 : PeriodicSpace L) = u₀ := by
      dsimp only [u₀]
      congr 1
      apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · rfl
    rw [hRot0, hu0_eq] at hAx
    have h0' := congrArg (fun v : Cartesian ↦ v 0) hAx
    change u₀ 0 = Real.cos Real.pi * u₀ 0 - Real.sin Real.pi * u₀ 1 at h0'
    simp only [Real.cos_pi, Real.sin_pi] at h0'
    linarith
  have hu0_1 : u₀ 1 = 0 := by
    have h0Mem : (0 : PeriodicSpace L) ∈ closure (tube h) := by
      apply subset_closure
      change ‖(0 : Transverse)‖ < h 0
      rw [norm_zero]
      exact hp 0
    have hAx := hAxis 0 h0Mem Real.pi
    have hRot0 : (rotateTransverse Real.pi (0 : PeriodicSpace L).1, (0 : PeriodicSpace L).2) = 0 := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [rotateTransverse]
      · rfl
    have hu0_eq : u (0 : PeriodicSpace L) = u₀ := by
      dsimp only [u₀]
      congr 1
      apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · rfl
    rw [hRot0, hu0_eq] at hAx
    have h1' := congrArg (fun v : Cartesian ↦ v 1) hAx
    change u₀ 1 = Real.sin Real.pi * u₀ 0 + Real.cos Real.pi * u₀ 1 at h1'
    simp only [Real.cos_pi, Real.sin_pi] at h1'
    linarith
  have hSe0_1 : S (EuclideanSpace.single (0 : Fin 3) 1) 1 = 0 := by
    let r : ℝ := liftCircle L h 0 / 2
    have hPos0 : 0 < liftCircle L h 0 := hp 0
    have hr : 0 < r := half_pos hPos0
    let xr : Cartesian := WithLp.toLp 2 ![r, 0, 0]
    have hxr : xr ∈ liftedTube h := by
      rw [mem_liftedTube_iff_definingFunction_lt hp]
      change r ^ 2 + 0 ^ 2 - liftCircle L h 0 ^ 2 < 0
      dsimp only [r]
      nlinarith
    have hSw := hSwirl (periodicProjection L xr) (subset_closure hxr)
    have hUx : liftField L u xr = u₀ + S xr := hU_tube hxr
    have hxr0 : (periodicProjection L xr).1 0 = r := rfl
    have hxr1 : (periodicProjection L xr).1 1 = 0 := rfl
    have hUx1 : u (periodicProjection L xr) 1 = r * S (EuclideanSpace.single (0 : Fin 3) 1) 1 := by
      change liftField L u xr 1 = _
      rw [hUx]
      have hxr_eq : xr = r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [xr]
      rw [hxr_eq, map_smul]
      change u₀ 1 + (r • S (EuclideanSpace.single (0 : Fin 3) 1)) 1 = _
      rw [hu0_1, zero_add]
      rfl
    rw [hxr0, hxr1, hUx1] at hSw
    have hMul0 : r * (r * S (EuclideanSpace.single (0 : Fin 3) 1) 1) = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hMul0).resolve_left hr.ne')).resolve_left hr.ne'
  have hS_zero : S = 0 := by
    have hSt : strain S = 0 := hStrainZero_tube 0 hZeroMemU
    have hEntry (i j : Fin 3) :
        S (EuclideanSpace.single j 1) i + S (EuclideanSpace.single i 1) j = 0 := by
      have hE := AppA.Lemma02Korn.strain_entry S i j
      rw [hSt, zero_apply, PiLp.zero_apply] at hE
      change (0 : ℝ) = (S (EuclideanSpace.single j 1) i + S (EuclideanSpace.single i 1) j) / 2 at hE
      linarith
    have h00 : S (EuclideanSpace.single (0 : Fin 3) 1) 0 = 0 := by linarith [hEntry 0 0]
    have h11 : S (EuclideanSpace.single (1 : Fin 3) 1) 1 = 0 := by linarith [hEntry 1 1]
    have h10 : S (EuclideanSpace.single (1 : Fin 3) 1) 0 = 0 := by linarith [hEntry 0 1, hSe0_1]
    have h02 : S (EuclideanSpace.single (0 : Fin 3) 1) 2 = 0 := by
      have hSe20 : S (EuclideanSpace.single (2 : Fin 3) 1) 0 = 0 := by rw [hS_e2]; rfl
      linarith [hEntry 2 0]
    have h12 : S (EuclideanSpace.single (1 : Fin 3) 1) 2 = 0 := by
      have hSe21 : S (EuclideanSpace.single (2 : Fin 3) 1) 1 = 0 := by rw [hS_e2]; rfl
      linarith [hEntry 2 1]
    have h20 : S (EuclideanSpace.single (2 : Fin 3) 1) 0 = 0 := by rw [hS_e2]; rfl
    have h21 : S (EuclideanSpace.single (2 : Fin 3) 1) 1 = 0 := by rw [hS_e2]; rfl
    have h22 : S (EuclideanSpace.single (2 : Fin 3) 1) 2 = 0 := by rw [hS_e2]; rfl
    have hSingle (j : Fin 3) : S (EuclideanSpace.single j 1) = 0 := by
      ext i
      fin_cases j <;> fin_cases i
      · exact h00
      · exact hSe0_1
      · exact h02
      · exact h10
      · exact h11
      · exact h12
      · exact h20
      · exact h21
      · exact h22
    ext v i
    have hRep : v = ∑ j : Fin 3, (v j) • EuclideanSpace.single j (1 : ℝ) :=
      cartesian_eq_sum_single v
    conv_lhs => rw [hRep, map_sum]
    simp only [map_smul, hSingle, smul_zero, Finset.sum_const_zero, zero_apply]
  have hu_const_cl {x : Cartesian} (hx : x ∈ liftedClosedTube h) : liftField L u x = u₀ := by
    rw [hU_cl hx, hS_zero, zero_apply, add_zero]
  have hVolPos : 0 < ∫ _ in fundamentalTube h, (1 : ℝ) := by
    rw [integral_fundamentalTube_eq_cylMap hh1 hp (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) _)]
    obtain ⟨m, _, hm_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, left_mem_Icc.mpr hL.le⟩ (hcL.continuousOn : ContinuousOn (liftCircle L h) (Icc 0 L))
    have hm_pos : 0 < liftCircle L h m := hp (m : AddCircle L)
    let δ : ℝ := (liftCircle L h m) ^ 2
    have hδ : 0 < δ := sq_pos_of_pos hm_pos
    have hS01 : (∫ s in (0 : ℝ)..1, s) = 1 / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (f := fun s ↦ s ^ 2 / 2) (f' := fun s ↦ s)
        (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).div_const 2)
        (continuousOn_id.intervalIntegrable)
      norm_num at h
      exact h
    have hSlice (z : ℝ) (hz : z ∈ Icc 0 L) :
        (1 / 2 : ℝ) * δ ≤ ∫ θ in 0..2 * Real.pi, ∫ s in 0..1, s * (liftCircle L h z) ^ 2 * 1 := by
      have hInner (θ : ℝ) : (1 / 2 : ℝ) * δ ≤ ∫ s in 0..1, s * (liftCircle L h z) ^ 2 * 1 := by
        have hIntS : (∫ s in 0..1, s * (liftCircle L h z) ^ 2 * 1) =
            (liftCircle L h z) ^ 2 * ∫ s in 0..1, s := by
          have hFun : (fun s : ℝ ↦ s * (liftCircle L h z) ^ 2 * 1) =
              fun s ↦ (liftCircle L h z) ^ 2 * s := by funext s; ring
          rw [hFun, intervalIntegral.integral_const_mul]
        rw [hIntS, hS01]
        have hhz : liftCircle L h m ≤ liftCircle L h z := hm_min hz
        nlinarith [hm_pos.le]
      have hIntθ : (∫ _ in 0..2 * Real.pi, (1 / 2 : ℝ) * δ) ≤
          ∫ θ in 0..2 * Real.pi, ∫ s in 0..1, s * (liftCircle L h z) ^ 2 * 1 := by
        refine intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ?_ ?_
          fun θ _ ↦ hInner θ
        · exact intervalIntegrable_const
        · exact continuousOn_const.intervalIntegrable
      have hConstθ : (∫ _ in 0..2 * Real.pi, (1 / 2 : ℝ) * δ) = 2 * Real.pi * ((1 / 2 : ℝ) * δ) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [hConstθ] at hIntθ
      nlinarith [Real.two_le_pi]
    have hContZ : Continuous (fun z : ℝ ↦
        ∫ θ in 0..2 * Real.pi, ∫ s in 0..1, s * (liftCircle L h z) ^ 2 * 1) := by
      have hEqZ : (fun z : ℝ ↦ ∫ θ in 0..2 * Real.pi, ∫ s in 0..1, s * (liftCircle L h z) ^ 2 * 1) =
          fun z ↦ 2 * Real.pi * ((1 / 2 : ℝ) * (liftCircle L h z) ^ 2) := by
        funext z
        have hIn : (fun _ : ℝ ↦ ∫ s in 0..1, s * (liftCircle L h z) ^ 2 * 1) =
            fun _ ↦ (1 / 2 : ℝ) * (liftCircle L h z) ^ 2 := by
          funext _
          have hFun : (fun s : ℝ ↦ s * (liftCircle L h z) ^ 2 * 1) =
              fun s ↦ (liftCircle L h z) ^ 2 * s := by funext s; ring
          rw [hFun, intervalIntegral.integral_const_mul, hS01]
          ring
        rw [hIn, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [hEqZ]
      exact continuous_const.mul (continuous_const.mul (hcL.pow 2))
    have hLowZ : (∫ _ in 0..L, (1 / 2 : ℝ) * δ) ≤
        ∫ z in 0..L, ∫ θ in 0..2 * Real.pi, ∫ s in 0..1, s * (liftCircle L h z) ^ 2 * 1 :=
      intervalIntegral.integral_mono_on hL.le intervalIntegrable_const
        (hContZ.intervalIntegrable 0 L) hSlice
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hLowZ
    linarith [mul_pos hL (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hδ)]
  have hu0_2 : u₀ 2 = 0 := by
    have hFun : (fun x : Cartesian ↦ liftField L u x 2) =ᵐ[volume.restrict (fundamentalTube h)]
        fun _ ↦ u₀ 2 := by
      filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hc)] with x hx
      rw [hu_const_cl (hSubCl hx.1)]
    have hAxEq : (∫ x in fundamentalTube h, liftField L u x 2) =
        u₀ 2 * ∫ _ in fundamentalTube h, (1 : ℝ) := by
      rw [integral_congr_ae hFun, setIntegral_const, smul_eq_mul, mul_comm]
      congr 1
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [hAxEq] at hAxial
    exact (mul_eq_zero.mp hAxial).resolve_right hVolPos.ne'
  have hu0_zero : u₀ = 0 := by
    ext i; fin_cases i
    · exact hu0_0
    · exact hu0_1
    · exact hu0_2
  have hu_zero_cl : ∀ x ∈ liftedClosedTube h, liftField L u x = 0 := fun x hx ↦ by
    rw [hu_const_cl hx, hu0_zero]
  -- 7. Vanishing of ℓ and p
  have hDu_cl_zero : ∀ x ∈ liftedClosedTube h,
      fderivWithin ℝ (liftField L u) (liftedClosedTube h) x = 0 := by
    intro x hx
    have hZeroF : fderivWithin ℝ (fun _ : Cartesian ↦ (0 : Cartesian)) (liftedClosedTube h) x = 0 :=
      (hasFDerivWithinAt_const (0 : Cartesian) x (liftedClosedTube h)).fderivWithin
        (hUniqueCl x hx)
    rw [← hZeroF]
    exact fderivWithin_congr (fun y hy ↦ hu_zero_cl y hy) (hu_zero_cl x hx)
  have hLap_zero : ∀ x ∈ liftedTube h,
      InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x = 0 := by
    intro x hx
    rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis (liftField L u)
      hOpenU.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedFDerivWithin_of_isOpen 2 hOpenU hx, EuclideanSpace.basisFun_apply]
    simp [iteratedFDeriv_two_apply, hSndZero x hx]
  let e2 : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let p₀ : ℝ := liftField L p 0
  have hDp_eq : ∀ x ∈ liftedTube h, fderiv ℝ (liftField L p) x = ℓ • innerSL ℝ e2 := by
    intro x hx
    have hM := hMom x hx
    rw [hLap_zero x hx, smul_zero, zero_add] at hM
    have hGradEq : fderiv ℝ (liftField L p) x =
        InnerProductSpace.toDual ℝ Cartesian (gradientWithin (liftField L p) (liftedTube h) x) := by
      unfold gradientWithin
      rw [fderivWithin_of_isOpen hOpenU hx, LinearIsometryEquiv.apply_symm_apply]
    rw [hGradEq, hM, map_smul]
    rfl
  have hDp_const_seg {a b : ℝ} (hab : a ≤ b) {γ : ℝ → Cartesian} {v : Cartesian}
      (hγD : ∀ t, HasDerivAt γ v t) (hγIn : ∀ t ∈ Icc a b, γ t ∈ liftedTube h) :
      liftField L p (γ b) - ℓ * (γ b) 2 = liftField L p (γ a) - ℓ * (γ a) 2 := by
    have hDer : ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ liftField L p (γ s) - ℓ * (γ s) 2) 0 (Icc a b) t := by
      intro t ht
      have hp1At : ContDiffAt ℝ 1 (liftField L p) (γ t) :=
        hp1.contDiffAt (hOpenU.mem_nhds (hγIn t ht))
      have hpD : HasFDerivAt (liftField L p) (ℓ • innerSL ℝ e2) (γ t) := by
        rw [← hDp_eq (γ t) (hγIn t ht)]
        exact (hp1At.differentiableAt one_ne_zero).hasFDerivAt
      have hp_comp : HasDerivAt (fun s ↦ liftField L p (γ s)) (ℓ * ⟪e2, v⟫_ℝ) t :=
        (hpD.comp_hasDerivAt t (hγD t)).congr_deriv
          (by rw [smul_apply, innerSL_apply_apply, smul_eq_mul])
      have hz_der : HasDerivAt (fun s ↦ ℓ * (γ s) 2) (ℓ * v 2) t := by
        have hProj : HasDerivAt (fun s ↦ (γ s) 2) (v 2) t := by
          have hC := (innerSL ℝ e2).hasFDerivAt.comp_hasDerivAt t (hγD t)
          simpa only [Function.comp_def, innerSL_apply_apply, e2,
            EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul] using hC
        exact hProj.const_mul ℓ
      have hSub := hp_comp.sub hz_der
      have hInnE2 : ⟪e2, v⟫_ℝ = v 2 := by simp [e2, EuclideanSpace.inner_single_left]
      rw [hInnE2, sub_self] at hSub
      exact hSub.hasDerivWithinAt
    have hSub := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hDer
      (fun _ _ ↦ by rw [norm_zero]) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hSub
    exact hSub
  have hP_tube {x : Cartesian} (hx : x ∈ liftedTube h) :
      liftField L p x = p₀ + ℓ * x 2 := by
    let γ₁ : ℝ → Cartesian := fun t ↦ WithLp.toLp 2 ![0, 0, t]
    have hγ₁D (t : ℝ) : HasDerivAt γ₁ e2 t := by
      have hEq : γ₁ = fun s ↦ s • e2 + 0 := by
        funext s; ext i; fin_cases i <;> simp [γ₁, e2]
      rw [hEq]
      exact hasDerivAt_line 0 e2 t
    have hγ₁0 : γ₁ 0 = 0 := by ext i; fin_cases i <;> simp [γ₁]
    have hAxisP : liftField L p (γ₁ (x 2)) - ℓ * (γ₁ (x 2)) 2 = p₀ := by
      have hSub := match le_total 0 (x 2) with
        | Or.inl hz => hDp_const_seg hz hγ₁D fun t _ ↦ hAxisMem t
        | Or.inr hz => (hDp_const_seg hz hγ₁D fun t _ ↦ hAxisMem t).symm
      rw [hγ₁0] at hSub
      simpa using hSub
    let γ₂ : ℝ → Cartesian := fun t ↦ WithLp.toLp 2 ![t * x 0, t * x 1, x 2]
    let v : Cartesian := WithLp.toLp 2 ![x 0, x 1, 0]
    have hγ₂D (t : ℝ) : HasDerivAt γ₂ v t := by
      have hEq : γ₂ = fun s ↦ s • v + WithLp.toLp 2 ![0, 0, x 2] := by
        funext s; ext i; fin_cases i <;> simp [γ₂, v]
      rw [hEq]
      exact hasDerivAt_line (WithLp.toLp 2 ![0, 0, x 2]) v t
    have hEq1 : γ₂ 1 = x := by ext i; fin_cases i <;> simp [γ₂]
    have hEq0 : γ₂ 0 = γ₁ (x 2) := by ext i; fin_cases i <;> simp [γ₂, γ₁]
    have hRadP := hDp_const_seg zero_le_one hγ₂D fun t ht ↦ hRadMem hx ht
    rw [hEq1, hEq0, hAxisP] at hRadP
    exact eq_add_of_sub_eq hRadP
  have hP_cl {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
      liftField L p x = p₀ + ℓ * x 2 := by
    have hCont2 : ContinuousOn (fun y : Cartesian ↦ p₀ + ℓ * y 2) (liftedClosedTube h) :=
      (continuous_const.add (continuous_const.mul (PiLp.continuous_apply 2 _ 2))).continuousOn
    have hNeBot : (𝓝[liftedTube h] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hMemCl hx)
    have hT1 : Tendsto (liftField L p) (𝓝[liftedTube h] x) (𝓝 (liftField L p x)) :=
      (hp0 x hx).mono_left (nhdsWithin_mono x hSubCl)
    have hT2 : Tendsto (fun y : Cartesian ↦ p₀ + ℓ * y 2) (𝓝[liftedTube h] x) (𝓝 (p₀ + ℓ * x 2)) :=
      (hCont2 x hx).mono_left (nhdsWithin_mono x hSubCl)
    exact tendsto_nhds_unique_of_eventuallyEq hT1 hT2
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hP_tube hy)
  have hEll0 : ℓ = 0 := by
    let xL : Cartesian := WithLp.toLp 2 ![0, 0, L]
    have hxL : xL ∈ liftedClosedTube h := hSubCl (hAxisMem L)
    have hPerP : liftField L p xL = p₀ := by
      have hEqL : xL = (0 : Cartesian) + WithLp.toLp 2 ![0, 0, (1 : ℤ) • L] := by
        ext i; fin_cases i <;> simp [xL]
      rw [hEqL, liftField_periodic_zsmul p 1 0]
    have hEqP : p₀ + ℓ * xL 2 = p₀ := (hP_cl hxL).symm.trans hPerP
    have hxL2 : xL 2 = L := rfl
    rw [hxL2] at hEqP
    have hMul0 : ℓ * L = 0 := by linarith
    exact (mul_eq_zero.mp hMul0).resolve_right hL.ne'
  have hp_const_cl {x : Cartesian} (hx : x ∈ liftedClosedTube h) : liftField L p x = p₀ := by
    rw [hP_cl hx, hEll0, zero_mul, add_zero]
  have hp0_zero : p₀ = 0 := by
    let w₀ : Cartesian := wallParam (liftCircle L h) 0 0
    have hw₀_surf : w₀ ∈ liftedSurface h := by
      change periodicProjection L (wallParam (liftCircle L h) 0 0) ∈ surface h
      rw [surface_eq_radiusGraph hc hp]
      change ‖(periodicProjection L (wallParam (liftCircle L h) 0 0)).1‖ =
        h (periodicProjection L (wallParam (liftCircle L h) 0 0)).2
      have hSq : ‖(periodicProjection L (wallParam (liftCircle L h) 0 0)).1‖ ^ 2 =
          liftCircle L h 0 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change (liftCircle L h 0 * Real.cos 0) ^ 2 + (liftCircle L h 0 * Real.sin 0) ^ 2 = _
        simp [Real.cos_zero, Real.sin_zero]
      exact (sq_eq_sq₀ (norm_nonneg _) (hp 0).le).mp hSq
    have hw₀_cl : w₀ ∈ liftedClosedTube h := by
      rw [mem_liftedClosedTube_iff_definingFunction_le hc hp]
      change (liftCircle L h 0 * Real.cos 0) ^ 2 + (liftCircle L h 0 * Real.sin 0) ^ 2 -
        liftCircle L h 0 ^ 2 ≤ 0
      simp [Real.cos_zero, Real.sin_zero]
    have hTrac := hTraction w₀ hw₀_surf
    rw [hDu_cl_zero w₀ hw₀_cl, hp_const_cl hw₀_cl] at hTrac
    have hStress0 : stress η p₀ 0 (outwardNormal h (periodicProjection L w₀).1 (w₀ 2)) =
        (-p₀) • outwardNormal h (periodicProjection L w₀).1 (w₀ 2) := by
      have hStrain0 : strain (0 : Cartesian →L[ℝ] Cartesian) = 0 := by
        ext v i; simp [strain]
      ext i
      simp [stress, hStrain0]
    rw [hStress0] at hTrac
    have hNorm : outwardNormal h (periodicProjection L w₀).1 (w₀ 2) =
        wallNormal (liftCircle L h) 0 0 := by
      rw [wallNormal_liftCircle h (hp 0) 0]; rfl
    rw [hNorm] at hTrac
    have hNormEq : ‖wallNormal (liftCircle L h) 0 0‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hW0 : wallNormal (liftCircle L h) 0 0 0 = 1 / normalFactor (liftCircle L h) 0 := by
        simp [wallNormal]
      have hW1 : wallNormal (liftCircle L h) 0 0 1 = 0 := by simp [wallNormal]
      have hW2 : wallNormal (liftCircle L h) 0 0 2 =
          -(deriv (liftCircle L h) 0 / normalFactor (liftCircle L h) 0) := by
        simp [wallNormal, neg_div]
      rw [hW0, hW1, hW2]
      have hNpos : 0 < normalFactor (liftCircle L h) 0 := normalFactor_pos _ _
      have hNF : normalFactor (liftCircle L h) 0 ^ 2 = 1 + deriv (liftCircle L h) 0 ^ 2 := by
        dsimp [normalFactor]; exact Real.sq_sqrt (by positivity)
      field_simp [hNpos.ne']
      linarith [hNF]
    have hAbs : |p₀| = 0 := by
      have hN0 := congrArg norm hTrac
      rw [norm_smul, norm_neg, Real.norm_eq_abs, hNormEq, mul_one, norm_zero] at hN0
      exact hN0
    exact abs_eq_zero.mp hAbs
  refine ⟨fun q hq ↦ ?_, hEll0⟩
  let x : Cartesian := WithLp.toLp 2 ![q.1 0, q.1 1, Quotient.out q.2]
  have hxProj : periodicProjection L x = q := by
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · exact Quotient.out_eq q.2
  have hxCl : x ∈ liftedClosedTube h := by change periodicProjection L x ∈ closure (tube h); rwa [hxProj]
  have huEq : u q = liftField L u x := by change u q = u (periodicProjection L x); rw [hxProj]
  have hpEq : p q = liftField L p x := by change p q = p (periodicProjection L x); rw [hxProj]
  exact ⟨huEq.trans (hu_zero_cl x hxCl), hpEq.trans ((hp_const_cl hxCl).trans hp0_zero)⟩

private theorem sameStokesFields_of_diff {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {η : ℝ} (hη : 0 < η) {u₁ u₂ : Velocity L} {p₁ p₂ : Pressure L} {ℓ₁ ℓ₂ : ℝ}
    {rhs_mom : Cartesian → Cartesian} {rhs_div : Cartesian → ℝ}
    {rhs_trac : Cartesian → Cartesian} {rhs_ax : ℝ}
    (hu12 : ContDiffOn ℝ 2 (liftField L u₁) (liftedTube h))
    (hu22 : ContDiffOn ℝ 2 (liftField L u₂) (liftedTube h))
    (hu11 : ContDiffOn ℝ 1 (liftField L u₁) (liftedClosedTube h))
    (hu21 : ContDiffOn ℝ 1 (liftField L u₂) (liftedClosedTube h))
    (hp11 : ContDiffOn ℝ 1 (liftField L p₁) (liftedTube h))
    (hp21 : ContDiffOn ℝ 1 (liftField L p₂) (liftedTube h))
    (hp10 : ContinuousOn (liftField L p₁) (liftedClosedTube h))
    (hp20 : ContinuousOn (liftField L p₂) (liftedClosedTube h))
    (hEq1 : VelocityO2EquivariantOn (closure (tube h)) u₁)
    (hEq2 : VelocityO2EquivariantOn (closure (tube h)) u₂)
    (hMom1 : ∀ x ∈ liftedTube h,
      (-η) • InnerProductSpace.laplacianWithin (liftField L u₁) (liftedTube h) x +
        gradientWithin (liftField L p₁) (liftedTube h) x =
        rhs_mom x + ℓ₁ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (hMom2 : ∀ x ∈ liftedTube h,
      (-η) • InnerProductSpace.laplacianWithin (liftField L u₂) (liftedTube h) x +
        gradientWithin (liftField L p₂) (liftedTube h) x =
        rhs_mom x + ℓ₂ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (hIncomp1 : ∀ x ∈ liftedTube h,
      divergenceOf (fderivWithin ℝ (liftField L u₁) (liftedTube h) x) = rhs_div x)
    (hIncomp2 : ∀ x ∈ liftedTube h,
      divergenceOf (fderivWithin ℝ (liftField L u₂) (liftedTube h) x) = rhs_div x)
    (hTrac1 : ∀ x ∈ liftedSurface h,
      stress η (liftField L p₁ x) (fderivWithin ℝ (liftField L u₁) (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) = rhs_trac x)
    (hTrac2 : ∀ x ∈ liftedSurface h,
      stress η (liftField L p₂ x) (fderivWithin ℝ (liftField L u₂) (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) = rhs_trac x)
    (hAx1 : (∫ x in fundamentalTube h, liftField L u₁ x 2) = rhs_ax)
    (hAx2 : (∫ x in fundamentalTube h, liftField L u₂ x 2) = rhs_ax) :
    SameStokesFields h u₁ u₂ p₁ p₂ ∧ ℓ₁ = ℓ₂ := by
  have hh1 : ContDiff ℝ 1 (liftCircle L h) := hh.of_le (by norm_num)
  have hc : Continuous h := continuous_coinduced_dom.mpr hh1.continuous
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc hp (hh1.differentiable one_ne_zero)
  let u : Velocity L := u₁ - u₂
  let p : Pressure L := p₁ - p₂
  let ℓ : ℝ := ℓ₁ - ℓ₂
  have hLiftU : liftField L u = liftField L u₁ - liftField L u₂ := rfl
  have hLiftP : liftField L p = liftField L p₁ - liftField L p₂ := rfl
  have hu2 : ContDiffOn ℝ 2 (liftField L u) (liftedTube h) := by
    rw [hLiftU]; exact hu12.sub hu22
  have hu1 : ContDiffOn ℝ 1 (liftField L u) (liftedClosedTube h) := by
    rw [hLiftU]; exact hu11.sub hu21
  have hp1 : ContDiffOn ℝ 1 (liftField L p) (liftedTube h) := by
    rw [hLiftP]; exact hp11.sub hp21
  have hp0 : ContinuousOn (liftField L p) (liftedClosedTube h) := by
    rw [hLiftP]; exact hp10.sub hp20
  have hAxis : AxisymmetricOn (closure (tube h)) u := fun x hx θ ↦ by
    change u₁ (rotateTransverse θ x.1, x.2) - u₂ (rotateTransverse θ x.1, x.2) =
      rotateCartesian θ (u₁ x - u₂ x)
    rw [axisymmetricOn_of_velocityO2EquivariantOn hEq1 x hx θ,
      axisymmetricOn_of_velocityO2EquivariantOn hEq2 x hx θ]
    ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
  have hSwirl : SwirlFreeOn (closure (tube h)) u := fun x hx ↦ by
    have hS1 := swirlFreeOn_of_velocityO2EquivariantOn_closure_tube hEq1 x hx
    have hS2 := swirlFreeOn_of_velocityO2EquivariantOn_closure_tube hEq2 x hx
    change -(x.1 1) * (u₁ x 0 - u₂ x 0) + x.1 0 * (u₁ x 1 - u₂ x 1) = 0
    linarith
  have hMom : ∀ x ∈ liftedTube h,
      (-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
        gradientWithin (liftField L p) (liftedTube h) x =
        ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    intro x hx
    have hLapEq : InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x =
        InnerProductSpace.laplacianWithin (liftField L u₁) (liftedTube h) x -
          InnerProductSpace.laplacianWithin (liftField L u₂) (liftedTube h) x := by
      have h1At := hu12.contDiffAt (hOpenU.mem_nhds hx)
      have h2At := hu22.contDiffAt (hOpenU.mem_nhds hx)
      have hDiff (v : Cartesian → Cartesian) (hv : ContDiffAt ℝ 2 v x) :
          InnerProductSpace.laplacianWithin v (liftedTube h) x =
            ∑ i : Fin 3, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) := by
        rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis v
          hOpenU.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iteratedFDerivWithin_of_isOpen 2 hOpenU hx, EuclideanSpace.basisFun_apply]
        simp [iteratedFDeriv_two_apply]
      have h0 := hDiff (liftField L u₁ - liftField L u₂) (h1At.sub h2At)
      have h1 := hDiff (liftField L u₁) h1At
      have h2 := hDiff (liftField L u₂) h2At
      rw [hLiftU, h0, h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hD2 : fderiv ℝ (fderiv ℝ (liftField L u₁ - liftField L u₂)) x =
          fderiv ℝ (fderiv ℝ (liftField L u₁)) x - fderiv ℝ (fderiv ℝ (liftField L u₂)) x := by
        have hD1 : fderiv ℝ (liftField L u₁ - liftField L u₂) =ᶠ[𝓝 x]
            fderiv ℝ (liftField L u₁) - fderiv ℝ (liftField L u₂) := by
          filter_upwards [hOpenU.mem_nhds hx] with y hy
          have hA1 := (hu12.contDiffAt (hOpenU.mem_nhds hy)).differentiableAt (by simp)
          have hA2 := (hu22.contDiffAt (hOpenU.mem_nhds hy)).differentiableAt (by simp)
          exact fderiv_sub hA1 hA2
        rw [hD1.fderiv_eq]
        exact fderiv_sub ((h1At.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
          ((h2At.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      rw [hD2]; simp
    have hGradEq : gradientWithin (liftField L p) (liftedTube h) x =
        gradientWithin (liftField L p₁) (liftedTube h) x -
          gradientWithin (liftField L p₂) (liftedTube h) x := by
      unfold gradientWithin
      have hD1 : DifferentiableAt ℝ (liftField L p₁) x :=
        (hp11.contDiffAt (hOpenU.mem_nhds hx)).differentiableAt one_ne_zero
      have hD2 : DifferentiableAt ℝ (liftField L p₂) x :=
        (hp21.contDiffAt (hOpenU.mem_nhds hx)).differentiableAt one_ne_zero
      rw [hLiftP, fderivWithin_of_isOpen hOpenU hx, fderivWithin_of_isOpen hOpenU hx,
        fderivWithin_of_isOpen hOpenU hx, fderiv_sub hD1 hD2, map_sub]
    rw [hLapEq, hGradEq, smul_sub]
    have hM1 := hMom1 x hx
    have hM2 := hMom2 x hx
    calc
      ((-η) • InnerProductSpace.laplacianWithin (liftField L u₁) (liftedTube h) x -
          (-η) • InnerProductSpace.laplacianWithin (liftField L u₂) (liftedTube h) x) +
          (gradientWithin (liftField L p₁) (liftedTube h) x -
            gradientWithin (liftField L p₂) (liftedTube h) x)
        = ((-η) • InnerProductSpace.laplacianWithin (liftField L u₁) (liftedTube h) x +
            gradientWithin (liftField L p₁) (liftedTube h) x) -
          ((-η) • InnerProductSpace.laplacianWithin (liftField L u₂) (liftedTube h) x +
            gradientWithin (liftField L p₂) (liftedTube h) x) := by module
      _ = (rhs_mom x + ℓ₁ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) -
          (rhs_mom x + ℓ₂ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by rw [hM1, hM2]
      _ = ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by dsimp [ℓ]; module
  have hIncomp : ∀ x ∈ liftedTube h,
      divergenceOf (fderivWithin ℝ (liftField L u) (liftedTube h) x) = 0 := by
    intro x hx
    have hD1 := (hu12.contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
    have hD2 := (hu22.contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
    rw [hLiftU, fderivWithin_of_isOpen hOpenU hx, fderiv_sub hD1 hD2]
    have hDivSub : divergenceOf (fderiv ℝ (liftField L u₁) x - fderiv ℝ (liftField L u₂) x) =
        divergenceOf (fderiv ℝ (liftField L u₁) x) - divergenceOf (fderiv ℝ (liftField L u₂) x) := by
      unfold divergenceOf; simp [Finset.sum_sub_distrib]
    rw [hDivSub, ← fderivWithin_of_isOpen hOpenU hx, ← fderivWithin_of_isOpen hOpenU hx,
      hIncomp1 x hx, hIncomp2 x hx, sub_self]
  have hTraction : ∀ x ∈ liftedSurface h,
      stress η (liftField L p x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) = 0 := by
    intro x hx
    have hxCl : x ∈ liftedClosedTube h := by
      change periodicProjection L x ∈ closure (tube h)
      change periodicProjection L x ∈ surface h at hx
      rw [surface] at hx
      exact frontier_subset_closure hx
    have hD1 := hu11.differentiableOn one_ne_zero x hxCl
    have hD2 := hu21.differentiableOn one_ne_zero x hxCl
    rw [hLiftU, fderivWithin_sub (hUniqueCl x hxCl) hD1 hD2, hLiftP]
    change stress η (liftField L p₁ x - liftField L p₂ x)
        (fderivWithin ℝ (liftField L u₁) (liftedClosedTube h) x -
          fderivWithin ℝ (liftField L u₂) (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) = 0
    have hStressSub :
        stress η (liftField L p₁ x - liftField L p₂ x)
          (fderivWithin ℝ (liftField L u₁) (liftedClosedTube h) x -
            fderivWithin ℝ (liftField L u₂) (liftedClosedTube h) x) =
        stress η (liftField L p₁ x) (fderivWithin ℝ (liftField L u₁) (liftedClosedTube h) x) -
          stress η (liftField L p₂ x) (fderivWithin ℝ (liftField L u₂) (liftedClosedTube h) x) := by
      ext v i
      simp only [stress, strain, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply]
      have hAdjSub : (fderivWithin ℝ (liftField L u₁) (liftedClosedTube h) x -
            fderivWithin ℝ (liftField L u₂) (liftedClosedTube h) x).adjoint =
          (fderivWithin ℝ (liftField L u₁) (liftedClosedTube h) x).adjoint -
            (fderivWithin ℝ (liftField L u₂) (liftedClosedTube h) x).adjoint := by
        rw [sub_eq_add_neg, adjoint_add_clm]
        change _ + realAdjointCLM (-(fderivWithin ℝ (liftField L u₂) (liftedClosedTube h) x)) = _
        rw [realAdjointCLM.map_neg, ← sub_eq_add_neg]
        rfl
      rw [hAdjSub]
      simp [sub_apply]
      ring
    rw [hStressSub, sub_apply, hTrac1 x hx, hTrac2 x hx, sub_self]
  have hAxial : (∫ x in fundamentalTube h, liftField L u x 2) = 0 := by
    have hInt1 : IntegrableOn (fun x : Cartesian ↦ liftField L u₁ x 2) (fundamentalTube h) volume :=
      axialIntegrable_of_continuous hc hu11.continuousOn
    have hInt2 : IntegrableOn (fun x : Cartesian ↦ liftField L u₂ x 2) (fundamentalTube h) volume :=
      axialIntegrable_of_continuous hc hu21.continuousOn
    change (∫ x in fundamentalTube h, liftField L u₁ x 2 - liftField L u₂ x 2) = 0
    rw [integral_sub hInt1 hInt2, hAx1, hAx2, sub_self]
  obtain ⟨hZ, hEll⟩ := sameStokesFields_of_zero_homogeneous hh hp hη hu2 hu1 hp1 hp0 hAxis hSwirl
    hMom hIncomp hTraction hAxial
  refine ⟨⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩, sub_eq_zero.mp hEll⟩
  · exact sub_eq_zero.mp (hZ q hq).1
  · exact sub_eq_zero.mp (hZ q hq).2

theorem sameStokesFields_of_isAugmentedStokesSolution_eq {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {η : ℝ} (hη : 0 < η) {f : Velocity L} {d : Pressure L}
    {b : PeriodicSpace L → Cartesian} {c : ℝ}
    {u₁ u₂ : Velocity L} {p₁ p₂ : Pressure L} {ℓ₁ ℓ₂ : ℝ}
    (h1 : IsAugmentedStokesSolution η h f d b c u₁ p₁ ℓ₁)
    (h2 : IsAugmentedStokesSolution η h f d b c u₂ p₂ ℓ₂) :
    SameStokesFields h u₁ u₂ p₁ p₂ ∧ ℓ₁ = ℓ₂ :=
  sameStokesFields_of_diff hh hp hη
    h1.velocityInterior h2.velocityInterior h1.velocityClosure h2.velocityClosure
    h1.pressureInterior h2.pressureInterior h1.pressureClosure h2.pressureClosure
    h1.velocityEquivariant h2.velocityEquivariant
    h1.momentum h2.momentum h1.incompressible h2.incompressible
    h1.traction h2.traction h1.axialIntegral h2.axialIntegral

theorem sameStokesFields_of_classicalStokes_eq {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {η γ : ℝ} (hη : 0 < η) {u₁ u₂ : Velocity L} {p₁ p₂ : Pressure L}
    (h1 : ClassicalStokes η γ h u₁ p₁) (h2 : ClassicalStokes η γ h u₂ p₂) :
    SameStokesFields h u₁ u₂ p₁ p₂ :=
  (sameStokesFields_of_diff hh hp hη (ℓ₁ := 0) (ℓ₂ := 0)
    (rhs_mom := fun _ ↦ 0) (rhs_div := fun _ ↦ 0)
    (rhs_trac := fun x ↦ (-γ * curvature h (x 2)) • outwardNormal h (periodicProjection L x).1 (x 2))
    (rhs_ax := 0)
    h1.velocityInterior h2.velocityInterior h1.velocityClosure h2.velocityClosure
    h1.pressureInterior h2.pressureInterior h1.pressureClosure h2.pressureClosure
    (velocityO2EquivariantOn_of_axisymmetric_swirlFree_closure_tube h1.axisymmetric h1.swirlFree)
    (velocityO2EquivariantOn_of_axisymmetric_swirlFree_closure_tube h2.axisymmetric h2.swirlFree)
    (fun x hx ↦ by simpa using h1.momentum x hx)
    (fun x hx ↦ by simpa using h2.momentum x hx)
    h1.incompressible h2.incompressible h1.traction h2.traction
    h1.axialNormalization h2.axialNormalization).1

end EquivarianceAndUniqueness

section WeakToStrong

private lemma int_sub_floor_add_half_bound (t : ℝ) :
    -(1 / 2 : ℝ) ≤ t - (⌊t + 1 / 2⌋ : ℤ) ∧ t - (⌊t + 1 / 2⌋ : ℤ) < 1 / 2 := by
  have h1 := Int.floor_le (t + 1 / 2)
  have h2 := Int.lt_floor_add_one (t + 1 / 2)
  constructor <;> linarith

/-- Periodize a `ContDiffBump x₀` of radius `R` (with `0 < R < L / 2`) onto `PeriodicSpace L`. -/
noncomputable def periodizeBump {L : ℝ} (x₀ : Cartesian) {R : ℝ} (hR : 0 < R) :
    PeriodicSpace L → ℝ :=
  fun q ↦
    let y : Cartesian := WithLp.toLp 2 ![q.1 0, q.1 1, Quotient.out q.2]
    let k : ℤ := ⌊(y 2 - x₀ 2) / L + 1 / 2⌋
    let b : ContDiffBump x₀ := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
    b (y - (k : ℝ) • (L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))

theorem liftField_periodizeBump {L : ℝ} [Fact (0 < L)] (x₀ : Cartesian) {R : ℝ} (hR : 0 < R)
    (y : Cartesian) :
    liftField L (periodizeBump x₀ hR) y =
      (⟨R / 2, R, half_pos hR, half_lt_self hR⟩ : ContDiffBump x₀)
        (y - ((⌊(y 2 - x₀ 2) / L + 1 / 2⌋ : ℤ) : ℝ) •
          (L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) := by
  have hL : (0 : ℝ) < L := Fact.out
  let q := periodicProjection L y
  let y' : Cartesian := WithLp.toLp 2 ![q.1 0, q.1 1, Quotient.out q.2]
  have hOut : ((y' 2 : ℝ) : AddCircle L) = (y 2 : AddCircle L) := Quotient.out_eq q.2
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq.mp hOut
  have hy'2 : y' 2 = y 2 + (-n : ℤ) • L := by
    have hNeg : -y' 2 + y 2 = (n : ℝ) * L := by
      simpa only [zsmul_eq_mul] using hn.symm
    rw [zsmul_eq_mul]
    push_cast
    linarith
  have hDiv : (y' 2 - x₀ 2) / L + 1 / 2 = ((y 2 - x₀ 2) / L + 1 / 2) + ((-n : ℤ) : ℝ) := by
    rw [hy'2, zsmul_eq_mul]
    field_simp [hL.ne']
    ring
  have hFloor : ⌊(y' 2 - x₀ 2) / L + 1 / 2⌋ = ⌊(y 2 - x₀ 2) / L + 1 / 2⌋ + (-n : ℤ) := by
    rw [hDiv, Int.floor_add_intCast]
  have hVec : y' - ((⌊(y' 2 - x₀ 2) / L + 1 / 2⌋ : ℤ) : ℝ) •
        (L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      y - ((⌊(y 2 - x₀ 2) / L + 1 / 2⌋ : ℤ) : ℝ) •
        (L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    rw [hFloor]
    ext i; fin_cases i
    · simp [y', q, periodicProjection]
    · simp [y', q, periodicProjection]
    · push_cast
      have : y' 2 = y 2 + (-n : ℤ) • L := hy'2
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue,
        ↓reduceIte, mul_one, this, zsmul_eq_mul, Int.cast_neg]
      ring
  change periodizeBump x₀ hR q = _
  dsimp only [periodizeBump]
  rw [hVec]

theorem liftField_periodizeBump_nonneg {L : ℝ} [Fact (0 < L)] (x₀ : Cartesian) {R : ℝ}
    (hR : 0 < R) (y : Cartesian) :
    0 ≤ liftField L (periodizeBump x₀ hR) y := by
  rw [liftField_periodizeBump]
  exact (⟨R / 2, R, half_pos hR, half_lt_self hR⟩ : ContDiffBump x₀).nonneg

theorem liftField_periodizeBump_one {L : ℝ} [Fact (0 < L)] (x₀ : Cartesian) {R : ℝ}
    (hR : 0 < R) :
    liftField L (periodizeBump x₀ hR) x₀ = 1 := by
  rw [liftField_periodizeBump]
  have hFl : ⌊(x₀ 2 - x₀ 2) / L + 1 / 2⌋ = 0 := by norm_num
  rw [hFl, Int.cast_zero, zero_smul, sub_zero]
  exact (⟨R / 2, R, half_pos hR, half_lt_self hR⟩ : ContDiffBump x₀).one_of_mem_closedBall
    (Metric.mem_closedBall_self (half_pos hR).le)

theorem liftField_periodizeBump_eq_on_slab {L : ℝ} [Fact (0 < L)] (x₀ : Cartesian) {R : ℝ}
    (hR : 0 < R) {y : Cartesian} (hy : |y 2 - x₀ 2| < L / 2) :
    liftField L (periodizeBump x₀ hR) y =
      (⟨R / 2, R, half_pos hR, half_lt_self hR⟩ : ContDiffBump x₀) y := by
  have hL : (0 : ℝ) < L := Fact.out
  rw [liftField_periodizeBump]
  have hAbs := abs_lt.mp hy
  have hFl : ⌊(y 2 - x₀ 2) / L + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_zero_iff, mem_Ico]
    constructor
    · have : -(1 / 2 : ℝ) < (y 2 - x₀ 2) / L := (lt_div_iff₀ hL).mpr (by linarith)
      linarith
    · have : (y 2 - x₀ 2) / L < 1 / 2 := (div_lt_iff₀ hL).mpr (by linarith)
      linarith
  rw [hFl, Int.cast_zero, zero_smul, sub_zero]

theorem contDiff_liftField_periodizeBump {L : ℝ} [Fact (0 < L)] (x₀ : Cartesian) {R : ℝ}
    (hR : 0 < R) (hRL : R < L / 2) :
    ContDiff ℝ ∞ (liftField L (periodizeBump x₀ hR)) := by
  have hL : (0 : ℝ) < L := Fact.out
  let b : ContDiffBump x₀ := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let e2 : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  rw [contDiff_iff_contDiffAt]
  intro y
  let t : ℝ := (y 2 - x₀ 2) / L
  let k : ℤ := ⌊t + 1 / 2⌋
  have hk := int_sub_floor_add_half_bound t
  by_cases hStrict : -(1 / 2 : ℝ) < t - k
  · have hInSlab : |((y 2 - x₀ 2) - (k : ℝ) * L)| < L / 2 := by
      rw [abs_lt]
      have h1 : -(1 / 2 : ℝ) < t - k := hStrict
      have h2 : t - k < 1 / 2 := hk.2
      dsimp only [t] at h1 h2
      constructor
      · have := mul_lt_mul_of_pos_right h1 hL
        field_simp [hL.ne'] at this
        linarith
      · have := mul_lt_mul_of_pos_right h2 hL
        field_simp [hL.ne'] at this
        linarith
    let δ : ℝ := (L / 2 - |((y 2 - x₀ 2) - (k : ℝ) * L)|) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hInSlab)
    have hEqOn : (liftField L (periodizeBump x₀ hR)) =ᶠ[𝓝 y]
        fun z ↦ b (z - (k : ℝ) • (L • e2)) := by
      filter_upwards [Metric.ball_mem_nhds y hδ] with z hz
      have hz2 : |z 2 - y 2| < δ := by
        have hN : ‖z - y‖ < δ := Metric.mem_ball.mp hz
        have hC : |z 2 - y 2| = ‖(z - y) 2‖ := (Real.norm_eq_abs _).symm
        rw [hC]
        exact (PiLp.norm_apply_le (z - y) 2).trans_lt hN
      have hzSlab : |((z 2 - x₀ 2) - (k : ℝ) * L)| < L / 2 := by
        calc
          |z 2 - x₀ 2 - k * L| = |(z 2 - y 2) + (y 2 - x₀ 2 - k * L)| := by ring_nf
          _ ≤ |z 2 - y 2| + |y 2 - x₀ 2 - k * L| := abs_add_le _ _
          _ < δ + |y 2 - x₀ 2 - k * L| := by linarith
          _ = L / 2 - δ := by dsimp only [δ]; ring
          _ < L / 2 := by linarith
      have hFlz : ⌊(z 2 - x₀ 2) / L + 1 / 2⌋ = k := by
        have hAbs := abs_lt.mp hzSlab
        have hLow : (k : ℝ) ≤ (z 2 - x₀ 2) / L + 1 / 2 := by
          have : -(1 / 2 : ℝ) < (z 2 - x₀ 2 - k * L) / L := (lt_div_iff₀ hL).mpr (by linarith)
          have hEq : (z 2 - x₀ 2 - k * L) / L = (z 2 - x₀ 2) / L - k := by field_simp [hL.ne']
          linarith
        have hHigh : (z 2 - x₀ 2) / L + 1 / 2 < (k : ℝ) + 1 := by
          have : (z 2 - x₀ 2 - k * L) / L < 1 / 2 := (div_lt_iff₀ hL).mpr (by linarith)
          have hEq : (z 2 - x₀ 2 - k * L) / L = (z 2 - x₀ 2) / L - k := by field_simp [hL.ne']
          linarith
        exact Int.floor_eq_iff.mpr ⟨hLow, hHigh⟩
      rw [liftField_periodizeBump, hFlz]
    have hSmooth : ContDiffAt ℝ ∞ (fun z : Cartesian ↦ b (z - (k : ℝ) • (L • e2))) y :=
      b.contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)
    exact hSmooth.congr_of_eventuallyEq hEqOn
  · have hEqHalf : t - k = -(1 / 2 : ℝ) := by linarith [hk.1]
    have hy2 : y 2 - x₀ 2 = ((k : ℝ) - 1 / 2) * L := by
      have : (y 2 - x₀ 2) / L = (k : ℝ) - 1 / 2 := by linarith [hEqHalf]
      calc
        y 2 - x₀ 2 = ((y 2 - x₀ 2) / L) * L := by field_simp [hL.ne']
        _ = ((k : ℝ) - 1 / 2) * L := by rw [this]
    let δ : ℝ := (L / 2 - R) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hRL)
    have hZero : (liftField L (periodizeBump x₀ hR)) =ᶠ[𝓝 y] 0 := by
      filter_upwards [Metric.ball_mem_nhds y hδ] with z hz
      rw [liftField_periodizeBump]
      change b (z - ((⌊(z 2 - x₀ 2) / L + 1 / 2⌋ : ℤ) : ℝ) • (L • e2)) = 0
      let m : ℤ := ⌊(z 2 - x₀ 2) / L + 1 / 2⌋
      have hHalfGe : (1 / 2 : ℝ) ≤ |((k - m : ℤ) : ℝ) - 1 / 2| := by
        rcases le_or_gt (k - m) 0 with hkm | hkm
        · have : ((k - m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hkm
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have : (1 : ℝ) ≤ ((k - m : ℤ) : ℝ) := by exact_mod_cast hkm
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hYDist : L / 2 ≤ |(y 2 - x₀ 2) - (m : ℝ) * L| := by
        have hEqM : y 2 - x₀ 2 - (m : ℝ) * L = (((k - m : ℤ) : ℝ) - 1 / 2) * L := by
          rw [hy2]; push_cast; ring
        rw [hEqM, abs_mul, abs_of_pos hL]
        nlinarith
      have hZ2 : |z 2 - y 2| < δ := by
        have hN : ‖z - y‖ < δ := Metric.mem_ball.mp hz
        have hC : |z 2 - y 2| = ‖(z - y) 2‖ := (Real.norm_eq_abs _).symm
        rw [hC]
        exact (PiLp.norm_apply_le (z - y) 2).trans_lt hN
      have hZDist : R < |(z 2 - x₀ 2) - (m : ℝ) * L| := by
        have hTri : |y 2 - x₀ 2 - m * L| ≤ |z 2 - y 2| + |z 2 - x₀ 2 - m * L| := by
          calc
            |y 2 - x₀ 2 - m * L| = |(y 2 - z 2) + (z 2 - x₀ 2 - m * L)| := by ring_nf
            _ ≤ |y 2 - z 2| + |z 2 - x₀ 2 - m * L| := abs_add_le _ _
            _ = |z 2 - y 2| + |z 2 - x₀ 2 - m * L| := by rw [abs_sub_comm]
        have hδLe : δ ≤ L / 2 - R := by dsimp [δ]; linarith
        linarith
      have hOut : R ≤ dist (z - (m : ℝ) • (L • e2)) x₀ := by
        rw [dist_eq_norm]
        have hComp : |(z 2 - x₀ 2) - (m : ℝ) * L| ≤ ‖z - (m : ℝ) • (L • e2) - x₀‖ := by
          have hC : |(z 2 - x₀ 2) - (m : ℝ) * L| = ‖(z - (m : ℝ) • (L • e2) - x₀) 2‖ := by
            rw [Real.norm_eq_abs]
            congr 1
            simp [e2]
            ring
          rw [hC]
          exact PiLp.norm_apply_le _ 2
        exact hZDist.le.trans hComp
      exact Function.notMem_support.mp (by rw [b.support_eq, Metric.mem_ball]; linarith)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hZero

theorem liftField_periodizeBump_fderiv_eq_zero_of_eq_zero {L : ℝ} [Fact (0 < L)]
    (x₀ : Cartesian) {R : ℝ} (hR : 0 < R) (_hRL : R < L / 2) {y : Cartesian}
    (hy0 : liftField L (periodizeBump x₀ hR) y = 0) :
    fderiv ℝ (liftField L (periodizeBump x₀ hR)) y = 0 := by
  have hMin : IsLocalMin (liftField L (periodizeBump x₀ hR)) y :=
    Filter.Eventually.of_forall fun z ↦ by
      rw [hy0]
      exact liftField_periodizeBump_nonneg x₀ hR z
  exact hMin.fderiv_eq_zero

theorem liftField_periodizeBump_eq_zero_of_fundamentalTube_diff {L : ℝ} [Fact (0 < L)]
    (x₀ : Cartesian) {R : ℝ} (hR : 0 < R) (_hRL : R < L / 2)
    (_hx0 : 0 < x₀ 2 ∧ x₀ 2 < L) (hSlab : R < min (x₀ 2) (L - x₀ 2))
    {y : Cartesian} (hyz : y 2 ∈ Ico 0 L) (hyBall : y ∉ Metric.ball x₀ R) :
    liftField L (periodizeBump x₀ hR) y = 0 := by
  have hL : (0 : ℝ) < L := Fact.out
  rw [liftField_periodizeBump]
  let m : ℤ := ⌊(y 2 - x₀ 2) / L + 1 / 2⌋
  let b : ContDiffBump x₀ := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  change b (y - (m : ℝ) • (L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = 0
  by_cases hm : m = 0
  · rw [hm, Int.cast_zero, zero_smul, sub_zero]
    exact Function.notMem_support.mp (by rw [b.support_eq]; exact hyBall)
  · have hOut : R < |y 2 - x₀ 2 - (m : ℝ) * L| := by
      rcases Int.lt_or_lt_of_ne hm with hm_neg | hm_pos
      · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
        have hLow : y 2 - x₀ 2 - (m : ℝ) * L ≥ L - x₀ 2 := by
          have : -(m : ℝ) * L ≥ L := by nlinarith [hL]
          linarith [hyz.1]
        have hMin : R < L - x₀ 2 := hSlab.trans_le (min_le_right _ _)
        exact lt_abs.mpr (Or.inl (hMin.trans_le hLow))
      · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have hHigh : y 2 - x₀ 2 - (m : ℝ) * L < -x₀ 2 := by
          have : (m : ℝ) * L ≥ L := by nlinarith [hL]
          linarith [hyz.2]
        have hMin : R < x₀ 2 := hSlab.trans_le (min_le_left _ _)
        exact lt_abs.mpr (Or.inr (by linarith))
    have hComp : |y 2 - x₀ 2 - (m : ℝ) * L| ≤
        dist (y - (m : ℝ) • (L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) x₀ := by
      rw [dist_eq_norm]
      have hEq : |y 2 - x₀ 2 - (m : ℝ) * L| =
          ‖(y - (m : ℝ) • (L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) - x₀) 2‖ := by
        rw [Real.norm_eq_abs]
        congr 1
        simp
        ring
      rw [hEq]
      exact PiLp.norm_apply_le _ 2
    exact Function.notMem_support.mp (by rw [b.support_eq, Metric.mem_ball]; linarith)

theorem liftField_periodizeBump_eq_zero_of_mem_liftedSurface {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (x₀ : Cartesian) {R : ℝ} (hR : 0 < R) (hBall : Metric.ball x₀ R ⊆ liftedTube h)
    {y : Cartesian} (hy : y ∈ liftedSurface h) :
    liftField L (periodizeBump x₀ hR) y = 0 := by
  rw [liftField_periodizeBump]
  let m : ℤ := ⌊(y 2 - x₀ 2) / L + 1 / 2⌋
  let b : ContDiffBump x₀ := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  change b (y - (m : ℝ) • (L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = 0
  have hyShift : y - (m : ℝ) • (L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∉ Metric.ball x₀ R := by
    intro hIn
    have hInTube : y - (m : ℝ) • (L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ liftedTube h :=
      hBall hIn
    have hProj : periodicProjection L
          (y - (m : ℝ) • (L • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
        periodicProjection L y := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [periodicProjection]
      · exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr
          ⟨m, by simp [PiLp.sub_apply, zsmul_eq_mul]⟩)
    have hyTube : y ∈ liftedTube h := by
      change periodicProjection L y ∈ tube h
      rwa [← hProj]
    have hSurf : periodicProjection L y ∈ surface h := hy
    rw [surface_eq_radiusGraph hc hp] at hSurf
    change ‖(periodicProjection L y).1‖ = h (periodicProjection L y).2 at hSurf
    change ‖(periodicProjection L y).1‖ < h (periodicProjection L y).2 at hyTube
    linarith [hSurf]
  exact Function.notMem_support.mp (by rw [b.support_eq]; exact hyShift)

/-- A globally `C¹` vector field vanishing outside a ball has zero divergence integral on `Cartesian`. -/
theorem integral_divergenceOf_eq_zero_of_compactSupport
    {W : Cartesian → Cartesian} (hW : ContDiff ℝ 1 W) {x₀ : Cartesian} {R : ℝ}
    (hSupp : ∀ y ∉ Metric.ball x₀ R, W y = 0) :
    (∫ x : Cartesian, divergenceOf (fderiv ℝ W x)) = 0 := by
  by_cases hR0 : 0 ≤ R
  swap
  · have hEmpty : Metric.ball x₀ R = ∅ := Metric.ball_eq_empty.mpr (by linarith)
    have hW0 : W = fun _ ↦ 0 := funext fun y ↦ hSupp y (by simp [hEmpty])
    simp [hW0, divergenceOf]
  have hDiffW : Differentiable ℝ W := hW.differentiable one_ne_zero
  have hContF : Continuous (fderiv ℝ W) := hW.continuous_fderiv one_ne_zero
  have hFZero : ∀ y ∉ Metric.closedBall x₀ R, fderiv ℝ W y = 0 := by
    intro y hy
    have hDist : R < dist y x₀ := not_le.mp (by simpa [Metric.mem_closedBall] using hy)
    have hEv : W =ᶠ[𝓝 y] 0 := by
      filter_upwards [Metric.ball_mem_nhds y (sub_pos.mpr hDist)] with z hz
      apply hSupp z
      intro hIn
      have h1 : dist y z < dist y x₀ - R := by
        simpa [dist_comm] using Metric.mem_ball.mp hz
      have h2 : dist x₀ z < R := by
        simpa [dist_comm] using Metric.mem_ball.mp hIn
      have := (dist_triangle_right y x₀ z).trans_lt (add_lt_add h1 h2)
      linarith
    rw [hEv.fderiv_eq]
    simp
  have hIntCoord (i : Fin 3) :
      Integrable (fun x : Cartesian ↦ fderiv ℝ W x (EuclideanSpace.single i 1) i) volume := by
    have hContI : Continuous (fun x : Cartesian ↦ fderiv ℝ W x (EuclideanSpace.single i 1) i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
        ((hContF.clm_apply continuous_const))
    have hSuppI : HasCompactSupport (fun x : Cartesian ↦ fderiv ℝ W x (EuclideanSpace.single i 1) i) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R) fun y hy ↦ by
        by_contra hNot
        exact hy (by simp [hFZero y hNot])
    exact hContI.integrable_of_hasCompactSupport hSuppI
  have hCoordZero (i : Fin 3) :
      (∫ x : Cartesian, fderiv ℝ W x (EuclideanSpace.single i 1) i) = 0 := by
    let g : Cartesian → ℝ := fun x ↦ fderiv ℝ W x (EuclideanSpace.single i 1) i
    let e : Cartesian ≃ᵐ ℝ × (Fin 2 → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i)
    have he : MeasurePreserving e (volume : Measure Cartesian)
        ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).comp
        (PiLp.volume_preserving_ofLp (Fin 3))
    have he_symm_apply (p : ℝ × (Fin 2 → ℝ)) :
        e.symm p = WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2) :=
      rfl
    let fP : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ g (e.symm p)
    have hIntP : Integrable fP ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
      (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (hIntCoord i)
    rw [← he.symm.integral_comp']
    have hFub : (∫ p : ℝ × (Fin 2 → ℝ), fP p) =
        ∫ q : Fin 2 → ℝ, ∫ t : ℝ, fP (t, q) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_symm fP hIntP
    change (∫ p : ℝ × (Fin 2 → ℝ), fP p) = 0
    rw [hFub]
    refine integral_eq_zero_of_ae (ae_of_all _ fun q ↦ ?_)
    let γ : ℝ → Cartesian := fun t ↦ e.symm (t, q)
    let ei : Cartesian := EuclideanSpace.single i (1 : ℝ)
    have hγEq : γ = fun s ↦ s • ei + γ 0 := by
      funext s
      ext j
      dsimp only [γ]
      rw [he_symm_apply (s, q), he_symm_apply (0, q)]
      change (Fin.insertNth (α := fun _ ↦ ℝ) i s q) j =
        s * ei.ofLp j + (Fin.insertNth (α := fun _ ↦ ℝ) i 0 q) j
      fin_cases i <;> fin_cases j <;> simp [ei, Fin.insertNth, Fin.succAboveCases]
    have hγD (t : ℝ) : HasDerivAt γ ei t := by
      rw [hγEq]
      exact hasDerivAt_line (γ 0) ei t
    have hProjD (t : ℝ) : HasDerivAt (fun s ↦ W (γ s) i) (g (γ t)) t := by
      have hC := (innerSL ℝ ei).hasFDerivAt.comp_hasDerivAt t
        ((hDiffW (γ t)).hasFDerivAt.comp_hasDerivAt t (hγD t))
      simpa only [Function.comp_def, innerSL_apply_apply, ei,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul, g] using hC
    let a : ℝ := x₀ i - (R + 1)
    let b : ℝ := x₀ i + (R + 1)
    have hOut (t : ℝ) (ht : t ∉ Ioo a b) : γ t ∉ Metric.closedBall x₀ R := by
      intro hMem
      have hDist : |γ t i - x₀ i| ≤ R := by
        have hC : |γ t i - x₀ i| = ‖(γ t - x₀) i‖ := (Real.norm_eq_abs _).symm
        rw [hC]
        exact (PiLp.norm_apply_le (γ t - x₀) i).trans (Metric.mem_closedBall.mp hMem)
      have hTi : γ t i = t := by
        dsimp only [γ]
        rw [he_symm_apply (t, q)]
        exact @Fin.insertNth_apply_same 2 (fun _ ↦ ℝ) i t q
      rw [hTi] at hDist
      have hAbs := abs_le.mp hDist
      apply ht
      refine ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
    have hgZero (t : ℝ) (ht : t ∉ Ioc a b) : g (γ t) = 0 := by
      have ht' : t ∉ Ioo a b := fun hIn ↦ ht ⟨hIn.1, hIn.2.le⟩
      simp [g, hFZero (γ t) (hOut t ht')]
    have hab : a ≤ b := by dsimp only [a, b]; linarith
    have hSetEq : (∫ t : ℝ, g (γ t)) = ∫ t in Ioc a b, g (γ t) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hgZero).symm
    have hIntDeriv : (∫ t in Ioc a b, g (γ t)) = W (γ b) i - W (γ a) i := by
      rw [← intervalIntegral.integral_of_le hab]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hProjD t) ?_
      exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
        (hContF.clm_apply continuous_const) |>.comp (hγD 0 |> fun _ ↦
          by
            rw [hγEq]
            exact (continuous_id.smul continuous_const).add continuous_const)).intervalIntegrable a b
    have hWa : W (γ a) = 0 := hSupp (γ a) (fun hB ↦ hOut a (fun hIn ↦ lt_irrefl a hIn.1)
      (Metric.ball_subset_closedBall hB))
    have hWb : W (γ b) = 0 := hSupp (γ b) (fun hB ↦ hOut b (fun hIn ↦ lt_irrefl b hIn.2)
      (Metric.ball_subset_closedBall hB))
    change (∫ t : ℝ, fP (t, q)) = 0
    rw [show (∫ t : ℝ, fP (t, q)) = ∫ t : ℝ, g (γ t) from rfl, hSetEq, hIntDeriv, hWa, hWb]
    simp
  change (∫ x : Cartesian, ∑ i : Fin 3, fderiv ℝ W x (EuclideanSpace.single i 1) i) = 0
  rw [integral_finsetSum Finset.univ fun i _ ↦ hIntCoord i]
  exact Finset.sum_eq_zero fun i _ ↦ hCoordZero i

set_option maxHeartbeats 600000 in
/-- Upgrade weak momentum identity on smooth periodic test fields to classical pointwise momentum on
`liftedTube h`. -/
theorem momentum_of_weak {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z) (η : ℝ)
    {u : Velocity L} (hu2 : ContDiffOn ℝ 2 (liftField L u) (liftedTube h))
    {p : Pressure L} (hp1 : ContDiffOn ℝ 1 (liftField L p) (liftedTube h))
    {d : Pressure L} (hd1 : ContDiffOn ℝ 1 (liftField L d) (liftedTube h))
    {f_tot : Velocity L} (hfCont : ContinuousOn (liftField L f_tot) (liftedTube h))
    (hIncomp : ∀ x ∈ liftedTube h,
      divergenceOf (fderivWithin ℝ (liftField L u) (liftedTube h) x) = liftField L d x)
    {b : PeriodicSpace L → Cartesian}
    (hWeak : ∀ ψ : PeriodicSpace L → Cartesian, ContDiff ℝ ∞ (liftField L ψ) →
      (∫ x in fundamentalTube h,
          frobeniusPairing (stress η (liftField L p x)
              (fderivWithin ℝ (liftField L u) (liftedTube h) x))
            (fderiv ℝ (liftField L ψ) x)) =
        (∫ x in fundamentalTube h,
            ⟪liftField L f_tot x - η • gradientWithin (liftField L d) (liftedTube h) x,
              liftField L ψ x⟫_ℝ) +
          tubeWallPairing L h (liftField L b) (liftField L ψ)) :
    ∀ x ∈ liftedTube h,
      (-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
        gradientWithin (liftField L p) (liftedTube h) x = liftField L f_tot x := by
  classical
  have hL : (0 : ℝ) < L := Fact.out
  have hh1 : ContDiff ℝ 1 (liftCircle L h) := hh.of_le (by norm_num)
  have hcL : Continuous (liftCircle L h) := hh1.continuous
  have hc : Continuous h := continuous_coinduced_dom.mpr hcL
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  let R_mom : Cartesian → Cartesian := fun x ↦
    (-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
      gradientWithin (liftField L p) (liftedTube h) x - liftField L f_tot x
  have hContR : ContinuousOn R_mom (liftedTube h) := by
    have hLapCont : ContinuousOn (fun x ↦ InnerProductSpace.laplacianWithin (liftField L u)
        (liftedTube h) x) (liftedTube h) := by
      have hFun : ∀ x ∈ liftedTube h,
          InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x =
            ∑ i : Fin 3, (iteratedFDerivWithin ℝ 2 (liftField L u) (liftedTube h) x)
              ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
        intro x hx
        rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
          (liftField L u) hOpenU.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [EuclideanSpace.basisFun_apply]
      refine continuousOn_finsetSum Finset.univ (fun i _ ↦ ?_) |>.congr (fun x hx ↦ hFun x hx)
      have hItCont : ContinuousOn (iteratedFDerivWithin ℝ 2 (liftField L u) (liftedTube h))
          (liftedTube h) := hu2.continuousOn_iteratedFDerivWithin le_rfl hOpenU.uniqueDiffOn
      exact (continuous_eval_const
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)]).comp_continuousOn
          hItCont
    have hGradCont : ContinuousOn (gradientWithin (liftField L p) (liftedTube h)) (liftedTube h) :=
      (InnerProductSpace.toDual ℝ Cartesian).symm.continuous.comp_continuousOn
        (hp1.continuousOn_fderivWithin hOpenU.uniqueDiffOn le_rfl)
    exact ((hLapCont.const_smul (-η)).add hGradCont).sub hfCont
  have hZeroInterior : ∀ x₀ ∈ liftedTube h, x₀ 2 ∈ Ioo 0 L → R_mom x₀ = 0 := by
    intro x₀ hx₀ hx₀Z
    by_contra hNe
    let v : Cartesian := R_mom x₀
    have hvPos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hNe)
    let interiorF : Set Cartesian := liftedTube h ∩ {y : Cartesian | 0 < y 2 ∧ y 2 < L}
    have hOpenI : IsOpen interiorF :=
      hOpenU.inter (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2))
    have hx₀I : x₀ ∈ interiorF := ⟨hx₀, hx₀Z.1, hx₀Z.2⟩
    obtain ⟨δ₁, hδ₁, hBallI⟩ := Metric.mem_nhds_iff.mp (hOpenI.mem_nhds hx₀I)
    have hInnCont : ContinuousOn (fun y ↦ ⟪R_mom y, v⟫_ℝ) (liftedTube h) :=
      hContR.inner continuousOn_const
    obtain ⟨δ₂, hδ₂, hδ₂Ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hInnCont x₀ hx₀).tendsto
      (‖v‖ ^ 2 / 2) (half_pos hvPos)
    let R : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min (L / 4) (min (x₀ 2) (L - x₀ 2) / 2))
    have hR : 0 < R := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂))
      (lt_min (by positivity) (half_pos (lt_min hx₀Z.1 (sub_pos.mpr hx₀Z.2))))
    have hRL : R < L / 2 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hSlab : R < min (x₀ 2) (L - x₀ 2) :=
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self
        (lt_min hx₀Z.1 (sub_pos.mpr hx₀Z.2))))
    have hClosedBallSub : Metric.closedBall x₀ R ⊆ interiorF := fun y hy ↦
      hBallI (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt
        ((min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))))
    have hClosedBallU : Metric.closedBall x₀ R ⊆ liftedTube h := fun y hy ↦ (hClosedBallSub hy).1
    have hBallU : Metric.ball x₀ R ⊆ liftedTube h := Metric.ball_subset_closedBall.trans hClosedBallU
    let Φ : PeriodicSpace L → ℝ := periodizeBump x₀ (half_pos hR)
    let ψ : PeriodicSpace L → Cartesian := fun q ↦ Φ q • v
    have hΦCont : ContDiff ℝ ∞ (liftField L Φ) :=
      contDiff_liftField_periodizeBump x₀ (half_pos hR) (by linarith)
    have hψCont : ContDiff ℝ ∞ (liftField L ψ) := hΦCont.smul contDiff_const
    have hW_call := hWeak ψ hψCont
    have hWallZero : tubeWallPairing L h (liftField L b) (liftField L ψ) = 0 := by
      unfold tubeWallPairing
      refine setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦
        setIntegral_eq_zero_of_forall_eq_zero fun θ _ ↦ ?_
      have hSurf : tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) ∈ liftedSurface h := by
        change periodicProjection L (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) ∈ surface h
        rw [surface_eq_radiusGraph hc hp]
        change ‖(periodicProjection L (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))).1‖ =
          h (periodicProjection L (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))).2
        have hSq : ‖(periodicProjection L (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))).1‖ ^ 2 =
            liftCircle L h z ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          change (liftCircle L h z * Real.cos θ) ^ 2 + (liftCircle L h z * Real.sin θ) ^ 2 = _
          nlinarith [Real.cos_sq_add_sin_sq θ]
        exact (sq_eq_sq₀ (norm_nonneg _) (hp _).le).mp hSq
      have hBallU2 : Metric.ball x₀ (R / 2) ⊆ liftedTube h :=
        (Metric.ball_subset_ball (by linarith)).trans hBallU
      have hΦ0 := liftField_periodizeBump_eq_zero_of_mem_liftedSurface hc hp x₀
        (half_pos hR) hBallU2 hSurf
      have hψ0 : liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) = 0 := by
        change liftField L Φ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) • v = 0
        rw [hΦ0, zero_smul]
      rw [hψ0, inner_zero_right, zero_mul]
    rw [hWallZero, add_zero] at hW_call
    let bBump : ContDiffBump x₀ := ⟨(R / 2) / 2, R / 2, by positivity, by linarith⟩
    let ψ_loc : Cartesian → Cartesian := fun y ↦ bBump y • v
    have hψ_loc_c : ContDiff ℝ ∞ ψ_loc := bBump.contDiff.smul contDiff_const
    let W : Cartesian → Cartesian := fun y ↦
      if y ∈ liftedTube h then
        stress η (liftField L p y) (fderiv ℝ (liftField L u) y) (ψ_loc y)
      else 0
    have hWSupp : ∀ y ∉ Metric.ball x₀ (R / 2), W y = 0 := by
      intro y hy
      by_cases hyU : y ∈ liftedTube h
      · have hB0 : bBump y = 0 :=
          Function.notMem_support.mp (by rw [bBump.support_eq]; exact hy)
        simp [W, hyU, ψ_loc, hB0]
      · simp [W, hyU]
    have hWSuppR : ∀ y ∉ Metric.ball x₀ R, W y = 0 := fun y hy ↦
      hWSupp y fun hIn ↦ hy (Metric.ball_subset_ball (by linarith) hIn)
    have hW_c1 : ContDiff ℝ 1 W := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ liftedTube h
      · have hAt : ContDiffAt ℝ 1 (fun z ↦
            stress η (liftField L p z) (fderiv ℝ (liftField L u) z) (ψ_loc z)) y := by
          have hpAt : ContDiffAt ℝ 1 (liftField L p) y := hp1.contDiffAt (hOpenU.mem_nhds hy)
          have hu2At : ContDiffAt ℝ 2 (liftField L u) y := hu2.contDiffAt (hOpenU.mem_nhds hy)
          have hDuAt : ContDiffAt ℝ 1 (fderiv ℝ (liftField L u)) y := hu2At.fderiv_right (m := 1) (by decide)
          have hψAt : ContDiffAt ℝ 1 ψ_loc y := (hψ_loc_c.of_le (by norm_num)).contDiffAt
          have hStressAt : ContDiffAt ℝ 1 (fun z ↦
              stress η (liftField L p z) (fderiv ℝ (liftField L u) z)) y := by
            have h1 : ContDiffAt ℝ 1 (fun z ↦
                (-liftField L p z) • ContinuousLinearMap.id ℝ Cartesian) y :=
              hpAt.neg.smul contDiffAt_const
            have h2 : ContDiffAt ℝ 1 (fun z ↦
                (2 * η) • ((1 / 2 : ℝ) •
                  (fderiv ℝ (liftField L u) z + realAdjointCLM (fderiv ℝ (liftField L u) z)))) y :=
              ((hDuAt.add (realAdjointCLM.contDiff.contDiffAt.comp y hDuAt)).const_smul
                (1 / 2 : ℝ)).const_smul (2 * η)
            exact h1.add h2
          exact hStressAt.clm_apply hψAt
        refine hAt.congr_of_eventuallyEq ?_
        filter_upwards [hOpenU.mem_nhds hy] with z hz
        simp [W, hz]
      · have hDist : R < dist y x₀ := by
          by_contra hLe
          exact hy (hClosedBallU (not_lt.mp hLe))
        have hEv0 : W =ᶠ[𝓝 y] 0 := by
          filter_upwards [Metric.ball_mem_nhds y (sub_pos.mpr hDist)] with z hz
          apply hWSuppR z
          intro hIn
          have h1 : dist y z < dist y x₀ - R := by
            simpa [dist_comm] using Metric.mem_ball.mp hz
          have h2 : dist x₀ z < R := by
            simpa [dist_comm] using Metric.mem_ball.mp hIn
          have := (dist_triangle_right y x₀ z).trans_lt (add_lt_add h1 h2)
          linarith
        exact (contDiffAt_const (c := (0 : Cartesian))).congr_of_eventuallyEq hEv0
    have hDivZero : (∫ y : Cartesian, divergenceOf (fderiv ℝ W y)) = 0 :=
      integral_divergenceOf_eq_zero_of_compactSupport hW_c1 hWSuppR
    have hBallSubF : Metric.ball x₀ R ⊆ fundamentalTube h := fun y hy ↦
      ⟨hBallU hy, ⟨(hClosedBallSub (Metric.ball_subset_closedBall hy)).2.1.le,
        (hClosedBallSub (Metric.ball_subset_closedBall hy)).2.2⟩⟩
    have hDivZero_ball : (∫ y in Metric.ball x₀ R, divergenceOf (fderiv ℝ W y)) = 0 := by
      have hSuppD : ∀ y ∉ Metric.ball x₀ R, divergenceOf (fderiv ℝ W y) = 0 := by
        intro y hy
        have hDist : R / 2 < dist y x₀ := by
          have : R ≤ dist y x₀ := not_lt.mp (by simpa [Metric.mem_ball] using hy)
          linarith
        have hEv0 : W =ᶠ[𝓝 y] 0 := by
          filter_upwards [Metric.ball_mem_nhds y (sub_pos.mpr hDist)] with z hz
          apply hWSupp z
          intro hIn
          have h1 : dist y z < dist y x₀ - R / 2 := by
            simpa [dist_comm] using Metric.mem_ball.mp hz
          have h2 : dist x₀ z < R / 2 := by
            simpa [dist_comm] using Metric.mem_ball.mp hIn
          have := (dist_triangle_right y x₀ z).trans_lt (add_lt_add h1 h2)
          linarith
        simp [hEv0.fderiv_eq, divergenceOf]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hSuppD, hDivZero]
    -- Now express ∫_{ball x₀ R} div W via div_stress_mul_test and compare with hW_call
    have hDivFormula : ∀ y ∈ Metric.ball x₀ R,
        divergenceOf (fderiv ℝ W y) =
          ⟪η • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) y +
              η • gradientWithin (liftField L d) (liftedTube h) y -
              gradientWithin (liftField L p) (liftedTube h) y, ψ_loc y⟫_ℝ +
            frobeniusPairing (stress η (liftField L p y)
                (fderivWithin ℝ (liftField L u) (liftedTube h) y))
              (fderiv ℝ ψ_loc y) := by
      intro y hy
      have hyU : y ∈ liftedTube h := hBallU hy
      obtain ⟨DW, hDW, hDivDW⟩ := div_stress_mul_test hOpenU hyU η hu2 hp1 hd1
        (fun z hz ↦ by rw [← fderivWithin_of_isOpen hOpenU hz]; exact hIncomp z hz)
        (hψ_loc_c.of_le (by norm_num)).contDiffOn
      have hWEq : W =ᶠ[𝓝 y] fun z ↦ stress η (liftField L p z) (fderiv ℝ (liftField L u) z) (ψ_loc z) := by
        filter_upwards [hOpenU.mem_nhds hyU] with z hz
        simp [W, hz]
      have hDWeq : fderiv ℝ W y = DW := by rw [hWEq.fderiv_eq]; exact hDW.fderiv
      rw [hDWeq, hDivDW, fderivWithin_of_isOpen hOpenU hyU]
    -- Compare ∫_{fundamentalTube h} with ∫_{ball x₀ R} using Φ = bBump on ball x₀ R
    have hOpenSlab : IsOpen {y : Cartesian | |y 2 - x₀ 2| < L / 2} :=
      isOpen_Iio.preimage ((continuous_abs.comp ((PiLp.continuous_apply 2 _ 2).sub continuous_const)))
    have hBallSlab : Metric.ball x₀ R ⊆ {y : Cartesian | |y 2 - x₀ 2| < L / 2} := by
      intro y hy
      have hC : |y 2 - x₀ 2| = ‖(y - x₀) 2‖ := (Real.norm_eq_abs _).symm
      rw [mem_ofPred_eq, hC]
      exact (PiLp.norm_apply_le (y - x₀) 2).trans_lt ((Metric.mem_ball.mp hy).trans hRL)
    have hPhi_eq : ∀ y ∈ Metric.ball x₀ R, (liftField L Φ) =ᶠ[𝓝 y] bBump := fun y hy ↦ by
      filter_upwards [hOpenSlab.mem_nhds (hBallSlab hy)] with z hz
      exact liftField_periodizeBump_eq_on_slab x₀ (half_pos hR) hz
    have hPsi_eq_ball : ∀ y ∈ Metric.ball x₀ R, liftField L ψ y = ψ_loc y := by
      intro y hy
      have hP : liftField L Φ y = bBump y := (hPhi_eq y hy).self_of_nhds
      change liftField L Φ y • v = bBump y • v
      rw [hP]
    have hDpsi_eq_ball : ∀ y ∈ Metric.ball x₀ R, fderiv ℝ (liftField L ψ) y = fderiv ℝ ψ_loc y := by
      intro y hy
      have hEv : liftField L ψ =ᶠ[𝓝 y] ψ_loc :=
        (hPhi_eq y hy).mono fun z hz ↦ by
          change liftField L Φ z • v = bBump z • v
          rw [hz]
      exact hEv.fderiv_eq
    have hWeak_ball1 :
        (∫ y in fundamentalTube h,
            frobeniusPairing (stress η (liftField L p y)
                (fderivWithin ℝ (liftField L u) (liftedTube h) y))
              (fderiv ℝ (liftField L ψ) y)) =
          ∫ y in Metric.ball x₀ R,
            frobeniusPairing (stress η (liftField L p y)
                (fderivWithin ℝ (liftField L u) (liftedTube h) y))
              (fderiv ℝ ψ_loc y) := by
      have hOut0 : ∀ y ∈ fundamentalTube h \ Metric.ball x₀ R,
          frobeniusPairing (stress η (liftField L p y)
              (fderivWithin ℝ (liftField L u) (liftedTube h) y))
            (fderiv ℝ (liftField L ψ) y) = 0 := by
        intro y hy
        have hΦ0 := liftField_periodizeBump_eq_zero_of_fundamentalTube_diff x₀ (half_pos hR)
          (by linarith) hx₀Z ((half_lt_self hR).trans hSlab) hy.1.2
          (fun hIn ↦ hy.2 (Metric.ball_subset_ball (by linarith) hIn))
        have hDF0 := liftField_periodizeBump_fderiv_eq_zero_of_eq_zero x₀ (half_pos hR)
          (by linarith) hΦ0
        have hDψ0 : fderiv ℝ (liftField L ψ) y = 0 := by
          have hEq : liftField L ψ = fun z ↦ liftField L Φ z • v := rfl
          rw [hEq, (hΦCont.differentiable (by decide) y).hasFDerivAt.smul_const v |>.fderiv,
            hDF0]
          ext w; simp
        simp [frobeniusPairing, hDψ0]
      have hIntBall : IntegrableOn (fun y ↦
            frobeniusPairing (stress η (liftField L p y)
                (fderivWithin ℝ (liftField L u) (liftedTube h) y))
              (fderiv ℝ (liftField L ψ) y)) (Metric.ball x₀ R) volume := by
        have hStressCont : ContinuousOn (fun y ↦ stress η (liftField L p y)
            (fderivWithin ℝ (liftField L u) (liftedTube h) y)) (Metric.closedBall x₀ R) := by
          have hpC := hp1.continuousOn.mono hClosedBallU
          have hDuC := (hu2.of_le (by norm_num)).continuousOn_fderivWithin
            hOpenU.uniqueDiffOn le_rfl |>.mono hClosedBallU
          have h1 := hpC.neg.smul (continuousOn_const (c := ContinuousLinearMap.id ℝ Cartesian))
          have h2 : ContinuousOn (fun y ↦ (2 * η) • strain
              (fderivWithin ℝ (liftField L u) (liftedTube h) y)) (Metric.closedBall x₀ R) := by
            let strainCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
              (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + realAdjointCLM)
            exact (strainCLM.continuous.comp_continuousOn hDuC).const_smul (2 * η)
          exact h1.add h2
        have hDpsiCont : ContinuousOn (fderiv ℝ (liftField L ψ)) (Metric.closedBall x₀ R) :=
          (hψCont.continuous_fderiv (by simp)).continuousOn
        have hContB : ContinuousOn (fun y ↦ frobeniusPairing (stress η (liftField L p y)
            (fderivWithin ℝ (liftField L u) (liftedTube h) y)) (fderiv ℝ (liftField L ψ) y))
            (Metric.closedBall x₀ R) := by
          unfold frobeniusPairing
          exact continuousOn_finsetSum Finset.univ fun i _ ↦
            (hStressCont.clm_apply continuousOn_const).inner (hDpsiCont.clm_apply continuousOn_const)
        exact (hContB.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
          Metric.ball_subset_closedBall
      have hMeasDiff : MeasurableSet (fundamentalTube h \ Metric.ball x₀ R) :=
        (measurableSet_fundamentalTube hc).diff measurableSet_ball
      have hIntDiff : IntegrableOn (fun y ↦
            frobeniusPairing (stress η (liftField L p y)
                (fderivWithin ℝ (liftField L u) (liftedTube h) y))
              (fderiv ℝ (liftField L ψ) y))
            (fundamentalTube h \ Metric.ball x₀ R) volume :=
        (integrableOn_zero (μ := volume)).congr_fun (fun y hy ↦ (hOut0 y hy).symm) hMeasDiff
      have hZeroDiff : (∫ y in fundamentalTube h \ Metric.ball x₀ R,
            frobeniusPairing (stress η (liftField L p y)
                (fderivWithin ℝ (liftField L u) (liftedTube h) y))
              (fderiv ℝ (liftField L ψ) y)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero hOut0
      calc
        (∫ y in fundamentalTube h,
            frobeniusPairing (stress η (liftField L p y)
                (fderivWithin ℝ (liftField L u) (liftedTube h) y))
              (fderiv ℝ (liftField L ψ) y))
          = (∫ y in Metric.ball x₀ R ∪ (fundamentalTube h \ Metric.ball x₀ R),
              frobeniusPairing (stress η (liftField L p y)
                  (fderivWithin ℝ (liftField L u) (liftedTube h) y))
                (fderiv ℝ (liftField L ψ) y)) := by rw [union_sdiff_cancel hBallSubF]
        _ = (∫ y in Metric.ball x₀ R,
              frobeniusPairing (stress η (liftField L p y)
                  (fderivWithin ℝ (liftField L u) (liftedTube h) y))
                (fderiv ℝ (liftField L ψ) y)) + 0 := by
              rw [setIntegral_union disjoint_sdiff_self_right hMeasDiff hIntBall hIntDiff,
                hZeroDiff]
        _ = ∫ y in Metric.ball x₀ R,
              frobeniusPairing (stress η (liftField L p y)
                  (fderivWithin ℝ (liftField L u) (liftedTube h) y))
                (fderiv ℝ ψ_loc y) := by
              rw [add_zero]
              refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
              rw [hDpsi_eq_ball y hy]
    have hWeak_ball2 :
        (∫ y in fundamentalTube h,
            ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
              liftField L ψ y⟫_ℝ) =
          ∫ y in Metric.ball x₀ R,
            ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
              ψ_loc y⟫_ℝ := by
      have hOut0 : ∀ y ∈ fundamentalTube h \ Metric.ball x₀ R,
          ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
            liftField L ψ y⟫_ℝ = 0 := by
        intro y hy
        have hΦ0 := liftField_periodizeBump_eq_zero_of_fundamentalTube_diff x₀ (half_pos hR)
          (by linarith) hx₀Z ((half_lt_self hR).trans hSlab) hy.1.2
          (fun hIn ↦ hy.2 (Metric.ball_subset_ball (by linarith) hIn))
        have hψ0 : liftField L ψ y = 0 := by
          change liftField L Φ y • v = 0
          rw [hΦ0, zero_smul]
        rw [hψ0, inner_zero_right]
      have hIntBall : IntegrableOn (fun y ↦
            ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
              liftField L ψ y⟫_ℝ) (Metric.ball x₀ R) volume := by
        have hDGradC : ContinuousOn (gradientWithin (liftField L d) (liftedTube h))
            (Metric.closedBall x₀ R) :=
          ((InnerProductSpace.toDual ℝ Cartesian).symm.continuous.comp_continuousOn
            (hd1.continuousOn_fderivWithin hOpenU.uniqueDiffOn le_rfl)).mono hClosedBallU
        have hContB : ContinuousOn (fun y ↦
            ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
              liftField L ψ y⟫_ℝ) (Metric.closedBall x₀ R) :=
          ((hfCont.mono hClosedBallU).sub (hDGradC.const_smul η)).inner
            (hψCont.continuous.continuousOn)
        exact (hContB.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
          Metric.ball_subset_closedBall
      have hMeasDiff : MeasurableSet (fundamentalTube h \ Metric.ball x₀ R) :=
        (measurableSet_fundamentalTube hc).diff measurableSet_ball
      have hIntDiff : IntegrableOn (fun y ↦
            ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
              liftField L ψ y⟫_ℝ) (fundamentalTube h \ Metric.ball x₀ R) volume :=
        (integrableOn_zero (μ := volume)).congr_fun (fun y hy ↦ (hOut0 y hy).symm) hMeasDiff
      have hZeroDiff : (∫ y in fundamentalTube h \ Metric.ball x₀ R,
            ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
              liftField L ψ y⟫_ℝ) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero hOut0
      calc
        (∫ y in fundamentalTube h,
            ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
              liftField L ψ y⟫_ℝ)
          = (∫ y in Metric.ball x₀ R ∪ (fundamentalTube h \ Metric.ball x₀ R),
              ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
                liftField L ψ y⟫_ℝ) := by rw [union_sdiff_cancel hBallSubF]
        _ = (∫ y in Metric.ball x₀ R,
              ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
                liftField L ψ y⟫_ℝ) + 0 := by
              rw [setIntegral_union disjoint_sdiff_self_right hMeasDiff hIntBall hIntDiff,
                hZeroDiff]
        _ = ∫ y in Metric.ball x₀ R,
              ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
                ψ_loc y⟫_ℝ := by
              rw [add_zero]
              refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
              rw [hPsi_eq_ball y hy]
    rw [hWeak_ball1, hWeak_ball2] at hW_call
    have hSumDiv :
        (∫ y in Metric.ball x₀ R,
            (⟪η • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) y +
                η • gradientWithin (liftField L d) (liftedTube h) y -
                gradientWithin (liftField L p) (liftedTube h) y, ψ_loc y⟫_ℝ +
              frobeniusPairing (stress η (liftField L p y)
                  (fderivWithin ℝ (liftField L u) (liftedTube h) y))
                (fderiv ℝ ψ_loc y))) = 0 := by
      rw [← setIntegral_congr_fun measurableSet_ball hDivFormula]
      exact hDivZero_ball
    have hIntTerm1 : IntegrableOn (fun y ↦
          ⟪η • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) y +
              η • gradientWithin (liftField L d) (liftedTube h) y -
              gradientWithin (liftField L p) (liftedTube h) y, ψ_loc y⟫_ℝ)
        (Metric.ball x₀ R) volume := by
      have hLapC : ContinuousOn (fun y ↦ (-η) • InnerProductSpace.laplacianWithin (liftField L u)
            (liftedTube h) y + gradientWithin (liftField L p) (liftedTube h) y)
          (Metric.closedBall x₀ R) :=
        ((hContR.mono hClosedBallU).add (hfCont.mono hClosedBallU)).congr
          fun y _ ↦ by dsimp [R_mom]; module
      have hDGradC : ContinuousOn (gradientWithin (liftField L d) (liftedTube h))
          (Metric.closedBall x₀ R) :=
        ((InnerProductSpace.toDual ℝ Cartesian).symm.continuous.comp_continuousOn
          (hd1.continuousOn_fderivWithin hOpenU.uniqueDiffOn le_rfl)).mono hClosedBallU
      have hContT : ContinuousOn (fun y ↦
          ⟪η • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) y +
              η • gradientWithin (liftField L d) (liftedTube h) y -
              gradientWithin (liftField L p) (liftedTube h) y, ψ_loc y⟫_ℝ)
          (Metric.closedBall x₀ R) := by
        have h1 : ContinuousOn (fun y ↦ (-η) • InnerProductSpace.laplacianWithin (liftField L u)
            (liftedTube h) y + gradientWithin (liftField L p) (liftedTube h) y)
            (Metric.closedBall x₀ R) := hLapC
        have h2 : ContinuousOn (fun y ↦ η • InnerProductSpace.laplacianWithin (liftField L u)
            (liftedTube h) y - gradientWithin (liftField L p) (liftedTube h) y)
            (Metric.closedBall x₀ R) := by
          have hEq : (fun y ↦ η • InnerProductSpace.laplacianWithin (liftField L u)
              (liftedTube h) y - gradientWithin (liftField L p) (liftedTube h) y) =
              fun y ↦ -((-η) • InnerProductSpace.laplacianWithin (liftField L u)
                (liftedTube h) y + gradientWithin (liftField L p) (liftedTube h) y) := by
            funext y; module
          rw [hEq]; exact h1.neg
        have h3 : ContinuousOn (fun y ↦ η • InnerProductSpace.laplacianWithin (liftField L u)
            (liftedTube h) y + η • gradientWithin (liftField L d) (liftedTube h) y -
            gradientWithin (liftField L p) (liftedTube h) y) (Metric.closedBall x₀ R) := by
          have hEq : (fun y ↦ η • InnerProductSpace.laplacianWithin (liftField L u)
              (liftedTube h) y + η • gradientWithin (liftField L d) (liftedTube h) y -
              gradientWithin (liftField L p) (liftedTube h) y) =
              fun y ↦ (η • InnerProductSpace.laplacianWithin (liftField L u)
                (liftedTube h) y - gradientWithin (liftField L p) (liftedTube h) y) +
                η • gradientWithin (liftField L d) (liftedTube h) y := by
            funext y; abel
          rw [hEq]; exact h2.add (hDGradC.const_smul η)
        exact h3.inner hψ_loc_c.continuous.continuousOn
      exact (hContT.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
        Metric.ball_subset_closedBall
    have hIntTerm2 : IntegrableOn (fun y ↦ frobeniusPairing (stress η (liftField L p y)
          (fderivWithin ℝ (liftField L u) (liftedTube h) y)) (fderiv ℝ ψ_loc y))
        (Metric.ball x₀ R) volume := by
      have hStressCont : ContinuousOn (fun y ↦ stress η (liftField L p y)
          (fderivWithin ℝ (liftField L u) (liftedTube h) y)) (Metric.closedBall x₀ R) := by
        have hpC := hp1.continuousOn.mono hClosedBallU
        have hDuC := (hu2.of_le (by norm_num)).continuousOn_fderivWithin
          hOpenU.uniqueDiffOn le_rfl |>.mono hClosedBallU
        have h1 := hpC.neg.smul (continuousOn_const (c := ContinuousLinearMap.id ℝ Cartesian))
        have h2 : ContinuousOn (fun y ↦ (2 * η) • strain
            (fderivWithin ℝ (liftField L u) (liftedTube h) y)) (Metric.closedBall x₀ R) := by
          let strainCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
            (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + realAdjointCLM)
          exact (strainCLM.continuous.comp_continuousOn hDuC).const_smul (2 * η)
        exact h1.add h2
      have hContB : ContinuousOn (fun y ↦ frobeniusPairing (stress η (liftField L p y)
          (fderivWithin ℝ (liftField L u) (liftedTube h) y)) (fderiv ℝ ψ_loc y))
          (Metric.closedBall x₀ R) := by
        unfold frobeniusPairing
        exact continuousOn_finsetSum Finset.univ fun i _ ↦
          (hStressCont.clm_apply continuousOn_const).inner
            ((hψ_loc_c.continuous_fderiv (by simp)).continuousOn.clm_apply continuousOn_const)
      exact (hContB.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
        Metric.ball_subset_closedBall
    rw [integral_add hIntTerm1 hIntTerm2, hW_call] at hSumDiv
    have hFinalZero : (∫ y in Metric.ball x₀ R, bBump y * ⟪R_mom y, v⟫_ℝ) = 0 := by
      have hEq : (fun y ↦
            ⟪η • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) y +
                η • gradientWithin (liftField L d) (liftedTube h) y -
                gradientWithin (liftField L p) (liftedTube h) y, ψ_loc y⟫_ℝ +
              ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
                ψ_loc y⟫_ℝ) = fun y ↦ -(bBump y * ⟪R_mom y, v⟫_ℝ) := by
        funext y
        dsimp only [ψ_loc, R_mom]
        rw [← inner_add_left, inner_smul_right]
        have hVec : (η • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) y +
            η • gradientWithin (liftField L d) (liftedTube h) y -
            gradientWithin (liftField L p) (liftedTube h) y) +
            (liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y) =
            -((-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) y +
              gradientWithin (liftField L p) (liftedTube h) y - liftField L f_tot y) := by
          module
        rw [hVec, inner_neg_left]
        ring
      have hIntF_ball : IntegrableOn (fun y ↦
            ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
              ψ_loc y⟫_ℝ) (Metric.ball x₀ R) volume := by
        have hDGradC : ContinuousOn (gradientWithin (liftField L d) (liftedTube h))
            (Metric.closedBall x₀ R) :=
          ((InnerProductSpace.toDual ℝ Cartesian).symm.continuous.comp_continuousOn
            (hd1.continuousOn_fderivWithin hOpenU.uniqueDiffOn le_rfl)).mono hClosedBallU
        have hContB : ContinuousOn (fun y ↦
            ⟪liftField L f_tot y - η • gradientWithin (liftField L d) (liftedTube h) y,
              ψ_loc y⟫_ℝ) (Metric.closedBall x₀ R) :=
          ((hfCont.mono hClosedBallU).sub (hDGradC.const_smul η)).inner
            hψ_loc_c.continuous.continuousOn
        exact (hContB.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
          Metric.ball_subset_closedBall
      rw [← integral_add hIntTerm1 hIntF_ball] at hSumDiv
      have hNeg0 : (∫ y in Metric.ball x₀ R, -(bBump y * ⟪R_mom y, v⟫_ℝ)) = 0 := by
        simpa only [hEq] using hSumDiv
      rwa [integral_neg, neg_eq_zero] at hNeg0
    have hNonnegBall : ∀ y ∈ Metric.ball x₀ R, 0 ≤ bBump y * ⟪R_mom y, v⟫_ℝ := by
      intro y hy
      have hDist2 : dist y x₀ < δ₂ := (Metric.mem_ball.mp hy).trans_le
        ((min_le_left _ _).trans ((min_le_right _ _).trans (half_lt_self hδ₂).le))
      have hInnDist := hδ₂Ball (hBallU hy) hDist2
      rw [Real.dist_eq, abs_lt] at hInnDist
      have hv0 : ⟪R_mom x₀, v⟫_ℝ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      exact mul_nonneg bBump.nonneg (by linarith [hInnDist.1])
    have hIntBump : IntegrableOn (fun y ↦ bBump y * ⟪R_mom y, v⟫_ℝ) (Metric.ball x₀ R) volume :=
      ((bBump.continuous.continuousOn.mul (hContR.mono hClosedBallU |>.inner continuousOn_const)).integrableOn_compact
        (isCompact_closedBall x₀ R)).mono_set Metric.ball_subset_closedBall
    have hSubS : Metric.ball x₀ ((R / 2) / 2) ⊆ Metric.ball x₀ R :=
      Metric.ball_subset_ball (by linarith)
    have hMonoSet : (∫ y in Metric.ball x₀ ((R / 2) / 2), bBump y * ⟪R_mom y, v⟫_ℝ) ≤
        ∫ y in Metric.ball x₀ R, bBump y * ⟪R_mom y, v⟫_ℝ :=
      setIntegral_mono_set hIntBump (ae_restrict_of_forall_mem measurableSet_ball
        fun y hy ↦ hNonnegBall y hy)
        (LE.le.eventuallyLE hSubS)
    have hSmallLow : (‖v‖ ^ 2 / 2) * (volume (Metric.ball x₀ ((R / 2) / 2))).toReal ≤
        ∫ y in Metric.ball x₀ ((R / 2) / 2), bBump y * ⟪R_mom y, v⟫_ℝ := by
      have hMeas : (∫ _ in Metric.ball x₀ ((R / 2) / 2), (‖v‖ ^ 2 / 2 : ℝ)) ≤
          ∫ y in Metric.ball x₀ ((R / 2) / 2), bBump y * ⟪R_mom y, v⟫_ℝ := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
          (hIntBump.mono_set hSubS) measurableSet_ball fun y hy ↦ ?_
        have hDist2 : dist y x₀ < δ₂ := (Metric.mem_ball.mp (hSubS hy)).trans_le
          ((min_le_left _ _).trans ((min_le_right _ _).trans (half_lt_self hδ₂).le))
        have hInnDist := hδ₂Ball (hBallU (hSubS hy)) hDist2
        rw [Real.dist_eq, abs_lt] at hInnDist
        have hv0 : ⟪R_mom x₀, v⟫_ℝ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
        have hB1 : bBump y = 1 :=
          bBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
        rw [hB1, one_mul]
        linarith [hInnDist.1]
      rwa [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def] at hMeas
    have hVolPos : 0 < (volume (Metric.ball x₀ ((R / 2) / 2))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (by positivity)).ne'
        measure_ball_lt_top.ne
    linarith [mul_pos (half_pos hvPos) hVolPos]
  -- L-periodicity of R_mom on liftedTube h
  have hR_per (k : ℤ) {y : Cartesian} (hy : y ∈ liftedTube h) :
      R_mom (y + WithLp.toLp 2 ![0, 0, k • L]) = R_mom y := by
    let shift : Cartesian := WithLp.toLp 2 ![0, 0, k • L]
    have hShiftU : y + shift ∈ liftedTube h := (mem_liftedTube_zsmul k y).mpr hy
    have hLapShift : InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) (y + shift) =
        InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) y := by
      rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis (liftField L u)
          hOpenU.uniqueDiffOn hShiftU (EuclideanSpace.basisFun (Fin 3) ℝ),
        InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis (liftField L u)
          hOpenU.uniqueDiffOn hy (EuclideanSpace.basisFun (Fin 3) ℝ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedFDerivWithin_of_isOpen 2 hOpenU hShiftU,
        iteratedFDerivWithin_of_isOpen 2 hOpenU hy, EuclideanSpace.basisFun_apply]
      simp only [iteratedFDeriv_two_apply]
      have hD2 : fderiv ℝ (fderiv ℝ (liftField L u)) (y + shift) =
          fderiv ℝ (fderiv ℝ (liftField L u)) y := by
        have hD1 : fderiv ℝ (liftField L u) =ᶠ[𝓝 y]
            fun z ↦ fderiv ℝ (liftField L u) (z + shift) := by
          filter_upwards with z
          exact (liftField_fderiv_periodic_zsmul u k z).symm
        rw [hD1.fderiv_eq]
        exact (fderiv_comp_add_right shift).symm
      rw [hD2]
    have hGradShift : gradientWithin (liftField L p) (liftedTube h) (y + shift) =
        gradientWithin (liftField L p) (liftedTube h) y := by
      unfold gradientWithin
      rw [fderivWithin_of_isOpen hOpenU hShiftU, fderivWithin_of_isOpen hOpenU hy]
      have hDp : fderiv ℝ (liftField L p) (y + shift) = fderiv ℝ (liftField L p) y := by
        have hEqP : (fun z ↦ liftField L p (z + shift)) = liftField L p :=
          funext fun z ↦ liftField_periodic_zsmul p k z
        rw [← fderiv_comp_add_right shift, hEqP]
      rw [hDp]
    have hFShift : liftField L f_tot (y + shift) = liftField L f_tot y :=
      liftField_periodic_zsmul f_tot k y
    dsimp only [R_mom]
    rw [hLapShift, hGradShift, hFShift]
  intro x hx
  by_cases hIntZ : ∃ k : ℤ, x 2 = (k : ℝ) * L
  · obtain ⟨k, hk⟩ := hIntZ
    have hLimPt : Tendsto (fun t : ℝ ↦ x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have hT : Tendsto (fun t : ℝ ↦ x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
          (𝓝[>] (0 : ℝ)) (𝓝 (x + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_const.add (continuous_id.smul continuous_const)).tendsto (0 : ℝ))
      rwa [zero_smul, add_zero] at hT
    obtain ⟨δ₀, hδ₀, hBall₀⟩ := Metric.mem_nhds_iff.mp (hOpenU.mem_nhds hx)
    have hEvIn : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ liftedTube h := by
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
      refine hBall₀ ?_
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
        show ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)‖ = 1 from by simp,
        mul_one, Real.norm_of_nonneg ht.1.le]
      exact ht.2
    have hLimR : Tendsto (fun t : ℝ ↦ R_mom (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (R_mom x)) :=
      (hContR x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hLimPt hEvIn)
    have hEv0 : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        R_mom (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ hL)] with t ht
      let y := x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
      let y' := y + WithLp.toLp 2 ![0, 0, (-k : ℤ) • L]
      have hyU : y ∈ liftedTube h := by
        refine hBall₀ ?_
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
          show ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)‖ = 1 from by simp,
          mul_one, Real.norm_of_nonneg ht.1.le]
        exact ht.2.trans_le (min_le_left _ _)
      have hy'U : y' ∈ liftedTube h := (mem_liftedTube_zsmul (-k) y).mpr hyU
      have hy'Z : y' 2 ∈ Ioo 0 L := by
        have hEq2 : y' 2 = t := by
          simp [y', y, hk, zsmul_eq_mul]
        rw [hEq2]
        exact ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
      have hZeroY' := hZeroInterior y' hy'U hy'Z
      rw [hR_per (-k) hyU] at hZeroY'
      exact hZeroY'
    exact sub_eq_zero.mp (tendsto_nhds_unique hLimR (tendsto_const_nhds.congr' (hEv0.mono fun _ h ↦ h.symm)))
  · let k : ℤ := -⌊x 2 / L⌋
    let x' := x + WithLp.toLp 2 ![0, 0, k • L]
    have hx'U : x' ∈ liftedTube h := (mem_liftedTube_zsmul k x).mpr hx
    have hx'Z : x' 2 ∈ Ioo 0 L := by
      have hFloor := Int.fract_nonneg (x 2 / L)
      have hFloorLt := Int.fract_lt_one (x 2 / L)
      have hx2 : x' 2 = L * Int.fract (x 2 / L) := by
        have hx'2 : x' 2 = x 2 + (k : ℝ) * L := by simp [x', zsmul_eq_mul]
        rw [hx'2]
        dsimp only [k, Int.fract]; push_cast; field_simp [hL.ne']; ring
      have hNe0 : Int.fract (x 2 / L) ≠ 0 := by
        intro h0
        apply hIntZ
        refine ⟨⌊x 2 / L⌋, ?_⟩
        dsimp only [Int.fract] at h0
        have : x 2 / L = ⌊x 2 / L⌋ := sub_eq_zero.mp h0
        field_simp [hL.ne'] at this
        linarith
      rw [hx2]
      exact ⟨mul_pos hL (lt_of_le_of_ne hFloor (Ne.symm hNe0)), mul_lt_of_lt_one_right hL hFloorLt⟩
    have hZeroX' := hZeroInterior x' hx'U hx'Z
    rw [hR_per k hx] at hZeroX'
    exact sub_eq_zero.mp hZeroX'

set_option maxHeartbeats 600000 in
/-- Upgrade weak momentum identity + pointwise interior momentum to pointwise Neumann traction on
`liftedSurface h`. -/
theorem traction_of_weak_and_momentum {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z) (η : ℝ)
    {u : Velocity L} (hu2 : ContDiffOn ℝ 2 (liftField L u) (liftedTube h))
    (hu1 : ContDiffOn ℝ 1 (liftField L u) (liftedClosedTube h))
    {p : Pressure L} (hp1 : ContDiffOn ℝ 1 (liftField L p) (liftedTube h))
    (hp0 : ContinuousOn (liftField L p) (liftedClosedTube h))
    {d : Pressure L} (hd1 : ContDiffOn ℝ 1 (liftField L d) (liftedTube h))
    {dGrad : Cartesian → Cartesian} (hdGradCont : ContinuousOn dGrad (liftedClosedTube h))
    (hdGradEq : ∀ x ∈ liftedTube h, gradientWithin (liftField L d) (liftedTube h) x = dGrad x)
    {f_tot : Velocity L} (hfCont : ContinuousOn (liftField L f_tot) (liftedClosedTube h))
    (hMom : ∀ x ∈ liftedTube h,
      (-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
        gradientWithin (liftField L p) (liftedTube h) x = liftField L f_tot x)
    (hIncomp : ∀ x ∈ liftedTube h,
      divergenceOf (fderivWithin ℝ (liftField L u) (liftedTube h) x) = liftField L d x)
    {b : PeriodicSpace L → Cartesian} (hbCont : ContinuousOn (wallPullback L h b) univ)
    (hWeak : ∀ ψ : PeriodicSpace L → Cartesian, ContDiff ℝ ∞ (liftField L ψ) →
      (∫ x in fundamentalTube h,
          frobeniusPairing (stress η (liftField L p x)
              (fderivWithin ℝ (liftField L u) (liftedTube h) x))
            (fderiv ℝ (liftField L ψ) x)) =
        (∫ x in fundamentalTube h, ⟪liftField L f_tot x - η • dGrad x, liftField L ψ x⟫_ℝ) +
          tubeWallPairing L h (liftField L b) (liftField L ψ)) :
    ∀ x ∈ liftedSurface h,
      stress η (liftField L p x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) = liftField L b x := by
  classical
  have hL : (0 : ℝ) < L := Fact.out
  have hh1 : ContDiff ℝ 1 (liftCircle L h) := hh.of_le (by norm_num)
  have hcL : Continuous (liftCircle L h) := hh1.continuous
  have hc : Continuous h := continuous_coinduced_dom.mpr hcL
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc hp (hh1.differentiable one_ne_zero)
  let DuCont := fderivWithin ℝ (liftField L u) (liftedClosedTube h)
  have hDuCont : ContinuousOn DuCont (liftedClosedTube h) :=
    hu1.continuousOn_fderivWithin hUniqueCl le_rfl
  let b_sig_wall : Cartesian → Cartesian := fun x ↦
    stress η (liftField L p x) (DuCont x) (outwardNormal h (periodicProjection L x).1 (x 2))
  let b_sig : PeriodicSpace L → Cartesian := fun q ↦
    b_sig_wall (WithLp.toLp 2 ![q.1 0, q.1 1, Quotient.out q.2])
  have hDu_per (n : ℤ) {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
      DuCont (x + WithLp.toLp 2 ![0, 0, n • L]) = DuCont x := by
    let shift : Cartesian := WithLp.toLp 2 ![0, 0, n • L]
    have hMaps : MapsTo (fun y : Cartesian ↦ y + shift) (liftedClosedTube h) (liftedClosedTube h) := by
      intro y hy
      change periodicProjection L (y + shift) ∈ closure (tube h)
      have hProj : periodicProjection L (y + shift) = periodicProjection L y := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, shift]
        · change (((y 2 + n • L : ℝ) : AddCircle L)) = (y 2 : AddCircle L)
          exact QuotientAddGroup.eq.mpr ⟨-n, by simp [zsmul_eq_mul]⟩
      rwa [hProj]
    have hShiftDer : HasFDerivWithinAt (fun y : Cartesian ↦ y + shift)
        (ContinuousLinearMap.id ℝ Cartesian) (liftedClosedTube h) x :=
      ((hasFDerivAt_id x).add_const shift).hasFDerivWithinAt
    have hUDer : HasFDerivWithinAt (liftField L u) (DuCont (x + shift))
        (liftedClosedTube h) (x + shift) :=
      (hu1.differentiableOn one_ne_zero (x + shift) (hMaps hx)).hasFDerivWithinAt
    have hComp := hUDer.comp x hShiftDer hMaps
    have hEqF : (liftField L u ∘ fun y : Cartesian ↦ y + shift) = liftField L u :=
      funext fun y ↦ liftField_periodic_zsmul u n y
    rw [hEqF, ContinuousLinearMap.comp_id] at hComp
    exact (hComp.fderivWithin (hUniqueCl x hx)).symm
  have hb_sig_eq {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
      liftField L b_sig x = b_sig_wall x := by
    let q := periodicProjection L x
    let x' : Cartesian := WithLp.toLp 2 ![q.1 0, q.1 1, Quotient.out q.2]
    have hOut : ((x' 2 : ℝ) : AddCircle L) = (x 2 : AddCircle L) := Quotient.out_eq q.2
    obtain ⟨n, hn⟩ := QuotientAddGroup.eq.mp hOut
    have hx'Eq : x' = x + WithLp.toLp 2 ![0, 0, (-n : ℤ) • L] := by
      have hNeg : -x' 2 + x 2 = (n : ℝ) * L := by simpa only [zsmul_eq_mul] using hn.symm
      have hx'2 : x' 2 = Quotient.out q.2 := rfl
      rw [hx'2] at hNeg
      ext i; fin_cases i
      · simp [x', q, periodicProjection]
      · simp [x', q, periodicProjection]
      · simp [x', zsmul_eq_mul]; linarith
    change b_sig_wall x' = b_sig_wall x
    dsimp only [b_sig_wall]
    rw [hx'Eq, liftField_periodic_zsmul p (-n) x, hDu_per (-n) hx]
    have hProj : (periodicProjection L (x + WithLp.toLp 2 ![0, 0, (-n : ℤ) • L])).1 =
        (periodicProjection L x).1 := by
      ext i; fin_cases i <;> simp [periodicProjection]
    have hNorm : outwardNormal h (periodicProjection L x).1
          ((x + WithLp.toLp 2 ![0, 0, (-n : ℤ) • L]) 2) =
        outwardNormal h (periodicProjection L x).1 (x 2) := by
      have hz2 : (x + WithLp.toLp 2 ![0, 0, (-n : ℤ) • L]) 2 = x 2 + (-n : ℤ) • L := by
        simp [zsmul_eq_mul]
      rw [hz2]
      exact (outwardNormal_periodic h (periodicProjection L x).1).zsmul (-n) (x 2)
    rw [hProj, hNorm]
  have hb_sig_cont : ContinuousOn (wallPullback L h b_sig) univ := by
    have hWallCl : ∀ w : ℝ × ℝ, tubeWallPoint L h (WithLp.toLp 2 ![w.1, w.2]) ∈ liftedClosedTube h := by
      intro w
      rw [mem_liftedClosedTube_iff_definingFunction_le hc hp]
      change (liftCircle L h w.2 * Real.cos w.1) ^ 2 +
          (liftCircle L h w.2 * Real.sin w.1) ^ 2 - liftCircle L h w.2 ^ 2 ≤ 0
      nlinarith [Real.cos_sq_add_sin_sq w.1]
    have hEqW : (wallPullback L h b_sig) = fun w : ℝ × ℝ ↦
        stress η (liftField L p (tubeWallPoint L h (WithLp.toLp 2 ![w.1, w.2])))
          (DuCont (tubeWallPoint L h (WithLp.toLp 2 ![w.1, w.2])))
          (wallNormal (liftCircle L h) w.1 w.2) := by
      funext w
      change liftField L b_sig (tubeWallPoint L h (WithLp.toLp 2 ![w.1, w.2])) = _
      rw [hb_sig_eq (hWallCl w)]
      dsimp only [b_sig_wall]
      have hNorm : outwardNormal h (periodicProjection L (tubeWallPoint L h (WithLp.toLp 2 ![w.1, w.2]))).1
            ((tubeWallPoint L h (WithLp.toLp 2 ![w.1, w.2])) 2) =
          wallNormal (liftCircle L h) w.1 w.2 := by
        rw [wallNormal_liftCircle h (hp (w.2 : AddCircle L)) w.1]
        rfl
      rw [hNorm]
    rw [hEqW]
    have hWallPtCont : Continuous (fun w : ℝ × ℝ ↦ tubeWallPoint L h (WithLp.toLp 2 ![w.1, w.2])) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact (hcL.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst)
      · exact (hcL.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst)
      · exact continuous_snd
    have hpWall : Continuous (fun w : ℝ × ℝ ↦
        liftField L p (tubeWallPoint L h (WithLp.toLp 2 ![w.1, w.2]))) :=
      continuousOn_univ.mp (hp0.comp hWallPtCont.continuousOn (fun w _ ↦ hWallCl w))
    have hDuWall : Continuous (fun w : ℝ × ℝ ↦ DuCont (tubeWallPoint L h (WithLp.toLp 2 ![w.1, w.2]))) :=
      continuousOn_univ.mp (hDuCont.comp hWallPtCont.continuousOn (fun w _ ↦ hWallCl w))
    have hStressWall : Continuous (fun w : ℝ × ℝ ↦
        stress η (liftField L p (tubeWallPoint L h (WithLp.toLp 2 ![w.1, w.2])))
          (DuCont (tubeWallPoint L h (WithLp.toLp 2 ![w.1, w.2])))) := by
      have h1 := hpWall.neg.smul (continuous_const (y := ContinuousLinearMap.id ℝ Cartesian))
      have h2 : Continuous (fun w : ℝ × ℝ ↦
          (2 * η) • strain (DuCont (tubeWallPoint L h (WithLp.toLp 2 ![w.1, w.2])))) := by
        let strainCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
          (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + realAdjointCLM)
        exact (strainCLM.continuous.comp hDuWall).const_smul (2 * η)
      exact h1.add h2
    have hWallNCont : Continuous (fun w : ℝ × ℝ ↦ wallNormal (liftCircle L h) w.1 w.2) := by
      have hDerivCont : Continuous (deriv (liftCircle L h)) :=
        (hh.continuous_deriv (by decide)).comp continuous_id
      have hNFCont : Continuous (normalFactor (liftCircle L h)) :=
        (continuous_const.add (hDerivCont.pow 2)).sqrt
      have hNFne : ∀ z : ℝ, normalFactor (liftCircle L h) z ≠ 0 :=
        fun z ↦ (normalFactor_pos (liftCircle L h) z).ne'
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact (Real.continuous_cos.comp continuous_fst).div
          (hNFCont.comp continuous_snd) (fun w ↦ hNFne w.2)
      · exact (Real.continuous_sin.comp continuous_fst).div
          (hNFCont.comp continuous_snd) (fun w ↦ hNFne w.2)
      · exact ((hDerivCont.comp continuous_snd).neg).div
          (hNFCont.comp continuous_snd) (fun w ↦ hNFne w.2)
    exact (hStressWall.clm_apply hWallNCont).continuousOn
  have hb_sig_trac : ∀ x ∈ liftedSurface h,
      stress η (liftField L p x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) = liftField L b_sig x := by
    intro x hx
    have hxCl : x ∈ liftedClosedTube h := by
      change periodicProjection L x ∈ closure (tube h)
      exact frontier_subset_closure hx
    exact (hb_sig_eq hxCl).symm
  have hDiffWall (ψ : PeriodicSpace L → Cartesian) (hψ : ContDiff ℝ ∞ (liftField L ψ)) :
      tubeWallPairing L h (liftField L (b_sig - b)) (liftField L ψ) = 0 := by
    have hIBP := stress_ibp_on_fundamentalTube hh hp η hu2 hu1 hp1 hp0 hd1 hdGradCont hdGradEq
      hfCont hMom hIncomp hb_sig_cont hb_sig_trac (hψ.of_le (by norm_num)).contDiffOn
    have hW_call := hWeak ψ hψ
    have hEqLHS :
        (∫ x in fundamentalTube h,
            frobeniusPairing (stress η (liftField L p x)
                (fderivWithin ℝ (liftField L u) (liftedTube h) x))
              (fderivWithin ℝ (liftField L ψ) (liftedTube h) x)) =
          ∫ x in fundamentalTube h,
            frobeniusPairing (stress η (liftField L p x)
                (fderivWithin ℝ (liftField L u) (liftedTube h) x))
              (fderiv ℝ (liftField L ψ) x) := by
      refine setIntegral_congr_fun (measurableSet_fundamentalTube hc) fun x hx ↦ ?_
      rw [fderivWithin_of_isOpen hOpenU hx.1, fderivWithin_of_isOpen hOpenU hx.1]
    rw [hEqLHS, hW_call] at hIBP
    have hPairSub : tubeWallPairing L h (liftField L b_sig) (liftField L ψ) -
        tubeWallPairing L h (liftField L b) (liftField L ψ) = 0 := by linarith
    have hLin : tubeWallPairing L h (liftField L (b_sig - b)) (liftField L ψ) =
        tubeWallPairing L h (liftField L b_sig) (liftField L ψ) -
          tubeWallPairing L h (liftField L b) (liftField L ψ) := by
      have hBCont_fun : ∀ (b' : PeriodicSpace L → Cartesian), ContinuousOn (wallPullback L h b') univ →
          Integrable (fun q : ℝ × ℝ ↦
            ⟪wallPullback L h b' (q.2, q.1),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))⟫_ℝ *
              (liftCircle L h q.1 * Real.sqrt (1 + deriv (liftCircle L h) q.1 ^ 2)))
            ((volume.restrict (Ico 0 L)).prod (volume.restrict (Ico 0 (2 * Real.pi)))) := by
        intro b' hb'
        have hWallPtCont : Continuous (tubeWallPoint L h) := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
          fin_cases i
          · exact (hcL.comp (PiLp.continuous_apply 2 _ 1)).mul
              (Real.continuous_cos.comp (PiLp.continuous_apply 2 _ 0))
          · exact (hcL.comp (PiLp.continuous_apply 2 _ 1)).mul
              (Real.continuous_sin.comp (PiLp.continuous_apply 2 _ 0))
          · exact PiLp.continuous_apply 2 _ 1
        have hContQ : Continuous (fun q : ℝ × ℝ ↦
            ⟪wallPullback L h b' (q.2, q.1),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))⟫_ℝ *
              (liftCircle L h q.1 * Real.sqrt (1 + deriv (liftCircle L h) q.1 ^ 2))) := by
          have hMapP : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1)) := continuous_snd.prodMk continuous_fst
          have hMap : Continuous (fun q : ℝ × ℝ ↦ WithLp.toLp 2 ![q.2, q.1]) :=
            (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
              fin_cases i <;> [exact continuous_snd; exact continuous_fst])
          have hDerivCont : Continuous (deriv (liftCircle L h)) :=
            (hh.continuous_deriv (by decide)).comp continuous_id
          have hb'C : Continuous (wallPullback L h b') := continuousOn_univ.mp hb'
          exact ((hb'C.comp hMapP).inner (hψ.continuous.comp (hWallPtCont.comp hMap))).mul
            ((hcL.comp continuous_fst).mul
              ((continuous_const.add ((hDerivCont.comp continuous_fst).pow 2)).sqrt))
        have hIntIcc : IntegrableOn (fun q : ℝ × ℝ ↦
            ⟪wallPullback L h b' (q.2, q.1),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))⟫_ℝ *
              (liftCircle L h q.1 * Real.sqrt (1 + deriv (liftCircle L h) q.1 ^ 2)))
            (Icc 0 L ×ˢ Icc 0 (2 * Real.pi)) volume :=
          hContQ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        have hIntIco : IntegrableOn (fun q : ℝ × ℝ ↦
            ⟪wallPullback L h b' (q.2, q.1),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))⟫_ℝ *
              (liftCircle L h q.1 * Real.sqrt (1 + deriv (liftCircle L h) q.1 ^ 2)))
            (Ico 0 L ×ˢ Ico 0 (2 * Real.pi)) volume :=
          hIntIcc.mono_set (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
        rw [Measure.volume_eq_prod] at hIntIco
        show Integrable _ ((volume.restrict (Ico 0 L)).prod (volume.restrict (Ico 0 (2 * Real.pi))))
        rw [Measure.prod_restrict]
        exact hIntIco
      have hI1 := hBCont_fun b_sig hb_sig_cont
      have hI2 := hBCont_fun b hbCont
      unfold tubeWallPairing
      have hEq1 : (∫ z in Ico 0 L, ∫ θ in Ico 0 (2 * Real.pi),
            ⟪liftField L b_sig (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
              (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2))) =
          ∫ q : ℝ × ℝ,
            ⟪wallPullback L h b_sig (q.2, q.1),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))⟫_ℝ *
              (liftCircle L h q.1 * Real.sqrt (1 + deriv (liftCircle L h) q.1 ^ 2))
            ∂((volume.restrict (Ico 0 L)).prod (volume.restrict (Ico 0 (2 * Real.pi)))) :=
        (integral_prod _ hI1).symm
      have hEq2 : (∫ z in Ico 0 L, ∫ θ in Ico 0 (2 * Real.pi),
            ⟪liftField L b (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
              (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2))) =
          ∫ q : ℝ × ℝ,
            ⟪wallPullback L h b (q.2, q.1),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))⟫_ℝ *
              (liftCircle L h q.1 * Real.sqrt (1 + deriv (liftCircle L h) q.1 ^ 2))
            ∂((volume.restrict (Ico 0 L)).prod (volume.restrict (Ico 0 (2 * Real.pi)))) :=
        (integral_prod _ hI2).symm
      have hEqSub : (∫ z in Ico 0 L, ∫ θ in Ico 0 (2 * Real.pi),
            ⟪liftField L (b_sig - b) (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
              (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2))) =
          ∫ q : ℝ × ℝ,
            (⟪wallPullback L h b_sig (q.2, q.1),
                liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))⟫_ℝ *
                (liftCircle L h q.1 * Real.sqrt (1 + deriv (liftCircle L h) q.1 ^ 2)) -
              ⟪wallPullback L h b (q.2, q.1),
                liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))⟫_ℝ *
                (liftCircle L h q.1 * Real.sqrt (1 + deriv (liftCircle L h) q.1 ^ 2)))
            ∂((volume.restrict (Ico 0 L)).prod (volume.restrict (Ico 0 (2 * Real.pi)))) := by
        have hIsub : Integrable (fun q : ℝ × ℝ ↦
            ⟪wallPullback L h b_sig (q.2, q.1),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))⟫_ℝ *
              (liftCircle L h q.1 * Real.sqrt (1 + deriv (liftCircle L h) q.1 ^ 2)) -
            ⟪wallPullback L h b (q.2, q.1),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![q.2, q.1]))⟫_ℝ *
              (liftCircle L h q.1 * Real.sqrt (1 + deriv (liftCircle L h) q.1 ^ 2)))
            ((volume.restrict (Ico 0 L)).prod (volume.restrict (Ico 0 (2 * Real.pi)))) :=
          hI1.sub hI2
        refine (setIntegral_congr_fun measurableSet_Ico fun z _ ↦
          setIntegral_congr_fun measurableSet_Ico fun θ _ ↦ ?_).trans
            (integral_prod _ hIsub).symm
        change ⟪liftField L b_sig (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) -
              liftField L b (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
            liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ * _ =
          ⟪liftField L b_sig (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ * _ -
            ⟪liftField L b (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
              liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ * _
        rw [inner_sub_left]
        ring
      rw [hEqSub, integral_sub hI1 hI2, hEq1, hEq2]
    rw [hLin, hPairSub]
  -- Now prove liftField L (b_sig - b) x = 0 for all x ∈ liftedSurface h
  let E := b_sig - b
  have hEWallCont : Continuous (wallPullback L h E) := by
    have hEq : wallPullback L h E = wallPullback L h b_sig - wallPullback L h b := rfl
    rw [hEq]
    exact (continuousOn_univ.mp hb_sig_cont).sub (continuousOn_univ.mp hbCont)
  have hEWall_per_z (θ z : ℝ) (k : ℤ) :
      wallPullback L h E (θ, z + (k : ℝ) * L) =
        wallPullback L h E (θ, z) := by
    change E (periodicProjection L (tubeWallPoint L h (WithLp.toLp 2 ![θ, z + (k : ℝ) * L]))) =
      E (periodicProjection L (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])))
    have hProj : periodicProjection L (tubeWallPoint L h (WithLp.toLp 2 ![θ, z + (k : ℝ) * L])) =
        periodicProjection L (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) := by
      apply Prod.ext
      · ext i; fin_cases i
        · change liftCircle L h (z + (k : ℝ) * L) * Real.cos θ = liftCircle L h z * Real.cos θ
          have hhP := (liftCircle_periodic h).zsmul k z
          simp only [zsmul_eq_mul] at hhP
          rw [hhP]
        · change liftCircle L h (z + (k : ℝ) * L) * Real.sin θ = liftCircle L h z * Real.sin θ
          have hhP := (liftCircle_periodic h).zsmul k z
          simp only [zsmul_eq_mul] at hhP
          rw [hhP]
      · change (((z + (k : ℝ) * L : ℝ) : AddCircle L)) = (z : AddCircle L)
        exact QuotientAddGroup.eq.mpr ⟨-k, by simp [zsmul_eq_mul]⟩
    rw [hProj]
  have hEWall_per_θ (θ z : ℝ) (k : ℤ) :
      wallPullback L h E (θ + (k : ℝ) * (2 * Real.pi), z) =
        wallPullback L h E (θ, z) := by
    change E (periodicProjection L (tubeWallPoint L h (WithLp.toLp 2 ![θ + (k : ℝ) * (2 * Real.pi), z]))) =
      E (periodicProjection L (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])))
    have hPt : tubeWallPoint L h (WithLp.toLp 2 ![θ + (k : ℝ) * (2 * Real.pi), z]) =
        tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) := by
      ext i; fin_cases i
      · simp [tubeWallPoint, Real.cos_add_int_mul_two_pi]
      · simp [tubeWallPoint, Real.sin_add_int_mul_two_pi]
      · rfl
    rw [hPt]
  have hEWallZero : ∀ w : ℝ × ℝ, wallPullback L h E w = 0 := by
    by_contra hEx
    push Not at hEx
    obtain ⟨w₀, hw₀⟩ := hEx
    -- Find an interior point (θ₁, z₁) ∈ Ioo 0 (2π) × Ioo 0 L where wallPullback L h E ≠ 0
    have hIntPt : ∃ θ₁ z₁ : ℝ, θ₁ ∈ Ioo 0 (2 * Real.pi) ∧ z₁ ∈ Ioo 0 L ∧
        wallPullback L h E (θ₁, z₁) ≠ 0 := by
      obtain ⟨δ, hδ, hδB⟩ := Metric.continuousAt_iff.mp hEWallCont.continuousAt
        (‖wallPullback L h E w₀‖ / 2) (half_pos (norm_pos_iff.mpr hw₀))
      let εθ := min (δ / 4) Real.pi
      let εz := min (δ / 4) (L / 2)
      have hεθ : 0 < εθ := lt_min (by linarith) Real.pi_pos
      have hεz : 0 < εz := lt_min (by linarith) (half_pos hL)
      let θ' := if Int.fract (w₀.1 / (2 * Real.pi)) = 0 then w₀.1 + εθ else w₀.1
      let z' := if Int.fract (w₀.2 / L) = 0 then w₀.2 + εz else w₀.2
      let w' : ℝ × ℝ := (θ', z')
      have hw'Dist : dist w' w₀ < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        have h0 : dist θ' w₀.1 ≤ δ / 4 := by
          dsimp only [θ']; split_ifs
          · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hεθ]; exact min_le_left _ _
          · rw [dist_self]; positivity
        have h1 : dist z' w₀.2 ≤ δ / 4 := by
          dsimp only [z']; split_ifs
          · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hεz]; exact min_le_left _ _
          · rw [dist_self]; positivity
        exact ⟨h0.trans_lt (by linarith), h1.trans_lt (by linarith)⟩
      have hw'Ne : wallPullback L h E w' ≠ 0 := by
        intro h0
        have hD := hδB hw'Dist
        rw [h0, dist_zero_left] at hD
        linarith [norm_pos_iff.mpr hw₀]
      let kθ : ℤ := -⌊θ' / (2 * Real.pi)⌋
      let kz : ℤ := -⌊z' / L⌋
      let θ₁ : ℝ := θ' + (kθ : ℝ) * (2 * Real.pi)
      let z₁ : ℝ := z' + (kz : ℝ) * L
      have hθ₁ : θ₁ ∈ Ioo 0 (2 * Real.pi) := by
        have hF0 := Int.fract_nonneg (θ' / (2 * Real.pi))
        have hFLt := Int.fract_lt_one (θ' / (2 * Real.pi))
        have hNe0 : Int.fract (θ' / (2 * Real.pi)) ≠ 0 := by
          dsimp only [θ']
          split_ifs with h0
          · intro hF
            have hSub : (w₀.1 + εθ) / (2 * Real.pi) - ⌊(w₀.1 + εθ) / (2 * Real.pi)⌋ =
                (w₀.1 / (2 * Real.pi) - ⌊w₀.1 / (2 * Real.pi)⌋) + εθ / (2 * Real.pi) +
                  (⌊w₀.1 / (2 * Real.pi)⌋ - ⌊(w₀.1 + εθ) / (2 * Real.pi)⌋ : ℤ) := by
              push_cast; field_simp [Real.two_pi_pos.ne']; ring
            have hFrac : Int.fract ((w₀.1 + εθ) / (2 * Real.pi)) = 0 := hF
            dsimp only [Int.fract] at h0 hFrac
            rw [hFrac, h0, zero_add] at hSub
            have hK : εθ / (2 * Real.pi) = ((⌊(w₀.1 + εθ) / (2 * Real.pi)⌋ - ⌊w₀.1 / (2 * Real.pi)⌋ : ℤ) : ℝ) := by
              push_cast at hSub ⊢; linarith
            have hKPos : 0 < εθ / (2 * Real.pi) := div_pos hεθ Real.two_pi_pos
            have hKLt : εθ / (2 * Real.pi) < 1 := (div_lt_one Real.two_pi_pos).mpr
              ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
            have hZ : (1 : ℤ) ≤ ⌊(w₀.1 + εθ) / (2 * Real.pi)⌋ - ⌊w₀.1 / (2 * Real.pi)⌋ := by
              by_contra hLe; push Not at hLe
              have : ((⌊(w₀.1 + εθ) / (2 * Real.pi)⌋ - ⌊w₀.1 / (2 * Real.pi)⌋ : ℤ) : ℝ) ≤ 0 := by
                exact_mod_cast Int.le_of_lt_add_one (by omega)
              linarith
            have : (1 : ℝ) ≤ εθ / (2 * Real.pi) := by rw [hK]; exact_mod_cast hZ
            linarith
          · exact h0
        have hEq : θ₁ = (2 * Real.pi) * Int.fract (θ' / (2 * Real.pi)) := by
          dsimp only [θ₁, kθ, Int.fract]; push_cast; field_simp [Real.two_pi_pos.ne']; ring
        rw [hEq]
        exact ⟨mul_pos Real.two_pi_pos (lt_of_le_of_ne hF0 (Ne.symm hNe0)),
          mul_lt_of_lt_one_right Real.two_pi_pos hFLt⟩
      have hz₁ : z₁ ∈ Ioo 0 L := by
        have hF0 := Int.fract_nonneg (z' / L)
        have hFLt := Int.fract_lt_one (z' / L)
        have hNe0 : Int.fract (z' / L) ≠ 0 := by
          dsimp only [z']
          split_ifs with h0
          · intro hF
            have hSub : (w₀.2 + εz) / L - ⌊(w₀.2 + εz) / L⌋ =
                (w₀.2 / L - ⌊w₀.2 / L⌋) + εz / L +
                  (⌊w₀.2 / L⌋ - ⌊(w₀.2 + εz) / L⌋ : ℤ) := by
              push_cast; field_simp [hL.ne']; ring
            dsimp only [Int.fract] at h0 hF
            rw [hF, h0, zero_add] at hSub
            have hK : εz / L = ((⌊(w₀.2 + εz) / L⌋ - ⌊w₀.2 / L⌋ : ℤ) : ℝ) := by
              push_cast at hSub ⊢; linarith
            have hKPos : 0 < εz / L := div_pos hεz hL
            have hKLt : εz / L < 1 := (div_lt_one hL).mpr ((min_le_right _ _).trans_lt (half_lt_self hL))
            have hZ : (1 : ℤ) ≤ ⌊(w₀.2 + εz) / L⌋ - ⌊w₀.2 / L⌋ := by
              by_contra hLe; push Not at hLe
              have : ((⌊(w₀.2 + εz) / L⌋ - ⌊w₀.2 / L⌋ : ℤ) : ℝ) ≤ 0 := by
                exact_mod_cast Int.le_of_lt_add_one (by omega)
              linarith
            have : (1 : ℝ) ≤ εz / L := by rw [hK]; exact_mod_cast hZ
            linarith
          · exact h0
        have hEq : z₁ = L * Int.fract (z' / L) := by
          dsimp only [z₁, kz, Int.fract]; push_cast; field_simp [hL.ne']; ring
        rw [hEq]
        exact ⟨mul_pos hL (lt_of_le_of_ne hF0 (Ne.symm hNe0)), mul_lt_of_lt_one_right hL hFLt⟩
      refine ⟨θ₁, z₁, hθ₁, hz₁, ?_⟩
      have hPer : wallPullback L h E (θ₁, z₁) = wallPullback L h E w' := by
        dsimp only [θ₁, z₁]
        rw [hEWall_per_z _ z' kz, hEWall_per_θ θ' z' kθ]
      rwa [hPer]
    obtain ⟨θ₁, z₁, hθ₁, hz₁, hvNe⟩ := hIntPt
    let w₁ : ℝ × ℝ := (θ₁, z₁)
    let p₁ : Cartesian := tubeWallPoint L h (WithLp.toLp 2 ![θ₁, z₁])
    let v₀ : Cartesian := wallPullback L h E w₁
    have hvPos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvNe)
    obtain ⟨δ, hδ, hδB⟩ := Metric.continuousAt_iff.mp
      ((hEWallCont.inner (𝕜 := ℝ) (continuous_const (y := v₀))).continuousAt)
        (‖v₀‖ ^ 2 / 2) (half_pos hvPos)
    let η₀ : ℝ := min (δ / 4) (min (min θ₁ (2 * Real.pi - θ₁) / 2) (min z₁ (L - z₁) / 2))
    have hη₀ : 0 < η₀ := lt_min (by positivity) (lt_min
      (half_pos (lt_min hθ₁.1 (sub_pos.mpr hθ₁.2)))
      (half_pos (lt_min hz₁.1 (sub_pos.mpr hz₁.2))))
    let K : Set (ℝ × ℝ) :=
      {q ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 L | ¬ (|q.1 - θ₁| < η₀ ∧ |q.2 - z₁| < η₀)}
    have hK_cpt : IsCompact K := by
      have hClosed : IsClosed {q : ℝ × ℝ | ¬ (|q.1 - θ₁| < η₀ ∧ |q.2 - z₁| < η₀)} :=
        (isOpen_Iio.preimage (continuous_abs.comp (continuous_fst.sub continuous_const)) |>.and
          (isOpen_Iio.preimage (continuous_abs.comp (continuous_snd.sub continuous_const)))).isClosed_compl
      exact (isCompact_Icc.prod isCompact_Icc).inter_right hClosed
    have hWallPtCont : Continuous (tubeWallPoint L h) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact (hcL.comp (PiLp.continuous_apply 2 _ 1)).mul
          (Real.continuous_cos.comp (PiLp.continuous_apply 2 _ 0))
      · exact (hcL.comp (PiLp.continuous_apply 2 _ 1)).mul
          (Real.continuous_sin.comp (PiLp.continuous_apply 2 _ 0))
      · exact PiLp.continuous_apply 2 _ 1
    have hDistCont : Continuous (fun q : ℝ × ℝ ↦ dist (tubeWallPoint L h (WithLp.toLp 2 ![q.1, q.2])) p₁) := by
      have hM : Continuous (fun q : ℝ × ℝ ↦ WithLp.toLp 2 ![q.1, q.2]) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_fst; exact continuous_snd])
      exact (hWallPtCont.comp hM).dist continuous_const
    have hKPos : ∀ q ∈ K, 0 < dist (tubeWallPoint L h (WithLp.toLp 2 ![q.1, q.2])) p₁ := by
      intro q hq
      rw [dist_pos]
      intro hEq
      have hzEq : q.2 = z₁ := congrArg (fun x : Cartesian ↦ x 2) hEq
      have hRad : 0 < liftCircle L h z₁ := hp (z₁ : AddCircle L)
      have hCos : Real.cos q.1 = Real.cos θ₁ := by
        have h0 := congrArg (fun x : Cartesian ↦ x 0) hEq
        change liftCircle L h q.2 * Real.cos q.1 = liftCircle L h z₁ * Real.cos θ₁ at h0
        rw [hzEq] at h0
        exact mul_left_cancel₀ hRad.ne' h0
      have hSin : Real.sin q.1 = Real.sin θ₁ := by
        have h1 := congrArg (fun x : Cartesian ↦ x 1) hEq
        change liftCircle L h q.2 * Real.sin q.1 = liftCircle L h z₁ * Real.sin θ₁ at h1
        rw [hzEq] at h1
        exact mul_left_cancel₀ hRad.ne' h1
      have hExp : Complex.exp (q.1 * Complex.I) = Complex.exp (θ₁ * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hCos, hSin]
      rw [Complex.exp_eq_exp_iff_exists_int] at hExp
      obtain ⟨m, hm⟩ := hExp
      have hmC : ((q.1 - θ₁ - (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast
        linear_combination hm
      have hDiff0 : q.1 - θ₁ - (m : ℝ) * (2 * Real.pi) = 0 := by
        have hIm := congrArg Complex.im hmC
        simpa using hIm
      have hm0 : m = 0 := by
        by_contra hmNe
        have hAbs1 : 2 * Real.pi ≤ |q.1 - θ₁| := by
          have hDiff : q.1 - θ₁ = (m : ℝ) * (2 * Real.pi) := sub_eq_zero.mp hDiff0
          rw [hDiff, abs_mul, abs_of_pos Real.two_pi_pos]
          have hM1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hmNe
          nlinarith [Real.two_pi_pos]
        have hAbs2 : |q.1 - θ₁| < 2 * Real.pi := by
          rw [abs_lt]
          constructor <;> linarith [hq.1.1.1, hq.1.1.2, hθ₁.1, hθ₁.2]
        linarith
      have hq1 : q.1 = θ₁ := by
        rw [hm0, Int.cast_zero, zero_mul, sub_zero] at hDiff0
        exact sub_eq_zero.mp hDiff0
      exact hq.2 ⟨by simp [hq1, hη₀], by simp [hzEq, hη₀]⟩
    obtain ⟨R_min, hR_min, hKR⟩ : ∃ R_min > 0, ∀ q ∈ K,
        R_min ≤ dist (tubeWallPoint L h (WithLp.toLp 2 ![q.1, q.2])) p₁ := by
      by_cases hKE : K.Nonempty
      · obtain ⟨q₀, hq₀, hMin⟩ := hK_cpt.exists_isMinOn hKE hDistCont.continuousOn
        exact ⟨dist (tubeWallPoint L h (WithLp.toLp 2 ![q₀.1, q₀.2])) p₁, hKPos q₀ hq₀,
          fun q hq ↦ hMin hq⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hKE
        exact ⟨1, zero_lt_one, fun q hq ↦ by simp [hKE] at hq⟩
    let R : ℝ := min (min z₁ (L - z₁) / 2) (min (L / 4) (R_min / 2))
    have hR : 0 < R := lt_min (half_pos (lt_min hz₁.1 (sub_pos.mpr hz₁.2)))
      (lt_min (by positivity) (half_pos hR_min))
    have hRL : R < L / 2 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hp₁Z : p₁ 2 = z₁ := rfl
    have hSlab : R < min (p₁ 2) (L - p₁ 2) := by
      rw [hp₁Z]
      exact (min_le_left _ _).trans_lt (half_lt_self (lt_min hz₁.1 (sub_pos.mpr hz₁.2)))
    let Φ : PeriodicSpace L → ℝ := periodizeBump p₁ hR
    let ψ : PeriodicSpace L → Cartesian := fun q ↦ Φ q • v₀
    have hΦCont : ContDiff ℝ ∞ (liftField L Φ) := contDiff_liftField_periodizeBump p₁ hR hRL
    have hψCont : ContDiff ℝ ∞ (liftField L ψ) := hΦCont.smul contDiff_const
    have hZeroP := hDiffWall ψ hψCont
    -- Show the wall pairing integrand is ≥ 0 everywhere on [0, L) × [0, 2π) and > 0 near (θ₁, z₁)
    let G : ℝ → ℝ → ℝ := fun z θ ↦
      ⟪liftField L E (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
        liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
        (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2))
    have hG_eq (z θ : ℝ) :
        G z θ = liftField L Φ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) *
          ⟪wallPullback L h E (θ, z), v₀⟫_ℝ *
          (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2)) := by
      change ⟪wallPullback L h E (θ, z),
          liftField L Φ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) • v₀⟫_ℝ * _ = _
      rw [inner_smul_right]
    have hG_nonneg : ∀ z ∈ Ico 0 L, ∀ θ ∈ Ico 0 (2 * Real.pi), 0 ≤ G z θ := by
      intro z hz θ hθ
      rw [hG_eq]
      have hFac : 0 ≤ liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2) :=
        mul_nonneg (hp (z : AddCircle L)).le (Real.sqrt_nonneg _)
      by_cases hInBox : |θ - θ₁| < η₀ ∧ |z - z₁| < η₀
      · have hWDist : dist (θ, z) w₁ < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          have hLe : η₀ ≤ δ / 4 := min_le_left _ _
          exact ⟨(hInBox.1).trans_le (by linarith), (hInBox.2).trans_le (by linarith)⟩
        have hInn : ‖v₀‖ ^ 2 / 2 < ⟪wallPullback L h E (θ, z), v₀⟫_ℝ := by
          have hD := hδB hWDist
          rw [Real.dist_eq, abs_lt] at hD
          have hvEq : ⟪wallPullback L h E w₁, v₀⟫_ℝ = ‖v₀‖ ^ 2 := real_inner_self_eq_norm_sq v₀
          have hD1 := hD.1
          rw [hvEq] at hD1
          linarith [hD1]
        have hInn0 : 0 ≤ ⟪wallPullback L h E (θ, z), v₀⟫_ℝ :=
          (half_pos hvPos).le.trans hInn.le
        exact mul_nonneg (mul_nonneg (liftField_periodizeBump_nonneg p₁ hR _) hInn0) hFac
      · have hInK : (θ, z) ∈ K := ⟨⟨Ico_subset_Icc_self hθ, Ico_subset_Icc_self hz⟩, hInBox⟩
        have hNotBall : tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) ∉ Metric.ball p₁ R := by
          intro hIn
          have h1 := Metric.mem_ball.mp hIn
          have h2 := hKR (θ, z) hInK
          have h3 : R ≤ R_min / 2 := (min_le_right _ _).trans (min_le_right _ _)
          linarith
        have hΦ0 := liftField_periodizeBump_eq_zero_of_fundamentalTube_diff p₁ hR hRL
          (by rw [hp₁Z]; exact hz₁) hSlab (by exact hz) hNotBall
        rw [hΦ0, zero_mul, zero_mul]
    let wallMap : ℝ × ℝ → Cartesian := fun q ↦ tubeWallPoint L h (WithLp.toLp 2 ![q.1, q.2])
    have hMapCont : Continuous wallMap := by
      have hM : Continuous (fun q : ℝ × ℝ ↦ WithLp.toLp 2 ![q.1, q.2]) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_fst; exact continuous_snd])
      exact hWallPtCont.comp hM
    obtain ⟨ε₁, hε₁, hε₁B⟩ := Metric.continuousAt_iff.mp (hMapCont.continuousAt (x := (θ₁, z₁)))
      (R / 4) (by positivity)
    let ε := min (ε₁ / 2) η₀
    have hε : 0 < ε := lt_min (half_pos hε₁) hη₀
    have hSubθ : Icc (θ₁ - ε) (θ₁ + ε) ⊆ Ico 0 (2 * Real.pi) := by
      intro θ hθ
      have hLe : ε ≤ min θ₁ (2 * Real.pi - θ₁) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact ⟨by linarith [hθ.1, min_le_left θ₁ (2 * Real.pi - θ₁)],
        by linarith [hθ.2, min_le_right θ₁ (2 * Real.pi - θ₁), hθ₁.1, hθ₁.2]⟩
    have hSubZ : Icc (z₁ - ε) (z₁ + ε) ⊆ Ico 0 L := by
      intro z hz
      have hLe : ε ≤ min z₁ (L - z₁) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      exact ⟨by linarith [hz.1, min_le_left z₁ (L - z₁)],
        by linarith [hz.2, min_le_right z₁ (L - z₁), hz₁.1, hz₁.2]⟩
    obtain ⟨m, _, hm_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, left_mem_Icc.mpr hL.le⟩ (hcL.continuousOn : ContinuousOn (liftCircle L h) (Icc 0 L))
    let c₀ : ℝ := (‖v₀‖ ^ 2 / 2) * liftCircle L h m
    have hc₀ : 0 < c₀ := mul_pos (half_pos hvPos) (hp (m : AddCircle L))
    have hp₁_eq : p₁ = wallMap (θ₁, z₁) := rfl
    have hG_box : ∀ z ∈ Icc (z₁ - ε) (z₁ + ε), ∀ θ ∈ Icc (θ₁ - ε) (θ₁ + ε), c₀ ≤ G z θ := by
      intro z hz θ hθ
      rw [hG_eq]
      have hDistP : dist (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) p₁ < R / 4 := by
        rw [show tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) = wallMap (θ, z) from rfl, hp₁_eq]
        apply hε₁B
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2, min_le_left (ε₁ / 2) η₀],
          by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2, min_le_left (ε₁ / 2) η₀]⟩
      have hSlabP : |tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) 2 - p₁ 2| < L / 2 := by
        have hC : |tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) 2 - p₁ 2| =
            ‖(tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) - p₁) 2‖ := (Real.norm_eq_abs _).symm
        rw [hC]
        exact (PiLp.norm_apply_le _ 2).trans_lt (hDistP.trans (by linarith))
      have hΦ1 : liftField L Φ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) = 1 := by
        rw [liftField_periodizeBump_eq_on_slab p₁ hR hSlabP]
        exact (⟨R / 2, R, half_pos hR, half_lt_self hR⟩ : ContDiffBump p₁).one_of_mem_closedBall
          (by rw [Metric.mem_closedBall]; exact hDistP.le.trans (by linarith))
      have hWDist : dist (θ, z) w₁ < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        have h0 : |θ - θ₁| ≤ η₀ := abs_le.mpr ⟨by linarith [hθ.1, min_le_right (ε₁ / 2) η₀],
          by linarith [hθ.2, min_le_right (ε₁ / 2) η₀]⟩
        have h1 : |z - z₁| ≤ η₀ := abs_le.mpr ⟨by linarith [hz.1, min_le_right (ε₁ / 2) η₀],
          by linarith [hz.2, min_le_right (ε₁ / 2) η₀]⟩
        have hLe : η₀ ≤ δ / 4 := min_le_left _ _
        exact ⟨h0.trans_lt (by linarith), h1.trans_lt (by linarith)⟩
      have hInn : ‖v₀‖ ^ 2 / 2 < ⟪wallPullback L h E (θ, z), v₀⟫_ℝ := by
        have hD := hδB hWDist
        rw [Real.dist_eq, abs_lt] at hD
        have hvEq : ⟪wallPullback L h E w₁, v₀⟫_ℝ = ‖v₀‖ ^ 2 := real_inner_self_eq_norm_sq v₀
        have hD1 := hD.1
        rw [hvEq] at hD1
        linarith [hD1]
      have hZ_Icc : z ∈ Icc 0 L := Ico_subset_Icc_self (hSubZ hz)
      have hSqrt : 1 ≤ Real.sqrt (1 + deriv (liftCircle L h) z ^ 2) :=
        Real.one_le_sqrt.mpr (by linarith [sq_nonneg (deriv (liftCircle L h) z)])
      have hH : liftCircle L h m ≤ liftCircle L h z := hm_min hZ_Icc
      have hProd : liftCircle L h m ≤ liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2) :=
        hH.trans (le_mul_of_one_le_right (hp (z : AddCircle L)).le hSqrt)
      have hInn0 : 0 ≤ ⟪wallPullback L h E (θ, z), v₀⟫_ℝ :=
        (half_pos hvPos).le.trans hInn.le
      rw [hΦ1, one_mul]
      exact mul_le_mul hInn.le hProd (hp (m : AddCircle L)).le hInn0
    have hG_cont : Continuous (fun q : ℝ × ℝ ↦ G q.1 q.2) := by
      have hDerivCont : Continuous (deriv (liftCircle L h)) :=
        (hh.continuous_deriv (by decide)).comp continuous_id
      have hMP : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1)) := continuous_snd.prodMk continuous_fst
      have hM : Continuous (fun q : ℝ × ℝ ↦ WithLp.toLp 2 ![q.2, q.1]) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_snd; exact continuous_fst])
      exact ((hEWallCont.comp hMP).inner (hψCont.continuous.comp (hWallPtCont.comp hM))).mul
        ((hcL.comp continuous_fst).mul
          ((continuous_const.add ((hDerivCont.comp continuous_fst).pow 2)).sqrt))
    have hIntG : ∀ z ∈ Ico 0 L, IntegrableOn (G z) (Ico 0 (2 * Real.pi)) volume := fun z _ ↦
      ((hG_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ico_subset_Icc_self
    have hIntZ : IntegrableOn (fun z ↦ ∫ θ in Ico 0 (2 * Real.pi), G z θ) (Ico 0 L) volume := by
      have hCZ : Continuous (fun z ↦ ∫ θ in Ico 0 (2 * Real.pi), G z θ) := by
        have hEqZ : (fun z ↦ ∫ θ in Ico 0 (2 * Real.pi), G z θ) =
            fun z ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), G z θ := by
          funext z
          rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
            restrict_Ico_eq_restrict_Ioc]
        rw [hEqZ]
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_cont 0 (2 * Real.pi)
      exact (hCZ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
    have hLow : (2 * ε) * ((2 * ε) * c₀) ≤ tubeWallPairing L h (liftField L E) (liftField L ψ) := by
      have hInnerPos (z : ℝ) (hz : z ∈ Icc (z₁ - ε) (z₁ + ε)) :
          (2 * ε) * c₀ ≤ ∫ θ in Ico 0 (2 * Real.pi), G z θ := by
        have h1 : (∫ _ in Icc (θ₁ - ε) (θ₁ + ε), c₀) ≤
            ∫ θ in Icc (θ₁ - ε) (θ₁ + ε), G z θ :=
          setIntegral_mono_on (integrableOn_const (hC := enorm_ne_top) (hs := measure_Icc_lt_top.ne))
            ((hIntG z (hSubZ hz)).mono_set (fun θ hθ ↦ hSubθ hθ))
            measurableSet_Icc fun θ hθ ↦ hG_box z hz θ hθ
        have h2 : (∫ θ in Icc (θ₁ - ε) (θ₁ + ε), G z θ) ≤
            ∫ θ in Ico 0 (2 * Real.pi), G z θ :=
          setIntegral_mono_set (hIntG z (hSubZ hz))
            (ae_restrict_of_forall_mem measurableSet_Ico fun θ hθ ↦ hG_nonneg z (hSubZ hz) θ hθ)
            (LE.le.eventuallyLE (fun θ hθ ↦ hSubθ hθ))
        have hVol : (∫ _ in Icc (θ₁ - ε) (θ₁ + ε), c₀) = (2 * ε) * c₀ := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
          have : θ₁ + ε - (θ₁ - ε) = 2 * ε := by ring
          rw [this, max_eq_left (by linarith)]
        linarith
      have hOuter1 : (∫ _ in Icc (z₁ - ε) (z₁ + ε), (2 * ε) * c₀) ≤
          ∫ z in Icc (z₁ - ε) (z₁ + ε), ∫ θ in Ico 0 (2 * Real.pi), G z θ :=
        setIntegral_mono_on (integrableOn_const (hC := enorm_ne_top) (hs := measure_Icc_lt_top.ne))
          (hIntZ.mono_set (fun z hz ↦ hSubZ hz)) measurableSet_Icc hInnerPos
      have hOuter2 : (∫ z in Icc (z₁ - ε) (z₁ + ε), ∫ θ in Ico 0 (2 * Real.pi), G z θ) ≤
          ∫ z in Ico 0 L, ∫ θ in Ico 0 (2 * Real.pi), G z θ :=
        setIntegral_mono_set hIntZ
          (ae_restrict_of_forall_mem measurableSet_Ico fun z hz ↦
            setIntegral_nonneg measurableSet_Ico fun θ hθ ↦ hG_nonneg z hz θ hθ)
          (LE.le.eventuallyLE (fun z hz ↦ hSubZ hz))
      have hVolZ : (∫ _ in Icc (z₁ - ε) (z₁ + ε), (2 * ε) * c₀) = (2 * ε) * ((2 * ε) * c₀) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
        have : z₁ + ε - (z₁ - ε) = 2 * ε := by ring
        rw [this, max_eq_left (by linarith)]
      change _ ≤ ∫ z in Ico 0 L, ∫ θ in Ico 0 (2 * Real.pi), G z θ
      linarith
    have hPosLhs : 0 < (2 * ε) * ((2 * ε) * c₀) := mul_pos (by linarith) (mul_pos (by linarith) hc₀)
    linarith [hZeroP]
  intro x hx
  have hxSurf : periodicProjection L x ∈ surface h := hx
  rw [surface_eq_radiusGraph hc hp] at hxSurf
  change ‖(periodicProjection L x).1‖ = h (periodicProjection L x).2 at hxSurf
  have hRad : 0 < liftCircle L h (x 2) := hp (x 2 : AddCircle L)
  have hSq : (x 0 / liftCircle L h (x 2)) ^ 2 + (x 1 / liftCircle L h (x 2)) ^ 2 = 1 := by
    have hNorm : ‖(periodicProjection L x).1‖ ^ 2 = liftCircle L h (x 2) ^ 2 := by
      rw [hxSurf]; rfl
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hNorm
    change x 0 ^ 2 + x 1 ^ 2 = liftCircle L h (x 2) ^ 2 at hNorm
    field_simp [hRad.ne']
    linarith [hNorm]
  obtain ⟨θ, hCos, hSin⟩ := exists_cos_sin_of_sq_add_sq hSq
  have hxWall : tubeWallPoint L h (WithLp.toLp 2 ![θ, x 2]) = x := by
    ext i; fin_cases i
    · change liftCircle L h (x 2) * Real.cos θ = x 0
      rw [hCos]; field_simp [hRad.ne']
    · change liftCircle L h (x 2) * Real.sin θ = x 1
      rw [hSin]; field_simp [hRad.ne']
    · rfl
  have hE0 := hEWallZero (θ, x 2)
  change liftField L (b_sig - b) (tubeWallPoint L h (WithLp.toLp 2 ![θ, x 2])) = 0 at hE0
  rw [hxWall] at hE0
  have hSub0 : liftField L b_sig x - liftField L b x = 0 := hE0
  have hxCl : x ∈ liftedClosedTube h := by
    change periodicProjection L x ∈ closure (tube h)
    exact frontier_subset_closure hx
  rw [hb_sig_eq hxCl] at hSub0
  exact sub_eq_zero.mp hSub0

end WeakToStrong

end

end DropFormation.Manuscript.S07.Lemma02ClassicalWeak
