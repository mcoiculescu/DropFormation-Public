import DropFormation.Manuscript.AppC.Lemma02TubeDecay

/-!
# Statement of Lemma C.2 (`win:lin:decay`)

`reference/manuscript/proof-window.tex`, lines 50--58 (standing assumptions of
§C.2 at lines 50--51, statement at lines 53--58).

The cylinder radius is normalized to one. The profile `h` satisfies
`9/10 ≤ h ≤ 11/10`, `|h'| ≤ 1/40` and `|h h''| ≤ 1/40`, and the fields are
`O(2)`-equivariant; for a velocity field this is axisymmetry (equivariance under
the transverse rotations) together with the absence of swirl, which is how it is
encoded here. A homogeneous Stokes pair on the tube segment `[a,b]` is a weak
`H¹` velocity `w` with weak gradient `A` and an `L²` pressure `p`, divergence
free, whose stress `2 D w - p I` has zero weak traction on every test field
supported away from the two end planes (the lateral wall is free, which is the
zero-traction condition), and whose axial sectional force vanishes. The strain
energy on `[a + d, b - d]` is `E(d) = ∫ |D w|²` over that part of the tube.
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02Statement

open AppA.Lemma03LocalMollify Lemma02RampCancellation Lemma02Stress Lemma02DecayFromSlabs
open Lemma02TubeDecay
open S02.Prop01Balance (sectionPoint)

/-- The tube segment `{|x'| < h(z), z ∈ [a,b]}`. -/
abbrev tubeSegment (h : ℝ → ℝ) (a b : ℝ) : Set Cartesian := rampSlab h (Icc a b)

/-- The strain energy `E(d)` of `A` on `[a + d, b - d]`. -/
noncomputable def strainEnergy (h : ℝ → ℝ) (A : Cartesian → Cartesian →L[ℝ] Cartesian)
    (a b d : ℝ) : ℝ :=
  ∫ x in tubeSegment h (a + d) (b - d), strainDensity (A x)

/-- Lemma C.2: there is an absolute `0 < θ < 1` such that every homogeneous
`O(2)`-equivariant Stokes pair with zero traction and zero axial force on `[a,b]`
satisfies `E(d) ≤ θ^⌊(d-1)/3⌋ E(0)` for `1 ≤ d ≤ (b-a)/2`. -/
def statement : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    ∀ (h : ℝ → ℝ) (a b : ℝ), ContDiff ℝ 2 h →
      (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z, |deriv h z| ≤ 1 / 40) →
      (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) →
      ∀ (w : Cartesian → Cartesian) (p : Cartesian → ℝ)
        (A : Cartesian → Cartesian →L[ℝ] Cartesian),
      -- weak `H¹` velocity with weak gradient `A`, and `L²` pressure
      WeakDerivative volume (tubeSegment h a b) w A →
      MemLp w 2 (volume.restrict (tubeSegment h a b)) →
      MemLp A 2 (volume.restrict (tubeSegment h a b)) →
      MemLp p 2 (volume.restrict (tubeSegment h a b)) →
      -- `O(2)`-equivariance: axisymmetric and swirl free
      (∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (tubeSegment h a b),
        w (rotateCartesian φ x) = rotateCartesian φ (w x)) →
      (∀ᵐ x ∂volume.restrict (tubeSegment h a b), -x 1 * w x 0 + x 0 * w x 1 = 0) →
      -- homogeneous Stokes pair: divergence free, zero traction
      (∀ᵐ x ∂volume.restrict (tubeSegment h a b), divergenceOf (A x) = 0) →
      EndSupportedWeakTraction (tubeSegment h a b) a b p A →
      -- zero axial force on the sections
      (∀ᵐ z ∂volume.restrict (Icc a b),
        (∫ y in Metric.ball (0 : Transverse) (h z), stressColumn p A (sectionPoint y z) 2) = 0) →
      ∀ d : ℝ, 1 ≤ d → d ≤ (b - a) / 2 →
        strainEnergy h A a b d ≤ θ ^ ⌊(d - 1) / 3⌋ * strainEnergy h A a b 0

end DropFormation.Manuscript.AppC.Lemma02Statement
