import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppA.Lemma02SlabSymmetry
import DropFormation.Manuscript.AppB.Lemma01WeakSymmetry

/-!
# Statement of Lemma B.1

Lemma `el:c51` of `reference/manuscript/proof-elliptic.tex`, line 193: the local
closure estimate on the unit slab `S_1 = {|x'| < h(z), |z| < 1}` in the units
`η = γ = 1`.

Conventions.

* `s = s` (integer `s ≥ 1`); the force space `Y` is `L^∞` for `s = 1` and
  `C^{s-2,β}` otherwise, i.e. `ForceBound S_1 β F B (s - 1)` of Lemma A.5.
* `D W` in the manuscript is the strain; `G` is the `L²` weak gradient of `W`,
  so `‖DW‖_{L²(S_1)}` is `l2Norm S_1 (strain ∘ G)`.
* The swirl-free axisymmetric weak solution: `W` satisfies the almost-everywhere
  rotation equivariance and zero azimuthal component (`SlabSymmetric h 1 W`), and
  the pressure is almost everywhere rotation invariant.
* The weak identity with the flux included in the stress is tested by the
  symmetric (rotation-equivariant, swirl-free) `C¹` fields that vanish with their
  derivative outside a compact axial interval inside `(-1, 1)` (support away from
  the artificial ends). The data `F, Φ, q, g` are not assumed symmetric; the
  proof averages them over `O(2)`. The lateral integral uses the
  wall area `2π h √(1 + h'²) dz` times the normalized angle measure.
* "Traction norms use the lateral polar components": the `C^{s-1,β}` norm of `g`
  is that of `(θ, z) ↦ (g · e_r, g · e_θ, g · e_z)` at the wall point, on
  `ℝ × (-1, 1)`.
* `‖∇W‖_{C^{s-1,β}(S_{1/2})}` is the sum of the suprema of the jets of orders
  `1, …, s` of a representative of `W` and the top Hölder quotient.
-/

namespace DropFormation.Manuscript.AppB.Lemma01Statement

open MeasureTheory Set
open AppA.Lemma03LocalMollify AppA.Lemma02SlabSymmetry AppC.Lemma02Stress
open AppA.Lemma05Statement
open Lemma01OrthogonalAction Lemma01PolarAverage Lemma01WeakSymmetry ScreenedPressureSlab
open scoped BigOperators InnerProductSpace

noncomputable section

/-- `‖∇f‖_{C^{s-1,β}(closure U)} ≤ B`: jets of `f` through order `s`, with the
suprema of the jets of orders `1, …, s` and the top Hölder quotient at most `B`. -/
def GradientHolderData {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (s : ℕ) (β B : ℝ) : Prop :=
  ∃ J : ClosedPatchJets U f s, ∃ (M : ℕ → ℝ) (H : ℝ),
    J.HolderBound β M H ∧ (∑ i ∈ Finset.Ico 1 (s + 1), M i) + H ≤ B

/-- Tests vanishing with their derivative outside a compact axial interval in `(-1, 1)`. -/
def EndSupportedTest (v : Cartesian → Cartesian) : Prop :=
  ∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo (-1 : ℝ) 1 ∧
    ∀ x : Cartesian, x 2 ∉ J → v x = 0 ∧ fderiv ℝ v x = 0

/-- Lateral parameters `(θ, z)`, `|z| < 1`. -/
def lateralParameters : Set Transverse := {w | |w 1| < 1}

/-- The polar components `(g · e_r, g · e_θ, g · e_z)` of the traction at the wall
point with angle `w 0` and height `w 1`. -/
def polarTraction (h : ℝ → ℝ) (g : Cartesian → Cartesian) (w : Transverse) : Cartesian :=
  polarPullback h g ((w 0 : ℝ) : Real.Angle) (w 1)

/-- The swirl-free axisymmetric weak traction solution on `S_1` with weak gradient
`G`, body force `F`, flux `Φ`, divergence `q` and total lateral traction `g`. -/
structure SlabWeakSolution (h : ℝ → ℝ) (W : Cartesian → Cartesian) (G : Cartesian → Tensor)
    (p : Cartesian → ℝ) (F : Cartesian → Cartesian) (Φ : Cartesian → Tensor)
    (q : Cartesian → ℝ) (g : Cartesian → Cartesian) : Prop where
  velocity_memLp : MemLp W 2 (volume.restrict (unitSlab h 1))
  gradient_memLp : MemLp G 2 (volume.restrict (unitSlab h 1))
  pressure_memLp : MemLp p 2 (volume.restrict (unitSlab h 1))
  weakGradient : WeakDerivative volume (unitSlab h 1) W G
  symmetric : SlabSymmetric h 1 W
  pressure_axisymmetric : ∀ θ : Real.Angle,
    (fun x => p (rotation θ x)) =ᵐ[volume.restrict (unitSlab h 1)] p
  divergence : ∀ᵐ x ∂volume.restrict (unitSlab h 1), divergenceOf (G x) = q x
  momentum : ∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → EndSupportedTest v →
    CartesianAxisymmetricOn (unitSlab h 1) v →
    (∀ x ∈ unitSlab h 1, -x 1 * v x 0 + x 0 * v x 1 = 0) →
    (∫ x in unitSlab h 1, frobeniusPairing (stress 1 (p x) (G x) + Φ x) (fderiv ℝ v x)) =
      (∫ x in unitSlab h 1, ⟪F x, v x⟫_ℝ) + lateralPairing h 1 v (fun θ z => g (wallPoint h θ z))

/-- Lemma B.1. -/
def statement : Prop :=
  ∀ (s : ℕ) (β K : ℝ), 1 ≤ s → 0 < β → β < 1 →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h : ℝ → ℝ) (Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) h (max 2 s)),
        (∀ z ∈ Ioo (-1 : ℝ) 1, 9 / 10 ≤ h z ∧ h z ≤ 11 / 10) → HolderBudget Jh β K →
        ∀ (W : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
          (F : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (q : Cartesian → ℝ)
          (g : Cartesian → Cartesian) (BF BΦ Bq Bg : ℝ),
          SlabWeakSolution h W G p F Φ q g →
          ForceBound (unitSlab h 1) β F BF (s - 1) →
          HolderData (unitSlab h 1) Φ (s - 1) β BΦ →
          HolderData (unitSlab h 1) q (s - 1) β Bq →
          HolderData lateralParameters (polarTraction h g) (s - 1) β Bg →
          ∃ (Wr : Cartesian → Cartesian) (pr : Cartesian → ℝ) (BW Bp : ℝ),
            Wr =ᵐ[volume.restrict (unitSlab h (1 / 2))] W ∧
            pr =ᵐ[volume.restrict (unitSlab h (1 / 2))] p ∧
            GradientHolderData (unitSlab h (1 / 2)) Wr s β BW ∧
            HolderData (unitSlab h (1 / 2)) pr (s - 1) β Bp ∧
            BW + Bp ≤ C * (l2Norm (unitSlab h 1) (fun x => strain (G x)) + BF + BΦ + Bq + Bg)

end

end DropFormation.Manuscript.AppB.Lemma01Statement
