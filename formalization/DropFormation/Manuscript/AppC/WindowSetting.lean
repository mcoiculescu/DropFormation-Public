import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import DropFormation.Manuscript.AppC.Lemma02DecayFromSlabs
import DropFormation.Manuscript.AppC.Lemma06Kinematics
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppC.Prop01GraphChange

/-!
# The graph velocity at fixed force (shared setting of Appendix C)

Reference manuscript, `reference/manuscript/proof-window.tex`, lines 3–26
(§C.1, "The graph velocity at fixed force"), with the stretching solution of
`stokes-estimates.tex`, lines 52–60 (`\eqref{red:window}`), and the
normalization of Lemma C.3 (`proof-window.tex`, lines 96–104).

Fix `R` and `T` and the strain `e = (T - R)/(3R²)`. For a graph `g` that is
straight (`g = R`) outside a bounded interval, the capillary velocity is the
Stokes pair `(u, p)` in the infinite tube `{|x'| < g(x₃)}` with capillary
traction `-κ n` on the wall (`η = γ = 1`), `D(u - U), p - P_U ∈ L²`, where
`U = e(-x'/2, x₃)` and `P_U = 1/R - e`, with section force `πT` and central
section mean `m_u(0) = 0`. The operator of `\eqref{win:operator}` is
`𝒱(g) = u_r - g'(u_z - m_u)` on `r = g(ζ)`; the frame velocity of
`\eqref{win:frame}` is `G_fr(g) = 𝒱(g) - eζg' + β_g g'`.

Conventions: Cartesian index `2` is axial. The solution is a weak `H¹_loc`
velocity `u` with weak gradient `A`, in the same primitives as Lemma C.2
(`WeakDerivative`, `rotateCartesian`, `stress`, `stressColumn`). The capillary
traction is imposed weakly: for every `C¹` test field of bounded axial support,
`∫_tube σ : ∇φ = -∫_wall κ n · φ dS`, with `dS = g √(1+g'²) dθ dz`.
-/

namespace DropFormation.Manuscript.AppC.WindowSetting

open MeasureTheory Set
open scoped InnerProductSpace
open AppA.Lemma03LocalMollify (WeakDerivative)
open Lemma02RampCancellation (rampSlab)
open Lemma02Stress (frobeniusPairing)
open Lemma02DecayFromSlabs (stressColumn)
open Prop01GraphBoundary (graphCurvature normalFactor wallNormal wallParam)
open Prop01GraphChange (graphTube)
open S02.Prop01Balance (sectionPoint)

noncomputable section

/-- The strain of the stretching solution, `e = (T - R)/(3R²)`
(`proof-window.tex`, line 6; `stokes-estimates.tex`, line 57). -/
def backgroundStrain (R T : ℝ) : ℝ := (T - R) / (3 * R ^ 2)

/-- Diagonal entries of `∇U`: `-e/2` transversally and `e` axially. -/
def stretchingRate (e : ℝ) (i : Fin 3) : ℝ := if i = 2 then e else -(e / 2)

/-- The constant gradient `∇U = diag(-e/2, -e/2, e)` of the stretching field. -/
def stretchingGradient (e : ℝ) : Cartesian →L[ℝ] Cartesian :=
  ∑ i : Fin 3, stretchingRate e i •
    (EuclideanSpace.proj i : Cartesian →L[ℝ] ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))

/-- The stretching velocity `U = e(-x'/2, x₃)`. -/
def stretchingVelocity (e : ℝ) (x : Cartesian) : Cartesian := stretchingGradient e x

/-- The stretching pressure `P_U = 1/R - e` (`stokes-estimates.tex`, line 58). -/
def stretchingPressure (R e : ℝ) : ℝ := 1 / R - e

/-- The axial section mean `m_u(z)` of `u_z` on the disc of radius `g z`. -/
def sectionMean (g : ℝ → ℝ) (u : Cartesian → Cartesian) (z : ℝ) : ℝ :=
  (∫ y in Metric.ball (0 : Transverse) (g z), u (sectionPoint y z) 2) / (Real.pi * g z ^ 2)

/-- The wall pairing `∫_wall κ n · φ dS` in the angle-axial parametrization,
`dS = g √(1+g'²) dθ dz`. -/
def capillaryWallPairing (g : ℝ → ℝ) (φ : Cartesian → Cartesian) : ℝ :=
  ∫ z, ∫ θ in (0 : ℝ)..(2 * Real.pi),
    graphCurvature g z * ⟪wallNormal g θ z, φ (wallParam g θ z)⟫_ℝ * (g z * normalFactor g z)

/-- The admissible test fields: `C¹` on space with bounded axial support. -/
def IsTubeTest (φ : Cartesian → Cartesian) : Prop :=
  ContDiff ℝ 1 φ ∧ ∃ N : ℝ, ∀ x : Cartesian, N ≤ |x 2| → φ x = 0

/-- The capillary solution for the graph `g` with asymptotic radius `R` and
background strain `e = (T - R)/(3R²)` (`proof-window.tex`, lines 5–11 and
96–100), without the force condition: a weak `H¹_loc` velocity `u` with weak
gradient `A` and pressure `p` in the infinite tube `{|x'| < g(x₃)}`. -/
structure IsCapillarySolution (R T : ℝ) (g : ℝ → ℝ) (u : Cartesian → Cartesian)
    (A : Cartesian → Cartesian →L[ℝ] Cartesian) (p : Cartesian → ℝ) : Prop where
  /-- The graph is straight, `g = R`, outside a bounded interval. -/
  straight : ∃ N : ℝ, ∀ z, N ≤ |z| → g z = R
  /-- `A` is the weak gradient of `u` in the open tube. -/
  weakGradient : WeakDerivative volume (graphTube g) u A
  /-- `u ∈ H¹_loc`: square integrable with its gradient on bounded tube segments. -/
  locallyH1 : ∀ a b : ℝ, MemLp u 2 (volume.restrict (rampSlab g (Icc a b))) ∧
    MemLp A 2 (volume.restrict (rampSlab g (Icc a b)))
  /-- `D(u - U) ∈ L²` on the tube. -/
  strainL2 : MemLp (fun x => strain (A x - stretchingGradient (backgroundStrain R T)))
    2 (volume.restrict (graphTube g))
  /-- `p - P_U ∈ L²` on the tube. -/
  pressureL2 : MemLp (fun x => p x - stretchingPressure R (backgroundStrain R T))
    2 (volume.restrict (graphTube g))
  /-- Incompressibility. -/
  divergenceFree : ∀ᵐ x ∂volume.restrict (graphTube g), divergenceOf (A x) = 0
  /-- Axisymmetry (equivariance under transverse rotations). -/
  axisymmetric : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (graphTube g),
    u (rotateCartesian φ x) = rotateCartesian φ (u x)
  /-- No swirl. -/
  swirlFree : ∀ᵐ x ∂volume.restrict (graphTube g), -x 1 * u x 0 + x 0 * u x 1 = 0
  /-- Homogeneous Stokes equations with capillary traction `-κ n`, weakly. -/
  weakTraction : ∀ φ : Cartesian → Cartesian, IsTubeTest φ →
    (∫ x in graphTube g, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x)) =
      -capillaryWallPairing g φ
  /-- The normalization `m_u(0) = 0` of the continuous section mean. -/
  centralMean : ∃ m : ℝ → ℝ, Continuous m ∧ m 0 = 0 ∧ ∀ᵐ z, sectionMean g u z = m z

/-- The capillary solution at fixed force `πT`: a capillary solution whose
section force `∫_D σ_zz + 2π g/√(1+g'²)` equals `πT`. -/
structure IsFixedForceSolution (R T : ℝ) (g : ℝ → ℝ) (u : Cartesian → Cartesian)
    (A : Cartesian → Cartesian →L[ℝ] Cartesian) (p : Cartesian → ℝ) : Prop
    extends IsCapillarySolution R T g u A p where
  /-- The section force equals `πT`. -/
  force : ∀ᵐ z, (∫ y in Metric.ball (0 : Transverse) (g z), stressColumn p A (sectionPoint y z) 2) +
    2 * Real.pi * (g z / normalFactor g z) = Real.pi * T

/-- A fixed-force solution whose velocity is continuous up to the wall, so
that its wall trace is the boundary value. -/
def IsRegularFixedForceSolution (R T : ℝ) (g : ℝ → ℝ) (u : Cartesian → Cartesian)
    (p : Cartesian → ℝ) : Prop :=
  ∃ A : Cartesian → Cartesian →L[ℝ] Cartesian,
    IsFixedForceSolution R T g u A p ∧ ContinuousOn u (closure (graphTube g))

open Classical in
/-- The capillary velocity of the graph `g` at fixed force `πT`, chosen among
the regular fixed-force solutions (`0` if there is none). -/
def fixedForceVelocity (R T : ℝ) (g : ℝ → ℝ) : Cartesian → Cartesian :=
  if h : ∃ u p, IsRegularFixedForceSolution R T g u p then h.choose else 0

/-- The operator `𝒱(g) = u_r - g'(u_z - m_u)` on `r = g(ζ)` of
`\eqref{win:operator}` (`proof-window.tex`, lines 10–13). The section mean is
the radial mean of `u_z` along the meridian, equal to the disc mean for
axisymmetric continuous fields (`Lemma06Kinematics.sectionAxialMean_eq_disc`). -/
def graphOperator (R T : ℝ) (g : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  Lemma06Kinematics.reducedGraphVelocity g (fixedForceVelocity R T g) ζ

/-- `𝒱₁(g) = 𝒱(g) + e g/2` (`proof-window.tex`, line 12). -/
def correctedGraphOperator (R T : ℝ) (g : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  graphOperator R T g ζ + backgroundStrain R T * g ζ / 2

/-- The frame velocity `G_fr(g) = 𝒱(g) - eζg' + β_g g'`,
`β_g(ζ) = ∫_0^ζ 2𝒱₁(g)/g` of `\eqref{win:frame}` (`proof-window.tex`, lines 17–20). -/
def frameGraphOperator (R T : ℝ) (g : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  Lemma06Kinematics.framedGraphVelocity g (fixedForceVelocity R T g) (backgroundStrain R T) ζ

theorem correctedGraphOperator_eq (R T : ℝ) (g : ℝ → ℝ) (ζ : ℝ) :
    correctedGraphOperator R T g ζ =
      Lemma06Kinematics.correctedGraphVelocity g (fixedForceVelocity R T g)
        (backgroundStrain R T) ζ := rfl

theorem frameGraphOperator_eq (R T : ℝ) (g : ℝ → ℝ) (ζ : ℝ) :
    frameGraphOperator R T g ζ =
      graphOperator R T g ζ - backgroundStrain R T * ζ * deriv g ζ +
        (∫ y in (0 : ℝ)..ζ, 2 * correctedGraphOperator R T g y / g y) * deriv g ζ := rfl

theorem stretchingGradient_apply (e : ℝ) (v : Cartesian) (i : Fin 3) :
    stretchingGradient e v i = stretchingRate e i * v i := by
  fin_cases i <;> simp [stretchingGradient, Fin.sum_univ_three, stretchingRate]

end

end DropFormation.Manuscript.AppC.WindowSetting
