import DropFormation.Definitions.ClosedPatchHolder
import DropFormation.Definitions.LittleHolder
import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.AppC.Prop01GraphBoundary

/-!
# Statement of Lemma 7.2

Lean encoding of `evo:augmented` (`reference/manuscript/proof-evolution.tex`,
lines 15–29): the augmented Stokes traction problem on a periodic positive
\(C^{m+3+\nu}\) tube with horizontal \(O(2)\)-equivariant fields has a bounded
inverse between the stated classical Hölder spaces.
-/

namespace DropFormation.Manuscript.S07.Lemma02Statement

open Set
open DropFormation.Manuscript.AppC.Prop01GraphBoundary (wallParam)

noncomputable section

/-- Horizontal \(O(2)\) equivariance for a periodic Cartesian vector field on `s`:
equivariance under every transverse rotation and under meridian reflection. -/
def VelocityO2EquivariantOn {L : ℝ} (s : Set (PeriodicSpace L)) (u : Velocity L) : Prop :=
  ∀ x ∈ s,
    (∀ θ : ℝ, u (rotateTransverse θ x.1, x.2) = rotateCartesian θ (u x)) ∧
    u (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) = WithLp.toLp 2 ![u x 0, -u x 1, u x 2]

/-- Horizontal \(O(2)\) invariance for a periodic scalar field on `s`. -/
def ScalarO2InvariantOn {L : ℝ} (s : Set (PeriodicSpace L)) (q : Pressure L) : Prop :=
  ∀ x ∈ s,
    (∀ θ : ℝ, q (rotateTransverse θ x.1, x.2) = q x) ∧
    q (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) = q x

/-- A periodic field belongs to \(C^{k+\nu}(\overline{\Omega_h})\) via closed
jets on the lifted tube extending continuously to `liftedClosedTube h` with
a finite `ν`-Hölder bound on the top derivative. -/
def HasClosedTubeHolder (L : ℝ) (h : AddCircle L → ℝ) (k : ℕ) (ν : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : PeriodicSpace L → F) : Prop :=
  ∃ J : ClosedPatchJets (liftedTube h) (liftField L g) k,
    EqOn J.value (liftField L g) (liftedClosedTube h) ∧
    ∃ (M : ℕ → ℝ) (H : ℝ), J.HolderBound ν M H

/-- The \(C^{k+\nu}(\overline{\Omega_h})\) norm of a periodic field on the closed tube. -/
def closedTubeHolderNorm (L : ℝ) (h : AddCircle L → ℝ) (k : ℕ) (ν : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : PeriodicSpace L → F) : ℝ :=
  sInf {r : ℝ | ∃ J : ClosedPatchJets (liftedTube h) (liftField L g) k,
    EqOn J.value (liftField L g) (liftedClosedTube h) ∧ r = J.holderNorm ν}

/-- Pulling a wall vector field back along the cylindrical wall parametrization. -/
def wallPullback (L : ℝ) (h : AddCircle L → ℝ)
    (b : PeriodicSpace L → Cartesian) (p : ℝ × ℝ) : Cartesian :=
  liftField L b (wallParam (liftCircle L h) p.1 p.2)

/-- A vector field prescribed on the wall belongs to \(C^{k+\nu}(\Sigma_h)\). -/
def HasWallHolder (L : ℝ) (h : AddCircle L → ℝ) (k : ℕ) (ν : ℝ)
    (b : PeriodicSpace L → Cartesian) : Prop :=
  ∃ J : ClosedPatchJets (Set.univ : Set (ℝ × ℝ)) (wallPullback L h b) k,
    ∃ (M : ℕ → ℝ) (H : ℝ), J.HolderBound ν M H

/-- The \(C^{k+\nu}(\Sigma_h)\) norm of a wall field in cylindrical wall coordinates. -/
def wallHolderNorm (L : ℝ) (h : AddCircle L → ℝ) (k : ℕ) (ν : ℝ)
    (b : PeriodicSpace L → Cartesian) : ℝ :=
  sInf {r : ℝ | ∃ J : ClosedPatchJets (Set.univ : Set (ℝ × ℝ)) (wallPullback L h b) k,
    r = J.holderNorm ν}

/-- Classical augmented Stokes traction problem (`evo:aug` in `proof-evolution.tex`,
lines 18–21) for horizontal \(O(2)\)-equivariant fields. -/
structure IsAugmentedStokesSolution {L : ℝ} (η : ℝ) (h : AddCircle L → ℝ)
    (f : Velocity L) (d : Pressure L) (b : PeriodicSpace L → Cartesian) (c : ℝ)
    (u : Velocity L) (p : Pressure L) (ℓ : ℝ) : Prop where
  velocityInterior : ContDiffOn ℝ 2 (liftField L u) (liftedTube h)
  velocityClosure : ContDiffOn ℝ 1 (liftField L u) (liftedClosedTube h)
  pressureInterior : ContDiffOn ℝ 1 (liftField L p) (liftedTube h)
  pressureClosure : ContinuousOn (liftField L p) (liftedClosedTube h)
  velocityEquivariant : VelocityO2EquivariantOn (closure (tube h)) u
  pressureInvariant : ScalarO2InvariantOn (closure (tube h)) p
  momentum : ∀ x ∈ liftedTube h,
    (-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
      gradientWithin (liftField L p) (liftedTube h) x =
      liftField L f x + ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  incompressible : ∀ x ∈ liftedTube h,
    divergenceOf (fderivWithin ℝ (liftField L u) (liftedTube h) x) = liftField L d x
  traction : ∀ x ∈ liftedSurface h,
    let n := outwardNormal h (periodicProjection L x).1 (x 2)
    stress η (liftField L p x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x) n =
      liftField L b x
  axialIntegral : (∫ x in fundamentalTube h, liftField L u x 2) = c

/-- Statement of Lemma 7.2 (`evo:augmented`, `reference/manuscript/proof-evolution.tex`,
lines 23–29).

Standing assumptions: `0 < L`, `0 < η`.
Hypotheses: `m : ℕ`, `0 < ν < 1`, `h ∈ C^{m+3+ν}(𝕋_L)` positive everywhere.
Conclusion: `\eqref{evo:aug}` admits a bounded linear inverse from equivariant data
`(f, d, b, c) ∈ C^{m+ν} × C^{m+1+ν} × C^{m+1+ν} × ℝ` to equivariant solutions
`(u, p, ℓ) ∈ C^{m+2+ν} × C^{m+1+ν} × ℝ`, unique in that class. -/
def statement : Prop :=
  ∀ (L : ℝ) [Fact (0 < L)] (η : ℝ), 0 < η →
    ∀ (m : ℕ) (ν : ℝ), 0 < ν → ν < 1 →
      ∀ (h : HolderProfile L (m + 3) ν), (∀ z, 0 < h z) →
        ∃ (C : ℝ)
          (U : Velocity L → Pressure L → (PeriodicSpace L → Cartesian) → ℝ → Velocity L)
          (P : Velocity L → Pressure L → (PeriodicSpace L → Cartesian) → ℝ → Pressure L)
          (Λ : Velocity L → Pressure L → (PeriodicSpace L → Cartesian) → ℝ → ℝ),
          0 ≤ C ∧
          (∀ (f : Velocity L) (d : Pressure L) (b : PeriodicSpace L → Cartesian) (c : ℝ),
            HasClosedTubeHolder L h m ν f → VelocityO2EquivariantOn (closure (tube h)) f →
            HasClosedTubeHolder L h (m + 1) ν d → ScalarO2InvariantOn (closure (tube h)) d →
            HasWallHolder L h (m + 1) ν b → VelocityO2EquivariantOn (surface h) b →
            let u := U f d b c
            let p := P f d b c
            let ℓ := Λ f d b c
            HasClosedTubeHolder L h (m + 2) ν u ∧
            HasClosedTubeHolder L h (m + 1) ν p ∧
            IsAugmentedStokesSolution η h f d b c u p ℓ ∧
            closedTubeHolderNorm L h (m + 2) ν u +
              closedTubeHolderNorm L h (m + 1) ν p + |ℓ| ≤
              C * (closedTubeHolderNorm L h m ν f +
                closedTubeHolderNorm L h (m + 1) ν d +
                wallHolderNorm L h (m + 1) ν b + |c|) ∧
            (∀ (u' : Velocity L) (p' : Pressure L) (ℓ' : ℝ),
              HasClosedTubeHolder L h (m + 2) ν u' →
              HasClosedTubeHolder L h (m + 1) ν p' →
              IsAugmentedStokesSolution η h f d b c u' p' ℓ' →
              SameStokesFields h u' u p' p ∧ ℓ' = ℓ)) ∧
          (∀ (f₁ f₂ : Velocity L) (d₁ d₂ : Pressure L)
              (b₁ b₂ : PeriodicSpace L → Cartesian) (c₁ c₂ : ℝ),
            HasClosedTubeHolder L h m ν f₁ → VelocityO2EquivariantOn (closure (tube h)) f₁ →
            HasClosedTubeHolder L h m ν f₂ → VelocityO2EquivariantOn (closure (tube h)) f₂ →
            HasClosedTubeHolder L h (m + 1) ν d₁ → ScalarO2InvariantOn (closure (tube h)) d₁ →
            HasClosedTubeHolder L h (m + 1) ν d₂ → ScalarO2InvariantOn (closure (tube h)) d₂ →
            HasWallHolder L h (m + 1) ν b₁ → VelocityO2EquivariantOn (surface h) b₁ →
            HasWallHolder L h (m + 1) ν b₂ → VelocityO2EquivariantOn (surface h) b₂ →
            SameStokesFields h
              (U (f₁ + f₂) (d₁ + d₂) (b₁ + b₂) (c₁ + c₂))
              (U f₁ d₁ b₁ c₁ + U f₂ d₂ b₂ c₂)
              (P (f₁ + f₂) (d₁ + d₂) (b₁ + b₂) (c₁ + c₂))
              (P f₁ d₁ b₁ c₁ + P f₂ d₂ b₂ c₂) ∧
            Λ (f₁ + f₂) (d₁ + d₂) (b₁ + b₂) (c₁ + c₂) =
              Λ f₁ d₁ b₁ c₁ + Λ f₂ d₂ b₂ c₂) ∧
          (∀ (r : ℝ) (f : Velocity L) (d : Pressure L)
              (b : PeriodicSpace L → Cartesian) (c : ℝ),
            HasClosedTubeHolder L h m ν f → VelocityO2EquivariantOn (closure (tube h)) f →
            HasClosedTubeHolder L h (m + 1) ν d → ScalarO2InvariantOn (closure (tube h)) d →
            HasWallHolder L h (m + 1) ν b → VelocityO2EquivariantOn (surface h) b →
            SameStokesFields h
              (U (r • f) (r • d) (r • b) (r * c))
              (r • U f d b c)
              (P (r • f) (r • d) (r • b) (r * c))
              (r • P f d b c) ∧
            Λ (r • f) (r • d) (r • b) (r * c) = r * Λ f d b c)

/-- Companion uniqueness in the classical Stokes class (proved in `proof-evolution.tex`,
lines 47–49, and stated in `stokes-pinch-off.tex`, lines 86–90): any classical
solution of `\eqref{eq:stokes}` agrees on `\overline{\Omega_h}` with the
augmented inverse at `f = 0, d = 0, b = -γ κ_h n, c = 0` (and `ℓ = 0`). -/
def classicalAgreementStatement : Prop :=
  ∀ (L : ℝ) [Fact (0 < L)] (η γ : ℝ), 0 < η → 0 < γ →
    ∀ (m : ℕ) (ν : ℝ), 0 < ν → ν < 1 →
      ∀ (h : HolderProfile L (m + 3) ν), (∀ z, 0 < h z) →
        ∀ (u u' : Velocity L) (p p' : Pressure L),
          HasClosedTubeHolder L h (m + 2) ν u →
          HasClosedTubeHolder L h (m + 1) ν p →
          ClassicalStokes η γ (fun z ↦ h z) u p →
          ClassicalStokes η γ (fun z ↦ h z) u' p' →
          SameStokesFields (fun z ↦ h z) u' u p' p

end

end DropFormation.Manuscript.S07.Lemma02Statement
