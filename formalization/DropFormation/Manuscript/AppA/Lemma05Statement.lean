import DropFormation.Definitions.ClosedPatchHolder
import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import DropFormation.Manuscript.AppC.Lemma02Stress

/-!
# Statement of Lemma A.5

Lemma `an:stokes` of `reference/manuscript/proof-analytic-inputs.tex`, line 101:
local and periodic Schauder estimates for the Stokes system with prescribed
divergence, added stress and wall traction.

Conventions.

* The integer `m ≥ -1` of the manuscript is encoded by `k = m + 1 : ℕ`, and
  `j = max 2 (k + 1)` is the chart order. The force space `Y_m` is `L^∞` for
  `k = 0` and `C^{k-1,β}` for `k ≥ 1`.
* A bound `‖f‖_{C^{k,β}(Ū)} ≤ B` is `HolderData U f k β B`: closed jets of
  `f` through order `k` on the open patch `U`, continuous on `closure U`, whose
  suprema and top Hölder quotient have total at most `B`.
* The weak solution is a velocity `u` with an `L²` weak gradient `G` and an `L²`
  pressure `p`; the total stress is `S = 2η D(u) - p I + Φ = stress η p G + Φ`.
  Tests are smooth fields; in the local case they have compact support inside
  the open ball `B_R` (support away from the artificial boundary), in the
  periodic case they are periodic.
* The wall integral uses the Euclidean area element of the wall parametrization:
  `√(1 + |∇a|²) dw` for a graph `x₃ = a(x')` in rotated coordinates and
  `h(z) √(1 + h'(z)²) dθ dz` for the periodic tube. The `C^{k,β}` norm of the
  traction on the physical wall is the norm of its composition with the same
  parametrization.
* The little Hölder clause (`m ≥ 0`) uses the vanishing modulus of the top jet.
-/

namespace DropFormation.Manuscript.AppA.Lemma05Statement

open MeasureTheory Metric Set
open AppA.Lemma03LocalMollify AppC.Lemma02Stress
open scoped BigOperators InnerProductSpace ContDiff

noncomputable section

abbrev Tensor := Cartesian →L[ℝ] Cartesian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The suprema of the closed jets through order `k` and the top Hölder quotient
have total at most `B`. -/
def HolderBudget {U : Set E} {f : E → F} {k : ℕ} (J : ClosedPatchJets U f k) (β B : ℝ) : Prop :=
  ∃ (M : ℕ → ℝ) (H : ℝ), J.HolderBound β M H ∧ (∑ i ∈ Finset.range (k + 1), M i) + H ≤ B

/-- `‖f‖_{C^{k,β}(closure U)} ≤ B`. -/
def HolderData (U : Set E) (f : E → F) (k : ℕ) (β B : ℝ) : Prop :=
  ∃ J : ClosedPatchJets U f k, HolderBudget J β B

/-- The top jet has a vanishing `β`-Hölder modulus on the closed patch. -/
def LittleTop {U : Set E} {f : E → F} {k : ℕ} (J : ClosedPatchJets U f k) (β : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ closure U, ∀ y ∈ closure U, dist x y < δ →
    ‖J.jet k x - J.jet k y‖ ≤ ε * dist x y ^ β

/-- `f` belongs to the little Hölder space `c^{k,β}(closure U)`. -/
def LittleData (U : Set E) (f : E → F) (k : ℕ) (β : ℝ) : Prop :=
  ∃ J : ClosedPatchJets U f k, LittleTop J β

/-- `‖f‖_{Y_m} ≤ B` with `k = m + 1`: `L^∞` for `k = 0`, `C^{k-1,β}` otherwise. -/
def ForceBound (Q : Set Cartesian) (β : ℝ) (f : Cartesian → Cartesian) (B : ℝ) : ℕ → Prop
  | 0 => 0 ≤ B ∧ AEStronglyMeasurable f (volume.restrict Q) ∧
      ∀ᵐ x ∂volume.restrict Q, ‖f x‖ ≤ B
  | n + 1 => HolderData Q f n β B

/-- `f` belongs to the little Hölder force space `c^{k-1,β}` (only used for `k ≥ 1`). -/
def ForceLittle (Q : Set Cartesian) (β : ℝ) (f : Cartesian → Cartesian) : ℕ → Prop
  | 0 => True
  | n + 1 => LittleData Q f n β

/-- The `L²(Q)` norm. -/
def l2Norm {G : Type*} [NormedAddCommGroup G] (Q : Set Cartesian) (f : Cartesian → G) : ℝ :=
  (eLpNorm f 2 (volume.restrict Q)).toReal

/-! ## Local charts -/

/-- The horizontal coordinates `x' = (x₁, x₂)`. -/
def horizontal (y : Cartesian) : Transverse := WithLp.toLp 2 ![y 0, y 1]

/-- A `C^{j,β}` boundary chart on `B_R(c)`: after the rotation `e` about `c`, the
domain is the region above the graph of `a`, with `‖a‖_{C^{j,β}} ≤ K`. -/
structure BoundaryChart (U : Set Cartesian) (c : Cartesian) (R : ℝ) (j : ℕ) (β K : ℝ) where
  e : Cartesian ≃ₗᵢ[ℝ] Cartesian
  a : Transverse → ℝ
  jets : ClosedPatchJets (ball (0 : Transverse) R) a j
  budget : HolderBudget jets β K
  domain : U ∩ ball c R = {x | x ∈ ball c R ∧ a (horizontal (e (x - c))) < e (x - c) 2}

namespace BoundaryChart

variable {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}

/-- The physical wall point over the horizontal parameter `w`. -/
def graphPoint (χ : BoundaryChart U c R j β K) (w : Transverse) : Cartesian :=
  c + χ.e.symm (WithLp.toLp 2 ![w 0, w 1, χ.a w])

/-- The Euclidean area density of the graph. -/
def areaDensity (χ : BoundaryChart U c R j β K) (w : Transverse) : ℝ :=
  Real.sqrt (1 + ‖fderiv ℝ χ.a w‖ ^ 2)

/-- Parameters of the physical wall inside `B_R(c)`. -/
def wallPatch (χ : BoundaryChart U c R j β K) : Set Transverse :=
  {w | w ∈ ball (0 : Transverse) R ∧ χ.graphPoint w ∈ ball c R}

/-- The wall integral `∫_{∂U ∩ B_R} b · ψ dσ`. -/
def wallPairing (χ : BoundaryChart U c R j β K) (b ψ : Cartesian → Cartesian) : ℝ :=
  ∫ w in χ.wallPatch, ⟪b (χ.graphPoint w), ψ (χ.graphPoint w)⟫_ℝ * χ.areaDensity w

end BoundaryChart

/-- An interior ball or a `C^{j,β}` boundary chart with graph bound `K`. -/
inductive LocalChart (U : Set Cartesian) (c : Cartesian) (R : ℝ) (j : ℕ) (β K : ℝ) : Type
  | interior (hball : ball c R ⊆ U)
  | boundary (χ : BoundaryChart U c R j β K)

namespace LocalChart

variable {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}

/-- The wall integral over the physical boundary inside `B_R(c)`. -/
def wallPairing : LocalChart U c R j β K → (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ
  | interior _, _, _ => 0
  | boundary χ, b, ψ => χ.wallPairing b ψ

/-- `‖b‖_{C^{k,β}} ≤ B` on the physical wall inside `closure B_R(c)`. -/
def TractionData : LocalChart U c R j β K → (Cartesian → Cartesian) → ℕ → ℝ → ℝ → Prop
  | interior _, _, _, _, B => 0 ≤ B
  | boundary χ, b, k, β', B => HolderData χ.wallPatch (b ∘ χ.graphPoint) k β' B

/-- Little Hölder chart. -/
def ChartLittle : LocalChart U c R j β K → Prop
  | interior _ => True
  | boundary χ => LittleTop χ.jets β

/-- Little Hölder traction on the physical wall. -/
def TractionLittle : LocalChart U c R j β K → (Cartesian → Cartesian) → ℕ → Prop
  | interior _, _, _ => True
  | boundary χ, b, k => LittleData χ.wallPatch (b ∘ χ.graphPoint) k β

end LocalChart

/-- `(u, p) ∈ H¹(Q) × L²(Q)` with weak gradient `G`, divergence `d`, and the weak
traction identity for smooth tests compactly supported in `T`. -/
structure LocalWeakSolution (η : ℝ) (Q T : Set Cartesian)
    (wall : (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ)
    (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
    (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
    (b : Cartesian → Cartesian) : Prop where
  velocity_memLp : MemLp u 2 (volume.restrict Q)
  gradient_memLp : MemLp G 2 (volume.restrict Q)
  pressure_memLp : MemLp p 2 (volume.restrict Q)
  weakGradient : WeakDerivative volume Q u G
  divergence : ∀ᵐ x ∂volume.restrict Q, divergenceOf (G x) = d x
  momentum : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ T →
    (∫ x in Q, frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ ψ x)) =
      (∫ x in Q, ⟪f x, ψ x⟫_ℝ) + wall b ψ

/-- The local part of Lemma A.5, `V = U ∩ B_r`, `Q = U ∩ B_R`. The constant depends
only on `m, β, η, r, R` and the graph bound `K`. -/
def localStatement : Prop :=
  ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 → ∀ (k : ℕ) (r R K : ℝ), 0 < r → r < R →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (U : Set Cartesian) (c : Cartesian) (χ : LocalChart U c R (max 2 (k + 1)) β K)
        (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
        (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
        (b : Cartesian → Cartesian) (Bf BΦ Bd Bb : ℝ),
        LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u G p f Φ d b →
        ForceBound (U ∩ ball c R) β f Bf k →
        HolderData (U ∩ ball c R) Φ k β BΦ →
        HolderData (U ∩ ball c R) d k β Bd →
        χ.TractionData b k β Bb →
        ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ) (Bu Bp : ℝ),
          ur =ᵐ[volume.restrict (U ∩ ball c r)] u ∧
          pr =ᵐ[volume.restrict (U ∩ ball c r)] p ∧
          HolderData (U ∩ ball c r) ur (k + 1) β Bu ∧
          HolderData (U ∩ ball c r) pr k β Bp ∧
          Bu + Bp ≤ C * (Bf + BΦ + Bd + Bb +
            l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p) ∧
          (1 ≤ k → χ.ChartLittle → ForceLittle (U ∩ ball c R) β f k →
            LittleData (U ∩ ball c R) Φ k β → LittleData (U ∩ ball c R) d k β →
            χ.TractionLittle b k →
            LittleData (U ∩ ball c r) ur (k + 1) β ∧ LittleData (U ∩ ball c r) pr k β)

/-! ## The fixed periodic tube -/

/-- The wall point at angle `w 0` and axial coordinate `w 1`. -/
def tubeWallPoint (L : ℝ) (h : AddCircle L → ℝ) (w : Transverse) : Cartesian :=
  WithLp.toLp 2 ![liftCircle L h (w 1) * Real.cos (w 0), liftCircle L h (w 1) * Real.sin (w 0), w 1]

/-- The wall integral over one period, with area element `h √(1 + h'²) dθ dz`. -/
def tubeWallPairing (L : ℝ) (h : AddCircle L → ℝ) (b ψ : Cartesian → Cartesian) : ℝ :=
  ∫ z in Ico 0 L, ∫ θ in Ico 0 (2 * Real.pi),
    ⟪b (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])), ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
      (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2))

/-- Periodic weak solution on the fixed tube: `H¹ × L²` over one period, the weak
gradient on the lifted tube, divergence `d`, and the weak traction identity for
smooth periodic tests. -/
structure TubeWeakSolution {L : ℝ} (η : ℝ) (h : AddCircle L → ℝ)
    (u : PeriodicSpace L → Cartesian) (G : PeriodicSpace L → Tensor) (p : PeriodicSpace L → ℝ)
    (f : PeriodicSpace L → Cartesian) (Φ : PeriodicSpace L → Tensor) (d : PeriodicSpace L → ℝ)
    (b : PeriodicSpace L → Cartesian) : Prop where
  velocity_memLp : MemLp (liftField L u) 2 (volume.restrict (fundamentalTube h))
  gradient_memLp : MemLp (liftField L G) 2 (volume.restrict (fundamentalTube h))
  pressure_memLp : MemLp (liftField L p) 2 (volume.restrict (fundamentalTube h))
  weakGradient : WeakDerivative volume (liftedTube h) (liftField L u) (liftField L G)
  divergence : ∀ᵐ x ∂volume.restrict (liftedTube h),
    divergenceOf (liftField L G x) = liftField L d x
  momentum : ∀ ψ : PeriodicSpace L → Cartesian, ContDiff ℝ ∞ (liftField L ψ) →
    (∫ x in fundamentalTube h,
        frobeniusPairing (stress η (liftField L p x) (liftField L G x) + liftField L Φ x)
          (fderiv ℝ (liftField L ψ) x)) =
      (∫ x in fundamentalTube h, ⟪liftField L f x, liftField L ψ x⟫_ℝ) +
        tubeWallPairing L h (liftField L b) (liftField L ψ)

/-- The periodic part of Lemma A.5, `V = Q = U` for a fixed positive periodic
`C^{j,β}` tube. -/
def tubeStatement : Prop :=
  ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 → ∀ (k : ℕ) (L : ℝ) [Fact (0 < L)] (h : AddCircle L → ℝ)
    (Jh : ClosedPatchJets (univ : Set ℝ) (liftCircle L h) (max 2 (k + 1))),
    (∀ z, 0 < h z) → (∃ K, HolderBudget Jh β K) →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : PeriodicSpace L → Cartesian) (G : PeriodicSpace L → Tensor)
        (p : PeriodicSpace L → ℝ) (f : PeriodicSpace L → Cartesian)
        (Φ : PeriodicSpace L → Tensor) (d : PeriodicSpace L → ℝ)
        (b : PeriodicSpace L → Cartesian) (Bf BΦ Bd Bb : ℝ),
        TubeWeakSolution η h u G p f Φ d b →
        ForceBound (liftedTube h) β (liftField L f) Bf k →
        HolderData (liftedTube h) (liftField L Φ) k β BΦ →
        HolderData (liftedTube h) (liftField L d) k β Bd →
        HolderData (univ : Set Transverse) (liftField L b ∘ tubeWallPoint L h) k β Bb →
        ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ) (Bu Bp : ℝ),
          ur =ᵐ[volume.restrict (liftedTube h)] liftField L u ∧
          pr =ᵐ[volume.restrict (liftedTube h)] liftField L p ∧
          HolderData (liftedTube h) ur (k + 1) β Bu ∧
          HolderData (liftedTube h) pr k β Bp ∧
          Bu + Bp ≤ C * (Bf + BΦ + Bd + Bb +
            l2Norm (fundamentalTube h) (liftField L u) +
            l2Norm (fundamentalTube h) (liftField L p)) ∧
          (1 ≤ k → LittleTop Jh β → ForceLittle (liftedTube h) β (liftField L f) k →
            LittleData (liftedTube h) (liftField L Φ) k β →
            LittleData (liftedTube h) (liftField L d) k β →
            LittleData (univ : Set Transverse) (liftField L b ∘ tubeWallPoint L h) k β →
            LittleData (liftedTube h) ur (k + 1) β ∧ LittleData (liftedTube h) pr k β)

/-- Lemma A.5: the periodic tube and the local interior or boundary chart estimates. -/
def statement : Prop := tubeStatement ∧ localStatement

end

end DropFormation.Manuscript.AppA.Lemma05Statement
