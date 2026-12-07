import DropFormation.Manuscript.AppF.Prop01InitialDataModulus
import DropFormation.Manuscript.AppF.Prop01InitialForcingBudgets
import DropFormation.Manuscript.AppF.Prop01InitialGeometryOpen
import DropFormation.Manuscript.AppF.Prop01InitialOuterHeight
import DropFormation.Manuscript.AppF.Prop01InitialSignedDefect

/-!
# Initial data bounds for Proposition F.1

The initial conditions use the actual Sobolev profile and its volume
coordinate. The unforced tension is a ratio of physical label moments.
The scalar inequalities only use the initial chart and its three budgets.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01

open Set MeasureTheory Similarity Prop01Model Prop01InitialTensionOpen
open DropFormation.Manuscript.S03.Prop01 (deltaZero two_lt_deltaZero selectedTension)

/-- The exact initial unforced tension in volume labels over one period. -/
def initialTension {L s c κ A a l r b B : ℝ} [Fact (0 < L)]
    (f : PositiveInitialNeckClass L s c κ A a l r b B) : ℝ :=
  let I := Icc (f.labelIso A) (f.labelIso A + f.volumePeriod)
  (∫ x in I, (f.labelHeight x ^ (3 : ℕ))⁻¹) /
    (f.val.minHeight * ∫ x in I, (f.labelHeight x ^ (4 : ℕ))⁻¹)

theorem initialTension_eq_eulerian {L s c κ A a l r b B : ℝ} [Fact (0 < L)]
    (f : PositiveInitialNeckClass L s c κ A a l r b B) (hPeriod : B = A + L) :
    initialTension f = eulerianTension f.val.val.continuousProfile := by
  let I := Icc (f.labelIso A) (f.labelIso A + f.volumePeriod)
  have hMoment (k : ℕ) : (∫ x in I, (f.labelHeight x ^ (k + 2))⁻¹) =
      axialInverseMoment f.val.val.continuousProfile k :=
    initialLabelMoment_eq_axial_on_period Fact.out _ f.property k (f.labelIso A)
  unfold initialTension eulerianTension
  dsimp only
  rw [f.minHeight_eq_minimumRadius hPeriod]
  have h₃ := hMoment 1
  have h₄ := hMoment 2
  norm_num only at h₃ h₄
  rw [h₃, h₄]

/-- The common strict initial class in Proposition F.1, including its
exact signed inverse and the small-data inequalities. -/
structure InitialBounds {L₁ L s c κ A a l r b B μ : ℝ} [Fact (0 < L)]
    (P : S04.Prop02.Parameters μ) (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (e : ℝ ≃o ℝ) (ε Bd CF cLambda CLambda bEnd BEnd η stage dStar : ℝ) : Prop where
  jets : f.val.val ∈ strictInitialJetProfiles L s Bd ε (3 - deltaZero) (9 / 2)
  pair_modulus : ∀ x y : ℝ,
    |initialLabelFourthJet f.axialHeight f.labelIso.symm y -
        initialLabelFourthJet f.axialHeight f.labelIso.symm x| ≤
      selectedInitialPairConstant Bd * ε ^ (9 / 2 : ℝ) *
        ((f.labelHeight x + f.labelHeight y) / 2) ^ (4 * (3 - deltaZero) - deltaZero / 2) *
        (dist (x : AddCircle f.volumePeriod) (y : AddCircle f.volumePeriod)) ^ (1 / 2 : ℝ)
  signed_geometry : InitialSignedGeometry two_lt_deltaZero (f.normalizedHeight deltaZero two_lt_deltaZero) e
    (f.rescaledLeft deltaZero two_lt_deltaZero) (f.rescaledRight deltaZero two_lt_deltaZero)
    (heightCoordinate deltaZero (c / f.val.minHeight))
  inverse_smooth : ContDiff ℝ 4 e.symm
  label_neck : f.LabelNeckMargin
  lower_endpoint : max (Real.exp (3 * deltaZero / 20 + 1)) 8 < heightCoordinate deltaZero (c / f.val.minHeight)
  endpoint_scale : bEnd * f.val.minHeight ^ (-deltaZero) ≤ heightCoordinate deltaZero (c / f.val.minHeight) ∧
    heightCoordinate deltaZero (c / f.val.minHeight) ≤ BEnd * f.val.minHeight ^ (-deltaZero)
  inverse_scale : cLambda * ε < f.val.minHeight ^ deltaZero / f.val.curvatureScale deltaZero two_lt_deltaZero ∧
    f.val.minHeight ^ deltaZero / f.val.curvatureScale deltaZero two_lt_deltaZero < CLambda * ε
  core_jets : ∀ j : ℕ, 3 ≤ j → j ≤ 4 →
    initialCoreJetSup (f.normalizedHeight deltaZero two_lt_deltaZero) j <
      initialCoreJetSup (profile deltaZero two_lt_deltaZero) j + 1 / 2
  tension : |initialTension f - selectedTension| < η / 4
  stage_height : f.val.minHeight < stage
  outer_height : ∀ z : ℝ, f.axialHeight z < c + Bd * L₁ / 2 + 1
  period_bound : f.volumePeriod * ε ^ (2 : ℕ) ≤ L₁ * (c + Bd * L₁ / 2 + 1) ^ (2 : ℕ) * ε
  scalar_bounds : InitialScalarBounds P c CF ε f.volumePeriod f.val.minHeight
    (f.val.curvatureScale deltaZero two_lt_deltaZero) (heightCoordinate deltaZero (c / f.val.minHeight))
    (initialSignedDefect e.symm (heightCoordinate deltaZero (c / f.val.minHeight))
      (μ / responseRate deltaZero)) dStar

end DropFormation.Manuscript.AppF.Prop01
