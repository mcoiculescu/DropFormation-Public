import DropFormation.Definitions.SimilarityProfile
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Regularity of the implicit profile

The signed square root of the profile minus one inverts a real analytic
function with strictly positive derivative, including at the neck minimum.
-/

namespace DropFormation
namespace Similarity

open Filter
open scoped Topology

/-- The signed version of the coordinate after removing the square root of `x - 1`. -/
noncomputable def rootCoordinate (δ r : ℝ) : ℝ :=
  r * (2 * δ + r ^ 2) ^ ((2 * δ - 1) / 2)

/-- The signed square root of the height above the neck minimum. -/
noncomputable def profileRoot (δ : ℝ) (hδ : 2 < δ) (y : ℝ) : ℝ :=
  if y < 0 then -Real.sqrt (profile δ hδ y - 1) else Real.sqrt (profile δ hδ y - 1)

theorem profile_eq_one_add_profileRoot_sq (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    profile δ hδ y = 1 + profileRoot δ hδ y ^ 2 := by
  have h := Real.sq_sqrt (sub_nonneg.mpr (one_le_profile δ hδ y))
  unfold profileRoot
  split <;> nlinarith [neg_sq (Real.sqrt (profile δ hδ y - 1))]

theorem profileRoot_zero (δ : ℝ) (hδ : 2 < δ) : profileRoot δ hδ 0 = 0 := by
  simp [profileRoot, profile_zero]

theorem rootCoordinate_profileRoot (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    rootCoordinate δ (profileRoot δ hδ y) = y := by
  have h := heightCoordinate_profile δ hδ y
  have hbase : 2 * δ + profileRoot δ hδ y ^ 2 = profile δ hδ y + (2 * δ - 1) := by
    nlinarith only [profile_eq_one_add_profileRoot_sq δ hδ y]
  unfold rootCoordinate
  rw [hbase]
  change Real.sqrt (profile δ hδ y - 1) *
    (profile δ hδ y + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) = |y| at h
  unfold profileRoot
  split
  · rename_i hy
    rw [neg_mul, h, abs_of_neg hy, neg_neg]
  · rename_i hy
    rw [h, abs_of_nonneg (le_of_not_gt hy)]

theorem hasDerivAt_rootCoordinate (δ : ℝ) (hδ : 2 < δ) (r : ℝ) :
    let a : ℝ := (2 * δ - 1) / 2
    let B : ℝ := 2 * δ + r ^ 2
    HasDerivAt (rootCoordinate δ) (B ^ a + 2 * a * r ^ 2 * B ^ (a - 1)) r := by
  let a : ℝ := (2 * δ - 1) / 2
  let B : ℝ := 2 * δ + r ^ 2
  have hB : 0 < B := by dsimp only [B]; nlinarith [sq_nonneg r]
  have hBase : HasDerivAt (fun t : ℝ => 2 * δ + t ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_id r).pow 2).const_add (2 * δ)
  have hPow := (Real.hasDerivAt_rpow_const (x := B) (p := a) (Or.inl hB.ne')).comp r hBase
  have hProd : HasDerivAt (rootCoordinate δ) (1 * B ^ a + r * (a * B ^ (a - 1) * (2 * r))) r :=
    (hasDerivAt_id r).mul hPow
  convert hProd using 1
  ring

theorem deriv_rootCoordinate_pos (δ : ℝ) (hδ : 2 < δ) (r : ℝ) :
    0 < deriv (rootCoordinate δ) r := by
  rw [(hasDerivAt_rootCoordinate δ hδ r).deriv]
  have hB : 0 < 2 * δ + r ^ 2 := by nlinarith [sq_nonneg r]
  have ha : 0 ≤ (2 * δ - 1) / 2 := by linarith
  positivity

theorem profileRoot_rootCoordinate (δ : ℝ) (hδ : 2 < δ) (r : ℝ) :
    profileRoot δ hδ (rootCoordinate δ r) = r :=
  (strictMono_of_deriv_pos (deriv_rootCoordinate_pos δ hδ)).injective
    (rootCoordinate_profileRoot δ hδ (rootCoordinate δ r))

theorem analyticAt_rootCoordinate (δ : ℝ) (hδ : 2 < δ) (r : ℝ) :
    AnalyticAt ℝ (rootCoordinate δ) r := by
  let B := fun t : ℝ => 2 * δ + t ^ 2
  let a : ℝ := (2 * δ - 1) / 2
  have hB : 0 < B r := by dsimp only [B]; nlinarith [sq_nonneg r]
  have hBase : AnalyticAt ℝ B r := analyticAt_const.add (analyticAt_id.pow 2)
  have hAnalytic : AnalyticAt ℝ (fun t : ℝ => Real.exp (Real.log (B t) * a)) r :=
    ((hBase.log hB).mul analyticAt_const).rexp'
  have hEq : (fun t : ℝ => Real.exp (Real.log (B t) * a)) = fun t => B t ^ a := by
    funext t
    exact (Real.rpow_def_of_pos (by dsimp only [B]; nlinarith [sq_nonneg t] : 0 < B t) a).symm
  rw [hEq] at hAnalytic
  exact analyticAt_id.mul hAnalytic

theorem analyticAt_profileRoot (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    AnalyticAt ℝ (profileRoot δ hδ) y := by
  let r := profileRoot δ hδ y
  have hr : rootCoordinate δ r = y := rootCoordinate_profileRoot δ hδ y
  rw [← hr]
  apply (analyticAt_comp_iff_of_deriv_ne_zero (g := profileRoot δ hδ)
    (analyticAt_rootCoordinate δ hδ r) (deriv_rootCoordinate_pos δ hδ r).ne').mp
  rw [show profileRoot δ hδ ∘ rootCoordinate δ = id from funext (profileRoot_rootCoordinate δ hδ)]
  exact analyticAt_id

theorem analyticAt_profile (δ : ℝ) (hδ : 2 < δ) (y : ℝ) : AnalyticAt ℝ (profile δ hδ) y := by
  rw [show profile δ hδ = fun t => 1 + profileRoot δ hδ t ^ 2 from
    funext (profile_eq_one_add_profileRoot_sq δ hδ)]
  exact analyticAt_const.add ((analyticAt_profileRoot δ hδ y).pow 2)

theorem hasDerivAt_profileRoot_zero (δ : ℝ) (hδ : 2 < δ) :
    HasDerivAt (profileRoot δ hδ) (((2 * δ) ^ ((2 * δ - 1) / 2))⁻¹) 0 := by
  have hDeriv : HasDerivAt (rootCoordinate δ) ((2 * δ) ^ ((2 * δ - 1) / 2)) 0 := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, mul_zero, zero_mul] using
      hasDerivAt_rootCoordinate δ hδ 0
  have hDne : (2 * δ) ^ ((2 * δ - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have h := HasDerivAt.of_local_left_inverse (analyticAt_profileRoot δ hδ 0).continuousAt
    (by rwa [profileRoot_zero]) hDne (Eventually.of_forall (rootCoordinate_profileRoot δ hδ))
  exact h

theorem profile_curvature (δ : ℝ) (hδ : 2 < δ) :
    deriv (deriv (profile δ hδ)) 0 = 2 * (1 + (2 * δ - 1)) ^ (-(2 * δ - 1)) := by
  let r := profileRoot δ hδ
  let a : ℝ := (2 * δ - 1) / 2
  let D : ℝ := ((2 * δ) ^ a)⁻¹
  have hr : HasDerivAt r D 0 := hasDerivAt_profileRoot_zero δ hδ
  have hr₀ : r 0 = 0 := profileRoot_zero δ hδ
  have hDeriv : deriv (profile δ hδ) = fun t => 2 * (r t * deriv r t) := by
    funext t
    have h := ((analyticAt_profileRoot δ hδ t).differentiableAt.hasDerivAt.pow 2).const_add 1
    change HasDerivAt (fun t => 1 + r t ^ 2)
      ((2 : ℝ) * r t ^ (2 - 1 : ℕ) * deriv r t) t at h
    rw [show profile δ hδ = fun t => 1 + r t ^ 2 from funext (profile_eq_one_add_profileRoot_sq δ hδ)]
    rw [h.deriv]
    ring
  rw [hDeriv]
  have hSecond := (hr.mul (analyticAt_profileRoot δ hδ 0).deriv.differentiableAt.hasDerivAt).const_mul 2
  change HasDerivAt (fun t => 2 * (r t * deriv r t))
    (2 * (D * deriv r 0 + r 0 * deriv (deriv r) 0)) 0 at hSecond
  rw [hSecond.deriv, hr.deriv, hr₀, zero_mul, add_zero]
  have hExp : -(2 * δ - 1) = -a * (2 : ℝ) := by dsimp only [a]; ring
  rw [show 1 + (2 * δ - 1) = 2 * δ by ring, hExp, Real.rpow_mul (by linarith : 0 ≤ 2 * δ),
    Real.rpow_neg (by linarith : 0 ≤ 2 * δ), Real.rpow_two]
  dsimp only [D]
  ring

theorem profile_deriv_mul_label (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    let x := profile δ hδ y
    y * deriv (profile δ hδ) y = (x - 1) * (x + (2 * δ - 1)) / (δ * x) := by
  let r := profileRoot δ hδ y
  let a : ℝ := (2 * δ - 1) / 2
  let B : ℝ := 2 * δ + r ^ 2
  let D : ℝ := (2 * δ) * (1 + r ^ 2) * B ^ (a - 1)
  have hδ₀ : 0 < δ := by linarith
  have hB : 0 < B := by dsimp only [B]; nlinarith [sq_nonneg r]
  have hRpow : B ^ a = B ^ (a - 1) * B := by
    rw [← Real.rpow_add_one hB.ne', sub_add_cancel]
  have hRootDeriv : HasDerivAt (rootCoordinate δ) D r := by
    have h := hasDerivAt_rootCoordinate δ hδ r
    change HasDerivAt (rootCoordinate δ) (B ^ a + 2 * a * r ^ 2 * B ^ (a - 1)) r at h
    rw [hRpow, show B ^ (a - 1) * B + 2 * a * r ^ 2 * B ^ (a - 1) = D by
      dsimp only [B, a, D]; ring] at h
    exact h
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hInv : HasDerivAt (profileRoot δ hδ) D⁻¹ y :=
    HasDerivAt.of_local_left_inverse (analyticAt_profileRoot δ hδ y).continuousAt
      hRootDeriv hDpos.ne' (Eventually.of_forall (rootCoordinate_profileRoot δ hδ))
  have hProfileDeriv : HasDerivAt (profile δ hδ) (2 * r * D⁻¹) y := by
    rw [show profile δ hδ = fun t => 1 + profileRoot δ hδ t ^ 2 from
      funext (profile_eq_one_add_profileRoot_sq δ hδ)]
    have h := (hInv.pow 2).const_add 1
    change HasDerivAt (fun t => 1 + profileRoot δ hδ t ^ 2)
      ((2 : ℝ) * r ^ (2 - 1 : ℕ) * D⁻¹) y at h
    simpa only [Nat.reduceSub, pow_one] using h
  have hy : y = r * B ^ a := (rootCoordinate_profileRoot δ hδ y).symm
  have hx : profile δ hδ y = 1 + r ^ 2 := profile_eq_one_add_profileRoot_sq δ hδ y
  simp only [hProfileDeriv.deriv, hx]
  rw [hy, hRpow]
  have hP : B ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have hR : 1 + r ^ 2 ≠ 0 := by positivity
  dsimp only [D]
  field_simp [hδ₀.ne', hR, hP]
  dsimp only [B]
  ring

theorem profile_particleLaw (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    let q := (2 * δ - 1) / (2 * (δ - 1))
    let x := profile δ hδ y
    δ * (q - 1) * y * deriv (profile δ hδ) y = (q - 1) * x + 1 - q / x := by
  let x := profile δ hδ y
  let q := (2 * δ - 1) / (2 * (δ - 1))
  have hx : x ≠ 0 := (zero_lt_one.trans_le (one_le_profile δ hδ y)).ne'
  have hδ₀ : δ ≠ 0 := by linarith
  have hδ₁ : δ - 1 ≠ 0 := by linarith
  change δ * (q - 1) * y * deriv (profile δ hδ) y = (q - 1) * x + 1 - q / x
  rw [mul_assoc (δ * (q - 1)), profile_deriv_mul_label]
  change δ * (q - 1) * ((x - 1) * (x + (2 * δ - 1)) / (δ * x)) = (q - 1) * x + 1 - q / x
  dsimp only [q]
  field_simp [hx, hδ₀, hδ₁]
  ring

end Similarity
end DropFormation
