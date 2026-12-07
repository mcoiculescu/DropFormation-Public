import DropFormation.Manuscript.AppG.Prop01Assembly
import DropFormation.Definitions.PinchOff

/-!
# Volume-label identities used in the final similarity limit
-/

namespace DropFormation.Manuscript.AppG.Prop01Assembly.VolumeEvolution

open Filter Function Set
open scoped Topology
open Prop01InverseLift Prop01LabelLift

variable {S L a T : ℝ} (F : VolumeEvolution S L a T)

theorem continuous_height {t : ℝ} (ht : t ∈ Ioo a T) : Continuous (F.H t) :=
  continuousOn_univ.mp (F.H_joint.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ _ => ⟨ht, mem_univ _⟩)

theorem continuous_heightTime {t : ℝ} (ht : t ∈ Ioo a T) : Continuous (F.Ht t) :=
  continuousOn_univ.mp (F.Ht_joint.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ _ => ⟨ht, mem_univ _⟩)

theorem continuous_eulerianHeight {t : ℝ} (ht : t ∈ Ioo a T) : Continuous (F.h t) :=
  continuous_iff_continuousAt.mpr fun z => by
    simpa only [iteratedDeriv_zero] using (F.jet_exists t ht z 0 (by norm_num)).continuousAt

theorem lift_bijective_of_radius_bound {t C : ℝ} (ht : t ∈ Ioo a T)
    (hS : 0 < S) (hL : 0 < L) (hC : 0 < C) (hUpper : ∀ s, F.H t s ≤ C) : Bijective (F.Z t) :=
  lift_bijective (inv_pos.mpr (pow_pos hC 2)) hS hL
    (continuous_iff_continuousAt.mpr fun x => (F.Z_space t ht x).continuousAt)
    (lowerSlope_of_height_derivative (F.continuous_height ht) (F.H_pos t ht) hUpper
      (F.Z_space t ht)) (F.Z_shift t ht)

theorem labelVelocity_mean_zero {t : ℝ} (ht : t ∈ Ioo a T) (hZsurj : Surjective (F.Z t))
    (s₀ : ℝ) : (∫ s in s₀..s₀ + S, F.V t s) = 0 := by
  have hPos (z : ℝ) : 0 < F.h t z := by
    obtain ⟨s, rfl⟩ := hZsurj z
    rw [F.graph t ht s]
    exact F.H_pos t ht s
  have hDs (s : ℝ) : HasDerivAt (F.Z t) ((F.h t (F.Z t s) ^ 2)⁻¹) s := by
    rw [F.graph t ht s]
    exact F.Z_space t ht s
  calc
    _ = ∫ s in s₀..s₀ + S, F.Q t (F.Z t s) / (Real.pi * F.h t (F.Z t s) ^ 2) :=
      intervalIntegral.integral_congr fun s _ => F.V_eq t ht s
    _ = 0 := Prop01Velocity.integral_labelVelocity_eq_zero (F.continuous_eulerianHeight ht)
      hPos (F.Q_cont t ht) (F.Q_period t ht) (F.Q_mean t ht) hDs (F.Z_shift t ht) s₀

theorem hasDerivAt_labelVelocity {t : ℝ} (ht : t ∈ Ioo a T) (s : ℝ) :
    HasDerivAt (F.V t) (-(2 * ((F.H t s ^ 3)⁻¹ * F.Ht t s))) s :=
  Prop01InverseLabelDerivative.hasDerivAt_inverseLabelVelocity
    (Z := fun y τ => F.Z τ y) (V := fun y τ => F.V τ y) ht F.H_joint F.Ht_joint
    (fun s τ hτ => F.H_pos τ hτ s) (fun s τ hτ => F.H_time τ hτ s)
    (fun s τ hτ => F.Z_space τ hτ s) (F.Z_time t ht) s

theorem minimumRadius_eq_of_minimum_label [Fact (0 < L)] {t m centre : ℝ}
    (ht : t ∈ Ioo a T) (hZsurj : Surjective (F.Z t)) {h : AddCircle L → ℝ}
    (hLift : F.h t = liftCircle L h) (hMinimum : ∀ s, m ≤ F.H t s)
    (hCentre : F.H t centre = m) : minimumRadius h = m := by
  have hHC : Continuous h := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (liftCircle L h)
    rw [← hLift]
    exact F.continuous_eulerianHeight ht
  apply (isLeast_minimumRadius hHC).unique
  refine ⟨⟨(F.Z t centre : AddCircle L), ?_⟩, ?_⟩
  · change liftCircle L h (F.Z t centre) = m
    rw [← hLift, F.graph t ht, hCentre]
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨s, rfl⟩ := hZsurj x
    change m ≤ liftCircle L h (F.Z t s)
    rw [← hLift, F.graph t ht]
    exact hMinimum s

end DropFormation.Manuscript.AppG.Prop01Assembly.VolumeEvolution
