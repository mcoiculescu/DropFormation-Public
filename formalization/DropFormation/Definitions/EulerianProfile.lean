import DropFormation.Definitions.PinchOff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Eulerian similarity profile

The signed coordinate is a continuous increasing bijection of the real line.
-/

namespace DropFormation.Similarity

noncomputable section

open Set Filter MeasureTheory

theorem continuous_eulerianCoordinate (δ : ℝ) (hδ : 2 < δ) :
    Continuous (eulerianCoordinate δ hδ) :=
  continuous_const.mul (intervalIntegral.continuous_primitive
    (continuous_momentIntegrand δ hδ 2).intervalIntegrable 0)

theorem even_momentIntegrand (δ : ℝ) (hδ : 2 < δ) (k : ℕ) :
    Function.Even (momentIntegrand δ hδ k) := by
  intro y
  simp only [momentIntegrand, profile_even δ hδ y]

theorem odd_eulerianCoordinate (δ : ℝ) (hδ : 2 < δ) :
    Function.Odd (eulerianCoordinate δ hδ) := by
  intro y
  let f := momentIntegrand δ hδ 2
  have hr : (∫ x in (0 : ℝ)..(-y), f (-x)) = ∫ x in y..(0 : ℝ), f x := by
    simpa only [neg_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := -y))
  have heven : (fun x ↦ f (-x)) = f := funext (even_momentIntegrand δ hδ 2)
  rw [heven] at hr
  change ((chiMin δ) ^ 2)⁻¹ * (∫ x in (0 : ℝ)..(-y), f x) =
    -(((chiMin δ) ^ 2)⁻¹ * ∫ x in (0 : ℝ)..y, f x)
  rw [hr, intervalIntegral.integral_symm, mul_neg]

theorem not_bddAbove_eulerianCoordinate (δ : ℝ) (hδ : 2 < δ) :
    ¬ BddAbove (range (eulerianCoordinate δ hδ)) := by
  let f := momentIntegrand δ hδ 2
  have hfcont : Continuous f := continuous_momentIntegrand δ hδ 2
  rintro ⟨B, hB⟩
  have hχ : 0 < chiMin δ := by
    unfold chiMin
    exact div_pos one_pos (mul_pos (by norm_num) (by linarith))
  let factor := ((chiMin δ) ^ 2)⁻¹
  have hfactor : 0 < factor := inv_pos.mpr (sq_pos_of_pos hχ)
  have hpos : IntegrableOn f (Ioi (0 : ℝ)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (B / factor) 0
      (fun x ↦ (hfcont.intervalIntegrable 0 x).1) (b := id) tendsto_id ?_
    apply Eventually.of_forall
    intro y
    simp only [id_eq]
    have hnorm : (fun x ↦ ‖f x‖) = f := by
      funext x
      exact Real.norm_of_nonneg (momentIntegrand_pos δ hδ 2 x).le
    rw [hnorm]
    apply (le_div_iff₀ hfactor).mpr
    rw [mul_comm]
    exact hB (mem_range_self y)
  have hsymm : norm ∘ f =ᵐ[volume] norm ∘ f ∘ Neg.neg :=
    Eventually.of_forall fun x ↦ congrArg norm (even_momentIntegrand δ hδ 2 x).symm
  have htop : IntegrableAtFilter f atTop :=
    ⟨Ioi 0, Ioi_mem_atTop 0, hpos⟩
  have hall : Integrable f :=
    hfcont.locallyIntegrable.integrable_of_isBigO_atTop_of_norm_isNegInvariant hsymm
      (Asymptotics.isBigO_refl f atTop) htop
  have hlt := (integrable_inv_profile_pow_iff δ hδ 2).mp hall
  exact (not_lt_of_ge hδ.le) hlt

theorem surjective_eulerianCoordinate (δ : ℝ) (hδ : 2 < δ) :
    Function.Surjective (eulerianCoordinate δ hδ) := by
  intro y
  let ξ := eulerianCoordinate δ hδ
  have hub := not_bddAbove_iff.mp (not_bddAbove_eulerianCoordinate δ hδ)
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hub y
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hub (-y)
  have hlo : ξ (-a) < y := by
    change eulerianCoordinate δ hδ (-a) < y
    rw [odd_eulerianCoordinate δ hδ a]
    linarith
  have hab : -a ≤ b :=
    (strictMono_eulerianCoordinate δ hδ).le_iff_le.mp (hlo.trans hb).le
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab
    (continuous_eulerianCoordinate δ hδ).continuousOn ⟨hlo.le, hb.le⟩
  exact ⟨x, hx⟩

/-- The unique Eulerian profile in the introduction. -/
def eulerianProfile (δ : ℝ) (hδ : 2 < δ) (ξ : ℝ) : ℝ :=
  chiMin δ * profile δ hδ
    ((Equiv.ofBijective (eulerianCoordinate δ hδ)
      ⟨(strictMono_eulerianCoordinate δ hδ).injective, surjective_eulerianCoordinate δ hδ⟩).symm ξ)

theorem isEulerianProfile (δ : ℝ) (hδ : 2 < δ) :
    IsEulerianProfile δ hδ (eulerianProfile δ hδ) := by
  intro y
  unfold eulerianProfile
  congr 2
  exact Equiv.symm_apply_apply _ _

end

end DropFormation.Similarity
