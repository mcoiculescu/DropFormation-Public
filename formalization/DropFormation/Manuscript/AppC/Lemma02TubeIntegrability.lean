import DropFormation.Manuscript.AppC.Lemma02LpPressure
import DropFormation.Manuscript.AppC.Lemma02TubeDecay

/-!
# L² integrability of the stress and ramp pairings
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace DropFormation.Manuscript.AppC.Lemma02TubeDecay

open AppA.Lemma02ZeroTrace Lemma02DecayFromSlabs Lemma02Stress

private theorem memLp_strain_field {Ω : Set Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (hA : MemLp A 2 (volume.restrict Ω)) :
    MemLp (fun x => strain (A x)) 2 (volume.restrict Ω) := by
  apply (Lp.memLp (strainLp Ω (hA.toLp A))).ae_eq
  filter_upwards [strainLp_ae Ω (hA.toLp A), hA.coeFn_toLp] with x hD hx
  rw [hD, hx]

/-- On a finite slab the ramp identity's integrability follows from the H¹ and L² pair. -/
theorem ramp_integrability {Ω : Set Cartesian} [IsFiniteMeasure (volume.restrict Ω)]
    {w : Cartesian → Cartesian} {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hw : MemLp w 2 (volume.restrict Ω)) (hp : MemLp p 2 (volume.restrict Ω))
    (hA : MemLp A 2 (volume.restrict Ω)) :
    IntegrableOn (fun x => strainDensity (A x)) Ω ∧ IntegrableOn (fun x => p x ^ 2) Ω ∧
      IntegrableOn (fun x => ⟪stressColumn p A x, w x⟫_ℝ) Ω ∧
      IntegrableOn (fun x => stressColumn p A x 2) Ω := by
  let e (j : Fin 3) : Cartesian := EuclideanSpace.single j 1
  let μ := volume.restrict Ω
  have hCol (j : Fin 3) : MemLp (fun x => strain (A x) (e j)) 2 μ :=
    (ContinuousLinearMap.apply ℝ Cartesian (e j)).comp_memLp' (memLp_strain_field hA)
  have hDensity : IntegrableOn (fun x => strainDensity (A x)) Ω := by
    change IntegrableOn (fun x => ∑ j : Fin 3, ‖strain (A x) (e j)‖ ^ 2) Ω
    exact integrable_finsetSum _ fun j _ =>
      (memLp_two_iff_integrable_sq_norm (hCol j).aestronglyMeasurable).mp (hCol j)
  have hp₂ : IntegrableOn (fun x => p x ^ 2) Ω := by
    change Integrable (fun x => p x ^ 2) μ
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  have hpVector : MemLp (fun x => p x • e 2) 2 μ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (e 2)).comp_memLp' hp
  have hStress : MemLp (stressColumn p A) 2 μ := by
    refine (((hCol 2).const_smul (2 : ℝ)).sub hpVector).ae_eq ?_
    exact Eventually.of_forall fun x => by simp [stressColumn, stress, e, sub_eq_add_neg, add_comm]
  have hProduct : IntegrableOn (fun x => ⟪stressColumn p A x, w x⟫_ℝ) Ω := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hStress.toLp _) (hw.toLp _)).congr ?_
    filter_upwards [hStress.coeFn_toLp, hw.coeFn_toLp] with x hσ hw₀
    rw [hσ, hw₀]
  let axial : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hThird : MemLp (fun x => stressColumn p A x 2) 2 μ := axial.comp_memLp' hStress
  exact ⟨hDensity, hp₂, hProduct, hThird.integrable (by norm_num)⟩

end DropFormation.Manuscript.AppC.Lemma02TubeDecay
