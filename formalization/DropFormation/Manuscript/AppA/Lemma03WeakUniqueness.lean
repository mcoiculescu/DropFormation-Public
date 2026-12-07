import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
The distributional first derivative in the physical weak H¹ jet is
uniquely determined by the value class.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma03WeakUniqueness

open Lemma03LocalMollify Lemma03PhysicalH1

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable [MeasurableSpace G] [BorelSpace G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {μ : Measure G} [IsLocallyFiniteMeasure μ] {Ω : Set G} {u : G → F}
variable {D E : G → G →L[ℝ] F}

/-- Two square-integrable weak derivatives of a field coincide almost everywhere. -/
theorem weakDerivative_unique (hΩ : IsOpen Ω)
    (hDu : WeakDerivative μ Ω u D) (hEu : WeakDerivative μ Ω u E)
    (hD : MemLp D 2 (μ.restrict Ω)) (hE : MemLp E 2 (μ.restrict Ω)) :
    D =ᵐ[μ.restrict Ω] E := by
  let b := Module.finBasis ℝ G
  have hColumn : ∀ i, ∀ᵐ x ∂μ.restrict Ω, D x (b i) = E x (b i) := by
    intro i
    let e := b i
    let A := ContinuousLinearMap.apply ℝ F e
    have hDl := (A.comp_memLp' hD).locallyIntegrable (by norm_num)
    have hEl := (A.comp_memLp' hE).locallyIntegrable (by norm_num)
    have hLoc : LocallyIntegrableOn (fun x => D x e - E x e) Ω μ :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (hDl.sub hEl)
    have hZero := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
      (fun ψ hψ hψc hψΩ => by
        have hψ0 (x) (hx : x ∉ tsupport ψ) : ψ x = 0 :=
          image_eq_zero_of_notMem_tsupport hx
        have hDψ : Integrable (fun x => ψ x • D x e) (μ.restrict Ω) := by
          refine IntegrableOn.integrable_of_forall_notMem_eq_zero
            ((hDl.integrableOn_isCompact hψc).continuousOn_smul hψ.continuous.continuousOn hψc) ?_
          intro x hx
          simp [hψ0 x hx]
        have hEψ : Integrable (fun x => ψ x • E x e) (μ.restrict Ω) := by
          refine IntegrableOn.integrable_of_forall_notMem_eq_zero
            ((hEl.integrableOn_isCompact hψc).continuousOn_smul hψ.continuous.continuousOn hψc) ?_
          intro x hx
          simp [hψ0 x hx]
        have hEq := neg_injective ((hDu e ψ hψ hψc hψΩ).symm.trans (hEu e ψ hψ hψc hψΩ))
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
          (f := fun x => ψ x • (D x e - E x e))
          (fun x hx => by simp [hψ0 x (fun hy => hx (hψΩ hy))])]
        simp only [smul_sub]
        rw [integral_sub hDψ hEψ, hEq, sub_self])
    exact (ae_restrict_iff' hΩ.measurableSet).2
      (hZero.mono fun _ hx hxΩ => sub_eq_zero.mp (hx hxΩ))
  filter_upwards [ae_all_iff.2 hColumn] with x hx
  exact ContinuousLinearMap.coe_injective (b.ext hx)

/-- The value projection identifies H¹ jets by their underlying L² class. -/
theorem weakH1Jets_value_injective (hΩ : IsOpen Ω) :
    Injective (fun j : weakH1Jets (F := F) μ Ω => j.1.1) := by
  intro j k hj
  change j.1.1 = k.1.1 at hj
  apply Subtype.ext
  apply Prod.ext hj
  apply Lp.ext
  have hk : WeakDerivative μ Ω j.1.1 k.1.2 := by
    rw [hj]
    exact k.2
  exact weakDerivative_unique hΩ j.2 hk (Lp.memLp j.1.2) (Lp.memLp k.1.2)

end DropFormation.Manuscript.AppA.Lemma03WeakUniqueness
