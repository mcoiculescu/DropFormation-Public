import DropFormation.Definitions.Geometry
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Restriction and zero extension of the source in Lemma A.1

Restriction of a global $L^2$ class is contractive. Zero extension from a
measurable set is isometric and recovers the global class when it vanishes
almost everywhere outside that set.
-/

namespace DropFormation.Manuscript.AppA.Lemma01LpRestriction

open MeasureTheory Set

noncomputable section

/-- Restrict a global scalar $L^2$ class to the measure on a set. -/
def restrictionLp (s : Set Cartesian) :
    Lp ℝ 2 (volume : Measure Cartesian) →L[ℝ] Lp ℝ 2 (volume.restrict s) :=
  LpToLpRestrictCLM Cartesian ℝ ℝ volume 2 s

theorem restrictionLp_coeFn (s : Set Cartesian) (f : Lp ℝ 2 (volume : Measure Cartesian)) :
    ⇑(restrictionLp s f) =ᵐ[volume.restrict s] ⇑f :=
  LpToLpRestrictCLM_coeFn ℝ s f

theorem norm_restrictionLp_le_one (s : Set Cartesian) : ‖restrictionLp s‖ ≤ 1 := by
  refine (restrictionLp s).opNorm_le_bound zero_le_one (fun f ↦ ?_)
  rw [one_mul]
  exact norm_Lp_toLp_restrict_le s f

theorem restrictionLp_eq_zero_iff (s : Set Cartesian)
    (f : Lp ℝ 2 (volume : Measure Cartesian)) :
    restrictionLp s f = 0 ↔ ⇑f =ᵐ[volume.restrict s] (0 : Cartesian → ℝ) := by
  constructor
  · intro hf
    have h := restrictionLp_coeFn s f
    rw [hf] at h
    exact h.symm.trans (Lp.coeFn_zero ℝ 2 (volume.restrict s))
  · intro hf
    exact Lp.ext ((restrictionLp_coeFn s f).trans
      (hf.trans (Lp.coeFn_zero ℝ 2 (volume.restrict s)).symm))

private theorem memLp_indicator_of_restrict {s : Set Cartesian} (hs : MeasurableSet s)
    (f : Lp ℝ 2 (volume.restrict s)) :
    MemLp (s.indicator (f : Cartesian → ℝ)) 2 volume :=
  (memLp_indicator_iff_restrict hs).2 (Lp.memLp f)

private theorem norm_toLp_indicator {s : Set Cartesian} (hs : MeasurableSet s)
    (f : Lp ℝ 2 (volume.restrict s)) :
    ‖(memLp_indicator_of_restrict hs f).toLp (s.indicator (f : Cartesian → ℝ))‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _),
    eLpNorm_indicator_eq_eLpNorm_restrict hs]

/-- Extend a scalar $L^2$ class by zero outside the measurable source set. -/
def zeroExtendLp (s : Set Cartesian) (hs : MeasurableSet s) :
    Lp ℝ 2 (volume.restrict s) →L[ℝ] Lp ℝ 2 (volume : Measure Cartesian) :=
  LinearMap.mkContinuous
    { toFun f := (memLp_indicator_of_restrict hs f).toLp (s.indicator (f : Cartesian → ℝ))
      map_add' f g := by
        have hAdd : s.indicator (⇑(f + g)) =ᵐ[volume] s.indicator (⇑f) + s.indicator (⇑g) := by
          simpa only [indicator_add'] using
            (ae_eq_restrict_iff_indicator_ae_eq hs).1 (Lp.coeFn_add f g)
        exact (MemLp.toLp_congr _ _ hAdd).trans
          (MemLp.toLp_add (memLp_indicator_of_restrict hs f) (memLp_indicator_of_restrict hs g))
      map_smul' c f := by
        have hSmul : s.indicator (⇑(c • f)) =ᵐ[volume] c • s.indicator (⇑f) := by
          filter_upwards [(ae_eq_restrict_iff_indicator_ae_eq hs).1 (Lp.coeFn_smul c f)] with x hx
          rw [hx]
          exact indicator_const_smul_apply s c (⇑f) x
        exact (MemLp.toLp_congr _ _ hSmul).trans
          (MemLp.toLp_const_smul c (memLp_indicator_of_restrict hs f)) }
    1 (fun f ↦ by
      change ‖(memLp_indicator_of_restrict hs f).toLp (s.indicator (f : Cartesian → ℝ))‖ ≤
        1 * ‖f‖
      rw [one_mul, norm_toLp_indicator hs f])

theorem zeroExtendLp_coeFn (s : Set Cartesian) (hs : MeasurableSet s)
    (f : Lp ℝ 2 (volume.restrict s)) :
    ⇑(zeroExtendLp s hs f) =ᵐ[volume] s.indicator (f : Cartesian → ℝ) :=
  MemLp.coeFn_toLp (memLp_indicator_of_restrict hs f)

theorem norm_zeroExtendLp_apply (s : Set Cartesian) (hs : MeasurableSet s)
    (f : Lp ℝ 2 (volume.restrict s)) : ‖zeroExtendLp s hs f‖ = ‖f‖ :=
  norm_toLp_indicator hs f

@[simp]
theorem restrictionLp_zeroExtendLp (s : Set Cartesian) (hs : MeasurableSet s)
    (f : Lp ℝ 2 (volume.restrict s)) : restrictionLp s (zeroExtendLp s hs f) = f := by
  apply Lp.ext
  exact (restrictionLp_coeFn s (zeroExtendLp s hs f)).trans
    (((zeroExtendLp_coeFn s hs f).restrict (s := s)).trans (indicator_ae_eq_restrict hs))

theorem zeroExtendLp_ae_eq_zero_compl (s : Set Cartesian) (hs : MeasurableSet s)
    (f : Lp ℝ 2 (volume.restrict s)) :
    ⇑(zeroExtendLp s hs f) =ᵐ[volume.restrict sᶜ] (0 : Cartesian → ℝ) :=
  ((zeroExtendLp_coeFn s hs f).restrict (s := sᶜ)).trans (indicator_ae_eq_restrict_compl hs)

theorem zeroExtendLp_restrictionLp_of_ae_eq_zero (s : Set Cartesian) (hs : MeasurableSet s)
    (f : Lp ℝ 2 (volume : Measure Cartesian))
    (hf : ⇑f =ᵐ[volume.restrict sᶜ] (0 : Cartesian → ℝ)) :
    zeroExtendLp s hs (restrictionLp s f) = f := by
  apply Lp.ext
  exact (zeroExtendLp_coeFn s hs (restrictionLp s f)).trans
    (((ae_eq_restrict_iff_indicator_ae_eq hs).1 (restrictionLp_coeFn s f)).trans
      (indicator_ae_eq_of_restrict_compl_ae_eq_zero hs hf))

end

end DropFormation.Manuscript.AppA.Lemma01LpRestriction
