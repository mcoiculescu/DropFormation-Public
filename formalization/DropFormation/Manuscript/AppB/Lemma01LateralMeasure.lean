import DropFormation.Manuscript.AppB.Lemma01WeakSymmetry
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Lateral integration on the Cartesian graph slab

The boundary measure in polar coordinates uses the physical area density.
The same measure gives the lateral pairing in the weak law and the trace
norm in the pressure estimate.
-/

namespace DropFormation.Manuscript.AppB.Lemma01LateralMeasure

open Filter MeasureTheory Set
open Lemma01OrthogonalAction Lemma01PolarAverage Lemma01WeakSymmetry
open ScreenedPressureSlab (transversePart)
open scoped ENNReal InnerProductSpace

noncomputable section

def lateralAxialMeasure (h : ℝ → ℝ) (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (-a) a)).withDensity (fun z => ENNReal.ofReal (lateralAreaDensity h z))

/-- The measure on the axial coordinate and angular circle of the lateral wall. -/
def lateralMeasure (h : ℝ → ℝ) (a : ℝ) : Measure (ℝ × Real.Angle) :=
  (lateralAxialMeasure h a).prod angleHaar

theorem aemeasurable_lateralAreaDensity {h : ℝ → ℝ} {a : ℝ}
    (hh : ContDiffOn ℝ 1 h (Ioo (-a) a)) :
    AEMeasurable (lateralAreaDensity h) (volume.restrict (Ioo (-a) a)) := by
  have hDeriv := hh.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hRadial : ContinuousOn (fun z => 2 * Real.pi * h z) (Ioo (-a) a) :=
    continuousOn_const.mul hh.continuousOn
  have hSquared : ContinuousOn (fun z => 1 + deriv h z ^ 2) (Ioo (-a) a) :=
    continuousOn_const.add (hDeriv.pow 2)
  have hSlope := Real.continuous_sqrt.comp_continuousOn hSquared
  exact (hRadial.mul hSlope).aemeasurable measurableSet_Ioo

theorem lateralAreaDensity_le {h : ℝ → ℝ} {z H K : ℝ}
    (hh : 0 ≤ h z) (hH : h z ≤ H) (hK : 0 ≤ K) (hSlope : |deriv h z| ≤ K) :
    lateralAreaDensity h z ≤ 2 * Real.pi * H * Real.sqrt (1 + K ^ 2) := by
  have hSq := (sq_le_sq₀ (abs_nonneg _) hK).mpr hSlope
  rw [sq_abs] at hSq
  have hRoot : Real.sqrt (1 + deriv h z ^ 2) ≤ Real.sqrt (1 + K ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add le_rfl hSq)
  unfold lateralAreaDensity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hH (by positivity)) hRoot
    (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (hh.trans hH))

theorem lateralMeasure_univ_le {h : ℝ → ℝ} {a C : ℝ}
    (hC : ∀ z ∈ Ioo (-a) a, lateralAreaDensity h z ≤ C) :
    lateralMeasure h a univ ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * a) := by
  have hAx : lateralAxialMeasure h a ≤
      ENNReal.ofReal C • (volume.restrict (Ioo (-a) a) : Measure ℝ) := by
    unfold lateralAxialMeasure
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with z hz
    exact ENNReal.ofReal_le_ofReal (hC z hz)
  unfold lateralMeasure
  rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := angleHaar), mul_one]
  refine (hAx _).trans_eq ?_
  simp [Measure.smul_apply, Real.volume_Ioo, show a - -a = 2 * a by ring]

theorem lateralMeasure_ae_mem_axial {h : ℝ → ℝ} {a : ℝ} :
    ∀ᵐ q ∂lateralMeasure h a, q.1 ∈ Ioo (-a) a := by
  have hAx : ∀ᵐ z ∂lateralAxialMeasure h a, z ∈ Ioo (-a) a :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (μ := volume) measurableSet_Ioo)
  exact measurePreserving_fst.quasiMeasurePreserving.ae hAx

theorem transverseNorm_wallPoint {h : ℝ → ℝ} {θ : Real.Angle} {z : ℝ} (hh : 0 ≤ h z) :
    ‖transversePart (wallPoint h θ z)‖ = h z := by
  apply (sq_eq_sq₀ (norm_nonneg _) hh).mp
  rw [wallPoint_eq]
  simp only [transversePart, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    _ = (h z) ^ 2 * (θ.cos ^ 2 + θ.sin ^ 2) := by ring
    _ = _ := by rw [Real.Angle.cos_sq_add_sin_sq, mul_one]

theorem continuous_wallPoint {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (fun q : ℝ × Real.Angle => wallPoint h q.2 q.1) := by
  have hMeridian : Continuous (fun z : ℝ => meridianPoint (h z) z) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact hh
    · exact continuous_const
    · exact continuous_id
  exact continuous_rotation_uncurry.comp (continuous_snd.prodMk (hMeridian.comp continuous_fst))

/-- A pointwise velocity bound up to the wall gives its lateral trace energy. -/
theorem wallTrace_energy_le_of_bound {h : ℝ → ℝ} {a C U : ℝ}
    (ha : 0 ≤ a) (hC₀ : 0 ≤ C) (hU₀ : 0 ≤ U) (hh : Continuous h)
    (hRadius : ∀ z ∈ Ioo (-a) a, 0 ≤ h z)
    (hDensity : ∀ z ∈ Ioo (-a) a, lateralAreaDensity h z ≤ C)
    {v : Cartesian → Cartesian} (hv : Continuous v)
    (hvBound : ∀ x : Cartesian, |x 2| < a → ‖transversePart x‖ ≤ h (x 2) → ‖v x‖ ≤ U) :
    let w := fun q : ℝ × Real.Angle => v (wallPoint h q.2 q.1)
    MemLp w 2 (lateralMeasure h a) ∧
      (∫ q, ‖w q‖ ^ 2 ∂lateralMeasure h a) ≤ C * (2 * a) * U ^ 2 := by
  let σ := lateralMeasure h a
  let w := fun q : ℝ × Real.Angle => v (wallPoint h q.2 q.1)
  have hMeasure := lateralMeasure_univ_le hDensity
  have hMeasureFinite : ENNReal.ofReal C * ENNReal.ofReal (2 * a) < ∞ := by finiteness
  let _ : IsFiniteMeasure σ := ⟨hMeasure.trans_lt hMeasureFinite⟩
  have hBound : ∀ᵐ q ∂σ, ‖w q‖ ≤ U := by
    filter_upwards [lateralMeasure_ae_mem_axial (h := h) (a := a)] with q hq
    have hz : wallPoint h q.2 q.1 2 = q.1 := rotation_axial q.2 _
    apply hvBound
    · rw [hz]
      exact abs_lt.mpr hq
    · rw [hz, transverseNorm_wallPoint (hRadius q.1 hq)]
  have hMeas : AEStronglyMeasurable w σ := (hv.comp (continuous_wallPoint hh)).aestronglyMeasurable
  have hw : MemLp w 2 σ := MemLp.of_bound hMeas U hBound
  refine ⟨hw, ?_⟩
  have hwSq := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  have hInt := integral_mono_ae hwSq (integrable_const (U ^ 2))
    (hBound.mono fun q hq => (sq_le_sq₀ (norm_nonneg (w q)) hU₀).2 hq)
  have hArea : σ.real univ ≤ C * (2 * a) := by
    have hb := ENNReal.toReal_mono hMeasureFinite.ne hMeasure
    have hLength : 0 ≤ 2 * a := mul_nonneg (by norm_num) ha
    simpa only [σ, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀,
      ENNReal.toReal_ofReal hLength] using hb
  refine hInt.trans ?_
  rw [integral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hArea (sq_nonneg _)

/-- Fubini and the area density identify the original lateral weak pairing. -/
theorem integral_lateralMeasure_pairing {h : ℝ → ℝ} {a : ℝ}
    {v : Cartesian → Cartesian} {G : Real.Angle → ℝ → Cartesian}
    (hMeas : AEMeasurable (lateralAreaDensity h) (volume.restrict (Ioo (-a) a)))
    (hh : ∀ z ∈ Ioo (-a) a, 0 ≤ h z)
    (hI : Integrable (fun q : ℝ × Real.Angle => ⟪v (wallPoint h q.2 q.1), G q.2 q.1⟫_ℝ)
      (lateralMeasure h a)) :
    (∫ q, ⟪v (wallPoint h q.2 q.1), G q.2 q.1⟫_ℝ ∂lateralMeasure h a) = lateralPairing h a v G := by
  let _ : SFinite (lateralAxialMeasure h a) := by unfold lateralAxialMeasure; infer_instance
  rw [lateralMeasure, integral_prod _ hI]
  unfold lateralAxialMeasure lateralPairing
  rw [integral_withDensity_eq_integral_toReal_smul₀ hMeas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with z hz
  have hNonneg : 0 ≤ lateralAreaDensity h z := by
    unfold lateralAreaDensity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (hh _ hz))
      (Real.sqrt_nonneg _)
  rw [ENNReal.toReal_ofReal hNonneg, smul_eq_mul]

end

end DropFormation.Manuscript.AppB.Lemma01LateralMeasure
