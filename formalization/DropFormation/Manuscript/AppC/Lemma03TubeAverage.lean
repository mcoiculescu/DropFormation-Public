import DropFormation.Manuscript.AppC.Lemma03EnergyGauge
import DropFormation.Manuscript.AppB.Lemma01VectorPairing
import DropFormation.Manuscript.AppC.Lemma03InvariantPressure
import DropFormation.Manuscript.AppC.Lemma03SlabAverage
import Mathlib.Tactic.Module

/-!
# Orthogonal averaging on the infinite tube

Apply the weak averaging identity on the centered cuts. Monotone
exhaustion preserves the global square-integrability estimate, and the
orthogonal invariance of the prescribed divergence is an almost-everywhere
identity on the same cuts.
-/

namespace DropFormation.Manuscript.AppC.Lemma03TubeAverage

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (GradientLp ScalarLp divergenceLp divergenceLp_ae)
open AppA.Lemma03EndExtension (weakDerivative_restrict)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppB.Lemma01AverageL2
open AppB.Lemma01OrbitMeasure
open AppB.Lemma01OrthogonalAction
open AppB.Lemma01TensorAverage
open AppB.Lemma01VectorAverage
open AppB.Lemma01VectorPairing (measurePreserving_unitSlab_restrict)
open AppB.ScreenedPressureSlab
open Lemma03EnergyGauge Lemma03Exhaustion Lemma03InvariantPressure
open Lemma03PhysicalStrainSpace Lemma03SlabAverage
open Prop01GraphChange (graphTube isOpen_graphTube)
open scoped ENNReal

noncomputable section

theorem iUnion_centeredCut (Ω : Set Cartesian) : (⋃ n : ℕ, centeredCut Ω n) = Ω := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact hn.1
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x 2|
    exact mem_iUnion.mpr ⟨n, hx, hn.trans (lt_add_one _)⟩

private theorem ae_eq_of_centeredCuts {E : Type*} {Ω : Set Cartesian} {f g : Cartesian → E}
    (hEq : ∀ n : ℕ, f =ᵐ[volume.restrict (centeredCut Ω n)] g) : f =ᵐ[volume.restrict Ω] g := by
  rw [← iUnion_centeredCut Ω]
  exact (ae_restrict_iUnion_iff _ _).2 hEq

private theorem lintegral_enorm_sq_eq_ofReal {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Cartesian} {f : Cartesian → E} (hf : MemLp f 2 μ) :
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hI := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x => sq_nonneg ‖f x‖)]
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem memLp_of_centeredCut_contraction {E : Type*} [NormedAddCommGroup E]
    {Ω : Set Cartesian} {f g : Cartesian → E} (hg : MemLp g 2 (volume.restrict Ω))
    (hLocal : ∀ n : ℕ, MemLp f 2 (volume.restrict (centeredCut Ω n)) ∧
      (∫ x in centeredCut Ω n, ‖f x‖ ^ 2) ≤ ∫ x in centeredCut Ω n, ‖g x‖ ^ 2) :
    MemLp f 2 (volume.restrict Ω) ∧ eLpNorm f 2 (volume.restrict Ω) ≤ eLpNorm g 2 (volume.restrict Ω) := by
  have hM : ∀ n : ℕ, volume.restrict (centeredCut Ω n) ≤ volume.restrict Ω :=
    fun _ => Measure.restrict_mono_set volume fun _ hx => hx.1
  have hN (n : ℕ) : (∫⁻ x in centeredCut Ω n, ‖f x‖ₑ ^ (2 : ℝ)) ≤
      ∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ) := by
    calc
      _ ≤ ∫⁻ x in centeredCut Ω n, ‖g x‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_enorm_sq_eq_ofReal (hLocal n).1, lintegral_enorm_sq_eq_ofReal (hg.mono_measure (hM n))]
        exact ENNReal.ofReal_le_ofReal (hLocal n).2
      _ ≤ _ := lintegral_mono' (hM n) le_rfl
  have hSquare : (∫⁻ x in Ω, ‖f x‖ₑ ^ (2 : ℝ)) ≤ ∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ) := by
    have hDir : Directed (· ⊆ ·) (centeredCut Ω) := fun i j =>
      ⟨max i j, centeredCut_mono (le_max_left i j), centeredCut_mono (le_max_right i j)⟩
    conv_lhs => rw [← iUnion_centeredCut Ω]
    rw [setLIntegral_iUnion_of_directed _ hDir]
    exact iSup_le hN
  have hNorm : eLpNorm f 2 (volume.restrict Ω) ≤ eLpNorm g 2 (volume.restrict Ω) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
    exact ENNReal.rpow_le_rpow hSquare (by norm_num)
  have hMeas : AEStronglyMeasurable f (volume.restrict Ω) := by
    rw [← iUnion_centeredCut Ω, aestronglyMeasurable_iUnion_iff]
    exact fun n => (hLocal n).1.aestronglyMeasurable
  exact ⟨⟨hMeas, hNorm.trans_lt hg.eLpNorm_lt_top⟩, hNorm⟩

private theorem ae_joint_rotation_of_invariant {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) {d : Cartesian → ℝ}
    (hd : AEStronglyMeasurable d (volume.restrict (unitSlab h a)))
    (hEq : ∀ θ : Real.Angle, ∀ᵐ x ∂volume.restrict (unitSlab h a), d (rotation θ x) = d x) :
    ∀ᵐ q : Real.Angle × Cartesian ∂angleHaar.prod (volume.restrict (unitSlab h a)),
      d (rotation q.1 q.2) = d q.2 := by
  let dₘ := hd.mk d
  have hm : Measurable dₘ := hd.stronglyMeasurable_mk.measurable
  have hJoint : ∀ᵐ q : Real.Angle × Cartesian ∂angleHaar.prod (volume.restrict (unitSlab h a)),
      dₘ (rotation q.1 q.2) = dₘ q.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm.comp continuous_rotation_uncurry.measurable)
      (hm.comp measurable_snd))).2
    exact Eventually.of_forall fun θ => by
      have hPull := (measurePreserving_unitSlab_restrict (rotation θ) hD
        (rotation_mem_unitSlab θ h a)).quasiMeasurePreserving.ae hd.ae_eq_mk
      filter_upwards [hEq θ, hd.ae_eq_mk, hPull] with x hx hdₓ hdᵣ
      exact hdᵣ.symm.trans (hx.trans hdₓ)
  have hPull := (measurePreserving_rotatedPoint hD).quasiMeasurePreserving.ae hd.ae_eq_mk
  have hBase : ∀ᵐ q : Real.Angle × Cartesian ∂angleHaar.prod (volume.restrict (unitSlab h a)),
      d q.2 = dₘ q.2 := measurePreserving_snd.quasiMeasurePreserving.ae hd.ae_eq_mk
  filter_upwards [hJoint, hPull, hBase] with q hq hq₁ hq₂
  exact hq₁.trans (hq.trans hq₂.symm)

theorem memLp_orthogonalTensorAverage_tube {h : ℝ → ℝ} (hc : Continuous h) (D : GradientLp (graphTube h)) :
    MemLp (orthogonalTensorAverage D) 2 (volume.restrict (graphTube h)) ∧
      eLpNorm (orthogonalTensorAverage D) 2 (volume.restrict (graphTube h)) ≤
        eLpNorm D 2 (volume.restrict (graphTube h)) := by
  apply memLp_of_centeredCut_contraction (Lp.memLp D)
  intro n
  let a : ℝ := (n : ℝ) + 1
  have hM : MeasurableSet (unitSlab h a) := (isOpen_unitSlab fun _ _ => hc.continuousAt).measurableSet
  rw [centeredCut_graphTube]
  exact orthogonalTensorAverage_memLp_sq_le hM ((Lp.memLp D).mono_measure
    (Measure.restrict_mono_set volume fun x hx => (show x ∈ graphTube h from hx.2)))

theorem memLp_orthogonalAverage_tube {h : ℝ → ℝ} (hc : Continuous h)
    {u : Cartesian → Cartesian} (hu : MemLp u 2 (volume.restrict (graphTube h))) :
    MemLp (orthogonalAverage u) 2 (volume.restrict (graphTube h)) := by
  apply (memLp_of_centeredCut_contraction hu ?_).1
  intro n
  let a : ℝ := (n : ℝ) + 1
  have hM : MeasurableSet (unitSlab h a) := (isOpen_unitSlab fun _ _ => hc.continuousAt).measurableSet
  rw [centeredCut_graphTube]
  exact orthogonalAverage_memLp_sq_le hM (hu.mono_measure
    (Measure.restrict_mono_set volume fun x hx => (show x ∈ graphTube h from hx.2)))

theorem weakDerivative_orthogonalAverage_tube {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : ∀ n : ℕ, volume (unitSlab h ((n : ℝ) + 1)) < ∞)
    {u : Cartesian → Cartesian} {D : GradientLp (graphTube h)}
    (hu : MemLp u 2 (volume.restrict (graphTube h))) (hW : WeakDerivative volume (graphTube h) u D) :
    WeakDerivative volume (graphTube h) (orthogonalAverage u) (orthogonalTensorAverage D) := by
  apply weakDerivative_of_centeredCuts (isOpen_graphTube hc).measurableSet
  intro n
  let a : ℝ := (n : ℝ) + 1
  have hM : MeasurableSet (unitSlab h a) := (isOpen_unitSlab fun _ _ => hc.continuousAt).measurableSet
  have hSub : unitSlab h a ⊆ graphTube h := fun _ hx => hx.2
  have hMeasure := Measure.restrict_mono_set volume hSub
  rw [centeredCut_graphTube]
  exact weakDerivative_orthogonalAverage hM (hFinite n) (hu.mono_measure hMeasure)
    ((Lp.memLp D).mono_measure hMeasure) (weakDerivative_restrict hSub hW)

theorem divergenceOf_orthogonalTensorAverage_tube {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : ∀ n : ℕ, volume (unitSlab h ((n : ℝ) + 1)) < ∞)
    (D : GradientLp (graphTube h)) (d : invariantScalars hc)
    (hDiv : divergenceLp (graphTube h) D = (d : ScalarLp (graphTube h))) :
    (fun x => divergenceOf (orthogonalTensorAverage D x)) =ᵐ[volume.restrict (graphTube h)]
      (d : ScalarLp (graphTube h)) := by
  have hInv := (mem_invariantScalars_iff hc (d : ScalarLp (graphTube h))).1 d.property
  have hWhole : (fun x => divergenceOf (D x)) =ᵐ[volume.restrict (graphTube h)]
      (d : ScalarLp (graphTube h)) := by
    simpa only [hDiv] using (divergenceLp_ae (graphTube h) D).symm
  apply ae_eq_of_centeredCuts
  intro n
  let a : ℝ := (n : ℝ) + 1
  let q : ScalarLp (graphTube h) := d
  have hM : MeasurableSet (unitSlab h a) := (isOpen_unitSlab fun _ _ => hc.continuousAt).measurableSet
  have hMeasure : volume.restrict (unitSlab h a) ≤ volume.restrict (graphTube h) :=
    Measure.restrict_mono_set volume fun _ hx => hx.2
  have hJoint := ae_joint_rotation_of_invariant hM ((Lp.memLp q).mono_measure hMeasure).aestronglyMeasurable
    (fun θ => (hInv.1 θ).filter_mono (ae_mono hMeasure))
  rw [centeredCut_graphTube]
  exact divergenceOf_orthogonalTensorAverage_ae_eq_of_ae hM (hFinite n)
    ((Lp.memLp D).mono_measure hMeasure) (hWhole.filter_mono (ae_mono hMeasure)) hJoint
    (hInv.2.filter_mono (ae_mono hMeasure))

private theorem orthogonalTensorAverage_linear_ae {h : ℝ → ℝ} {a : ℝ}
    (hM : MeasurableSet (unitSlab h a)) (hFinite : volume (unitSlab h a) < ∞)
    {D E F : Cartesian → Tensor} (hD : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hE : MemLp E 2 (volume.restrict (unitSlab h a))) (s t : ℝ)
    (hF : F =ᵐ[volume.restrict (unitSlab h a)] fun x => s • D x + t • E x) :
    orthogonalTensorAverage F =ᵐ[volume.restrict (unitSlab h a)]
      fun x => s • orthogonalTensorAverage D x + t • orthogonalTensorAverage E x := by
  let μ := volume.restrict (unitSlab h a)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hFinite.ne
  let J (Q : Cartesian → Tensor) (q : Real.Angle × Cartesian) :=
    tensorConjugation (rotation q.1) (Q (rotation q.1 q.2))
  have hJD := (memLp_tensorPull_rotation hM hD).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hJE := (memLp_tensorPull_rotation hM hE).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hJ : J F =ᵐ[angleHaar.prod μ] fun q => s • J D q + t • J E q := by
    filter_upwards [(measurePreserving_rotatedPoint hM).quasiMeasurePreserving.ae hF] with q hq
    simp only [J, hq, map_smul, map_add]
  have hSwap : ∀ᵐ q : Cartesian × Real.Angle ∂μ.prod angleHaar,
      J F (q.2, q.1) = s • J D (q.2, q.1) + t • J E (q.2, q.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hJ
  have hRot : ∀ᵐ x ∂μ, rotationalTensorAverage F x =
      s • rotationalTensorAverage D x + t • rotationalTensorAverage E x := by
    filter_upwards [Measure.ae_ae_of_ae_prod hSwap, hJD.prod_left_ae, hJE.prod_left_ae] with x hx hd he
    have hIntD : Integrable (fun θ => s • J D (θ, x)) angleHaar := Integrable.smul s hd
    have hIntE : Integrable (fun θ => t • J E (θ, x)) angleHaar := Integrable.smul t he
    change (∫ θ, J F (θ, x) ∂angleHaar) = _
    rw [integral_congr_ae hx, integral_add hIntD hIntE, integral_smul, integral_smul]; rfl
  have hRef := (measurePreserving_unitSlab_restrict reflection hM
    (reflection_mem_unitSlab h a)).quasiMeasurePreserving.ae hRot
  filter_upwards [hRot, hRef] with x hx hxr
  simp only [orthogonalTensorAverage, hx, hxr, map_smul, map_add, smul_add]
  module

private def averagedGradient {h : ℝ → ℝ} (hc : Continuous h) (D : GradientLp (graphTube h)) :
    GradientLp (graphTube h) := (memLp_orthogonalTensorAverage_tube hc D).1.toLp (orthogonalTensorAverage D)

private theorem averagedGradient_linear {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : ∀ n : ℕ, volume (unitSlab h ((n : ℝ) + 1)) < ∞)
    (D E : GradientLp (graphTube h)) (s t : ℝ) :
    averagedGradient hc (s • D + t • E) = s • averagedGradient hc D + t • averagedGradient hc E := by
  let μ := volume.restrict (graphTube h)
  let F : GradientLp (graphTube h) := s • D + t • E
  have hEq : ∀ᵐ x ∂μ, F x = s • D x + t • E x := by
    filter_upwards [Lp.coeFn_add (s • D) (t • E), Lp.coeFn_smul s D, Lp.coeFn_smul t E] with x hx hd he
    exact hx.trans (congrArg₂ (· + ·) hd he)
  have hAvg : orthogonalTensorAverage F =ᵐ[μ]
      fun x => s • orthogonalTensorAverage D x + t • orthogonalTensorAverage E x := by
    apply ae_eq_of_centeredCuts
    intro n
    let a : ℝ := (n : ℝ) + 1
    have hM : MeasurableSet (unitSlab h a) := (isOpen_unitSlab fun _ _ => hc.continuousAt).measurableSet
    have hMeasure : volume.restrict (unitSlab h a) ≤ μ := Measure.restrict_mono_set volume fun _ hx => hx.2
    rw [centeredCut_graphTube]
    exact orthogonalTensorAverage_linear_ae hM (hFinite n) ((Lp.memLp D).mono_measure hMeasure)
      ((Lp.memLp E).mono_measure hMeasure) s t (hEq.filter_mono (ae_mono hMeasure))
  apply Lp.ext
  filter_upwards [(memLp_orthogonalTensorAverage_tube hc F).1.coeFn_toLp, hAvg,
    (memLp_orthogonalTensorAverage_tube hc D).1.coeFn_toLp,
    (memLp_orthogonalTensorAverage_tube hc E).1.coeFn_toLp,
    Lp.coeFn_add (s • averagedGradient hc D) (t • averagedGradient hc E),
    Lp.coeFn_smul s (averagedGradient hc D), Lp.coeFn_smul t (averagedGradient hc E)] with x hx hf hd he ha hsd hte
  change averagedGradient hc F x = (s • averagedGradient hc D + t • averagedGradient hc E) x
  change averagedGradient hc F x = _ at hx
  change averagedGradient hc D x = _ at hd
  change averagedGradient hc E x = _ at he
  exact (hx.trans hf).trans
    (ha.trans (congrArg₂ (· + ·) (hsd.trans (congrArg (s • ·) hd))
      (hte.trans (congrArg (t • ·) he)))).symm

def tensorAverageCLM {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : ∀ n : ℕ, volume (unitSlab h ((n : ℝ) + 1)) < ∞) :
    GradientLp (graphTube h) →L[ℝ] GradientLp (graphTube h) :=
  let A : GradientLp (graphTube h) →ₗ[ℝ] GradientLp (graphTube h) := {
    toFun := averagedGradient hc
    map_add' := fun D E => by simpa only [one_smul] using averagedGradient_linear hc hFinite D E 1 1
    map_smul' := fun s D => by
      simpa only [zero_smul, add_zero, RingHom.id_apply] using averagedGradient_linear hc hFinite D D s 0 }
  A.mkContinuous 1 fun D => by
    change ‖averagedGradient hc D‖ ≤ 1 * ‖D‖
    rw [one_mul, averagedGradient, Lp.norm_toLp, Lp.norm_def D]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top D) (memLp_orthogonalTensorAverage_tube hc D).2

theorem tensorAverageCLM_ae {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : ∀ n : ℕ, volume (unitSlab h ((n : ℝ) + 1)) < ∞) (D : GradientLp (graphTube h)) :
    tensorAverageCLM hc hFinite D =ᵐ[volume.restrict (graphTube h)] orthogonalTensorAverage D :=
  (memLp_orthogonalTensorAverage_tube hc D).1.coeFn_toLp

theorem norm_tensorAverageCLM_le_one {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : ∀ n : ℕ, volume (unitSlab h ((n : ℝ) + 1)) < ∞) :
    ‖tensorAverageCLM hc hFinite‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro D
  change ‖averagedGradient hc D‖ ≤ 1 * ‖D‖
  rw [one_mul, averagedGradient, Lp.norm_toLp, Lp.norm_def D]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top D) (memLp_orthogonalTensorAverage_tube hc D).2

end

end DropFormation.Manuscript.AppC.Lemma03TubeAverage
