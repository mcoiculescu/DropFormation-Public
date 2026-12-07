import DropFormation.Manuscript.AppA.Lemma02RigidOrthogonality
import DropFormation.Manuscript.AppA.Lemma02KornChartLimit
import DropFormation.Manuscript.AppA.Lemma02SlabSymmetry
import DropFormation.Manuscript.AppA.Lemma02VaryingKornSequence
import DropFormation.Manuscript.AppB.Lemma01RigidKernel

/-!
# The axial-mean Korn normalization on graph slabs

On the axisymmetric swirl-free space, the axial mean removes the physical
rigid kernel. Comparison with the transported strain gives a uniform estimate
when those operators and the axial integrals vary continuously on a compact
family of reference charts.
-/

open ContinuousLinearMap Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02SlabOrthogonal

open Lemma02KornChartLimit Lemma02RigidOrthogonality Lemma02SlabSymmetry Lemma02VaryingKornSequence
  Lemma02WeakH1Closed
open AppB.Lemma01RigidKernel AppB.ScreenedPressureSlab

set_option maxHeartbeats 1000000 in
theorem symmetricSlabJet_eq_zero_of_strain_and_axialMean_eq_zero {h : ℝ → ℝ} {a : ℝ}
    (ha : (1 / 2 : ℝ) ≤ a) (ha' : a ≤ 3 / 2) (hc : Continuous h)
    (hLower : ∀ z ∈ Ioo (-a) a, (9 / 10 : ℝ) ≤ h z)
    (hUpper : ∀ z ∈ Ioo (-a) a, h z ≤ (11 / 10 : ℝ))
    (j : VelocityJets (unitSlab h a)) (hsym : SlabSymmetric h a j.val.1)
    (hstrain : strainProjection (unitSlab h a) j = 0)
    (hmean : (∫ x in unitSlab h a, j.val.1 x 2) = 0) : j = 0 := by
  let Ω := unitSlab h a
  have hOpen : IsOpen Ω := isOpen_unitSlab fun _ _ => hc.continuousAt
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ha
  have hConn : IsConnected Ω := isConnected_unitSlab ha₀
    (fun z hz => (by norm_num : (0 : ℝ) < 9 / 10).trans_le (hLower z hz)) hc.continuousOn
  have hVol : 0 < (volume : Measure Cartesian).real Ω := ENNReal.toReal_pos
    (hOpen.measure_ne_zero volume hConn.nonempty) ((isBounded_unitSlab ha' hUpper).measure_lt_top).ne
  obtain ⟨hu, hD⟩ := weak_rigid_kernel_eq_zero_ae ha hLower hOpen hConn hVol
    (Lp.memLp j.val.1) (Lp.memLp j.val.2) j.property
    ((strainProjection_eq_zero_iff j).mp hstrain) hsym.1 hsym.2 hmean
  apply Subtype.ext
  apply Prod.ext
  · exact Lp.ext (hu.trans (Lp.coeFn_zero Cartesian 2 (volume.restrict Ω)).symm)
  · exact Lp.ext (hD.trans (Lp.coeFn_zero (Cartesian →L[ℝ] Cartesian) 2 (volume.restrict Ω)).symm)

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]

set_option maxHeartbeats 1000000 in
/-- The compact chart argument uses transported physical jets. Their strain
and graph norm comparisons are supplied by the chart's change of variables. -/
theorem exists_uniform_symmetric_slab_korn {S T : Set P} (hS : IsCompact S)
    (hDense : closure T = S)
    (h : P → ℝ → ℝ) (hc : ∀ p ∈ S, Continuous (h p))
    (hLower : ∀ p ∈ S, ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h p z)
    (hUpper : ∀ p ∈ S, ∀ z ∈ Ioo (-1 : ℝ) 1, h p z ≤ (11 / 10 : ℝ))
    {V E W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (transport : ∀ p : P, V →L[ℝ] VelocityJets (unitSlab (h p) 1))
    (hsym : ∀ p ∈ S, ∀ j : V, SlabSymmetric (h p) 1 (transport p j).val.1)
    (D : P → V →L[ℝ] E) (hD : ContinuousOn D S)
    (mean : P → V →L[ℝ] ℝ) (hmean : ContinuousOn mean S)
    (hmean_eq : ∀ p ∈ S, ∀ j : V, mean p j = ∫ x in unitSlab (h p) 1, (transport p j).val.1 x 2)
    (J : V →L[ℝ] W) (hcompact : IsCompactOperator J)
    {C K : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hFirst : ∀ p ∈ T, ∀ w : VelocityJets (unitSlab (h p) 1),
      ‖w.val.1‖ + ‖w.val.2‖ ≤ C * (‖strainProjection (unitSlab (h p) 1) w‖ + ‖w.val.1‖))
    (hTransport : ∀ p ∈ S, ∀ j : V,
      ‖j‖ ≤ K * (‖(transport p j).val.1‖ + ‖(transport p j).val.2‖) ∧
      ‖(transport p j).val.1‖ + ‖(transport p j).val.2‖ ≤ K * ‖j‖ ∧
      ‖(transport p j).val.1‖ ≤ K * ‖J j‖ ∧
      ‖strainProjection (unitSlab (h p) 1) (transport p j)‖ ≤ K * ‖D p j‖ ∧
      ‖D p j‖ ≤ K * ‖strainProjection (unitSlab (h p) 1) (transport p j)‖) :
    ∃ B > 0, ∀ p ∈ S, ∀ j : V, mean p j = 0 →
      ‖(transport p j).val.1‖ + ‖(transport p j).val.2‖ ≤
        B * ‖strainProjection (unitSlab (h p) 1) (transport p j)‖ := by
  have hFirst' : ∀ p ∈ T, ∀ j : V, ‖j‖ ≤ (K * C * K) * (‖D p j‖ + ‖J j‖) := by
    intro p hpT j
    have hp : p ∈ S := hDense ▸ subset_closure hpT
    obtain ⟨hPull, _, hValue, hStrain, _⟩ := hTransport p hp j
    calc
      ‖j‖ ≤ K * (‖(transport p j).val.1‖ + ‖(transport p j).val.2‖) := hPull
      _ ≤ K * (C * (‖strainProjection (unitSlab (h p) 1) (transport p j)‖ + ‖(transport p j).val.1‖)) :=
        mul_le_mul_of_nonneg_left (hFirst p hpT _) hK.le
      _ ≤ K * (C * (K * ‖D p j‖ + K * ‖J j‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hStrain hValue) hC.le) hK.le
      _ = _ := by ring
  have hAll : ∀ p ∈ S, ∀ j : V, ‖j‖ ≤ (K * C * K) * (‖D p j‖ + ‖J j‖) := by
    rw [← hDense] at hD ⊢
    exact firstKorn_on_closure D hD J hFirst'
  have hrigid : ∀ p ∈ S, ∀ j : V, D p j = 0 → mean p j = 0 → j = 0 := by
    intro p hp j hzero hzeroMean
    obtain ⟨hPull, _, _, hStrain, _⟩ := hTransport p hp j
    have hD₀ : strainProjection (unitSlab (h p) 1) (transport p j) = 0 := by
      rw [hzero, norm_zero, mul_zero] at hStrain
      exact norm_eq_zero.mp (le_antisymm hStrain (norm_nonneg _))
    have hW := symmetricSlabJet_eq_zero_of_strain_and_axialMean_eq_zero (by norm_num) (by norm_num)
      (hc p hp) (hLower p hp) (hUpper p hp) (transport p j) (hsym p hp j) hD₀
      ((hmean_eq p hp j).symm.trans hzeroMean)
    apply norm_le_zero_iff.mp
    exact hPull.trans_eq (by simp [hW])
  obtain ⟨B, hB, hbound⟩ := exists_uniform_norm_le_strain_on_mean_zero hS D hD mean hmean J hcompact
    (mul_pos (mul_pos hK hC) hK) hAll hrigid
  refine ⟨K * B * K, mul_pos (mul_pos hK hB) hK, ?_⟩
  intro p hp j h₀
  obtain ⟨_, hPush, _, _, hDcomp⟩ := hTransport p hp j
  calc
    _ ≤ K * ‖j‖ := hPush
    _ ≤ K * (B * ‖D p j‖) := mul_le_mul_of_nonneg_left (hbound p hp j h₀) hK.le
    _ ≤ K * (B * (K * ‖strainProjection (unitSlab (h p) 1) (transport p j)‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDcomp hB.le) hK.le
    _ = _ := by ring

end DropFormation.Manuscript.AppA.Lemma02SlabOrthogonal
