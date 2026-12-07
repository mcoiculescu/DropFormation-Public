import DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationCylinder
import DropFormation.Manuscript.AppB.Lemma01CompactHeight
import DropFormation.Manuscript.AppB.Lemma01KornCompactFamily
import DropFormation.Manuscript.AppB.Lemma01ProfileHolder

/-!
# Uniform mean-zero Korn inequality on the local slab

The height and slope are packed into a compact parameter family. The first
Korn bound applies on the smooth profiles, and the physical rigid-velocity
kernel is determined on all of their positive C¹ limits.
-/

namespace DropFormation.Manuscript.AppB.Lemma01GeneralSlabKorn

open Filter MeasureTheory Set
open AppA.Lemma02FixedDomainCompactDilationCylinder AppA.Lemma02RigidOrthogonality
open AppA.Lemma02SlabFirstKorn AppA.Lemma02SlabSymmetry AppA.Lemma02WeakH1Closed
open AppA.Lemma02ZeroTrace AppA.Lemma03LocalMollify AppA.Lemma03PhysicalH1
open Lemma01CompactHeight Lemma01GraphSlabInverse Lemma01KornChartJets Lemma01KornChartOperators
open Lemma01KornCompactFamily Lemma01ProfileHolder ScreenedPressureSlab
open scoped Topology

private theorem unitSlab_eq_of_eqOn {h g : ℝ → ℝ} (heq : EqOn h g (Ioo (-1) 1)) :
    unitSlab h 1 = unitSlab g 1 := by
  ext x
  change (|x 2| < 1 ∧ ‖transversePart x‖ < h (x 2)) ↔ (|x 2| < 1 ∧ ‖transversePart x‖ < g (x 2))
  constructor <;> rintro ⟨hx, hrad⟩
  · exact ⟨hx, (heq (abs_lt.mp hx)) ▸ hrad⟩
  · exact ⟨hx, (heq (abs_lt.mp hx)).symm ▸ hrad⟩

private theorem slabSymmetric_iff_of_eq {h g : ℝ → ℝ} {u : Cartesian → Cartesian}
    (heq : unitSlab h 1 = unitSlab g 1) : SlabSymmetric h 1 u ↔ SlabSymmetric g 1 u := by
  unfold SlabSymmetric
  rw [heq]

private noncomputable def recoveredSlab {K : ℝ} (q : HeightJet) (hq : q ∈ closure (heightJetFamily K)) :
    SlabHeight K :=
  ⟨liftHeight q, contDiff_liftHeight hq, liftHeight_pos hq,
    fun _ hz => (liftHeight_bounds hq hz).1, fun _ hz => (liftHeight_bounds hq hz).2⟩

set_option maxHeartbeats 1250000 in
/-- The common bound depends on the profile derivative bounds and holds on the actual unit slabs. -/
theorem exists_uniform_meanZeroKorn_for_smoothProfiles (K : ℝ) (hK : 0 ≤ K) :
    ∃ B > 0, ∀ {h : ℝ → ℝ}, HeightClass K h → ∀ j : VelocityJets (unitSlab h 1),
      SlabSymmetric h 1 j.val.1 → (∫ x in unitSlab h 1, j.val.1 x 2) = 0 →
      ‖j.val.1‖ + ‖j.val.2‖ ≤ B * ‖strainProjection (unitSlab h 1) j‖ := by
  let P := closure (heightJetFamily K)
  let T : Set P := Subtype.val ⁻¹' heightJetFamily K
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_closure_heightJetFamily hK)
  let p (q : P) := recoveredSlab q.val q.property
  have hImage : (Subtype.val : P → HeightJet) '' T = heightJetFamily K := by
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hq
      exact ⟨⟨q, subset_closure hq⟩, hq, rfl⟩
  have hDense : closure T = univ := by
    apply eq_univ_of_forall
    intro q
    apply closure_subtype.mpr
    simpa only [hImage] using q.property
  have hCoeff (q r : P) {x : Cartesian} (hx : x ∈ referenceSlab) :
      ‖inverseCoefficient (p r) x - inverseCoefficient (p q) x‖ ≤ (4 + 2 * K) * dist r q ∧
      ‖axialWeight (p r) x - axialWeight (p q) x‖ ≤ 3 * dist r q := by
    have hDiff (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) := liftHeight_sub_le_dist r.property q.property hz
    have h := Lemma01KornChartCoefficients.radialKornCoefficients_difference_bound
      (p r).heightBounds (p q).heightBounds (p q).slopeBound
      (fun z hz => (hDiff z hz).1) (fun z hz => (hDiff z hz).2) hx
    have h1 : ‖inverseCoefficient (p r) x - inverseCoefficient (p q) x‖ ≤ (4 + 2 * K) * dist r q := by
      have h1' := h.1.trans_eq (show (2 + 2 * K) * dist r.val q.val + 2 * dist r.val q.val =
        (4 + 2 * K) * dist r.val q.val by ring)
      simpa only [inverseCoefficient, ← Subtype.dist_eq r q] using h1'
    exact ⟨h1, by simpa only [axialWeight, Real.norm_eq_abs, ← Subtype.dist_eq r q] using h.2⟩
  have hCoeffPos : 0 < 4 + 2 * K := by linarith only [hK]
  have hInv : ∀ q ∈ (univ : Set P), ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[univ] q,
      ∀ᵐ x ∂volume.restrict referenceSlab, ‖inverseCoefficient (p r) x - inverseCoefficient (p q) x‖ ≤ ε := by
    intro q _ ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds q (div_pos hε hCoeffPos))] with r hr
    filter_upwards [ae_restrict_mem isOpen_referenceSlab.measurableSet] with x hx
    have hDist := (lt_div_iff₀ hCoeffPos).mp (Metric.mem_ball.mp hr)
    rw [mul_comm] at hDist
    exact (hCoeff q r hx).1.trans hDist.le
  have hJac : ∀ q ∈ (univ : Set P), ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[univ] q,
      ∀ᵐ x ∂volume.restrict referenceSlab, ‖axialWeight (p r) x - axialWeight (p q) x‖ ≤ ε := by
    intro q _ ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds q (div_pos hε (by norm_num : (0 : ℝ) < 3)))] with r hr
    filter_upwards [ae_restrict_mem isOpen_referenceSlab.measurableSet] with x hx
    exact (hCoeff q r hx).2.trans (by linarith only [Metric.mem_ball.mp hr])
  have hCompact : IsCompactOperator (velocityProjection referenceSlab) :=
    isCompactOperator_unitCylinder_valueProjection (F := Cartesian)
  obtain ⟨C, hC, hFirst⟩ := exists_uniform_firstKorn_graphSlab K hK
  have hFirstOn : ∀ q ∈ T, ∀ j : VelocityJets (p q).slab,
      ‖j.val.1‖ + ‖j.val.2‖ ≤ C * (‖strainProjection (p q).slab j‖ + ‖j.val.1‖) := by
    intro q hq
    obtain ⟨h, hh, hEq⟩ := hq
    have hSlab : (p q).slab = unitSlab h 1 := by
      apply unitSlab_eq_of_eqOn
      intro z hz
      change liftHeight q.val z = h z
      rw [hEq]
      exact (liftHeight_heightJet_eq hh (Ioo_subset_Icc_self hz)).1
    rw [hSlab]
    intro j
    have hResult := hFirst hh.1 hh.2.1 (fun z hz => (hh.2.2 z (Ioo_subset_Icc_self hz)).1)
      (fun z hz => (hh.2.2 z (Ioo_subset_Icc_self hz)).2.1)
      (fun z hz => (hh.2.2 z (Ioo_subset_Icc_self hz)).2.2) j.property (Lp.memLp j.val.1) (Lp.memLp j.val.2)
    simp only [Lp.toLp_coeFn] at hResult
    exact hResult
  have hR : 1 ≤ 2 + 3 * K := by linarith only [hK]
  obtain ⟨B, hB, hBound⟩ := exists_uniform_chartFamily_Korn isCompact_univ hDense hR p
    (fun q => (p q).chartBounds) hInv hJac hCompact hC hFirstOn
  refine ⟨B, hB, ?_⟩
  intro h hh
  let q : P := ⟨heightJet h hh.1, subset_closure (heightJet_mem_family hh)⟩
  have hEq : (p q).slab = unitSlab h 1 := unitSlab_eq_of_eqOn
    (fun _ hz => (liftHeight_heightJet_eq hh (Ioo_subset_Icc_self hz)).1)
  have hSym (u : Cartesian → Cartesian) : SlabSymmetric (p q).height 1 u ↔ SlabSymmetric h 1 u :=
    slabSymmetric_iff_of_eq hEq
  have hAll := hBound q (mem_univ q)
  rw [hEq] at hAll
  intro j hj hMean
  exact hAll j ((hSym _).mpr hj) hMean

set_option maxHeartbeats 800000 in
/-- The mean-zero symmetric Korn estimate for the closed profile in Lemma B.1. -/
theorem exists_uniform_meanZeroKorn_for_closedProfiles (K : ℝ) (hK : 0 ≤ K) :
    ∃ B > 0, ∀ {h : ℝ → ℝ} {k : ℕ} {β H : ℝ} {M : ℕ → ℝ},
      (J : ClosedPatchJets (Ioo (-1 : ℝ) 1) h k) → 2 ≤ k → J.HolderBound β M H → J.holderNorm β ≤ K →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      ∀ {W : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian},
        WeakDerivative volume (unitSlab h 1) W D → SlabSymmetric h 1 W → (∫ x in unitSlab h 1, W x 2) = 0 →
        ∀ (hW : MemLp W 2 (volume.restrict (unitSlab h 1))) (hD : MemLp D 2 (volume.restrict (unitSlab h 1))),
          ‖hW.toLp W‖ + ‖hD.toLp D‖ ≤ B * ‖strainLp (unitSlab h 1) (hD.toLp D)‖ := by
  obtain ⟨B, hB, hBound⟩ := exists_uniform_meanZeroKorn_for_smoothProfiles K hK
  refine ⟨B, hB, ?_⟩
  intro h k β H M J hk hJ hNorm hHeight
  obtain ⟨hExt, hReg, hPos, _, hSlab, hBounds, hDeriv⟩ := exists_bounded_positive_profileExtension hk hJ hNorm hHeight
  have hh := heightClass_of_interior_bounds hReg hPos hBounds (fun z hz => (hDeriv z hz).1)
    (fun z hz => (hDeriv z hz).2)
  have hSym (u : Cartesian → Cartesian) : SlabSymmetric hExt 1 u ↔ SlabSymmetric h 1 u :=
    slabSymmetric_iff_of_eq hSlab
  have hAll := hBound hh
  rw [hSlab] at hAll
  intro W D hWeak hSymW hMean hW hD
  let j : VelocityJets (unitSlab h 1) := ⟨(hW.toLp W, hD.toLp D),
    weakDerivative_congr hWeak hW.coeFn_toLp.symm hD.coeFn_toLp.symm⟩
  have hOpen : IsOpen (unitSlab h 1) := hSlab ▸ isOpen_unitSlab (fun _ _ => hReg.continuous.continuousAt)
  have hSymJ : SlabSymmetric h 1 j.val.1 := slabSymmetric_congr hOpen.measurableSet hW.coeFn_toLp.symm hSymW
  have hMeanJ : (∫ x in unitSlab h 1, j.val.1 x 2) = 0 :=
    (integral_congr_ae (hW.coeFn_toLp.mono fun _ hx => congrArg (fun v : Cartesian => v 2) hx)).trans hMean
  exact hAll j ((hSym _).mpr hSymJ) hMeanJ

end DropFormation.Manuscript.AppB.Lemma01GeneralSlabKorn
