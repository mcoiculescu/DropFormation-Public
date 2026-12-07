import DropFormation.Manuscript.AppA.Lemma05WeakApprox
import DropFormation.Manuscript.AppA.Lemma05LittleHolderLocal

/-! Quantitative regularity of the smooth approximating mixed Stokes solutions. -/

namespace DropFormation.Manuscript.AppA.Lemma05WeakApproxSmoothEstimate

open Filter MeasureTheory Metric Set
open Lemma05Statement Lemma05WeakApprox
open scoped ContDiff ENNReal

noncomputable section

private lemma l2Norm_le_of_ae_eq_on_subset {F : Type*} [NormedAddCommGroup F]
    {S Q : Set Cartesian} (hSQ : S ⊆ Q) {w v : Cartesian → F}
    (hEq : v =ᵐ[volume.restrict S] w) (hw : MemLp w 2 (volume.restrict Q)) :
    l2Norm S v ≤ l2Norm Q w := by
  unfold l2Norm
  rw [eLpNorm_congr_ae hEq]
  exact ENNReal.toReal_mono hw.2.ne (eLpNorm_mono_measure w (Measure.restrict_mono hSQ le_rfl))

/-- Apply the curved a priori estimate to a solution with smooth graph and
data. The radius and estimate depend only on the indicated graph budget and
radii. The qualitative regularity budgets do not enter the bound. -/
theorem smooth_weak_boundary_holder_of_inputs
    (hSmooth : SmoothCapRegularityInput) (hApriori : CurvedAprioriBoundaryHolderInput)
    (η β : ℝ) (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (k : ℕ) (r R K : ℝ) (hr : 0 < r) (hrR : r < R) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (U : Set Cartesian) (a : Transverse → ℝ)
        (χ : BoundaryChart U 0 R (max 2 (k + 1)) β K)
        (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
        (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
        (b : Cartesian → Cartesian) (Bf BΦ Bd Bb : ℝ),
        χ.e = LinearIsometryEquiv.refl ℝ Cartesian → χ.a = a →
        ContDiff ℝ ∞ a →
        LocalWeakSolution η (U ∩ ball 0 R) (ball 0 R) χ.wallPairing u G p f Φ d b →
        ContDiffOn ℝ ∞ f (ball 0 R) →
        ContDiffOn ℝ ∞ Φ (ball 0 R) →
        ContDiffOn ℝ ∞ d (ball 0 R) →
        ContDiffOn ℝ ∞ b (ball 0 R) →
        ForceBound (U ∩ ball 0 R) β f Bf k →
        HolderData (U ∩ ball 0 R) Φ k β BΦ →
        HolderData (U ∩ ball 0 R) d k β Bd →
        (LocalChart.boundary χ).TractionData b k β Bb →
        ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ) (Bu Bp : ℝ),
          ur =ᵐ[volume.restrict (U ∩ ball 0 r)] u ∧
          pr =ᵐ[volume.restrict (U ∩ ball 0 r)] p ∧
          HolderData (U ∩ ball 0 r) ur (k + 1) β Bu ∧
          HolderData (U ∩ ball 0 r) pr k β Bp ∧
          Bu + Bp ≤ C * (Bf + BΦ + Bd + Bb + l2Norm (U ∩ ball 0 R) u + l2Norm (U ∩ ball 0 R) p) := by
  let s := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  obtain ⟨C, hC, hEstimate⟩ := hApriori η β hη hβ₀ hβ₁ k r s K hr hrs hK
  refine ⟨C, hC, ?_⟩
  intro U a χ u G p f Φ d b Bf BΦ Bd Bb he ha haSmooth hSol hfSmooth hΦSmooth hdSmooth hbSmooth hf hΦ hd hb
  let χs := Lemma05LittleHolderLocal.restrictBoundaryChart χ hsR.le
  let Q := U ∩ ball (0 : Cartesian) R
  let Qs := U ∩ ball (0 : Cartesian) s
  have hQsQ : Qs ⊆ Q := inter_subset_inter_right U (ball_subset_ball hsR.le)
  have hQrQs : U ∩ ball (0 : Cartesian) r ⊆ Qs :=
    inter_subset_inter_right U (ball_subset_ball hrs.le)
  have hQ_dom : Q = {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2} := by
    change U ∩ ball (0 : Cartesian) R = _
    rw [χ.domain, he, ha]
    simp
  have hQs_dom : Qs = {y : Cartesian | y ∈ ball 0 s ∧ a (Lemma05Statement.horizontal y) < y 2} := by
    change U ∩ ball (0 : Cartesian) s = _
    rw [χs.domain]
    simp [χs, Lemma05LittleHolderLocal.restrictBoundaryChart, he, ha]
  have hGraph : χ.graphPoint = normGraphPoint a := by
    funext w
    rw [BoundaryChart.graphPoint, he, ha, zero_add]
    rfl
  have hWall : χ.wallPairing = normWallPairing a R := by
    unfold BoundaryChart.wallPairing BoundaryChart.wallPatch BoundaryChart.areaDensity
    simp only [hGraph, ha]
    rfl
  have hSol_norm : LocalWeakSolution η
      {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
      (ball 0 R) (normWallPairing a R) u G p f Φ d b := by
    rwa [← hQ_dom, ← hWall]
  obtain ⟨ur, pr, Bu₀, Bp₀, hu, hp, hHU, hHP⟩ :=
    hSmooth hη (hr.trans hrR) haSmooth hSol_norm hfSmooth hΦSmooth hdSmooth hbSmooth k β hβ₀ hβ₁
      (hr.trans hrs) hsR
  rw [← hQs_dom] at hu hp hHU hHP
  have hSol_s := Lemma05LittleHolderLocal.localWeakSolution_restrictBoundaryChart hsR.le χ
    (localWeakSolution_of_ae_eq_holder hsR.le χ hSol hu hp hHU)
  have hQsOpen : IsOpen Qs := Lemma05LittleHolderLocal.isOpen_boundaryChart χs
  have hb' : (LocalChart.boundary χs).TractionData b k β Bb := by
    exact Lemma05CurvedFlattening.holderData_restrict
      (Lemma05LittleHolderLocal.isOpen_wallPatch χs)
      (Lemma05LittleHolderLocal.restrictBoundaryChart_wallPatch_subset χ hsR.le) hb
  obtain ⟨Bu, Bp, hU, hP, hB⟩ :=
    hEstimate U 0 χs ur pr f Φ d b Bf BΦ Bd Bb Bu₀ Bp₀ hSol_s hHU hHP
      (Lemma05LittleHolderLocal.forceBound_restrict hQsOpen hQsQ hf)
      (Lemma05CurvedFlattening.holderData_restrict hQsOpen hQsQ hΦ)
      (Lemma05CurvedFlattening.holderData_restrict hQsOpen hQsQ hd) hb'
  refine ⟨ur, pr, Bu, Bp, ae_restrict_of_ae_restrict_of_subset hQrQs hu,
    ae_restrict_of_ae_restrict_of_subset hQrQs hp, hU, hP, hB.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC
  have hU_le := l2Norm_le_of_ae_eq_on_subset hQsQ hu hSol.velocity_memLp
  have hP_le := l2Norm_le_of_ae_eq_on_subset hQsQ hp hSol.pressure_memLp
  linarith

end

end DropFormation.Manuscript.AppA.Lemma05WeakApproxSmoothEstimate
