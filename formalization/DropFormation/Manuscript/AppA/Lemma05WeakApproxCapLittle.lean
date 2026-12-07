import DropFormation.Manuscript.AppA.Lemma05WeakApproxCapSequence
import DropFormation.Manuscript.AppA.Lemma05CurvedApriori

/-! Little Hölder regularity of the common flat smooth-cap representatives. -/

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

open Filter Function MeasureTheory Metric Set
open Lemma05Statement Lemma05NormalShear
open scoped ContDiff ENNReal Topology

noncomputable section

/-- The flat representatives of the smooth cap solves are little Hölder on the
common half-ball. The higher-order estimates can have separate budgets for
individual approximants since the original Hölder bounds stay fixed. -/
theorem NormalizedWallCapSequence.eventually_little_of_flat_rep
    {η β : ℝ} {k : ℕ} {R r_flat : ℝ}
    {a : Transverse → ℝ} {w : Transverse} {B : ℝ}
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
    (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (cap : NormalizedWallCapSequence η β k R r_flat B a w u p) :
    ∀ᶠ n in atTop, ∀ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ),
      ur =ᵐ[volume.restrict (flatCapPatch r_flat)] (fun x => cap.u_n n (x + cap.z₀)) →
      pr =ᵐ[volume.restrict (flatCapPatch r_flat)] (fun x => cap.p_n n (x + cap.z₀)) →
      ∀ {Bu Bp : ℝ}, HolderData (flatCapPatch r_flat) ur (k + 1) β Bu →
        HolderData (flatCapPatch r_flat) pr k β Bp →
        LittleData (flatCapPatch r_flat) ur (k + 1) β ∧
        LittleData (flatCapPatch r_flat) pr k β := by
  let S := flatCapPatch r_flat
  have hS : IsOpen S := Lemma05HalfSpaceTraction.isOpen_halfSpace.inter isOpen_ball
  have hSBound : Bornology.IsBounded S := isBounded_ball.subset inter_subset_right
  have hSConv : Convex ℝ S := Lemma05CurvedFlattening.convex_flatQ r_flat
  have hWallMap : ContDiff ℝ ∞ (fun y : Cartesian => Lemma05Statement.horizontal y + w) := by
    simpa only [Lemma05CurvedFlattening.horizontalCLM_apply] using
      (Lemma05CurvedFlattening.horizontalCLM.contDiff.add
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Cartesian => w)))
  filter_upwards [cap.physical_weak] with n hSol
  intro ur pr hUae hPae Bu Bp hU hP
  let aₙ := cap.a_n n
  let T := recenteredWallUnshear aₙ w
  let φ := recenteredWallShear aₙ w cap.z₀
  let Q := recenteredWallPatch aₙ w cap.r_est
  have haₙ : ContDiff ℝ ∞ aₙ := cap.graph_smooth n
  have ha₁ : ContDiff ℝ ∞ (recenteredWallGraph aₙ w) :=
    (haₙ.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have hT : ContDiff ℝ ∞ T :=
    (Lemma05NormalShear.contDiff_unshear haₙ).comp (contDiff_id.add contDiff_const)
  have hφ : ContDiff ℝ ∞ φ :=
    ((Lemma05NormalShear.contDiff_shear haₙ).comp
      (contDiff_id.add contDiff_const)).sub contDiff_const
  have hFit : MapsTo φ S Q := cap.flat_fits_physical n
  obtain ⟨uHigh, pHigh, BuHigh, BpHigh, hUaeHigh, hPaeHigh, hUHigh, hPHigh⟩ :=
    smoothCapRegularity_input hη cap.r_sm_pos ha₁ hSol
      (((cap.force_smooth n).comp hT).contDiffOn) (((cap.flux_smooth n).comp hT).contDiffOn)
      (((cap.div_smooth n).comp hT).contDiffOn) (((cap.wall_smooth n).comp hWallMap).contDiffOn)
      (k + 1) β hβ₀ hβ₁ cap.r_est_pos cap.r_est_lt
  obtain ⟨Kφ, hKφ, hφData⟩ :=
    holderData_of_contDiff hS hSBound hSConv hφ (k + 1 + 1) hβ₀.le hβ₁.le
  have hφDataU : HolderData S φ (max 1 (k + 1 + 1)) β Kφ := by
    rw [max_eq_right (by omega : 1 ≤ k + 1 + 1)]
    exact hφData
  have hφDataP : HolderData S φ (max 1 (k + 1)) β (4 * Kφ) :=
    Lemma05CurvedFlattening.holderData_ofLe_convex hSConv (by omega) hβ₀.le hβ₁.le hφData
  obtain ⟨Cu, _hCu, hCompU⟩ := Lemma05CurvedFlattening.holderData_comp
    (E := Cartesian) (V := Cartesian) (k + 1 + 1) β Kφ hβ₀.le hβ₁.le hKφ
  obtain ⟨Cp, _hCp, hCompP⟩ := Lemma05CurvedFlattening.holderData_comp
    (E := Cartesian) (V := Cartesian) (k + 1) β (4 * Kφ) hβ₀.le hβ₁.le (by positivity)
  have hUFlat : HolderData S (uHigh ∘ φ) (k + 1 + 1) β (Cu * BuHigh) :=
    hCompU hSConv hFit hφDataU hUHigh
  have hPFlat : HolderData S (pHigh ∘ φ) (k + 1) β (Cp * BpHigh) :=
    hCompP hSConv hFit hφDataP hPHigh
  have hShearMP : MeasurePreserving (shear aₙ) (volume : Measure Cartesian) volume := by
    have hImage : unshear (-aₙ) '' (univ : Set Cartesian) = univ :=
      Set.eq_univ_of_forall fun y => ⟨shear (-aₙ) y, mem_univ _, unshear_shear _ _⟩
    have hEq : unshear (-aₙ) = shear aₙ := by
      funext x
      simp [unshear, shear, sub_eq_add_neg]
    have hMeasure := measurePreserving_unshear_restrict_image haₙ.continuous.neg (univ : Set Cartesian)
    rw [hImage, hEq] at hMeasure
    simpa only [Measure.restrict_univ] using hMeasure
  have hMP : MeasurePreserving φ (volume : Measure Cartesian) volume := by
    have hCompose := (measurePreserving_add_right volume (-normGraphPoint aₙ w)).comp
      (hShearMP.comp (measurePreserving_add_right volume cap.z₀))
    convert hCompose using 1
    funext x
    change shear aₙ (x + cap.z₀) - normGraphPoint aₙ w =
      shear aₙ (x + cap.z₀) + -normGraphPoint aₙ w
    rw [sub_eq_add_neg]
  have hQMP := hMP.quasiMeasurePreserving.restrict hFit
  have hInv (x : Cartesian) : T (φ x) = x + cap.z₀ := by
    simp only [T, φ, recenteredWallUnshear, recenteredWallShear, sub_add_cancel, unshear_shear]
  have hUPull : uHigh ∘ φ =ᵐ[volume.restrict S] (fun x => cap.u_n n (x + cap.z₀)) := by
    refine (hQMP.ae_eq_comp hUaeHigh).mono ?_
    intro x hx
    change uHigh (φ x) = cap.u_n n (T (φ x)) at hx
    simpa only [Function.comp_apply, hInv] using hx
  have hPPull : pHigh ∘ φ =ᵐ[volume.restrict S] (fun x => cap.p_n n (x + cap.z₀)) := by
    refine (hQMP.ae_eq_comp hPaeHigh).mono ?_
    intro x hx
    change pHigh (φ x) = cap.p_n n (T (φ x)) at hx
    simpa only [Function.comp_apply, hInv] using hx
  exact ⟨Lemma05CurvedApriori.littleData_of_holder_succ_ae_eq hS hSConv hβ₁ hUFlat hU
      (hUPull.trans hUae.symm),
    Lemma05CurvedApriori.littleData_of_holder_succ_ae_eq hS hSConv hβ₁ hPFlat hP
      (hPPull.trans hPae.symm)⟩

/-- Choose the existing flat representatives with their Hölder budgets and
little Hölder regularity on the same common half-ball. -/
theorem NormalizedWallCapSequence.eventually_flat_rep_little
    {η β : ℝ} {k : ℕ} {R r_flat : ℝ}
    {a : Transverse → ℝ} {w : Transverse} {B : ℝ}
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
    (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (cap : NormalizedWallCapSequence η β k R r_flat B a w u p) :
    ∀ᶠ n in atTop, ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ),
      ur =ᵐ[volume.restrict (flatCapPatch r_flat)] (fun x => cap.u_n n (x + cap.z₀)) ∧
      pr =ᵐ[volume.restrict (flatCapPatch r_flat)] (fun x => cap.p_n n (x + cap.z₀)) ∧
      HolderData (flatCapPatch r_flat) ur (k + 1) β B ∧
      LittleData (flatCapPatch r_flat) ur (k + 1) β ∧
      HolderData (flatCapPatch r_flat) pr k β B ∧
      LittleData (flatCapPatch r_flat) pr k β := by
  filter_upwards [cap.flat_rep, cap.eventually_little_of_flat_rep hη hβ₀ hβ₁] with n hn hLittle
  obtain ⟨ur, pr, hUae, hPae, hU, hP⟩ := hn
  obtain ⟨hULittle, hPLittle⟩ := hLittle ur pr hUae hPae hU hP
  exact ⟨ur, pr, hUae, hPae, hU, hULittle, hP, hPLittle⟩

end

end DropFormation.Manuscript.AppA.Lemma05WeakApprox
