import DropFormation.Manuscript.AppA.Lemma05LittleHolderLocal
import DropFormation.Manuscript.AppA.Lemma05WeakApproxGlue

/-! Quantitative assembly of the weak Hölder estimate over boundary and interior patches. -/

namespace DropFormation.Manuscript.AppA.Lemma05WeakApproxAssembly

open Filter MeasureTheory Metric Set
open Lemma05Statement Lemma05WeakApprox Lemma05WeakApproxGlue
open Lemma05LittleHolderLocal (BoundaryWeakApproxInput)
open scoped ENNReal

noncomputable section

/-- The wall-centered estimate uses a common radius and constant at all wall
points with a fixed radial margin. -/
def WallPatchWeakHolderInput : Prop :=
  ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 →
    ∀ (k : ℕ) (r_mid R K : ℝ), 0 < r_mid → r_mid < R → 0 ≤ K →
      ∃ r_sub C : ℝ, 0 < r_sub ∧ 0 ≤ C ∧
        ∀ (U : Set Cartesian) (c : Cartesian) (χ : BoundaryChart U c R (max 2 (k + 1)) β K)
          (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
          (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
          (b : Cartesian → Cartesian) (Bf BΦ Bd Bb : ℝ),
          LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u G p f Φ d b →
          ForceBound (U ∩ ball c R) β f Bf k →
          HolderData (U ∩ ball c R) Φ k β BΦ →
          HolderData (U ∩ ball c R) d k β Bd →
          (LocalChart.boundary χ).TractionData b k β Bb →
          ∀ w ∈ χ.wallPatch, χ.graphPoint w ∈ closedBall c r_mid →
          let Vw := (U ∩ ball c R) ∩ ball (χ.graphPoint w) r_sub
          let B := C * (Bf + BΦ + Bd + Bb +
            l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p)
          ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ),
            ur =ᵐ[volume.restrict Vw] u ∧ pr =ᵐ[volume.restrict Vw] p ∧
            HolderData Vw ur (k + 1) β B ∧ HolderData Vw pr k β B

private lemma l2Norm_le_of_subset {F : Type*} [NormedAddCommGroup F]
    {S Q : Set Cartesian} (hSQ : S ⊆ Q) {w : Cartesian → F}
    (hw : MemLp w 2 (volume.restrict Q)) :
    l2Norm S w ≤ l2Norm Q w :=
  ENNReal.toReal_mono hw.2.ne (eLpNorm_mono_measure w (Measure.restrict_mono hSQ le_rfl))

theorem interiorWeakHolder_input : InteriorWeakHolderInput := by
  intro η β hη hβ₀ hβ₁ k r R hr hrR
  obtain ⟨C, hC, hInterior⟩ :=
    Lemma05InteriorSchauder.localStatement_interior η β hη hβ₀ hβ₁ k r R 0 hr hrR
  refine ⟨C, hC, ?_⟩
  intro c u G p f Φ d b Bf BΦ Bd hSol hf hΦ hd
  have hBall : ball c R ⊆ ball c R := Subset.rfl
  let χ : LocalChart (ball c R) c R (max 2 (k + 1)) β 0 := .interior hBall
  have hOuter : ball c R ∩ ball c R = ball c R := inter_self _
  have hInner : ball c R ∩ ball c r = ball c r :=
    inter_eq_right.mpr (ball_subset_ball hrR.le)
  have hSol' : LocalWeakSolution η (ball c R ∩ ball c R) (ball c R) χ.wallPairing
      u G p f Φ d b := by rwa [hOuter]
  have hf' : ForceBound (ball c R ∩ ball c R) β f Bf k := by rwa [hOuter]
  have hΦ' : HolderData (ball c R ∩ ball c R) Φ k β BΦ := by rwa [hOuter]
  have hd' : HolderData (ball c R ∩ ball c R) d k β Bd := by rwa [hOuter]
  have hb : χ.TractionData b k β 0 := le_rfl
  obtain ⟨ur, pr, Bu, Bp, hU, hP, hHU, hHP, hBudget, _⟩ :=
    hInterior (ball c R) c hBall u G p f Φ d b Bf BΦ Bd 0 hSol' hf' hΦ' hd' hb
  rw [hInner] at hU hP hHU hHP
  rw [hOuter, add_zero] at hBudget
  exact ⟨ur, pr, Bu, Bp, hU, hP, hHU, hHP, hBudget⟩

/-- Cover a smaller chart by uniform interior balls and wall-centered patches,
then glue the weak representatives and identify their classical gradients. -/
theorem weak_approx_boundary_holder_of_wallPatches
    (hWall : WallPatchWeakHolderInput) (hInterior : InteriorWeakHolderInput) :
    BoundaryWeakApproxInput := by
  intro η β hη hβ₀ hβ₁ k r R K hr hrR hK
  let r_mid : ℝ := (r + R) / 2
  have hrMid : r < r_mid := by dsimp [r_mid]; linarith
  have hMidR : r_mid < R := by dsimp [r_mid]; linarith
  obtain ⟨r_sub, C_wall, hr_sub, hCWall, hWallPatch⟩ :=
    hWall η β hη hβ₀ hβ₁ k r_mid R K (hr.trans hrMid) hMidR hK
  obtain ⟨ρ, hρ, hCover⟩ :=
    Lemma05CurvedApriori.exists_uniform_boundary_or_interior_ball hrMid hMidR hr_sub
  have hρ2 : ρ < 2 * ρ := by linarith
  obtain ⟨C_int, hCInt, hInteriorPatch⟩ := hInterior η β hη hβ₀ hβ₁ k ρ (2 * ρ) hρ hρ2
  let C_loc := max C_wall C_int
  have hC_loc : 0 ≤ C_loc := hCWall.trans (le_max_left _ _)
  let Cu := Lemma05CurvedApriori.glueUniformHolderConst (k + 1) β ρ
  let Cp := Lemma05CurvedApriori.glueUniformHolderConst k β ρ
  let C := (Cu + Cp) * C_loc
  have hCu : 0 ≤ Cu := Lemma05CurvedApriori.glueUniformHolderConst_nonneg (k + 1) β ρ
  have hCp : 0 ≤ Cp := Lemma05CurvedApriori.glueUniformHolderConst_nonneg k β ρ
  refine ⟨C, mul_nonneg (add_nonneg hCu hCp) hC_loc, ?_⟩
  intro U c χ u G p f Φ d b Bf BΦ Bd Bb hSol hf hΦ hd hb
  have hBf : 0 ≤ Bf := by
    cases k with
    | zero => exact hf.1
    | succ _ => exact Lemma05LittleHolderLocal.holderBudget_nonneg hf.choose_spec
  have hBΦ : 0 ≤ BΦ := Lemma05LittleHolderLocal.holderBudget_nonneg hΦ.choose_spec
  have hBd : 0 ≤ Bd := Lemma05LittleHolderLocal.holderBudget_nonneg hd.choose_spec
  have hbData : HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb := hb
  have hBb : 0 ≤ Bb := Lemma05LittleHolderLocal.holderBudget_nonneg hbData.choose_spec
  let Q := U ∩ ball c R
  let V := U ∩ ball c r
  let D := Bf + BΦ + Bd + Bb + l2Norm Q u + l2Norm Q p
  have hD : 0 ≤ D := by
    have huL2 : 0 ≤ l2Norm Q u := ENNReal.toReal_nonneg
    have hpL2 : 0 ≤ l2Norm Q p := ENNReal.toReal_nonneg
    dsimp [D]
    positivity
  let B := C_loc * D
  have hB : 0 ≤ B := mul_nonneg hC_loc hD
  have hVOpen : IsOpen V := isOpen_boundaryChart (restrictBoundaryChart χ hrR.le)
  have hVBound : Bornology.IsBounded V := isBounded_ball.subset inter_subset_right
  have hVQ : V ⊆ Q := inter_subset_inter_right U (ball_subset_ball hrR.le)
  have hLoc : ∀ x ∈ V, ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ),
      ur =ᵐ[volume.restrict (V ∩ ball x ρ)] u ∧
      pr =ᵐ[volume.restrict (V ∩ ball x ρ)] p ∧
      HolderData (V ∩ ball x ρ) ur (k + 1) β B ∧
      HolderData (V ∩ ball x ρ) pr k β B := by
    intro x hxV
    have hLocOpen : IsOpen (V ∩ ball x ρ) := hVOpen.inter isOpen_ball
    rcases hCover χ hxV with hInt | ⟨w, hw, hwMid, hNear⟩
    · obtain ⟨ur, pr, Bu, Bp, hu, hp, hHU, hHP, hBounds⟩ :=
        hInteriorPatch x u G p f Φ d b Bf BΦ Bd
          (Lemma05CurvedApriori.localWeakSolution_boundary_restrict_interiorBall χ hInt hSol)
          (Lemma05LittleHolderLocal.forceBound_restrict isOpen_ball hInt hf)
          (Lemma05CurvedFlattening.holderData_restrict isOpen_ball hInt hΦ)
          (Lemma05CurvedFlattening.holderData_restrict isOpen_ball hInt hd)
      have hBu : 0 ≤ Bu := Lemma05LittleHolderLocal.holderBudget_nonneg hHU.choose_spec
      have hBp : 0 ≤ Bp := Lemma05LittleHolderLocal.holderBudget_nonneg hHP.choose_spec
      have hDu := l2Norm_le_of_subset hInt hSol.velocity_memLp
      have hDp := l2Norm_le_of_subset hInt hSol.pressure_memLp
      have hD_int : Bf + BΦ + Bd + l2Norm (ball x (2 * ρ)) u + l2Norm (ball x (2 * ρ)) p ≤ D := by
        dsimp only [D]
        linarith
      have hB_int : Bu + Bp ≤ B :=
        hBounds.trans ((mul_le_mul_of_nonneg_left hD_int hCInt).trans
          (mul_le_mul_of_nonneg_right (le_max_right C_wall C_int) hD))
      exact ⟨ur, pr,
        ae_restrict_of_ae_restrict_of_subset inter_subset_right hu,
        ae_restrict_of_ae_restrict_of_subset inter_subset_right hp,
        Lemma05CurvedFlattening.holderData_mono
          (Lemma05CurvedFlattening.holderData_restrict hLocOpen inter_subset_right hHU) (by linarith),
        Lemma05CurvedFlattening.holderData_mono
          (Lemma05CurvedFlattening.holderData_restrict hLocOpen inter_subset_right hHP) (by linarith)⟩
    · obtain ⟨ur, pr, hu, hp, hHU, hHP⟩ :=
        hWallPatch U c χ u G p f Φ d b Bf BΦ Bd Bb hSol hf hΦ hd hb w hw hwMid
      have hSub : V ∩ ball x ρ ⊆ Q ∩ ball (χ.graphPoint w) r_sub :=
        fun y hy => ⟨hVQ hy.1, hNear hy.2⟩
      have hB_wall : C_wall * D ≤ B := mul_le_mul_of_nonneg_right (le_max_left _ _) hD
      exact ⟨ur, pr,
        ae_restrict_of_ae_restrict_of_subset hSub hu, ae_restrict_of_ae_restrict_of_subset hSub hp,
        Lemma05CurvedFlattening.holderData_mono
          (Lemma05CurvedFlattening.holderData_restrict hLocOpen hSub hHU) hB_wall,
        Lemma05CurvedFlattening.holderData_mono
          (Lemma05CurvedFlattening.holderData_restrict hLocOpen hSub hHP) hB_wall⟩
  have hLocU (x : Cartesian) (hx : x ∈ V) :
      ∃ ur : Cartesian → Cartesian, ur =ᵐ[volume.restrict (V ∩ ball x ρ)] u ∧
        HolderData (V ∩ ball x ρ) ur (k + 1) β B := by
    obtain ⟨ur, _, hU, _, hHU, _⟩ := hLoc x hx
    exact ⟨ur, hU, hHU⟩
  have hLocP (x : Cartesian) (hx : x ∈ V) :
      ∃ pr : Cartesian → ℝ, pr =ᵐ[volume.restrict (V ∩ ball x ρ)] p ∧
        HolderData (V ∩ ball x ρ) pr k β B := by
    obtain ⟨_, pr, _, hP, _, hHP⟩ := hLoc x hx
    exact ⟨pr, hP, hHP⟩
  obtain ⟨ur, hur, hHU⟩ := glue_uniform_ball_holderData_of_ae_eq hVOpen hVBound hρ hβ₀.le hB u hLocU
  obtain ⟨pr, hpr, hHP⟩ := glue_uniform_ball_holderData_of_ae_eq hVOpen hVBound hρ hβ₀.le hB p hLocP
  refine ⟨ur, pr, Cu * B, Cp * B, hur, hpr, hHU, hHP, ?_,
    localWeakSolution_of_ae_eq_holder hrR.le χ hSol hur hpr hHU⟩
  change Cu * (C_loc * D) + Cp * (C_loc * D) ≤ ((Cu + Cp) * C_loc) * D
  ring_nf
  exact le_rfl

end

end DropFormation.Manuscript.AppA.Lemma05WeakApproxAssembly
