import DropFormation.Manuscript.AppA.Lemma05WeakApproxCapSequence
import DropFormation.Manuscript.AppA.Lemma05CurvedApriori

/-! Pull the limit on the common flat cap back to the physical wall chart. -/

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

open MeasureTheory Metric Set
open Lemma05Statement Lemma05NormalShear Lemma05CurvedFlattening Lemma05ClosedPatchAlgebra
open scoped ContDiff ENNReal Topology

noncomputable section

/-- On a uniformly chosen normalized wall patch, pull the little Hölder flat
limits back to the original velocity and pressure. The flat limits and the
physical fields agree after pulling back their almost-everywhere identities. -/
theorem exists_wallPatch_little_of_flat_limits
    {R r_mid r_flat δ β K : ℝ} (hMidR : r_mid < R) (hFlat : 0 < r_flat)
    (hδ : 0 < δ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hK : 0 ≤ K) (k : ℕ) :
    ∃ r_sub > 0, ∀ {a a_ext : Transverse → ℝ} {z₀ : Cartesian},
      z₀ 2 = 0 → Continuous a_ext →
      HolderData (ball (0 : Transverse) R) a (max 2 (k + 1)) β K →
      LittleData (ball (0 : Transverse) R) a (max 2 (k + 1)) β →
      let w₀ := Lemma05NormalShear.horizontal z₀
      w₀ ∈ closedBall (0 : Transverse) r_mid →
      EqOn a_ext a (closedBall w₀ δ) →
      let Q := {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
      let V := Q ∩ ball (normGraphPoint a w₀) r_sub
      let W := flatCapPatch r_flat
      ∀ {u uFlat : Cartesian → Cartesian} {p pFlat : Cartesian → ℝ} {Bu Bp BuF BpF : ℝ},
      HolderData Q u (k + 1) β Bu → HolderData Q p k β Bp →
      uFlat =ᵐ[volume.restrict W] (fun x => u (shear a_ext (x + z₀))) →
      pFlat =ᵐ[volume.restrict W] (fun x => p (shear a_ext (x + z₀))) →
      HolderData W uFlat (k + 1) β BuF → HolderData W pFlat k β BpF →
      LittleData W uFlat (k + 1) β → LittleData W pFlat k β →
      LittleData V u (k + 1) β ∧ LittleData V p k β := by
  let j := max 2 (k + 1)
  have hj : 1 ≤ j := by dsimp only [j]; omega
  obtain ⟨r₀, Kφ, hr₀, hKφ, hBack⟩ :=
    exists_wallPatch_unshear_holder hMidR hFlat hδ hβ₀.le hβ₁.le hK hj
  let ρ := min r₀ (min δ ((R - r_mid) / 2))
  have hρ : 0 < ρ := lt_min hr₀ (lt_min hδ (half_pos (sub_pos.mpr hMidR)))
  have hρr₀ : ρ ≤ r₀ := min_le_left _ _
  have hρδ : ρ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hρRoom : ρ ≤ (R - r_mid) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ, ?_⟩
  intro a a_ext z₀ hz₀ ha_ext ha hLa w₀ hw₀ hAgree Q V W
    u uFlat p pFlat Bu Bp BuF BpF hu hp hUae hPae hUFlat hPFlat hULittle hPLittle
  let y₀ := normGraphPoint a w₀
  let P := ball y₀ ρ
  let V₀ := Q ∩ ball y₀ r₀
  let φ : Cartesian → Cartesian := fun y => unshear a_ext y - z₀
  obtain ⟨hΦ₀, hMap₀, hMP₀⟩ := hBack hz₀ ha_ext ha hw₀ hAgree
  have hVSub : V ⊆ V₀ := inter_subset_inter_right Q (ball_subset_ball hρr₀)
  have hMap : MapsTo φ V W := fun y hy => hMap₀ (hVSub hy)
  have hVOpen : IsOpen V := hu.choose.isOpen.inter isOpen_ball
  have hVBall : V ⊆ P := inter_subset_right
  have hPConv : Convex ℝ P := convex_ball y₀ ρ
  have hWConv : Convex ℝ W := Lemma05CurvedFlattening.convex_flatQ r_flat
  have hΦ : HolderData P φ j β Kφ :=
    holderData_restrict isOpen_ball (ball_subset_ball hρr₀) hΦ₀
  have hΦCont : Continuous φ :=
    ((continuous_id.sub ((ha_ext.comp Lemma05NormalShear.horizontal.continuous).smul
      continuous_const))).sub continuous_const
  have hNear : ball w₀ ρ ⊆ ball (0 : Transverse) R := by
    intro w hw
    have hwd : dist w w₀ < ρ := mem_ball.mp hw
    have hw₀d : dist w₀ 0 ≤ r_mid := mem_closedBall.mp hw₀
    exact mem_ball.mpr (by linarith [dist_triangle w w₀ 0])
  have hGraphHor : Lemma05NormalShear.horizontal y₀ = w₀ := by
    ext i
    fin_cases i <;> rfl
  have haExtLittle : LittleData (ball (Lemma05NormalShear.horizontal y₀) ρ) a_ext j β := by
    rw [hGraphHor]
    exact littleData_congr
      (fun w hw => (hAgree ((ball_subset_closedBall.trans (closedBall_subset_closedBall hρδ)) hw)).symm)
      (littleData_restrict isOpen_ball hNear hLa)
  have hUnshear := (littleData_normalShears_on_ball hρ hβ₀.le hβ₁ haExtLittle).2
  have hΦLittle : LittleData P φ j β :=
    littleData_congr (fun _ _ => rfl) (littleData_sub hUnshear (littleData_const isOpen_ball z₀ j))
  obtain ⟨J, hJ⟩ := hΦ
  obtain ⟨J', hJ'⟩ := hΦLittle
  have hL : LittleTop J β := littleTop_congr J' J (fun _ _ => rfl) hJ'
  have hPull {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g gFlat : Cartesian → F} {m : ℕ} {Bg BgF : ℝ} (hm : max 1 m ≤ j)
      (hg : HolderData Q g m β Bg)
      (hAe : gFlat =ᵐ[volume.restrict W] (fun x => g (shear a_ext (x + z₀))))
      (hFlatB : HolderData W gFlat m β BgF) (hFlatL : LittleData W gFlat m β) :
      LittleData V g m β := by
    let Jm := closedPatchJetsOfLe J hm
    have hJm : HolderBudget Jm β (4 * Kφ) :=
      holderBudget_ofLe_convex hPConv J hβ₀.le hβ₁.le hJ hm
    have hLm : LittleTop Jm β := littleTop_of_le_convex hPConv J hβ₀.le hβ₁ hJ hL hm
    have hLip := lipJetBound_restrict hVOpen hVBall (lipJetBound_of_convex hPConv Jm hJm)
    have hLRestrict := littleTop_restrict Jm hLm hVOpen hVBall
    have hComposed := littleData_comp_lip m hWConv (Jm.restrict hVOpen hVBall)
      hβ₀.le hβ₁ hLip.L_nonneg hLip.L_nonneg hΦCont.continuousOn hMap
      hLip hLRestrict hFlatB hFlatL
    have hComposedAE : (fun y => gFlat (φ y)) =ᵐ[volume.restrict V] g := by
      refine ae_mono (Measure.restrict_mono hVSub le_rfl) ((hMP₀.ae_eq_comp hAe).mono ?_)
      intro y hy
      change gFlat (φ y) = g (shear a_ext (φ y + z₀)) at hy
      simpa only [φ, sub_add_cancel, shear_unshear] using hy
    have hEq : EqOn (fun y => gFlat (φ y)) g V :=
      Measure.eqOn_open_of_ae_eq hComposedAE hVOpen hComposed.choose.contDiffOn.continuousOn
        (hg.choose.contDiffOn.continuousOn.mono inter_subset_left)
    exact littleData_congr hEq hComposed
  exact ⟨hPull (by dsimp only [j]; omega) hu hUae hUFlat hULittle,
    hPull (by dsimp only [j]; omega) hp hPae hPFlat hPLittle⟩

end

end DropFormation.Manuscript.AppA.Lemma05WeakApprox
