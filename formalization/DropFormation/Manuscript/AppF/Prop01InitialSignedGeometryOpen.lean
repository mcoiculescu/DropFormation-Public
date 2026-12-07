import DropFormation.Manuscript.AppF.Prop01SignedChartNearModel

/-!
# Exact initial signed geometry on a moving neck

The common near-model inverse chart restricts to the physical neck at
its exact moving endpoints. Its center normalization, height recovery and
strict derivative margins hold on a smaller open parameter neighborhood.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open Filter Set Similarity
open scoped Topology
open Lemma06ChartLimit (signedChart signedChart_at_minimum)
open Prop01SignedChartFactor (exists_normalized_signedChart_orderIso_near_model)
open DropFormation.Manuscript.S06.Prop01Tension (labelBracket)

/-- The normalized signed geometry and the strict inverse jet margins of
Proposition F.1 on the moving closed neck. -/
structure InitialSignedGeometry {δ : ℝ} (hδ : 2 < δ) (X : ℝ → ℝ) (e : ℝ ≃o ℝ)
    (left right L : ℝ) : Prop where
  radius_pos : 0 < L
  left_neg : left < 0
  right_pos : 0 < right
  forward_eq : EqOn e (fun x => signedChart δ 0 (X x) x) (Icc left right)
  left_signed : e left = -L
  right_signed : e right = L
  inverse_image : e.symm '' Icc (-L) L = Icc left right
  height_eq : ∀ y ∈ Icc (-L) L, X (e.symm y) = profile δ hδ y
  inverse_zero : e.symm 0 = 0
  inverse_deriv_zero : HasDerivAt e.symm 1 0
  inverse_jet_bounds : ∀ y ∈ Icc (-L) L,
    2 / 3 < deriv e.symm y ∧ deriv e.symm y < 3 / 2 ∧
    ∀ j : ℕ, 2 ≤ j → j ≤ 4 → labelBracket y ^ (j - 1) * |iteratedDeriv j e.symm y| < 1 / 2

private theorem restrict_jointSpatialJets {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {n : ℕ} {F : A → ℝ → ℝ} (hF : JointSpatialJets n F) {i : B → A} (hi : Continuous i) :
    JointSpatialJets n (fun b => F (i b)) :=
  ⟨fun b => hF.slices (i b), fun j hj => (hF.joint j hj).comp
    ((hi.comp continuous_fst).prodMk continuous_snd)⟩

/-- Continuously moving end labels with exact signed values give the actual
inverse geometry on an open neighborhood of the calibrated model. -/
theorem exists_initial_signed_geometry_open {A : Type*} [TopologicalSpace A]
    {δ : ℝ} (hδ : 2 < δ) {X : A → ℝ → ℝ} (hX : JointSpatialJets 6 X)
    (hHeight : ∀ a x, 1 ≤ X a x) (hMin : ∀ a, X a 0 = 1) (hCritical : ∀ a, deriv (X a) 0 = 0)
    (hCurvature : ∀ a, deriv (deriv (X a)) 0 = deriv (deriv (profile δ hδ)) 0)
    {a₀ : A} {r R Rmodel : ℝ} (hr : 0 < r) (hR : r < R) (hCollar : R < Rmodel)
    (hModel : ∀ x, |x| < Rmodel → X a₀ x = profile δ hδ x)
    {left right L : A → ℝ} (hLeft : ContinuousAt left a₀) (hRight : ContinuousAt right a₀)
    (hLeft₀ : |left a₀| < r) (hRight₀ : |right a₀| < r) (hL₀ : 0 < L a₀)
    (hLeftSigned : ∀ a, signedChart δ 0 (X a (left a)) (left a) = -L a)
    (hRightSigned : ∀ a, signedChart δ 0 (X a (right a)) (right a) = L a) :
    ∃ V : Set A, IsOpen V ∧ a₀ ∈ V ∧ ∃ e : V → ℝ ≃o ℝ,
      JointSpatialJets 4 (fun a x => e a x) ∧ JointSpatialJets 4 (fun a x => (e a).symm x) ∧
      ∀ a : V, InitialSignedGeometry hδ (X a) (e a) (left a) (right a) (L a) := by
  obtain ⟨U, hUopen, ha₀, e, he, heInv, heEq, heRecovery⟩ :=
    exists_normalized_signedChart_orderIso_near_model (n := 3) hδ hX hHeight hMin hCritical
      hr hR hCollar hModel
  let aU : U := ⟨a₀, ha₀⟩
  have hLeftU : ContinuousAt (fun a : U => left a) aU :=
    hLeft.comp continuous_subtype_val.continuousAt
  have hRightU : ContinuousAt (fun a : U => right a) aU :=
    hRight.comp continuous_subtype_val.continuousAt
  have hLeftNear : ∀ᶠ a : U in 𝓝 aU, |left a| < r :=
    hLeftU.abs.eventually_lt continuousAt_const hLeft₀
  have hRightNear : ∀ᶠ a : U in 𝓝 aU, |right a| < r :=
    hRightU.abs.eventually_lt continuousAt_const hRight₀
  have hLU : ContinuousAt (fun a : U => L a) aU := by
    have hPath : ContinuousAt (fun a : U => (a, right a)) aU := continuousAt_id.prodMk hRightU
    apply (he.continuous.continuousAt.comp hPath).congr
    filter_upwards [hRightNear] with a ha
    exact (heEq a (right a) ha.le).trans (hRightSigned a)
  have hModelChart (y : ℝ) (hy : |y| < r) : signedChart δ 0 (X a₀ y) y = y := by
    rw [hModel y (hy.trans (hR.trans hCollar)), signedChart, heightCoordinate_profile]
    by_cases hs : y < 0
    · rw [ite_eq_left hs, abs_of_neg hs, neg_neg]
    · rw [ite_eq_right hs, abs_of_nonneg (le_of_not_gt hs)]
  have hModelInverse (y : ℝ) (hy : |y| < r) : (e aU).symm y = y := by
    have h := heRecovery aU y hy.le
    rw [show signedChart δ 0 (X aU y) y = y from hModelChart y hy] at h
    exact h
  have hLr : L a₀ < r := by
    rw [← hRightSigned a₀, hModelChart (right a₀) hRight₀]
    exact (abs_lt.mp hRight₀).2
  let rMid : ℝ := (L a₀ + r) / 2
  have hLmid : L a₀ < rMid := by dsimp only [rMid]; linarith only [hLr]
  have hMidr : rMid < r := by dsimp only [rMid]; linarith only [hLr]
  have hMargins := eventually_initial_signed_inverse_margins heInv hLU hL₀ hLmid hMidr hModelInverse
  obtain ⟨W, hW, hWOpen, haW⟩ := eventually_nhds_iff.mp (hLeftNear.and (hRightNear.and hMargins))
  let V : Set A := (Subtype.val : U → A) '' W
  have hVOpen : IsOpen V := hUopen.isOpenMap_subtype_val W hWOpen
  have haV : a₀ ∈ V := ⟨aU, haW, rfl⟩
  have hVU (a : V) : (a : A) ∈ U := by
    obtain ⟨b, _, hb⟩ := a.property
    rw [← hb]
    exact b.property
  let i (a : V) : U := ⟨a, hVU a⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk hVU
  have hiW (a : V) : i a ∈ W := by
    obtain ⟨b, hb, hba⟩ := a.property
    have hEq : i a = b := Subtype.ext hba.symm
    rwa [hEq]
  refine ⟨V, hVOpen, haV, fun a => e (i a), restrict_jointSpatialJets he hi,
    restrict_jointSpatialJets heInv hi, ?_⟩
  intro a
  obtain ⟨haLeft, haRight, haL, haMargins⟩ := hW (i a) (hiW a)
  let E := e (i a)
  have heLeft : E (left a) = -L a := (heEq (i a) (left a) haLeft.le).trans (hLeftSigned a)
  have heRight : E (right a) = L a := (heEq (i a) (right a) haRight.le).trans (hRightSigned a)
  have heZero : E 0 = 0 := by
    calc
      E 0 = signedChart δ 0 (X a 0) 0 := heEq (i a) 0 (by simpa only [abs_zero] using hr.le)
      _ = 0 := by rw [hMin a, signedChart_at_minimum]
  have hLeftNeg : left a < 0 := E.lt_iff_lt.mp (by rw [heLeft, heZero]; exact neg_lt_zero.mpr haL)
  have hRightPos : 0 < right a := E.lt_iff_lt.mp (by rw [heRight, heZero]; exact haL)
  have hForward : EqOn E (fun x => signedChart δ 0 (X a x) x) (Icc (left a) (right a)) := by
    intro x hx
    exact heEq (i a) x (abs_le.mpr ⟨((abs_lt.mp haLeft).1.le.trans hx.1),
      hx.2.trans (abs_lt.mp haRight).2.le⟩)
  have hGeo := signed_inverse_recovers_height hδ (X a) E (fun x _ => hHeight a x) hForward
  rw [heLeft, heRight] at hGeo
  have hX₂ := hX.of_le (show 2 ≤ 6 by norm_num)
  have hCenter := signed_inverse_at_center hδ hLeftNeg hRightPos (X a) E (hX₂.slices a)
    (hMin a) (hCritical a) (hCurvature a) hForward
  exact ⟨haL, hLeftNeg, hRightPos, hForward, heLeft, heRight, hGeo.1, hGeo.2,
    hCenter.1, hCenter.2, haMargins⟩

end DropFormation.Manuscript.AppF
