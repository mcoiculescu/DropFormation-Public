import DropFormation.Manuscript.AppF.Prop01InitialData

/-!
# The joint open neighborhood in the initial Sobolev space

The model belongs to the strict jet, tension, and stage set. On a common
neck neighborhood the actual volume coordinate and signed inverse are
continuous, including the initial slope defect. Their intersection yields
all the initial estimates in a single Sobolev-open set.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01

open Filter Set Similarity Prop01Model Prop01InitialTensionOpen
open scoped Topology
open DropFormation.Manuscript.S03.Prop01 (deltaZero deltaZero_bounds two_lt_deltaZero selectedTension)

/-- The calibrated model has one open Sobolev neighborhood satisfying the
full initial conditions. The scalar conditions use the exact initial
geometry and the fixed coefficient. -/
theorem exists_open_initialBounds_near_model
    {L₁ s ε m c Bd CF cLambda CLambda bEnd BEnd η stage rEnd dStar μ : ℝ}
    [Fact (0 < L₁ / ε)] (P : S04.Prop02.Parameters μ)
    (hL₁ : 0 < L₁) (hs : 23 / 2 < s) (hε : 0 < ε) (hm : 0 < m) (hc : 0 < c) (hBd : 0 ≤ Bd)
    (hNeck : ModelLabelNeck m deltaZero two_lt_deltaZero c)
    (hLarge : max (Real.exp (3 * deltaZero / 20 + 1)) 8 < modelEndpoint deltaZero c m)
    (hScaleModel : let S := volumePeriod (L₁ / ε) (modelRadius m deltaZero two_lt_deltaZero)
      cLambda * ε < m ^ deltaZero / neckScale S m deltaZero ∧
        m ^ deltaZero / neckScale S m deltaZero < CLambda * ε)
    (hEndpoint : ∀ {t : ℝ}, 0 < t → t < rEnd →
      bEnd * t ^ (-deltaZero) ≤ heightCoordinate deltaZero (c / t) ∧
        heightCoordinate deltaZero (c / t) ≤ BEnd * t ^ (-deltaZero))
    (hSmall : m < min stage rEnd)
    (hJetModel : modelSobolev (L := L₁ / ε) hm deltaZero two_lt_deltaZero s ∈
      strictInitialJetProfiles (L₁ / ε) s Bd ε (3 - deltaZero) (9 / 2))
    (hQModel : |eulerianTension (modelGraph (div_pos hL₁ hε) hm deltaZero two_lt_deltaZero) -
      selectedTension| < η / 4)
    (hScalarModel : let S := volumePeriod (L₁ / ε) (modelRadius m deltaZero two_lt_deltaZero)
      InitialScalarBounds P c CF ε S m (neckScale S m deltaZero) (modelEndpoint deltaZero c m) 0 dStar) :
    ∃ U : Set (PeriodicSobolev (L₁ / ε) s), IsOpen U ∧
      modelSobolev (L := L₁ / ε) hm deltaZero two_lt_deltaZero s ∈ U ∧
      ∃ b d κ : ℝ, 0 < κ ∧ ∀ f ∈ U,
        ∃ p : PositiveInitialNeckClass (L₁ / ε) s c κ (-((L₁ / ε) / 2)) (-b) (-d) d b ((L₁ / ε) / 2),
          p.val.val = f ∧ ∃ e : ℝ ≃o ℝ,
            InitialBounds (L₁ := L₁) P p e ε Bd CF cLambda CLambda bEnd BEnd η stage dStar := by
  let L := L₁ / ε
  let hL : 0 < L := Fact.out
  let δ := deltaZero
  let hδ := two_lt_deltaZero
  let G := modelRadius m δ hδ
  let model := modelSobolev (L := L) hm δ hδ s
  let b := axialCoordinate hL G (modelRadius_pos hm δ hδ) (1 / 16)
  let J := strictInitialJetProfiles L s Bd ε (3 - δ) (9 / 2)
  let Q : Set (PeriodicSobolev L s) := {f |
    (∀ z : ℝ, 0 < liftCircle L f.continuousProfile z) ∧
      |eulerianTension f.continuousProfile - selectedTension| < η / 4 ∧
      minimumRadius f.continuousProfile < min stage rEnd}
  have hModel : model.continuousProfile = modelGraph hL hm δ hδ :=
    continuousProfile_modelSobolev hm δ hδ (by linarith)
  have hω : 0 ≤ 3 - δ := by dsimp only [δ]; linarith only [deltaZero_bounds.2]
  have hJ : IsOpen J := isOpen_strict_initial_jet_profiles hs Bd ε (3 - δ) (9 / 2) hω (by norm_num)
  have hQ : IsOpen Q := isOpen_strict_initial_tension_and_stage (by linarith : 1 / 2 < s)
    selectedTension η (min stage rEnd)
  have hQ₀ : model ∈ Q := by
    change (∀ z : ℝ, 0 < liftCircle L model.continuousProfile z) ∧
      |eulerianTension model.continuousProfile - selectedTension| < η / 4 ∧
      minimumRadius model.continuousProfile < min stage rEnd
    rw [hModel, minimumRadius_modelGraph hL hm hδ]
    exact ⟨fun z => modelGraph_pos hL hm δ hδ (z : AddCircle L), hQModel, hSmall⟩
  obtain ⟨d, κ, ρ, hκ, hρ, hBall⟩ := model_initialNeckConditions_ball_of_crossing
    (L := L) hm δ hδ hs hNeck.radius_pos hNeck.radius_lt hNeck.endpoint
  let D := PositiveInitialNeckClass L s c κ (-(L / 2)) (-b) (-d) d b (L / 2)
  let O := Metric.ball model ρ ∩ (J ∩ Q)
  have hO : IsOpen O := Metric.isOpen_ball.inter (hJ.inter hQ)
  have hO₀ : model ∈ O := ⟨Metric.mem_ball_self hρ, hJetModel, hQ₀⟩
  let p (f : O) : D := ⟨⟨f.val, hBall f.val f.property.1⟩, fun z => by
    induction z using Quotient.inductionOn with
    | _ x => exact f.property.2.2.1 x⟩
  have hp : Continuous p := (continuous_subtype_val.subtype_mk _).subtype_mk _
  let p₀ : D := p ⟨model, hO₀⟩
  obtain ⟨V, hV, hV₀, e, hInv, hId, hGeometry⟩ := exists_calibrated_initial_geometry_open
    p₀ hs hκ hm hδ hModel (show b = _ from rfl) hNeck hLarge hScaleModel
  let a₀ : V := ⟨p₀, hV₀⟩
  let m₀ (a : V) := a.val.val.minHeight
  let l₀ (a : V) := a.val.val.curvatureScale δ hδ
  let Λ (a : V) := heightCoordinate δ (c / m₀ a)
  let S (a : V) := a.val.volumePeriod
  let d₀ (a : V) := initialSignedDefect (e a).symm (Λ a) (μ / responseRate δ)
  let Smodel := volumePeriod L G
  have hScale₀ : 0 < l₀ a₀ := p₀.val.curvatureScale_pos hκ δ hδ
  have hΛ₀ : 0 < Λ a₀ := (hGeometry a₀).1.radius_pos
  obtain ⟨hm₀, _, hl₀, _⟩ := model_calibration_in_initialNeckClass p₀ hs hκ hm hδ hModel
  have hS₀ : S a₀ = Smodel := by
    change p₀.volumePeriod = Smodel
    unfold PositiveInitialNeckClass.volumePeriod
    change initialLabelPeriod model.continuousProfile = Smodel
    rw [hModel]
    exact initialLabelPeriod_modelGraph hL hm hδ
  have hD₀ : d₀ a₀ = 0 := initialSignedDefect_eq_zero_of_identity hΛ₀
    ((hInv.slices a₀).of_le (by norm_num)) hId
  have hθ : μ / responseRate δ < 1 := P.alpha_low.trans P.alpha_high
  have hmCont : Continuous m₀ := ((InitialNeckClass.continuous_minHeight hs hκ).comp'
    (continuous_subtype_val : Continuous (fun a : D => a.val))).comp' continuous_subtype_val
  have hlCont : Continuous l₀ := ((InitialNeckClass.continuous_curvatureScale hs hκ δ hδ).comp'
    (continuous_subtype_val : Continuous (fun a : D => a.val))).comp' continuous_subtype_val
  have hΛCont : Continuous Λ :=
    (PositiveInitialNeckClass.continuous_signedEndpointModulus hs hκ δ hδ).comp' continuous_subtype_val
  have hSCont : Continuous S :=
    (PositiveInitialNeckClass.continuous_volumePeriod hs).comp' continuous_subtype_val
  have hDCont : Continuous d₀ := continuous_initialSignedDefect (hInv.of_le (by decide : 2 ≤ 4))
    (fun a => (hGeometry a).1.inverse_deriv_zero.deriv) hΛCont hθ
  have hBounds₀ : InitialScalarBounds P c CF ε (S a₀) (m₀ a₀) (l₀ a₀) (Λ a₀) (d₀ a₀) dStar := by
    rw [hD₀, hS₀]
    change InitialScalarBounds P c CF ε Smodel p₀.val.minHeight
      (p₀.val.curvatureScale δ hδ) (heightCoordinate δ (c / p₀.val.minHeight)) 0 dStar
    rw [hm₀, hl₀]
    exact hScalarModel
  obtain ⟨W, hW, hWopen, hW₀⟩ := eventually_nhds_iff.mp
    (eventually_initial_scalar_bounds P hc hmCont.continuousAt hlCont.continuousAt hScale₀
      hSCont.continuousAt hΛCont.continuousAt hΛ₀ hDCont.continuousAt hBounds₀)
  let Y := p ⁻¹' ((Subtype.val : V → D) '' W)
  have hY : IsOpen Y := (hV.isOpenMap_subtype_val W hWopen).preimage hp
  let U : Set (PeriodicSobolev L s) := (Subtype.val : O → PeriodicSobolev L s) '' Y
  have hU : IsOpen U := hO.isOpenMap_subtype_val Y hY
  have hU₀ : model ∈ U := ⟨⟨model, hO₀⟩, ⟨a₀, hW₀, rfl⟩, rfl⟩
  refine ⟨U, hU, hU₀, b, d, κ, hκ, ?_⟩
  rintro f ⟨g, hg, rfl⟩
  obtain ⟨a, ha, hEq⟩ := hg
  have hUnderlying : a.val.val.val = g.val := congrArg (fun x : D => x.val.val) hEq
  have hJet : a.val.val.val ∈ J := hUnderlying.symm ▸ g.property.2.1
  have hQmem : a.val.val.val ∈ Q := hUnderlying.symm ▸ g.property.2.2
  have hQnear : (∀ z : ℝ, 0 < liftCircle L a.val.val.val.continuousProfile z) ∧
      |eulerianTension a.val.val.val.continuousProfile - selectedTension| < η / 4 ∧
      minimumRadius a.val.val.val.continuousProfile < min stage rEnd := hQmem
  have hCycle : L / 2 = -(L / 2) + L := by ring
  have hStage : a.val.val.minHeight < min stage rEnd := by
    rw [a.val.minHeight_eq_minimumRadius hCycle]
    exact hQnear.2.2
  have hLevel : ∃ z : ℝ, liftCircle L a.val.val.val.continuousProfile z = c :=
    ⟨a.val.val.leftCrossing, a.val.val.singleNeck.left_level⟩
  obtain ⟨hCap, hPeriodCap⟩ := initial_outer_height_and_volume_period hL₁ hs hε hBd hω
    a.val.val.val hJet hLevel
  have hPair := selected_initial_pair_modulus hs hBd hε a.val.val.val hJet
  obtain ⟨hSigned, hMargin, hEndpointLarge, hScale, hCore⟩ := hGeometry a
  refine ⟨a.val, hUnderlying, e a, ⟨hJet, hPair, hSigned, hInv.slices a,
    hMargin, hEndpointLarge, hEndpoint a.val.val.minHeight_pos (hStage.trans_le (min_le_right _ _)),
    hScale, hCore, ?_, hStage.trans_le (min_le_left _ _), hCap, hPeriodCap, hW a ha⟩⟩
  rw [initialTension_eq_eulerian a.val hCycle]
  exact hQnear.2.1

end DropFormation.Manuscript.AppF.Prop01
