import DropFormation.Manuscript.AppF.Prop01Model
import DropFormation.Manuscript.AppF.Prop01NeckStability

/-!
# The exact model satisfies the strict neck margins

The positive axial derivative transfers the signs of the label derivatives
to the Eulerian graph. At the symmetry center the first derivative vanishes,
so the positive label curvature transfers after division by the square of
the axial derivative. Compactness gives simultaneous strict margins, and
the eleven-jet Sobolev estimate then gives an open ball of positive profiles
with one transversal neck.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Set Filter
open scoped Topology

private theorem deriv_neg_eq_of_even {f : ℝ → ℝ} (hf : Function.Even f) (x : ℝ) :
    deriv f (-x) = -deriv f x := by
  have hs : (fun y : ℝ => f (-y)) = f := funext hf
  have hd := deriv_comp_neg f x
  rw [hs] at hd
  linarith

/-- The axial derivative of the graph, pulled back to the normalized volume label. -/
theorem deriv_graphLift_mul_axialDerivative {L : ℝ} (hL : 0 < L)
    (G : C(AddCircle (1 : ℝ), ℝ)) (hG : ∀ x, 0 < G x)
    (hSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle 1 G)) (x : ℝ) :
    deriv (graphLift hL G hG) (axialCoordinate hL G hG x) *
      (volumePeriod L G * inverseSquare G x) = deriv (liftCircle 1 G) x := by
  let e := axialCoordinate hL G hG
  let F := graphLift hL G hG
  have hF : Differentiable ℝ F := (contDiff_graphLift hL G hG hSmooth).differentiable (by simp)
  have hcomp : HasDerivAt (fun y => F (e y))
      (deriv F (e x) * (volumePeriod L G * inverseSquare G x)) x :=
    (hF (e x)).hasDerivAt.comp x (hasDerivAt_axialCoordinate hL G hG x)
  have hPullback : (fun y => F (e y)) = liftCircle 1 G :=
    funext (graphLift_axialCoordinate hL G hG)
  rw [hPullback] at hcomp
  exact hcomp.deriv.symm

/-- The graph curvature at the symmetry center transforms by the square of
the derivative of the axial coordinate. -/
theorem graphLift_curvature_mul_axialDerivative_sq {L : ℝ} (hL : 0 < L)
    (G : C(AddCircle (1 : ℝ), ℝ)) (hG : ∀ x, 0 < G x)
    (hSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle 1 G))
    (hEven : Function.Even (liftCircle 1 G)) :
    deriv (deriv (graphLift hL G hG)) 0 * (volumePeriod L G * inverseSquare G 0) ^ 2 =
      deriv (deriv (liftCircle 1 G)) 0 := by
  let e := axialCoordinate hL G hG
  let F := graphLift hL G hG
  let D := fun x : ℝ => volumePeriod L G * inverseSquare G x
  have he0 : e 0 = 0 := axialCoordinate_zero hL G hG
  have hEvenF : Function.Even F := graphLift_even hL G hG hEven
  have hF0 : deriv F 0 = 0 := by
    have h := deriv_neg_eq_of_even hEvenF 0
    rw [neg_zero] at h
    linarith
  have hdF : Differentiable ℝ (deriv F) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_graphLift hL G hG hSmooth)).2).differentiable (by simp)
  have hDSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) D :=
    contDiff_const.mul ((hSmooth.inv (fun x => (hG (x : AddCircle (1 : ℝ))).ne')).pow 2)
  have hdD : Differentiable ℝ D := hDSmooth.differentiable (by simp)
  have houter : HasDerivAt (fun x => deriv F (e x)) (deriv (deriv F) (e 0) * D 0) 0 :=
    (hdF (e 0)).hasDerivAt.comp 0 (hasDerivAt_axialCoordinate hL G hG 0)
  have hprod : HasDerivAt (fun x => deriv F (e x) * D x)
      ((deriv (deriv F) (e 0) * D 0) * D 0 + deriv F (e 0) * deriv D 0) 0 :=
    houter.mul (hdD 0).hasDerivAt
  have hIdentity : (fun x => deriv F (e x) * D x) = deriv (liftCircle 1 G) :=
    funext (deriv_graphLift_mul_axialDerivative hL G hG hSmooth)
  rw [hIdentity] at hprod
  change deriv (deriv F) 0 * D 0 ^ 2 = _
  simpa only [he0, hF0, zero_mul, add_zero, mul_assoc, pow_two] using hprod.deriv.symm

/-- The exact selected model has positive Eulerian curvature at zero. -/
theorem modelGraph_curvature_pos {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (δ : ℝ) (hδ : 2 < δ) :
    0 < deriv (deriv (liftCircle L (modelGraph hL hm δ hδ))) 0 := by
  let G := modelRadius m δ hδ
  let hG := modelRadius_pos hm δ hδ
  have hlabel : labelLift 1 m δ hδ = liftCircle 1 G := by
    ext x
    simp only [labelLift, div_one, G]
  have hLabelCurvature := labelLift_curvature_pos (S := 1) zero_lt_one hm hδ
  rw [hlabel, show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
    at hLabelCurvature
  have hEulerian := graphLift_curvature_mul_axialDerivative_sq hL G hG
    (contDiff_lift_modelRadius m δ hδ) (even_lift_modelRadius m δ hδ)
  rw [← hEulerian] at hLabelCurvature
  rw [modelGraph, liftCircle_graph]
  exact pos_of_mul_pos_left hLabelCurvature (sq_nonneg _)

private theorem axialCoordinate_half {L : ℝ} (hL : 0 < L)
    (G : C(AddCircle (1 : ℝ), ℝ)) (hG : ∀ x, 0 < G x)
    (heven : Function.Even (liftCircle 1 G)) :
    axialCoordinate hL G hG (1 / 2) = L / 2 := by
  have h := axialCoordinate_add_one hL G hG (-(1 / 2 : ℝ))
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, axialCoordinate_neg hL G hG heven] at h
  linarith

private theorem deriv_lift_modelRadius_pos {m x : ℝ} (hm : 0 < m)
    (δ : ℝ) (hδ : 2 < δ) (hx : 0 < x) (hsmall : x < 1 / 8) :
    0 < deriv (liftCircle 1 (modelRadius m δ hδ)) x := by
  have hxabs : |x| < 3 / 4 := by
    rw [abs_of_pos hx]
    exact hsmall.trans (by norm_num)
  have hAgree : liftCircle 1 (modelRadius m δ hδ) =ᶠ[𝓝 x] rawRadius m δ hδ :=
    (continuous_abs.continuousAt.eventually_lt continuousAt_const hxabs).mono fun y hy =>
      lift_modelRadius_eq m δ hδ hy.le
  rw [hAgree.deriv_eq]
  exact deriv_rawRadius_pos hm δ hδ hx hsmall

/-- An inner crossing of the exact model produces all the strict neck margins.
The two outer neck bounds are the images of the normalized labels ±1/16. -/
theorem model_neck_margins_of_crossing {L m c₀ r : ℝ} (hL : 0 < L) (hm : 0 < m)
    (δ : ℝ) (hδ : 2 < δ) (hr : 0 < r) (hrSmall : r < 1 / 16)
    (hroot : liftCircle 1 (modelRadius m δ hδ) r = c₀) :
    let G := modelRadius m δ hδ
    let b := axialCoordinate hL G (modelRadius_pos hm δ hδ) (1 / 16)
    ∃ d η : ℝ, η ≤ m / 2 ∧
      NeckMargins (liftCircle L (modelGraph hL hm δ hδ)) c₀ η (-(L / 2))
        (-b) (-d) d b (L / 2) := by
  dsimp only
  let G := modelRadius m δ hδ
  let hG := modelRadius_pos hm δ hδ
  let e := axialCoordinate hL G hG
  let F := graphLift hL G hG
  let b := e (1 / 16)
  have hEvenG : Function.Even (liftCircle 1 G) := even_lift_modelRadius m δ hδ
  have hEvenF : Function.Even F := graphLift_even hL G hG hEvenG
  have hFSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) F :=
    contDiff_graphLift hL G hG (contDiff_lift_modelRadius m δ hδ)
  have hdFSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv F) :=
    (contDiff_infty_iff_deriv.mp hFSmooth).2
  have he0 : e 0 = 0 := axialCoordinate_zero hL G hG
  have hOdd (x : ℝ) : e (-x) = -e x := axialCoordinate_neg hL G hG hEvenG x
  have heHalf : e (1 / 2) = L / 2 := axialCoordinate_half hL G hG hEvenG
  have heNegHalf : e (-(1 / 2 : ℝ)) = -(L / 2) := by rw [hOdd, heHalf]
  have hbHalf : b < L / 2 := by
    rw [← heHalf]
    exact e.strictMono (by norm_num : (1 / 16 : ℝ) < 1 / 2)
  have hrz : 0 < e r := by simpa only [he0] using e.strictMono hr
  have hrb : e r < b := e.strictMono hrSmall
  have hCurvature : 0 < deriv (deriv F) 0 := by
    simpa only [modelGraph, liftCircle_graph, F] using modelGraph_curvature_pos hL hm δ hδ
  have hNear : {z : ℝ | 0 < deriv (deriv F) z} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_const (hdFSmooth.continuous_deriv (by simp))).mem_nhds hCurvature
  obtain ⟨ε, hε, hεNear⟩ := Metric.mem_nhds_iff.mp hNear
  let d := min ε (e r) / 2
  have hmin : 0 < min ε (e r) := lt_min hε hrz
  have hd : 0 < d := half_pos hmin
  have hdε : d < ε := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hdr : d < e r := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hdb : d < b := hdr.trans hrb
  have hCenter (z : ℝ) (hz : z ∈ Icc (-d) d) : 0 < deriv (deriv F) z := by
    have hAbs : |z| < ε := (abs_le.mpr hz).trans_lt hdε
    apply hεNear
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hAbs
  have hRight (z : ℝ) (hz : z ∈ Icc d b) : 0 < deriv F z := by
    let x := e.symm z
    have hxz : e x = z := e.apply_symm_apply z
    have hx0 : 0 < x := e.lt_iff_lt.mp (by rw [he0, hxz]; exact hd.trans_le hz.1)
    have hx16 : x ≤ 1 / 16 := e.le_iff_le.mp (by rw [hxz]; exact hz.2)
    have hDeriv := deriv_lift_modelRadius_pos hm δ hδ hx0 (hx16.trans_lt (by norm_num))
    have hSlope := deriv_graphLift_mul_axialDerivative hL G hG
      (contDiff_lift_modelRadius m δ hδ) x
    rw [← hSlope] at hDeriv
    rw [← hxz]
    exact pos_of_mul_pos_left hDeriv
      (mul_pos (volumePeriod_pos hL G hG) (inverseSquare_pos G hG x)).le
  have hRise : StrictMonoOn F (Icc d b) :=
    strictMonoOn_of_deriv_pos (convex_Icc d b) hFSmooth.continuous.continuousOn
      (fun z hz => hRight z (interior_subset hz))
  have hFroot : F (e r) = c₀ := (graphLift_axialCoordinate hL G hG r).trans hroot
  have hrCore : e r ∈ Icc d b := ⟨hdr.le, hrb.le⟩
  have hdInside : F d < c₀ := by
    rw [← hFroot]
    exact hRise (left_mem_Icc.mpr hdb.le) hrCore hdr
  have hAbove : c₀ < rawRadius m δ hδ (1 / 16) := by
    have hBoundary : F b = rawRadius m δ hδ (1 / 16) :=
      (graphLift_axialCoordinate hL G hG (1 / 16)).trans
        (lift_modelRadius_eq m δ hδ (by norm_num : |(1 / 16 : ℝ)| ≤ 3 / 4))
    rw [← hFroot, ← hBoundary]
    exact hRise hrCore (right_mem_Icc.mpr hdb.le) hrb
  have hOutside (z : ℝ) (hz : z ∈ Icc (-(L / 2)) (L / 2))
      (hside : z ≤ -b ∨ b ≤ z) : c₀ < F z := by
    let x := e.symm z
    have hxz : e x = z := e.apply_symm_apply z
    have hxRange : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
      ⟨e.le_iff_le.mp (by rw [heNegHalf, hxz]; exact hz.1),
        e.le_iff_le.mp (by rw [heHalf, hxz]; exact hz.2)⟩
    have hxFar : (1 / 16 : ℝ) ≤ |x| := by
      rcases hside with hLeft | hRight'
      · have hxLeft : x ≤ -(1 / 16 : ℝ) := e.le_iff_le.mp (by
          rw [hxz, hOdd]
          exact hLeft)
        exact (show (1 / 16 : ℝ) ≤ -x by linarith).trans (neg_le_abs _)
      · have hxRight : (1 / 16 : ℝ) ≤ x := e.le_iff_le.mp (by rwa [hxz])
        exact hxRight.trans (le_abs_self _)
    have hxAbs : |x| ≤ 3 / 4 := (abs_le.mpr hxRange).trans (by norm_num)
    change c₀ < liftCircle 1 G x
    rw [lift_modelRadius_eq m δ hδ hxAbs,
      ← show rawRadius m δ hδ |x| = rawRadius m δ hδ x by simp only [rawRadius, abs_abs]]
    exact hAbove.trans_le
      (monotoneOn_rawRadius_nonneg hm δ hδ (by norm_num) (mem_Ici.mpr (abs_nonneg x)) hxFar)
  let K := Icc (-(L / 2)) (-b) ∪ Icc b (L / 2)
  have hK : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hbPos : 0 < b := hrz.trans hrb
  have hLeftBound : -b ≤ L / 2 := by linarith
  have hRightBound : -(L / 2) ≤ b := by linarith
  have hGap (z : ℝ) (hz : z ∈ K) : 0 < F z - c₀ := by
    apply sub_pos.mpr
    rcases hz with hz | hz
    · exact hOutside z ⟨hz.1, hz.2.trans hLeftBound⟩ (Or.inl hz.2)
    · exact hOutside z ⟨hRightBound.trans hz.1, hz.2⟩ (Or.inr hz.1)
  have hGapContinuous : Continuous (fun z => F z - c₀) :=
    hFSmooth.continuous.sub continuous_const
  obtain ⟨E, hE, hEbound⟩ := hK.exists_forall_le' hGapContinuous.continuousOn hGap
  obtain ⟨P, hP, hPbound⟩ :=
    isCompact_Icc.exists_forall_le' hdFSmooth.continuous.continuousOn hRight
  obtain ⟨Q, hQ, hQbound⟩ :=
    isCompact_Icc.exists_forall_le' (hdFSmooth.continuous_deriv (by simp)).continuousOn hCenter
  let η := min (m / 2) (min (c₀ - F d) (min E (min P Q)))
  have hηPos : 0 < η := lt_min (half_pos hm)
    (lt_min (sub_pos.mpr hdInside) (lt_min hE (lt_min hP hQ)))
  have hηM : η ≤ m / 2 := min_le_left _ _
  have hηStep : η ≤ min (c₀ - F d) (min E (min P Q)) := min_le_right _ _
  have hηInside : η ≤ c₀ - F d := hηStep.trans (min_le_left _ _)
  have hηRest : η ≤ min E (min P Q) := hηStep.trans (min_le_right _ _)
  have hηE : η ≤ E := hηRest.trans (min_le_left _ _)
  have hηSlopes : η ≤ min P Q := hηRest.trans (min_le_right _ _)
  have hηP : η ≤ P := hηSlopes.trans (min_le_left _ _)
  have hηQ : η ≤ Q := hηSlopes.trans (min_le_right _ _)
  refine ⟨d, η, hηM, ?_⟩
  rw [modelGraph, liftCircle_graph]
  change NeckMargins F c₀ η (-(L / 2)) (-b) (-d) d b (L / 2)
  refine ⟨hηPos, neg_le_neg hbHalf.le, neg_lt_neg hdb, by linarith only [hd], hdb, hbHalf.le,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEvenF]
    linarith
  · linarith
  · intro z hz hside
    have hzK : z ∈ K := by
      rcases hside with h | h
      · exact Or.inl ⟨hz.1, h⟩
      · exact Or.inr ⟨h, hz.2⟩
    linarith [hEbound z hzK]
  · intro z hz
    have hzRight : -z ∈ Icc d b := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hSlope := hPbound (-z) hzRight
    rw [deriv_neg_eq_of_even hEvenF] at hSlope
    linarith
  · intro z hz
    exact hηP.trans (hPbound z hz)
  · intro z hz
    exact hηQ.trans (hQbound z hz)

/-- The selected model neck has strict margins at a level independent of the
initial height and the prescribed Eulerian period. -/
theorem exists_model_neck_margins (δ : ℝ) (hδ : 2 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ {L m : ℝ} (hL : 0 < L) (hm : 0 < m), m < c₀ →
        let G := modelRadius m δ hδ
        let b := axialCoordinate hL G (modelRadius_pos hm δ hδ) (1 / 16)
        ∃ d η : ℝ, η ≤ m / 2 ∧
          NeckMargins (liftCircle L (modelGraph hL hm δ hδ)) c₀ η (-(L / 2))
            (-b) (-d) d b (L / 2) := by
  obtain ⟨c₀, hc₀, hc₁, hneck⟩ := exists_model_neck δ hδ
  refine ⟨c₀, hc₀, hc₁, ?_⟩
  intro L m hL hm hmBelow
  obtain ⟨r, hr, hrSmall, hroot, _, _⟩ := hneck hm hmBelow
  exact model_neck_margins_of_crossing hL hm δ hδ hr hrSmall hroot

/-- The exact Sobolev model lies in a positive-radius ball of positive graphs
with one transversal neck and a unique nondegenerate minimum, at the
given model crossing level. -/
theorem model_sobolev_neck_ball_of_crossing {L m c₀ r s : ℝ} [Fact (0 < L)]
    (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ) (hs : 23 / 2 < s) (hr : 0 < r)
    (hrSmall : r < 1 / 16) (hroot : liftCircle 1 (modelRadius m δ hδ) r = c₀) :
    let G := modelRadius m δ hδ
    let b := axialCoordinate (show 0 < L from Fact.out) G (modelRadius_pos hm δ hδ) (1 / 16)
    let f : PeriodicSobolev L s := modelSobolev hm δ hδ s
    ∃ d η ρ : ℝ, 0 < ρ ∧ 0 < η ∧ η ≤ m / 2 ∧
      ∀ g ∈ Metric.ball f ρ, (∀ z, 0 < g.continuousProfile z) ∧
        (∀ j ≤ 11, ∀ z : ℝ, |circleJet L j g.continuousProfile z -
          circleJet L j f.continuousProfile z| < η) ∧
        ∃ zLeft zMin zRight,
          SingleNeck (liftCircle L g.continuousProfile) c₀ (-(L / 2))
            (-b) (-d) d b (L / 2) zLeft zMin zRight := by
  let hL : 0 < L := Fact.out
  let G := modelRadius m δ hδ
  let b := axialCoordinate hL G (modelRadius_pos hm δ hδ) (1 / 16)
  let f : PeriodicSobolev L s := modelSobolev hm δ hδ s
  obtain ⟨d, η, hηM, hModelMargins⟩ :=
    model_neck_margins_of_crossing hL hm δ hδ hr hrSmall hroot
  have hRepr : f.continuousProfile = modelGraph hL hm δ hδ :=
    continuousProfile_modelSobolev hm δ hδ (by linarith)
  have hNeckMargins : NeckMargins (liftCircle L f.continuousProfile) c₀ η (-(L / 2))
      (-b) (-d) d b (L / 2) := by
    rw [hRepr]
    exact hModelMargins
  obtain ⟨ρ, hρ, hBall⟩ := exists_sobolev_neck_ball hs f hNeckMargins
  dsimp only
  refine ⟨d, η, ρ, hρ, hNeckMargins.margin_pos, hηM, ?_⟩
  intro g hg
  obtain ⟨hclose, hGeometry⟩ := hBall g hg
  refine ⟨?_, hclose, hGeometry⟩
  intro z
  induction z using Quotient.inductionOn with
  | _ x =>
    change 0 < liftCircle L g.continuousProfile x
    have hDifference := hclose 0 (by decide) x
    simp only [circleJet, iteratedDeriv_zero, hRepr] at hDifference
    have hLower : m ≤ liftCircle L (modelGraph hL hm δ hδ) x := by
      rw [modelGraph, liftCircle_graph, graphLift]
      exact le_modelRadius hm.le δ hδ _
    linarith [(abs_lt.mp hDifference).1]

/-- A single selected level works for all small model heights. At each such
height the exact model lies in a positive-radius Sobolev neck ball. -/
theorem exists_model_sobolev_neck_ball (δ : ℝ) (hδ : 2 < δ) {s : ℝ} (hs : 23 / 2 < s) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ {L m : ℝ} [Fact (0 < L)] (hm : 0 < m), m < c₀ →
        let G := modelRadius m δ hδ
        let b := axialCoordinate (show 0 < L from Fact.out) G (modelRadius_pos hm δ hδ) (1 / 16)
        let f : PeriodicSobolev L s := modelSobolev hm δ hδ s
        ∃ d η ρ : ℝ, 0 < ρ ∧ 0 < η ∧ η ≤ m / 2 ∧
          ∀ g ∈ Metric.ball f ρ, (∀ z, 0 < g.continuousProfile z) ∧
            (∀ j ≤ 11, ∀ z : ℝ, |circleJet L j g.continuousProfile z -
              circleJet L j f.continuousProfile z| < η) ∧
            ∃ zLeft zMin zRight,
              SingleNeck (liftCircle L g.continuousProfile) c₀ (-(L / 2))
                (-b) (-d) d b (L / 2) zLeft zMin zRight := by
  obtain ⟨c₀, hc₀, hc₁, hneck⟩ := exists_model_neck δ hδ
  refine ⟨c₀, hc₀, hc₁, ?_⟩
  intro L m _inst hm hmBelow
  obtain ⟨r, hr, hrSmall, hroot, _, _⟩ := hneck hm hmBelow
  exact model_sobolev_neck_ball_of_crossing (L := L) hm δ hδ hs hr hrSmall hroot

end DropFormation.Manuscript.AppF.Prop01Model
