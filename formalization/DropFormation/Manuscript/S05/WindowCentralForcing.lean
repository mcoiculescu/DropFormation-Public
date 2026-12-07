import DropFormation.Manuscript.S05.WindowBetaForcing
import DropFormation.Manuscript.S05.Theorem02HolderNorm

/-!
# Forcing in the ninth differentiated equation on a central window

The shape defect uses the local C.1(b) bound and the two remote bounds
from C.1(c) and C.4. The primitive term uses the small corrected velocity.
The remaining terms use the multiblock estimate, the nine frame terms,
and the differentiated C.6 replacement error.
-/

namespace DropFormation.Manuscript.S05.WindowCentralForcing

open MeasureTheory Set
open scoped ContDiff Interval
open AppC.Lemma06Kinematics WindowBetaForcing WindowOrderNineLeibniz
open S06.Prop01HolderCalculus

/-- On a fixed central interval the primitive has the same size as the
corrected graph velocity, with a constant depending on its radius. -/
theorem holder_framePrimitive {h : ℝ → ℝ} {u : Cartesian → Cartesian} {e σ a B G : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (hb : HolderBound (Icc (-a) a) σ B B h)
    (hbLower : ∀ z ∈ Icc (-a) a, (1 / 2 : ℝ) ≤ h z)
    (hU : HolderBound (Icc (-a) a) σ G G (correctedGraphVelocity h u e)) :
    HolderBound (Icc (-a) a) σ (4 * (a + (2 * a) ^ (1 - σ)) * G)
      (4 * (a + (2 * a) ^ (1 - σ)) * G) (framePrimitive h u e) := by
  let I := Icc (-a) a
  let f := frameIntegrand h u e
  have hG : 0 ≤ G := hU.bound_nonneg
  have h0 : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr ha, ha⟩
  have hPos (z : ℝ) (hz : z ∈ I) : 0 < h z := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hbLower z hz)
  have hCont : ContinuousOn f I :=
    ((hU.continuousOn hσ).const_mul 2).div (hb.continuousOn hσ) fun z hz => (hPos z hz).ne'
  have hInt (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) : IntervalIntegrable f volume x y :=
    (hCont.mono ((show OrdConnected I from ordConnected_Icc).uIcc_subset hx hy)).intervalIntegrable
  have hPoint (z : ℝ) (hz : z ∈ I) : ‖f z‖ ≤ 4 * G := by
    dsimp only [f, frameIntegrand]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hPos z hz), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * G) / h z := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hU.abs_le z hz) (by norm_num)) (hPos z hz).le
      _ ≤ (2 * G) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (hbLower z hz)
      _ = _ := by ring
  have hIntegral (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) :
      |∫ z in x..y, f z| ≤ (4 * G) * |y - x| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz => hPoint z ?_
    exact (show OrdConnected I from ordConnected_Icc).uIcc_subset hx hy (uIoc_subset_uIcc hz)
  have hSup (z : ℝ) (hz : z ∈ I) : |framePrimitive h u e z| ≤ 4 * G * a := by
    have h := hIntegral 0 z h0 hz
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hz) (by positivity))
  have hLip (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      |framePrimitive h u e y - framePrimitive h u e x| ≤ 4 * G * |y - x| := by
    have hAdjacent := intervalIntegral.integral_add_adjacent_intervals (hInt 0 x h0 hx) (hInt x y hx hy)
    have hEq : framePrimitive h u e y - framePrimitive h u e x = ∫ z in x..y, f z := by
      change (∫ z in 0..y, f z) - (∫ z in 0..x, f z) = _
      rw [← hAdjacent, add_sub_cancel_left]
    rw [hEq]
    exact hIntegral x y hx hy
  have hDiam (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) : |y - x| ≤ 2 * a :=
    abs_le.mpr ⟨by linarith only [hx.2, hy.1], by linarith only [hx.1, hy.2]⟩
  apply (HolderBound.of_lipschitz hσ₁ hσ.le (by positivity : 0 ≤ 2 * a)
    (by positivity) (by positivity) hSup hLip hDiam).weaken
  · nlinarith only [mul_nonneg hU.bound_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 2 * a) (1 - σ))]
  · nlinarith only [mul_nonneg hU.bound_nonneg ha]

/-- The local bound for `D𝒱 - A` and the two screened remote bounds add
after splitting the ninth graph jet. -/
theorem holder_linearDefect_split {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D A : X →L[ℝ] Y) (ev : ℝ → Y →L[ℝ] ℝ)
    {I : Set ℝ} {σ B₀ B₁ B₂ : ℝ} (inner remote : X)
    (hLocal : HolderBound I σ B₀ B₀ (fun z => ev z (D inner - A inner)))
    (hShapeRemote : HolderBound I σ B₁ B₁ (fun z => ev z (D remote)))
    (hFrozenRemote : HolderBound I σ B₂ B₂ (fun z => ev z (A remote))) :
    HolderBound I σ (B₀ + B₁ + B₂) (B₀ + B₁ + B₂)
      (fun z => ev z (D (inner + remote) - A (inner + remote))) := by
  apply ((hLocal.add_same hShapeRemote).add_same hFrozenRemote.neg).congr
  intro z _
  simp only [map_add, map_sub]
  ring

/-- The forcing in the fixed axial coordinate, before the space and time cutoffs. -/
noncomputable def orderNineForcing (h : ℝ → ℝ) (u : Cartesian → Cartesian) (e : ℝ)
    (linearized frozen shapeRem rem : ℝ → ℝ) (z : ℝ) : ℝ :=
  linearized z - frozen z + framePrimitive h u e z * iteratedDeriv 10 h z +
    shapeRem z + betaLeibniz h (framePrimitive h u e) z + iteratedDeriv 9 rem z

/-- Separate the cylinder action and affine drift from the ninth axial
derivative of the graph equation. -/
theorem iteratedDeriv_nine_graph_eq {h rem linearized frozen shapeRem : ℝ → ℝ}
    {u : Cartesian → Cartesian} {e z : ℝ} (hh : ContDiffAt ℝ 10 h z)
    (hV : ContDiffAt ℝ 9 (reducedGraphVelocity h u) z)
    (hβ : ContDiffAt ℝ 9 (framePrimitive h u e) z) (hRem : ContDiffAt ℝ 9 rem z)
    (hShape : iteratedDeriv 9 (reducedGraphVelocity h u) z = linearized z + shapeRem z) :
    iteratedDeriv 9 (fun x => framedGraphVelocity h u e x + rem x) z =
      frozen z - e * z * deriv (iteratedDeriv 9 h) z - 9 * e * iteratedDeriv 9 h z +
        orderNineForcing h u e linearized frozen shapeRem rem z := by
  have hLinear : ContDiffAt ℝ 9 (fun x : ℝ => -e * x) z := contDiffAt_const.mul contDiffAt_id
  have hDeriv : ContDiffAt ℝ 9 (deriv h) z := hh.derivWithin (by norm_num)
  have hFrame : ContDiffAt ℝ 9 (framedGraphVelocity h u e) z := by
    have hEq : framedGraphVelocity h u e = fun x =>
        reducedGraphVelocity h u x + (-e * x + framePrimitive h u e x) * deriv h x := by
      funext x
      unfold framedGraphVelocity
      ring
    rw [hEq]
    exact hV.add ((hLinear.add hβ).mul hDeriv)
  rw [iteratedDeriv_fun_add hFrame hRem, iteratedDeriv_nine_framedGraphVelocity hh hV hβ, hShape]
  unfold orderNineForcing
  rw [← iteratedDeriv_succ (n := 9)]
  ring

/-- A bound for the actual sum of the supremum norm and seminorm on the
fixed unit chart, from the two explicit Hölder inequalities. -/
theorem holderNorm_le_of_holderBound {σ B : ℝ} {f : ℝ → ℝ}
    (hf : HolderBound Theorem02HolderNorm.UnitChart σ B B f) :
    Theorem02HolderNorm.holderNorm σ f ≤ 2 * B :=
  Theorem02HolderNorm.holderNorm_le_of_bounds hf.bound_nonneg hf.abs_le
    (fun x hx y hy => hf.abs_sub_le y hy x hx)

/-- Add the shape, drift, and localized replacement estimates in the
actual forcing. The corrected velocity and the tenth jet supply the
small factor in `β ∂v`. -/
theorem holder_orderNineForcing {h linearized frozen shapeRem rem : ℝ → ℝ}
    {u : Cartesian → Cartesian} {e a σ κ ε C D P Pbound Sbound Bbound Rbound : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hε : 0 < ε)
    (hB : HolderBound (Icc (-a) a) σ D D h)
    (hbLower : ∀ z ∈ Icc (-a) a, (1 / 2 : ℝ) ≤ h z)
    (hU : HolderBound (Icc (-a) a) σ (P * ε) (P * ε) (correctedGraphVelocity h u e))
    (hTen : HolderBound (Icc (-a) a) σ (C * ε ^ κ) (C * ε ^ κ) (iteratedDeriv 10 h))
    (hP : HolderBound (Icc (-a) a) σ Pbound Pbound (fun z => linearized z - frozen z))
    (hShape : HolderBound (Icc (-a) a) σ Sbound Sbound shapeRem)
    (hBeta : HolderBound (Icc (-a) a) σ Bbound Bbound (betaLeibniz h (framePrimitive h u e)))
    (hRem : HolderBound (Icc (-a) a) σ Rbound Rbound (iteratedDeriv 9 rem)) :
    let G := 2 * (4 * (a + (2 * a) ^ (1 - σ))) * P * C * ε ^ (κ + 1)
    let B := Pbound + G + Sbound + Bbound + Rbound
    HolderBound (Icc (-a) a) σ B B
      (orderNineForcing h u e linearized frozen shapeRem rem) := by
  let L := 4 * (a + (2 * a) ^ (1 - σ))
  have hProd := (holder_framePrimitive ha hσ hσ₁ hB hbLower hU).mul_same hTen
  have hScale : 2 * (L * (P * ε)) * (C * ε ^ κ) = 2 * L * P * C * ε ^ (κ + 1) := by
    rw [Real.rpow_add hε, Real.rpow_one]
    ring
  change HolderBound (Icc (-a) a) σ (2 * (L * (P * ε)) * (C * ε ^ κ))
    (2 * (L * (P * ε)) * (C * ε ^ κ)) (fun z => framePrimitive h u e z * iteratedDeriv 10 h z) at hProd
  rw [hScale] at hProd
  exact (((hP.add_same hProd).add_same hShape).add_same hBeta).add_same hRem

/-- The common bound in the central forcing estimate. The cubic
polynomial factor accounts for the three factors of a frame Leibniz term. -/
noncomputable def centralForcingConstant (a σ C : ℝ) : ℝ :=
  3 * C + 8 * (a + (2 * a) ^ (1 - σ)) * C ^ 2 + betaForcingCoefficient * C ^ 3

/-- The central forcing estimate from the local operator bound, the
screened shape bound, the corrected velocity and the C.6 replacement.
`Q` is the polynomial window factor and `E` is the common exponential
error. The reciprocal and graph jets require no polynomial loss. -/
theorem holder_orderNineForcing_of_suppliers {h linearized frozen shapeRem rem : ℝ → ℝ}
    {u : Cartesian → Cartesian} {e a σ κ ε C D Q E KE : ℝ} {J : Set ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hκ : 1 ≤ κ) (hκ₅ : κ ≤ 5) (hC : 0 ≤ C) (hQ : 1 ≤ Q) (hE : 0 ≤ E) (hKE : 0 ≤ KE)
    (hJ : IsOpen J) (hI : Icc (-a) a ⊆ J)
    (hInt : ∀ x ∈ J, IntervalIntegrable (frameIntegrand h u e) volume 0 x)
    (hCont : ContinuousOn (frameIntegrand h u e) J)
    (hUSmooth : ContDiffOn ℝ 8 (correctedGraphVelocity h u e) J)
    (hInvSmooth : ContDiffOn ℝ 8 (fun x => (h x)⁻¹) J)
    (hB : HolderBound (Icc (-a) a) σ D D h)
    (hbLower : ∀ z ∈ Icc (-a) a, (1 / 2 : ℝ) ≤ h z)
    (hU₀ : HolderBound (Icc (-a) a) σ (C * Q * ε) (C * Q * ε) (correctedGraphVelocity h u e))
    (hU : ∀ p : ℕ, p ≤ 8 → HolderBound (Icc (-a) a) σ (C * Q * (ε ^ max 1 (min (p : ℝ) κ) + E))
      (C * Q * (ε ^ max 1 (min (p : ℝ) κ) + E)) (iteratedDeriv p (correctedGraphVelocity h u e)))
    (hInv : ∀ q : ℕ, q ≤ 8 → HolderBound (Icc (-a) a) σ (C * ε ^ min (q : ℝ) κ)
      (C * ε ^ min (q : ℝ) κ) (iteratedDeriv q (fun x => (h x)⁻¹)))
    (hJet : ∀ r : ℕ, 1 ≤ r → r ≤ 9 → HolderBound (Icc (-a) a) σ (C * ε ^ min (r : ℝ) κ)
      (C * ε ^ min (r : ℝ) κ) (iteratedDeriv r h))
    (hTen : HolderBound (Icc (-a) a) σ (C * ε ^ κ) (C * ε ^ κ) (iteratedDeriv 10 h))
    (hP : HolderBound (Icc (-a) a) σ (C * Q * (ε ^ (κ + 1) + E))
      (C * Q * (ε ^ (κ + 1) + E)) (fun z => linearized z - frozen z))
    (hShape : HolderBound (Icc (-a) a) σ (C * Q * (ε ^ (κ + 1) + E))
      (C * Q * (ε ^ (κ + 1) + E)) shapeRem)
    (hRem : HolderBound (Icc (-a) a) σ (C * (1 + KE) * Q * E)
      (C * (1 + KE) * Q * E) (iteratedDeriv 9 rem)) :
    let W := centralForcingConstant a σ C * ((1 + KE) * Q ^ 3 * (ε ^ (κ + 1) + E))
    HolderBound (Icc (-a) a) σ W W (orderNineForcing h u e linearized frozen shapeRem rem) := by
  let F := ε ^ (κ + 1) + E
  let S := (1 + KE) * Q ^ 3 * F
  let L := 4 * (a + (2 * a) ^ (1 - σ))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hQ₃ : Q ≤ Q ^ (3 : ℕ) := le_self_pow₀ hQ (by decide)
  have hQF : Q * F ≤ Q ^ (3 : ℕ) * F := mul_le_mul_of_nonneg_right hQ₃ hF
  have hExtra : Q ^ (3 : ℕ) * F ≤ S := by
    dsimp only [S]
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hKE])
  have hPowers (j : ℕ) : C * ε ^ min (j : ℝ) κ ≤ C * Q * ε ^ min (j : ℝ) κ :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hQ) (Real.rpow_nonneg hε.le _)
  have hBeta := holder_betaLeibniz hJ hI hε hε₁ hκ hκ₅ hE hInt hCont hUSmooth hInvSmooth hU
    (fun j hj => (hInv j hj).weaken (hPowers j) (hPowers j))
    (fun j hj₁ hj₉ => (hJet j hj₁ hj₉).weaken (hPowers j) (hPowers j))
  have hForcing := holder_orderNineForcing ha hσ hσ₁ hε hB hbLower hU₀ hTen hP hShape hBeta hRem
  have hLocal : C * Q * F ≤ C * S := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQF.trans hExtra) hC
  have hPlot : Q * ε ^ (κ + 1) ≤ S :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) (zero_le_one.trans hQ)).trans (hQF.trans hExtra)
  have hFromPrimitive : 2 * L * (C * Q) * C * ε ^ (κ + 1) ≤ (2 * L * C ^ 2) * S := by
    calc
      _ = (2 * L * C ^ 2) * (Q * ε ^ (κ + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPlot (by positivity)
  have hFromBeta : betaForcingCoefficient * ((C * Q) ^ 3 * F) ≤ (betaForcingCoefficient * C ^ 3) * S := by
    calc
      _ = (betaForcingCoefficient * C ^ 3) * (Q ^ 3 * F) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExtra (mul_nonneg betaForcingCoefficient_nonneg (pow_nonneg hC _))
  have hFromRem : C * (1 + KE) * Q * E ≤ C * S := by
    have hQE : Q * E ≤ Q ^ (3 : ℕ) * F := (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg hε.le _)) (zero_le_one.trans hQ)).trans hQF
    calc
      _ = (C * (1 + KE)) * (Q * E) := by ring
      _ ≤ (C * (1 + KE)) * (Q ^ 3 * F) := mul_le_mul_of_nonneg_left hQE (by positivity)
      _ = _ := by dsimp only [S]; ring
  have hTotal := add_le_add (add_le_add (add_le_add (add_le_add hLocal hFromPrimitive) hLocal)
    hFromBeta) hFromRem
  have hCap : C * Q * F + 2 * L * (C * Q) * C * ε ^ (κ + 1) + C * Q * F +
      betaForcingCoefficient * ((C * Q) ^ 3 * F) + C * (1 + KE) * Q * E ≤
      centralForcingConstant a σ C * S := hTotal.trans_eq (by
        unfold centralForcingConstant
        dsimp only [L]
        ring)
  exact hForcing.weaken hCap hCap

/-- The estimate in the actual fixed-chart norm, with the explicit
polynomial and screened exponential factors. -/
theorem holderNorm_le_of_centralForcingBound {a σ C KE M p c ε κ : ℝ} {H : ℝ → ℝ}
    (ha : 1 ≤ a) (hM : 0 ≤ M)
    (hH : let W := C * ((1 + KE) * ((1 + M) ^ p) ^ (3 : ℕ) *
        (ε ^ (κ + 1) + Real.exp (-c * M)))
      HolderBound (Icc (-a) a) σ W W H) :
    Theorem02HolderNorm.holderNorm σ H ≤
      (2 * C) * (1 + KE) * (1 + M) ^ (3 * p) * (ε ^ (κ + 1) + Real.exp (-c * M)) := by
  have hSub : Theorem02HolderNorm.UnitChart ⊆ Icc (-a) a := fun _ hx =>
    ⟨(neg_le_neg ha).trans hx.1, hx.2.trans ha⟩
  have h := holderNorm_le_of_holderBound (hH.mono hSub)
  refine h.trans_eq ?_
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + M)]
  norm_num only [Nat.cast_ofNat]
  rw [mul_comm p 3]
  ring

end DropFormation.Manuscript.S05.WindowCentralForcing
