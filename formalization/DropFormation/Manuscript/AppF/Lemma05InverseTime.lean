import DropFormation.Manuscript.AppF.Lemma05SpatialJets
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Time continuity of the inverse chart jets in Lemma F.5

Differentiation with respect to the chart coordinate acts on functions
of the label by dividing their label derivative by the chart slope.
Iterating this operation expresses every inverse derivative in terms of
the forward chart jets and the inverse value, including at closed edges.
-/

namespace DropFormation.Manuscript.AppF.Lemma05InverseTime

open Filter Function Set
open scoped ContDiff Topology
open DropFormation.Manuscript.AppF.Lemma05SpatialJets

private noncomputable def inverseJet (Λ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | j + 1 => fun s => deriv (inverseJet Λ j) s * (deriv Λ s)⁻¹

private theorem inverseJet_spatialJets {T : Type*} [TopologicalSpace T]
    {Λ : T → ℝ → ℝ} {D : Set (T × ℝ)} (j k : ℕ)
    (hΛ : ContinuousSpatialJetsOn (j + k) Λ D)
    (hSlope : ∀ p ∈ D, deriv (Λ p.1) p.2 ≠ 0) :
    ContinuousSpatialJetsOn k (fun t => inverseJet (Λ t) j) D := by
  induction j generalizing k with
  | zero => exact continuousSpatialJetsOn_id
  | succ j ih =>
    have hOrder : j + (k + 1) = (j + 1) + k := by omega
    have hPrevious := ih (k + 1) (by simpa only [hOrder] using hΛ)
    have hSlopeJets := (hΛ.of_le (m := k + 1) (by omega)).deriv
    have hReciprocal : ContinuousSpatialJetsOn k (fun t s => (deriv (Λ t) s)⁻¹) D :=
      hSlopeJets.comp isClosed_singleton.isOpen_compl (contDiffOn_inv ℝ) (fun p hp => hSlope p hp)
    exact hPrevious.deriv.mul hReciprocal

/-- The closed-range inverse derivatives through order `n` are continuous
jointly in time and inverse coordinate. `UniqueDiffOn` holds for each
nondegenerate closed chart interval, including its two edges. -/
theorem continuousOn_iteratedDerivWithin_chartInverse {T : Type*} [TopologicalSpace T]
    {n : ℕ} {Λ Z : T → ℝ → ℝ} {K : T → Set ℝ}
    (hΛ : ContinuousSpatialJetsOn n Λ {p : T × ℝ | p.2 ∈ K p.1})
    (hSlope : ∀ t s, s ∈ K t → deriv (Λ t) s ≠ 0)
    (hUnique : ∀ t, UniqueDiffOn ℝ (Λ t '' K t))
    (hZ : ContinuousOn (fun p : T × ℝ => Z p.1 p.2) {p | p.2 ∈ Λ p.1 '' K p.1})
    (hMaps : ∀ t, MapsTo (Z t) (Λ t '' K t) (K t))
    (hRight : ∀ t, RightInvOn (Z t) (Λ t) (Λ t '' K t)) :
    ∀ j ≤ n, ContinuousOn (fun p : T × ℝ => iteratedDerivWithin j (Z p.1) (Λ p.1 '' K p.1) p.2)
      {p | p.2 ∈ Λ p.1 '' K p.1} := by
  let D := {p : T × ℝ | p.2 ∈ K p.1}
  let J (t : T) := Λ t '' K t
  let D' := {p : T × ℝ | p.2 ∈ J p.1}
  have hSlope' (p : T × ℝ) (hp : p ∈ D) : deriv (Λ p.1) p.2 ≠ 0 :=
    hSlope p.1 p.2 hp
  have hMap : MapsTo (fun p : T × ℝ => (p.1, Z p.1 p.2)) D' D :=
    fun p hp => hMaps p.1 hp
  have hPair : ContinuousOn (fun p : T × ℝ => (p.1, Z p.1 p.2)) D' :=
    continuous_fst.continuousOn.prodMk hZ
  have hFormula (j : ℕ) (hj : j ≤ n) (t : T) :
      EqOn (iteratedDerivWithin j (Z t) (J t)) (inverseJet (Λ t) j ∘ Z t) (J t) := by
    induction j with
    | zero =>
      intro y _
      simp only [iteratedDerivWithin_zero, inverseJet, comp_apply, id_eq]
    | succ j ih =>
      intro y hy
      have hXY := hMaps t hy
      have hZn : ContinuousWithinAt (Z t) (J t) y := by
        have hz : ContinuousOn (Z t) (J t) := hZ.comp
          (continuous_const.prodMk continuous_id).continuousOn (fun v hv => hv)
        exact hz y hy
      have hD : HasDerivAt (Λ t) (deriv (Λ t) (Z t y)) (Z t y) := by
        have hC := (hΛ.of_le (m := 1) (by omega)).1 (t, Z t y) hXY
        exact (hC.differentiableAt (by simp)).hasDerivAt
      have hNe := hSlope t (Z t y) hXY
      have hJ : ∀ᶠ v in 𝓝[J t] y, v ∈ J t := self_mem_nhdsWithin
      have hT : Tendsto (Z t) (𝓝[J t] y) (𝓝[K t] (Z t y)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hZn, hJ.mono (fun _ hv => hMaps t hv)⟩
      have hZD : HasDerivWithinAt (Z t) (deriv (Λ t) (Z t y))⁻¹ (J t) y := by
        have hInv := HasFDerivWithinAt.of_local_left_inverse hT
          (hD.hasFDerivAt_equiv hNe).hasFDerivWithinAt hy
          (hJ.mono (fun _ hv => hRight t hv))
        simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply_symm,
          Units.val_inv_eq_inv_val, Units.val_mk0, one_mul] using hInv.hasDerivWithinAt
      have hF := inverseJet_spatialJets j 1 (hΛ.of_le (by omega)) hSlope'
      have hFD := ((hF.1 (t, Z t y) hXY).differentiableAt (by simp)).hasDerivAt
      have hComposition := (hFD.comp_hasDerivWithinAt y hZD).derivWithin (hUnique t y hy)
      rw [iteratedDerivWithin_succ, derivWithin_congr (ih (by omega)) (ih (by omega) hy)]
      exact hComposition
  intro j hj
  have hF := inverseJet_spatialJets j 0 (hΛ.of_le (by simpa using hj)) hSlope'
  exact (hF.continuousOn.comp hPair hMap).congr (fun p hp => hFormula j hj p.1 hp)

/-- Subtracting the moving centre and dividing by the positive length
preserves the closed-range jets of the normalized inverse `𝒮`. -/
theorem continuousOn_iteratedDerivWithin_normalizedInverse {T : Type*} [TopologicalSpace T]
    {n : ℕ} {Z : T → ℝ → ℝ} {J : T → Set ℝ} {center length : T → ℝ}
    (hCenter : Continuous center) (hLength : Continuous length) (hPositive : ∀ t, 0 < length t)
    (hZ : ∀ j ≤ n, ContinuousOn (fun p : T × ℝ => iteratedDerivWithin j (Z p.1) (J p.1) p.2)
      {p | p.2 ∈ J p.1}) :
    ∀ j ≤ n, ContinuousOn (fun p : T × ℝ =>
      iteratedDerivWithin j (fun y => (Z p.1 y - center p.1) / length p.1) (J p.1) p.2)
        {p | p.2 ∈ J p.1} := by
  intro j hj
  have hc : Continuous (fun p : T × ℝ => center p.1) := hCenter.comp continuous_fst
  have hl : Continuous (fun p : T × ℝ => length p.1) := hLength.comp continuous_fst
  have hlInv := hl.inv₀ (fun p => (hPositive p.1).ne')
  cases j with
  | zero =>
    simp only [iteratedDerivWithin_zero]
    exact ((hZ 0 hj).sub hc.continuousOn).div hl.continuousOn (fun q _ => (hPositive q.1).ne')
  | succ j =>
    have hFormula (t : T) : (fun y => (Z t y - center t) / length t) =
        fun y => -(center t / length t) + (length t)⁻¹ * Z t y := by
      funext y
      rw [sub_div, div_eq_mul_inv, div_eq_mul_inv]
      ring
    refine (hlInv.continuousOn.mul (hZ (j + 1) hj)).congr (fun p _ => ?_)
    rw [hFormula, iteratedDerivWithin_const_add (Nat.zero_lt_succ j), iteratedDerivWithin_const_mul_field]
    rfl

end DropFormation.Manuscript.AppF.Lemma05InverseTime
