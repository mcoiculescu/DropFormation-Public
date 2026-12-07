import DropFormation.Definitions.Evolution
import Mathlib.Topology.CompactOpen

/-!
# The affine restart candidate in Proposition 7.1

On a closed local time interval the graph defines a continuous path in
the little Hölder space. Time rescaling and axial translation therefore
give a continuous family of paths near the unshifted restart.
-/

namespace DropFormation.Manuscript.S07.Prop01AffineRestartCandidate

open Filter Set
open scoped Topology

/-- Strong continuity of a family of isometries gives joint continuity in
the parameter and the point being moved. -/
theorem continuous_uncurry_of_isometry {P X : Type*} [PseudoMetricSpace P] [PseudoMetricSpace X]
    {shift : P → X → X} (hIso : ∀ a, Isometry (shift a))
    (hOrbit : ∀ v, Continuous (fun a ↦ shift a v)) :
    Continuous (fun p : P × X ↦ shift p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ Metric.continuousAt_iff.mpr ?_
  intro ε hε
  have hε' : 0 < ε / 2 := half_pos hε
  have hParam : ContinuousAt (fun q : P × X ↦ shift q.1 p.2) p :=
    (hOrbit p.2).continuousAt.comp continuous_fst.continuousAt
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.mp hParam (ε / 2) hε'
  refine ⟨min δ (ε / 2), lt_min hδ hε', ?_⟩
  intro q hq
  have hv : dist q.2 p.2 < ε / 2 := by
    have hle : dist q.2 p.2 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_right _ _
    exact hle.trans_lt (lt_min_iff.mp hq).2
  have hMove : dist (shift q.1 q.2) (shift q.1 p.2) < ε / 2 := by
    rwa [(hIso q.1).dist_eq]
  have hChange := hClose (lt_min_iff.mp hq).1
  exact (dist_triangle _ (shift q.1 p.2) _).trans_lt
    ((add_lt_add hMove hChange).trans_eq (add_halves ε))

/-- The actual little Hölder graph-time regularity gives a continuous
candidate path family. Near speed `1` and drift `0`, the path has exactly
the claimed affine time and axial shifts throughout the local interval. -/
theorem exists_continuous_affine_restart_candidate
    {L α T t₀ ℓ : ℝ} [Fact (0 < L)] {h : ℝ → AddCircle L → ℝ}
    (hReg : HasGraphTimeRegularity (Ico 0 T) α h)
    (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hRoom : t₀ + ℓ < T)
    (shift : ℝ → LittleHolder L 3 α → LittleHolder L 3 α)
    (hShiftCont : Continuous (fun p : ℝ × LittleHolder L 3 α ↦ shift p.1 p.2))
    (hShift : ∀ (a : ℝ) (v : LittleHolder L 3 α) (z : ℝ),
      liftCircle L (shift a v) z = liftCircle L v (z + a)) :
    ∃ W : (ℝ × ℝ) → C(Icc (0 : ℝ) ℓ, LittleHolder L 3 α), Continuous W ∧
      ∀ᶠ qb in 𝓝 ((1, 0) : ℝ × ℝ), ∀ (τ : Icc (0 : ℝ) ℓ) (z : ℝ),
        liftCircle L (W qb τ) z =
          liftCircle L (h (t₀ + qb.1 * (τ : ℝ))) (z + qb.2 * (τ : ℝ)) := by
  obtain ⟨values, _, _, hValuesCont, _, _, hValues, _⟩ := hReg
  obtain ⟨T₁, hBelow, hAbove⟩ := exists_between hRoom
  have hT₁ : 0 < T₁ := (add_pos_of_nonneg_of_pos ht₀ hℓ).trans hBelow
  let clamp (t : ℝ) := max 0 (min T₁ t)
  have hClampCont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hClampMem (t : ℝ) : clamp t ∈ Ico 0 T :=
    ⟨le_max_left _ _,
      (max_le hT₁.le (min_le_left T₁ t)).trans_lt hAbove⟩
  let valuesExt (t : ℝ) := values (clamp t)
  have hValuesExtCont : Continuous valuesExt :=
    hValuesCont.comp_continuous hClampCont hClampMem
  let J := Icc (0 : ℝ) ℓ
  have hTau : Continuous (fun p : (ℝ × ℝ) × J ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hQ : Continuous (fun p : (ℝ × ℝ) × J ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have hB : Continuous (fun p : (ℝ × ℝ) × J ↦ p.1.2) :=
    continuous_snd.comp continuous_fst
  let F : C((ℝ × ℝ) × J, LittleHolder L 3 α) :=
    ⟨fun p ↦ shift (p.1.2 * (p.2 : ℝ)) (valuesExt (t₀ + p.1.1 * (p.2 : ℝ))),
      hShiftCont.comp ((hB.mul hTau).prodMk
        (hValuesExtCont.comp (continuous_const.add (hQ.mul hTau))))⟩
  refine ⟨F.curry, F.curry.continuous, ?_⟩
  have hFirst : ContinuousAt Prod.fst ((1, 0) : ℝ × ℝ) := continuous_fst.continuousAt
  have hQPos : ∀ᶠ qb in 𝓝 ((1, 0) : ℝ × ℝ), 0 < qb.1 :=
    hFirst.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 from one_pos))
  have hEndpoint :
      ContinuousAt (fun qb : ℝ × ℝ ↦ t₀ + qb.1 * ℓ) ((1, 0) : ℝ × ℝ) :=
    (continuous_const.add (continuous_fst.mul continuous_const)).continuousAt
  have hBase : t₀ + ((1, 0) : ℝ × ℝ).1 * ℓ < T₁ := by
    simpa only [one_mul] using hBelow
  have hEndNear : ∀ᶠ qb in 𝓝 ((1, 0) : ℝ × ℝ), t₀ + qb.1 * ℓ < T₁ :=
    hEndpoint.eventually (Iio_mem_nhds hBase)
  filter_upwards [hQPos, hEndNear] with qb hq hEnd
  intro τ z
  let t := t₀ + qb.1 * (τ : ℝ)
  have ht₀' : 0 ≤ t := add_nonneg ht₀ (mul_nonneg hq.le τ.2.1)
  have htLe : t ≤ t₀ + qb.1 * ℓ :=
    add_le_add (le_refl t₀) (mul_le_mul_of_nonneg_left τ.2.2 hq.le)
  have ht₁ : t < T₁ := htLe.trans_lt hEnd
  have hClamp : clamp t = t := by
    unfold clamp
    rw [min_eq_right ht₁.le, max_eq_right ht₀']
  rw [ContinuousMap.curry_apply]
  change liftCircle L (shift (qb.2 * (τ : ℝ)) (values (clamp t))) z =
    liftCircle L (h t) (z + qb.2 * (τ : ℝ))
  rw [hShift, hClamp]
  exact congrFun (hValues t ⟨ht₀', ht₁.trans hAbove⟩).1
    ((z + qb.2 * (τ : ℝ) : ℝ) : AddCircle L)

end DropFormation.Manuscript.S07.Prop01AffineRestartCandidate
