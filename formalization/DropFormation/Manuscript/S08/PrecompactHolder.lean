import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Manuscript.S08.HolderJetInterpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Little Hölder precompactness in §8.4

Arzelà–Ascoli gives simultaneous uniform approximation of the jets of orders
zero through three. A common fourth derivative bound controls the Hölder
seminorm at small distances, and uniform approximation controls it at large
distances. Completeness gives compactness of the closure in the continuation
space.
-/

namespace DropFormation.Manuscript.S08.PrecompactHolder

open Filter Set
open scoped BoundedContinuousFunction ContDiff Topology
open HolderJetInterpolation

variable {L α B : ℝ} [Fact (0 < L)]

private noncomputable def packedJets (f : LittleHolder L 3 α)
    (hf : ContDiff ℝ (4 : ℕ) (liftCircle L f)) :
    AddCircle L →ᵇ (Fin 4 → ℝ) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z j => (circleJet_periodic L j f).lift z, continuous_pi fun j =>
      continuous_quot_lift _ (hf.continuous_iteratedDeriv j (by exact_mod_cast j.isLt.le))⟩

private theorem packedJets_coe (f : LittleHolder L 3 α)
    (hf : ContDiff ℝ (4 : ℕ) (liftCircle L f)) (z : ℝ) (j : Fin 4) :
    packedJets f hf (z : AddCircle L) j = circleJet L j f z := rfl

private theorem dist_packedJets_apply_le (f : LittleHolder L 3 α)
    (hf : ContDiff ℝ (4 : ℕ) (liftCircle L f)) (hB : 0 ≤ B)
    (hJet : ∀ j ≤ 4, ∀ z, |circleJet L j f z| ≤ B) (x y : AddCircle L) :
    dist (packedJets f hf x) (packedJets f hf y) ≤ B * dist x y := by
  apply (dist_pi_le_iff (mul_nonneg hB dist_nonneg)).2
  intro j
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  obtain ⟨y, rfl⟩ := Quotient.exists_rep y
  rw [packedJets_coe, packedJets_coe, Real.dist_eq, ← Real.norm_eq_abs]
  have hD : Differentiable ℝ (circleJet L j f) :=
    hf.differentiable_iteratedDeriv j (by exact_mod_cast j.isLt)
  have hSlope (z : ℝ) : ‖deriv (circleJet L j f) z‖ ≤ B := by
    change ‖deriv (iteratedDeriv j (liftCircle L f)) z‖ ≤ B
    rw [← iteratedDeriv_succ, Real.norm_eq_abs]
    exact hJet (j + 1 : ℕ) j.isLt z
  exact periodic_norm_sub_le_mul_dist (circleJet_periodic L j f) hD hSlope x y

private theorem totallyBounded_range_packedJets {F : Set (LittleHolder L 3 α)}
    (hB : 0 ≤ B) (hSmooth : ∀ f ∈ F, ContDiff ℝ (4 : ℕ) (liftCircle L f))
    (hJet : ∀ f ∈ F, ∀ j ≤ 4, ∀ z, |circleJet L j f z| ≤ B) :
    TotallyBounded (range (fun f : F =>
      packedJets (f : LittleHolder L 3 α) (hSmooth f f.property))) := by
  let A := range (fun f : F => packedJets (f : LittleHolder L 3 α) (hSmooth f f.property))
  let box := {v : Fin 4 → ℝ | ∀ j, v j ∈ Icc (-B) B}
  have hBox : IsCompact box := isCompact_pi_infinite fun _ => isCompact_Icc
  suffices IsCompact (closure A) from this.totallyBounded.subset subset_closure
  apply BoundedContinuousFunction.arzela_ascoli box hBox A
  · rintro _ x ⟨f, rfl⟩ j
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    rw [packedJets_coe]
    exact abs_le.mp (hJet f f.property j j.isLt.le z)
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hB₁ : 0 < B + 1 := by positivity
    refine ⟨ε / (B + 1), div_pos hε hB₁, ?_⟩
    intro y hy q
    obtain ⟨f, hf⟩ := q.property
    rw [← hf]
    calc
      _ ≤ B * dist x y := dist_packedJets_apply_le (f : LittleHolder L 3 α)
        (hSmooth f f.property) hB (hJet f f.property) x y
      _ ≤ (B + 1) * dist x y :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < (B + 1) * (ε / (B + 1)) :=
        mul_lt_mul_of_pos_left ((dist_comm x y).trans_lt hy) hB₁
      _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hB₁.ne']

private theorem abs_circleJet_sub_le_dist_packedJets (f g : LittleHolder L 3 α)
    (hf : ContDiff ℝ (4 : ℕ) (liftCircle L f)) (hg : ContDiff ℝ (4 : ℕ) (liftCircle L g))
    {j : ℕ} (hj : j ≤ 3) (z : ℝ) :
    |circleJet L j f z - circleJet L j g z| ≤ dist (packedJets f hf) (packedJets g hg) := by
  let i : Fin 4 := ⟨j, Nat.lt_succ_of_le hj⟩
  let x : AddCircle L := z
  calc
    _ = dist (packedJets f hf x i) (packedJets g hg x i) := by
      rw [Real.dist_eq, packedJets_coe, packedJets_coe]
    _ ≤ dist (packedJets f hf x) (packedJets g hg x) := dist_le_pi_dist _ _ i
    _ ≤ _ := BoundedContinuousFunction.dist_coe_le_dist x

/-- Periodic (C^4) profiles with common bounds through order four are
precompact in (c^{3,alpha}(\mathbb T_L)) for (0<\alpha<1). -/
theorem isCompact_closure_of_uniform_circleJet_bounds {F : Set (LittleHolder L 3 α)}
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hSmooth : ∀ f ∈ F, ContDiff ℝ (4 : ℕ) (liftCircle L f))
    (hBounds : ∃ B : ℝ, ∀ f ∈ F, ∀ j ≤ 4, ∀ z, |circleJet L j f z| ≤ B) :
    IsCompact (closure F) := by
  obtain ⟨B₀, hB₀⟩ := hBounds
  let B := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  have hJet (f : LittleHolder L 3 α) (hf : f ∈ F) (j : ℕ) (hj : j ≤ 4) (z : ℝ) :
      |circleJet L j f z| ≤ B := (hB₀ f hf j hj z).trans (le_max_right _ _)
  let pack (f : F) := packedJets (f : LittleHolder L 3 α) (hSmooth f f.property)
  have hT : TotallyBounded (range pack) := totallyBounded_range_packedJets hB hSmooth hJet
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hLim : Tendsto (fun r : ℝ => 2 * B * r ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    have hId : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using (hId.rpow_const_nhds_zero (sub_pos.mpr hα₁)).const_mul (2 * B)
  have hPositiveRadius : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hSmallAtZero : ∀ᶠ r : ℝ in 𝓝[>] 0, 2 * B * r ^ (1 - α) < ε / 2 :=
    hLim.eventually (eventually_lt_nhds (half_pos hε))
  obtain ⟨ρ, hρ, hSmall⟩ := (hPositiveRadius.and hSmallAtZero).exists
  have hPow : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ _
  let C : ℝ := 4 + 2 / ρ ^ α
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (by norm_num) hPow.le)
  let δ := (ε / 2) / C
  have hδ : 0 < δ := div_pos (half_pos hε) hC
  have hLarge : 4 * δ + 2 * δ / ρ ^ α = ε / 2 := by
    calc
      _ = δ * C := by dsimp only [C]; ring
      _ = _ := div_mul_cancel₀ _ hC.ne'
  obtain ⟨t, htS, htFinite, htCover⟩ := Metric.finite_approx_of_totallyBounded hT δ hδ
  let preimage (q : t) : F := (htS q.property).choose
  have hPreimage (q : t) : pack (preimage q) = q := (htS q.property).choose_spec
  let _ : Finite t := htFinite.to_subtype
  refine ⟨range (fun q : t => (preimage q : LittleHolder L 3 α)), finite_range _, ?_⟩
  intro f hf
  let f' : F := ⟨f, hf⟩
  obtain ⟨q, hq, hDist⟩ := mem_iUnion₂.mp (htCover (mem_range_self f'))
  let q' : t := ⟨q, hq⟩
  let g := preimage q'
  refine mem_iUnion₂.mpr ⟨(g : LittleHolder L 3 α), mem_range_self q', ?_⟩
  have hPackDist : dist (pack f') (pack g) < δ := by
    change dist (pack f') (pack (preimage q')) < δ
    rw [hPreimage q']
    exact hDist
  have hDiff (j : ℕ) (hj : j ≤ 3) (z : ℝ) : |circleJet L j f z - circleJet L j g z| ≤ δ :=
    (abs_circleJet_sub_le_dist_packedJets f (g : LittleHolder L 3 α)
      (hSmooth f hf) (hSmooth g g.property) hj z).trans hPackDist.le
  have hFourth (z : ℝ) : |circleJet L 4 f z - circleJet L 4 g z| ≤ 2 * B := by
    calc
      _ ≤ |circleJet L 4 f z| + |circleJet L 4 g z| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (circleJet L 4 f z) (circleJet L 4 g z)
      _ ≤ 2 * B := by
        rw [two_mul]
        exact add_le_add (hJet f hf 4 le_rfl z) (hJet g g.property 4 le_rfl z)
  have hTwoB : 0 ≤ 2 * B := by positivity
  have hDistHolder := dist_le_of_jet_interpolation (f := f) (g := (g : LittleHolder L 3 α))
    hα₀.le hα₁.le hδ.le
    hTwoB hρ (hSmooth f hf) (hSmooth g g.property) hDiff hFourth
  norm_num at hDistHolder
  rw [Metric.mem_ball]
  apply hDistHolder.trans_lt
  linarith only [hSmall, hLarge]

end DropFormation.Manuscript.S08.PrecompactHolder
