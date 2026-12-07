import DropFormation.Manuscript.S07.Prop01AxialTranslation

/-!
# Continuity of axial translation in the little Hölder norm

For a smooth periodic profile, the mean value theorem bounds the difference
between translations in the Hölder norm by a multiple of their displacement.
The bound extends to continuity for all little Hölder profiles by density and
the isometry of each fixed translation.
-/

namespace DropFormation.Manuscript.S07.Prop01AxialTranslationContinuity

open Set Prop01AxialTranslation
open scoped BigOperators ENNReal

noncomputable section

variable {L α : ℝ} {k : ℕ}

private theorem translateLittleHolder_dist_le_of_smooth
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {f : LittleHolder L k α}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f)) :
    ∃ C > 0, ∀ s t : ℝ, dist (translateLittleHolder s f) (translateLittleHolder t f) ≤
      C * dist s t := by
  have hbounds (i : Fin (k + 2)) : ∃ B : ℝ, ∀ z, ‖circleJet L ((i : ℕ) + 1) f z‖ ≤ B := by
    have hcont : Continuous (circleJet L ((i : ℕ) + 1) f) :=
      hf.continuous_iteratedDeriv ((i : ℕ) + 1) (by simp)
    obtain ⟨B, hB⟩ :=
      ((circleJet_periodic L ((i : ℕ) + 1) f).isBounded_of_continuous
        hL.ne' hcont).exists_norm_le
    exact ⟨B, fun z => hB _ (Set.mem_range_self z)⟩
  choose B hB using hbounds
  let M := 1 + ∑ i : Fin (k + 2), max 0 (B i)
  have hM : 0 < M := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  refine ⟨((k : ℝ) + 3) * M, by positivity, fun s t => ?_⟩
  have hf' : ContDiff ℝ (k + 1 : ℕ) (liftCircle L f) := hf.of_le (by simp)
  have hjets : ∀ j ≤ k + 1, ∀ x,
      |circleJet L j (axialTranslate s f) x - circleJet L j (axialTranslate t f) x| ≤
        M * dist s t := by
    intro j hj x
    let i : Fin (k + 2) := ⟨j, Nat.lt_succ_iff.mpr hj⟩
    have hB' : ∀ z, ‖deriv (circleJet L j f) z‖ ≤ M := by
      intro z
      change ‖deriv (iteratedDeriv j (liftCircle L f)) z‖ ≤ M
      rw [← iteratedDeriv_succ]
      calc
        _ ≤ B i := hB i z
        _ ≤ max 0 (B i) := le_max_right _ _
        _ ≤ ∑ m : Fin (k + 2), max 0 (B m) :=
          Finset.single_le_sum (fun m _ => le_max_left 0 (B m)) (Finset.mem_univ i)
        _ ≤ M := le_add_of_nonneg_left zero_le_one
    have hDiff : Differentiable ℝ (circleJet L j f) :=
      hf.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
    have hMV := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (f := circleJet L j f)
      (fun z _ => hDiff z) (fun z _ => hB' z) convex_univ
      (Set.mem_univ (x + t)) (Set.mem_univ (x + s))
    have hshift : (x + s) - (x + t) = s - t := by ring
    simpa only [circleJet_axialTranslate, Real.dist_eq, hshift, Real.norm_eq_abs] using hMV
  have hEstimate := holderEDist_le_of_jet_bounds (k := k) hα₀ hα₁
    (contDiff_axialTranslate s hf') (contDiff_axialTranslate t hf')
    (mul_nonneg hM.le dist_nonneg) hjets
  rw [dist_edist, littleHolder_edist]
  change (holderEDist L k α (axialTranslate s f) (axialTranslate t f)).toReal ≤ _
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hEstimate).trans
  rw [ENNReal.toReal_ofReal (by positivity), mul_assoc]

/-- Every little Hölder profile has a continuous translation orbit in its own norm. -/
theorem continuous_translateLittleHolder (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L k α) : Continuous (fun s : ℝ => translateLittleHolder s f) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp f.property (ε / 3) (by positivity)
  let g' : LittleHolder L k α := ⟨g, subset_closure hg⟩
  have hdist' : dist f g' < ε / 3 := hdist
  obtain ⟨C, hC, hCg⟩ := translateLittleHolder_dist_le_of_smooth hL hα₀ hα₁ (f := g') hg
  refine ⟨ε / 3 / C, by positivity, fun s hs => ?_⟩
  have hmiddle : dist (translateLittleHolder s g') (translateLittleHolder t g') < ε / 3 :=
    calc
      _ ≤ C * dist s t := hCg s t
      _ < C * (ε / 3 / C) := mul_lt_mul_of_pos_left hs hC
      _ = ε / 3 := by rw [mul_comm, div_mul_cancel₀ _ hC.ne']
  have hs' := (translateLittleHolder (L := L) (k := k) (α := α) s).isometry.dist_eq f g'
  have ht' := (translateLittleHolder (L := L) (k := k) (α := α) t).isometry.dist_eq f g'
  have htriangle := dist_triangle4 (translateLittleHolder s f) (translateLittleHolder s g')
    (translateLittleHolder t g') (translateLittleHolder t f)
  rw [dist_comm (translateLittleHolder t g') (translateLittleHolder t f), hs', ht'] at htriangle
  linarith

end

end DropFormation.Manuscript.S07.Prop01AxialTranslationContinuity
