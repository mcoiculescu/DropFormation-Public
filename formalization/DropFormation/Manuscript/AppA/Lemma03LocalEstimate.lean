import DropFormation.Manuscript.AppA.Lemma03WeakGraphTrace

/-!
The localized graph estimate underlying the bounded linear trace in Lemma
A.3. The cutoff is chosen independently of the field and equals one near
the compact boundary patch.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03LocalEstimate

open Lemma03GraphChart Lemma03GraphTransport Lemma03LocalMollify Lemma03SurfaceTrace
open Lemma03TraceCompletion Lemma03WeakCutoff Lemma03WeakExtension Lemma03WeakGraphTrace

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 1400000 in
/-- Bounded L² trace on a compact part of a fixed C¹ graph chart. -/
theorem chartCutoff_bound (μ : Measure X) [μ.IsAddHaarMeasure]
    {g : X → ℝ} (hg : ContDiff ℝ 1 g) {L M : ℝ} (hL : 0 ≤ L)
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    {P S : Set (X × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hPinner : ∀ x ∈ P, x.2 < g x.1 + L) (hS : IsCompact S) (hSP : S ⊆ P) :
    ∃ χ : (X × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ P ∧
      (∀ p ∈ S, χ =ᶠ[𝓝 p] (fun _ => 1)) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (u : (X × ℝ) → F) (D : (X × ℝ) → (X × ℝ) →L[ℝ] F),
          let Ω := graphPatch g P
          let ν := (μ.prod volume).restrict Ω
          let σ := (μ.prod volume).restrict (graphCollar g L)
          WeakDerivative (μ.prod volume) Ω u D → MemLp u 2 ν → MemLp D 2 ν →
          let U := Ω.indicator (fun x => χ x • u x)
          let J := Ω.indicator (cutoffDerivative χ u D)
          ∃ hu' : MemLp U 2 σ, ∃ hD' : MemLp J 2 σ,
          ∃ hj : graphPullbackJet hg.continuous.measurable μ L (hg.continuous_fderiv (by simp))
              hM hu' hD' ∈ collarCompletion (F := F) μ L,
            ‖surfaceTrace μ (fderiv ℝ g) hM0 hM hL ⟨_, hj⟩‖ ≤
              C * ((eLpNorm u 2 ν).toReal + (eLpNorm D 2 ν).toReal) := by
  obtain ⟨χ, hχ, hχc, hχP, hχS⟩ := exists_cutoff hS hP hSP
  let Ω := graphPatch g P
  let ν := (μ.prod volume).restrict Ω
  let σ := (μ.prod volume).restrict (graphCollar g L)
  have hΩ : IsOpen Ω := (isOpen_lt (hg.continuous.comp continuous_fst) continuous_snd).inter hP
  have hΩσ : Ω ⊆ graphCollar g L := by
    intro x hx
    exact ⟨sub_pos.mpr hx.1, sub_le_iff_le_add.mpr (by simpa [add_comm] using (hPinner x hx.2).le)⟩
  have hσΩ : σ.restrict Ω = ν := Measure.restrict_restrict_of_subset hΩσ
  let a := (eLpNorm χ ∞ ν).toReal
  let b := (eLpNorm (fderiv ℝ χ) ∞ ν).toReal
  let R := 2 * Real.sqrt (1 + M ^ 2) * (1 + M) * a * (a + b)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have ha := (hχ.continuous.memLp_top_of_hasCompactSupport hχc ν).eLpNorm_ne_top
  have hb := ((hχ1.continuous_fderiv (by simp)).memLp_top_of_hasCompactSupport (hχc.fderiv ℝ) ν).eLpNorm_ne_top
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hR0 : 0 ≤ R := by unfold R; positivity
  refine ⟨χ, hχ, hχc, hχP, hχS, Real.sqrt R, Real.sqrt_nonneg _, ?_⟩
  intro u D
  dsimp only
  intro hWeak hu hD
  obtain ⟨hu', hD', hj, htrace⟩ :=
    cutoff_trace_sq_le μ hg hL hM0 hM hP hPb hPinner hχ hχc hχP hWeak hu hD
  let U := Ω.indicator (fun x => χ x • u x)
  let J := Ω.indicator (cutoffDerivative χ u D)
  let x := (eLpNorm u 2 ν).toReal
  let y := (eLpNorm D 2 ν).toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hU : eLpNorm U 2 σ ≤ eLpNorm χ ∞ ν * eLpNorm u 2 ν := by
    unfold U
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet, hσΩ]
    exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hu.aestronglyMeasurable χ
  have hJ : eLpNorm J 2 σ ≤
      eLpNorm χ ∞ ν * eLpNorm D 2 ν + eLpNorm (fderiv ℝ χ) ∞ ν * eLpNorm u 2 ν := by
    unfold J
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (μ := σ) (p := 2)
      (f := cutoffDerivative χ u D) hΩ.measurableSet, hσΩ]
    exact eLpNorm_cutoffDerivative_le hχ1 hu.aestronglyMeasurable hD.aestronglyMeasurable
  have hUb : ‖hu'.toLp U‖ ≤ a * x := by
    have hbnd := ENNReal.toReal_mono (ENNReal.mul_ne_top ha hu.eLpNorm_ne_top) hU
    simpa only [Lp.norm_toLp, a, x, ENNReal.toReal_mul] using hbnd
  have hJb : ‖hD'.toLp J‖ ≤ a * y + b * x := by
    have h₁ := ENNReal.mul_ne_top ha hD.eLpNorm_ne_top
    have h₂ := ENNReal.mul_ne_top hb hu.eLpNorm_ne_top
    have hbnd := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) hJ
    rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul] at hbnd
    simpa only [Lp.norm_toLp, a, b, x, y] using hbnd
  have hUtot : ‖hu'.toLp U‖ ≤ a * (x + y) :=
    hUb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy0) ha0)
  have hJtot : ‖hD'.toLp J‖ ≤ (a + b) * (x + y) := by
    refine hJb.trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx0) ha0)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy0) hb0)
  let t := surfaceTrace μ (fderiv ℝ g) hM0 hM hL ⟨_, hj⟩
  have hBound : ‖t‖ ^ 2 ≤ (Real.sqrt R * (x + y)) ^ 2 := by
    calc
      _ ≤ 2 * Real.sqrt (1 + M ^ 2) * ‖hu'.toLp U‖ * ((1 + M) * ‖hD'.toLp J‖) := htrace
      _ ≤ 2 * Real.sqrt (1 + M ^ 2) * (a * (x + y)) * ((1 + M) * ((a + b) * (x + y))) := by
        gcongr
      _ = R * (x + y) ^ 2 := by unfold R; ring
      _ = (Real.sqrt R * (x + y)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hR0]
  exact ⟨hu', hD', hj, (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hBound⟩

end DropFormation.Manuscript.AppA.Lemma03LocalEstimate
