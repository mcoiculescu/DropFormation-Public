import DropFormation.Definitions.Evolution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Restriction and restart for the Stokes graph evolution

The time restriction and translation used in Proposition 7.1 preserve the
little Hölder time regularity and the kinematic equation. At a restart the
time derivative is taken within the translated time domain.
-/

namespace DropFormation

open Set

theorem HasGraphTimeRegularity.mono {L α : ℝ} [Fact (0 < L)]
    {times times' : Set ℝ} {h : ℝ → AddCircle L → ℝ}
    (hh : HasGraphTimeRegularity times α h) (hsub : times' ⊆ times) :
    HasGraphTimeRegularity times' α h := by
  obtain ⟨v₃, v₂, dv, hv₃, hv₂, hdv, hvals, hder⟩ := hh
  exact ⟨v₃, v₂, dv, hv₃.mono hsub, hv₂.mono hsub, hdv.mono hsub,
    fun t ht ↦ hvals t (hsub ht), fun t ht ↦ (hder t (hsub ht)).mono hsub⟩

theorem HasGraphTimeRegularity.comp_add_const {L α : ℝ} [Fact (0 < L)]
    {times times' : Set ℝ} {h : ℝ → AddCircle L → ℝ}
    (hh : HasGraphTimeRegularity times α h) (a : ℝ)
    (hmap : MapsTo (fun t : ℝ ↦ t + a) times' times) :
    HasGraphTimeRegularity times' α (fun t ↦ h (t + a)) := by
  obtain ⟨v₃, v₂, dv, hv₃, hv₂, hdv, hvals, hder⟩ := hh
  have hadd : Continuous (fun t : ℝ ↦ t + a) := continuous_id.add continuous_const
  refine ⟨fun t ↦ v₃ (t + a), fun t ↦ v₂ (t + a), fun t ↦ dv (t + a),
    hv₃.comp hadd.continuousOn hmap, hv₂.comp hadd.continuousOn hmap,
    hdv.comp hadd.continuousOn hmap, fun t ht ↦ hvals (t + a) (hmap ht), ?_⟩
  intro t ht
  have htder : HasDerivWithinAt (fun τ : ℝ ↦ τ + a) 1 times' t :=
    ((hasDerivAt_id' t).add_const a).hasDerivWithinAt
  simpa only [Function.comp_def, one_smul] using
    (hder (t + a) (hmap ht)).scomp t htder hmap

theorem KinematicOn.mono {L : ℝ} {times times' : Set ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L}
    (hk : KinematicOn times h u) (hsub : times' ⊆ times) :
    KinematicOn times' h u :=
  fun t ht z ↦ (hk t (hsub ht) z).mono hsub

theorem KinematicOn.comp_add_const {L : ℝ} {times times' : Set ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L}
    (hk : KinematicOn times h u) (a : ℝ)
    (hmap : MapsTo (fun t : ℝ ↦ t + a) times' times) :
    KinematicOn times' (fun t ↦ h (t + a)) (fun t ↦ u (t + a)) := by
  intro t ht z
  have htder : HasDerivWithinAt (fun τ : ℝ ↦ τ + a) 1 times' t :=
    ((hasDerivAt_id' t).add_const a).hasDerivWithinAt
  simpa only [Function.comp_def, mul_one] using
    (hk (t + a) (hmap ht) z).comp t htder hmap

theorem IsPositiveStokesEvolution.restrict {L η γ α T T' : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (he : IsPositiveStokesEvolution η γ α T h₀ h) (hle : T' ≤ T) :
    IsPositiveStokesEvolution η γ α T' h₀ h := by
  obtain ⟨hinit, hpos, hreg, u, p, hstokes, hkin⟩ := he
  have hsub : Ico (0 : ℝ) T' ⊆ Ico 0 T :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans_le hle⟩
  exact ⟨hinit, fun t ht ↦ hpos t (hsub ht), hreg.mono hsub, u, p,
    fun t ht ↦ hstokes t (hsub ht), hkin.mono hsub⟩

/-- The tail of a positive evolution starts from its current profile. -/
theorem IsPositiveStokesEvolution.restart {L η γ α T t₀ : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (he : IsPositiveStokesEvolution η γ α T h₀ h) (ht₀ : t₀ ∈ Ico 0 T) :
    IsPositiveStokesEvolution η γ α (T - t₀) (h t₀) (fun t ↦ h (t + t₀)) := by
  obtain ⟨_, hpos, hreg, u, p, hstokes, hkin⟩ := he
  have hmap : MapsTo (fun t : ℝ ↦ t + t₀) (Ico 0 (T - t₀)) (Ico 0 T) :=
    fun _ ht ↦ ⟨add_nonneg ht.1 ht₀.1, add_lt_of_lt_sub_right ht.2⟩
  exact ⟨by simp, fun t ht ↦ hpos (t + t₀) (hmap ht), hreg.comp_add_const t₀ hmap,
    fun t ↦ u (t + t₀), fun t ↦ p (t + t₀),
    fun t ht ↦ hstokes (t + t₀) (hmap ht), hkin.comp_add_const t₀ hmap⟩

end DropFormation
