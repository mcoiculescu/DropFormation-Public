import DropFormation.Manuscript.AppA.Lemma02ZeroTrace
import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppC.Lemma03GlobalCompletion
import DropFormation.Manuscript.AppC.Lemma03StrainHilbert

/-!
# The closed strain space of an infinite tube

The slab Korn estimates control global gradient differences and local
velocity differences. The limit of a Cauchy sequence of strains is then
represented by a weak velocity on the whole tube. The closed local
constraints impose the symmetry and fix the central translation.
-/

namespace DropFormation.Manuscript.AppC.Lemma03StrainRange

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (GradientLp strainLp)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakDerivative_add weakDerivative_congr weakDerivative_const_smul weakDerivative_zero)
open Lemma03Exhaustion Lemma03GlobalCompletion Lemma03StrainHilbert
open scoped Topology

noncomputable section

abbrev StrainLp (Ω : Set Cartesian) := Lp Columns 2 (volume.restrict Ω)

abbrev VelocityLp (Ω : Set Cartesian) := Lp Cartesian 2 (volume.restrict Ω)

abbrev Constraint (Ω : Set Cartesian) := ∀ n : ℕ, Submodule ℝ (VelocityLp (centeredCut Ω n))

def strainCoordinates (Ω : Set Cartesian) : GradientLp Ω →L[ℝ] StrainLp Ω :=
  (columns.compLpL 2 (volume.restrict Ω)).comp (strainLp Ω)

structure EnergyRep (Ω : Set Cartesian) (K : Constraint Ω) where
  velocity : Cartesian → Cartesian
  gradient : GradientLp Ω
  memVelocity : ∀ n, MemLp velocity 2 (volume.restrict (centeredCut Ω n))
  weak : ∀ n, WeakDerivative volume (centeredCut Ω n) velocity gradient
  constraint : ∀ n, (memVelocity n).toLp velocity ∈ K n

namespace EnergyRep

variable {Ω : Set Cartesian} {K : Constraint Ω}

def localVelocity (u : EnergyRep Ω K) (n : ℕ) : VelocityLp (centeredCut Ω n) :=
  (u.memVelocity n).toLp u.velocity

private theorem memGradient (u : EnergyRep Ω K) (n : ℕ) :
    MemLp u.gradient 2 (volume.restrict (centeredCut Ω n)) :=
  (Lp.memLp u.gradient).mono_measure (Measure.restrict_mono_set volume fun _ hx => hx.1)

def zero : EnergyRep Ω K where
  velocity := 0
  gradient := 0
  memVelocity _ := MemLp.zero
  weak n := weakDerivative_congr (weakDerivative_zero volume (centeredCut Ω n)) EventuallyEq.rfl
    ((Lp.coeFn_zero _ 2 (volume.restrict Ω)).filter_mono (ae_mono (Measure.restrict_mono_set volume
      (show centeredCut Ω n ⊆ Ω from fun _ hx => hx.1)))).symm
  constraint n := by simpa only [MemLp.toLp_zero] using (K n).zero_mem

def add (u v : EnergyRep Ω K) : EnergyRep Ω K where
  velocity := u.velocity + v.velocity
  gradient := u.gradient + v.gradient
  memVelocity n := (u.memVelocity n).add (v.memVelocity n)
  weak n := weakDerivative_congr (weakDerivative_add (u.weak n) (v.weak n)
    (u.memVelocity n) (v.memVelocity n) (u.memGradient n) (v.memGradient n)) EventuallyEq.rfl
    ((Lp.coeFn_add u.gradient v.gradient).filter_mono (ae_mono (Measure.restrict_mono_set volume
      (show centeredCut Ω n ⊆ Ω from fun _ hx => hx.1)))).symm
  constraint n := by
    rw [MemLp.toLp_add (u.memVelocity n) (v.memVelocity n)]
    exact (K n).add_mem (u.constraint n) (v.constraint n)

def smul (a : ℝ) (u : EnergyRep Ω K) : EnergyRep Ω K where
  velocity := a • u.velocity
  gradient := a • u.gradient
  memVelocity n := (u.memVelocity n).const_smul a
  weak n := weakDerivative_congr (weakDerivative_const_smul (u.weak n) a) EventuallyEq.rfl
    ((Lp.coeFn_smul a u.gradient).filter_mono (ae_mono (Measure.restrict_mono_set volume
      (show centeredCut Ω n ⊆ Ω from fun _ hx => hx.1)))).symm
  constraint n := by
    rw [MemLp.toLp_const_smul a (u.memVelocity n)]
    exact (K n).smul_mem a (u.constraint n)

theorem localVelocity_sub (u v : EnergyRep Ω K) (n : ℕ) :
    (add u (smul (-1) v)).localVelocity n = u.localVelocity n - v.localVelocity n := by
  change ((u.memVelocity n).add ((v.memVelocity n).const_smul (-1 : ℝ))).toLp
      (u.velocity + (-1 : ℝ) • v.velocity) =
    (u.memVelocity n).toLp u.velocity - (v.memVelocity n).toLp v.velocity
  rw [MemLp.toLp_add (u.memVelocity n) ((v.memVelocity n).const_smul (-1 : ℝ)),
    MemLp.toLp_const_smul (-1 : ℝ) (v.memVelocity n), neg_one_smul, sub_eq_add_neg]

end EnergyRep

def strainSubmodule (Ω : Set Cartesian) (K : Constraint Ω) : Submodule ℝ (StrainLp Ω) where
  carrier := {S | ∃ u : EnergyRep Ω K, strainCoordinates Ω u.gradient = S}
  zero_mem' := ⟨EnergyRep.zero, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u.add v, map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨u, rfl⟩
    exact ⟨u.smul a, map_smul _ _ _⟩

private theorem cauchySeq_of_dist_bound {V W : Type*} [MetricSpace V] [MetricSpace W]
    {v : ℕ → V} {w : ℕ → W} (hw : CauchySeq w) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m n, dist (v m) (v n) ≤ C * dist (w m) (w n)) : CauchySeq v := by
  rw [Metric.cauchySeq_iff] at hw ⊢
  intro ε hε
  let D := 1 + C
  have hD : 0 < D := by dsimp only [D]; linarith
  obtain ⟨N, hN⟩ := hw (ε / D) (div_pos hε hD)
  refine ⟨N, fun m hm n hn => (h m n).trans_lt ?_⟩
  calc
    _ ≤ D * dist (w m) (w n) := mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) dist_nonneg
    _ < D * (ε / D) := mul_lt_mul_of_pos_left (hN m hm n hn) hD
    _ = ε := mul_div_cancel₀ ε hD.ne'

/-- The quantitative local and global Korn estimates give closedness in
the global strain Hilbert space. -/
theorem isClosed_strainSubmodule {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) (K : Constraint Ω)
    (hClosed : ∀ n, IsClosed (K n : Set (VelocityLp (centeredCut Ω n))))
    {C : ℝ} (hC : 0 ≤ C) {Ccut : ℕ → ℝ} (hCut : ∀ n, 0 ≤ Ccut n)
    (hGradient : ∀ u : EnergyRep Ω K, ‖u.gradient‖ ≤ C * ‖strainCoordinates Ω u.gradient‖)
    (hVelocity : ∀ (n : ℕ) (u : EnergyRep Ω K),
      ‖u.localVelocity n‖ ≤ Ccut n * ‖strainCoordinates Ω u.gradient‖) :
    IsClosed (strainSubmodule Ω K : Set (StrainLp Ω)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro S S₀ hS hLim
  choose u hu using (show ∀ n, ∃ u : EnergyRep Ω K,
    strainCoordinates Ω u.gradient = S n from hS)
  have hSC : CauchySeq S := hLim.cauchySeq
  have hA : CauchySeq (fun n => (u n).gradient) := cauchySeq_of_dist_bound hSC hC fun m n => by
    have hb := hGradient ((u m).add ((u n).smul (-1)))
    simpa only [EnergyRep.add, EnergyRep.smul, map_add, map_smul, map_sub, neg_one_smul,
      ← sub_eq_add_neg, dist_eq_norm, hu] using hb
  obtain ⟨D, hD⟩ := cauchySeq_tendsto_of_complete hA
  have hV (n : ℕ) : CauchySeq (fun j => (u j).localVelocity n) :=
    cauchySeq_of_dist_bound hSC (hCut n) fun i j => by
      have hb := hVelocity n ((u i).add ((u j).smul (-1)))
      rw [EnergyRep.localVelocity_sub] at hb
      simpa only [EnergyRep.add, EnergyRep.smul, map_add, map_smul, map_sub,
        neg_one_smul, ← sub_eq_add_neg, dist_eq_norm, hu] using hb
  obtain ⟨v, hv, hv₂, hvLim⟩ := exists_weakDerivative_of_cauchy_cuts hΩ
    (fun j => (u j).velocity) (fun j => (u j).gradient) D hD
    (fun j n => (u j).memVelocity n) (fun j n => (u j).weak n) hV
  have hRes (n : ℕ) : WeakDerivative volume (centeredCut Ω n) v D :=
    AppA.Lemma03EndExtension.weakDerivative_restrict (fun _ hx => hx.1) hv
  let V : EnergyRep Ω K := ⟨v, D, hv₂, hRes, fun n =>
    (hClosed n).mem_of_tendsto (hvLim n) (Eventually.of_forall fun j => (u j).constraint n)⟩
  have hImage : Tendsto S atTop (𝓝 (strainCoordinates Ω D)) := by
    have h := ((strainCoordinates Ω).continuous.tendsto D).comp hD
    simpa only [Function.comp_def, hu] using h
  exact ⟨V, tendsto_nhds_unique hImage hLim⟩

end

end DropFormation.Manuscript.AppC.Lemma03StrainRange
