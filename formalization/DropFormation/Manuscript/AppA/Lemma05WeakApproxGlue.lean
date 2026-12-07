import DropFormation.Manuscript.AppA.Lemma05CurvedApriori
import DropFormation.Manuscript.AppA.Lemma05WeakApprox

/-! Quantitative patch gluing for the weak-solution argument in Lemma A.5. -/

namespace DropFormation.Manuscript.AppA.Lemma05WeakApproxGlue

open Filter MeasureTheory Metric Set
open Lemma05Statement Lemma05WeakApprox

noncomputable section

/-- Quantitative uniform-radius gluing for a.e. local `HolderData` representatives:
given a bounded open set `V ⊆ Cartesian`, `ρ > 0`, `β ≥ 0`, `B ≥ 0`, and for every `c ∈ V`
a local representative `f` equal a.e. to `w_ref` on `V ∩ ball c ρ` with `HolderData` of
order `k` and budget `B`, there exists a global representative `w` equal a.e. to `w_ref` on `V`
with `HolderData V w k β (Lemma05CurvedApriori.glueUniformHolderConst k β ρ * B)`. -/
theorem glue_uniform_ball_holderData_of_ae_eq
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : Set Cartesian} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    {ρ : ℝ} (hρ : 0 < ρ)
    {k : ℕ} {β B : ℝ} (hβ₀ : 0 ≤ β) (hB : 0 ≤ B)
    (w_ref : Cartesian → F)
    (hLoc : ∀ c ∈ V, ∃ f : Cartesian → F,
      f =ᵐ[volume.restrict (V ∩ ball c ρ)] w_ref ∧
      HolderData (V ∩ ball c ρ) f k β B) :
    ∃ w : Cartesian → F,
      w =ᵐ[volume.restrict V] w_ref ∧
      HolderData V w k β (Lemma05CurvedApriori.glueUniformHolderConst k β ρ * B) := by
  classical
  by_cases hV_empty : V = ∅
  · subst hV_empty
    refine ⟨0, ?_, ?_⟩
    · simp [Filter.EventuallyEq]
    · exact Lemma05CurvedFlattening.holderData_mono
        (Lemma05CurvedFlattening.holderData_zero hV k)
        (mul_nonneg (Lemma05CurvedApriori.glueUniformHolderConst_nonneg k β ρ) hB)
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hV_empty
    have hClos_ne : (closure V).Nonempty := ⟨x₀, subset_closure hx₀⟩
    have hClos_cpt : IsCompact (closure V) := hV_bdd.isCompact_closure
    have hCover : closure V ⊆ ⋃ c : V, ball c.1 (ρ / 2) := by
      intro x hxV
      obtain ⟨c, hcV, hdist⟩ := Metric.mem_closure_iff.mp hxV (ρ / 2) (half_pos hρ)
      exact mem_iUnion.mpr ⟨⟨c, hcV⟩, by rwa [mem_ball]⟩
    obtain ⟨s, hs_cov⟩ := hClos_cpt.elim_finite_subcover
      (fun c : V => ball c.1 (ρ / 2))
      (fun _ => isOpen_ball)
      hCover
    let c_fin : s → Cartesian := fun i => i.1.1
    let r_fin : s → ℝ := fun _ => ρ
    have hCov_fin : closure V ⊆ ⋃ i : s, ball (c_fin i) (r_fin i / 2) := by
      intro x hx
      rcases mem_iUnion₂.mp (hs_cov hx) with ⟨c, hcs, hxB⟩
      exact mem_iUnion.mpr ⟨⟨c, hcs⟩, hxB⟩
    let f_loc : ∀ c : Cartesian, c ∈ V → Cartesian → F := fun c hc => (hLoc c hc).choose
    have hf_ae : ∀ c (hc : c ∈ V), f_loc c hc =ᵐ[volume.restrict (V ∩ ball c ρ)] w_ref :=
      fun c hc => (hLoc c hc).choose_spec.1
    have hf_hold : ∀ c (hc : c ∈ V), HolderData (V ∩ ball c ρ) (f_loc c hc) k β B :=
      fun c hc => (hLoc c hc).choose_spec.2
    obtain ⟨w_glob, _B_glob, _hB_glob_nn, hw_ae, hw_hold⟩ :=
      glue_open_cover_holder hV hClos_ne hβ₀
        c_fin r_fin (fun _ => hρ) hCov_fin
        w_ref (fun i : s => f_loc i.1.1 i.1.2)
        (fun i : s => (hf_hold i.1.1 i.1.2).choose)
        (fun i : s => hf_ae i.1.1 i.1.2)
        hB (fun i : s => (hf_hold i.1.1 i.1.2).choose_spec)
    have hw_cont : ContinuousOn w_glob V := hw_hold.choose.contDiffOn.continuousOn
    have hLoc_glob : ∀ c ∈ V, HolderData (V ∩ ball c ρ) w_glob k β B := by
      intro c hc
      have hO_open : IsOpen (V ∩ ball c ρ) := hV.inter isOpen_ball
      have hw_ae_O : w_glob =ᵐ[volume.restrict (V ∩ ball c ρ)] w_ref :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left hw_ae
      have hAe_eq : f_loc c hc =ᵐ[volume.restrict (V ∩ ball c ρ)] w_glob :=
        (hf_ae c hc).trans hw_ae_O.symm
      have hEq : EqOn (f_loc c hc) w_glob (V ∩ ball c ρ) :=
        Measure.eqOn_open_of_ae_eq hAe_eq hO_open
          (hf_hold c hc).choose.contDiffOn.continuousOn (hw_cont.mono inter_subset_left)
      exact Lemma05CurvedFlattening.holderData_congr hEq (hf_hold c hc)
    exact ⟨w_glob, hw_ae,
      Lemma05CurvedApriori.glue_uniform_ball_holderData hV hρ hβ₀ hB hLoc_glob⟩

end

end DropFormation.Manuscript.AppA.Lemma05WeakApproxGlue
