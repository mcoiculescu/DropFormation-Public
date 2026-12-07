import DropFormation.Manuscript.AppF.Lemma05TaylorTime
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Order.ProjIcc

/-!
# Mixed time and label derivatives in Lemma F.5

An increment in time is the integral of the time derivative. Spatial
differentiation commutes with this integral, so the derivative at the
initial time remains a derivative within the evolution interval.
-/

namespace DropFormation.Manuscript.AppF.Lemma05MixedTime

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology
open DropFormation.Manuscript.AppF.Lemma05TaylorTime
open DropFormation.Manuscript.S02.Prop01Slab (hasDerivAt_unitIntegral)

private theorem iteratedDeriv_unitIntegral {T : Type*} [TopologicalSpace T]
    {n : ℕ} {F : (T × ℝ) → ℝ → ℝ} (hF : JointSpatialJets n F) (t : T) :
    iteratedDeriv n (fun s => ∫ v in (0 : ℝ)..1, F (t, v) s) =
      fun s => ∫ v in (0 : ℝ)..1, iteratedDeriv n (F (t, v)) s := by
  induction n generalizing F with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    have hD (s : ℝ) : HasDerivAt (fun x => ∫ v in (0 : ℝ)..1, F (t, v) x)
        (∫ v in (0 : ℝ)..1, deriv (F (t, v)) s) s := by
      refine hasDerivAt_unitIntegral (F := fun x v => F (t, v) x)
        (F' := fun x v => deriv (F (t, v)) x) s ?_ ?_ ?_
      · exact hF.continuous.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
      · exact hF.deriv.continuous.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
      · exact fun x v => ((hF.slices (t, v)).differentiable (by simp) x).hasDerivAt
    have hFirst : deriv (fun x => ∫ v in (0 : ℝ)..1, F (t, v) x) =
        fun x => ∫ v in (0 : ℝ)..1, deriv (F (t, v)) x := funext fun s => (hD s).deriv
    simp only [iteratedDeriv_succ', hFirst, ih hF.deriv]

/-- A jointly continuous time derivative with `n` spatial derivatives is
the time derivative of each of the corresponding spatial derivatives.
The time derivative is taken within the given interval. -/
theorem hasDerivWithinAt_iteratedDeriv_of_timeDerivative {times : Set ℝ} (hS : OrdConnected times)
    {F G : ℝ → ℝ → ℝ} {n : ℕ}
    (hF : JointSpatialJets n (fun (t : times) => F t))
    (hG : JointSpatialJets n (fun (t : times) => G t))
    (hTime : ∀ t ∈ times, ∀ x, HasDerivWithinAt (fun u => F u x) (G t x) times t)
    (t₀ : times) (x : ℝ) :
    HasDerivWithinAt (fun t => iteratedDeriv n (F t) x) (iteratedDeriv n (G t₀) x) times t₀ := by
  classical
  let c := projIcc (0 : ℝ) 1 zero_le_one
  let ψ (t : times) (r : ℝ) : ℝ := t₀ + (t - t₀) * (c r : ℝ)
  have hψ (t : times) (r : ℝ) : ψ t r ∈ times := by
    apply hS.uIcc_subset t₀.2 t.2
    rw [← segment_eq_uIcc (𝕜 := ℝ) (t₀ : ℝ) (t : ℝ), segment_eq_image']
    refine ⟨(c r : ℝ), (c r).2, ?_⟩
    simp only [ψ, smul_eq_mul, mul_comm]
  let φ (p : times × ℝ) : times := ⟨ψ p.1 p.2, hψ p.1 p.2⟩
  have hφ : Continuous φ := by
    have hc : Continuous c := continuous_projIcc
    exact (continuous_const.add (((continuous_subtype_val.comp continuous_fst).sub continuous_const).mul
      ((continuous_subtype_val.comp hc).comp continuous_snd))).subtype_mk _
  let B (q : times × ℝ) (y : ℝ) := G (φ q) y
  have hB : JointSpatialJets n B :=
    ⟨fun q => hG.slices (φ q), fun j hj => (hG.joint j hj).comp
      ((hφ.comp continuous_fst).prodMk continuous_snd)⟩
  let A (t : times) (y : ℝ) := ∫ v in (0 : ℝ)..1, B (t, v) y
  have hA : JointSpatialJets n A := jointSpatialJets_unitIntegral hB
  have hFcont (y : ℝ) : ContinuousOn (fun t => F t y) times :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hF.continuous.comp (continuous_id.prodMk continuous_const))
  have hGcont (y : ℝ) : ContinuousOn (fun t => G t y) times :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hG.continuous.comp (continuous_id.prodMk continuous_const))
  have hFTC_ordered (a b : times) (hab : (a : ℝ) ≤ b) (y : ℝ) :
      (∫ u in (a : ℝ)..(b : ℝ), G u y) = F b y - F a y := by
    have hI : Icc (a : ℝ) b ⊆ times := hS.out a.2 b.2
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab ((hFcont y).mono hI) ?_ ?_
    · intro u hu
      exact (hTime u (hI (Ioo_subset_Icc_self hu)) y).hasDerivAt
        (mem_of_superset (Icc_mem_nhds hu.1 hu.2) hI)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact (hGcont y).mono hI
  have hFTC (t : times) (y : ℝ) : (∫ u in (t₀ : ℝ)..(t : ℝ), G u y) = F t y - F t₀ y := by
    rcases le_total (t₀ : ℝ) (t : ℝ) with h | h
    · exact hFTC_ordered t₀ t h y
    · rw [intervalIntegral.integral_symm, hFTC_ordered t t₀ h y, neg_sub]
  have hInc (t : times) : (fun y => F t y - F t₀ y) = fun y => (t - t₀) * A t y := by
    funext y
    have hEnd : (t₀ : ℝ) + ((t : ℝ) - t₀) = t := by ring
    calc
      F t y - F t₀ y = ∫ u in (t₀ : ℝ)..(t : ℝ), G u y := (hFTC t y).symm
      _ = (t - t₀) * ∫ v in (0 : ℝ)..1, G (t₀ + (t - t₀) * v) y := by
        simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, hEnd] using
          (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (fun u => G u y)
            ((t : ℝ) - t₀) (t₀ : ℝ)).symm
      _ = _ := by
        congr 1
        refine intervalIntegral.integral_congr fun r hr => ?_
        have hI : r ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hr
        have hC : (c r : ℝ) = r := congrArg Subtype.val (projIcc_of_mem zero_le_one hI)
        simp only [B, φ, ψ, hC]
  let Aₙ (t : times) := iteratedDeriv n (A t) x
  have hAₙ : Continuous Aₙ := (hA.joint n le_rfl).comp (continuous_id.prodMk continuous_const)
  have hA₀ : Aₙ t₀ = iteratedDeriv n (G t₀) x := by
    change iteratedDeriv n (fun s => ∫ v in (0 : ℝ)..1, B (t₀, v) s) x = _
    rw [iteratedDeriv_unitIntegral hB]
    have hConst : ∀ v : ℝ, B (t₀, v) = G t₀ := by
      intro v
      simp only [B, φ, ψ, sub_self, zero_mul, add_zero]
    simp only [hConst, intervalIntegral.integral_const, sub_zero, one_smul]
  have hFormula (t : times) : iteratedDeriv n (F t) x - iteratedDeriv n (F t₀) x =
      ((t : ℝ) - t₀) * Aₙ t := by
    have he := congrArg (fun f : ℝ → ℝ => iteratedDeriv n f x) (hInc t)
    simpa only [iteratedDeriv_fun_sub (hF.slices t).contDiffAt (hF.slices t₀).contDiffAt,
      iteratedDeriv_const_mul_field, Aₙ] using he
  let Aext (t : ℝ) := if ht : t ∈ times then Aₙ ⟨t, ht⟩ else Aₙ t₀
  have hAext : ContinuousWithinAt Aext times t₀ := by
    rw [continuousWithinAt_iff_continuousAt_domRestrict Aext t₀.2]
    exact hAₙ.continuousAt.congr
      (Eventually.of_forall fun t => by simp only [Set.domRestrict, Aext, dite_eq_left t.2])
  have hAt : Aext t₀ = iteratedDeriv n (G t₀) x := by
    simpa only [Aext, dite_eq_left t₀.2] using hA₀
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hm : 𝓝[times \ {(t₀ : ℝ)}] (t₀ : ℝ) ≤ 𝓝[times] (t₀ : ℝ) := nhdsWithin_mono _ sdiff_subset
  have hLim : Tendsto Aext (𝓝[times \ {(t₀ : ℝ)}] (t₀ : ℝ)) (𝓝 (Aext t₀)) :=
    Filter.Tendsto.mono_left hAext hm
  rw [hAt] at hLim
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ∈ times ∧ t ∉ ({(t₀ : ℝ)} : Set ℝ) at ht
  obtain ⟨htS, htN⟩ := ht
  have ht₀ : t ≠ (t₀ : ℝ) := fun h => htN (mem_singleton_iff.mpr h)
  have hExt : Aext t = Aₙ ⟨t, htS⟩ := by simp only [Aext, dite_eq_left htS]
  rw [slope_def_field, hFormula ⟨t, htS⟩, hExt]
  exact (mul_div_cancel_left₀ _ (sub_ne_zero.mpr ht₀)).symm

end DropFormation.Manuscript.AppF.Lemma05MixedTime
