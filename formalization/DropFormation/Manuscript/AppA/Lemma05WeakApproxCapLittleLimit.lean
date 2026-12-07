import DropFormation.Manuscript.AppA.Lemma05WeakApproxCapLittle
import DropFormation.Manuscript.AppA.Lemma05WeakApproxCauchy

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

open Filter MeasureTheory Metric Set
open Lemma05Statement Lemma05HalfSpaceTraction Lemma05NormalShear Lemma05WeakApproxCauchy
open scoped ENNReal Topology

/-- The two limits in the exact cap sequence are little Hölder once the
physical comparison estimates are available on the fixed smaller patch. -/
theorem NormalizedWallCapSequence.littleLimits_of_comparison
    {η β R r_flat B r R' K Kφ s t : ℝ} {k : ℕ} {a : Transverse → ℝ} {w : Transverse}
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
    (S : NormalizedWallCapSequence η β k R r_flat B a w u p)
    (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hrR : r < R') (hK : 0 ≤ K) (hKφ : 0 ≤ Kφ)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ r_flat)
    (hComparison : ∀ (ur : ℕ → Cartesian → Cartesian) (pr : ℕ → Cartesian → ℝ),
      (∀ᶠ n in atTop, ur n =ᵐ[volume.restrict (flatCapPatch r_flat)] (fun x => S.u_n n (x + S.z₀)) ∧
        pr n =ᵐ[volume.restrict (flatCapPatch r_flat)] (fun x => S.p_n n (x + S.z₀)) ∧
        HolderData (flatCapPatch r_flat) (ur n) (k + 1) β B ∧
        HolderData (flatCapPatch r_flat) (pr n) k β B) →
      CurvedReferenceDifferenceTail η β k r R' K Kφ (flatCapPatch t) ur pr) :
    ∃ (ur : Cartesian → Cartesian) (pr : Cartesian → ℝ) (Bur Bpr : ℝ),
      ur =ᵐ[volume.restrict (flatCapPatch s)] (fun x => u (shear S.a_ext (x + S.z₀))) ∧
      pr =ᵐ[volume.restrict (flatCapPatch s)] (fun x => p (shear S.a_ext (x + S.z₀))) ∧
      HolderData (flatCapPatch s) ur (k + 1) β Bur ∧ HolderData (flatCapPatch s) pr k β Bpr ∧
      LittleData (flatCapPatch s) ur (k + 1) β ∧ LittleData (flatCapPatch s) pr k β := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp (S.eventually_flat_rep_little hη hβ₀ hβ₁)
  have hChoice (n : ℕ) : ∃ ur pr, N ≤ n →
      ur =ᵐ[volume.restrict (flatCapPatch r_flat)] (fun x => S.u_n n (x + S.z₀)) ∧
      pr =ᵐ[volume.restrict (flatCapPatch r_flat)] (fun x => S.p_n n (x + S.z₀)) ∧
      HolderData (flatCapPatch r_flat) ur (k + 1) β B ∧
      LittleData (flatCapPatch r_flat) ur (k + 1) β ∧
      HolderData (flatCapPatch r_flat) pr k β B ∧ LittleData (flatCapPatch r_flat) pr k β := by
    by_cases hn : N ≤ n
    · obtain ⟨ur, pr, hU, hP, hUH, hUL, hPH, hPL⟩ := hN n hn
      exact ⟨ur, pr, fun _ => ⟨hU, hP, hUH, hUL, hPH, hPL⟩⟩
    · exact ⟨0, 0, fun h => (hn h).elim⟩
  choose ur pr hRep using hChoice
  have hRepSmall : flatCapPatch t ⊆ flatCapPatch r_flat := inter_subset_inter_right _ (ball_subset_ball ht)
  have hRegOpen : IsOpen (flatCapPatch t) := isOpen_halfSpace.inter isOpen_ball
  have hμ : volume.restrict (flatCapPatch t) ≤ volume.restrict (flatCapPatch r_flat) :=
    Measure.restrict_mono hRepSmall le_rfl
  have hCompare := hComparison ur pr (eventually_atTop.mpr ⟨N, fun n hn =>
    let ⟨hU, hP, hUH, _, hPH, _⟩ := hRep n hn
    ⟨hU, hP, hUH, hPH⟩⟩)
  have hReg : ∀ᶠ n in atTop, HolderData (flatCapPatch t) (ur n) (k + 1) β B ∧
      LittleData (flatCapPatch t) (ur n) (k + 1) β ∧ HolderData (flatCapPatch t) (pr n) k β B ∧
      LittleData (flatCapPatch t) (pr n) k β := by
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    obtain ⟨_, _, hUH, hUL, hPH, hPL⟩ := hRep n hn
    exact ⟨Lemma05CurvedFlattening.holderData_restrict hRegOpen hRepSmall hUH,
      Lemma05CurvedFlattening.littleData_restrict hRegOpen hRepSmall hUL,
      Lemma05CurvedFlattening.holderData_restrict hRegOpen hRepSmall hPH,
      Lemma05CurvedFlattening.littleData_restrict hRegOpen hRepSmall hPL⟩
  have hLim {F : Type} [NormedAddCommGroup F] {v : ℕ → Cartesian → F} {g : Cartesian → F}
      {raw : ℕ → Cartesian → F}
      (hRaw : Tendsto (fun n => eLpNorm (fun x => raw n x - g x) 2
        (volume.restrict (flatCapPatch r_flat))) atTop (𝓝 0))
      (hAe : ∀ᶠ n in atTop, v n =ᵐ[volume.restrict (flatCapPatch r_flat)] raw n) :
      Tendsto (fun n => eLpNorm (fun x => v n x - g x) 2 (volume.restrict (flatCapPatch t))) atTop (𝓝 0) := by
    have hRawSmall : Tendsto (fun n => eLpNorm (fun x => raw n x - g x) 2 (volume.restrict (flatCapPatch t)))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRaw (fun _ => zero_le)
        (fun n => eLpNorm_mono_measure (fun x => raw n x - g x) hμ)
    refine hRawSmall.congr' ?_
    filter_upwards [hAe] with n hn
    have hn' : ∀ᵐ x ∂volume.restrict (flatCapPatch t), v n x = raw n x := ae_mono hμ hn
    exact eLpNorm_congr_ae (Filter.Eventually.mono hn' fun x hx => congrArg (fun y => y - g x) hx.symm)
  have hLu := hLim S.velocity_convergence (eventually_atTop.mpr ⟨N, fun n hn => (hRep n hn).1⟩)
  have hLp := hLim S.pressure_convergence (eventually_atTop.mpr ⟨N, fun n hn => (hRep n hn).2.1⟩)
  exact halfBall_littleLimits_of_curved_reference_differences hη hβ₀ hβ₁ hr hrR hK hKφ hs hst
    hCompare hReg (S.velocity_limit_memLp.mono_measure hμ) (S.pressure_limit_memLp.mono_measure hμ) hLu hLp

end DropFormation.Manuscript.AppA.Lemma05WeakApprox
