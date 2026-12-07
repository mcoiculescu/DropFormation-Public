import DropFormation.Manuscript.AppF.Lemma05MixedTime
import DropFormation.Manuscript.S05.WindowJointSpatialJet

/-!
# Mixed derivatives for jointly smooth window profiles

The smooth affine-centre profile supplies the joint spatial-jet
continuity required to differentiate its time equation. The spatial
derivative is taken on the whole line at each interior time.
-/

namespace DropFormation.Manuscript.S05.WindowSmoothMixedJet

open Set
open scoped ContDiff
open AppF AppF.Lemma05MixedTime
open AppF.Lemma03 (radiusFrame)
open Theorem02WindowHypotheses WindowJointSpatialJet

/-- Joint smoothness on an open time strip gives the spatial-jet
continuity used by the mixed derivative formula. -/
theorem jointSpatialJets_of_jointContDiff {J : Set ℝ} (hJ : IsOpen J)
    {h : ℝ → ℝ → ℝ} {n : ℕ}
    (hh : ContDiffOn ℝ (n : ℕ∞ω) (Function.uncurry h) (J ×ˢ univ)) :
    JointSpatialJets n (fun r : J => h r) := by
  let U : Set (ℝ × ℝ) := J ×ˢ univ
  have hU : IsOpen U := hJ.prod isOpen_univ
  constructor
  · intro r
    have hSlice : ContDiff ℝ (n : ℕ∞ω) (fun x : ℝ => ((r : ℝ), x)) := contDiff_const.prodMk contDiff_id
    exact contDiffOn_univ.mp (hh.comp hSlice.contDiffOn (fun _ _ => ⟨r.property, mem_univ _⟩))
  · intro j hj
    have hj' : (j : ℕ∞ω) ≤ n := by exact_mod_cast hj
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × ℝ) ℝ (fun _ => (0, 1))
    have hFD : ContinuousOn (iteratedFDeriv ℝ j (Function.uncurry h)) U :=
      ((hh.continuousOn_iteratedFDerivWithin hj' hU.uniqueDiffOn)).congr fun _ hp =>
        (iteratedFDerivWithin_of_isOpen j hU hp).symm
    let f (p : J × ℝ) : ℝ × ℝ := (p.1, p.2)
    have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have he : Continuous (fun p : J × ℝ => L (iteratedFDeriv ℝ j (Function.uncurry h) (f p))) :=
      L.continuous.comp (hFD.comp_continuous hf (fun p => ⟨p.1.property, mem_univ _⟩))
    apply he.congr
    intro p
    have hp : f p ∈ U := ⟨p.1.property, mem_univ _⟩
    have hReg := ((hh _ hp).contDiffAt (hU.mem_nhds hp)).of_le hj'
    have hChart : windowChart h (fun _ => 0) 0 1 p.1 = h p.1 := by
      funext x
      simp only [windowChart, physicalTime, radiusFrame, one_mul, zero_add, div_one]
    have hFormula := windowChart_spatialJet_eq (Z := fun _ => 0) (t₀ := 0) (ρ := 1)
      (t := p.1) (x := p.2) j (by simpa only [physicalTime, one_mul, zero_add] using hReg)
    rw [hChart] at hFormula
    change iteratedFDeriv ℝ j (Function.uncurry h) (p.1, p.2) (fun _ => (0, 1)) = _
    simpa only [physicalTime, one_mul, zero_add, div_one] using hFormula.symm

/-- The mixed derivative formula on an open strip, applied to the
ordinary first time derivative of the jointly smooth profile. -/
theorem hasDerivAt_iteratedDeriv_of_jointContDiff {J : Set ℝ} (hJ : IsOpen J)
    (hConv : OrdConnected J) {h : ℝ → ℝ → ℝ} {n : ℕ}
    (hh : ContDiffOn ℝ ((n : ℕ∞ω) + 1) (Function.uncurry h) (J ×ˢ univ))
    {r : ℝ} (hr : r ∈ J) (x : ℝ) :
    HasDerivAt (fun t => iteratedDeriv n (h t) x)
      (iteratedDeriv n (fun z => fderiv ℝ (Function.uncurry h) (r, z) (1, 0)) x) r := by
  let U : Set (ℝ × ℝ) := J ×ˢ univ
  have hU : IsOpen U := hJ.prod isOpen_univ
  let G (q z : ℝ) := fderiv ℝ (Function.uncurry h) (q, z) (1, 0)
  let ev := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)
  have hG : ContDiffOn ℝ (n : ℕ∞ω) (Function.uncurry G) U :=
    ev.contDiff.comp_contDiffOn (hh.fderiv_of_isOpen hU le_rfl)
  have hOrder : (n : ℕ∞ω) ≤ (n : ℕ∞ω) + 1 := by exact_mod_cast (show n ≤ n + 1 by omega)
  have hF := jointSpatialJets_of_jointContDiff hJ (hh.of_le hOrder)
  have hGJets := jointSpatialJets_of_jointContDiff hJ hG
  have hTime (t : ℝ) (ht : t ∈ J) (z : ℝ) : HasDerivWithinAt (fun s => h s z) (G t z) J t := by
    have hMem : (t, z) ∈ U := ⟨ht, mem_univ _⟩
    have hAt := (hh _ hMem).contDiffAt (hU.mem_nhds hMem)
    have hFDeriv := (hAt.differentiableAt (by simp)).hasFDerivAt
    have hPath : HasDerivAt (fun q : ℝ => (q, z)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact (hFDeriv.comp_hasDerivAt t hPath).hasDerivWithinAt
  exact (hasDerivWithinAt_iteratedDeriv_of_timeDerivative hConv hF hGJets hTime ⟨r, hr⟩ x).hasDerivAt
    (hJ.mem_nhds hr)

end DropFormation.Manuscript.S05.WindowSmoothMixedJet
