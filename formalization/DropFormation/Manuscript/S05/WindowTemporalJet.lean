import DropFormation.Manuscript.S05.WindowJointSpatialJet

/-!
# Spatial jets along the moving centre

At a given time, the time derivative of the spatial jet depends on the
centre and its derivative at that time. The affine path with the same
tangent therefore gives the same derivative.
-/

namespace DropFormation.Manuscript.S05.WindowTemporalJet

open Filter Set
open scoped ContDiff Topology
open AppC.Lemma06Cutoff Theorem02WindowHypotheses WindowJointSpatialJet

/-- The physical spatial jet viewed as a scalar function of the physical
time and axial location, with the exact normalization. -/
noncomputable def physicalSpatialJet (h : ℝ → ℝ → ℝ) (ρ : ℝ) (n : ℕ)
    (p : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ n (Function.uncurry h) p (fun _ => (0, ρ)) / ρ

/-- Time differentiation of one spatial jet in the actual radius frame. -/
theorem hasDerivAt_windowChart_spatialJet {h : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}
    {a b t₀ ρ t x d : ℝ} (n : ℕ)
    (hh : ContDiffOn ℝ ((1 : ℕ∞ω) + (n : ℕ∞ω)) (Function.uncurry h) (Ioo a b ×ˢ univ))
    (ht : physicalTime t₀ ρ t ∈ Ioo a b) (hZ : HasDerivAt Z d t) :
    HasDerivAt (fun q => iteratedDeriv n (windowChart h Z t₀ ρ q) x)
      (fderiv ℝ (physicalSpatialJet h ρ n) (physicalTime t₀ ρ t, Z t + ρ * x) (ρ, d)) t := by
  let p (q : ℝ) : ℝ × ℝ := (physicalTime t₀ ρ q, Z q + ρ * x)
  let U : Set (ℝ × ℝ) := Ioo a b ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hpU : p t ∈ U := ⟨ht, mem_univ _⟩
  have hp : HasDerivAt p (ρ, d) t := by
    have hClock : HasDerivAt (physicalTime t₀ ρ) ρ t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hZero : (fun h : ℝ => physicalTime t₀ ρ (t + h) - physicalTime t₀ ρ t - h • ρ) = 0 := by
        funext h
        simp only [physicalTime, smul_eq_mul, Pi.zero_apply]
        ring
      rw [hZero]
      exact Asymptotics.isLittleO_zero _ _
    exact hClock.prodMk (hZ.add_const (ρ * x))
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) ℝ (fun _ => (0, ρ))
  have hPhys := (hh _ hpU).contDiffAt (hU.mem_nhds hpU)
  have hDiff := (hPhys.iteratedFDeriv_right (m := 1) (i := n) le_rfl).differentiableAt_one
  have hJet : DifferentiableAt ℝ (physicalSpatialJet h ρ n) (p t) := by
    change DifferentiableAt ℝ
      (fun q => ev (iteratedFDeriv ℝ n (Function.uncurry h) q) / ρ) (p t)
    simp_rw [div_eq_mul_inv]
    exact ((ev.hasFDerivAt (x := iteratedFDeriv ℝ n (Function.uncurry h) (p t))).comp (p t)
      hDiff.hasFDerivAt).differentiableAt.mul_const ρ⁻¹
  apply (hJet.hasFDerivAt.comp_hasDerivAt t hp).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually_mem (hU.mem_nhds hpU)] with q hq
  have hOrder : (n : ℕ∞ω) ≤ (1 : ℕ∞ω) + (n : ℕ∞ω) := by
    exact_mod_cast (show n ≤ 1 + n by omega)
  exact windowChart_spatialJet_eq n (((hh _ hq).contDiffAt (hU.mem_nhds hq)).of_le hOrder)

/-- Two centres with the same tangent at the time in question give the
same spatial-jet time derivative on the inner window. -/
theorem deriv_localizedWindow_spatialJet_eq_of_same_tangent {h : ℝ → ℝ → ℝ} {Z W : ℝ → ℝ}
    {a b t₀ ρ t x d M : ℝ} (n : ℕ)
    (hh : ContDiffOn ℝ ((1 : ℕ∞ω) + (n : ℕ∞ω)) (Function.uncurry h) (Ioo a b ×ˢ univ))
    (ht : physicalTime t₀ ρ t ∈ Ioo a b) (hZ : HasDerivAt Z d t) (hW : HasDerivAt W d t)
    (hEq : Z t = W t) (hM : 0 < M) (hx : |x| < M / 2) :
    deriv (fun q => iteratedDeriv n (localizedRadius M (windowChart h Z t₀ ρ q)) x) t =
      deriv (fun q => iteratedDeriv n (localizedRadius M (windowChart h W t₀ ρ q)) x) t := by
  have hLocal (V : ℝ → ℝ) : (fun q => iteratedDeriv n (localizedRadius M (windowChart h V t₀ ρ q)) x) =
      fun q => iteratedDeriv n (windowChart h V t₀ ρ q) x :=
    funext fun q => Filter.EventuallyEq.iteratedDeriv_eq n
      (localizedRadius_eventuallyEq hM (windowChart h V t₀ ρ q) hx)
  rw [hLocal Z, hLocal W, (hasDerivAt_windowChart_spatialJet n hh ht hZ).deriv,
    (hasDerivAt_windowChart_spatialJet n hh ht hW).deriv, hEq]

end DropFormation.Manuscript.S05.WindowTemporalJet
