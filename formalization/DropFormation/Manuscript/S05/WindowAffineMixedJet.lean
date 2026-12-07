import DropFormation.Manuscript.S05.WindowSmoothMixedJet
import DropFormation.Manuscript.S05.WindowTemporalJet

/-!
# The mixed derivative in the actual moving window

The affine centre with the same tangent is smooth on the open physical
time strip. Its mixed derivative identity transfers to the actual
centre at the time of contact.
-/

namespace DropFormation.Manuscript.S05.WindowAffineMixedJet

open Filter Set
open scoped ContDiff Topology
open AppC.Lemma06Cutoff Theorem02WindowHypotheses WindowSmoothMixedJet WindowTemporalJet
open AppF.Lemma03 (radiusFrame)

/-- Take the time derivative of an ordinary spatial jet on the open
half-window. This uses a differentiable centre at the time under
consideration and the smooth physical profile on the interior strip. -/
theorem hasDerivAt_localizedWindow_spatialJet_eq_mixed {h : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}
    {a b t₀ ρ t x d M : ℝ} (n : ℕ) (hρ : 0 < ρ)
    (hh : ContDiffOn ℝ ((n : ℕ∞ω) + 1) (Function.uncurry h) (Ioo a b ×ˢ univ))
    (ht : physicalTime t₀ ρ t ∈ Ioo a b) (hZ : HasDerivAt Z d t)
    (hM : 0 < M) (hx : |x| < M / 2) :
    HasDerivAt (fun q => iteratedDeriv n (localizedRadius M (windowChart h Z t₀ ρ q)) x)
      (iteratedDeriv n (fun z => deriv (fun q => localizedRadius M (windowChart h Z t₀ ρ q) z) t) x) t := by
  let W (q : ℝ) := Z t + d * (q - t)
  have hW : HasDerivAt W d t := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hZero : (fun h : ℝ => W (t + h) - W t - h • d) = 0 := by
      funext h
      simp only [W, smul_eq_mul, Pi.zero_apply]
      ring
    rw [hZero]
    exact Asymptotics.isLittleO_zero _ _
  have hZW : Z t = W t := by simp [W]
  let J := Ioo ((a - t₀) / ρ) ((b - t₀) / ρ)
  have hJ : IsOpen J := isOpen_Ioo
  have hMaps (q : ℝ) : q ∈ J ↔ physicalTime t₀ ρ q ∈ Ioo a b := by
    change (a - t₀) / ρ < q ∧ q < (b - t₀) / ρ ↔ a < t₀ + ρ * q ∧ t₀ + ρ * q < b
    rw [div_lt_iff₀ hρ, lt_div_iff₀ hρ]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  have htJ : t ∈ J := (hMaps t).2 ht
  let Φ (p : ℝ × ℝ) : ℝ × ℝ := (physicalTime t₀ ρ p.1, W p.1 + ρ * p.2)
  have hΦ : ContDiff ℝ ((n : ℕ∞ω) + 1) Φ := by
    dsimp only [Φ, physicalTime, W]
    fun_prop
  have hFrame : ContDiffOn ℝ ((n : ℕ∞ω) + 1)
      (Function.uncurry (windowChart h W t₀ ρ)) (J ×ˢ univ) := by
    have hComp := (hh.comp hΦ.contDiffOn fun p (hp : p ∈ J ×ˢ univ) =>
      ⟨(hMaps p.1).1 hp.1, mem_univ _⟩).const_smul ρ⁻¹
    exact hComp.congr fun p _ => by
      change Function.uncurry (windowChart h W t₀ ρ) p = ρ⁻¹ • Function.uncurry h (Φ p)
      simp only [Function.uncurry, smul_eq_mul, windowChart, radiusFrame, Φ,
        div_eq_mul_inv, mul_comm]
  have hCenter : ContDiffOn ℝ ((n : ℕ∞ω) + 1)
      (fun p : ℝ × ℝ => windowChart h W t₀ ρ p.1 0) (J ×ˢ univ) :=
    hFrame.comp (contDiff_fst.prodMk contDiff_const).contDiffOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hChi : ContDiff ℝ ((n : ℕ∞ω) + 1) (fun p : ℝ × ℝ => windowCutoff M p.2) := by
    have hCut : ContDiff ℝ (↑(n + 1 : ℕ) : ℕ∞ω) (windowCutoff M) := contDiff_windowCutoff M
    exact (by exact_mod_cast hCut : ContDiff ℝ ((n : ℕ∞ω) + 1) (windowCutoff M)).comp contDiff_snd
  let hWsharp (q z : ℝ) := localizedRadius M (windowChart h W t₀ ρ q) z
  have hSmooth : ContDiffOn ℝ ((n : ℕ∞ω) + 1) (Function.uncurry hWsharp) (J ×ˢ univ) :=
    hCenter.add (hChi.contDiffOn.mul (hFrame.sub hCenter))
  let D (z : ℝ) := fderiv ℝ (Function.uncurry hWsharp) (t, z) (1, 0)
  have hMix := hasDerivAt_iteratedDeriv_of_jointContDiff hJ (show OrdConnected J from ordConnected_Ioo)
    hSmooth htJ x
  have hh' : ContDiffOn ℝ (1 + (n : ℕ∞ω)) (Function.uncurry h) (Ioo a b ×ˢ univ) := by
    rwa [add_comm]
  have hSame := deriv_localizedWindow_spatialJet_eq_of_same_tangent n hh' ht hZ hW hZW hM hx
  have hActual : DifferentiableAt ℝ
      (fun q => iteratedDeriv n (localizedRadius M (windowChart h Z t₀ ρ q)) x) t := by
    have hEq : (fun q => iteratedDeriv n (localizedRadius M (windowChart h Z t₀ ρ q)) x) =
        fun q => iteratedDeriv n (windowChart h Z t₀ ρ q) x :=
      funext fun q => Filter.EventuallyEq.iteratedDeriv_eq n
        (localizedRadius_eventuallyEq hM (windowChart h Z t₀ ρ q) hx)
    rw [hEq]
    exact (hasDerivAt_windowChart_spatialJet n hh' ht hZ).differentiableAt
  have hD (z : ℝ) (hz : |z| < M / 2) : D z =
      deriv (fun q => localizedRadius M (windowChart h Z t₀ ρ q) z) t := by
    have hOpen : IsOpen (J ×ˢ (univ : Set ℝ)) := hJ.prod isOpen_univ
    have hMem : (t, z) ∈ J ×ˢ (univ : Set ℝ) := ⟨htJ, mem_univ _⟩
    have hReg := (hSmooth _ hMem).contDiffAt (hOpen.mem_nhds hMem)
    have hOrder : (1 : ℕ∞ω) ≤ (n : ℕ∞ω) + 1 := by exact_mod_cast (show 1 ≤ n + 1 by omega)
    have hFDeriv := (hReg.differentiableAt (by simp)).hasFDerivAt
    have hPath : HasDerivAt (fun q : ℝ => (q, z)) (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have hDeriv0 := hFDeriv.comp_hasDerivAt t hPath
    have hCalc : deriv (fun q => hWsharp q z) t = D z := hDeriv0.deriv
    have hSmoothOne : ContDiffOn ℝ (1 + (0 : ℕ∞ω)) (Function.uncurry h) (Ioo a b ×ˢ univ) :=
      hh.of_le (by simpa only [add_zero] using hOrder)
    have hSame₀ := deriv_localizedWindow_spatialJet_eq_of_same_tangent 0 hSmoothOne ht hZ hW hZW hM hz
    simpa only [iteratedDeriv_zero, ← hCalc, hWsharp] using hSame₀.symm
  have hDNear : D =ᶠ[𝓝 x] fun z => deriv (fun q => localizedRadius M (windowChart h Z t₀ ρ q) z) t := by
    have hNear : {z : ℝ | |z| < M / 2} ∈ 𝓝 x :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hx
    filter_upwards [hNear] with z hz
    exact hD z hz
  apply hActual.hasDerivAt.congr_deriv
  exact hSame.trans (hMix.deriv.trans (Filter.EventuallyEq.iteratedDeriv_eq n hDNear))

end DropFormation.Manuscript.S05.WindowAffineMixedJet
