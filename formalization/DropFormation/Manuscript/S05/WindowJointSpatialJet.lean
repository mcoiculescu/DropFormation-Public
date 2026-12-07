import DropFormation.Manuscript.AppC.Lemma06Cutoff
import DropFormation.Manuscript.S05.Theorem02WindowHypotheses
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Joint differentiation of the recentered spatial jets

The spatial derivative is the physical Fréchet derivative evaluated on the
fixed scaled axial direction. Composing that derivative with the moving
coordinate map requires only one derivative of the centre trajectory.
-/

namespace DropFormation.Manuscript.S05.WindowJointSpatialJet

open Filter Set
open scoped ContDiff Topology
open AppC.Lemma06Cutoff Theorem02WindowHypotheses
open AppF.Lemma03 (radiusFrame)

private theorem iteratedDeriv_affine_eq {H : ℝ × ℝ → ℝ} {a : ℝ × ℝ} {x : ℝ}
    (n : ℕ) (L : ℝ →L[ℝ] ℝ × ℝ)
    (hH : ContDiffAt ℝ (n : ℕ∞ω) H (a + L x)) :
    iteratedDeriv n (fun y : ℝ => H (a + L y)) x =
      iteratedFDeriv ℝ n H (a + L x) (fun _ => L 1) := by
  obtain ⟨V, hV, hHV⟩ := hH.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUV, hU, hPoint⟩ := mem_nhds_iff.mp hV
  have hHU := hHV.mono hUV
  let A (p : ℝ × ℝ) := a + p
  let D := A ⁻¹' U
  let T := H ∘ A
  have hA : ContDiff ℝ (n : ℕ∞ω) A := contDiff_const.add contDiff_id
  have hD : IsOpen D := hU.preimage hA.continuous
  have hPre : IsOpen (L ⁻¹' D) := hD.preimage L.continuous
  have hx : L x ∈ D := hPoint
  have hT : ContDiffOn ℝ (n : ℕ∞ω) T D := hHU.comp hA.contDiffOn (fun _ hp => hp)
  have hTAt : ContDiffAt ℝ (n : ℕ∞ω) T (L x) := (hT _ hx).contDiffAt (hD.mem_nhds hx)
  have hCompAt : ContDiffAt ℝ (n : ℕ∞ω) (T ∘ L) x := hTAt.comp x L.contDiff.contDiffAt
  have hDeriv := L.iteratedFDerivWithin_comp_right hT hD.uniqueDiffOn hPre.uniqueDiffOn hx (i := n)
    (le_refl (n : ℕ∞ω))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hPre.uniqueDiffOn hCompAt hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hD.uniqueDiffOn hTAt hx] at hDeriv
  rw [show (fun y : ℝ => H (a + L y)) = T ∘ L from rfl, iteratedDeriv_eq_iteratedFDeriv,
    hDeriv, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ n (fun p : ℝ × ℝ => H (a + p)) (L x) (fun _ => L 1) = _
  rw [iteratedFDeriv_comp_add_left]

/-- The actual moving-frame jet with its spatial direction and radius factor. -/
theorem windowChart_spatialJet_eq {h : ℝ → ℝ → ℝ} {Z : ℝ → ℝ} {t₀ ρ t x : ℝ} (n : ℕ)
    (hh : ContDiffAt ℝ (n : ℕ∞ω) (Function.uncurry h)
      (physicalTime t₀ ρ t, Z t + ρ * x)) :
    iteratedDeriv n (windowChart h Z t₀ ρ t) x =
      iteratedFDeriv ℝ n (Function.uncurry h) (physicalTime t₀ ρ t, Z t + ρ * x)
        (fun _ => (0, ρ)) / ρ := by
  let L : ℝ →L[ℝ] ℝ × ℝ := ρ • ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL (y : ℝ) : L y = (0, ρ * y) := by
    ext <;> simp [L, smul_eq_mul]
  let a : ℝ × ℝ := (physicalTime t₀ ρ t, Z t)
  have hPoint (y : ℝ) : a + L y = (physicalTime t₀ ρ t, Z t + ρ * y) := by
    rw [hL]
    simp [a]
  have hFormula := iteratedDeriv_affine_eq (a := a) (x := x) n L
    (show ContDiffAt ℝ (n : ℕ∞ω) (Function.uncurry h) (a + L x) by rwa [hPoint])
  have hChart : windowChart h Z t₀ ρ t = fun y => (Function.uncurry h) (a + L y) / ρ := by
    funext y
    rw [hPoint]
    rfl
  rw [hChart, iteratedDeriv_div_const, hFormula, hPoint, hL, mul_one]

/-- The joint derivatives of the physical height on the open time strip
give joint differentiability of each ordinary spatial jet in the window.
The pair coordinates are spatial coordinate followed by normalized time. -/
theorem differentiableAt_windowChart_spatialJet {h : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}
    {a b t₀ ρ t x : ℝ} (n : ℕ)
    (hh : ContDiffOn ℝ ((1 : ℕ∞ω) + (n : ℕ∞ω)) (Function.uncurry h) (Ioo a b ×ˢ univ))
    (ht : physicalTime t₀ ρ t ∈ Ioo a b) (hZ : DifferentiableAt ℝ Z t) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => iteratedDeriv n (windowChart h Z t₀ ρ p.2) p.1) (x, t) := by
  let Φ (p : ℝ × ℝ) : ℝ × ℝ := (physicalTime t₀ ρ p.2, Z p.2 + ρ * p.1)
  let U : Set (ℝ × ℝ) := Ioo a b ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hΦMem : Φ (x, t) ∈ U := ⟨ht, mem_univ _⟩
  have hΦ : DifferentiableAt ℝ Φ (x, t) := by
    change DifferentiableAt ℝ (fun p : ℝ × ℝ =>
      (t₀ + ρ * p.2, Z p.2 + ρ * p.1)) (x, t)
    exact ((differentiableAt_snd.const_mul ρ).const_add t₀).prodMk
      ((hZ.comp (x, t) differentiableAt_snd).add (differentiableAt_fst.const_mul ρ))
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) ℝ (fun _ => (0, ρ))
  have hHAt := (hh _ hΦMem).contDiffAt (hU.mem_nhds hΦMem)
  have hDiff := (hHAt.iteratedFDeriv_right (m := 1) (i := n) le_rfl).differentiableAt_one
  have hF : DifferentiableAt ℝ
      (fun p : ℝ × ℝ => iteratedFDeriv ℝ n (Function.uncurry h) (Φ p)) (x, t) :=
    hDiff.comp (x, t) hΦ
  have hEval : DifferentiableAt ℝ
      (fun p : ℝ × ℝ => ev (iteratedFDeriv ℝ n (Function.uncurry h) (Φ p)) / ρ) (x, t) := by
    simp_rw [div_eq_mul_inv]
    exact ((ev.hasFDerivAt (x := iteratedFDeriv ℝ n (Function.uncurry h) (Φ (x, t)))).comp (x, t)
      hF.hasFDerivAt).differentiableAt.mul_const ρ⁻¹
  apply hEval.congr_of_eventuallyEq
  filter_upwards [hΦ.continuousAt.eventually_mem (hU.mem_nhds hΦMem)] with p hp
  have hOrder : (n : ℕ∞ω) ≤ (1 : ℕ∞ω) + (n : ℕ∞ω) := by
    exact_mod_cast (show n ≤ 1 + n by omega)
  exact windowChart_spatialJet_eq n (((hh _ hp).contDiffAt (hU.mem_nhds hp)).of_le hOrder)

/-- The actual localized jet is jointly differentiable on the open inner
window, where the cutoff equals one on a neighborhood of the spatial point. -/
theorem differentiableAt_localizedWindow_spatialJet {h : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}
    {a b t₀ ρ t x M : ℝ} (n : ℕ)
    (hh : ContDiffOn ℝ ((1 : ℕ∞ω) + (n : ℕ∞ω)) (Function.uncurry h) (Ioo a b ×ˢ univ))
    (ht : physicalTime t₀ ρ t ∈ Ioo a b) (hZ : DifferentiableAt ℝ Z t)
    (hM : 0 < M) (hx : |x| < M / 2) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ =>
      iteratedDeriv n (localizedRadius M (windowChart h Z t₀ ρ p.2)) p.1) (x, t) := by
  apply (differentiableAt_windowChart_spatialJet n hh ht hZ).congr_of_eventuallyEq
  have hNear : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), |p.1| < M / 2 :=
    (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hx
  filter_upwards [hNear] with p hp
  exact Filter.EventuallyEq.iteratedDeriv_eq n
    (localizedRadius_eventuallyEq hM (windowChart h Z t₀ ρ p.2) hp)

end DropFormation.Manuscript.S05.WindowJointSpatialJet
