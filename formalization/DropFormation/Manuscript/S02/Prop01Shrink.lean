import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Passing to the classical lateral boundary in Proposition 2.1

Integrate the differentiated section identity at radii \(c h(z)\) with
\(c<1\). Continuity of the stress traces suffices to pass to \(c=1\)
in the integrated identity. Differentiating that identity does not
require differentiability of the stress at the wall.
-/

namespace DropFormation.Manuscript.S02.Prop01Shrink

open Set MeasureTheory
open scoped Interval

noncomputable section

def radialStrip (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ h p.1}

private def extendRadially (h : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f (p.1, max 0 (min (h p.1) p.2))

private theorem extendRadially_eq {h f p} (hp : p ∈ radialStrip h) :
    extendRadially h f p = f p := by
  have hr : 0 ≤ p.2 ∧ p.2 ≤ h p.1 := hp
  rcases p with ⟨z, r⟩
  simp only [extendRadially, min_eq_right hr.2, max_eq_right hr.1]

private theorem continuous_extendRadially {h : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hh : Continuous h) (hpos : ∀ z, 0 ≤ h z) (hf : ContinuousOn f (radialStrip h)) :
    Continuous (extendRadially h f) := by
  let clampRadial (p : ℝ × ℝ) : ℝ × ℝ := (p.1, max 0 (min (h p.1) p.2))
  have hc : Continuous clampRadial :=
    continuous_fst.prodMk (continuous_const.max ((hh.comp continuous_fst).min continuous_snd))
  have hm : MapsTo clampRadial univ (radialStrip h) := by
    intro p _
    exact ⟨le_max_left _ _, max_le (hpos p.1) (min_le_left _ _)⟩
  apply continuousOn_univ.mp
  exact hf.comp hc.continuousOn hm

private theorem continuous_integral_parameter {F : ℝ × ℝ → ℝ}
    (hF : Continuous F) (a b : ℝ) :
    Continuous (fun c : ℝ => ∫ z in a..b, F (c, z)) := by
  have continuousIoc (u v : ℝ) :
      Continuous (fun c : ℝ => ∫ z in Ioc u v, F (c, z)) := by
    have hcc := continuous_parametric_integral_of_continuous
      (μ := volume) (f := fun c z => F (c, z)) hF (s := Icc u v) isCompact_Icc
    simpa only [integral_Icc_eq_integral_Ioc] using hcc
  exact (continuousIoc a b).sub (continuousIoc b a)

/-- The section derivative at the true radius, from strict sub-tube identities. -/
theorem hasDerivAt_sectionIntegral_of_shrunk {h slope : ℝ → ℝ}
    {axial radial : ℝ × ℝ → ℝ}
    (hh : Continuous h) (hs : Continuous slope) (hpos : ∀ z, 0 < h z)
    (ha : ContinuousOn axial (radialStrip h)) (hr : ContinuousOn radial (radialStrip h))
    (hsub : ∀ c ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ,
      HasDerivAt (fun x ↦ ∫ r in 0..c * h x, r * axial (x, r))
        (-(c * h z * radial (z, c * h z)) + c * h z * (c * slope z) * axial (z, c * h z)) z)
    (z : ℝ) :
    HasDerivAt (fun x ↦ ∫ r in 0..h x, r * axial (x, r))
      (-(h z * radial (z, h z)) + h z * slope z * axial (z, h z)) z := by
  let A := extendRadially h axial
  let R := extendRadially h radial
  have hA : Continuous A := continuous_extendRadially hh (fun x ↦ (hpos x).le) ha
  have hR : Continuous R := continuous_extendRadially hh (fun x ↦ (hpos x).le) hr
  let sectionValue (c x : ℝ) := ∫ r in 0..c * h x, r * A (x, r)
  let wall (c x : ℝ) :=
    -(c * h x * R (x, c * h x)) + c * h x * (c * slope x) * A (x, c * h x)
  have hradius {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (x : ℝ) :
      (x, c * h x) ∈ radialStrip h :=
    ⟨mul_nonneg hc.1 (hpos x).le, by simpa using mul_le_mul_of_nonneg_right hc.2 (hpos x).le⟩
  have hsection {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (x : ℝ) :
      sectionValue c x = ∫ r in 0..c * h x, r * axial (x, r) := by
    apply intervalIntegral.integral_congr
    intro r hmem
    rw [uIcc_of_le (hradius hc x).1] at hmem
    simp only [A, extendRadially_eq (show (x, r) ∈ radialStrip h from
      ⟨hmem.1, hmem.2.trans (hradius hc x).2⟩)]
  have hsection_cont (x : ℝ) : Continuous (fun c ↦ sectionValue c x) := by
    have hf : Continuous (fun r : ℝ ↦ r * A (x, r)) :=
      continuous_id.mul (hA.comp (continuous_const.prodMk continuous_id))
    exact (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0).comp
      (continuous_id.mul continuous_const)
  have hwall : Continuous (fun p : ℝ × ℝ ↦ wall p.1 p.2) := by
    dsimp only [wall]
    fun_prop
  have hwallEq {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (x : ℝ) :
      wall c x = -(c * h x * radial (x, c * h x)) +
        c * h x * (c * slope x) * axial (x, c * h x) := by
    simp only [wall, R, A, extendRadially_eq (hradius hc x)]
  have hinterval (x : ℝ) :
      sectionValue 1 x - sectionValue 1 0 = ∫ t in 0..x, wall 1 t := by
    have hclosed : IsClosed {c : ℝ | sectionValue c x - sectionValue c 0 = ∫ t in 0..x, wall c t} :=
      isClosed_eq ((hsection_cont x).sub (hsection_cont 0))
        (continuous_integral_parameter hwall 0 x)
    have heq : Ioo (0 : ℝ) 1 ⊆ {c : ℝ |
        sectionValue c x - sectionValue c 0 = ∫ t in 0..x, wall c t} := by
      intro c hc
      have hc' : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
      have hd (t : ℝ) : HasDerivAt (sectionValue c) (wall c t) t := by
        have he : sectionValue c = fun t ↦ ∫ r in 0..c * h t, r * axial (t, r) :=
          funext (hsection hc')
        rw [he, hwallEq hc' t]
        exact hsub c hc t
      change sectionValue c x - sectionValue c 0 = ∫ t in 0..x, wall c t
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        ((hwall.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 x)).symm
    apply closure_minimal heq hclosed
    rw [closure_Ioo zero_ne_one]
    exact ⟨by norm_num, le_rfl⟩
  have hprimitive : sectionValue 1 = fun x ↦ (∫ t in 0..x, wall 1 t) + sectionValue 1 0 :=
    funext fun x ↦ sub_eq_iff_eq_add.mp (hinterval x)
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have htrue : sectionValue 1 = fun x ↦ ∫ r in 0..h x, r * axial (x, r) := by
    funext x
    simpa only [one_mul] using hsection hone x
  have hW : Continuous (wall 1) := hwall.comp (continuous_const.prodMk continuous_id)
  rw [← htrue, hprimitive]
  have hd : HasDerivAt (fun x ↦ (∫ t in 0..x, wall 1 t) + sectionValue 1 0) (wall 1 z) z :=
    (intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable 0 z)
      hW.aestronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt).add_const _
  rw [hwallEq hone z] at hd
  simpa only [one_mul] using hd

end

end DropFormation.Manuscript.S02.Prop01Shrink
