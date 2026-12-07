import DropFormation.Manuscript.AppC.WindowSetting
import DropFormation.Manuscript.AppC.Lemma02Stress

/-!
# Statement of Lemma C.3 (`win:lin:inf`)

`reference/manuscript/proof-window.tex`, lines 96--103, with the standing
assumptions of §C.2 at lines 50--51 (radius normalized to one,
`9/10 ≤ h ≤ 11/10`, `|h'|, |h h''| ≤ 1/40`, `O(2)`-equivariant fields) and the
energy setting of lines 71--75 (`M ≥ 1`; the solution has `w ∈ H¹_loc` and
`D w, q ∈ L²`, unique modulo axial translations).

The capillary solution is the shared notion `WindowSetting.IsCapillarySolution`
at radius `R = 1`, so `e = (T - 1)/3`, `U = e(-r e_r/2 + z e_z)` and
`P_U = 1 - e`: a weak `H¹_loc`, axisymmetric, swirl-free, divergence-free
velocity with capillary traction `-κ n` on the wall, `D(u - U), p - P_U ∈ L²`,
and central section mean `m_u(0) = 0`. `IsFixedForceSolution` adds the section
force `πT`.

The statement asserts: the capillary solution exists and has force `πT`; it is
unique (every capillary solution agrees with it almost everywhere); and its
strain disturbance satisfies `‖D(u - U)‖₂ ≤ C (1+M)^{3/2} (1+|T|) ‖h - 1‖_{C²}`
with an absolute constant `C`. The `C²` norm enters through any common bound
`δ` of `|h - 1|`, `|h'|`, `|h''|`.
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma03Statement

open WindowSetting
open Lemma02Stress (strainDensity)
open Prop01GraphChange (graphTube)

/-- Lemma C.3. -/
def statement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (M T : ℝ) (h : ℝ → ℝ), 1 ≤ M → ContDiff ℝ 2 h →
      (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z, |deriv h z| ≤ 1 / 40) →
      (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) →
      (∀ z, z ∉ Icc (-M) M → h z = 1) →
      ∃ (u : Cartesian → Cartesian) (A : Cartesian → Cartesian →L[ℝ] Cartesian)
        (p : Cartesian → ℝ),
        -- existence, with force `πT`
        IsFixedForceSolution 1 T h u A p ∧
        -- uniqueness of the normalized capillary solution
        (∀ (u' : Cartesian → Cartesian) (A' : Cartesian → Cartesian →L[ℝ] Cartesian)
            (p' : Cartesian → ℝ), IsCapillarySolution 1 T h u' A' p' →
          u' =ᵐ[volume.restrict (graphTube h)] u ∧
          A' =ᵐ[volume.restrict (graphTube h)] A ∧
          p' =ᵐ[volume.restrict (graphTube h)] p) ∧
        -- the energy estimate `\eqref{win:lin:infenergy}`
        ∀ δ : ℝ, (∀ z, |h z - 1| ≤ δ ∧ |deriv h z| ≤ δ ∧ |deriv (deriv h) z| ≤ δ) →
          Real.sqrt (∫ x in graphTube h,
              strainDensity (A x - stretchingGradient (backgroundStrain 1 T))) ≤
            C * (1 + M) ^ ((3 : ℝ) / 2) * (1 + |T|) * δ

end DropFormation.Manuscript.AppC.Lemma03Statement
