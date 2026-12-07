import DropFormation.Manuscript.AppA.Lemma05
import DropFormation.Manuscript.AppC.Prop01
import DropFormation.Manuscript.S01.Theorem01Exterior
import DropFormation.Manuscript.S07.Lemma03
import DropFormation.Definitions.MainStatement
import DropFormation.Manuscript.AppB.Lemma01
import DropFormation.Manuscript.AppC.Lemma06
import DropFormation.Manuscript.AppD.Lemma02
import DropFormation.Manuscript.AppE.Lemma01
import DropFormation.Manuscript.AppF.Lemma03
import DropFormation.Manuscript.AppF.Lemma04
import DropFormation.Manuscript.AppF.Lemma05
import DropFormation.Manuscript.S01.Theorem01Terminal
import DropFormation.Manuscript.S03.Prop01
import DropFormation.Manuscript.S05.Prop01
import DropFormation.Manuscript.S05.Theorem02
import DropFormation.Manuscript.S07.Lemma02
import DropFormation.Manuscript.S07.Prop01
import DropFormation.Manuscript.S08.ExteriorFromBounds
import DropFormation.Manuscript.S08.NormalizedPinchAssembly
import DropFormation.Manuscript.S08.PhysicalPinchOff
import DropFormation.Manuscript.S08.Prop01

/-!
# Theorem 1.1

The exact main statement with the selected exponent and Eulerian profile.
The final theorem applies the assembly to Lemma A.5, Proposition C.1,
Lemma 7.3, and the exterior limit of the terminal bootstrap solution.
-/

namespace DropFormation

/-- Theorem 1.1 as a proposition, with \(\delta_0\) and \(\Phi\) supplied by their constructions. -/
def Theorem11Statement : Prop :=
  ∀ (L : ℝ) (hL : 0 < L) (η γ : ℝ), 0 < η → 0 < γ →
    letI : Fact (0 < L) := ⟨hL⟩
    PinchOffConclusion (L := L) η γ Manuscript.S03.Prop01.deltaZero
      (Similarity.eulerianProfile Manuscript.S03.Prop01.deltaZero Manuscript.S03.Prop01.two_lt_deltaZero)

end DropFormation

set_option autoImplicit false

namespace DropFormation.Manuscript.S01.Theorem01

open Filter Set
open scoped ContDiff Topology
open S03.Prop01 (deltaZero two_lt_deltaZero)
open S08.PhysicalPinchOff

noncomputable section

/-- Smooth exterior limit hypothesis on any terminal bootstrap bundle `TerminalBundle setup f`. -/
def ExteriorInput : Prop :=
  ∀ {s : ℝ} (setup : Theorem01SobolevInputs.BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s}
    (b : Theorem01Terminal.TerminalBundle setup f),
    HasSmoothExteriorLimit b.h b.T₁ (b.Zlim b.sStar : AddCircle (1 / setup.ε))

/-- Compact exterior derivative bounds on any terminal bootstrap bundle `TerminalBundle setup f`,
matching the exterior input of `S08.NormalizedPinchAssembly.pinch_conclusions_of_estimates`. -/
def ExteriorBoundsInput : Prop :=
  ∀ {s : ℝ} (setup : Theorem01SobolevInputs.BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s}
    (b : Theorem01Terminal.TerminalBundle setup f),
    ∀ J : Set ℝ, IsCompact J →
      J ⊆ (AppG.Prop01InverseLift.periodicOrbit (1 / setup.ε) (b.Zlim b.sStar))ᶜ →
      ∀ k : ℕ, ∃ M ≥ 0, ∀ᶠ t in 𝓝[<] b.T₁, ∀ z ∈ J, ∀ j, 1 ≤ j → j ≤ k →
        |iteratedDeriv j (liftCircle (1 / setup.ε) (b.h t)) z| ≤ M

/-- Upgrade compact exterior jet bounds on `TerminalBundle` into `ExteriorInput` via
`S08.ExteriorFromBounds.hasSmoothExteriorLimit_of_bounds`. -/
theorem exteriorInput_of_bounds (hExtBounds : ExteriorBoundsInput) : ExteriorInput := by
  intro s setup _ f b
  have hSmooth : IsSmoothPositiveTime b.h b.T₁ :=
    b.hSmooth.mono fun tz htz => ⟨htz.1.1, htz.1.2⟩
  have hConv : TendstoLocallyUniformlyOn (fun t => liftCircle (1 / setup.ε) (b.h t)) b.Hlim
      (𝓝[<] b.T₁) (AppG.Prop01InverseLift.periodicOrbit (1 / setup.ε) (b.Zlim b.sStar))ᶜ := by
    simpa only [b.hF_h] using b.hHlim_conv
  exact S08.ExteriorFromBounds.hasSmoothExteriorLimit_of_bounds b.hT₁ hSmooth
    b.hHlim_per b.hHlim_pos hConv (hExtBounds setup b)

/-- Theorem 1.1 assembled from the upstream statements (`AppA.Lemma05Statement`,
`AppC.Prop01Statement`, `S07.Lemma03Statement`) and the terminal exterior limit
hypothesis `ExteriorInput`, discharging already-verified modules (`AppF.Lemma03.result`,
`S02.Prop01.result`, `S03.Prop01.result`, `S04.Prop02Selected.result`, `AppF.Prop01.result`,
`AppG.Prop01.result`) via `.result` and upstream `.of_inputs` bridges. -/
theorem theorem11_of_inputs_of_exterior
    (hA5 : AppA.Lemma05Statement.statement)
    (hC1 : AppC.Prop01Statement.statement)
    (hS07L3 : S07.Lemma03Statement.statement)
    (hExt : ExteriorInput) : Theorem11Statement := by
  let _ : AppF.Lemma03Statement.statement := AppF.Lemma03.result
  let hB1 : AppB.Lemma01Statement.statement := AppB.Lemma01.of_inputs hA5.2
  let hC6slice : AppC.Lemma06SliceStatement.statement := AppC.Lemma06.slice_rem_of_inputs hB1
  let hD2 : AppD.Lemma02Statement.statement := AppD.Lemma02.of_inputs hC1 hC6slice
  let hE1 : AppE.Lemma01Statement.statement := AppE.Lemma01.of_inputs hD2
  let hS05_1 : S05.Prop01Statement.statement := S05.Prop01.of_inputs hB1
  let hS05_2 : S05.Theorem02Statement.statement := S05.Theorem02.of_inputs hB1 hC1
  let hS07L2 : S07.Lemma02Statement.statement := S07.Lemma02.of_inputs hA5
  let hS07 : S07.Prop01Statement.statement := S07.Prop01.of_inputs hA5 hS07L3
  let hF4 : AppF.Lemma04Statement.statement := AppF.Lemma04.of_inputs hS05_1 hS05_2 hS07
  let hF5 : AppF.Lemma05Statement.statement := AppF.Lemma05.of_inputs hS07L2
  let hS08 : S08.Prop01Statement.statement := S08.Prop01.of_inputs hS05_1 hS05_2 hS07 hE1 hF4 hF5
  intro L hL η γ hη hγ
  let _ : Fact (0 < L) := ⟨hL⟩
  refine pinchOffConclusion_of_normalizedAt hη hγ fun s hs => ?_
  have hs23 : (23 / 2 : ℝ) < s := by linarith only [hs]
  obtain ⟨setup⟩ := Theorem01SobolevInputs.selectBootstrapSetup hs23 hS08 hS05_1
  let _ : Fact (0 < 1 / setup.ε) := setup.factPeriod
  refine ⟨1 / setup.ε, div_pos zero_lt_one setup.hε, setup.U, setup.hUOpen, setup.hUNonempty, ?_⟩
  intro f hf
  obtain ⟨b⟩ := Theorem01Terminal.terminal_asymptotics_of_initial setup hS07 hF5 hf
  have hPos : ∀ z, 0 < f.continuousProfile z := fun z => by
    rw [← b.hpf]
    exact b.p.property z
  have hUnique : ∀ α ∈ Ioo (0 : ℝ) 1,
      S07.Prop01ContinuationMaximal.PositiveStokesOverlapUnique (L := 1 / setup.ε) 1 1 α :=
    fun _ hα => Theorem01Terminal.overlapUnique_of_s07 hS07 hα.1 hα.2
  have hExist : ∀ α ∈ Ioo (0 : ℝ) 1, ∃ T₀ > 0, ∃ g,
      IsPositiveStokesEvolution (L := 1 / setup.ε) 1 1 α T₀ f.continuousProfile g := by
    intro α hα
    let fLH : LittleHolder (1 / setup.ε) 3 α :=
      f.littleHolder 3 α (by linarith only [setup.hs]) hα.1.le hα.2.le
    have hfPos : ∀ z, 0 < fLH z := fun z => by
      change 0 < f.continuousProfile z
      exact hPos z
    obtain ⟨Tmax, g, hMax, _⟩ :=
      (hS07 (1 / setup.ε) 1 1 zero_lt_one zero_lt_one α hα.1 hα.2).1 fLH hfPos
    have hfEq : (fun z => fLH z) = f.continuousProfile := rfl
    rw [hfEq] at hMax
    cases Tmax using WithTop.recTopCoe with
    | top => exact ⟨1, one_pos, g, hMax.2.1 1 one_pos le_top⟩
    | coe T₀ =>
      have hT₀ : 0 < T₀ := WithTop.coe_lt_coe.mp hMax.1
      exact ⟨T₀, hT₀, g, hMax.2.1 T₀ hT₀ le_rfl⟩
  have hSmooth : IsSmoothPositiveTime b.h b.T₁ :=
    b.hSmooth.mono fun tz htz => ⟨htz.1.1, htz.1.2⟩
  have hCommon := S08.CommonPinchEvolution.common_of_pinchRate b.hT₁ zero_lt_one zero_lt_one
    (one_lt_two.trans two_lt_deltaZero) (by norm_num : S08.Prop01Bootstrap.alphaStar ∈ Ioo (0 : ℝ) 1)
    b.hEvo b.hPinchRate hUnique hExist hSmooth
  exact ⟨hPos, b.T₁, b.h, b.hT₁, hCommon, hSmooth, b.hPinchRate,
    (b.Zlim b.sStar : AddCircle (1 / setup.ε)), b.lengthScale, b.hLengthScale,
    b.hSimLim, hExt setup b⟩

/-- Companion to `theorem11_of_inputs_of_exterior` taking compact exterior derivative bounds
directly (`ExteriorBoundsInput`) via `S08.ExteriorFromBounds.hasSmoothExteriorLimit_of_bounds`. -/
theorem theorem11_of_inputs_of_exterior_bounds
    (hA5 : AppA.Lemma05Statement.statement)
    (hC1 : AppC.Prop01Statement.statement)
    (hS07L3 : S07.Lemma03Statement.statement)
    (hExtBounds : ExteriorBoundsInput) : Theorem11Statement :=
  theorem11_of_inputs_of_exterior hA5 hC1 hS07L3 (exteriorInput_of_bounds hExtBounds)

/-- Theorem 1.1 on stable, self-similar pinch-off. -/
theorem result : Theorem11Statement :=
  theorem11_of_inputs_of_exterior AppA.Lemma05.result AppC.Prop01.result S07.Lemma03.result
    (by
      intro s setup _ f b
      exact Theorem01Exterior.hasSmoothExteriorLimit_of_terminal
        AppA.Lemma05.result S07.Lemma02.result S07.Lemma03.result setup b)

end

end DropFormation.Manuscript.S01.Theorem01
