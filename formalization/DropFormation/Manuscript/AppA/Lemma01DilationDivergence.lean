import DropFormation.Manuscript.AppA.Lemma01DilationGraph
import DropFormation.Manuscript.AppA.Lemma01LiftExtension

/-!
# Divergence after transport of the zero-trace graph
-/

namespace DropFormation.Manuscript.AppA.Lemma01DilationGraph

open DropFormation.Manuscript.AppA.Lemma01Dilation
open DropFormation.Manuscript.AppA.Lemma01JetIdentity
open DropFormation.Manuscript.AppA.Lemma01LiftExtension
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph

theorem gradientComponent_rescaleZeroTraceGraph (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (U : Set Cartesian) (z : zeroTraceGraph (normalizedDomain c ρ hρ.ne' U)) :
    gradientComponent U (rescaleZeroTraceGraph c hρ U z) =
      lpDilation c hρ (gradientComponent (normalizedDomain c ρ hρ.ne' U) z) :=
  rfl

theorem divergenceClass_rescaleZeroTraceGraph (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (U : Set Cartesian) (z : zeroTraceGraph (normalizedDomain c ρ hρ.ne' U)) :
    divergenceClass U (rescaleZeroTraceGraph c hρ U z) =
      lpDilation c hρ (divergenceClass (normalizedDomain c ρ hρ.ne' U) z) :=
  (lpDilation_compLp c hρ gradientTrace (z : SobolevJet).snd).symm

end DropFormation.Manuscript.AppA.Lemma01DilationGraph
