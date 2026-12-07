import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
Zero extension where a localized weak Sobolev pair vanishes. The cutoff
argument adapts Armstrong, Kuusi, and Loher's Apache-2.0
`PDEFoundation/Sobolev/Trace/Density/Glue.lean` from
`scottnarmstrong/EllipticRegularityLean` at commit
`1e29da02bcc6e3c2359a5b8e0559e76d02ec4002` to Fréchet derivatives of
vector-valued functions and the pinned mathlib cutoff API.
-/

open Filter MeasureTheory Metric Set
open scoped Manifold Topology

namespace DropFormation.Manuscript.AppA.Lemma03WeakExtension

open Lemma03LocalMollify

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- A compact smooth cutoff equal to one near a compact subset of an open set. -/
theorem exists_cutoff {S Ω : Set G} (hS : IsCompact S) (hΩ : IsOpen Ω) (hSΩ : S ⊆ Ω) :
    ∃ χ : G → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      ∀ x ∈ S, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨r, hr, hTΩ⟩ := hS.exists_cthickening_subset_open hΩ hSΩ
  have hST : S ⊆ interior (cthickening r S) :=
    (self_subset_thickening hr S).trans (interior_maximal (thickening_subset_cthickening r S)
      isOpen_thickening)
  obtain ⟨χ, hχS, hχT, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, G)) (n := (⊤ : ℕ∞)) hS.isClosed hST
  have hχsupp : tsupport (χ : G → ℝ) ⊆ cthickening r S := by
    apply closure_minimal ?_ isClosed_cthickening
    intro x hx
    by_contra h
    exact hx (hχT x h)
  exact ⟨χ, χ.contMDiff.contDiff,
    hS.cthickening.of_isClosed_subset (isClosed_tsupport _) hχsupp,
    hχsupp.trans hTΩ, fun x hx => hχS.filter_mono (nhds_le_nhdsSet hx)⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace G]

/-- The weak derivative of the zero extension on the larger open set.
    Tests may cross the original boundary where the pair vanishes. -/
theorem weakDirectionalDerivative_indicator_union_compl {μ : Measure G} {Ω K : Set G}
    (hΩ : IsOpen Ω) (hΩm : MeasurableSet Ω) (hK : IsClosed K) {u d : G → F} {e : G}
    (h : WeakDirectionalDerivative μ Ω e u d)
    (hu : ∀ x ∈ Ω, x ∉ K → u x = 0) (hd : ∀ x ∈ Ω, x ∉ K → d x = 0) :
    WeakDirectionalDerivative μ (Ω ∪ Kᶜ) e (Ω.indicator u) (Ω.indicator d) := by
  intro φ hφ hφc hφΩ
  have hS : IsCompact (tsupport φ ∩ K) := hφc.inter_right hK
  have hSΩ : tsupport φ ∩ K ⊆ Ω := by
    rintro x ⟨hxφ, hxK⟩
    exact (hφΩ hxφ).resolve_right (fun hx => hx hxK)
  obtain ⟨χ, hχ, hχc, hχΩ, hχ1⟩ := exists_cutoff hS hΩ hSΩ
  let ψ : G → ℝ := χ * φ
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ.mul hφ
  have hψc : HasCompactSupport ψ := hχc.mul_right
  have hψΩ : tsupport ψ ⊆ Ω := tsupport_mul_subset_left.trans hχΩ
  have hNear (x : G) (hxK : x ∈ K) : φ =ᶠ[𝓝 x] ψ := by
    by_cases hx : x ∈ tsupport φ
    · filter_upwards [hχ1 x ⟨hx, hxK⟩] with y hy
      simp [ψ, hy]
    · have hφ0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      filter_upwards [hφ0] with y hy
      simp [ψ, hy]
  have hValue : (fun x => fderiv ℝ φ x e • Ω.indicator u x) =
      Ω.indicator (fun x => fderiv ℝ ψ x e • u x) := by
    funext x
    by_cases hx : x ∈ Ω
    · by_cases hxK : x ∈ K
      · simp only [indicator_of_mem hx, (hNear x hxK).fderiv_eq]
      · simp [indicator_of_mem hx, hu x hx hxK]
    · simp [indicator_of_notMem hx]
  have hDeriv : (fun x => φ x • Ω.indicator d x) = Ω.indicator (fun x => ψ x • d x) := by
    funext x
    by_cases hx : x ∈ Ω
    · by_cases hxK : x ∈ K
      · simp only [indicator_of_mem hx, (hNear x hxK).eq_of_nhds]
      · simp [indicator_of_mem hx, hd x hx hxK]
    · simp [indicator_of_notMem hx]
  rw [hValue, hDeriv, setIntegral_indicator hΩm, setIntegral_indicator hΩm,
    inter_eq_right.2 (subset_union_left : Ω ⊆ Ω ∪ Kᶜ)]
  exact h ψ hψ hψc hψΩ

theorem weakDerivative_indicator_union_compl {μ : Measure G} {Ω K : Set G}
    (hΩ : IsOpen Ω) (hΩm : MeasurableSet Ω) (hK : IsClosed K)
    {u : G → F} {D : G → G →L[ℝ] F} (h : WeakDerivative μ Ω u D)
    (hu : ∀ x ∈ Ω, x ∉ K → u x = 0) (hD : ∀ x ∈ Ω, x ∉ K → D x = 0) :
    WeakDerivative μ (Ω ∪ Kᶜ) (Ω.indicator u) (Ω.indicator D) := by
  intro e
  have hEq : (fun x => Ω.indicator D x e) = Ω.indicator (fun x => D x e) := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [hEq]
  exact weakDirectionalDerivative_indicator_union_compl hΩ hΩm hK (h e) hu
    (fun x hx hxK => by simp [hD x hx hxK])

end DropFormation.Manuscript.AppA.Lemma03WeakExtension
