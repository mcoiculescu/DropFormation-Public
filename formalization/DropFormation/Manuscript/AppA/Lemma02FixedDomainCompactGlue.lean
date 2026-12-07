import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import DropFormation.Manuscript.AppA.Lemma03WeakExtension

/-!
# Gluing weak derivatives on overlapping extension charts

On a two-set open cover, a smooth cutoff splits each compactly supported
test between the two charts. This gives the distributional identity for the
common pair on the union.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactGlue

open Lemma03LocalMollify (WeakDerivative)

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem weak_test_on_superset {μ : Measure G} {U Ω : Set G} (hUΩ : U ⊆ Ω)
    {u : G → F} {D : G → G →L[ℝ] F} (hWeak : WeakDerivative μ U u D)
    (e : G) {φ : G → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    (∫ x in Ω, fderiv ℝ φ x e • u x ∂μ) = -(∫ x in Ω, φ x • D x e ∂μ) := by
  have hLeft (x : G) (hx : x ∉ U) : fderiv ℝ φ x e • u x = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hx (hφU hs))]
    simp
  have hRight (x : G) (hx : x ∉ U) : φ x • D x e = 0 :=
    (congrArg (fun r : ℝ => r • D x e) (image_eq_zero_of_notMem_tsupport (fun hs => hx (hφU hs))))
      |>.trans (zero_smul ℝ _)
  have hTest := hWeak e φ hφ hφc hφU
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hLeft,
    setIntegral_eq_integral_of_forall_compl_eq_zero hRight] at hTest
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hLeft x (fun h => hx (hUΩ h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hRight x (fun h => hx (hUΩ h)))]
  exact hTest

variable [FiniteDimensional ℝ G] [OpensMeasurableSpace G]

/-- A common square-integrable value and derivative pair which satisfies the
weak identity on each of two open sets satisfies it on their union. -/
theorem weakDerivative_union {μ : Measure G} [IsLocallyFiniteMeasure μ] {U V : Set G}
    (hU : IsOpen U) (hV : IsOpen V) {u : G → F} {D : G → G →L[ℝ] F}
    (hWeakU : WeakDerivative μ U u D) (hWeakV : WeakDerivative μ V u D)
    (hu : MemLp u 2 (μ.restrict (U ∪ V))) (hD : MemLp D 2 (μ.restrict (U ∪ V))) :
    WeakDerivative μ (U ∪ V) u D := by
  intro e ψ hψ hψc hψUV
  have hK : IsCompact (tsupport ψ ∩ Vᶜ) := hψc.inter_right hV.isClosed_compl
  have hKU : tsupport ψ ∩ Vᶜ ⊆ U := by
    rintro x ⟨hxψ, hxV⟩
    exact (hψUV hxψ).resolve_right hxV
  obtain ⟨χ, hχ, hχc, hχU, hχOne⟩ := Lemma03WeakExtension.exists_cutoff hK hU hKU
  let ψU : G → ℝ := χ * ψ
  let ψV : G → ℝ := ψ - ψU
  have hψU : ContDiff ℝ (⊤ : ℕ∞) ψU := hχ.mul hψ
  have hψV : ContDiff ℝ (⊤ : ℕ∞) ψV := hψ.sub hψU
  have hψUc : HasCompactSupport ψU := hχc.mul_right
  have hψVc : HasCompactSupport ψV := hψc.sub hψUc
  have hψUU : tsupport ψU ⊆ U := tsupport_mul_subset_left.trans hχU
  have hψVV : tsupport ψV ⊆ V := by
    intro x hx
    by_contra hxV
    have hNear : ψV =ᶠ[𝓝 x] 0 := by
      by_cases hxψ : x ∈ tsupport ψ
      · filter_upwards [hχOne x ⟨hxψ, hxV⟩] with y hy
        simp [ψV, ψU, hy]
      · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxψ] with y hy
        simp [ψV, ψU, hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hNear) hx
  let ν := μ.restrict (U ∪ V)
  have hIntL (φ : G → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
      Integrable (fun x => fderiv ℝ φ x e • u x) ν :=
    (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hφc.fderiv_apply ℝ e)
  have hIntR (φ : G → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
      Integrable (fun x => φ x • D x e) ν :=
    (((ContinuousLinearMap.apply ℝ F e).comp_memLp' hD).locallyIntegrable (by norm_num))
      |>.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  have hSum : ψ = ψU + ψV := by
    funext x
    simp only [Pi.add_apply, ψV, Pi.sub_apply]
    abel
  have hLeft : (fun x => fderiv ℝ ψ x e • u x) =
      (fun x => fderiv ℝ ψU x e • u x + fderiv ℝ ψV x e • u x) := by
    funext x
    rw [hSum, fderiv_add (hψU.differentiable (by simp) x) (hψV.differentiable (by simp) x),
      add_apply, add_smul]
  have hRight : (fun x => ψ x • D x e) = (fun x => ψU x • D x e + ψV x • D x e) := by
    funext x
    rw [hSum, Pi.add_apply, add_smul]
  have hIdU := weak_test_on_superset (Ω := U ∪ V) subset_union_left hWeakU e hψU hψUc hψUU
  have hIdV := weak_test_on_superset (Ω := U ∪ V) subset_union_right hWeakV e hψV hψVc hψVV
  change (∫ x, fderiv ℝ ψ x e • u x ∂ν) = -(∫ x, ψ x • D x e ∂ν)
  rw [hLeft, hRight, integral_add (hIntL ψU hψU hψUc) (hIntL ψV hψV hψVc),
    integral_add (hIntR ψU hψU hψUc) (hIntR ψV hψV hψVc), hIdU, hIdV, neg_add]

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℝ F]
  [FiniteDimensional ℝ G] [OpensMeasurableSpace G] in
/-- The squared `L²` norm on a union is at most the sum of the squared norms
on the two sets. The overlap may be counted twice. -/
theorem memLp_restrict_union {μ : Measure G} {U V : Set G} {f : G → F}
    (hU : MemLp f 2 (μ.restrict U)) (hV : MemLp f 2 (μ.restrict V)) :
    MemLp f 2 (μ.restrict (U ∪ V)) ∧
      eLpNorm f 2 (μ.restrict (U ∪ V)) ^ (2 : ℝ) ≤
        eLpNorm f 2 (μ.restrict U) ^ (2 : ℝ) + eLpNorm f 2 (μ.restrict V) ^ (2 : ℝ) := by
  have hμ : μ.restrict (U ∪ V) ≤ μ.restrict U + μ.restrict V := Measure.restrict_union_le U V
  have hNorm (ν : Measure G) : eLpNorm f 2 ν ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (f := f)
      (μ := ν) (by norm_num))
  have hbound : eLpNorm f 2 (μ.restrict (U ∪ V)) ^ (2 : ℝ) ≤
      eLpNorm f 2 (μ.restrict U) ^ (2 : ℝ) + eLpNorm f 2 (μ.restrict V) ^ (2 : ℝ) := by
    simp only [hNorm, ← lintegral_add_measure]
    exact lintegral_mono' hμ le_rfl
  refine ⟨⟨(hU.1.add_measure hV.1).mono_measure hμ, ?_⟩, hbound⟩
  apply (ENNReal.rpow_lt_rpow_iff (z := (2 : ℝ)) (by norm_num)).1
  rw [ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hbound.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num) hU.2.ne,
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) hV.2.ne⟩)

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [OpensMeasurableSpace G] in
private theorem ae_piecewise_left {E : Type*} {μ : Measure G} {U : Set G}
    [DecidablePred (· ∈ U)] (hU : MeasurableSet U) (f g : G → E) :
    U.piecewise f g =ᵐ[μ.restrict U] f :=
  ae_restrict_of_forall_mem hU fun _ hx => piecewise_eq_of_mem U f g hx

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [OpensMeasurableSpace G] in
private theorem ae_piecewise_right {E : Type*} {μ : Measure G} {U V : Set G}
    [DecidablePred (· ∈ U)] (hU : MeasurableSet U) {f g : G → E}
    (hfg : f =ᵐ[μ.restrict (U ∩ V)] g) : U.piecewise f g =ᵐ[μ.restrict V] g := by
  have hfg' : f =ᵐ[(μ.restrict V).restrict U] g := by
    rw [Measure.restrict_restrict hU]
    exact hfg
  filter_upwards [(ae_restrict_iff' hU).1 hfg'] with x hx
  by_cases hxU : x ∈ U
  · rw [piecewise_eq_of_mem U f g hxU, hx hxU]
  · exact piecewise_eq_of_notMem U f g hxU

/-- Two weak Sobolev pairs that agree almost everywhere on the overlap glue
to a pair on their union. Their separate restrictions are preserved. -/
theorem exists_weakPair_union {μ : Measure G} [IsLocallyFiniteMeasure μ] {U V : Set G}
    (hU : IsOpen U) (hV : IsOpen V) {u v : G → F} {D E : G → G →L[ℝ] F}
    (hu : MemLp u 2 (μ.restrict U)) (hD : MemLp D 2 (μ.restrict U))
    (hv : MemLp v 2 (μ.restrict V)) (hE : MemLp E 2 (μ.restrict V))
    (hWeakU : WeakDerivative μ U u D) (hWeakV : WeakDerivative μ V v E)
    (hAgree : u =ᵐ[μ.restrict (U ∩ V)] v) (hGradAgree : D =ᵐ[μ.restrict (U ∩ V)] E) :
    ∃ (w : G → F) (J : G → G →L[ℝ] F),
      MemLp w 2 (μ.restrict (U ∪ V)) ∧ MemLp J 2 (μ.restrict (U ∪ V)) ∧
      WeakDerivative μ (U ∪ V) w J ∧
      w =ᵐ[μ.restrict U] u ∧ w =ᵐ[μ.restrict V] v ∧
      J =ᵐ[μ.restrict U] D ∧ J =ᵐ[μ.restrict V] E := by
  classical
  let w := U.piecewise u v
  let J := U.piecewise D E
  have hwU : w =ᵐ[μ.restrict U] u := ae_piecewise_left hU.measurableSet u v
  have hwV : w =ᵐ[μ.restrict V] v := ae_piecewise_right hU.measurableSet hAgree
  have hJU : J =ᵐ[μ.restrict U] D := ae_piecewise_left hU.measurableSet D E
  have hJV : J =ᵐ[μ.restrict V] E := ae_piecewise_right hU.measurableSet hGradAgree
  have hw := (memLp_restrict_union (hu.ae_eq hwU.symm) (hv.ae_eq hwV.symm)).1
  have hJ := (memLp_restrict_union (hD.ae_eq hJU.symm) (hE.ae_eq hJV.symm)).1
  have hWeak := weakDerivative_union hU hV
    (Lemma03PhysicalH1.weakDerivative_congr hWeakU hwU.symm hJU.symm)
    (Lemma03PhysicalH1.weakDerivative_congr hWeakV hwV.symm hJV.symm) hw hJ
  exact ⟨w, J, hw, hJ, hWeak, hwU, hwV, hJU, hJV⟩

end DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactGlue
