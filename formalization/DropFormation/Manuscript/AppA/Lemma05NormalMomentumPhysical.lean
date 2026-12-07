import DropFormation.Manuscript.AppA.Lemma05NormalChartField
import DropFormation.Manuscript.AppA.Lemma05NormalMomentumAlgebra
import DropFormation.Manuscript.AppA.Lemma02WeakIdentity
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Scalar test pairings for the graph pullback of the weak Stokes equations
-/

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma05NormalMomentumPhysical

open Lemma05NormalShear Lemma03LocalMollify Lemma05NormalMomentumAlgebra AppC.Lemma02Stress

noncomputable section

/-- The open patch in graph coordinates. -/
def flatOpen {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) (Ω : Opens Cartesian) :
    Opens Cartesian :=
  ⟨shear a ⁻¹' (Ω : Set Cartesian), Ω.isOpen.preimage (contDiff_shear ha).continuous⟩

/-- The measure-preserving change of variables restricted to the weak domains. -/
theorem chartMeasurePreserving {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) (Ω : Opens Cartesian) :
    MeasurePreserving (shear a) (volume.restrict (flatOpen ha Ω : Set Cartesian))
      (volume.restrict (Ω : Set Cartesian)) :=
  (measurePreserving_shear ha).restrict_preimage_emb
    (shearHomeomorph ha).toMeasurableEquiv.measurableEmbedding (Ω : Set Cartesian)

/-- Integration of a scalar field against compactly supported smooth tests. -/
def regular {W : Opens Cartesian} (g : Cartesian → ℝ) :
    𝓓(W, ℝ) →ₗ[ℝ] ℝ :=
  (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ)
    (volume.restrict (W : Set Cartesian)) g).toLinearMap

theorem regular_apply {W : Opens Cartesian} {g : Cartesian → ℝ}
    (hg : MemLp g 2 (volume.restrict (W : Set Cartesian))) (φ : 𝓓(W, ℝ)) :
    regular g φ = ∫ x in (W : Set Cartesian), φ x * g x := by
  have hloc := (hg.locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2)).locallyIntegrableOn
    (W : Set Cartesian)
  simpa only [regular, ContinuousLinearMap.coe_coe, ContinuousLinearMap.mul_apply'] using
    (TestFunction.integralAgainstBilinCLM_eq_integral
      (B := ContinuousLinearMap.mul ℝ ℝ) hloc (f := φ))

private theorem integralTest_mul {W : Opens Cartesian} {g : Cartesian → ℝ}
    (hg : MemLp g 2 (volume.restrict (W : Set Cartesian))) (φ : 𝓓(W, ℝ)) :
    Integrable (fun x => φ x * g x) (volume.restrict (W : Set Cartesian)) :=
  (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport :
    MemLp (φ : Cartesian → ℝ) 2 (volume.restrict (W : Set Cartesian))).integrable_mul hg

private theorem regular_add {W : Opens Cartesian} {g h : Cartesian → ℝ}
    (hg : MemLp g 2 (volume.restrict (W : Set Cartesian)))
    (hh : MemLp h 2 (volume.restrict (W : Set Cartesian))) :
    (regular (W := W) (g + h)) = regular g + regular h := by
  apply LinearMap.ext
  intro φ
  change regular (g + h) φ = regular g φ + regular h φ
  rw [regular_apply (hg.add hh), regular_apply hg, regular_apply hh,
    ← integral_add (integralTest_mul hg φ) (integralTest_mul hh φ)]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_add (φ x) (g x) (h x))

private theorem regular_smul {W : Opens Cartesian} {g : Cartesian → ℝ}
    (hg : MemLp g 2 (volume.restrict (W : Set Cartesian))) (c : ℝ) :
    (regular (W := W) (c • g)) = c • regular g := by
  apply LinearMap.ext
  intro φ
  change regular (c • g) φ = c * regular g φ
  rw [regular_apply (hg.const_smul c), regular_apply hg, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change φ x * (c * g x) = c * (φ x * g x)
    ring)

private theorem regular_zero (W : Opens Cartesian) :
    regular (W := W) (0 : Cartesian → ℝ) = 0 := by
  apply LinearMap.ext
  intro φ
  rw [regular_apply (MemLp.zero : MemLp (0 : Cartesian → ℝ) 2
    (volume.restrict (W : Set Cartesian)))]
  simp

/-- The scalar distribution induced by a physical field in graph coordinates. -/
def chartRegular {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) (Ω : Opens Cartesian)
    (g : Cartesian → ℝ) : 𝓓(flatOpen ha Ω, ℝ) →ₗ[ℝ] ℝ :=
  regular (g ∘ shear a)

theorem chartRegular_apply {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {Ω : Opens Cartesian}
    {g : Cartesian → ℝ} (hg : MemLp g 2 (volume.restrict (Ω : Set Cartesian)))
    (φ : 𝓓(flatOpen ha Ω, ℝ)) :
    chartRegular ha Ω g φ = ∫ x in (flatOpen ha Ω : Set Cartesian), φ x * g (shear a x) :=
  regular_apply (hg.comp_measurePreserving (chartMeasurePreserving ha Ω)) φ

/-- The Cartesian component of a vector field is square-integrable. -/
theorem memLp_component {μ : Measure Cartesian} {v : Cartesian → Cartesian}
    (hv : MemLp v 2 μ) (j : Fin 3) : MemLp (fun x => v x j) 2 μ :=
  let projection : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj j
  projection.comp_memLp' hv

/-- A Cartesian entry of the weak velocity gradient or extra stress. -/
def fieldEntry (D : Cartesian → Cartesian →L[ℝ] Cartesian) (j i : Fin 3) (x : Cartesian) :
    ℝ := D x (axis i) j

theorem memLp_fieldEntry {μ : Measure Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hD : MemLp D 2 μ) (j i : Fin 3) : MemLp (fieldEntry D j i) 2 μ :=
  ((EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ Cartesian (axis i))).comp_memLp' hD

/-- Pointwise action of a pulled-back Cartesian derivative on a compact scalar test. -/
def IsPhysicalTestDerivative {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) (Ω : Opens Cartesian)
    (L : Fin 3 → (𝓓(flatOpen ha Ω, ℝ) →ₗ[ℝ] 𝓓(flatOpen ha Ω, ℝ))) : Prop :=
  ∀ i φ x, L i φ x = fderiv ℝ (φ : Cartesian → ℝ) x
    (fderiv ℝ (unshear a) (shear a x) (axis i))

/-- A scalar component of the pulled-back physical weak derivative identity. -/
theorem weakDerivative_pairing {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {Ω : Opens Cartesian}
    {L : Fin 3 → (𝓓(flatOpen ha Ω, ℝ) →ₗ[ℝ] 𝓓(flatOpen ha Ω, ℝ))}
    (hL : IsPhysicalTestDerivative ha Ω L) {u : Cartesian → Cartesian}
    {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume (Ω : Set Cartesian) u D)
    (hu : MemLp u 2 (volume.restrict (Ω : Set Cartesian)))
    (hD : MemLp D 2 (volume.restrict (Ω : Set Cartesian)))
    (j i : Fin 3) (φ : 𝓓(flatOpen ha Ω, ℝ)) :
    chartRegular ha Ω (fieldEntry D j i) φ =
      -chartRegular ha Ω (fun x => u x j) (L i φ) := by
  let ψ := (φ : Cartesian → ℝ) ∘ unshear a
  have hψ := φ.contDiff.comp (contDiff_unshear ha)
  have hc := φ.hasCompactSupport.comp_homeomorph (shearHomeomorph ha).symm
  have hΩ : tsupport ψ ⊆ (Ω : Set Cartesian) := by
    rw [show ψ = (φ : Cartesian → ℝ) ∘ (shearHomeomorph ha).symm from rfl,
      tsupport_comp_eq_preimage (φ : Cartesian → ℝ) (shearHomeomorph ha).symm]
    intro y hy
    have h := φ.tsupport_subset hy
    change shear a (unshear a y) ∈ (Ω : Set Cartesian) at h
    simpa only [shear_unshear] using h
  have hw := Lemma02WeakIdentity.weakDerivative_coordinate hWeak hu hD hψ hc hΩ j i
  have hEmb := (shearHomeomorph ha).toMeasurableEquiv.measurableEmbedding
  have hM := chartMeasurePreserving ha Ω
  have hChain (x : Cartesian) : Lemma02WeakIdentity.testPartial i ψ (shear a x) = L i φ x := by
    rw [hL i φ x]
    unfold Lemma02WeakIdentity.testPartial
    change fderiv ℝ ((φ : Cartesian → ℝ) ∘ unshear a) (shear a x) (axis i) = _
    simp only [fderiv_comp (shear a x) (φ.contDiff.differentiable (by simp) _)
      (hasFDerivAt_unshear (ha.differentiable (by simp) _)).differentiableAt, unshear_shear,
      ContinuousLinearMap.comp_apply]
  have hleft : chartRegular ha Ω (fun x => u x j) (L i φ) =
      ∫ y in (Ω : Set Cartesian), Lemma02WeakIdentity.testPartial i ψ y * u y j := by
    rw [chartRegular_apply ha (memLp_component hu j),
      ← hM.integral_comp hEmb (fun y => Lemma02WeakIdentity.testPartial i ψ y * u y j)]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      congrArg (fun t : ℝ => t * u (shear a x) j) (hChain x).symm)
  have hright : chartRegular ha Ω (fieldEntry D j i) φ =
      ∫ y in (Ω : Set Cartesian), ψ y * D y (axis i) j := by
    rw [chartRegular_apply ha (memLp_fieldEntry hD j i),
      ← hM.integral_comp hEmb (fun y => ψ y * D y (axis i) j)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp [ψ, fieldEntry, unshear_shear])
  rw [hleft, hright]
  simpa only [neg_neg, ψ, axis] using (congrArg Neg.neg hw).symm

private theorem inner_axis (v : Cartesian) (j : Fin 3) : ⟪v, axis j⟫_ℝ = v j := by
  simpa only [axis, EuclideanSpace.basisFun_apply] using
    EuclideanSpace.inner_basisFun_real (Fin 3) v j

/-- The graph-chart momentum equation tested in a single Cartesian component. -/
theorem weakMomentum_pairing {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {Ω : Opens Cartesian}
    {L : Fin 3 → (𝓓(flatOpen ha Ω, ℝ) →ₗ[ℝ] 𝓓(flatOpen ha Ω, ℝ))}
    (hL : IsPhysicalTestDerivative ha Ω L) {S : Cartesian → Cartesian →L[ℝ] Cartesian}
    {f : Cartesian → Cartesian}
    (hS : ∀ j i, MemLp (fieldEntry S j i) 2 (volume.restrict (Ω : Set Cartesian)))
    (hf : MemLp f 2 (volume.restrict (Ω : Set Cartesian)))
    (hWeak : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Ω : Set Cartesian) →
      (∫ y in (Ω : Set Cartesian), frobeniusPairing (S y) (fderiv ℝ ψ y)) =
        ∫ y in (Ω : Set Cartesian), ⟪f y, ψ y⟫_ℝ)
    (j : Fin 3) (φ : 𝓓(flatOpen ha Ω, ℝ)) :
    (∑ i, chartRegular ha Ω (fieldEntry S j i) (L i φ)) =
      chartRegular ha Ω (fun y => f y j) φ := by
  let V : Cartesian → Cartesian := fun x => φ x • axis j
  have hV : ContDiff ℝ ∞ V := φ.contDiff.smul contDiff_const
  have hVc : HasCompactSupport V := φ.hasCompactSupport.smul_right
  have hVΩ : tsupport V ⊆ shear a ⁻¹' (Ω : Set Cartesian) :=
    (tsupport_smul_subset_left (φ : Cartesian → ℝ) (fun _ => axis j)).trans φ.tsupport_subset
  have h := weakMomentum_shear ha hWeak hV hVc hVΩ
  have hD (x : Cartesian) :
      fderiv ℝ V x = (fderiv ℝ (φ : Cartesian → ℝ) x).smulRight (axis j) :=
    (((φ.contDiff.differentiable (by simp) x).hasFDerivAt).smul_const (axis j)).fderiv
  have hLeft (x : Cartesian) :
      frobeniusPairing (S (shear a x))
        ((fderiv ℝ V x).comp (fderiv ℝ (unshear a) (shear a x))) =
        ∑ i, L i φ x * fieldEntry S j i (shear a x) := by
    rw [hD]
    change (∑ i : Fin 3, ⟪S (shear a x) (axis i),
      (fderiv ℝ (φ : Cartesian → ℝ) x
        (fderiv ℝ (unshear a) (shear a x) (axis i))) • axis j⟫_ℝ) = _
    apply Finset.sum_congr rfl
    intro i _
    simp only [← hL i φ x, real_inner_smul_right, inner_axis, fieldEntry]
  have hRight (x : Cartesian) :
      ⟪f (shear a x), V x⟫_ℝ = φ x * f (shear a x) j := by
    simp only [V, real_inner_smul_right, inner_axis]
  have hSum : (∑ i, chartRegular ha Ω (fieldEntry S j i) (L i φ)) =
      ∑ i, ∫ x in (flatOpen ha Ω : Set Cartesian), L i φ x * fieldEntry S j i (shear a x) :=
    Finset.sum_congr rfl (fun i _ => chartRegular_apply ha (hS j i) (L i φ))
  rw [hSum, chartRegular_apply ha (memLp_component hf j)]
  have hInt (i : Fin 3) : Integrable (fun x => L i φ x * fieldEntry S j i (shear a x))
      (volume.restrict (flatOpen ha Ω : Set Cartesian)) :=
    integralTest_mul ((hS j i).comp_measurePreserving (chartMeasurePreserving ha Ω)) (L i φ)
  rw [← integral_finsetSum Finset.univ (fun i _ => hInt i)]
  calc
    _ = ∫ x in (flatOpen ha Ω : Set Cartesian), frobeniusPairing (S (shear a x))
        ((fderiv ℝ V x).comp (fderiv ℝ (unshear a) (shear a x))) :=
      integral_congr_ae (Eventually.of_forall fun x => (hLeft x).symm)
    _ = ∫ x in (flatOpen ha Ω : Set Cartesian), ⟪f (shear a x), V x⟫_ℝ := h
    _ = _ := integral_congr_ae (Eventually.of_forall hRight)

/-- The a.e. divergence equation supplies the sum of diagonal regular distributions. -/
theorem divergence_pairing {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {Ω : Opens Cartesian}
    {D : Cartesian → Cartesian →L[ℝ] Cartesian} {d : Cartesian → ℝ}
    (hD : MemLp D 2 (volume.restrict (Ω : Set Cartesian)))
    (hd : MemLp d 2 (volume.restrict (Ω : Set Cartesian)))
    (hdiv : ∀ᵐ y ∂(volume.restrict (Ω : Set Cartesian)), divergenceOf (D y) = d y)
    (φ : 𝓓(flatOpen ha Ω, ℝ)) :
    (∑ i, chartRegular ha Ω (fieldEntry D i i) φ) = chartRegular ha Ω d φ := by
  have hSum : (∑ i, chartRegular ha Ω (fieldEntry D i i) φ) =
      ∑ i, ∫ x in (flatOpen ha Ω : Set Cartesian), φ x * fieldEntry D i i (shear a x) :=
    Finset.sum_congr rfl (fun i _ => chartRegular_apply ha (memLp_fieldEntry hD i i) φ)
  rw [hSum, chartRegular_apply ha hd]
  have hInt (i : Fin 3) : Integrable (fun x => φ x * fieldEntry D i i (shear a x))
      (volume.restrict (flatOpen ha Ω : Set Cartesian)) :=
    integralTest_mul ((memLp_fieldEntry hD i i).comp_measurePreserving
      (chartMeasurePreserving ha Ω)) φ
  rw [← integral_finsetSum Finset.univ (fun i _ => hInt i)]
  apply integral_congr_ae
  filter_upwards [(chartMeasurePreserving ha Ω).quasiMeasurePreserving.ae hdiv] with x hx
  simp only [← Finset.mul_sum]
  exact congrArg (fun t : ℝ => φ x * t) hx

/-- The physical stress and additive tensor source have the exact Cartesian entries. -/
theorem stressEntry_eq (η p : ℝ) (D Φ : Cartesian →L[ℝ] Cartesian) (j i : Fin 3) :
    (stress η p D + Φ) (axis i) j =
      η * (D (axis i) j + D (axis j) i) - (if j = i then p else 0) + Φ (axis i) j := by
  classical
  have hStrain : strain D (axis i) j = (D (axis i) j + D (axis j) i) / 2 :=
    Lemma02Korn.strain_entry D j i
  have hAxis : axis i j = if j = i then 1 else 0 := by
    simp [axis, PiLp.single_apply]
  simp only [stress, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hStrain, hAxis]
  split_ifs <;> ring

/-- Square integrability of each physical stress entry. -/
theorem memLp_stressEntry {μ : Measure Cartesian} {η : ℝ} {p : Cartesian → ℝ}
    {D Φ : Cartesian → Cartesian →L[ℝ] Cartesian} (hp : MemLp p 2 μ)
    (hD : MemLp D 2 μ) (hΦ : MemLp Φ 2 μ) (j i : Fin 3) :
    MemLp (fieldEntry (fun x => stress η (p x) (D x) + Φ x) j i) 2 μ := by
  have hP : MemLp (fun x => if j = i then p x else 0) 2 μ := by
    by_cases h : j = i
    · simpa only [h, ite_true] using hp
    · rw [show (fun x => if j = i then p x else 0) = (0 : Cartesian → ℝ) from
        funext fun x => ite_eq_right h]
      exact MemLp.zero
  have hEntry : fieldEntry (fun x => stress η (p x) (D x) + Φ x) j i =
      η • (fieldEntry D j i + fieldEntry D i j) - (fun x => if j = i then p x else 0) +
        fieldEntry Φ j i := by
    funext x
    exact stressEntry_eq η (p x) (D x) (Φ x) j i
  rw [hEntry]
  exact ((((memLp_fieldEntry hD j i).add (memLp_fieldEntry hD i j)).const_smul η).sub hP).add
    (memLp_fieldEntry hΦ j i)

/-- Exact constitutive identity for the actual square-integrable scalar stress distributions. -/
theorem stressEntry_distribution {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {Ω : Opens Cartesian}
    {η : ℝ} {p : Cartesian → ℝ} {D Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hp : MemLp p 2 (volume.restrict (Ω : Set Cartesian)))
    (hD : MemLp D 2 (volume.restrict (Ω : Set Cartesian)))
    (hΦ : MemLp Φ 2 (volume.restrict (Ω : Set Cartesian))) (j i : Fin 3) :
    chartRegular ha Ω (fieldEntry (fun x => stress η (p x) (D x) + Φ x) j i) =
      η • (chartRegular ha Ω (fieldEntry D j i) + chartRegular ha Ω (fieldEntry D i j)) -
        (if j = i then chartRegular ha Ω p else 0) + chartRegular ha Ω (fieldEntry Φ j i) := by
  classical
  let M := chartMeasurePreserving ha Ω
  have hEntry (j i : Fin 3) := (memLp_fieldEntry hD j i).comp_measurePreserving M
  have hΦEntry := (memLp_fieldEntry hΦ j i).comp_measurePreserving M
  have hP := hp.comp_measurePreserving M
  have hG (g h : Cartesian → ℝ)
      (hg : MemLp g 2 (volume.restrict (flatOpen ha Ω : Set Cartesian)))
      (hh : MemLp h 2 (volume.restrict (flatOpen ha Ω : Set Cartesian))) :
      regular (W := flatOpen ha Ω) (g - h) = regular g - regular h := by
    change regular (g + -h) = regular g - regular h
    rw [regular_add hg hh.neg, sub_eq_add_neg, ← neg_one_smul ℝ h, regular_smul hh]
    exact congrArg (fun T => regular (W := flatOpen ha Ω) g + T)
      (neg_one_smul ℝ (regular (W := flatOpen ha Ω) h))
  have hSummand (g : Cartesian → ℝ)
      (hg : MemLp g 2 (volume.restrict (flatOpen ha Ω : Set Cartesian)))
      (h : (fieldEntry (fun x => stress η (p x) (D x) + Φ x) j i) ∘ shear a =
        η • (fieldEntry D j i ∘ shear a + fieldEntry D i j ∘ shear a) - g +
          fieldEntry Φ j i ∘ shear a) :
      chartRegular ha Ω (fieldEntry (fun x => stress η (p x) (D x) + Φ x) j i) =
        η • (chartRegular ha Ω (fieldEntry D j i) + chartRegular ha Ω (fieldEntry D i j)) -
          regular g + chartRegular ha Ω (fieldEntry Φ j i) := by
    unfold chartRegular
    rw [h, regular_add ((((hEntry j i).add (hEntry i j)).const_smul η).sub hg) hΦEntry,
      hG _ _ (((hEntry j i).add (hEntry i j)).const_smul η) hg,
      regular_smul ((hEntry j i).add (hEntry i j)), regular_add (hEntry j i) (hEntry i j)]
  by_cases hij : j = i
  · rw [ite_eq_left hij]
    refine hSummand (p ∘ shear a) hP ?_
    funext x
    simp only [Function.comp_apply, fieldEntry, stressEntry_eq, hij, ite_true,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · rw [ite_eq_right hij, ← regular_zero (flatOpen ha Ω)]
    refine hSummand 0 MemLp.zero ?_
    funext x
    simp only [Function.comp_apply, fieldEntry, stressEntry_eq, hij, ite_false,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]

/-- Scalar tests of the exact physical weak stress and divergence on a graph patch. -/
theorem chart_weak_stress {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {Ω : Opens Cartesian}
    {L : Fin 3 → TestOperator (flatOpen ha Ω)} (hL : IsPhysicalTestDerivative ha Ω L)
    {η : ℝ} {u f : Cartesian → Cartesian} {p d : Cartesian → ℝ}
    {D Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hu : MemLp u 2 (volume.restrict (Ω : Set Cartesian)))
    (hD : MemLp D 2 (volume.restrict (Ω : Set Cartesian)))
    (hp : MemLp p 2 (volume.restrict (Ω : Set Cartesian)))
    (hd : MemLp d 2 (volume.restrict (Ω : Set Cartesian)))
    (hf : MemLp f 2 (volume.restrict (Ω : Set Cartesian)))
    (hΦ : MemLp Φ 2 (volume.restrict (Ω : Set Cartesian)))
    (hWeak : WeakDerivative volume (Ω : Set Cartesian) u D)
    (hdiv : ∀ᵐ y ∂(volume.restrict (Ω : Set Cartesian)), divergenceOf (D y) = d y)
    (hMomentum : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Ω : Set Cartesian) →
      (∫ y in (Ω : Set Cartesian),
        frobeniusPairing (stress η (p y) (D y) + Φ y) (fderiv ℝ ψ y)) =
        ∫ y in (Ω : Set Cartesian), ⟪f y, ψ y⟫_ℝ) :
    let U (j : Fin 3) := chartRegular ha Ω (fun x => u x j)
    let V (j i : Fin 3) := chartRegular ha Ω (fieldEntry D j i)
    let P := chartRegular ha Ω p
    let dFun := chartRegular ha Ω d
    let force (j : Fin 3) := chartRegular ha Ω (fun x => f x j)
    let flux (j i : Fin 3) := chartRegular ha Ω (fieldEntry Φ j i)
    (∀ j i φ, V j i φ = physicalDerivative (L i) (U j) φ) ∧
    (∀ φ, ∑ i, V i i φ = dFun φ) ∧
    (∀ j φ, (∑ i, (η * (V j i (L i φ) + V i j (L i φ)) -
      (if i = j then P (L i φ) else 0) + flux j i (L i φ))) = force j φ) := by
  dsimp only
  refine ⟨?_, divergence_pairing ha hD hd hdiv, ?_⟩
  · intro j i φ
    simpa only [physicalDerivative_apply] using weakDerivative_pairing ha hL hWeak hu hD j i φ
  · intro j φ
    calc
      _ = ∑ i, chartRegular ha Ω (fieldEntry (fun x => stress η (p x) (D x) + Φ x) j i)
          (L i φ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [stressEntry_distribution ha hp hD hΦ]
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, Ne.symm hij]
      _ = _ := weakMomentum_pairing ha hL (memLp_stressEntry hp hD hΦ) hf hMomentum j φ

end
end DropFormation.Manuscript.AppA.Lemma05NormalMomentumPhysical
