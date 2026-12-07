import DropFormation.Manuscript.AppA.Lemma05NormalSystem
import DropFormation.Manuscript.AppA.Lemma05NormalWeak
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Square-integrable representatives for the weak normal derivatives

The right sides of the differentiated divergence and momentum equations are
given by square-integrable functions. The test identities therefore recover
square-integrable representatives for the two leading normal derivatives.
-/

namespace DropFormation.Manuscript.AppA.Lemma05NormalRepresentatives

open Filter MeasureTheory TopologicalSpace
open scoped Distributions InnerProductSpace
open Lemma05NormalSystem Lemma05NormalWeak

/-- Pressure derivative determined by the two square-integrable data functions. -/
noncomputable def recoveredPressure (η : ℝ) (N : NormalField) (s : Cartesian → ℝ)
    (G : Cartesian → Cartesian) (x : Cartesian) : ℝ :=
  N.invNormSq x * ⟪N.coeff x, G x⟫_ℝ + η * s x

/-- Second normal velocity derivative determined by the two data functions. -/
noncomputable def recoveredVelocity (η : ℝ) (N : NormalField) (s : Cartesian → ℝ)
    (G : Cartesian → Cartesian) (x : Cartesian) : Cartesian :=
  (η * N.normSq x)⁻¹ • (recoveredPressure η N s G x • N.coeff x - G x)

private theorem recovered_equations {η : ℝ} (hη : η ≠ 0) (N : NormalField)
    (s : Cartesian → ℝ) (G : Cartesian → Cartesian) (x : Cartesian) :
    ⟪N.coeff x, recoveredVelocity η N s G x⟫_ℝ = s x ∧
      (-η * ‖N.coeff x‖ ^ 2) • recoveredVelocity η N s G x +
        recoveredPressure η N s G x • N.coeff x = G x := by
  have hQ : N.normSq x ≠ 0 := (zero_lt_one.trans_le (N.one_le_normSq x)).ne'
  constructor
  · simp only [recoveredVelocity, recoveredPressure, real_inner_smul_right, inner_sub_right,
      real_inner_self_eq_norm_sq, ← N.normSq_eq, NormalField.invNormSq]
    field_simp [hη, hQ]
    ring
  · rw [← N.normSq_eq, recoveredVelocity, smul_smul,
      show (-η * N.normSq x) * (η * N.normSq x)⁻¹ = -1 by
        rw [neg_mul, neg_mul, mul_inv_cancel₀ (mul_ne_zero hη hQ)], neg_one_smul]
    abel

private theorem integrable_test_product {Ω : Opens Cartesian}
    {μ : Measure Cartesian} [IsLocallyFiniteMeasure μ] (φ : 𝓓(Ω, ℝ)) {f : Cartesian → ℝ}
    (hf : MemLp f 2 μ) : Integrable (fun x => φ x * f x) μ := by
  have hφ : MemLp (φ : Cartesian → ℝ) 2 μ :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  exact hφ.integrable_mul hf

theorem recover_representatives {Ω : Opens Cartesian}
    {μ : Measure Cartesian} [IsLocallyFiniteMeasure μ]
    {η : ℝ} (hη : η ≠ 0) {N : NormalField}
    {A K : Fin 3 → (𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)} {p d : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ}
    {s : Cartesian → ℝ} {G : Cartesian → Cartesian}
    (hs : MemLp s 2 μ) (hG : MemLp G 2 μ)
    (hdRep : ∀ φ, d φ = ∫ x, φ x * s x ∂μ)
    (hKRep : ∀ i φ, K i φ = ∫ x, φ x * G x i ∂μ)
    (hDiv : ∀ φ, ∑ i, A i (N.coordTest i φ) = d φ)
    (hMom : ∀ i φ, (-η) * A i (N.normSqTest φ) + p (N.coordTest i φ) = K i φ) :
    MemLp (recoveredPressure η N s G) 2 μ ∧ MemLp (recoveredVelocity η N s G) 2 μ ∧
      (∀ φ, p φ = ∫ x, φ x * recoveredPressure η N s G x ∂μ) ∧
      (∀ i φ, A i φ = ∫ x, φ x * recoveredVelocity η N s G x i ∂μ) := by
  have hEquations (x : Cartesian) := recovered_equations hη N s G x
  obtain ⟨hp, hA⟩ := memLp_normal_derivatives hη N.smooth.continuous.aestronglyMeasurable
    (Eventually.of_forall N.vertical) hG hs
    (Eventually.of_forall fun x => (hEquations x).1) (Eventually.of_forall fun x => (hEquations x).2)
  have hGi (i : Fin 3) : MemLp (fun x => G x i) 2 μ :=
    (EuclideanSpace.proj i : Cartesian →L[ℝ] ℝ).comp_memLp' hG
  obtain ⟨hWeakP, hWeakA⟩ := solve_on_tests hη hDiv hMom
  have hPress (φ : 𝓓(Ω, ℝ)) : p φ = ∫ x, φ x * recoveredPressure η N s G x ∂μ := by
    let F (i : Fin 3) (x : Cartesian) := (N.invNormSqTest (N.coordTest i φ)) x * G x i
    have hF (i : Fin 3) : Integrable (F i) μ :=
      integrable_test_product (N.invNormSqTest (N.coordTest i φ)) (hGi i)
    have hdφ : Integrable (fun x => φ x * s x) μ := integrable_test_product φ hs
    have hSumIntegrable : Integrable (fun x => ∑ i, F i x) μ :=
      integrable_finsetSum _ (fun i _ => hF i)
    calc
      p φ = (∑ i, ∫ x, F i x ∂μ) + η * (∫ x, φ x * s x ∂μ) := by
        simp only [hWeakP φ, hdRep, hKRep, F]
      _ = ∫ x, (∑ i, F i x) + η * (φ x * s x) ∂μ := by
        rw [← integral_finsetSum Finset.univ (fun i _ => hF i), ← integral_const_mul,
          ← integral_add hSumIntegrable (hdφ.const_mul η)]
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          simp only [F, NormalField.invNormSqTest_apply, NormalField.coordTest_apply,
            recoveredPressure, PiLp.inner_apply, RCLike.inner_apply', RCLike.conj_to_real,
            NormalField.coord, mul_add, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl (fun _ _ => by ring)
          · ring
  refine ⟨hp, hA, hPress, ?_⟩
  intro i φ
  have hpI := integrable_test_product (N.invNormSqTest (N.coordTest i φ)) hp
  have hGI := integrable_test_product (N.invNormSqTest φ) (hGi i)
  rw [hWeakA i φ, hPress, hKRep, ← integral_sub hpI hGI, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [NormalField.invNormSqTest_apply, NormalField.coordTest_apply, recoveredVelocity,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, NormalField.coord, NormalField.invNormSq, mul_inv_rev]
    ring

/-- Each vertical differentiation recovers square-integrable representatives from the corresponding
data. The derivative of the graph normal in the vertical direction vanishes. -/
theorem recover_iterated_representatives {Ω : Opens Cartesian}
    {μ : Measure Cartesian} [IsLocallyFiniteMeasure μ]
    {η : ℝ} (hη : η ≠ 0) {N : NormalField}
    {A K : Fin 3 → (𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)} {p d : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ}
    (n : ℕ) {s : Cartesian → ℝ} {G : Cartesian → Cartesian}
    (hCoord : ∀ i x, fderiv ℝ (N.coord i) x (EuclideanSpace.single (2 : Fin 3) 1) = 0)
    (hs : MemLp s 2 μ) (hG : MemLp G 2 μ)
    (hdRep : ∀ φ, normalDerivative^[n] d φ = ∫ x, φ x * s x ∂μ)
    (hKRep : ∀ i φ, normalDerivative^[n] (K i) φ = ∫ x, φ x * G x i ∂μ)
    (hDiv : ∀ φ, ∑ i, A i (N.coordTest i φ) = d φ)
    (hMom : ∀ i φ, (-η) * A i (N.normSqTest φ) + p (N.coordTest i φ) = K i φ) :
    MemLp (recoveredPressure η N s G) 2 μ ∧ MemLp (recoveredVelocity η N s G) 2 μ ∧
      (∀ φ, normalDerivative^[n] p φ = ∫ x, φ x * recoveredPressure η N s G x ∂μ) ∧
      (∀ i φ, normalDerivative^[n] (A i) φ = ∫ x, φ x * recoveredVelocity η N s G x i ∂μ) := by
  obtain ⟨hDiv', hMom'⟩ := iterated_normal_system hCoord hDiv hMom n
  exact recover_representatives hη hs hG hdRep hKRep hDiv' hMom'

end DropFormation.Manuscript.AppA.Lemma05NormalRepresentatives
