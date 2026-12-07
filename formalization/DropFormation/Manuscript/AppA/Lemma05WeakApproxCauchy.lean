import DropFormation.Manuscript.AppA.Lemma05WeakApproxLimit

/-! Uniform estimates for differences of smooth solutions on varying reference charts. -/

namespace DropFormation.Manuscript.AppA.Lemma05WeakApproxCauchy

open Filter MeasureTheory Metric Set
open Lemma05Statement Lemma05HalfSpaceTraction
open scoped ENNReal Topology

noncomputable section

/-- On a common flat patch, each sufficiently late difference can be represented on a
physical reference chart. The chart, its center and the pullback may depend on the pair,
while the outer and inner radii and the chart and pullback budgets are uniform. -/
def CurvedReferenceDifferenceTail (η β : ℝ) (k : ℕ) (r R K Kφ : ℝ)
    (S : Set Cartesian) (u_n : ℕ → Cartesian → Cartesian) (p_n : ℕ → Cartesian → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
    ∃ (U : Set Cartesian) (c : Cartesian) (χ : BoundaryChart U c R (max 2 (k + 1)) β K)
      (φ : Cartesian → Cartesian) (uΔ : Cartesian → Cartesian) (pΔ : Cartesian → ℝ)
      (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
      (b : Cartesian → Cartesian) (Bf BΦ Bd Bb Bu₀ Bp₀ : ℝ),
      MapsTo φ S (U ∩ ball c r) ∧
      HolderData S φ (k + 1) β Kφ ∧
      EqOn (fun x => uΔ (φ x)) (fun x => u_n n x - u_n m x) S ∧
      EqOn (fun x => pΔ (φ x)) (fun x => p_n n x - p_n m x) S ∧
      LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing uΔ (fderiv ℝ uΔ) pΔ f Φ d b ∧
      HolderData (U ∩ ball c R) uΔ (k + 1) β Bu₀ ∧
      HolderData (U ∩ ball c R) pΔ k β Bp₀ ∧
      ForceBound (U ∩ ball c R) β f Bf k ∧
      HolderData (U ∩ ball c R) Φ k β BΦ ∧
      HolderData (U ∩ ball c R) d k β Bd ∧
      (LocalChart.boundary χ).TractionData b k β Bb ∧
      Bf + BΦ + Bd + Bb + l2Norm (U ∩ ball c R) uΔ + l2Norm (U ∩ ball c R) pΔ ≤ ε

/-- The uniform curved a priori estimates and pullback bounds give full Hölder Cauchy
control in the common flat coordinates. -/
theorem holderData_cauchy_of_curved_reference_differences
    {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) {k : ℕ}
    {r R K Kφ : ℝ} (hr : 0 < r) (hrR : r < R) (hK : 0 ≤ K) (hKφ : 0 ≤ Kφ)
    {S : Set Cartesian} (hConv : Convex ℝ S)
    {u_n : ℕ → Cartesian → Cartesian} {p_n : ℕ → Cartesian → ℝ}
    (hTail : CurvedReferenceDifferenceTail η β k r R K Kφ S u_n p_n) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      HolderData S (fun x => u_n n x - u_n m x) (k + 1) β ε ∧
      HolderData S (fun x => p_n n x - p_n m x) k β ε := by
  obtain ⟨C, hC, hApriori⟩ :=
    Lemma05CurvedApriori.curved_apriori_boundary_holder η β hη hβ₀ hβ₁ k r R K hr hrR hK
  obtain ⟨Cu, hCu, hCompU⟩ := Lemma05CurvedFlattening.holderData_comp
    (E := Cartesian) (V := Cartesian) (k + 1) β Kφ hβ₀.le hβ₁.le hKφ
  obtain ⟨Cp, _hCp, hCompP⟩ := Lemma05CurvedFlattening.holderData_comp
    (E := Cartesian) (V := Cartesian) k β (4 * Kφ) hβ₀.le hβ₁.le (by positivity)
  let Cφ := max Cu Cp
  have hCφ : 0 ≤ Cφ := hCu.trans (le_max_left _ _)
  let A := (Cφ + 1) * (C + 1)
  have hA : 0 < A := mul_pos (by linarith) (by linarith)
  have hCφC : Cφ * C ≤ A :=
    mul_le_mul (by linarith) (by linarith) hC (by linarith)
  intro ε hε
  let δ := ε / A
  have hδ : 0 < δ := div_pos hε hA
  have hBudget {C' B : ℝ} (hC'φ : C' ≤ Cφ) (hB₀ : 0 ≤ B) (hB : B ≤ C * δ) :
      C' * B ≤ ε := calc
    C' * B ≤ Cφ * (C * δ) := mul_le_mul hC'φ hB hB₀ hCφ
    _ = (Cφ * C) * δ := (mul_assoc _ _ _).symm
    _ ≤ A * δ := mul_le_mul_of_nonneg_right hCφC hδ.le
    _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hA.ne']
  obtain ⟨N, hN⟩ := hTail δ hδ
  refine ⟨N, ?_⟩
  intro n hn m hm
  obtain ⟨U, c, χ, φ, uΔ, pΔ, f, Φ, d, b, Bf, BΦ, Bd, Bb, Bu₀, Bp₀,
    hMap, hφ, hEqU, hEqP, hWeak, hU₀, hP₀, hF, hΦ, hD, hTraction, hSmall⟩ := hN n hn m hm
  obtain ⟨Bu, Bp, hU, hP, hSum⟩ :=
    hApriori U c χ uΔ pΔ f Φ d b Bf BΦ Bd Bb Bu₀ Bp₀ hWeak hU₀ hP₀ hF hΦ hD hTraction
  have hBu : 0 ≤ Bu := Lemma05ClosedPatchAlgebra.holderBudget_nonneg hU.choose_spec
  have hBp : 0 ≤ Bp := Lemma05ClosedPatchAlgebra.holderBudget_nonneg hP.choose_spec
  have hSum' : Bu + Bp ≤ C * δ := hSum.trans (mul_le_mul_of_nonneg_left hSmall hC)
  have hφU : HolderData S φ (max 1 (k + 1)) β Kφ := by
    rw [max_eq_right (by omega : 1 ≤ k + 1)]
    exact hφ
  have hφP : HolderData S φ (max 1 k) β (4 * Kφ) :=
    Lemma05CurvedFlattening.holderData_ofLe_convex hConv (by omega) hβ₀.le hβ₁.le hφ
  exact ⟨Lemma05CurvedFlattening.holderData_mono
      (Lemma05CurvedFlattening.holderData_congr hEqU (hCompU hConv hMap hφU hU))
      (hBudget (le_max_left _ _) hBu (by linarith)),
    Lemma05CurvedFlattening.holderData_mono
      (Lemma05CurvedFlattening.holderData_congr hEqP (hCompP hConv hMap hφP hP))
      (hBudget (le_max_right _ _) hBp (by linarith))⟩

/-- Identify the little Hölder representatives on a smaller half-ball from the physical
reference difference estimates and strong convergence on the common half-ball. The
regularity of the approximants is only needed eventually. -/
theorem halfBall_littleLimits_of_curved_reference_differences
    {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) {k : ℕ}
    {r R K Kφ : ℝ} (hr : 0 < r) (hrR : r < R) (hK : 0 ≤ K) (hKφ : 0 ≤ Kφ)
    {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {Bu Bp : ℝ} {u_n : ℕ → Cartesian → Cartesian} {p_n : ℕ → Cartesian → ℝ}
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ} :
    let S := halfSpace ∩ ball (0 : Cartesian) t
    let V := halfSpace ∩ ball (0 : Cartesian) s
    CurvedReferenceDifferenceTail η β k r R K Kφ S u_n p_n →
    (∀ᶠ n in atTop, HolderData S (u_n n) (k + 1) β Bu ∧ LittleData S (u_n n) (k + 1) β ∧
      HolderData S (p_n n) k β Bp ∧ LittleData S (p_n n) k β) →
    MemLp u 2 (volume.restrict S) → MemLp p 2 (volume.restrict S) →
    Tendsto (fun n => eLpNorm (fun x => u_n n x - u x) 2 (volume.restrict S)) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm (fun x => p_n n x - p x) 2 (volume.restrict S)) atTop (𝓝 0) →
    ∃ (u' : Cartesian → Cartesian) (p' : Cartesian → ℝ) (Bu' Bp' : ℝ),
      u' =ᵐ[volume.restrict V] u ∧ p' =ᵐ[volume.restrict V] p ∧
      HolderData V u' (k + 1) β Bu' ∧ HolderData V p' k β Bp' ∧
      LittleData V u' (k + 1) β ∧ LittleData V p' k β := by
  intro S V hTail hReg hu hp hLu hLp
  have hConv : Convex ℝ S :=
    (convex_halfSpace_gt (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).isLinear 0).inter
      (convex_ball 0 t)
  have hCauchy := holderData_cauchy_of_curved_reference_differences
    hη hβ₀ hβ₁ hr hrR hK hKφ hConv hTail
  obtain ⟨N, hN⟩ := eventually_atTop.mp hReg
  let v_n : ℕ → Cartesian → Cartesian := fun n => u_n (n + N)
  let q_n : ℕ → Cartesian → ℝ := fun n => p_n (n + N)
  have hReg' (n : ℕ) : HolderData S (v_n n) (k + 1) β Bu ∧ LittleData S (v_n n) (k + 1) β ∧
      HolderData S (q_n n) k β Bp ∧ LittleData S (q_n n) k β :=
    hN (n + N) (Nat.le_add_left N n)
  have hCauchy' : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ m ≥ M,
      HolderData S (fun x => v_n n x - v_n m x) (k + 1) β ε ∧
      HolderData S (fun x => q_n n x - q_n m x) k β ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hCauchy ε hε
    exact ⟨M, fun n hn m hm => hM (n + N) (by omega) (m + N) (by omega)⟩
  obtain ⟨u', Bu', hu', hHolderU, hLittleU⟩ := Lemma05WeakApproxLimit.halfBall_littleLimit_of_holderData_cauchy
    hs hst hβ₀ hβ₁ (g_n := v_n) (fun n => (hReg' n).1) (fun n => (hReg' n).2.1)
    (fun ε hε => by
      obtain ⟨M, hM⟩ := hCauchy' ε hε
      exact ⟨M, fun n hn m hm => (hM n hn m hm).1⟩) hu (hLu.comp (tendsto_add_atTop_nat N))
  obtain ⟨p', Bp', hp', hHolderP, hLittleP⟩ := Lemma05WeakApproxLimit.halfBall_littleLimit_of_holderData_cauchy
    hs hst hβ₀ hβ₁ (g_n := q_n) (fun n => (hReg' n).2.2.1) (fun n => (hReg' n).2.2.2)
    (fun ε hε => by
      obtain ⟨M, hM⟩ := hCauchy' ε hε
      exact ⟨M, fun n hn m hm => (hM n hn m hm).2⟩) hp (hLp.comp (tendsto_add_atTop_nat N))
  exact ⟨u', p', Bu', Bp', hu', hp', hHolderU, hHolderP, hLittleU, hLittleP⟩

end

end DropFormation.Manuscript.AppA.Lemma05WeakApproxCauchy
