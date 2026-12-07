import DropFormation.Manuscript.S04.Prop02SignedLaw

/-!
# Transport under the signed inverse chart

The stationary centre removes the spatial contribution to the minimum
derivative. The inverse label equation then gives the normalized chart
transport after subtraction of the two modulation terms.
-/

open Filter
open scoped Topology

noncomputable section

namespace DropFormation.Manuscript.S04.Prop02PhysicalDynamics

private theorem product_linear_apply (D : (ℝ × ℝ) →L[ℝ] ℝ) (a b : ℝ) :
    D (a, b) = a * D (1, 0) + b * D (0, 1) := by
  have h : ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul]

/-- At a stationary spatial point the height derivative along the moving
centre equals the fixed-label derivative of the height. -/
theorem hasDerivAt_moving_minimum {H : ℝ → ℝ → ℝ} {sC : ℝ → ℝ} {σ v A : ℝ}
    {D : (ℝ × ℝ) →L[ℝ] ℝ}
    (hH : HasFDerivAt (fun z : ℝ × ℝ => H z.1 z.2) D (σ, sC σ))
    (hC : HasDerivAt sC v σ)
    (hTime : HasDerivAt (fun t => H t (sC σ)) A σ)
    (hSpace : HasDerivAt (H σ) 0 (sC σ)) :
    HasDerivAt (fun t => H t (sC t)) A σ := by
  have hAtT : D (1, 0) = A :=
    (hH.comp_hasDerivAt_of_eq σ ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ (sC σ))) rfl).unique hTime
  have hAtS : D (0, 1) = 0 :=
    (hH.comp_hasDerivAt_of_eq (sC σ) ((hasDerivAt_const (sC σ) σ).prodMk
      (hasDerivAt_id (sC σ))) rfl).unique hSpace
  refine (hH.comp_hasDerivAt_of_eq σ ((hasDerivAt_id σ).prodMk hC) rfl).congr_deriv ?_
  rw [product_linear_apply D, hAtT, hAtS, one_mul, mul_zero, add_zero]

/-- The fixed-label time law at a stationary minimum supplies the logarithmic
mass law in the manuscript's normalized variables. -/
theorem hasDerivAt_log_moving_minimum {H E : ℝ → ℝ → ℝ} {sC T : ℝ → ℝ} {σ v : ℝ}
    {D : (ℝ × ℝ) →L[ℝ] ℝ} (hm : 0 < H σ (sC σ))
    (hH : HasFDerivAt (fun z : ℝ × ℝ => H z.1 z.2) D (σ, sC σ))
    (hC : HasDerivAt sC v σ) (hSpace : HasDerivAt (H σ) 0 (sC σ))
    (hTime : HasDerivAt (fun t => H t (sC σ))
      (H σ (sC σ) * (1 - (T σ - E σ (sC σ)) / H σ (sC σ))) σ) :
    HasDerivAt (fun t => Real.log (H t (sC t)))
      (1 - (T σ - E σ (sC σ)) / H σ (sC σ)) σ :=
  Prop02SignedLaw.hasDerivAt_log_minimum hm (hasDerivAt_moving_minimum hH hC hTime hSpace)

/-- A physical inverse label moves with velocity (-(V+widetilde W)s_\Lambda)
when the direct label has fixed-position velocity (V+widetilde W). -/
theorem hasDerivAt_inverseCoordinate {L : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    {σ y A d : ℝ} (hd : d ≠ 0)
    (hL : HasFDerivAt (fun z : ℝ × ℝ => L z.1 z.2)
      (A • ContinuousLinearMap.fst ℝ ℝ ℝ + d⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, s σ))
    (hS : DifferentiableAt ℝ s σ)
    (hInv : ∀ᶠ t in 𝓝 σ, L t (s t) = y) :
    HasDerivAt s (-(A * d)) σ := by
  have hPath := (hasDerivAt_id σ).prodMk hS.hasDerivAt
  have hComp := hL.comp_hasDerivAt_of_eq σ hPath rfl
  have hEq : A + d⁻¹ * deriv s σ = 0 := by
    have h := hComp.unique ((hasDerivAt_const σ y).congr_of_eventuallyEq hInv)
    change A * 1 + d⁻¹ * deriv s σ = 0 at h
    simpa only [mul_one] using h
  have hMul := congrArg (fun x : ℝ => d * x) hEq
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, mul_zero] at hMul
  exact hS.hasDerivAt.congr_deriv (by linarith [mul_comm d A])

/-- Substituting the modulation laws into the velocity of the physical
inverse label gives the time derivative of the normalized inverse chart. -/
theorem hasDerivAt_normalizedInverse {L : ℝ → ℝ → ℝ} {S l sC : ℝ → ℝ}
    {σ y V Wtilde M₀ M₁ r w Sy : ℝ}
    (hl : l σ ≠ 0) (hSy : Sy ≠ 0)
    (hL : HasFDerivAt (fun z : ℝ × ℝ => L z.1 z.2)
      ((V + Wtilde) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (l σ * Sy)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, sC σ + l σ * S σ))
    (hS : DifferentiableAt ℝ S σ)
    (hInv : ∀ᶠ t in 𝓝 σ, L t (sC t + l t * S t) = y)
    (hC : HasDerivAt sC (-(l σ * M₀)) σ)
    (hScale : HasDerivAt l (-(r + M₁) * l σ) σ)
    (hW : w = Wtilde * Sy - M₀ - M₁ * S σ) :
    HasDerivAt S (r * S σ - w - V * Sy) σ := by
  have hD := hC.fun_add (hScale.fun_mul hS.hasDerivAt)
  have hPhys : HasDerivAt (fun t => sC t + l t * S t) (-((V + Wtilde) * (l σ * Sy))) σ :=
    hasDerivAt_inverseCoordinate (mul_ne_zero hl hSy) hL hD.differentiableAt hInv
  have hEq := hD.unique hPhys
  refine hS.hasDerivAt.congr_deriv ((mul_right_inj' hl).mp ?_)
  change l σ * deriv S σ = l σ * (r * S σ - w - V * Sy)
  rw [hW]
  linear_combination hEq

/-- For a differentiable chart, the time and spatial derivatives determine
its full differential in the form used by Proposition 4.2. -/
theorem hasFDerivAt_chart_of_partials {S : ℝ → ℝ → ℝ} {σ y A B : ℝ}
    (hS : DifferentiableAt ℝ (fun z : ℝ × ℝ => S z.1 z.2) (σ, y))
    (hTime : HasDerivAt (fun t => S t y) A σ) (hSpace : HasDerivAt (S σ) B y) :
    HasFDerivAt (fun z : ℝ × ℝ => S z.1 z.2)
      (A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, y) := by
  let D := fderiv ℝ (fun z : ℝ × ℝ => S z.1 z.2) (σ, y)
  have hD : HasFDerivAt (fun z : ℝ × ℝ => S z.1 z.2) D (σ, y) := hS.hasFDerivAt
  have hT : D (1, 0) = A :=
    (hD.comp_hasDerivAt_of_eq σ ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ y)) rfl).unique hTime
  have hY : D (0, 1) = B :=
    (hD.comp_hasDerivAt_of_eq y ((hasDerivAt_const y σ).prodMk (hasDerivAt_id y)) rfl).unique hSpace
  convert hD using 1
  apply ContinuousLinearMap.ext
  rintro ⟨a, b⟩
  change A * a + B * b = D (a, b)
  rw [product_linear_apply D, hT, hY]
  ring

/-- Evaluating the physical inverse velocity at the centre and taking its
first spatial derivative give the centre and length modulation laws.
The scale hypothesis identifies the spatial derivative of the inverse's
time velocity with the time derivative of its spatial slope at zero. -/
theorem modulation_laws_of_inverseVelocity {sC l : ℝ → ℝ} {V F Sy sTime : ℝ → ℝ}
    {σ r dSy M₁ : ℝ} (hV₀ : V 0 = 0) (hSy₀ : Sy 0 = 1)
    (hV : HasDerivAt V r 0) (hSy : HasDerivAt Sy dSy 0)
    (hM₁ : HasDerivAt (fun y => F y * Sy y) M₁ 0)
    (hVel : ∀ᶠ y in 𝓝 (0 : ℝ), sTime y = -(l σ * ((V y + F y) * Sy y)))
    (hCentre : HasDerivAt sC (sTime 0) σ) (hScale : HasDerivAt l (deriv sTime 0) σ) :
    HasDerivAt sC (-(l σ * (F 0 * Sy 0))) σ ∧
      HasDerivAt l (-(r + M₁) * l σ) σ := by
  refine ⟨hCentre.congr_deriv ?_, hScale.congr_deriv ?_⟩
  · rw [hVel.self_of_nhds, hV₀, zero_add]
  · have hProduct : HasDerivAt (fun y => V y * Sy y) r 0 := by
      simpa only [hV₀, hSy₀, mul_one, zero_mul, add_zero] using hV.fun_mul hSy
    have hSum : HasDerivAt (fun y => V y * Sy y + F y * Sy y) (r + M₁) 0 :=
      hProduct.fun_add hM₁
    have hDeriv : HasDerivAt sTime (-(r + M₁) * l σ) 0 := by
      refine ((hSum.const_mul (-(l σ))).congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [hVel] with y hy
      rw [hy]
      ring
    exact hDeriv.deriv

/-- The material differential of the inverse chart follows from the physical
signed-label differential, the inverse identity, and the two modulation laws. -/
theorem hasFDerivAt_chart_of_signedLabel {L S : ℝ → ℝ → ℝ} {l sC : ℝ → ℝ}
    {σ y V F M₀ M₁ r W Sy : ℝ}
    (hl : l σ ≠ 0) (hSy : Sy ≠ 0)
    (hL : HasFDerivAt (fun z : ℝ × ℝ => L z.1 z.2)
      ((V + F) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (l σ * Sy)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, sC σ + l σ * S σ y))
    (hS : DifferentiableAt ℝ (fun z : ℝ × ℝ => S z.1 z.2) (σ, y))
    (hSpace : HasDerivAt (S σ) Sy y)
    (hInv : ∀ᶠ t in 𝓝 σ, L t (sC t + l t * S t y) = y)
    (hC : HasDerivAt sC (-(l σ * M₀)) σ)
    (hScale : HasDerivAt l (-(r + M₁) * l σ) σ)
    (hW : W = F * Sy - M₀ - M₁ * S σ y) :
    HasFDerivAt (fun z : ℝ × ℝ => S z.1 z.2)
      ((r * S σ y - W - V * Sy) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Sy • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, y) := by
  have hTime : DifferentiableAt ℝ (fun t => S t y) σ :=
    (hS.hasFDerivAt.comp_hasDerivAt_of_eq σ ((hasDerivAt_id σ).prodMk
      (hasDerivAt_const σ y)) rfl).differentiableAt
  exact hasFDerivAt_chart_of_partials hS
    (hasDerivAt_normalizedInverse hl hSy hL hTime hInv hC hScale hW) hSpace

end DropFormation.Manuscript.S04.Prop02PhysicalDynamics
