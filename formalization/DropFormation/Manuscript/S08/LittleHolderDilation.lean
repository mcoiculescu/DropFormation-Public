import DropFormation.Definitions.Evolution
import DropFormation.Manuscript.S08.ParameterDilation

/-!
# Period and time dilation of the little Hölder evolution class

Positive spatial dilation preserves the closure of the smooth profiles in the
Hölder metric. The bounded map on that closure transports the one-sided time
derivative in the regularity class of Theorem 1.1.
-/

namespace DropFormation.Manuscript.S08.LittleHolderDilation

open Set ParameterDilation
open scoped ContDiff ENNReal

noncomputable section

variable {a L α : ℝ} {k : ℕ}

private theorem circleJet_scaledRadius (ha : 0 < a) (hL : 0 < L)
    (j : ℕ) (f : AddCircle L → ℝ) (x : ℝ) :
    circleJet (a * L) j (scaledRadius ha hL f) x =
      (a * (a⁻¹) ^ j) * circleJet L j f (a⁻¹ * x) := by
  induction j generalizing x with
  | zero => simpa only [circleJet, iteratedDeriv_zero, pow_zero, mul_one] using
      liftCircle_scaledRadius ha hL f x
  | succ j ih =>
    change iteratedDeriv (j + 1) (liftCircle (a * L) (scaledRadius ha hL f)) x = _
    rw [iteratedDeriv_succ]
    change deriv (circleJet (a * L) j (scaledRadius ha hL f)) x = _
    rw [show circleJet (a * L) j (scaledRadius ha hL f) =
      (fun z ↦ (a * (a⁻¹) ^ j) * circleJet L j f (a⁻¹ * z)) from funext ih]
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
    simp only [circleJet, iteratedDeriv_succ, pow_succ, mul_assoc]

theorem dist_contractCircle (ha : 0 < a) (hL : 0 < L)
    (x y : AddCircle (a * L)) :
    dist (contractCircle ha hL x) (contractCircle ha hL y) = a⁻¹ * dist x y := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  obtain ⟨y, rfl⟩ := Quotient.exists_rep y
  change dist (contractCircle ha hL (x : AddCircle (a * L)))
    (contractCircle ha hL (y : AddCircle (a * L))) = _
  rw [contractCircle_coe, contractCircle_coe, dist_eq_norm, dist_eq_norm,
    ← AddCircle.coe_sub, ← AddCircle.coe_sub, ← mul_sub]
  have hperiod : a⁻¹ * (a * L) = L := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hnorm {p q : ℝ} (h : p = q) (z : ℝ) :
      ‖(z : AddCircle p)‖ = ‖(z : AddCircle q)‖ := by subst q; rfl
  rw [← hnorm hperiod (a⁻¹ * (x - y))]
  simpa only [abs_of_pos (inv_pos.mpr ha)] using
    AddCircle.norm_coe_mul (a * L) (x - y) a⁻¹

private theorem dist_real_mul (c x y : ℝ) (hc : 0 ≤ c) :
    dist (c * x) (c * y) = c * dist x y := by
  simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc]

private theorem edist_real_mul (c x y : ℝ) (hc : 0 ≤ c) :
    edist (c * x) (c * y) = ENNReal.ofReal c * edist x y := by
  rw [edist_dist, dist_real_mul c x y hc, ENNReal.ofReal_mul hc, ← edist_dist]

/-- A Lipschitz bound for radius dilation in the order-(k) Hölder metric. -/
def holderDilationFactor (a : ℝ) (k : ℕ) (α : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), a * (a⁻¹) ^ j) +
    (a * (a⁻¹) ^ k) * (a⁻¹) ^ α

theorem holderDilationFactor_pos (ha : 0 < a) (k : ℕ) (α : ℝ) :
    0 < holderDilationFactor a k α := by
  unfold holderDilationFactor
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)

theorem holderEDist_scaledRadius_le (ha : 0 < a) (hL : 0 < L)
    (f g : AddCircle L → ℝ) :
    holderEDist (a * L) k α (scaledRadius ha hL f) (scaledRadius ha hL g) ≤
      ENNReal.ofReal (holderDilationFactor a k α) * holderEDist L k α f g := by
  let C := holderDilationFactor a k α
  have hC : 0 ≤ C := (holderDilationFactor_pos ha k α).le
  have hCj (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : a * (a⁻¹) ^ j ≤ C :=
    (Finset.single_le_sum (f := fun i ↦ a * (a⁻¹) ^ i) (fun _ _ ↦ by positivity) hj).trans
      (le_add_of_nonneg_right (by positivity))
  have hJet : holderJetEDist (a * L) k (scaledRadius ha hL f) (scaledRadius ha hL g) ≤
      ENNReal.ofReal C * holderJetEDist L k f g := by
    unfold holderJetEDist
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ iSup_le fun x ↦ ?_
    have hc : 0 ≤ a * (a⁻¹) ^ j := by positivity
    rw [circleJet_scaledRadius, circleJet_scaledRadius, edist_real_mul _ _ _ hc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hCj j hj))
      (le_iSup (fun z ↦ edist (circleJet L j f z) (circleJet L j g z)) (a⁻¹ * x))
  have hInc : holderIncrementEDist (a * L) k α (scaledRadius ha hL f)
      (scaledRadius ha hL g) ≤ ENNReal.ofReal C * holderIncrementEDist L k α f g := by
    classical
    unfold holderIncrementEDist
    simp only [ENNReal.mul_iSup]
    refine iSup_le fun x ↦ iSup_le fun y ↦ ?_
    by_cases hxy : (x : AddCircle (a * L)) = (y : AddCircle (a * L))
    · rw [ite_eq_left hxy]
      exact zero_le
    rw [ite_eq_right hxy]
    let x' := a⁻¹ * x
    let y' := a⁻¹ * y
    have hxy' : (x' : AddCircle L) ≠ (y' : AddCircle L) := by
      intro h
      apply hxy
      apply (contractCircle ha hL).injective
      simpa only [contractCircle_coe] using h
    refine le_trans ?_ (le_iSup₂_of_le x' y' le_rfl)
    rw [ite_eq_right hxy']
    let d := dist (x : AddCircle (a * L)) (y : AddCircle (a * L))
    let d' := dist (x' : AddCircle L) (y' : AddCircle L)
    let c := a * (a⁻¹) ^ k
    let b := (a⁻¹) ^ α
    have hd : 0 < d := dist_pos.mpr hxy
    have hd' : 0 < d' := dist_pos.mpr hxy'
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hb : 0 < b := Real.rpow_pos_of_pos (inv_pos.mpr ha) _
    have hdp : 0 < d ^ α := Real.rpow_pos_of_pos hd _
    have hd'p : 0 < d' ^ α := Real.rpow_pos_of_pos hd' _
    have hcb : c * b ≤ C := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hpow : d' ^ α = b * d ^ α := by
      have heq : d' = a⁻¹ * d := by
        simpa only [d', d, x', y', contractCircle_coe] using dist_contractCircle ha hL
          (x : AddCircle (a * L)) (y : AddCircle (a * L))
      rw [heq, Real.mul_rpow (inv_nonneg.mpr ha.le) hd.le]
    let F := circleJet L k f x' - circleJet L k f y'
    let G := circleJet L k g x' - circleJet L k g y'
    change edist
        (circleJet (a * L) k (scaledRadius ha hL f) x -
          circleJet (a * L) k (scaledRadius ha hL f) y)
        (circleJet (a * L) k (scaledRadius ha hL g) x -
          circleJet (a * L) k (scaledRadius ha hL g) y) / ENNReal.ofReal (d ^ α) ≤
      ENNReal.ofReal C * (edist F G / ENNReal.ofReal (d' ^ α))
    simp only [circleJet_scaledRadius, ← mul_sub]
    change edist (c * F) (c * G) / ENNReal.ofReal (d ^ α) ≤ _
    simp only [edist_dist]
    rw [← ENNReal.ofReal_div_of_pos hdp, ← ENNReal.ofReal_div_of_pos hd'p,
      ← ENNReal.ofReal_mul hC, dist_real_mul _ _ _ hc]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (c * b) * (dist F G / d' ^ α) := by
        rw [hpow, mul_assoc c b, ← mul_div_assoc b, mul_div_mul_left _ _ hb.ne', mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcb (div_nonneg dist_nonneg hd'p.le)
  unfold holderEDist
  rw [mul_add]
  exact add_le_add hJet hInc

private theorem contDiff_scaledRadius {n : ℕ∞ω} (ha : 0 < a) (hL : 0 < L)
    {f : AddCircle L → ℝ} (hf : ContDiff ℝ n (liftCircle L f)) :
    ContDiff ℝ n (liftCircle (a * L) (scaledRadius ha hL f)) := by
  rw [show liftCircle (a * L) (scaledRadius ha hL f) =
    (fun z ↦ a * liftCircle L f (a⁻¹ * z)) from funext (liftCircle_scaledRadius ha hL f)]
  exact contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))

private theorem scaledRadius_zero (ha : 0 < a) (hL : 0 < L) :
    scaledRadius ha hL 0 = 0 := by
  funext z
  simp [scaledRadius]

private def scaledHolderProfile (ha : 0 < a) (hL : 0 < L)
    (f : HolderProfile L k α) : HolderProfile (a * L) k α :=
  ⟨scaledRadius ha hL f.val, contDiff_scaledRadius ha hL f.property.1, by
    rw [← scaledRadius_zero ha hL]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.property.2)
      (holderEDist_scaledRadius_le ha hL f.val 0)⟩

private theorem holderEDist_scaledRadius_toReal_le (ha : 0 < a) (hL : 0 < L)
    (f g : AddCircle L → ℝ) (hf : holderEDist L k α f g ≠ ⊤) :
    (holderEDist (a * L) k α (scaledRadius ha hL f) (scaledRadius ha hL g)).toReal ≤
      holderDilationFactor a k α * (holderEDist L k α f g).toReal := by
  rw [← ENNReal.toReal_ofReal_mul _ _ (holderDilationFactor_pos ha k α).le]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    (holderEDist_scaledRadius_le ha hL f g)

private theorem scaledHolderProfile_dist_le (ha : 0 < a) (hL : 0 < L)
    (f g : HolderProfile L k α) :
    dist (scaledHolderProfile ha hL f) (scaledHolderProfile ha hL g) ≤
      holderDilationFactor a k α * dist f g := by
  have hfinite : holderEDist L k α f.val g.val ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (holderEDist_triangle f.val 0 g.val)
    rw [holderEDist_comm 0 g.val]
    exact ENNReal.add_ne_top.mpr ⟨f.property.2, g.property.2⟩
  rw [holderProfile_dist, holderProfile_dist]
  exact holderEDist_scaledRadius_toReal_le ha hL f.val g.val hfinite

private theorem scaledHolderProfile_mem_closure (ha : 0 < a) (hL : 0 < L)
    (f : HolderProfile L k α) (hf : f ∈ closure (smoothHolderProfiles L k α)) :
    scaledHolderProfile ha hL f ∈ closure (smoothHolderProfiles (a * L) k α) := by
  rw [Metric.mem_closure_iff] at hf ⊢
  let C := holderDilationFactor a k α
  have hC : 0 < C := holderDilationFactor_pos ha k α
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := hf (ε / C) (div_pos hε hC)
  have hg' : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L g.val) := hg
  refine ⟨scaledHolderProfile ha hL g, contDiff_scaledRadius ha hL hg', ?_⟩
  calc
    _ ≤ C * dist f g := scaledHolderProfile_dist_le ha hL f g
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hfg hC
    _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hC.ne']

private def scaledLittleHolderLinear (ha : 0 < a) (hL : 0 < L) :
    LittleHolder L k α →ₗ[ℝ] LittleHolder (a * L) k α where
  toFun f := ⟨scaledHolderProfile ha hL f.val,
    scaledHolderProfile_mem_closure ha hL f.val f.property⟩
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    change scaledRadius ha hL (fun w ↦ f w + g w) z =
      scaledRadius ha hL f z + scaledRadius ha hL g z
    exact mul_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    change scaledRadius ha hL (fun w ↦ c * f w) z = c * scaledRadius ha hL f z
    exact mul_left_comm _ _ _

private theorem scaledLittleHolderLinear_norm_le (ha : 0 < a) (hL : 0 < L)
    (f : LittleHolder L k α) :
    ‖scaledLittleHolderLinear ha hL f‖ ≤ holderDilationFactor a k α * ‖f‖ := by
  rw [littleHolder_norm, littleHolder_norm]
  change (holderEDist (a * L) k α (scaledRadius ha hL f.val.val) 0).toReal ≤ _
  rw [← scaledRadius_zero ha hL]
  exact holderEDist_scaledRadius_toReal_le ha hL f.val.val 0 f.val.property.2

/-- Multiplication of the radius by (a), with argument contracted by (a^{-1}). -/
def scaledLittleHolder (ha : 0 < a) (hL : 0 < L) :
    LittleHolder L k α →L[ℝ] LittleHolder (a * L) k α :=
  (scaledLittleHolderLinear ha hL).mkContinuous (holderDilationFactor a k α)
    (scaledLittleHolderLinear_norm_le ha hL)

@[simp] theorem scaledLittleHolder_apply (ha : 0 < a) (hL : 0 < L)
    (f : LittleHolder L k α) (z : AddCircle (a * L)) :
    scaledLittleHolder ha hL f z = a * f (contractCircle ha hL z) := rfl

/-- Time dilation preserves the graph regularity, including the derivative within
the time domain at its initial point. -/
theorem hasGraphTimeRegularity_scaled (ha : 0 < a) (hL : 0 < L)
    [Fact (0 < L)] [Fact (0 < a * L)] (ν : ℝ)
    {times : Set ℝ} {h : ℝ → AddCircle L → ℝ}
    (hh : HasGraphTimeRegularity times α h) :
    HasGraphTimeRegularity ((fun t : ℝ ↦ (ν * a⁻¹) * t) ⁻¹' times) α
      (fun t ↦ scaledRadius ha hL (h ((ν * a⁻¹) * t))) := by
  obtain ⟨v₃, v₂, dv, hv₃, hv₂, hdv, hvals, hder⟩ := hh
  let A₃ : LittleHolder L 3 α →L[ℝ] LittleHolder (a * L) 3 α := scaledLittleHolder ha hL
  let A₂ : LittleHolder L 2 α →L[ℝ] LittleHolder (a * L) 2 α := scaledLittleHolder ha hL
  let c := ν * a⁻¹
  let τ : ℝ → ℝ := fun t ↦ c * t
  have hτ : Continuous τ := continuous_const.mul continuous_id
  have hmap : MapsTo τ (τ ⁻¹' times) times := mapsTo_preimage _ _
  refine ⟨A₃ ∘ v₃ ∘ τ, A₂ ∘ v₂ ∘ τ, fun t ↦ c • A₂ (dv (τ t)), ?_, ?_, ?_, ?_, ?_⟩
  · exact A₃.continuous.comp_continuousOn (hv₃.comp hτ.continuousOn hmap)
  · exact A₂.continuous.comp_continuousOn (hv₂.comp hτ.continuousOn hmap)
  · exact (A₂.continuous.comp_continuousOn (hdv.comp hτ.continuousOn hmap)).const_smul c
  · intro t ht
    obtain ⟨h₃, h₂⟩ := hvals (τ t) ht
    constructor <;> funext z
    · exact congrArg (fun F : AddCircle L → ℝ ↦ a * F (contractCircle ha hL z)) h₃
    · exact congrArg (fun F : AddCircle L → ℝ ↦ a * F (contractCircle ha hL z)) h₂
  · intro t ht
    have htd : HasDerivAt τ c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hcomp := (hder (τ t) ht).scomp t htd.hasDerivWithinAt hmap
    simpa only [map_smul] using
      A₂.hasFDerivAt.comp_hasDerivWithinAt t hcomp

private theorem mul_scaledTime (ha : 0 < a) {ν : ℝ} (hν : 0 < ν) (T : ℝ) :
    (ν * a⁻¹) * ((a / ν) * T) = T := by
  field_simp [ha.ne', hν.ne']

private theorem preimage_scaledTime_Ico (ha : 0 < a) {ν : ℝ} (hν : 0 < ν) (T : ℝ) :
    (fun t : ℝ ↦ (ν * a⁻¹) * t) ⁻¹' Ico 0 T = Ico 0 ((a / ν) * T) := by
  have hc : 0 < ν * a⁻¹ := mul_pos hν (inv_pos.mpr ha)
  ext t
  change (0 ≤ (ν * a⁻¹) * t ∧ (ν * a⁻¹) * t < T) ↔ 0 ≤ t ∧ t < (a / ν) * T
  refine and_congr (mul_nonneg_iff_of_pos_left hc) ?_
  calc
    (ν * a⁻¹) * t < T ↔ (ν * a⁻¹) * t < (ν * a⁻¹) * ((a / ν) * T) := by
      rw [mul_scaledTime ha hν T]
    _ ↔ t < (a / ν) * T := mul_lt_mul_iff_right₀ hc

/-- The graph evolution transports under dilation whenever its instantaneous
classical Stokes equations do. -/
theorem isPositiveStokesEvolution_scaled_of_transport (ha : 0 < a) (hL : 0 < L)
    [Fact (0 < L)] [Fact (0 < a * L)] {η₀ γ₀ η γ ν q T : ℝ} (hν : 0 < ν)
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (hs : IsPositiveStokesEvolution η₀ γ₀ α T h₀ h)
    (htransport : ∀ {f : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L},
      Continuous f → (∀ z, 0 < f z) → Differentiable ℝ (liftCircle L f) →
      ClassicalStokes η₀ γ₀ f u p →
      ClassicalStokes η γ (scaledRadius ha hL f) (scaledVelocity ha hL ν u)
        (scaledPressure ha hL q p)) :
    IsPositiveStokesEvolution η γ α ((a / ν) * T) (scaledRadius ha hL h₀)
      (fun t ↦ scaledRadius ha hL (h ((ν * a⁻¹) * t))) := by
  obtain ⟨hinit, hpos, htime, u, p, hstokes, hkin⟩ := hs
  have hset := preimage_scaledTime_Ico ha hν T
  have hreg := hasGraphTimeRegularity_scaled ha hL ν htime
  rw [hset] at hreg
  have hspatial (t : ℝ) (ht : t ∈ Ico 0 T) :
      Continuous (h t) ∧ Differentiable ℝ (liftCircle L (h t)) := by
    obtain ⟨v₃, v₂, dv, hv₃, hv₂, hdv, hvals, hder⟩ := htime
    rw [← (hvals t ht).1]
    exact ⟨isQuotientMap_quotient_mk'.continuous_iff.mpr (v₃ t).val.property.1.continuous,
      (v₃ t).val.property.1.differentiable (by norm_num)⟩
  refine ⟨by simp only [mul_zero, hinit], ?_, hreg, ?_⟩
  · intro t ht z
    have ht' : (ν * a⁻¹) * t ∈ Ico 0 T := by rwa [← hset] at ht
    exact mul_pos ha (hpos _ ht' _)
  · refine ⟨(fun t ↦ scaledVelocity ha hL ν (u ((ν * a⁻¹) * t))),
      (fun t ↦ scaledPressure ha hL q (p ((ν * a⁻¹) * t))), ?_, ?_⟩
    · intro t ht
      have ht' : (ν * a⁻¹) * t ∈ Ico 0 T := by rwa [← hset] at ht
      obtain ⟨hc, hd⟩ := hspatial _ ht'
      exact htransport hc (hpos _ ht') hd (hstokes _ ht')
    · have hk := kinematicOn_scaled ha hL ν hkin
      rwa [hset] at hk

/-- Dilation carries the unit-parameter positive evolution to the physical
equations on the rescaled interval. -/
theorem isPositiveStokesEvolution_scaled (ha : 0 < a) (hL : 0 < L)
    [Fact (0 < L)] [Fact (0 < a * L)] {η γ T : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (hs : IsPositiveStokesEvolution 1 1 α T h₀ h) :
    IsPositiveStokesEvolution η γ α ((a / (γ / η)) * T) (scaledRadius ha hL h₀)
      (fun t ↦ scaledRadius ha hL (h (((γ / η) * a⁻¹) * t))) := by
  apply isPositiveStokesEvolution_scaled_of_transport ha hL (q := γ) (div_pos hγ hη) hs
  intro f u p hc hp hd hstokes
  exact classicalStokes_scaled ha hL hη.ne' hc hp hd hstokes

/-- Joint smoothness at positive times is invariant under the linear
change of space and time. -/
theorem isSmoothPositiveTime_scaled (ha : 0 < a) (hL : 0 < L)
    {ν T : ℝ} (hν : 0 < ν) {h : ℝ → AddCircle L → ℝ}
    (hs : IsSmoothPositiveTime h T) :
    IsSmoothPositiveTime (fun t ↦ scaledRadius ha hL (h ((ν * a⁻¹) * t))) ((a / ν) * T) := by
  let c := ν * a⁻¹
  let S := Ioo (0 : ℝ) ((a / ν) * T) ×ˢ (univ : Set ℝ)
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (c * p.1, a⁻¹ * p.2)
  have hc : 0 < c := mul_pos hν (inv_pos.mpr ha)
  have hmap : MapsTo g S (Ioo (0 : ℝ) T ×ˢ (univ : Set ℝ)) := by
    intro p hp
    have hp' : p.1 ∈ Ioo (0 : ℝ) ((a / ν) * T) := hp.1
    refine ⟨⟨mul_pos hc hp'.1, ?_⟩, mem_univ _⟩
    calc
      c * p.1 < c * ((a / ν) * T) := mul_lt_mul_of_pos_left hp'.2 hc
      _ = T := mul_scaledTime ha hν T
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hcomp := (hs.comp hg.contDiffOn hmap).const_smul a
  refine hcomp.congr fun p _ ↦ ?_
  exact liftCircle_scaledRadius ha hL (h (c * p.1)) p.2

end

end DropFormation.Manuscript.S08.LittleHolderDilation
