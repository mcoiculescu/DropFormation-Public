import DropFormation.Definitions.PinchOff
import DropFormation.Manuscript.S08.ParameterDilation

/-!
# Dilation of the pinch-off asymptotics in §8

The normalized flow at unit viscosity and surface tension has period (L).
A length factor (a) gives period (aL), and a speed factor (ν = γ/η)
gives the physical pinch time (aT/ν). The same Eulerian profile describes
the new pinch-off, at the dilated centre and axial scale.
-/

namespace DropFormation.Manuscript.S08.AsymptoticDilation

open Filter Set
open scoped Topology
open ParameterDilation

noncomputable section

def normalizedTime (a ν t : ℝ) : ℝ :=
  (ν * a⁻¹) * t

def physicalPinchTime (a ν T : ℝ) : ℝ :=
  (a / ν) * T

def scaledEvolution {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ν : ℝ)
    (h : ℝ → AddCircle L → ℝ) : ℝ → AddCircle (a * L) → ℝ :=
  fun t ↦ scaledRadius ha hL (h (normalizedTime a ν t))

def physicalSimilarityScale (a ν β scale : ℝ) : ℝ :=
  a ^ (1 - β) * ν ^ β * scale

theorem normalizedTime_physicalPinchTime {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    (T : ℝ) :
    normalizedTime a ν (physicalPinchTime a ν T) = T := by
  unfold normalizedTime physicalPinchTime
  field_simp [ha.ne', hν.ne']

theorem remainingTime_eq {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) (T t : ℝ) :
    T - normalizedTime a ν t = (ν * a⁻¹) * (physicalPinchTime a ν T - t) := by
  rw [mul_sub]
  change T - normalizedTime a ν t =
    normalizedTime a ν (physicalPinchTime a ν T) - normalizedTime a ν t
  rw [normalizedTime_physicalPinchTime ha hν]

theorem tendsto_normalizedTime {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) (T : ℝ) :
    Tendsto (normalizedTime a ν) (𝓝[<] physicalPinchTime a ν T) (𝓝[<] T) := by
  have hc : Continuous (normalizedTime a ν) := continuous_const.mul continuous_id
  have hmaps : MapsTo (normalizedTime a ν) (Iio (physicalPinchTime a ν T)) (Iio T) := by
    intro t ht
    change normalizedTime a ν t < T
    have hlt : normalizedTime a ν t < normalizedTime a ν (physicalPinchTime a ν T) :=
      mul_lt_mul_of_pos_left ht (mul_pos hν (inv_pos.mpr ha))
    rwa [normalizedTime_physicalPinchTime ha hν] at hlt
  simpa only [normalizedTime_physicalPinchTime ha hν] using
    (hc.continuousWithinAt (x := physicalPinchTime a ν T)).tendsto_nhdsWithin hmaps

theorem normalizedTime_preimage_Ico {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) (T : ℝ) :
    normalizedTime a ν ⁻¹' Ico 0 T = Ico 0 (physicalPinchTime a ν T) := by
  have hpos := mul_pos hν (inv_pos.mpr ha)
  ext t
  change 0 ≤ (ν * a⁻¹) * t ∧ (ν * a⁻¹) * t < T ↔ 0 ≤ t ∧ t < physicalPinchTime a ν T
  refine and_congr (mul_nonneg_iff_of_pos_left hpos) ?_
  have hT := normalizedTime_physicalPinchTime ha hν T
  change (ν * a⁻¹) * physicalPinchTime a ν T = T at hT
  exact ⟨fun ht ↦ (mul_lt_mul_iff_right₀ hpos).1 (ht.trans_eq hT.symm),
    fun ht ↦ (mul_lt_mul_of_pos_left ht hpos).trans_eq hT⟩

theorem contractCircle_add {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (x y : AddCircle (a * L)) :
    contractCircle ha hL (x + y) = contractCircle ha hL x + contractCircle ha hL y := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  change contractCircle ha hL ((x : AddCircle (a * L)) + (y : AddCircle (a * L))) = _
  rw [← AddCircle.coe_add, contractCircle_coe, mul_add, AddCircle.coe_add,
    contractCircle_coe, contractCircle_coe]

theorem minimumRadius_scaled {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {h : AddCircle L → ℝ} (hh : Continuous h) :
    minimumRadius (scaledRadius ha hL h) = a * minimumRadius h := by
  let : Fact (0 < L) := ⟨hL⟩
  have hRange : range (scaledRadius ha hL h) = (fun x ↦ a * x) '' range h := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, mem_range_self (contractCircle ha hL z), rfl⟩
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨(contractCircle ha hL).symm z, by simp [scaledRadius]⟩
  unfold minimumRadius
  rw [hRange]
  exact ((OrderIso.mulLeft₀ a ha).map_csInf' (range_nonempty h)
    (isCompact_range hh).bddBelow).symm

theorem hasPinchRate_scaled {a L η γ δ T : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hη : 0 < η) (hγ : 0 < γ) {h : ℝ → AddCircle L → ℝ}
    (hc : ∀ᶠ t in 𝓝[<] T, Continuous (h t))
    (hr : HasPinchRate h δ 1 1 T) :
    HasPinchRate (scaledEvolution ha hL (γ / η) h) δ γ η (physicalPinchTime a (γ / η) T) := by
  let ν := γ / η
  have hν : 0 < ν := div_pos hγ hη
  have ht := tendsto_normalizedTime ha hν T
  refine (hr.comp ht).congr' ?_
  filter_upwards [ht.eventually hc] with t hct
  simp only [Function.comp_apply, scaledEvolution, div_self one_ne_zero, mul_one]
  change _ = minimumRadius (scaledRadius ha hL (h (normalizedTime a ν t))) /
    (Similarity.chiMin δ * ν * (physicalPinchTime a ν T - t))
  have hd : Similarity.chiMin δ * ν * (physicalPinchTime a ν T - t) =
      a * (Similarity.chiMin δ * (T - normalizedTime a ν t)) := by
    rw [remainingTime_eq ha hν]
    field_simp [ha.ne']
  rw [minimumRadius_scaled ha hL hct, hd, mul_div_mul_left _ _ ha.ne']

theorem similarityIncrement_scaled {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    (β scale T t ξ : ℝ) (ht : t < physicalPinchTime a ν T) :
    a⁻¹ * (physicalSimilarityScale a ν β scale * (physicalPinchTime a ν T - t) ^ β * ξ) =
      scale * (T - normalizedTime a ν t) ^ β * ξ := by
  rw [remainingTime_eq ha hν, Real.mul_rpow (mul_pos hν (inv_pos.mpr ha)).le (sub_nonneg.mpr ht.le),
    Real.mul_rpow hν.le (inv_pos.mpr ha).le, Real.inv_rpow ha.le, physicalSimilarityScale,
    Real.rpow_sub ha, Real.rpow_one, div_eq_mul_inv]
  calc
    _ = (a⁻¹ * a) * (scale * (ν ^ β * (a ^ β)⁻¹ * (physicalPinchTime a ν T - t) ^ β) * ξ) :=
      by ring
    _ = _ := by rw [inv_mul_cancel₀ ha.ne', one_mul]

theorem hasSimilarityLimit_scaled {a L η γ δ T scale : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hη : 0 < η) (hγ : 0 < γ) {h : ℝ → AddCircle L → ℝ} {Φ : ℝ → ℝ} {z : AddCircle L}
    (hs : HasSimilarityLimit h Φ δ 1 1 T z scale) :
    HasSimilarityLimit (scaledEvolution ha hL (γ / η) h) Φ δ γ η
      (physicalPinchTime a (γ / η) T) ((contractCircle ha hL).symm z)
      (physicalSimilarityScale a (γ / η) (Similarity.beta δ) scale) := by
  let ν := γ / η
  let β := Similarity.beta δ
  let T' := physicalPinchTime a ν T
  let clock := normalizedTime a ν
  have hν : 0 < ν := div_pos hγ hη
  have hclock : Tendsto clock (𝓝[<] T') (𝓝[<] T) := tendsto_normalizedTime ha hν T
  intro K hK
  have ht : TendstoUniformlyOn
      (fun t ξ ↦ h (clock t) (z + ((scale * (T - clock t) ^ β * ξ : ℝ) : AddCircle L)) /
        (T - clock t)) Φ (𝓝[<] T') (Icc (-K) K) := by
    intro U hU
    simpa only [div_self one_ne_zero, one_mul, β, Real.rpow_eq_pow] using!
      hclock.eventually (hs K hK U hU)
  refine ht.congr ?_
  filter_upwards [self_mem_nhdsWithin (s := Iio T') (a := T')] with t ht
  intro ξ _
  change h (clock t) (z + ((scale * (T - clock t) ^ β * ξ : ℝ) : AddCircle L)) /
    (T - clock t) =
      (a * h (clock t) (contractCircle ha hL
        ((contractCircle ha hL).symm z +
          ((physicalSimilarityScale a ν β scale * (T' - t) ^ β * ξ : ℝ) : AddCircle (a * L))))) /
        (ν * (T' - t))
  have hd : ν * (T' - t) = a * (T - clock t) := by
    simp only [clock, T', remainingTime_eq ha hν]
    field_simp [ha.ne']
  rw [contractCircle_add, Homeomorph.apply_symm_apply, contractCircle_coe,
    similarityIncrement_scaled ha hν β scale T t ξ ht, hd, mul_div_mul_left _ _ ha.ne']

theorem iteratedDeriv_scaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle L → ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (liftCircle (a * L) (scaledRadius ha hL h)) x =
      (a * (a⁻¹) ^ j) * iteratedDeriv j (liftCircle L h) (a⁻¹ * x) := by
  induction j generalizing x with
  | zero => simpa only [iteratedDeriv_zero, pow_zero, mul_one] using liftCircle_scaledRadius ha hL h x
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    rw [show iteratedDeriv j (liftCircle (a * L) (scaledRadius ha hL h)) =
      (fun z ↦ (a * (a⁻¹) ^ j) * iteratedDeriv j (liftCircle L h) (a⁻¹ * z)) from funext ih]
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, pow_succ]
    ring

theorem exteriorLift_scaled {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (z : AddCircle L) :
    exteriorLift ((contractCircle ha hL).symm z) =
      (fun x : ℝ ↦ a⁻¹ * x) ⁻¹' exteriorLift z := by
  ext x
  change (x : AddCircle (a * L)) ≠ (contractCircle ha hL).symm z ↔
    ((a⁻¹ * x : ℝ) : AddCircle L) ≠ z
  rw [← contractCircle_coe ha hL x]
  exact not_congr ⟨fun e ↦ by rw [e, Homeomorph.apply_symm_apply],
    fun e ↦ (contractCircle ha hL).injective (e.trans (Homeomorph.apply_symm_apply _ _).symm)⟩

theorem hasSmoothExteriorLimit_scaled {a L η γ T : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hη : 0 < η) (hγ : 0 < γ) {h : ℝ → AddCircle L → ℝ} {z : AddCircle L}
    (he : HasSmoothExteriorLimit h T z) :
    HasSmoothExteriorLimit (scaledEvolution ha hL (γ / η) h)
      (physicalPinchTime a (γ / η) T) ((contractCircle ha hL).symm z) := by
  obtain ⟨f, hfpos, hfsmooth, hfconv⟩ := he
  let ν := γ / η
  let T' := physicalPinchTime a ν T
  let clock := normalizedTime a ν
  let g : ℝ →L[ℝ] ℝ := a⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hclock : Tendsto clock (𝓝[<] T') (𝓝[<] T) :=
    tendsto_normalizedTime ha (div_pos hγ hη) T
  refine ⟨scaledRadius ha hL f, ?_, ?_, ?_⟩
  · intro w hw
    apply mul_pos ha (hfpos _ ?_)
    intro hw'
    exact hw ((contractCircle ha hL).injective (hw'.trans (Homeomorph.apply_symm_apply _ _).symm))
  · rw [exteriorLift_scaled, funext (liftCircle_scaledRadius ha hL f)]
    have hscaled := (hfsmooth.comp_continuousLinearMap g).const_smul a
    exact hscaled
  · intro j K hK hsub
    let c := a * (a⁻¹) ^ j
    have hc : 0 < c := mul_pos ha (pow_pos (inv_pos.mpr ha) _)
    have hK' : IsCompact (g '' K) := hK.image g.continuous
    have hsub' : g '' K ⊆ exteriorLift z := by
      rintro y ⟨x, hx, rfl⟩
      have hx' : x ∈ exteriorLift ((contractCircle ha hL).symm z) := hsub hx
      rw [exteriorLift_scaled ha hL z] at hx'
      exact hx'
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hu := Metric.tendstoUniformlyOn_iff.mp (hfconv j (g '' K) hK' hsub')
      (ε / c) (div_pos hε hc)
    filter_upwards [hclock.eventually hu] with t ht
    intro x hx
    have hx' : g x ∈ g '' K := mem_image_of_mem g hx
    have hbound := ht (g x) hx'
    change dist (iteratedDeriv j (liftCircle (a * L) (scaledRadius ha hL f)) x)
      (iteratedDeriv j (liftCircle (a * L) (scaledRadius ha hL (h (clock t)))) x) < ε
    rw [iteratedDeriv_scaledRadius, iteratedDeriv_scaledRadius, Real.dist_eq, ← mul_sub, abs_mul]
    rw [show a * (a⁻¹) ^ j = c from rfl, abs_of_pos hc, mul_comm c]
    exact (lt_div_iff₀ hc).mp (by simpa only [Real.dist_eq] using! hbound)

end

end DropFormation.Manuscript.S08.AsymptoticDilation
