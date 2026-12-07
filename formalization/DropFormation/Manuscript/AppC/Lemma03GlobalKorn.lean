import DropFormation.Manuscript.AppC.Lemma02PressureNorm
import DropFormation.Manuscript.AppC.Lemma03PhysicalStrainSpace
import DropFormation.Manuscript.AppC.Lemma03SlabMean

/-!
# Global Korn estimates for the strain space

The radius slabs on a half-step lattice cover the tube with bounded overlap.
The two chains from the central slab control the cost of using one translation
throughout a window. The axial volume mean fixes that translation.
-/

namespace DropFormation.Manuscript.AppC.Lemma03GlobalKorn

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (GradientLp strainLp strainLp_ae)
open AppA.Lemma03PhysicalGradient (cartesianFrobenius integral_cartesianFrobenius_sq_bounds)
open AppB.Lemma01MeanSubtraction (axialUnit slabAxialMean)
open AppB.ScreenedPressureSlab (unitSlab isOpen_unitSlab)
open Lemma02EnergyGeometry Lemma02LpPressure Lemma02RampCancellation Lemma02RadiusSlab Lemma02Stress
open Lemma03Exhaustion Lemma03PhysicalStrainSpace Lemma03SlabMean Lemma03SlabSymmetry
open Lemma03StrainHilbert Lemma03StrainRange
open Prop01GraphChange (graphTube)
open scoped ENNReal InnerProductSpace

noncomputable section

abbrev TubeRep (h : ℝ → ℝ) (hc : Continuous h) (hFinite : volume (unitSlab h 1) < ∞) :=
  EnergyRep (graphTube h) (tubeConstraints h hc hFinite)

def window (h : ℝ → ℝ) (M : ℝ) : Set Cartesian := rampSlab h (Icc (-M) M)

private theorem rampSlab_univ_eq_graphTube (h : ℝ → ℝ) : rampSlab h univ = graphTube h := by
  ext x
  change (x 2 ∈ (univ : Set ℝ) ∧ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (x 2)) ↔
    ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (x 2)
  simp

theorem radiusSlab_subset_centeredCut {h : ℝ → ℝ}
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) (c : ℝ) :
    ∃ n, radiusSlab h c ⊆ centeredCut (graphTube h) n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|c| + 11 / 10)
  refine ⟨n, fun x hx => ⟨hx.2, ?_⟩⟩
  have hAxial : x 2 ∈ Ioo (c - h c) (c + h c) := hx.1
  exact abs_lt.mpr ⟨by linarith only [hAxial.1, hUp c, neg_abs_le c, hn],
    by linarith only [hAxial.2, hUp c, le_abs_self c, hn]⟩

theorem memLp_window {h : ℝ → ℝ} {hc : Continuous h} {hFinite : volume (unitSlab h 1) < ∞}
    (u : TubeRep h hc hFinite) (M : ℝ) : MemLp u.velocity 2 (volume.restrict (window h M)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hSub : window h M ⊆ centeredCut (graphTube h) n := by
    intro x hx
    have hAxial : x 2 ∈ Icc (-M) M := hx.1
    exact ⟨hx.2, abs_lt.mpr ⟨by linarith only [hAxial.1, hn], by linarith only [hAxial.2, hn]⟩⟩
  exact (u.memVelocity n).mono_measure (Measure.restrict_mono_set volume hSub)

/-- The local inputs supplied by the normalized Korn estimates on radius slabs. -/
structure SlabKornEstimates {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : volume (unitSlab h 1) < ∞) (B : ℝ) : Prop where
  velocity (u : TubeRep h hc hFinite) (c : ℝ) :
    ∃ m : ℝ, IntegrableOn (fun x => ‖u.velocity x - m • axialUnit‖ ^ 2) (radiusSlab h c) ∧
      (∫ x in radiusSlab h c, ‖u.velocity x - m • axialUnit‖ ^ 2) ≤
        B * ∫ x in radiusSlab h c, strainDensity (u.gradient x)
  gradient (u : TubeRep h hc hFinite) (c : ℝ) :
    (∫ x in radiusSlab h c, gradientDensity (u.gradient x)) ≤
      B * ∫ x in radiusSlab h c, strainDensity (u.gradient x)

variable {h : ℝ → ℝ} {hc : Continuous h} {hFinite : volume (unitSlab h 1) < ∞}

private theorem integrable_sq_norm {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Cartesian} {f : Cartesian → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

theorem strain_energy_integrable (u : TubeRep h hc hFinite) :
    IntegrableOn (fun x => strainDensity (u.gradient x)) (graphTube h) := by
  have hA := columns.comp_memLp' (Lp.memLp (strainLp (graphTube h) u.gradient))
  exact (integrable_sq_norm hA).congr ((strainLp_ae (graphTube h) u.gradient).mono fun x hx => by
    change ‖columns (strainLp (graphTube h) u.gradient x)‖ ^ 2 = _
    rw [hx, norm_columns_strain_sq])

theorem strain_energy_eq_sq_norm (u : TubeRep h hc hFinite) :
    (∫ x in graphTube h, strainDensity (u.gradient x)) =
      ‖strainCoordinates (graphTube h) u.gradient‖ ^ 2 := by
  let S := strainCoordinates (graphTube h) u.gradient
  change _ = ‖S‖ ^ 2
  rw [← Lp.toLp_coeFn S (Lp.memLp S), sq_norm_toLp_eq_integral]
  apply integral_congr_ae
  filter_upwards [columns.coeFn_compLpL (strainLp (graphTube h) u.gradient),
    strainLp_ae (graphTube h) u.gradient] with x hcol hstrain
  change strainDensity (u.gradient x) = ‖S x‖ ^ 2
  rw [show S x = columns (strainLp (graphTube h) u.gradient x) from hcol, hstrain,
    norm_columns_strain_sq]

theorem gradient_energy_eq_sq_norm (u : TubeRep h hc hFinite) :
    (∫ x in graphTube h, gradientDensity (u.gradient x)) =
      ‖columns.compLpL 2 (volume.restrict (graphTube h)) u.gradient‖ ^ 2 := by
  let G := columns.compLpL 2 (volume.restrict (graphTube h)) u.gradient
  change _ = ‖G‖ ^ 2
  rw [← Lp.toLp_coeFn G (Lp.memLp G), sq_norm_toLp_eq_integral]
  exact integral_congr_ae ((columns.coeFn_compLpL u.gradient).mono fun x hx => by
    change gradientDensity (u.gradient x) = ‖G x‖ ^ 2
    rw [show G x = columns (u.gradient x) from hx, norm_columns_sq])

theorem norm_global_gradient_le (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hK : SlabKornEstimates hc hFinite B) (u : TubeRep h hc hFinite) :
    ‖columns.compLpL 2 (volume.restrict (graphTube h)) u.gradient‖ ≤
      Real.sqrt (5 * B) * ‖strainCoordinates (graphTube h) u.gradient‖ := by
  let Ω := graphTube h
  let f (x : Cartesian) := strainDensity (u.gradient x)
  let g (x : Cartesian) := gradientDensity (u.gradient x)
  have hΩ : MeasurableSet Ω := (Prop01GraphChange.isOpen_graphTube hc).measurableSet
  have hF := (integrable_indicator_iff hΩ).2 (strain_energy_integrable u)
  have hF₀ : ∀ x, 0 ≤ Ω.indicator f x := by
    intro x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      exact strainDensity_nonneg _
    · simp [indicator_of_notMem hx]
  have hG : IntegrableOn g Ω := by
    have hg := integrable_sq_norm (columns.comp_memLp' (Lp.memLp u.gradient))
    change Integrable (fun x : Cartesian => ‖columns (u.gradient x)‖ ^ 2) (volume.restrict Ω) at hg
    simpa only [IntegrableOn, g, norm_columns_sq] using hg
  have hS (c : ℝ) : radiusSlab h c ⊆ Ω := fun _ hx => hx.2
  have hfEq (c : ℝ) : (∫ x in radiusSlab h c, Ω.indicator f x) =
      ∫ x in radiusSlab h c, f x :=
    setIntegral_congr_fun (measurableSet_rampSlab hc.measurable measurableSet_Ioo)
      (fun _ hx => indicator_of_mem (hS c hx) _)
  have hLocal (j : ℤ) : (∫ x in radiusSlab h (0 + (j : ℝ) / 2), g x) ≤
      B * ∫ x in radiusSlab h (0 + (j : ℝ) / 2), Ω.indicator f x := by
    rw [hfEq]
    exact hK.gradient u _
  have hg₀ (x : Cartesian) : 0 ≤ g x := by
    change 0 ≤ gradientDensity (u.gradient x)
    rw [← norm_columns_sq]
    exact sq_nonneg _
  have hEnergy := (global_gradient_sq_le_from_slabs hc.measurable hLo hUp 0 hF hF₀ hg₀ hB
    (fun j => hG.mono_set (hS (0 + (j : ℝ) / 2))) hLocal).2
  rw [rampSlab_univ_eq_graphTube, integral_indicator hΩ] at hEnergy
  change (∫ x in graphTube h, gradientDensity (u.gradient x)) ≤
    5 * B * (∫ x in graphTube h, strainDensity (u.gradient x)) at hEnergy
  rw [gradient_energy_eq_sq_norm, strain_energy_eq_sq_norm] at hEnergy
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 5 * B)]
  exact hEnergy

private theorem restrict_biUnion_finset_le {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (U : ι → Set X) :
    μ.restrict (⋃ j ∈ s, U j) ≤ ∑ j ∈ s, μ.restrict (U j) := by
  have hf := Measure.restrict_biUnion_le (μ := μ) (s := U) (Finset.countable_toSet s)
  rw [Measure.sum_fintype, Finset.univ_eq_attach] at hf
  exact hf.trans_eq (Finset.sum_attach s fun j => μ.restrict (U j))

private theorem integral_le_sum_of_cover {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) {T : Set X} (s : Finset ι) {U W : ι → Set X}
    (hCover : T ⊆ (⋃ j ∈ s, U j) ∪ ⋃ j ∈ s, W j)
    {f : X → ℝ} (hf₀ : ∀ x, 0 ≤ f x)
    (hU : ∀ j ∈ s, IntegrableOn f (U j) μ) (hW : ∀ j ∈ s, IntegrableOn f (W j) μ) :
    (∫ x in T, f x ∂μ) ≤ (∑ j ∈ s, ∫ x in U j, f x ∂μ) + ∑ j ∈ s, ∫ x in W j, f x ∂μ := by
  have hMeasures : μ.restrict T ≤
      (∑ j ∈ s, μ.restrict (U j)) + ∑ j ∈ s, μ.restrict (W j) :=
    ((Measure.restrict_mono_set μ hCover).trans (Measure.restrict_union_le _ _)).trans
      (add_le_add (restrict_biUnion_finset_le μ s U) (restrict_biUnion_finset_le μ s W))
  have hIntU := integrable_finsetSum_measure.2 hU
  have hIntW := integrable_finsetSum_measure.2 hW
  exact (integral_mono_measure hMeasures (Eventually.of_forall hf₀) (hIntU.add_measure hIntW)).trans_eq (by
    rw [integral_add_measure hIntU hIntW, integral_finsetSum_measure hU, integral_finsetSum_measure hW])

private theorem finite_slab_energy_le {f : ℤ → ℝ} (hf₀ : ∀ i, 0 ≤ f i)
    (hf : Summable f) (N : ℕ) {j : ℕ → ℤ} (hj : Function.Injective j) :
    (∑ k ∈ Finset.range N, f (j k)) ≤ ∑' i, f i := by
  rw [← Finset.sum_image (fun k _ l _ heq => hj heq)]
  exact hf.sum_le_tsum _ fun i _ => hf₀ i

private theorem memLp_radiusSlab (hUp : ∀ z, h z ≤ (11 / 10 : ℝ))
    (u : TubeRep h hc hFinite) (c : ℝ) :
    MemLp u.velocity 2 (volume.restrict (radiusSlab h c)) := by
  obtain ⟨n, hn⟩ := radiusSlab_subset_centeredCut hUp c
  exact (u.memVelocity n).mono_measure (Measure.restrict_mono_set volume hn)

private theorem sq_distance_integrable_of_finite {T : Set Cartesian} (hT : volume T < ∞)
    {w : Cartesian → Cartesian} (hw : MemLp w 2 (volume.restrict T)) (a : Cartesian) :
    IntegrableOn (fun x => dist (w x) a ^ 2) T := by
  let : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.mpr hT.ne
  simpa only [IntegrableOn, dist_eq_norm, Pi.sub_apply] using integrable_sq_norm (hw.sub (memLp_const a))

/-- The same translation on a window of half-length `M` has a linear `L²` cost. -/
theorem exists_window_translation (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hK : SlabKornEstimates hc hFinite B) (u : TubeRep h hc hFinite) :
    let V := 32 * Real.pi / 3
    let C := 10 * (2 * B + 16 * V * ((96 / Real.pi) * B))
    ∃ m : ℝ, ∀ M ≥ 0,
      (∫ x in window h M, ‖u.velocity x - m • axialUnit‖ ^ 2) ≤
        C * (1 + M) ^ 2 * ‖strainCoordinates (graphTube h) u.gradient‖ ^ 2 := by
  dsimp only
  let V := 32 * Real.pi / 3
  let A := (96 / Real.pi) * B
  let E := ‖strainCoordinates (graphTube h) u.gradient‖ ^ 2
  let f (x : Cartesian) := strainDensity (u.gradient x)
  let S (j : ℤ) := radiusSlab h (0 + (j : ℝ) / 2)
  let e (j : ℤ) := ∫ x in S j, f x
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have he (i : ℤ) : 0 ≤ e i := integral_nonneg fun x => strainDensity_nonneg (u.gradient x)
  have hΩ : MeasurableSet (graphTube h) := (Prop01GraphChange.isOpen_graphTube hc).measurableSet
  let F := (graphTube h).indicator f
  have hF : Integrable F volume := (integrable_indicator_iff hΩ).2 (strain_energy_integrable u)
  have hF₀ (x : Cartesian) : 0 ≤ F x := by
    by_cases hx : x ∈ graphTube h
    · simpa only [F, indicator_of_mem hx] using strainDensity_nonneg (u.gradient x)
    · simp [F, indicator_of_notMem hx]
  have hEq (j : ℤ) : (∫ x in S j, F x) = e j :=
    setIntegral_congr_fun (measurableSet_rampSlab hc.measurable measurableSet_Ioo)
      (fun _ hx => indicator_of_mem (show _ ∈ graphTube h from hx.2) _)
  obtain ⟨hSummableF, hTotalF⟩ := sum_halfStep_slab_energy_le hc.measurable hUp 0 hF hF₀
  have hSummable : Summable e := (summable_congr hEq).1 hSummableF
  have hTotal : (∑' j, e j) ≤ 5 * E := by
    calc
      _ = ∑' j, ∫ x in S j, F x := tsum_congr fun j => (hEq j).symm
      _ ≤ 5 * ∫ x, F x := hTotalF
      _ = _ := by
        change 5 * (∫ x, (graphTube h).indicator f x) = 5 * E
        rw [integral_indicator hΩ]
        exact congrArg (fun x : ℝ => 5 * x) (strain_energy_eq_sq_norm u)
  choose m hInt hM using fun j : ℤ => hK.velocity u (0 + (j : ℝ) / 2)
  let a (j : ℤ) := m j • axialUnit
  have hSteps (j : ℤ) : dist (a j) (a (j + 1)) ^ 2 ≤ A * (e j + e (j + 1)) := by
    have hC : 0 + ((j + 1 : ℤ) : ℝ) / 2 = (0 + (j : ℝ) / 2) + 1 / 2 := by push_cast; ring
    have hL : IntegrableOn (fun x => dist (u.velocity x) (a j) ^ 2) (S j) := by
      simpa only [S, a, dist_eq_norm] using hInt j
    have hR : IntegrableOn (fun x => dist (u.velocity x) (a (j + 1)) ^ 2)
        (radiusSlab h ((0 + (j : ℝ) / 2) + 1 / 2)) := by
      rw [← hC]
      simpa only [a, dist_eq_norm] using hInt (j + 1)
    refine (adjacent_translation_sq_le hLo _ hL hR).trans ?_
    rw [← hC]
    simp only [dist_eq_norm]
    calc
      _ ≤ (96 / Real.pi) * (B * e j + B * e (j + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hM j) (hM (j + 1))) (by positivity)
      _ = _ := by dsimp only [A]; ring
  have hVolume (j : ℤ) : volume (S j) < ∞ ∧ (volume : Measure Cartesian).real (S j) ≤ V :=
    radiusSlab_volume_bound hUp _
  have hI0 (j : ℤ) : IntegrableOn (fun x => dist (u.velocity x) (a 0) ^ 2) (S j) :=
    sq_distance_integrable_of_finite (hVolume j).1 (memLp_radiusSlab hUp u _) (a 0)
  refine ⟨m 0, fun M hM₀ => ?_⟩
  obtain ⟨N, hN, hNUp⟩ := exists_window_slab_count hM₀
  let g (x : Cartesian) := dist (u.velocity x) (a 0) ^ 2
  let jPlus (k : ℕ) := (k : ℤ)
  let jMinus (k : ℕ) := -(k : ℤ)
  have hPlus : Function.Injective jPlus := fun _ _ heq => Int.ofNat.inj heq
  have hMinus : Function.Injective jMinus := fun _ _ heq => Int.ofNat.inj (neg_injective heq)
  have hNBound : (N : ℝ) ^ 2 ≤ 4 * (1 + M) ^ 2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ (N : ℝ)) (by positivity : 0 ≤ 2 * (1 + M))).2
      (show (N : ℝ) ≤ 2 * (1 + M) by linarith only [hNUp])
    nlinarith only [h]
  let K := 2 * B + 4 * V * A * (N : ℝ) ^ 2
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  have hChain (j : ℕ → ℤ) (hj : Function.Injective j) (hj₀ : j 0 = 0)
      (hStep : ∀ k, dist (a (j (k + 1))) (a (j k)) ^ 2 ≤ A * (e (j k) + e (j (k + 1)))) :
      (∑ k ∈ Finset.range N, ∫ x in S (j k), g x) ≤ K * (5 * E) := by
    have hBound := sum_slab_integrals_after_central_translation (S ∘ j) u.velocity (a ∘ j) N
      (fun k => he (j k)) hA hV hStep (fun k _ => (hVolume (j k)).1)
      (fun k _ => (hVolume (j k)).2)
      (fun k _ => by simpa only [Function.comp_apply, a, dist_eq_norm] using hInt (j k))
      (fun k _ => by simpa only [Function.comp_apply, hj₀] using hI0 (j k))
      (fun k _ => by simpa only [Function.comp_apply, a, dist_eq_norm] using hM (j k))
    simp only [Function.comp_apply, hj₀] at hBound
    exact hBound.trans (mul_le_mul_of_nonneg_left
      ((finite_slab_energy_le he hSummable N hj).trans hTotal) hK₀)
  have hForward := hChain jPlus hPlus rfl (fun k => by
    simpa only [jPlus, Nat.cast_add, Nat.cast_one, dist_comm (a ((k : ℤ) + 1)) (a (k : ℤ))]
      using hSteps (k : ℤ))
  have hBackward := hChain jMinus hMinus rfl (fun k => by
    have hOne : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; omega
    simpa only [jMinus, hOne, add_comm (e (-((k + 1 : ℕ) : ℤ))) (e (-(k : ℤ)))]
      using hSteps (-((k + 1 : ℕ) : ℤ)))
  have hCover : window h M ⊆
      (⋃ k ∈ Finset.range N, S (jPlus k)) ∪ ⋃ k ∈ Finset.range N, S (jMinus k) := by
    simpa only [window, S, jPlus, jMinus, Int.cast_neg, Int.cast_natCast, zero_add, neg_div,
      zero_sub, sub_neg_eq_add] using central_window_subset_slab_chains hLo 0 M N hN
  have hIntSum := integral_le_sum_of_cover volume (Finset.range N) hCover (fun x => sq_nonneg _)
    (fun k _ => hI0 (jPlus k)) (fun k _ => hI0 (jMinus k))
  have hKBound : K ≤ (2 * B + 16 * V * A) * (1 + M) ^ 2 := by
    have hOne : 1 ≤ (1 + M) ^ 2 := by nlinarith only [hM₀, sq_nonneg M]
    dsimp only [K]
    calc
      _ ≤ (2 * B) * (1 + M) ^ 2 + 4 * V * A * (4 * (1 + M) ^ 2) :=
        add_le_add (le_mul_of_one_le_right (by positivity) hOne)
          (mul_le_mul_of_nonneg_left hNBound (by positivity))
      _ = _ := by ring
  change (∫ x in window h M, g x) ≤ 10 * (2 * B + 16 * V * A) * (1 + M) ^ 2 * E
  calc
    _ ≤ K * (5 * E) + K * (5 * E) := hIntSum.trans (add_le_add hForward hBackward)
    _ = (10 * E) * K := by ring
    _ ≤ (10 * E) * ((2 * B + 16 * V * A) * (1 + M) ^ 2) :=
      mul_le_mul_of_nonneg_left hKBound (by dsimp only [E]; positivity)
    _ = _ := by ring

theorem window_volume_bound (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) {M : ℝ} (hM : 0 ≤ M) :
    volume (window h M) < ∞ ∧
      (volume : Measure Cartesian).real (window h M) ≤ 4 * (32 * Real.pi / 3) * (1 + M) := by
  obtain ⟨N, hN, hNUp⟩ := exists_window_slab_count hM
  let U (k : ℕ) := radiusSlab h (0 + (k : ℝ) / 2)
  let W (k : ℕ) := radiusSlab h (0 - (k : ℝ) / 2)
  let V := 32 * Real.pi / 3
  let s := Finset.range N
  have hCover : window h M ⊆ (⋃ j ∈ s, U j) ∪ ⋃ j ∈ s, W j := by
    simpa only [window, s, U, W, zero_sub, zero_add] using central_window_subset_slab_chains hLo 0 M N hN
  have hU (k : ℕ) := radiusSlab_volume_bound hUp (0 + (k : ℝ) / 2)
  have hW (k : ℕ) := radiusSlab_volume_bound hUp (0 - (k : ℝ) / 2)
  have hFinite : volume (window h M) < ∞ := (measure_mono hCover).trans_lt (measure_union_lt_top
    (measure_biUnion_lt_top (Finset.finite_toSet s) (fun k _ => (hU k).1))
    (measure_biUnion_lt_top (Finset.finite_toSet s) (fun k _ => (hW k).1)))
  have hInt {T : Set Cartesian} (hT : volume T < ∞) : IntegrableOn (fun _ => (1 : ℝ)) T := by
    let : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.mpr hT.ne
    exact integrable_const _
  have hb := integral_le_sum_of_cover volume s hCover (fun _ => zero_le_one)
    (fun k _ => hInt (hU k).1) (fun k _ => hInt (hW k).1)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hb
  refine ⟨hFinite, hb.trans ?_⟩
  calc
    _ ≤ (∑ _ ∈ s, V) + ∑ _ ∈ s, V := add_le_add
      (Finset.sum_le_sum fun k _ => (hU k).2) (Finset.sum_le_sum fun k _ => (hW k).2)
    _ = 2 * V * (N : ℝ) := by simp only [s, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 2 * V * (2 * (1 + M)) := mul_le_mul_of_nonneg_left (by linarith only [hNUp]) (by
      dsimp only [V]
      positivity)
    _ = _ := by dsimp only [V]; ring

private theorem quarterBall_subset_centralSlab (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) :
    Metric.ball (0 : Cartesian) (1 / 4) ⊆ unitSlab h 1 :=
  Metric.ball_subset_closedBall.trans (AppB.ScreenedPressureSlab.closedBall_subset_unitSlab
    (by norm_num) (fun z _ => hLo z))

private theorem centralSlab_volume_lower (hFinite : volume (unitSlab h 1) < ∞)
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) :
    Real.pi / 48 ≤ (volume : Measure Cartesian).real (unitSlab h 1) := by
  rw [← quarterBall_volume_real (0 : Cartesian)]
  exact measureReal_mono (quarterBall_subset_centralSlab hLo) hFinite.ne

private theorem norm_axialUnit : ‖axialUnit‖ = 1 := by
  change ‖(PiLp.single 2 2 (1 : ℝ) : Cartesian)‖ = _
  rw [PiLp.norm_single, norm_one]

private theorem central_axial_integral_zero (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z)
    (u : TubeRep h hc hFinite) :
    (∫ x in unitSlab h 1, u.velocity x 2) = 0 := by
  have hcut : centeredCut (graphTube h) 0 = unitSlab h 1 := by
    rw [centeredCut_graphTube, Nat.cast_zero, zero_add]
  let U := unitSlab h 1
  let hU : MeasurableSet U := (isOpen_unitSlab (fun _ _ => hc.continuousAt)).measurableSet
  let K := normalizedSlabVelocities hU hFinite
  have hExtract {T : Set Cartesian} (hTU : T = U) {w : Cartesian → Cartesian}
      (hw : MemLp w 2 (volume.restrict T))
      (hK : hw.toLp w ∈ (hTU.symm ▸ K : Submodule ℝ (VelocityLp T))) :
      (∫ x in U, w x 2) = 0 := by
    subst T
    have hMean : axialMeanCLM hFinite (hw.toLp w) = 0 := (Submodule.mem_inf.mp hK).2
    rw [axialMeanCLM_apply_of_ae_eq hFinite _ hw.coeFn_toLp, slabAxialMean] at hMean
    have hVol : 0 < (volume : Measure Cartesian).real U := (by positivity : 0 < Real.pi / 48).trans_le
      (centralSlab_volume_lower hFinite hLo)
    exact (div_eq_zero_iff.mp hMean).resolve_right hVol.ne'
  exact hExtract hcut (u.memVelocity 0) (u.constraint 0)

private theorem central_translation_sq_le (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z)
    (u : TubeRep h hc hFinite) (m : ℝ) :
    (Real.pi / 48) * m ^ 2 ≤ ∫ x in unitSlab h 1, ‖u.velocity x - m • axialUnit‖ ^ 2 := by
  let U := unitSlab h 1
  let μ : Measure Cartesian := volume.restrict U
  let w := u.velocity
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hFinite.ne
  have hCut : centeredCut (graphTube h) 0 = U := by rw [centeredCut_graphTube, Nat.cast_zero, zero_add]
  have hw := u.memVelocity 0
  rw [hCut] at hw
  have hAx : Integrable (fun x => w x 2) μ := by
    have hax₀ := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp_memLp' hw
    exact hax₀.integrable (by norm_num)
  have hAx0 : (∫ x, w x 2 ∂μ) = 0 := central_axial_integral_zero hLo u
  have hPoint (x : Cartesian) :
      ‖w x - m • axialUnit‖ ^ 2 = ‖w x‖ ^ 2 - 2 * m * w x 2 + m ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_axialUnit, mul_one, Real.norm_eq_abs, sq_abs]
    have hAxInner : ⟪w x, axialUnit⟫_ℝ = w x 2 := by simp [axialUnit, EuclideanSpace.inner_single_right]
    rw [hAxInner]
    ring
  let f (x : Cartesian) := ‖w x‖ ^ 2
  let g (x : Cartesian) := 2 * m * w x 2
  let c (_ : Cartesian) := m ^ 2
  have hW2 : Integrable f μ := integrable_sq_norm hw
  have hAx2 : Integrable g μ := hAx.const_mul (2 * m)
  have hC : Integrable c μ := integrable_const _
  calc
    _ ≤ (volume : Measure Cartesian).real U * m ^ 2 :=
      mul_le_mul_of_nonneg_right (centralSlab_volume_lower hFinite hLo) (sq_nonneg _)
    _ ≤ (∫ x, ‖w x‖ ^ 2 ∂μ) + (volume : Measure Cartesian).real U * m ^ 2 :=
      le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
    _ = _ := by
      change _ = ∫ x, ‖w x - m • axialUnit‖ ^ 2 ∂μ
      simp only [hPoint]
      change (∫ x, f x ∂μ) + (volume : Measure Cartesian).real U * m ^ 2 =
        ∫ x, (f - g) x + c x ∂μ
      have hI : (∫ x, (f - g) x + c x ∂μ) =
          (∫ x, f x ∂μ) - (∫ x, g x ∂μ) + ∫ x, c x ∂μ :=
        (integral_add (hW2.sub hAx2) hC).trans
          (congrArg (fun y : ℝ => y + ∫ x, c x ∂μ) (integral_sub hW2 hAx2))
      have hg : (∫ x, g x ∂μ) = 0 := by
        change (∫ x, (2 * m) * w x 2 ∂μ) = 0
        rw [integral_const_mul, hAx0, mul_zero]
      have hcMass : (∫ x, c x ∂μ) = (volume : Measure Cartesian).real U * m ^ 2 := by
        change (∫ _ : Cartesian, m ^ 2 ∂volume.restrict U) = _
        rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
      rw [hI, hg, sub_zero, hcMass]

/-- The window velocity bound depends only on the common squared slab Korn constant. -/
def windowVelocityConstant (B : ℝ) : ℝ :=
  let V := 32 * Real.pi / 3
  let K := 10 * (2 * B + 16 * V * ((96 / Real.pi) * B))
  let L := (4 * K) / (Real.pi / 48)
  Real.sqrt (2 * K + 8 * V * L)

theorem windowVelocityConstant_nonneg (B : ℝ) : 0 ≤ windowVelocityConstant B := Real.sqrt_nonneg _

/-- The fixed central axial mean controls the same velocity on each finite window. -/
theorem norm_window_velocity_le (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hK : SlabKornEstimates hc hFinite B) (u : TubeRep h hc hFinite) (M : ℝ) (hM : 0 ≤ M) :
    ‖(memLp_window u M).toLp u.velocity‖ ≤
      windowVelocityConstant B * (1 + M) * ‖strainCoordinates (graphTube h) u.gradient‖ := by
  let V := 32 * Real.pi / 3
  let K := 10 * (2 * B + 16 * V * ((96 / Real.pi) * B))
  let L := (4 * K) / (Real.pi / 48)
  have hK₀ : 0 ≤ K := by dsimp only [K, V]; positivity
  have hL₀ : 0 ≤ L := by dsimp only [L]; positivity
  have hV₀ : 0 ≤ V := by dsimp only [V]; positivity
  let D := 2 * K + 8 * V * L
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  change ‖(memLp_window u M).toLp u.velocity‖ ≤
    Real.sqrt D * (1 + M) * ‖strainCoordinates (graphTube h) u.gradient‖
  let E := ‖strainCoordinates (graphTube h) u.gradient‖ ^ 2
  obtain ⟨m, hm⟩ := exists_window_translation hLo hUp hB hK u
  let w := u.velocity
  let U := unitSlab h 1
  let T := window h M
  let v : Cartesian → Cartesian := fun x => w x - m • axialUnit
  have hSub : U ⊆ window h 1 := fun _ hx => ⟨⟨(abs_lt.mp hx.1).1.le, (abs_lt.mp hx.1).2.le⟩, hx.2⟩
  let : IsFiniteMeasure (volume.restrict (window h 1)) :=
    isFiniteMeasure_restrict.mpr (window_volume_bound hLo hUp (by norm_num)).1.ne
  have hVOne : MemLp v 2 (volume.restrict (window h 1)) :=
    (memLp_window u 1).sub (memLp_const (m • axialUnit))
  have hmCentral := (central_translation_sq_le hLo u m).trans
    (setIntegral_mono_set (integrable_sq_norm hVOne) (Eventually.of_forall fun _ => sq_nonneg _)
      (LE.le.eventuallyLE hSub))
  have hm₀ : m ^ 2 ≤ L * E := by
    have hMass : 0 < Real.pi / 48 := by positivity
    calc
      _ ≤ (4 * K * E) / (Real.pi / 48) := (le_div_iff₀ hMass).2 (by
        rw [mul_comm (m ^ 2)]
        exact (hmCentral.trans (hm 1 (by norm_num))).trans_eq (by ring))
      _ = _ := by dsimp only [L]; rw [div_mul_eq_mul_div]
  have hVolume := window_volume_bound hLo hUp hM
  let : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.mpr hVolume.1.ne
  have hv : MemLp v 2 (volume.restrict T) := (memLp_window u M).sub (memLp_const (m • axialUnit))
  have hx (x : Cartesian) : ‖w x‖ ^ 2 ≤ 2 * (‖v x‖ ^ 2 + m ^ 2) := by
    have hW : w x = v x + m • axialUnit := by simp [v]
    have hT := norm_add_le (v x) (m • axialUnit)
    rw [← hW, norm_smul, norm_axialUnit, mul_one, Real.norm_eq_abs] at hT
    have hS := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hT
    nlinarith only [hS, sq_abs m, sq_nonneg (‖v x‖ - |m|)]
  have hSquared : (∫ x in T, ‖w x‖ ^ 2) ≤ D * (1 + M) ^ 2 * E := by
    have hOne : 1 + M ≤ (1 + M) ^ 2 := by nlinarith only [hM, sq_nonneg M]
    have hComp := mul_le_mul hVolume.2 hm₀ (sq_nonneg _) (by positivity : 0 ≤ 4 * V * (1 + M))
    calc
      _ ≤ ∫ x in T, 2 * (‖v x‖ ^ 2 + m ^ 2) :=
        integral_mono (integrable_sq_norm (memLp_window u M))
          (((integrable_sq_norm hv).add (integrable_const _)).const_mul 2) hx
      _ = 2 * ((∫ x in T, ‖v x‖ ^ 2) + (volume : Measure Cartesian).real T * m ^ 2) := by
        rw [integral_const_mul, integral_add (integrable_sq_norm hv) (integrable_const _),
          setIntegral_const, smul_eq_mul]
      _ ≤ 2 * (K * (1 + M) ^ 2 * E + 4 * V * (1 + M) * (L * E)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hm M hM) hComp) (by norm_num)
      _ ≤ 2 * (K * (1 + M) ^ 2 * E + 4 * V * (1 + M) ^ 2 * (L * E)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOne (by positivity))
            (by dsimp only [E]; positivity))) (by norm_num)
      _ = _ := by dsimp only [D]; ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [sq_norm_toLp_eq_integral, mul_pow, mul_pow, Real.sq_sqrt hD]
  exact hSquared

private theorem norm_gradient_le_frobenius (u : TubeRep h hc hFinite) :
    ‖u.gradient‖ ≤ ‖columns.compLpL 2 (volume.restrict (graphTube h)) u.gradient‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have hSq : ‖u.gradient‖ ^ 2 = ∫ x in graphTube h, ‖u.gradient x‖ ^ 2 := by
    exact ((congrArg (fun A : GradientLp (graphTube h) => ‖A‖ ^ 2)
      (Lp.toLp_coeFn u.gradient (Lp.memLp u.gradient))).symm).trans (sq_norm_toLp_eq_integral _)
  rw [hSq, ← gradient_energy_eq_sq_norm]
  exact (integral_cartesianFrobenius_sq_bounds (Lp.memLp u.gradient)).1.trans_eq
    (integral_congr_ae (Eventually.of_forall fun x => norm_columns_sq (u.gradient x)))

private theorem localVelocity_norm_le_window (u : TubeRep h hc hFinite) (n : ℕ) :
    ‖u.localVelocity n‖ ≤ ‖(memLp_window u ((n : ℝ) + 1)).toLp u.velocity‖ := by
  have hSub : centeredCut (graphTube h) n ⊆ window h ((n : ℝ) + 1) := by
    intro x hx
    exact ⟨⟨(abs_lt.mp hx.2).1.le, (abs_lt.mp hx.2).2.le⟩, hx.1⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [EnergyRep.localVelocity, sq_norm_toLp_eq_integral, sq_norm_toLp_eq_integral]
  exact setIntegral_mono_set (integrable_sq_norm (memLp_window u ((n : ℝ) + 1)))
    (Eventually.of_forall fun _ => sq_nonneg _) (LE.le.eventuallyLE hSub)

/-- The physical strain range is closed under the local slab Korn estimates. -/
theorem isClosed_physical_strainSubmodule (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hK : SlabKornEstimates hc hFinite B) :
    IsClosed (strainSubmodule (graphTube h) (tubeConstraints h hc hFinite) : Set (StrainLp (graphTube h))) := by
  have hΩ := (Prop01GraphChange.isOpen_graphTube hc).measurableSet
  refine isClosed_strainSubmodule hΩ (tubeConstraints h hc hFinite) (isClosed_tubeConstraints hc hFinite)
    (C := Real.sqrt (5 * B)) (Ccut := fun n => windowVelocityConstant B * (1 + ((n : ℝ) + 1)))
    (Real.sqrt_nonneg _) (fun _ => mul_nonneg (windowVelocityConstant_nonneg B) (by positivity)) ?_ ?_
  · intro u
    exact (norm_gradient_le_frobenius u).trans (norm_global_gradient_le hLo hUp hB hK u)
  · intro n u
    exact (localVelocity_norm_le_window u n).trans
      (norm_window_velocity_le hLo hUp hB hK u ((n : ℝ) + 1) (by positivity))

abbrev TubeStrain (h : ℝ → ℝ) (hc : Continuous h) (hFinite : volume (unitSlab h 1) < ∞) :=
  strainSubmodule (graphTube h) (tubeConstraints h hc hFinite)

private theorem exists_bounded_map_of_representatives {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (F : TubeRep h hc hFinite → Y)
    (hFAdd : ∀ u v, F (u.add v) = F u + F v) (hFSmul : ∀ a u, F (u.smul a) = a • F u)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ u, ‖F u‖ ≤ C * ‖strainCoordinates (graphTube h) u.gradient‖) :
    ∃ A : TubeStrain h hc hFinite →L[ℝ] Y, ‖A‖ ≤ C ∧
      ∀ u (s : TubeStrain h hc hFinite),
        strainCoordinates (graphTube h) u.gradient = s.1 → A s = F u := by
  let strainOf (u : TubeRep h hc hFinite) := strainCoordinates (graphTube h) u.gradient
  have hAdd (u v : TubeRep h hc hFinite) : strainOf (u.add v) = strainOf u + strainOf v :=
    map_add (strainCoordinates (graphTube h)) _ _
  have hSmul (a : ℝ) (u : TubeRep h hc hFinite) : strainOf (u.smul a) = a • strainOf u :=
    map_smul (strainCoordinates (graphTube h)) _ _
  have hSame {u v : TubeRep h hc hFinite} (huv : strainOf u = strainOf v) : F u = F v := by
    have hd : strainOf (u.add (v.smul (-1))) = 0 := by
      rw [hAdd, hSmul, neg_one_smul, huv, add_neg_cancel]
    have h := hF (u.add (v.smul (-1)))
    change ‖F (u.add (v.smul (-1)))‖ ≤ C * ‖strainOf (u.add (v.smul (-1)))‖ at h
    rw [hFAdd, hFSmul, neg_one_smul, ← sub_eq_add_neg, hd, norm_zero, mul_zero] at h
    exact eq_of_norm_sub_le_zero h
  have hex (s : TubeStrain h hc hFinite) : ∃ u, strainOf u = s.1 := s.2
  let rep (s : TubeStrain h hc hFinite) := Classical.choose (hex s)
  have hr (s : TubeStrain h hc hFinite) : strainOf (rep s) = s.1 := Classical.choose_spec (hex s)
  let L : TubeStrain h hc hFinite →ₗ[ℝ] Y := {
    toFun := fun s => F (rep s)
    map_add' := fun s t => by
      change F (rep (s + t)) = F (rep s) + F (rep t)
      rw [← hFAdd]
      apply hSame
      simp only [hr, hAdd, Submodule.coe_add]
    map_smul' := fun a s => by
      change F (rep (a • s)) = a • F (rep s)
      rw [← hFSmul]
      apply hSame
      simp only [hr, hSmul, Submodule.coe_smul] }
  have hNorm (s : TubeStrain h hc hFinite) : ‖L s‖ ≤ C * ‖s‖ := by
    change ‖F (rep s)‖ ≤ C * ‖s.1‖
    have h := hF (rep s)
    change ‖F (rep s)‖ ≤ C * ‖strainOf (rep s)‖ at h
    rwa [hr] at h
  exact ⟨L.mkContinuous C hNorm, LinearMap.mkContinuous_norm_le _ hC hNorm,
    fun u s hu => hSame ((hr s).trans hu.symm)⟩

/-- The physical gradient and the compact body observation are strain-space operators. -/
theorem exists_gradient_and_body_maps (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hK : SlabKornEstimates hc hFinite B) :
    ∃ G : TubeStrain h hc hFinite →L[ℝ] Lp Columns 2 (volume.restrict (graphTube h)),
      ‖G‖ ≤ Real.sqrt (5 * B) ∧
      (∀ (u : TubeRep h hc hFinite) (s : TubeStrain h hc hFinite),
        strainCoordinates (graphTube h) u.gradient = s.1 →
          G s = columns.compLpL 2 (volume.restrict (graphTube h)) u.gradient) ∧
      ∀ M ≥ 0,
        ∃ P : TubeStrain h hc hFinite →L[ℝ] VelocityLp (window h M),
          ‖P‖ ≤ windowVelocityConstant B * (1 + M) ∧
          ∀ (u : TubeRep h hc hFinite) (s : TubeStrain h hc hFinite),
          strainCoordinates (graphTube h) u.gradient = s.1 → P s = (memLp_window u M).toLp u.velocity := by
  let grad := columns.compLpL 2 (volume.restrict (graphTube h))
  obtain ⟨G, hG, hGRep⟩ := exists_bounded_map_of_representatives
    (fun u : TubeRep h hc hFinite => grad u.gradient)
    (fun _ _ => map_add grad _ _) (fun _ _ => map_smul grad _ _)
    (Real.sqrt_nonneg _) (norm_global_gradient_le hLo hUp hB hK)
  refine ⟨G, hG, hGRep, fun M hM => ?_⟩
  let F (u : TubeRep h hc hFinite) := (memLp_window u M).toLp u.velocity
  have hAdd (u v : TubeRep h hc hFinite) : F (u.add v) = F u + F v :=
    MemLp.toLp_add (memLp_window u M) (memLp_window v M)
  have hSmul (a : ℝ) (u : TubeRep h hc hFinite) : F (u.smul a) = a • F u :=
    MemLp.toLp_const_smul a (memLp_window u M)
  have hNorm : 0 ≤ windowVelocityConstant B * (1 + M) :=
    mul_nonneg (windowVelocityConstant_nonneg B) (by positivity)
  exact exists_bounded_map_of_representatives F hAdd hSmul hNorm
    (fun u => norm_window_velocity_le hLo hUp hB hK u M hM)

end

end DropFormation.Manuscript.AppC.Lemma03GlobalKorn
