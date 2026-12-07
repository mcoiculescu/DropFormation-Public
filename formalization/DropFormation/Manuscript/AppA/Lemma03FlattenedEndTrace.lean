import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppA.Lemma03EndReflection
import DropFormation.Manuscript.AppA.Lemma03WeakGraphTrace

/-!
Trace at an axial end after flattening the lateral wall in Lemma A.3. The
coordinates are `((y, z), s)`, where `z` is axial and `s` is inward from the
flattened wall. Reflection in `z` preserves the condition `0 < s`. A
permutation of the last two real coordinates puts the axial variable last for
the weak reflection theorem.
-/

open Function MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03FlattenedEndTrace

open Lemma03AffineTransport Lemma03EndReflection Lemma03GraphChart Lemma03GraphTransport
open Lemma03LocalMollify Lemma03SurfaceTrace Lemma03TraceCompletion Lemma03WeakCutoff
open Lemma03WeakExtension Lemma03WeakGraphTrace

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Exchange the axial and inward coordinates. -/
noncomputable def swapEndCoordinates : ((X × ℝ) × ℝ) ≃L[ℝ] ((X × ℝ) × ℝ) :=
  (show ((X × ℝ) × ℝ) ≃ₗ[ℝ] ((X × ℝ) × ℝ) from
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

@[simp] theorem swapEndCoordinates_apply (p : (X × ℝ) × ℝ) :
    swapEndCoordinates p = ((p.1.1, p.2), p.1.2) := rfl

@[simp] theorem swapEndCoordinates_involutive (p : (X × ℝ) × ℝ) :
    swapEndCoordinates (swapEndCoordinates p) = p := rfl

private theorem norm_swapEndCoordinates_le :
    ‖(swapEndCoordinates (X := X)).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  simp only [ContinuousLinearEquiv.coe_coe, swapEndCoordinates_apply, one_mul, Prod.norm_def]
  exact le_of_eq (by ac_rfl)

/-- Axial reflection in wall coordinates leaves the inward coordinate fixed. -/
def axialReflection (p : (X × ℝ) × ℝ) : (X × ℝ) × ℝ := ((p.1.1, -p.1.2), p.2)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- A bounded open patch around an axial end point contains a bounded open
symmetric patch around the same point. -/
theorem exists_symmetric_end_patch {p : (X × ℝ) × ℝ} (hpz : p.1.2 = 0)
    {P : Set ((X × ℝ) × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P) (hp : p ∈ P) :
    ∃ Q : Set ((X × ℝ) × ℝ), IsOpen Q ∧ Bornology.IsBounded Q ∧ p ∈ Q ∧ Q ⊆ P ∧
      ∀ x, axialReflection x ∈ Q ↔ x ∈ Q := by
  have hc : Continuous (axialReflection (X := X)) :=
    (continuous_fst.fst.prodMk continuous_fst.snd.neg).prodMk continuous_snd
  have hfix : axialReflection p = p := Prod.ext (Prod.ext rfl (by simp [axialReflection, hpz])) rfl
  refine ⟨P ∩ axialReflection ⁻¹' P, hP.inter (hP.preimage hc), hPb.subset inter_subset_left,
    ⟨hp, ?_⟩, inter_subset_left, fun x => ?_⟩
  · change axialReflection p ∈ P
    rwa [hfix]
  · change (axialReflection x ∈ P ∧ axialReflection (axialReflection x) ∈ P) ↔
      (x ∈ P ∧ axialReflection x ∈ P)
    have hxx : axialReflection (axialReflection x) = x := by
      change ((x.1.1, - -x.1.2), x.2) = x
      rw [neg_neg]
    rw [hxx, and_comm]

/-- The liquid half of a flattened wall patch on the positive axial side. -/
def positiveAxialPatch (P : Set ((X × ℝ) × ℝ)) : Set ((X × ℝ) × ℝ) :=
  graphPatch (fun _ => 0) P ∩ {p | 0 < p.1.2}

variable [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [BorelSpace X] in
private theorem measurePreserving_swapEndCoordinates (μ : Measure X) [SFinite μ] :
    MeasurePreserving (swapEndCoordinates (X := X)) ((μ.prod volume).prod volume)
      ((μ.prod volume).prod volume) := by
  let m : Measure ℝ := volume
  have hA := measurePreserving_prodAssoc μ m m
  have hSwap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (m.prod m) (m.prod m) :=
    Measure.measurePreserving_swap
  have hMid := (MeasurePreserving.id μ).prod hSwap
  exact (hA.symm MeasurableEquiv.prodAssoc).comp (hMid.comp hA)

omit [BorelSpace X] in
private theorem measurePreserving_swapChart (μ : Measure X) [μ.IsAddHaarMeasure] :
    MeasurePreserving (affineChart (swapEndCoordinates (X := X)) 0)
      ((μ.prod volume).prod volume) ((μ.prod volume).prod volume) := by
  have h := measurePreserving_swapEndCoordinates μ
  have heq : (affineChart (swapEndCoordinates (X := X)) 0 : ((X × ℝ) × ℝ) → _) =
      ⇑(swapEndCoordinates (X := X)) := funext fun p => by simp
  rw [heq]
  exact h

private theorem reflected_toReal_le {a b : ℝ≥0∞} (h : a ^ (2 : ℝ) ≤ 2 * b ^ (2 : ℝ))
    (hb : b ≠ ∞) : a.toReal ≤ Real.sqrt 2 * b.toReal := by
  have hTop : 2 * b ^ (2 : ℝ) ≠ ∞ :=
    (ENNReal.mul_lt_top (by simp) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hb)).ne
  have hs := ENNReal.toReal_mono hTop h
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hs
  apply (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).1
  simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hs

set_option maxHeartbeats 1600000 in
/-- A weak pair on the positive axial part of a bounded flat wall chart
extends to its symmetric axial neighborhood. The extension retains the
pair on its original side and costs at most a factor of two in squared
volume norms. -/
theorem reflect_flattenedEnd (μ : Measure X) [μ.IsAddHaarMeasure]
    {P : Set ((X × ℝ) × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hSym : ∀ p, axialReflection p ∈ P ↔ p ∈ P)
    {u : ((X × ℝ) × ℝ) → F} {D : ((X × ℝ) × ℝ) → ((X × ℝ) × ℝ) →L[ℝ] F}
    (hWeak : WeakDerivative ((μ.prod volume).prod volume) (positiveAxialPatch P) u D)
    (hu : MemLp u 2 (((μ.prod volume).prod volume).restrict (positiveAxialPatch P)))
    (hD : MemLp D 2 (((μ.prod volume).prod volume).restrict (positiveAxialPatch P))) :
    let Ω := graphPatch (fun _ => 0) P
    let ν := (μ.prod volume).prod volume
    ∃ v : ((X × ℝ) × ℝ) → F, ∃ E : ((X × ℝ) × ℝ) → ((X × ℝ) × ℝ) →L[ℝ] F,
      WeakDerivative ν Ω v E ∧ MemLp v 2 (ν.restrict Ω) ∧ MemLp E 2 (ν.restrict Ω) ∧
      EqOn v u (positiveAxialPatch P) ∧ EqOn E D (positiveAxialPatch P) ∧
      eLpNorm v 2 (ν.restrict Ω) ^ (2 : ℝ) =
        2 * eLpNorm u 2 (ν.restrict (positiveAxialPatch P)) ^ (2 : ℝ) ∧
      eLpNorm E 2 (ν.restrict Ω) ^ (2 : ℝ) ≤
        2 * eLpNorm D 2 (ν.restrict (positiveAxialPatch P)) ^ (2 : ℝ) := by
  let B := swapEndCoordinates (X := X)
  let A := affineChart B 0
  let Ω := graphPatch (fun _ => 0) P
  let Ωp := positiveAxialPatch P
  let ν : Measure ((X × ℝ) × ℝ) := (μ.prod volume).prod volume
  let Ωr := A ⁻¹' Ω
  have hν : MeasurePreserving A ν ν := measurePreserving_swapChart μ
  have hApply (p : (X × ℝ) × ℝ) : A p = ((p.1.1, p.2), p.1.2) := by
    simp [A, B]
  have hInvol (p : (X × ℝ) × ℝ) : A (A p) = p := by rw [hApply, hApply]
  have hSwapNorm : ‖B.toContinuousLinearMap‖ ≤ 1 := norm_swapEndCoordinates_le
  have hΩ : MeasurableSet Ω :=
    (isOpen_lt continuous_const continuous_snd).measurableSet.inter hP.measurableSet
  have hΩp : MeasurableSet Ωp := hΩ.inter (measurableSet_lt measurable_const measurable_fst.snd)
  have hΩr : MeasurableSet Ωr := hν.measurable hΩ
  have hpos : A ⁻¹' Ωp = positiveHalf Ωr := by
    ext p
    change (A p ∈ Ω ∧ 0 < (A p).1.2) ↔ (A p ∈ Ω ∧ 0 < p.2)
    rw [hApply]
  have hpre : A ⁻¹' Ωr = Ω := by
    ext p
    change A (A p) ∈ Ω ↔ p ∈ Ω
    rw [hInvol]
  have hΩrSym (p : (X × ℝ) × ℝ) : endReflection p ∈ Ωr ↔ p ∈ Ωr := by
    change A (endReflection p) ∈ Ω ↔ A p ∈ Ω
    have he : A (endReflection p) = axialReflection (A p) := by
      rw [hApply, hApply, endReflection_apply]
      rfl
    rw [he]
    change (0 < (A p).2 ∧ axialReflection (A p) ∈ P) ↔ (0 < (A p).2 ∧ A p ∈ P)
    rw [hSym]
  have hΩfinite : ν Ω < ∞ :=
    (measure_mono (show Ω ⊆ closure P from inter_subset_right.trans subset_closure)).trans_lt
      hPb.isCompact_closure.measure_lt_top
  have hΩrfinite : ν Ωr < ∞ := by
    rw [show ν Ωr = ν Ω from hν.measure_preimage hΩ.nullMeasurableSet]
    exact hΩfinite
  let : IsFiniteMeasure (ν.restrict Ωr) := ⟨by simpa using hΩrfinite⟩
  let v₀ := u ∘ A
  let E₀ := affinePullbackDerivative B 0 D
  have hu₀ : MemLp v₀ 2 (ν.restrict (positiveHalf Ωr)) := by
    rw [← hpos]
    exact memLp_affinePullback B 0 hν hΩp hu
  have hD₀ : MemLp E₀ 2 (ν.restrict (positiveHalf Ωr)) := by
    rw [← hpos]
    exact memLp_affinePullbackDerivative B 0 hν hΩp hD
  have hW₀ : WeakDerivative ν (positiveHalf Ωr) v₀ E₀ := by
    rw [← hpos]
    exact weakDerivative_affinePullback B 0 hν hΩp hWeak
  obtain ⟨hu₁, hD₁⟩ := memLp_evenEndPair (μ.prod volume) hΩr hΩrSym hu₀ hD₀
  have hW₁ := weakDerivative_evenEndPair (μ.prod volume) hΩr hΩrSym hu₀ hD₀ hW₀
  let v := evenEndValue v₀ ∘ A
  let E := affinePullbackDerivative B 0 (evenEndDerivative E₀)
  have hv : MemLp v 2 (ν.restrict Ω) := by
    rw [← hpre]
    exact memLp_affinePullback B 0 hν hΩr hu₁
  have hE : MemLp E 2 (ν.restrict Ω) := by
    rw [← hpre]
    exact memLp_affinePullbackDerivative B 0 hν hΩr hD₁
  have hW : WeakDerivative ν Ω v E := by
    rw [← hpre]
    exact weakDerivative_affinePullback B 0 hν hΩr hW₁
  have hvEq : EqOn v u Ωp := by
    intro p hp
    have hz : 0 < p.1.2 := hp.2
    have hAz : 0 ≤ (A p).2 := by rw [hApply]; exact hz.le
    change evenEndValue v₀ (A p) = u p
    simp only [evenEndValue, hAz, ite_true, v₀, comp_apply, hInvol]
  have hEEq : EqOn E D Ωp := by
    intro p hp
    have hz : 0 < p.1.2 := hp.2
    have hAz : 0 ≤ (A p).2 := by rw [hApply]; exact hz.le
    apply ContinuousLinearMap.ext
    intro e
    change evenEndDerivative E₀ (A p) (B e) = D p e
    simp only [evenEndDerivative, hAz, ite_true, E₀, affinePullbackDerivative,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change D (A (A p)) (B (B e)) = D p e
    rw [hInvol, show B (B e) = e from swapEndCoordinates_involutive e]
  have hBofReal : ENNReal.ofReal ‖B.toContinuousLinearMap‖ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hSwapNorm
  have huNorm₀ : eLpNorm v₀ 2 (ν.restrict (positiveHalf Ωr)) = eLpNorm u 2 (ν.restrict Ωp) := by
    rw [← hpos]
    exact eLpNorm_affinePullback B 0 hν hΩp hu.1
  have hDNorm₀ : eLpNorm E₀ 2 (ν.restrict (positiveHalf Ωr)) ≤ eLpNorm D 2 (ν.restrict Ωp) := by
    rw [← hpos]
    exact (eLpNorm_affinePullbackDerivative_le B 0 hν hΩp hD.1).trans
      (mul_le_of_le_one_left' hBofReal)
  have huNorm₁ : eLpNorm v 2 (ν.restrict Ω) = eLpNorm (evenEndValue v₀) 2 (ν.restrict Ωr) := by
    rw [← hpre]
    exact eLpNorm_affinePullback B 0 hν hΩr hu₁.1
  have hDNorm₁ : eLpNorm E 2 (ν.restrict Ω) ≤ eLpNorm (evenEndDerivative E₀) 2 (ν.restrict Ωr) := by
    rw [← hpre]
    exact (eLpNorm_affinePullbackDerivative_le B 0 hν hΩr hD₁.1).trans
      (mul_le_of_le_one_left' hBofReal)
  obtain ⟨huSq, hDSq⟩ := sq_eLpNorm_evenEndPair (μ.prod volume) hΩr hΩrSym hu₀ hD₀
  refine ⟨v, E, hW, hv, hE, hvEq, hEEq, ?_, ?_⟩
  · rw [huNorm₁, huSq, huNorm₀]
  · calc
      eLpNorm E 2 (ν.restrict Ω) ^ (2 : ℝ) ≤
          eLpNorm (evenEndDerivative E₀) 2 (ν.restrict Ωr) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hDNorm₁ (by norm_num)
      _ = 2 * eLpNorm E₀ 2 (ν.restrict (positiveHalf Ωr)) ^ (2 : ℝ) := hDSq
      _ ≤ 2 * eLpNorm D 2 (ν.restrict Ωp) ^ (2 : ℝ) := by gcongr

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem contDiff_flatWall : ContDiff ℝ 1 (fun _ : X × ℝ => (0 : ℝ)) := contDiff_const

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem flatWall_slope (x : X × ℝ) : ‖fderiv ℝ (fun _ : X × ℝ => (0 : ℝ)) x‖ ≤ 0 := by
  simp

set_option maxHeartbeats 1600000 in
/-- A fixed compact wall patch can meet the flat axial end. After tangential
reflection its surface trace is bounded by the original, unreflected weak
pair norms, with the cutoff independent of the pair. -/
theorem flattenedEnd_trace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (μ : Measure X) [μ.IsAddHaarMeasure] {L : ℝ} (hL : 0 ≤ L)
    {P S : Set ((X × ℝ) × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hSym : ∀ p, axialReflection p ∈ P ↔ p ∈ P) (hInner : ∀ p ∈ P, p.2 < L)
    (hS : IsCompact S) (hSP : S ⊆ P) :
    let g := fun _ : X × ℝ => (0 : ℝ)
    let Ω := graphPatch g P
    let Ωp := positiveAxialPatch P
    let ν := (μ.prod volume).prod volume
    let σ := ν.restrict (graphCollar g L)
    ∃ χ : ((X × ℝ) × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ P ∧
      (∀ p ∈ S, χ =ᶠ[𝓝 p] fun _ => 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (u : ((X × ℝ) × ℝ) → V) (D : ((X × ℝ) × ℝ) → ((X × ℝ) × ℝ) →L[ℝ] V),
          WeakDerivative ν Ωp u D → MemLp u 2 (ν.restrict Ωp) → MemLp D 2 (ν.restrict Ωp) →
          ∃ v : ((X × ℝ) × ℝ) → V, ∃ E : ((X × ℝ) × ℝ) → ((X × ℝ) × ℝ) →L[ℝ] V,
            EqOn v u Ωp ∧ EqOn E D Ωp ∧
            let U := Ω.indicator (fun x => χ x • v x)
            let J := Ω.indicator (cutoffDerivative χ v E)
            ∃ hU : MemLp U 2 σ, ∃ hJ : MemLp J 2 σ,
              ∃ hj : graphPullbackJet (contDiff_flatWall (X := X)).continuous.measurable
                  (μ.prod volume) L ((contDiff_flatWall (X := X)).continuous_fderiv (by simp))
                  flatWall_slope hU hJ ∈ collarCompletion (F := V) (μ.prod volume) L,
                ‖surfaceTrace (μ.prod volume) (fderiv ℝ g) le_rfl flatWall_slope hL ⟨_, hj⟩‖ ≤
                  C * ((eLpNorm u 2 (ν.restrict Ωp)).toReal + (eLpNorm D 2 (ν.restrict Ωp)).toReal) := by
  obtain ⟨χ, hχ, hχc, hχP, hχS⟩ := exists_cutoff hS hP hSP
  let g := fun _ : X × ℝ => (0 : ℝ)
  let Ω := graphPatch g P
  let Ωp := positiveAxialPatch P
  let ν : Measure ((X × ℝ) × ℝ) := (μ.prod volume).prod volume
  let σ := ν.restrict (graphCollar g L)
  let a := (eLpNorm χ ∞ (ν.restrict Ω)).toReal
  let b := (eLpNorm (fderiv ℝ χ) ∞ (ν.restrict Ω)).toReal
  let R := 4 * a * (a + b)
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hR0 : 0 ≤ R := by unfold R; positivity
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have ha := (hχ.continuous.memLp_top_of_hasCompactSupport hχc (ν.restrict Ω)).eLpNorm_ne_top
  have hb := ((hχ1.continuous_fderiv (by simp)).memLp_top_of_hasCompactSupport
    (hχc.fderiv ℝ) (ν.restrict Ω)).eLpNorm_ne_top
  have hΩ : MeasurableSet Ω :=
    (isOpen_lt continuous_const continuous_snd).measurableSet.inter hP.measurableSet
  have hΩσ : Ω ⊆ graphCollar g L := by
    intro p hp
    exact ⟨by simpa [g] using hp.1, by simpa [g] using (hInner p hp.2).le⟩
  have hσΩ : σ.restrict Ω = ν.restrict Ω := Measure.restrict_restrict_of_subset hΩσ
  refine ⟨χ, hχ, hχc, hχP, hχS, Real.sqrt R, Real.sqrt_nonneg _, ?_⟩
  intro u D hW hu hD
  obtain ⟨v, E, hW', hv, hE, hvEq, hEEq, hvSq, hESq⟩ := reflect_flattenedEnd μ hP hPb hSym hW hu hD
  obtain ⟨hU, hJ, hj, htrace⟩ := cutoff_trace_sq_le (μ.prod volume) (contDiff_flatWall (X := X))
    hL le_rfl flatWall_slope hP hPb (fun p hp => by simpa using hInner p hp) hχ hχc hχP hW' hv hE
  let U := Ω.indicator (fun x => χ x • v x)
  let J := Ω.indicator (cutoffDerivative χ v E)
  let x := (eLpNorm u 2 (ν.restrict Ωp)).toReal
  let y := (eLpNorm D 2 (ν.restrict Ωp)).toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hy : 0 ≤ y := ENNReal.toReal_nonneg
  have hvB := reflected_toReal_le hvSq.le hu.eLpNorm_ne_top
  have hEB := reflected_toReal_le hESq hD.eLpNorm_ne_top
  have hUb : ‖hU.toLp U‖ ≤ a * (Real.sqrt 2 * x) := by
    have h := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hv.aestronglyMeasurable χ
    have h' : eLpNorm U 2 σ ≤ eLpNorm χ ∞ (ν.restrict Ω) * eLpNorm v 2 (ν.restrict Ω) := by
      unfold U
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ, hσΩ]
      exact h
    have h'' := ENNReal.toReal_mono (ENNReal.mul_ne_top ha hv.eLpNorm_ne_top) h'
    rw [ENNReal.toReal_mul] at h''
    exact (by simpa only [Lp.norm_toLp, a] using h'' : ‖hU.toLp U‖ ≤ a * _).trans
      (mul_le_mul_of_nonneg_left hvB ha0)
  have hJb : ‖hJ.toLp J‖ ≤ a * (Real.sqrt 2 * y) + b * (Real.sqrt 2 * x) := by
    have h : eLpNorm J 2 σ ≤ eLpNorm χ ∞ (ν.restrict Ω) * eLpNorm E 2 (ν.restrict Ω) +
        eLpNorm (fderiv ℝ χ) ∞ (ν.restrict Ω) * eLpNorm v 2 (ν.restrict Ω) := by
      unfold J
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (μ := σ) (p := 2)
        (f := cutoffDerivative χ v E) hΩ, hσΩ]
      exact eLpNorm_cutoffDerivative_le hχ1 hv.aestronglyMeasurable hE.aestronglyMeasurable
    have h₁ := ENNReal.mul_ne_top ha hE.eLpNorm_ne_top
    have h₂ := ENNReal.mul_ne_top hb hv.eLpNorm_ne_top
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) h
    rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul] at h'
    exact (by simpa only [Lp.norm_toLp, a, b] using h' : ‖hJ.toLp J‖ ≤ a * _ + b * _).trans
      (add_le_add (mul_le_mul_of_nonneg_left hEB ha0) (mul_le_mul_of_nonneg_left hvB hb0))
  have hTotalU : ‖hU.toLp U‖ ≤ a * (Real.sqrt 2 * (x + y)) :=
    hUb.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) (by positivity)) ha0)
  have hTotalJ : ‖hJ.toLp J‖ ≤ (a + b) * (Real.sqrt 2 * (x + y)) := by
    refine hJb.trans ?_
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) (by positivity)) ha0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) (by positivity)) hb0)
  let t := surfaceTrace (μ.prod volume) (fderiv ℝ g) le_rfl flatWall_slope hL ⟨_, hj⟩
  have ht : ‖t‖ ^ 2 ≤ (Real.sqrt R * (x + y)) ^ 2 := by
    calc
      _ ≤ 2 * ‖hU.toLp U‖ * ‖hJ.toLp J‖ := by simpa [t] using htrace
      _ ≤ 2 * (a * (Real.sqrt 2 * (x + y))) * ((a + b) * (Real.sqrt 2 * (x + y))) := by gcongr
      _ = 2 * a * (a + b) * (Real.sqrt 2) ^ 2 * (x + y) ^ 2 := by ring
      _ = R * (x + y) ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; unfold R; ring
      _ = (Real.sqrt R * (x + y)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hR0]
  exact ⟨v, E, hvEq, hEEq, hU, hJ, hj, (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ht⟩

end DropFormation.Manuscript.AppA.Lemma03FlattenedEndTrace
