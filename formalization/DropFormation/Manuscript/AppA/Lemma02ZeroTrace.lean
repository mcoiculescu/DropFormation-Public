import DropFormation.Manuscript.AppA.Lemma02KornNorm
import DropFormation.Manuscript.AppA.Lemma02WeakIdentity

/-!
# The zero-trace test in Lemma A.2

On the cut domain the gradient of an `H¹₀` divergence lift is a strong
`L²` limit of gradients of smooth compactly supported vector tests. The
distributional strain identity passes to those limits by continuity of the
`L²` pairings.
-/

open ContinuousLinearMap Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma02ZeroTrace

open Lemma02KornNorm Lemma02WeakIdentity Lemma03LocalMollify

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

abbrev ScalarLp (Ω : Set Cartesian) := Lp ℝ 2 (volume.restrict Ω)
abbrev GradientLp (Ω : Set Cartesian) :=
  Lp (Cartesian →L[ℝ] Cartesian) 2 (volume.restrict Ω)

/-- The `ij` entry of an `L²` derivative field. -/
def entryLp (Ω : Set Cartesian) (i j : Fin 3) : GradientLp Ω →L[ℝ] ScalarLp Ω :=
  (gradientEntry i j).compLpL 2 (volume.restrict Ω)

theorem norm_entryLp_le (Ω : Set Cartesian) (i j : Fin 3) (G : GradientLp Ω) :
    ‖entryLp Ω i j G‖ ≤ ‖G‖ := by
  change ‖(gradientEntry i j).compLp G‖ ≤ ‖G‖
  refine ((gradientEntry i j).norm_compLp_le G).trans ?_
  simpa only [one_mul] using (mul_le_mul_of_nonneg_right (norm_gradientEntry_le_one i j) (norm_nonneg G))

theorem entryLp_ae (Ω : Set Cartesian) (i j : Fin 3) (G : GradientLp Ω) :
    entryLp Ω i j G =ᵐ[volume.restrict Ω] fun x => G x (EuclideanSpace.single j 1) i := by
  simpa only [entryLp, gradientEntry_apply] using
    (gradientEntry i j).coeFn_compLpL (p := 2) G

theorem entryLp_toLp_ae {Ω : Set Cartesian} (i j : Fin 3)
    {G : Cartesian → Cartesian →L[ℝ] Cartesian} (hG : MemLp G 2 (volume.restrict Ω)) :
    entryLp Ω i j (hG.toLp G) =ᵐ[volume.restrict Ω] fun x => G x (EuclideanSpace.single j 1) i :=
  (entryLp_ae Ω i j (hG.toLp G)).trans (hG.coeFn_toLp.mono fun _ hx =>
    congrArg (fun A : Cartesian →L[ℝ] Cartesian => A (EuclideanSpace.single j 1) i) hx)

private def realAdjoint : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  let adjointEquiv := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Cartesian) (F := Cartesian)
  { toFun := adjointEquiv
    map_add' := map_add adjointEquiv
    map_smul' := fun r A => by
      change adjointEquiv (r • A) = r • adjointEquiv A
      simpa only [starRingEnd_apply, star_trivial] using map_smulₛₗ adjointEquiv r A
    cont := adjointEquiv.continuous }

private def strainMap : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian) + realAdjoint)

private theorem strainMap_apply (A : Cartesian →L[ℝ] Cartesian) : strainMap A = strain A := rfl

/-- The `L²` strain associated to the weak first derivative. -/
def strainLp (Ω : Set Cartesian) : GradientLp Ω →L[ℝ] GradientLp Ω :=
  strainMap.compLpL 2 (volume.restrict Ω)

theorem strainLp_ae (Ω : Set Cartesian) (G : GradientLp Ω) :
    strainLp Ω G =ᵐ[volume.restrict Ω] fun x => strain (G x) := by
  simpa only [strainLp, strainMap_apply] using strainMap.coeFn_compLpL (p := 2) G

/-- The trace of the gradient in `L²`. -/
def divergenceLp (Ω : Set Cartesian) : GradientLp Ω →L[ℝ] ScalarLp Ω :=
  ∑ l : Fin 3, entryLp Ω l l

theorem divergenceLp_ae (Ω : Set Cartesian) (G : GradientLp Ω) :
    divergenceLp Ω G =ᵐ[volume.restrict Ω] fun x => divergenceOf (G x) := by
  have hEntry := ae_all_iff.2 (fun l : Fin 3 => entryLp_ae Ω l l G)
  have hSum := Lp.coeFn_fun_finsetSum Finset.univ (fun l : Fin 3 => entryLp Ω l l G)
  filter_upwards [hEntry, hSum] with x hx hx'
  rw [divergenceLp, sum_apply, hx', divergenceOf]
  exact Finset.sum_congr rfl fun l _ => hx l

private theorem memLp_testGradient (Ω : Set Cartesian) {w : Cartesian → Cartesian}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    MemLp (fderiv ℝ w) 2 (volume.restrict Ω) := by
  have hD : ContDiff ℝ 0 (fderiv ℝ w) := hw.fderiv_right (by simp)
  exact hD.continuous.memLp_of_hasCompactSupport (hwc.fderiv ℝ)

/-- Gradients of globally smooth tests supported in the interior of the cut domain. -/
def smoothTestGradients (Ω : Set Cartesian) : Set (GradientLp Ω) :=
  {G | ∃ (w : Cartesian → Cartesian) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w),
    tsupport w ⊆ Ω ∧ G = (memLp_testGradient Ω hw hwc).toLp (fderiv ℝ w)}

theorem inner_eq_integral_reversed {Ω : Set Cartesian} {u v : Cartesian → ℝ} {a b : ScalarLp Ω}
    (ha : a =ᵐ[volume.restrict Ω] u) (hb : b =ᵐ[volume.restrict Ω] v) :
    ⟪a, b⟫_ℝ = ∫ x in Ω, v x * u x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha, hb] with x hx hy
  rw [hx, hy, Real.inner_apply]
  ring

private theorem testPartial_component {w : Cartesian → Cartesian} (hw : ContDiff ℝ ∞ w)
    (a b : Fin 3) (x : Cartesian) :
    testPartial b (fun x => w x a) x = fderiv ℝ w x (EuclideanSpace.single b 1) a := by
  have h := (EuclideanSpace.proj a).hasFDerivAt.comp x ((hw.differentiable (by simp) x).hasFDerivAt)
  exact congrArg (fun T : Cartesian →L[ℝ] ℝ => T (EuclideanSpace.single b 1)) h.fderiv

set_option maxHeartbeats 1600000 in
/-- The distributional strain identity tested with a gradient in the closure of smooth
compactly supported vector gradients. -/
theorem strain_pairing_zeroTrace {Ω : Set Cartesian} {v : Cartesian → Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (hWeak : WeakDerivative volume Ω v A)
    (hv : MemLp v 2 (volume.restrict Ω)) (hA : MemLp A 2 (volume.restrict Ω))
    (i j : Fin 3) {G : GradientLp Ω} (hG : G ∈ closure (smoothTestGradients Ω)) :
    ⟪entryLp Ω i j (hA.toLp A), divergenceLp Ω G⟫_ℝ =
      ∑ l : Fin 3,
        (⟪entryLp Ω i j (strainLp Ω (hA.toLp A)), entryLp Ω l l G⟫_ℝ +
        ⟪entryLp Ω i l (strainLp Ω (hA.toLp A)), entryLp Ω l j G⟫_ℝ -
        ⟪entryLp Ω j l (strainLp Ω (hA.toLp A)), entryLp Ω l i G⟫_ℝ) := by
  let a := hA.toLp A
  let ds := strainLp Ω a
  let M := fun F : GradientLp Ω => ⟪entryLp Ω i j a, divergenceLp Ω F⟫_ℝ
  let N := fun F : GradientLp Ω => ∑ l : Fin 3,
    (⟪entryLp Ω i j ds, entryLp Ω l l F⟫_ℝ + ⟪entryLp Ω i l ds, entryLp Ω l j F⟫_ℝ -
      ⟪entryLp Ω j l ds, entryLp Ω l i F⟫_ℝ)
  have hM : Continuous M := continuous_const.inner (divergenceLp Ω).continuous
  have hN : Continuous N := continuous_finsetSum _ fun l _ =>
    ((continuous_const.inner (entryLp Ω l l).continuous).add
      (continuous_const.inner (entryLp Ω l j).continuous)).sub
      (continuous_const.inner (entryLp Ω l i).continuous)
  have hTests : smoothTestGradients Ω ⊆ {F | M F = N F} := by
    rintro F ⟨w, hw, hwc, hwΩ, rfl⟩
    let hW := memLp_testGradient Ω hw hwc
    let W := hW.toLp (fderiv ℝ w)
    change M W = N W
    have hDs (r s : Fin 3) : entryLp Ω r s ds =ᵐ[volume.restrict Ω]
        fun x => strain (A x) (EuclideanSpace.single s 1) r := by
      filter_upwards [entryLp_ae Ω r s ds, strainLp_ae Ω a, hA.coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃]
    have hWEntry (l b : Fin 3) : entryLp Ω l b W =ᵐ[volume.restrict Ω]
        testPartial b (fun x => w x l) := by
      filter_upwards [entryLp_toLp_ae l b hW] with x hx
      rw [hx, testPartial_component hw]
    dsimp only [M, N]
    rw [divergenceLp, sum_apply, inner_sum]
    apply Finset.sum_congr rfl
    intro l _
    change ⟪entryLp Ω i j a, entryLp Ω l l W⟫_ℝ =
      ⟪entryLp Ω i j ds, entryLp Ω l l W⟫_ℝ + ⟪entryLp Ω i l ds, entryLp Ω l j W⟫_ℝ -
        ⟪entryLp Ω j l ds, entryLp Ω l i W⟫_ℝ
    let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj l
    have hψ : ContDiff ℝ ∞ (fun x => w x l) := P.contDiff.comp hw
    have hψc : HasCompactSupport (fun x => w x l) := hwc.comp_left (map_zero P)
    have hψΩ : tsupport (fun x => w x l) ⊆ Ω := (tsupport_comp_subset (map_zero P) w).trans hwΩ
    have ha : entryLp Ω i j a =ᵐ[volume.restrict Ω] fun x => A x (EuclideanSpace.single j 1) i :=
      entryLp_toLp_ae i j hA
    rw [inner_eq_integral_reversed ha (hWEntry l l),
      inner_eq_integral_reversed (hDs i j) (hWEntry l l),
      inner_eq_integral_reversed (hDs i l) (hWEntry l j),
      inner_eq_integral_reversed (hDs j l) (hWEntry l i)]
    exact weakDerivative_strain_identity hWeak hv hA hψ hψc hψΩ i j l
  exact closure_minimal hTests (isClosed_eq hM hN) hG

end

end DropFormation.Manuscript.AppA.Lemma02ZeroTrace
