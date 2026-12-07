import DropFormation.Definitions.Geometry
import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Assembly of compatible local weak jets

Normalized local limits agree on overlapping truncations. A countable
choice of representative gives one field and one gradient on the whole
tube. Compactly supported weak tests fit in a single truncation.
-/

namespace DropFormation.Manuscript.AppC.Lemma03Exhaustion

open Filter MeasureTheory Set
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakDerivative_congr)

noncomputable section

def centeredCut (Ω : Set Cartesian) (n : ℕ) : Set Cartesian := {x ∈ Ω | |x 2| < (n : ℝ) + 1}

private theorem continuous_axialAbs : Continuous (fun x : Cartesian => |x 2|) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.abs

theorem measurableSet_centeredCut {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) (n : ℕ) :
    MeasurableSet (centeredCut Ω n) := hΩ.inter
  (measurableSet_lt continuous_axialAbs.measurable measurable_const)

theorem centeredCut_mono {Ω : Set Cartesian} {n m : ℕ} (hnm : n ≤ m) : centeredCut Ω n ⊆ centeredCut Ω m := by
  intro x hx
  exact ⟨hx.1, hx.2.trans_le (add_le_add (Nat.cast_le.mpr hnm) le_rfl)⟩

/-- Choose a representative from a centered cut containing the sampling point. -/
def gluedJet {E : Type*} (v : ℕ → Cartesian → E) (x : Cartesian) : E := v ⌈|x 2|⌉₊ x

theorem gluedJet_ae_eq {E : Type*} {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (v : ℕ → Cartesian → E) (hv : ∀ n m, n ≤ m → v m =ᵐ[volume.restrict (centeredCut Ω n)] v n)
    (n : ℕ) : gluedJet v =ᵐ[volume.restrict (centeredCut Ω n)] v n := by
  have hPair (m : ℕ) : ∀ᵐ x ∂(volume : Measure Cartesian),
      x ∈ centeredCut Ω (min n m) → v m x = v n x := by
    by_cases hnm : n ≤ m
    · simpa only [min_eq_left hnm] using
        (ae_restrict_iff' (measurableSet_centeredCut hΩ n)).1 (hv n m hnm)
    · have hmn : m ≤ n := le_of_not_ge hnm
      simpa only [min_eq_right hmn] using
        (ae_restrict_iff' (measurableSet_centeredCut hΩ m)).1 (hv m n hmn).symm
  have hAll : ∀ᵐ x ∂(volume : Measure Cartesian), ∀ m : ℕ,
      x ∈ centeredCut Ω (min n m) → v m x = v n x := ae_all_iff.2 hPair
  apply (ae_restrict_iff' (measurableSet_centeredCut hΩ n)).2
  filter_upwards [hAll] with x hx hxN
  let m := ⌈|x 2|⌉₊
  have hxM : x ∈ centeredCut Ω m := ⟨hxN.1, (Nat.le_ceil _).trans_lt (lt_add_one _)⟩
  exact hx m (by
    rcases le_total n m with h | h
    · simpa only [min_eq_left h] using hxN
    · simpa only [min_eq_right h] using hxM)

theorem weakDerivative_of_centeredCuts {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (h : ∀ n, WeakDerivative volume (centeredCut Ω n) u A) : WeakDerivative volume Ω u A := by
  intro e ψ hψ hψK hψΩ
  obtain ⟨r, hr⟩ := (hψK.image continuous_axialAbs).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hSupport : tsupport ψ ⊆ centeredCut Ω n := fun x hx =>
    ⟨hψΩ hx, ((hr ⟨x, hx, rfl⟩).trans_lt hn).trans (lt_add_one _)⟩
  have hSub : centeredCut Ω n ⊆ Ω := fun _ hx => hx.1
  have hLs (x : Cartesian) (hx : x ∈ Ω \ centeredCut Ω n) : fderiv ℝ ψ x e • u x = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun hp => hx.2 (hSupport hp)), zero_apply, zero_smul]
  have hRs (x : Cartesian) (hx : x ∈ Ω \ centeredCut Ω n) : ψ x • A x e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hp => hx.2 (hSupport hp)), zero_smul]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hSub hLs,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hSub hRs]
  exact h n e ψ hψ hψK hSupport

theorem weakDerivative_gluedJet {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (u : ℕ → Cartesian → Cartesian) (A : ℕ → Cartesian → Cartesian →L[ℝ] Cartesian)
    (hu : ∀ n m, n ≤ m → u m =ᵐ[volume.restrict (centeredCut Ω n)] u n)
    (hA : ∀ n m, n ≤ m → A m =ᵐ[volume.restrict (centeredCut Ω n)] A n)
    (h : ∀ n, WeakDerivative volume (centeredCut Ω n) (u n) (A n)) :
    WeakDerivative volume Ω (gluedJet u) (gluedJet A) :=
  weakDerivative_of_centeredCuts hΩ fun n => weakDerivative_congr (h n)
    (gluedJet_ae_eq hΩ u hu n).symm (gluedJet_ae_eq hΩ A hA n).symm

end

end DropFormation.Manuscript.AppC.Lemma03Exhaustion
