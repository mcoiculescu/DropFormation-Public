import DropFormation.Manuscript.AppA.Lemma05WeakApproxCapSequence
import DropFormation.Manuscript.AppA.Lemma05WeakApproxLimit

/-! Exact weak transport and estimates for differences on a common graph. -/

namespace DropFormation.Manuscript.AppA.Lemma05CurvedFlattening

open Metric Set
open Lemma05Statement Lemma05NormalShear

/-- The rank-one part of the graph shear differential preserves the Holder
budget of the horizontal slope on each centered ball. -/
private theorem holderData_graph_slope_tensor {z₀ : Cartesian} {r β B : ℝ} {k : ℕ}
    (hr : 0 < r) (hβ : 0 ≤ β) {D : Transverse → Transverse →L[ℝ] ℝ}
    (hD : HolderData (ball (Lemma05NormalShear.horizontal z₀) r) D k β B) :
    HolderData (ball z₀ r) (fun z =>
      ((D (Lemma05NormalShear.horizontal z)).comp Lemma05NormalShear.horizontal).smulRight (axis 2))
      k β B := by
  let h := Lemma05NormalShear.horizontal
  let w₀ := h z₀
  have hH : h = horizontalCLM := by ext z i; fin_cases i <;> rfl
  have hNorm : ‖h‖ ≤ 1 := hH.symm ▸ norm_horizontalCLM_le
  have hContract (z : Cartesian) : ‖h z‖ ≤ ‖z‖ :=
    (h.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hNorm)
  have hBall (z : Cartesian) (hz : z ∈ ball (0 : Cartesian) r) : h z ∈ ball (0 : Transverse) r :=
    mem_ball_zero_iff.mpr ((hContract z).trans_lt (mem_ball_zero_iff.mp hz))
  have hCl (z : Cartesian) (hz : z ∈ closure (ball (0 : Cartesian) r)) :
      h z ∈ closure (ball (0 : Transverse) r) := by
    rw [closure_ball _ hr.ne'] at hz ⊢
    exact mem_closedBall_zero_iff.mpr ((hContract z).trans (mem_closedBall_zero_iff.mp hz))
  have hTrans : translatePreimage w₀ (ball w₀ r) = ball 0 r := by
    ext x
    change w₀ + x ∈ ball w₀ r ↔ x ∈ ball 0 r
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  have hD₀ : HolderData (ball (0 : Transverse) r) (fun x => D (w₀ + x)) k β B := by
    rw [← hTrans]
    exact holderData_translate w₀ hD
  let P : (Transverse →L[ℝ] ℝ) →L[ℝ] Tensor :=
    ((ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian).flip (axis 2)).comp
      ((ContinuousLinearMap.compL ℝ Cartesian Transverse ℝ).flip h)
  have hPNorm : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    change ‖L (h z) • axis 2‖ ≤ ‖L‖ * ‖z‖
    have hAx : ‖axis 2‖ = 1 := by simp [axis, PiLp.norm_single]
    rw [norm_smul, hAx, mul_one]
    exact (L.le_opNorm (h z)).trans (mul_le_mul_of_nonneg_left (hContract z) (norm_nonneg L))
  have hF : HolderData (ball (0 : Cartesian) r) (fun z => P (D (w₀ + h z))) k β B :=
    holderData_mono (holderData_compCLM P (holderData_compLinear h hNorm hβ hBall hCl hD₀))
      (mul_le_of_le_one_left (Lemma05ClosedPatchAlgebra.holderBudget_nonneg hD.choose_spec) hPNorm)
  refine holderData_congr (fun z _ => ?_) (holderData_translateSub_ball z₀ hr hF)
  change P (D (h z₀ + h (z - z₀))) = P (D (h z))
  rw [map_sub, add_comm (h z₀), sub_add_cancel]

private theorem shearDifferential_eq {a : Transverse → ℝ} (ha : ContDiff ℝ 1 a) (z : Cartesian) :
    fderiv ℝ (shear a) z = ContinuousLinearMap.id ℝ Cartesian +
      (((fderiv ℝ a (Lemma05NormalShear.horizontal z)).comp Lemma05NormalShear.horizontal).smulRight (axis 2)) :=
  ((hasFDerivAt_id z).add (((ha.differentiable one_ne_zero _).hasFDerivAt.comp z
    Lemma05NormalShear.horizontal.hasFDerivAt).smul_const (axis 2))).fderiv

/-- Both shear derivatives have uniform budgets on the common flattened ball,
and the inverse-shear derivative difference has the slope-difference budget. -/
theorem holderData_reference_graph_jacobians {z₀ : Cartesian} {r β B ε : ℝ} {k : ℕ}
    (hr : 0 < r) (hβ : 0 ≤ β) {a a₀ : Transverse → ℝ}
    (ha : ContDiff ℝ 1 a) (ha₀ : ContDiff ℝ 1 a₀)
    (hDa : HolderData (ball (Lemma05NormalShear.horizontal z₀) r) (fderiv ℝ a) k β B)
    (hDa₀ : HolderData (ball (Lemma05NormalShear.horizontal z₀) r) (fderiv ℝ a₀) k β B)
    (hDiff : HolderData (ball (Lemma05NormalShear.horizontal z₀) r)
      (fun w => fderiv ℝ a w - fderiv ℝ a₀ w) k β ε) :
    let J : Cartesian → Tensor := fun z => fderiv ℝ (unshear a) (shear a z)
    let J₀ : Cartesian → Tensor := fun z => fderiv ℝ (unshear a₀) (shear a₀ z)
    HolderData (ball z₀ r) J k β (1 + B) ∧
    HolderData (ball z₀ r) J₀ k β (1 + B) ∧
    HolderData (ball z₀ r) (fderiv ℝ (shear a₀)) k β (1 + B) ∧
    HolderData (ball z₀ r) (fun z => J z - J₀ z) k β ε := by
  intro J J₀
  let D : (Transverse → ℝ) → Cartesian → Tensor := fun a z => (((fderiv ℝ a (Lemma05NormalShear.horizontal z)).comp
      Lemma05NormalShear.horizontal).smulRight (axis 2))
  have hD : HolderData (ball z₀ r) (D a) k β B := holderData_graph_slope_tensor hr hβ hDa
  have hD₀ : HolderData (ball z₀ r) (D a₀) k β B := holderData_graph_slope_tensor hr hβ hDa₀
  have hDd : HolderData (ball z₀ r) (fun z => D a z - D a₀ z) k β ε :=
    holderData_congr (fun z _ => by ext u i; simp [D, sub_smul]) (holderData_graph_slope_tensor hr hβ hDiff)
  let I := fun _ : Cartesian => ContinuousLinearMap.id ℝ Cartesian
  have hI : HolderData (ball z₀ r) I k β 1 :=
    holderData_mono (holderData_const isOpen_ball (ContinuousLinearMap.id ℝ Cartesian) k)
      ContinuousLinearMap.norm_id_le
  have hL {g : Transverse → ℝ} (hg : ContDiff ℝ 1 g) (z : Cartesian) :
      fderiv ℝ (unshear g) (shear g z) = I z - D g z := by
    rw [(hasFDerivAt_unshear (hg.differentiable one_ne_zero _)).fderiv, horizontal_shear]
  have hN := holderData_sub (holderData_const isOpen_ball (0 : Tensor) k) hDd
  have hN' : HolderData (ball z₀ r) (fun z => -(D a z - D a₀ z)) k β ε := by
    have hEq : ((fun _ : Cartesian => (0 : Tensor)) - fun z => D a z - D a₀ z) =
        fun z => -(D a z - D a₀ z) := by funext z; exact zero_sub _
    simpa only [hEq, norm_zero, zero_add] using hN
  refine ⟨holderData_congr (fun z _ => (hL ha z).symm) (holderData_sub hI hD),
    holderData_congr (fun z _ => (hL ha₀ z).symm) (holderData_sub hI hD₀),
    holderData_congr (fun z _ => (shearDifferential_eq ha₀ z).symm) (holderData_add hI hD₀),
    holderData_congr (fun z _ => ?_) hN'⟩
  dsimp only [J, J₀]
  rw [hL ha, hL ha₀]
  abel

/-- Differentiating a little-norm approximation at chart order gives the
full Hölder bound at the coefficient order. -/
theorem holderData_graph_slope_sub {a a₀ : Transverse → ℝ} {U : Set Transverse}
    (hU : IsOpen U) (ha : ContDiff ℝ 1 a) (ha₀ : ContDiff ℝ 1 a₀)
    {k : ℕ} {β B : ℝ} (hg : HolderData U (fun w => a w - a₀ w) (k + 1) β B) :
    HolderData U (fun w => fderiv ℝ a w - fderiv ℝ a₀ w) k β B := by
  have hDiff (w : Transverse) : DifferentiableAt ℝ a w := ha.differentiable one_ne_zero w
  have hDiff₀ (w : Transverse) : DifferentiableAt ℝ a₀ w := ha₀.differentiable one_ne_zero w
  refine holderData_congr (fun w hw => ?_) (holderData_fderivWithin hg)
  change fderivWithin ℝ (a - a₀) U w = _
  rw [fderivWithin_eq_fderiv (hU.uniqueDiffOn w hw) ((hDiff w).sub (hDiff₀ w)),
    fderiv_sub (hDiff w) (hDiff₀ w)]

/-- The unrestricted graph differential represents the derivative of the
Holder graph on its open horizontal patch. -/
theorem holderData_graph_slope {a : Transverse → ℝ} {U : Set Transverse}
    (hU : IsOpen U) (ha : ContDiff ℝ 1 a) {k : ℕ} {β B : ℝ}
    (hg : HolderData U a (k + 1) β B) : HolderData U (fderiv ℝ a) k β B :=
  holderData_congr (fun w hw => fderivWithin_eq_fderiv (hU.uniqueDiffOn w hw)
    (ha.differentiable one_ne_zero w)) (holderData_fderivWithin hg)

end DropFormation.Manuscript.AppA.Lemma05CurvedFlattening

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

open Filter MeasureTheory Metric Set
open Lemma05Statement Lemma05HalfSpaceTraction Lemma05CurvedFlattening

/-- Translation parallel to the flat face identifies the two cap patches and
their restricted Lebesgue measures. -/
theorem shiftedHalfBall_measurePreserving {z₀ : Cartesian} (hz₀ : z₀ 2 = 0) (t : ℝ) :
    MeasurePreserving (fun z : Cartesian => z - z₀)
      (volume.restrict (ball z₀ t ∩ halfSpace)) (volume.restrict (halfSpace ∩ ball (0 : Cartesian) t)) := by
  let e := Homeomorph.addRight (-z₀)
  have hPre : (e : Cartesian → Cartesian) ⁻¹' (halfSpace ∩ ball (0 : Cartesian) t) = ball z₀ t ∩ halfSpace := by
    ext x
    change x + -z₀ ∈ halfSpace ∩ ball (0 : Cartesian) t ↔ x ∈ ball z₀ t ∩ halfSpace
    simp only [mem_inter_iff, halfSpace, mem_ofPred_eq, mem_ball, dist_eq_norm,
      PiLp.add_apply, PiLp.neg_apply, hz₀, neg_zero, add_zero, sub_eq_add_neg, and_comm]
  have hMP := (measurePreserving_add_right (volume : Measure Cartesian) (-z₀)).restrict_preimage_emb
    e.toMeasurableEquiv.measurableEmbedding (halfSpace ∩ ball (0 : Cartesian) t)
  have hPre' : (fun z : Cartesian => z + -z₀) ⁻¹' (halfSpace ∩ ball (0 : Cartesian) t) =
      ball z₀ t ∩ halfSpace := hPre
  rw [hPre'] at hMP
  simpa only [sub_eq_add_neg] using hMP

/-- The same flat regular representative in coordinates centered at the cap
point and in absolute flat coordinates. -/
theorem shiftedHalfBall_holderData {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z₀ : Cartesian} (hz₀ : z₀ 2 = 0) {t β B : ℝ} {k : ℕ} {g : Cartesian → F}
    (hg : HolderData (halfSpace ∩ ball (0 : Cartesian) t) g k β B) :
    HolderData (ball z₀ t ∩ halfSpace) (fun z => g (z - z₀)) k β B := by
  have hPre : translatePreimage (-z₀) (halfSpace ∩ ball (0 : Cartesian) t) = ball z₀ t ∩ halfSpace := by
    ext x
    change -z₀ + x ∈ halfSpace ∩ ball (0 : Cartesian) t ↔ x ∈ ball z₀ t ∩ halfSpace
    rw [add_comm (-z₀) x]
    simp only [mem_inter_iff, halfSpace, mem_ofPred_eq, mem_ball, dist_eq_norm,
      PiLp.add_apply, PiLp.neg_apply, hz₀, neg_zero, add_zero, sub_eq_add_neg, and_comm]
  rw [← hPre]
  exact holderData_congr (fun z _ => by rw [sub_eq_add_neg, add_comm]) (holderData_translate (-z₀) hg)

end DropFormation.Manuscript.AppA.Lemma05WeakApprox

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

open Filter MeasureTheory Metric Set
open scoped ContDiff
open Lemma05Statement Lemma05CurvedFlattening

/-- Two weak solutions on the reference chart can be subtracted using their
regular flat representatives. The resulting physical difference has square
integral bounded by the corresponding integral on the common flat patch. -/
theorem referenceDifference_of_flatRepresentatives {η β K KT R : ℝ} {k : ℕ}
    {U S V : Set Cartesian} {c : Cartesian} (χ : BoundaryChart U c R (max 2 (k + 1)) β K)
    (hS : IsOpen S) (hSb : Bornology.IsBounded S) (hSConv : Convex ℝ S)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hKT : 0 ≤ KT)
    {T : Cartesian → Cartesian} (hT : Continuous T)
    (hMap : MapsTo T (U ∩ ball c R) S)
    (hMapV : V ⊆ S) (hMP : MeasurePreserving T (volume.restrict (U ∩ ball c R)) (volume.restrict V))
    (hTH : HolderData (ball c R) T (k + 1) β KT)
    {u v u' v' f g b b' : Cartesian → Cartesian}
    {p q p' q' d d' : Cartesian → ℝ} {G G' Φ Φ' : Cartesian → Tensor} {Bu Bp : ℝ}
    (h₁ : LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing (u ∘ T) G (p ∘ T) f Φ d b)
    (h₂ : LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing (v ∘ T) G' (q ∘ T) g Φ' d' b')
    (hf : MemLp f 2 (volume.restrict (U ∩ ball c R)))
    (hg : MemLp g 2 (volume.restrict (U ∩ ball c R)))
    (hΦ : MemLp Φ 2 (volume.restrict (U ∩ ball c R)))
    (hΦ' : MemLp Φ' 2 (volume.restrict (U ∩ ball c R)))
    (hWall : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball c R →
      χ.wallPairing (fun x => b x - b' x) ψ = χ.wallPairing b ψ - χ.wallPairing b' ψ)
    (hu : u' =ᵐ[volume.restrict S] u) (hv : v' =ᵐ[volume.restrict S] v)
    (hp : p' =ᵐ[volume.restrict S] p) (hq : q' =ᵐ[volume.restrict S] q)
    (hUH : HolderData S (fun x => u' x - v' x) (k + 1) β Bu)
    (hPH : HolderData S (fun x => p' x - q' x) k β Bp) :
    let uΔ : Cartesian → Cartesian := (fun x => u' x - v' x) ∘ T
    let pΔ : Cartesian → ℝ := (fun x => p' x - q' x) ∘ T
    LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing uΔ (fderiv ℝ uΔ) pΔ
      (fun x => f x - g x) (fun x => Φ x - Φ' x) (fun x => d x - d' x) (fun x => b x - b' x) ∧
    (∃ Cᵤ Cₚ, HolderData (U ∩ ball c R) uΔ (k + 1) β Cᵤ ∧ HolderData (U ∩ ball c R) pΔ k β Cₚ) ∧
    l2Norm (U ∩ ball c R) uΔ ≤ l2Norm S (fun x => u' x - v' x) ∧
    l2Norm (U ∩ ball c R) pΔ ≤ l2Norm S (fun x => p' x - q' x) := by
  intro uΔ pΔ
  let Q := U ∩ ball c R
  have hQ : IsOpen Q := isOpen_boundaryChart χ
  have hCompU := Lemma05WeakApproxLimit.holderData_comp_of_convex_ambient
    (E := Cartesian) (V := Cartesian) (k + 1) β KT hβ₀ hβ₁ hKT
  have hCompP := Lemma05WeakApproxLimit.holderData_comp_of_convex_ambient
    (E := Cartesian) (V := Cartesian) k β (4 * KT) hβ₀ hβ₁ (by positivity)
  obtain ⟨Cᵤ, _, hCU⟩ := hCompU
  obtain ⟨Cₚ, _, hCP⟩ := hCompP
  have hTHu : HolderData (ball c R) T (max 1 (k + 1)) β KT := by
    rw [max_eq_right (by omega : 1 ≤ k + 1)]
    exact hTH
  have hTHp : HolderData (ball c R) T (max 1 k) β (4 * KT) :=
    Lemma05CurvedFlattening.holderData_ofLe_convex (convex_ball c R)
      (by omega : max 1 k ≤ k + 1) hβ₀ hβ₁ hTH
  have hUΔ : HolderData Q uΔ (k + 1) β (Cᵤ * Bu) :=
    hCU hQ inter_subset_right (convex_ball c R) hSConv hT hMap hTHu hUH
  have hPΔ : HolderData Q pΔ k β (Cₚ * Bp) :=
    hCP hQ inter_subset_right (convex_ball c R) hSConv hT hMap hTHp hPH
  have hQMP : Measure.QuasiMeasurePreserving T (volume.restrict Q) (volume.restrict S) :=
    hMP.quasiMeasurePreserving.mono_right
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hMapV le_rfl))
  have huΔ : uΔ =ᵐ[volume.restrict Q] (fun x => (u ∘ T) x - (v ∘ T) x) := by
    filter_upwards [hQMP.ae_eq_comp hu, hQMP.ae_eq_comp hv] with x hx hy
    change u' (T x) = u (T x) at hx
    change v' (T x) = v (T x) at hy
    change u' (T x) - v' (T x) = u (T x) - v (T x)
    rw [hx, hy]
  have hpΔ : pΔ =ᵐ[volume.restrict Q] (fun x => (p ∘ T) x - (q ∘ T) x) := by
    filter_upwards [hQMP.ae_eq_comp hp, hQMP.ae_eq_comp hq] with x hx hy
    change p' (T x) = p (T x) at hx
    change q' (T x) = q (T x) at hy
    change p' (T x) - q' (T x) = p (T x) - q (T x)
    rw [hx, hy]
  have hSol := localWeakSolution_sub_on_common_patch h₁ h₂ hf hg hΦ hΦ' hWall
  exact ⟨localWeakSolution_of_ae_eq_holder le_rfl χ hSol huΔ hpΔ hUΔ,
    ⟨_, _, hUΔ, hPΔ⟩,
    Lemma05WeakApproxLimit.l2Norm_comp_le_of_measurePreserving hMapV hMP (memLp_of_holderData hS hSb hUH),
    Lemma05WeakApproxLimit.l2Norm_comp_le_of_measurePreserving hMapV hMP (memLp_of_holderData hS hSb hPH)⟩

end DropFormation.Manuscript.AppA.Lemma05WeakApprox

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

open MeasureTheory Metric Set
open Lemma05Statement Lemma05CurvedFlattening

/-- Carry force, flux, divergence, and traction errors from common coordinate
patches to the reference graph. Each multiplier is uniform in the error. -/
theorem holderData_reference_difference_pullback {R β KT : ℝ} {k : ℕ} {S : Set Cartesian}
    (hk : 1 ≤ k) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hKT : 0 ≤ KT) (hS : Convex ℝ S) :
    ∃ C ≥ 0, ∀ {Q : Set Cartesian} {K t : ℝ} {a : Transverse → ℝ} {w₀ : Transverse}
      (χ : BoundaryChart Q 0 R (max 2 (k + 1)) β K),
      χ.e = LinearIsometryEquiv.refl ℝ Cartesian → χ.a = a → R ≤ t →
      ∀ {T : Cartesian → Cartesian}, Continuous T → MapsTo T (Q ∩ ball 0 R) S →
      HolderData (ball (0 : Cartesian) R) T (k + 1) β KT →
      ∀ {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
        {b : Transverse → Cartesian} {Bf BΦ Bd Bb : ℝ},
        HolderData S f (k - 1) β Bf → HolderData S Φ k β BΦ →
        HolderData S d k β Bd → HolderData (ball w₀ t) b k β Bb →
        ForceBound (Q ∩ ball 0 R) β (f ∘ T) (C * Bf) k ∧
        HolderData (Q ∩ ball 0 R) (Φ ∘ T) k β (C * BΦ) ∧
        HolderData (Q ∩ ball 0 R) (d ∘ T) k β (C * Bd) ∧
        (LocalChart.boundary χ).TractionData (fun y => b (Lemma05Statement.horizontal y + w₀)) k β (C * Bb) := by
  obtain ⟨Cf, hCf, hCompf⟩ := Lemma05WeakApproxLimit.holderData_comp_of_convex_ambient
    (E := Cartesian) (V := Cartesian) (k - 1) β (4 * KT) hβ₀ hβ₁ (by positivity)
  obtain ⟨CΦ, hCΦ, hCompΦ⟩ := Lemma05WeakApproxLimit.holderData_comp_of_convex_ambient
    (E := Cartesian) (V := Cartesian) k β (4 * KT) hβ₀ hβ₁ (by positivity)
  let C := max 1 (max Cf CΦ)
  refine ⟨C, (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _), ?_⟩
  intro Q K t a w₀ χ hχe hχa hRt T hT hMap hTH f Φ d b Bf BΦ Bd Bb hf hΦ hd hb
  have hQOpen := isOpen_boundaryChart χ
  have hTf : HolderData (ball (0 : Cartesian) R) T (max 1 (k - 1)) β (4 * KT) :=
    holderData_ofLe_convex (convex_ball _ _) (by omega) hβ₀ hβ₁ hTH
  have hTΦ : HolderData (ball (0 : Cartesian) R) T (max 1 k) β (4 * KT) :=
    holderData_ofLe_convex (convex_ball _ _) (by omega) hβ₀ hβ₁ hTH
  have hfC := holderData_mono (hCompf hQOpen inter_subset_right (convex_ball _ _) hS hT hMap hTf hf)
    (mul_le_mul_of_nonneg_right ((le_max_left Cf CΦ).trans (le_max_right 1 _))
      (Lemma05ClosedPatchAlgebra.holderBudget_nonneg hf.choose_spec))
  have hΦC := holderData_mono (hCompΦ hQOpen inter_subset_right (convex_ball _ _) hS hT hMap hTΦ hΦ)
    (mul_le_mul_of_nonneg_right ((le_max_right Cf CΦ).trans (le_max_right 1 _))
      (Lemma05ClosedPatchAlgebra.holderBudget_nonneg hΦ.choose_spec))
  have hdC := holderData_mono (hCompΦ hQOpen inter_subset_right (convex_ball _ _) hS hT hMap hTΦ hd)
    (mul_le_mul_of_nonneg_right ((le_max_right Cf CΦ).trans (le_max_right 1 _))
      (Lemma05ClosedPatchAlgebra.holderBudget_nonneg hd.choose_spec))
  have hbC : (LocalChart.boundary χ).TractionData (fun y => b (Lemma05Statement.horizontal y + w₀)) k β (C * Bb) := by
    change HolderData χ.wallPatch (fun w => b (Lemma05Statement.horizontal (χ.graphPoint w) + w₀)) k β (C * Bb)
    have hGP (w : Transverse) : χ.graphPoint w = normGraphPoint a w := by
      rw [BoundaryChart.graphPoint, hχe, hχa, zero_add]
      rfl
    have hHor (w : Transverse) : Lemma05Statement.horizontal (normGraphPoint a w) = w := by
      ext i
      fin_cases i <;> rfl
    have hSub : χ.wallPatch ⊆ translatePreimage w₀ (ball w₀ t) := by
      intro w hw
      change w₀ + w ∈ ball w₀ t
      have hwBall : w ∈ ball (0 : Transverse) R := hw.1
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using
        (ball_subset_ball hRt hwBall : w ∈ ball (0 : Transverse) t)
    have h' := holderData_restrict (Lemma05TubeCover.isOpen_wallPatch χ) hSub (holderData_translate w₀ hb)
    refine holderData_congr (fun w _ => ?_) (holderData_mono h'
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 _) (Lemma05ClosedPatchAlgebra.holderBudget_nonneg hb.choose_spec)))
    rw [hGP, hHor, add_comm]
  refine ⟨?_, hΦC, hdC, hbC⟩
  cases k with
  | zero => omega
  | succ _ => exact hfC

end DropFormation.Manuscript.AppA.Lemma05WeakApprox

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

open Filter MeasureTheory Metric Set
open Lemma05Statement Lemma05NormalShear Lemma05HalfSpaceTraction Lemma05CapHilbert
open scoped ContDiff ENNReal Topology

/-- Place an approximating velocity and pressure on another approximant's
physical chart while keeping their exact flat cap solution. -/
theorem NormalizedWallCapSequence.weak_on_reference_chart
    {η β R r_flat B R' : ℝ} {k : ℕ} {a : Transverse → ℝ} {w : Transverse}
    {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
    (S : NormalizedWallCapSequence η β k R r_flat B a w u p) {n m : ℕ}
    (hRaw : CapMixedEquationWitness η S.z₀ S.r_cap (S.graph_smooth n) S.b₁
      S.shift_continuous S.shift_compact (S.flux_n n) (S.vol_force_n n) (S.div_n n) (S.wall_n n)
      (S.u_raw n) (S.p_raw n)) (hR' : R' ≤ S.r_core)
    (hFit : ∀ y ∈ ball (0 : Cartesian) R',
      ‖y‖ + |S.a_n m (Lemma05NormalShear.horizontal y + Lemma05NormalShear.horizontal S.z₀) -
        S.a_n m (Lemma05NormalShear.horizontal S.z₀)| < S.r_core) :
    let U := ball S.z₀ S.r_cap ∩ {z : Cartesian | 0 < z 2}
    let wZ := Lemma05NormalShear.horizontal S.z₀
    let Q := recenteredWallPatch (S.a_n m) wZ R'
    let T := recenteredWallUnshear (S.a_n m) wZ
    let J := fun z => fderiv ℝ (unshear (S.a_n n)) (shear (S.a_n n) z)
    let J₀ := fun z => fderiv ℝ (unshear (S.a_n m)) (shear (S.a_n m) z)
    let K₀ := fderiv ℝ (shear (S.a_n m))
    let G := fun y => (operatorGradientProjection U (S.u_raw n) (T y)).comp
      (fderiv ℝ (unshear (S.a_n m)) (y + normGraphPoint (S.a_n m) wZ))
    let b := fun y => wallTraction_on_reference (S.a_n n) (S.a_n m) (S.wall_n n)
      (Lemma05Statement.horizontal y + wZ)
    ∃ (Φr : Cartesian → Tensor) (dr : Cartesian → ℝ),
      (∀ᵐ z ∂volume.restrict U, Φr z = S.flux_n n z + Lemma05CurvedFlattening.graphChangeFlux η
        (S.p_raw n z) (operatorGradientProjection U (S.u_raw n) z) (S.flux_n n z) (J z) (J₀ z) (K₀ z)) ∧
      (∀ᵐ z ∂volume.restrict U, dr z = S.div_n n z +
        (divergenceOf ((operatorGradientProjection U (S.u_raw n) z).comp (J₀ z)) -
          divergenceOf ((operatorGradientProjection U (S.u_raw n) z).comp (J z)))) ∧
      LocalWeakSolution η Q (ball 0 R') (normWallPairing (recenteredWallGraph (S.a_n m) wZ) R')
        (velocityProjection U (S.u_raw n) ∘ T) G (S.p_raw n ∘ T)
        (S.vol_force_n n ∘ T) (Φr ∘ T) (dr ∘ T) b := by
  intro U wZ Q T J J₀ K₀ G b
  obtain ⟨Fraw, fraw, draw, hF, hf, hd, hEq⟩ := hRaw
  exact capApproxSol_reference_physical_pde (S.graph_smooth n) (S.graph_smooth m) S.wall_height
      S.r_cap_pos S.r_core_pos hR' hFit S.b₁ S.wall_lift_support S.b₁.rIn_pos S.core_wall_gap
      S.shift_continuous S.shift_compact S.shift_zero_core (S.wall_smooth n).continuous hF hf hd hEq

end DropFormation.Manuscript.AppA.Lemma05WeakApprox
