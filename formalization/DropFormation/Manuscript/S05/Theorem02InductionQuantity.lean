import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Manuscript.S05.Theorem02HolderNorm
import DropFormation.Manuscript.S05.Theorem02PrefixSup
import DropFormation.Manuscript.S05.Theorem02WindowHypotheses
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The induction quantity for the moving-window theorem

Restricting the periodic centre to one compact fundamental interval and
the derivative order to five through ten gives the exact time-prefix
supremum. The time topology is the actual Hölder profile topology.
-/

open Filter Set
open scoped ContDiff ENNReal Topology

namespace DropFormation.Manuscript.S05.Theorem02InductionQuantity

open Theorem02HolderNorm Theorem02PrefixSup Theorem02WindowHypotheses

/-- The real lift of the actual periodic graph. -/
noncomputable def graphLift {L α : ℝ} (h : ℝ → HolderProfile L 10 α) (t : ℝ) : ℝ → ℝ :=
  liftCircle L (h t).val

/-- The compact indices for the centre and derivative order. -/
abbrev CentreIndex (L : ℝ) := Icc (0 : ℝ) L × Fin 6

/-- The exact normalized induction score at one chart and order. -/
noncomputable def chartScore {L α : ℝ} (h : ℝ → HolderProfile L 10 α)
    (u : ℝ → ℝ → ℝ) (t z : ℝ) (i : ℕ) : ℝ :=
  (u t z) ^ (-(4 + α)) *
    holderNorm (α / 2) (iteratedDeriv i (centerChart (graphLift h) t z))

noncomputable def centreScore {L α : ℝ} (h : ℝ → HolderProfile L 10 α)
    (u : ℝ → ℝ → ℝ) (t : ℝ) (p : CentreIndex L) : ℝ :=
  chartScore h u t p.1.1 (5 + p.2.val)

/-- The manuscript's time-prefix induction quantity. -/
noncomputable def inductionQuantity {L α : ℝ} (h : ℝ → HolderProfile L 10 α)
    (u : ℝ → ℝ → ℝ) (T : ℝ) : ℝ :=
  prefixSup (centreScore h u) T

private def zeroProfile (L α : ℝ) : HolderProfile L 10 α :=
  ⟨0, by
    change ContDiff ℝ 10 (fun _ : ℝ => (0 : ℝ))
    exact contDiff_const, by simp⟩

private theorem circleJet_zero (L : ℝ) (i : ℕ) (z : ℝ) :
    circleJet L i (0 : AddCircle L → ℝ) z = 0 := by
  change iteratedDeriv i (fun _ : ℝ => (0 : ℝ)) z = 0
  exact iteratedDeriv_fun_const_zero

private theorem periodic_eq_of_circle_eq {L : ℝ} {f : ℝ → ℝ}
    (hf : Function.Periodic f L) {x y : ℝ} (hxy : (x : AddCircle L) = (y : AddCircle L)) :
    f x = f y := by
  have hsub : ((x - y : ℝ) : AddCircle L) = 0 := by
    rw [AddCircle.coe_sub, hxy, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := L)).mp hsub
  have hx : x = y + n • L := by linarith only [hn]
  rw [hx]
  exact hf.zsmul n y

private theorem circle_dist_le_abs (L x y : ℝ) :
    dist (x : AddCircle L) (y : AddCircle L) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L) (m := x - y))

private theorem abs_circleJet_le_dist_zero {L α : ℝ} {i : ℕ} (hi : i ≤ 10)
    (f : HolderProfile L 10 α) (x : ℝ) : |circleJet L i f.val x| ≤ dist f (zeroProfile L α) := by
  have he := dist_circleJet_le_dist_holderProfile hi f (zeroProfile L α) x
  change dist (circleJet L i f.val x) (circleJet L i (0 : AddCircle L → ℝ) x) ≤ _ at he
  rw [circleJet_zero, Real.dist_eq, sub_zero] at he
  exact he

private theorem top_circleJet_holder {L α : ℝ} (hα : 0 ≤ α)
    (f : HolderProfile L 10 α) (x y : ℝ) :
    |circleJet L 10 f.val x - circleJet L 10 f.val y| ≤
      dist f (zeroProfile L α) * |x - y| ^ α := by
  by_cases hxy : (x : AddCircle L) = (y : AddCircle L)
  · rw [periodic_eq_of_circle_eq (circleJet_periodic L 10 f.val) hxy, sub_self, abs_zero]
    exact mul_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  let d := dist (x : AddCircle L) (y : AddCircle L)
  let a := circleJet L 10 f.val x - circleJet L 10 f.val y
  have hd : 0 < d := dist_pos.mpr hxy
  have dp : 0 < d ^ α := Real.rpow_pos_of_pos hd _
  have hInc : ENNReal.ofReal (|a| / d ^ α) ≤ holderIncrementEDist L 10 α f.val 0 := by
    rw [ENNReal.ofReal_div_of_pos dp]
    unfold holderIncrementEDist
    refine le_iSup_of_le x (le_iSup_of_le y ?_)
    simp only [hxy, ite_false]
    change ENNReal.ofReal |a| / ENNReal.ofReal (d ^ α) ≤
      edist a (circleJet L 10 (0 : AddCircle L → ℝ) x -
        circleJet L 10 (0 : AddCircle L → ℝ) y) / ENNReal.ofReal (d ^ α)
    rw [circleJet_zero, circleJet_zero, sub_self, edist_dist, Real.dist_eq, sub_zero]
  have hD : ENNReal.ofReal (|a| / d ^ α) ≤ edist f (zeroProfile L α) :=
    hInc.trans (le_add_of_nonneg_left (by positivity))
  have hRatio : |a| / d ^ α ≤ dist f (zeroProfile L α) :=
    (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp (by simpa only [edist_dist] using hD)
  exact ((div_le_iff₀ dp).mp hRatio).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (circle_dist_le_abs L x y) hα)
      dist_nonneg)

private theorem continuous_circleJet {L α : ℝ} {i : ℕ} (hi : i ≤ 10) :
    Continuous (fun p : HolderProfile L 10 α × ℝ => circleJet L i p.1.val p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hz : Continuous (circleJet L i p.1.val) :=
    p.1.property.1.continuous_iteratedDeriv i (by exact_mod_cast hi)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hNear₁ := (continuous_fst.tendsto p).eventually (Metric.ball_mem_nhds p.1 (half_pos hδ))
  have hNear₂ := ((hz.comp continuous_snd).tendsto p).eventually
    (Metric.ball_mem_nhds (circleJet L i p.1.val p.2) (half_pos hδ))
  filter_upwards [hNear₁, hNear₂] with q hq₁ hq₂
  have h₁ := (dist_circleJet_le_dist_holderProfile hi q.1 p.1 q.2).trans_lt
    (Metric.mem_ball.mp hq₁)
  exact (dist_triangle _ (circleJet L i p.1.val q.2) _).trans_lt
    (by simpa only [Function.comp_apply, add_halves] using add_lt_add h₁ (Metric.mem_ball.mp hq₂))

private theorem lower_circleJet_holder {L α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    {i : ℕ} (hi : i < 10) (f : HolderProfile L 10 α) {D : ℝ}
    (hD : dist f (zeroProfile L α) ≤ D) (x y : ℝ) :
    |circleJet L i f.val x - circleJet L i f.val y| ≤ 2 * D * |x - y| ^ α := by
  have hD₀ : 0 ≤ D := dist_nonneg.trans hD
  have hd : Differentiable ℝ (circleJet L i f.val) :=
    f.property.1.differentiable_iteratedDeriv i (by exact_mod_cast hi)
  have hp : ∀ z : ℝ, ‖deriv (circleJet L i f.val) z‖ ≤ D := by
    intro z
    change ‖deriv (iteratedDeriv i (liftCircle L f.val)) z‖ ≤ D
    rw [← iteratedDeriv_succ, Real.norm_eq_abs]
    exact (abs_circleJet_le_dist_zero (Nat.succ_le_of_lt hi) f z).trans hD
  by_cases hxy : |x - y| ≤ 1
  · have hLip := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hd z) (fun z _ => hp z) (mem_univ y) (mem_univ x)
    have hpow : |x - y| ≤ |x - y| ^ α := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x - y)) hxy hα hα₁)
    exact (by simpa only [Real.norm_eq_abs] using hLip :
      |circleJet L i f.val x - circleJet L i f.val y| ≤ D * |x - y|).trans
        ((mul_le_mul_of_nonneg_left hpow hD₀).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hD₀]) (Real.rpow_nonneg (abs_nonneg _) _)))
  · have hpow : 1 ≤ |x - y| ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hα
    calc
      _ ≤ |circleJet L i f.val x| + |circleJet L i f.val y| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (circleJet L i f.val x) (circleJet L i f.val y)
      _ ≤ D + D := add_le_add ((abs_circleJet_le_dist_zero hi.le f x).trans hD)
        ((abs_circleJet_le_dist_zero hi.le f y).trans hD)
      _ = (2 * D) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem centerChart_derivative_formula {L α : ℝ} (h : ℝ → HolderProfile L 10 α)
    {t z x : ℝ} {i : ℕ} (hi : 1 ≤ i) (hi₁₀ : i ≤ 10) (hρ : 0 < graphLift h t z) :
    iteratedDeriv i (centerChart (graphLift h) t z) x =
      (graphLift h t z) ^ (i - 1) * circleJet L i (h t).val
        (z + graphLift h t z * x) := by
  let ρ := graphLift h t z
  have hh : ContDiff ℝ i (graphLift h t) := (h t).property.1.of_le (by exact_mod_cast hi₁₀)
  have hhShift : ContDiff ℝ i (fun y => graphLift h t (z + y)) :=
    hh.comp (contDiff_const.add contDiff_id)
  have hAffine := congrFun (iteratedDeriv_comp_const_mul hhShift ρ) x
  change iteratedDeriv i (fun y => graphLift h t (z + ρ * y)) x =
    ρ ^ i * iteratedDeriv i (fun y => graphLift h t (z + y)) (ρ * x) at hAffine
  change iteratedDeriv i (fun y => graphLift h t (z + ρ * y) / ρ) x = _
  rw [iteratedDeriv_div_const, hAffine, iteratedDeriv_comp_const_add]
  have hpow : ρ ^ i = ρ ^ (i - 1) * ρ := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
  rw [hpow, mul_right_comm (ρ ^ (i - 1)) ρ, mul_div_cancel_right₀ _ hρ.ne']
  rfl

theorem continuous_centerChart_derivative {L α tb : ℝ}
    (h : ℝ → HolderProfile L 10 α) (hh : ContinuousOn h (Icc 0 tb))
    (hpos : ∀ t ∈ Icc 0 tb, ∀ z, 0 < graphLift h t z)
    {i : ℕ} (hi : 1 ≤ i) (hi₁₀ : i ≤ 10) :
    Continuous (fun p : (Icc (0 : ℝ) tb × ℝ) × UnitChart =>
      iteratedDeriv i (centerChart (graphLift h) p.1.1.1 p.1.2) p.2.1) := by
  let T := Icc (0 : ℝ) tb
  let g (p : T × ℝ) := graphLift h p.1.1 p.2
  have hH : Continuous (fun t : T => h t.1) := hh.domRestrict
  have hg : Continuous g := by
    have hLift : Continuous (fun p : HolderProfile L 10 α × ℝ => liftCircle L p.1.val p.2) := by
      simpa only [circleJet, iteratedDeriv_zero] using
        (continuous_circleJet (L := L) (α := α) (by norm_num : (0 : ℕ) ≤ 10))
    refine (hLift.comp ((hH.comp continuous_fst).prodMk continuous_snd)).congr ?_
    intro p
    rfl
  have hR := hg.comp (continuous_fst : Continuous (Prod.fst : (T × ℝ) × UnitChart → T × ℝ))
  have hArg : Continuous (fun p : (T × ℝ) × UnitChart => p.1.2 + g p.1 * p.2.1) :=
    (continuous_snd.comp continuous_fst).add (hR.mul (continuous_subtype_val.comp continuous_snd))
  have hJet := (continuous_circleJet (L := L) (α := α) hi₁₀).comp
    ((hH.comp (continuous_fst.comp continuous_fst)).prodMk hArg)
  refine ((hR.pow (i - 1)).mul hJet).congr ?_
  intro p
  exact (centerChart_derivative_formula h hi hi₁₀ (hpos _ p.1.1.2 _)).symm

theorem exists_centerChart_holder_bound {L α tb : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (htb : 0 ≤ tb) (h : ℝ → HolderProfile L 10 α) (hh : ContinuousOn h (Icc 0 tb))
    (hpos : ∀ t ∈ Icc 0 tb, ∀ z, 0 < graphLift h t z) {i : ℕ} (hi : 1 ≤ i) (hi₁₀ : i ≤ 10) :
    ∃ K ≥ (0 : ℝ), ∀ t ∈ Icc 0 tb, ∀ z x y : ℝ,
      |iteratedDeriv i (centerChart (graphLift h) t z) x -
        iteratedDeriv i (centerChart (graphLift h) t z) y| ≤ K * |x - y| ^ α := by
  have hDist : ContinuousOn (fun t => dist (h t) (zeroProfile L α)) (Icc 0 tb) :=
    continuous_dist.comp_continuousOn (hh.prodMk continuousOn_const)
  obtain ⟨tₘ, _, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) tb).Nonempty from ⟨0, le_rfl, htb⟩) hDist
  let D := dist (h tₘ) (zeroProfile L α)
  have hD₀ : 0 ≤ D := dist_nonneg
  refine ⟨D ^ (i - 1) * (2 * D) * D ^ α, by positivity, ?_⟩
  intro t ht z x y
  let ρ := graphLift h t z
  have hρ : 0 < ρ := hpos t ht z
  have hD : dist (h t) (zeroProfile L α) ≤ D := hMax ht
  have hρD : ρ ≤ D := by
    have he := (abs_circleJet_le_dist_zero (by norm_num : (0 : ℕ) ≤ 10) (h t) z).trans hD
    rw [circleJet, iteratedDeriv_zero] at he
    change |ρ| ≤ D at he
    rwa [abs_of_pos hρ] at he
  have hHolder (v w : ℝ) :
      |circleJet L i (h t).val v - circleJet L i (h t).val w| ≤ 2 * D * |v - w| ^ α := by
    rcases lt_or_eq_of_le hi₁₀ with hlt | rfl
    · exact lower_circleJet_holder hα hα₁ hlt (h t) hD v w
    · exact (top_circleJet_holder hα (h t) v w).trans
        (mul_le_mul_of_nonneg_right (hD.trans (by linarith)) (Real.rpow_nonneg (abs_nonneg _) _))
  rw [centerChart_derivative_formula h hi hi₁₀ hρ,
      centerChart_derivative_formula h hi hi₁₀ hρ, ← mul_sub, abs_mul,
      abs_of_nonneg (pow_nonneg hρ.le _)]
  change ρ ^ (i - 1) * |circleJet L i (h t).val (z + ρ * x) -
    circleJet L i (h t).val (z + ρ * y)| ≤ _
  calc
    _ ≤ D ^ (i - 1) * (2 * D * |(z + ρ * x) - (z + ρ * y)| ^ α) :=
      mul_le_mul (pow_le_pow_left₀ hρ.le hρD _) (hHolder _ _) (abs_nonneg _)
        (pow_nonneg hD₀ _)
    _ = D ^ (i - 1) * (2 * D * (ρ ^ α * |x - y| ^ α)) := by
      rw [show z + ρ * x - (z + ρ * y) = ρ * (x - y) by ring, abs_mul, abs_of_pos hρ,
        Real.mul_rpow hρ.le (abs_nonneg _)]
    _ ≤ D ^ (i - 1) * (2 * D * (D ^ α * |x - y| ^ α)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hρ.le hρD hα)
          (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)) (pow_nonneg hD₀ _)
    _ = _ := by ring

private theorem chartScore_periodic {L α : ℝ} (h : ℝ → HolderProfile L 10 α)
    (u : ℝ → ℝ → ℝ) (t : ℝ) (hu : Function.Periodic (u t) L) (i : ℕ) :
    Function.Periodic (fun z => chartScore h u t z i) L := by
  have hp : Function.Periodic (graphLift h t) L := liftCircle_periodic (h t).val
  have hChart (z : ℝ) : centerChart (graphLift h) t (z + L) = centerChart (graphLift h) t z := by
    funext x
    change graphLift h t (z + L + graphLift h t (z + L) * x) / graphLift h t (z + L) =
      graphLift h t (z + graphLift h t z * x) / graphLift h t z
    rw [hp z, show z + L + graphLift h t z * x = (z + graphLift h t z * x) + L by ring, hp]
  intro z
  simp only [chartScore, hu z, hChart z]

theorem continuousOn_centreScore {L α tb : ℝ} (hα : 0 < α) (hα₁ : α < 1) (htb : 0 ≤ tb)
    (h : ℝ → HolderProfile L 10 α) (u : ℝ → ℝ → ℝ) (hh : ContinuousOn h (Icc 0 tb))
    (hpos : ∀ t ∈ Icc 0 tb, ∀ z, 0 < graphLift h t z)
    (hu : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 tb ×ˢ univ))
    (huPos : ∀ t ∈ Icc 0 tb, ∀ z, 0 < u t z) :
    ContinuousOn (fun p : ℝ × CentreIndex L => centreScore h u p.1 p.2)
      (Icc 0 tb ×ˢ univ) := by
  let Time := Icc (0 : ℝ) tb
  let Space := Icc (0 : ℝ) L
  have hU : Continuous (fun p : Time × ℝ => u p.1.1 p.2) :=
    hu.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2, mem_univ _⟩)
  have hSingle (k : Fin 6) :
      Continuous (fun p : Time × ℝ => chartScore h u p.1.1 p.2 (5 + k.val)) := by
    have hk₀ : 1 ≤ 5 + k.val := by omega
    have hk₁ : 5 + k.val ≤ 10 := by omega
    obtain ⟨K, _, hK⟩ := exists_centerChart_holder_bound hα.le hα₁.le htb h hh hpos hk₀ hk₁
    have hNorm := continuous_holderNorm (div_nonneg hα.le (by norm_num)) (half_lt_self hα)
      (continuous_centerChart_derivative h hh hpos hk₀ hk₁)
      (fun (p : Time × ℝ) x y _ _ => hK p.1.1 p.1.2 p.2 x y)
    exact (hU.rpow_const (p := -(4 + α))
      (fun p => Or.inl (huPos p.1.1 p.1.2 p.2).ne')).mul hNorm
  have hC : Continuous (fun p : (Time × Space) × Fin 6 =>
      centreScore h u p.1.1.1 (p.1.2, p.2)) :=
    continuous_prod_of_discrete_right.mpr fun k =>
      (hSingle k).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  rw [continuousOn_iff_continuous_domRestrict]
  let Dom := Icc (0 : ℝ) tb ×ˢ (univ : Set (CentreIndex L))
  have hT : Continuous (fun p : Dom => (⟨p.1.1, p.2.1⟩ : Time)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  exact hC.comp ((hT.prodMk
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

theorem continuousOn_inductionQuantity {L α tb : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (htb : 0 ≤ tb) (h : ℝ → HolderProfile L 10 α) (u : ℝ → ℝ → ℝ)
    (hh : ContinuousOn h (Icc 0 tb)) (hpos : ∀ t ∈ Icc 0 tb, ∀ z, 0 < graphLift h t z)
    (hu : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 tb ×ˢ univ))
    (huPos : ∀ t ∈ Icc 0 tb, ∀ z, 0 < u t z) [Fact (0 < L)] :
    ContinuousOn (inductionQuantity h u) (Icc 0 tb) := by
  let : CompactSpace (Icc (0 : ℝ) L) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty (Icc (0 : ℝ) L) := ⟨⟨0, le_rfl, (Fact.out : 0 < L).le⟩⟩
  exact continuousOn_prefixSup (continuousOn_centreScore hα hα₁ htb h u hh hpos hu huPos)

private theorem chartScore_representative {L α t z : ℝ} [Fact (0 < L)]
    (h : ℝ → HolderProfile L 10 α) (u : ℝ → ℝ → ℝ) (hu : Function.Periodic (u t) L)
    {i : ℕ} (hi₅ : 5 ≤ i) (hi₁₀ : i ≤ 10) :
    ∃ p : CentreIndex L, chartScore h u t z i = centreScore h u t p := by
  let y := AddCircle.equivIco L 0 (z : AddCircle L)
  have hy : (y : ℝ) ∈ Icc 0 L := ⟨y.property.1, (by simpa only [zero_add] using y.property.2.le)⟩
  have hyz : ((y : ℝ) : AddCircle L) = (z : AddCircle L) := AddCircle.coe_equivIco
  let k : Fin 6 := ⟨i - 5, by omega⟩
  have hk : 5 + k.val = i := by dsimp [k]; omega
  refine ⟨(⟨(y : ℝ), hy⟩, k), ?_⟩
  simp only [centreScore, hk]
  rw [periodic_eq_of_circle_eq (chartScore_periodic h u t hu i) hyz.symm]

/-- The compact fundamental interval represents every centre on the lift. -/
theorem chartScore_le_inductionQuantity {L α tb T t z : ℝ} [Fact (0 < L)]
    (h : ℝ → HolderProfile L 10 α) (u : ℝ → ℝ → ℝ)
    (hScore : ContinuousOn (fun p : ℝ × CentreIndex L => centreScore h u p.1 p.2)
      (Icc 0 tb ×ˢ univ)) (hT : T ∈ Icc 0 tb) (ht : t ∈ Icc 0 T)
    (hu : Function.Periodic (u t) L) {i : ℕ} (hi₅ : 5 ≤ i) (hi₁₀ : i ≤ 10) :
    chartScore h u t z i ≤ inductionQuantity h u T := by
  let : CompactSpace (Icc (0 : ℝ) L) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨p, hp⟩ := chartScore_representative h u hu hi₅ hi₁₀ (z := z)
  rw [hp]
  exact le_prefixSup hScore hT ht p

theorem inductionQuantity_eq_sSup_lift {L α T : ℝ} [Fact (0 < L)]
    (h : ℝ → HolderProfile L 10 α) (u : ℝ → ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 T, Function.Periodic (u t) L) :
    inductionQuantity h u T =
      sSup {r | ∃ t ∈ Icc 0 T, ∃ z : ℝ, ∃ i : ℕ,
        5 ≤ i ∧ i ≤ 10 ∧ chartScore h u t z i = r} := by
  unfold inductionQuantity prefixSup
  congr 1
  ext r
  constructor
  · rintro ⟨t, ht, p, hp⟩
    refine ⟨t, ht, p.1.1, 5 + p.2.val, by omega, ?_, hp⟩
    have := p.2.isLt
    omega
  · rintro ⟨t, ht, z, i, hi₅, hi₁₀, hr⟩
    obtain ⟨p, hp⟩ := chartScore_representative h u (hu t ht) hi₅ hi₁₀ (z := z)
    exact ⟨t, ht, p, hp.symm.trans hr⟩

theorem exists_inductionQuantity_eq {L α tb T : ℝ} [Fact (0 < L)]
    (h : ℝ → HolderProfile L 10 α) (u : ℝ → ℝ → ℝ)
    (hScore : ContinuousOn (fun p : ℝ × CentreIndex L => centreScore h u p.1 p.2)
      (Icc 0 tb ×ˢ univ)) (hT : T ∈ Icc 0 tb) :
    ∃ t ∈ Icc 0 T, ∃ z : ℝ, ∃ i : ℕ,
      5 ≤ i ∧ i ≤ 10 ∧ inductionQuantity h u T = chartScore h u t z i := by
  let : CompactSpace (Icc (0 : ℝ) L) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty (Icc (0 : ℝ) L) := ⟨⟨0, le_rfl, (Fact.out : 0 < L).le⟩⟩
  obtain ⟨t, ht, p, hp⟩ := exists_prefixSup_eq hScore hT
  refine ⟨t, ht, p.1.1, 5 + p.2.val, by omega, ?_, hp⟩
  have := p.2.isLt
  omega

end DropFormation.Manuscript.S05.Theorem02InductionQuantity
