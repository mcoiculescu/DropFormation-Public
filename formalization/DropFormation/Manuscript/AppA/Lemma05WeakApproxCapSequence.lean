import DropFormation.Manuscript.AppA.Lemma05WeakApprox
import DropFormation.Manuscript.AppA.Lemma05CurvedApriori

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

open Filter Function MeasureTheory Metric Set TopologicalSpace
open DropFormation
open DropFormation.Manuscript.AppA.Lemma03AffineTransport
open DropFormation.Manuscript.AppA.Lemma03GraphChart
open DropFormation.Manuscript.AppA.Lemma03LocalMollify
open DropFormation.Manuscript.AppA.Lemma03LocalizedDensity
open DropFormation.Manuscript.AppA.Lemma03WeakClosure
open DropFormation.Manuscript.AppA.Lemma03WeakCutoff
open DropFormation.Manuscript.AppA.Lemma03WeakExtension
open DropFormation.Manuscript.AppA.Lemma03WeakUniqueness
open DropFormation.Manuscript.AppA.Lemma05CapCompact
open DropFormation.Manuscript.AppA.Lemma05CapDivergence
open DropFormation.Manuscript.AppA.Lemma05CapFirstKorn
open DropFormation.Manuscript.AppA.Lemma05CapHilbert
open DropFormation.Manuscript.AppA.Lemma05CapMixedSolve
open DropFormation.Manuscript.AppA.Lemma05ChartCovariance
open DropFormation.Manuscript.AppA.Lemma05ChartMixedOperator
open DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
open DropFormation.Manuscript.AppA.Lemma05CurvedFlattening
open DropFormation.Manuscript.AppA.Lemma05Hestenes
open DropFormation.Manuscript.AppA.Lemma05MixedInverse
open DropFormation.Manuscript.AppA.Lemma05NormalShear
open DropFormation.Manuscript.AppA.Lemma05ShiftedWeakForm
open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppA.Lemma05TubeCover
open DropFormation.Manuscript.AppC.Lemma02Stress
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

noncomputable section

/-- A recentered graph and its physical Stokes patch for one approximant. -/
def recenteredWallGraph (a : Transverse → ℝ) (w₀ : Transverse) :
    Transverse → ℝ := fun w => a (w + w₀) - a w₀

def recenteredWallPatch (a : Transverse → ℝ) (w₀ : Transverse) (s : ℝ) :
    Set Cartesian :=
  {y | y ∈ ball 0 s ∧ recenteredWallGraph a w₀ (Lemma05Statement.horizontal y) < y 2}

def recenteredWallUnshear (a : Transverse → ℝ) (w₀ : Transverse) :
    Cartesian → Cartesian := fun y => unshear a (y + normGraphPoint a w₀)

def recenteredWallShear (a : Transverse → ℝ) (w₀ : Transverse) (z₀ : Cartesian) :
    Cartesian → Cartesian := fun x => shear a (x + z₀) - normGraphPoint a w₀

def flatCapPatch (r : ℝ) : Set Cartesian :=
  Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r

/-- Exact smooth-cap solutions, with all regular representatives and
strong convergence expressed on one translated half-ball. The data fields
keep their flat-cap coordinates until the final unshearing. -/
structure NormalizedWallCapSequence
    (η β : ℝ) (k : ℕ) (R r_flat B : ℝ)
    (a : Transverse → ℝ) (w : Transverse)
    (u : Cartesian → Cartesian) (p : Cartesian → ℝ) where
  z₀ : Cartesian
  wall_height : z₀ 2 = 0
  wall_parameter : Lemma05NormalShear.horizontal z₀ = w
  δ : ℝ
  delta_pos : 0 < δ
  r_cap : ℝ
  r_cap_pos : 0 < r_cap
  r_core : ℝ
  r_core_pos : 0 < r_core
  core_wall_gap : r_core + r_cap / 16 < r_cap
  r_sm : ℝ
  r_sm_pos : 0 < r_sm
  r_sm_core : r_sm ≤ r_core
  r_est : ℝ
  r_est_pos : 0 < r_est
  r_est_lt : r_est < r_sm
  a_ext : Transverse → ℝ
  graph_regularity : ContDiff ℝ (max 2 (k + 1) : ℕ) a_ext
  graph_agree : EqOn a_ext a (closedBall w (2 * δ))
  a_n : ℕ → Transverse → ℝ
  graph_smooth : ∀ n, ContDiff ℝ ∞ (a_n n)
  graph_uniform : ∃ C ≥ 0, ∀ n, HolderData (ball (0 : Transverse) R) (a_n n) (max 2 (k + 1)) β C
  graph_convergence : ∀ m ≤ max 2 (k + 1),
    TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (a_n n))
      (iteratedFDeriv ℝ m a_ext) atTop (closedBall w δ)
  chart_fit : ∀ n y, y ∈ ball (0 : Cartesian) r_sm →
    ‖y‖ + |a_n n (Lemma05NormalShear.horizontal y + w) - a_n n w| < r_core
  b₁ : ContDiffBump (0 : ℝ)
  wall_lift_support : b₁.rOut < r_cap / 16
  ρ : Cartesian → ℝ
  shift_continuous : Continuous ρ
  shift_compact : HasCompactSupport ρ
  shift_zero_core : EqOn ρ 0 (ball z₀ r_core)
  u_raw : ℕ → CapVelocity (ball z₀ r_cap ∩ {z : Cartesian | 0 < z 2})
  p_raw : ℕ → Lemma02ZeroTrace.ScalarLp (ball z₀ r_cap ∩ {z : Cartesian | 0 < z 2})
  u_n : ℕ → Cartesian → Cartesian
  p_n : ℕ → Cartesian → ℝ
  grad_n : ℕ → Cartesian → Tensor
  velocity_representation : ∀ n, u_n n =
    velocityProjection (ball z₀ r_cap ∩ {z : Cartesian | 0 < z 2}) (u_raw n)
  pressure_representation : ∀ n, p_n n = p_raw n
  physical_gradient_representation : ∀ n y,
    grad_n n y = (operatorGradientProjection (ball z₀ r_cap ∩ {z : Cartesian | 0 < z 2})
      (u_raw n) (recenteredWallUnshear (a_n n) w y)).comp
      (fderiv ℝ (unshear (a_n n)) (y + normGraphPoint (a_n n) w))
  vol_force_n : ℕ → Cartesian → Cartesian
  flux_n : ℕ → Cartesian → Tensor
  div_n : ℕ → Cartesian → ℝ
  wall_n : ℕ → Transverse → Cartesian
  force_smooth : ∀ n, ContDiff ℝ ∞ (vol_force_n n)
  flux_smooth : ∀ n, ContDiff ℝ ∞ (flux_n n)
  div_smooth : ∀ n, ContDiff ℝ ∞ (div_n n)
  wall_smooth : ∀ n, ContDiff ℝ ∞ (wall_n n)
  raw_mixed_equation : ∀ᶠ n in atTop,
    CapMixedEquationWitness η z₀ r_cap (graph_smooth n) b₁ shift_continuous shift_compact
      (flux_n n) (vol_force_n n) (div_n n) (wall_n n) (u_raw n) (p_raw n)
  physical_weak :
    ∀ᶠ n in atTop,
      let a₁ := recenteredWallGraph (a_n n) w
      let Q := recenteredWallPatch (a_n n) w r_sm
      let T := recenteredWallUnshear (a_n n) w
      LocalWeakSolution η Q (ball 0 r_sm) (normWallPairing a₁ r_sm)
        (u_n n ∘ T) (grad_n n) (p_n n ∘ T) (vol_force_n n ∘ T) (flux_n n ∘ T) (div_n n ∘ T)
        (fun y => wall_n n (Lemma05Statement.horizontal y + w))
  flat_fits_physical : ∀ n,
    MapsTo (recenteredWallShear (a_n n) w z₀)
      (flatCapPatch r_flat) (recenteredWallPatch (a_n n) w r_est)
  flat_rep :
    ∀ᶠ n in atTop, ∃ ur : Cartesian → Cartesian, ∃ pr : Cartesian → ℝ,
      ur =ᵐ[volume.restrict (flatCapPatch r_flat)] (fun x => u_n n (x + z₀)) ∧
      pr =ᵐ[volume.restrict (flatCapPatch r_flat)] (fun x => p_n n (x + z₀)) ∧
      HolderData (flatCapPatch r_flat) ur (k + 1) β B ∧
      HolderData (flatCapPatch r_flat) pr k β B
  velocity_limit_memLp : MemLp (fun x => u (shear a_ext (x + z₀))) 2
    (volume.restrict (flatCapPatch r_flat))
  pressure_limit_memLp : MemLp (fun x => p (shear a_ext (x + z₀))) 2
    (volume.restrict (flatCapPatch r_flat))
  velocity_convergence :
    Tendsto (fun n => eLpNorm (fun x => u_n n (x + z₀) - u (shear a_ext (x + z₀))) 2
      (volume.restrict (flatCapPatch r_flat))) atTop (𝓝 0)
  pressure_convergence :
    Tendsto (fun n => eLpNorm (fun x => p_n n (x + z₀) - p (shear a_ext (x + z₀))) 2
      (volume.restrict (flatCapPatch r_flat))) atTop (𝓝 0)


/-- The smooth cap approximants are Cauchy in the full Hölder topology on
fixed inner patches in each data channel. The radii are uniform in the data
and boundary point. -/
def NormalizedLittleWallCapSequenceInput : Prop :=
  ∀ (η β : ℝ), 0 < η → 0 < β → β < 1 →
    ∀ (k : ℕ), 1 ≤ k → ∀ (r_mid R K : ℝ), 0 < r_mid → r_mid < R → 0 ≤ K →
      ∃ δ r_core r_flat K_ext : ℝ, 0 < δ ∧ 0 < r_core ∧ 0 < r_flat ∧ 0 ≤ K_ext ∧
        ∀ (a : Transverse → ℝ), HolderData (ball (0 : Transverse) R) a (max 2 (k + 1)) β K →
          LittleData (ball (0 : Transverse) R) a (max 2 (k + 1)) β →
          ∀ (u : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
            (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
            (b : Cartesian → Cartesian) (Bf BΦ Bd Bb : ℝ),
            let Q := {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05Statement.horizontal y) < y 2}
            LocalWeakSolution η Q (ball 0 R) (normWallPairing a R) u G p f Φ d b →
            ForceBound Q β f Bf k →
            HolderData Q Φ k β BΦ →
            HolderData Q d k β Bd →
            HolderData (normWallPatch a R) (b ∘ normGraphPoint a) k β Bb →
            ForceLittle Q β f k → LittleData Q Φ k β → LittleData Q d k β →
            LittleData (normWallPatch a R) (b ∘ normGraphPoint a) k β →
            ∀ w ∈ normWallPatch a R, normGraphPoint a w ∈ closedBall 0 r_mid →
              ∃ B : ℝ, 0 ≤ B ∧ ∃ S : NormalizedWallCapSequence η β k R r_flat B a w u p,
                S.δ = δ ∧ S.r_core = r_core ∧
                (∀ n, HolderData (ball (0 : Transverse) R) (S.a_n n) (max 2 (k + 1)) β K_ext) ∧
                (∃ C_Φ C_b : ℝ, 0 ≤ C_Φ ∧ 0 ≤ C_b ∧
                  (∀ n, HolderData (ball S.z₀ S.r_core) (S.flux_n n) k β C_Φ) ∧
                  (∀ n, HolderData (ball w S.r_cap) (S.wall_n n) k β C_b)) ∧
                ∀ n m : ℕ,
                  let ε : ℝ := 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)
                  let U := ball S.z₀ S.r_core ∩ Lemma05HalfSpaceTraction.halfSpace
                  HolderData (ball w δ) (fun x => S.a_n n x - S.a_n m x) (max 2 (k + 1)) β ε ∧
                  HolderData U (fun x => S.vol_force_n n x - S.vol_force_n m x) (k - 1) β ε ∧
                  HolderData U (fun x => S.flux_n n x - S.flux_n m x) k β ε ∧
                  HolderData U (fun x => S.div_n n x - S.div_n m x) k β ε ∧
                  HolderData (ball w S.r_cap) (fun x => S.wall_n n x - S.wall_n m x) k β ε

/-- Little Hölder graph data give little Hölder jets for both ambient normal
shears, on any ball with the matching horizontal projection. -/
theorem littleData_normalShears_on_ball
    {a : Transverse → ℝ} {z₀ : Cartesian} {r β : ℝ} {k : ℕ}
    (hr : 0 < r) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (ha : LittleData (ball (Lemma05NormalShear.horizontal z₀) r) a k β) :
    LittleData (ball z₀ r) (shear a) k β ∧
    LittleData (ball z₀ r) (unshear a) k β := by
  let w₀ := Lemma05NormalShear.horizontal z₀
  let a_shift : Transverse → ℝ := fun w => a (w₀ + w)
  have hShiftSub : ball (0 : Transverse) r ⊆
      Lemma05CurvedFlattening.translatePreimage w₀ (ball w₀ r) := by
    intro w hw
    exact (show w₀ + w ∈ ball w₀ r from by simpa [mem_ball, dist_eq_norm] using hw)
  have ha_shift : LittleData (ball (0 : Transverse) r) a_shift k β :=
    Lemma05CurvedFlattening.littleData_restrict isOpen_ball hShiftSub
      (Lemma05CurvedFlattening.littleData_translate w₀ ha)
  let L : Cartesian →L[ℝ] Transverse := Lemma05NormalShear.horizontal
  have hLnorm : ‖L‖ ≤ 1 := Lemma05CurvedFlattening.norm_horizontalCLM_le
  have hLBall : MapsTo L (ball (0 : Cartesian) r) (ball (0 : Transverse) r) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx ⊢
    exact ((L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hLnorm)).trans_lt hx
  have hLCl : MapsTo L (closure (ball (0 : Cartesian) r)) (closure (ball (0 : Transverse) r)) := by
    intro x hx
    rw [closure_ball _ hr.ne', mem_closedBall_zero_iff] at hx ⊢
    exact ((L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hLnorm)).trans hx
  have hNormalL : LittleData (ball (0 : Cartesian) r) (a_shift ∘ L) k β :=
    Lemma05CurvedFlattening.littleData_compLinear L hLnorm hβ₀ hLBall hLCl ha_shift
  let N : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis 2)
  let f : Cartesian → Cartesian := fun x => x + z₀
  have hf_cd : ContDiff ℝ ∞ f := contDiff_id.add contDiff_const
  obtain ⟨A, _, J, M, H, hJ, hS⟩ :=
    holderData_of_contDiff (E := Cartesian) (F := Cartesian) isOpen_ball isBounded_ball
      (convex_ball (0 : Cartesian) r) hf_cd (k + 1) hβ₀ hβ₁.le
  have hf : LittleData (ball (0 : Cartesian) r) f k β :=
    ⟨closedPatchJetsOfLe J (Nat.le_succ k),
      Lemma05CurvedFlattening.littleTop_of_lt_convex (convex_ball 0 r) J hβ₀ hβ₁
        (B := A) ⟨M, H, hJ, hS⟩ (Nat.lt_succ_self k)⟩
  have hN : LittleData (ball (0 : Cartesian) r) (fun x => N (a_shift (L x))) k β :=
    Lemma05CurvedFlattening.littleData_compCLM N hNormalL
  have hArg (x : Cartesian) : w₀ + L (x - z₀) = Lemma05NormalShear.horizontal x := by
    change Lemma05NormalShear.horizontal z₀ + Lemma05NormalShear.horizontal (x - z₀) = _
    rw [map_sub, add_comm, sub_add_cancel]
  constructor
  · refine Lemma05CurvedFlattening.littleData_congr (fun x _ => ?_)
      (Lemma05CurvedFlattening.littleData_translateSub_ball z₀ hr
        (Lemma05CurvedFlattening.littleData_add hf hN))
    change (x - z₀ + z₀) + (a (w₀ + L (x - z₀))) • axis 2 = shear a x
    rw [hArg, sub_add_cancel]
    rfl
  · refine Lemma05CurvedFlattening.littleData_congr (fun x _ => ?_)
      (Lemma05CurvedFlattening.littleData_translateSub_ball z₀ hr
        (Lemma05CurvedFlattening.littleData_sub hf hN))
    change (x - z₀ + z₀) - (a (w₀ + L (x - z₀))) • axis 2 = unshear a x
    rw [hArg, sub_add_cancel]
    rfl

end

end DropFormation.Manuscript.AppA.Lemma05WeakApprox
