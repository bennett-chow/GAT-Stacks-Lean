import RicciFlow.VolumeDichotomy.BackwardMovingBallRebase
import RicciFlow.VolumeDichotomy.MovingBallMomentTransfer
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! # From backward ordinary moving balls to the full canonical forward estimate

The unresolved source estimate is on the original nonpositive model times.
Both time integrability and its scale-independent forward bound are transported
by the exact affine time identification and curvature-mass identity.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The positive affine time change preserves integrability and supplies the
additional q factor in a backward-to-forward spacetime curvature moment. -/
theorem backwardMovingBall_time_substitution (u v : ℝ → ℝ)
    {q a h : ℝ} (hq : 0 < q) (hend : a + q * h = 0) (ε : ℝ)
    (hrel : ∀ t ∈ Icc 0 h, v (a + q * t) = q ^ ε * u t) :
    (IntegrableOn v (Icc a 0) volume ↔ IntegrableOn u (Icc 0 h) volume) ∧
      (∫ s in Icc a 0, v s) = q ^ (1 + ε) * ∫ t in Icc 0 h, u t := by
  let T := fun t : ℝ => a + q * t
  have himage : T '' Icc 0 h = Icc a 0 := by
    have hh := image_affine_Icc' hq a 0 h
    have hfunc : T = fun t => q * t + a := by funext t; dsimp [T]; ring
    rw [hfunc, hh]
    have hend' : q * h + a = 0 := by linarith [hend]
    simpa only [mul_zero, zero_add] using congrArg (fun b => Icc a b) hend'
  have hder (t : ℝ) (_ht : t ∈ Icc 0 h) :
      HasDerivWithinAt T q (Icc 0 h) t := by
    simpa only [T, mul_one, id_eq] using
      (((hasDerivAt_id t).const_mul q).const_add a).hasDerivWithinAt
  have hinj : InjOn T (Icc 0 h) := by
    intro t _ s _ he
    exact mul_left_cancel₀ hq.ne' (add_left_cancel he)
  have he : (fun t => |q| • v (T t)) =ᵐ[volume.restrict (Icc 0 h)]
      (fun t => q ^ (1 + ε) * u t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    rw [show T t = a + q * t by rfl, hrel t ht, abs_of_pos hq, smul_eq_mul,
      Real.rpow_add hq, Real.rpow_one]
    ring
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Icc hder hinj v
  have hj := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hder hinj v
  rw [himage] at hi hj
  have hp : 0 < q ^ (1 + ε) := Real.rpow_pos_of_pos hq _
  constructor
  · refine hi.trans ?_
    constructor
    · intro hv
      exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hp.ne') u).mp (hv.congr he)
    · intro hu
      exact (hu.const_mul (q ^ (1 + ε))).congr he.symm
  · exact hj.trans ((integral_congr_ae he).trans (integral_const_mul (q ^ (1 + ε)) u))

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The remaining ordinary-ball spacetime estimate on the original model's
nonpositive times. One constant works for all q ≥ 1. This does not assert a
P*-ball inclusion or supply a Bamler/approximation inequality. -/
def BackwardMovingBallMomentStatement (hn : normalizedGradientRicciSoliton g f) (p : M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ q : ℝ, 1 ≤ q →
    let v := fun s => openBallCurvatureMoment (scalarCanonicalMetric hn s) p (Real.sqrt q) ε
    IntegrableOn v (Icc (1 - q) 0) volume ∧
      (∫ s in Icc (1 - q) 0, v s) ≤ C * q ^ (1 + ε)

/-- Exact backward-to-forward spacetime normalization for the actual ordinary
metric balls, together with equivalence of time integrability. -/
theorem backwardMovingBall_spacetime_rebase
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p) {h : ℝ} (hh : h < 1) (ε : ℝ) :
    let q := backwardMovingBallScale h
    let a := backwardMovingBallStart h
    let u := fun t => openBallCurvatureMoment (scalarCanonicalMetric hn t) p 1 ε
    let v := fun s => openBallCurvatureMoment (scalarCanonicalMetric hn s) p (Real.sqrt q) ε
    (IntegrableOn v (Icc a 0) volume ↔ IntegrableOn u (Icc 0 h) volume) ∧
      (∫ s in Icc a 0, v s) = q ^ (1 + ε) * ∫ t in Icc 0 h, u t := by
  intro q a u v
  exact backwardMovingBall_time_substitution u v (backwardMovingBallScale_pos hh)
    (backwardMovingBall_endpoint hh) ε
    (fun t ht => backwardMovingBall_curvature_moment_on_slab hn hdim p hp hh ht ε)

/-- The backward estimate supplies exactly the forward moving-ball contract,
with integrability on each closed forward slab and the same uniform constant. -/
theorem canonicalMovingBallMoment_of_backward
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    (hback : BackwardMovingBallMomentStatement hn p) :
    CanonicalMovingBallMomentStatement hn p := by
  intro ε hε hε1
  obtain ⟨C, hC⟩ := hback ε hε hε1
  refine ⟨C, ?_⟩
  intro h h0 hh
  let q := backwardMovingBallScale h
  let a := backwardMovingBallStart h
  let u := fun t => openBallCurvatureMoment (scalarCanonicalMetric hn t) p 1 ε
  let v := fun s => openBallCurvatureMoment (scalarCanonicalMetric hn s) p (Real.sqrt q) ε
  have hq : 0 < q := backwardMovingBallScale_pos hh
  have hq1 : 1 ≤ q := one_le_backwardMovingBallScale h0 hh
  have hend : a + q * h = 0 := backwardMovingBall_endpoint hh
  have hrel t (ht : t ∈ Icc 0 h) : v (a + q * t) = q ^ ε * u t :=
    backwardMovingBall_curvature_moment_on_slab hn hdim p hp hh ht ε
  have hs := backwardMovingBall_time_substitution u v hq hend ε hrel
  obtain ⟨hv, hb⟩ := hC q hq1
  change IntegrableOn v (Icc a 0) volume at hv
  change (∫ s in Icc a 0, v s) ≤ C * q ^ (1 + ε) at hb
  refine ⟨hs.1.mp hv, ?_⟩
  rw [hs.2] at hb
  have hpos : 0 < q ^ (1 + ε) := Real.rpow_pos_of_pos hq _
  nlinarith [hpos]

/-- The backward-only ordinary-ball estimate gives the published Li–Wang
ball-moment contract at the same potential minimum. The existing radial
transfer also supplies the spatial integrability in that contract. -/
theorem liWangBallMoment_of_backward_moving_balls
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    (hback : BackwardMovingBallMomentStatement hn p) : LiWangBallMomentStatement g f :=
  liWangBallMoment_of_canonical_moving_balls hn hdim p hp
    (canonicalMovingBallMoment_of_backward hn hdim p hp hback)

end RicciFlow.VolumeDichotomy
