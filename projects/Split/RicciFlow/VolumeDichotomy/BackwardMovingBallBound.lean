import RicciFlow.VolumeDichotomy.BackwardMovingBallMoment
import RicciFlow.VolumeDichotomy.MovingBallSlabIntegrability

/-! # The backward reduction with only its uniform integral estimate left open

Time integrability on the negative-time ordinary-ball slab is a consequence
of shrinker self-similarity and compact forward-slab integrability. The bound
below is the remaining geometric/approximation input, rather than a theorem
claiming to prove the Bamler comparison.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The backward ordinary-ball moment is time integrable on every required
closed old slab. This derives integrability, rather than incorporating it
into the remaining uniform approximation estimate. -/
theorem backwardMovingBall_integrableOn_slab
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) (hε1 : ε < 1) :
    IntegrableOn
      (fun s => openBallCurvatureMoment (scalarCanonicalMetric hn s) p (Real.sqrt q) ε)
      (Icc (1 - q) 0) volume := by
  let h := 1 - 1/q
  have hh : h < 1 := sub_lt_self 1 (one_div_pos.mpr hq)
  have hscale : backwardMovingBallScale h = q := by
    simp [backwardMovingBallScale, h, one_div]
  have hi := canonical_moving_ball_integrableOn_slab hn hdim p hp hh hε hε1
  have hb := (backwardMovingBall_spacetime_rebase hn hdim p hp hh ε).1.mpr hi
  simpa only [backwardMovingBallStart, hscale] using hb

/-- The sole remaining bound in this reduction. One constant works for every
backward scale, on ordinary balls and at the same potential minimum.
P*-ball containment and the approximation/Bamler inequality remain open. -/
def BackwardMovingBallIntegralBoundStatement
    (hn : normalizedGradientRicciSoliton g f) (p : M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ q : ℝ, 1 ≤ q →
    (∫ s in Icc (1 - q) 0,
      openBallCurvatureMoment (scalarCanonicalMetric hn s) p (Real.sqrt q) ε) ≤ C * q ^ (1 + ε)

/-- The actual shrinker supplies the integrability half of the backward
contract; the caller provides only the unresolved uniform integral bound. -/
theorem backwardMovingBallMoment_of_integral_bound
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    (hbound : BackwardMovingBallIntegralBoundStatement hn p) :
    BackwardMovingBallMomentStatement hn p := by
  intro ε hε hε1
  obtain ⟨C, hC⟩ := hbound ε hε hε1
  refine ⟨C, fun q hq => ⟨?_, hC q hq⟩⟩
  exact backwardMovingBall_integrableOn_slab hn hdim p hp
    (lt_of_lt_of_le zero_lt_one hq) hε hε1

/-- The uniform backward integral bound yields the forward moving-ball
contract, including its independently derived integrability. -/
theorem canonicalMovingBallMoment_of_backward_integral_bound
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    (hbound : BackwardMovingBallIntegralBoundStatement hn p) :
    CanonicalMovingBallMomentStatement hn p :=
  canonicalMovingBallMoment_of_backward hn hdim p hp
    (backwardMovingBallMoment_of_integral_bound hn hdim p hp hbound)

/-- A bound-only backward input now suffices for the full Li–Wang moment
statement; self-similarity and all integrability passages are supplied. -/
theorem liWangBallMoment_of_backward_integral_bound
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    (hbound : BackwardMovingBallIntegralBoundStatement hn p) : LiWangBallMomentStatement g f :=
  liWangBallMoment_of_backward_moving_balls hn hdim p hp
    (backwardMovingBallMoment_of_integral_bound hn hdim p hp hbound)

end RicciFlow.VolumeDichotomy
