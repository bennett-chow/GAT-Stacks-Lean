import RicciFlow.VolumeDichotomy.CanonicalMovingBallMoment

/-! # Moving the forward canonical slab into the original negative-time window

A forward endpoint h < 1 determines q = (1-h)⁻¹ and old starting time 1-q.
The fixed spatial canonical identification fixes the same potential minimum.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The expansion factor that moves the forward endpoint to old time zero. -/
def backwardMovingBallScale (h : ℝ) : ℝ := (1 - h)⁻¹

/-- Old initial time of the reidentified canonical slab. -/
def backwardMovingBallStart (h : ℝ) : ℝ := 1 - backwardMovingBallScale h

theorem backwardMovingBallScale_pos {h : ℝ} (hh : h < 1) :
    0 < backwardMovingBallScale h := inv_pos.mpr (sub_pos.mpr hh)

theorem one_le_backwardMovingBallScale {h : ℝ} (h0 : 0 ≤ h) (hh : h < 1) :
    1 ≤ backwardMovingBallScale h := by
  rw [backwardMovingBallScale, inv_eq_one_div]
  exact (le_div_iff₀ (sub_pos.mpr hh)).mpr (by linarith)

theorem backwardMovingBallStart_nonpos {h : ℝ} (h0 : 0 ≤ h) (hh : h < 1) :
    backwardMovingBallStart h ≤ 0 := sub_nonpos.mpr (one_le_backwardMovingBallScale h0 hh)

theorem backwardMovingBallStart_lt_one {h : ℝ} (hh : h < 1) :
    backwardMovingBallStart h < 1 := by
  have := backwardMovingBallScale_pos hh
  unfold backwardMovingBallStart
  linarith

theorem backwardMovingBall_endpoint {h : ℝ} (hh : h < 1) :
    backwardMovingBallStart h + backwardMovingBallScale h * h = 0 := by
  unfold backwardMovingBallStart backwardMovingBallScale
  field_simp [(sub_pos.mpr hh).ne']
  ring

/-- Every forward slab time is represented at a nonpositive old model time. -/
theorem backwardMovingBall_time_mem {h t : ℝ} (hh : h < 1) (ht : t ∈ Icc 0 h) :
    backwardMovingBallStart h + backwardMovingBallScale h * t ∈
      Icc (backwardMovingBallStart h) 0 := by
  have hq := backwardMovingBallScale_pos hh
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hq.le ht.1)
  · calc
      _ ≤ backwardMovingBallStart h + backwardMovingBallScale h * h :=
        by linarith [mul_le_mul_of_nonneg_left ht.2 hq.le]
      _ = 0 := backwardMovingBall_endpoint hh

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- Exact metric identity with an arbitrary positive backward expansion factor. -/
theorem backwardMovingBall_metric_rebase (hn : normalizedGradientRicciSoliton g f)
    {q t : ℝ} (hq : 0 < q) (ht : t < 1) :
    scalarCanonicalMetric hn (1 - q + q * t) = scaleMetric q hq
      (Diffeomorph.pullbackMetric (scalarCanonicalMetric hn t)
        (canonicalPoleDiffeomorph hn (1 - q))) := by
  have ha : 1 - q < 1 := by linarith
  have hm := scalarCanonicalMetric_rebase hn (a := 1 - q) (b := t) ha ht
  simpa only [sub_sub_cancel] using hm

/-- The ordinary old ball has radius sqrt q, and its curvature mass is exactly
q^ε times the new unit-ball mass. The center remains the chosen minimum. -/
theorem backwardMovingBall_curvature_moment_rebase
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    {q t : ℝ} (hq : 0 < q) (ht : t < 1) (ε : ℝ) :
    openBallCurvatureMoment (scalarCanonicalMetric hn (1 - q + q * t)) p (Real.sqrt q) ε =
      q ^ ε * openBallCurvatureMoment (scalarCanonicalMetric hn t) p 1 ε := by
  rw [backwardMovingBall_metric_rebase hn hq ht]
  calc
    _ = openBallCurvatureMoment
        (scaleMetric q hq (Diffeomorph.pullbackMetric (scalarCanonicalMetric hn t)
          (canonicalPoleDiffeomorph hn (1 - q)))) p (Real.sqrt q * 1) ε := by rw [mul_one]
    _ = q ^ ε * openBallCurvatureMoment
        (Diffeomorph.pullbackMetric (scalarCanonicalMetric hn t)
          (canonicalPoleDiffeomorph hn (1 - q))) p 1 ε :=
      openBallCurvatureMoment_scale_four _ hdim q hq p 1 ε
    _ = _ := by
      rw [openBallCurvatureMoment_pullback, canonicalPoleDiffeomorph_fixes_minimum hn p hp]

/-- The endpoint-dependent factor identifies the entire forward slab with an
old nonpositive-time slab, with the precise curvature-power scaling. -/
theorem backwardMovingBall_curvature_moment_on_slab
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    {h t : ℝ} (hh : h < 1) (ht : t ∈ Icc 0 h) (ε : ℝ) :
    openBallCurvatureMoment
      (scalarCanonicalMetric hn (backwardMovingBallStart h + backwardMovingBallScale h * t))
      p (Real.sqrt (backwardMovingBallScale h)) ε =
      (backwardMovingBallScale h) ^ ε * 
        openBallCurvatureMoment (scalarCanonicalMetric hn t) p 1 ε :=
  backwardMovingBall_curvature_moment_rebase hn hdim p hp
    (backwardMovingBallScale_pos hh) (ht.2.trans_lt hh) ε

end RicciFlow.VolumeDichotomy
