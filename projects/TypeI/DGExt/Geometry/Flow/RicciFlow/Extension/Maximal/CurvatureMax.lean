module

public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.MaximalTime
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity

/-!
# Spatial maximum of the full Riemann curvature norm along a maximal Ricci flow

This file defines `curvatureNormAt g0 t x = |Rm_{g(t)}|(x)` (full `(0,4)`-tensor norm) and
`curvatureMax g0 t = K_g(t) = max_M |Rm_{g(t)}|`, proves attainment on nonempty compact manifolds,
and proves unboundedness at a finite maximal time in dimension three, formalizing
`paper/generic-type-i.tex`, Section 1, lines 53–58 and line 418.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]

/-- The pointwise norm `|Rm|` of the Riemann curvature tensor of the maximal flow at time `t`
(manuscript line 418: the full tensor norm, i.e. the square root of the sum of squares of the
components of the `(0,4)`-tensor in an orthonormal frame).  This is the square root of DG's
`curvatureNormSq` applied to `metricRm04` of the maximal-flow metric. -/
noncomputable def curvatureNormAt (g0 : SmoothRiemannianMetric I M) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt
    (Tensor0SBundle.normSq0S (I := I) (maximalFlowMetric (I := I) (M := M) g0 t) x 4
      (metricRm04 (I := I) (M := M) (maximalFlowMetric (I := I) (M := M) g0 t) x))

/-- The maximum `K_g(t) = max_M |Rm_{g(t)}|` over the compact manifold `M` (manuscript lines
53-58).  It is defined as the supremum of the range of `curvatureNormAt`; for nonempty `M` it is
attained by `curvatureMax_attained`. -/
noncomputable def curvatureMax (g0 : SmoothRiemannianMetric I M) (t : ℝ) : ℝ :=
  sSup (Set.range (curvatureNormAt (I := I) (M := M) g0 t))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] in
/-- The pointwise curvature norm is nonnegative. -/
theorem curvatureNormAt_nonneg (g0 : SmoothRiemannianMetric I M) (t : ℝ) (x : M) :
    0 ≤ curvatureNormAt (I := I) (M := M) g0 t x :=
  Real.sqrt_nonneg _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] in
/-- The pointwise curvature norm is continuous in the space variable. -/
theorem continuous_curvatureNormAt (g0 : SmoothRiemannianMetric I M) (t : ℝ) :
    Continuous (curvatureNormAt (I := I) (M := M) g0 t) := by
  unfold curvatureNormAt
  exact Real.continuous_sqrt.comp
    (Tensor0SBundle.normSq0S_cont (I := I) (M := M)
      (maximalFlowMetric (I := I) (M := M) g0 t)
      (metricRm04 (I := I) (M := M) (maximalFlowMetric (I := I) (M := M) g0 t)))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] in
/-- `K_g(t)` is nonnegative. -/
theorem curvatureMax_nonneg (g0 : SmoothRiemannianMetric I M) (t : ℝ) :
    0 ≤ curvatureMax (I := I) (M := M) g0 t := by
  unfold curvatureMax
  exact Real.sSup_nonneg (s := Set.range (curvatureNormAt (I := I) (M := M) g0 t))
    fun _ hy => by
    rcases hy with ⟨x, rfl⟩
    exact curvatureNormAt_nonneg (I := I) (M := M) g0 t x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
/-- For nonempty `M`, the maximum `K_g(t)` is attained and bounds every pointwise norm. -/
theorem curvatureMax_attained [Nonempty M] (g0 : SmoothRiemannianMetric I M) (t : ℝ) :
    ∃ x : M, curvatureMax (I := I) (M := M) g0 t =
        curvatureNormAt (I := I) (M := M) g0 t x ∧
      ∀ y : M, curvatureNormAt (I := I) (M := M) g0 t y ≤
        curvatureMax (I := I) (M := M) g0 t := by
  obtain ⟨x, _hx, hsup, hle⟩ :=
    isCompact_univ.exists_sSup_image_eq_and_ge (s := Set.univ) (Set.univ_nonempty)
      (continuous_curvatureNormAt (I := I) (M := M) g0 t).continuousOn
  have hrange : curvatureNormAt (I := I) (M := M) g0 t '' (Set.univ : Set M) =
      Set.range (curvatureNormAt (I := I) (M := M) g0 t) := Set.image_univ
  refine ⟨x, ?_, ?_⟩
  · simpa [curvatureMax, hrange] using hsup
  · intro y
    exact (hle y (Set.mem_univ y)).trans_eq (by simpa [curvatureMax, hrange] using hsup.symm)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
/-- Every pointwise curvature norm is bounded above by `K_g(t)`. -/
theorem curvatureNormAt_le_curvatureMax [Nonempty M]
    (g0 : SmoothRiemannianMetric I M) (t : ℝ) (x : M) :
    curvatureNormAt (I := I) (M := M) g0 t x ≤
      curvatureMax (I := I) (M := M) g0 t := by
  obtain ⟨_y, _hy, hle⟩ := curvatureMax_attained (I := I) (M := M) g0 t
  exact hle x

omit [SigmaCompactSpace M] in
/-- On the domain of the maximal flow, the pointwise curvature norm agrees with that of any
`FlowTo` starting at `g0` and living beyond `t`. -/
theorem curvatureNormAt_eq_flow (g0 : SmoothRiemannianMetric I M) {T t : ℝ}
    (F : FlowTo (I := I) (M := M) g0 T) (ht0 : 0 ≤ t) (htT : t < T) (x : M) :
    curvatureNormAt (I := I) (M := M) g0 t x =
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) (F.S.family.metric t) x 4
          (metricRm04 (I := I) (M := M) (F.S.family.metric t) x)) := by
  unfold curvatureNormAt
  rw [maximalFlowMetric_eq_flow (I := I) (M := M) g0 F ht0 htT]

omit [SigmaCompactSpace M] in
/-- On the domain of the maximal flow, `K_g(t)` agrees with the maximum of `|Rm|` of any
`FlowTo` starting at `g0` and living beyond `t`. -/
theorem curvatureMax_eq_flow (g0 : SmoothRiemannianMetric I M) {T t : ℝ}
    (F : FlowTo (I := I) (M := M) g0 T) (ht0 : 0 ≤ t) (htT : t < T) :
    curvatureMax (I := I) (M := M) g0 t =
      sSup (Set.range fun x : M =>
        Real.sqrt
          (Tensor0SBundle.normSq0S (I := I) (F.S.family.metric t) x 4
            (metricRm04 (I := I) (M := M) (F.S.family.metric t) x))) := by
  unfold curvatureMax
  congr 1
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (curvatureNormAt_eq_flow (I := I) (M := M) g0 F ht0 htT x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, curvatureNormAt_eq_flow (I := I) (M := M) g0 F ht0 htT x⟩

omit [SigmaCompactSpace M] in
/-- In dimension three, if the maximal time is finite, `K_g(t) = max_M |Rm_{g(t)}|` is
unbounded on `[0, maximalTime g0)`.  This is DG's `rmUnbounded_of_maximal` transported from
the squared norm to its square root. -/
theorem curvatureMax_unbounded_of_maximalTime_lt_top [Nonempty M]
    (g0 : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (hfin : maximalTime (I := I) (M := M) g0 < ⊤) :
    ∀ K : ℝ, ∃ t : ℝ,
      0 ≤ t ∧ t < (maximalTime (I := I) (M := M) g0).toReal ∧
        K < curvatureMax (I := I) (M := M) g0 t := by
  obtain ⟨P, hmax⟩ :=
    exists_flowTo_at_maximalTime_of_lt_top (I := I) (M := M) g0 hfin
  have hRm : Rm04RealizesSolutionConnectionOn (I := I) P.S P.S.base.rm04 :=
    rm04Realizes_metric (I := I) P.S
  have hunb : Rm04NormSqUnboundedAt (I := I) P.S P.S.base.rm04 :=
    rmUnbounded_of_maximal (I := I) hdim P.isSolution hmax hRm
  intro K
  by_cases hK : K < 0
  · refine ⟨0, le_rfl, P.time_pos, ?_⟩
    exact lt_of_lt_of_le hK (curvatureMax_nonneg (I := I) (M := M) g0 0)
  · rcases hunb (K ^ 2) with ⟨t, x, ht0, htT, hK2⟩
    have hK2' : K ^ 2 <
        Tensor0SBundle.normSq0S (I := I) (P.S.family.metric t) x 4
          (metricRm04 (I := I) (M := M) (P.S.family.metric t) x) := by
      simpa [curvatureNormSq, SolutionOn.family, SolutionFamily.rm04] using hK2
    have hsqrt : K <
        Real.sqrt
          (Tensor0SBundle.normSq0S (I := I) (P.S.family.metric t) x 4
            (metricRm04 (I := I) (M := M) (P.S.family.metric t) x)) :=
      Real.lt_sqrt_of_sq_lt hK2'
    refine ⟨t, ht0, htT, lt_of_lt_of_le hsqrt ?_⟩
    rw [← curvatureNormAt_eq_flow (I := I) (M := M) g0 P ht0 htT x]
    exact curvatureNormAt_le_curvatureMax (I := I) (M := M) g0 t x

end DifferentialGeometry.RicciFlow
