module

public import GenericTypeI.Statements.Appendices
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
public import DifferentialGeometry.Analysis.Calculus.Derivative.ClippedReciprocal
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Appendix A: the reciprocal running maximum of scalar curvature

This file audits `prop:record-lipschitz` of `paper/generic-type-i.tex`
(lines 27115--27234).  The statement-layer definitions are imported from
`GenericTypeI.Statements.Appendices`.

The file proves unconditionally the scalar-curvature facts (attainment of the spatial maximum,
monotonicity of the running maximum, and positivity of the shifted denominator from the scalar
minimum principle), the pointwise bound `R <= 9 |Rm|`, the Type I direction `not_limit`, and the
real-algebra core of the Hamilton--Ivey comparison.  It also proves conditional ODE and
smooth-dependence assembly steps: the time Lipschitz bound from a derivative bound, and the
regular-slab parameter Lipschitz bound from pointwise Lipschitz dependence of the spatial
maxima.

The literal statement is not proved here.  `SmoothMetricFamily` only controls the metric
coefficients pointwise in the parameter and does not give smooth dependence of the maximal flow;
the missing analytic inputs are the maximum-principle derivative bound for the running maximum,
the smooth-dependence estimate together with the zero extension across singular times, and the
Hamilton--Ivey comparison `RmScalarComparison`.  No fixed statement is claimed: the remaining
analytic hypotheses are recorded in the report.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Filter Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Topology ENNReal Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-! ## Unconditional scalar-curvature facts -/

omit [CompactSpace M] [ConnectedSpace M] in
/-- The scalar curvature `x ↦ R(g)(x)` is continuous on a compact manifold. -/
theorem continuous_scalarCurvatureAt
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    Continuous (scalarCurvatureAt (M := M) g) := by
  change Continuous (fun x : M =>
    metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g x)
  exact (metricScalar_smooth (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g).continuous

omit [ConnectedSpace M] in
/-- On a nonempty compact manifold the spatial maximum `max_M R(g)` is attained and bounds all
pointwise values. -/
theorem exists_scalarCurvatureAt_eq_scalarMax [Nonempty M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    ∃ x : M, scalarMax (M := M) g = scalarCurvatureAt (M := M) g x ∧
      ∀ y : M, scalarCurvatureAt (M := M) g y ≤ scalarMax (M := M) g := by
  obtain ⟨x, _hx, hsup, hle⟩ :=
    isCompact_univ.exists_sSup_image_eq_and_ge (s := Set.univ) (Set.univ_nonempty)
      (continuous_scalarCurvatureAt (M := M) g).continuousOn
  have hrange : scalarCurvatureAt (M := M) g '' (Set.univ : Set M) =
      Set.range (scalarCurvatureAt (M := M) g) := Set.image_univ
  refine ⟨x, ?_, ?_⟩
  · simpa [scalarMax, hrange] using hsup
  · intro y
    exact (hle y (Set.mem_univ y)).trans_eq
      (by simpa [scalarMax, hrange] using hsup.symm)

omit [ConnectedSpace M] in
/-- Every pointwise scalar curvature is bounded above by the spatial maximum. -/
theorem scalarCurvatureAt_le_scalarMax [Nonempty M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (x : M) :
    scalarCurvatureAt (M := M) g x ≤ scalarMax (M := M) g := by
  obtain ⟨_y, _hy, hle⟩ := exists_scalarCurvatureAt_eq_scalarMax (M := M) g
  exact hle x

omit [ConnectedSpace M] in
/-- The spatial maximum is an upper bound for the whole range of scalar curvature. -/
theorem scalarMax_upper_bound [Nonempty M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    ∀ y ∈ Set.range (scalarCurvatureAt (M := M) g),
      y ≤ scalarMax (M := M) g := by
  rintro _ ⟨x, rfl⟩
  exact scalarCurvatureAt_le_scalarMax (M := M) g x

omit [ConnectedSpace M] in
/-- The range of scalar curvature is bounded above. -/
theorem bddAbove_range_scalarCurvatureAt [Nonempty M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    BddAbove (Set.range (scalarCurvatureAt (M := M) g)) :=
  ⟨scalarMax (M := M) g, scalarMax_upper_bound (M := M) g⟩

omit [ConnectedSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The running maximum at time zero is the spatial maximum of the initial metric. -/
@[simp] theorem runningScalarMax_zero
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) :
    runningScalarMax (M := M) g p 0 = scalarMax (M := M) (g p) := by
  unfold runningScalarMax
  simp [maximalFlowMetric_zero]

omit [ConnectedSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] in
/-- The shifted reciprocal at time zero. -/
@[simp] theorem recordD_zero (ρ : ℝ)
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) :
    recordD (M := M) ρ g p 0 = (ρ + scalarMax (M := M) (g p))⁻¹ := by
  simp [recordD]

omit [CompactSpace M] [ConnectedSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] in
/-- Before the first singular time the zero extension agrees with `d`. -/
theorem recordDExt_eq_recordD_of_lt (ρ : ℝ)
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) {t : ℝ}
    (ht : ENNReal.ofReal t < maximalTime (M := M) (g p)) :
    recordDExt (M := M) ρ g p t = recordD (M := M) ρ g p t := by
  unfold recordDExt
  rw [ite_eq_left ht]

omit [CompactSpace M] [ConnectedSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] in
/-- At and after the first singular time the zero extension vanishes. -/
theorem recordDExt_eq_zero_of_maximalTime_le (ρ : ℝ)
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) {t : ℝ}
    (ht : maximalTime (M := M) (g p) ≤ ENNReal.ofReal t) :
    recordDExt (M := M) ρ g p t = 0 := by
  unfold recordDExt
  rw [ite_eq_right (not_lt.mpr ht)]

omit [ConnectedSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] in
/-- At time zero the zero extension is the shifted reciprocal of the initial spatial maximum. -/
@[simp] theorem recordDExt_zero (ρ : ℝ)
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) :
    recordDExt (M := M) ρ g p 0 = (ρ + scalarMax (M := M) (g p))⁻¹ := by
  have hpos : ENNReal.ofReal (0 : ℝ) < maximalTime (M := M) (g p) := by
    simpa using maximalTime_pos (M := M) (g p)
  rw [recordDExt_eq_recordD_of_lt (M := M) ρ g p hpos]
  simp [recordD]

omit [CompactSpace M] [ConnectedSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] in
/-- The shifted reciprocal is positive when its denominator is positive. -/
theorem recordD_pos (ρ : ℝ)
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) {t : ℝ}
    (h : 0 < ρ + runningScalarMax (M := M) g p t) :
    0 < recordD (M := M) ρ g p t := by
  unfold recordD
  exact inv_pos.mpr h

omit [CompactSpace M] [ConnectedSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] in
/-- The shifted reciprocal is nonnegative when its denominator is positive. -/
theorem recordD_nonneg (ρ : ℝ)
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) {t : ℝ}
    (h : 0 < ρ + runningScalarMax (M := M) g p t) :
    0 ≤ recordD (M := M) ρ g p t :=
  (recordD_pos (M := M) ρ g p h).le

/-! ## Boundedness and monotonicity of the running maximum on regular slabs -/

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- On a compact regular slab the running maximum is bounded above.  The bound is obtained from
the joint continuity of the scalar curvature of a `FlowTo` that lives beyond the slab. -/
theorem exists_runningScalarMax_bound
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) {t : ℝ}
    (ht : ENNReal.ofReal t < maximalTime (M := M) (g p)) :
    ∃ B : ℝ, ∀ u ∈ Set.Icc 0 t,
      scalarMax (M := M) (maximalFlowMetric (M := M) (g p) u) ≤ B := by
  let F : FlowTo (M := M) (g p) (flowEndAfter (M := M) (g p) ht) :=
    flowAfter (M := M) (g p) ht
  have hT : t < flowEndAfter (M := M) (g p) ht := flowEndAfter_gt (M := M) (g p) ht
  have hsub : Set.Icc 0 t ×ˢ (Set.univ : Set M) ⊆
      (RealTimeInterval.closedOpen 0 (flowEndAfter (M := M) (g p) ht) F.time_pos).carrier
        ×ˢ (Set.univ : Set M) := by
    intro q hq
    exact ⟨⟨hq.1.1, lt_of_le_of_lt hq.1.2 hT⟩, trivial⟩
  have hcont : ContinuousOn (fun q : ℝ × M => F.S.scalar q.1 q.2)
      ((RealTimeInterval.closedOpen 0 (flowEndAfter (M := M) (g p) ht) F.time_pos).carrier
        ×ˢ (Set.univ : Set M)) := F.isSolution.scalarCont
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hcont.mono hsub)
  refine ⟨B, ?_⟩
  intro u hu
  have huF : u < flowEndAfter (M := M) (g p) ht := lt_of_le_of_lt hu.2 hT
  have hmetric : maximalFlowMetric (M := M) (g p) u = F.S.family.metric u :=
    maximalFlowMetric_eq_flow (M := M) (g p) F hu.1 huF
  rw [hmetric]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hx := hB (u, x) ⟨⟨hu.1, hu.2⟩, trivial⟩
  rw [Real.norm_eq_abs] at hx
  have hscalar : F.S.scalar u x = scalarCurvatureAt (M := M) (F.S.family.metric u) x := rfl
  rw [← hscalar]
  exact (le_abs_self _).trans hx

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The running maximum is monotone on any interval ending before the first singular time. -/
theorem runningScalarMax_mono
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t)
    (ht : ENNReal.ofReal t < maximalTime (M := M) (g p)) :
    runningScalarMax (M := M) g p s ≤ runningScalarMax (M := M) g p t := by
  obtain ⟨B, hB⟩ := exists_runningScalarMax_bound (M := M) g p (t := t) ht
  have hbdd : BddAbove ((fun u => scalarMax (M := M) (maximalFlowMetric (M := M) (g p) u)) ''
      Set.Icc 0 t) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hB u hu
  have hne : (Set.Icc (0 : ℝ) s).Nonempty := Set.nonempty_Icc.mpr hs0
  unfold runningScalarMax
  refine csSup_le_csSup hbdd (hne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, ⟨hu.1, hu.2.trans hst⟩, rfl⟩

/-! ## The scalar minimum principle and positivity of the shifted denominator -/

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- A positive continuous function on a compact manifold has a positive minimum. -/
theorem exists_pos_le_add_scalarCurvature
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) (ρ : ℝ)
    (hρ : ∀ x : M, 0 < ρ + scalarCurvatureAt (M := M) (g p) x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : M, c ≤ ρ + scalarCurvatureAt (M := M) (g p) x := by
  have hcont : Continuous (fun x : M => ρ + scalarCurvatureAt (M := M) (g p) x) :=
    continuous_const.add (continuous_scalarCurvatureAt (M := M) (g p))
  obtain ⟨x₀, _hx₀, hmin⟩ :=
    isCompact_univ.exists_isMinOn (Set.univ_nonempty) hcont.continuousOn
  exact ⟨ρ + scalarCurvatureAt (M := M) (g p) x₀, hρ x₀,
    fun x => hmin (Set.mem_univ x)⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The scalar minimum principle preserves a common positive lower bound for `ρ + R` along
every maximal Ricci flow.  This is the maximum-principle step of the proof of
`prop:record-lipschitz` (`paper/generic-type-i.tex`, line 27140). -/
theorem shifted_scalar_positive_along_maximalFlow
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) (ρ : ℝ)
    (hρ : ∀ x : M, 0 < ρ + scalarCurvatureAt (M := M) (g p) x)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < maximalTime (M := M) (g p)) (x : M) :
    0 < ρ + scalarCurvatureAt (M := M) (maximalFlowMetric (M := M) (g p) t) x := by
  obtain ⟨c, hcpos, hc⟩ := exists_pos_le_add_scalarCurvature (M := M) g p ρ hρ
  rcases ht0.eq_or_lt with ht0eq | ht0pos
  · subst t
    simpa using hρ x
  let F : FlowTo (M := M) (g p) (flowEndAfter (M := M) (g p) ht) :=
    flowAfter (M := M) (g p) ht
  have hT : t < flowEndAfter (M := M) (g p) ht := flowEndAfter_gt (M := M) (g p) ht
  have hcomplete : RiemannianMetricComplete (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (F.S.base.metric 0) := by
    rw [show F.S.base.metric 0 = g p from F.start]
    exact RiemannianMetricComplete.of_compact (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g p)
  have hsub : Set.Icc 0 t ×ˢ (Set.univ : Set M) ⊆
      (RealTimeInterval.closedOpen 0 (flowEndAfter (M := M) (g p) ht) F.time_pos).carrier
        ×ˢ (Set.univ : Set M) := by
    intro q hq
    exact ⟨⟨hq.1.1, lt_of_le_of_lt hq.1.2 hT⟩, trivial⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (F.isSolution.continuousOn_riemannNorm.mono hsub)
  have hcurv : ∀ u ∈ Set.Icc 0 t, ∀ y : M,
      Real.sqrt (Tensor0SBundle.normSq0S (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (F.S.base.metric u) y 4 (F.S.base.rm04 u y)) ≤ K := by
    intro u hu y
    have h := hK (u, y) ⟨hu, trivial⟩
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hslab : Set.Icc 0 t ⊆
      (RealTimeInterval.closedOpen 0 (flowEndAfter (M := M) (g p) ht) F.time_pos).carrier :=
    fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 hT⟩
  have hreg : Set.Ioc 0 t ⊆
      (RealTimeInterval.closedOpen 0 (flowEndAfter (M := M) (g p) ht) F.time_pos).regular :=
    fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 hT⟩
  have h0 : ∀ y : M, c - ρ ≤ F.S.scalar 0 y := by
    intro y
    have hy := hc y
    change c - ρ ≤ metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (F.S.base.metric 0) y
    rw [show F.S.base.metric 0 = g p from F.start]
    have hy' : c - ρ ≤ scalarCurvatureAt (M := M) (g p) y := by linarith
    simpa [scalarCurvatureAt] using hy'
  have hmain := le_scalar_of_initial_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
    F.S F.isSolution ht0pos hslab hreg hcomplete hcurv h0 t ⟨ht0, le_rfl⟩ x
  have hmetric : maximalFlowMetric (M := M) (g p) t = F.S.family.metric t :=
    maximalFlowMetric_eq_flow (M := M) (g p) F ht0 hT
  rw [hmetric]
  change 0 < ρ + F.S.scalar t x
  linarith

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The shifted running scalar maximum is positive up to the first singular time. -/
theorem shifted_runningScalarMax_pos
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) (ρ : ℝ)
    (hρ : ∀ x : M, 0 < ρ + scalarCurvatureAt (M := M) (g p) x)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < maximalTime (M := M) (g p)) :
    0 < ρ + runningScalarMax (M := M) g p t := by
  obtain ⟨B, hB⟩ := exists_runningScalarMax_bound (M := M) g p ht
  have hbdd : BddAbove ((fun u => scalarMax (M := M) (maximalFlowMetric (M := M) (g p) u)) ''
      Set.Icc 0 t) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hB u hu
  have hmem : scalarMax (M := M) (maximalFlowMetric (M := M) (g p) t) ∈
      (fun u => scalarMax (M := M) (maximalFlowMetric (M := M) (g p) u)) '' Set.Icc 0 t :=
    ⟨t, ⟨ht0, le_rfl⟩, rfl⟩
  have hle : scalarMax (M := M) (maximalFlowMetric (M := M) (g p) t) ≤
      runningScalarMax (M := M) g p t := le_csSup hbdd hmem
  have hR := scalarCurvatureAt_le_scalarMax (M := M)
    (maximalFlowMetric (M := M) (g p) t) (Classical.choice (inferInstance : Nonempty M))
  have hpos := shifted_scalar_positive_along_maximalFlow (M := M) g p ρ hρ ht0 ht
    (Classical.choice (inferInstance : Nonempty M))
  linarith


/-! ## Pointwise comparison of scalar curvature and the curvature maximum -/

omit [CompactSpace M] [ConnectedSpace M] in
/-- In dimension three, `R <= 9 |Rm|` pointwise. -/
theorem scalarCurvatureAt_le_nine_curvatureNormAt
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {t : ℝ} (x : M) :
    scalarCurvatureAt (M := M) (maximalFlowMetric (M := M) g t) x ≤
      9 * curvatureNormAt (M := M) g t x := by
  have h := scalar_abs_le_rm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
    (maximalFlowMetric (M := M) g t) x
  have hdim : Module.finrank ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  rw [hdim] at h
  norm_num at h
  calc scalarCurvatureAt (M := M) (maximalFlowMetric (M := M) g t) x
      ≤ |scalarCurvatureAt (M := M) (maximalFlowMetric (M := M) g t) x| := le_abs_self _
    _ ≤ 9 * Real.sqrt (Tensor0SBundle.normSq0S (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (maximalFlowMetric (M := M) g t) x 4
          (metricRm04 (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
            (maximalFlowMetric (M := M) g t) x)) := h
    _ = 9 * curvatureNormAt (M := M) g t x := by rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- In dimension three, `R <= 9 K_g(t)` pointwise, where `K_g(t) = max_M |Rm|`. -/
theorem scalarCurvatureAt_le_nine_curvatureMax
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) {t : ℝ}
    (x : M) :
    scalarCurvatureAt (M := M) (maximalFlowMetric (M := M) (g p) t) x ≤
      9 * curvatureMax (M := M) (g p) t := by
  refine (scalarCurvatureAt_le_nine_curvatureNormAt (M := M) (g p) (t := t) x).trans ?_
  exact mul_le_mul_of_nonneg_left
    (curvatureNormAt_le_curvatureMax (M := M) (g p) t x) (by norm_num)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- On a compact regular slab the curvature maximum is bounded above. -/
theorem exists_curvatureMax_bound
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < maximalTime (M := M) (g p)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Icc 0 t, curvatureMax (M := M) (g p) u ≤ B := by
  let F : FlowTo (M := M) (g p) (flowEndAfter (M := M) (g p) ht) :=
    flowAfter (M := M) (g p) ht
  have hT : t < flowEndAfter (M := M) (g p) ht := flowEndAfter_gt (M := M) (g p) ht
  have hsub : Set.Icc 0 t ×ˢ (Set.univ : Set M) ⊆
      (RealTimeInterval.closedOpen 0 (flowEndAfter (M := M) (g p) ht) F.time_pos).carrier
        ×ˢ (Set.univ : Set M) := by
    intro q hq
    exact ⟨⟨hq.1.1, lt_of_le_of_lt hq.1.2 hT⟩, trivial⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (F.isSolution.continuousOn_riemannNorm.mono hsub)
  have hBnonneg : 0 ≤ B := by
    have h := hB (0, Classical.choice (inferInstance : Nonempty M))
      ⟨⟨le_rfl, ht0⟩, trivial⟩
    exact (norm_nonneg _).trans h
  refine ⟨B, hBnonneg, ?_⟩
  intro u hu
  have huF : u < flowEndAfter (M := M) (g p) ht := lt_of_le_of_lt hu.2 hT
  have hmetric : maximalFlowMetric (M := M) (g p) u = F.S.family.metric u :=
    maximalFlowMetric_eq_flow (M := M) (g p) F hu.1 huF
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  rw [curvatureNormAt_eq_flow (M := M) (g p) F hu.1 huF x]
  have hx := hB (u, x) ⟨⟨hu.1, hu.2⟩, trivial⟩
  rw [Real.norm_eq_abs] at hx
  exact (le_abs_self _).trans hx


/-! ## The Type II criterion -/

/-- The sequential form of `liminf_{t ↑ T} d(p,t)/(T-t) = 0` used in
`prop:record-lipschitz` (`paper/generic-type-i.tex`, lines 27129--27135). -/
def RecordLimitZero (ρ : ℝ)
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < (maximalTime (M := M) (g p)).toReal →
    ∃ t ∈ Set.Ioo ((maximalTime (M := M) (g p)).toReal - δ)
      ((maximalTime (M := M) (g p)).toReal),
      recordDExt (M := M) ρ g p t / ((maximalTime (M := M) (g p)).toReal - t) < ε

/-- The Hamilton--Ivey comparison used in the proof: on every regular slab the full curvature
maximum is bounded by a constant times the shifted running scalar maximum. -/
def RmScalarComparison (ρ : ℝ)
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (K : Set P) : Prop :=
  ∀ p ∈ K, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
    t < (maximalTime (M := M) (g p)).toReal →
      curvatureMax (M := M) (g p) t ≤ C * (ρ + runningScalarMax (M := M) g p t)

omit [CompactSpace M] [ConnectedSpace M] in
/-- A finite maximal time written in `ℝ`. -/
theorem ofReal_lt_maximalTime_iff_toReal
    {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    (hfin : maximalTime (M := M) g < ⊤) {t : ℝ} (ht0 : 0 ≤ t) :
    ENNReal.ofReal t < maximalTime (M := M) g ↔ t < (maximalTime (M := M) g).toReal :=
  ENNReal.ofReal_lt_iff_lt_toReal ht0 hfin.ne

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- A Type I bound gives an upper bound for the running scalar maximum in terms of `T - t`. -/
theorem exists_runningScalarMax_typeI_bound
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P)
    (hI : HasTypeISingularity (M := M) (g p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      t < (maximalTime (M := M) (g p)).toReal →
        runningScalarMax (M := M) g p t ≤
          9 * (C / ((maximalTime (M := M) (g p)).toReal - t)) := by
  obtain ⟨hfin, C, hC⟩ := hI
  have hTpos : 0 < (maximalTime (M := M) (g p)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (maximalTime_pos (M := M) (g p))) hfin.ne
  have hCnonneg : 0 ≤ C := by
    have h0 := hC 0 le_rfl hTpos
    have hK := curvatureMax_nonneg (M := M) (g p) 0
    nlinarith [mul_nonneg hTpos.le hK]
  refine ⟨C, hCnonneg, fun t ht0 ht => ?_⟩
  have hden : 0 < (maximalTime (M := M) (g p)).toReal - t := sub_pos.mpr ht
  have hof : ENNReal.ofReal t < maximalTime (M := M) (g p) :=
    (ofReal_lt_maximalTime_iff_toReal (M := M) hfin ht0).mpr ht
  have hupper : ∀ u ∈ Set.Icc 0 t,
      scalarMax (M := M) (maximalFlowMetric (M := M) (g p) u) ≤
        9 * (C / ((maximalTime (M := M) (g p)).toReal - t)) := by
    intro u hu
    have huT : u < (maximalTime (M := M) (g p)).toReal := lt_of_le_of_lt hu.2 ht
    have hKbound : curvatureMax (M := M) (g p) u ≤
        C / ((maximalTime (M := M) (g p)).toReal - u) := by
      rw [le_div_iff₀ (sub_pos.mpr huT)]
      have h := hC u hu.1 huT
      calc curvatureMax (M := M) (g p) u *
            ((maximalTime (M := M) (g p)).toReal - u) =
            ((maximalTime (M := M) (g p)).toReal - u) * curvatureMax (M := M) (g p) u := by
              ring
        _ ≤ C := h
    have hKle : C / ((maximalTime (M := M) (g p)).toReal - u) ≤
        C / ((maximalTime (M := M) (g p)).toReal - t) :=
      div_le_div_of_nonneg_left hCnonneg hden (by linarith [hu.2])
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact (scalarCurvatureAt_le_nine_curvatureMax (M := M) g p (t := u) x).trans
      (mul_le_mul_of_nonneg_left (hKbound.trans hKle) (show (0:ℝ) ≤ 9 by norm_num))
  have hne : (Set.Icc (0 : ℝ) t).Nonempty := Set.nonempty_Icc.mpr ht0
  unfold runningScalarMax
  exact csSup_le (hne.image _) (by
    rintro _ ⟨u, hu, rfl⟩
    exact hupper u hu)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- A Type I singularity contradicts the vanishing of `d(p,t)/(T-t)`.  This direction only uses
`R <= 9 |Rm|` and is unconditional. -/
theorem not_recordLimitZero_of_hasTypeI
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ0 : ∀ x : M, 0 < ρ + scalarCurvatureAt (M := M) (g p) x)
    (hI : HasTypeISingularity (M := M) (g p)) :
    ¬ RecordLimitZero (M := M) ρ g p := by
  have hfin : maximalTime (M := M) (g p) < ⊤ := hI.1
  obtain ⟨C, hCnonneg, hbound⟩ :=
    exists_runningScalarMax_typeI_bound (M := M) g p hI
  have hTpos : 0 < (maximalTime (M := M) (g p)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (maximalTime_pos (M := M) (g p))) hfin.ne
  let B : ℝ := (maximalTime (M := M) (g p)).toReal * ρ + 9 * C
  have hBpos : 0 < B := by
    dsimp [B]
    nlinarith [mul_pos hTpos hρ, mul_nonneg (by norm_num : (0:ℝ) ≤ 9) hCnonneg]
  have hratio : ∀ t : ℝ, 0 ≤ t → t < (maximalTime (M := M) (g p)).toReal →
      1 / B ≤ recordD (M := M) ρ g p t /
        ((maximalTime (M := M) (g p)).toReal - t) := by
    intro t ht0 ht
    have hden : 0 < (maximalTime (M := M) (g p)).toReal - t := sub_pos.mpr ht
    have hof : ENNReal.ofReal t < maximalTime (M := M) (g p) :=
      (ofReal_lt_maximalTime_iff_toReal (M := M) hfin ht0).mpr ht
    have hH := hbound t ht0 ht
    have hHpos : 0 < ρ + runningScalarMax (M := M) g p t :=
      shifted_runningScalarMax_pos (M := M) g p ρ hρ0 ht0 hof
    have hden2 : 0 < ρ + 9 * (C / ((maximalTime (M := M) (g p)).toReal - t)) := by
      have hnonneg : 0 ≤ 9 * C / ((maximalTime (M := M) (g p)).toReal - t) :=
        div_nonneg (by positivity) hden.le
      linarith
    have hinv : (ρ + 9 * (C / ((maximalTime (M := M) (g p)).toReal - t)))⁻¹ ≤
        (ρ + runningScalarMax (M := M) g p t)⁻¹ :=
      (inv_le_inv₀ hden2 hHpos).mpr (by linarith)
    have hdiv := div_le_div_of_nonneg_right hinv hden.le
    have hEq : (ρ + 9 * (C / ((maximalTime (M := M) (g p)).toReal - t)))⁻¹ /
        ((maximalTime (M := M) (g p)).toReal - t) =
        1 / (((maximalTime (M := M) (g p)).toReal - t) * ρ + 9 * C) := by
      field_simp [ne_of_gt hden, ne_of_gt hden2]
    have hleB : ((maximalTime (M := M) (g p)).toReal - t) * ρ + 9 * C ≤ B := by
      dsimp [B]
      nlinarith [mul_le_mul_of_nonneg_left
        (show (maximalTime (M := M) (g p)).toReal - t ≤
          (maximalTime (M := M) (g p)).toReal by linarith) hρ.le]
    have hdenB : 0 < ((maximalTime (M := M) (g p)).toReal - t) * ρ + 9 * C := by
      nlinarith [mul_pos hden hρ, mul_nonneg (by norm_num : (0:ℝ) ≤ 9) hCnonneg]
    have hone : 1 / B ≤
        1 / (((maximalTime (M := M) (g p)).toReal - t) * ρ + 9 * C) :=
      one_div_le_one_div_of_le hdenB hleB
    rw [recordD]
    exact hone.trans (hEq ▸ hdiv)
  intro hlim
  have hdelta : 0 < (maximalTime (M := M) (g p)).toReal / 2 := by positivity
  have hdeltalt : (maximalTime (M := M) (g p)).toReal / 2 <
      (maximalTime (M := M) (g p)).toReal := by linarith
  obtain ⟨t, ht, hlt⟩ := hlim (1 / (2 * B)) (by positivity) _ hdelta hdeltalt
  have ht0 : 0 ≤ t := by
    have : 0 < (maximalTime (M := M) (g p)).toReal - (maximalTime (M := M) (g p)).toReal / 2 := by
      linarith
    linarith [ht.1]
  have htT : t < (maximalTime (M := M) (g p)).toReal := ht.2
  have hlow := hratio t ht0 htT
  have hof : ENNReal.ofReal t < maximalTime (M := M) (g p) :=
    (ofReal_lt_maximalTime_iff_toReal (M := M) hfin ht0).mpr htT
  have hdEq : recordDExt (M := M) ρ g p t = recordD (M := M) ρ g p t :=
    recordDExt_eq_recordD_of_lt (M := M) ρ g p hof
  rw [hdEq] at hlt
  have hsmall : 1 / (2 * B) < 1 / B := by
    rw [one_div, one_div]
    exact (inv_lt_inv₀ (by positivity) hBpos).mpr (by linarith)
  exact (not_lt_of_ge hlow) (hlt.trans hsmall)


omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The Hamilton--Ivey comparison turns a Type II singularity into the vanishing of
`d(p,t)/(T-t)`. -/
theorem recordLimitZero_of_hasTypeII
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) (ρ : ℝ)
    (hρ0 : ∀ x : M, 0 < ρ + scalarCurvatureAt (M := M) (g p) x)
    (hcmp : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      t < (maximalTime (M := M) (g p)).toReal →
        curvatureMax (M := M) (g p) t ≤
          C * (ρ + runningScalarMax (M := M) g p t))
    (hII : HasTypeIISingularity (M := M) (g p)) :
    RecordLimitZero (M := M) ρ g p := by
  obtain ⟨C, hCnonneg, hC⟩ := hcmp
  have hfin : maximalTime (M := M) (g p) < ⊤ := hII.1
  have hTpos : 0 < (maximalTime (M := M) (g p)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (maximalTime_pos (M := M) (g p))) hfin.ne
  have hCpos : 0 < C := by
    by_contra hnot
    have hCzero : C = 0 := le_antisymm (le_of_not_gt hnot) hCnonneg
    obtain ⟨t, ht0, htT, hgt⟩ := hII.2 0
    have hK := hC t ht0 htT
    have hKnonneg := curvatureMax_nonneg (M := M) (g p) t
    rw [hCzero] at hK
    simp only [zero_mul] at hK
    have hKzero : curvatureMax (M := M) (g p) t = 0 := le_antisymm hK hKnonneg
    rw [hKzero, mul_zero] at hgt
    exact lt_irrefl 0 hgt
  intro ε hε δ hδ hδT
  have hTsub : 0 < (maximalTime (M := M) (g p)).toReal - δ := sub_pos.mpr hδT
  have hofδ : ENNReal.ofReal ((maximalTime (M := M) (g p)).toReal - δ) <
      maximalTime (M := M) (g p) :=
    (ofReal_lt_maximalTime_iff_toReal (M := M) hfin hTsub.le).mpr (by linarith)
  obtain ⟨B, hBnonneg, hB⟩ :=
    exists_curvatureMax_bound (M := M) g p (t := (maximalTime (M := M) (g p)).toReal - δ)
      hTsub.le hofδ
  let C₀ : ℝ := max ((maximalTime (M := M) (g p)).toReal * B) (C / ε) + 1
  obtain ⟨t, ht0, htT, hgt⟩ := hII.2 C₀
  have hclose : (maximalTime (M := M) (g p)).toReal - δ < t := by
    by_contra hle
    have htle : t ≤ (maximalTime (M := M) (g p)).toReal - δ := le_of_not_gt hle
    have hKleB : curvatureMax (M := M) (g p) t ≤ B := hB t ⟨ht0, htle⟩
    have hTt : (maximalTime (M := M) (g p)).toReal - t ≤
        (maximalTime (M := M) (g p)).toReal := by linarith
    have hTB : ((maximalTime (M := M) (g p)).toReal - t) * curvatureMax (M := M) (g p) t ≤
        (maximalTime (M := M) (g p)).toReal * B :=
      mul_le_mul hTt hKleB (curvatureMax_nonneg (M := M) (g p) t) hTpos.le
    have hbase : (maximalTime (M := M) (g p)).toReal * B < C₀ := by
      dsimp [C₀]
      linarith [le_max_left ((maximalTime (M := M) (g p)).toReal * B) (C / ε)]
    linarith
  have hof : ENNReal.ofReal t < maximalTime (M := M) (g p) :=
    (ofReal_lt_maximalTime_iff_toReal (M := M) hfin ht0).mpr htT
  have hHpos : 0 < ρ + runningScalarMax (M := M) g p t :=
    shifted_runningScalarMax_pos (M := M) g p ρ hρ0 ht0 hof
  have hKcmp := hC t ht0 htT
  have hCeps : C / ε < ((maximalTime (M := M) (g p)).toReal - t) *
      curvatureMax (M := M) (g p) t := by
    have hbase : C / ε < C₀ := by
      dsimp [C₀]
      have hle : C / ε ≤ max ((maximalTime (M := M) (g p)).toReal * B) (C / ε) :=
        le_max_right _ _
      linarith
    exact hbase.trans hgt
  have hmul : C / ε < ((maximalTime (M := M) (g p)).toReal - t) * C *
      (ρ + runningScalarMax (M := M) g p t) := by
    have hnonneg : 0 ≤ (maximalTime (M := M) (g p)).toReal - t := by linarith
    calc C / ε < ((maximalTime (M := M) (g p)).toReal - t) *
          curvatureMax (M := M) (g p) t := hCeps
      _ ≤ ((maximalTime (M := M) (g p)).toReal - t) *
          (C * (ρ + runningScalarMax (M := M) g p t)) :=
            mul_le_mul_of_nonneg_left hKcmp hnonneg
      _ = ((maximalTime (M := M) (g p)).toReal - t) * C *
          (ρ + runningScalarMax (M := M) g p t) := by ring
  have hlarge : 1 / ε < ((maximalTime (M := M) (g p)).toReal - t) *
      (ρ + runningScalarMax (M := M) g p t) := by
    have hden : 0 < ((maximalTime (M := M) (g p)).toReal - t) *
        (ρ + runningScalarMax (M := M) g p t) :=
      mul_pos (by linarith) hHpos
    have hmul' : C * (1 / ε) < C *
        (((maximalTime (M := M) (g p)).toReal - t) *
          (ρ + runningScalarMax (M := M) g p t)) := by
      calc C * (1 / ε) = C / ε := by ring
        _ < ((maximalTime (M := M) (g p)).toReal - t) * C *
            (ρ + runningScalarMax (M := M) g p t) := hmul
        _ = C * (((maximalTime (M := M) (g p)).toReal - t) *
            (ρ + runningScalarMax (M := M) g p t)) := by ring
    exact (mul_lt_mul_iff_of_pos_left hCpos).mp hmul'
  have hratio : recordDExt (M := M) ρ g p t /
      ((maximalTime (M := M) (g p)).toReal - t) < ε := by
    rw [recordDExt_eq_recordD_of_lt (M := M) ρ g p hof]
    unfold recordD
    have hden : 0 < ((maximalTime (M := M) (g p)).toReal - t) *
        (ρ + runningScalarMax (M := M) g p t) :=
      mul_pos (by linarith) hHpos
    rw [div_eq_mul_inv]
    rw [← mul_inv]
    rw [mul_comm]
    have hlarge' : ε⁻¹ < ((maximalTime (M := M) (g p)).toReal - t) *
        (ρ + runningScalarMax (M := M) g p t) := by
      simpa [one_div] using hlarge
    exact (inv_lt_comm₀ hε hden).mp hlarge'
  exact ⟨t, ⟨hclose, htT⟩, hratio⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The Type II criterion of `prop:record-lipschitz` (`paper/generic-type-i.tex`,
lines 27129--27135), conditional on the Hamilton--Ivey comparison. -/
theorem hasTypeII_iff_recordLimitZero
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ0 : ∀ x : M, 0 < ρ + scalarCurvatureAt (M := M) (g p) x)
    (hcmp : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      t < (maximalTime (M := M) (g p)).toReal →
        curvatureMax (M := M) (g p) t ≤
          C * (ρ + runningScalarMax (M := M) g p t))
    (hfin : maximalTime (M := M) (g p) < ⊤) :
    HasTypeIISingularity (M := M) (g p) ↔ RecordLimitZero (M := M) ρ g p := by
  constructor
  · intro hII
    exact recordLimitZero_of_hasTypeII (M := M) g p ρ hρ0 hcmp hII
  · intro hlim
    have hnotI : ¬ HasTypeISingularity (M := M) (g p) := fun hI =>
      not_recordLimitZero_of_hasTypeI (M := M) g p ρ hρ hρ0 hI hlim
    exact (hasTypeII_iff_not_hasTypeI (M := M) (g p) hfin).mpr hnotI


omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Pointwise Lipschitz dependence of the spatial maximum at every time of a regular slab
implies Lipschitz dependence of the running maximum.  This is a genuine smooth-dependence
input (not the Lipschitz continuity of the final reciprocal). -/
theorem abs_runningScalarMax_sub_le_of_scalarMax
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p q : P) {t L : ℝ}
    (h : ∀ u ∈ Set.Icc 0 t,
      |scalarMax (M := M) (maximalFlowMetric (M := M) (g p) u) -
        scalarMax (M := M) (maximalFlowMetric (M := M) (g q) u)| ≤ L * ‖p - q‖)
    (ht0 : 0 ≤ t)
    (htp : ENNReal.ofReal t < maximalTime (M := M) (g p))
    (htq : ENNReal.ofReal t < maximalTime (M := M) (g q)) :
    |runningScalarMax (M := M) g p t - runningScalarMax (M := M) g q t| ≤
      L * ‖p - q‖ := by
  have hne : (Set.Icc (0 : ℝ) t).Nonempty := Set.nonempty_Icc.mpr ht0
  obtain ⟨Bp, hBp⟩ := exists_runningScalarMax_bound (M := M) g p htp
  obtain ⟨Bq, hBq⟩ := exists_runningScalarMax_bound (M := M) g q htq
  have hbddp : BddAbove ((fun u =>
      scalarMax (M := M) (maximalFlowMetric (M := M) (g p) u)) '' Set.Icc 0 t) := by
    refine ⟨Bp, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hBp u hu
  have hbddq : BddAbove ((fun u =>
      scalarMax (M := M) (maximalFlowMetric (M := M) (g q) u)) '' Set.Icc 0 t) := by
    refine ⟨Bq, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hBq u hu
  have hpq : runningScalarMax (M := M) g p t ≤
      runningScalarMax (M := M) g q t + L * ‖p - q‖ := by
    unfold runningScalarMax
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hupper := (abs_le.mp (h u hu)).2
    have hqle : scalarMax (M := M) (maximalFlowMetric (M := M) (g q) u) ≤
        runningScalarMax (M := M) g q t := le_csSup hbddq ⟨u, hu, rfl⟩
    rw [runningScalarMax] at hqle
    linarith
  have hqp : runningScalarMax (M := M) g q t ≤
      runningScalarMax (M := M) g p t + L * ‖p - q‖ := by
    unfold runningScalarMax
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hle := (abs_le.mp (h u hu)).1
    have hple : scalarMax (M := M) (maximalFlowMetric (M := M) (g p) u) ≤
        runningScalarMax (M := M) g p t := le_csSup hbddp ⟨u, hu, rfl⟩
    rw [runningScalarMax] at hple
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- On a regular slab, the pointwise Lipschitz dependence of the spatial maximum implies the
parameter Lipschitz bound for `d`.  This is the regular-slab parameter estimate; the passage
across the singular time is a separate zero-extension argument. -/
theorem recordD_param_lipschitz_of_scalarMax
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (ρ : ℝ) (K : Set P)
    {N L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    (h : ∀ p ∈ K, ∀ q ∈ K, ∀ u ∈ Set.Icc 0 N,
      |scalarMax (M := M) (maximalFlowMetric (M := M) (g p) u) -
        scalarMax (M := M) (maximalFlowMetric (M := M) (g q) u)| ≤ L * ‖p - q‖)
    (hlower : ∀ p ∈ K, ∀ u ∈ Set.Icc 0 N,
      c ≤ ρ + runningScalarMax (M := M) g p u)
    {p q : P} (hp : p ∈ K) (hq : q ∈ K) {t : ℝ} (ht : t ∈ Set.Icc 0 N)
    (htp : ENNReal.ofReal t < maximalTime (M := M) (g p))
    (htq : ENNReal.ofReal t < maximalTime (M := M) (g q)) :
    |recordD (M := M) ρ g p t - recordD (M := M) ρ g q t| ≤
      (L / c ^ 2) * ‖p - q‖ := by
  have ht0 : 0 ≤ t := ht.1
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 N := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  have hH := abs_runningScalarMax_sub_le_of_scalarMax (M := M) g p q
    (fun u hu => h p hp q hq u (hsub hu)) ht0 htp htq
  have hpden : 0 < ρ + runningScalarMax (M := M) g p t :=
    lt_of_lt_of_le hc (hlower p hp t ht)
  have hqden : 0 < ρ + runningScalarMax (M := M) g q t :=
    lt_of_lt_of_le hc (hlower q hq t ht)
  have hden : c ^ 2 ≤ (ρ + runningScalarMax (M := M) g p t) *
      (ρ + runningScalarMax (M := M) g q t) := by
    have hpge : c ≤ ρ + runningScalarMax (M := M) g p t := hlower p hp t ht
    have hqge : c ≤ ρ + runningScalarMax (M := M) g q t := hlower q hq t ht
    nlinarith [mul_le_mul hpge hqge hc.le (le_trans hc.le hpge)]
  have hdiff : (ρ + runningScalarMax (M := M) g p t)⁻¹ -
      (ρ + runningScalarMax (M := M) g q t)⁻¹ =
      (runningScalarMax (M := M) g q t - runningScalarMax (M := M) g p t) /
        ((ρ + runningScalarMax (M := M) g p t) *
          (ρ + runningScalarMax (M := M) g q t)) := by
    field_simp [ne_of_gt hpden, ne_of_gt hqden]
    ring
  have hrecip : |(ρ + runningScalarMax (M := M) g p t)⁻¹ -
      (ρ + runningScalarMax (M := M) g q t)⁻¹| =
      |runningScalarMax (M := M) g p t - runningScalarMax (M := M) g q t| /
        ((ρ + runningScalarMax (M := M) g p t) *
          (ρ + runningScalarMax (M := M) g q t)) := by
    rw [hdiff, abs_div]
    rw [abs_of_pos (mul_pos hpden hqden)]
    rw [abs_sub_comm]
  have hratio : |runningScalarMax (M := M) g p t -
      runningScalarMax (M := M) g q t| /
        ((ρ + runningScalarMax (M := M) g p t) *
          (ρ + runningScalarMax (M := M) g q t)) ≤
      (L * ‖p - q‖) / c ^ 2 := by
    apply div_le_div₀ (by positivity) hH (by positivity) hden
  rw [recordD, recordD]
  calc |(ρ + runningScalarMax (M := M) g p t)⁻¹ -
        (ρ + runningScalarMax (M := M) g q t)⁻¹| =
        |runningScalarMax (M := M) g p t - runningScalarMax (M := M) g q t| /
          ((ρ + runningScalarMax (M := M) g p t) *
            (ρ + runningScalarMax (M := M) g q t)) := hrecip
    _ ≤ (L * ‖p - q‖) / c ^ 2 := hratio
    _ = (L / c ^ 2) * ‖p - q‖ := by ring

/-- The real-algebra core of the Hamilton--Ivey comparison: if the pinching barrier
`R >= 2(-lambda)(log((-lambda)/K) + log(1+2Kt) - 3)` holds and `0 < c0 <= R`, then
`-lambda <= A R` with `A = max 1 (exp 4 K / c0)`. -/
theorem neg_least_le_of_hamiltonIvey_barrier
    {R lam K t c0 A : ℝ} (hK : 0 < K) (ht : 0 ≤ t) (hlam : lam < 0)
    (hbar : R ≥ 2 * (-lam) *
      (Real.log ((-lam) / K) + Real.log (1 + 2 * K * t) - 3))
    (hc0 : 0 < c0) (hc0R : c0 ≤ R)
    (hA : A = max 1 (Real.exp 4 * K / c0)) :
    -lam ≤ A * R := by
  let X : ℝ := -lam
  have hXpos : 0 < X := by dsimp [X]; linarith
  have hApos : 0 < A := by
    rw [hA]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  by_cases hL : (1 : ℝ) ≤ Real.log (X / K) + Real.log (1 + 2 * K * t) - 3
  · have hbar' : 2 * X *
        (Real.log (X / K) + Real.log (1 + 2 * K * t) - 3) ≤ R := by
      simpa [X] using hbar
    have hfac : 2 * X * 1 ≤ 2 * X *
        (Real.log (X / K) + Real.log (1 + 2 * K * t) - 3) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have h2X : 2 * X ≤ R := by linarith
    have hXle : X ≤ R := by linarith
    have hA1 : (1 : ℝ) ≤ A := by rw [hA]; exact le_max_left _ _
    have hXR : X ≤ A * R := by nlinarith [hXle, hA1, hc0R, hc0]
    simpa [X] using hXR
  · have hlog2 : 0 ≤ Real.log (1 + 2 * K * t) := by
      apply Real.log_nonneg
      nlinarith [hK, ht]
    have hlogX : Real.log (X / K) ≤ 4 := by linarith
    have hXK : X / K ≤ Real.exp 4 :=
      (Real.log_le_iff_le_exp (div_pos hXpos hK)).mp hlogX
    have hX : X ≤ Real.exp 4 * K := by
      calc X = (X / K) * K := by field_simp
        _ ≤ Real.exp 4 * K := mul_le_mul_of_nonneg_right hXK hK.le
    have hcoef : Real.exp 4 * K / c0 ≤ A := by
      rw [hA]
      exact le_max_right _ _
    have hcoef' : Real.exp 4 * K ≤ A * c0 := (div_le_iff₀ hc0).mp hcoef
    have hAc0 : A * c0 ≤ A * R := mul_le_mul_of_nonneg_left hc0R hApos.le
    have hXR : X ≤ A * R := hX.trans (hcoef'.trans hAc0)
    simpa [X] using hXR

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- A pointwise scalar curvature is bounded by the running maximum. -/
theorem scalarCurvatureAt_le_runningScalarMax
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < maximalTime (M := M) (g p)) (x : M) :
    scalarCurvatureAt (M := M) (maximalFlowMetric (M := M) (g p) t) x ≤
      runningScalarMax (M := M) g p t := by
  obtain ⟨B, hB⟩ := exists_runningScalarMax_bound (M := M) g p ht
  have hbdd : BddAbove ((fun u => scalarMax (M := M) (maximalFlowMetric (M := M) (g p) u)) ''
      Set.Icc 0 t) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hB u hu
  have hmem : scalarMax (M := M) (maximalFlowMetric (M := M) (g p) t) ∈
      (fun u => scalarMax (M := M) (maximalFlowMetric (M := M) (g p) u)) '' Set.Icc 0 t :=
    ⟨t, ⟨ht0, le_rfl⟩, rfl⟩
  have hmax : scalarMax (M := M) (maximalFlowMetric (M := M) (g p) t) ≤
      runningScalarMax (M := M) g p t := le_csSup hbdd hmem
  exact (scalarCurvatureAt_le_scalarMax (M := M) (maximalFlowMetric (M := M) (g p) t) x).trans
    hmax

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The initial lower bound `c0` for `rho + R` is still a lower bound for `rho + H`. -/
theorem le_shifted_runningScalarMax
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) (ρ : ℝ)
    {c0 : ℝ} (hc0 : ∀ x : M, c0 ≤ ρ + scalarCurvatureAt (M := M) (g p) x)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < maximalTime (M := M) (g p)) :
    c0 ≤ ρ + runningScalarMax (M := M) g p t := by
  have : Nonempty M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  obtain ⟨x₀, hx₀, _hle⟩ := exists_scalarCurvatureAt_eq_scalarMax (M := M) (g p)
  have hmetric : maximalFlowMetric (M := M) (g p) 0 = g p := maximalFlowMetric_zero (M := M) (g p)
  have hc := hc0 x₀
  have hR0 : scalarCurvatureAt (M := M) (g p) x₀ =
      scalarCurvatureAt (M := M) (maximalFlowMetric (M := M) (g p) 0) x₀ := by
    rw [maximalFlowMetric_zero]
  have hc' : c0 ≤ ρ + scalarCurvatureAt (M := M) (maximalFlowMetric (M := M) (g p) 0) x₀ := by
    rwa [← hR0]
  have hleH0 : scalarCurvatureAt (M := M) (maximalFlowMetric (M := M) (g p) 0) x₀ ≤
      runningScalarMax (M := M) g p 0 :=
    scalarCurvatureAt_le_runningScalarMax (M := M) g p le_rfl
      (by simpa using maximalTime_pos (M := M) (g p)) x₀
  have hmono : runningScalarMax (M := M) g p 0 ≤ runningScalarMax (M := M) g p t :=
    runningScalarMax_mono (M := M) g p (s := 0) (t := t) le_rfl ht0 ht
  linarith

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The Hamilton--Ivey comparison implies the vanishing of `d` at the first singular time:
`K_g(t) -> infinity` (curvature blow-up) and `K_g <= C (rho + H)` force `H -> infinity`, hence
`(rho + H)^{-1} -> 0`.  This reduces the terminal-vanishing input to
`RmScalarComparison`. -/
theorem tendsto_recordD_zero_of_comparison
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) (ρ : ℝ)
    (hcmp : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      t < (maximalTime (M := M) (g p)).toReal →
        curvatureMax (M := M) (g p) t ≤
          C * (ρ + runningScalarMax (M := M) g p t))
    (hfin : maximalTime (M := M) (g p) < ⊤) :
    Tendsto (recordD (M := M) ρ g p)
      (𝓝[<] (maximalTime (M := M) (g p)).toReal) (𝓝 0) := by
  obtain ⟨C, hCnonneg, hC⟩ := hcmp
  have hTpos : 0 < (maximalTime (M := M) (g p)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (maximalTime_pos (M := M) (g p))) hfin.ne
  have hCpos : 0 < C := by
    by_contra hnot
    have hCzero : C = 0 := le_antisymm (le_of_not_gt hnot) hCnonneg
    obtain ⟨t, ht0, htT, hgt⟩ :=
      curvatureMax_unbounded_of_maximalTime_lt_top (M := M) (g p) (by norm_num) hfin 1
    have hle := hC t ht0 htT
    rw [hCzero, zero_mul] at hle
    linarith [curvatureMax_nonneg (M := M) (g p) t]
  have hH : Tendsto (fun s : ℝ => ρ + runningScalarMax (M := M) g p s)
      (𝓝[<] (maximalTime (M := M) (g p)).toReal) atTop := by
    apply Filter.tendsto_atTop.2
    intro B
    obtain ⟨t₀, ht₀0, ht₀T, hKgt⟩ :=
      curvatureMax_unbounded_of_maximalTime_lt_top (M := M) (g p) (by norm_num) hfin (C * B)
    have hle := hC t₀ ht₀0 ht₀T
    have hBlt : B < ρ + runningScalarMax (M := M) g p t₀ := by
      nlinarith [hCpos, hKgt, hle]
    filter_upwards [show Set.Ioi t₀ ∈ 𝓝[<] (maximalTime (M := M) (g p)).toReal from
        nhdsWithin_le_nhds (Ioi_mem_nhds ht₀T),
      self_mem_nhdsWithin] with s hst₀ hsT
    have hof : ENNReal.ofReal s < maximalTime (M := M) (g p) :=
      (ofReal_lt_maximalTime_iff_toReal (M := M) hfin (le_trans ht₀0 hst₀.le)).mpr hsT
    have hmono : runningScalarMax (M := M) g p t₀ ≤ runningScalarMax (M := M) g p s :=
      runningScalarMax_mono (M := M) g p (s := t₀) (t := s) ht₀0 hst₀.le hof
    linarith
  have hinv : Tendsto (fun s : ℝ =>
      (ρ + runningScalarMax (M := M) g p s)⁻¹)
      (𝓝[<] (maximalTime (M := M) (g p)).toReal) (𝓝 0) :=
    Filter.Tendsto.inv_tendsto_atTop hH
  change Tendsto (fun s : ℝ =>
    (ρ + runningScalarMax (M := M) g p s)⁻¹)
    (𝓝[<] (maximalTime (M := M) (g p)).toReal) (𝓝 0)
  exact hinv

/-! ## Directional Lipschitz estimates and the zero extension -/

/-- If a function tends to zero at `T` and is Lipschitz on `(t,T)`, then its value at `t` is
bounded by the Lipschitz constant times `T - t`. -/
theorem abs_le_mul_sub_of_tendsto_zero_of_lipschitz
    {D : ℝ → ℝ} {T t L : ℝ} (ht : t < T)
    (hzero : Tendsto D (𝓝[<] T) (𝓝 0))
    (hLip : ∀ r : ℝ, t < r → r < T → |D t - D r| ≤ L * |r - t|) :
    |D t| ≤ L * (T - t) := by
  have hlin : Tendsto (fun r : ℝ => L * (r - t)) (𝓝[<] T) (𝓝 (L * (T - t))) := by
    have hrt : Tendsto (fun r : ℝ => r - t) (𝓝[<] T) (𝓝 (T - t)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    exact tendsto_const_nhds.mul hrt
  have hleft : Tendsto (fun r : ℝ => D t - D r) (𝓝[<] T) (𝓝 (D t)) := by
    simpa using tendsto_const_nhds.sub hzero
  have hupper : D t ≤ L * (T - t) := by
    refine le_of_tendsto_of_tendsto hleft hlin ?_
    filter_upwards [show Set.Ioi t ∈ 𝓝[<] T from nhdsWithin_le_nhds (Ioi_mem_nhds ht),
      self_mem_nhdsWithin] with r hr hlt
    have h := hLip r hr hlt
    have h1 : D t - D r ≤ L * |r - t| := (le_abs_self _).trans h
    have h2 : |r - t| = r - t := abs_of_pos (sub_pos.mpr hr)
    rw [h2] at h1
    linarith
  have hright : Tendsto (fun r : ℝ => D r - D t) (𝓝[<] T) (𝓝 (-D t)) := by
    have hconst : Tendsto (fun _ : ℝ => D t) (𝓝[<] T) (𝓝 (D t)) := tendsto_const_nhds
    have h := hzero.sub hconst
    simpa using h
  have hlower : -D t ≤ L * (T - t) := by
    refine le_of_tendsto_of_tendsto hright hlin ?_
    filter_upwards [show Set.Ioi t ∈ 𝓝[<] T from nhdsWithin_le_nhds (Ioi_mem_nhds ht),
      self_mem_nhdsWithin] with r hr hlt
    have h := hLip r hr hlt
    have h1 : D r - D t ≤ L * |r - t| := by
      have := neg_le_abs (D t - D r)
      calc D r - D t = -(D t - D r) := by ring
        _ ≤ |D t - D r| := this
        _ ≤ L * |r - t| := h
    have h2 : |r - t| = r - t := abs_of_pos (sub_pos.mpr hr)
    rw [h2] at h1
    linarith
  exact abs_le.mpr ⟨by linarith, hupper⟩


omit [CompactSpace M] [ConnectedSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] in
/-- The ODE comparison step of the time Lipschitz bound.  If `rho + H` has a quadratic
derivative bound `|r'| <= C (rho + H)^2` and a common positive lower bound `c`, then
`d = (rho + H)^{-1}` is `C`-Lipschitz on `[a,b]`.  This is the clipped-reciprocal lemma of
`DifferentialGeometry.Analysis.lipschitzOnWith_inv_max_of_quadratic_deriv_bound_Icc`; the
remaining geometric input is the maximum-principle bound on `partial_t H`. -/
theorem recordD_time_lipschitz_of_quadratic_deriv_bound
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : P) (ρ : ℝ)
    {a b c : ℝ} {C : NNReal} {r' : ℝ → ℝ}
    (hc : 0 < c)
    (hcont : ContinuousOn (fun t : ℝ => ρ + runningScalarMax (M := M) g p t) (Set.Icc a b))
    (hlower : ∀ t ∈ Set.Icc a b, c ≤ ρ + runningScalarMax (M := M) g p t)
    (hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s : ℝ => ρ + runningScalarMax (M := M) g p s) (r' t) t)
    (hbound : ∀ t ∈ Set.Ioo a b,
      |r' t| ≤ (C : ℝ) * (ρ + runningScalarMax (M := M) g p t) ^ 2) :
    LipschitzOnWith C (fun t : ℝ => recordD (M := M) ρ g p t) (Set.Icc a b) := by
  have h := DifferentialGeometry.Analysis.lipschitzOnWith_inv_max_of_quadratic_deriv_bound_Icc
    (r := fun t : ℝ => ρ + runningScalarMax (M := M) g p t) (r' := r')
    (a := a) (b := b) (q := c) (C := C) hc hcont
    (fun t ht _ => hderiv t ht) (fun t ht _ => hbound t ht)
  rw [lipschitzOnWith_iff_dist_le_mul] at h ⊢
  intro x hx y hy
  have hxEq : recordD (M := M) ρ g p x =
      (max c (ρ + runningScalarMax (M := M) g p x))⁻¹ := by
    rw [recordD]
    congr 1
    exact (max_eq_right (hlower x hx)).symm
  have hyEq : recordD (M := M) ρ g p y =
      (max c (ρ + runningScalarMax (M := M) g p y))⁻¹ := by
    rw [recordD]
    congr 1
    exact (max_eq_right (hlower y hy)).symm
  rw [hxEq, hyEq]
  exact h x hx y hy

end GenericTypeI
