/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNormalizedCoordinateCoefficients
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart
import DifferentialGeometry.Geometry.Metric.EuclideanChart
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel

/-! # Literal time-preserving metric normalization at a product-chart center -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology InnerProductSpace
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


/-- The genuine metric-normalized spatial chart is an isometry on tangent
vectors at its center. This is a derived identity for the actual metric. -/
theorem normalized_spatial_chart_differential_norm_at_center
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    ‖(mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (fun y => metricChartEuclideanEquiv g p (extChartAt I p y)) p v :
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖ =
      Real.sqrt (g.inner p v v) := by
  rw [mfderiv_metricChartEuclideanEquiv_extChartAt g p p (mem_chart_source H p)]
  change ‖metricChartEuclideanEquiv g p
    ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p v)‖ = _
  rw [metricChartEuclideanEquiv_norm, Trivialization.symmL_continuousLinearMapAt _
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p)]

/-- An actual time-preserving partial chart; spatial normalization is linear
and determined by the given metric at its center. -/
def normalizedProductPartialChart [I.Boundaryless]
    (T : TopologicalSpace.Opens ℝ) (g : SmoothRiemannianMetric I M) (t : T) (p : M) :
    PartialDiffeomorph ((𝓘(ℝ)).prod I)
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (T × M) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ :=
  (DifferentialGeometry.PartialDiffeomorph.extChartAt ((𝓘(ℝ)).prod I) ∞ (t,p)).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (metricChartEuclideanEquiv g p)).toDiffeomorph.toPartialDiffeomorph)

/-- The actual normalized partial chart contains its prescribed center. -/
theorem normalizedProductPartialChart_mem_source [I.Boundaryless]
    (T : TopologicalSpace.Opens ℝ) (g : SmoothRiemannianMetric I M) (t : T) (p : M) :
    (t,p) ∈ (normalizedProductPartialChart T g t p).source := by
  exact ⟨mem_extChartAt_source (t,p), Set.mem_univ _⟩

/-- This partial chart uses the literal physical clock, not a reparametrized
time. -/
theorem normalizedProductPartialChart_apply [I.Boundaryless]
    (T : TopologicalSpace.Opens ℝ) (g : SmoothRiemannianMetric I M) (t : T) (p : M) (q : T × M) :
    normalizedProductPartialChart T g t p q =
      ((q.1 : ℝ), metricChartEuclideanEquiv g p (extChartAt I p q.2)) := by
  change ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (metricChartEuclideanEquiv g p)) (extChartAt ((𝓘(ℝ)).prod I) (t,p) q) = _
  rw [extChartAt_prod]
  change ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (metricChartEuclideanEquiv g p))
    (extChartAt 𝓘(ℝ) t q.1, extChartAt I p q.2) = _
  rw [DifferentialGeometry.extChartAt_opens_apply]
  rfl

/-- The actual inverse spatial chart is independent of physical time. -/
theorem normalizedProductPartialChart_symm_snd [I.Boundaryless]
    (T : TopologicalSpace.Opens ℝ) (g : SmoothRiemannianMetric I M) (t : T) (p : M)
    (q : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    ((normalizedProductPartialChart T g t p).symm q).2 =
      (extChartAt I p).symm ((metricChartEuclideanEquiv g p).symm q.2) := by
  change ((extChartAt ((𝓘(ℝ)).prod I) (t,p)).symm
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (metricChartEuclideanEquiv g p)).symm q)).2 = _
  rw [extChartAt_prod]
  rfl

/-- The actual coordinate image retains precisely physical time in its
inverse; this also places every image time in the original open time domain. -/
theorem normalizedProductPartialChart_inverse_clock [I.Boundaryless]
    (T : TopologicalSpace.Opens ℝ) (g : SmoothRiemannianMetric I M) (t : T) (p : M)
    (q : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hq : q ∈ (normalizedProductPartialChart T g t p).target) :
    (((normalizedProductPartialChart T g t p).symm q).1 : ℝ) = q.1 := by
  have h := congrArg Prod.fst ((normalizedProductPartialChart T g t p).right_inv' hq)
  rw [normalizedProductPartialChart_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The chosen normalization leaves physical time unchanged. Its actual
spatial differential is that of the original normalized spatial chart. -/
theorem normalized_product_chart_differential_at_center
    (T : TopologicalSpace.Opens ℝ) (g : SmoothRiemannianMetric I M) (t : T) (p : M)
    (v : ℝ × E) :
    mfderiv ((𝓘(ℝ)).prod I)
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (Prod.map (Subtype.val : T → ℝ)
        (fun y => metricChartEuclideanEquiv g p (extChartAt I p y))) (t,p) v =
      (v.1, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (fun y => metricChartEuclideanEquiv g p (extChartAt I p y)) p v.2) := by
  have spatial : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (fun y => metricChartEuclideanEquiv g p (extChartAt I p y)) p :=
    (metricChartEuclideanEquiv g p).hasMFDerivAt.mdifferentiableAt.comp p
      (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H p))
  have time : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : T → ℝ) t :=
    (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := T) (n := ∞)).mdifferentiableAt (by simp)
  have derivative := mfderiv_prodMap (p := (t,p)) time spatial
  rw [mfderiv_subtype_val, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at derivative
  convert congrArg (fun D => D v) derivative using 1
  all_goals rfl

/-- Actual normalized spatial differentials yield the universal central
comparison with the max norm of the time-first product model. -/
theorem normalized_product_chart_center_quadratic_bounds
    (T : TopologicalSpace.Opens ℝ) (g : SmoothRiemannianMetric I M) (t : T) (p : M)
    (v : ℝ × E) :
    let D := mfderiv ((𝓘(ℝ)).prod I)
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (Prod.map (Subtype.val : T → ℝ)
        (fun y => metricChartEuclideanEquiv g p (extChartAt I p y))) (t,p)
    ‖(D v : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖^2 ≤
      v.1^2 + g.inner p v.2 v.2 ∧ v.1^2 + g.inner p v.2 v.2 ≤
      2*‖(D v : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖^2 := by
  intro D
  have central := time_product_quadratic_center_bounds
    (F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (v.1, (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (fun y => metricChartEuclideanEquiv g p (extChartAt I p y)) p v.2 :
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
  dsimp only [Prod.fst, Prod.snd] at central
  rw [real_inner_self_eq_norm_sq,
    normalized_spatial_chart_differential_norm_at_center,
    Real.sq_sqrt (metric_inner_self_nonneg g p v.2)] at central
  change ‖(mfderiv _ _ _ _ v : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖^2 ≤ _ ∧
    _ ≤ 2*‖(mfderiv _ _ _ _ v : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖^2
  rw [normalized_product_chart_differential_at_center T]
  exact central

set_option backward.isDefEq.respectTransparency false in
/-- The actual partial-chart differential has the same central universal
comparison. This is the interface used by the inverse image metric. -/
theorem normalizedProductPartialChart_center_quadratic_bounds [I.Boundaryless]
    (T : TopologicalSpace.Opens ℝ) (g : SmoothRiemannianMetric I M) (t : T) (p : M)
    (v : ℝ × E) :
    let D := mfderiv ((𝓘(ℝ)).prod I)
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (normalizedProductPartialChart T g t p) (t,p)
    ‖(D v : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖^2 ≤
      v.1^2 + g.inner p v.2 v.2 ∧ v.1^2 + g.inner p v.2 v.2 ≤
      2*‖(D v : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖^2 := by
  intro D
  change ‖(mfderiv _ _ _ _ v : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖^2 ≤ _ ∧
    _ ≤ 2*‖(mfderiv _ _ _ _ v : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖^2
  have fn : (normalizedProductPartialChart T g t p : (T × M) →
      ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =
      Prod.map (Subtype.val : T → ℝ)
        (fun y => metricChartEuclideanEquiv g p (extChartAt I p y)) := by
    funext q
    exact normalizedProductPartialChart_apply T g t p q
  rw [fn]
  exact normalized_product_chart_center_quadratic_bounds T g t p v
end RicciFlow.VolumeDichotomy
