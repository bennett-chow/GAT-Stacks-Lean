/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugatePastExtension
import RicciFlow.VolumeDichotomy.ScalarRegularity

/-! # Strict-past invariance of the single-coordinate regularity test -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every measure used by the tested coordinate lies strictly before zero. -/
theorem SingleHeatCoordinateTest.congr_past
    {μ ν : ℝ → Measure M} {ε r : ℝ} {Y : ℝ → M → ℝ}
    (H : SingleHeatCoordinateTest hn μ ε r Y)
    (heq : ∀ t < 0, μ t = ν t) : SingleHeatCoordinateTest hn ν ε r Y := by
  have ht (t : ℝ) (h : t ∈ Icc (-ε⁻¹*r^2) (-ε*r^2)) : t < 0 :=
    lt_of_le_of_lt h.2 (mul_neg_of_neg_of_pos (neg_neg_of_pos H.epsilon_pos)
      (sq_pos_of_pos H.radius_pos))
  have hd : EqOn
      (fun t => ∫ y, |normGradSqFun (scalarCanonicalMetric hn t) (Y t) y - 1| ∂μ t)
      (fun t => ∫ y, |normGradSqFun (scalarCanonicalMetric hn t) (Y t) y - 1| ∂ν t)
      (Icc (-ε⁻¹*r^2) (-ε*r^2)) := fun t h => by
    dsimp only
    rw [heq t (ht t h)]
  have hr : EqOn
      (fun t => ∫ y, scalarCanonicalRicciSq hn t y ∂μ t)
      (fun t => ∫ y, scalarCanonicalRicciSq hn t y ∂ν t)
      (Icc (-ε⁻¹*r^2) (-ε*r^2)) := fun t h => by
    dsimp only
    rw [heq t (ht t h)]
  refine { H with
    probability := fun t h => ?_
    coordinate_integrable := fun t h => ?_
    centered := fun t h => ?_
    defect_integrable := fun t h => ?_
    defect_time_integrable := H.defect_time_integrable.congr_fun hd measurableSet_Icc
    defect := ?_
    ricci_integrable := ?_
    ricci_time_integrable := H.ricci_time_integrable.congr_fun hr measurableSet_Icc
    static_ricci := ?_
    scalar_integrable := fun t h => ?_
    static_scalar := fun t h => ?_ }
  · rw [← heq t (ht t h)]; exact H.probability t h
  · rw [← heq t (ht t h)]; exact H.coordinate_integrable t h
  · rw [← heq t (ht t h)]; exact H.centered t h
  · rw [← heq t (ht t h)]; exact H.defect_integrable t h
  · rw [← setIntegral_congr_fun measurableSet_Icc hd]
    exact H.defect
  · filter_upwards [H.ricci_integrable, ae_restrict_mem measurableSet_Icc] with t h htime
    rw [← heq t (ht t htime)]
    exact h
  · rw [← setIntegral_congr_fun measurableSet_Icc hr]
    exact H.static_ricci
  · rw [← heq t (ht t h)]; exact H.scalar_integrable t h
  · rw [← heq t (ht t h)]; exact H.static_scalar t h

/-- The regularity conclusion is invariant under changing nonnegative rows. -/
theorem LiWangRegularityStatement.congr_past
    {μ ν : M → ℝ → Measure M} {ε : ℝ}
    (H : LiWangRegularityStatement hn μ ε)
    (heq : ∀ x t, t < 0 → μ x t = ν x t) : LiWangRegularityStatement hn ν ε := by
  intro x r Y hY
  exact H x r Y (hY.congr_past fun t ht => (heq x t ht).symm)

end RicciFlow.VolumeDichotomy
