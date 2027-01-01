/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreTestIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Actual boundedness and integrability of transported compact tests -/

noncomputable section
open Set Function Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless] [J.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A transported unit-interval test still takes values in the unit interval on
the entire target, including the region where it is extended by zero. -/
theorem core_test_transport_mem_unit_interval
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) {f : M → ℝ} (hf : ∀ x, f x ∈ Icc 0 1) :
    let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
    ∀ y, q y ∈ Icc 0 1 := by
  classical
  dsimp only
  intro y
  by_cases hy : y ∈ V
  · have he := Subtype.val_injective.extend_apply
      (fun z : V => f (Φ.symm z).val) (0 : N → ℝ) (⟨y, hy⟩ : V)
    rw [he]
    exact hf _
  · rw [Function.extend_apply' _ _ _ (by
      rintro ⟨z, rfl⟩
      exact hy z.property)]
    exact ⟨le_refl 0, zero_le_one⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [J.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] in
/-- An actual continuous density times the canonical transported compact smooth
test is integrable for the target Riemannian measure. Thus the transport identity
has its ordinary analytic meaning in the positive-time heat-kernel application. -/
theorem integrable_density_mul_core_test_transport
    (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) {k : N → ℝ} (hk : Continuous k) :
    let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
    Integrable (fun y => k y * q y) (riemannianVolumeMeasure J N G) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts G
  have hq := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport U V Φ hf hc hs
  exact (hk.mul hq.1.continuous).integrable_of_hasCompactSupport hq.2.1.mul_left
end RicciFlow.Geometry.Metric
