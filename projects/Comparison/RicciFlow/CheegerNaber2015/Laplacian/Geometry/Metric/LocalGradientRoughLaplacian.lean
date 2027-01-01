/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientRoughLaplacian
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! Actual rough-gradient Ricci commutation on an open harmonic domain. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Connection Geometry.Operator Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On the original open harmonic domain, the actual gradient rough Laplacian is Ricci-sharp. -/
theorem rawBundleConnLap_gradient_eq_ricciSharp_of_harmonicOn
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U : Set M} (hU : IsOpen U)
    (hharm : ∀ y ∈ U, laplacian (LeviCivita g) g u y = 0) {x : M} (hx : x ∈ U) :
    rawBundleConnLap g (LeviCivita g) (gradFun g u) x = ricciSharp g x (gradFun g u x) := by
  have hh := laplacian_grad_eq_grad_laplacian_plus_ricciSharp g hu x
    (heartOfBochnerInner_holds g hu x)
  have hz : gradFun g (ΔG g ⟨u, hu⟩) x = 0 :=
    gradFun_eq_zero_of_eventuallyEq_zero g (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [← laplacian_levi_eq g hu]
      exact hharm y hy)
  rw [hz, zero_add] at hh
  exact hh
end DifferentialGeometry
