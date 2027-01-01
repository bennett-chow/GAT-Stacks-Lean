/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundle
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity

/-! Actual rough-gradient Ricci commutation for smooth harmonic functions. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Connection Geometry.Operator Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- The raw bundle trace and the canonical vector rough Laplacian are the same operator. -/
theorem rawBundleConnLap_levi_eq_connLaplacianVector
    (g : SmoothRiemannianMetric I M) (Y : ∀ x, TangentSpace I x) (x : M) :
    rawBundleConnLap g (LeviCivita g) Y x = connLaplacianVector g Y x := rfl

/-- The actual rough Laplacian of a harmonic gradient is the actual Ricci-sharp action. -/
theorem rawBundleConnLap_gradient_eq_ricciSharp_of_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ y, ΔG g ⟨u, hu⟩ y = 0) (x : M) :
    rawBundleConnLap g (LeviCivita g) (gradFun g u) x = ricciSharp g x (gradFun g u x) := by
  have hh := laplacian_grad_eq_grad_laplacian_plus_ricciSharp g hu x
    (heartOfBochnerInner_holds g hu x)
  have hz : ΔG g ⟨u, hu⟩ = fun _ => (0 : ℝ) := funext hharm
  rw [hz, Geometry.Operator.gradFun_const, zero_add] at hh
  exact hh
end DifferentialGeometry
