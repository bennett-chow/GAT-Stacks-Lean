/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Family.WithinRegularity
import DifferentialGeometry.Geometry.Operator.Family.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Continuity of actual drift operators on fixed smooth tests -/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The drift action on a fixed smooth test is continuous for a continuous
vector field family. The metric cancels through the gradient-duality identity. -/
theorem continuousOn_drift_on_fixed_test
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (X : ℝ → (x : M) → TangentSpace I x)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (J ×ˢ univ))
    {rho : M → ℝ} (hrho : ContMDiff I 𝓘(ℝ, ℝ) ∞ rho) :
    ContinuousOn (fun p : ℝ × M => (g p.1).inner p.2
      (X p.1 p.2) (gradientFun (g p.1) rho p.2)) (J ×ˢ univ) := by
  have htan := hrho.continuous_tangentMap (by simp)
  have hsnd : Continuous (fun p : TangentBundle 𝓘(ℝ, ℝ) ℝ => p.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := 0)).continuous
  have hc := hsnd.comp_continuousOn (htan.comp_continuousOn hX)
  apply hc.congr
  intro p _
  change (g p.1).inner p.2 (X p.1 p.2) (gradientFun (g p.1) rho p.2) =
    mfderiv I 𝓘(ℝ, ℝ) rho p.2 (X p.1 p.2)
  exact inner_gradFun_right (g p.1) rho p.2 (X p.1 p.2)

end RicciFlow.Geometry.Operator
