/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ScalarGenerator

/-!
# Addition for the canonical scalar generator on finite C2 inputs

The actual Levi-Civita Laplacian and potential term preserve addition with only
two spatial derivatives. No all-orders smoothness is imposed on either input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual scalar generator preserves addition of genuine finite C2 inputs. -/
theorem laplacianSubPotential_add (g : SmoothRiemannianMetric I M) (Q : M → ℝ)
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) 2 ψ) :
    laplacianSubPotential g Q (φ + ψ) =
      laplacianSubPotential g Q φ + laplacianSubPotential g Q ψ := by
  funext x
  have hh := laplacian_add_at (LeviCivita g) g (x := x)
    (Eventually.of_forall (fun y => (hφ.mdifferentiable (by norm_num)) y))
    (Eventually.of_forall (fun y => (hψ.mdifferentiable (by norm_num)) y))
    ((gradientFun_contMDiffAt_one g hφ.contMDiffAt).mdifferentiableAt (by norm_num))
    ((gradientFun_contMDiffAt_one g hψ.contMDiffAt).mdifferentiableAt (by norm_num))
  change laplacian (LeviCivita g) g (fun y => φ y + ψ y) x -
      Q x * (φ x + ψ x) = _
  rw [hh]
  simp only [laplacianSubPotential, Pi.add_apply]
  ring

end RicciFlow.Geometry.Operator
