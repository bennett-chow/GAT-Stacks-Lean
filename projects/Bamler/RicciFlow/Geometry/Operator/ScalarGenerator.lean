/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.FiniteChartBounds

/-!
# Canonical scalar generator on finite-regularity inputs

The actual Levi-Civita Laplacian minus the potential preserves subtraction
on C2 inputs, takes C^(m+2) inputs to C^m, and has value -Qc on constants.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual canonical scalar generator with the potential subtracted once. -/
def laplacianSubPotential (g : SmoothRiemannianMetric I M) (Q φ : M → ℝ) : M → ℝ :=
  fun x => laplacian (LeviCivita g) g φ x - Q x * φ x

/-- The canonical generator preserves subtraction of genuine finite C2 inputs. -/
theorem laplacianSubPotential_sub (g : SmoothRiemannianMetric I M) (Q : M → ℝ)
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) 2 ψ) :
    laplacianSubPotential g Q (φ - ψ) =
      laplacianSubPotential g Q φ - laplacianSubPotential g Q ψ := by
  funext x
  have hh := laplacian_sub (LeviCivita g) g (x := x)
    (hφ.mdifferentiable (by norm_num)) (hψ.mdifferentiable (by norm_num))
    ((gradientFun_contMDiffAt_one g hφ.contMDiffAt).mdifferentiableAt (by norm_num))
    ((gradientFun_contMDiffAt_one g hψ.contMDiffAt).mdifferentiableAt (by norm_num))
  change laplacian (LeviCivita g) g (fun y => φ y - ψ y) x -
      Q x * (φ x - ψ x) = _
  rw [hh]
  simp only [laplacianSubPotential, Pi.sub_apply]
  ring

/-- Constants expose the sign and multiplicity of the actual potential term. -/
theorem laplacianSubPotential_const (g : SmoothRiemannianMetric I M) (Q : M → ℝ)
    (c : ℝ) : laplacianSubPotential g Q (fun _ => c) = fun x => -Q x * c := by
  funext x
  simp only [laplacianSubPotential, laplacian_const, zero_sub, neg_mul]

variable [I.Boundaryless] [T2Space M]

/-- Actual C^(m+2) input gives a C^m generator output for a C^m potential. -/
theorem contMDiff_laplacianSubPotential (g : SmoothRiemannianMetric I M)
    {Q φ : M → ℝ} (m : ℕ) (hQ : ContMDiff I 𝓘(ℝ, ℝ) m Q)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ) :
    ContMDiff I 𝓘(ℝ, ℝ) m (laplacianSubPotential g Q φ) :=
  (contMDiff_laplacian_leviCivita_of_contMDiff_add_two g m (by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hφ)).sub
    (hQ.mul (hφ.of_le (by simp)))

end RicciFlow.Geometry.Operator
