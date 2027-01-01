/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HeatLaplacianEvolution
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Squared Laplacian evolution for heat under Ricci flow -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {a b t : ℝ}

/-- The square of the moving Laplacian has the actual Ricci-Hessian source and
negative gradient dissipation. No global bound on the solution is required. -/
theorem heat_laplacian_square_evolution
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (ht : t ∈ Ioo a b) (x : M) :
    let hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨ht, mem_univ y⟩)
    let L := fun r => laplacian (LeviCivita (g r)) (g r) (u r)
    deriv (fun r => (L r x) ^ 2) t -
      laplacian (LeviCivita (g t)) (g t) (fun y => (L t y) ^ 2) x =
      4 * L t x * inner0S (g t) x 2 (metricRicci (g t) x)
        (hessianSec (LeviCivita (g t))
          (leviCivita_contMDiffCovariantDerivativeLocally (g t)) (u t) hs x) -
      2 * (g t).inner x (gradientFun (g t) (L t) x)
        (gradientFun (g t) (L t) x) := by
  dsimp only
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨ht, mem_univ y⟩)
  let L := laplacian (LeviCivita (g t)) (g t) (u t)
  have hL : ContMDiff I 𝓘(ℝ, ℝ) ∞ L := contMDiff_laplacian_leviCivita (g t) hs
  have hd := ((heat_laplacian_hasDerivAt g hflow u hu heq ht x).pow 2).deriv
  have hgrad := gradientFun_mdiffAt (g t) hL
  have hlap := half_laplacian_mul_self (LeviCivita (g t)) (g t)
    (fun y => (hL.mdifferentiable (by simp)).mdifferentiableAt)
    (hL.mdifferentiable (by simp)).mdifferentiableAt (hgrad x)
    (scalar_mul_grad_mdiffAt (g t)
      (fun y => (hL.mdifferentiable (by simp)).mdifferentiableAt) hgrad)
  change deriv (fun r => (laplacian (LeviCivita (g r)) (g r) (u r) x) ^ 2) t = _ at hd
  rw [hd]
  simp only [pow_two, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  change (1 / 2 : ℝ) * laplacian (LeviCivita (g t)) (g t)
    (fun y => L y * L y) x = _ at hlap
  dsimp only [L] at hlap
  nlinarith [hlap]

end RicciFlow.Geometry.Operator
