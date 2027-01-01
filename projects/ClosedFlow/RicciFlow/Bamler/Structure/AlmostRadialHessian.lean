/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPotential
import RicciFlow.Geometry.Operator.Hessian.Quadratic

/-! # Exact almost-radial Hessian error

Bamler III `eq_nab2_q_computation`: the prescribed q has Hessian error equal
to its actual shrinking-soliton defect, Ricci term and coordinate Hessians.
This is an identity, before any quantitative selfsimilar/static estimate.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The actual Hessian defect, with all cancellation and numerical factors explicit. -/
theorem almostRadialPotential_hessian_error_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (ht : t ∈ Ico a T)
    {k : ℕ} {y : Fin k → ℝ → M → ℝ} (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i t))
    (r : ℝ) (z x : M) :
    hessTensorAt (g t) (almostRadialPotential g K T r z y t) x - (2 : ℝ) •
      (metricTensor0S (g t) x - ∑ i : Fin k,
        (differential1FormFun (I := I) (y i t) x).product
          (differential1FormFun (I := I) (y i t) x)) =
      (4 * (T - t)) • (metricRicciAt (g t) x +
        hessTensorAt (g t) (kernelPotential g K t T z) x -
        (1 / (2 * (T - t))) • metricTensor0S (g t) x) -
      (4 * (T - t)) • metricRicciAt (g t) x -
      (2 : ℝ) • ∑ i : Fin k, y i t x • hessTensorAt (g t) (y i t) x := by
  have hf := kernelPotential_contMDiff hK ht.1 ht.2 hTb z
  unfold almostRadialPotential
  rw [hessTensorAt_affine_sub_sum_sq (g t) hf hy]
  rw [Finset.sum_add_distrib]
  ext V
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
  field_simp [(sub_pos.mpr ht.2).ne']
  ring

end RicciFlow.Bamler.Structure
