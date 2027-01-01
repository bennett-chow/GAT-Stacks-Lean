/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialHessian
import RicciFlow.Bamler.Entropy.PointedSolitonDefect
import RicciFlow.Geometry.Metric.TensorFiniteSum
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-! # Pointwise almost-radial Hessian energy

The exact tensor identity and finite weighted Cauchy--Schwarz separate the
three actual energies used in Bamler III `eq_nab2_q_computation`.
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

/-- The squared actual Hessian error is controlled by soliton, Ricci and
coordinate Hessian energies, with no smallness or curvature sign assumption. -/
theorem almostRadialPotential_hessian_error_sq_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (ht : t ∈ Ico a T)
    {k : ℕ} {y : Fin k → ℝ → M → ℝ} (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i t))
    (r : ℝ) (z x : M) :
    normSq0S (g t) x 2
      (hessTensorAt (g t) (almostRadialPotential g K T r z y t) x - (2 : ℝ) •
        (metricTensor0S (g t) x - ∑ i : Fin k,
          (differential1FormFun (I := I) (y i t) x).product
            (differential1FormFun (I := I) (y i t) x))) ≤
      64 * (T - t) ^ 2 * kernelSolitonDefectSq g K t T z x +
      64 * (T - t) ^ 2 * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
      8 * (∑ i : Fin k, y i t x ^ 2) *
        ∑ i : Fin k, normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x) := by
  rw [almostRadialPotential_hessian_error_eq hK hTb ht hy]
  let A := metricRicciAt (g t) x + hessTensorAt (g t) (kernelPotential g K t T z) x -
    (1 / (2 * (T - t))) • metricTensor0S (g t) x
  let B := metricRicciAt (g t) x
  let C := ∑ i : Fin k, y i t x • hessTensorAt (g t) (y i t) x
  have hfirst := normSq0S_sub_le (g t) x 2
    ((4 * (T - t)) • A - (4 * (T - t)) • B) ((2 : ℝ) • C)
  have hsecond := normSq0S_sub_le (g t) x 2 ((4 * (T - t)) • A) ((4 * (T - t)) • B)
  have hsum := normSq0S_sum_smul_le (g t) x 2 (fun i : Fin k => y i t x)
    (fun i : Fin k => hessTensorAt (g t) (y i t) x)
  simp only [normSq0S_smul] at hfirst hsecond
  change normSq0S (g t) x 2 (((4 * (T - t)) • A - (4 * (T - t)) • B) - 2 • C) ≤ _
  change normSq0S (g t) x 2 C ≤ _ at hsum
  change _ ≤ 64 * (T - t) ^ 2 * normSq0S (g t) x 2 A +
    64 * (T - t) ^ 2 * normSq0S (g t) x 2 B +
    8 * (∑ i : Fin k, y i t x ^ 2) *
      ∑ i : Fin k, normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  nlinarith only [hfirst, hsecond, hsum]

end RicciFlow.Bamler.Structure
