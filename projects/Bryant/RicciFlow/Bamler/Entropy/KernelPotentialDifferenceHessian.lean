/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialDifference
import RicciFlow.Geometry.Operator.Hessian.SolitonDifference

/-! # The Hessian of the actual two-pole test function -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The actual test Hessian is a difference of the two soliton tensors
plus the pole-time difference times Ricci. The entropy correction is
spatially constant and disappears from this identity. -/
theorem hessTensorAt_kernelPotentialDifference_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t T U : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t)
    (htT : t < T) (htU : t < U) (hTb : T ≤ b) (hUb : U ≤ b)
    (r : ℝ) (p q x : M) :
    hessTensorAt (g t) (kernelPotentialDifference g K T U r p q t) x =
      (U - t) • (metricRicciAt (g t) x + hessTensorAt (g t) (kernelPotential g K t U q) x -
        (1 / (2 * (U - t))) • metricTensor0S (g t) x) -
      (T - t) • (metricRicciAt (g t) x + hessTensorAt (g t) (kernelPotential g K t T p) x -
        (1 / (2 * (T - t))) • metricTensor0S (g t) x) + (T - U) • metricRicciAt (g t) x := by
  have hdiff : (T - t) - (U - t) = T - U := by ring
  have hh := hessTensorAt_potential_difference_eq (g t)
    (kernelPotential_contMDiff hK hat htU hUb q)
    (kernelPotential_contMDiff hK hat htT hTb p)
    (sub_pos.mpr htU).ne' (sub_pos.mpr htT).ne'
    (-((pointedNashEntropy g K (U - r ^ 2) U q -
      pointedNashEntropy g K (T - r ^ 2) T p) * (T - t))) x
  rw [hdiff] at hh
  exact hh

/-- The Hessian-energy bound for the actual potential-difference test
function retains the squared pole-time-gap Ricci term. -/
theorem normSq_hessTensorAt_kernelPotentialDifference_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t T U : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t)
    (htT : t < T) (htU : t < U) (hTb : T ≤ b) (hUb : U ≤ b)
    (r : ℝ) (p q x : M) :
    normSq0S (g t) x 2
      (hessTensorAt (g t) (kernelPotentialDifference g K T U r p q t) x) ≤
      4 * (U - t) ^ 2 * normSq0S (g t) x 2
        (metricRicciAt (g t) x + hessTensorAt (g t) (kernelPotential g K t U q) x -
          (1 / (2 * (U - t))) • metricTensor0S (g t) x) +
      4 * (T - t) ^ 2 * normSq0S (g t) x 2
        (metricRicciAt (g t) x + hessTensorAt (g t) (kernelPotential g K t T p) x -
          (1 / (2 * (T - t))) • metricTensor0S (g t) x) +
      2 * (T - U) ^ 2 * normSq0S (g t) x 2 (metricRicciAt (g t) x) := by
  have hdiff : (T - t) - (U - t) = T - U := by ring
  have hh := normSq_hessTensorAt_potential_difference_le (g t)
    (kernelPotential_contMDiff hK hat htU hUb q)
    (kernelPotential_contMDiff hK hat htT hTb p)
    (sub_pos.mpr htU).ne' (sub_pos.mpr htT).ne'
    (-((pointedNashEntropy g K (U - r ^ 2) U q -
      pointedNashEntropy g K (T - r ^ 2) T p) * (T - t))) x
  rw [hdiff] at hh
  exact hh

end RicciFlow.Bamler.Entropy
