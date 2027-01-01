/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSeparationAlgebra
import RicciFlow.Geometry.Operator.Gradient.DifferenceControl
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity

/-! # The actual potential bound at a separation good point -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- At a point satisfying the two actual scalar-defect bounds and the
small scaled-gradient difference, a bound on the later potential controls
the other potential independently of the small time scale. Selecting such
a point from the integrated estimates is a separate geometric task. -/
theorem kernelPotential_le_of_separation_good_point
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s U V r ρ Y Z : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (hUb : U ≤ b) (p q x : M)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hτj : ρ ≤ V - s) (horder : V ≤ U)
    (hτi : U - s ≤ 2 * ρ) (hR : -1 ≤ metricScalarAt (g s) x)
    (hWi : -Y ≤ pointedNashEntropy g K (U - r ^ 2) U p)
    (hWj : pointedNashEntropy g K (V - r ^ 2) V q ≤ 0)
    (hfi : kernelPotential g K s U p x ≤ Z)
    (hei : |-(U - s) * (normGradSqFun (g s) (kernelPotential g K s U p) x +
      metricScalarAt (g s) x) + kernelPotential g K s U p x -
        pointedNashEntropy g K (U - r ^ 2) U p| ≤ 1)
    (hej : |-(V - s) * (normGradSqFun (g s) (kernelPotential g K s V q) x +
      metricScalarAt (g s) x) + kernelPotential g K s V q x -
        pointedNashEntropy g K (V - r ^ 2) V q| ≤ 1)
    (hgrad : normGradSqFun (g s) (fun y => (U - s) * kernelPotential g K s U p y -
      (V - s) * kernelPotential g K s V q y) x ≤ 3 * ρ) :
    kernelPotential g K s V q x ≤ 22 * (1 + |Y| + |Z|) := by
  have hsV : s < V := sub_pos.mp (hρ.1.trans_le hτj)
  have hsU : s < U := hsV.trans_le horder
  have hVb : V ≤ b := horder.trans hUb
  have hi := (kernelPotential_contMDiff hK has hsU hUb p).mdifferentiableAt (by simp) (x := x)
  have hj := (kernelPotential_contMDiff hK has hsV hVb q).mdifferentiableAt (by simp) (x := x)
  have hscaled := scaled_normGradSqFun_le_of_difference (g s) hi hj (U - s) (V - s)
  apply potential_le_of_scalar_defects_and_scaled_gradient_bound hρ hτj
    (sub_le_sub_right horder s) hτi hR
    (normGradSqFun_nonneg (g s) (kernelPotential g K s U p) x)
    (normGradSqFun_nonneg (g s) (kernelPotential g K s V q) x) hWi hWj hfi
  · convert hei using 1
    congr 1
    ring
  · convert hej using 1
    congr 1
    ring
  · linarith only [hscaled, hgrad]

end RicciFlow.Bamler.Structure
