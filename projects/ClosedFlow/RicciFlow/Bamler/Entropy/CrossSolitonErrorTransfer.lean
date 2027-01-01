/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedScalarSolitonIntegral
import RicciFlow.MeasureTheory.Integral.WeightedComparisonConstant

/-! # Transferring actual scalar-soliton errors under measure domination -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Weighted domination transfers an actual scalar-soliton error to any
smaller measure, including a different terminal pole. Spatial integrability
is derived from the smooth potential and the actual probability kernel. -/
theorem scalar_soliton_error_integrable_and_integral_le_of_measure_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s U C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsU : s < U) (hUb : U ≤ b)
    (q : M) (W c α : ℝ) (hC : 0 ≤ C) {ν : Measure M}
    (hν : ν ≤ ENNReal.ofReal C • (conjugateKernelMeasure g K U q s).withDensity
      (fun x => ENNReal.ofReal (Real.exp (α * kernelPotential g K s U q x)))) :
    let f := kernelPotential g K s U q
    let F := fun x => |perelmanDifferentialBracket (g s) (U - s) f x - W -
      c * kernelSolitonTrace g K s U q x|
    Integrable F ν ∧ (∫ x, F x ∂ν) ≤
      C * ∫ x, F x * Real.exp (α * f x) ∂conjugateKernelMeasure g K U q s := by
  let f := kernelPotential g K s U q
  let B := kernelSolitonTrace g K s U q
  let F := fun x => |perelmanDifferentialBracket (g s) (U - s) f x - W - c * B x|
  let e := fun x => Real.exp (α * f x)
  let μ := conjugateKernelMeasure g K U q s
  let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate has hsU.le hUb q
  have hf := kernelPotential_contMDiff hK has hsU hUb q
  have hB : Continuous B :=
    (continuous_const.mul ((metricScalar_smooth (g s)).continuous.add
      (contMDiff_laplacian_leviCivita (g s) hf).continuous)).sub continuous_const
  have hF : Continuous F :=
    (((perelmanDifferentialBracket_contMDiff (g s) (U - s) hf).continuous.sub
      continuous_const).sub (continuous_const.mul hB)).abs
  have he : Continuous e := Real.continuous_exp.comp (continuous_const.mul hf.continuous)
  have hFi : Integrable (fun x => e x * F x) μ :=
    (he.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integrable_and_integral_le_of_le_smul_withDensity hC he.measurable
    (fun x => (Real.exp_pos (α * f x)).le) (fun x => abs_nonneg _) hν hFi
  refine ⟨hh.1, ?_⟩
  simpa only [mul_comm] using hh.2

end RicciFlow.Bamler.Entropy
