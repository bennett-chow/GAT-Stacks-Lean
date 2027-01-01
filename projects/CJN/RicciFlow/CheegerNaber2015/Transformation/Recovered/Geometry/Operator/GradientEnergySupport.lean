/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.GreenCentered
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! Support of the actual squared gradient, without a smoothness assumption. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual squared-gradient energy vanishes off the closed support of the scalar. -/
theorem tsupport_normGradSqFun_subset (g : SmoothRiemannianMetric I M) (f : M → ℝ) :
    tsupport (normGradSqFun g f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hxf
  have he : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxf] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hg := gradFun_eq_zero_of_eventuallyEq_zero g he
  exact hx (by simp only [normGradSqFun_def, hg, map_zero])

/-- Compact support of a scalar implies compact support of its actual energy. -/
theorem hasCompactSupport_normGradSqFun (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (normGradSqFun g f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_normGradSqFun_subset g f)
end DifferentialGeometry
