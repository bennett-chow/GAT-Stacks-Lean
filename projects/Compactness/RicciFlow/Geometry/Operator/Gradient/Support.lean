/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Topology.Algebra.Support

/-! # Support of actual metric gradients

Derivative locality makes the actual gradient vanish off the topological support,
even without a differentiability hypothesis. Consequently the gradient energy
has support inside the same closed set.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `gradientFun_eq_zero_of_notMem_tsupport` and
`tsupport_inner_gradientFun_self_subset` from `tsupport_gradientFun_subset` in
`Topology/VectorField/Spanning.lean`. Changes: DifferentialGeometry's proof is split into a
pointwise vanishing lemma and the support inclusion, stated for the gradient energy g(∇f, ∇f) in
place of the gradient.
-/
set_option autoImplicit false
noncomputable section
open Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual metric gradient vanishes away from the topological support. -/
theorem gradientFun_eq_zero_of_notMem_tsupport
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) :
    gradientFun g f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hx
  apply gradientFun_eq_zero_of_mfderiv_eq_zero
  rw [he.mfderiv_eq]
  simp only [mfderiv_const, ContinuousLinearMap.comp_zero]

/-- The metric-gradient energy has topological support inside that of the function. -/
theorem tsupport_inner_gradientFun_self_subset
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) :
    tsupport (fun x => g.inner x (gradientFun g f x) (gradientFun g f x)) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hxf
  apply hx
  change g.inner x (gradientFun g f x) (gradientFun g f x) = 0
  rw [gradientFun_eq_zero_of_notMem_tsupport g hxf, map_zero]

end RicciFlow.Geometry.Operator
