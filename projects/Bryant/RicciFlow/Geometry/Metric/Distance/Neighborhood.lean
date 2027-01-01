/-
Copyright (c) 2026 The DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: The DifferentialGeometry contributors
-/
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import Mathlib.Geometry.Manifold.Riemannian.Basic

set_option linter.style.header.license "Released under Apache 2.0 license." in
/-! # Riemannian balls in neighborhoods

Backported from DifferentialGeometry revision `fd2f07fba4c6c102ba626c59153ad98da8f0d442`.
Original declarations and proofs are preserved; missing imports use project module paths.
The upstream Apache license, notices and exact source map are in
`RicciFlow/External/DifferentialGeometryBackports/`.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_riemannianBallOf_subset_of_mem_nhds
    (g : SmoothRiemannianMetric I M) (p : M) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ riemannianBallOf g p r ⊆ U := by
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : RegularSpace M := inferInstance
  obtain ⟨c, hc, hsub⟩ := setOfPred_riemannianEDist_lt_subset_nhds (I := I) hU
  refine ⟨(c : ℝ), NNReal.coe_pos.mpr hc, ?_⟩
  intro y hy
  apply hsub
  change riemannianEDistOf (I := I) g p y < ENNReal.ofReal (c : ℝ) at hy
  rw [ENNReal.ofReal_coe_nnreal] at hy
  exact hy

end DifferentialGeometry
