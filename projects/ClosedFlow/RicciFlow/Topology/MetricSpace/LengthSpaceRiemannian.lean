/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Topology.MetricSpace.LengthSpace
import Mathlib.Geometry.Manifold.Riemannian.Basic
import DifferentialGeometry.Geometry.Metric.Path.Variation

/-!
# Riemannian manifolds are length spaces

A manifold whose extended distance is the Riemannian distance (`IsRiemannianManifold`), the
infimum of the lengths of `C¹` paths, is a length space in the sense of `IsLengthSpace`: the
variation of a `C¹` path is at most its Riemannian length, since each chord is at most the
Riemannian length of the corresponding arc, and the Riemannian length is additive. No
completeness or connectedness is assumed; points in different components are at distance `∞`
on both sides.

## Attribution

The `C¹` variation bound `Manifold.eVariationOn_le_pathELength` is used directly from
DifferentialGeometry (https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`, file `Geometry/Metric/Path/Variation.lean`),
licensed under the Apache License 2.0; see `NOTICE` at the repository root. An earlier adapted
copy in this file was removed in favour of the upstream declaration.
-/

open Set Manifold Bundle
open scoped ENNReal ContDiff Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **A Riemannian manifold is a length space**: its extended distance, the infimum of the
Riemannian lengths of `C¹` paths, is also the infimum of the variations of continuous paths. -/
theorem IsRiemannianManifold.isLengthSpace (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] :
    IsLengthSpace M := by
  refine isLengthSpace_iff.2 fun x y r hr => ?_
  rw [IsRiemannianManifold.out (I := I) x y] at hr
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  let p : Path x y :=
    { toFun := fun t => γ t
      continuous_toFun := hγ.continuousOn.comp_continuous continuous_subtype_val
        fun t => t.2
      source' := hγ0
      target' := hγ1 }
  refine ⟨p, lt_of_le_of_lt ?_ hlen⟩
  have heq : EqOn p.extend γ (Icc 0 1) := fun t ht => by
    rw [show t = ((⟨t, ht⟩ : Icc (0 : ℝ) 1) : ℝ) from rfl, p.extend_extends']
    rfl
  rw [Path.eLength, eVariationOn.eq_of_eqOn heq]
  exact eVariationOn_le_pathELength hγ
