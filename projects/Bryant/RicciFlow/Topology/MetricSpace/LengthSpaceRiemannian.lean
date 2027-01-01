/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Topology.MetricSpace.LengthSpace
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Riemannian manifolds are length spaces

A manifold whose extended distance is the Riemannian distance (`IsRiemannianManifold`), the
infimum of the lengths of `C¹` paths, is a length space in the sense of `IsLengthSpace`: the
variation of a `C¹` path is at most its Riemannian length, since each chord is at most the
Riemannian length of the corresponding arc, and the Riemannian length is additive. No
completeness or connectedness is assumed; points in different components are at distance `∞`
on both sides.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `eVariationOn_le_pathELength`, private
`sum_pathELength_eq` from `eVariationOn_le_pathELength` in `Geometry/Metric/Path/Variation.lean`.
Changes: the same statement in `CMDiff` notation; the telescoping step is factored out as
`sum_pathELength_eq`.
-/

open Set Manifold Bundle
open scoped ENNReal ContDiff Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

namespace Manifold

/-- The Riemannian length additivity along a partition. -/
private theorem sum_pathELength_eq {γ : ℝ → M} {u : ℕ → ℝ} (hu : Monotone u) (n : ℕ) :
    ∑ i ∈ Finset.range n, pathELength I γ (u i) (u (i + 1)) = pathELength I γ (u 0) (u n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pathELength_add (hu (Nat.zero_le n)) (hu (Nat.le_succ n))]

/-- The variation of a `C¹` path on `[a, b]` is at most its Riemannian length there. -/
theorem eVariationOn_le_pathELength [IsRiemannianManifold I M] {γ : ℝ → M} {a b : ℝ}
    (hγ : CMDiff[Icc a b] 1 γ) :
    eVariationOn γ (Icc a b) ≤ pathELength I γ a b := by
  refine iSup_le fun p => ?_
  obtain ⟨n, u, hu, us⟩ := p
  calc ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
      ≤ ∑ i ∈ Finset.range n, pathELength I γ (u i) (u (i + 1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [edist_comm, IsRiemannianManifold.out (I := I)]
        exact riemannianEDist_le_pathELength
          (hγ.mono (Icc_subset_Icc (us i).1 (us (i + 1)).2)) rfl rfl (hu (Nat.le_succ i))
    _ = pathELength I γ (u 0) (u n) := sum_pathELength_eq hu n
    _ ≤ pathELength I γ a b := pathELength_mono (us 0).1 (us n).2

end Manifold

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
