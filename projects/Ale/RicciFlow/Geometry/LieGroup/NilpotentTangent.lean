/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AdjointNilpotence
import RicciFlow.Geometry.LieGroup.NilpotentGroup
import RicciFlow.Analysis.InnerProductSpace.FiniteDimensionalCore
import RicciFlow.Analysis.InnerProductSpace.SpanApproximation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Abstract group nilpotence implies canonical tangent nilpotence

Small vectors span the full tangent algebra. Their actual exponentials lie in
the given nilpotent group, so the proved adjoint logarithmic-hull criterion
makes that entire algebra nilpotent. The auxiliary positive core is chosen
internally; the public conclusion retains the original canonical bracket and
requires no metric, radius or integration hypothesis.
-/

noncomputable section
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

section Core
variable [c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G)]
private local instance : NormedAddCommGroup (GroupLieAlgebra I G) := c.toNormedAddCommGroup
private local instance : MetricSpace (GroupLieAlgebra I G) := c.toNormedAddCommGroup.toMetricSpace
private local instance : UniformSpace (GroupLieAlgebra I G) := c.toNormedAddCommGroup.toUniformSpace
private local instance : TopologicalSpace (GroupLieAlgebra I G) :=
  c.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
private local instance : InnerProductSpace ℝ (GroupLieAlgebra I G) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (GroupLieAlgebra I G))
private local instance : NormedSpace ℝ (GroupLieAlgebra I G) := InnerProductSpace.toNormedSpace

private theorem tangent_nilpotent_with_core [Group.IsNilpotent G] :
    LieRing.IsNilpotent (GroupLieAlgebra I G) := by
  let κ := ‖LieAlgebra.continuousAdjoint (L := GroupLieAlgebra I G)‖
  have hκ : 0 ≤ κ := (LieAlgebra.continuousAdjoint (L := GroupLieAlgebra I G)).opNorm_nonneg
  have hbracket (x y : GroupLieAlgebra I G) : ‖⁅x, y⁆‖ ≤ κ * ‖x‖ * ‖y‖ := by
    exact ((LieAlgebra.continuousAdjoint x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (LieAlgebra.continuousAdjoint.le_opNorm x) (norm_nonneg y))
  let R := InnerProductSpace.operatorExpRadius (Module.finrank ℝ E)
  have hR : 0 < R := InnerProductSpace.operatorExpRadius_pos _
  let A : Set (GroupLieAlgebra I G) := {x | κ * ‖x‖ < R}
  have hnil := isNilpotent_lieSpan_of_exp_mem_nilpotent_subgroup
    (I := I) (G := G) le_rfl hκ hbracket A (fun _ hx => hx) (⊤ : Subgroup G)
    (fun _ _ => Subgroup.mem_top _)
  let L := LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I G) A
  let r := R / (κ + 1)
  have hr : 0 < r := div_pos hR (by positivity)
  have hkr : κ * r < R := by
    have he : r * (κ + 1) = R := div_mul_cancel₀ R (by positivity)
    nlinarith
  have htop : L.toSubmodule = ⊤ := by
    apply Submodule.eq_top_of_strict_sphere_approximation _ hr
    intro x hx
    refine ⟨x, LieSubalgebra.subset_lieSpan ?_, ?_⟩
    · change κ * ‖x‖ < R
      rwa [hx]
    · simpa only [sub_self, norm_zero] using hr
  have hL : L = ⊤ := LieSubalgebra.toSubmodule_injective htop
  have ht : LieRing.IsNilpotent (⊤ : LieSubalgebra ℝ (GroupLieAlgebra I G)) := hL ▸ hnil
  exact LieSubalgebra.topEquiv.nilpotent_iff_equiv_nilpotent.mp ht

end Core

/-- An abstractly nilpotent finite-dimensional real Lie group has a nilpotent
canonical tangent Lie algebra. Connectedness is unnecessary in this direction. -/
theorem tangent_isNilpotent_of_isNilpotent [Group.IsNilpotent G] :
    LieRing.IsNilpotent (GroupLieAlgebra I G) := by
  let _ : InnerProductSpace.Core ℝ (GroupLieAlgebra I G) :=
    FiniteDimensional.innerProductCore
  exact tangent_nilpotent_with_core (I := I) (G := G)

/-- For a connected finite-dimensional real Lie group, ordinary abstract group
nilpotence and nilpotence of its canonical tangent Lie algebra are equivalent. -/
theorem isNilpotent_iff_tangent_isNilpotent [PreconnectedSpace G] :
    Group.IsNilpotent G ↔ LieRing.IsNilpotent (GroupLieAlgebra I G) := by
  constructor
  · intro h
    let _ := h
    exact tangent_isNilpotent_of_isNilpotent (I := I) (G := G)
  · intro h
    let _ := h
    exact isNilpotent_of_tangent_isNilpotent (I := I) (G := G)

end LieGroup
