/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.HomUnique
import RicciFlow.Geometry.LieGroup.AdjointExponential
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Lie.Abelian

/-! # The kernel of the actual adjoint action

On a connected Lie group the kernel of the actual adjoint representation is
exactly the center. Central tangent vectors exponentiate to central elements;
an abelian tangent Lie algebra therefore gives a commutative connected group.
-/

noncomputable section
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] [PreconnectedSpace G]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : NormedAlgebra ℚ (E →L[ℝ] E) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

omit [FiniteDimensional ℝ E] [T2Space G] [I.Boundaryless] [PreconnectedSpace G]
  [LieGroup I ∞ G] in
/-- A central group element has trivial actual adjoint action, without a
connectedness assumption. -/
theorem adjointContinuous_eq_id_of_mem_center {g : G} (hg : g ∈ Subgroup.center G) :
    adjointContinuous (I := I) g = ContinuousLinearMap.id ℝ _ := by
  have he : (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
    apply MonoidHom.ext
    intro h
    change g * h * g⁻¹ = h
    rw [← Subgroup.mem_center_iff.mp hg h, mul_assoc, mul_inv_cancel, mul_one]
  change homTangentMap (I := I) (I' := I) (MulAut.conj g).toMonoidHom = _
  rw [he, homTangentMap_id]

/-- On a connected finite-dimensional real Lie group, trivial actual adjoint
action is equivalent to membership in the actual group center. -/
theorem adjointContinuous_eq_id_iff_mem_center (g : G) :
    adjointContinuous (I := I) g = ContinuousLinearMap.id ℝ _ ↔
      g ∈ Subgroup.center G := by
  constructor
  · intro hd
    have he : (MulAut.conj g).toMonoidHom = MonoidHom.id G :=
      hom_eq_of_homTangentMap_eq _ _ (contMDiff_conj g) contMDiff_id
        (hd.trans (homTangentMap_id (I := I) (G := G)).symm)
    apply Subgroup.mem_center_iff.mpr
    intro h
    have hh := DFunLike.congr_fun he h
    change g * h * g⁻¹ = h at hh
    have hm := congrArg (fun a : G => a * g) hh
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm.symm
  · exact adjointContinuous_eq_id_of_mem_center

omit [PreconnectedSpace G] in
/-- A commutative Lie group has abelian canonical tangent Lie algebra, including
when the group is disconnected. -/
theorem isLieAbelian_of_isMulCommutative [IsMulCommutative G] :
    IsLieAbelian (GroupLieAlgebra I G) := by
  constructor
  intro v w
  have hd := hasDerivAt_adjoint_oneParameter_apply v w
  have he : (fun t => adjointContinuous (I := I) (oneParameterCurve v t) w) =
      (fun _ : ℝ => (show E from w)) := by
    funext t
    rw [adjointContinuous_eq_id_of_mem_center (by rw [Subgroup.center_eq_top]; trivial)]
    rfl
  rw [he] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (show E from w))

/-- A central tangent vector has central actual group exponential. -/
theorem exp_mem_center_of_lie_eq_zero (v : GroupLieAlgebra I G)
    (hv : ∀ w : GroupLieAlgebra I G, ⁅v, w⁆ = 0) :
    exp v ∈ Subgroup.center G := by
  apply (adjointContinuous_eq_id_iff_mem_center (I := I) (exp v)).mp
  rw [adjoint_exp]
  have hz : tangentAdjoint v = 0 := by
    ext w
    exact hv w
  rw [hz, NormedSpace.exp_zero]
  rfl

/-- A connected finite-dimensional real Lie group with abelian canonical
tangent Lie algebra is commutative. -/
theorem mul_comm_of_isLieAbelian [IsLieAbelian (GroupLieAlgebra I G)] (g h : G) :
    g * h = h * g := by
  have hle : Subgroup.closure (Set.range (exp (I := I) (G := G))) ≤ Subgroup.center G :=
    (Subgroup.closure_le _).mpr (by
      rintro _ ⟨v, rfl⟩
      exact exp_mem_center_of_lie_eq_zero v (LieModule.IsTrivial.trivial v))
  rw [closure_range_exp_eq_top] at hle
  exact Subgroup.mem_center_iff.mp (hle (Subgroup.mem_top h)) g

end LieGroup
