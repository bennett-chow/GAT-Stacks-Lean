/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AdjointKernel
import RicciFlow.Algebra.Representation.FilteredNilpotence
import RicciFlow.Analysis.NormedAlgebra.ExponentialInvariantSubspace
import Mathlib.Algebra.Lie.Nilpotent

/-! # Nilpotent tangent algebra implies nilpotent connected Lie group

The actual adjoint representation preserves the lower central filtration and
is identity on each successive quotient. This follows from the actual
adjoint-exponential identity and connected exponential generation. The finite
filtration then forces group nilpotence, since the adjoint kernel is central.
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

private def adjointLieHom (g : G) : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I G where
  __ := adjointRepresentation (I := I) (G := G) g
  map_lie' := adjointContinuous_map_lie g _ _

omit [T2Space G] [I.Boundaryless] [PreconnectedSpace G] in
/-- Actual adjoint maps preserve each lower central ideal. -/
theorem adjoint_mem_lowerCentralSeries (g : G) (k : ℕ) {x : GroupLieAlgebra I G}
    (hx : x ∈ LieModule.lowerCentralSeries ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) k) :
    adjointContinuous (I := I) g x ∈
      LieModule.lowerCentralSeries ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) k :=
  LieIdeal.map_lowerCentralSeries_le k (f := adjointLieHom g) (LieIdeal.mem_map hx)

omit [PreconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- For an actual group exponential, its adjoint defect lowers the canonical
lower central filtration by one. -/
theorem adjoint_exp_sub_mem_lowerCentralSeries (v : GroupLieAlgebra I G) (k : ℕ)
    {x : GroupLieAlgebra I G}
    (hx : x ∈ LieModule.lowerCentralSeries ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) k) :
    adjointContinuous (I := I) (exp v) x - x ∈
      LieModule.lowerCentralSeries ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) (k + 1) := by
  let J := LieModule.lowerCentralSeries ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) (k + 1)
  let W : Submodule ℝ E := J.toSubmodule
  have hA : ∀ y ∈ W, tangentAdjoint v y ∈ W := by
    intro y hy
    exact J.lie_mem hy
  have hv : tangentAdjoint v x ∈ W := by
    change ⁅v, x⁆ ∈ LieModule.lowerCentralSeries ℝ (GroupLieAlgebra I G)
      (GroupLieAlgebra I G) (k + 1)
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top v) hx
  have he := (tangentAdjoint v).exp_apply_sub_mem W W.closed_of_finiteDimensional hA hv
  rw [adjoint_exp]
  exact he

/-- On a connected group, every actual adjoint defect lowers the canonical lower
central filtration by one. No nilpotence assumption is required here. -/
theorem adjoint_sub_mem_lowerCentralSeries (g : G) (k : ℕ) {x : GroupLieAlgebra I G}
    (hx : x ∈ LieModule.lowerCentralSeries ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) k) :
    adjointContinuous (I := I) g x - x ∈
      LieModule.lowerCentralSeries ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) (k + 1) := by
  let ρ := adjointRepresentation (I := I) (G := G)
  let F (k : ℕ) := (LieModule.lowerCentralSeries ℝ
    (GroupLieAlgebra I G) (GroupLieAlgebra I G) k).toSubmodule
  have hF : ∀ g k x, x ∈ F k → ρ g x ∈ F k :=
    fun g k x hx => adjoint_mem_lowerCentralSeries g k hx
  have hle : Subgroup.closure (Set.range (exp (I := I) (G := G))) ≤
      ρ.filtrationCongruence F hF 1 := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v, rfl⟩ k x hx
    exact adjoint_exp_sub_mem_lowerCentralSeries v k hx
  rw [closure_range_exp_eq_top] at hle
  exact hle (Subgroup.mem_top g) k x hx

/-- A connected finite-dimensional real Lie group whose canonical tangent Lie
algebra is nilpotent is nilpotent as an actual abstract group. -/
theorem isNilpotent_of_tangent_isNilpotent
    [LieRing.IsNilpotent (GroupLieAlgebra I G)] : Group.IsNilpotent G := by
  let ρ := adjointRepresentation (I := I) (G := G)
  let F (k : ℕ) := (LieModule.lowerCentralSeries ℝ
    (GroupLieAlgebra I G) (GroupLieAlgebra I G) k).toSubmodule
  obtain ⟨n, hn⟩ := (LieModule.isNilpotent_iff ℝ
    (GroupLieAlgebra I G) (GroupLieAlgebra I G)).mp inferInstance
  refine ρ.isNilpotent_of_filtration F rfl
    (fun i j hij => LieModule.antitone_lowerCentralSeries ℝ _ _ hij)
    (fun g k x hx => adjoint_sub_mem_lowerCentralSeries g k hx) ?_ (n := n) ?_
  · intro g hg
    apply (adjointContinuous_eq_id_iff_mem_center (I := I) g).mp
    ext x
    exact DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) x
  · exact congrArg LieSubmodule.toSubmodule hn

end LieGroup
