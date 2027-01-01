/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.SmallLogNativeNorm
import RicciFlow.Geometry.LieGroup.ExponentialCommutator

/-! # Nilpotence from actual small lattice logarithms

The contraction hypothesis is discharged using the actual exponential
commutator estimate. Only the quantitative sphere approximation remains to
be supplied by the short quotient-path argument.
-/

noncomputable section
open scoped Manifold ContDiff commutatorElement
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] [ConnectedSpace G]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- Actual small exponential logarithms approximating one sphere force both
canonical Lie-algebra and connected Lie-group nilpotence. The radius bounds
use the actual tangent bracket in the original model norm. -/
theorem isNilpotent_of_small_log_sphere_approximation
    (Γ : Subgroup G) [DiscreteTopology Γ] {n : ℕ}
    (hdim : Module.finrank ℝ E ≤ n) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hsmall : ‖tangentBracket (I := I) (G := G)‖ * r ≤ 1 / 64)
    (hradius : ‖tangentBracket (I := I) (G := G)‖ * r <
      InnerProductSpace.operatorExpRadius n)
    (happrox : ∀ x : E, ‖x‖ = ρ →
      ∃ y : E, ‖y‖ ≤ r ∧ exp (I := I) (G := G) y ∈ Γ ∧ ‖x - y‖ < ρ) :
    LieRing.IsNilpotent (GroupLieAlgebra I G) ∧ Group.IsNilpotent G := by
  let k := ‖tangentBracket (I := I) (G := G)‖
  apply isNilpotent_of_model_contractive_logs_and_sphere_approximation Γ hdim
    (norm_nonneg _) hr (q := 8 * k * r) (by dsimp [k]; positivity)
    (by change k * r ≤ _ at hsmall; nlinarith) hρ
    (fun x y => norm_lie_le_tangentBracket x y) hradius _ happrox
  intro x y hx hy
  obtain ⟨z, _, hz, hnorm⟩ := exists_exp_commutator_log hr hsmall x y hx hy
  refine ⟨z, hz, ?_⟩
  calc
    ‖z‖ ≤ 8 * k * ‖x‖ * ‖y‖ := hnorm
    _ ≤ 8 * k * ‖x‖ * r := mul_le_mul_of_nonneg_left hy (by dsimp [k]; positivity)
    _ = (8 * k * r) * ‖x‖ := by ring

end LieGroup
