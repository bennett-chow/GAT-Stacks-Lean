/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.SmallLogNilpotence
import RicciFlow.Geometry.LieGroup.TangentBracket
import RicciFlow.Analysis.InnerProductSpace.CoreRecovery

/-! # Small-logarithm nilpotence in the original model norm

This adapter preserves the original inner-product model norm exactly. All
logarithms, bracket bounds and approximation radii use that single norm.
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

/-- The small-logarithm criterion in the actual model inner-product norm. -/
theorem isNilpotent_of_model_contractive_logs_and_sphere_approximation
    (Γ : Subgroup G) [DiscreteTopology Γ] {n : ℕ}
    (hdim : Module.finrank ℝ E ≤ n) {κ r q ρ : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) (hρ : 0 < ρ)
    (hbracket : ∀ x y : E, ‖tangentBracket (I := I) (G := G) x y‖ ≤ κ * ‖x‖ * ‖y‖)
    (hradius : κ * r < InnerProductSpace.operatorExpRadius n)
    (hcomm : ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ∃ z : E, exp (I := I) (G := G) z =
        ⁅exp (I := I) (G := G) x, exp (I := I) (G := G) y⁆ ∧ ‖z‖ ≤ q * ‖x‖)
    (happrox : ∀ x : E, ‖x‖ = ρ →
      ∃ y : E, ‖y‖ ≤ r ∧ exp (I := I) (G := G) y ∈ Γ ∧ ‖x - y‖ < ρ) :
    LieRing.IsNilpotent (GroupLieAlgebra I G) ∧ Group.IsNilpotent G := by
  let : InnerProductSpace.Core ℝ (GroupLieAlgebra I G) :=
    InnerProductSpace.toCore (𝕜 := ℝ) (E := E)
  have hh := isNilpotent_of_contractive_logs_and_sphere_approximation
    (I := I) Γ hdim hκ hr hq0 hq1 hρ
  have hnorm (x : E) :
      @norm E (InnerProductSpace.toCore (𝕜 := ℝ) (E := E)).toNormedAddCommGroup.toNorm x = ‖x‖ := by
    rw [InnerProductSpace.toCore_toNormedAddCommGroup]
  let N : E → ℝ := fun x =>
    @norm E (InnerProductSpace.toCore (𝕜 := ℝ) (E := E)).toNormedAddCommGroup.toNorm x
  change (∀ x y : E, N (tangentBracket (I := I) (G := G) x y) ≤ κ * N x * N y) →
    κ * r < InnerProductSpace.operatorExpRadius n →
    (∀ x y : E, N x ≤ r → N y ≤ r → ∃ z : E,
      exp (I := I) (G := G) z = ⁅exp (I := I) (G := G) x, exp (I := I) (G := G) y⁆ ∧
        N z ≤ q * N x) →
    (∀ x : E, N x = ρ → ∃ y : E, N y ≤ r ∧ exp (I := I) (G := G) y ∈ Γ ∧
      N (x - y) < ρ) → _ at hh
  have hN : N = norm := funext hnorm
  rw [hN] at hh
  exact hh hbracket hradius hcomm happrox

end LieGroup
