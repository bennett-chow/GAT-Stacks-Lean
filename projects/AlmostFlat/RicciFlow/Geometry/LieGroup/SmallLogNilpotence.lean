/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AdjointNilpotence
import RicciFlow.Geometry.LieGroup.NilpotentGroup
import RicciFlow.Topology.Algebra.Group.ChartNilpotent
import RicciFlow.Analysis.InnerProductSpace.SpanApproximation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Nilpotence from all small lattice logarithms

Contractive commutator representatives give an actual nilpotent small subgroup.
The adjoint logarithmic-hull theorem makes the Lie span of all its small
logarithms nilpotent. Strict approximation of one sphere by those logarithms
forces this span to be the whole Lie algebra. In particular short exponential
kernel vectors are retained even when the discrete subgroup is trivial.
-/

noncomputable section
open Set
open scoped Manifold ContDiff commutatorElement
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] [ConnectedSpace G]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
variable [c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G)]
private local instance : NormedAddCommGroup (GroupLieAlgebra I G) := c.toNormedAddCommGroup
private local instance : MetricSpace (GroupLieAlgebra I G) := c.toNormedAddCommGroup.toMetricSpace
private local instance : UniformSpace (GroupLieAlgebra I G) := c.toNormedAddCommGroup.toUniformSpace
private local instance : TopologicalSpace (GroupLieAlgebra I G) :=
  c.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
private local instance : InnerProductSpace ℝ (GroupLieAlgebra I G) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (GroupLieAlgebra I G))
private local instance : NormedSpace ℝ (GroupLieAlgebra I G) := InnerProductSpace.toNormedSpace

/-- The genuine connected Lie group and its canonical Lie algebra are nilpotent
when small commutators contract and ALL small lattice logarithms approximate
one positive-radius sphere strictly more closely than its radius. -/
theorem isNilpotent_of_contractive_logs_and_sphere_approximation
    (Γ : Subgroup G) [DiscreteTopology Γ] {n : ℕ}
    (hdim : Module.finrank ℝ E ≤ n) {κ r q ρ : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) (hρ : 0 < ρ)
    (hbracket : ∀ x y : GroupLieAlgebra I G, ‖⁅x, y⁆‖ ≤ κ * ‖x‖ * ‖y‖)
    (hradius : κ * r < InnerProductSpace.operatorExpRadius n)
    (hcomm : ∀ x y : GroupLieAlgebra I G, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ∃ z : GroupLieAlgebra I G, exp z = ⁅exp x, exp y⁆ ∧ ‖z‖ ≤ q * ‖x‖)
    (happrox : ∀ x : GroupLieAlgebra I G, ‖x‖ = ρ →
      ∃ y : GroupLieAlgebra I G, ‖y‖ ≤ r ∧ exp y ∈ Γ ∧ ‖x - y‖ < ρ) :
    LieRing.IsNilpotent (GroupLieAlgebra I G) ∧ Group.IsNilpotent G := by
  let A : Set (GroupLieAlgebra I G) := {x | ‖x‖ ≤ r ∧ exp x ∈ Γ}
  let e : GroupLieAlgebra I G ≃L[ℝ] E :=
    (show GroupLieAlgebra I G ≃ₗ[ℝ] E from LinearEquiv.refl ℝ E).toContinuousLinearEquiv
  have hexp : Continuous (fun x : GroupLieAlgebra I G => exp x) := by
    change Continuous ((fun v : E => exp (I := I) (G := G) v) ∘ e)
    exact (contMDiff_exp (I := I) (G := G)).continuous.comp e.continuous
  have hnil := Subgroup.isNilpotent_closure_of_contractive_representatives
    (fun x : GroupLieAlgebra I G => exp x) hexp exp_zero Γ hr hq0 hq1 hcomm
  have himage : exp '' A =
      {g : G | g ∈ Γ ∧ ∃ x : GroupLieAlgebra I G, ‖x‖ ≤ r ∧ exp x = g} := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.2, x, hx.1, rfl⟩
    · rintro ⟨hg, x, hx, rfl⟩
      exact ⟨x, ⟨hx, hg⟩, rfl⟩
  have : Group.IsNilpotent (Subgroup.closure (exp '' A)) := by rwa [himage]
  have hlie := isNilpotent_lieSpan_of_nilpotent_expSubgroup hdim hκ hbracket A
    (fun x hx => (mul_le_mul_of_nonneg_left hx.1 hκ).trans_lt hradius)
  let L := LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I G) A
  have htop : L.toSubmodule = ⊤ := by
    apply Submodule.eq_top_of_strict_sphere_approximation _ hρ
    intro x hx
    obtain ⟨y, hyr, hyΓ, hdist⟩ := happrox x hx
    exact ⟨y, LieSubalgebra.subset_lieSpan ⟨hyr, hyΓ⟩, hdist⟩
  have hL : L = ⊤ := LieSubalgebra.toSubmodule_injective htop
  have ht : LieRing.IsNilpotent (⊤ : LieSubalgebra ℝ (GroupLieAlgebra I G)) := hL ▸ hlie
  have : LieRing.IsNilpotent (GroupLieAlgebra I G) :=
    LieSubalgebra.topEquiv.nilpotent_iff_equiv_nilpotent.mp ht
  exact ⟨inferInstance, isNilpotent_of_tangent_isNilpotent (I := I)⟩

end LieGroup
