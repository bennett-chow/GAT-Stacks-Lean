/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AutomorphismTangent
import RicciFlow.Geometry.LieGroup.InvariantSectionalCurvature
import RicciFlow.Algebra.Lie.NilpotentRescaling

/-!
# Affine-invariant small-curvature metrics on nilpotent Lie groups

An actual smooth finite group of automorphisms of a Lie group with nilpotent
tangent Lie algebra admits invariant left-invariant metrics of arbitrarily
small sectional curvature, all bounded above by one fixed smooth metric.
The tangent action, adapted metric, smoothness and geometric curvature bound
are constructed. Descent to a compact quotient and diameter control are separate
consumers of this theorem, not assumptions encoding its conclusion.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

variable [LieRing.IsNilpotent (GroupLieAlgebra I G)]
  {Γ : Type*} [Group Γ] [Finite Γ]

/-- An actual finite smooth automorphism action preserves a family of arbitrarily
small-curvature metrics. Every affine map consisting of a left translation and
one of these automorphisms is an isometry at the differential level. The entire
family is bounded above by one metric chosen before the curvature tolerance. -/
theorem exists_affineInvariant_small_sectionalCurvature_metrics
    (ρ : Γ →* MulAut G) (hρ : ∀ a, ContMDiff I I ∞ (ρ a))
    (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G)) :
    ∃ reference : SmoothRiemannianMetric I G,
      (∀ (a : G) (b : Γ) (g : G) (v w : TangentSpace I g),
        reference.inner (a * ρ b g)
          (mfderiv I I (fun h : G => a * ρ b h) g v)
          (mfderiv I I (fun h : G => a * ρ b h) g w) = reference.inner g v w) ∧
      ∀ ε : ℝ, 0 < ε →
      ∃ metric : SmoothRiemannianMetric I G,
        (∀ (a : G) (b : Γ) (g : G) (v w : TangentSpace I g),
          metric.inner (a * ρ b g)
            (mfderiv I I (fun h : G => a * ρ b h) g v)
            (mfderiv I I (fun h : G => a * ρ b h) g w) = metric.inner g v w) ∧
        (∀ (g : G) (v : TangentSpace I g), metric.inner g v v ≤ reference.inner g v v) ∧
        (∀ (g : G) (v w : TangentSpace I g), LinearIndependent ℝ ![v, w] →
          |sectionalCurvature metric g v w| ≤ ε) := by
  let := Fintype.ofFinite Γ
  let τ := mulAutTangentRepresentation ρ hρ
  refine ⟨leftInvariantMetric (τ.averageInnerProductCore c), ?_, ?_⟩
  · intro a b g v w
    apply leftInvariantMetric_inner_mfderiv_affine _ _ (ρ b).toMonoidHom (hρ b)
    exact τ.averageInnerProductCore_invariant c b
  intro ε hε
  let κ := Real.sqrt (ε / 6)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (div_pos hε (by norm_num))
  obtain ⟨cε, hinv, hbound, hbracket⟩ :=
    τ.exists_invariant_innerProductCore_lie_le c (mulAutTangentRepresentation_map_lie ρ hρ) hκ
  refine ⟨leftInvariantMetric cε, ?_, ?_, ?_⟩
  · intro a b g v w
    apply leftInvariantMetric_inner_mfderiv_affine cε cε (ρ b).toMonoidHom (hρ b)
    exact hinv b
  · exact fun g v => leftInvariantMetric_inner_self_le cε _ hbound g v
  · intro g v w hvw
    have h := abs_sectionalCurvature_le cε hκ.le hbracket g v w hvw
    have he : 6 * κ ^ 2 = ε := by
      dsimp only [κ]
      rw [Real.sq_sqrt (div_nonneg hε.le (by norm_num))]
      ring
    exact h.trans_eq he

end LieGroup
