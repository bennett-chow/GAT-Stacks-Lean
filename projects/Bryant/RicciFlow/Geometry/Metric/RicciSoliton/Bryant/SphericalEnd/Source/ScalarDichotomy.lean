/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.GeometricModel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.ScalarPositivity
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ScalarLowerBound

/-! # Scalar curvature before construction of an end

On the original complete smooth steady model, the scalar curvature is nonnegative.
A single positive scalar value implies positivity everywhere. In the other case
the full Ricci tensor vanishes. This uses the complete-soliton lower bound and
the strong minimum principle for Hamilton's steady scalar equation.
-/

open Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
noncomputable section
namespace BryantBlueprint.SmoothCylindricalModel
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

theorem scalar_nonneg (H : SmoothCylindricalModel g f) (x : M) : 0 ≤ metricScalarAt g x := by
  simpa using gradientRicciSoliton_scalar_lower_bound g (-f) 0 H.complete H.steady x

theorem scalar_positive_of_positive_at (H : SmoothCylindricalModel g f)
    {q : M} (hq : 0 < metricScalarAt g q) (x : M) : 0 < metricScalarAt g x := by
  let _ := H.connected
  by_contra! hx
  have hz := le_antisymm hx (H.scalar_nonneg x)
  have he := scalar_eq_of_attained_min H.steady x (fun y => hz.trans_le (H.scalar_nonneg y)) q
  linarith

theorem positive_scalar_or_ricci_flat (H : SmoothCylindricalModel g f) :
    (∀ x, 0 < metricScalarAt g x) ∨ (∀ x, metricRicciAt g x = 0) := by
  by_cases h : ∃ q, 0 < metricScalarAt g q
  · obtain ⟨q, hq⟩ := h
    exact Or.inl (H.scalar_positive_of_positive_at hq)
  · push Not at h
    let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
    have hz : R = ContMDiffMap.const 0 :=
      ContMDiffMap.ext (fun x => le_antisymm (h x) (H.scalar_nonneg x))
    right
    intro x
    have hL := gradientRicciSoliton_weightedLaplacian_scalar H.steady x
    change weightedLaplacian g (-f) R x = _ at hL
    have hgrad : gradFun g (⇑(ContMDiffMap.const (I := I₄) (I' := 𝓘(ℝ, ℝ))
        (n := ∞) (M := M) (0 : ℝ))) x = 0 :=
      gradFun_const g 0 x
    rw [hz, weightedLaplacian_apply, Δ_g_const, hgrad, map_zero] at hL
    apply (normSq0S_eq_zero_iff g x 2 _).mp
    linarith

/-- A globally bounded gradient in the physical metric, even before selecting the
positive Hamilton scale or fixing the additive constant of the potential. -/
theorem exists_energy_and_gradient_bound (H : SmoothCylindricalModel g f) :
    ∃ C ≥ 0, (∀ x, hamiltonEnergy g f x = C) ∧ (∀ x, normGradSqFun g f x ≤ C) := by
  let _ := H.connected
  obtain ⟨C, he⟩ := constant_hamiltonEnergy H.steady
  have hb x : normGradSqFun g f x ≤ C := by
    rw [← he x, hamiltonEnergy]
    exact le_add_of_nonneg_left (H.scalar_nonneg x)
  obtain ⟨o⟩ := (inferInstance : Nonempty M)
  exact ⟨C, (metric_inner_self_nonneg g o _).trans (hb o), he, hb⟩

end BryantBlueprint.SmoothCylindricalModel
