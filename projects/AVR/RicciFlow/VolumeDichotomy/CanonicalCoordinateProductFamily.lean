/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ProductVerticalFlow
import RicciFlow.VolumeDichotomy.ProductCoordinateGradient

/-! # The same actual canonical-coordinate product for a whole metric family -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- An actual initial canonical-coordinate product extends to the same global
product for the family. Completeness and the normal-flow identity are derived
from the actual global product lines; neither is a premise. -/
theorem pullbackMetric_family_eq_product_of_canonical_coordinate
    {A : Type*} (g : A → SmoothRiemannianMetric I M) (a₀ : A)
    (h₀ : SmoothRiemannianMetric J N) (Φ : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ, ℝ), I⟯ M)
    (c : C^∞⟮I, M; ℝ⟯) (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hbase : Diffeomorph.pullbackMetricCross (g a₀) Φ =
      h₀.prod (euclideanMetric (E := ℝ)))
    (hcoord : ∀ n r, c (Φ (n, r)) = r)
    (hgrad : ∀ x, X x = gradientFun (g a₀) c x)
    (hparallel : ∀ a x, ∀ v : TangentSpace I x, (LeviCivita (g a)) X x v = 0)
    (hdual : ∀ a x, ∀ v : TangentSpace I x,
      (g a).inner x (X x) v = (g a₀).inner x (X x) v) :
    ∀ a, Diffeomorph.pullbackMetricCross (g a) Φ =
      ((Diffeomorph.pullbackMetricCross (g a) Φ).sliceFst 0).prod (euclideanMetric (E := ℝ)) := by
  have hvone (n : N) (t : ℝ) :
      mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, t) (0, 1) = X (Φ (n, t)) :=
    (product_vertical_eq_coordinate_gradient (g a₀) h₀ Φ c hbase hcoord n t).trans
      (hgrad (Φ (n, t))).symm
  have hv (n : N) (t r : ℝ) :
      mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, t) (0, r) = r • X (Φ (n, t)) := by
    calc
      _ = mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, t) (r • (0, 1)) := by
        congr 1
        change (0, r) = ((r : ℝ) • (0 : TangentSpace J n), r * 1)
        simp
      _ = r • mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, t) (0, 1) := map_smul _ r _
      _ = r • X (Φ (n, t)) := congrArg (r • ·) (hvone n t)
  let hc := product_vertical_complete Φ X hv
  exact pullbackMetric_family_eq_product_of_common_parallel_section g a₀ h₀ Φ X hc
    (product_vertical_eq_curveAt Φ X hc hv) hv hbase hparallel hdual
end RicciFlow.VolumeDichotomy
