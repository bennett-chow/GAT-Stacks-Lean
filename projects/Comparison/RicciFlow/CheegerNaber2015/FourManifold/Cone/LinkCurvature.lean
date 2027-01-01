/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Cone.Umbilic
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.EinsteinLink
import DifferentialGeometry.Geometry.Curvature.Metric.ConstantRicci
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback

/-! # Classification of three-links of actual Ricci-flat four-dimensional smooth cones -/
noncomputable section
open Manifold Set MeasureTheory Metric.SplitCone
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Curvature Geometry.Operator Geometry.Riemannian
open Integral.Measure
universe u
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "𝓣" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {Z : Type u} [TopologicalSpace Z] [ChartedSpace V Z] [IsManifold (𝓡 3) ∞ Z]
  [T2Space Z] [SigmaCompactSpace Z] (g : SmoothRiemannianMetric (𝓡 3) Z)
  (hRic : ∀ x, ∀ v w, ricciTensor (smoothConeMetric g) x v w = 0)

include hRic in
/-- The Gauss equation gives the curvature-one tensor of the original angular metric. -/
theorem curvature_one_of_ricciFlat_smoothCone (x : Z) (u v w a : TangentSpace (𝓡 3) x) :
    metricRm04StandardAt g x u v w a =
      g.inner x u a * g.inner x v w - g.inner x u w * g.inner x v a := by
  have H := gauss_equation_of_inner_map contMDiff_positiveConeUnitSlice
    (smoothConeMetric_unitSlice_inner g) x u v w a
  have flat (v₁ v₂ v₃ v₄ : TangentSpace 𝓣 (coneUnitSlice x)) :
      metricRm04StandardAt (smoothConeMetric g) (coneUnitSlice x) v₁ v₂ v₃ v₄ = 0 := by
    rw [CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp,
      riemannOp_smoothConeMetric_eq_zero g hRic]
    exact ((smoothConeMetric g).inner (coneUnitSlice x) v₄).map_zero
  have pair (b c : ℝ) : (smoothConeMetric g).inner (coneUnitSlice x) (b, 0) (c, 0) = b * c := by
    erw [smoothConeMetric_inner g (coneUnitSlice x)]
    change b * c + (1 : ℝ) ^ 2 * g.inner x 0 0 = b * c
    rw [(g.inner x 0).map_zero, mul_zero, add_zero]
  rw [flat, zero_add] at H
  simp only [secondFundamentalForm_smoothConeUnitSlice] at H
  erw [pair, pair, neg_mul_neg, neg_mul_neg] at H
  exact H

include hRic in
/-- For the unit three-link the Einstein constant is two. -/
theorem ricci_eq_two_of_ricciFlat_smoothCone (x : Z) (v w : TangentSpace (𝓡 3) x) :
    ricciTensor g x v w = 2 * g.inner x v w := by
  have hR (X Y T W : TangentSpace (𝓡 3) x) : metricRm04StandardAt g x X Y T W =
      1 * (g.inner x Y T * g.inner x X W - g.inner x X T * g.inner x Y W) := by
    rw [curvature_one_of_ricciFlat_smoothCone g hRic]; ring
  convert ricci_of_rm g x 1 hR v w using 1; norm_num

local notation "V₄" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- A positive link volume lower bound leaves finitely many isometric three-link models
among all smooth Ricci-flat four-dimensional cones on closed connected links. -/
theorem exists_finite_link_models_of_ricciFlat_smoothCone {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0,u} V₄ 3),
      ∀ {Z : Type u} [TopologicalSpace Z] [ChartedSpace V Z] [IsManifold (𝓡 3) ∞ Z]
        [T2Space Z] [SigmaCompactSpace Z] [CompactSpace Z] [ConnectedSpace Z]
        (g : SmoothRiemannianMetric (𝓡 3) Z),
        (∀ x, ∀ a b, ricciTensor (smoothConeMetric g) x a b = 0) →
        v ≤ (riemannianVolumeMeasure (𝓡 3) Z g).real univ → ∃ D ∈ models,
          ∃ f : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ D.Q, Diffeomorph.pullbackMetricCross D.gQuot f = g := by
  obtain ⟨models, H⟩ := exists_finite_models_for_einstein_links.{u} (I := 𝓡 3) hv
  refine ⟨models, ?_⟩
  intro Z _ _ _ _ _ _ _ g hR hvol
  exact H (by simp) g (ricci_eq_two_of_ricciFlat_smoothCone g hR) hvol

end DifferentialGeometry.FourManifold
