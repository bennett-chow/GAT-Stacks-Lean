import RicciFlow.CheegerNaber2015.FourManifold.RadialLink.WarpedMetric
import RicciFlow.CheegerNaber2015.FourManifold.RadialLink.FlatTransfer
import RicciFlow.CheegerNaber2015.FourManifold.Cone.LinkCurvature

/-! The intrinsic unit-radius three-link has constant sectional curvature one. -/
noncomputable section
open Set Manifold Filter TopologicalSpace Function Metric.SplitCone
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Curvature Geometry.Operator Geometry.Connection
  Geometry.Riemannian
local notation:max "V" n:arg => EuclideanSpace ℝ (Fin n)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {Y : Type*} [MetricSpace Y] {b : Y}

/-- Gauss on the totally umbilic unit slice uses only curvature at that slice. -/
theorem link_curvature_of_flat_unit_slice {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (V 3) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    (g : SmoothRiemannianMetric (𝓡 3) Z) (x : Z)
    (hflat : ∀ u v w a : TangentSpace J (coneUnitSlice x),
      metricRm04StandardAt (smoothConeMetric g) (coneUnitSlice x) u v w a = 0)
    (u v w a : TangentSpace (𝓡 3) x) :
    metricRm04StandardAt g x u v w a =
      g.inner x u a * g.inner x v w - g.inner x u w * g.inner x v a := by
  have H := gauss_equation_of_inner_map contMDiff_positiveConeUnitSlice
    (smoothConeMetric_unitSlice_inner g) x u v w a
  have pair (s t : ℝ) : (smoothConeMetric g).inner (coneUnitSlice x) (s,0) (t,0) = s * t := by
    erw [smoothConeMetric_inner g (coneUnitSlice x)]
    change s * t + (1 : ℝ) ^ 2 * g.inner x 0 0 = s * t
    rw [(g.inner x 0).map_zero,mul_zero,add_zero]
  rw [hflat,zero_add] at H
  simp only [secondFundamentalForm_smoothConeUnitSlice] at H
  erw [pair,pair,neg_mul_neg,neg_mul_neg] at H
  exact H

/-- The metric on the actual marked unit link of the limit has constant curvature one. -/
theorem SmoothRadialRegion.unitLink_curvature [ProperSpace Y] (S : SmoothRadialRegion b) :
    letI := S.linkAtlas; letI := S.linkManifold
    ∀ x : radialUnitLink b, ∀ u v w z : TangentSpace (𝓡 3) x,
      metricRm04StandardAt S.linkMetric x u v w z = S.linkMetric.inner x u z *
        S.linkMetric.inner x v w - S.linkMetric.inner x u w * S.linkMetric.inner x v z := by
  let := S.atlas
  let := S.manifold
  let := S.linkAtlas
  let := S.linkManifold
  obtain ⟨D⟩ := S.nonempty_radialDilation (by norm_num : 0 < (1 / 2 : ℝ) ^ 2)
    (by norm_num : (2 : ℝ) ^ 2 < 16)
  let O : Opens (positiveRadius × radialUnitLink b) :=
    ⟨{p | (1 / 2 : ℝ) < p.1.val ∧ p.1.val < 2},
      isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst)⟩
  have hmap := D.coneMap_isometric_differential (by norm_num) (by norm_num) (by norm_num)
  intro x
  apply link_curvature_of_flat_unit_slice
  intro u v w a
  have h := metricRm04_of_local_isometric_differential (smoothConeMetric S.linkMetric) S.metric O
    D.smooth_coneMap (by simp) (fun p hp => hmap p.1 hp p.2) (coneUnitSlice x)
    (by constructor <;> norm_num [coneUnitSlice]) u v w a
  rw [h,CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp,S.flat]
  simp

/-- The native Ricci tensor of the induced three-link equals twice the induced metric. -/
theorem SmoothRadialRegion.unitLink_einstein [ProperSpace Y] (S : SmoothRadialRegion b) :
    letI := S.linkAtlas; letI := S.linkManifold
    ∀ x : radialUnitLink b, ∀ u v : TangentSpace (𝓡 3) x,
      ricciTensor S.linkMetric x u v = 2 * S.linkMetric.inner x u v := by
  let := S.linkAtlas
  let := S.linkManifold
  intro x u v
  have hR (i j k l : TangentSpace (𝓡 3) x) :
      metricRm04StandardAt S.linkMetric x i j k l = 1 * (S.linkMetric.inner x j k *
        S.linkMetric.inner x i l - S.linkMetric.inner x i k * S.linkMetric.inner x j l) := by
    rw [S.unitLink_curvature]
    ring
  convert ricci_of_rm S.linkMetric x 1 hR u v using 1
  norm_num

end DifferentialGeometry.FourManifold
