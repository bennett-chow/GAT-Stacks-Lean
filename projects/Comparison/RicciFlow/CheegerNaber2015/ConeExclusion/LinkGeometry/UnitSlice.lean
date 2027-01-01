/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.TransverseMetric
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.ConeFrames

/-! The unit inclusion of the angular manifold in the transverse cone and its coordinate jets. -/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace Metric.SplitCone
open DifferentialGeometry Geometry Geometry.Connection Geometry.Operator
variable {n k : ℕ} {Z : Type*}
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "𝓣" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)

/-- Inclusion at radius one in the transverse cone. -/
def coneUnitSlice (z : Z) : positiveRadius × Z := (⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩, z)

section Slice
variable [TopologicalSpace Z] [ChartedSpace V Z]

theorem contMDiff_coneUnitSlice : ContMDiff (𝓡 2) 𝓣 ∞ (@coneUnitSlice Z) :=
  contMDiff_const.prodMk contMDiff_id

theorem mfderiv_coneUnitSlice (x : Z) (v : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡 2) 𝓣 coneUnitSlice x v = (0, v) := by
  exact DFunLike.congr_fun (mfderiv_prod_right (I := 𝓘(ℝ)) (I' := 𝓡 2)
    (x₀ := (coneUnitSlice x).1) (y₀ := x)) v

theorem fderiv_fderiv_writtenInExtChartAt_coneUnitSlice (x : Z) :
    fderiv ℝ (fderiv ℝ (writtenInExtChartAt (𝓡 2) 𝓣 x coneUnitSlice))
      (extChartAt (𝓡 2) x x) = 0 := by
  let a := extChartAt (𝓡 2) x x
  let F := writtenInExtChartAt (𝓡 2) 𝓣 x coneUnitSlice
  have h : F =ᶠ[𝓝 a] (fun b : V => ((1 : ℝ), b)) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with b hb
    change extChartAt 𝓣 (coneUnitSlice x) (coneUnitSlice ((extChartAt (𝓡 2) x).symm b)) = _
    rw [transverse_extChartAt, show (coneUnitSlice ((extChartAt (𝓡 2) x).symm b)).2 =
      (extChartAt (𝓡 2) x).symm b from rfl, show (coneUnitSlice x).2 = x from rfl,
      (extChartAt (𝓡 2) x).right_inv hb]
    rfl
  have hD : fderiv ℝ F =ᶠ[𝓝 a] (fun _ => ContinuousLinearMap.inr ℝ ℝ V) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with b hb
    rw [hb]
    exact ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) b).prodMk (hasFDerivAt_id b)).fderiv
  rw [show fderiv ℝ (fderiv ℝ F) a = _ from hD.fderiv_eq]
  simp

end Slice

theorem transverseMetric_unitSlice_inner [MetricSpace Z] (S : SmoothSurfaceLink n k Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ (x : Z) (v w : TangentSpace (𝓡 2) x), (transverseMetric S).inner (coneUnitSlice x)
      (mfderiv (𝓡 2) 𝓣 coneUnitSlice x v) (mfderiv (𝓡 2) 𝓣 coneUnitSlice x w) =
        S.linkMetric.inner x v w := by
  let := S.linkAtlas
  let := S.linkManifold
  intro x v w
  rw [mfderiv_coneUnitSlice, mfderiv_coneUnitSlice]
  erw [transverseMetric_inner S (coneUnitSlice x)]
  simp [coneUnitSlice]
  rfl

end Metric.SplitCone
