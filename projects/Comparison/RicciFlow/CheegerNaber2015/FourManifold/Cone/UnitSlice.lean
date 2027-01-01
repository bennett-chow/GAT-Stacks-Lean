/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.UnitSlice
import RicciFlow.CheegerNaber2015.FourManifold.Cone.AngularFrames

/-! The unit inclusion of the angular manifold in the transverse cone and its coordinate jets. -/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open Metric.SplitCone DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "ConeModel" d:arg => ModelWithCorners.prod 𝓘(ℝ) (𝓡 d)
variable {m : ℕ} {Z : Type*}

section Slice
variable [TopologicalSpace Z] [ChartedSpace (Euc m) Z]

theorem contMDiff_positiveConeUnitSlice : ContMDiff (𝓡 m) (ConeModel m) ∞ (@coneUnitSlice Z) :=
  contMDiff_const.prodMk contMDiff_id

theorem mfderiv_positiveConeUnitSlice (x : Z) (v : TangentSpace (𝓡 m) x) :
    mfderiv (𝓡 m) (ConeModel m) coneUnitSlice x v = (0, v) := by
  exact DFunLike.congr_fun (mfderiv_prod_right (I := 𝓘(ℝ)) (I' := 𝓡 m)
    (x₀ := (coneUnitSlice x).1) (y₀ := x)) v

theorem fderiv_fderiv_writtenInExtChartAt_positiveConeUnitSlice (x : Z) :
    fderiv ℝ (fderiv ℝ (writtenInExtChartAt (𝓡 m) (ConeModel m) x coneUnitSlice))
      (extChartAt (𝓡 m) x x) = 0 := by
  let a := extChartAt (𝓡 m) x x
  let F := writtenInExtChartAt (𝓡 m) (ConeModel m) x coneUnitSlice
  have h : F =ᶠ[𝓝 a] (fun b : (Euc m) => ((1 : ℝ), b)) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with b hb
    change extChartAt (ConeModel m) (coneUnitSlice x)
      (coneUnitSlice ((extChartAt (𝓡 m) x).symm b)) = _
    rw [positiveCone_extChartAt, show (coneUnitSlice ((extChartAt (𝓡 m) x).symm b)).2 =
      (extChartAt (𝓡 m) x).symm b from rfl, show (coneUnitSlice x).2 = x from rfl,
      (extChartAt (𝓡 m) x).right_inv hb]
    rfl
  have hD : fderiv ℝ F =ᶠ[𝓝 a] (fun _ => ContinuousLinearMap.inr ℝ ℝ (Euc m)) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with b hb
    rw [hb]
    exact ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) b).prodMk (hasFDerivAt_id b)).fderiv
  rw [show fderiv ℝ (fderiv ℝ F) a = _ from hD.fderiv_eq]
  simp

end Slice

theorem smoothConeMetric_unitSlice_inner [TopologicalSpace Z] [T2Space Z] [ChartedSpace (Euc m) Z]
    [IsManifold (𝓡 m) ∞ Z] (g : SmoothRiemannianMetric (𝓡 m) Z) :
    ∀ (x : Z) (v w : TangentSpace (𝓡 m) x), (smoothConeMetric g).inner (coneUnitSlice x)
      (mfderiv (𝓡 m) (ConeModel m) coneUnitSlice x v)
      (mfderiv (𝓡 m) (ConeModel m) coneUnitSlice x w) =
        g.inner x v w := by
  intro x v w
  rw [mfderiv_positiveConeUnitSlice, mfderiv_positiveConeUnitSlice]
  erw [smoothConeMetric_inner g (coneUnitSlice x)]
  simp [coneUnitSlice]
  rfl

end DifferentialGeometry.FourManifold
