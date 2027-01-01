/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.SelectedIntrinsicOscillationBound
import RicciFlow.Geometry.Metric.MapDistance

/-! # Intrinsic fiber distance dominates ambient distance

On a selected regular two-scalar fiber, the induced length metric is the
pullback of the ambient metric under the two nested inclusions, so the
intrinsic distance between two fiber points is at least their ambient
distance. Used to place intrinsic balls of the fiber inside ambient balls.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance {X : Type*} [TopologicalSpace X] (p : X → Prop) :
    MeasurableSpace {x : X // p x} := borel _
private local instance {X : Type*} [TopologicalSpace X] (p : X → Prop) :
    BorelSpace {x : X // p x} := ⟨rfl⟩

/-- The intrinsic distance of a selected fiber dominates the ambient distance. -/
theorem RegularTimeTwoScalarFiber.riemannianEDistOf_le_fiber
    {g : ℝ → SmoothRiemannianMetric I M} {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ} {L : ℝ≥0∞}
    (z : RegularTimeTwoScalarFiber (n := 2) g f h w T L)
    (x y : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second}) :
    let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
    let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
    let gL := regularLevelMetric (g z.time) z.firstSmooth z.first z.firstRegular
    let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun x : {x : M // f z.time x = z.first} => h z.time x.1) :=
      z.secondSmooth.comp
        (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelChartedSpace hhL z.second z.secondRegular
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelIsManifold hhL z.second z.secondRegular
    let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelMetric gL hhL z.second z.secondRegular
    riemannianEDistOf (g z.time) x.1.1 y.1.1 ≤ riemannianEDistOf gFiber x y := by
  intro _ _ gL hhL _ _ gFiber
  have h1 : riemannianEDistOf (g z.time) x.1.1 y.1.1 ≤ riemannianEDistOf gL x.1 y.1 :=
    RicciFlow.Geometry.Metric.riemannianEDistOf_map_le_of_inner_le gL (g z.time)
      ((contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular).of_le
        (by norm_num)) (fun _ _ => le_rfl) x.1 y.1
  have h2 : riemannianEDistOf gL x.1 y.1 ≤ riemannianEDistOf gFiber x y :=
    RicciFlow.Geometry.Metric.riemannianEDistOf_map_le_of_inner_le gFiber gL
      ((contMDiff_regularLevelInclusion hhL z.second z.secondRegular).of_le
        (by norm_num)) (fun _ _ => le_rfl) x y
  exact h1.trans h2

end RicciFlow.Analysis.Manifold.Coarea
