import IndexTheory.Index.CircleLineSmoothBundle
import IndexTheory.Index.CircleCoordinateLine
import Mathlib.Analysis.Normed.Operator.Mul

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PullbackCircleLineSmoothBundle
open Set Topology Bundle OrbitPrincipalFiber
open scoped ContDiff Manifold
variable {X ι : Type*} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (coordinate : ι → C(X,ℂ))
  (heq : ∀ i (z : Circle) x, coordinate i (z • x)=(z:ℂ)*coordinate i x)
  (hcover : ∀ x : X, ∃ i, coordinate i x≠0)
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {Y : Type*} [TopologicalSpace Y]
  (I : ModelWithCorners ℝ V H) [ChartedSpace H Y] (qmap : C(Y,QuotientBase (X:=X)))

/-- Smoothness of the actual weight-one scalar cocycle produces the native
smooth vector-bundle mixin on the SAME complex associated-line carrier and
its SAME topology. Complex linearity remains supplied by the original bundle. -/
theorem contMDiffVectorBundle
    (hsmooth : ∀ i j, ContMDiffOn I 𝓘(ℝ,ℂ) ∞
      (fun q => ((CircleCoordinateBundle.transition coordinate i j (qmap q) : Circle) : ℂ))
      (qmap ⁻¹' (CircleCoordinatePrincipal.chartDomain coordinate i ∩
        CircleCoordinatePrincipal.chartDomain coordinate j))) :
    let := CircleCoordinateBundle.freeAction coordinate heq hcover
    let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
    let := CircleCoordinateBundle.principalBundle coordinate heq hcover
    let := fun q => RealComplexBundleRestrict.realModule (OrbitAssociatedLine.Line (X:=X) 1) q
    let := fun q => RealComplexBundleRestrict.realTower (OrbitAssociatedLine.Line (X:=X) 1) q
    let := RealComplexBundleRestrict.realVectorBundle (OrbitAssociatedLine.Line (X:=X) 1)
    ContMDiffVectorBundle ∞ ℂ ((qmap : Y → QuotientBase (X:=X)) *ᵖ
      (OrbitAssociatedLine.Line (X:=X) 1)) I := by
  dsimp only
  let := CircleCoordinateBundle.freeAction coordinate heq hcover
  let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
  let := CircleCoordinateBundle.principalBundle coordinate heq hcover
  let := fun i => CircleCoordinateLine.principalChart_memAtlas coordinate heq hcover i
  let := fun q => RealComplexBundleRestrict.realModule (OrbitAssociatedLine.Line (X:=X) 1) q
  let := fun q => RealComplexBundleRestrict.realTower (OrbitAssociatedLine.Line (X:=X) 1) q
  let := RealComplexBundleRestrict.realVectorBundle (OrbitAssociatedLine.Line (X:=X) 1)
  constructor
  rintro _ _ ⟨e,he,rfl⟩ ⟨e',he',rfl⟩
  obtain ⟨i,rfl⟩ := CircleLineSmoothBundle.chart_exhaustive coordinate heq hcover e he
  obtain ⟨j,rfl⟩ := CircleLineSmoothBundle.chart_exhaustive coordinate heq hcover e' he'
  apply ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn (hsmooth i j)).congr
  intro y hy
  ext a
  let ei := CircleCoordinateLine.lineChart coordinate heq 1 i
  let ej := CircleCoordinateLine.lineChart coordinate heq 1 j
  have hp : (ei.pullback qmap).coordChangeL ℝ (ej.pullback qmap) y a=
      ei.coordChangeL ℝ ej (qmap y) a := by
    rw [ei.coordChangeL_apply ej hy,(ei.pullback qmap).coordChangeL_apply' _ hy]
    rfl
  change (ei.pullback qmap).coordChangeL ℝ (ej.pullback qmap) y a =
    ((CircleCoordinateBundle.transition coordinate i j (qmap y) : Circle) : ℂ)*a
  rw [hp]
  have hr := congrArg (fun T : ℂ →L[ℝ] ℂ => T a)
    (RealComplexBundleRestrict.actual_coord_change (OrbitAssociatedLine.Line (X:=X) 1) ei ej hy)
  exact hr.trans (by
    change (CircleCoordinateLine.lineChart coordinate heq 1 i).coordChangeL ℂ
      (CircleCoordinateLine.lineChart coordinate heq 1 j) (qmap y) a = _
    simpa only [zpow_one] using CircleCoordinateLine.coordChange coordinate heq 1 i j (qmap y) hy a)

end IndexTheory.Index.PullbackCircleLineSmoothBundle
#lint- only unusedArguments simpNF synTaut
