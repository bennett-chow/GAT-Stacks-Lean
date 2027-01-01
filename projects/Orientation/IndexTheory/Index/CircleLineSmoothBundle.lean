import IndexTheory.Index.PhysicalLineCoordinateChange
import IndexTheory.Index.RealComplexBundleRestrict
import IndexTheory.Index.CircleCoordinateLine
import Mathlib.Analysis.Normed.Operator.Mul

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CircleLineSmoothBundle
open Set Topology Bundle OrbitPrincipalFiber
open scoped ContDiff Manifold
variable {X ι : Type*} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (coordinate : ι → C(X,ℂ))
  (heq : ∀ i (z : Circle) x, coordinate i (z • x)=(z:ℂ)*coordinate i x)
  (hcover : ∀ x : X, ∃ i, coordinate i x≠0)
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  (I : ModelWithCorners ℝ V H) [ChartedSpace H (QuotientBase (X:=X))]

/-- Every native associated-line chart comes from an actual coordinate chart;
this uses the exact produced bundle atlas, not a replacement atlas. -/
theorem chart_exhaustive :
    let := CircleCoordinateBundle.freeAction coordinate heq hcover
    let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
    let := CircleCoordinateBundle.principalBundle coordinate heq hcover
    let := fun i => CircleCoordinateLine.principalChart_memAtlas coordinate heq hcover i
    ∀ (e : Trivialization ℂ (π ℂ (OrbitAssociatedLine.Line (X:=X) 1))),
    MemTrivializationAtlas e → ∃ i, e=CircleCoordinateLine.lineChart coordinate heq 1 i := by
  dsimp only
  let := CircleCoordinateBundle.freeAction coordinate heq hcover
  let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
  let := CircleCoordinateBundle.principalBundle coordinate heq hcover
  let := fun i => CircleCoordinateLine.principalChart_memAtlas coordinate heq hcover i
  intro e he
  rcases he.out with ⟨e₀,he₀,rfl⟩
  rcases he₀ with ⟨p,hp,rfl⟩
  rcases hp.out with ⟨i,rfl⟩
  exact ⟨i,rfl⟩

/-- Smoothness of the actual weight-one scalar cocycle produces the native
smooth vector-bundle mixin on the SAME complex associated-line carrier and
its SAME topology. Complex linearity remains supplied by the original bundle. -/
theorem contMDiffVectorBundle
    (hsmooth : ∀ i j, ContMDiffOn I 𝓘(ℝ,ℂ) ∞
      (fun q => ((CircleCoordinateBundle.transition coordinate i j q : Circle) : ℂ))
      (CircleCoordinatePrincipal.chartDomain coordinate i ∩
        CircleCoordinatePrincipal.chartDomain coordinate j)) :
    let := CircleCoordinateBundle.freeAction coordinate heq hcover
    let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
    let := CircleCoordinateBundle.principalBundle coordinate heq hcover
    let := fun q => RealComplexBundleRestrict.realModule (OrbitAssociatedLine.Line (X:=X) 1) q
    let := fun q => RealComplexBundleRestrict.realTower (OrbitAssociatedLine.Line (X:=X) 1) q
    let := RealComplexBundleRestrict.realVectorBundle (OrbitAssociatedLine.Line (X:=X) 1)
    ContMDiffVectorBundle ∞ ℂ (OrbitAssociatedLine.Line (X:=X) 1) I := by
  dsimp only
  let := CircleCoordinateBundle.freeAction coordinate heq hcover
  let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
  let := CircleCoordinateBundle.principalBundle coordinate heq hcover
  let := fun i => CircleCoordinateLine.principalChart_memAtlas coordinate heq hcover i
  let := fun q => RealComplexBundleRestrict.realModule (OrbitAssociatedLine.Line (X:=X) 1) q
  let := fun q => RealComplexBundleRestrict.realTower (OrbitAssociatedLine.Line (X:=X) 1) q
  let := RealComplexBundleRestrict.realVectorBundle (OrbitAssociatedLine.Line (X:=X) 1)
  constructor
  intro e e' he he'
  obtain ⟨i,rfl⟩ := chart_exhaustive coordinate heq hcover e he
  obtain ⟨j,rfl⟩ := chart_exhaustive coordinate heq hcover e' he'
  apply ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn (hsmooth i j)).congr
  intro q hq
  ext a
  rw [RealComplexBundleRestrict.actual_coord_change _ _ _ hq]
  change (CircleCoordinateLine.lineChart coordinate heq 1 i).coordChangeL ℂ
    (CircleCoordinateLine.lineChart coordinate heq 1 j) q a =
      ((CircleCoordinateBundle.transition coordinate i j q : Circle) : ℂ)*a
  simpa only [zpow_one] using CircleCoordinateLine.coordChange coordinate heq 1 i j q hq a

end IndexTheory.Index.CircleLineSmoothBundle
#lint- only unusedArguments simpNF synTaut
