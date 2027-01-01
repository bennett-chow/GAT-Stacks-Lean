import IndexTheory.Index.SWReducibleRadialCharts4
import IndexTheory.Index.ReducibleHalfspaceCharts
import IndexTheory.Index.SWRegularReducible4
import IndexTheory.Index.QuadraticCircleCompatibility4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWReducibleHalfspaceCharts4
open scoped ContDiff
open Lean Meta Elab Term in
elab "storedHalfspaceCharts% " rt:term : term => do
  let r ← elabTerm rt none
  forallTelescopeReducing (← inferType r) fun xs conclusion => do
    let conclusion ← whnf conclusion
    unless conclusion.isAppOfArity ``Exists 2 do
      throwError "Expected an actual derivative split with radius charts"
    lambdaTelescope conclusion.getAppArgs[1]! fun _ body => do
      unless body.isAppOfArity ``ReducibleRadialCharts.RadiusChartData 17 do
        throwError "Expected the exact original-carrier radius chart conclusion"
      let as := body.getAppArgs
      let result := mkAppN
        (mkConst ``ReducibleHalfspaceCharts.exists_halfspace_charts body.getAppFn.constLevels!)
        (as[:16].toArray ++ #[mkAppN r xs])
      mkLambdaFVars xs result

open Bundle Set DifferentialGeometry
open Spin4 Spin4.VariationWeitzenbock4 Spin4.DeterminantCurvatureDescent4
open DeterminantCurvatureVariation4 SmoothDPlus4
open MetricComplexTwoForm4 MetricSelfDualSmoothProjection4
open MetricTwoFormRange4 HermitianSectionH3ClosedRange
open scoped Manifold ContDiff
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

variable {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)

/-- Actual local halfspace charts for the exterior of the reducible radial
neighborhood. They are produced from the genuine smooth radius/phase charts;
T3 and onto SAME Dirac remain explicit, and no global boundary atlas is assumed. -/
abbrev positive_reducible_halfspace_charts_of_hodge_inverse
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  storedHalfspaceCharts%
    (SWReducibleRadialCharts4.positive_reducible_radius_phase_charts_of_hodge_inverse
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
end IndexTheory.Index.SWReducibleHalfspaceCharts4
#lint- only unusedArguments simpNF synTaut
