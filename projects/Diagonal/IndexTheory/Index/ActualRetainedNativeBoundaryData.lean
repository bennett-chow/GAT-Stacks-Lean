import IndexTheory.Index.OriginalPhaseBoundaryModel
import IndexTheory.Index.FixedRetainedBoundaryChart
import IndexTheory.Index.RecoveryBoundaryCompatibility
import IndexTheory.Index.ActualRetainedInterior
import IndexTheory.Index.ActualRetainedBoundary
import IndexTheory.Index.ActualRetainedAtlas
import IndexTheory.Index.ActualRetainedBoundaryLocus
import IndexTheory.Index.RetainedFrontierOrbit
import IndexTheory.Index.OriginalRetainedBoundaryData
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualRetainedNativeBoundaryData
open Set Topology
open scoped ContDiff
open ReducibleEquationRecenter RetainedRadiusLocalization
open RadiusBoundaryChartData SplitSubmersionLevelSet EquivariantRadiusPhaseChart
variable {P E F Z W : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

open OriginalProductCircleAction ActualRetainedAtlas FixedBoundaryModel
def Data (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z) (k : ℤ)
    (R0 : (F × Z) →L[ℝ] P × E)
    (hR0 : (fderiv ℝ (equation G f1 p u η) 0).comp R0=ContinuousLinearMap.id ℝ _)
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η}) : Prop :=
    let f := equation G f1 p u η
    let π := kernelProjection (fderiv ℝ f 0) R0 hR0
    ∃ H : OriginalSameGraphRetainedContract.Data (W:=W) G f1 p u η R0 hR0 heq hs,
    ∃ hf : ∀ (z : Circle) y, f (UniversalCircle4.shiftCircle (0:E) z y)=0 ↔ f y=0,
    ∃ hπ : ∀ (z : Circle) y, ‖π (UniversalCircle4.shiftCircle (0:E) z y)‖=‖π y‖,
    ∀ r : ℝ, ∀ _ : 0<r, r<H.choose →
    let δ := H.choose_spec.2.choose
    let S := retainedSet f π δ r
    let act := RetainedPhysicalQuotient.physicalAction S (0:E)
      (retainedSet_invariant f π δ r hf hπ)
    ∃ cs : ChartedSpace (Halfspace (EuclideanSpace ℝ (Fin (2*k-2).toNat)))
      (UniversalCircleQuotient4.orbitQuotient act),
      let := cs
      IsManifold (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))) ∞
        (UniversalCircleQuotient4.orbitQuotient act) ∧
      (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))).boundary
        (UniversalCircleQuotient4.orbitQuotient act)=RetainedFrontierOrbit.frontierImage f π δ r act ∧
      (∀ b : BoundaryData f π (r^2) S act (2*k-2).toNat, b.chart ∈ cs.atlas) ∧
      (∀ i : InteriorData f S act (2*k-2).toNat,
        PositiveHalfspaceChart.interiorChart i.chart ∈ cs.atlas)
end IndexTheory.Index.ActualRetainedNativeBoundaryData
#lint- only unusedArguments simpNF synTaut
