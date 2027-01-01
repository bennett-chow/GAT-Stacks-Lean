import Continuation.DiracFirstJet.Donor.SmoothCommutator
import Continuation.SpinCCompatibility.FrameRegularity

/-! Exact first-jet commutators for the actual induced SpinC chart expressions. -/
noncomputable section
open Bundle Set IndexTheory.Index DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
private local instance firstJetPositiveNorm : NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance firstJetPositiveInner : InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance firstJetPositiveReal : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance firstJetNegativeNorm : NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance firstJetNegativeInner : InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance firstJetNegativeReal : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "A" => spinCConnectionForms s.smoothFrameLiftCover
local notation "q" => metricCoframe s.smoothFrameLiftCover
open Spin4.ChartCoefficients4 Spin4.WeakChartTranspose4

/-- The actual positive chart expression has the exact differentiated-coefficient
commutator on the honest common chart domain, with all regularity supplied. -/
theorem positiveSpinChartExpression_firstJet (a b : M) (ψ : EuStd → Spin4.positiveSpinors)
    {y : EuStd} (hy : y ∈ chartCoefficientDomain (C := Cₛ) a b)
    (hψ : ContDiffAt ℝ ∞ ψ y) (w : EuStd) :
    positiveChartExpression A s.metric q a b
        ((fun z => fderiv ℝ ψ z w) ∘ toEuclidean) (toEuclidean.symm y) =
      fderiv ℝ (fun z => positiveChartExpression A s.metric q a b
        (ψ ∘ toEuclidean) (toEuclidean.symm z)) y w -
      (∑ j, (fderiv ℝ (positivePrincipalCoefficient (C := Cₛ) s.metric q a b j) y w)
        (fderiv ℝ ψ y (EuclideanSpace.single j 1))) -
      (fderiv ℝ (positiveZerothCoefficient A s.metric q a b) y w) (ψ y) :=
  Spin4.ChartFirstJetCommutator4.positiveChartExpression_firstJet
    A s.metric q (spinCFrameRegularity s.smoothFrameLiftCover) a b ψ hy hψ w

/-- The actual negative chart expression has the exact differentiated-coefficient
commutator on the honest common chart domain, with all regularity supplied. -/
theorem negativeSpinChartExpression_firstJet (a b : M) (ψ : EuStd → Spin4.negativeSpinors)
    {y : EuStd} (hy : y ∈ chartCoefficientDomain (C := Cₛ) a b)
    (hψ : ContDiffAt ℝ ∞ ψ y) (w : EuStd) :
    negativeChartExpression A s.metric q a b
        ((fun z => fderiv ℝ ψ z w) ∘ toEuclidean) (toEuclidean.symm y) =
      fderiv ℝ (fun z => negativeChartExpression A s.metric q a b
        (ψ ∘ toEuclidean) (toEuclidean.symm z)) y w -
      (∑ j, (fderiv ℝ (negativePrincipalCoefficient (C := Cₛ) s.metric q a b j) y w)
        (fderiv ℝ ψ y (EuclideanSpace.single j 1))) -
      (fderiv ℝ (negativeZerothCoefficient A s.metric q a b) y w) (ψ y) :=
  Spin4.ChartFirstJetCommutator4.negativeChartExpression_firstJet
    A s.metric q (spinCFrameRegularity s.smoothFrameLiftCover) a b ψ hy hψ w

omit [I.Boundaryless] in
/-- Every supplied point has an actual chart-domain witness at its chosen center. -/
theorem spinChartCoefficientDomain_center (x : M) :
    toEuclidean (extChartAt I x x) ∈ chartCoefficientDomain (C := Cₛ) x x := by
  apply (mem_chartCoefficientDomain (C := Cₛ) x x _).mpr
  rw [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨(extChartAt I x).map_source (mem_extChartAt_source x), ?_⟩
  simp only [chartInverse, ContinuousLinearEquiv.symm_apply_apply]
  rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
  exact (Cₛ).mem_baseSet_at x
end Smoothability.SpinSpinCCompatibility
