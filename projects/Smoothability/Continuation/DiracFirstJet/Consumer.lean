import Continuation.DiracFirstJet.All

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

example (a b : M) (ψ : EuStd → Spin4.positiveSpinors)
    {y : EuStd} (hy : y ∈ chartCoefficientDomain (C := Cₛ) a b)
    (hψ : ContDiffAt ℝ ∞ ψ y) (w : EuStd) :
    positiveChartExpression A s.metric q a b
        ((fun z => fderiv ℝ ψ z w) ∘ toEuclidean) (toEuclidean.symm y) =
      fderiv ℝ (fun z => positiveChartExpression A s.metric q a b
        (ψ ∘ toEuclidean) (toEuclidean.symm z)) y w -
      (∑ j, (fderiv ℝ (positivePrincipalCoefficient (C := Cₛ) s.metric q a b j) y w)
        (fderiv ℝ ψ y (EuclideanSpace.single j 1))) -
      (fderiv ℝ (positiveZerothCoefficient A s.metric q a b) y w) (ψ y) :=
  positiveSpinChartExpression_firstJet s a b ψ hy hψ w

example (a b : M) (ψ : EuStd → Spin4.negativeSpinors)
    {y : EuStd} (hy : y ∈ chartCoefficientDomain (C := Cₛ) a b)
    (hψ : ContDiffAt ℝ ∞ ψ y) (w : EuStd) :
    negativeChartExpression A s.metric q a b
        ((fun z => fderiv ℝ ψ z w) ∘ toEuclidean) (toEuclidean.symm y) =
      fderiv ℝ (fun z => negativeChartExpression A s.metric q a b
        (ψ ∘ toEuclidean) (toEuclidean.symm z)) y w -
      (∑ j, (fderiv ℝ (negativePrincipalCoefficient (C := Cₛ) s.metric q a b j) y w)
        (fderiv ℝ ψ y (EuclideanSpace.single j 1))) -
      (fderiv ℝ (negativeZerothCoefficient A s.metric q a b) y w) (ψ y) :=
  negativeSpinChartExpression_firstJet s a b ψ hy hψ w

omit [I.Boundaryless] in
example (x : M) :
    toEuclidean (extChartAt I x x) ∈ chartCoefficientDomain (C := Cₛ) x x :=
  spinChartCoefficientDomain_center s x

end Smoothability.SpinSpinCCompatibility

namespace Smoothability.DiracFirstJetConsumer
open MeasureTheory IndexTheory.Index.FirstOrderGraphMollification
open scoped ContDiff
variable {n : ℕ} {V W ι : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin n)

example
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E) (w : E)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : E → V), ContDiff ℝ ∞ u → HasCompactSupport u →
      (eLpNorm (firstOrder a b v (fun y => fderiv ℝ u y w)) 2 volume).toReal ≤
        B * ((eLpNorm u 2 volume).toReal +
          (eLpNorm (fun y => fderiv ℝ (firstOrder a b v u) y w) 2 volume).toReal +
          ∑ j, (eLpNorm (fun y => fderiv ℝ u y (v j)) 2 volume).toReal) :=
  IndexTheory.Index.FirstOrderJetEstimate.exists_firstJet_image_bound a b v w ha hac hb hbc
end Smoothability.DiracFirstJetConsumer
