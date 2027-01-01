import IndexTheory.Index.ComplexTwoFormContraction4
import IndexTheory.Index.PhysicalHodgeStarL2
import IndexTheory.Index.FullExteriorFrame4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalExteriorFlux4
open ComplexTwoFormContraction4 PhysicalHodgeStarL2 SmoothRealCovectorSharp4

open MetricComplexTwoForm4 MetricTwoFormRange4 MetricComplexCotangent
open DifferentialGeometry Bundle Set Filter
open Spin4 Spin4.WeakLocalization4 Spin4.VariationWeitzenbock4 SmoothDPlus4 FullExteriorFrame4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

  {κ : Type*} (Q : MetricCoframeCover g κ)

/-- The genuine smooth alternating form obtained from the physical Hodge star
of i d alpha, using the established actual bundle inverse. -/
def starExteriorForm (α : SmoothRealOneForm (I := I) (M := M)) :
    SmoothComplexTwoForm (I := I) (M := M) :=
  toComplexForm C g q hm hq (starSection C (fullExterior C g q hm hq α))

/-- The real flux covector Im((* i d alpha)(-, alpha-sharp)). -/
def fluxCovector (α : SmoothRealOneForm (I := I) (M := M)) :
    SmoothRealOneForm (I := I) (M := M) :=
  contractionSection (starExteriorForm C g q hm hq α) (sharpSection Q α)

/-- The actual smooth global flux vector, on the original tangent bundle. -/
def fluxSection (α : SmoothRealOneForm (I := I) (M := M)) :
    ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _) :=
  sharpSection Q (fluxCovector C g q hm hq Q α)

theorem fluxCovector_apply (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (v : TangentSpace I x) :
    fluxCovector C g q hm hq Q α x v =
      -(starExteriorForm C g q hm hq α x
        ![metricCovectorSharp g x (α x),v]).im :=
  contractionSection_apply _ _ x v

/-- The global flux is the genuine metric dual of the actual contraction. -/
theorem fluxSection_metric_pairing (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (v : TangentSpace I x) :
    g.inner x (fluxSection C g q hm hq Q α x) v =
      -(starExteriorForm C g q hm hq α x
        ![metricCovectorSharp g x (α x),v]).im := by
  change g.inner x (metricCovectorSharp g x
    (fluxCovector C g q hm hq Q α x)) v = _
  rw [metricCovectorSharp_inner]
  exact fluxCovector_apply C g q hm hq Q α x v

open MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Compact Stokes applies to the constructed actual global vector field.
Identification of its divergence with exterior-square energy is a separate producer. -/
theorem integral_divergence_flux_eq_zero [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [CompactSpace M]
    (α : SmoothRealOneForm (I := I) (M := M)) :
    ∫ x, divergenceG g (fluxSection C g q hm hq Q α) x
      ∂riemannianVolumeMeasure I M g = 0 :=
  integral_divergence_eq_zero_of_compact g (fluxSection C g q hm hq Q α)
end IndexTheory.Index.PhysicalExteriorFlux4
#print axioms IndexTheory.Index.PhysicalExteriorFlux4.integral_divergence_flux_eq_zero
#lint- only unusedArguments simpNF synTaut
