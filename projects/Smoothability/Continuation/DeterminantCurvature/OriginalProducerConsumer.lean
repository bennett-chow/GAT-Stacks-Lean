import Continuation.DeterminantCurvature.Donor.SuppliedFirstChernForm

/-! Consumer of the original definitions and their curvature normalization. -/

noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.DeterminantCurvatureVariation4
open IndexTheory.SpinCIndex.ProPublishedChernFormConsumer
open IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex.ReferenceCurvatureConsumer
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (A : SpinCConnectionForms4 C) (RA : SpinCFrameRegularity4 A g q)

/-- Packaging smoothness did not change the original intrinsic alternating curvature. -/
theorem curvatureSection_value (β : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    curvatureSection g q hm hq β x = curvatureForm g q hm hq β x := rfl

/-- The named supplied form retains its exact original perturbation-family definition. -/
theorem suppliedForm_definition :
    suppliedFirstChernForm g q hm hq A RA =
      actualFirstChernForm g q hm hq (suppliedPerturbation g q hm hq A RA) := rfl

/-- The original named supplied form evaluates the supplied operator's own curvature. -/
theorem suppliedForm_actualValue (x : M) (v : Fin 2 → TangentSpace I x) :
    suppliedFirstChernForm g q hm hq A RA x v =
      -(1 / (2 * Real.pi)) * (suppliedCurvatureValue g q A RA x (v 0) (v 1)).im :=
  suppliedFirstChernForm_apply g q hm hq A RA x v


/-- The supplied connection retains the unsquared sign and factor in normalization. -/
theorem suppliedForm_normalization (x : M) (v : Fin 2 → TangentSpace I x) :
    suppliedCurvatureValue g q A RA x (v 0) (v 1) =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        (suppliedFirstChernForm g q hm hq A RA x v : ℂ) :=
  suppliedFirstChernForm_normalization g q hm hq A RA x v

end IndexTheory.SpinCIndex.ReferenceCurvatureConsumer
end
