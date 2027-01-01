import Continuation.DeterminantTransgression.PrimaryHypotheses
import Continuation.DeterminantTransgression.NamedClassIndependence

/-! The exact let-bound regularity proof used at the numerical theorem's image boundary. -/

noncomputable section
open Smoothability Smoothability.SpinSpinCCompatibility
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.ProPrimaryConnectionRegularityConsumer
open IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open IndexTheory.SpinCIndex.ProDeterminantClosednessConsumer
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open scoped Manifold ContDiff TensorProduct

example {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover) :
    let RA := frameRegularity_of_smoothDeterminant_and_LC s.metric (metricCoframe c)
      (spinCConnectionForms c) (spinCCocycle_matchesCoframes c)
      (contMDiffOn_metricCoframe_symm c) (determinantCovariantDerivative_contMDiff c)
      (fun a x hx => spinCConnectionForms_tangent_eq_geometricForms c a x hx)
    integralRealSmoothMap I
      ((1 : ℝ) ⊗ₜ[ℤ] IndexTheory.SpinCIndex.determinantFirstChernClass (spinCCocycle c)) =
      IndexTheory.DeRham.deRhamHom 2
        (closedFormToDeRham 2
          ⟨suppliedFirstChernForm s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
            (contMDiffOn_metricCoframe_symm c) (spinCConnectionForms c) RA,
           suppliedFirstChernForm_isClosed s.metric (metricCoframe c)
            (spinCCocycle_matchesCoframes c) (contMDiffOn_metricCoframe_symm c)
            (spinCConnectionForms c) RA⟩) :=
  determinantFirstChernClass_integralRealSmoothMap_eq_deRhamHom c
