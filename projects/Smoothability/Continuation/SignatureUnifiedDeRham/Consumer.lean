import Continuation.SignatureUnifiedDeRham.All
import Continuation.SignaturePontryaginCoordinates.NativeIndex
import Continuation.SignatureHodgeDuhamel.Evolution
import Continuation.SignatureIntersectionInertia.Inertia

/-! The original unsquared comparison for the canonical cover of an actual Spin lift. -/

noncomputable section
open Smoothability Smoothability.SpinSpinCCompatibility
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open IndexTheory.SpinCIndex.ProDeterminantClosednessConsumer
open scoped Manifold ContDiff TensorProduct

example {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] (s : TangentSpinLift I M) :
    integralRealSmoothMap I
      ((1 : ℝ) ⊗ₜ[ℤ] IndexTheory.SpinCIndex.determinantFirstChernClass
        (spinCCocycle s.smoothFrameLiftCover)) =
      IndexTheory.DeRham.deRhamHom 2
        (closedFormToDeRham 2
          ⟨suppliedFirstChernForm s.metric (metricCoframe s.smoothFrameLiftCover)
            (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
            (contMDiffOn_metricCoframe_symm s.smoothFrameLiftCover)
            (spinCConnectionForms s.smoothFrameLiftCover)
            (spinCFrameRegularity s.smoothFrameLiftCover),
           suppliedFirstChernForm_isClosed s.metric (metricCoframe s.smoothFrameLiftCover)
            (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
            (contMDiffOn_metricCoframe_symm s.smoothFrameLiftCover)
            (spinCConnectionForms s.smoothFrameLiftCover)
            (spinCFrameRegularity s.smoothFrameLiftCover)⟩) :=
  determinantFirstChernClass_integralRealSmoothMap_eq_deRhamHom s.smoothFrameLiftCover
