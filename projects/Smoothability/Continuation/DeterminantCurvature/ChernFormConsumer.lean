import Continuation.DeterminantCurvature.NamedFormVanishing
import Continuation.DeterminantThom.NamedChernVanishing

/-! # Consumer of the exact named integral and smooth first Chern objects -/

noncomputable section
open Bundle Smoothability Smoothability.SpinSpinCCompatibility
open IndexTheory.Index IndexTheory.Index.Spin4
open scoped Manifold ContDiff Topology

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] (s : TangentSpinLift I M)

example :
    IndexTheory.SpinCIndex.determinantFirstChernClass (spinCCocycle s.smoothFrameLiftCover) = 0 ∧
      IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer.suppliedFirstChernForm
        s.metric (metricCoframe s.smoothFrameLiftCover)
        (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
        (contMDiffOn_metricCoframe_symm s.smoothFrameLiftCover)
        (spinCConnectionForms s.smoothFrameLiftCover)
        (spinCFrameRegularity s.smoothFrameLiftCover) = 0 :=
  ⟨determinantFirstChernClass_eq_zero s.smoothFrameLiftCover,
    suppliedFirstChernForm_eq_zero s.smoothFrameLiftCover⟩

example : IndexTheory.SpinCIndex.ProPublishedChernFormConsumer.actualFirstChernForm
    s.metric (metricCoframe s.smoothFrameLiftCover)
    (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
    (contMDiffOn_metricCoframe_symm s.smoothFrameLiftCover) 0 = 0 :=
  referenceFirstChernForm_eq_zero s.smoothFrameLiftCover

example : IndexTheory.Index.DeterminantCurvatureVariation4.curvatureSection
    s.metric (metricCoframe s.smoothFrameLiftCover)
    (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
    (contMDiffOn_metricCoframe_symm s.smoothFrameLiftCover)
    (IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer.suppliedPerturbation
      s.metric (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (contMDiffOn_metricCoframe_symm s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover)) = 0 :=
  suppliedCurvatureSection_eq_zero s.smoothFrameLiftCover
