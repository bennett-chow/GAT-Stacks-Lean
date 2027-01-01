import Continuation.DeterminantCurvature.CurvatureVanishing
import Continuation.DeterminantCurvature.FlatOperator
import Continuation.DeterminantCurvature.PerturbationFlat
import Continuation.DeterminantCurvature.ReferenceFlat
import Continuation.DeterminantThom.NamedChernVanishing
import Continuation.DeterminantThom.ThomNonvanishing

/-! # Receiving consumer of the actual integral and curvature vanishings -/

noncomputable section
open Bundle Smoothability Smoothability.SpinSpinCCompatibility
open IndexTheory.Index IndexTheory.Index.Spin4
open scoped Manifold ContDiff Topology

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [CompactSpace M]
  (s : TangentSpinLift I M)

example (x : M) (X Y : TangentSpace I x) :
    IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer.suppliedCurvatureValue
      s.metric (metricCoframe s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) x X Y = 0 :=
  suppliedCurvatureValue_eq_zero s.smoothFrameLiftCover x X Y

example : DeterminantConnection4.determinantConnection (spinCCocycle s.smoothFrameLiftCover) =
    (spinCConnectionForms s.smoothFrameLiftCover).determinantCovariantDerivative :=
  referenceDeterminantConnection_eq s.smoothFrameLiftCover

example (x : M) :
    IndexTheory.SpinCIndex.determinantFirstChernClass (spinCCocycle s.smoothFrameLiftCover) = 0 ∧
      SpinCIndexProPositiveDeterminantClass.positiveDeterminantThomClass
        (spinCCocycle s.smoothFrameLiftCover) ≠ 0 :=
  ⟨determinantFirstChernClass_eq_zero s.smoothFrameLiftCover,
    DeterminantThom.positiveDeterminantThomClass_ne_zero (spinCCocycle s.smoothFrameLiftCover) x⟩

example (x : M) :
    let := determinantCovariantDerivative_contMDiff s.smoothFrameLiftCover
    DifferentialGeometry.Geometry.Curvature.riemannOp
      (spinCConnectionForms s.smoothFrameLiftCover).determinantCovariantDerivative x = 0 :=
  determinantCurvature_eq_zero s.smoothFrameLiftCover x

example : IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer.suppliedPerturbation
    s.metric (metricCoframe s.smoothFrameLiftCover)
    (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
    (contMDiffOn_metricCoframe_symm s.smoothFrameLiftCover)
    (spinCConnectionForms s.smoothFrameLiftCover)
    (spinCFrameRegularity s.smoothFrameLiftCover) = 0 :=
  suppliedPerturbation_eq_zero s.smoothFrameLiftCover
