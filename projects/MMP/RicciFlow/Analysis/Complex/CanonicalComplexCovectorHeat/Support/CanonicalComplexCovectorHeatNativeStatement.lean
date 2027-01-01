/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatOriginalStatement
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatConsumerStatement

/-! SOURCE-only whole-function aliases and exact prospective identities. These preserve
all universes, original contexts, dependent physical dictionaries and witnesses. No compiler
has checked these terms. No definition is replaced by an abstract assumed heat package. -/
noncomputable section
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatNative
universe uE uM

/-- Entire original QL2 function. -/
abbrev QL2 := @CanonicalComplexCovectorHeatOriginal.QL2

/-- Exact whole-function correspondence, to be checked officially. -/
theorem QL2_whole_identity :
    (@QL2) = (@CanonicalComplexCovectorHeatOriginal.QL2) := rfl

/-- Entire original NormalizationLaws function. -/
abbrev NormalizationLaws := @CanonicalComplexCovectorHeatOriginal.NormalizationLaws

/-- Exact whole-function correspondence, to be checked officially. -/
theorem NormalizationLaws_whole_identity :
    (@NormalizationLaws) = (@CanonicalComplexCovectorHeatOriginal.NormalizationLaws) := rfl

/-- Entire original ComplexWeakGraph function. -/
abbrev ComplexWeakGraph := @CanonicalComplexCovectorHeatOriginal.ComplexWeakGraph

/-- Exact whole-function correspondence, to be checked officially. -/
theorem ComplexWeakGraph_whole_identity :
    (@ComplexWeakGraph) = (@CanonicalComplexCovectorHeatOriginal.ComplexWeakGraph) := rfl

/-- Entire original OperatorLaws function. -/
abbrev OperatorLaws := @CanonicalComplexCovectorHeatOriginal.OperatorLaws

/-- Exact whole-function correspondence, to be checked officially. -/
theorem OperatorLaws_whole_identity :
    (@OperatorLaws) = (@CanonicalComplexCovectorHeatOriginal.OperatorLaws) := rfl

/-- Entire original ResolventLaws function. -/
abbrev ResolventLaws := @CanonicalComplexCovectorHeatOriginal.ResolventLaws

/-- Exact whole-function correspondence, to be checked officially. -/
theorem ResolventLaws_whole_identity :
    (@ResolventLaws) = (@CanonicalComplexCovectorHeatOriginal.ResolventLaws) := rfl

/-- Entire original complexEuler function. -/
abbrev complexEuler := @CanonicalComplexCovectorHeatOriginal.complexEuler

/-- Exact whole-function correspondence, to be checked officially. -/
theorem complexEuler_whole_identity :
    (@complexEuler) = (@CanonicalComplexCovectorHeatOriginal.complexEuler) := rfl

/-- Entire original IsComplexHeatSolution function. -/
abbrev IsComplexHeatSolution := @CanonicalComplexCovectorHeatOriginal.IsComplexHeatSolution

/-- Exact whole-function correspondence, to be checked officially. -/
theorem IsComplexHeatSolution_whole_identity :
    (@IsComplexHeatSolution) = (@CanonicalComplexCovectorHeatOriginal.IsComplexHeatSolution) := rfl

/-- Entire original HeatLaws function. -/
abbrev HeatLaws := @CanonicalComplexCovectorHeatOriginal.HeatLaws

/-- Exact whole-function correspondence, to be checked officially. -/
theorem HeatLaws_whole_identity :
    (@HeatLaws) = (@CanonicalComplexCovectorHeatOriginal.HeatLaws) := rfl

/-- Entire original TransportLaws function. -/
abbrev TransportLaws := @CanonicalComplexCovectorHeatOriginal.TransportLaws

/-- Exact whole-function correspondence, to be checked officially. -/
theorem TransportLaws_whole_identity :
    (@TransportLaws) = (@CanonicalComplexCovectorHeatOriginal.TransportLaws) := rfl

/-- Entire original withHeatWitnesses function. -/
abbrev withHeatWitnesses := @CanonicalComplexCovectorHeatOriginal.withHeatWitnesses

/-- Exact whole-function correspondence, to be checked officially. -/
theorem withHeatWitnesses_whole_identity :
    (@withHeatWitnesses) = (@CanonicalComplexCovectorHeatOriginal.withHeatWitnesses) := rfl

/-- Entire original UniversalTransport function. -/
abbrev UniversalTransport := @CanonicalComplexCovectorHeatOriginal.UniversalTransport

/-- Exact whole-function correspondence, to be checked officially. -/
theorem UniversalTransport_whole_identity :
    (@UniversalTransport) = (@CanonicalComplexCovectorHeatOriginal.UniversalTransport) := rfl

/-- Entire original NativeContract function. -/
abbrev NativeContract := @CanonicalComplexCovectorHeatOriginal.NativeContract

/-- Exact whole-function correspondence, to be checked officially. -/
theorem NativeContract_whole_identity :
    (@NativeContract) = (@CanonicalComplexCovectorHeatOriginal.NativeContract) := rfl

/-- Entire original GeometricFamily function. -/
abbrev GeometricFamily : Prop := @CanonicalComplexCovectorHeatOriginal.GeometricFamily.{uE, uM}

/-- Exact whole-function correspondence, to be checked officially. -/
theorem GeometricFamily_whole_identity :
    (@GeometricFamily.{uE, uM}) =
      (@CanonicalComplexCovectorHeatOriginal.GeometricFamily.{uE, uM}) :=
  rfl

/-- Entire original NonstationaryNearZero function. -/
abbrev NonstationaryNearZero := @CanonicalComplexCovectorHeatOriginal.NonstationaryNearZero

/-- Exact whole-function correspondence, to be checked officially. -/
theorem NonstationaryNearZero_whole_identity :
    (@NonstationaryNearZero) = (@CanonicalComplexCovectorHeatOriginal.NonstationaryNearZero) := rfl

/-- Entire original FlatCompactHeatConsumer function. -/
abbrev FlatCompactHeatConsumer := @CanonicalComplexCovectorHeatOriginal.FlatCompactHeatConsumer

/-- Exact whole-function correspondence, to be checked officially. -/
theorem FlatCompactHeatConsumer_whole_identity :
    (@FlatCompactHeatConsumer) =
      (@CanonicalComplexCovectorHeatOriginal.FlatCompactHeatConsumer) :=
  rfl

/-- Entire original CurvedProductHeatConsumer function. -/
abbrev CurvedProductHeatConsumer := @CanonicalComplexCovectorHeatOriginal.CurvedProductHeatConsumer

/-- Exact whole-function correspondence, to be checked officially. -/
theorem CurvedProductHeatConsumer_whole_identity :
    (@CurvedProductHeatConsumer) =
      (@CanonicalComplexCovectorHeatOriginal.CurvedProductHeatConsumer) :=
  rfl

/-- Entire original NonsmoothHeatConsumer function. -/
abbrev NonsmoothHeatConsumer := @CanonicalComplexCovectorHeatOriginal.NonsmoothHeatConsumer

/-- Exact whole-function correspondence, to be checked officially. -/
theorem NonsmoothHeatConsumer_whole_identity :
    (@NonsmoothHeatConsumer) = (@CanonicalComplexCovectorHeatOriginal.NonsmoothHeatConsumer) := rfl

/-- Entire original DCOneFormHeatConsumer function. -/
abbrev DCOneFormHeatConsumer := @CanonicalComplexCovectorHeatOriginal.DCOneFormHeatConsumer

/-- Exact whole-function correspondence, to be checked officially. -/
theorem DCOneFormHeatConsumer_whole_identity :
    (@DCOneFormHeatConsumer) = (@CanonicalComplexCovectorHeatOriginal.DCOneFormHeatConsumer) := rfl

/-- Entire original ZeroDimensionHeatConsumer function. -/
abbrev ZeroDimensionHeatConsumer := @CanonicalComplexCovectorHeatOriginal.ZeroDimensionHeatConsumer

/-- Exact whole-function correspondence, to be checked officially. -/
theorem ZeroDimensionHeatConsumer_whole_identity :
    (@ZeroDimensionHeatConsumer) =
      (@CanonicalComplexCovectorHeatOriginal.ZeroDimensionHeatConsumer) :=
  rfl

/-- Entire original EmptyHeatConsumer function. -/
abbrev EmptyHeatConsumer := @CanonicalComplexCovectorHeatOriginal.EmptyHeatConsumer

/-- Exact whole-function correspondence, to be checked officially. -/
theorem EmptyHeatConsumer_whole_identity :
    (@EmptyHeatConsumer) = (@CanonicalComplexCovectorHeatOriginal.EmptyHeatConsumer) := rfl

/-- Entire original ConsumerContract function. -/
abbrev ConsumerContract := @CanonicalComplexCovectorHeatOriginal.ConsumerContract

/-- Exact whole-function correspondence, to be checked officially. -/
theorem ConsumerContract_whole_identity :
    (@ConsumerContract) = (@CanonicalComplexCovectorHeatOriginal.ConsumerContract) := rfl

/-- Entire original AirFamily function. -/
abbrev AirFamily : Prop := @CanonicalComplexCovectorHeatOriginal.AirFamily.{uE, uM}

/-- Exact whole-function correspondence, to be checked officially. -/
theorem AirFamily_whole_identity :
    (@AirFamily.{uE, uM}) = (@CanonicalComplexCovectorHeatOriginal.AirFamily.{uE, uM}) := rfl

/-- Entire original FullContract function. -/
abbrev FullContract : Prop := @CanonicalComplexCovectorHeatOriginal.FullContract.{uE, uM}

/-- Exact whole-function correspondence, to be checked officially. -/
theorem FullContract_whole_identity :
    (@FullContract.{uE, uM}) = (@CanonicalComplexCovectorHeatOriginal.FullContract.{uE, uM}) := rfl

end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatNative
