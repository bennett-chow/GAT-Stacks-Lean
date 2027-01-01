/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofConsumerModels
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatNativeStatement

/-! Official whole native correspondence for the completed original heat proof family. -/
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
universe uE uM

/-- The complete native family is the literally identical approved original proposition. -/
theorem native_full_contract : CanonicalComplexCovectorHeatNative.FullContract.{uE, uM} :=
  full_contract

/-- The whole final native proposition equals the entire approved original proposition. -/
theorem completed_whole_identity :
    CanonicalComplexCovectorHeatNative.FullContract.{uE, uM} =
      CanonicalComplexCovectorHeatOriginal.FullContract.{uE, uM} := rfl
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
