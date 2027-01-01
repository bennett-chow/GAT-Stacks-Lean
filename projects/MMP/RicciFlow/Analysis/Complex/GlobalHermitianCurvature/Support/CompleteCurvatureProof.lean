/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.WholeCurvatureGeometry
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.CurvatureBinaryModel
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.CurvatureFactorModel
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.CurvaturePullbackModel
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.WholeConsumer

/-! The complete original native curvature family and all genuine model proofs. -/
noncomputable section
universe uE uM uF uV uW uA uE' uN
namespace HermitianCurvatureCandidates
/-- All eight genuine original geometric models are proved together. -/
theorem whole_consumer_family :
    HermitianLineCurvatureOriginal.ConsumerFamily.{uE,uM} :=
  ⟨gaussian_model, binary_model, power_model, scale_root_model, factor_model,
    pullback_model, zero_dimension_model, empty_model⟩

/-- The unchanged complete original six-producer/eight-model family. -/
theorem complete_original_family :
    HermitianLineCurvatureOriginal.CompleteFamily.{uE,uM,uF,uV,uW,uA,uE',uN} :=
  ⟨whole_geometric_family, whole_consumer_family⟩

/-- The entire native family follows by the exact kernel whole-function identity. -/
theorem complete_native_family :
    HermitianLineCurvatureNative.CompleteFamily.{uE,uM,uF,uV,uW,uA,uE',uN} := by
  rw [← HermitianCurvatureCorrespondence.CompleteFamily_identity]
  exact complete_original_family
end HermitianCurvatureCandidates
