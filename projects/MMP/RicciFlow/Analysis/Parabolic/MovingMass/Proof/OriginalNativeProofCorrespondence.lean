/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.WholeConsumer
import RicciFlow.Analysis.Parabolic.MovingMass.Correspondence

/-! The proved entire family is linked literally to every original native context. -/
namespace Pro.MovingMass
universe uE uH uM

/-- The native full telescope is supplied by the same geometric producer. -/
theorem nativeFull : NativeFull.{uE, uH, uM} := fullGeometricFamily

/-- Literal approved full type, including the unchanged consumer conjunction. -/
theorem entire_original_native :
    FullGeometricFamily.{uE, uH, uM} ∧ Models.ConsumerFamily := Models.full

/-- Whole proof inhabits exactly the approved native proposition. -/
theorem proved_full_type_identity :
    Models.Full.{uE, uH, uM} =
      (FullGeometricFamily.{uE, uH, uM} ∧ Models.ConsumerFamily) := full_identity

end Pro.MovingMass
