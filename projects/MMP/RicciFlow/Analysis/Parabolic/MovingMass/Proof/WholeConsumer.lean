/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.RoundModel
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.ZeroEmptyModels

/-! All five genuine physical model clauses and the full native conjunction. -/
namespace Pro.MovingMass.Models
universe uE uH uM

/-- Every approved positive-dimensional and degenerate physical consumer is proved. -/
theorem consumerFamily : ConsumerFamily :=
  ⟨roundConsumer, scaledLineConsumer, zeroDimensionalConsumer,
    emptyDomainConsumer, emptyCarrierConsumer⟩

/-- The whole geometric family and every genuine model hold on their original carriers. -/
theorem full : Full.{uE, uH, uM} := ⟨fullGeometricFamily, consumerFamily⟩

end Pro.MovingMass.Models
