/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometry
/-! # Composition of flow embeddings over nested time domains -/
open MeasureTheory ProbabilityTheory Set
universe u
namespace Bamler.MetricFlow.FlowIsometricEmbedding
/-- Compose flow isometric embeddings over nested time domains. -/
noncomputable def trans {I J K : Set ℝ} {F : MetricFlow.{u} I} {P : MetricFlow.{u} J}
    {Q : MetricFlow.{u} K} {hIJ : I ⊆ J} {hJK : J ⊆ K}
    (f : FlowIsometricEmbedding F P hIJ) (g : FlowIsometricEmbedding P Q hJK) :
    FlowIsometricEmbedding F Q (hIJ.trans hJK) :=
  FlowIsometry.trans f (FlowIsometry.restrict g hIJ)
end Bamler.MetricFlow.FlowIsometricEmbedding
