/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.DirectionalTangentIsolation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SequentialWindowIsolation

/-! # Uniqueness from a sequential observation and ancient-direction rigidity -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x : F.Slice t)
  (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))

/-- A positive verdict in one row of every converging sequence suffices. Once every
past dilation has that verdict, the remaining rigidity statement need only propagate
from the ancient end toward zero. All tangents and all scales refer to the same pole. -/
theorem tangentAtInfinity_isometric_of_sequential_observation_on_past
    (hI : Iic (t : ℝ) ⊆ I) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hQ : IsRoundShrinkingCylinder Q) (htan : F.IsTangentFlowAtInfinity t x Q)
    (G : MetricFlowPair.{u} (Iic (0 : ℝ)) → Prop)
    (hseq : ∀ V : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)),
      (∀ i, F.IsTangentFlowAtInfinity t x (V i)) →
      (∀ T : ℝ, 0 < T → Tendsto (fun i => modelWindowDistance (V i) Q T) atTop (𝓝 0)) →
      ∃ i, G (V i))
    (hpast : ∀ V, F.IsTangentFlowAtInfinity t x V →
      (∀ (a : ℝ≥0) (_ : NeZero a), (a : ℝ) ≤ 1 / 2 → G (dilatedPast V a)) →
        Nonempty (V.AEIsometry Q)) :
    ∀ V, F.IsTangentFlowAtInfinity t x V → Nonempty (V.AEIsometry Q) := by
  obtain ⟨T,hT,δ,hδ,hdetect⟩ := exists_detecting_window F t x Q G hseq
  exact tangentAtInfinity_isometric_of_past_dilations F t x Q hI hH hQ htan G hT hδ hdetect hpast

end BryantBlueprint.SphericalEnd
