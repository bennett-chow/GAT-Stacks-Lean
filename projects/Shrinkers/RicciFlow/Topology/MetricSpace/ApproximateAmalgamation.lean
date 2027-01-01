/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Gluing
/-! # Approximate amalgamation through an auxiliary metric space -/
open Set
universe u v w

namespace Metric
/-- An isometrically embedded space and an approximately matching family have a
common metric ambient with controlled cross distances. Mathlib's approximate
gluing constructs the actual metric and verifies its triangle inequality. -/
theorem exists_approximate_amalgam
    {X : Type u} {Y : Type v} {P : Type w} {W : Type*}
    [MetricSpace X] [MetricSpace Y] [MetricSpace P] [Nonempty W]
    (ι : X → P) (hι : Isometry ι) (Φ : W → P) (Ψ : W → Y)
    {ε : ℝ} (hε : 0 < ε)
    (hdis : ∀ a b, |dist (Φ a) (Φ b) - dist (Ψ a) (Ψ b)| ≤ 2 * ε) :
    ∃ (Z : Type (max v w)) (_ : MetricSpace Z) (i : X → Z) (j : Y → Z),
      Isometry i ∧ Isometry j ∧ ∀ (x : X) (a : W),
        dist (i x) (j (Ψ a)) ≤ dist (ι x) (Φ a) + ε := by
  let := Metric.glueMetricApprox Φ Ψ ε hε hdis
  refine ⟨P ⊕ Y, inferInstance, Sum.inl ∘ ι, Sum.inr, ?_, ?_, ?_⟩
  · have hi : Isometry (Sum.inl : P → P ⊕ Y) := Isometry.of_dist_eq (fun _ _ => rfl)
    exact hi.comp hι
  · exact Isometry.of_dist_eq (fun _ _ => rfl)
  · intro x a
    change (⨅ b, dist (ι x) (Φ b) + dist (Ψ a) (Ψ b)) + ε ≤ dist (ι x) (Φ a) + ε
    rw [add_le_add_iff_right]
    have hbd : BddBelow (Set.range (fun b => dist (ι x) (Φ b) + dist (Ψ a) (Ψ b))) :=
      ⟨0, forall_mem_range.mpr (fun _ => add_nonneg dist_nonneg dist_nonneg)⟩
    simpa using ciInf_le hbd a
end Metric
