/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorL2Multiplier

/-! # Original completed cutoff multiplication belongs to its native support closure -/
public section
noncomputable section
open Bundle TauCeti Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (s : TangentSpinLift I M)

/-- Genuine scalar support gives membership in the closure of original supported
native sections for every old completed L2 spinor, by the original native density. -/
theorem spinorL2SmoothMul_mem_supported_closure
    (κ : M → ℝ) (hκ : ContMDiff I 𝓘(ℝ, ℝ) ∞ κ)
    (K : Set M) (hK : tsupport κ ⊆ K) (v : s.SpinorL2) :
    s.spinorL2SmoothMul κ hκ v ∈ closure {w | ∃ ψ : s.SmoothSpinorL2,
      (∀ x, x ∉ K → s.toSpinorSection ψ x = 0) ∧ s.spinorL2Embedding ψ = w} := by
  refine s.denseRange_spinorL2Embedding.induction_on v
    (isClosed_closure.preimage (s.spinorL2SmoothMul κ hκ).continuous) ?_
  intro ψ
  rw [s.spinorL2SmoothMul_embedding]
  apply subset_closure
  refine ⟨s.smoothSpinorL2Mul κ hκ ψ, ?_, rfl⟩
  intro x hx
  change κ x • s.toSpinorSection ψ x = 0
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hK h)), zero_smul]

end Smoothability.TangentSpinLift
