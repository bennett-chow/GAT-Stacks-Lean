/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineRestart

/-! # Physical time as the convex parameter of the endpoint forms -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Recover the convex weights in physical time. The additive
potential term stays unchanged when the background is rewritten. -/
def nativeDiscEndpointWeightsContract : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (A Z χ F G : V) (t T : ℝ),
    A + T • χ = Z → 0 < t → t < T → G = A + t • χ + F →
    t / T ∈ Ioo (0 : ℝ) 1 ∧ G - ((1 - t / T) • A + (t / T) • Z) = F

/-- Evaluate the affine path between its original endpoints
and cancel just that term from the physical form. -/
theorem native_disc_endpoint_weights : nativeDiscEndpointWeightsContract := by
  intro V _ _ A Z χ F G t T hZ ht htT hG
  have hT := ht.trans htT
  refine ⟨⟨div_pos ht hT, (div_lt_one hT).mpr htT⟩, ?_⟩
  rw [← hZ, smul_add, smul_smul, div_mul_cancel₀ _ hT.ne', ← add_assoc, ← add_smul,
    sub_add_cancel, one_smul, hG, add_sub_cancel_left]

end DifferentialGeometry.PDE.RicciFlow
end
