/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Completion

/-!
# A dense isometry identifies the native metric completions

The actual native completion map is an isometry with dense closed range.
Its resulting isometric equivalence extends the original map on every point.
-/

open Set UniformSpace

/-- A dense isometry extends to an isometric equivalence of the actual completions,
with the original map retained on all original points. -/
theorem Isometry.exists_completion_isometryEquiv
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (hd : DenseRange f) :
    ∃ e : Completion X ≃ᵢ Completion Y,
      ∀ x : X, e (x : Completion X) = (f x : Completion Y) := by
  let F : Completion X → Completion Y := Completion.map f
  have hF : Isometry F := hf.completion_map
  have htrace : F ∘ (fun x : X ↦ (x : Completion X)) =
      (fun y : Y ↦ (y : Completion Y)) ∘ f := by
    funext x
    exact Completion.map_coe hf.uniformContinuous x
  have hdF : DenseRange F := by
    apply DenseRange.of_comp (g := fun x : X ↦ (x : Completion X))
    rw [htrace]
    exact Completion.denseRange_coe.comp hd (Completion.continuous_coe Y)
  have hsurj : Function.Surjective F := by
    intro y
    have h := hdF y
    rwa [hF.isClosedEmbedding.isClosed_range.closure_eq] at h
  let e : Completion X ≃ᵢ Completion Y :=
    ⟨Equiv.ofBijective F ⟨hF.injective, hsurj⟩, hF⟩
  exact ⟨e, fun x ↦ Completion.map_coe hf.uniformContinuous x⟩
