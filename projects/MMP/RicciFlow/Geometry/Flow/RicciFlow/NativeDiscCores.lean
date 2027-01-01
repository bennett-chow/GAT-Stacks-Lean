/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRestriction

/-! # Compact cores in the ambient atlas -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Local coordinates given before deleting the zero set.
The continuous weight includes the exceptional and metric
factors. The projection equation only concerns positive height. -/
def nativeDiscAmbientData {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (q : X → ℝ) (y : X → E)
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (u : X → E → ℝ) (s : X → E → ℂ) (b : X → E → E) : Prop :=
  ∀ p, p ∈ (T p).source ∧ U p ⊆ (T p).target ∧
    nativeDiscPatch {T p p} (U p) (q ∘ (T p).symm) (u p) (s p) (b p) ∧
    ∀ z ∈ U p, 0 < q ((T p).symm z) → s p z • y ((T p).symm z) = b p z

/-- Extract a finite family of compact coordinate cores
covering the whole ambient space. -/
def nativeDiscCoresContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    [ProperSpace E] (T : X → OpenPartialHomeomorph X E) (U : X → Set E),
    (∀ p, p ∈ (T p).source ∧ IsOpen (U p) ∧ T p p ∈ U p) →
    ∃ (J : Finset X) (K : X → Set E), (∀ p, IsCompact (K p) ∧ K p ⊆ U p) ∧
      ∀ x, ∃ p ∈ J, x ∈ (T p).source ∧ T p x ∈ K p

/-- Cover by the preimages of open balls, keeping the
corresponding closed balls inside the same chart domains. -/
theorem native_disc_cores : nativeDiscCoresContract := by
  intro X E _ _ _ _ T U h
  have hball (p : X) : ∃ r : ℝ, 0 < r ∧ closedBall (T p p) r ⊆ U p :=
    nhds_basis_closedBall.mem_iff.mp ((h p).2.1.mem_nhds (h p).2.2)
  choose r hr hs using hball
  let V := fun p => (T p).source ∩ T p ⁻¹' ball (T p p) (r p)
  have ho (p : X) : IsOpen (V p) := (T p).isOpen_inter_preimage isOpen_ball
  have hcov : univ ⊆ ⋃ p, V p :=
    fun p _ => mem_iUnion.mpr ⟨p, (h p).1, mem_ball_self (hr p)⟩
  obtain ⟨J, hj⟩ := isCompact_univ.elim_finite_subcover V ho hcov
  refine ⟨J, fun p => closedBall (T p p) (r p),
    fun p => ⟨isCompact_closedBall _ _, hs p⟩, ?_⟩
  intro x
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp (hj (mem_univ x))
  exact ⟨p, hp, hx.1, ball_subset_closedBall hx.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
