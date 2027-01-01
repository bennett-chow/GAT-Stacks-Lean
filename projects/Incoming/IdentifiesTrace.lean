/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the normalized restart value.
-/
import MarkedIntegralTrace

/-! # The normalized value on any dense set of common labels

One incoming lift for each label in the dense set suffices. A trace of
currents alone does not provide the required equality of scalar limits.
-/

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology

namespace MMPCheck

/-- Every continuous representative with the given scalar limit on a
dense set of labels agrees on the entire target. The set can be chosen
after the resolution and after the slice family. -/
def IdentifiesTrace {Y V N : Type*} [TopologicalSpace Y] [TopologicalSpace N]
    (Ω : TopologicalSpace.Opens Y) (q : Y → N) (i : Ω → V)
    (T : ℝ) (φ : ℝ → V → ℝ) (Ψ : N → ℝ) : Prop :=
  ∀ U : N → ℝ, Continuous U → ∀ S : Set N, Dense S →
    (∀ y ∈ S, ∃ x : Ω, q x.val = y ∧
      Tendsto (fun t => φ t (i x)) (𝓝[<] T) (𝓝 (U y))) → U = Ψ

variable {Y V N : Type*} [TopologicalSpace Y] [TopologicalSpace N]
    {Ω : TopologicalSpace.Opens Y} {q : Y → N} {i : Ω → V}
    {T : ℝ} {φ : ℝ → V → ℝ} {Ψ : N → ℝ}

/-- Only the pointwise clause and continuity are used. -/
theorem identifies_trace (hc : Continuous Ψ)
    (lim : ∀ x : Ω, Tendsto (fun t => φ t (i x)) (𝓝[<] T) (𝓝 (Ψ (q x.val)))) :
    IdentifiesTrace Ω q i T φ Ψ := by
  intro U hU S hS hlim
  have hd : DenseRange (Subtype.val : S → N) := by
    unfold DenseRange
    rwa [Subtype.range_val]
  refine hd.equalizer hU hc (funext fun y => ?_)
  obtain ⟨x, hx, hx'⟩ := hlim y.val y.property
  have ht := lim x
  rw [hx] at ht
  exact tendsto_nhds_unique hx' ht

/-- Rewrite the prescribed outgoing integral trace in the incoming
normalization. The right-hand limit must be supplied on the outgoing
resolution, which may be different from the incoming resolution. -/
theorem identify_restart_value (h : IdentifiesTrace Ω q i T φ Ψ)
    {U : N → ℝ} (hU : Continuous U) {S : Set N} (hS : Dense S)
    (hl : ∀ y ∈ S, ∃ x : Ω, q x.val = y ∧
      Tendsto (fun t => φ t (i x)) (𝓝[<] T) (𝓝 (U y)))
    {R : Type*} [MeasurableSpace R] (μ : Measure R) (r : R → N) (G : ℝ → R → ℝ)
    (htr : Tendsto (fun t => eLpNorm (G t - U ∘ r) 1 μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => eLpNorm (G t - Ψ ∘ r) 1 μ) (𝓝[>] 0) (𝓝 0) := by
  rwa [h U hU S hS hl] at htr

end MMPCheck
end
