/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.CompactSectionExtension

/-!
# Smooth extension of a potential from a compact closed time slab

The hypothesis records actual local smooth extensions at the closed faces.
A finite smooth partition of unity glues them into one global smooth potential
which agrees on the entire original slab. No equation is extended.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Local smooth coefficient extensions on the actual closed time slab,
including both outer faces. This concerns the potential, not its solutions. -/
def PotentialLocallySmoothOn (Q : ℝ → M → ℝ) (a b : ℝ) : Prop :=
  ∀ p ∈ Icc a b ×ˢ (univ : Set M), ∃ U ∈ 𝓝 p, ∃ l : ℝ × M → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ l U ∧
      ∀ q ∈ U, q ∈ Icc a b ×ˢ (univ : Set M) → l q = Q q.1 q.2

/-- A globally smooth actual potential supplies its closed-slab coefficient
hypothesis directly, without any choice of extension. -/
theorem potentialLocallySmoothOn_of_contMDiff {Q : ℝ → M → ℝ}
    (hQ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q)) (a b : ℝ) :
    PotentialLocallySmoothOn (I := I) Q a b := by
  intro p _
  exact ⟨univ, univ_mem, Function.uncurry Q, hQ.contMDiffOn, fun _ _ _ => rfl⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- The actual locally smooth potential extends smoothly from a compact
closed slab, agreeing pointwise at both endpoints and every interior slice. -/
theorem exists_contMDiff_potential_extension {Q : ℝ → M → ℝ} {a b : ℝ}
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) :
    ∃ Q' : ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q') ∧
      EqOn Q' Q (Icc a b) := by
  obtain ⟨F, _, hF⟩ :=
    DifferentialGeometry.Topology.exists_contMDiffSection_eqOn_of_isCompact_of_local
      (I := 𝓘(ℝ, ℝ).prod I) (F := ℝ) (m := (⊤ : ℕ∞))
      (Bundle.Trivial (ℝ × M) ℝ) (isCompact_Icc.prod isCompact_univ)
      (Function.uncurry Q) (fun p hp => by
        obtain ⟨U, hU, l, hl, he⟩ := hQ p hp
        exact ⟨U, hU, l, fun q hq => Bundle.contMDiffWithinAt_section.mpr (hl q hq), he⟩)
  refine ⟨fun t x => F (t, x), ?_, fun t ht => funext (fun x => hF (t, x) ⟨ht, mem_univ x⟩)⟩
  intro p
  exact (Bundle.contMDiffAt_section p).mp (F.contMDiff p)

end RicciFlow.Analysis.Parabolic
