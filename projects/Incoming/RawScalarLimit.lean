/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of scalar normalizations.
-/
import GaugePotential

/-! # Returning to the original scalar at the terminal time -/

noncomputable section

open Filter Manifold ComplexManifold
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V]

local notation "II" => 𝓘(ℝ, E)

/-- The correction at the endpoint is evaluated on the source.
No constancy along an exceptional fiber is needed. -/
theorem raw_scalar_limit (a b : C^∞⟮II, V; ℝ⟯) (φ : ℝ → C^∞⟮II, V; ℝ⟯)
    (x : V) {T L : ℝ}
    (h : Tendsto (fun s => gaugePotential a b φ s x) (𝓝[<] T) (𝓝 L)) :
    Tendsto (fun s => φ s x) (𝓝[<] T) (𝓝 (L + a x + T * b x)) := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ((h.add (tendsto_const_nhds (x := a x))).add
    (ht.mul (tendsto_const_nhds (x := b x)))).congr' ?_
  filter_upwards with s
  change φ s x - a x - s * b x + a x + s * b x = φ s x
  ring

end MMPCheck
end
