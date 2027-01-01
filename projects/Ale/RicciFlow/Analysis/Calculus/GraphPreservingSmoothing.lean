/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.LocalDiffeomorphSmoothing
import RicciFlow.Topology.MetricSpace.GraphTolerance

/-! # Local diffeomorphism smoothing preserving an open graph condition

A compact graph tolerance ensures that the actual local smoothing retains any
prescribed open relation between its arguments and values. This is the invariant
needed when successive chart replacements must keep compact sets in target charts.
-/

noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Local smoothing can preserve an arbitrary open condition on the actual
map's graph, while retaining all previously smooth points. -/
theorem PartialDiffeomorph.exists_C1_local_smoothing_in_open_relation
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ e.source) {W : Set (E × E)} (hW : IsOpen W)
    (hgraph : ∀ x ∈ e.source, (x, e x) ∈ W) :
    ∃ d : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      EqOn d id (e '' tsupport χ)ᶜ ∧
      (∀ x ∈ e.source, (x, d (e x)) ∈ W) ∧
      (∀ x ∈ e.source, ContDiffAt ℝ ∞ e x → ContDiffAt ℝ ∞ (d ∘ e) x) ∧
      ContDiffOn ℝ ∞ (d ∘ e) (interior {x | χ x = 1}) := by
  obtain ⟨ε, hε, htol⟩ := hc.exists_graph_tolerance
    (e.contMDiffOn.continuousOn.mono hs) hW (fun x hx => hgraph x (hs hx))
  obtain ⟨d, hfix, hnear, hpres, hsmooth⟩ := e.exists_C1_local_smoothing hχ hc hs hε
  refine ⟨d, hfix, ?_, hpres, hsmooth⟩
  intro x hx
  by_cases hxK : x ∈ tsupport χ
  · exact htol x hxK (d (e x)) (by simpa only [dist_eq_norm] using hnear x hx)
  · have himage : e x ∉ e '' tsupport χ := by
      rintro ⟨y, hy, hxy⟩
      exact hxK ((e.toPartialEquiv.injOn (hs hy) hx hxy) ▸ hy)
    rw [hfix himage]
    exact hgraph x hx
