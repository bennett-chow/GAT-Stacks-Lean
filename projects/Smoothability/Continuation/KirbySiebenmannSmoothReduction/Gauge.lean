import Continuation.KirbySiebenmannSmoothReduction.LinearAtlas

/-! A whole-fiber change of charts intertwines the chosen TOP cocycle with the tangent cocycle. -/
noncomputable section
open Bundle Manifold Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Smoothability
open IndexTheory.Donaldson TopologicalMicrobundleChart
local notation "I₄" => 𝓘(ℝ, Model4)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
  [IsManifold I₄ ∞ M]

/-- On every common open refinement the actual gauge from the transported linear chart
to an arbitrary chosen filling chart intertwines the two entire TOP transitions. The
distinguished transition acts by the native tangent linear equivalence on every fiber. -/
theorem exists_diagonal_tangent_transition_gauge (N : Opens (M × M))
    (hN : IsDiagonalBundleNeighborhoodOn N ⊤) :
    ∃ a : M → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M)),
      (∀ p, (a p).baseSet = (diagonalTangentChart I₄ p).baseSet) ∧
      ∃ hf : ∀ p, (a p).FillsOverBase N, ∀ p q : M,
        ∀ c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
          (topologicalDiagonalProjection (M := M)),
        ∀ (hc : c.FillsOverBase N) (hd : d.FillsOverBase N) (U : Opens M)
          (hi : U ≤ (a p).baseSet) (hj : U ≤ (a q).baseSet) (hu : U ≤ c.baseSet)
          (hv : U ≤ d.baseSet),
          let L := fullTransitionFamily N (a p) (a q) (hf p) (hf q) U hi hj
          let C := fullTransitionFamily N c d hc hd U hu hv
          let G₁ := fullTransitionFamily N (a p) c (hf p) hc U hi hu
          let G₂ := fullTransitionFamily N (a q) d (hf q) hd U hj hv
          (∀ (y : U) (v : Model4), L.homeomorph (y, v) =
            (y, (trivializationAt Model4 (TangentSpace I₄) p).coordChangeL ℝ
              (trivializationAt Model4 (TangentSpace I₄) q) y.val v)) ∧ C * G₁ = G₂ * L := by
  obtain ⟨a, hb, hf, hlin⟩ := exists_smooth_diagonal_linear_atlas N hN
  refine ⟨a, hb, hf, fun p q c d hc hd U hi hj hu hv => ?_⟩
  constructor
  · intro y v
    have he := hlin p q y.val (hi y.property) (hj y.property) v
    exact Prod.ext rfl (congrArg (fun z : M × Model4 => z.2) he)
  · exact (fullTransitionFamily_cocycle N (a p) c d (hf p) hc hd U hi hu hv).trans
      (fullTransitionFamily_cocycle N (a p) (a q) d (hf p) (hf q) hd U hi hj hv).symm

end Smoothability
