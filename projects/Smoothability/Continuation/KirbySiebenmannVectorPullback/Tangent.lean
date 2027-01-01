import Continuation.KirbySiebenmannVectorPullback.Atlas
import Continuation.KirbySiebenmannVectorPullback.Transitions
import Continuation.KirbySiebenmannIntrinsicClassifier.Tangent
import Continuation.KirbySiebenmannSmoothReduction.Filling

/-! The smooth tangent classifier is computed by the original tangent vector bundle. -/
noncomputable section
open CategoryTheory Bundle Manifold TopologicalSpace Set
open scoped Manifold ContDiff
namespace Smoothability
open IndexTheory.Donaldson TopologicalHomeomorphismFamily
local notation "I₄" => 𝓘(ℝ, Model4)
variable (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace Model4 M]
  [IsManifold I₄ ∞ M]

theorem tangentClassifierPullback_eq_vectorBundle (d : ℕ) :
    tangentClassifierPullback M d =
      vectorBundleClassifierPullback (B := TopCat.of M) Model4 (TangentSpace I₄) d := by
  let N := diagonalNeighborhood I₄ M
  let a := diagonalTangentChart (M := M) I₄
  let b := vectorBundleMicrobundleChartAt Model4 (TangentSpace I₄ (M := M))
  let c (i : M) := trivializationAt Model4 (TangentSpace I₄) i
  have ha (i : M) : (a i).FillsOverBase N := diagonalTangentChart_fills_neighborhood I₄ i
  have hb (i : M) : (b i).FillsOverBase ⊤ :=
    vectorBundleMicrobundleChart_fills_top (B := TopCat.of M) Model4 (TangentSpace I₄) (c i)
  have hB (x : M) : ∃ i, x ∈ (b i).baseSet := ⟨x, mem_baseSet_trivializationAt _ _ x⟩
  have hA (x : M) : ∃ i, x ∈ (a i).baseSet := hB x
  have hr (i : M) : (a i).baseSet ≤ (b i).baseSet := fun _ hx => hx
  have he := chartCechBarMap_covered_transitions (A := TopCat.of M) (B := TopCat.of M)
    N ⊤ a b ha hb (𝟙 (TopCat.of M)) id (fun i _ hx => hr i hx) (by
      intro i j x hi hj v
      have h := diagonalTangentChart_transition I₄ i j x ⟨hi, hj⟩ v
      exact (congrArg Prod.snd h).trans ((c i).coordChangeL_apply' (c j) ⟨hi, hj⟩ v))
  refine (tangentClassifierPullback_eq M d N a ha hA).trans ?_
  let f := chartCechBarMap (B := TopCat.of M) (E := Model4) ⊤ b hb
  exact (congrArg (fun k => chartClassifierPullback (M := TopCat.of M) (E := Model4)
    (fun i => (a i).baseSet) hA k d) he).trans
    (chartClassifierPullback_refinement (M := TopCat.of M) _ _ id hr hA hB f d)

end Smoothability
