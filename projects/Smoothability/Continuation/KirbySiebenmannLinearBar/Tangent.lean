import Continuation.KirbySiebenmannLinearBar.Lift
import Continuation.KirbySiebenmannSmoothReduction.LinearAtlas

/-! The actual smooth tangent Čech-bar map factors through the bar of fiberwise linear families. -/
noncomputable section
open Bundle CategoryTheory Manifold Opposite Set Topology TopologicalSpace
open scoped Simplicial Manifold ContDiff
namespace Smoothability
open TopologicalHomeomorphismFamily IndexTheory.Donaldson
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
  [IsManifold I₄ ∞ M]

/-- The original TOP-bar map selected by the transported tangent atlas on any admitted
diagonal neighborhood factors uniquely through the bar of actual fiber-linear families.
The simplex parameter, the true nonconstant tangent linear equivalences and the original
Čech-bar inclusion are retained. -/
theorem exists_tangent_chartCechBarMap_fiberLinear_factorization (N : Opens (M × M))
    (hN : IsDiagonalBundleNeighborhoodOn N ⊤) :
    ∃ a : M → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
        (topologicalDiagonalProjection (M := M)),
      (∀ p, p ∈ (a p).baseSet) ∧
      (∀ p, (a p).baseSet = (diagonalTangentChart I₄ p).baseSet) ∧
      ∃ hf : ∀ p, (a p).FillsOverBase N,
        ∃! g : singularCechDiagonal (B := TopCat.of M) (fun p => (a p).baseSet) ⟶
          fiberLinearBar Model4,
          g ≫ fiberLinearBarInclusion Model4 = chartCechBarMap (B := TopCat.of M) N a hf := by
  obtain ⟨a, hb, hf, hlin⟩ := exists_smooth_diagonal_linear_atlas N hN
  refine ⟨a, ?_, hb, hf, ?_⟩
  · intro p
    rw [hb p]
    exact mem_baseSet_trivializationAt Model4 (TangentSpace I₄) p
  · let U : M → Opens (TopCat.of M) := fun p => (a p).baseSet
    let f := chartCechBarMap (B := TopCat.of M) N a hf
    apply existsUnique_fiberLinearBar_lift Model4 f
    intro n x i j hij
    apply (mem_fiberLinearSubgroup_iff Model4 _).mpr
    intro t
    let z := singularCechParameter U n x t
    let y := cechNerveBase U n.len z
    let idx (l : Fin (n.len + 1)) := (cechNerveComponent U n.len l z).1
    have hy (l : Fin (n.len + 1)) : y ∈ (a (idx l)).baseSet := cechNerveBase_mem U n.len l z
    let A := (trivializationAt Model4 (TangentSpace I₄) (idx i)).coordChangeL ℝ
      (trivializationAt Model4 (TangentSpace I₄) (idx j)) y
    refine ⟨A, fun v => ?_⟩
    have hrow : (chartBarArrow (f.app (op n) x) i j hij).homeomorph (t, v) =
        (t, ((a (idx j)).chart ((a (idx i)).chart.symm (y, v))).2) :=
      chartCechBarSimplex_arrow (B := TopCat.of M) N a hf n x i j hij t v
    exact hrow.trans (Prod.ext rfl (congrArg (fun z : M × Model4 => z.2)
      (hlin (idx i) (idx j) y (hy i) (hy j) v)))

end Smoothability
