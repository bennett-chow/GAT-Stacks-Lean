import IndexTheory.Index.OpenEmbeddingLocalOrientation
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCharts
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalVanishing
import Mathlib.Tactic.Linter

/-!
# Invariance of dimension through local homology

Suppose:
- `Y` is a `T₁` space charted on a finite-dimensional real normed space `M`;
- some `T₁` space `X` has a local chart `φ` to another finite-dimensional real space `W`;
- `X` embeds openly into `Y`.

Then `dim M = dim W` (`finrank_eq_of_isOpenEmbedding`).

The proof compares integral local homology at a point of the chart domain. Point excision
for open embeddings (`OpenEmbeddingLocalOrientation.bijective_pointMap`) and DG's chart
isomorphisms identify the local homology of `M` and of `W` in every degree. DG's
`exists_integralLocalHomology_generator` gives a generator in the top degree, and
`integralLocalHomology_subsingleton_of_finrank_lt` gives vanishing above the dimension.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.LocalHomologyDimension
open Set Topology DifferentialGeometry.Topology
open IndexTheory.Index.OpenEmbeddingLocalOrientation

private theorem not_subsingleton_of_generator {X : Type} [TopologicalSpace X] {n : ℕ} {x : X}
    (c : integralLocalHomology n x) (hc : Function.Bijective (fun k : ℤ => k • c)) :
    ¬ Subsingleton (integralLocalHomology n x) := by
  intro hs
  exact one_ne_zero (hc.1 (Subsingleton.elim ((1 : ℤ) • c) ((0 : ℤ) • c)))

/-- **Invariance of dimension.** A space with a local chart to `W` that embeds openly into a
space charted on `M` forces `dim M = dim W`. -/
theorem finrank_eq_of_isOpenEmbedding {M W X Y : Type}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T1Space Y] [ChartedSpace M Y]
    (φ : OpenPartialHomeomorph X W) (x : X) (hx : x ∈ φ.source)
    (j : C(X, Y)) (hj : IsOpenEmbedding j) :
    Module.finrank ℝ M = Module.finrank ℝ W := by
  have hpt : MapsTo j ({x}ᶜ) ({j x}ᶜ) := fun y hy h => hy (hj.injective h)
  have hWM : ∀ n, Subsingleton (integralLocalHomology n (chartAt M (j x) (j x))) →
      Subsingleton (integralLocalHomology n (φ x)) := by
    intro n hs
    have h1 : Subsingleton (integralLocalHomology n (j x)) :=
      (integralLocalHomologyChartIso (Y := M) n (j x)).toLinearEquiv.injective.subsingleton
    have h2 : Subsingleton (integralLocalHomology n x) :=
      (bijective_pointMap n j hj x hpt).1.subsingleton
    exact (integralLocalHomologyOpenPartialHomeomorphIso n φ x hx).toLinearEquiv.symm.injective.subsingleton
  have hMW : ∀ n, Subsingleton (integralLocalHomology n (φ x)) →
      Subsingleton (integralLocalHomology n (chartAt M (j x) (j x))) := by
    intro n hs
    have h1 : Subsingleton (integralLocalHomology n x) :=
      (integralLocalHomologyOpenPartialHomeomorphIso n φ x hx).toLinearEquiv.injective.subsingleton
    have h2 : Subsingleton (integralLocalHomology n (j x)) :=
      (bijective_pointMap n j hj x hpt).2.subsingleton
    exact (integralLocalHomologyChartIso (Y := M) n (j x)).toLinearEquiv.symm.injective.subsingleton
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    obtain ⟨c, hc⟩ := exists_integralLocalHomology_generator (chartAt M (j x) (j x))
    exact not_subsingleton_of_generator c hc
      (hMW _ (integralLocalHomology_subsingleton_of_finrank_lt _ h _))
  · by_contra h
    rw [not_le] at h
    obtain ⟨c, hc⟩ := exists_integralLocalHomology_generator (φ x)
    exact not_subsingleton_of_generator c hc
      (hWM _ (integralLocalHomology_subsingleton_of_finrank_lt _ h _))

end IndexTheory.Index.LocalHomologyDimension
#lint- only unusedArguments simpNF checkType synTaut
