import Continuation.KirbySiebenmannSimplicialPL.Displacement
import Continuation.KirbySiebenmannSimplicialPL.Stabilization

/-! A nonconstant edge of jointly PL homeomorphisms with a moving kink on the original real line. -/
noncomputable section
open Set TauCeti Convexity Smoothability.TopologicalHomeomorphismFamily
open scoped Manifold Simplicial

private def center : C(StdSimplex ℝ (Fin 2), ℝ) :=
  ⟨fun t => t.weights 0, StdSimplex.continuous_weights_apply ℝ _⟩

private def movingKink : Smoothability.TopologicalHomeomorphismFamily (StdSimplex ℝ (Fin 2)) ℝ :=
  pullback center (displacementFamily doubleRight)

example : movingKink ∈ simplexPLSubgroup ℝ ⦋1⦌ := by
  obtain ⟨hf, hi⟩ := (mem_PLGroupoid_iff 𝓘(ℝ, ℝ)).mp doubleRight_mem_PLGroupoid
  apply simplex_displacement_mem_plSubgroup ⦋1⦌ (ContinuousLinearMap.proj (0 : Fin 2))
  · simpa only [mfld_simps] using hf
  · simpa only [mfld_simps] using hi

example :
    (movingKink.homeomorph (StdSimplex.single (0 : Fin 2), -(1 / 2 : ℝ))).2 = -1 ∧
      (movingKink.homeomorph (StdSimplex.single (1 : Fin 2), -(1 / 2 : ℝ))).2 = -(1 / 2 : ℝ) := by
  change doubleRight (((StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 0) + -(1 / 2 : ℝ)) -
        doubleRight ((StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 0) = -1 ∧
    doubleRight (((StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 0) + -(1 / 2 : ℝ)) -
        doubleRight ((StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 0) = -(1 / 2 : ℝ)
  norm_num [doubleRight_apply, Finsupp.single_apply]
