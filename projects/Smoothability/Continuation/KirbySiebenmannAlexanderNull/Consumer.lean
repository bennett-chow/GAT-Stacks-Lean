import Continuation.KirbySiebenmannAlexanderNull.All
import IndexTheory.Donaldson.Model4
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-! A compactly supported strictly based three-simplex contributes the stable identity. -/
noncomputable section
open CategoryTheory SSet Set Convexity IndexTheory.Donaldson
open Smoothability.TopologicalHomeomorphismFamily
open scoped Simplicial

example (p : (simplicialSet Model4).PtSimplex 3 (identityFamilyVertex Model4))
    (K : Set Model4) (hK : IsCompact K)
    (hfix : ∀ t v, v ∉ K → (SSet.yonedaEquiv p.map).fiberHomeomorph t v = v) :
    stableCosetStagePi Model4 0 3 (KanComplex.π.map (topPLProjection Model4)
      (y := topPLIdentityVertex Model4) rfl (KanComplex.π.mk p)) = 1 := by
  have : CompactSpace (SimplexCategory.toTop₀.obj ⦋3⦌) :=
    inferInstanceAs (CompactSpace (StdSimplex ℝ (Fin 4)))
  exact bounded_pointed_TOP_stable_coset_eq_one Model4 3 0 p
    (exists_displacement_bound_of_compact_support (SSet.yonedaEquiv p.map) K hK hfix)
