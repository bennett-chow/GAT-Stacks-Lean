import Continuation.KirbySiebenmannStableCosets.All
import Continuation.KirbySiebenmannCosets.Shear
import IndexTheory.Donaldson.Model4

/-! Original four-dimensional stage zero and a planar test that survives stabilization. -/
noncomputable section
open CategoryTheory Limits Smoothability.TopologicalHomeomorphismFamily IndexTheory.Donaldson
open scoped Simplicial

example (d : SimplexCategory)
    (g : Smoothability.TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj d) Model4) :
    (colimit.ι (topPLCosetTower Model4) 0).app (.op d) ((topPLProjection Model4).app (.op d)
      (1 : Smoothability.TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj d) Model4)) =
        (colimit.ι (topPLCosetTower Model4) 0).app (.op d) ((topPLProjection Model4).app (.op d) g)
      ↔ g ∈ simplexPLSubgroup Model4 d := by
  refine (stableTopPLCoset_same_stage_eq_iff Model4 0 d 1 g).trans ?_
  let G := Smoothability.TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj d) Model4
  change (1 : G)⁻¹ * g ∈ simplexPLSubgroup Model4 d ↔ _
  rw [inv_one, one_mul]

example :
    let ι := (colimit.ι (topPLCosetTower (ℝ × ℝ)) 0).app (.op ⦋0⦌)
    ι ((topPLProjection (ℝ × ℝ)).app _ (quadraticShearFamily
      (ContinuousMap.const (SimplexCategory.toTop₀.obj ⦋0⦌) (1 : ℝ)))) ≠
        ι (topPLIdentityVertex (ℝ × ℝ)) :=
  (stableTopPLCoset_stage_injective (ℝ × ℝ) 0 ⦋0⦌).ne quadraticShear_nonidentity_vertex
