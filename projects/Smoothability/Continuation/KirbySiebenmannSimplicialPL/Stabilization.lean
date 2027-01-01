import Continuation.KirbySiebenmannSimplicialPL.Simplicial
import Smoothability.Topology.HomeomorphismFamilyStabilization

/-! Finite-stage stabilization of the joint-PL subgroup by the identity on the added fiber. -/
noncomputable section
open Set TauCeti CategoryTheory
namespace Smoothability.TopologicalHomeomorphismFamily

universe u
variable {P A : Type*} [TopologicalSpace P] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem HasPLFiberEvaluation.stabilize {i : P → A} {e : TopologicalHomeomorphismFamily P F}
    (he : HasPLFiberEvaluation i e) : HasPLFiberEvaluation i (stabilize V e) := by
  obtain ⟨k, hk, heq⟩ := he
  let a := ContinuousLinearMap.fst ℝ A (F × V)
  let b := ContinuousLinearMap.snd ℝ A (F × V)
  let s := a.prod ((ContinuousLinearMap.fst ℝ F V).comp b)
  let t := (ContinuousLinearMap.snd ℝ F V).comp b
  have hs : MapsTo s (range i ×ˢ univ) (range i ×ˢ univ) := fun _ hz => ⟨hz.1, trivial⟩
  refine ⟨fun z => (k (s z), t z), (hk.comp
    (isPLOn_continuousAffineMap s.toContinuousAffineMap _) hs).prodMk
    (isPLOn_continuousAffineMap t.toContinuousAffineMap _), ?_⟩
  rintro p ⟨v, w⟩
  change (k (i p, v), w) = ((e.homeomorph (p, v)).2, w)
  rw [heq]

/-- The actual stabilization of a jointly PL family stays jointly PL, in both directions. -/
theorem stabilize_mem_plSubgroup {i : P → A} {e : TopologicalHomeomorphismFamily P F}
    (he : e ∈ plSubgroup i) : stabilize V e ∈ plSubgroup i := by
  refine ⟨he.1.stabilize V, ?_⟩
  rw [← map_inv]
  exact he.2.stabilize V

private def plStabilize (n : SimplexCategory) :
    simplexPLSubgroup F n →* simplexPLSubgroup (F × V) n where
  toFun e := ⟨stabilize V e.1, stabilize_mem_plSubgroup V e.2⟩
  map_one' := Subtype.ext ((stabilize V).map_one)
  map_mul' x y := Subtype.ext ((stabilize V).map_mul x.1 y.1)

/-- Stabilization restricts to a natural transformation of genuine PL simplicial groups. -/
def plSimplicialStabilization : plSimplicial F ⟶ plSimplicial (F × V) where
  app n := GrpCat.ofHom (plStabilize V n.unop)
  naturality := by
    intro _ _ f
    apply GrpCat.ext
    intro e
    apply Subtype.ext
    exact stabilize_pullback V (SimplexCategory.toTop₀.map f.unop).hom e.1

/-- The square into the original TOP simplicial stabilization commutes on the nose. -/
theorem plSimplicialStabilization_inclusion :
    plSimplicialStabilization (F := F) V ≫ plSimplicialInclusion (F × V) =
      plSimplicialInclusion F ≫ simplicialStabilization F V := by
  apply NatTrans.ext
  funext n
  apply GrpCat.ext
  intro _
  rfl

end Smoothability.TopologicalHomeomorphismFamily
