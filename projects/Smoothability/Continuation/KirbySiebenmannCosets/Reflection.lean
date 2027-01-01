import Continuation.KirbySiebenmannCosets.Quotient

/-! Restricting to the added zero slice reflects joint PL regularity and equality of cosets. -/
noncomputable section
open Set TauCeti CategoryTheory
namespace Smoothability.TopologicalHomeomorphismFamily

universe u
variable {P A : Type*} [TopologicalSpace P] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem HasPLFiberEvaluation.of_stabilized {i : P → A}
    {e : TopologicalHomeomorphismFamily P F} (he : HasPLFiberEvaluation i (stabilize V e)) :
    HasPLFiberEvaluation i e := by
  obtain ⟨k, hk, heq⟩ := he
  let a := ContinuousLinearMap.fst ℝ A F
  let b := ContinuousLinearMap.snd ℝ A F
  let L := a.prod ((ContinuousLinearMap.inl ℝ F V).comp b)
  have hm : MapsTo L (range i ×ˢ univ) (range i ×ˢ univ) := fun _ hx => ⟨hx.1, trivial⟩
  refine ⟨fun z => (k (L z)).1, (isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ F V).toContinuousAffineMap univ).comp
    (hk.comp (isPLOn_continuousAffineMap L.toContinuousAffineMap _) hm) (mapsTo_univ _ _), ?_⟩
  intro p v
  have h := congrArg Prod.fst (heq p (v, 0))
  exact h

/-- Stabilization preserves and reflects membership in the original joint PL subgroup. -/
theorem stabilize_mem_plSubgroup_iff {i : P → A} (e : TopologicalHomeomorphismFamily P F) :
    stabilize V e ∈ plSubgroup i ↔ e ∈ plSubgroup i := by
  refine ⟨fun h => ⟨h.1.of_stabilized V, ?_⟩, stabilize_mem_plSubgroup V⟩
  apply HasPLFiberEvaluation.of_stabilized V
  rw [map_inv]
  exact h.2

/-- Distinct left cosets remain distinct after a finite-stage stabilization of their
actual original whole-fiber representatives. -/
theorem topPLCosetStabilization_injective (n : SimplexCategory) :
    Function.Injective ((topPLCosetStabilization F V).app (.op n)) := by
  intro a b
  refine QuotientGroup.induction_on a fun e => ?_
  refine QuotientGroup.induction_on b fun d h => ?_
  apply QuotientGroup.eq.mpr
  apply (stabilize_mem_plSubgroup_iff V (e⁻¹ * d)).mp
  rw [map_mul, map_inv]
  exact QuotientGroup.eq.mp h

end Smoothability.TopologicalHomeomorphismFamily
