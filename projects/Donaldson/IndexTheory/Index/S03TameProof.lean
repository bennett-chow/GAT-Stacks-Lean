import IndexTheory.Index.S03Pi3Global
import IndexTheory.Index.S03Pi2Global
import IndexTheory.Index.S03Pi1Global
import Mathlib.Tactic.Linter

/-!
# S03 products: the named input `S03Products.TameProductInput`, proved

* `tameProductInput`: on every closed smooth 4-manifold `M`, for all geometry and partition data,
  Π1 (`S03Pi1Global.cliffordH1Bound_holds`), Π2 (`S03Pi2Global.cliffordH2Bound_holds`) and the
  tame Π3 (`S03Pi3Global.polarizedH3TameBound_holds`) hold, i.e. the frozen
  `S03Products.TameProductInput M`;
* `allTameProductInput`: the frozen `S03Products.AllTameProductInput`.

Transplanted from the pi-products scout probe `scoutpi-36b` (its audit commands are not kept in
the release module).
-/

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
open IndexTheory.Index
open scoped Manifold ContDiff

namespace IndexTheory.Index.S03TameProof

/-- **Π1, Π2 and the tame Π3** on one closed smooth 4-manifold: `S03Products.TameProductInput`. -/
theorem tameProductInput (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M] [T2Space M] [CompactSpace M] :
    S03Products.TameProductInput M := by
  intro g ι C q hm hq J _ ρ a b ha hb κ Qc J₀ _ σ a₀ b₀ ha₀ hb₀
  exact ⟨S03Pi1Global.cliffordH1Bound_holds C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀,
    S03Pi2Global.cliffordH2Bound_holds C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀,
    S03Pi3Global.polarizedH3TameBound_holds C g q hm hq ρ a b ha hb⟩

/-- **N2 / A2e on every closed smooth 4-manifold**: `S03Products.AllTameProductInput`. -/
theorem allTameProductInput : S03Products.AllTameProductInput := by
  intro X _ _ _ _ _
  exact tameProductInput X

end IndexTheory.Index.S03TameProof
#lint- only unusedArguments simpNF checkType synTaut
