import IndexTheory.Index.OrbitLineGlobalThomConstruction
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineGlobalThomChartIndependence
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
open OrbitLineGlobalClassGluing OrbitLineGlobalThomConstruction
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- All actual charts of the original principal atlas, retaining their actual
atlas membership evidence. No enlarged or chosen replacement atlas is used. -/
abbrev AtlasCharts := {e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))) //
  MemTrivializationAtlas e}
instance chart_mem (a : AtlasCharts (X := X)) : MemTrivializationAtlas a.val := a.property

/-- Compactness and proved whole-overlap compatibility construct one original
class that restricts to the normalized local class of EVERY actual chart. -/
theorem all_chart_existsUnique [CompactSpace (QuotientBase (X := X))] (n : ℤ) :
    ∃! τ : integralRelativeCohomology 2 (OrbitLineSmallPair.puncturedTotal (X := X) n),
      OrbitLineThomNormalization.IsNormalized n τ ∧
        ∀ a : AtlasCharts (X := X), globalRestriction 2 n a.val.baseSet τ =
          OrbitLineLocalThom.localClass n a.val := by
  let e := fun a : AtlasCharts (X := X) => a.val
  have hc : (univ : Set (QuotientBase (X := X))) ⊆ ⋃ a, (e a).baseSet := by
    intro q _
    refine mem_iUnion.mpr ⟨⟨trivializationAt Circle (Fiber (X := X)) q,inferInstance⟩,?_⟩
    exact FiberBundle.mem_baseSet_trivializationAt Circle (Fiber (X := X)) q
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun a => (e a).baseSet)
    (fun a => (e a).open_baseSet) hc
  exact finite_existsUnique n e t (Subset.antisymm (subset_univ _) ht)

/-- The chosen original class is independent of the canonical-chart subcover:
it has the same prescribed restriction in EVERY original principal chart. -/
theorem thomClass_restrict_chart [CompactSpace (QuotientBase (X := X))] (n : ℤ)
    (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] :
    globalRestriction 2 n e.baseSet (thomClass (X := X) n) = OrbitLineLocalThom.localClass n e := by
  obtain ⟨σ,hσ,_hu⟩ := all_chart_existsUnique (X := X) n
  have hs : σ = thomClass n :=
    (Classical.choose_spec (compact_existsUnique n)).2 σ
      ⟨hσ.1,fun q => hσ.2 ⟨trivializationAt Circle (Fiber (X := X)) q,inferInstance⟩⟩
  rw [← hs]
  exact hσ.2 ⟨e,inferInstance⟩

end IndexTheory.Index.OrbitLineGlobalThomChartIndependence
#lint- only unusedArguments simpNF checkType synTaut
