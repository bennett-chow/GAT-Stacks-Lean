import Mathlib.Topology.Sets.Opens
import Mathlib.Basic.Real.Basic
import TauCeti.AlgebraicTopology.Singular.DirectedUnion

/-! Ordinary singular homology classes with real coefficients come from a stage. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology TopologicalSpace Topology

namespace IndexTheory.DeRham

/-- The actual inclusions of an increasing family that absorbs compact subsets jointly cover real
singular homology. -/
theorem exists_realSingularHomologyMap_inclusion_eq_of_compact_absorption
    {X J : Type} [TopologicalSpace X] [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (U : J → Opens X) (V : Opens X) (hU : Monotone U) (hUV : ∀ i, U i ≤ V)
    (hK : ∀ K : Set V, IsCompact K → ∃ i, Set.MapsTo (Subtype.val : V → X) K (U i))
    (k : ℕ) (y : (((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of V))) :
    ∃ i, ∃ a : (((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of (U i))),
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ (ULift.{0} ℝ))).map
        (TopCat.ofHom (ContinuousMap.inclusion (hUV i)))) a = y := by
  let F : J ⥤ TopCat.{0} :=
    { obj i := TopCat.of (U i)
      map f := TopCat.ofHom (ContinuousMap.inclusion (hU f.le)) }
  let c : Cocone F :=
    { pt := TopCat.of V
      ι := { app i := TopCat.ofHom (ContinuousMap.inclusion (hUV i)) } }
  have hr (K : Set c.pt) (h : IsCompact K) : ∃ i, K ⊆ Set.range (c.ι.app i) := by
    obtain ⟨i, hi⟩ := hK K h
    exact ⟨i, fun x hx => ⟨⟨((x : V) : X), hi hx⟩, rfl⟩⟩
  have hc := TauCeti.isColimitMapCoconeSingularHomology (ModuleCat.of ℝ (ULift.{0} ℝ)) k c
    (fun i => IsEmbedding.inclusion (hUV i)) hr
  exact Concrete.isColimit_exists_rep _ hc y

end IndexTheory.DeRham
