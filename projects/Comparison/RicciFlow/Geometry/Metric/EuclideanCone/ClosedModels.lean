/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.LinkPrecompact
import RicciFlow.Geometry.Metric.EuclideanCone.RoundProduct
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedUniqueness

/-! Vertex-centered k-split cones form a closed class under proper pointed limits. -/

noncomputable section

open Set Filter WithLp GromovHausdorff
open scoped Topology

namespace Metric.SplitCone

/-- Replacing the link by its angular model fixes the entire pointed cone up to isometry. -/
def angularLinkIsometry (k : ℕ) (Z : Type*) [MetricSpace Z] :
    SplitCone k Z ≃ᵢ SplitCone k (AngularLink Z) :=
  IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl _) (EuclideanCone.angularLinkIsometry _)

private theorem exists_pointed_splitCone_of_nonempty_links (k : ℕ) (Z : ℕ → Type*)
    [∀ i, MetricSpace (Z i)] [∀ i, CompactSpace (Z i)] [∀ i, Nonempty (Z i)]
    {X : Type*} [MetricSpace X] [ProperSpace X] (p : X)
    (h : TendstoPointedGromovHausdorff (fun i => SplitCone k (Z i)) (fun _ => vertex) p) :
    ∃ (W : Type) (_ : MetricSpace W) (_ : CompactSpace W) (e : X ≃ᵢ SplitCone k W),
      e p = vertex := by
  obtain ⟨a, φ, hφ, ha⟩ := exists_tendsto_link_subseq_of_pointed_limit _ _ h
  have hc := tendstoPointedGromovHausdorff_of_link_ghDist k
    (fun i => AngularLink (Z (φ i))) a.Rep (by
      simpa only [ghDist, a.toGHSpace_rep, dist_self] using ha.dist (tendsto_const_nhds (x := a)))
  have hc' := hc.map_source_isometryEquiv (fun i => angularLinkIsometry k (Z (φ i)))
    (b := fun _ => vertex) (fun _ => rfl)
  obtain ⟨e, he⟩ := (h.comp hφ.tendsto_atTop).exists_isometryEquiv hc'
  exact ⟨a.Rep, inferInstance, inferInstance, e, he⟩

/-- Closedness of the pointed model class, allowing empty links and any original link diameter.
Only properness of the prescribed limit is needed. -/
theorem exists_pointed_splitCone_of_limit (k : ℕ) (Z : ℕ → Type*)
    [∀ i, MetricSpace (Z i)] [∀ i, CompactSpace (Z i)]
    {X : Type*} [MetricSpace X] [ProperSpace X] (p : X)
    (h : TendstoPointedGromovHausdorff (fun i => SplitCone k (Z i)) (fun _ => vertex) p) :
    ∃ (W : Type) (_ : MetricSpace W) (_ : CompactSpace W) (e : X ≃ᵢ SplitCone k W),
      e p = vertex := by
  by_cases hn : ∃ᶠ i in atTop, Nonempty (Z i)
  · obtain ⟨φ, hφ, hs⟩ := extraction_of_frequently_atTop hn
    let : ∀ i, Nonempty (Z (φ i)) := hs
    exact exists_pointed_splitCone_of_nonempty_links k (fun i => Z (φ i)) p
      (h.comp hφ.tendsto_atTop)
  · have hh : ∀ᶠ i in atTop, IsEmpty (Z i) := by
      simpa only [not_frequently, not_nonempty_iff] using hn
    obtain ⟨φ, hφ, hs⟩ := extraction_of_frequently_atTop hh.frequently
    let : ∀ i, IsEmpty (Z (φ i)) := hs
    let e (i : ℕ) : Z (φ i) ≃ᵢ Empty :=
      { Equiv.equivOfIsEmpty _ _ with isometry_toFun := fun z => isEmptyElim z }
    let f (i : ℕ) : SplitCone k (Z (φ i)) ≃ᵢ SplitCone k Empty :=
      IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl _) (EuclideanCone.congr (e i))
    have hc := tendstoPointedGromovHausdorff_of_isometries (fun i => SplitCone k (Z (φ i)))
      (fun _ => vertex) (vertex : SplitCone k Empty) (fun i => f i) (fun i => (f i).isometry)
      (fun _ => rfl) (fun i => (f i).surjective)
    obtain ⟨F, hF⟩ := (h.comp hφ.tendsto_atTop).exists_isometryEquiv hc
    exact ⟨Empty, inferInstance, inferInstance, F, hF⟩

end Metric.SplitCone
