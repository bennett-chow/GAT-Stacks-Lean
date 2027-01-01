/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineComposition
import RicciFlow.Bamler.MetricFlow.FlowBoxMetric
import RicciFlow.Bamler.MetricFlow.FlowBoxMapSpacetime

/-! # An ordinary flow reconstructed from the actual global worldlines

The inputs retain global survival and the dimension of the actual regular
slices. The fixed-manifold metrics, their Ricci evolution and the spacetime
product homeomorphism are constructed using the pinned flow-box geometry.
-/
noncomputable section
open Set Filter TopologicalSpace
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- Complete global worldlines and a fixed regular dimension reconstruct an
actual ordinary Ricci flow on one reference slice, together with its actual
spacetime product identification. -/
theorem worldline_exists_ordinary_flow_product {t : ℝ} (ht : t ∈ I) (n : ℕ)
    (hcover : ∀ z : F.regularPart, ∃ φ : F.RegularChart,
      φ.dim = n ∧ z ∈ range φ.toRegularPartChart)
    (hglobal : ∀ z : F.regularPart,
      I ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes z) :
    let A : Opens (SliceManifold F t n) := ⊤
    let S := F.regularPartSpacetime hI hIn hcompat
    ∃ e : (A × I) ≃ₜ F.regularPart,
      (∀ p, e p = S.survivalPoint ((p.1 : SliceManifold F t n) : F.regularPart) p.2) ∧
      IsRicciFlowOn (SliceManifold.flowBoxMetric hI hIn hcompat A) I := by
  intro A S
  have hsurv : ∀ y ∈ A, I ⊆ S.survivalTimes (y : F.regularPart) :=
    fun y _ => hglobal y
  have he := SliceManifold.isOpenEmbedding_survivalPoint_prod hI hIn hcompat A
    (J := I) (fun _ _ => self_mem_nhdsWithin) hsurv
  have honto : Function.Surjective (fun p : A × I =>
      S.survivalPoint ((p.1 : SliceManifold F t n) : F.regularPart) p.2) := by
    intro z
    let z₀ := S.survivalPoint z t
    have hz₀ : S.time z₀ = t := S.time_survivalPoint (hglobal z ht)
    obtain ⟨φ,hφdim,hφz⟩ := hcover z₀
    let y : SliceManifold F t n := ⟨z₀, hz₀, φ, hφdim, hφz⟩
    let r : I := ⟨S.time z,S.time_mem z⟩
    refine ⟨(⟨y,by trivial⟩,r), ?_⟩
    change S.survivalPoint (S.survivalPoint z t) (S.time z) = z
    rw [worldline_survivalPoint_compose (hglobal z ht) (S.time_mem_survivalTimes z),
      S.survivalPoint_time]
  refine ⟨he.isEmbedding.toHomeomorphOfSurjective honto, fun _ => rfl, ?_⟩
  exact SliceManifold.isRicciFlowOn_flowBoxMetric hI hIn hcompat A hsurv

end RicciFlow.VolumeDichotomy
