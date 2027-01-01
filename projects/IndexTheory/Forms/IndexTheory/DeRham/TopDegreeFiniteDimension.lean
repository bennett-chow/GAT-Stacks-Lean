import IndexTheory.DeRham.TopDegreeDeRhamLocal
import IndexTheory.DeRham.DeRhamDisjointUnion
import Mathlib.Topology.Connected.LocallyConnected
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

/-! # Top-degree cohomology on a compact oriented manifold

A compact manifold has finitely many connected components. Restriction to these open and
closed components, followed by integration on each component, identifies top-degree de Rham
cohomology with the real-valued functions on the set of components. In particular, top-degree
cohomology is finite-dimensional without a connectedness assumption, including for the empty
manifold.
-/

noncomputable section

open Manifold TopologicalSpace Set Function DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ}

private def topComponentsEquiv (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n + 1)) :
    deRhamCohomology (IM := I) (M := M) (n + 1) ≃ₗ[ℝ] (ConnectedComponents M → ℝ) := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; omega)
  letI : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  letI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let U : ConnectedComponents M → Opens M := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c}, (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have hdisj : Pairwise (Disjoint on U) := by
    intro c d hcd
    apply disjoint_iff.mpr
    ext x
    change (And (ConnectedComponents.mk x = c) (ConnectedComponents.mk x = d)) ↔ False
    exact ⟨fun h => hcd (h.1.symm.trans h.2), False.elim⟩
  have hcover : ⨆ c, U c = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨ConnectedComponents.mk x, rfl⟩
  letI : ∀ c, CompactSpace (U c) := fun c =>
    isCompact_iff_compactSpace.mp
      ((isClosed_singleton.preimage ConnectedComponents.continuous_coe).isCompact)
  letI : ∀ c, ConnectedSpace (U c) := fun c => by
    apply Subtype.connectedSpace
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  exact (djCohomologyEquivOfCover I hdisj hcover (n + 1)).trans
    (LinearEquiv.piCongrRight fun c =>
      deRhamCohomologyTopEquiv (g.restrictOpen (U c)) (o.restrictOpen (U c)))

/-- Top-degree de Rham cohomology of a compact oriented boundaryless manifold is
finite-dimensional, without requiring connectedness. -/
theorem deRhamCohomology_top_finiteDimensional (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n + 1)) :
    FiniteDimensional ℝ (deRhamCohomology (IM := I) (M := M) (n + 1)) := by
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  exact (topComponentsEquiv g o).symm.finiteDimensional

/-- The dimension of top-degree de Rham cohomology is the number of connected components. -/
theorem finrank_deRhamCohomology_top_eq_card_connectedComponents
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n + 1)) :
    Module.finrank ℝ (deRhamCohomology (IM := I) (M := M) (n + 1)) =
      Nat.card (ConnectedComponents M) := by
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let : Fintype (ConnectedComponents M) := Fintype.ofFinite _
  rw [(topComponentsEquiv g o).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

end IndexTheory.DeRham
