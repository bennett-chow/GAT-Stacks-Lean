/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.ConnectedComponent
import DifferentialGeometry.Topology.Manifold.Diffeomorph.Restriction

/-! # Retain a connected core in one compact manifold component -/
set_option autoImplicit false
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry
open scoped ContDiff Manifold Topology
namespace RicciFlow.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [CompactSpace N]

/-- Restrict a neighborhood diffeomorphism to the single connected compact
component containing its nonempty connected core. The same map is retained
pointwise, so later metric and graph identities transport without new choices. -/
theorem exists_connected_core_neighborhood
    {K : Set M} (hK : IsPreconnected K) (p : M) (hp : p ∈ K)
    (U : Opens M) (V : Opens N) (hKU : K ⊆ U) (Φ : Diffeomorph I J U V ∞) :
    let q : N := (Φ ⟨p, hKU hp⟩).val
    let W := connectedComponentOpen (I := J) q
    CompactSpace W ∧ ConnectedSpace W ∧
      ∃ (S : Opens M) (hSU : S ≤ U), K ⊆ S ∧
        ∃ (Z : Opens W) (d : Diffeomorph I J S Z ∞),
          ∀ x : S, ((d x).val : N) = (Φ ⟨x.val, hSU x.property⟩).val := by
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let S : Opens M := ⟨connectedComponentIn (U : Set M) p, U.isOpen.connectedComponentIn⟩
  have hSU : S ≤ U := connectedComponentIn_subset _ _
  have hKS : K ⊆ S := hK.subset_connectedComponentIn hp hKU
  have hpS : p ∈ S := hKS hp
  let q : N := (Φ ⟨p, hKU hp⟩).val
  let W := connectedComponentOpen (I := J) q
  obtain ⟨Y, _hYV, _himage, d₀, hd₀, _hinv⟩ :=
    DifferentialGeometry.Manifold.Diffeomorph.exists_restrict_opens Φ S hSU
  have hconnS : IsConnected (S : Set M) :=
    isConnected_connectedComponentIn_iff.mpr (hKU hp)
  let : ConnectedSpace S := Subtype.connectedSpace hconnS
  have hconnY : IsPreconnected (Y : Set N) := by
    have hh := isPreconnected_range ((continuous_subtype_val).comp d₀.continuous)
    have heq : range (fun x : S => (d₀ x).val) = (Y : Set N) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact (d₀ x).property
      · intro hy
        exact ⟨d₀.symm ⟨y, hy⟩, by simp⟩
    change IsPreconnected (range (fun x : S => (d₀ x).val)) at hh
    rwa [heq] at hh
  have hqY : q ∈ Y := by
    have heq : (d₀ ⟨p, hpS⟩).val = q := hd₀ ⟨p, hpS⟩
    rw [← heq]
    exact (d₀ ⟨p, hpS⟩).property
  have hYW : (Y : Set N) ⊆ W := hconnY.subset_connectedComponent hqY
  let Z : Opens W := ⟨Subtype.val ⁻¹' (Y : Set N), Y.isOpen.preimage continuous_subtype_val⟩
  let e : Y ≃ Z := {
    toFun := fun y => ⟨⟨y.val, hYW y.property⟩, y.property⟩
    invFun := fun z => ⟨z.val.val, z.property⟩
    left_inv := by intro y; rfl
    right_inv := by intro z; rfl }
  have he : ContMDiff J J ∞ e := by
    apply (ContMDiff.subtypeVal_comp_iff Z e).mp
    apply (ContMDiff.subtypeVal_comp_iff W _).mp
    exact contMDiff_subtype_val
  have hei : ContMDiff J J ∞ e.symm := by
    apply (ContMDiff.subtypeVal_comp_iff Y e.symm).mp
    change ContMDiff J J ∞ (fun z : Z => (z.val : N))
    exact (contMDiff_subtype_val (U := W)).comp (contMDiff_subtype_val (U := Z))
  let d : Diffeomorph I J S Z ∞ := d₀.trans ⟨e, he, hei⟩
  refine ⟨connectedComponentOpen_compactSpace q, connectedComponentOpen_connectedSpace q,
    S, hSU, hKS, Z, d, ?_⟩
  intro x
  exact hd₀ x

end RicciFlow.Topology.Manifold
