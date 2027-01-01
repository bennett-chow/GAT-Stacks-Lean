/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceTubularNeighborhood
import RicciFlow.VolumeDichotomy.ClosedLineCompactHeatSeed

/-! # A single Euclidean retraction for compact smooth observables -/
noncomputable section
open Set Filter Function Manifold TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Near a compact set, the coordinates for a smooth retraction can all be chosen as
compactly supported smooth functions on the entire manifold. Consequently each coordinate
can be lifted through the original closed charts before testing any overlap. -/
theorem closedRegularSlice_compact_coordinate_observables
    {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (K : Set M) (compact : IsCompact K) (occupied : K.Nonempty) :
    ∃ (n : ℕ) (f : Fin n → M → ℝ) (W : Opens M) (T : Opens (EuclideanSpace ℝ (Fin n)))
      (q : EuclideanSpace ℝ (Fin n) → M), K ⊆ W ∧
      (∀ j, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (f j) ∧ HasCompactSupport (f j)) ∧
      ContMDiffOn (𝓡 n) (𝓡 d) ∞ q T ∧ ∀ x ∈ W,
        let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j => f j x)
        a ∈ T ∧ q a = x := by
  classical
  obtain ⟨U,n,e,r,L,T,inside,cL,hL,se,_,_,tube,sr,fix⟩ :=
    closedRegularSlice_exists_compact_smooth_retraction (d := d) K compact occupied
  let C := (Subtype.val : U → M) ⁻¹' K
  have cc : IsCompact C := _root_.Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    compact (fun x hx => ⟨⟨x,inside hx⟩,rfl⟩)
  let : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) U
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 d) U.isOpen)
  obtain ⟨χ,one,zero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡 d) (n := ⊤) (s := C) cc.isClosed hL
  obtain ⟨V,op,inc,ident⟩ := mem_nhdsSet_iff_exists.mp one
  let W : Opens M := ⟨Subtype.val '' (V ∩ interior L),
    U.isOpen.isOpenMap_subtype_val _ (op.inter isOpen_interior)⟩
  let b (j : Fin n) (x : U) := χ x * e x j
  let f (j : Fin n) := (Subtype.val : U → M).extend (b j) 0
  have sb j : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (b j) :=
    χ.contMDiff.mul (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff).comp se)
  have cb j : HasCompactSupport (b j) := HasCompactSupport.intro cL
    (fun x hx => by change χ x * e x j = 0; rw [zero x hx,zero_mul])
  let q := (Subtype.val : U → M) ∘ r
  refine ⟨n,f,W,T,q,?_,?_,contMDiff_subtype_val.comp_contMDiffOn sr,?_⟩
  · intro x hx
    let y : U := ⟨x, inside hx⟩
    exact ⟨y, ⟨inc (show y ∈ C from hx),hL hx⟩,rfl⟩
  · intro j
    refine ⟨closedLine_compact_chart_seed_smooth _ (isLocalDiffeomorph_subtype_val (I := 𝓡 d) U)
      Subtype.val_injective (sb j) (cb j),?_⟩
    change IsCompact (tsupport (f j))
    rw [show tsupport (f j) = Subtype.val '' tsupport (b j) from
      (cb j).tsupport_extend_zero continuous_subtype_val Subtype.val_injective]
    exact (cb j).image continuous_subtype_val
  · rintro _ ⟨y,⟨hy,hinter⟩,rfl⟩
    have coord : WithLp.toLp 2 (fun j => f j y.val) = e y := by
      ext j
      change (Subtype.val : U → M).extend (b j) 0 y.val = e y j
      rw [Subtype.val_injective.extend_apply]
      exact (congrArg (fun c : ℝ => c * e y j) (ident hy)).trans (one_mul _)
    dsimp only
    rw [coord]
    exact ⟨tube ⟨y,hinter,rfl⟩,congrArg Subtype.val (fix y (interior_subset hinter))⟩

end RicciFlow.VolumeDichotomy
