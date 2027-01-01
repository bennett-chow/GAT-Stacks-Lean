/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Finite smooth partitions with compact chart supports

A compact subset of an open set has a finite nonnegative smooth partition whose
individual supports are compact and lie in that open set and a single chart.
The ambient manifold need not be compact or complete.
-/

set_option autoImplicit false
noncomputable section
open Manifold Set
open scoped Manifold ContDiff Topology

namespace SmoothPartitionOfUnity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A finite smooth partition on a compact set, with compact supports inside a
prescribed open neighborhood and their respective chart sources. Empty compact
sets are allowed, and no global compactness assumption is used. -/
theorem exists_finite_compactSupport_subordinate_chartAt
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ S : Finset K, ∃ χ : SmoothPartitionOfUnity S I M K,
      ∀ i : S, HasCompactSupport (χ i) ∧
        tsupport (χ i) ⊆ U ∩ (chartAt H (i.val.val : M)).source := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hneigh (p : K) : ∃ L : Set M, IsCompact L ∧ (p : M) ∈ interior L ∧
      L ⊆ U ∩ (chartAt H (p : M)).source :=
    exists_compact_subset (hU.inter (chartAt H (p : M)).open_source)
      ⟨hKU p.property, mem_chart_source H (p : M)⟩
  choose L hL hpL hLU using hneigh
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun p : K => interior (L p))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hpL ⟨x, hx⟩⟩)
  have hcover : K ⊆ ⋃ i : S, interior (L i.val) := by
    intro x hx
    obtain ⟨p, hp, hxL⟩ := mem_iUnion₂.mp (hS hx)
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxL⟩
  obtain ⟨χ, hχ⟩ := exists_isSubordinate I hK.isClosed
    (fun i : S => interior (L i.val)) (fun _ => isOpen_interior) hcover
  refine ⟨S, χ, fun i => ?_⟩
  have hs : tsupport (χ i) ⊆ L i.val := (hχ i).trans interior_subset
  exact ⟨(hL i.val).of_isClosed_subset (isClosed_tsupport _) hs, hs.trans (hLU i.val)⟩

end SmoothPartitionOfUnity
