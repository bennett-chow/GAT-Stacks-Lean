/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SliceManifold
import RicciFlow.Bamler.MetricFlow.SliceBallDimension
import RicciFlow.Bamler.Spacetime.SliceTopology

/-!
# The slice manifold and the slice of the regular-part spacetime

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
journal Theorem 9.12(a). A prerequisite of lane FB-4 of the flow-box plan (scout S-FLOWBOX)
toward the named hypothesis `UnscathedChartRealizationK`: it links IC-50's slice manifold
`SliceManifold F t n` (the `n`-dimensional part of `R_t`, a smooth manifold) with IC-49's slice
`𝓢.slice t` of the regular-part spacetime `𝓢 = F.regularPartSpacetime hI hIn hcompat` (the
topological slice in which slice balls `B(x, A)` live).

## Main results

- `SliceManifold.exists_val_eq`: every regular point lies in the slice manifold of its time, for
  some dimension (coverage, R-FB3 advisory A1); `SliceManifold.exists_val_eq_of_toSpaceTime_eq`:
  in the dimension of any regular chart through it.
- `SliceManifold.toSpacetimeSlice`, `SliceManifold.isOpenEmbedding_toSpacetimeSlice`: the
  inclusion of the slice manifold into `𝓢.slice t` is an open embedding (R-FB3 advisory A2).
- `RegularChart.chartSliceMap_toRegularPartChart`: IC-49's chart slice map of the restricted chart
  of `φ` is the slice map `φ.toSliceManifold` followed by the inclusion, by `rfl` (R-FB3 A2).
- `SliceManifold.sliceBall_subset_range_val`, `SliceManifold.exists_sliceBall_subset_range_val`:
  a slice ball `B(x, A)` of `𝓢` lies in one slice manifold `SliceManifold F t n`, `t = t(x)`,
  `n` the dimension of any regular chart through `x` (IC-49's dimension constancy on slice balls).
- `SliceManifold.isOpen_preimage_sliceBall`: the slice ball is open in every slice manifold.

## Credits and encoding notes

The proofs of coverage, of the open embedding and of the agreement are those of R-FB3's
consumer (the project notes: `exists_sliceManifold`,
`isOpenEmbedding_toSlice`, `chartSliceMap_eq`). Compatibility of charts (`hcompat`) is only used
to name the spacetime `𝓢`; nothing here depends on it.
-/

open Set Filter Topology
open RicciFlow.Geometry

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

namespace SliceManifold

/-- **Coverage** (R-FB3 advisory A1; R-FB3's proof): every point of the regular part lies in the
slice manifold of its time, for some dimension. -/
theorem exists_val_eq (x : F.regularPart) :
    ∃ (m : ℕ) (z : SliceManifold F ((x : F.SpaceTime).time : ℝ) m), (z : F.regularPart) = x := by
  obtain ⟨φ, hφ, hx⟩ := x.2
  exact ⟨φ.dim, ⟨x, rfl, φ, rfl, φ.mem_range_toRegularPartChart hφ hx⟩, rfl⟩

/-- **Coverage in a given dimension**: a regular point lies in the slice manifold of its time in
the dimension of any regular chart through it (at any chart time, not only a relatively open
one). -/
theorem exists_val_eq_of_toSpaceTime_eq (x : F.regularPart) (φ : F.RegularChart)
    {a : φ.Carrier} {s : ℝ} (hs : s ∈ φ.times) (ha : φ.toSpaceTime (a, ⟨s, hs⟩) = x) :
    ∃ z : SliceManifold F ((x : F.SpaceTime).time : ℝ) φ.dim, (z : F.regularPart) = x := by
  obtain ⟨ψ, hψ, ⟨b, s'⟩, hb⟩ := x.2
  have hdim : ψ.dim = φ.dim :=
    RegularChart.dim_eq_of_toSpaceTime_eq_of_mem ψ φ s'.2 hs (hb.trans ha.symm)
  exact ⟨⟨x, rfl, ψ, hdim, ψ.mem_range_toRegularPartChart hψ ⟨_, hb⟩⟩, rfl⟩

/-- **The inclusion of the slice manifold into the slice of the regular-part spacetime**
`𝓢.slice t`, `𝓢 = F.regularPartSpacetime hI hIn hcompat`. -/
def toSpacetimeSlice (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (z : SliceManifold F t n) : (F.regularPartSpacetime hI hIn hcompat).slice t :=
  ⟨z, z.time_val⟩

/-- The point of the regular part underlying the image of the inclusion. -/
@[simp] theorem coe_toSpacetimeSlice (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (z : SliceManifold F t n) :
    (toSpacetimeSlice hI hIn hcompat z : F.regularPart) = z :=
  rfl

/-- The inclusion into `𝓢.slice t` is continuous. -/
theorem continuous_toSpacetimeSlice (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart) :
    Continuous (toSpacetimeSlice (F := F) (t := t) (n := n) hI hIn hcompat) :=
  continuous_val.subtype_mk _

/-- **The inclusion of the slice manifold into `𝓢.slice t` is an open embedding** (R-FB3
advisory A2; R-FB3's proof): both carry subspace topologies of the regular part, and the image is
the trace on the slice of an open set of `R`. -/
theorem isOpenEmbedding_toSpacetimeSlice (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart) :
    IsOpenEmbedding (toSpacetimeSlice (F := F) (t := t) (n := n) hI hIn hcompat) := by
  refine ⟨IsEmbedding.of_comp (continuous_toSpacetimeSlice hI hIn hcompat)
    continuous_subtype_val isEmbedding_val, ?_⟩
  obtain ⟨U, hU, hrange⟩ := exists_isOpen_range_val_eq (F := F) (t := t) (n := n)
  convert hU.preimage (continuous_subtype_val :
    Continuous ((↑) : (F.regularPartSpacetime hI hIn hcompat).slice t → F.regularPart)) using 1
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨z, hz⟩
    have h2 : x ∈ range (val : SliceManifold F t n → F.regularPart) :=
      ⟨z, congrArg Subtype.val hz⟩
    rw [hrange] at h2
    exact h2.1
  · intro hxU
    have h2 : x ∈ U ∩ {z : F.regularPart | ((z : F.SpaceTime).time : ℝ) = t} := ⟨hxU, hx⟩
    rw [← hrange] at h2
    obtain ⟨z, hz⟩ := h2
    exact ⟨z, Subtype.ext hz⟩

/-- **A slice ball lies in one slice manifold** (lane FB-4): if `φ` is a regular chart through `x`
(at any chart time), the slice ball `B(x, A)` of the regular-part spacetime lies in the image of
`SliceManifold F t(x) (dim φ)`. Every point of the ball is regular, and every regular chart
through it has the dimension of `φ` (IC-49's `RegularChart.dim_eq_of_mem_sliceBall`). -/
theorem sliceBall_subset_range_val (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {x : F.regularPart} (A : ℝ) (φ : F.RegularChart) {a : φ.Carrier} {s : ℝ} (hs : s ∈ φ.times)
    (ha : φ.toSpaceTime (a, ⟨s, hs⟩) = x) :
    (F.regularPartSpacetime hI hIn hcompat).sliceBall x A ⊆
      range (val : SliceManifold F ((x : F.SpaceTime).time : ℝ) φ.dim → F.regularPart) := by
  intro z hz
  obtain ⟨ψ, hψ, ⟨b, s'⟩, hb⟩ := z.2
  have hdim : φ.dim = ψ.dim :=
    RegularChart.dim_eq_of_mem_sliceBall hI hIn hcompat hz φ ψ hs s'.2 ha hb
  exact ⟨⟨z, hz.1, ψ, hdim.symm, ψ.mem_range_toRegularPartChart hψ ⟨_, hb⟩⟩, rfl⟩

/-- **A slice ball lies in one slice manifold** (lane FB-4), with the dimension chosen: for every
regular point `x` and every `A`, there is `n` with `B(x, A) ⊆ SliceManifold F t(x) n`. -/
theorem exists_sliceBall_subset_range_val (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.regularPart) (A : ℝ) :
    ∃ m : ℕ, (F.regularPartSpacetime hI hIn hcompat).sliceBall x A ⊆
      range (val : SliceManifold F ((x : F.SpaceTime).time : ℝ) m → F.regularPart) := by
  obtain ⟨φ, -, ⟨a, s⟩, ha⟩ := x.2
  exact ⟨φ.dim, sliceBall_subset_range_val hI hIn hcompat A φ s.2 ha⟩

/-- **The slice ball is open in the slice manifold**: the points of `SliceManifold F t(x) n` in the
slice ball `B(x, A)` of the regular-part spacetime form an open set (IC-49's `isOpen_sliceBall`
through the inclusion). -/
theorem isOpen_preimage_sliceBall (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.regularPart) (A : ℝ) :
    IsOpen ((val : SliceManifold F ((x : F.SpaceTime).time : ℝ) n → F.regularPart) ⁻¹'
      (F.regularPartSpacetime hI hIn hcompat).sliceBall x A) :=
  ((F.regularPartSpacetime hI hIn hcompat).isOpen_sliceBall x A).preimage
    (continuous_toSpacetimeSlice hI hIn hcompat)

end SliceManifold

namespace RegularChart

/-- **Agreement with IC-49's chart slice map** (R-FB3 advisory A2; R-FB3's `chartSliceMap_eq`):
the slice map at `t` of the restricted chart of `φ` in the regular-part spacetime is the slice map
`φ.toSliceManifold` into the slice manifold followed by the inclusion into `𝓢.slice t`. -/
theorem chartSliceMap_toRegularPartChart (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) :
    (F.regularPartSpacetime hI hIn hcompat).chartSliceMap (φ := φ.toRegularPartChart) ht =
      SliceManifold.toSpacetimeSlice hI hIn hcompat ∘ φ.toSliceManifold ht hn :=
  rfl

end RegularChart

end Bamler.MetricFlow

end
