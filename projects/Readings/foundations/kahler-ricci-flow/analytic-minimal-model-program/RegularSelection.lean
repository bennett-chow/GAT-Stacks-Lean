/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.AtlasSubsequence
import RicciFlow.Analysis.Elliptic.TwoPatchLimit

/-! # Selecting one regular limit in the elliptic construction

The countable cover is used only to extract indices. Bounds are
available on every regular chart. Once the indices are fixed we
can test every chart, including those omitted from the cover.
-/

open Real Set Filter
open scoped Topology ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y : Type*} [TopologicalSpace Y] {d : ℕ}
  {C : RegularMassChart X Y d} {V : ℕ → Y → ℝ}
  {K L : X → Set (Fin d → ℂ)}

/-- One choice of indices recovers the same pointwise limit on
all the regular charts. The values of the witness outside the regular
part are arbitrary. Every extension agreeing on the regular part
gives the required jet patches. -/
theorem select_regular_limit (count : IsLindelof (range C.inclusion))
    (est : ∀ x, C.HasInteriorEstimates x V (K x) (L x)) :
    ∃ (m : ℕ → ℕ) (u : Y → ℝ), StrictMono m ∧
      (∀ y ∈ range C.inclusion, Tendsto (fun j => V (m j) y) atTop (𝓝 (u y))) ∧
      ∀ v, EqOn v u (range C.inclusion) →
        ∀ x, C.IsJetPatch x (fun j => V (m j)) v (K x) := by
  let p := fun x => C.inclusion ∘ C.chart x
  have cover : range C.inclusion ⊆ ⋃ x, interior (p x '' K x) := by
    rintro _ ⟨x, rfl⟩
    exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (est x).covers⟩
  have first := fun x => ((est x).estimates 0).first.reindex
    ((est x).room.trans interior_subset) id
  obtain ⟨m, u, strict, lim⟩ := regular_subsequence (W := V) count cover
    (fun x => (est x).small) (fun x => (first x).equicontinuous (est x).convex)
    (fun x => (first x).values)
  refine ⟨m, u, strict, lim, fun v eq x => (est x).patch m ?_⟩
  intro y hy
  rw [eq hy]
  exact lim y hy

omit [TopologicalSpace Y] in
/-- Uniform upper and lower bounds on the approximating potentials
pass to the selected function everywhere on the regular region. -/
theorem regular_limit_bounds {m : ℕ → ℕ} {u : Y → ℝ} {R : Set Y} {a b : ℝ}
    (lim : ∀ y ∈ R, Tendsto (fun j => V (m j) y) atTop (𝓝 (u y)))
    (le : ∀ j, ∀ y ∈ R, V j y ∈ Icc a b) :
    ∀ y ∈ R, u y ∈ Icc a b :=
  fun y hy => isClosed_Icc.mem_of_tendsto (lim y hy)
    (Eventually.of_forall fun j => le (m j) y hy)

end MeasureTheory.RegularMassChart
