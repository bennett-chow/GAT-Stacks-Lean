/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Filter.Finite

/-! # Compact pieces subordinate to an open cover

Topological helpers for the globalization step of `LimitRowGlueAssemblyStatement`
(`RicciFlow.Bamler.Structure.LimitRowGlueAssembly`).

* `exists_compact_nhds_pieces`: a compact set `K` that is Hausdorff in its subspace topology and
  is covered by sets `W i`, each relatively open in `K`, is a finite union of compact pieces
  `N x ⊆ W (α x) ∩ K`, and every point `y ∈ K` has an ambient neighbourhood `u` with
  `K ∩ u ⊆ N x` for one of the pieces. (`K` is compact Hausdorff, hence regular: closed
  neighbourhoods inside the cover, then a finite subcover by their interiors.)
* `eventually_forall_of_compact_pieces`: a property holding eventually on every compact piece of
  `K` inside a member of the cover holds eventually on `K`.
* `t2Space_of_subset`, `t2Space_of_subset_prod`: subsets of a Hausdorff subspace are
  Hausdorff, also for products.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace RicciFlow.Bamler.Structure

/-- **Compact pieces with neighbourhoods.** A compact set `K`, Hausdorff in its subspace
topology and covered by sets `W i` relatively open in `K`, is covered by finitely many compact
pieces `N x ⊆ W (α x) ∩ K`; each `y ∈ K` has an ambient neighbourhood `u` with `K ∩ u ⊆ N x`
for a piece of the finite family. -/
theorem exists_compact_nhds_pieces {X ι : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) [T2Space K] (W : ι → Set X)
    (hW : ∀ i, IsOpen ((↑) ⁻¹' W i : Set K)) (hKW : K ⊆ ⋃ i, W i) :
    ∃ (t : Finset K) (α : K → ι) (N : K → Set X), (∀ x, IsCompact (N x)) ∧
      (∀ x, N x ⊆ W (α x)) ∧ (∀ x, N x ⊆ K) ∧
      ∀ y ∈ K, ∃ x ∈ t, ∃ u ∈ 𝓝 y, K ∩ u ⊆ N x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  choose α hα using fun x : K => mem_iUnion.1 (hKW x.2)
  have hnhds : ∀ x : K, ((↑) ⁻¹' W (α x) : Set K) ∈ 𝓝 x := fun x => (hW _).mem_nhds (hα x)
  choose C hCn hCc hCW using fun x : K => exists_mem_nhds_isClosed_subset (hnhds x)
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := K)).elim_nhds_subcover (fun x => interior (C x))
    (fun x _ => interior_mem_nhds.2 (hCn x))
  refine ⟨t, α, fun x => (↑) '' C x, fun x => (hCc x).isCompact.image continuous_subtype_val,
    ?_, ?_, ?_⟩
  · rintro x _ ⟨y, hy, rfl⟩
    exact hCW x hy
  · rintro x _ ⟨y, -, rfl⟩
    exact y.2
  · intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht (mem_univ (⟨y, hy⟩ : K)))
    have hC : C x ∈ 𝓝 (⟨y, hy⟩ : K) := mem_interior_iff_mem_nhds.1 hyx
    obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype K _ _).1 hC
    refine ⟨x, hxt, u, hu, ?_⟩
    rintro z ⟨hzK, hzu⟩
    exact ⟨⟨z, hzK⟩, hus hzu, rfl⟩

/-- **Eventually on a compact set from its pieces.** If a property holds eventually on every
compact piece `L ⊆ W i ∩ K`, it holds eventually on `K`. -/
theorem eventually_forall_of_compact_pieces {X ι γ : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) [T2Space K] (W : ι → Set X)
    (hW : ∀ i, IsOpen ((↑) ⁻¹' W i : Set K)) (hKW : K ⊆ ⋃ i, W i) {l : Filter γ}
    {P : γ → X → Prop}
    (h : ∀ i (L : Set X), IsCompact L → L ⊆ W i → L ⊆ K → ∀ᶠ k in l, ∀ x ∈ L, P k x) :
    ∀ᶠ k in l, ∀ x ∈ K, P k x := by
  obtain ⟨t, α, N, hNc, hNW, hNK, hcov⟩ := exists_compact_nhds_pieces hK W hW hKW
  have hall : ∀ᶠ k in l, ∀ x ∈ t, ∀ y ∈ N x, P k y :=
    (eventually_all_finset t).2 fun x _ => h (α x) (N x) (hNc x) (hNW x) (hNK x)
  filter_upwards [hall] with k hk y hy
  obtain ⟨x, hxt, u, hu, hsub⟩ := hcov y hy
  exact hk x hxt y (hsub ⟨hy, mem_of_mem_nhds hu⟩)

/-- A subset of a Hausdorff subspace is Hausdorff. -/
theorem t2Space_of_subset {X : Type*} [TopologicalSpace X] {R K : Set X} [T2Space R]
    (h : K ⊆ R) : T2Space K :=
  T2Space.of_injective_continuous (inclusion_injective h) (continuous_inclusion h)

/-- A subset of the square of a Hausdorff subspace is Hausdorff. -/
theorem t2Space_of_subset_prod {X : Type*} [TopologicalSpace X] {R : Set X} [T2Space R]
    {K : Set (X × X)} (h : K ⊆ R ×ˢ R) : T2Space K := by
  refine T2Space.of_injective_continuous
    (f := fun z : K => ((⟨z.1.1, (h z.2).1⟩ : R), (⟨z.1.2, (h z.2).2⟩ : R))) ?_ ?_
  · intro a b hab
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hab
    exact Subtype.ext (Prod.ext hab.1 hab.2)
  · fun_prop

end RicciFlow.Bamler.Structure
