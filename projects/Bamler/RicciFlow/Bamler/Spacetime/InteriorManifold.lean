/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.Basic
import Mathlib.Geometry.Manifold.HasGroupoid

/-! # Fixed-dimensional interior spacetime charts

The original product atlas gives a charted space on each fixed-dimensional
part over interior times. Smooth compatibility and the spacetime metric
are separate constructions; no boundary point is included by this subtype.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Manifold TopologicalSpace
open scoped ContDiff
namespace RicciFlow.Geometry
universe u
variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]

namespace SpacetimeChart
variable {time : 𝓜 → ℝ}

def interiorTimes (φ : SpacetimeChart I 𝓜 time) : Opens ℝ :=
  ⟨interior φ.times, isOpen_interior⟩

def interiorMap (φ : SpacetimeChart I 𝓜 time)
    (p : φ.Carrier × φ.interiorTimes) : 𝓜 :=
  φ (p.1, ⟨p.2, interior_subset p.2.2⟩)

theorem time_interiorMap (φ : SpacetimeChart I 𝓜 time)
    (p : φ.Carrier × φ.interiorTimes) : time (φ.interiorMap p) = p.2 :=
  by
  exact φ.time_apply _

theorem isOpenEmbedding_interiorMap (φ : SpacetimeChart I 𝓜 time) :
    IsOpenEmbedding φ.interiorMap :=
  by
  have ht : IsOpenEmbedding (Set.inclusion (s := interior φ.times)
      (t := φ.times) interior_subset) :=
    .inclusion _ (isOpen_interior.preimage continuous_subtype_val)
  exact φ.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap ht)

end SpacetimeChart
namespace RicciFlowSpacetime

def InteriorManifold (S : RicciFlowSpacetime I 𝓜) (n : ℕ) : Type u :=
  {x : 𝓜 // S.time x ∈ interior I ∧
    ∃ φ ∈ S.atlas, φ.dim = n ∧ x ∈ range φ}

namespace InteriorManifold
variable (S : RicciFlowSpacetime I 𝓜) {n : ℕ}

instance instTopologicalSpace : TopologicalSpace (S.InteriorManifold n) :=
  instTopologicalSpaceSubtype

instance instT2Space : T2Space (S.InteriorManifold n) :=
  by
  have := S.t2Space
  exact inferInstanceAs (T2Space {x : 𝓜 // S.time x ∈ interior I ∧
    ∃ φ ∈ S.atlas, φ.dim = n ∧ x ∈ range φ})

def ofChart (φ : SpacetimeChart I 𝓜 S.time) (hφ : φ ∈ S.atlas) (hn : φ.dim = n)
    (p : φ.Carrier × φ.interiorTimes) : S.InteriorManifold n :=
  ⟨φ.interiorMap p, by
    rw [φ.time_interiorMap]
    exact interior_mono φ.times_subset p.2.2,
  φ, hφ, hn, (p.1, ⟨p.2, interior_subset p.2.2⟩), rfl⟩

theorem isOpenEmbedding_ofChart (φ : SpacetimeChart I 𝓜 S.time)
    (hφ : φ ∈ S.atlas) (hn : φ.dim = n) : IsOpenEmbedding (ofChart S φ hφ hn) :=
  by
  have hc : Continuous (ofChart S φ hφ hn) :=
    φ.isOpenEmbedding_interiorMap.continuous.subtype_mk _
  have he : IsEmbedding (Subtype.val ∘ ofChart S φ hφ hn) :=
    φ.isOpenEmbedding_interiorMap.isEmbedding
  have hr : range (ofChart S φ hφ hn) =
      Subtype.val ⁻¹' range φ.interiorMap := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, Subtype.ext hp⟩
  refine ⟨he.of_comp hc continuous_subtype_val, ?_⟩
  rw [hr]
  exact φ.isOpenEmbedding_interiorMap.isOpen_range.preimage continuous_subtype_val

theorem exists_eq_ofChart (x : S.InteriorManifold n) :
    ∃ (φ : SpacetimeChart I 𝓜 S.time) (hφ : φ ∈ S.atlas) (hn : φ.dim = n)
      (p : φ.Carrier × φ.interiorTimes), ofChart S φ hφ hn p = x :=
  by
  obtain ⟨φ, hφ, hn, p, hp⟩ := x.2.2
  have htI : (p.2 : ℝ) ∈ interior I := by
    rw [← φ.time_apply p, hp]
    exact x.2.1
  have ht := φ.times_mem_nhdsWithin (p.2 : ℝ) p.2.2
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp htI)] at ht
  refine ⟨φ, hφ, hn, (p.1, ⟨p.2, mem_interior_iff_mem_nhds.mpr ht⟩), ?_⟩
  exact Subtype.ext hp

theorem isOpenEmbedding_val :
    IsOpenEmbedding (Subtype.val : S.InteriorManifold n → 𝓜) :=
  by
  have hr : range (Subtype.val : S.InteriorManifold n → 𝓜) =
      ⋃ (φ : SpacetimeChart I 𝓜 S.time) (_ : φ ∈ S.atlas) (_ : φ.dim = n),
        range φ.interiorMap := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨φ, hφ, hn, p, rfl⟩ := exists_eq_ofChart S x
      exact mem_iUnion.mpr ⟨φ, mem_iUnion.mpr ⟨hφ, mem_iUnion.mpr ⟨hn, p, rfl⟩⟩⟩
    · intro hy
      obtain ⟨φ, hy⟩ := mem_iUnion.mp hy
      obtain ⟨hφ, hy⟩ := mem_iUnion.mp hy
      obtain ⟨hn, p, hp⟩ := mem_iUnion.mp hy
      exact ⟨ofChart S φ hφ hn p, hp⟩
  refine ⟨IsEmbedding.subtypeVal, ?_⟩
  rw [hr]
  exact isOpen_iUnion fun φ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => φ.isOpenEmbedding_interiorMap.isOpen_range

def chart (φ : SpacetimeChart I 𝓜 S.time) (hφ : φ ∈ S.atlas) (hn : φ.dim = n)
    (p : φ.Carrier × φ.interiorTimes) :
    OpenPartialHomeomorph (S.InteriorManifold n) (EuclideanSpace ℝ (Fin n) × ℝ) :=
  by
  letI : Nonempty (φ.Carrier × φ.interiorTimes) := ⟨p⟩
  let e := (isOpenEmbedding_ofChart S φ hφ hn).toOpenPartialHomeomorph _
  let c : EuclideanSpace ℝ (Fin φ.dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hn)
  exact e.symm ≫ₕ (_root_.chartAt (ModelProd (EuclideanSpace ℝ (Fin φ.dim)) ℝ) p ≫ₕ
    (c.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).toOpenPartialHomeomorph)

theorem mem_chart_source (φ : SpacetimeChart I 𝓜 S.time)
    (hφ : φ ∈ S.atlas) (hn : φ.dim = n) (p : φ.Carrier × φ.interiorTimes) :
    ofChart S φ hφ hn p ∈ (chart S φ hφ hn p).source :=
  by
  let : Nonempty (φ.Carrier × φ.interiorTimes) := ⟨p⟩
  have hi := (isOpenEmbedding_ofChart S φ hφ hn).toOpenPartialHomeomorph_left_inv _ (x := p)
  change ofChart S φ hφ hn p ∈
    ((isOpenEmbedding_ofChart S φ hφ hn).toOpenPartialHomeomorph _).symm.source ∧ _
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self p
  · change _ ∈ (_root_.chartAt (ModelProd (EuclideanSpace ℝ (Fin φ.dim)) ℝ) p).source ∧ _
    simp only [OpenPartialHomeomorph.symm_symm, hi]
    exact ⟨_root_.mem_chart_source _ p, mem_univ _⟩

private theorem cover_by_chart (x : S.InteriorManifold n) :
    ∃ e : OpenPartialHomeomorph (S.InteriorManifold n) (EuclideanSpace ℝ (Fin n) × ℝ),
      x ∈ e.source ∧ ∃ (φ : SpacetimeChart I 𝓜 S.time) (hφ : φ ∈ S.atlas)
        (hn : φ.dim = n) (p : φ.Carrier × φ.interiorTimes), e = chart S φ hφ hn p :=
  by
  obtain ⟨φ, hφ, hn, p, rfl⟩ := exists_eq_ofChart S x
  exact ⟨chart S φ hφ hn p, mem_chart_source S φ hφ hn p, φ, hφ, hn, p, rfl⟩

instance instChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin n) × ℝ) (S.InteriorManifold n) where
  atlas := {e | ∃ (φ : SpacetimeChart I 𝓜 S.time) (hφ : φ ∈ S.atlas)
    (hn : φ.dim = n) (p : φ.Carrier × φ.interiorTimes), e = chart S φ hφ hn p}
  chartAt x := (cover_by_chart S x).choose
  mem_chart_source x := (cover_by_chart S x).choose_spec.1
  chart_mem_atlas x := (cover_by_chart S x).choose_spec.2

end InteriorManifold
end RicciFlowSpacetime
end RicciFlow.Geometry
