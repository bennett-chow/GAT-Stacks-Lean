/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.C1FiniteSmoothing
import RicciFlow.Geometry.Manifold.DiffeomorphRegularity
import DifferentialGeometry.Topology.Manifold.CompactSectionExtension

/-! # Smooth approximation of a C1 diffeomorphism with compact source

The finite chart cover, compact pieces, common coordinate space, local
replacements and smooth inverse are all constructed. An arbitrary open
neighborhood of the original graph may be preserved. No prior smoothing,
finite cover data, equality of model dimensions or inverse regularity upgrade
is imposed as an input.
-/

noncomputable section
open Set Filter Function Manifold
open scoped Topology ContDiff Manifold
namespace Diffeomorph
variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

/-- Every C1 diffeomorphism with compact source can be replaced by a smooth
diffeomorphism whose graph lies in any prescribed open neighborhood of the
original graph. The target may have a different model vector space. -/
theorem exists_smooth_in_open_relation
    (f : M ≃ₘ^1⟮I, J⟯ N) {W : Set (M × N)} (hW : IsOpen W)
    (hgraph : ∀ x, (x, f x) ∈ W) :
    ∃ g : M ≃ₘ⟮I, J⟯ N, ∀ x, (x, g x) ∈ W := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · obtain ⟨g, hg⟩ := f.exists_smooth_of_contMDiff (fun x => isEmptyElim x)
    exact ⟨g, fun x => isEmptyElim x⟩
  · obtain ⟨p⟩ := hM
    obtain ⟨L, _⟩ :=
      (f.contMDiff.mdifferentiableAt (by simp) (x := p)).isInvertible_mfderiv_iff.mp
        (f.isInvertible_mfderiv (by simp) (x := p))
    let c (x : M) := DifferentialGeometry.PartialDiffeomorph.extChartAt I ∞ x
    let d (x : M) := (DifferentialGeometry.PartialDiffeomorph.extChartAt J ∞ (f x)).trans
      L.symm.toDiffeomorph.toPartialDiffeomorph
    let U (x : M) : Set M := (c x).source ∩ f ⁻¹' (d x).source
    have hU (x : M) : IsOpen (U x) :=
      (c x).open_source.inter ((d x).open_source.preimage f.continuous)
    have hxU (x : M) : x ∈ U x := by
      refine ⟨mem_extChartAt_source x, ?_⟩
      change f x ∈ (extChartAt J (f x)).source ∧
        extChartAt J (f x) (f x) ∈ (univ : Set F)
      exact ⟨mem_extChartAt_source (f x), mem_univ _⟩
    obtain ⟨t, b, hb⟩ :=
      DifferentialGeometry.Topology.exists_finite_smoothBumpCovering_of_isCompact
        (I := I) (isCompact_univ : IsCompact (univ : Set M)) U
        (fun x _ => (hU x).mem_nhds (hxU x))
    let K (i : t) := tsupport (b i)
    have hK (i : t) : IsCompact (K i) := (b i).hasCompactSupport
    have hKc (i : t) : K i ⊆ (c i.val.val).source :=
      fun x hx => ((hb i).2 hx).1
    have hKd (i : t) : MapsTo f (K i) (d i.val.val).source :=
      fun x hx => ((hb i).2 hx).2
    obtain ⟨g, hg, _, hgW⟩ := f.exists_C1_smoothing_on_finite_chart_pieces
      (fun i : t => c i.val.val) (fun i : t => d i.val.val) K hK hKc hKd hW hgraph
    have hgs : ContMDiff I J ∞ g := by
      intro x
      exact hg (b.ind x (mem_univ x)) x (subset_closure (b.mem_support_ind x (mem_univ x)))
    obtain ⟨g', hgg'⟩ := g.exists_smooth_of_contMDiff hgs
    exact ⟨g', fun x => by rw [hgg']; exact hgW x⟩

/-- Compact smooth boundaryless manifolds which are C1 diffeomorphic are
smoothly diffeomorphic. -/
theorem nonempty_smooth (f : M ≃ₘ^1⟮I, J⟯ N) : Nonempty (M ≃ₘ⟮I, J⟯ N) := by
  obtain ⟨g, _⟩ := f.exists_smooth_in_open_relation isOpen_univ (fun _ => mem_univ _)
  exact ⟨g⟩

end Diffeomorph
