/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.OriginalNormalDensityBounds
import RicciFlow.Geometry.Manifold.CompactSubsetChartCores

/-! # A finite original normal-frame atlas with compact base cores -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry
open RicciFlow.Geometry.Exponential
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Actual local normal maps and densities, with one common radius and
finitely many compact base-coordinate cores covering the complete time slab. -/
structure FiniteOriginalNormalAtlas
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (a c : ℝ) where
  /-- The radius shared by all normal maps. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The finite chosen centers on the original closed slab. -/
  centers : Finset (Icc a c ×ˢ (univ : Set M))
  /-- An open base domain for each chosen local frame. -/
  domain : (Icc a c ×ˢ (univ : Set M)) → Set (ℝ × M)
  domain_open : ∀ p, IsOpen (domain p)
  center_mem : ∀ p, p.1 ∈ domain p
  /-- Genuine orthonormal frames in the original tangent model. -/
  frame : (Icc a c ×ˢ (univ : Set M)) → Fin (Module.finrank ℝ F) →
    ∀ p : ℝ × M, TangentSpace I p.2
  frame_spec : ∀ p, OriginalNormalDensityFrame b g (frame p) (domain p) radius
  /-- Compact preferred base-coordinate cores, fixed before any derivative order. -/
  core : (Icc a c ×ˢ (univ : Set M)) → Set (ℝ × E)
  core_compact : ∀ p, IsCompact (core p)
  core_target : ∀ p, core p ⊆ (extChartAt (𝓘(ℝ, ℝ).prod I) p.1).target
  core_domain : ∀ p, MapsTo (extChartAt (𝓘(ℝ, ℝ).prod I) p.1).symm (core p) (domain p)
  cover : ∀ q ∈ Icc a c ×ˢ (univ : Set M), ∃ p ∈ centers,
    q ∈ (extChartAt (𝓘(ℝ, ℝ).prod I) p.1).source ∧
      extChartAt (𝓘(ℝ, ℝ).prod I) p.1 q ∈ interior (core p)

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- Compactness chooses the actual normal frames and all compact base cores
once, retaining the metric's original normed manifold model. -/
theorem exists_finite_original_normal_atlas (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a c : ℝ} (hJac : Icc a c ⊆ J) : Nonempty (FiniteOriginalNormalAtlas b g a c) := by
  classical
  let C := Icc a c ×ˢ (univ : Set M)
  obtain ⟨V, _, hCV, _, r, hr, hlocal⟩ := exists_original_normal_density_atlas e b g hJ hg
    (isCompact_Icc.prod isCompact_univ) (fun _ h => ⟨hJac h.1, h.2⟩)
  have hl (p : C) : ∃ U : Set (ℝ × M), IsOpen U ∧ p.1 ∈ U ∧
      ∃ f : Fin (Module.finrank ℝ F) → ∀ q : ℝ × M, TangentSpace I q.2,
        OriginalNormalDensityFrame b g f U r := by
    obtain ⟨U, hU, hpU, _, f, hf⟩ := hlocal p.1 (hCV p.2)
    exact ⟨U, hU, hpU, f, hf⟩
  choose U hU hpU f hf using hl
  obtain ⟨t, K, hK, hcover⟩ := ChartedSpace.exists_subordinate_compact_chart_cores
    (I := 𝓘(ℝ, ℝ).prod I) (isCompact_Icc.prod isCompact_univ) U hU hpU
  exact ⟨⟨r, hr, t, U, hU, hpU, f, hf, K,
    fun p => (hK p).1, fun p => (hK p).2.1, fun p => (hK p).2.2, hcover⟩⟩

end RicciFlow.Geometry.Metric.Family
