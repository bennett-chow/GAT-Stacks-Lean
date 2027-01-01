/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LocalizedPrototypeAtlas
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-! # A coherent compact prototype from actual closed-slab metric geometry -/
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]

/-- Actual local endpoint extensions on a closed manifold produce one collar
atlas whose every finite truncation is supported in the same compact subset of
a prescribed open core. The collar asserts no off-slab evolution equation. -/
theorem exists_compact_prototype_atlas
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b))
    {U : Set M} (hU : IsOpen U) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℝ → SmoothRiemannianMetric I M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p : ℝ × M => (⟨p.2, (G p.1).inner p.2⟩ : TotalSpace
          (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
        (Ioo (a - ε) (b + ε) ×ˢ univ) ∧
      (∀ t ∈ Icc a b, G t = g t) ∧
      ∃ Q : Set M, IsCompact Q ∧ K ⊆ interior Q ∧ Q ⊆ U ∧
        ∃ d : NormalParametrixAtlas basis G (fun _ _ => 0)
          (Ioo (a - ε) (b + ε)) (Ioo (a - ε / 2) (b + ε / 2)),
          ∀ y ∈ K, ∀ N : ℕ, ∀ s : ℝ, ∀ t ∈ Icc a b, ∀ x ∉ Q,
            normalParametrix G d.coefficients d.domain d.radius N s (t, y, x) = 0 := by
  obtain ⟨ε, hε, G, hG, heq⟩ :=
    exists_contMDiffOn_metric_family_extension a b hab g hg
  obtain ⟨Q, hQ, hKQ, hQU⟩ := exists_compact_between hK hU hKU
  have hcollar : Icc (a - ε / 2) (b + ε / 2) ⊆ Ioo (a - ε) (b + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨d⟩ := exists_normalParametrixAtlas basis G isOpen_Ioo hG
    (fun _ _ => 0) contMDiffOn_const hcollar
  have hC : IsCompact (Icc a b ×ˢ K) :=
    isCompact_Icc.prod hK
  have hCJ : Icc a b ×ˢ K ⊆ Ioo (a - ε) (b + ε) ×ˢ univ := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  obtain ⟨d', _, _, _, _, hz⟩ := d.exists_supported_in_open_core isOpen_Ioo hG hC hCJ
    isOpen_interior (fun p hp => hKQ hp.2)
  refine ⟨ε, hε, G, hG, heq, Q, hQ, hKQ, hQU, d', ?_⟩
  intro y hy N s t ht x hx
  exact hz (t, y) ⟨ht, hy⟩ N s x (fun h => hx (interior_subset h))

end HeatParametrix
