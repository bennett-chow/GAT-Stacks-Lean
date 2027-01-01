/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorJointContinuity

/-! # Actual Laplacian continuity without mixed time-space derivatives -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
namespace RicciFlow.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- Continuous actual spatial derivatives through order two suffice for
joint continuity of the canonical Laplacian. No time derivative of a spatial
derivative and no third spatial derivative is assumed. -/
theorem continuousOn_laplacian_of_spatial_observations
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (u : ℝ → M → ℝ) (hu : ∀ t ∈ J, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hc : ContinuousOn (finiteChartJetFamily K 2 J u hu) J) :
    ContinuousOn (fun p : ℝ × M => laplacian (LeviCivita (g p.1)) (g p.1) (u p.1) p.2)
      (J ×ˢ univ) := by
  intro p hp
  obtain ⟨c, d, hmem, hn, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hJ.mem_nhds hp.1)
  have hu' (t : ℝ) (ht : t ∈ Icc c d) : ContMDiff I 𝓘(ℝ, ℝ) 2 (u t) := hu t (hsub ht)
  have hc' : ContinuousOn (finiteChartJetFamily K 2 (Icc c d) u hu') (Icc c d) := by
    apply (hc.mono hsub).congr
    intro t ht
    rw [finiteChartJetFamily_eq K 2 (Icc c d) u hu' ht (hu' t ht),
      finiteChartJetFamily_eq K 2 J u hu (hsub ht) (hu' t ht)]
  have hl := continuousOn_scalarGenerator_of_chart_observations g (fun _ _ => 0)
    (hg.mono (Set.prod_mono hsub Subset.rfl)) contMDiffOn_const K hcover u hu' hc'
  have hl' : ContinuousOn
      (fun z : ℝ × M => laplacian (LeviCivita (g z.1)) (g z.1) (u z.1) z.2)
      (Icc c d ×ˢ univ) := by
    apply hl.congr
    intro z _
    simp only [laplacianSubPotential, zero_mul, sub_zero]
  exact ((hl' p ⟨hmem, mem_univ _⟩).continuousAt
    (prod_mem_nhds hn Filter.univ_mem)).continuousWithinAt

end RicciFlow.Geometry.Operator
