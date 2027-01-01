/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Bamler.Transport.PointSelection

/-!
# Curvature-radius point picking

Bamler arXiv:2008.07093v3 Claim 10.5; EntropyRevision iteration136,
lem:point-picking. The blueprint strengthens the printed outer factor 10 to 2.
The two-sided curvature radius is always computed on the original flow domain.
Only the transport neighborhood uses the closed slab [0,1]. The same explicit
kernel is used throughout; existence and pseudolocality remain separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold
open scoped Topology ENNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.PDE.RicciFlow
namespace RicciFlow.Bamler.Regularity
open RicciFlow.Bamler.Transport
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M] [I.Boundaryless]

/-- Curvature-radius point selection on the original Ricci-flow domain. -/
theorem exists_curvature_radius_point_selection
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric 0 1 K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric 0 1)
    (hcarrier : Icc (0 : ℝ) 1 ⊆ D.carrier)
    (hregular : Ioo (0 : ℝ) 1 ⊆ D.regular)
    (x : M) {A : ℝ} (hA : 0 < A)
    (hf : curvatureRadius S x 1 ≠ ⊤)
    (hsmall : 2 * A * (curvatureRadius S x 1).toReal ≤ 1 / 2) :
    ∃ q ∈ transportBackwardBall S.family.metric K hK (x, ⟨1, by norm_num, le_rfl⟩)
        (2 * A * (curvatureRadius S x 1).toReal),
      0 < curvatureRadius S q.1 q.2.1 ∧ curvatureRadius S q.1 q.2.1 ≤ curvatureRadius S x 1 ∧
      ∀ z ∈ transportBackwardBall S.family.metric K hK q
          (A * (curvatureRadius S q.1 q.2.1).toReal),
        ENNReal.ofReal ((curvatureRadius S q.1 q.2.1).toReal / 10) ≤
          curvatureRadius S z.1 z.2.1 := by
  obtain ⟨δ, hδ, hbound⟩ := exists_uniform_curvatureRadius S hS isCompact_Icc hcarrier
  have hR (q : SlabPoint M 0 1) : ENNReal.ofReal δ ≤ curvatureRadius S q.1 q.2.1 :=
    (hbound q.2.1 q.2.2 q.1).le_radius
  have hSR (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric t) y v v ≤
        deriv (fun u => (S.family.metric u).inner y v v) t := by
    have h := metricDerivAt S hS ⟨t, hregular ht⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric t) y (vec2 v v)) t at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using h.deriv.ge
  have hsq := (sq_le_sq₀
    (by positivity : 0 ≤ 2 * A * (curvatureRadius S x 1).toReal)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hsmall
  exact exists_transport_scale_selection S.family.metric K hK hg hSR
    (fun q => curvatureRadius S q.1 q.2.1) hδ hR (x, ⟨1, by norm_num, le_rfl⟩)
    hA hf (by dsimp; nlinarith)

end RicciFlow.Bamler.Regularity
