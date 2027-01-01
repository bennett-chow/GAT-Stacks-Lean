/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCoordinateAmplitudes
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The actual normal map and parametrix amplitude in a preferred output chart

Both times, the observation coordinate and the normal vector remain variables.
The original chart and normal domains are retained in the composition laws.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
/-- Joint chart regularity of the actual normal map with the earlier and later
times retained as independent parameters. -/
theorem contMDiffOn_normalMap_chart
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (α : M)
    {J : Set ℝ} {U : Set E} {V : Set (ℝ × M)} (r : ℝ)
    (hU : U ⊆ (extChartAt I α).target)
    (hUV : ∀ t ∈ J, ∀ x ∈ U, (t, (extChartAt I α).symm x) ∈ V)
    (hY : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I ∞
      (fun q : (ℝ × M) × E => expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2))
      (V ×ˢ Metric.ball (0 : E) r)) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (E × E)) I ∞
      (fun z => expMap (g z.1.2) ((extChartAt I α).symm z.2.1)
        (orthonormalFrameVector b e (z.1.2, (extChartAt I α).symm z.2.1) z.2.2))
      ((J ×ˢ J) ×ˢ (U ×ˢ Metric.ball (0 : E) r)) := by
  have hx : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (E × E)) I ∞
      (fun z : (ℝ × ℝ) × (E × E) => (extChartAt I α).symm z.2.1)
      ((J ×ˢ J) ×ˢ (U ×ˢ Metric.ball (0 : E) r)) :=
    (contMDiffOn_extChartAt_symm α).comp contDiff_snd.fst.contMDiff.contMDiffOn
      (fun _ hz => hU hz.2.1)
  have hm : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (E × E))
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) ∞
      (fun z => ((z.1.2, (extChartAt I α).symm z.2.1), z.2.2))
      ((J ×ˢ J) ×ˢ (U ×ˢ Metric.ball (0 : E) r)) :=
    (contDiff_fst.snd.contMDiff.contMDiffOn.prodMk hx).prodMk
      contDiff_snd.snd.contMDiff.contMDiffOn
  exact hY.comp hm (fun z hz => ⟨hUV z.1.2 hz.1.2 z.2.1 hz.2.1, hz.2.2⟩)

/-- The actual geometric amplitude pulls back to a jointly smooth function in
both times, the preferred output coordinate and the normal vector. -/
theorem contDiffOn_normalCoordinateParametrixAmplitude_chart
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (α : M)
    {J : Set ℝ} {U : Set E} {V : Set (ℝ × M)} (r : ℝ)
    (hU : U ⊆ (extChartAt I α).target)
    (hUV : ∀ t ∈ J, ∀ x ∈ U, (t, (extChartAt I α).symm x) ∈ V)
    (hAmp : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × ((ℝ × M) × E) =>
        normalCoordinateParametrixAmplitude b e g ψ D ρ N z.1 z.2.1 z.2.2)
      (J ×ˢ (V ×ˢ Metric.ball (0 : E) r))) :
    ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (E × E) =>
      normalCoordinateParametrixAmplitude b e g ψ D ρ N z.1.1
        (z.1.2, (extChartAt I α).symm z.2.1) z.2.2)
      ((J ×ˢ J) ×ˢ (U ×ˢ Metric.ball (0 : E) r)) := by
  have hx : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (E × E)) I ∞
      (fun z : (ℝ × ℝ) × (E × E) => (extChartAt I α).symm z.2.1)
      ((J ×ˢ J) ×ˢ (U ×ˢ Metric.ball (0 : E) r)) :=
    (contMDiffOn_extChartAt_symm α).comp contDiff_snd.fst.contMDiff.contMDiffOn
      (fun _ hz => hU hz.2.1)
  have hm : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (E × E))
      (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))) ∞
      (fun z => (z.1.1, (z.1.2, (extChartAt I α).symm z.2.1), z.2.2))
      ((J ×ˢ J) ×ˢ (U ×ˢ Metric.ball (0 : E) r)) :=
    contDiff_fst.fst.contMDiff.contMDiffOn.prodMk
      ((contDiff_fst.snd.contMDiff.contMDiffOn.prodMk hx).prodMk
        contDiff_snd.snd.contMDiff.contMDiffOn)
  exact (hAmp.comp hm
    (fun z hz => ⟨hz.1.1, hUV z.1.2 hz.1.2 z.2.1 hz.2.1, hz.2.2⟩)).contDiffOn

end HeatParametrix
