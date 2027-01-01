/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGaussianIntegral
import RicciFlow.Analysis.Integration.Measure.VolumeDensityFamily

/-!
# Smooth actual scalar amplitudes in output-centered normal coordinates

The actual Gram density and earlier/later volume ratio belong to the amplitude.
Joint smoothness includes equal and reversed times.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal BigOperators InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

set_option maxHeartbeats 600000 in
-- Elaborating the two dependent metric-section compositions exceeds the default budget.
/-- Joint smoothness of the actual output-centered scalar amplitude, including
both equal and reversed times. The normal atlas supplies the actual normal map
and Gram density; the volume ratio is derived from the metric coefficients. -/
theorem contMDiffOn_normalCoordinateScalarAmplitude
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (a : ℝ → ℝ × (M × M) → ℝ) (V : Set (ℝ × M))
    (ha : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) => a z.1 z.2) {z | (z.2.1, z.2.2.1) ∈ V})
    {U : Set (ℝ × M)} (hU : IsOpen U) (hUJ : U ⊆ J ×ˢ univ) (r : ℝ)
    (hY : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I ∞
      (fun q : (ℝ × M) × E => expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2))
      (U ×ˢ Metric.ball 0 r))
    (hDensity : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × E => normalCoordinateDensity b e g q.1 q.2)
      (U ×ˢ Metric.ball 0 r))
    (hbase : ∀ p ∈ U, ∀ v ∈ Metric.ball (0 : E) r,
      (p.1, expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) ∈ V) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × ((ℝ × M) × E) =>
        normalCoordinateScalarAmplitude b e g a z.1 z.2.1 z.2.2)
      (J ×ˢ (U ×ˢ Metric.ball 0 r)) := by
  let W := J ×ˢ (U ×ˢ Metric.ball (0 : E) r)
  let Y (z : ℝ × ((ℝ × M) × E)) :=
    expMap (g z.2.1.1) z.2.1.2 (orthonormalFrameVector b e z.2.1 z.2.2)
  have hW : IsOpen W := hJ.prod (hU.prod Metric.isOpen_ball)
  have hY' : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))) I ∞ Y W :=
    hY.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2)
  have hL : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)))
      (𝓘(ℝ, ℝ).prod I) ∞ (fun z => (z.2.1.1, Y z)) W :=
    contMDiff_snd.fst.fst.contMDiffOn.prodMk hY'
  have hE : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)))
      (𝓘(ℝ, ℝ).prod I) ∞ (fun z => (z.1, Y z)) W :=
    contMDiff_fst.contMDiffOn.prodMk hY'
  have hgL := hg.comp hL (fun z hz => ⟨(hUJ hz.2.1).1, mem_univ _⟩)
  have hgE := hg.comp hE (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hRatio : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)))
      𝓘(ℝ, ℝ) ∞ (fun z => riemannianVolumeDensity (g z.2.1.1) (g z.1) (Y z)) W := by
    intro z hz
    exact (contMDiffAt_riemannianVolumeDensity_family
      (fun z => g z.2.1.1) (fun z => g z.1) Y z
      (hgL.contMDiffAt (hW.mem_nhds hz))
      (hgE.contMDiffAt (hW.mem_nhds hz))).contMDiffWithinAt
  have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) ∞
      (fun z => (z.1, z.2.1.1, Y z, z.2.1.2)) W :=
    contMDiff_fst.contMDiffOn.prodMk (contMDiff_snd.fst.fst.contMDiffOn.prodMk
      (hY'.prodMk contMDiff_snd.fst.snd.contMDiffOn))
  exact ((hDensity.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2)).mul hRatio).mul
    (ha.comp hmap (fun z hz => hbase z.2.1 hz.2.1 z.2.2 hz.2.2))


/-- The actual geometric amplitude pulls back to a jointly smooth function in
both times, the preferred output coordinate and the normal vector. -/
theorem contDiffOn_normalCoordinateScalarAmplitude_chart
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (a : ℝ → ℝ × (M × M) → ℝ) (α : M)
    {J : Set ℝ} {U : Set E} {V : Set (ℝ × M)} (r : ℝ)
    (hU : U ⊆ (extChartAt I α).target)
    (hUV : ∀ t ∈ J, ∀ x ∈ U, (t, (extChartAt I α).symm x) ∈ V)
    (hAmp : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × ((ℝ × M) × E) =>
        normalCoordinateScalarAmplitude b e g a z.1 z.2.1 z.2.2)
      (J ×ˢ (V ×ˢ Metric.ball (0 : E) r))) :
    ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (E × E) =>
      normalCoordinateScalarAmplitude b e g a z.1.1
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
