/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixIntegral
import RicciFlow.Analysis.Integration.Measure.VolumeDensityFamily

/-!
# Smooth actual amplitudes in output-centered normal coordinates

The actual Gram density and earlier/later volume ratio belong to the amplitude.
Joint smoothness includes equal times, and the diagonal value is one.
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
/-- Joint smoothness of the actual output-centered finite amplitude, including
both equal and reversed times. The normal atlas supplies the actual normal map
and Gram density; the volume ratio is derived from the metric coefficients. -/
theorem contMDiffOn_normalCoordinateParametrixAmplitude
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (ψ : ℕ → ℝ × (M × M) → ℝ) {D : Set (ℝ × (M × M))} (hD : IsOpen D)
    (V : Set (ℝ × M)) (ρ : ℝ) (N : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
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
        normalCoordinateParametrixAmplitude b e g ψ D ρ N z.1 z.2.1 z.2.2)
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
  have hA := contMDiffOn_normalParametrixAmplitude g ψ hD V ρ N hS hψ hzero
  have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) ∞
      (fun z => (z.1, z.2.1.1, Y z, z.2.1.2)) W :=
    contMDiff_fst.contMDiffOn.prodMk (contMDiff_snd.fst.fst.contMDiffOn.prodMk
      (hY'.prodMk contMDiff_snd.fst.snd.contMDiffOn))
  exact ((hDensity.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2)).mul hRatio).mul
    (hA.comp hmap (fun z hz => hbase z.2.1 hz.2.1 z.2.2 hz.2.2))

variable [I.Boundaryless] [T2Space (TangentBundle I M)]

/-- The actual density, volume ratio and cutoff polynomial all have the correct
normalization at the space-time diagonal. -/
theorem normalCoordinateParametrixAmplitude_diagonal
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))} {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (p : ℝ × M)
    (hDensity : normalCoordinateDensity b e g p 0 = 1)
    (hp : (p.1, p.2, p.2) ∈ D) (hψ : ψ 0 (p.1, p.2, p.2) = 1) :
    normalCoordinateParametrixAmplitude b e g ψ D ρ N p.1 p 0 = 1 := by
  have hY : expMap (g p.1) p.2 (orthonormalFrameVector b e p 0) = p.2 := by
    simp only [orthonormalFrameVector, inner_zero_right, zero_smul, Finset.sum_const_zero]
    exact expMap_zero (g p.1) p.2
  rw [normalCoordinateParametrixAmplitude, hY, hDensity, riemannianVolumeDensity_self,
    one_mul, one_mul]
  exact normalParametrixAmplitude_diagonal g ψ hρ N p.1 p.2 hp hψ

end HeatParametrix
