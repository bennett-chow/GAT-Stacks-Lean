/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalLaterGaussian
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectedUniformBlowup
import RicciFlow.Analysis.Heat.Evolving.NormalClassicalKernelCore
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion

/-! # Gaussian bounds for every full kernel with the retained normal parametrix -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open HeatKernel
open HeatParametrix DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
variable [PreconnectedSpace M] [NeZero (Module.finrank ℝ E)]

/-- Every full kernel has the later-time Gaussian bound and the exact
Gaussian remainder for each retained sufficiently high-order normal parametrix.
Classical-core uniqueness identifies the same density on its genuine domain. -/
theorem IsEvolvingHeatKernel.normalParametrix_gaussian_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {a z : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a z K)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) (haz : a < z) :
    ∃ C > 0, ∃ D > 0, ∃ c > 0, ∀ s t : ℝ,
      a ≤ s → s < t → t ≤ z → ∀ x y : M,
      0 < K x t y s ∧ K x t y s ≤ C * riemannianGaussian (g t) c (t - s) x y ∧
      |K x t y s - normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)| ≤
        D * (t - s) ^ ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(riemannianEDistOf (g t) x y).toReal ^ 2 / (c * (t - s))) := by
  have hc := d.kernelFunction_classical_core b (g a) g hJ₀ hJ hg hN hKJ hJJ₀
  have he := hK.classicalCore.unique hc
  obtain ⟨C, hC, D, hD, c, hc, hb⟩ :=
    d.correctedKernel_later_gaussian_bounds b (g a) g hJ₀ hJ hg
      (by linarith : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) hKJ hJJ₀ haz
  refine ⟨C, hC, D, hD, c, hc, fun s t has hst htz x y => ?_⟩
  have he' := he (show ((t, x), (s, y)) ∈ kernelDomain M a z from ⟨has, hst, htz⟩)
  change d.correctedKernel b (g a) g (fun _ _ => 0) N a z s (t, y, x) = K x t y s at he'
  have hb' := hb s t has hst htz x y
  rw [he'] at hb'
  exact ⟨hK.positive s t has hst htz x y, (le_abs_self _).trans hb'.1, hb'.2⟩

/-- The retained normal construction gives the leading Gaussian for every
full kernel uniformly over all admissible closed-slab times and tangent balls. -/
theorem IsEvolvingHeatKernel.normalized_gaussian_uniform_of_normalAtlas
    {g : ℝ → SmoothRiemannianMetric I M} {a z : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a z K)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) (haz : a < z) {R : ℝ} (hR : 0 < R) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ Icc a z, a ≤ T - τ →
      ∀ p : M, ∀ v : TangentSpace I p, (g T).inner p v v ≤ R ^ 2 →
      |Real.exp (-(g T).inner p v v / 4) -
        (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          K p T (expMap (g T) p (Real.sqrt τ • v)) (T - τ)| < ε := by
  have hc := d.kernelFunction_classical_core b (g a) g hJ₀ hJ hg hN hKJ hJJ₀
  have he := hK.classicalCore.unique hc
  intro ε hε
  filter_upwards [d.correctedKernel_normalized_gaussian_uniform b (g a) g hJ₀ hJ hg
    (by linarith : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) hKJ hJJ₀ haz hR ε hε,
    self_mem_nhdsWithin] with τ hτ hτ0 T hT ha p v hv
  have he' := he (show ((T, p), (T - τ, expMap (g T) p (Real.sqrt τ • v))) ∈
      kernelDomain M a z from ⟨ha, by linarith [show 0 < τ from hτ0], hT.2⟩)
  change d.correctedKernel b (g a) g (fun _ _ => 0) N a z (T - τ)
    (T, expMap (g T) p (Real.sqrt τ • v), p) = _ at he'
  simpa only [he', kernelUncurry] using hτ T hT ha p v hv

end RicciFlow.Analysis.Heat.Evolving
