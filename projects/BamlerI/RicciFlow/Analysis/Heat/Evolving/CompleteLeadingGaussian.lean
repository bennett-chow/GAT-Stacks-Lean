/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClosedCoreGaussian
import RicciFlow.Analysis.Heat.Evolving.ClosedKernelCore
import RicciFlow.Analysis.Heat.Evolving.KernelDiagonalPotential

/-! # Original complete leading Gaussian and both diagonal potential limits -/
noncomputable section
open Set Manifold DifferentialGeometry Filter MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NeZero (Module.finrank ℝ F)]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual retained closed cores and the constructed conservative kernel give
the unchanged uniform leading Gaussian in the original terminal exponential
coordinates, together with both original diagonal potential limits. -/
theorem complete_leading_gaussian_of_closed_cores
    {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    {K : KernelFunction M} (hK : KernelSmoothOn (I := I) K a b)
    (hadjoint : ∀ q ∈ kernelDomain M a b,
      HasDerivWithinAt (fun r => K q.1.2 q.1.1 q.2.2 r)
        (-sliceLaplacian g q.2.1 (fun z => K q.1.2 q.1.1 z q.2.1) q.2.2 -
          volumeRateWithin g a b q.2.1 q.2.2 * kernelUncurry K q) (Icc a q.1.1) q.2.1)
    (hmass : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      Integrable (fun z => K x t z s) (riemannianVolumeMeasure I M (g s)) ∧
      (∀ z, 0 ≤ K x t z s) ∧ (∫ z, K x t z s ∂riemannianVolumeMeasure I M (g s)) = 1)
    (hweakK : ∀ t, a < t → t ≤ b → ∀ x, ∀ f : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      Tendsto (fun r => ∫ z, K x t z r * f z ∂riemannianVolumeMeasure I M (g r))
        (𝓝[Ico a t] t) (𝓝 (f x))) :
    (∀ T ∈ Ioc a b, ∀ p : M, ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn
        (fun τ (v : TangentSpace I p) => normalizedTerminalDensity (Module.finrank ℝ E)
          K p T τ (expMap (g T) p (Real.sqrt τ • v)))
        (fun v => Real.exp (-(g T).inner p v v / 4))
        (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | (g T).inner p v v ≤ R ^ 2}) ∧
      DiagonalBoundaryLaw (E := E) K a b := by
  have hgauss : ∀ T ∈ Ioc a b, ∀ p : M, ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn
        (fun τ (v : TangentSpace I p) => normalizedTerminalDensity (Module.finrank ℝ E)
          K p T τ (expMap (g T) p (Real.sqrt τ • v)))
        (fun v => Real.exp (-(g T).inner p v v / 4))
        (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | (g T).inner p v v ≤ R ^ 2} := by
    intro T hT p R hR
    obtain ⟨i, hi⟩ := hcover {p} isCompact_singleton
    have hp : p ∈ (A i).source := (A i).contains (interior_subset (hi i le_rfl rfl))
    have hmetric : ∀ r ∈ Icc a b,
        Diffeomorph.pullbackMetricCross ((g r).restrictOpen (A i).source) (A i).core.symm =
          ((A i).metric r).restrictOpen (A i).target := by
      intro r _
      exact Diffeomorph.pullbackMetricCross_symm_eq_iff.mpr ((A i).pullback r)
    have h := normalized_density_limit_of_closed_core (A i).metric g hab
      (A i).locallySmooth hg hcomplete (A i).target (A i).source (A i).core.symm
      hmetric hK hadjoint hmass hweakK hT ((A i).core ⟨p, hp⟩) hR
    let property (q : (A i).source) : Prop := TendstoUniformlyOn
      (fun τ (v : TangentSpace I q.val) => normalizedTerminalDensity (Module.finrank ℝ E)
        K q.val T τ (expMap (g T) q.val (Real.sqrt τ • v)))
      (fun v => Real.exp (-(g T).inner q.val v v / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | (g T).inner q.val v v ≤ R ^ 2}
    change property ((A i).core.symm ((A i).core ⟨p, hp⟩)) at h
    rw [(A i).core.symm_apply_apply] at h
    exact h
  refine ⟨hgauss, diagonalBoundaryLaw_of_normalized K a b ?_⟩
  intro T hT p
  have h := (hgauss T hT p 1 zero_lt_one).tendsto_at
    (show (0 : TangentSpace I p) ∈ {v | (g T).inner p v v ≤ (1 : ℝ) ^ 2} from by simp)
  simpa only [smul_zero, expMap_zero (I := I) (g T) p, map_zero,
    zero_apply, neg_zero, zero_div, Real.exp_zero] using h

end RicciFlow.Analysis.Heat.Evolving
