/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Kernel
import RicciFlow.Analysis.Heat.Evolving.KernelGaussianInnerProduct
import RicciFlow.Geometry.Metric.ExponentialNaturality

/-! # The original Gaussian upper bound and uniform leading Gaussian -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Metric.Family
open RicciFlow.Geometry.Metric
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- Every full kernel on a connected compact smooth metric slab has the
later-time Gaussian upper bound and the uniform normal-coordinate leading
Gaussian in the original normed model, under the original metric hypothesis. -/
theorem IsEvolvingHeatKernel.gaussian_bound_and_uniform_limit
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) :
    (∃ C > 0, ∃ c > 0, ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → ∀ x y : M,
      0 < K x t y s ∧ K x t y s ≤ C * riemannianGaussian (g t) c (t - s) x y) ∧
    ∀ R > 0, ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ Icc a b, a ≤ T - τ →
      ∀ p : M, ∀ v : TangentSpace I p, (g T).inner p v v ≤ R ^ 2 →
      |Real.exp (-(g T).inner p v v / 4) -
        (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          K p T (expMap (g T) p (Real.sqrt τ • v)) (T - τ)| < ε := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let G : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hG : MetricFamilyLocallySmoothOn G a b := modelChangeMetric_locallySmooth e hab hg
  have hKG : IsEvolvingHeatKernel G a b K :=
    hK.identity_model_pullback hab hg Φ.symm (fun _ => rfl)
  obtain ⟨hbound, hlimit⟩ := hKG.gaussian_bound_and_uniform_limit_innerProduct hG hab
  constructor
  · simpa only [riemannianGaussian, G, modelChangeMetric_edist, ← hdim] using hbound
  · have heq (T : ℝ) : Diffeomorph.pullbackMetricCross (G T) Φ = g T :=
      modelChangeMetric_pullback e (g T)
    intro R hR ε hε
    filter_upwards [hlimit R hR ε hε] with τ hτ T hT ha p v hv
    let L : TangentSpace I p →L[ℝ] TangentSpace J p := mfderiv I J Φ p
    have hi : (G T).inner p (L v) (L v) = (g T).inner p v v := by
      have hh := (Diffeomorph.pullbackMetricCross_inner (G T) Φ p v v).symm
      change (G T).inner p (L v) (L v) = _ at hh
      rwa [heq T] at hh
    have he : expMap (g T) p (Real.sqrt τ • v) =
        expMap (G T) p (Real.sqrt τ • L v) := by
      have hh := expMap_pullbackCross (G T) Φ
        (RiemannianMetricComplete.of_compact _) p (Real.sqrt τ • v)
      have hΦ (x : M) : Φ x = x := rfl
      simp only [hΦ, map_smul] at hh
      erw [hΦ p] at hh
      rw [heq T] at hh
      exact hh
    have hv' : (G T).inner p (L v) (L v) ≤ R ^ 2 := hi ▸ hv
    simpa only [← hdim, hi, ← he] using hτ T hT ha p (L v) hv'

end RicciFlow.Analysis.Heat.Evolving
