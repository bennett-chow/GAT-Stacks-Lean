/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelModelTransport
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Geometry.Metric.ExponentialNaturality

/-!
# Original analytic kernel laws under identity changes of model

The actual exponential map, metric distance and evolving volume pass through
the model change. In particular the terminal Gaussian limit retains its exact
tangent ball, and the ordered entropy tails retain their actual metric balls.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Manifold RicciFlow.Geometry.Metric
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold J ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original adjoint terminal-data law is invariant under an identity
model change, including both endpoint faces and its smooth-data clause. -/
theorem AdjointTerminalDataLaw.identity_model_pullback
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (h : AdjointTerminalDataLaw g K a b) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x) :
    AdjointTerminalDataLaw (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) K a b := by
  have heq (T : ℝ) (φ : M → ℝ) :
      adjointEvolution (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) K T φ =
        adjointEvolution g K T φ := by
    funext s y
    simp only [adjointEvolution, sliceVolume_identity_model_pullback Φ hΦ g]
  let Ψ := timeModelDiffeomorph Φ
  have hΨ (q : ℝ × M) : Ψ q = q := identity_diffeomorph_time_product Φ hΦ q
  intro T hT φ hφ
  rw [heq]
  obtain ⟨hc, hs, hd, hu, hb⟩ := h T hT φ hφ
  refine ⟨hc, (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mpr hs,
    ?_, hu, ?_⟩
  · intro s hsT y
    have hslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (adjointEvolution g K T φ s) := by
      have hm : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun z : M => (s, z)) :=
        contMDiff_const.prodMk contMDiff_id
      exact contMDiffOn_univ.mp (hs.comp hm.contMDiffOn
        (fun _ _ => ⟨hsT, mem_univ _⟩))
    rw [sliceLaplacian_identity_model_pullback Φ hΦ g s
      (hslice.of_le (by simp)).contMDiffAt,
      volumeRateWithin_identity_model_pullback Φ hΦ hg hab ⟨hsT.1, hsT.2.le.trans hT.2⟩ y]
    exact hd s hsT y
  · intro hf
    exact (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mpr
      (hb ((contMDiff_iff_of_identity_diffeomorph Φ hΦ le_rfl).mp hf))

variable [NeZero (Module.finrank ℝ F)]

/-- Both original density fields survive model change with their exact
normalization and actual exponential. No replacement of the tangent ball occurs. -/
theorem ClosedDensityControl.identity_model_pullback
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (h : ClosedDensityControl g K a b)
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ClosedDensityControl (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) K a b := by
  intro T hT p
  obtain ⟨henv, hlim⟩ := h T hT p
  have hdist (x y : M) :
      riemannianEDistOf (Diffeomorph.pullbackMetricCross (g T) Φ) x y =
        riemannianEDistOf (g T) x y := by
    simpa only [hΦ] using riemannianEDistOf_pullbackMetricCross (g T) Φ x y
  refine ⟨?_, ?_⟩
  · simpa only [hdim, hdist] using henv
  · intro R hR
    let L : TangentSpace J p →L[ℝ] TangentSpace I p := mfderiv J I Φ p
    have hi (v : TangentSpace J p) :
        (g T).inner p (L v) (L v) = (Diffeomorph.pullbackMetricCross (g T) Φ).inner p v v := by
      have hh := (Diffeomorph.pullbackMetricCross_inner (g T) Φ p v v).symm
      change (g T).inner (Φ p) (L v) (L v) = _ at hh
      erw [hΦ p] at hh
      exact hh
    have he (τ : ℝ) (v : TangentSpace J p) :
        expMap (Diffeomorph.pullbackMetricCross (g T) Φ) p (Real.sqrt τ • v) =
          expMap (g T) p (Real.sqrt τ • L v) := by
      have hh := expMap_pullbackCross (g T) Φ
        (RiemannianMetricComplete.of_compact _) p (Real.sqrt τ • v)
      simp only [hΦ, map_smul] at hh
      erw [hΦ p] at hh
      exact hh
    have hu := (hlim R hR).comp (fun v : TangentSpace J p => L v)
    simpa only [Function.comp_def, hdim, hi, preimage_ofPred_eq, ← he] using hu

/-- All seven original additional laws transfer together for the same kernel,
actual metric, endpoint interval and evolving measure. -/
theorem ClosedAnalyticOutputs.identity_model_pullback
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (h : ClosedAnalyticOutputs g K a b) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ClosedAnalyticOutputs (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) K a b := by
  have hdist (t : ℝ) (x y : M) :
      riemannianEDistOf (Diffeomorph.pullbackMetricCross (g t) Φ) x y =
        riemannianEDistOf (g t) x y := by
    simpa only [hΦ] using riemannianEDistOf_pullbackMetricCross (g t) Φ x y
  have hball (t : ℝ) (x : M) (r : ℝ) :
      riemannianBallOf (Diffeomorph.pullbackMetricCross (g t) Φ) x r =
        riemannianBallOf (g t) x r := by
    ext y
    simp only [riemannianBallOf, mem_ofPred_eq, hdist]
  refine ⟨h.adjointData.identity_model_pullback hab hg Φ hΦ,
    h.density.identity_model_pullback Φ hΦ hdim, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [DiagonalBoundaryLaw, hdim] using h.diagonal
  · simpa only [WeightedTerminalEntropyLaw, hdim,
      sliceVolume_identity_model_pullback Φ hΦ g] using h.weightedEntropy
  · simpa only [ClosedEntropyControl, hdim, hdist, hball,
      sliceVolume_identity_model_pullback Φ hΦ g] using h.entropyControl
  · simpa only [WeightedTerminalMassLaw, sliceVolume_identity_model_pullback Φ hΦ g]
      using h.movingTest
  · intro c d hac hcd hdb
    exact (h.restriction c d hac hcd hdb).identity_model_pullback hcd
      (hg.mono hac hdb) Φ hΦ

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
