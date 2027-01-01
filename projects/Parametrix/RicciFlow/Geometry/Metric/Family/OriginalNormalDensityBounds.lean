/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.OriginalNormalIntegration
import RicciFlow.Geometry.Metric.Family.VolumeRatioSmooth

/-! # All finite normal-density and volume-ratio derivatives on compact cores -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Exponential
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- All prescribed actual derivatives of J on any compact coordinate core
are bounded using the same original normal radius and frame. -/
theorem OriginalNormalDensityFrame.density_derivative_bounds
    {b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F}
    {g : ℝ → SmoothRiemannianMetric I M}
    {f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2}
    {U : Set (ℝ × M)} {r : ℝ} (hU : IsOpen U)
    (h : OriginalNormalDensityFrame b g f U r) (p : (ℝ × M) × F)
    {K : Set ((ℝ × E) × F)} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) p).target)
    (hKU : MapsTo (extChartAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) p).symm K
      (U ×ˢ Metric.ball 0 r)) (m : ℕ) :
    ∃ C > 0, ∀ x ∈ K, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k ((fun q : (ℝ × M) × F => originalNormalDensity b f g q.1 q.2) ∘
        (extChartAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) p).symm) x‖ ≤ C :=
  ChartedSpace.exists_compact_coordinate_derivative_bound (hU.prod Metric.isOpen_ball)
    h.density_smooth p hK hKt hKU m

/-- All actual derivatives of Y in fixed source and target coordinates are
bounded on each compact core in the retained common normal domain. -/
theorem OriginalNormalDensityFrame.map_derivative_bounds
    {b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F}
    {g : ℝ → SmoothRiemannianMetric I M}
    {f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2}
    {U : Set (ℝ × M)} {r : ℝ} (hU : IsOpen U)
    (h : OriginalNormalDensityFrame b g f U r) (p : (ℝ × M) × F) (q : M)
    {K : Set ((ℝ × E) × F)} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) p).target)
    (hKU : MapsTo (extChartAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) p).symm K
      (U ×ˢ Metric.ball 0 r))
    (hKq : MapsTo ((fun z : (ℝ × M) × F => originalNormalMap b f g z.1 z.2) ∘
      (extChartAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) p).symm) K (extChartAt I q).source)
    (m : ℕ) :
    ∃ C > 0, ∀ x ∈ K, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (extChartAt I q ∘
        (fun z : (ℝ × M) × F => originalNormalMap b f g z.1 z.2) ∘
        (extChartAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) p).symm) x‖ ≤ C :=
  ChartedSpace.exists_compact_map_coordinate_derivative_bound (hU.prod Metric.isOpen_ball)
    h.map_smooth p q hK hKt hKU hKq m

/-- The intrinsic two-time ratio has bounds for every prescribed finite
collection of actual mixed time and spatial derivatives on compact coordinate cores. -/
theorem timeVolumeRatio_derivative_bounds
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (p : (ℝ × ℝ) × M) {K : Set ((ℝ × ℝ) × E)} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) p).target)
    (hKJ : MapsTo (extChartAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) p).symm K
      ((J ×ˢ J) ×ˢ univ)) (m : ℕ) :
    ∃ C > 0, ∀ x ∈ K, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k ((fun q : (ℝ × ℝ) × M => timeVolumeRatio g q.1.1 q.1.2 q.2) ∘
        (extChartAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) p).symm) x‖ ≤ C :=
  ChartedSpace.exists_compact_coordinate_derivative_bound ((hJ.prod hJ).prod isOpen_univ)
    (timeVolumeRatio_contMDiffOn g hJ hg) p hK hKt hKJ m

end RicciFlow.Geometry.Metric.Family
