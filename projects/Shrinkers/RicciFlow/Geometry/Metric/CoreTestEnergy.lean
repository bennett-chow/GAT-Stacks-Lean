/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreFunctionIntegral
import RicciFlow.Geometry.Metric.CoreTestLaplacian
import RicciFlow.Analysis.Integration.ByParts.CompactLeftGreen

/-! # Exact power integrals and Dirichlet energy of transported core tests -/
noncomputable section
open Set Function Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Integration.ByParts
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (V : TopologicalSpace.Opens N) : MeasurableSpace V := borel V
private local instance (V : TopologicalSpace.Opens N) : BorelSpace V := ⟨rfl⟩

/-- Every positive absolute power has exactly the same canonical ambient integral
under compact smooth core transport. No probability normalization is used. -/
theorem integral_abs_rpow_core_test_transport
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) {p : ℝ} (hp : 0 < p) :
    let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
    (∫ y, |q y| ^ p ∂riemannianVolumeMeasure J N G) =
      ∫ x, |f x| ^ p ∂riemannianVolumeMeasure I M g := by
  have hq := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport U V Φ hf hc hs
  apply integral_eq_of_core_values g G U V Φ hmetric
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), abs_zero,
      Real.zero_rpow (ne_of_gt hp)]
  · intro y hy
    rw [hq.2.2.2.2 y hy, abs_zero, Real.zero_rpow (ne_of_gt hp)]
  · intro x
    rw [hq.2.2.2.1 x]

/-- The actual Dirichlet energy is unchanged by compact smooth core transport.
The proof uses the exact ambient Laplacian identity and Green's identity. -/
theorem integral_gradient_energy_core_test_transport
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) :
    let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
    (∫ y, G.inner y (gradientFun G q y) (gradientFun G q y)
      ∂riemannianVolumeMeasure J N G) =
      ∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
        ∂riemannianVolumeMeasure I M g := by
  dsimp only
  let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
  have hq := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport U V Φ hf hc hs
  rw [integral_gradient_pairing_eq_neg_laplacian_of_compact_left G hq.1 hq.1 hq.2.1,
    integral_gradient_pairing_eq_neg_laplacian_of_compact_left g hf hf hc]
  congr 1
  apply integral_eq_of_core_values g G U V Φ hmetric
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_mul]
  · intro y hy
    rw [hq.2.2.2.2 y hy, zero_mul]
  · intro x
    rw [hq.2.2.2.1 x, laplacian_core_test_transport g G U V Φ hmetric hf hc hs x]

end RicciFlow.Geometry.Metric
