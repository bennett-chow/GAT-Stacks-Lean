/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedOriginalSobolevLimit

/-! # The canonical retained subsequence keeps the original Gaussian bound -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A common original local Sobolev inequality and original Ricci bounds give
the two-volume Gaussian bound for the pointwise limit of the same retained
kernel subsequence. This is the subsequence returned by the canonical complete
producer; no replacement extraction or kernel is needed. -/
theorem gaussian_bound_of_original_sobolev_retained_subsequence
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (hgeometry : ∀ i, ∃ (j : (A i).N → M × ℝ)
      (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j) (c : ℝ),
      (∀ x : (A i).source, j ((A i).core x).val = (x.val, c)) ∧
      ∀ v, (A i).metric v = immersionInducedMetric
        ((g v).prod (euclideanMetric (E := ℝ))) hj.isImmersion)
    (σ : ℝ) (hc : RiemannianMetricComplete (g σ))
    {s t r Λ S H₀ κ value : ℝ} (x y : M)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlimit : Tendsto (fun i => (A (φ i)).pullbackKernel x t y s) atTop (𝓝 value))
    (n : ℕ) (hn : 2 < n) (hdim : 2 ≤ Module.finrank ℝ F)
    (hΛ : 1 ≤ Λ) (hC : 0 ≤ C) (hS : 0 ≤ S) (hκ : 0 ≤ κ)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (horizon : t - s ≤ H₀)
    (hradius : 4 * r = Real.sqrt (t - s))
    (hsob : ∀ o ∈ ({x, y} : Set M),
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf (g σ) o (2 * r) →
      (∫ z, |f z| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))
        ∂riemannianVolumeMeasure I M (g σ)) ^ (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure I M (g σ)).real
          (riemannianBallOf (g σ) o r)) ^ (2 / (n : ℝ))) *
        ((∫ z, (g σ).inner z (gradientFun (g σ) f z)
          (gradientFun (g σ) f z) ∂riemannianVolumeMeasure I M (g σ)) +
          (r ^ 2)⁻¹ * ∫ z, f z ^ 2 ∂riemannianVolumeMeasure I M (g σ)))
    (hlower : ∀ i, ∀ v ∈ Icc s t, ∀ z, ∀ w : TangentSpace J z,
      ((A i).metric σ).inner z w w ≤ Λ * ((A i).metric v).inner z w w)
    (hupper : ∀ i, ∀ v ∈ Icc s t, ∀ z, ∀ w : TangentSpace J z,
      ((A i).metric v).inner z w w ≤ Λ * ((A i).metric σ).inner z w w)
    (hRic : ∀ o ∈ ({x, y} : Set M),
      ricciBoundedBelowOn (g σ) (riemannianBallOf (g σ) o (4 * r)) (-κ)) :
    value ≤
      uniformGaussianConstant n (Module.finrank ℝ F) Λ C S κ H₀ /
        Real.sqrt
          ((riemannianVolumeMeasure I M (g σ)).real
            (riemannianBallOf (g σ) x (Real.sqrt (t - s))) *
          (riemannianVolumeMeasure I M (g σ)).real
            (riemannianBallOf (g σ) y (Real.sqrt (t - s)))) *
        Real.exp (-(riemannianEDistOf (g σ) x y).toReal ^ 2 /
          (8 * Λ * (t - s))) := by
  apply le_of_tendsto hlimit
  have hballs := eventually_reference_balls_in_retained_cores L A hcover σ hc x y
    (Real.sqrt_pos.mpr (sub_pos.mpr hst))
  filter_upwards [hφ.tendsto_atTop.eventually hballs] with i hi
  obtain ⟨j, hj, c, hgraph, hinduced⟩ := hgeometry (φ i)
  exact (A (φ i)).gaussian_bound_of_original_local_sobolev j hj c hgraph hinduced σ
    ⟨x, hi.1⟩ ⟨y, hi.2.1⟩ n hn hdim hΛ hC hS hκ has hst htb horizon hradius
    hi.2.2.1 hi.2.2.2 hsob (hlower (φ i)) (hupper (φ i)) hRic

end RicciFlow.Analysis.Heat.Evolving
