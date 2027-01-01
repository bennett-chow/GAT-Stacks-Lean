/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedSubsequenceGaussian
import RicciFlow.Analysis.Sobolev.LocalGeometry.StandardScale

/-! # Geometric Gaussian bound for the same retained subsequence -/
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

/-- Actual original Ricci geometry supplies every local Sobolev input for the
same retained kernel subsequence. No mass equality, Harnack estimate, or
curvature derivative bound is assumed for its limit. -/
theorem gaussian_bound_of_geometry_retained_subsequence
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (hgeometry : ∀ i, ∃ (j : (A i).N → M × ℝ)
      (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j) (c : ℝ),
      (∀ x : (A i).source, j ((A i).core x).val = (x.val, c)) ∧
      ∀ v, (A i).metric v = immersionInducedMetric
        ((g v).prod (euclideanMetric (E := ℝ))) hj.isImmersion)
    (σ : ℝ) (hc : RiemannianMetricComplete (g σ))
    {s t Λ H₀ κ value : ℝ} (x y : M)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlimit : Tendsto (fun i => (A (φ i)).pullbackKernel x t y s) atTop (𝓝 value))
    (hn : 2 ≤ Module.finrank ℝ E) (hdim : 2 ≤ Module.finrank ℝ F)
    (hΛ : 1 ≤ Λ) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (horizon : t - s ≤ H₀)
    (hlower : ∀ i, ∀ v ∈ Icc s t, ∀ z, ∀ w : TangentSpace J z,
      ((A i).metric σ).inner z w w ≤ Λ * ((A i).metric v).inner z w w)
    (hupper : ∀ i, ∀ v ∈ Icc s t, ∀ z, ∀ w : TangentSpace J z,
      ((A i).metric v).inner z w w ≤ Λ * ((A i).metric σ).inner z w w)
    (hRic : ∀ o ∈ ({x, y} : Set M),
      ricciBoundedBelowOn (g σ) (riemannianBallOf (g σ) o (Real.sqrt (t - s))) (-κ)) :
    value ≤
      uniformGaussianConstant
        (RicciFlow.Analysis.Sobolev.localSobolevDimension (Module.finrank ℝ E))
        (Module.finrank ℝ F) Λ C
        (RicciFlow.Analysis.Sobolev.uniformLocalSobolevCoefficient
          (Module.finrank ℝ E) (κ * H₀)) κ H₀ /
        Real.sqrt
          ((riemannianVolumeMeasure I M (g σ)).real
            (riemannianBallOf (g σ) x (Real.sqrt (t - s))) *
          (riemannianVolumeMeasure I M (g σ)).real
            (riemannianBallOf (g σ) y (Real.sqrt (t - s)))) *
        Real.exp (-(riemannianEDistOf (g σ) x y).toReal ^ 2 /
          (8 * Λ * (t - s))) := by
  let r := Real.sqrt (t - s) / 4
  have hτ := sub_pos.mpr hst
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr hτ) (by norm_num)
  have heq : 4 * r = Real.sqrt (t - s) := by dsimp [r]; ring
  have hs : r ^ 2 ≤ H₀ := by
    have hh := Real.sq_sqrt hτ.le
    dsimp [r]
    nlinarith
  apply gaussian_bound_of_original_sobolev_retained_subsequence L A hcover hgeometry
    σ hc x y φ hφ hlimit
    (RicciFlow.Analysis.Sobolev.localSobolevDimension (Module.finrank ℝ E))
    (RicciFlow.Analysis.Sobolev.localSobolevDimension_bounds hn).1 hdim hΛ hC
    (RicciFlow.Analysis.Sobolev.uniformLocalSobolevCoefficient_pos _ _).le hκ
    has hst htb horizon heq
  · intro o ho f hf hfc hfs
    exact RicciFlow.Analysis.Sobolev.local_sobolev_standard_scale (g σ) hc hn hκ hr hs o
      (by simpa only [heq] using hRic o ho) hf hfc hfs
  · exact hlower
  · exact hupper
  · intro o ho
    simpa only [heq] using hRic o ho

end RicciFlow.Analysis.Heat.Evolving
