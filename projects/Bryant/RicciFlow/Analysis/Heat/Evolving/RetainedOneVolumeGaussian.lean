/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedGeometricGaussian
import RicciFlow.Analysis.Parabolic.Kernel.OneVolumeGeometry
import RicciFlow.Analysis.Sobolev.LocalGeometry.StandardScale

/-! # Both one-volume bounds for the retained complete kernel -/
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
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Both original one-volume Gaussian estimates follow from the same retained
subsequence limit. The proof uses original volume comparison, without symmetry
of the evolving kernel or a mass equality assumption. -/
theorem one_volume_gaussian_of_geometry_retained_subsequence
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
    (hRic : ricciBoundedBelowOn (g σ) univ (-κ)) :
    let U := uniformGaussianConstant
      (RicciFlow.Analysis.Sobolev.localSobolevDimension (Module.finrank ℝ E))
      (Module.finrank ℝ F) Λ C
      (RicciFlow.Analysis.Sobolev.uniformLocalSobolevCoefficient
        (Module.finrank ℝ E) (κ * H₀)) κ H₀
    let D := U * oneVolumeGaussianFactor (Module.finrank ℝ E) κ H₀ Λ
    (value ≤ D /
      (riemannianVolumeMeasure I M (g σ)).real
        (riemannianBallOf (g σ) x (Real.sqrt (t - s))) *
      Real.exp (-(riemannianEDistOf (g σ) x y).toReal ^ 2 / (16 * Λ * (t - s)))) ∧
    (value ≤ D /
      (riemannianVolumeMeasure I M (g σ)).real
        (riemannianBallOf (g σ) y (Real.sqrt (t - s))) *
      Real.exp (-(riemannianEDistOf (g σ) x y).toReal ^ 2 / (16 * Λ * (t - s)))) := by
  dsimp only
  have hb := gaussian_bound_of_geometry_retained_subsequence L A hcover hgeometry σ hc
    x y φ hφ hlimit hn hdim hΛ hC hκ has hst htb horizon hlower hupper
    (fun o _ => ricciBoundedBelowOn_mono (subset_univ _) hRic)
  have hU := (uniformGaussianConstant_pos
    (RicciFlow.Analysis.Sobolev.localSobolevDimension (Module.finrank ℝ E))
    (Module.finrank ℝ F) (θ := C)
    (S := RicciFlow.Analysis.Sobolev.uniformLocalSobolevCoefficient
      (Module.finrank ℝ E) (κ * H₀))
    (zero_lt_one.trans_le hΛ) hdim hκ ((sub_pos.mpr hst).le.trans horizon)).le
  have hR (z : M) (v : TangentSpace I z) := hRic z (mem_univ z) v
  refine ⟨geometric_one_volume_gaussian (g σ) hc hn x y hκ (sub_pos.mpr hst)
    horizon (zero_lt_one.trans_le hΛ) hU hR hb, ?_⟩
  have hb' := hb
  rw [mul_comm ((riemannianVolumeMeasure I M (g σ)).real
      (riemannianBallOf (g σ) x (Real.sqrt (t - s)))),
    riemannianEDistOf_comm (g σ) x y] at hb'
  have h := geometric_one_volume_gaussian (g σ) hc hn y x hκ (sub_pos.mpr hst)
    horizon (zero_lt_one.trans_le hΛ) hU hR hb'
  rw [riemannianEDistOf_comm (g σ) y x] at h
  exact h

end RicciFlow.Analysis.Heat.Evolving
