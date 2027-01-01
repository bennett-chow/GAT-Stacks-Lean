/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.GeometricConstant
import RicciFlow.Analysis.Parabolic.Moser.LocalStandardScaleMeanValue
import DifferentialGeometry.Geometry.Metric.ParameterDerivative

/-! # Derivative-independent evolving mean value from actual local geometry -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original derivative-independent evolving mean value. The geometric Sobolev
input is produced internally. All solution and coefficient bounds are local
to the given cylinder, the top time is included, and the nonnegative extended
integral permits infinite mass without a hidden integrability assumption. -/
theorem geometric_local_mean_value
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    (o : M) {r b Λ κ θ Q H₀ : ℝ}
    (hr : 0 < r) (hscale : r ^ 2 ≤ H₀) (hΛ : 1 ≤ Λ)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ))
    (hg : LocallySmoothOn g (Icc (b - 4 * r ^ 2) b))
    (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc (b - 4 * r ^ 2) b ×ˢ riemannianBallOf q o (2 * r)))
    (hu0 : ∀ t ∈ Icc (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), 0 ≤ u t x)
    (hlower : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hv : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      |v t x| ≤ Q)
    (hheat : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      deriv (fun s => u s x) t - laplacian (LeviCivita (g t)) (g t) (u t) x +
        v t x * u t x ≤ 0)
    (hvol : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    ENNReal.ofReal (u b o) ≤
      ENNReal.ofReal (geometricMeanValueConstant (Module.finrank ℝ E) Λ
        (κ * H₀) (θ * H₀) (Q * H₀) /
          (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r))) *
        (∫⁻ t in Icc (b - 4 * r ^ 2) b, ∫⁻ x in riemannianBallOf q o (2 * r),
          ENNReal.ofReal (u t x) ∂riemannianVolumeMeasure I M (g t)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hd := localSobolevDimension_bounds hn
  have hU : IsOpen (riemannianBallOf q o (2 * r)) :=
    isOpen_lt (continuous_riemannianEDist q o) continuous_const
  have hreg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo (b - 4 * r ^ 2) b ×ˢ riemannianBallOf q o (2 * r)) :=
    hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hat (t : ℝ) (ht : t ∈ Ioo (b - 4 * r ^ 2) b)
      (x : M) (hx : x ∈ riemannianBallOf q o (2 * r)) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (t, x) :=
    hreg.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨ht, hx⟩)
  have hdu : ContinuousOn (fun p : ℝ × M => deriv (fun s => u s p.2) p.1)
      (Ioo (b - 4 * r ^ 2) b ×ˢ riemannianBallOf q o (2 * r)) := by
    intro p hp
    exact (DifferentialGeometry.Geometry.contMDiffAt_deriv_fst
      (hat p.1 hp.1 p.2 hp.2)).continuousAt.continuousWithinAt
  have hderiv (t : ℝ) (ht : t ∈ Ioo (b - 4 * r ^ 2) b)
      (x : M) (hx : x ∈ riemannianBallOf q o (2 * r)) :
      HasDerivAt (fun s => u s x) (deriv (fun s => u s x) t) t := by
    have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => u s x) t :=
      (hat t ht x hx).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
    exact (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt
  rw [geometricMeanValueConstant_eq]
  apply local_standard_scale_nonnegative_mean_value q g (localSobolevDimension _) hd.1
    o hr hscale hΛ hθ hQ (uniformLocalSobolevCoefficient_pos _ _).le hg
    (hc.closedEBall_isCompact o (2 * r))
    (fun f hf hfc hfs => local_sobolev_standard_scale q hc hn hκ hr hscale o hRic hf hfc hfs)
    u (fun t x => deriv (fun s => u s x) t) hu hdu hderiv hu0 hlower hupper
  · intro t ht x hx
    have hv' := (abs_le.mp (hv t ht x hx)).1
    have hu' := hu0 t ⟨ht.1.le, ht.2.le⟩ x hx
    nlinarith [hheat t ht x hx, mul_le_mul_of_nonneg_right hv' hu']
  · intro t ht x hx
    exact (le_abs_self _).trans (hvol t ht x hx)

end RicciFlow.Analysis.Parabolic
