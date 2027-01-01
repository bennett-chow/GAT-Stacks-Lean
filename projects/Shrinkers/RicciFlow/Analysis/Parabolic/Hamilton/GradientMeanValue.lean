/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.ForcedMeanValue
import RicciFlow.Analysis.Parabolic.Hamilton.PotentialGradientBounds
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Actual gradient mean value with potential -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual gradient square of a signed heat solution with potential
satisfies the geometric mean value estimate. All amplitude and coefficient
bounds are local, and no gradient bound or energy estimate is assumed. -/
theorem potential_gradient_mean_value
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    (o : M) {r b Λ κ θ K Q G A H₀ : ℝ}
    (hr : 0 < r) (hscale : r ^ 2 ≤ H₀) (hΛ : 1 ≤ Λ)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hG : 0 ≤ G)
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ))
    (hg : LocallySmoothOn g (Icc (b - 4 * r ^ 2) b))
    (u v : ℝ → M → ℝ) (S : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc (b - 4 * r ^ 2) b ×ˢ univ))
    (hv : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, MDifferentiable I 𝓘(ℝ, ℝ) (v t))
    (hmetric : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), ∀ V W : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x V W) (-2 * S t x (vec2 V W)) t)
    (heq : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x,
      HasDerivAt (fun s => u s x)
        (laplacian (metricCov (g t)) (g t) (u t) x - v t x * u t x) t)
    (hA : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), |u t x| ≤ A)
    (hcurv : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r),
      S t x (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) -
        metricRicciAt (g t) x
          (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) ≤
        K * (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
    (hvlower : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), -Q ≤ v t x)
    (hvgrad : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r),
      (g t).inner x (gradientFun (g t) (v t) x) (gradientFun (g t) (v t) x) ≤ G)
    (hlower : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hvol : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    ENNReal.ofReal ((g b).inner o (gradientFun (g b) (u b) o) (gradientFun (g b) (u b) o)) ≤
      ENNReal.ofReal (geometricMeanValueConstant (Module.finrank ℝ E) Λ
        (κ * H₀) (θ * H₀) ((2 * K + 2 * Q + 1) * H₀) /
          (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r))) *
        (∫⁻ t in Icc (b - 4 * r ^ 2) b, ∫⁻ x in riemannianBallOf q o (2 * r),
          ENNReal.ofReal (G * A ^ 2 + (g t).inner x
            (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
          ∂riemannianVolumeMeasure I M (g t)) := by
  apply geometric_forced_mean_value q hc hn g o hr hscale hΛ hκ hθ
    (by linarith : 1 ≤ 2 * K + 2 * Q + 1) (mul_nonneg hG (sq_nonneg A)) hRic hg
    (fun t x => (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
    (RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
      g hg.contMDiffOn hu)
    (fun t _ x _ => metric_inner_self_nonneg (g t) x _) hlower hupper ?_ hvol
  intro t ht x hx
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨Ioo_subset_Icc_self ht, mem_univ y⟩)
  exact potential_gradient_norm_evolution_le isOpen_Ioo ht g u (v t)
    ((hu.mono (prod_mono_left Ioo_subset_Icc_self)).of_le (by simp)) hs
    (hv t ht) x (S t x) (hmetric t ht x hx) (heq t ht) hG (hA t ht x hx)
    (hcurv t ht x hx) (hvlower t ht x hx) (hvgrad t ht x hx)

end RicciFlow.Analysis.Parabolic
