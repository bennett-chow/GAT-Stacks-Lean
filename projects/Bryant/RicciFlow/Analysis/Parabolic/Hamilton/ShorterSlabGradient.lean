/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.UniformGradientBound

/-! # Uniform gradient control on every shorter original time slab -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.Energy
open RicciFlow.Geometry.Comparison
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A single explicit coefficient controls the actual gradient at all
spatial points and all times a positive distance from the original lower face.
The top face remains included; no future-time extension is required. -/
theorem uniform_potential_gradient_on_shorter_slab
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    {a b δ Λ κ θ K Q G A : ℝ}
    (hδ : 0 < δ) (hΛ : 1 ≤ Λ)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hG : 0 ≤ G) (hA : 0 < A)
    (hRic : ricciBoundedBelowOn q univ (-κ))
    (hg : LocallySmoothOn g (Icc (a) b))
    (u v : ℝ → M → ℝ) (S : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc (a) b ×ˢ univ))
    (hv : ∀ t ∈ Ioo (a) b, MDifferentiable I 𝓘(ℝ, ℝ) (v t))
    (hmetric : ∀ t ∈ Ioo (a) b,
      ∀ x, ∀ V W : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x V W) (-2 * S t x (vec2 V W)) t)
    (heq : ∀ t ∈ Ioo (a) b, ∀ x,
      HasDerivAt (fun s => u s x)
        (laplacian (metricCov (g t)) (g t) (u t) x - v t x * u t x) t)
    (hpos : ∀ t ∈ Icc (a) b, ∀ x, 0 ≤ u t x)
    (hbound : ∀ t ∈ Icc (a) b,
      ∀ x, u t x ≤ A)
    (hcurv : ∀ t ∈ Ioo (a) b,
      ∀ x,
      ∀ w : TangentSpace I x, S t x (vec2 w w) - metricRicciAt (g t) x (vec2 w w) ≤
        K * (g t).inner x w w)
    (hvlower : ∀ t ∈ Ioo (a) b,
      ∀ x, -Q ≤ v t x)
    (hvgrad : ∀ t ∈ Ioo (a) b,
      ∀ x,
      (g t).inner x (gradientFun (g t) (v t) x) (gradientFun (g t) (v t) x) ≤ G)
    (hlower : ∀ t ∈ Icc (a) b, ∀ x,
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (a) b, ∀ x,
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hvol : ∀ t ∈ Ioo (a) b, ∀ x,
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    ∀ t ∈ Icc (a + δ) b, ∀ x : M,
      (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) ≤
        preliminaryGradientConstant (Module.finrank ℝ E) Λ κ θ K Q G
          (Real.sqrt (δ / 8)) * A ^ 2 := by
  let r := Real.sqrt (δ / 8)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hδ (by norm_num))
  have hr2 : 8 * r ^ 2 = δ := by
    dsimp only [r]
    rw [Real.sq_sqrt (by positivity : 0 ≤ δ / 8)]
    ring
  intro t ht x
  have hsub : Icc (t - 8 * r ^ 2) t ⊆ Icc a b := by
    intro s hs
    rw [hr2] at hs
    exact ⟨by linarith [ht.1, hs.1], hs.2.trans ht.2⟩
  have hsubo : Ioo (t - 8 * r ^ 2) t ⊆ Ioo a b := by
    intro s hs
    rw [hr2] at hs
    exact ⟨by linarith [ht.1, hs.1], hs.2.trans_le ht.2⟩
  exact uniform_potential_gradient_bound q hc hn g hr hΛ hκ hθ hK hQ hG hA hRic
    (hg.mono hsub) u v S (hu.mono (prod_mono_left hsub))
    (fun t ht => hv t (hsubo ht)) (fun t ht => hmetric t (hsubo ht))
    (fun t ht => heq t (hsubo ht)) (fun t ht => hpos t (hsub ht))
    (fun t ht => hbound t (hsub ht)) (fun t ht => hcurv t (hsubo ht))
    (fun t ht => hvlower t (hsubo ht)) (fun t ht => hvgrad t (hsubo ht))
    (fun t ht => hlower t (hsub ht)) (fun t ht => hupper t (hsub ht))
    (fun t ht => hvol t (hsubo ht)) x

end RicciFlow.Analysis.Parabolic
