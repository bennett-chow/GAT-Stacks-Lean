/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.BoundedGradientHamilton
import RicciFlow.Analysis.Parabolic.Hamilton.ShorterSlabGradient

/-! # Hamilton comparison with the preliminary gradient produced internally -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Metric.Family RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- The preliminary gradient bound is produced by the actual local Sobolev,
mean-value and energy estimates on every shorter slab, then eliminated. The
Hamilton constant is independent of the auxiliary volume-comparison constants,
the amplitude and the positive time gap. -/
theorem hamilton_estimate_from_local_geometry
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (τ : ℝ → ℝ) (hτc : Continuous τ) {a b T Rc K Q G A Λ κ θ : ℝ}
    (hT : b - a ≤ T) (hn : 2 ≤ Module.finrank ℝ E)
    (hRc : 0 ≤ Rc) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hG : 0 ≤ G)
    (hcarrier : MapsTo τ (Icc a b) D.carrier) (hregular : MapsTo τ (Ioo a b) D.regular)
    (hτ : ∀ t ∈ Ioo a b, DifferentiableAt ℝ τ t)
    (hspeed : ∀ t ∈ Ioo a b, |deriv τ t| ≤ 1)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (S.base.metric (τ t)))
    (hRic : ∀ t ∈ Ioo a b, ∀ x, ∀ v : TangentSpace I x,
      |ricciTensor (S.base.metric (τ t)) x v v| ≤ Rc * (S.base.metric (τ t)).inner x v v)
    (hg : LocallySmoothOn (fun t => S.base.metric (τ t)) (Icc a b))
    (u q : ℝ → M → ℝ) (Z : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ))
    (hq : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (q t))
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hA : ∀ t ∈ Icc a b, ∀ x, u t x ≤ A)
    (hmetric : ∀ t ∈ Ioo a b, ∀ x, ∀ V W : TangentSpace I x,
      HasDerivAt (fun r => (S.base.metric (τ r)).inner x V W) (-2 * Z t x (vec2 V W)) t)
    (hcurv : ∀ t ∈ Ioo a b, ∀ x, ∀ v : TangentSpace I x,
      Z t x (vec2 v v) - metricRicciAt (S.base.metric (τ t)) x (vec2 v v) ≤
        K * (S.base.metric (τ t)).inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (metricCov (S.base.metric (τ t))) (S.base.metric (τ t)) (u t) x -
        q t x * u t x) t)
    (hqabs : ∀ t ∈ Ioo a b, ∀ x, |q t x| ≤ Q)
    (hqgrad : ∀ t ∈ Ioo a b, ∀ x,
      (S.base.metric (τ t)).inner x (gradientFun (S.base.metric (τ t)) (q t) x)
        (gradientFun (S.base.metric (τ t)) (q t) x) ≤ G)
    (q₀ : SmoothRiemannianMetric I M) (hc₀ : RiemannianMetricComplete q₀)
    (hΛ : 1 ≤ Λ) (hκ : 0 ≤ κ) (hθ : 0 ≤ θ)
    (hRic₀ : DifferentialGeometry.Geometry.Riemannian.VolumeComparison.ricciBoundedBelowOn
      q₀ univ (-κ))
    (hlower : ∀ t ∈ Icc a b, ∀ x, ∀ v : TangentSpace I x,
      q₀.inner x v v ≤ Λ * (S.base.metric (τ t)).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x, ∀ v : TangentSpace I x,
      (S.base.metric (τ t)).inner x v v ≤ Λ * q₀.inner x v v)
    (hvol : ∀ t ∈ Ioo a b, ∀ x,
      |(1 / 2) * traceTimeDerivMetric I (fun r => S.base.metric (τ r)) t x| ≤ θ) :
    ∀ t ∈ Ioc a b, ∀ x, 0 < u t x →
      (t - a) * ((S.base.metric (τ t)).inner x
        (gradientFun (S.base.metric (τ t)) (u t) x)
        (gradientFun (S.base.metric (τ t)) (u t) x) / u t x) ≤
        hamiltonPotentialConstant K G Q T *
          (hamiltonEntropy A (u t x) + u t x) := by
  intro t ht x hux
  have htcc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
  have hApos : 0 < A := hux.trans_le (hA t htcc x)
  apply elapsed_time_bound_of_shorter_slabs (sub_pos.mpr ht.1)
  intro δ hδ
  have hadb : a + δ ≤ b := by linarith only [hδ.2, ht.2]
  have hI : Icc (a + δ) b ⊆ Icc a b := by
    intro s hs
    exact ⟨by linarith only [hs.1, hδ.1], hs.2⟩
  have hJ : Ioo (a + δ) b ⊆ Ioo a b := by
    intro s hs
    exact ⟨by linarith only [hs.1, hδ.1], hs.2⟩
  have hgradient := uniform_potential_gradient_on_shorter_slab q₀ hc₀ hn
    (fun r => S.base.metric (τ r)) hδ.1 hΛ hκ hθ hK hQ hG hApos hRic₀ hg u q Z hu
    (fun s hs => (hq s hs).mdifferentiable (by simp)) hmetric hheat hpos hA hcurv
    (fun s hs y => (abs_le.mp (hqabs s hs y)).1) hqgrad hlower hupper hvol
  have hh := hamilton_estimate_of_bounded_gradient S hS τ hτc hadb
    (by linarith only [hT, hδ.1] : b - (a + δ) ≤ T) hn hRc hK hQ hG
    (fun s hs => hcarrier (hI hs)) (fun s hs => hregular (hJ hs))
    (fun s hs => hτ s (hJ hs)) (fun s hs => hspeed s (hJ hs))
    (fun s hs => hcomplete s (hI hs)) (fun s hs => hRic s (hJ hs)) (hg.mono hI)
    u q Z (hu.mono (Set.prod_mono hI Set.Subset.rfl))
    (fun s hs => hq s (hJ hs)) (fun s hs => hpos s (hI hs))
    (fun s hs => hA s (hI hs)) hgradient (fun s hs => hmetric s (hJ hs))
    (fun s hs => hcurv s (hJ hs)) (fun s hs => hheat s (hJ hs))
    (fun s hs => hqabs s (hJ hs)) (fun s hs => hqgrad s (hJ hs))
    t ⟨by linarith only [hδ.2], ht.2⟩ x hux
  convert hh using 1; ring

end RicciFlow.Analysis.Parabolic
