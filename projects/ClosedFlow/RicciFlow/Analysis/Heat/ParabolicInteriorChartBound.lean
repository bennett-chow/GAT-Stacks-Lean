/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Parabolic interior estimates in chart coordinates (setting-free core)

The "standard local derivative estimates" used in Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, proofs of `Thm_limit_from_strong_splitting` (line 5331) and
`Thm_limit_from_almost_cone` (lines 5742–5830), in a form free of the Ricci flow setting.

A sequence of closed manifolds `Mᵢ` with smooth metric families `gᵢ(t)`, centre times
`sᵢ`, and maps `Φᵢ : ℝ^d → Mᵢ` (`d = dim`) that are eventually smooth on an open set
`U` and eventually injective on every compact subset of `U`. The coordinate expression
`(σ, z, v, w) ↦ gᵢ(sᵢ + σ)(dΦᵢ v, dΦᵢ w)` (`chartMetricFamily`) is assumed eventually
smooth on the window `(-η, η) × U × ℝ^d × ℝ^d` with eventual bounds for every derivative
on every compact subset, and eventually uniformly elliptic on compact subsets. Then:

* `ParabolicInteriorChartBoundStatement`: a solution of the heat equation
  `∂_t u = Δ_{g(t)} u` on the window with a uniform `L²` bound on the chart images of
  compact sets has eventual bounds for every space-time derivative of
  `(σ, z) ↦ u(sᵢ + σ, Φᵢ z)` on every compact subset of `(-η, η) × U`.
* `ParabolicInteriorChartBoundConjugateStatement`: the same for a solution of the
  conjugate heat equation `-∂_t v = Δ_{g(t)} v - R_{g(t)} v` with a uniform `L¹` bound.

Why these are true: since `d = dim Mᵢ` and the pulled back metric is elliptic, `Φᵢ` is a
local diffeomorphism, injective on compacta, so `u ∘ Φᵢ` solves on `(-η, η) × U` a
linear parabolic equation (forward, respectively backward) in divergence form whose
coefficients `√det G · G^{-1}` (and the scalar curvature, a polynomial in `G⁻¹` and two
derivatives of `G`) are bounded in every `C^m` on compacta, uniformly in `i`, and
uniformly elliptic. The volume density is `√det G ≥ λ^{d/2}`, so the hypothesis bounds
the Euclidean `L²` (resp. `L¹`) norm on compacta; Moser iteration gives local `L^∞`
bounds, and differentiating the equation (or interior Schauder estimates) gives every
derivative on smaller compacta. No Ricci flow equation and no curvature bound is needed
beyond the coordinate bounds on `g`, which already contain them.

Only the definitions are stated here; both statements are open children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Analysis.Heat.ParabolicInterior

/-- A sequence of functions on `W` is eventually smooth on `W`, with eventual uniform
bounds for every derivative on every compact subset of `W`. -/
def EventuallyUniformlySmoothOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Set V) (F : ℕ → V → ℝ) : Prop :=
  (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (F n) W) ∧
    ∀ Q, IsCompact Q → Q ⊆ W → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ Q, ‖iteratedFDeriv ℝ m (F n) x‖ ≤ C

/-- The coordinate expression `(σ, z, v, w) ↦ g(s + σ)(dΦ_z v, dΦ_z w)` of a metric
family pulled back by `Φ : ℝ^d → M`. -/
def chartMetricFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (s : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → M) :
    ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      ℝ :=
  fun q => (g (s + q.1)).inner (Φ q.2.1)
    (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ q.2.1 q.2.2.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ q.2.1 q.2.2.2)

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (parabolic interior estimates in charts, heat equation).** See the module
docstring for the setting and the reason it is true. -/
def ParabolicInteriorChartBoundStatement : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (η : ℝ)
    (u : ∀ i, ℝ → M i → ℝ) (d : ℕ) (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i)
    (U : Set (EuclideanSpace ℝ (Fin d))),
    d = Module.finrank ℝ E → IsOpen U → 0 < η →
    (∀ᶠ i in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) U) →
    (∀ K ⊆ U, IsCompact K → ∀ᶠ i in atTop, InjOn (Φ i) K) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
      (fun i => chartMetricFamily (g i) (s i) (Φ i)) →
    (∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
      ∀ p ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤ chartMetricFamily (g i) (s i) (Φ i) (p.1, p.2, v, v)) →
    (∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (u i))
        (Ioo (s i - η) (s i + η) ×ˢ univ) ∧
      ∀ σ ∈ Ioo (s i - η) (s i + η), ∀ x,
        HasDerivAt (fun τ => u i τ x) (sliceLaplacian (g i) σ (u i σ) x) σ) →
    (∀ K ⊆ U, IsCompact K → ∃ B : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Ioo (-η) η,
      ∫⁻ x in Φ i '' K, ENNReal.ofReal (u i (s i + σ) x ^ 2)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i (s i + σ)) ≤ ENNReal.ofReal B) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ U) (fun i p => u i (s i + p.1) (Φ i p.2))

/-- **Child (parabolic interior estimates in charts, conjugate heat equation).** As
`ParabolicInteriorChartBoundStatement`, for a solution of `-∂_t v = Δ v - R v` with a
uniform `L¹` bound on chart images of compact sets (e.g. a conjugate heat kernel
density, of mass at most one). -/
def ParabolicInteriorChartBoundConjugateStatement : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (η : ℝ)
    (v : ∀ i, ℝ → M i → ℝ) (d : ℕ) (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i)
    (U : Set (EuclideanSpace ℝ (Fin d))),
    d = Module.finrank ℝ E → IsOpen U → 0 < η →
    (∀ᶠ i in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) U) →
    (∀ K ⊆ U, IsCompact K → ∀ᶠ i in atTop, InjOn (Φ i) K) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
      (fun i => chartMetricFamily (g i) (s i) (Φ i)) →
    (∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
      ∀ p ∈ Q, ∀ w, lam * ‖w‖ ^ 2 ≤ chartMetricFamily (g i) (s i) (Φ i) (p.1, p.2, w, w)) →
    (∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (v i))
        (Ioo (s i - η) (s i + η) ×ˢ univ) ∧
      ∀ σ ∈ Ioo (s i - η) (s i + η), ∀ x,
        HasDerivAt (fun τ => v i τ x)
          (-sliceLaplacian (g i) σ (v i σ) x + metricScalarAt (g i σ) x * v i σ x) σ) →
    (∀ K ⊆ U, IsCompact K → ∃ B : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Ioo (-η) η,
      ∫⁻ x in Φ i '' K, ENNReal.ofReal |v i (s i + σ) x|
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i (s i + σ)) ≤ ENNReal.ofReal B) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ U) (fun i p => v i (s i + p.1) (Φ i p.2))

end RicciFlow.Analysis.Heat.ParabolicInterior
