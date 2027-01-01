/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.NoncompactGradientEnergy
import RicciFlow.Geometry.Operator.Cutoff.EuclideanCompactProduct

/-! # Gradient-energy balance on a Euclidean product with a compact factor -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
variable {V F K N : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace (V × N) := borel (V × N)
private local instance : BorelSpace (V × N) := ⟨rfl⟩

/-- On the canonical Euclidean product with a compact factor, finite uniformly
bounded gradient energies imply the exact noncompact energy balance. The
cutoffs and their uniform metric bounds are constructed internally. -/
theorem integrable_hessian_and_gradient_energy_balance_euclidean_compact_product
    (h : ℝ → SmoothRiemannianMetric J N) :
    let g := fun t => (euclideanMetric (E := V)).prod (h t)
    ∀ (q : SmoothRiemannianMetric (𝓘(ℝ, V).prod J) (V × N))
    {U : Set ℝ} (_ : IsOpen U)
    (_ : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, V).prod J))
      ((𝓘(ℝ, V).prod J).prod 𝓘(ℝ, (V × F) →L[ℝ] (V × F) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × (V × N) => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace ((V × F) →L[ℝ] (V × F) →L[ℝ] ℝ)
        (fun x => TangentSpace (𝓘(ℝ, V).prod J) x →L[ℝ]
          TangentSpace (𝓘(ℝ, V).prod J) x →L[ℝ] ℝ))) (U ×ˢ univ))
    (k u : ℝ → (V × N) → ℝ)
    (_ : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, V).prod J)) 𝓘(ℝ) ∞ (Function.uncurry k) (U ×ˢ univ))
    (_ : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, V).prod J)) 𝓘(ℝ) ∞ (Function.uncurry u) (U ×ˢ univ))
    (_ : ∀ t ∈ U, ∀ y : (V × N), HasDerivAt (fun r => k r y)
      (-laplacian (LeviCivita (g t)) (g t) (k t) y -
        (1 / 2) * traceTimeDerivMetric (𝓘(ℝ, V).prod J) g t y * k t y) t)
    (_ : ∀ t ∈ U, ∀ y : (V × N), HasDerivAt (fun r => u r y)
      (laplacian (LeviCivita (g t)) (g t) (u t) y) t)
    (_ : ∀ t ∈ U, ∀ (x : (V × N)) (X Y : TangentSpace (𝓘(ℝ, V).prod J) x),
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * metricRicciAt (g t) x (vec2 X Y)) t)
    (_ : ∀ t ∈ U, ∀ x, 0 ≤ k t x)
    {a b : ℝ} (_ : a ≤ b) (_ : Icc a b ⊆ U)
    (_ : ∀ t ∈ Icc a b, Integrable
      (fun x => normGradSqFun (g t) (u t) x * k t x) (riemannianMeasureFamily g t))
    {L : ℝ} (_ : ∀ t ∈ Icc a b,
      (∫ x, normGradSqFun (g t) (u t) x * k t x ∂riemannianMeasureFamily g t) ≤ L),
    let H := fun p : ℝ × (V × N) =>
      normSq0S (g p.1) p.2 2 (hessTensorAt (g p.1) (u p.1) p.2) * k p.1 p.2
    let μ := riemannianSpacetimeMeasure q g a b
    Integrable H μ ∧
      (∫ x, normGradSqFun (g b) (u b) x * k b x ∂riemannianMeasureFamily g b) +
        2 * (∫ p, H p ∂μ) =
      ∫ x, normGradSqFun (g a) (u a) x * k a x ∂riemannianMeasureFamily g a := by
  intro g q U hU hg k u hk hu hheat hforward hgdot hk0 a b hab hKU hEi L hEL
  obtain ⟨C, D, hC, hD, χ, hs, h01, hgrad, hlap, he⟩ :=
    RicciFlow.Geometry.Operator.exists_euclidean_compact_product_cutoffs (V := V) (J := J) (N := N)
  have hlim (x : V × N) : Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    have heq : ∀ᶠ n in atTop, χ n x = 1 :=
      (he {x} isCompact_singleton).mono (fun n hn => (hn x (mem_singleton x)).self_of_nhds)
    exact tendsto_const_nhds.congr' (heq.mono fun _ hn => hn.symm)
  exact integrable_hessian_and_gradient_energy_balance_of_cutoffs q g hU hg k u hk hu
    hheat hforward hgdot hk0 hab hKU χ hs h01 hlim hC hD
    (fun n t _ x => hgrad (h t) n x) (fun n t _ x => hlap (h t) n x) hEi hEL
end DifferentialGeometry.Analysis.Parabolic
