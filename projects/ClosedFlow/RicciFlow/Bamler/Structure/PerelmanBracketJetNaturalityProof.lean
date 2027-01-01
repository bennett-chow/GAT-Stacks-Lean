/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PerelmanBracketChartC2TendstoProof

/-! # (c1) Naturality of the Perelman bracket in a local parametrization, split

`PerelmanBracketJetNaturalityStatement` (`PerelmanBracketChartC2TendstoProof.lean:118`, generic
Riemannian geometry) is closed here (`perelmanBracketJetNaturality_of_children`) by unfolding
`perelmanDifferentialBracket` and `bracketJet`, over

* (n1) `PerelmanJetNormGradSqStatement`: `|∇f|²_g (φ y₀) = g^{ij} ∂ᵢ(f ∘ φ) ∂ⱼ(f ∘ φ)` for the
  pulled back coefficients `gᵢⱼ = g(dφ eᵢ, dφ eⱼ)` at `y₀`;
* (n2) `PerelmanJetLaplacianStatement`: `Δ_g f (φ y₀) = g^{ij}(∂ᵢ∂ⱼ(f ∘ φ) - Γᵏᵢⱼ ∂ₖ(f ∘ φ))`
  with `Γ = jetChristoffel` of the same `2`-jet;
* (n3) the scalar curvature part, which is the proved
  `ChartScalar.metricScalarAt_eq_scalarJet`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- **(n1) Gradient norm in a local parametrization** (generic linear algebra).
With `φ : ℝ^d → M` smooth with injective differential on an open `U ∋ y₀`, `dim M = d`, and `f`
smooth at `φ y₀`: `|∇f|²_g (φ y₀) = ∑ᵢⱼ G⁻¹ᵢⱼ ∂ᵢ(f ∘ φ)(y₀) ∂ⱼ(f ∘ φ)(y₀)`, where
`Gᵢⱼ = g(dφ eᵢ, dφ eⱼ)` at `y₀` (the value of the coefficient `2`-jet).

*Why true.* `A := dφ(y₀) : ℝ^d → T_{φ y₀}M` is injective between spaces of the same dimension,
hence bijective. Write `∇f = ∑ᵢ cᵢ A eᵢ`. Then `∂ⱼ(f ∘ φ) = df(A eⱼ) = g(∇f, A eⱼ) = ∑ᵢ cᵢ Gᵢⱼ`
(chain rule, `mfderiv_comp`), so `c = G⁻¹ ∂(f ∘ φ)` (`G` symmetric invertible), and
`|∇f|² = df(∇f) = ∑ᵢ cᵢ ∂ᵢ(f ∘ φ)`.
*Model:* `φ = id`, `M = ℝ^d` Euclidean: both sides are `∑ᵢ (∂ᵢf)²`.
*Size:* 60–100 lines. -/
def PerelmanJetNormGradSqStatement.{v, w} : Prop :=
  ∀ {d : ℕ} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d)))
    (y₀ : EuclideanSpace ℝ (Fin d)),
    d = Module.finrank ℝ E → IsOpen U → y₀ ∈ U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ φ U →
    (∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) φ y)) →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f (φ y₀) →
    normGradSqFun g f (φ y₀) =
      ∑ i, ∑ j, (Matrix.of
          (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients g φ)) y₀).1)⁻¹ i j *
        (jet2 (f ∘ φ) y₀).2.1 (chartModelBasis (EuclideanSpace ℝ (Fin d)) i) *
        (jet2 (f ∘ φ) y₀).2.1 (chartModelBasis (EuclideanSpace ℝ (Fin d)) j)

/-- **(n2) Laplacian in a local parametrization** (generic).
With `φ`, `U`, `y₀`, `f` as in (n1): `Δ_g f (φ y₀) = ∑ᵢⱼ G⁻¹ᵢⱼ (∂ᵢ∂ⱼ(f ∘ φ) - ∑ₖ Γᵏᵢⱼ ∂ₖ(f ∘ φ))`
at `y₀`, where `G` and `Γ = jetChristoffel` come from the `2`-jet at `y₀` of the coefficients
`z ↦ (g(dφ eᵢ, dφ eⱼ))ᵢⱼ`, and `Δ = laplacian (LeviCivita g) g` (trace of `∇ grad f`).

*Why true.* On `W := U` (an open subset of `ℝ^d`), `Ψ := φ|W` is a local diffeomorphism
(`isLocalDiffeomorph_of_injective_mfderiv`) and an isometry `(W, localPullMetric g Ψ) → (M, g)`;
`Δ` is natural (`laplacian_localPull_of_contMDiffOn`), and in the identity chart of `W` the Gram
field is the coefficient field (as in `metricScalarAt_eq_scalarJet`), so the chart Hessian trace
formula (`laplacian_eq_chart_hessian_trace`, `chartHessianTensor`) at the chart centre gives the
right side, the chart Christoffel symbols being `jetChristoffel` of the Gram `2`-jet.
*Implementation gaps.* The library naturality and chart lemmas take `f` smooth on an open set
(or globally) and `SigmaCompactSpace` for both manifolds; here `f` is only `C^∞` at `φ y₀` (so
`C²` near it) and `M` is not assumed σ-compact. Both are inessential: `Δf(x)` is
`tr ∇(grad f)(x)`, which only uses `grad f` near `x` and its derivative at `x`.
*Model:* `φ = id`, `M = ℝ^d` Euclidean: `Γ = 0`, `Δ = ∑ ∂ᵢ²` on both sides.
*Size:* 150–250 lines; next split: (n2a) `C²`-at-a-point naturality of `Δ` under a local
isometry, (n2b) chart formula at the centre of the identity chart of an open `W ⊆ ℝ^d`. -/
def PerelmanJetLaplacianStatement.{v, w} : Prop :=
  ∀ {d : ℕ} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d)))
    (y₀ : EuclideanSpace ℝ (Fin d)),
    d = Module.finrank ℝ E → IsOpen U → y₀ ∈ U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ φ U →
    (∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) φ y)) →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f (φ y₀) →
    laplacian (LeviCivita g) g f (φ y₀) =
      ∑ i, ∑ j, (Matrix.of
          (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients g φ)) y₀).1)⁻¹ i j *
        ((jet2 (f ∘ φ) y₀).2.2 (chartModelBasis (EuclideanSpace ℝ (Fin d)) i)
            (chartModelBasis (EuclideanSpace ℝ (Fin d)) j) -
          ∑ k, DifferentialGeometry.Analysis.jetChristoffel
              (chartModelBasis (EuclideanSpace ℝ (Fin d)))
              (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients g φ)) y₀) i j k *
            (jet2 (f ∘ φ) y₀).2.1 (chartModelBasis (EuclideanSpace ℝ (Fin d)) k))

/-- **(c1) `PerelmanBracketJetNaturalityStatement`** over (n1) and (n2); the scalar curvature
part is `ChartScalar.metricScalarAt_eq_scalarJet`. -/
theorem perelmanBracketJetNaturality_of_children.{v, w}
    (hn1 : PerelmanJetNormGradSqStatement.{v, w}) (hn2 : PerelmanJetLaplacianStatement.{v, w}) :
    PerelmanBracketJetNaturalityStatement.{v, w} := by
  intro d E _ _ _ M _ _ _ _ g f τ φ U y₀ hd hU hy₀ hφ hinj hf
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have h1 := hn1 g f φ U y₀ hd hU hy₀ hφ hinj hf
  have h2 := hn2 g f φ U y₀ hd hU hy₀ hφ hinj hf
  have h3 := ChartScalar.metricScalarAt_eq_scalarJet g hU hφ hinj hdim hy₀
  unfold perelmanDifferentialBracket bracketJet
  rw [h1, h2, h3]
  rfl

end RicciFlow.Bamler.Structure
