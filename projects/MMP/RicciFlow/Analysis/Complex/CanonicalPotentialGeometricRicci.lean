/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.SecondDerivative.Equiv
import RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
import RicciFlow.Analysis.Complex.CanonicalKahlerRicciCompatibility
import RicciFlow.Analysis.Complex.CanonicalPotentialTimeEvolution
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import RicciFlow.Geometry.Integration.RicciFlow

/-!
# From the potential equation to the real Ricci flow

On a complex manifold with its canonical complex structure `J`, let `h` be a Kähler form with
metric `gh`, `F` a positive density with `log F` smooth, `Ω = F hⁿ`, and let
`ω s = α s + ddᶜ (φ s)` be closed forms with metrics `g s`, `g(U, W) = ω(U, JW)`. If
`∂_s α = χ = −2ρ(Ω)`, `ρ(Ω) = ρ(gh) − ddᶜ log F`, and `∂_s φ = v = 2 log (ωⁿ / Ω)`, then

`∂_s g_s = −2 Ric(g_s)` on `(0, T]`, within `[0, T]`,

with `Ric` the Ricci tensor of the Levi-Civita connection (`DifferentialGeometry.ricciTensor`)
and `ddᶜ = i∂∂̄` (the related development). The file contains the eight contracts G1–G8 of the family,
eight correspondences, the consumers with their hypotheses, the produced models, and the
proofs of all of them.

## Main results

* `FCapacityPotentialRicciFlowProof.formMetricContract` (G1): the metric of a positive real
  `(1,1)`-form is compatible with it, Hermitian, and Kähler when the form is closed.
* `kahlerRicciTraceContract` (G2): `Ric(JU, W) = ½ tr (J ∘ R(U, W))` for a Kähler metric.
* `leviCivitaDifferenceTraceContract` (G3): the trace of `Z ↦ ∇ᵍ_U Z − ∇^q_U Z` is the
  derivative of the logarithm of the pointwise density of `g` relative to `q`.
* `formVolumeDensityContract` (G4): that density, for the metrics of two forms, is
  `volumeRatio ω h`. It is pointwise; no partition of unity is used.
* `ricciFormAt_eq_hessian`: in the preferred chart at a point the Ricci form of a Kähler
  metric is `(D²L(u, iw) − D²L(w, iu)) / 2`, `L` the logarithm of the chart density.
* `kahlerRelativeRicciContract` (G5): `ρ(g) − ρ(gh) = −ddᶜ log (volumeRatio ω h)`.
* `metricTimeDerivativeContract` (G6), `potentialRicciFlowContract` (G7),
  `potentialScalarEvolutionContract` (G8): `∂_s g = (χ + ddᶜ v)(·, J·)`, `∂_s g = −2 Ric`,
  `∂_s v = −2 R`.
* `geometricCorrespondences`: existence and uniqueness of the metrics, `R = 2 tr_ω ρ`, the
  volume density of the potential equation, the pinned `riemannianVolumeDensity` (under its
  own sigma-compactness hypothesis), and the order of arguments of the difference tensor.
* `geometricGate`: the whole family with its produced models: the flat metric of `Model n`
  (`g₀ = 2 ⟪·,·⟫`, `Ric = 0`) under a moving background, the quartic metric of `Model 1`
  (`Ric = −4 (1 + 4‖z‖²)⁻² g₀`, value `−8` on the unit vector at the origin), the homothetic
  round family of the plane (`Ric(g_τ) = g_r`, values `4` and `−8`), complex dimension zero
  and the empty carrier.
* `flatProduced_ricciFlow`, `roundFamily_ricciTensor`, `roundFamily_ricciFlow`,
  `roundFamily_values`, `roundFamily_values_quarter`: the consumers applied to the proved
  contracts and the proved hypotheses, without premises.

## Scope

The reference volume is `F hⁿ` for a Kähler form `h`; a general volume form and its Ricci
form are not treated here. The complex model is arbitrary; the universes of the model and of
the manifold are independent; no compactness, completeness, positive dimension or
nonemptiness is assumed. `T2Space` is assumed where the pinned Ricci tensor requires it.
Nothing is asserted about singular currents or about limits of the flow.

## Implementation notes

The file has fifteen parts, each in its own anonymous section. Parts 1 to 3 are the
statements, parts 4 to 15 the proofs. Curvature convention: `riemannOp ∇ x X Y Z =
∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_[X,Y] Z` and `ricciTensor g x v w = tr (X ↦ R(X, v) w)`. G2 uses the
first Bianchi identity and G3 the smoothness of the inverse trivialization; both are private
lemmas of `DifferentialGeometry`, reached with `open private`. G5 is proved through the chart
formula for the Ricci tensor: for a Kähler metric the Christoffel symbols of a preferred chart
are complex linear in the second argument at every point of the chart, so the antisymmetrized
chart Ricci tensor reduces to the Hessian of the logarithmic chart density.
-/

/-! ## Part 1: The definitions and the eight contracts -/

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation

namespace FCapacityPotentialRicciFlow

universe uE uN

/-! ## 1. Definitions -/

section Definitions

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

/-- The Riemannian metric of a positive real `(1,1)`-form: `g(U, W) = ω(U, JW)`, so that
`ω(U, W) = g(JU, W)`. It is the production `metricOfPositiveReal11Form` for the canonical
complex structure. -/
def formMetric (ω₁ : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 ω₁)
    (hpos : ∀ x, PosAt ω₁ x) : SmoothRiemannianMetric 𝓘(ℝ, E) N :=
  metricOfPositiveReal11Form (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) ω₁
    ComplexManifold.canonicalRealTangentJ_sq h11 hpos

/-- A metric and a two-form are compatible: `g(U, W) = ω(U, JW)` at every point. -/
def MetricOfForm (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (ω₁ : DifferentialForm 𝓘(ℝ, E) N 2) : Prop :=
  ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
    g.inner x u w =
      ω₁ x ![u, ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x w]

/-- The Ricci form of a metric on vectors: `ρ(U, W) = Ric(JU, W)`. -/
def ricciFormAt [T2Space N] (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  ricciTensor g x (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x u) w

/-- The pointwise density of the Riemannian volume of `g` relative to `q`: the ratio of the
two chart densities in the preferred chart at the point. No partition of unity and no
global hypothesis enter; the value in any other chart containing the point is the same
(pinned `chartDensity_div_eq`, which omits `T2Space` and `SigmaCompactSpace`). -/
def metricDensityRatio (q g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) : ℝ :=
  Integral.Measure.chartDensity g x x / Integral.Measure.chartDensity q x x

end Definitions

/-! ## 2. Static leaves -/

/-- G1 (the metric of a form). `formMetric` is compatible with its form, is Hermitian, has
the form as its canonical fundamental form, and is Kähler when the form is closed. -/
def FormMetricContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (ω₁ : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 ω₁) (hpos : ∀ x, PosAt ω₁ x),
      MetricOfForm (formMetric ω₁ h11 hpos) ω₁ ∧
      CanonicalKahler.Hermitian (formMetric ω₁ h11 hpos) ∧
      ComplexManifold.canonicalFundamentalForm (formMetric ω₁ h11 hpos) = ω₁ ∧
      (DifferentialForm.exteriorDerivative ω₁ = 0 →
        DifferentialForm.exteriorDerivative
          (ComplexManifold.canonicalFundamentalForm (formMetric ω₁ h11 hpos)) = 0)

/-- G2 (the Ricci form as a trace). For a Kähler metric, `Ric(JU, W)` is half the trace of
`J ∘ R(U, W)`, with `R(U, W)` the curvature endomorphism of the Levi-Civita connection. -/
def KahlerRicciTraceContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) N), CanonicalKahler.Hermitian g →
      DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
      ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        ricciFormAt g x u w =
          (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
            ((J x : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) ∘ₗ
              (riemannOp (LeviCivita g) x u w :
                TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x))

/-- G3 (the trace of the difference of two Levi-Civita connections). On any real manifold,
for metrics `g` and `q`, the trace of `Z ↦ ∇ᵍ_U Z − ∇^q_U Z` is the derivative in the
direction `U` of the logarithm of the pointwise volume density of `g` relative to `q`.

Order of arguments: Mathlib's `CovariantDerivative.difference cov cov' x` takes the FIBER
VALUE first and the direction second, `difference x (σ x) u = ∇_u σ − ∇'_u σ`. So
`Z ↦ ∇ᵍ_U Z − ∇^q_U Z` is `(difference x).flip U`, which is what is traced here. The partial
application `difference x U` is `Z ↦ ∇ᵍ_Z U − ∇^q_Z U`; the two agree because both
connections are torsion-free (`LeviCivitaDifferenceOrderContract`). -/
def LeviCivitaDifferenceTraceContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (g q : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) (u : TangentSpace 𝓘(ℝ, E) x),
      LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
          (((CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x).flip u :
            TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
            TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y : N => Real.log (metricDensityRatio q g y)) x u

/-- G4 (physical volume). The pointwise density of the Riemannian volume of the metric of
`ω` relative to the metric of `h` is `volumeRatio ω h = ωⁿ / hⁿ`. -/
def FormVolumeDensityContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (g gh : SmoothRiemannianMetric 𝓘(ℝ, E) N) (ω₁ h : DifferentialForm 𝓘(ℝ, E) N 2),
      MetricOfForm g ω₁ → MetricOfForm gh h →
      ∀ x : N, metricDensityRatio gh g x = volumeRatio ω₁ h x

/-- G5 (the relative Kähler Ricci formula). For Kähler metrics `g`, `gh` of closed forms
`ω`, `h` on the same complex manifold, and `f = log (volumeRatio ω h)`,
`ρ_g − ρ_gh = −ddᶜ f` on every pair of tangent vectors. -/
def KahlerRelativeRicciContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (g gh : SmoothRiemannianMetric 𝓘(ℝ, E) N) (ω₁ h : DifferentialForm 𝓘(ℝ, E) N 2)
      (f : N → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f),
      MetricOfForm g ω₁ → MetricOfForm gh h →
      DifferentialForm.exteriorDerivative ω₁ = 0 → DifferentialForm.exteriorDerivative h = 0 →
      (∀ x, f x = Real.log (volumeRatio ω₁ h x)) →
      ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        ricciFormAt g x u w - ricciFormAt gh x u w = -(manifoldDdc J f hf x ![u, w])

/-! ## 3. The flow

Common data of G6–G8: the reference form `h` with its metric `gh` and the positive density
`F`; the family `α` with `∂_s α = χ`; the potentials `φ`, jointly smooth on the closed slab,
with `∂_s φ = v`; and a family of metrics `g s` with `g_s(U, W) = ω_s(U, JW)` on the slab,
`ω_s = α s + ddᶜ (φ s)`. -/

/-- G6 (the time derivative of the metric). `∂_s g_s (U, W) = (χ + ddᶜ v)(U, JW)` on
`(0, T]`, within `Icc 0 T`. No equation and no curvature is involved. -/
def MetricTimeDerivativeContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (χ : DifferentialForm 𝓘(ℝ, E) N 2) (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ))
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ),
      0 < T →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : N) (u u' : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => α s x ![u, u']) (χ x ![u, u']) (Icc (0 : ℝ) T) τ) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x) (v τ x) (Icc (0 : ℝ) T) τ) →
      (∀ s ∈ Icc (0 : ℝ) T, MetricOfForm (g s) (α s + manifoldDdc J (φ s) (hφ s))) →
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => (g s).inner x u w)
          ((χ + manifoldDdc J (v τ) (hv τ)) x ![u, J x w]) (Icc (0 : ℝ) T) τ

/-- G7 (the real Ricci flow). With the gauge `χ = −2ρ(Ω)`, `Ω = F hⁿ`, closed forms and the
potential equation, the metrics of `ω_s` satisfy `∂_s g_s = −2 Ric(g_s)` on `(0, T]`, within
`Icc 0 T`: the left derivative at `T`. The conclusion is the pointwise Ricci flow equation
of the pinned library. -/
def PotentialRicciFlowContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h χ : DifferentialForm 𝓘(ℝ, E) N 2) (gh : SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (F : N → ℝ) (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F x)))
      (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ))
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ),
      0 < T →
      -- the reference: a Kähler form with its metric, and a positive density
      MetricOfForm gh h → DifferentialForm.exteriorDerivative h = 0 → (∀ x, 0 < F x) →
      -- the gauge `χ = −2ρ(Ω)` for `Ω = F hⁿ`
      (∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        χ x ![u, w] = -2 * (ricciFormAt gh x u w -
          manifoldDdc J (fun y : N => Real.log (F y)) hLF x ![u, w])) →
      -- `∂_s α = χ`, closed forms
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : N) (u u' : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => α s x ![u, u']) (χ x ![u, u']) (Icc (0 : ℝ) T) τ) →
      (∀ s ∈ Icc (0 : ℝ) T, DifferentialForm.exteriorDerivative (α s) = 0) →
      -- the potentials
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x) (v τ x) (Icc (0 : ℝ) T) τ) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        v τ x = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) h x / F x)) →
      -- the metrics of `ω_s`
      (∀ s ∈ Icc (0 : ℝ) T, MetricOfForm (g s) (α s + manifoldDdc J (φ s) (hφ s))) →
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => (g s).inner x u w)
          (-2 * ricciTensor (g τ) x u w) (Icc (0 : ℝ) T) τ

/-- G8 (the scalar identity). Under the hypotheses of G7, `∂_s v = −2 R(g_s)` on `(0, T]`,
with `R` the Riemannian scalar curvature (`R = 2 tr_ω ρ`). Equivalently the logarithm of the
volume density decreases at the rate `R`. -/
def PotentialScalarEvolutionContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h χ : DifferentialForm 𝓘(ℝ, E) N 2) (gh : SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (F : N → ℝ) (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F x)))
      (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ))
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ),
      0 < T →
      MetricOfForm gh h → DifferentialForm.exteriorDerivative h = 0 → (∀ x, 0 < F x) →
      (∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        χ x ![u, w] = -2 * (ricciFormAt gh x u w -
          manifoldDdc J (fun y : N => Real.log (F y)) hLF x ![u, w])) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : N) (u u' : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => α s x ![u, u']) (χ x ![u, u']) (Icc (0 : ℝ) T) τ) →
      (∀ s ∈ Icc (0 : ℝ) T, DifferentialForm.exteriorDerivative (α s) = 0) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x) (v τ x) (Icc (0 : ℝ) T) τ) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        v τ x = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) h x / F x)) →
      (∀ s ∈ Icc (0 : ℝ) T, MetricOfForm (g s) (α s + manifoldDdc J (φ s) (hφ s))) →
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x : N,
        HasDerivWithinAt (fun s : ℝ => v s x) (-2 * metricScalarAt (g τ) x)
          (Icc (0 : ℝ) T) τ

end FCapacityPotentialRicciFlow

end

/-! ## Part 2: The family and the eight correspondences -/

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow

namespace FCapacityPotentialRicciFlowNative

universe uE uN

/-! ## 1. The whole family -/

/-- The eight contracts. -/
def GeometricContracts : Prop :=
  FormMetricContract.{uE, uN} ∧ KahlerRicciTraceContract.{uE, uN} ∧
  LeviCivitaDifferenceTraceContract.{uE, uN} ∧ FormVolumeDensityContract.{uE, uN} ∧
  KahlerRelativeRicciContract.{uE, uN} ∧ MetricTimeDerivativeContract.{uE, uN} ∧
  PotentialRicciFlowContract.{uE, uN} ∧ PotentialScalarEvolutionContract.{uE, uN}

/-! ## 2. Correspondences -/

/-- A family of metrics for the forms exists: if `ω s` is a positive real `(1,1)`-form for
every `s` of the slab, there is a family `g` with `g_s(U, W) = ω_s(U, JW)` there. So the
metric family of G6–G8 is not an extra assumption. -/
def MetricFamilyExistsContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (ω₁ : ℝ → DifferentialForm 𝓘(ℝ, E) N 2) (T : ℝ), 0 ≤ T →
      (∀ s ∈ Icc (0 : ℝ) T, IsReal11 (ω₁ s)) → (∀ s ∈ Icc (0 : ℝ) T, ∀ x, PosAt (ω₁ s) x) →
      ∃ g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N, ∀ s ∈ Icc (0 : ℝ) T, MetricOfForm (g s) (ω₁ s)

/-- Conversely a form with a compatible metric is a positive real `(1,1)`-form, and the
metric is determined by the form. -/
def MetricOfFormContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (g g' : SmoothRiemannianMetric 𝓘(ℝ, E) N) (ω₁ : DifferentialForm 𝓘(ℝ, E) N 2),
      MetricOfForm g ω₁ →
      (IsReal11 ω₁ ∧ (∀ x, PosAt ω₁ x) ∧ CanonicalKahler.Hermitian g ∧
        ComplexManifold.canonicalFundamentalForm g = ω₁) ∧
      (MetricOfForm g' ω₁ → ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        g'.inner x u w = g.inner x u w)

/-- The Ricci form of a Kähler metric is invariant under `J`, and the relative trace of a
two-form that equals `c` times the Ricci form at a point is `c` times half the Riemannian
scalar curvature: `R = 2 tr_ω ρ`. -/
def RicciFormTraceContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (ω₁ γ : DifferentialForm 𝓘(ℝ, E) N 2),
      MetricOfForm g ω₁ → DifferentialForm.exteriorDerivative ω₁ = 0 →
      (∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        ricciFormAt g x (J x u) (J x w) = ricciFormAt g x u w) ∧
      ∀ (x : N) (c : ℝ),
        (∀ u w : TangentSpace 𝓘(ℝ, E) x, γ x ![u, w] = c * ricciFormAt g x u w) →
        relTrace ω₁ γ x = c * metricScalarAt g x / 2

/-- Along the potential flow, at interior times, the pointwise volume density of `g_s`
relative to the reference metric decreases at the rate `R`. It is obtained from G8 and G4.
On the sigma-compact scope this is the conclusion of the accepted volume evolution theorem
(`hasDerivAt_riemannianVolumeDensity_of_isSolutionOn`, production
`RicciFlow/Geometry/Integration/RicciFlow.lean`); see the transfer contract below.
The accepted theorem itself needs the record `IsSolutionOn`, whose regularity fields this
family does not produce: that adapter is missing, is described in `the project notes` §4, and is
neither stated nor proved here. Only the pointwise equation on `Ioo 0 T` is concluded; no
equation at time `0` and no closed-slab regularity of the metrics is asserted. -/
def PotentialVolumeDensityContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h : DifferentialForm 𝓘(ℝ, E) N 2) (gh : SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2) (F : N → ℝ)
      (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ),
      0 < T → MetricOfForm gh h → (∀ x, 0 < F x) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        v τ x = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) h x / F x)) →
      (∀ s ∈ Icc (0 : ℝ) T, MetricOfForm (g s) (α s + manifoldDdc J (φ s) (hφ s))) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x : N,
        HasDerivWithinAt (fun s : ℝ => v s x) (-2 * metricScalarAt (g τ) x)
          (Icc (0 : ℝ) T) τ) →
      ∀ τ ∈ Ioo (0 : ℝ) T, ∀ x : N,
        HasDerivAt (fun s : ℝ => metricDensityRatio gh (g s) x)
          (-metricScalarAt (g τ) x * metricDensityRatio gh (g τ) x) τ

/-- Transfer to the pinned partition-of-unity density, on its own scope. With
`SigmaCompactSpace`, a time derivative of the pointwise density of a family of metrics at a
point is a time derivative of the pinned density, with the same value, and conversely. It
follows from C1b. With `PotentialVolumeDensityContract` it gives the conclusion of the
accepted volume-evolution theorem in the form in which that theorem states it. -/
def VolumeDensityDerivativeTransferContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (gh : SmoothRiemannianMetric 𝓘(ℝ, E) N) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (τ c : ℝ) (x : N),
      HasDerivAt (fun s : ℝ => metricDensityRatio gh (g s) x) c τ ↔
        HasDerivAt (fun s : ℝ => Integral.Measure.riemannianVolumeDensity gh (g s) x) c τ

/-- C1a (the pointwise density is chart-independent, positive and smooth). In every chart
`chartAt E x₀` whose source contains `x`, `metricDensityRatio q g x` is the ratio of the two
chart densities of that chart; it is positive; and it is a smooth function of the point (near
each point it equals a fixed-chart ratio of smooth positive functions). No `T2Space`, no
`SigmaCompactSpace`. -/
def MetricDensityRatioContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (q g : SmoothRiemannianMetric 𝓘(ℝ, E) N),
      (∀ (x₀ x : N), x ∈ (chartAt E x₀).source →
        metricDensityRatio q g x =
          Integral.Measure.chartDensity g x₀ x / Integral.Measure.chartDensity q x₀ x) ∧
      (∀ x : N, 0 < metricDensityRatio q g x) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (metricDensityRatio q g)

/-- C1b (comparison with the pinned density). Under the hypotheses of the pinned definition,
`T2Space` and `SigmaCompactSpace`, the partition-of-unity density
`Integral.Measure.riemannianVolumeDensity` is the pointwise density. So on that scope every
statement of this family about `metricDensityRatio` is a statement about the pinned density,
and the accepted volume-evolution interface applies there. Sigma-compactness is a hypothesis
of THIS comparison only: it does not follow from the complex manifold structure (an
uncountable disjoint union of complex lines is a complex manifold and is not
sigma-compact). -/
def MetricDensityRatioPOUContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (q g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N),
      Integral.Measure.riemannianVolumeDensity q g x = metricDensityRatio q g x

/-- C1c (the order of the arguments of the difference tensor). For two Levi-Civita
connections the difference tensor is symmetric, because both are torsion-free:
`∇ᵍ_U Z − ∇^q_U Z = ∇ᵍ_Z U − ∇^q_Z U`. Hence the trace of G3, taken over the fiber value,
equals the trace of the partial application `difference x U` (the form written in version 1
of this packet). No sign changes. -/
def LeviCivitaDifferenceOrderContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (g q : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N),
      (∀ z u : TangentSpace 𝓘(ℝ, E) x,
        CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x z u =
          CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x u z) ∧
      ∀ u : TangentSpace 𝓘(ℝ, E) x,
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
            ((CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x u :
              TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x)) =
          LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
            (((CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x).flip u :
              TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
              TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x)

/-- The correspondences: the four of version 1 (the last with the pointwise density), the
three of correction C1, and the transfer of time derivatives to the pinned density. -/
def GeometricCorrespondences : Prop :=
  MetricFamilyExistsContract.{uE, uN} ∧ MetricOfFormContract.{uE, uN} ∧
  RicciFormTraceContract.{uE, uN} ∧ PotentialVolumeDensityContract.{uE, uN} ∧
  MetricDensityRatioContract.{uE, uN} ∧ MetricDensityRatioPOUContract.{uE, uN} ∧
  LeviCivitaDifferenceOrderContract.{uE, uN} ∧
  VolumeDensityDerivativeTransferContract.{uE, uN}

/-! ## 3. A deferred relative interface (stated, not used, not a construction)

The statement below is not a hypothesis of G1–G8, of any correspondence or of any consumer,
and it is not part of `GeometricGate`. -/

/-- DEFERRED RELATIVE INTERFACE; not used. It asserts the existence of an assignment `ρ` of a
two-form to every positive real `(1,1)`-form `h` (not assumed closed) with two properties:
the relative change under a positive smooth factor of the volume, and agreement with the
Ricci form of the metric of `h` when `h` is closed.

These two properties do NOT characterize the Ricci form of the volume `hⁿ`. The statement
contains no local formula: it does not say that `ρ h` is `−ddᶜ` of the logarithm of the
chart density of `hⁿ` in a holomorphic chart. On a complex manifold with no global closed
positive form the second property is empty, and adding one fixed smooth two-form to every
`ρ h` preserves the first; so the normalization is not fixed. No global potential and no
global `ddᶜ`-primitive may be inferred from it.

Before any application to an arbitrary reference volume, the actual local formula must be
added: in every canonical holomorphic chart `ρ h = −ddᶜ log (chart density of hⁿ)`, with
the transition identity of chart densities, and that `ρ h` is closed and of type `(1,1)`;
or an equivalent normalized construction. G7 of this family covers `Ω = F hⁿ` with `h`
Kähler only. -/
def VolumeFormRicciRelativeInterface : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∃ ρ : ∀ (h : DifferentialForm 𝓘(ℝ, E) N 2), IsReal11 h → (∀ x, PosAt h x) →
        DifferentialForm 𝓘(ℝ, E) N 2,
      (∀ (h h' : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)
        (h11' : IsReal11 h') (hpos' : ∀ x, PosAt h' x)
        (f : N → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f),
        (∀ x, f x = Real.log (volumeRatio h' h x)) →
        ρ h' h11' hpos' = ρ h h11 hpos - manifoldDdc J f hf) ∧
      (∀ (h : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x),
        DifferentialForm.exteriorDerivative h = 0 →
        ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
          ρ h h11 hpos x ![u, w] = ricciFormAt (formMetric h h11 hpos) x u w)

end FCapacityPotentialRicciFlowNative

end

/-! ## Part 3: The consumers, their hypotheses, the models and the gate -/

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityNineConsumers
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative

namespace FCapacityPotentialRicciFlowConsumers

universe uE uN

/-! ## 1. Flat: moving background, static metric -/

/-- Every hypothesis of G7 at the flat data on `Model n`: `h = h₀ = ddᶜ ‖z‖²` with a
compatible metric `g₀`, `F = exp (−b‖z‖²/2)`, `α s = (1 − bs) • h₀`, `χ = −b • h₀`,
`φ s = bs‖z‖²`, `v s = b‖z‖²`, `g s = g₀`. To be produced; in particular the flatness
`Ric(g₀) = 0`, from which the gauge identity follows. -/
def FlatStaticHypotheses : Prop :=
  ∀ (n : ℕ),
    letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
    ∀ (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2)),
    let h₀ : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2 :=
      manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq
    ∀ (g₀ : SmoothRiemannianMetric 𝓘(ℝ, Model n) (Model n)), MetricOfForm g₀ h₀ →
    ∀ (b T : ℝ), 0 < T →
    let F : Model n → ℝ := fun z => Real.exp (-(b * ‖z‖ ^ 2) / 2)
    let α : ℝ → DifferentialForm 𝓘(ℝ, Model n) (Model n) 2 := fun s => (1 - b * s) • h₀
    let φ : ℝ → Model n → ℝ := fun s z => b * s * ‖z‖ ^ 2
    let v : ℝ → Model n → ℝ := fun _ z => b * ‖z‖ ^ 2
    ∃ (hLF : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => Real.log (F z)))
      (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (v τ)),
      (∀ (z : Model n) (u w : TangentSpace 𝓘(ℝ, Model n) z), ricciTensor g₀ z u w = 0) ∧
      DifferentialForm.exteriorDerivative h₀ = 0 ∧ (∀ z, 0 < F z) ∧
      (∀ (z : Model n) (u w : TangentSpace 𝓘(ℝ, Model n) z),
        ((-b) • h₀) z ![u, w] = -2 * (ricciFormAt g₀ z u w -
          manifoldDdc J (fun y : Model n => Real.log (F y)) hLF z ![u, w])) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (z : Model n) (u u' : TangentSpace 𝓘(ℝ, Model n) z),
        HasDerivWithinAt (fun s : ℝ => α s z ![u, u']) (((-b) • h₀) z ![u, u'])
          (Icc (0 : ℝ) T) τ) ∧
      (∀ s ∈ Icc (0 : ℝ) T, DifferentialForm.exteriorDerivative (α s) = 0) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Model n => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ z,
        HasDerivWithinAt (fun s : ℝ => φ s z) (v τ z) (Icc (0 : ℝ) T) τ) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ z,
        v τ z = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) h₀ z / F z)) ∧
      (∀ s ∈ Icc (0 : ℝ) T, MetricOfForm g₀ (α s + manifoldDdc J (φ s) (hφ s)))

/-- Consumer of G7 at the flat data: the literal conclusion for the constant family `g₀`.
With the derivative `0` of a constant it reads `0 = −2 Ric(g₀)`. -/
def FlatStaticConsumer : Prop :=
  PotentialRicciFlowContract.{0, 0} → FlatStaticHypotheses →
  ∀ (n : ℕ),
    letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
    ∀ (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))
      (g₀ : SmoothRiemannianMetric 𝓘(ℝ, Model n) (Model n)),
      MetricOfForm g₀ (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq) →
      ∀ (T : ℝ), 0 < T →
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ (z : Model n) (u w : TangentSpace 𝓘(ℝ, Model n) z),
        HasDerivWithinAt (fun _ : ℝ => g₀.inner z u w) (-2 * ricciTensor g₀ z u w)
          (Icc (0 : ℝ) T) τ

/-! ## 2. A conformal metric on `Model 1` with nonzero Ricci tensor -/

/-- Every hypothesis of G5 on `Model 1` for `ω = h₁ = ddᶜ (‖z‖² + ‖z‖⁴)` and `h = h₀`: both
forms are closed (they are `ddᶜ` of functions), and the logarithm of their volume ratio is
smooth. To be produced. -/
def QuarticPlaneHypotheses : Prop :=
  letI : IsManifold 𝓘(ℝ, Model 1) ∞ (Model 1) := ComplexManifold.realIsManifold
  let J := ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1)
  ∀ (hsq : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => ‖z‖ ^ 2))
    (hρ : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4)),
    let h₀ : DifferentialForm 𝓘(ℝ, Model 1) (Model 1) 2 :=
      manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2) hsq
    let h₁ : DifferentialForm 𝓘(ℝ, Model 1) (Model 1) 2 :=
      manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4) hρ
    DifferentialForm.exteriorDerivative h₀ = 0 ∧ DifferentialForm.exteriorDerivative h₁ = 0 ∧
    ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => Real.log (volumeRatio h₁ h₀ z))

/-- Consumer of G5: the literal relative formula for the metrics `g₁` of `h₁` and `g₀` of
`h₀`. -/
def QuarticPlaneRicciConsumer : Prop :=
  KahlerRelativeRicciContract.{0, 0} →
  (letI : IsManifold 𝓘(ℝ, Model 1) ∞ (Model 1) := ComplexManifold.realIsManifold
   let J := ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1)
   ∀ (hsq : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => ‖z‖ ^ 2))
     (hρ : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4)),
     let h₀ : DifferentialForm 𝓘(ℝ, Model 1) (Model 1) 2 :=
       manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2) hsq
     let h₁ : DifferentialForm 𝓘(ℝ, Model 1) (Model 1) 2 :=
       manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4) hρ
     ∀ (g₀ g₁ : SmoothRiemannianMetric 𝓘(ℝ, Model 1) (Model 1)),
       MetricOfForm g₀ h₀ → MetricOfForm g₁ h₁ →
       DifferentialForm.exteriorDerivative h₀ = 0 → DifferentialForm.exteriorDerivative h₁ = 0 →
       ∀ (hf : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞
           (fun z : Model 1 => Real.log (volumeRatio h₁ h₀ z)))
         (z : Model 1) (u w : TangentSpace 𝓘(ℝ, Model 1) z),
         ricciFormAt g₁ z u w - ricciFormAt g₀ z u w =
           -(manifoldDdc J (fun y : Model 1 => Real.log (volumeRatio h₁ h₀ y)) hf z ![u, w]))

/-- The values, to be calculated: the conformal factor `1 + 4‖z‖²`; `ddᶜ` of its logarithm,
`4 (1 + 4‖z‖²)⁻² h₀`; the flat metric has zero Ricci tensor; hence the actual Ricci tensor
of `g₁`, `−4 (1 + 4‖z‖²)⁻² g₀`, which is nowhere zero for a nonzero vector. -/
def QuarticPlaneRicciEvaluation : Prop :=
  letI : IsManifold 𝓘(ℝ, Model 1) ∞ (Model 1) := ComplexManifold.realIsManifold
  let J := ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1)
  ∀ (hsq : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => ‖z‖ ^ 2))
    (hρ : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4))
    (hl : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Model 1 => Real.log (1 + 4 * ‖z‖ ^ 2))),
    let h₀ : DifferentialForm 𝓘(ℝ, Model 1) (Model 1) 2 :=
      manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2) hsq
    let h₁ : DifferentialForm 𝓘(ℝ, Model 1) (Model 1) 2 :=
      manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4) hρ
    ∀ (g₀ g₁ : SmoothRiemannianMetric 𝓘(ℝ, Model 1) (Model 1)),
      MetricOfForm g₀ h₀ → MetricOfForm g₁ h₁ →
      (∀ z : Model 1, volumeRatio h₁ h₀ z = 1 + 4 * ‖z‖ ^ 2) ∧
      (∀ (z : Model 1) (u w : TangentSpace 𝓘(ℝ, Model 1) z),
        manifoldDdc J (fun y : Model 1 => Real.log (1 + 4 * ‖y‖ ^ 2)) hl z ![u, w] =
          4 / (1 + 4 * ‖z‖ ^ 2) ^ 2 * h₀ z ![u, w]) ∧
      (∀ (z : Model 1) (u w : TangentSpace 𝓘(ℝ, Model 1) z), ricciTensor g₀ z u w = 0) ∧
      (∀ (z : Model 1) (u w : TangentSpace 𝓘(ℝ, Model 1) z),
        ricciTensor g₁ z u w = -(4 / (1 + 4 * ‖z‖ ^ 2) ^ 2) * g₀.inner z u w)

/-! ## 3. A homothetic curved solution: the round metric of the plane -/

/-- The potential of the homothetic family: a primitive of `2 log (1 − 2s)`. -/
def roundPotential (s : ℝ) : ℝ := -((1 - 2 * s) * Real.log (1 - 2 * s)) + (1 - 2 * s) - 1

/-- Every hypothesis of G7 for the round metric `g_r` of the plane `ℂ` (production
`CurvedMapEnergy.roundMetric`), with fundamental form `ω_r`: `h = ω_r`, `F = 1`,
`α s = (1 − 2s) • ω_r`, `χ = (−2) • ω_r`, `φ s = roundPotential s`,
`v s = 2 log (1 − 2s)`, on `[0, T]` with `T < 1/2`. To be produced; the gauge identity is
`Ric(g_r) = g_r`, which production has as `round_ricciSharp`. -/
def RoundHomotheticHypotheses : Prop :=
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ ℂ := ComplexManifold.realIsManifold
  let J := ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := ℂ)
  let gr : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ := CurvedMapEnergy.roundMetric
  let ωr : DifferentialForm 𝓘(ℝ, ℂ) ℂ 2 := ComplexManifold.canonicalFundamentalForm gr
  ∀ (T : ℝ), 0 < T → T < 1 / 2 →
  ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ),
    (∀ s ∈ Icc (0 : ℝ) T, ∀ (z : ℂ) (u w : TangentSpace 𝓘(ℝ, ℂ) z),
      (g s).inner z u w = (1 - 2 * s) * gr.inner z u w) →
    let α : ℝ → DifferentialForm 𝓘(ℝ, ℂ) ℂ 2 := fun s => (1 - 2 * s) • ωr
    let φ : ℝ → ℂ → ℝ := fun s _ => roundPotential s
    let v : ℝ → ℂ → ℝ := fun s _ => 2 * Real.log (1 - 2 * s)
    ∃ (hLF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun _ : ℂ => Real.log (1 : ℝ)))
      (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (v τ)),
      MetricOfForm gr ωr ∧ DifferentialForm.exteriorDerivative ωr = 0 ∧
      (∀ _ : ℂ, (0 : ℝ) < 1) ∧
      (∀ (z : ℂ) (u w : TangentSpace 𝓘(ℝ, ℂ) z),
        ((-2 : ℝ) • ωr) z ![u, w] = -2 * (ricciFormAt gr z u w -
          manifoldDdc J (fun _ : ℂ => Real.log (1 : ℝ)) hLF z ![u, w])) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (z : ℂ) (u u' : TangentSpace 𝓘(ℝ, ℂ) z),
        HasDerivWithinAt (fun s : ℝ => α s z ![u, u']) (((-2 : ℝ) • ωr) z ![u, u'])
          (Icc (0 : ℝ) T) τ) ∧
      (∀ s ∈ Icc (0 : ℝ) T, DifferentialForm.exteriorDerivative (α s) = 0) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × ℂ => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ z,
        HasDerivWithinAt (fun s : ℝ => φ s z) (v τ z) (Icc (0 : ℝ) T) τ) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ z,
        v τ z = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) ωr z / 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) T, MetricOfForm (g s) (α s + manifoldDdc J (φ s) (hφ s)))

/-- Consumer of G7 at the homothetic family, read as a normalization: the left side is the
derivative `−2 g_r` of `(1 − 2s) g_r`, so the Ricci tensor of every `g_τ` is `g_r`. The
factor `2` of `∂_s g = −2 Ric` and the invariance of `Ric` under homothety are both tested;
a normalized flow or a missing factor would give a different right side. -/
def RoundHomotheticConsumer : Prop :=
  PotentialRicciFlowContract.{0, 0} → RoundHomotheticHypotheses →
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ ℂ := ComplexManifold.realIsManifold
  let gr : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ := CurvedMapEnergy.roundMetric
  ∀ (T : ℝ), 0 < T → T < 1 / 2 →
  ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ),
    (∀ s ∈ Icc (0 : ℝ) T, ∀ (z : ℂ) (u w : TangentSpace 𝓘(ℝ, ℂ) z),
      (g s).inner z u w = (1 - 2 * s) * gr.inner z u w) →
    ∀ τ ∈ Ioc (0 : ℝ) T, ∀ (z : ℂ) (u w : TangentSpace 𝓘(ℝ, ℂ) z),
      ricciTensor (g τ) z u w = gr.inner z u w

/-! ## 4. Boundary cases, separate from the consumers above -/

/-- Complex dimension zero, inhabited: on `Model 0` a Riemannian metric exists, every inner
product and every Ricci tensor vanishes, and G7 reads `0 = 0`. -/
def RicciFlowDimensionZeroBoundary : Prop :=
  letI : IsManifold 𝓘(ℝ, Model 0) ∞ (Model 0) := ComplexManifold.realIsManifold
  Nonempty (SmoothRiemannianMetric 𝓘(ℝ, Model 0) (Model 0)) ∧
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, Model 0) (Model 0)) (z : Model 0)
    (u w : TangentSpace 𝓘(ℝ, Model 0) z), g.inner z u w = 0 ∧ ricciTensor g z u w = 0

/-- Empty carrier: every conclusion quantifies over points. Recorded so that it is not
mistaken for a witness; it is `FCapacityNineConsumers.EmptyCarrierBoundary`. -/
def RicciFlowEmptyCarrierBoundary : Prop := EmptyCarrierBoundary

/-! ## 5. Produced models (correction C2)

The consumers of sections 1–3 quantify over a metric AFTER its compatibility with a form is
supplied. By themselves they exhibit no metric. The statements of this section PRODUCE the
metrics (`formMetric` of produced positive real `(1,1)`-forms, and an explicit scaled family
of the round metric), apply the existing predicates to THOSE metrics, and evaluate them on a
nonzero tangent vector. They are conjuncts of `GeometricGate`. Nothing here is an assumed
record: every `∃` is to be proved by exhibiting its witness. -/

/-- The flat model, produced. For every `n` the squared norm of `Model n` is smooth and
`h₀ = ddᶜ ‖z‖²` is a positive real `(1,1)`-form; its actual metric `g₀ = formMetric h₀` is
compatible with it, is twice the real Euclidean inner product, and has zero Ricci tensor. -/
def FlatMetricProducer : Prop :=
  ∀ (n : ℕ),
    letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
    ∃ (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))
      (h11 : IsReal11 (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq))
      (hpos : ∀ z, PosAt (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq) z),
      let h₀ : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2 :=
        manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq
      let g₀ : SmoothRiemannianMetric 𝓘(ℝ, Model n) (Model n) := formMetric h₀ h11 hpos
      MetricOfForm g₀ h₀ ∧
      (∀ z u w : Model n, g₀.inner z u w = 2 * inner ℝ u w) ∧
      (∀ (z : Model n) (u w : TangentSpace 𝓘(ℝ, Model n) z), ricciTensor g₀ z u w = 0)

/-- The flat consumer at the PRODUCED metric: the conclusion of `FlatStaticConsumer` for
`g₀ = formMetric h₀`, whose compatibility is G1 and is not assumed. The proofs `hsq`, `h11`,
`hpos` are inhabited by `FlatMetricProducer`; the metric does not depend on them. -/
def FlatStaticProducedConsumer : Prop :=
  PotentialRicciFlowContract.{0, 0} → FlatStaticHypotheses → FormMetricContract.{0, 0} →
  ∀ (n : ℕ),
    letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
    ∀ (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))
      (h11 : IsReal11 (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq))
      (hpos : ∀ z, PosAt (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq) z),
      let g₀ : SmoothRiemannianMetric 𝓘(ℝ, Model n) (Model n) :=
        formMetric (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq) h11 hpos
      ∀ (T : ℝ), 0 < T →
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ (z : Model n) (u w : TangentSpace 𝓘(ℝ, Model n) z),
        HasDerivWithinAt (fun _ : ℝ => g₀.inner z u w) (-2 * ricciTensor g₀ z u w)
          (Icc (0 : ℝ) T) τ

/-- A nonzero evaluation of the flat metric in complex dimension one: at the origin, on the
unit vector `e`, `g₀(e, e) = 2`. -/
def FlatUnitEvaluation : Prop :=
  letI : IsManifold 𝓘(ℝ, Model 1) ∞ (Model 1) := ComplexManifold.realIsManifold
  let J := ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1)
  ∀ (hsq : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => ‖z‖ ^ 2))
    (h11 : IsReal11 (manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2) hsq))
    (hpos : ∀ z, PosAt (manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2) hsq) z),
    let e : Model 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℂ)
    e ≠ 0 ∧
      (formMetric (manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2) hsq) h11 hpos).inner
        (0 : Model 1) e e = 2

/-- The quartic model on `Model 1`, produced. The two potentials and `log (1 + 4‖z‖²)` are
smooth; `h₀ = ddᶜ ‖z‖²` and `h₁ = ddᶜ (‖z‖² + ‖z‖⁴)` are positive real `(1,1)`-forms; for
their ACTUAL metrics `g₀ = formMetric h₀`, `g₁ = formMetric h₁` the four values of
`QuarticPlaneRicciEvaluation` hold; and on the unit vector `e` at the origin `g₀(e, e) = 2`
and `Ric(g₁)(e, e) = −8`, which is not zero. -/
def QuarticMetricProducer : Prop :=
  letI : IsManifold 𝓘(ℝ, Model 1) ∞ (Model 1) := ComplexManifold.realIsManifold
  let J := ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1)
  ∃ (hsq : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => ‖z‖ ^ 2))
    (hρ : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4))
    (hl : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Model 1 => Real.log (1 + 4 * ‖z‖ ^ 2))),
    let h₀ : DifferentialForm 𝓘(ℝ, Model 1) (Model 1) 2 :=
      manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2) hsq
    let h₁ : DifferentialForm 𝓘(ℝ, Model 1) (Model 1) 2 :=
      manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4) hρ
    ∃ (h011 : IsReal11 h₀) (h0pos : ∀ z, PosAt h₀ z)
      (h111 : IsReal11 h₁) (h1pos : ∀ z, PosAt h₁ z),
      let g₀ : SmoothRiemannianMetric 𝓘(ℝ, Model 1) (Model 1) := formMetric h₀ h011 h0pos
      let g₁ : SmoothRiemannianMetric 𝓘(ℝ, Model 1) (Model 1) := formMetric h₁ h111 h1pos
      let e : Model 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℂ)
      MetricOfForm g₀ h₀ ∧ MetricOfForm g₁ h₁ ∧
      (∀ z : Model 1, volumeRatio h₁ h₀ z = 1 + 4 * ‖z‖ ^ 2) ∧
      (∀ (z : Model 1) (u w : TangentSpace 𝓘(ℝ, Model 1) z),
        manifoldDdc J (fun y : Model 1 => Real.log (1 + 4 * ‖y‖ ^ 2)) hl z ![u, w] =
          4 / (1 + 4 * ‖z‖ ^ 2) ^ 2 * h₀ z ![u, w]) ∧
      (∀ (z : Model 1) (u w : TangentSpace 𝓘(ℝ, Model 1) z), ricciTensor g₀ z u w = 0) ∧
      (∀ (z : Model 1) (u w : TangentSpace 𝓘(ℝ, Model 1) z),
        ricciTensor g₁ z u w = -(4 / (1 + 4 * ‖z‖ ^ 2) ^ 2) * g₀.inner z u w) ∧
      e ≠ 0 ∧ g₀.inner (0 : Model 1) e e = 2 ∧ ricciTensor g₁ (0 : Model 1) e e = -8

/-- The scale of the round family: `1 − 2s` on `[0, T]`, constant outside (clamped). -/
def roundClampedFactor (T s : ℝ) : ℝ := 1 - 2 * max 0 (min s T)

/-- The clamped scale is positive at every time when `T < 1/2`, and is `1 − 2s` on the
slab. -/
def RoundClampedFactorContract : Prop :=
  ∀ T : ℝ, 0 < T → T < 1 / 2 →
    (∀ s : ℝ, 0 < roundClampedFactor T s) ∧
    ∀ s ∈ Icc (0 : ℝ) T, roundClampedFactor T s = 1 - 2 * s

/-- The ACTUAL total family of metrics of the homothetic solution: the round metric of the
plane scaled by the clamped factor (pinned `DifferentialGeometry.scaleMetric`). A definition:
the positivity of the factor is its only input. -/
def roundFamily (T : ℝ) (hc : ∀ s : ℝ, 0 < roundClampedFactor T s) (s : ℝ) :
    SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ :=
  scaleMetric (roundClampedFactor T s) (hc s) CurvedMapEnergy.roundMetric

/-- The round family, produced: for every `0 < T < 1/2` the family `roundFamily T` exists
(its factor is positive), has inner product `(1 − 2s) g_r` on the slab, and the round metric
is `4` on the unit vector at the origin. -/
def RoundFamilyProducer : Prop :=
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ ℂ := ComplexManifold.realIsManifold
  let gr : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ := CurvedMapEnergy.roundMetric
  ∀ (T : ℝ), 0 < T → T < 1 / 2 →
    ∃ hc : ∀ s : ℝ, 0 < roundClampedFactor T s,
      (∀ s ∈ Icc (0 : ℝ) T, ∀ (z : ℂ) (u w : TangentSpace 𝓘(ℝ, ℂ) z),
        (roundFamily T hc s).inner z u w = (1 - 2 * s) * gr.inner z u w) ∧
      (1 : ℂ) ≠ 0 ∧ gr.inner (0 : ℂ) (1 : ℂ) (1 : ℂ) = 4

/-- The round consumer at the PRODUCED family: G7 for `roundFamily T`, and its value on the
unit vector at the origin. There `Ric(g_τ)(1, 1) = 4` and `∂_s g_s(1, 1) = −8 = −2 · 4`: the
factor two of `∂_s g = −2 Ric` is tested on a nonzero vector. -/
def RoundProducedConsumer : Prop :=
  PotentialRicciFlowContract.{0, 0} → RoundHomotheticHypotheses →
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ ℂ := ComplexManifold.realIsManifold
  ∀ (T : ℝ), 0 < T → T < 1 / 2 →
  ∀ (hc : ∀ s : ℝ, 0 < roundClampedFactor T s),
    (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (z : ℂ) (u w : TangentSpace 𝓘(ℝ, ℂ) z),
      HasDerivWithinAt (fun s : ℝ => (roundFamily T hc s).inner z u w)
        (-2 * ricciTensor (roundFamily T hc τ) z u w) (Icc (0 : ℝ) T) τ) ∧
    ∀ τ ∈ Ioc (0 : ℝ) T,
      ricciTensor (roundFamily T hc τ) (0 : ℂ) (1 : ℂ) (1 : ℂ) = 4 ∧
      HasDerivWithinAt (fun s : ℝ => (roundFamily T hc s).inner (0 : ℂ) (1 : ℂ) (1 : ℂ))
        (-8) (Icc (0 : ℝ) T) τ

/-- The produced models: metrics exhibited, predicates applied to them, nonzero values. -/
def GeometricModelProducers : Prop :=
  FlatMetricProducer ∧ FlatStaticProducedConsumer ∧ FlatUnitEvaluation ∧
  QuarticMetricProducer ∧ RoundClampedFactorContract ∧ RoundFamilyProducer ∧
  RoundProducedConsumer

/-! ## 6. The gate -/

/-- All consumers, evaluations and boundary clauses. -/
def AllGeometricConsumers : Prop :=
  FlatStaticConsumer ∧ QuarticPlaneRicciConsumer ∧ QuarticPlaneRicciEvaluation ∧
  RoundHomotheticConsumer ∧ RicciFlowDimensionZeroBoundary ∧ RicciFlowEmptyCarrierBoundary

/-- The hypotheses of the consumers, all to be produced. -/
def GeometricWitnessProducers : Prop :=
  FlatStaticHypotheses ∧ QuarticPlaneHypotheses ∧ RoundHomotheticHypotheses

/-- Everything the statement and proof phases must establish for this family, including the
produced models. The deferred interface `VolumeFormRicciRelativeInterface` is not part of
the gate. -/
def GeometricGate : Prop :=
  GeometricContracts.{uE, uN} ∧ GeometricCorrespondences.{uE, uN} ∧
  GeometricWitnessProducers ∧ AllGeometricConsumers ∧ GeometricModelProducers

end FCapacityPotentialRicciFlowConsumers

end

/-! ## Part 4: Proof of G1: the metric of a form -/

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative

namespace FCapacityPotentialRicciFlowProof

universe uE uN

/-- A continuous alternating two-form changes sign when its two arguments are exchanged. -/
theorem alternating_two_swap {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (L : V [⋀^Fin 2]→L[ℝ] ℝ) (a b : V) : L ![b, a] = -L ![a, b] := by
  have h := L.map_swap ![a, b] (i := 0) (j := 1) (by decide)
  have hv : (![a, b] ∘ Equiv.swap (0 : Fin 2) 1) = ![b, a] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at h
  exact h

section Manifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

local notation "Jc" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The value of a differential two-form changes sign under exchange of the vectors. -/
theorem form_swap (ω₁ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N)
    (a b : TangentSpace 𝓘(ℝ, E) x) : ω₁ x ![b, a] = -ω₁ x ![a, b] :=
  alternating_two_swap (V := TangentSpace 𝓘(ℝ, E) x) (ω₁ x) a b

/-- The inner product of `formMetric`. -/
theorem formMetric_inner (ω₁ : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 ω₁)
    (hpos : ∀ x, PosAt ω₁ x) (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    (formMetric ω₁ h11 hpos).inner x u w = ω₁ x ![u, Jc x w] :=
  metricOfPositiveReal11Form_inner _ _ _ _ _ x u w

/-- `formMetric` is compatible with its form. -/
theorem metricOfForm_formMetric (ω₁ : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 ω₁)
    (hpos : ∀ x, PosAt ω₁ x) : MetricOfForm (formMetric ω₁ h11 hpos) ω₁ :=
  fun x u w => formMetric_inner ω₁ h11 hpos x u w

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The fourth power of the canonical complex structure is the identity. -/
theorem canonicalJ_four (x : N) (v : TangentSpace 𝓘(ℝ, E) x) :
    Jc x (Jc x (Jc x (Jc x v))) = v := by
  rw [ComplexManifold.canonicalRealTangentJ_sq x (Jc x v), map_neg,
    ComplexManifold.canonicalRealTangentJ_sq x v, neg_neg]

omit [FiniteDimensional ℂ E] in
/-- A form with a compatible metric is of type `(1,1)`. -/
theorem metricOfForm_isReal11 {g : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {ω₁ : DifferentialForm 𝓘(ℝ, E) N 2} (h : MetricOfForm g ω₁) : IsReal11 ω₁ := by
  intro x v w
  have hJ := ComplexManifold.canonicalRealTangentJ_sq (E := E) (M := N) x
  -- `ω(Jv, Jw) = g(Jv, w)` and `ω(v, w) = -ω(w, v) = -g(w, JJJv) = g(w, Jv)`
  have h1 : ω₁ x ![Jc x v, Jc x w] = g.inner x (Jc x v) w := (h x (Jc x v) w).symm
  have h2 : ω₁ x ![w, v] = -g.inner x w (Jc x v) := by
    have h3 := h x w (Jc x (Jc x (Jc x v)))
    rw [canonicalJ_four x v, hJ (Jc x v), map_neg] at h3
    exact h3.symm
  rw [h1, ← neg_neg (ω₁ x ![v, w]), ← form_swap ω₁ x v w, h2, neg_neg]
  exact g.symm x _ _

omit [FiniteDimensional ℂ E] in
/-- A form with a compatible metric is positive. -/
theorem metricOfForm_posAt {g : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {ω₁ : DifferentialForm 𝓘(ℝ, E) N 2} (h : MetricOfForm g ω₁) (x : N) : PosAt ω₁ x := by
  intro v hv
  rw [← h x v v]
  exact g.pos x v hv

omit [FiniteDimensional ℂ E] in
/-- A metric compatible with a form is Hermitian. -/
theorem metricOfForm_hermitian {g : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {ω₁ : DifferentialForm 𝓘(ℝ, E) N 2} (h : MetricOfForm g ω₁) :
    CanonicalKahler.Hermitian g := by
  intro x v w
  rw [h x (Jc x v) (Jc x w), metricOfForm_isReal11 h x v (Jc x w), ← h x v w]

omit [FiniteDimensional ℂ E] in
/-- The form is recovered from a compatible metric: `ω(v, w) = g(Jv, w)`. -/
theorem metricOfForm_form_eq {g : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {ω₁ : DifferentialForm 𝓘(ℝ, E) N 2} (h : MetricOfForm g ω₁) (x : N)
    (v w : TangentSpace 𝓘(ℝ, E) x) : ω₁ x ![v, w] = g.inner x (Jc x v) w := by
  rw [h x (Jc x v) w, metricOfForm_isReal11 h x v w]

omit [FiniteDimensional ℂ E] in
/-- The canonical fundamental form of a compatible metric is the form. -/
theorem metricOfForm_canonicalFundamentalForm {g : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {ω₁ : DifferentialForm 𝓘(ℝ, E) N 2} (h : MetricOfForm g ω₁) :
    ComplexManifold.canonicalFundamentalForm g = ω₁ :=
  (ComplexManifold.canonicalFundamentalForm_unique g (metricOfForm_hermitian h) ω₁
    (metricOfForm_form_eq h)).symm

end Manifold

/-- G1. -/
theorem formMetricContract : FormMetricContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro ω₁ h11 hpos
  have hm := metricOfForm_formMetric ω₁ h11 hpos
  refine ⟨hm, metricOfForm_hermitian hm, metricOfForm_canonicalFundamentalForm hm, fun hc => ?_⟩
  rw [metricOfForm_canonicalFundamentalForm hm]
  exact hc

/-- A compatible metric makes the form a positive real `(1,1)`-form, and is unique. -/
theorem metricOfFormContract : MetricOfFormContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro g g' ω₁ h
  refine ⟨⟨metricOfForm_isReal11 h, metricOfForm_posAt h, metricOfForm_hermitian h,
    metricOfForm_canonicalFundamentalForm h⟩, fun h' x u w => ?_⟩
  rw [h' x u w, h x u w]

/-- A family of metrics of the forms exists on the slab. -/
theorem metricFamilyExistsContract : MetricFamilyExistsContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro ω₁ T hT h11 hpos
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  refine ⟨fun s => if hs : s ∈ Icc (0 : ℝ) T then formMetric (ω₁ s) (h11 s hs) (hpos s hs)
    else formMetric (ω₁ 0) (h11 0 h0) (hpos 0 h0), fun s hs => ?_⟩
  simp only [hs, dite_true]
  exact metricOfForm_formMetric (ω₁ s) (h11 s hs) (hpos s hs)

end FCapacityPotentialRicciFlowProof

end

/-! ## Part 5: Proof of G2: the Ricci form as a trace -/

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative

open private riemannOp_first_bianchi_rearranged from
  DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic

namespace FCapacityPotentialRicciFlowProof

universe uE uN

/-! ## 1. A trace in an orthonormal family -/

/-- For bilinear forms `g` and `R` on a finite-dimensional space, a basis `f` and a family
`b` orthonormal for `g`: the trace of `G⁻¹ R`, with `G` and `R` the matrices of the two forms
in `f`, is the sum of `R (b a) (b a)`. -/
theorem trace_inv_gram_mul_eq_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Module.Basis ι ℝ V)
    (g R : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : ι → V)
    (hb : ∀ a c, g (b a) (b c) = if a = c then 1 else 0) :
    ((Matrix.of fun i j => g (f i) (f j))⁻¹ * Matrix.of fun i j => R (f i) (f j)).trace =
      ∑ a, R (b a) (b a) := by
  classical
  set G : Matrix ι ι ℝ := Matrix.of fun i j => g (f i) (f j) with hG
  set Rm : Matrix ι ι ℝ := Matrix.of fun i j => R (f i) (f j) with hRm
  set P : Matrix ι ι ℝ := Matrix.of fun i a => f.repr (b a) i with hP
  have hexp : ∀ (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a c : ι),
      B (b a) (b c) = ∑ i, ∑ j, P i a * B (f i) (f j) * P j c := by
    intro B a c
    conv_lhs => rw [← f.sum_repr (b a), ← f.sum_repr (b c)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hP, Matrix.of_apply]
    ring
  have hentry : ∀ (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a c : ι),
      (P.transpose * (Matrix.of fun i j => B (f i) (f j)) * P) a c = B (b a) (b c) := by
    intro B a c
    rw [hexp B a c]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hone : P.transpose * G * P = 1 := by
    ext a c
    rw [hG, hentry g a c, hb a c, Matrix.one_apply]
  have hinv : G⁻¹ = P * P.transpose := by
    apply Matrix.inv_eq_left_inv
    have h1 : (P.transpose * G) * P = 1 := hone
    have h2 : P * (P.transpose * G) = 1 := mul_eq_one_comm.mp h1
    rw [Matrix.mul_assoc]
    exact h2
  rw [hinv, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun a _ => hentry R a a

/-! ## 2. The trace form of the Ricci form -/

section Curvature

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ N]

local notation "Jc" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

/-- For a Kähler metric, `J (R(u, w) Z) = R(Z, w) (Ju) − R(Z, u) (Jw)`: the first Bianchi
identity and the commutation of the curvature operator with `J`. -/
theorem canonicalJ_riemannOp_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) (u w Z : TangentSpace 𝓘(ℝ, E) x) :
    Jc x (riemannOp (LeviCivita g) x u w Z) =
      riemannOp (LeviCivita g) x Z w (Jc x u) - riemannOp (LeviCivita g) x Z u (Jc x w) := by
  have hB := riemannOp_first_bianchi_rearranged g x u w Z
  have h1 := CanonicalKahlerRicciCompatibility.riemannOp_canonicalJ g hg hc x Z w u
  have h2 := CanonicalKahlerRicciCompatibility.riemannOp_canonicalJ g hg hc x Z u w
  have hEq : riemannOp (LeviCivita g) x u w Z =
      riemannOp (LeviCivita g) x Z w u - riemannOp (LeviCivita g) x Z u w := by
    rw [← neg_sub, hB, neg_neg]
  rw [h1, h2, ← map_sub]
  exact congrArg (Jc x) hEq

/-- For a Kähler metric, `J ∘ R(u, w)` is the difference of two Ricci endomorphisms. -/
theorem canonicalJ_comp_riemannOp (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    ((Jc x : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) ∘ₗ
        (riemannOp (LeviCivita g) x u w :
          TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x)) =
      ricciEndo g x w (Jc x u) - ricciEndo g x u (Jc x w) :=
  LinearMap.ext fun Z => canonicalJ_riemannOp_apply g hg hc x u w Z

/-- G2 for one metric. -/
theorem ricciFormAt_eq_half_trace (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    ricciFormAt g x u w =
      (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
        ((Jc x : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) ∘ₗ
          (riemannOp (LeviCivita g) x u w :
            TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x)) := by
  rw [canonicalJ_comp_riemannOp g hg hc x u w, map_sub, ← ricciTensor_apply,
    ← ricciTensor_apply]
  have h1 : ricciTensor g x w (Jc x u) = ricciTensor g x (Jc x u) w :=
    ricciTensor_symm g x _ _
  have h2 : ricciTensor g x u (Jc x w) = -ricciTensor g x (Jc x u) w := by
    have h3 := CanonicalKahlerRicciCompatibility.ricciTensor_canonicalJ g hg hc x u (Jc x w)
    rw [ComplexManifold.canonicalRealTangentJ_sq x w, map_neg] at h3
    linarith
  unfold ricciFormAt
  rw [h1, h2]
  ring

/-- The Ricci form of a Kähler metric is invariant under `J`. -/
theorem ricciFormAt_canonicalJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    ricciFormAt g x (Jc x u) (Jc x w) = ricciFormAt g x u w :=
  CanonicalKahlerRicciCompatibility.ricciTensor_canonicalJ g hg hc x (Jc x u) w

/-- A continuous bilinear form as a bilinear map. -/
def clmBilin {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => B v w) (fun v v' w => by simp) (fun c v w => by simp)
    (fun v w w' => by simp) (fun c v w => by simp)

/-- `R = 2 tr_ω ρ`: if a two-form is `c` times the Ricci form of the Kähler metric of `ω` at
a point, its relative trace there is `c` times half the scalar curvature. -/
theorem relTrace_eq_scalar (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (ω₁ γ : DifferentialForm 𝓘(ℝ, E) N 2) (hm : MetricOfForm g ω₁)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) (c : ℝ)
    (hγ : ∀ u w : TangentSpace 𝓘(ℝ, E) x, γ x ![u, w] = c * ricciFormAt g x u w) :
    relTrace ω₁ γ x = c * metricScalarAt g x / 2 := by
  classical
  have hg := metricOfForm_hermitian hm
  let f : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    Module.finBasis ℝ E
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  have hG : twistedGram ω₁ x = Matrix.of fun i j => clmBilin (g.inner x) (f i) (f j) := by
    ext i j
    exact (hm x (f i) (f j)).symm
  have hR : twistedGram γ x =
      c • Matrix.of fun i j => clmBilin (ricciTensor g x) (f i) (f j) := by
    ext i j
    have h1 := hγ (f i) (Jc x (f j))
    have h2 := CanonicalKahlerRicciCompatibility.ricciTensor_canonicalJ g hg hc x (f i) (f j)
    change γ x ![f i, Jc x (f j)] = c * ricciTensor g x (f i) (f j)
    rw [h1, ← h2]
    rfl
  have htr := trace_inv_gram_mul_eq_sum f (clmBilin (g.inner x)) (clmBilin (ricciTensor g x))
    (fun a => b a) (fun a d => hb a d)
  unfold relTrace
  rw [hG, hR, Matrix.mul_smul, Matrix.trace_smul, htr, metricScalar_eq_scal,
    scalarCurv_eq_orthonormal_trace g x (fun a => b a) (fun a d => hb a d)]
  simp only [clmBilin, LinearMap.mk₂_apply, smul_eq_mul]

end Curvature

/-- G2. -/
theorem kahlerRicciTraceContract : KahlerRicciTraceContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J g hg hc x u w
  exact ricciFormAt_eq_half_trace g hg hc x u w

/-- The Ricci form is `J`-invariant and `R = 2 tr_ω ρ`. -/
theorem ricciFormTraceContract : RicciFormTraceContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J g ω₁ γ hm hclosed
  have hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) =
      0 := by
    rw [metricOfForm_canonicalFundamentalForm hm]
    exact hclosed
  exact ⟨fun x u w => ricciFormAt_canonicalJ g (metricOfForm_hermitian hm) hc x u w,
    fun x c hγ => relTrace_eq_scalar g ω₁ γ hm hc x c hγ⟩

end FCapacityPotentialRicciFlowProof

end

/-! ## Part 6: The pointwise density and the order of the difference tensor -/

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative

namespace FCapacityPotentialRicciFlowProof

universe uE uN

section Density

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The pointwise density in any chart whose source contains the point. -/
theorem metricDensityRatio_eq_chart (q g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x₀ : N)
    {x : N} (hx : x ∈ (chartAt E x₀).source) :
    metricDensityRatio q g x =
      Integral.Measure.chartDensity g x₀ x / Integral.Measure.chartDensity q x₀ x :=
  Integral.Measure.chartDensity_div_eq q g x x₀ (mem_chart_source E x) hx

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The pointwise density is positive. -/
theorem metricDensityRatio_pos (q g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) :
    0 < metricDensityRatio q g x :=
  div_pos (Integral.Measure.chartDensity_pos g x (mem_chart_source E x))
    (Integral.Measure.chartDensity_pos q x (mem_chart_source E x))

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The pointwise density is smooth. -/
theorem metricDensityRatio_contMDiff (q g : SmoothRiemannianMetric 𝓘(ℝ, E) N) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (metricDensityRatio q g) := by
  intro x₁
  have hs : (chartAt E x₁).source ∈ 𝓝 x₁ :=
    (chartAt E x₁).open_source.mem_nhds (mem_chart_source E x₁)
  have hon : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y => Integral.Measure.chartDensity g x₁ y / Integral.Measure.chartDensity q x₁ y)
      (chartAt E x₁).source :=
    (Integral.Measure.chartDensity_contMDiffOn g x₁).div₀
      (Integral.Measure.chartDensity_contMDiffOn q x₁)
      (fun y hy => (Integral.Measure.chartDensity_pos q x₁ hy).ne')
  refine (hon.contMDiffAt hs).congr_of_eventuallyEq ?_
  filter_upwards [hs] with y hy
  exact metricDensityRatio_eq_chart q g x₁ hy

end Density

section Difference

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ N]

omit [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] in
/-- The difference tensor of two Levi-Civita connections on the value of a section which is
differentiable at the point. -/
theorem leviCivita_difference_apply (g q : SmoothRiemannianMetric 𝓘(ℝ, E) N) {x : N}
    {Z : Π y : N, TangentSpace 𝓘(ℝ, E) y}
    (hZ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun y => (⟨y, Z y⟩ : TangentBundle 𝓘(ℝ, E) N)) x) :
    CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x (Z x) =
      (LeviCivita g) Z x - (LeviCivita q) Z x :=
  (LeviCivita g).isCovariantDerivativeOnUniv.difference_apply
    (LeviCivita q).isCovariantDerivativeOnUniv (mem_univ x) hZ

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The difference tensor of two Levi-Civita connections is symmetric: both are
torsion-free. -/
theorem leviCivita_difference_symm (g q : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (z u : TangentSpace 𝓘(ℝ, E) x) :
    CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x z u =
      CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x u z := by
  let Z := smoothExtensionTangent (I := 𝓘(ℝ, E)) x z
  let U := smoothExtensionTangent (I := 𝓘(ℝ, E)) x u
  have hZ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun y => (⟨y, Z y⟩ : TangentBundle 𝓘(ℝ, E) N)) x :=
    ((smoothExtensionTangent_contMDiff (I := 𝓘(ℝ, E)) x z) x).mdifferentiableAt (by simp)
  have hU : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun y => (⟨y, U y⟩ : TangentBundle 𝓘(ℝ, E) N)) x :=
    ((smoothExtensionTangent_contMDiff (I := 𝓘(ℝ, E)) x u) x).mdifferentiableAt (by simp)
  have hZx : Z x = z := smoothExtensionTangent_eq x z
  have hUx : U x = u := smoothExtensionTangent_eq x u
  have tg : (LeviCivita g).torsion x (U x) (Z x) = 0 := by
    rw [LeviCivita_torsion_eq_zero]
    rfl
  have tq : (LeviCivita q).torsion x (U x) (Z x) = 0 := by
    rw [LeviCivita_torsion_eq_zero]
    rfl
  rw [(LeviCivita g).torsion_apply hU hZ] at tg
  rw [(LeviCivita q).torsion_apply hU hZ] at tq
  have h1 := leviCivita_difference_apply g q hZ
  have h2 := leviCivita_difference_apply g q hU
  have e1 : CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x z u =
      (LeviCivita g) Z x (U x) - (LeviCivita q) Z x (U x) := by
    rw [← hZx, h1, hUx]
    rfl
  have e2 : CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x u z =
      (LeviCivita g) U x (Z x) - (LeviCivita q) U x (Z x) := by
    rw [← hUx, h2, hZx]
    rfl
  rw [e1, e2]
  set B := VectorField.mlieBracket 𝓘(ℝ, E) U Z x with hB
  calc (LeviCivita g) Z x (U x) - (LeviCivita q) Z x (U x)
      = ((LeviCivita g) Z x (U x) - (LeviCivita g) U x (Z x) - B) -
          ((LeviCivita q) Z x (U x) - (LeviCivita q) U x (Z x) - B) +
          ((LeviCivita g) U x (Z x) - (LeviCivita q) U x (Z x)) := by abel
    _ = (LeviCivita g) U x (Z x) - (LeviCivita q) U x (Z x) := by
      rw [tg, tq, sub_zero, zero_add]

end Difference

/-- C1a. -/
theorem metricDensityRatioContract : MetricDensityRatioContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro q g
  exact ⟨fun x₀ x hx => metricDensityRatio_eq_chart q g x₀ hx, metricDensityRatio_pos q g,
    metricDensityRatio_contMDiff q g⟩

/-- C1b. -/
theorem metricDensityRatioPOUContract : MetricDensityRatioPOUContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro q g x
  exact Integral.Measure.riemannianVolumeDensity_apply_of_mem_chart_source q g x
    (mem_chart_source E x)

/-- Transfer of time derivatives to the pinned partition-of-unity density. -/
theorem volumeDensityDerivativeTransferContract :
    VolumeDensityDerivativeTransferContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro gh g τ c x
  have heq : (fun s : ℝ => Integral.Measure.riemannianVolumeDensity gh (g s) x) =
      fun s : ℝ => metricDensityRatio gh (g s) x :=
    funext fun s => Integral.Measure.riemannianVolumeDensity_apply_of_mem_chart_source gh (g s) x
      (mem_chart_source E x)
  rw [heq]

/-- C1c. -/
theorem leviCivitaDifferenceOrderContract : LeviCivitaDifferenceOrderContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro g q x
  refine ⟨fun z u => leviCivita_difference_symm g q x z u, fun u => ?_⟩
  exact congrArg (LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x))
    (LinearMap.ext fun z => leviCivita_difference_symm g q x u z)

end FCapacityPotentialRicciFlowProof

end

/-! ## Part 7: Proof of G4: the density of the metric of a form -/

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative

namespace FCapacityPotentialRicciFlowProof

universe uE uN

/-! ## 1. Gram matrices under a change of family -/

/-- The Gram matrix of a bilinear form in a family `f` is the congruence of its Gram matrix
in a basis `c` by the matrix of `f` in `c`. -/
theorem gram_change {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] (c : Module.Basis ι ℝ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : ι → V) :
    (Matrix.of fun i j => B (f i) (f j)) =
      (c.toMatrix f).transpose * (Matrix.of fun i j => B (c i) (c j)) * c.toMatrix f := by
  ext a d
  conv_lhs => rw [Matrix.of_apply, ← c.sum_repr (f a), ← c.sum_repr (f d)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Module.Basis.toMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The determinant of the Gram matrix in a family is the square of the determinant of the
family times the determinant of the Gram matrix in the basis. -/
theorem det_gram_change {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Module.Basis ι ℝ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : ι → V) :
    (Matrix.of fun i j => B (f i) (f j)).det =
      c.det f ^ 2 * (Matrix.of fun i j => B (c i) (c j)).det := by
  rw [gram_change c B f, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    ← Module.Basis.det_apply]
  ring

/-! ## 2. The two Gram matrices of a metric at a point -/

section Volume

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

/-- At the centre of its chart, the pinned chart Gram matrix is the Gram matrix of the metric
in the fixed basis `chartModelBasis E`. -/
theorem chartGramMatrix_center (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) :
    Tensor.Coordinates.chartGramMatrix g x x =
      Matrix.of fun i j => clmBilin (g.inner x)
        (Tensor.Coordinates.chartModelBasis E i : TangentSpace 𝓘(ℝ, E) x)
        (Tensor.Coordinates.chartModelBasis E j : TangentSpace 𝓘(ℝ, E) x) := by
  ext i j
  rw [Tensor.Coordinates.chartGramMatrix_apply]
  unfold Tensor.Coordinates.chartBasisVecFiber
  rw [CanonicalKahler.tangent_inverse_coordinates_center]
  rfl

/-- The determinant of `twistedGram` of a form with a compatible metric is a fixed positive
multiple of the squared chart density of the metric at the centre of the chart. -/
theorem twistedGram_det_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (ω₁ : DifferentialForm 𝓘(ℝ, E) N 2) (hm : MetricOfForm g ω₁) (x : N) :
    (twistedGram ω₁ x).det =
      (Tensor.Coordinates.chartModelBasis E).det (fun i => (Module.finBasis ℝ E i : E)) ^ 2 *
        (Tensor.Coordinates.chartGramMatrix g x x).det := by
  classical
  let c : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    Tensor.Coordinates.chartModelBasis E
  let f : Fin (Module.finrank ℝ E) → TangentSpace 𝓘(ℝ, E) x := fun i => Module.finBasis ℝ E i
  have hG : twistedGram ω₁ x = Matrix.of fun i j => clmBilin (g.inner x) (f i) (f j) := by
    ext i j
    exact (hm x (f i) (f j)).symm
  rw [hG, chartGramMatrix_center g x]
  exact det_gram_change c (clmBilin (g.inner x)) f

/-- G4 for one pair of metrics. -/
theorem metricDensityRatio_eq_volumeRatio (g gh : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (ω₁ h : DifferentialForm 𝓘(ℝ, E) N 2) (hm : MetricOfForm g ω₁) (hmh : MetricOfForm gh h)
    (x : N) : metricDensityRatio gh g x = volumeRatio ω₁ h x := by
  have hd : (Tensor.Coordinates.chartModelBasis E).det
      (fun i => (Module.finBasis ℝ E i : E)) ≠ 0 :=
    ((Tensor.Coordinates.chartModelBasis E).isUnit_det (Module.finBasis ℝ E)).ne_zero
  have hbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have hpos := Tensor.Coordinates.chartGramMatrix_det_pos g x hbase
  unfold metricDensityRatio volumeRatio Integral.Measure.chartDensity
  rw [twistedGram_det_eq g ω₁ hm x, twistedGram_det_eq gh h hmh x,
    mul_div_mul_left _ _ (pow_ne_zero 2 hd), Real.sqrt_div hpos.le]

end Volume

/-- G4. -/
theorem formVolumeDensityContract : FormVolumeDensityContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro g gh ω₁ h hm hmh x
  exact metricDensityRatio_eq_volumeRatio g gh ω₁ h hm hmh x

end FCapacityPotentialRicciFlowProof

end

/-! ## Part 8: Proof of G3: the trace of the difference of two connections -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative

open private contMDiffAt_trivialization_symmL from
  DifferentialGeometry.Geometry.Connection.ConnectionForm

namespace FCapacityPotentialRicciFlowProof

universe uE uN

section Center

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ N]

/-- The Levi-Civita derivative, at the centre of the chart, of the section with constant
components `v` in the frame of that chart is the pinned Christoffel map. -/
theorem leviCivita_frame_center (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) (v : E)
    (u : TangentSpace 𝓘(ℝ, E) x) :
    (LeviCivita g)
        (fun y => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y v) x u =
      Geometry.Riemannian.Geodesic.chartChristoffelContraction g x (u : E) v
        (extChartAt 𝓘(ℝ, E) x x) := by
  have hx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have h1 := (LeviCivita g).connectionForm_apply
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x) hx u v
  have h2 := connectionForm_leviCivita_apply g x (self_mem_chartLeviCivitaGoodSet x) u v
  have hc := CanonicalKahler.tangent_coordinates_center (E := E) (M := N) x
  have he : trivToE (I := 𝓘(ℝ, E)) x x u = (u : E) := congrArg (fun L => L u) hc
  rw [he] at h2
  rw [hc] at h1
  exact h1.symm.trans h2

/-- The difference tensor of two Levi-Civita connections at a point is the difference of the
Christoffel maps of the preferred chart at that point. -/
theorem leviCivita_difference_center (g q : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (v u : TangentSpace 𝓘(ℝ, E) x) :
    CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x v u =
      Geometry.Riemannian.Geodesic.chartChristoffelContraction g x (u : E) (v : E)
          (extChartAt 𝓘(ℝ, E) x x) -
        Geometry.Riemannian.Geodesic.chartChristoffelContraction q x (u : E) (v : E)
          (extChartAt 𝓘(ℝ, E) x x) := by
  have hx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  let σ : Π y : N, TangentSpace 𝓘(ℝ, E) y :=
    fun y => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y (v : E)
  have hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun y => (⟨y, σ y⟩ : TangentBundle 𝓘(ℝ, E) N)) x :=
    (contMDiffAt_trivialization_symmL (I := 𝓘(ℝ, E)) (n := 1)
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x) (v : E) hx).mdifferentiableAt (by simp)
  have hσx : σ x = v :=
    congrArg (fun L => L (v : E))
      (CanonicalKahler.tangent_inverse_coordinates_center (E := E) (M := N) x)
  have h := leviCivita_difference_apply g q hσ
  rw [hσx] at h
  rw [h, sub_apply]
  exact congrArg₂ (· - ·) (leviCivita_frame_center g x (v : E) u)
    (leviCivita_frame_center q x (v : E) u)

omit [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] in
/-- The components of the Christoffel map on basis vectors are the pinned Christoffel
symbols. -/
theorem repr_christoffel_basis (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (p k k' : Fin (Module.finrank ℝ E)) (z : E) :
    (Tensor.Coordinates.chartModelBasis E).repr
        (Geometry.Riemannian.Geodesic.chartChristoffelContraction g x
          (Tensor.Coordinates.chartModelBasis E p) (Tensor.Coordinates.chartModelBasis E k) z)
        k' =
      chartChristoffel g x p k k' z := by
  classical
  simp [-Tensor.Coordinates.chartModelBasis_apply, -chartChristoffel_def,
    Geometry.Riemannian.Geodesic.chartChristoffelContraction,
    Geometry.Riemannian.Geodesic.chartCoord, Finsupp.single_apply]

/-- The trace of `Z ↦ ∇ᵍ_u Z − ∇^q_u Z` for `u` a basis vector of the chart frame. -/
theorem trace_difference_flip_basis (g q : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (p : Fin (Module.finrank ℝ E)) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
        (((CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x).flip
            (Tensor.Coordinates.chartModelBasis E p : TangentSpace 𝓘(ℝ, E) x) :
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
          TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) =
      (∑ k, chartChristoffel g x p k k (extChartAt 𝓘(ℝ, E) x x)) -
        ∑ k, chartChristoffel q x p k k (extChartAt 𝓘(ℝ, E) x x) := by
  classical
  let c : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    Tensor.Coordinates.chartModelBasis E
  rw [LinearMap.trace_eq_matrix_trace ℝ c, Matrix.trace, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := leviCivita_difference_center g q x (c k) (c p)
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change c.repr (CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x (c k) (c p)) k =
    _
  rw [h]
  change (Tensor.Coordinates.chartModelBasis E).repr
    (Geometry.Riemannian.Geodesic.chartChristoffelContraction g x
        (Tensor.Coordinates.chartModelBasis E p) (Tensor.Coordinates.chartModelBasis E k)
        (extChartAt 𝓘(ℝ, E) x x) -
      Geometry.Riemannian.Geodesic.chartChristoffelContraction q x
        (Tensor.Coordinates.chartModelBasis E p) (Tensor.Coordinates.chartModelBasis E k)
        (extChartAt 𝓘(ℝ, E) x x)) k = _
  rw [map_sub, Finsupp.sub_apply, repr_christoffel_basis, repr_christoffel_basis]

omit [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] in
/-- The chart density read on the model, at the image of the centre of the chart. -/
theorem chartDensityOnE_center (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) :
    Integral.Measure.chartDensityOnE g x (extChartAt 𝓘(ℝ, E) x x) =
      Integral.Measure.chartDensity g x x := by
  unfold Integral.Measure.chartDensityOnE
  rw [(extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)]

omit [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] in
/-- The derivative of the logarithm of the chart density on the model, at the image of the
centre. -/
theorem hasFDerivAt_log_chartDensityOnE (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) :
    HasFDerivAt (fun z : E => Real.log (Integral.Measure.chartDensityOnE g x z))
      ((Integral.Measure.chartDensity g x x)⁻¹ •
        fderiv ℝ (Integral.Measure.chartDensityOnE g x) (extChartAt 𝓘(ℝ, E) x x))
      (extChartAt 𝓘(ℝ, E) x x) := by
  have hz : (extChartAt 𝓘(ℝ, E) x x) ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  have hd : DifferentiableAt ℝ (Integral.Measure.chartDensityOnE g x)
      (extChartAt 𝓘(ℝ, E) x x) :=
    ((Integral.Measure.chartDensityOnE_contDiffOn g x).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hz)).differentiableAt (by simp)
  have hpos : 0 < Integral.Measure.chartDensity g x x :=
    Integral.Measure.chartDensity_pos g x (mem_chart_source E x)
  have h := hd.hasFDerivAt.log (by rw [chartDensityOnE_center]; exact hpos.ne')
  rwa [chartDensityOnE_center] at h

omit [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] in
/-- Near `x` the logarithm of the pointwise density ratio is the difference of the logarithms
of the two densities of the chart at `x`, read on the model. -/
theorem log_metricDensityRatio_eventuallyEq (q g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) :
    (fun y : N => Real.log (metricDensityRatio q g y)) =ᶠ[𝓝 x]
      (fun z : E => Real.log (Integral.Measure.chartDensityOnE g x z) -
        Real.log (Integral.Measure.chartDensityOnE q x z)) ∘ (extChartAt 𝓘(ℝ, E) x) := by
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E) x).source := by rwa [extChartAt_source]
  simp only [Function.comp_apply, Integral.Measure.chartDensityOnE]
  rw [(extChartAt 𝓘(ℝ, E) x).left_inv hy', metricDensityRatio_eq_chart q g x hy,
    Real.log_div (Integral.Measure.chartDensity_pos g x hy).ne'
      (Integral.Measure.chartDensity_pos q x hy).ne']

omit [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] in
/-- The derivative of the logarithm of the pointwise density ratio. -/
theorem mfderiv_log_metricDensityRatio (q g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (u : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y : N => Real.log (metricDensityRatio q g y)) x u =
      (Integral.Measure.chartDensity g x x)⁻¹ *
          fderiv ℝ (Integral.Measure.chartDensityOnE g x) (extChartAt 𝓘(ℝ, E) x x) (u : E) -
        (Integral.Measure.chartDensity q x x)⁻¹ *
          fderiv ℝ (Integral.Measure.chartDensityOnE q x) (extChartAt 𝓘(ℝ, E) x x) (u : E) := by
  have hG := (hasFDerivAt_log_chartDensityOnE g x).sub (hasFDerivAt_log_chartDensityOnE q x)
  have hφ := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (mem_chart_source E x)).hasMFDerivAt
  rw [mfderiv_extChartAt_self] at hφ
  have hcomp := hG.hasMFDerivAt.comp x hφ
  have hF := hcomp.congr_of_eventuallyEq (log_metricDensityRatio_eventuallyEq q g x)
  rw [hF.mfderiv]
  rfl

omit [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] in
/-- Jacobi's formula at the centre of the chart: the contracted Christoffel symbols are the
logarithmic derivative of the chart density (pinned
`partialDeriv_chartDensityOnE_eq_sum_chartChristoffel_diag`). -/
theorem sum_christoffel_diag_center (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (p : Fin (Module.finrank ℝ E)) :
    ∑ k, chartChristoffel g x p k k (extChartAt 𝓘(ℝ, E) x x) =
      (Integral.Measure.chartDensity g x x)⁻¹ *
        Tensor.Coordinates.partialDeriv p (Integral.Measure.chartDensityOnE g x)
          (extChartAt 𝓘(ℝ, E) x x) := by
  have hz : extChartAt 𝓘(ℝ, E) x x ∈ interior (extChartAt 𝓘(ℝ, E) x).target := by
    rw [(isOpen_extChartAt_target x).interior_eq]
    exact mem_extChartAt_target x
  have hJ := partialDeriv_chartDensityOnE_eq_sum_chartChristoffel_diag g x p hz
  have hpos : 0 < Integral.Measure.chartDensity g x x :=
    Integral.Measure.chartDensity_pos g x (mem_chart_source E x)
  rw [hJ, chartDensityOnE_center]
  field_simp

/-- G3 at one point. -/
theorem trace_difference_flip_eq (g q : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (u : TangentSpace 𝓘(ℝ, E) x) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
        (((CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x).flip u :
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
          TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y : N => Real.log (metricDensityRatio q g y)) x u := by
  classical
  let c : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    Tensor.Coordinates.chartModelBasis E
  let L₁ : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    { toFun := fun w => LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
        (((CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x).flip w :
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
          TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x)
      map_add' := fun w w' => by simp
      map_smul' := fun a w => by simp }
  let L₂ : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    ((Integral.Measure.chartDensity g x x)⁻¹ •
        (fderiv ℝ (Integral.Measure.chartDensityOnE g x) (extChartAt 𝓘(ℝ, E) x x) :
          E →ₗ[ℝ] ℝ) -
      (Integral.Measure.chartDensity q x x)⁻¹ •
        (fderiv ℝ (Integral.Measure.chartDensityOnE q x) (extChartAt 𝓘(ℝ, E) x x) :
          E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] ℝ)
  have h : L₁ = L₂ := c.ext fun p => by
    change LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
        (((CovariantDerivative.difference (LeviCivita g) (LeviCivita q) x).flip
            (Tensor.Coordinates.chartModelBasis E p : TangentSpace 𝓘(ℝ, E) x) :
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
          TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) =
      (Integral.Measure.chartDensity g x x)⁻¹ *
          Tensor.Coordinates.partialDeriv p (Integral.Measure.chartDensityOnE g x)
            (extChartAt 𝓘(ℝ, E) x x) -
        (Integral.Measure.chartDensity q x x)⁻¹ *
          Tensor.Coordinates.partialDeriv p (Integral.Measure.chartDensityOnE q x)
            (extChartAt 𝓘(ℝ, E) x x)
    rw [trace_difference_flip_basis g q x p, sum_christoffel_diag_center g x p,
      sum_christoffel_diag_center q x p]
  rw [mfderiv_log_metricDensityRatio q g x u]
  exact LinearMap.congr_fun h u

end Center

/-- G3. -/
theorem leviCivitaDifferenceTraceContract : LeviCivitaDifferenceTraceContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro g q x u
  exact trace_difference_flip_eq g q x u

end FCapacityPotentialRicciFlowProof

end

/-! ## Part 9: A Kähler metric in a preferred chart -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative

namespace FCapacityPotentialRicciFlowProof

universe uE uN

section ChartKahler

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

omit [FiniteDimensional ℂ E] in
/-- A closed two-form is closed in the preferred chart at `p`, at every point of the chart. -/
theorem extDeriv_formInChart_eq_zero (ω₁ : DifferentialForm 𝓘(ℝ, E) N 2)
    (hc : DifferentialForm.exteriorDerivative ω₁ = 0) (p : N) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    _root_.extDeriv (CanonicalKahler.formInChart ω₁ p) z = 0 := by
  have hy : (extChartAt 𝓘(ℝ, E) p).symm z ∈ (extChartAt 𝓘(ℝ, E) p).source :=
    (extChartAt 𝓘(ℝ, E) p).map_target hz
  have h := DifferentialForm.exteriorDerivative_localRepresentation ω₁
    (x₀ := p) (x := (extChartAt 𝓘(ℝ, E) p).symm z) hy
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E)) (M := N))
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply] at h
  have heq : (fun z' =>
      (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace 𝓘(ℝ, E)) ℝ
          (Bundle.Trivial N ℝ)) p
            ⟨(extChartAt 𝓘(ℝ, E) p).symm z',
              ω₁ ((extChartAt 𝓘(ℝ, E) p).symm z')⟩).2) = CanonicalKahler.formInChart ω₁ p :=
    (funext (CanonicalKahler.formInChart_eq_rep ω₁ p)).symm
  rw [heq, (extChartAt 𝓘(ℝ, E) p).right_inv hz] at h
  rw [← h]
  have h0 : DifferentialForm.exteriorDerivativeAtInterior ω₁
      ((extChartAt 𝓘(ℝ, E) p).symm z)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E)) (M := N)) = 0 :=
    congrArg (fun α : DifferentialForm 𝓘(ℝ, E) N 3 => α ((extChartAt 𝓘(ℝ, E) p).symm z)) hc
  rw [h0]
  rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The chart metric is positive on nonzero vectors at every point of the chart. -/
theorem chartMetricBilin_self_pos (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (p : N) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) {v : E} (hv : v ≠ 0) :
    0 < DifferentialGeometry.Geometry.chartMetricBilin g p z v v := by
  have hp : (extChartAt 𝓘(ℝ, E) p).symm z ∈
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt 𝓘(ℝ, E) p).map_target hz
  rw [DifferentialGeometry.Geometry.chartMetricBilin_apply]
  apply g.pos
  intro hzero
  apply hv
  have h2 := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt_symmL
    (R := ℝ) hp v
  have h3 : trivFromE 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm z) v = 0 := hzero
  rw [← h2]
  change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt ℝ
    ((extChartAt 𝓘(ℝ, E) p).symm z) (trivFromE 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm z) v) = 0
  rw [h3, map_zero]

/-- In the preferred chart, at every point of the chart, the flat exterior derivative of the
fundamental form of a Hermitian metric is the cyclic expression in the first derivative of
the chart metric. (Production `exteriorDerivative_fundamentalForm_center` at the centre.) -/
theorem extDeriv_fundamentalForm_chart (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g) (p : N) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (a b c : E) :
    _root_.extDeriv (CanonicalKahler.formInChart (ComplexManifold.canonicalFundamentalForm g) p)
        z ![a, b, c] =
      CanonicalKahler.alternatingMetricJet
        (fderiv ℝ (DifferentialGeometry.Geometry.chartMetricBilin g p) z)
        (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) a b c := by
  erw [CanonicalKahler.extDeriv_two (V := E) _ _
      (CanonicalKahler.formInChart_differentiableAt _ p hz),
    CanonicalKahler.fderiv_fundamentalForm_chart g hg p hz a b c,
    CanonicalKahler.fderiv_fundamentalForm_chart g hg p hz b a c,
    CanonicalKahler.fderiv_fundamentalForm_chart g hg p hz c a b]
  let T := fderiv ℝ (DifferentialGeometry.Geometry.chartMetricBilin g p) z
  let J : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  have hJ (u : E) : J (J u) = -u := by
    simp only [J, ContinuousLinearMap.lsmul_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hT (u v w : E) : T u (J v) (J w) = T u v w :=
    CanonicalKahler.chartMetricJet_hermitian g hg p hz u v w
  have hskew := CanonicalKahler.metricJet_skew T J hJ hT b c a
  have hsym := CanonicalKahler.chartMetricJet_symm g p hz b c (J a)
  change T b c (J a) = T b (J a) c at hsym
  rw [hsym] at hskew
  change T a (J b) c - T b (J a) c + T c (J a) b =
    T a (J b) c + T b (J c) a + T c (J a) b
  linarith

/-- K1. For a Hermitian metric with closed fundamental form the Christoffel map of the
preferred chart is complex linear in its second argument, at every point of the chart. -/
theorem chartChristoffel_smul_I (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (p : N) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (a b : E) :
    Geometry.Riemannian.Geodesic.chartChristoffelContraction g p a (Complex.I • b) z =
      Complex.I • Geometry.Riemannian.Geodesic.chartChristoffelContraction g p a b z := by
  have h0 : ∀ c : E, DifferentialGeometry.Geometry.chartMetricBilin g p z
      (Geometry.Riemannian.Geodesic.chartChristoffelContraction g p a (Complex.I • b) z -
        Complex.I • Geometry.Riemannian.Geodesic.chartChristoffelContraction g p a b z) c =
      0 := by
    intro c
    have h := CanonicalKahler.chart_jet_identity g hg p hz a b c
    dsimp only at h
    rw [← extDeriv_fundamentalForm_chart g hg p hz, ← extDeriv_fundamentalForm_chart g hg p hz,
      extDeriv_formInChart_eq_zero _ hc p hz] at h
    simp only [ContinuousLinearMap.lsmul_apply] at h
    have h' : (2 : ℝ) * DifferentialGeometry.Geometry.chartMetricBilin g p z
        (Geometry.Riemannian.Geodesic.chartChristoffelContraction g p a (Complex.I • b) z -
          Complex.I • Geometry.Riemannian.Geodesic.chartChristoffelContraction g p a b z) c =
        0 := by
      rw [h]
      simp
    linarith
  by_contra hne
  exact (chartMetricBilin_self_pos g p hz (sub_ne_zero.mpr hne)).ne' (h0 _)

end ChartKahler

end FCapacityPotentialRicciFlowProof

end

/-! ## Part 10: The Ricci form as the Hessian of the logarithmic chart density -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative

namespace FCapacityPotentialRicciFlowProof

universe uE uN

section Components

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The components of the Christoffel map: `Γ_z(a, b)^j = Σ_{i,k} a^i b^k Γ^j_{ik}(z)`. -/
theorem repr_chartChristoffelContraction (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (a b z : E) (j : Fin (Module.finrank ℝ E)) :
    (Tensor.Coordinates.chartModelBasis E).repr
        (Geometry.Riemannian.Geodesic.chartChristoffelContraction g x a b z) j =
      ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr a i *
        (Tensor.Coordinates.chartModelBasis E).repr b k * chartChristoffel g x i k j z := by
  classical
  rw [Geometry.Riemannian.Geodesic.chartChristoffelContraction_def, Module.Basis.repr_sum_self]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Geometry.Riemannian.Geodesic.chartCoord_def, Geometry.Riemannian.Geodesic.chartCoord_def]
  ring

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The image of the centre of the chart is an interior point of the chart target. -/
theorem extChartAt_self_mem_interior (x : N) :
    extChartAt 𝓘(ℝ, E) x x ∈ interior (extChartAt 𝓘(ℝ, E) x).target := by
  rw [(isOpen_extChartAt_target x).interior_eq]
  exact mem_extChartAt_target x

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The Christoffel symbols are differentiable at the image of the centre. -/
theorem chartChristoffel_differentiableAt_center (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (i k j : Fin (Module.finrank ℝ E)) :
    DifferentiableAt ℝ (chartChristoffel g x i k j) (extChartAt 𝓘(ℝ, E) x x) :=
  ((chartChristoffel_contDiffOn_interior g x i k j).contDiffAt
    (isOpen_interior.mem_nhds (extChartAt_self_mem_interior x))).differentiableAt (by simp)

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- A partial derivative of a combination of Christoffel symbols with constant coefficients,
at the image of the centre. -/
theorem partialDeriv_sum_chartChristoffel (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (α : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)
    (m j : Fin (Module.finrank ℝ E)) :
    Tensor.Coordinates.partialDeriv m
        (fun z => ∑ i, ∑ k, α i k * chartChristoffel g x i k j z) (extChartAt 𝓘(ℝ, E) x x) =
      ∑ i, ∑ k, α i k *
        Tensor.Coordinates.partialDeriv m (chartChristoffel g x i k j)
          (extChartAt 𝓘(ℝ, E) x x) := by
  have hsum : HasFDerivAt (fun z => ∑ i, ∑ k, α i k * chartChristoffel g x i k j z)
      (∑ i, ∑ k, α i k •
        fderiv ℝ (chartChristoffel g x i k j) (extChartAt 𝓘(ℝ, E) x x))
      (extChartAt 𝓘(ℝ, E) x x) :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun k _ =>
      (chartChristoffel_differentiableAt_center g x i k j).hasFDerivAt.const_mul (α i k)
  unfold Tensor.Coordinates.partialDeriv
  rw [hsum.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul]

/-- For a Kähler metric, in components at every point of the chart:
`Γ_z(w, i u) = Γ_z(u, i w)`. -/
theorem sum_chartChristoffel_swap_I (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) (u w : E)
    (j : Fin (Module.finrank ℝ E)) :
    ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr w i *
        (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • u) k *
        chartChristoffel g x i k j z =
      ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr u i *
        (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • w) k *
        chartChristoffel g x i k j z := by
  rw [← repr_chartChristoffelContraction, ← repr_chartChristoffelContraction,
    chartChristoffel_smul_I g hg hc x hz w u, chartChristoffel_smul_I g hg hc x hz u w,
    Geometry.Riemannian.Geodesic.chartChristoffelContraction_symm g x w u z]

/-- The derivative of the preceding identity at the image of the centre. -/
theorem sum_partialDeriv_chartChristoffel_swap_I (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) (u w : E) (m j : Fin (Module.finrank ℝ E)) :
    ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr w i *
        (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • u) k *
        Tensor.Coordinates.partialDeriv m (chartChristoffel g x i k j)
          (extChartAt 𝓘(ℝ, E) x x) =
      ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr u i *
        (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • w) k *
        Tensor.Coordinates.partialDeriv m (chartChristoffel g x i k j)
          (extChartAt 𝓘(ℝ, E) x x) := by
  have h1 := partialDeriv_sum_chartChristoffel g x
    (fun i k => (Tensor.Coordinates.chartModelBasis E).repr w i *
      (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • u) k) m j
  have h2 := partialDeriv_sum_chartChristoffel g x
    (fun i k => (Tensor.Coordinates.chartModelBasis E).repr u i *
      (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • w) k) m j
  have heq : (fun z => ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr w i *
        (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • u) k *
        chartChristoffel g x i k j z) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      (fun z => ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr u i *
        (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • w) k *
        chartChristoffel g x i k j z) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
    exact sum_chartChristoffel_swap_I g hg hc x hz u w j
  have h3 : Tensor.Coordinates.partialDeriv m
        (fun z => ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr w i *
          (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • u) k *
          chartChristoffel g x i k j z) (extChartAt 𝓘(ℝ, E) x x) =
      Tensor.Coordinates.partialDeriv m
        (fun z => ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr u i *
          (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • w) k *
          chartChristoffel g x i k j z) (extChartAt 𝓘(ℝ, E) x x) := by
    unfold Tensor.Coordinates.partialDeriv
    rw [heq.fderiv_eq]
  exact h1.symm.trans (h3.trans h2)

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- `b ↦ Γ_z(a, b)` as a linear map. -/
def christoffelEndo (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) (z a : E) : E →ₗ[ℝ] E where
  toFun b := Geometry.Riemannian.Geodesic.chartChristoffelContraction g x a b z
  map_add' b b' := by
    apply (Tensor.Coordinates.chartModelBasis E).ext_elem
    intro j
    simp only [repr_chartChristoffelContraction, map_add, Finsupp.coe_add, Pi.add_apply,
      mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r b := by
    apply (Tensor.Coordinates.chartModelBasis E).ext_elem
    intro j
    simp only [repr_chartChristoffelContraction, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The value of the Christoffel endomorphism is the chart Christoffel contraction. -/
theorem christoffelEndo_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) (z a b : E) :
    christoffelEndo g x z a b =
      Geometry.Riemannian.Geodesic.chartChristoffelContraction g x a b z := rfl

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The component of `Γ_z(a, c_m)` along `c_j` is `Σ_k a^k Γ^j_{km}(z)`. -/
theorem repr_christoffelEndo_basis (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) (z a : E)
    (m j : Fin (Module.finrank ℝ E)) :
    (Tensor.Coordinates.chartModelBasis E).repr
        (christoffelEndo g x z a (Tensor.Coordinates.chartModelBasis E m)) j =
      ∑ k, (Tensor.Coordinates.chartModelBasis E).repr a k * chartChristoffel g x k m j z := by
  classical
  rw [christoffelEndo_apply, repr_chartChristoffelContraction]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [-Tensor.Coordinates.chartModelBasis_apply, -chartChristoffel_def, Finsupp.single_apply]

/-- Multiplication by `i` on the model, as a real linear map. -/
def modelI (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] : E →ₗ[ℝ] E where
  toFun v := Complex.I • v
  map_add' := smul_add _
  map_smul' _ _ := smul_comm _ _ _

/-- For a Kähler metric the Christoffel endomorphism of `i a` is `i` times that of `a`. -/
theorem christoffelEndo_smul_I (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) (a : E) :
    christoffelEndo g x z (Complex.I • a) = modelI E ∘ₗ christoffelEndo g x z a := by
  apply LinearMap.ext
  intro b
  change Geometry.Riemannian.Geodesic.chartChristoffelContraction g x (Complex.I • a) b z =
    Complex.I • Geometry.Riemannian.Geodesic.chartChristoffelContraction g x a b z
  rw [Geometry.Riemannian.Geodesic.chartChristoffelContraction_symm g x (Complex.I • a) b z,
    chartChristoffel_smul_I g hg hc x hz b a,
    Geometry.Riemannian.Geodesic.chartChristoffelContraction_symm g x b a z]

/-- For a Kähler metric the Christoffel endomorphisms commute with `i`. -/
theorem christoffelEndo_comp_modelI (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) (a : E) :
    christoffelEndo g x z a ∘ₗ modelI E = modelI E ∘ₗ christoffelEndo g x z a := by
  apply LinearMap.ext
  intro b
  exact chartChristoffel_smul_I g hg hc x hz a b

/-- The quadratic term of the Ricci tensor cancels under antisymmetrization with `i`:
`tr (Γ_{iu} Γ_w) = tr (Γ_{iw} Γ_u)` for a Kähler metric. -/
theorem trace_christoffelEndo_swap_I (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) (u w : E) :
    LinearMap.trace ℝ E (christoffelEndo g x z (Complex.I • u) ∘ₗ christoffelEndo g x z w) =
      LinearMap.trace ℝ E
        (christoffelEndo g x z (Complex.I • w) ∘ₗ christoffelEndo g x z u) := by
  rw [christoffelEndo_smul_I g hg hc x hz u, christoffelEndo_smul_I g hg hc x hz w]
  calc LinearMap.trace ℝ E ((modelI E ∘ₗ christoffelEndo g x z u) ∘ₗ christoffelEndo g x z w)
      = LinearMap.trace ℝ E
          (christoffelEndo g x z w ∘ₗ (modelI E ∘ₗ christoffelEndo g x z u)) :=
        LinearMap.trace_mul_comm ℝ (modelI E ∘ₗ christoffelEndo g x z u)
          (christoffelEndo g x z w)
    _ = LinearMap.trace ℝ E
          ((christoffelEndo g x z w ∘ₗ modelI E) ∘ₗ christoffelEndo g x z u) := by
        rw [LinearMap.comp_assoc]
    _ = LinearMap.trace ℝ E
          ((modelI E ∘ₗ christoffelEndo g x z w) ∘ₗ christoffelEndo g x z u) := by
        rw [christoffelEndo_comp_modelI g hg hc x hz w]

/-- A reordering of a fourfold finite sum. -/
theorem sum4_reorder {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ i, ∑ k, ∑ j, ∑ m, f i k j m = ∑ j, ∑ k, ∑ m, ∑ i, f i k j m := by
  calc ∑ i, ∑ k, ∑ j, ∑ m, f i k j m
      = ∑ i, ∑ j, ∑ k, ∑ m, f i k j m := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, ∑ m, f i k j m := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, ∑ m, f i k j m := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ m, ∑ i, f i k j m :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The quadratic term of the chart Ricci tensor is the trace of a composition of Christoffel
endomorphisms. -/
theorem sum_quadratic_eq_trace (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) (z a b : E) :
    ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr a k *
        (Tensor.Coordinates.chartModelBasis E).repr b i *
        ∑ j, ∑ m, chartChristoffel g x k m j z * chartChristoffel g x i j m z =
      LinearMap.trace ℝ E (christoffelEndo g x z a ∘ₗ christoffelEndo g x z b) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (Tensor.Coordinates.chartModelBasis E), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply]
  have hterm : ∀ j : Fin (Module.finrank ℝ E),
      (Tensor.Coordinates.chartModelBasis E).repr (christoffelEndo g x z a
        (christoffelEndo g x z b (Tensor.Coordinates.chartModelBasis E j))) j =
      ∑ k, ∑ m, ∑ i, (Tensor.Coordinates.chartModelBasis E).repr a k *
        (Tensor.Coordinates.chartModelBasis E).repr b i *
        (chartChristoffel g x k m j z * chartChristoffel g x i j m z) := by
    intro j
    rw [christoffelEndo_apply, repr_chartChristoffelContraction]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    rw [repr_christoffelEndo_basis, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  simp only [Finset.mul_sum]
  exact sum4_reorder _

/-- The logarithm of the chart density of `g` in the preferred chart at `x`, on the model. -/
def logDensityE (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) : E → ℝ :=
  fun z => Real.log (Integral.Measure.chartDensityOnE g x z)

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The chart density is positive on the chart target. -/
theorem chartDensityOnE_pos (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) : 0 < Integral.Measure.chartDensityOnE g x z := by
  have hp : (extChartAt 𝓘(ℝ, E) x).symm z ∈
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt 𝓘(ℝ, E) x).map_target hz
  exact Integral.Measure.chartDensity_pos g x hp

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The logarithmic chart density is smooth on the chart target. -/
theorem logDensityE_contDiffOn (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) :
    ContDiffOn ℝ ∞ (logDensityE g x) (extChartAt 𝓘(ℝ, E) x).target :=
  (Integral.Measure.chartDensityOnE_contDiffOn g x).log
    fun _ hz => (chartDensityOnE_pos g x hz).ne'

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- Jacobi's formula on the chart: the contracted Christoffel symbols are the derivative of
the logarithmic chart density. -/
theorem sum_chartChristoffel_diag_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (i : Fin (Module.finrank ℝ E)) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    ∑ j, chartChristoffel g x i j j z =
      fderiv ℝ (logDensityE g x) z (Tensor.Coordinates.chartModelBasis E i) := by
  have hzi : z ∈ interior (extChartAt 𝓘(ℝ, E) x).target := by
    rwa [(isOpen_extChartAt_target x).interior_eq]
  have hJ := partialDeriv_chartDensityOnE_eq_sum_chartChristoffel_diag g x i hzi
  have hpos := chartDensityOnE_pos g x hz
  have hd : DifferentiableAt ℝ (Integral.Measure.chartDensityOnE g x) z :=
    ((Integral.Measure.chartDensityOnE_contDiffOn g x).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hz)).differentiableAt (by simp)
  have hlog := hd.hasFDerivAt.log hpos.ne'
  unfold logDensityE
  rw [hlog.fderiv]
  change _ = (Integral.Measure.chartDensityOnE g x z)⁻¹ *
    Tensor.Coordinates.partialDeriv i (Integral.Measure.chartDensityOnE g x) z
  rw [hJ]
  field_simp

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The contracted derivative of the Christoffel symbols is the Hessian of the logarithmic
chart density, at the image of the centre. -/
theorem sum_partialDeriv_chartChristoffel_diag (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (i k : Fin (Module.finrank ℝ E)) :
    ∑ j, Tensor.Coordinates.partialDeriv k (chartChristoffel g x i j j)
        (extChartAt 𝓘(ℝ, E) x x) =
      fderiv ℝ (fderiv ℝ (logDensityE g x)) (extChartAt 𝓘(ℝ, E) x x)
        (Tensor.Coordinates.chartModelBasis E k) (Tensor.Coordinates.chartModelBasis E i) := by
  have hz₀ := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hsum : HasFDerivAt (fun z => ∑ j, chartChristoffel g x i j j z)
      (∑ j, fderiv ℝ (chartChristoffel g x i j j) (extChartAt 𝓘(ℝ, E) x x))
      (extChartAt 𝓘(ℝ, E) x x) :=
    HasFDerivAt.fun_sum fun j _ =>
      (chartChristoffel_differentiableAt_center g x i j j).hasFDerivAt
  have heq : (fun z => ∑ j, chartChristoffel g x i j j z) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      (fun z => fderiv ℝ (logDensityE g x) z (Tensor.Coordinates.chartModelBasis E i)) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hz₀] with z hz
    exact sum_chartChristoffel_diag_eq g x i hz
  have hL2 : DifferentiableAt ℝ (fderiv ℝ (logDensityE g x)) (extChartAt 𝓘(ℝ, E) x x) :=
    (((logDensityE_contDiffOn g x).fderiv_of_isOpen (isOpen_extChartAt_target x)
      (m := ∞) (by simp)).contDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hz₀)).differentiableAt (by simp)
  have h1 : ∑ j, Tensor.Coordinates.partialDeriv k (chartChristoffel g x i j j)
        (extChartAt 𝓘(ℝ, E) x x) =
      fderiv ℝ (fun z => ∑ j, chartChristoffel g x i j j z) (extChartAt 𝓘(ℝ, E) x x)
        (Tensor.Coordinates.chartModelBasis E k) := by
    rw [hsum.fderiv, sum_apply]
    rfl
  rw [h1, heq.fderiv_eq, fderiv_clm_apply hL2 (differentiableAt_const _)]
  simp

omit [FiniteDimensional ℂ E] in
/-- A continuous bilinear form in the coordinates of the fixed basis. -/
theorem sum_repr_bilin [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) (a b : E) :
    ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr b i *
        (Tensor.Coordinates.chartModelBasis E).repr a k *
        B (Tensor.Coordinates.chartModelBasis E k) (Tensor.Coordinates.chartModelBasis E i) =
      B a b := by
  conv_rhs => rw [← (Tensor.Coordinates.chartModelBasis E).sum_repr a,
    ← (Tensor.Coordinates.chartModelBasis E).sum_repr b]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- Reordering of a weighted threefold sum. -/
theorem sum_weighted_comm3 {ι : Type*} [Fintype ι] (α : ι → ι → ℝ) (X : ι → ι → ι → ℝ) :
    ∑ i, ∑ k, α i k * ∑ j, X i k j = ∑ j, ∑ i, ∑ k, α i k * X i k j := by
  simp only [Finset.mul_sum]
  calc ∑ i, ∑ k, ∑ j, α i k * X i k j
      = ∑ i, ∑ j, ∑ k, α i k * X i k j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, α i k * X i k j := Finset.sum_comm

/-- Reordering of a weighted fourfold sum. -/
theorem sum_weighted_comm4 {ι : Type*} [Fintype ι] (α : ι → ι → ℝ) (s : ι → ι → ℝ)
    (Y : ι → ι → ι → ℝ) :
    ∑ i, ∑ k, α i k * ∑ j, ∑ m, s j m * Y i k m =
      ∑ j, ∑ m, s j m * ∑ i, ∑ k, α i k * Y i k m := by
  simp only [Finset.mul_sum]
  calc ∑ i, ∑ k, ∑ j, ∑ m, α i k * (s j m * Y i k m)
      = ∑ i, ∑ j, ∑ k, ∑ m, α i k * (s j m * Y i k m) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, ∑ m, α i k * (s j m * Y i k m) := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ m, ∑ k, α i k * (s j m * Y i k m) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ m, ∑ i, ∑ k, α i k * (s j m * Y i k m) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ m, ∑ i, ∑ k, s j m * (α i k * Y i k m) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The pinned chart Ricci tensor, split into its four sums. -/
theorem chartRicciTensor_split (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (i k : Fin (Module.finrank ℝ E)) (z : E) :
    chartRicciTensor g x i k z =
      (∑ j, Tensor.Coordinates.partialDeriv j (chartChristoffel g x i k j) z) -
        (∑ j, Tensor.Coordinates.partialDeriv k (chartChristoffel g x i j j) z) +
        (∑ j, ∑ m, chartChristoffel g x j m j z * chartChristoffel g x i k m z) -
        ∑ j, ∑ m, chartChristoffel g x k m j z * chartChristoffel g x i j m z := by
  simp only [chartRicciTensor_def, chartRiemannTensor_def, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

end Components

section Main

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ N]

omit [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] in
/-- The four sums of the chart Ricci tensor against weights `α`. -/
theorem sum_weight_chartRicci (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (α : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) (z : E) :
    ∑ i, ∑ k, α i k * chartRicciTensor g x i k z =
      (∑ j, ∑ i, ∑ k, α i k *
          Tensor.Coordinates.partialDeriv j (chartChristoffel g x i k j) z) -
        (∑ i, ∑ k, α i k *
          ∑ j, Tensor.Coordinates.partialDeriv k (chartChristoffel g x i j j) z) +
        (∑ j, ∑ m, chartChristoffel g x j m j z *
          ∑ i, ∑ k, α i k * chartChristoffel g x i k m z) -
        ∑ i, ∑ k, α i k *
          ∑ j, ∑ m, chartChristoffel g x k m j z * chartChristoffel g x i j m z := by
  simp only [chartRicciTensor_split, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [sum_weighted_comm3 α
      (fun i k j => Tensor.Coordinates.partialDeriv j (chartChristoffel g x i k j) z),
    sum_weighted_comm4 α (fun j m => chartChristoffel g x j m j z)
      (fun i k m => chartChristoffel g x i k m z)]

omit [T2Space N] in
/-- The antisymmetrized chart Ricci tensor of a Kähler metric at the centre of the chart: only
the Hessian of the logarithmic density survives. -/
theorem sum_chartRicci_swap_I (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) (u w : E) :
    (∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr w i *
          (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • u) k *
          chartRicciTensor g x i k (extChartAt 𝓘(ℝ, E) x x)) -
        ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr u i *
          (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • w) k *
          chartRicciTensor g x i k (extChartAt 𝓘(ℝ, E) x x) =
      fderiv ℝ (fderiv ℝ (logDensityE g x)) (extChartAt 𝓘(ℝ, E) x x) (Complex.I • w) u -
        fderiv ℝ (fderiv ℝ (logDensityE g x)) (extChartAt 𝓘(ℝ, E) x x) (Complex.I • u) w := by
  have hz₀ := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  rw [sum_weight_chartRicci g x, sum_weight_chartRicci g x]
  -- the divergence terms agree
  have h1 : (∑ j, ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr w i *
        (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • u) k *
        Tensor.Coordinates.partialDeriv j (chartChristoffel g x i k j)
          (extChartAt 𝓘(ℝ, E) x x)) =
      ∑ j, ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr u i *
        (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • w) k *
        Tensor.Coordinates.partialDeriv j (chartChristoffel g x i k j)
          (extChartAt 𝓘(ℝ, E) x x) :=
    Finset.sum_congr rfl fun j _ => sum_partialDeriv_chartChristoffel_swap_I g hg hc x u w j j
  -- the Hessian terms
  have h2 : ∀ a b : E, (∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr b i *
        (Tensor.Coordinates.chartModelBasis E).repr a k *
        ∑ j, Tensor.Coordinates.partialDeriv k (chartChristoffel g x i j j)
          (extChartAt 𝓘(ℝ, E) x x)) =
      fderiv ℝ (fderiv ℝ (logDensityE g x)) (extChartAt 𝓘(ℝ, E) x x) a b := by
    intro a b
    rw [← sum_repr_bilin
      (fderiv ℝ (fderiv ℝ (logDensityE g x)) (extChartAt 𝓘(ℝ, E) x x)) a b]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [sum_partialDeriv_chartChristoffel_diag g x i k]
  -- the terms `DL(Γ)` agree
  have h3 : (∑ j, ∑ m, chartChristoffel g x j m j (extChartAt 𝓘(ℝ, E) x x) *
        ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr w i *
          (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • u) k *
          chartChristoffel g x i k m (extChartAt 𝓘(ℝ, E) x x)) =
      ∑ j, ∑ m, chartChristoffel g x j m j (extChartAt 𝓘(ℝ, E) x x) *
        ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr u i *
          (Tensor.Coordinates.chartModelBasis E).repr (Complex.I • w) k *
          chartChristoffel g x i k m (extChartAt 𝓘(ℝ, E) x x) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by
      rw [sum_chartChristoffel_swap_I g hg hc x hz₀ u w m]
  -- the quadratic terms agree
  have h4 : ∀ a b : E, (∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr b i *
        (Tensor.Coordinates.chartModelBasis E).repr a k *
        ∑ j, ∑ m, chartChristoffel g x k m j (extChartAt 𝓘(ℝ, E) x x) *
          chartChristoffel g x i j m (extChartAt 𝓘(ℝ, E) x x)) =
      LinearMap.trace ℝ E (christoffelEndo g x (extChartAt 𝓘(ℝ, E) x x) a ∘ₗ
        christoffelEndo g x (extChartAt 𝓘(ℝ, E) x x) b) := by
    intro a b
    rw [← sum_quadratic_eq_trace g x (extChartAt 𝓘(ℝ, E) x x) a b]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2 (Complex.I • u) w, h2 (Complex.I • w) u, h3, h4 (Complex.I • u) w,
    h4 (Complex.I • w) u, trace_christoffelEndo_swap_I g hg hc x hz₀ u w]
  ring

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] in
/-- The centred chart identification of the tangent space with the model is the identity. -/
theorem centeredChartTangentEquiv_eq (x : N) (v : TangentSpace 𝓘(ℝ, E) x) :
    Tensor.Coordinates.centeredChartTangentEquiv (I := 𝓘(ℝ, E)) x v = (v : E) :=
  ((Tensor.Coordinates.centeredChartTangentEquiv (I := 𝓘(ℝ, E)) x).symm_apply_eq.mp
    (Tensor.Coordinates.centeredChartTangentEquiv_symm_apply (I := 𝓘(ℝ, E)) x (v : E))).symm

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The pinned chart formula for the Ricci tensor, in the coordinates of the fixed basis. -/
theorem ricciTensor_eq_sum_chart (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    ricciTensor g x v w =
      ∑ i, ∑ k, (Tensor.Coordinates.chartModelBasis E).repr (w : E) i *
        (Tensor.Coordinates.chartModelBasis E).repr (v : E) k *
        chartRicciTensor g x i k (extChartAt 𝓘(ℝ, E) x x) := by
  rw [ricciTensor_eq_chartRicciSwap_of_basis_identity g x
    (chartRiemannBasisIdentity_holds g x) v w]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Tensor.Coordinates.centeredChartTangentBasis_repr,
    Tensor.Coordinates.centeredChartTangentBasis_repr, centeredChartTangentEquiv_eq,
    centeredChartTangentEquiv_eq]
  ring

/-- The Ricci form of a Kähler metric at a point is the alternating Hessian of the logarithm
of the density of the preferred chart at that point:
`Ric(Ju, w) = ½ (D²L(u, i w) − D²L(w, i u))`. In holomorphic coordinates this is
`R_{αβ̄} = −∂_α ∂_β̄ log det (g_{γδ̄})`. -/
theorem ricciFormAt_eq_hessian (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) (u w : E) :
    ricciFormAt g x (u : TangentSpace 𝓘(ℝ, E) x) (w : TangentSpace 𝓘(ℝ, E) x) =
      (fderiv ℝ (fderiv ℝ (logDensityE g x)) (extChartAt 𝓘(ℝ, E) x x) u (Complex.I • w) -
        fderiv ℝ (fderiv ℝ (logDensityE g x)) (extChartAt 𝓘(ℝ, E) x x) w (Complex.I • u)) /
        2 := by
  have hJu : (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x u : E) =
      Complex.I • u := FCapacityNineConsumers.canonicalRealTangentJ_eq_smul x u
  have hJw : (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x w : E) =
      Complex.I • w := FCapacityNineConsumers.canonicalRealTangentJ_eq_smul x w
  have hA := ricciTensor_eq_sum_chart g x
    (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x u) w
  have hB := ricciTensor_eq_sum_chart g x
    (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x w) u
  rw [hJu] at hA
  rw [hJw] at hB
  have hswap := sum_chartRicci_swap_I g hg hc x u w
  rw [← hA, ← hB] at hswap
  have hneg : ricciTensor g x (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x w) u =
      -ricciTensor g x (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x u) w := by
    have h3 := CanonicalKahlerRicciCompatibility.ricciTensor_canonicalJ g hg hc x u
      (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x w)
    rw [ComplexManifold.canonicalRealTangentJ_sq x w] at h3
    have hn : ricciTensor g x (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x u)
        (-w) =
        -ricciTensor g x (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x u) w :=
      (ricciTensor g x _).map_neg _
    have h4 : -ricciTensor g x (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x u) w =
        ricciTensor g x u (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x w) :=
      hn.symm.trans h3
    exact (ricciTensor_symm g x _ u).trans h4.symm
  rw [hJu, hJw] at hneg
  have hs := ((logDensityE_contDiffOn g x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).isSymmSndFDerivAt
    (by simp)
  have e1 := hs (Complex.I • w) u
  have e2 := hs (Complex.I • u) w
  unfold ricciFormAt
  rw [hJu]
  linarith

end Main

end FCapacityPotentialRicciFlowProof

end

/-! ## Part 11: Proof of G5: the relative Kähler Ricci formula -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative

namespace FCapacityPotentialRicciFlowProof

universe uE uN

section LinearChart

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

/-- The preferred chart at `x` followed by a complex linear identification of the model with
`Model n`. -/
def linearChart {n : ℕ} (L : E ≃L[ℂ] Model n) (x : N) : OpenPartialHomeomorph N (Model n) :=
  (chartAt E x).trans L.toHomeomorph.toOpenPartialHomeomorph

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The derivative of the linear chart is `L` composed with the derivative of the preferred
chart. -/
theorem mfderiv_linearChart {n : ℕ} (L : E ≃L[ℂ] Model n) (x : N) {y : N}
    (hy : y ∈ (chartAt E x).source) (v : TangentSpace 𝓘(ℝ, E) y) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) (linearChart L x) y v =
      L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y v) := by
  let Lr : E →L[ℝ] Model n := (L : E →L[ℂ] Model n).restrictScalars ℝ
  have hc : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ N :=
    IsManifold.chart_mem_maximalAtlas x
  have hcr : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N :=
    ComplexManifold.maximalAtlas_real hc
  have hLr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Model n) ∞ Lr := Lr.contDiff.contMDiff
  have hcy : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y :=
    ((contMDiffOn_of_mem_maximalAtlas hcr).contMDiffAt
      ((chartAt E x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hLy : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Model n) Lr (chartAt E x y) :=
    hLr.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) (linearChart L x) y =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) Lr (chartAt E x y)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y) := mfderiv_comp y hLy hcy
  have hLd : ∀ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) Lr (chartAt E x y) w = L w := by
    intro w
    rw [mfderiv_eq_fderiv, Lr.fderiv]
    rfl
  rw [hcomp]
  exact hLd _

omit [FiniteDimensional ℂ E] in
/-- The linear chart is a standard chart of the canonical complex structure. (The proof of
the pinned `exists_isStandardChartFor_canonicalRealTangentJ`, for a given `L`.) -/
theorem isStandardChartFor_linearChart {n : ℕ} (L : E ≃L[ℂ] Model n) (x : N) :
    IsStandardChartFor (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) n
      (linearChart L x) := by
  let Lr : E →L[ℝ] Model n := (L : E →L[ℂ] Model n).restrictScalars ℝ
  let Ls : Model n →L[ℝ] E := (L.symm : Model n →L[ℂ] E).restrictScalars ℝ
  have hc : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ N :=
    IsManifold.chart_mem_maximalAtlas x
  have hcr : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N :=
    ComplexManifold.maximalAtlas_real hc
  have hLr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Model n) ∞ Lr := Lr.contDiff.contMDiff
  have hLs : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ Ls := Ls.contDiff.contMDiff
  refine ⟨?_, ?_, ?_⟩
  · have h := hLr.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hcr)
    exact h.mono fun z hz => hz.1
  · have h := (contMDiffOn_symm_of_mem_maximalAtlas hcr).comp hLs.contMDiffOn
      (s := L '' (chartAt E x).target) (by
        rintro _ ⟨z, hz, rfl⟩
        simpa [Ls] using hz)
    refine h.congr_mono (fun z _ => rfl) ?_
    intro z hz
    simp only [linearChart, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, Set.univ_inter, Set.mem_preimage] at hz
    exact ⟨L.symm z, hz, by simp⟩
  · intro y hy v
    have hy' : y ∈ (chartAt E x).source := hy.1
    have hJ := ComplexManifold.chartDerivative_canonicalRealTangentJ hc hy' v
    rw [mfderiv_linearChart L x hy', mfderiv_linearChart L x hy']
    change L (ComplexManifold.chartDerivative (chartAt E x) y
        (ComplexManifold.canonicalRealTangentJ y v)) =
      complexJ n (L (ComplexManifold.chartDerivative (chartAt E x) y v))
    rw [hJ, L.map_smul]
    rfl

omit [FiniteDimensional ℂ E] in
/-- The flat `ddᶜ` on the complex model space `E`, on a pair of vectors: the alternating real
Hessian with the normalization of the pinned `ddC` (`ddC_apply`). -/
def modelDdc (F : E → ℝ) (z u w : E) : ℝ :=
  -(fderiv ℝ (fderiv ℝ F) z u (Complex.I • w) - fderiv ℝ (fderiv ℝ F) z w (Complex.I • u)) / 2

/-- `ddᶜ` of a global function at a point is the flat `ddᶜ` of the function read in the
preferred chart at that point. -/
theorem manifoldDdc_eq_modelDdc (f : N → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) f hf x ![u, w] =
      modelDdc (E := E) (fun z : E => f ((extChartAt 𝓘(ℝ, E) x).symm z))
        (extChartAt 𝓘(ℝ, E) x x) u w := by
  have hfin : Module.finrank ℂ E = Module.finrank ℂ (Model (Module.finrank ℂ E)) := by simp
  let L : E ≃L[ℂ] Model (Module.finrank ℂ E) := ContinuousLinearEquiv.ofFinrankEq hfin
  let Ls : Model (Module.finrank ℂ E) ≃L[ℝ] E :=
    { L.symm.toLinearEquiv.restrictScalars ℝ with
      continuous_toFun := L.symm.continuous
      continuous_invFun := L.continuous }
  have he := isStandardChartFor_linearChart L x
  have hx : x ∈ (linearChart L x).source := by simp [linearChart]
  have hd : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) (linearChart L x) x v = L v := by
    intro v
    rw [mfderiv_linearChart L x (mem_chart_source E x)]
    exact congrArg (fun y : E => L y)
      (FCapacityNineConsumers.mfderiv_chartAt_self (E := E) x v)
  have hcomp : (f ∘ (linearChart L x).symm) =
      (fun z : E => f ((extChartAt 𝓘(ℝ, E) x).symm z)) ∘ Ls := by
    funext z
    simp [linearChart, Ls]
  have hex : linearChart L x x = L (extChartAt 𝓘(ℝ, E) x x) := by simp [linearChart]
  have h1 : Ls (L (extChartAt 𝓘(ℝ, E) x x)) = extChartAt 𝓘(ℝ, E) x x := L.symm_apply_apply _
  let uE : E := u
  let wE : E := w
  have h3 : ∀ v : E, Ls (complexJ (Module.finrank ℂ E) (L v)) = Complex.I • v := by
    intro v
    change L.symm (Complex.I • L v) = Complex.I • v
    rw [map_smul, L.symm_apply_apply]
  have ha : Ls (L u) = uE := L.symm_apply_apply uE
  have hb : Ls (L w) = wE := L.symm_apply_apply wE
  have hc : Ls (complexJ (Module.finrank ℂ E) (L w)) = Complex.I • wE := h3 wE
  have hd' : Ls (complexJ (Module.finrank ℂ E) (L u)) = Complex.I • uE := h3 uE
  rw [manifoldDdc_apply_of_isStandardChartFor _ he hf hx, hd u, hd w, hcomp, hex, ddC_apply,
    ContinuousLinearEquiv.comp_right_fderiv_fderiv Ls,
    ContinuousLinearEquiv.comp_right_fderiv_fderiv Ls, h1]
  rw [ha, hb, hc, hd']
  rfl

omit [FiniteDimensional ℂ E] in
/-- The flat `ddᶜ` of a function that is a difference of two smooth functions on an open
set. -/
theorem modelDdc_sub_of_eqOn {F A B : E → ℝ} {z : E} {s : Set E} (hs : IsOpen s) (hz : z ∈ s)
    (hA : ContDiffOn ℝ ∞ A s) (hB : ContDiffOn ℝ ∞ B s) (hF : ∀ y ∈ s, F y = A y - B y)
    (u w : E) : modelDdc F z u w = modelDdc A z u w - modelDdc B z u w := by
  have hAd : ∀ y ∈ s, DifferentiableAt ℝ A y := fun y hy =>
    (hA.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)
  have hBd : ∀ y ∈ s, DifferentiableAt ℝ B y := fun y hy =>
    (hB.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)
  have h1 : fderiv ℝ F =ᶠ[𝓝 z] fun y => fderiv ℝ A y - fderiv ℝ B y := by
    filter_upwards [hs.mem_nhds hz] with y hy
    have hFy : F =ᶠ[𝓝 y] fun y' => A y' - B y' := by
      filter_upwards [hs.mem_nhds hy] with y' hy'
      exact hF y' hy'
    rw [hFy.fderiv_eq]
    exact fderiv_fun_sub (hAd y hy) (hBd y hy)
  have hA2 : DifferentiableAt ℝ (fderiv ℝ A) z :=
    ((hA.fderiv_of_isOpen hs (m := ∞) (by simp)).contDiffAt (hs.mem_nhds hz)).differentiableAt
      (by simp)
  have hB2 : DifferentiableAt ℝ (fderiv ℝ B) z :=
    ((hB.fderiv_of_isOpen hs (m := ∞) (by simp)).contDiffAt (hs.mem_nhds hz)).differentiableAt
      (by simp)
  have h2 : fderiv ℝ (fderiv ℝ F) z = fderiv ℝ (fderiv ℝ A) z - fderiv ℝ (fderiv ℝ B) z := by
    rw [h1.fderiv_eq]
    exact fderiv_fun_sub hA2 hB2
  unfold modelDdc
  rw [h2]
  simp only [sub_apply]
  ring

end LinearChart

section Relative

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ N]

/-- The Ricci form of a Kähler metric at `x` is minus the flat `ddᶜ` of the logarithm of the
density of the preferred chart at `x`. -/
theorem ricciFormAt_eq_neg_modelDdc (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    ricciFormAt g x u w =
      -modelDdc (E := E) (logDensityE g x) (extChartAt 𝓘(ℝ, E) x x) u w := by
  have h := ricciFormAt_eq_hessian g hg hc x u w
  rw [h]
  unfold modelDdc
  ring

/-- G5 for one pair of Kähler metrics. -/
theorem ricciFormAt_sub_eq (g gh : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (ω₁ h : DifferentialForm 𝓘(ℝ, E) N 2) (f : N → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (hm : MetricOfForm g ω₁) (hmh : MetricOfForm gh h)
    (hc₁ : DifferentialForm.exteriorDerivative ω₁ = 0)
    (hch : DifferentialForm.exteriorDerivative h = 0)
    (hfeq : ∀ x, f x = Real.log (volumeRatio ω₁ h x)) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    ricciFormAt g x u w - ricciFormAt gh x u w =
      -(manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) f hf x
        ![u, w]) := by
  have hcg : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) =
      0 := by
    rw [metricOfForm_canonicalFundamentalForm hm]
    exact hc₁
  have hcgh : DifferentialForm.exteriorDerivative
      (ComplexManifold.canonicalFundamentalForm gh) = 0 := by
    rw [metricOfForm_canonicalFundamentalForm hmh]
    exact hch
  have hF : ∀ z ∈ (extChartAt 𝓘(ℝ, E) x).target,
      f ((extChartAt 𝓘(ℝ, E) x).symm z) = logDensityE g x z - logDensityE gh x z := by
    intro z hz
    have hy : (extChartAt 𝓘(ℝ, E) x).symm z ∈ (chartAt E x).source := by
      simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) x).map_target hz
    rw [hfeq, ← metricDensityRatio_eq_volumeRatio g gh ω₁ h hm hmh,
      metricDensityRatio_eq_chart gh g x hy,
      Real.log_div (Integral.Measure.chartDensity_pos g x hy).ne'
        (Integral.Measure.chartDensity_pos gh x hy).ne']
    rfl
  rw [ricciFormAt_eq_neg_modelDdc g (metricOfForm_hermitian hm) hcg x u w,
    ricciFormAt_eq_neg_modelDdc gh (metricOfForm_hermitian hmh) hcgh x u w,
    manifoldDdc_eq_modelDdc f hf x u w]
  have hsub := modelDdc_sub_of_eqOn (isOpen_extChartAt_target x) (mem_extChartAt_target x)
    (logDensityE_contDiffOn g x) (logDensityE_contDiffOn gh x) hF u w
  linarith

end Relative

/-- G5. -/
theorem kahlerRelativeRicciContract : KahlerRelativeRicciContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J g gh ω₁ h f hf hm hmh hc₁ hch hfeq x u w
  exact ricciFormAt_sub_eq g gh ω₁ h f hf hm hmh hc₁ hch hfeq x u w

end FCapacityPotentialRicciFlowProof

end

/-! ## Part 12: Proof of G6, G7 and G8: the potential flow is the Ricci flow -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative

namespace FCapacityPotentialRicciFlowProof

universe uE uN

section Gauge

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ N]

local notation "Jc" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

/-- The gauge identity at one time: with `χ = −2ρ(Ω)`, `Ω = F hⁿ`, `h` Kähler, and
`v = 2 log (ωⁿ / Ω)` for the closed form `ω` with metric `g`, `χ + ddᶜ v = −2 ρ(g)` on every
pair of vectors. -/
theorem gauge_form_eq (h χ ω₁ : DifferentialForm 𝓘(ℝ, E) N 2)
    (gh g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (F : N → ℝ)
    (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F x)))
    (v : N → ℝ) (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v)
    (hmh : MetricOfForm gh h) (hch : DifferentialForm.exteriorDerivative h = 0)
    (hF : ∀ x, 0 < F x)
    (hχ : ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
      χ x ![u, w] = -2 * (ricciFormAt gh x u w -
        manifoldDdc Jc (fun y : N => Real.log (F y)) hLF x ![u, w]))
    (hcω : DifferentialForm.exteriorDerivative ω₁ = 0)
    (hveq : ∀ x, v x = 2 * Real.log (volumeRatio ω₁ h x / F x))
    (hm : MetricOfForm g ω₁) (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    (χ + manifoldDdc Jc v hv) x ![u, w] = -2 * ricciFormAt g x u w := by
  have hr : ∀ y, 0 < volumeRatio ω₁ h y := fun y =>
    volumeRatio_pos (metricOfForm_isReal11 hm) (metricOfForm_posAt hm y)
      (metricOfForm_isReal11 hmh) (metricOfForm_posAt hmh y)
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y : N => Real.log (F y) + 1 / 2 * v y + 0) :=
    (hLF.add (contMDiff_const.mul hv)).add contMDiff_const
  have hfeq : ∀ y, Real.log (F y) + 1 / 2 * v y + 0 = Real.log (volumeRatio ω₁ h y) := by
    intro y
    rw [hveq y, Real.log_div (hr y).ne' (hF y).ne']
    ring
  have h5 := ricciFormAt_sub_eq g gh ω₁ h _ hf hm hmh hcω hch hfeq x u w
  rw [manifoldDdc_affine hLF hv (1 / 2) 0 hf, form_add_apply, form_smul_apply] at h5
  rw [form_add_apply, hχ x u w]
  linarith

end Gauge

/-- G6. -/
theorem metricTimeDerivativeContract : MetricTimeDerivativeContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J χ α φ hφ v hv g T hT hα hjoint hder hm τ hτ x u w
  have hτI : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2⟩
  have hddc := FCapacityPotentialTimeEvolution.manifoldDdcTimeDerivative E N φ hφ (v τ) (hv τ)
    0 T τ hT hτI hjoint (hder τ hτ) x u (J x w)
  have hsum := (hα τ hτ x u (J x w)).add hddc
  refine hsum.congr (fun s hs => ?_) ?_
  · rw [hm s hs x u w]
    rfl
  · rw [hm τ hτI x u w]
    rfl

/-- G7. -/
theorem potentialRicciFlowContract : PotentialRicciFlowContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J h χ gh α F hLF φ hφ v hv g T hT hmh hch hF hχ hα hcα hjoint hder hveq hm τ hτ x u w
  have hτI : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2⟩
  have hcω : DifferentialForm.exteriorDerivative (α τ + manifoldDdc J (φ τ) (hφ τ)) = 0 := by
    rw [DifferentialForm.exteriorDerivative_add, hcα τ hτI, exteriorDerivative_manifoldDdc,
      add_zero]
  have h6 := metricTimeDerivativeContract E N χ α φ hφ v hv g T hT hα hjoint hder hm τ hτ x u w
  have hgauge := gauge_form_eq h χ (α τ + manifoldDdc J (φ τ) (hφ τ)) gh (g τ) F hLF (v τ)
    (hv τ) hmh hch hF hχ hcω (hveq τ hτ) (hm τ hτI) x u (J x w)
  have hcg : DifferentialForm.exteriorDerivative
      (ComplexManifold.canonicalFundamentalForm (g τ)) = 0 := by
    rw [metricOfForm_canonicalFundamentalForm (hm τ hτI)]
    exact hcω
  have hric : ricciFormAt (g τ) x u (J x w) = ricciTensor (g τ) x u w :=
    CanonicalKahlerRicciCompatibility.ricciTensor_canonicalJ (g τ)
      (metricOfForm_hermitian (hm τ hτI)) hcg x u w
  rw [hgauge, hric] at h6
  exact h6

/-- G8. -/
theorem potentialScalarEvolutionContract : PotentialScalarEvolutionContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J h χ gh α F hLF φ hφ v hv g T hT hmh hch hF hχ hα hcα hjoint hder hveq hm τ hτ x
  have hτI : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2⟩
  have hcω : DifferentialForm.exteriorDerivative (α τ + manifoldDdc J (φ τ) (hφ τ)) = 0 := by
    rw [DifferentialForm.exteriorDerivative_add, hcα τ hτI, exteriorDerivative_manifoldDdc,
      add_zero]
  have hcg : DifferentialForm.exteriorDerivative
      (ComplexManifold.canonicalFundamentalForm (g τ)) = 0 := by
    rw [metricOfForm_canonicalFundamentalForm (hm τ hτI)]
    exact hcω
  have hω11 := metricOfForm_isReal11 (hm τ hτI)
  have hα11 : IsReal11 (α τ) := by
    intro y a b
    have h1 := hω11 y a b
    rw [form_add_apply, form_add_apply, isReal11_manifoldDdc (hφ τ) y a b] at h1
    linarith
  have hlem := FCapacityPotentialTimeEvolution.hasDerivWithinAt_two_log_volumeRatio_div
    (h := h) (χ := χ) (α := α) hφ (hv τ) hT hτI (hF x) (metricOfForm_isReal11 hmh)
    (metricOfForm_posAt hmh x) hα11 (hα τ hτ x) hjoint (metricOfForm_posAt (hm τ hτI) x)
    (hder τ hτ)
  have hrel := relTrace_eq_scalar (g τ) (α τ + manifoldDdc J (φ τ) (hφ τ))
    (χ + manifoldDdc J (v τ) (hv τ)) (hm τ hτI) hcg x (-2)
    (fun u w => gauge_form_eq h χ (α τ + manifoldDdc J (φ τ) (hφ τ)) gh (g τ) F hLF (v τ)
      (hv τ) hmh hch hF hχ hcω (hveq τ hτ) (hm τ hτI) x u w)
  rw [hrel] at hlem
  have hev : (fun s : ℝ => v s x) =ᶠ[𝓝[Icc (0 : ℝ) T] τ]
      (fun s : ℝ => 2 * Real.log (volumeRatio (α s + manifoldDdc J (φ s) (hφ s)) h x / F x)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hτ.1)]
      with s hs1 hs2
    exact hveq s ⟨hs2, hs1.2⟩ x
  have hfinal := hlem.congr_of_eventuallyEq hev (hveq τ hτ x)
  have hval : 2 * (-2 * metricScalarAt (g τ) x / 2) = -2 * metricScalarAt (g τ) x := by ring
  rw [hval] at hfinal
  exact hfinal

/-- The pointwise volume density decreases at the rate `R` along the potential flow. -/
theorem potentialVolumeDensityContract : PotentialVolumeDensityContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J h gh α F φ hφ v g T _hT hmh hF hveq hm hv' τ hτ x
  have hτoc : τ ∈ Ioc (0 : ℝ) T := ⟨hτ.1, hτ.2.le⟩
  have hd : HasDerivAt (fun s : ℝ => v s x) (-2 * metricScalarAt (g τ) x) τ :=
    (hv' τ hτoc x).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  have hev : (fun s : ℝ => metricDensityRatio gh (g s) x) =ᶠ[𝓝 τ]
      (fun s : ℝ => F x * Real.exp (v s x / 2)) := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
    have hsoc : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
    have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le⟩
    have hr := volumeRatio_pos (metricOfForm_isReal11 (hm s hsI))
      (metricOfForm_posAt (hm s hsI) x) (metricOfForm_isReal11 hmh) (metricOfForm_posAt hmh x)
    rw [metricDensityRatio_eq_volumeRatio (g s) gh _ h (hm s hsI) hmh x, hveq s hsoc x,
      mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.exp_log (div_pos hr (hF x)),
      mul_div_cancel₀ _ (hF x).ne']
  have hexp : HasDerivAt (fun s : ℝ => F x * Real.exp (v s x / 2))
      (F x * (Real.exp (v τ x / 2) * (-2 * metricScalarAt (g τ) x / 2))) τ :=
    ((hd.div_const 2).exp).const_mul (F x)
  have hmain := hexp.congr_of_eventuallyEq hev
  have hτeq : metricDensityRatio gh (g τ) x = F x * Real.exp (v τ x / 2) := hev.self_of_nhds
  have hval : F x * (Real.exp (v τ x / 2) * (-2 * metricScalarAt (g τ) x / 2)) =
      -metricScalarAt (g τ) x * metricDensityRatio gh (g τ) x := by
    rw [hτeq]
    ring
  rw [hval] at hmain
  exact hmain

end FCapacityPotentialRicciFlowProof

end

/-! ## Part 13: The flat and quartic models -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityNineConsumers
open FCapacityPotentialTimeEvolution
open FCapacityPotentialTimeEvolutionSupplement
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative
open FCapacityPotentialRicciFlowConsumers

namespace FCapacityPotentialRicciFlowProof

universe uE uN

/-! ## 1. General lemmas -/

section General

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ N]

local notation "Jc" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

/-- `Ric(U, W) = −ρ(JU, W)`. -/
theorem ricciTensor_eq_neg_ricciFormAt (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    ricciTensor g x u w = -ricciFormAt g x (Jc x u) w := by
  unfold ricciFormAt
  rw [ComplexManifold.canonicalRealTangentJ_sq x u, map_neg]
  exact (neg_neg _).symm

omit [FiniteDimensional ℂ E] [T2Space N] in
/-- `ω(JU, W) = −g(U, W)` for a compatible metric. -/
theorem form_canonicalJ_left {g : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {ω₁ : DifferentialForm 𝓘(ℝ, E) N 2} (h : MetricOfForm g ω₁) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) : ω₁ x ![Jc x u, w] = -g.inner x u w := by
  rw [metricOfForm_form_eq h x (Jc x u) w, ComplexManifold.canonicalRealTangentJ_sq x u, map_neg]
  rfl

omit [T2Space N] in
/-- `ddᶜ` depends on the function only. -/
theorem manifoldDdc_of_eq {f f' : N → ℝ} (e : f = f') (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f') :
    manifoldDdc Jc f hf = manifoldDdc Jc f' hf' := by
  subst e
  rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [TopologicalSpace N] [ChartedSpace E N] in
/-- The flat `ddᶜ` of a constant vanishes. -/
theorem modelDdc_const (c : ℝ) (z u w : E) : modelDdc (fun _ : E => c) z u w = 0 := by
  unfold modelDdc
  simp

end General

/-! ## 2. The flat model -/

section Flat

variable (n : ℕ)

local notation "Jn" => ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)

/-- A metric of `Model n` whose coefficients do not depend on the point has a constant chart
density in the chart of any point. -/
theorem chartDensityOnE_eq_of_inner_const (g : SmoothRiemannianMetric 𝓘(ℝ, Model n) (Model n))
    (B : Model n → Model n → ℝ) (hB : ∀ z u w : Model n, g.inner z u w = B u w)
    (x z z' : Model n) :
    Integral.Measure.chartDensityOnE g x z = Integral.Measure.chartDensityOnE g x z' := by
  unfold Integral.Measure.chartDensityOnE Integral.Measure.chartDensity
  refine congrArg (fun A : Matrix (Fin (Module.finrank ℝ (Model n)))
    (Fin (Module.finrank ℝ (Model n))) ℝ => Real.sqrt A.det) ?_
  ext i j
  rw [Tensor.Coordinates.chartGramMatrix_apply, Tensor.Coordinates.chartGramMatrix_apply]
  unfold Tensor.Coordinates.chartBasisVecFiber
  rw [TangentBundle.symmL_model_space, TangentBundle.symmL_model_space]
  exact (hB _ _ _).trans (hB _ _ _).symm

/-- A Kähler metric of `Model n` with constant coefficients has zero Ricci tensor. -/
theorem ricciTensor_eq_zero_of_inner_const (g : SmoothRiemannianMetric 𝓘(ℝ, Model n) (Model n))
    (hg : CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (B : Model n → Model n → ℝ) (hB : ∀ z u w : Model n, g.inner z u w = B u w)
    (z : Model n) (u w : TangentSpace 𝓘(ℝ, Model n) z) : ricciTensor g z u w = 0 := by
  have hconst : logDensityE g z = fun _ => logDensityE g z z := by
    funext y
    unfold logDensityE
    rw [chartDensityOnE_eq_of_inner_const n g B hB z y z]
  have hF : ∀ a b : TangentSpace 𝓘(ℝ, Model n) z, ricciFormAt g z a b = 0 := by
    intro a b
    rw [ricciFormAt_eq_neg_modelDdc g hg hc z a b, hconst]
    exact neg_eq_zero.mpr (modelDdc_const _ _ _ _)
  rw [ricciTensor_eq_neg_ricciFormAt, hF, neg_zero]

variable (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))

/-- A metric compatible with the standard form is twice the real inner product. -/
theorem inner_eq_of_metricOfForm_normSq {g : SmoothRiemannianMetric 𝓘(ℝ, Model n) (Model n)}
    (hm : MetricOfForm g (manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq)) (z u w : Model n) :
    g.inner z u w = 2 * inner ℝ u w := by
  have hd : ∀ v : Model n, g.inner z v v = 2 * ‖v‖ ^ 2 := by
    intro v
    have hJ : (Jn z v : Model n) = Complex.I • v := canonicalRealTangentJ_eq_smul z v
    refine (hm z v v).trans ?_
    refine (congrArg (fun b : Model n =>
      manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq z ![v, b]) hJ).trans ?_
    exact (manifoldDdc_model_apply n hsq z v (Complex.I • v)).trans (ddC_norm_sq z v)
  have h1 := hd (u + w)
  have h2 := hd u
  have h3 := hd w
  have hs : g.inner z u w = g.inner z w u := g.symm z u w
  have hadd : g.inner z (u + w) (u + w) =
      g.inner z u u + g.inner z u w + (g.inner z w u + g.inner z w w) :=
    (congrArg (fun L : Model n →L[ℝ] ℝ => L (u + w)) ((g.inner z).map_add u w)).trans
      (congrArg₂ (· + ·) ((g.inner z u).map_add u w) ((g.inner z w).map_add u w))
  have hn : ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u w + ‖w‖ ^ 2 := norm_add_sq_real u w
  linarith

/-- A metric compatible with the standard form has zero Ricci tensor. -/
theorem ricciTensor_eq_zero_of_metricOfForm_normSq
    {g : SmoothRiemannianMetric 𝓘(ℝ, Model n) (Model n)}
    (hm : MetricOfForm g (manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq)) (z : Model n)
    (u w : TangentSpace 𝓘(ℝ, Model n) z) : ricciTensor g z u w = 0 := by
  refine ricciTensor_eq_zero_of_inner_const n g (metricOfForm_hermitian hm) ?_
    (fun u w => 2 * inner ℝ u w) (fun z u w => inner_eq_of_metricOfForm_normSq n hsq hm z u w)
    z u w
  rw [metricOfForm_canonicalFundamentalForm hm]
  exact exteriorDerivative_manifoldDdc _ hsq

/-- `ddᶜ (a ‖z‖²) = a • ddᶜ ‖z‖²`, for any presentation of the function. -/
theorem flat_ddc_mul (a : ℝ) {f : Model n → ℝ} (hf : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ f)
    (e : ∀ z, f z = a * ‖z‖ ^ 2) :
    manifoldDdc Jn f hf = a • manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq := by
  have e' : f = fun y : Model n => 0 + a * ‖y‖ ^ 2 := funext fun z => by rw [e z, zero_add]
  subst e'
  exact manifoldDdc_const_add_mul hsq 0 a hf

/-- The volume ratio of the standard form with itself. -/
theorem volumeRatio_normSqForm_self (z : Model n) :
    volumeRatio (manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq)
      (manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq) z = 1 :=
  ((pointwise_scaling.{0, 0} (Model n) (Model n)
    (manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq)
    (manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq)
    (manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq) z 1 one_pos).2.2
      (isReal11_manifoldDdc hsq) (posAt_normSqForm n hsq z)).1

end Flat

/-- Producer: every hypothesis of G7 at the flat data. -/
theorem flatStaticHypotheses : FlatStaticHypotheses := by
  intro n
  dsimp only
  intro hsq g₀ hm b T _
  have hLF : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞
      (fun z : Model n => Real.log (Real.exp (-(b * ‖z‖ ^ 2) / 2))) := by
    have e : (fun z : Model n => Real.log (Real.exp (-(b * ‖z‖ ^ 2) / 2))) =
        fun z : Model n => -b / 2 * ‖z‖ ^ 2 := by
      funext z
      rw [Real.log_exp]
      ring
    rw [e]
    exact (contDiff_const.mul (contDiff_norm_sq ℂ)).contMDiff
  have hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => b * τ * ‖z‖ ^ 2) :=
    fun _ => (contDiff_const.mul (contDiff_norm_sq ℂ)).contMDiff
  have hv : ∀ _ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => b * ‖z‖ ^ 2) :=
    fun _ => (contDiff_const.mul (contDiff_norm_sq ℂ)).contMDiff
  have hRic := ricciTensor_eq_zero_of_metricOfForm_normSq n hsq hm
  have hL := flat_ddc_mul n hsq (-b / 2) hLF (fun z => by rw [Real.log_exp]; ring)
  have hform : ∀ τ : ℝ, (1 - b * τ) • manifoldDdc
      (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
        (fun z : Model n => ‖z‖ ^ 2) hsq +
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
        (fun z : Model n => b * τ * ‖z‖ ^ 2) (hφ τ) =
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
        (fun z : Model n => ‖z‖ ^ 2) hsq := by
    intro τ
    rw [flat_ddc_mul n hsq (b * τ) (hφ τ) (fun _ => rfl), ← add_smul,
      show 1 - b * τ + b * τ = 1 by ring, one_smul]
  refine ⟨hLF, hφ, hv, hRic, exteriorDerivative_manifoldDdc _ hsq, fun _ => Real.exp_pos _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z u w
    have hR : ricciFormAt g₀ z u w = 0 := hRic z _ w
    rw [hR, hL, form_smul_apply, form_smul_apply]
    ring
  · intro τ _ z u u'
    exact ((((hasDerivWithinAt_id τ (Icc (0 : ℝ) T)).const_mul b).const_sub 1).mul_const
      _).congr_deriv (by rw [mul_one]; rfl)
  · intro s _
    rw [DifferentialForm.exteriorDerivative_smul, exteriorDerivative_manifoldDdc, smul_zero]
  · exact contMDiffOn_prod_of_contDiffOn (((contDiff_const.mul contDiff_fst).mul
      ((contDiff_norm_sq ℂ).comp contDiff_snd)).contDiffOn)
  · intro τ _ z
    exact (((hasDerivWithinAt_id τ (Icc (0 : ℝ) T)).const_mul b).mul_const
      (‖z‖ ^ 2)).congr_deriv (by rw [mul_one])
  · intro τ _ z
    rw [hform τ, volumeRatio_normSqForm_self n hsq z, one_div, Real.log_inv, Real.log_exp]
    ring
  · intro s _
    rw [hform s]
    exact hm

/-- Consumer of G7 at the flat data, with a moving background (`b = 1`). -/
theorem flatStaticConsumer : FlatStaticConsumer := by
  intro h7 hyp n
  dsimp only
  intro hsq g₀ hm T hT τ hτ z u w
  obtain ⟨hLF, hφ, hv, -, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hyp n hsq g₀ hm 1 T hT
  exact h7 (Model n) (Model n) _ _ g₀ _ _ hLF _ hφ _ hv (fun _ => g₀) T hT hm a2 a3 a4 a5 a6
    a7 a8 a9 a10 τ hτ z u w

/-- The flat model, produced. -/
theorem flatMetricProducer : FlatMetricProducer := by
  intro n
  dsimp only
  have hsq := normSqSmooth n
  have h11 := isReal11_manifoldDdc hsq
  have hpos := posAt_normSqForm n hsq
  have hm := metricOfForm_formMetric _ h11 hpos
  exact ⟨hsq, h11, hpos, hm, fun z u w => inner_eq_of_metricOfForm_normSq n hsq hm z u w,
    fun z u w => ricciTensor_eq_zero_of_metricOfForm_normSq n hsq hm z u w⟩

/-- The flat consumer at the produced metric. -/
theorem flatStaticProducedConsumer : FlatStaticProducedConsumer := by
  intro h7 hyp h1 n
  dsimp only
  intro hsq h11 hpos T hT τ hτ z u w
  have hm := (h1 (Model n) (Model n) _ h11 hpos).1
  exact flatStaticConsumer h7 hyp n hsq _ hm T hT τ hτ z u w

/-- The unit vector of `Model 1` has norm one. -/
theorem norm_single_one : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : Model 1)‖ = 1 := by
  simp

/-- The unit vector of `Model 1` is not zero. -/
theorem single_one_ne_zero : (EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : Model 1) ≠ 0 :=
  fun h0 => zero_ne_one ((norm_zero (E := Model 1)).symm.trans
    ((congrArg norm h0).symm.trans norm_single_one))

/-- The flat metric on the unit vector at the origin. -/
theorem flatUnitEvaluation : FlatUnitEvaluation := by
  intro hsq h11 hpos
  dsimp only
  refine ⟨single_one_ne_zero, ?_⟩
  refine (inner_eq_of_metricOfForm_normSq 1 hsq (metricOfForm_formMetric _ h11 hpos) 0 _
    _).trans ?_
  rw [real_inner_self_eq_norm_sq, norm_single_one]
  norm_num

/-! ## 3. The quartic model on `Model 1` -/

section LogQuartic

variable (n : ℕ)

/-- `log (1 + 4‖z‖²)` is smooth. -/
theorem logQuarticSmooth :
    ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => Real.log (1 + 4 * ‖z‖ ^ 2)) :=
  ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℂ))).log
    fun z => by positivity).contMDiff

/-- The derivative of `log (1 + 4‖y‖²)`. -/
theorem fderiv_logQuartic :
    fderiv ℝ (fun y : Model n => Real.log (1 + 4 * ‖y‖ ^ 2)) =
      fun y : Model n => (8 * (1 + 4 * ‖y‖ ^ 2)⁻¹) • innerSL ℝ y := by
  funext y
  have hq : HasFDerivAt (fun y : Model n => 1 + 4 * ‖y‖ ^ 2) ((4 : ℝ) • (2 • innerSL ℝ y)) y :=
    (((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_mul 4).const_add 1
  have hpos : (1 + 4 * ‖y‖ ^ 2) ≠ 0 := by positivity
  rw [(hq.log hpos).fderiv]
  ext a
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- The Hessian of `log (1 + 4‖y‖²)`. -/
theorem fderiv_fderiv_logQuartic_apply (z a b : Model n) :
    fderiv ℝ (fderiv ℝ (fun y : Model n => Real.log (1 + 4 * ‖y‖ ^ 2))) z a b =
      8 / (1 + 4 * ‖z‖ ^ 2) * inner ℝ a b -
        64 / (1 + 4 * ‖z‖ ^ 2) ^ 2 * (inner ℝ z a * inner ℝ z b) := by
  have hq : HasFDerivAt (fun y : Model n => 1 + 4 * ‖y‖ ^ 2) ((4 : ℝ) • (2 • innerSL ℝ z)) z :=
    (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul 4).const_add 1
  have hpos : (1 + 4 * ‖z‖ ^ 2) ≠ 0 := by positivity
  have hc : HasFDerivAt (fun y : Model n => 8 * (1 + 4 * ‖y‖ ^ 2)⁻¹)
      ((8 : ℝ) • (-((1 + 4 * ‖z‖ ^ 2) ^ 2)⁻¹ • ((4 : ℝ) • (2 • innerSL ℝ z)))) z :=
    ((hasDerivAt_inv hpos).comp_hasFDerivAt z hq).const_mul 8
  have hG : HasFDerivAt (fun y : Model n => innerSL ℝ y) (innerSL ℝ (E := Model n)) z :=
    (innerSL ℝ (E := Model n)).hasFDerivAt
  have e := (hc.smul hG).fderiv
  change fderiv ℝ (fun y : Model n => (8 * (1 + 4 * ‖y‖ ^ 2)⁻¹) • innerSL ℝ y) z = _ at e
  rw [fderiv_logQuartic, e]
  simp only [_root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  simp only [show ∀ u w : Model n, (innerSL ℝ u) w = inner ℝ u w from fun _ _ => rfl]
  field_simp
  ring

end LogQuartic

/-- In complex dimension one, `ddᶜ log (1 + 4‖z‖²)` is `4 (1 + 4‖z‖²)⁻²` times the standard
form. -/
theorem ddC_logQuartic_model_one (z a b : Model 1) :
    ddC (fun y : Model 1 => Real.log (1 + 4 * ‖y‖ ^ 2)) z ![a, b] =
      4 / (1 + 4 * ‖z‖ ^ 2) ^ 2 * ddC (fun y : Model 1 => ‖y‖ ^ 2) z ![a, b] := by
  have hz : ‖z‖ ^ 2 = (z 0).re ^ 2 + (z 0).im ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_model_one]
    ring
  have hq : 1 + 4 * ((z 0).re ^ 2 + (z 0).im ^ 2) ≠ 0 := by positivity
  rw [ddC_apply, ddC_apply, fderiv_fderiv_logQuartic_apply, fderiv_fderiv_logQuartic_apply,
    fderiv_fderiv_norm_sq_apply, fderiv_fderiv_norm_sq_apply, hz]
  simp only [inner_model_one, complexJ_apply, PiLp.smul_apply, smul_eq_mul, Complex.I_mul_re,
    Complex.I_mul_im]
  field_simp
  ring

/-- Producer: the hypotheses of G5 for the quartic and the standard form. -/
theorem quarticPlaneHypotheses : QuarticPlaneHypotheses := by
  intro hsq hρ
  dsimp only
  refine ⟨exteriorDerivative_manifoldDdc _ hsq, exteriorDerivative_manifoldDdc _ hρ, ?_⟩
  have e : (fun z : Model 1 => Real.log (volumeRatio
      (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1))
        (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4) hρ)
      (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1))
        (fun z : Model 1 => ‖z‖ ^ 2) hsq) z)) =
      fun z : Model 1 => Real.log (1 + 4 * ‖z‖ ^ 2) := by
    funext z
    rw [(nonconstantReferenceWitness hsq hρ).1 z]
  rw [e]
  exact logQuarticSmooth 1

/-- Consumer of G5 at the quartic and the standard metric. -/
theorem quarticPlaneRicciConsumer : QuarticPlaneRicciConsumer := by
  intro h5
  dsimp only
  intro hsq hρ g₀ g₁ hm0 hm1 hc0 hc1 hf z u w
  exact h5 (Model 1) (Model 1) g₁ g₀ _ _ _ hf hm1 hm0 hc1 hc0 (fun _ => rfl) z u w

/-- The values of the quartic model. -/
theorem quarticPlaneRicciEvaluation : QuarticPlaneRicciEvaluation := by
  intro hsq hρ hl
  dsimp only
  intro g₀ g₁ hm0 hm1
  have key := (nonconstantReferenceWitness hsq hρ).1
  have hdd : ∀ (z : Model 1) (u w : TangentSpace 𝓘(ℝ, Model 1) z),
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1))
        (fun y : Model 1 => Real.log (1 + 4 * ‖y‖ ^ 2)) hl z ![u, w] =
      4 / (1 + 4 * ‖z‖ ^ 2) ^ 2 *
        manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1))
          (fun z : Model 1 => ‖z‖ ^ 2) hsq z ![u, w] := fun z u w =>
    (manifoldDdc_model_apply 1 hl z u w).trans ((ddC_logQuartic_model_one z u w).trans
      (congrArg (fun t : ℝ => 4 / (1 + 4 * ‖z‖ ^ 2) ^ 2 * t)
        (manifoldDdc_model_apply 1 hsq z u w).symm))
  have hR0 := ricciTensor_eq_zero_of_metricOfForm_normSq 1 hsq hm0
  refine ⟨key, hdd, hR0, fun z u w => ?_⟩
  have h5 := ricciFormAt_sub_eq g₁ g₀ _ _ (fun y : Model 1 => Real.log (1 + 4 * ‖y‖ ^ 2)) hl
    hm1 hm0 (exteriorDerivative_manifoldDdc _ hρ) (exteriorDerivative_manifoldDdc _ hsq)
    (fun x => by rw [key x]) z
    (ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1) z u) w
  have hR0' : ricciFormAt g₀ z
      (ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1) z u) w = 0 :=
    hR0 z _ w
  rw [hR0', sub_zero, hdd, form_canonicalJ_left hm0] at h5
  rw [ricciTensor_eq_neg_ricciFormAt, h5]
  ring

/-- The quartic model, produced. -/
theorem quarticMetricProducer : QuarticMetricProducer := by
  unfold QuarticMetricProducer
  dsimp only
  have hsq := normSqSmooth 1
  have hρ := quarticSmooth 1
  have hl := logQuarticSmooth 1
  have h011 := isReal11_manifoldDdc hsq
  have h0pos := posAt_normSqForm 1 hsq
  obtain ⟨h111, h1pos⟩ := curvedReferenceForm 1 hρ
  have hm0 := metricOfForm_formMetric _ h011 h0pos
  have hm1 := metricOfForm_formMetric _ h111 h1pos
  obtain ⟨b1, b2, b3, b4⟩ := quarticPlaneRicciEvaluation hsq hρ hl _ _ hm0 hm1
  have hg0 : (formMetric _ h011 h0pos).inner (0 : Model 1)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : Model 1)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : Model 1) = 2 :=
    (flatUnitEvaluation hsq h011 h0pos).2
  refine ⟨hsq, hρ, hl, h011, h0pos, h111, h1pos, hm0, hm1, b1, b2, b3, b4, single_one_ne_zero,
    hg0, ?_⟩
  refine (b4 0 _ _).trans ?_
  rw [hg0, norm_zero]
  norm_num

end FCapacityPotentialRicciFlowProof

end

/-! ## Part 14: The round model, the boundary clauses and the gate -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityNineConsumers
open FCapacityPotentialTimeEvolution
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative
open FCapacityPotentialRicciFlowConsumers

namespace FCapacityPotentialRicciFlowProof

universe uE uN

/-! ## 1. A Hermitian metric and its fundamental form -/

section Hermitian

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

omit [FiniteDimensional ℂ E] in
/-- A Hermitian metric is compatible with its canonical fundamental form. -/
theorem metricOfForm_of_hermitian {g : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    (hg : CanonicalKahler.Hermitian g) :
    MetricOfForm g (ComplexManifold.canonicalFundamentalForm g) := by
  intro x u w
  rw [ComplexManifold.canonicalFundamentalForm_apply g hg x u
    (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x w)]
  exact (hg x u w).symm

end Hermitian

/-! ## 2. The round metric of the plane -/

/-- The Ricci tensor of the round metric is the metric. -/
theorem round_ricciTensor (z : ℂ) (u w : TangentSpace 𝓘(ℝ, ℂ) z) :
    ricciTensor CurvedMapEnergy.roundMetric z u w = CurvedMapEnergy.roundMetric.inner z u w := by
  rw [← inner_ricciSharp CurvedMapEnergy.roundMetric z u w]
  exact congrArg (fun a : ℂ => CurvedMapEnergy.roundMetric.inner z a w)
    (CanonicalKahlerRicciCompatibility.round_ricciSharp z u)

/-- The round metric on the unit vector at the origin. -/
theorem round_inner_zero_one :
    CurvedMapEnergy.roundMetric.inner (0 : ℂ) (1 : ℂ) (1 : ℂ) = 4 := by
  rw [CurvedMapEnergy.roundMetric_inner]
  norm_num

/-- The homothetic potential is smooth on `[0, T]` for `T < 1/2`. -/
theorem contDiffOn_roundPotential {T : ℝ} (hT2 : T < 1 / 2) :
    ContDiffOn ℝ ∞ roundPotential (Icc (0 : ℝ) T) := by
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => 1 - 2 * s) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  have h2 : ContDiffOn ℝ ∞ (fun s : ℝ => Real.log (1 - 2 * s)) (Icc (0 : ℝ) T) :=
    h1.contDiffOn.log fun s hs => by
      have := hs.2
      have hpos : 0 < 1 - 2 * s := by linarith
      exact hpos.ne'
  exact (((h1.contDiffOn.mul h2).neg.add h1.contDiffOn).sub contDiffOn_const)

/-- The time derivative of the homothetic potential is `2 log (1 − 2τ)`. -/
theorem hasDerivAt_roundPotential {τ : ℝ} (h : 0 < 1 - 2 * τ) :
    HasDerivAt roundPotential (2 * Real.log (1 - 2 * τ)) τ := by
  have hne : 1 - 2 * τ ≠ 0 := h.ne'
  have h1 : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-(2 * 1)) τ :=
    ((hasDerivAt_id τ).const_mul 2).const_sub 1
  have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - 2 * s)) (-(2 * 1) / (1 - 2 * τ)) τ :=
    h1.log hne
  have h3 : HasDerivAt roundPotential
      (-(-(2 * 1) * Real.log (1 - 2 * τ) + (1 - 2 * τ) * (-(2 * 1) / (1 - 2 * τ))) +
        -(2 * 1)) τ :=
    ((h1.mul h2).neg.add h1).sub_const 1
  refine h3.congr_deriv ?_
  field_simp
  ring

/-- Producer: every hypothesis of G7 at the homothetic round family. -/
theorem roundHomotheticHypotheses : RoundHomotheticHypotheses := by
  intro T _ hT2 g hg
  dsimp only
  obtain ⟨hgr, hcl, -⟩ := CanonicalKahler.round_consumer
  have hm := metricOfForm_of_hermitian hgr
  have h11 := metricOfForm_isReal11 hm
  have hLF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun _ : ℂ => Real.log (1 : ℝ)) := contMDiff_const
  have hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun _ : ℂ => roundPotential τ) :=
    fun _ => contMDiff_const
  have hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun _ : ℂ => 2 * Real.log (1 - 2 * τ)) :=
    fun _ => contMDiff_const
  have hform : ∀ τ : ℝ, (1 - 2 * τ) •
        ComplexManifold.canonicalFundamentalForm CurvedMapEnergy.roundMetric +
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := ℂ))
        (fun _ : ℂ => roundPotential τ) (hφ τ) =
      (1 - 2 * τ) • ComplexManifold.canonicalFundamentalForm CurvedMapEnergy.roundMetric :=
    fun τ => by rw [manifoldDdc_const, add_zero]
  have hslab : ∀ s ∈ Icc (0 : ℝ) T, 0 < 1 - 2 * s := fun s hs => by
    have := hs.2
    linarith
  refine ⟨hLF, hφ, hv, hm, hcl, fun _ => one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z u w
    have hz : manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := ℂ))
        (fun _ : ℂ => Real.log (1 : ℝ)) hLF z ![u, w] = 0 := by
      rw [manifoldDdc_const]
      rfl
    have hR : ricciFormAt CurvedMapEnergy.roundMetric z u w =
        ComplexManifold.canonicalFundamentalForm CurvedMapEnergy.roundMetric z ![u, w] :=
      (round_ricciTensor z _ w).trans (metricOfForm_form_eq hm z u w).symm
    rw [form_smul_apply, hz, sub_zero, hR]
  · intro τ _ z u u'
    exact ((((hasDerivWithinAt_id τ (Icc (0 : ℝ) T)).const_mul 2).const_sub 1).mul_const
      _).congr_deriv (by rw [mul_one]; rfl)
  · intro s _
    rw [DifferentialForm.exteriorDerivative_smul, hcl, smul_zero]
  · exact contMDiffOn_time_only (contDiffOn_roundPotential hT2)
  · intro τ hτ _
    exact (hasDerivAt_roundPotential (hslab τ ⟨hτ.1.le, hτ.2⟩)).hasDerivWithinAt
  · intro τ hτ z
    have hs := pointwise_scaling.{0, 0} ℂ ℂ
      (ComplexManifold.canonicalFundamentalForm CurvedMapEnergy.roundMetric)
      (ComplexManifold.canonicalFundamentalForm CurvedMapEnergy.roundMetric)
      (ComplexManifold.canonicalFundamentalForm CurvedMapEnergy.roundMetric) z (1 - 2 * τ)
      (hslab τ ⟨hτ.1.le, hτ.2⟩)
    rw [hform τ, div_one, hs.1, (hs.2.2 h11 (metricOfForm_posAt hm z)).1, Module.finrank_self,
      pow_one, mul_one]
  · intro s hs x u w
    rw [hform s, form_smul_apply, hg s hs x u w, hm x u w]

/-- Consumer of G7 at the homothetic family: `Ric(g_τ) = g_r`, by uniqueness of the
derivative within `[0, T]`. -/
theorem roundHomotheticConsumer : RoundHomotheticConsumer := by
  intro h7 hyp
  dsimp only
  intro T hT hT2 g hg τ hτ z u w
  obtain ⟨hLF, hφ, hv, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hyp T hT hT2 g hg
  have hd := h7 ℂ ℂ _ _ CurvedMapEnergy.roundMetric _ _ hLF _ hφ _ hv g T hT a1 a2 a3 a4 a5 a6
    a7 a8 a9 a10 τ hτ z u w
  have h0 : HasDerivWithinAt
      (fun s : ℝ => (1 - 2 * s) * CurvedMapEnergy.roundMetric.inner z u w)
      (-2 * CurvedMapEnergy.roundMetric.inner z u w) (Icc (0 : ℝ) T) τ :=
    ((((hasDerivWithinAt_id τ (Icc (0 : ℝ) T)).const_mul 2).const_sub 1).mul_const
      _).congr_deriv (by rw [mul_one])
  have hd' : HasDerivWithinAt (fun s : ℝ => (g s).inner z u w)
      (-2 * CurvedMapEnergy.roundMetric.inner z u w) (Icc (0 : ℝ) T) τ :=
    h0.congr (fun s hs => hg s hs z u w) (hg τ ⟨hτ.1.le, hτ.2⟩ z u w)
  have he := (uniqueDiffOn_Icc hT τ ⟨hτ.1.le, hτ.2⟩).eq_deriv _ hd hd'
  linarith

/-- The clamped scale is positive, and is `1 − 2s` on the slab. -/
theorem roundClampedFactorContract : RoundClampedFactorContract := by
  intro T hT hT2
  refine ⟨fun s => ?_, fun s hs => ?_⟩
  · unfold roundClampedFactor
    have h1 : max 0 (min s T) ≤ T := max_le hT.le (min_le_right s T)
    linarith
  · unfold roundClampedFactor
    rw [min_eq_left hs.2, max_eq_right hs.1]

/-- The inner product of the round family on the slab. -/
theorem roundFamily_inner {T : ℝ} (hT : 0 < T) (hT2 : T < 1 / 2)
    (hc : ∀ s : ℝ, 0 < roundClampedFactor T s) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (z : ℂ)
    (u w : TangentSpace 𝓘(ℝ, ℂ) z) :
    (roundFamily T hc s).inner z u w = (1 - 2 * s) * CurvedMapEnergy.roundMetric.inner z u w := by
  change roundClampedFactor T s * CurvedMapEnergy.roundMetric.inner z u w = _
  rw [(roundClampedFactorContract T hT hT2).2 s hs]

/-- The round family, produced. -/
theorem roundFamilyProducer : RoundFamilyProducer := by
  intro T hT hT2
  have hc := (roundClampedFactorContract T hT hT2).1
  exact ⟨hc, fun s hs z u w => roundFamily_inner hT hT2 hc hs z u w, one_ne_zero,
    round_inner_zero_one⟩

/-- The round consumer at the produced family, with its values on the unit vector. -/
theorem roundProducedConsumer : RoundProducedConsumer := by
  intro h7 hyp T hT hT2 hc
  have hg : ∀ s ∈ Icc (0 : ℝ) T, ∀ (z : ℂ) (u w : TangentSpace 𝓘(ℝ, ℂ) z),
      (roundFamily T hc s).inner z u w =
        (1 - 2 * s) * CurvedMapEnergy.roundMetric.inner z u w :=
    fun s hs z u w => roundFamily_inner hT hT2 hc hs z u w
  obtain ⟨hLF, hφ, hv, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
    hyp T hT hT2 (roundFamily T hc) hg
  have hflow : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ (z : ℂ) (u w : TangentSpace 𝓘(ℝ, ℂ) z),
      HasDerivWithinAt (fun s : ℝ => (roundFamily T hc s).inner z u w)
        (-2 * ricciTensor (roundFamily T hc τ) z u w) (Icc (0 : ℝ) T) τ :=
    fun τ hτ z u w => h7 ℂ ℂ _ _ CurvedMapEnergy.roundMetric _ _ hLF _ hφ _ hv
      (roundFamily T hc) T hT a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 τ hτ z u w
  refine ⟨hflow, fun τ hτ => ?_⟩
  have hr : ricciTensor (roundFamily T hc τ) (0 : ℂ) (1 : ℂ) (1 : ℂ) = 4 :=
    (roundHomotheticConsumer h7 hyp T hT hT2 (roundFamily T hc) hg τ hτ (0 : ℂ) (1 : ℂ)
      (1 : ℂ)).trans round_inner_zero_one
  refine ⟨hr, ?_⟩
  have h := hflow τ hτ (0 : ℂ) (1 : ℂ) (1 : ℂ)
  rw [hr] at h
  exact h.congr_deriv (by norm_num)

/-! ## 3. Boundary clauses -/

/-- Complex dimension zero: a metric exists, and every inner product and every Ricci tensor
vanishes. -/
theorem ricciFlowDimensionZeroBoundary : RicciFlowDimensionZeroBoundary := by
  unfold RicciFlowDimensionZeroBoundary
  obtain ⟨hsq, h11, hpos, -⟩ := flatMetricProducer 0
  refine ⟨⟨formMetric _ h11 hpos⟩, fun g z u w => ?_⟩
  have hu : u = 0 := by
    change (show Model 0 from u) = 0
    ext i
    exact Fin.elim0 i
  subst hu
  exact ⟨by rw [map_zero]; rfl, by rw [map_zero]; rfl⟩

/-- Empty carrier. -/
theorem ricciFlowEmptyCarrierBoundary : RicciFlowEmptyCarrierBoundary :=
  empty_carrier_boundary

/-! ## 4. The gate -/

/-- The eight contracts G1–G8. -/
theorem geometricContracts : GeometricContracts.{uE, uN} :=
  ⟨formMetricContract, kahlerRicciTraceContract, leviCivitaDifferenceTraceContract,
    formVolumeDensityContract, kahlerRelativeRicciContract, metricTimeDerivativeContract,
    potentialRicciFlowContract, potentialScalarEvolutionContract⟩

/-- The eight correspondences. -/
theorem geometricCorrespondences : GeometricCorrespondences.{uE, uN} :=
  ⟨metricFamilyExistsContract, metricOfFormContract, ricciFormTraceContract,
    potentialVolumeDensityContract, metricDensityRatioContract, metricDensityRatioPOUContract,
    leviCivitaDifferenceOrderContract, volumeDensityDerivativeTransferContract⟩

/-- The three producers of hypotheses. -/
theorem geometricWitnessProducers : GeometricWitnessProducers :=
  ⟨flatStaticHypotheses, quarticPlaneHypotheses, roundHomotheticHypotheses⟩

/-- The six consumers and boundary clauses. -/
theorem allGeometricConsumers : AllGeometricConsumers :=
  ⟨flatStaticConsumer, quarticPlaneRicciConsumer, quarticPlaneRicciEvaluation,
    roundHomotheticConsumer, ricciFlowDimensionZeroBoundary, ricciFlowEmptyCarrierBoundary⟩

/-- The seven produced-model clauses. -/
theorem geometricModelProducers : GeometricModelProducers :=
  ⟨flatMetricProducer, flatStaticProducedConsumer, flatUnitEvaluation, quarticMetricProducer,
    roundClampedFactorContract, roundFamilyProducer, roundProducedConsumer⟩

/-- The gate of the geometric Ricci family. -/
theorem geometricGate : GeometricGate.{uE, uN} :=
  ⟨geometricContracts, geometricCorrespondences, geometricWitnessProducers,
    allGeometricConsumers, geometricModelProducers⟩

end FCapacityPotentialRicciFlowProof

end

/-! ## Part 15: Closed consequences at the produced models -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative
open FCapacityPotentialRicciFlowConsumers

namespace FCapacityPotentialRicciFlowProof

/-- The flat model, closed: the produced metric `g₀ = formMetric (ddᶜ ‖z‖²)` of `Model n`, as
a constant family over the moving background of `flatStaticHypotheses`, satisfies the Ricci
flow equation. -/
theorem flatProduced_ricciFlow (n : ℕ)
    (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))
    (h11 : IsReal11 (manifoldDdc
      (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
      (fun z : Model n => ‖z‖ ^ 2) hsq))
    (hpos : ∀ z, PosAt (manifoldDdc
      (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
      (fun z : Model n => ‖z‖ ^ 2) hsq) z)
    {T : ℝ} (hT : 0 < T) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) T) (z : Model n)
    (u w : TangentSpace 𝓘(ℝ, Model n) z) :
    HasDerivWithinAt
      (fun _ : ℝ => (formMetric (manifoldDdc
        (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
        (fun z : Model n => ‖z‖ ^ 2) hsq) h11 hpos).inner z u w)
      (-2 * ricciTensor (formMetric (manifoldDdc
        (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
        (fun z : Model n => ‖z‖ ^ 2) hsq) h11 hpos) z u w) (Icc (0 : ℝ) T) τ :=
  flatStaticProducedConsumer potentialRicciFlowContract flatStaticHypotheses formMetricContract
    n hsq h11 hpos T hT τ hτ z u w

/-- The round model, closed: the Ricci tensor of every metric of the produced homothetic
family is the round metric. -/
theorem roundFamily_ricciTensor {T : ℝ} (hT : 0 < T) (hT2 : T < 1 / 2)
    (hc : ∀ s : ℝ, 0 < roundClampedFactor T s) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) T) (z : ℂ)
    (u w : TangentSpace 𝓘(ℝ, ℂ) z) :
    ricciTensor (roundFamily T hc τ) z u w = CurvedMapEnergy.roundMetric.inner z u w :=
  roundHomotheticConsumer potentialRicciFlowContract roundHomotheticHypotheses T hT hT2
    (roundFamily T hc) (fun _ hs z u w => roundFamily_inner hT hT2 hc hs z u w) τ hτ z u w

/-- The round model, closed: the produced homothetic family satisfies the Ricci flow
equation. -/
theorem roundFamily_ricciFlow {T : ℝ} (hT : 0 < T) (hT2 : T < 1 / 2)
    (hc : ∀ s : ℝ, 0 < roundClampedFactor T s) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) T) (z : ℂ)
    (u w : TangentSpace 𝓘(ℝ, ℂ) z) :
    HasDerivWithinAt (fun s : ℝ => (roundFamily T hc s).inner z u w)
      (-2 * ricciTensor (roundFamily T hc τ) z u w) (Icc (0 : ℝ) T) τ :=
  (roundProducedConsumer potentialRicciFlowContract roundHomotheticHypotheses T hT hT2 hc).1
    τ hτ z u w

/-- The round model, closed, on the unit vector at the origin: `Ric(g_τ)(1, 1) = 4` and
`∂_s g_s (1, 1) = −8 = −2 · 4`. -/
theorem roundFamily_values {T : ℝ} (hT : 0 < T) (hT2 : T < 1 / 2)
    (hc : ∀ s : ℝ, 0 < roundClampedFactor T s) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) T) :
    ricciTensor (roundFamily T hc τ) (0 : ℂ) (1 : ℂ) (1 : ℂ) = 4 ∧
      HasDerivWithinAt (fun s : ℝ => (roundFamily T hc s).inner (0 : ℂ) (1 : ℂ) (1 : ℂ))
        (-8) (Icc (0 : ℝ) T) τ :=
  (roundProducedConsumer potentialRicciFlowContract roundHomotheticHypotheses T hT hT2 hc).2
    τ hτ

/-- A concrete instance, with every datum produced: the slab `[0, 1/4]` and its right end
`τ = 1/4` (a one-sided derivative). -/
theorem roundFamily_values_quarter :
    ∃ hc : ∀ s : ℝ, 0 < roundClampedFactor (1 / 4) s,
      ricciTensor (roundFamily (1 / 4) hc (1 / 4)) (0 : ℂ) (1 : ℂ) (1 : ℂ) = 4 ∧
        HasDerivWithinAt
          (fun s : ℝ => (roundFamily (1 / 4) hc s).inner (0 : ℂ) (1 : ℂ) (1 : ℂ)) (-8)
          (Icc (0 : ℝ) (1 / 4)) (1 / 4) :=
  ⟨(roundClampedFactorContract (1 / 4) (by norm_num) (by norm_num)).1,
    roundFamily_values (by norm_num) (by norm_num) _ ⟨by norm_num, le_rfl⟩⟩

end FCapacityPotentialRicciFlowProof

end
