/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialGeometricRicci
import RicciFlow.Analysis.Complex.CanonicalPotentialTimeEvolution

/-!
# The Ricci form of a volume, and the potential flow with a general reference volume

On a complex manifold with its canonical complex structure `J`, let `h` be a positive real
`(1,1)`-form, closed or not. In the chart at `x₀` the volume `hⁿ / n!` has a positive density;
`chartLogDensity h x₀` is its logarithm. A two-form `ρ` is the Ricci form of the volume `hⁿ`
(`IsVolumeRicciForm`) when in every standard chart it is `−ddᶜ` of that logarithm; here
`ddᶜ = i∂∂̄`. For a positive density `F` with `log F` smooth, the Ricci form of `Ω = F hⁿ` is
`ρ(hⁿ) − ddᶜ log F` (`referenceRicciAt`). If `ω s = α s + ddᶜ (φ s)` are closed forms with
metrics `g s`, `∂_s α = χ = −2ρ(Ω)` and `∂_s φ = v = 2 log (ωⁿ / Ω)`, then

`∂_s g_s = −2 Ric(g_s)` on `(0, T]`, within `[0, T]`,

and `∂_s v = −2R + 2 tr_ω (χ + 2ρ(Ω))` for a general background `χ` (the related development). The file
contains the eleven contracts R1–R11 of the family, six correspondences, seven produced models,
five consumer and boundary clauses, and the proofs of all of them.

## Main results

* `FCapacityReferenceVolumeRicciProof.chartLogDensityContract` (R1),
  `chartLogDensityOverlapContract` (R2): the logarithmic chart density is smooth on the chart,
  and on an overlap two of them differ by the logarithm of the modulus of the real Jacobian
  determinant of the transition, whose `ddᶜ` vanishes.
* `volumeRicciFormContract` (R3): the Ricci form of the volume `hⁿ` exists, is unique, is a
  real `(1,1)`-form and is closed.
* `volumeRicciRelativeContract` (R4): `ρ(h'ⁿ) = ρ(hⁿ) − ddᶜ log (h'ⁿ / hⁿ)`.
* `kahlerRicciIsVolumeRicciContract` (R5): for a Kähler metric the Ricci form is the Ricci form
  of its volume. `referenceRelativeRicciContract` (R6): `ρ(g) = ρ(Ω) − ddᶜ log (ωⁿ / Ω)`.
* `referenceVolumeEvolutionContract` (R7), `referenceVolumeRicciFlowContract` (R8),
  `referenceVolumeScalarEvolutionContract` (R9): `∂_s g = −2 Ric + (2ρ(Ω) + χ)(·, J·)`,
  `∂_s g = −2 Ric` in the gauge `χ = −2ρ(Ω)`, and the evolution of `v`.
* `referenceVolumeRepresentationContract` (R10): `ρ(hⁿ) − ddᶜ log F` depends only on the volume
  `F hⁿ`. `volumeFormRepresentationContract` (R11): a nowhere zero top-degree form `Ω` has a
  positive density relative to `hⁿ / n!`, with smooth logarithm.
* `referenceVolumeCorrespondences`: the Kähler reference of the geometric family is a special
  case; the correction term vanishes exactly in the gauge; scaling; the Ricci form of a volume
  is a form, is local, and does not depend on the presentation of a volume form.
* `referenceVolumeGate`: the whole family with its produced models: the flat volume of
  `Model n` and the multiplier `exp (−b‖z‖²/2)`, a stationary background with `χ ≠ −2ρ(Ω)`, the
  quartic and the round metric, the conformal form `exp ‖z‖² · ddᶜ ‖z‖²` of `Model 2`, which is
  not closed (`d` has the value `4e`) and whose volume has Ricci form `−2 ddᶜ ‖z‖²`, complex
  dimension zero and the empty carrier.

## Scope

The reference form `h` is an arbitrary positive real `(1,1)`-form; it is not assumed closed.
The complex model is arbitrary; the universes of the model and of the manifold are
independent; no compactness, completeness, positive dimension or nonemptiness is assumed.
`T2Space` is assumed in R1 and R5–R9 only, where the pinned Ricci tensor or a global
representative requires it. Nothing is asserted about singular volumes, about currents or
about limits of the flow.

## Implementation notes

The file has thirteen parts, each in its own anonymous section. Parts 1 to 3 are the
statements, parts 4 to 13 the proofs. Every statement about standard charts is reduced to one
operator, `localDdc`: the flat `ddC` in the linear chart `L ∘ chartAt` at the point, `L` a
fixed complex-linear identification of the model with `Model n`. A transition between standard
charts is real smooth with complex-linear derivative at every point, which is all the pullback
rule for `ddC` needs. The Jacobian determinant of a transition of the atlas is smooth over `ℂ`
by the manifold structure, and `log |det|²` is pluriharmonic by the pinned
`ddC_log_normSq`. R5 uses the chart formula of the geometric family,
`ricciFormAt_eq_neg_modelDdc`; the chart curvature computation is not repeated.
-/

/-! ## Part 1: The definitions and the eleven contracts -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow

namespace FCapacityReferenceVolumeRicci

universe uE uN

/-! ## 1. Definitions -/

section Definitions

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

/-- The logarithm of the density, in the preferred chart at `x₀`, of the Riemannian volume of
the metric of a positive real `(1,1)`-form `h`. `h` is NOT assumed closed. The function is
meaningful on the source of the chart at `x₀`. -/
def chartLogDensity (h : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h)
    (hpos : ∀ x, PosAt h x) (x₀ : N) : N → ℝ :=
  fun y => Real.log (Integral.Measure.chartDensity (formMetric h h11 hpos) x₀ y)

/-- `ρ` is the Ricci form of the volume `hⁿ`. The definition is INTRINSICALLY LOCAL: no
globally defined function is quantified over. For every chart `chartAt E x₀`, every point `x`
of its source and every standard chart `e` of the canonical complex structure whose source
contains `x`, the value of `ρ` at `x` on a pair of vectors is minus the flat `ddC`, at `e x`,
of the logarithm of the density of `hⁿ` in the chart at `x₀`, read in `e`, on the images of
the two vectors under the derivative of `e`.

At every point there is a standard chart (`exists_isStandardChartFor_canonicalRealTangentJ`)
and the point is in the source of its own preferred chart, so the condition determines `ρ` at
every point, on any complex manifold, Hausdorff or not. For a globally smooth `f`,
`manifoldDdc J f` is given by the same expression with `f` in place of the logarithmic
density (`manifoldDdc_apply_of_isStandardChartFor`); so if a global `f` represents the germ
of the logarithmic density at `x`, then `ρ = −ddᶜ f` at `x` (`VolumeRicciGermContract`). -/
def IsVolumeRicciForm (h : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h)
    (hpos : ∀ x, PosAt h x) (ρ : DifferentialForm 𝓘(ℝ, E) N 2) : Prop :=
  ∀ (x₀ x : N), x ∈ (chartAt E x₀).source →
    ∀ e : OpenPartialHomeomorph N (Model (Module.finrank ℂ E)),
      IsStandardChartFor (ComplexManifold.canonicalRealTangentJ (E := E) (M := N))
        (Module.finrank ℂ E) e →
      x ∈ e.source →
      ∀ u w : TangentSpace 𝓘(ℝ, E) x,
        ρ x ![u, w] =
          -(ddC (fun z : Model (Module.finrank ℂ E) =>
              chartLogDensity h h11 hpos x₀ (e.symm z)) (e x)
            ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x u,
              mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x w])

/-- The Ricci form of the volume `Ω = F hⁿ` on a pair of vectors, given the Ricci form `ρh`
of `hⁿ`: `ρ(Ω) = ρ(hⁿ) − ddᶜ log F`. -/
def referenceRicciAt (ρh : DifferentialForm 𝓘(ℝ, E) N 2) (F : N → ℝ)
    (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y : N => Real.log (F y))) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  ρh x ![u, w] -
    manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N))
      (fun y : N => Real.log (F y)) hLF x ![u, w]

/-- The density of a top-degree form `Ω` relative to the volume `hⁿ / n!` of a two-form `h`:
the absolute value of `Ω` on the fixed real basis of the model, divided by the square root of
the Gram determinant of `h` in the same basis. For a positive real `(1,1)`-form `h` that
square root is the absolute value of `hⁿ / n!` on the basis, so the quotient does not depend
on the basis: it is `|Ω / (hⁿ / n!)|`. -/
def volumeFormDensity (Ω : DifferentialForm 𝓘(ℝ, E) N (Module.finrank ℝ E))
    (h : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) : ℝ :=
  |Ω x (fun i => (Module.finBasis ℝ E i : TangentSpace 𝓘(ℝ, E) x))| /
    Real.sqrt (twistedGram h x).det

end Definitions

/-! ## 2. The local density and its change of chart -/

/-- R1 (the logarithm of the chart density). It is smooth on the source of its chart, for any
positive real `(1,1)`-form. On a Hausdorff manifold, at every point of the chart some globally
smooth function agrees with it near the point. `IsVolumeRicciForm` does not depend on this
(version 2); it is the bridge from the local formula to `manifoldDdc` of global functions
(`VolumeRicciGermContract`), and `T2Space` is used for the bump function only. -/
def ChartLogDensityContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (h : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x) (x₀ : N),
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (chartLogDensity h h11 hpos x₀) (chartAt E x₀).source ∧
      ∀ x ∈ (chartAt E x₀).source,
        ∃ (f : N → ℝ) (_hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f),
          f =ᶠ[𝓝 x] chartLogDensity h h11 hpos x₀

/-- R2 (chart-overlap independence). Four clauses, none with a Hausdorff hypothesis.

(a) On the overlap of two charts the logarithms of the two chart densities differ by the
logarithm of the absolute value of the real Jacobian determinant of the transition (pinned
`chartDensity_pullback_eq_abs_det_jacobian`).

(b) Independence of the chart of the DENSITY. The transition is holomorphic, so that
logarithm is `log |a|²` for a holomorphic nowhere zero `a`, and the flat `ddC` kills it: read
in any standard chart, the two logarithmic densities have the same flat `ddC` at the point.

(c) Independence of the STANDARD chart in which `ddC` is taken: two standard charts differ by
a holomorphic map, under which the flat `ddC` is natural (pinned `ddC_pullback`).

(d) The conditional germ statement of version 1, unchanged: IF globally smooth functions
represent the germs of the two logarithmic densities at a point of the overlap, they have
the same `ddᶜ` there. It asserts no existence of such functions.

(b) and (c) say that the right side of `IsVolumeRicciForm` does not depend on the two charts
it mentions. -/
def ChartLogDensityOverlapContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)
      (x₀ x₁ x : N), x ∈ (chartAt E x₀).source → x ∈ (chartAt E x₁).source →
      -- (a)
      chartLogDensity h h11 hpos x₁ x - chartLogDensity h h11 hpos x₀ x =
          Real.log |(tangentCoordChange 𝓘(ℝ, E) x₁ x₀ x : E →L[ℝ] E).det| ∧
      -- (b)
      (∀ e : OpenPartialHomeomorph N (Model (Module.finrank ℂ E)),
        IsStandardChartFor J (Module.finrank ℂ E) e → x ∈ e.source →
        ∀ a b : Model (Module.finrank ℂ E),
          ddC (fun z : Model (Module.finrank ℂ E) =>
              chartLogDensity h h11 hpos x₀ (e.symm z)) (e x) ![a, b] =
            ddC (fun z : Model (Module.finrank ℂ E) =>
              chartLogDensity h h11 hpos x₁ (e.symm z)) (e x) ![a, b]) ∧
      -- (c)
      (∀ e e' : OpenPartialHomeomorph N (Model (Module.finrank ℂ E)),
        IsStandardChartFor J (Module.finrank ℂ E) e →
        IsStandardChartFor J (Module.finrank ℂ E) e' → x ∈ e.source → x ∈ e'.source →
        ∀ u w : TangentSpace 𝓘(ℝ, E) x,
          ddC (fun z : Model (Module.finrank ℂ E) =>
              chartLogDensity h h11 hpos x₀ (e.symm z)) (e x)
            ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x u,
              mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x w] =
          ddC (fun z : Model (Module.finrank ℂ E) =>
              chartLogDensity h h11 hpos x₀ (e'.symm z)) (e' x)
            ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e' x u,
              mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e' x w]) ∧
      -- (d)
      ∀ (f₀ f₁ : N → ℝ) (hf₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₀)
        (hf₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₁),
        f₀ =ᶠ[𝓝 x] chartLogDensity h h11 hpos x₀ →
        f₁ =ᶠ[𝓝 x] chartLogDensity h h11 hpos x₁ →
        ∀ u w : TangentSpace 𝓘(ℝ, E) x,
          manifoldDdc J f₀ hf₀ x ![u, w] = manifoldDdc J f₁ hf₁ x ![u, w]

/-! ## 3. The Ricci form of a volume -/

/-- R3 (existence, uniqueness, type). For every positive real `(1,1)`-form `h`, closed or
not, the volume `hⁿ` has a Ricci form; it is unique; it is a real `(1,1)`-form; it is
closed. No Hausdorff hypothesis (version 1 had `T2Space`; with the intrinsic definition it
is not needed). -/
def VolumeRicciFormContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (h : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x),
      (∃ ρ : DifferentialForm 𝓘(ℝ, E) N 2, IsVolumeRicciForm h h11 hpos ρ ∧ IsReal11 ρ ∧
        DifferentialForm.exteriorDerivative ρ = 0) ∧
      ∀ ρ ρ' : DifferentialForm 𝓘(ℝ, E) N 2,
        IsVolumeRicciForm h h11 hpos ρ → IsVolumeRicciForm h h11 hpos ρ' → ρ = ρ'

/-- R4 (relative change). For two positive real `(1,1)`-forms and `f = log (volumeRatio h' h)`,
`ρ(h'ⁿ) = ρ(hⁿ) − ddᶜ f` on every pair of vectors. No Hausdorff hypothesis. -/
def VolumeRicciRelativeContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h h' : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)
      (h11' : IsReal11 h') (hpos' : ∀ x, PosAt h' x)
      (ρ ρ' : DifferentialForm 𝓘(ℝ, E) N 2)
      (f : N → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f),
      IsVolumeRicciForm h h11 hpos ρ → IsVolumeRicciForm h' h11' hpos' ρ' →
      (∀ x, f x = Real.log (volumeRatio h' h x)) →
      ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        ρ' x ![u, w] = ρ x ![u, w] - manifoldDdc J f hf x ![u, w]

/-- R5 (the Kähler Ricci formula). For a CLOSED positive real `(1,1)`-form `ω` with its
metric `g`, the Ricci form of the volume `ωⁿ` is the Ricci form of the metric:
`ρ(ωⁿ)(U, W) = Ric(g)(JU, W)`. In a holomorphic chart this is
`R_{αβ̄} = −∂_α ∂_β̄ log det (g_{γδ̄})`. -/
def KahlerRicciIsVolumeRicciContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (ω₁ : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 ω₁) (hpos : ∀ x, PosAt ω₁ x)
      (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (ρ : DifferentialForm 𝓘(ℝ, E) N 2),
      MetricOfForm g ω₁ → DifferentialForm.exteriorDerivative ω₁ = 0 →
      IsVolumeRicciForm ω₁ h11 hpos ρ →
      ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x), ρ x ![u, w] = ricciFormAt g x u w

/-- R6 (the relative formula against an arbitrary reference). `ω` closed with metric `g`; `h`
an arbitrary positive real `(1,1)`-form with volume Ricci form `ρh`;
`f = log (volumeRatio ω h)`. Then `ρ_g − ρ(hⁿ) = −ddᶜ f`. For closed `h` this is G5. -/
def ReferenceRelativeRicciContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (ω₁ h ρh : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)
      (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (f : N → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f),
      MetricOfForm g ω₁ → DifferentialForm.exteriorDerivative ω₁ = 0 →
      IsVolumeRicciForm h h11 hpos ρh →
      (∀ x, f x = Real.log (volumeRatio ω₁ h x)) →
      ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        ricciFormAt g x u w - ρh x ![u, w] = -(manifoldDdc J f hf x ![u, w])

/-! ## 4. The evolution

Data: the reference form `h`, positive real `(1,1)`, NOT assumed closed, with the Ricci form
`ρh` of its volume; a smooth positive density `F`; the reference volume is `Ω = F hⁿ`. The
family `α` with `∂_s α = χ`, where `χ` is ARBITRARY in R7 and R9. The potentials `φ`, jointly
smooth on the closed slab, with `∂_s φ = v` and the potential equation
`v = 2 log (ωⁿ / Ω)`; closed forms `α s`; metrics `g s` of `ω_s = α s + ddᶜ (φ s)`. -/

/-- R7 (the evolution of the metric with the reference-curvature correction). On `(0, T]`,
within `Icc 0 T`,
`∂_s g_s(U, W) = −2 Ric(g_s)(U, W) + (χ + 2ρ(Ω))(U, JW)`.
No gauge is assumed. Nothing is asserted at time `0`. -/
def ReferenceVolumeEvolutionContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h χ ρh : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)
      (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (F : N → ℝ) (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F x)))
      (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ))
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ),
      0 < T →
      -- the reference volume `Ω = F hⁿ`
      IsVolumeRicciForm h h11 hpos ρh → (∀ x, 0 < F x) →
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
          (-2 * ricciTensor (g τ) x u w +
            (χ x ![u, J x w] + 2 * referenceRicciAt ρh F hLF x u (J x w)))
          (Icc (0 : ℝ) T) τ

/-- R8 (the real Ricci flow for an arbitrary reference volume). With the gauge
`χ = −2ρ(Ω)`, `Ω = F hⁿ`, the metrics satisfy `∂_s g_s = −2 Ric(g_s)` on `(0, T]`. For closed
`h` this is G7. -/
def ReferenceVolumeRicciFlowContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h χ ρh : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)
      (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (F : N → ℝ) (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F x)))
      (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ))
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ),
      0 < T →
      IsVolumeRicciForm h h11 hpos ρh → (∀ x, 0 < F x) →
      -- the gauge `χ = −2ρ(Ω)`
      (∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        χ x ![u, w] = -2 * referenceRicciAt ρh F hLF x u w) →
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
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => (g s).inner x u w)
          (-2 * ricciTensor (g τ) x u w) (Icc (0 : ℝ) T) τ

/-- R9 (the scalar identity with the correction). Under the hypotheses of R7, with `χ`
arbitrary, `∂_s v = −2 R(g_s) + 2 tr_ω (χ + 2ρ(Ω))` on `(0, T]`, where `R` is the Riemannian
scalar curvature and `ρ(Ω) = ρh − ddᶜ log F` as a two-form. With the gauge the second term
vanishes and this is G8. -/
def ReferenceVolumeScalarEvolutionContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h χ ρh : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)
      (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (F : N → ℝ) (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F x)))
      (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ))
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ),
      0 < T →
      IsVolumeRicciForm h h11 hpos ρh → (∀ x, 0 < F x) →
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
        HasDerivWithinAt (fun s : ℝ => v s x)
          (-2 * metricScalarAt (g τ) x +
            2 * relTrace (α τ + manifoldDdc J (φ τ) (hφ τ))
              (χ + (2 : ℝ) • (ρh - manifoldDdc J (fun y : N => Real.log (F y)) hLF)) x)
          (Icc (0 : ℝ) T) τ

/-- R10 (the Ricci form depends on the volume only). If `F hⁿ = F' h'ⁿ`, that is
`F = F' · volumeRatio h' h`, then `ρ(hⁿ) − ddᶜ log F = ρ(h'ⁿ) − ddᶜ log F'` on every pair of
vectors. No Hausdorff hypothesis. -/
def ReferenceVolumeRepresentationContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (h h' ρh ρh' : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h)
      (hpos : ∀ x, PosAt h x) (h11' : IsReal11 h') (hpos' : ∀ x, PosAt h' x)
      (F F' : N → ℝ)
      (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F x)))
      (hLF' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F' x))),
      IsVolumeRicciForm h h11 hpos ρh → IsVolumeRicciForm h' h11' hpos' ρh' →
      (∀ x, 0 < F x) → (∀ x, 0 < F' x) →
      (∀ x, F x = F' x * volumeRatio h' h x) →
      ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        referenceRicciAt ρh F hLF x u w = referenceRicciAt ρh' F' hLF' x u w

/-! ## 5. A volume form and its representation `F hⁿ` -/

/-- R11 (representation of a volume form, and its naturality). `Ω` is a smooth top-degree
form that vanishes nowhere; `h` and `h'` are positive real `(1,1)`-forms, closed or not. Then
the density `F = volumeFormDensity Ω h` of `Ω` relative to `hⁿ / n!` is positive, its
logarithm is smooth, `|Ω| = F · |hⁿ / n!|` on the fixed basis, and the densities relative to
two reference forms are related by `F = F' · volumeRatio h' h`. The last identity is the
hypothesis of R10: so `ρ(hⁿ) − ddᶜ log F` is the same for every reference form, and is the
Ricci form of the volume `|Ω|`. In complex dimension zero the Gram determinant is `1` and `F`
is the absolute value of the number `Ω`: a free positive function. No Hausdorff hypothesis.

This is the precise scope of the family: a volume given as a nowhere zero smooth top-degree
form on the manifold itself. That a particular geometric construction (a Hermitian metric on
a power of the canonical bundle, on a regular locus) yields such a form is NOT asserted. -/
def VolumeFormRepresentationContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (Ω : DifferentialForm 𝓘(ℝ, E) N (Module.finrank ℝ E))
      (h h' : DifferentialForm 𝓘(ℝ, E) N 2),
      IsReal11 h → (∀ x, PosAt h x) → IsReal11 h' → (∀ x, PosAt h' x) →
      (∀ x : N, Ω x (fun i => (Module.finBasis ℝ E i : TangentSpace 𝓘(ℝ, E) x)) ≠ 0) →
      (∀ x, 0 < volumeFormDensity Ω h x) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (volumeFormDensity Ω h x)) ∧
      (∀ x : N, |Ω x (fun i => (Module.finBasis ℝ E i : TangentSpace 𝓘(ℝ, E) x))| =
        volumeFormDensity Ω h x * Real.sqrt (twistedGram h x).det) ∧
      ∀ x, volumeFormDensity Ω h x = volumeFormDensity Ω h' x * volumeRatio h' h x

end FCapacityReferenceVolumeRicci

end

/-! ## Part 2: The family and the six correspondences -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative
open FCapacityReferenceVolumeRicci

namespace FCapacityReferenceVolumeRicciNative

universe uE uN

/-! ## 1. The whole family -/

/-- The eleven contracts. -/
def ReferenceVolumeContracts : Prop :=
  ChartLogDensityContract.{uE, uN} ∧ ChartLogDensityOverlapContract.{uE, uN} ∧
  VolumeRicciFormContract.{uE, uN} ∧ VolumeRicciRelativeContract.{uE, uN} ∧
  KahlerRicciIsVolumeRicciContract.{uE, uN} ∧ ReferenceRelativeRicciContract.{uE, uN} ∧
  ReferenceVolumeEvolutionContract.{uE, uN} ∧ ReferenceVolumeRicciFlowContract.{uE, uN} ∧
  ReferenceVolumeScalarEvolutionContract.{uE, uN} ∧
  ReferenceVolumeRepresentationContract.{uE, uN} ∧ VolumeFormRepresentationContract.{uE, uN}

/-! ## 2. Correspondences -/

/-- N1 (the Kähler reference is a special case). From R8, R3 and R5, G7 of the geometric
family follows: for a closed `h` with metric `gh`, the Ricci form of the volume `hⁿ` exists
(R3) and is the Ricci form of `gh` (R5), so the gauge of G7 is the gauge of R8. -/
def ReferenceReducesToKahlerContract : Prop :=
  ReferenceVolumeRicciFlowContract.{uE, uN} → VolumeRicciFormContract.{uE, uN} →
  KahlerRicciIsVolumeRicciContract.{uE, uN} → MetricOfFormContract.{uE, uN} →
  PotentialRicciFlowContract.{uE, uN}

/-- N2 (the gauge is exactly the vanishing of the correction). For forms `χ`, `ρh` and a
density `F`, the correction term `(χ + 2ρ(Ω))(U, JW)` of R7 vanishes for all `U`, `W` at
every point if and only if `χ = −2ρ(Ω)` on all pairs of vectors. -/
def CorrectionVanishesIffGaugeContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (χ ρh : DifferentialForm 𝓘(ℝ, E) N 2) (F : N → ℝ)
      (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F x))),
      (∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        χ x ![u, J x w] + 2 * referenceRicciAt ρh F hLF x u (J x w) = 0) ↔
      ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        χ x ![u, w] = -2 * referenceRicciAt ρh F hLF x u w

/-- N3 (homothety). The Ricci form of the volume of `c • h`, `c > 0`, is that of `h`: the
chart density is multiplied by a positive constant. -/
def VolumeRicciScalingContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (h ρ : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)
      (c : ℝ) (h11c : IsReal11 (c • h)) (hposc : ∀ x, PosAt (c • h) x),
      0 < c → IsVolumeRicciForm h h11 hpos ρ → IsVolumeRicciForm (c • h) h11c hposc ρ

/-- N4 (the Ricci form of `Ω = F hⁿ` as a two-form). `ρh − ddᶜ log F` is a real
`(1,1)`-form and is closed, and its values on vectors are `referenceRicciAt`. -/
def ReferenceRicciFormContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h ρh : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)
      (F : N → ℝ) (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F x))),
      IsVolumeRicciForm h h11 hpos ρh →
      IsReal11 (ρh - manifoldDdc J (fun y : N => Real.log (F y)) hLF) ∧
      DifferentialForm.exteriorDerivative
        (ρh - manifoldDdc J (fun y : N => Real.log (F y)) hLF) = 0 ∧
      ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        (ρh - manifoldDdc J (fun y : N => Real.log (F y)) hLF) x ![u, w] =
          referenceRicciAt ρh F hLF x u w

/-- N5 (the germ form of the local formula; conditional). If `ρ` is the Ricci form of the
volume `hⁿ` and a globally smooth `f` agrees, near a point `x` of a chart, with the logarithm
of the density of `hⁿ` in that chart, then `ρ = −ddᶜ f` at `x`. This was the DEFINITION in
version 1. It asserts nothing where no such `f` exists; on a Hausdorff manifold R1 provides
one at every point. No Hausdorff hypothesis here. -/
def VolumeRicciGermContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h ρ : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x),
      IsVolumeRicciForm h h11 hpos ρ →
      ∀ (x₀ x : N), x ∈ (chartAt E x₀).source →
        ∀ (f : N → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f),
          f =ᶠ[𝓝 x] chartLogDensity h h11 hpos x₀ →
          ∀ u w : TangentSpace 𝓘(ℝ, E) x, ρ x ![u, w] = -(manifoldDdc J f hf x ![u, w])

/-- N6 (the Ricci form of a volume form is well defined). From R10 and R11: for a nowhere
zero smooth top-degree form `Ω`, `ρ(hⁿ) − ddᶜ log (volumeFormDensity Ω h)` is the same for
every positive real `(1,1)` reference form `h`. It is the Ricci form of the volume `|Ω|`. -/
def VolumeFormRicciWellDefinedContract : Prop :=
  ReferenceVolumeRepresentationContract.{uE, uN} → VolumeFormRepresentationContract.{uE, uN} →
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (Ω : DifferentialForm 𝓘(ℝ, E) N (Module.finrank ℝ E))
      (h h' ρh ρh' : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h)
      (hpos : ∀ x, PosAt h x) (h11' : IsReal11 h') (hpos' : ∀ x, PosAt h' x)
      (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (volumeFormDensity Ω h x)))
      (hLF' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun x : N => Real.log (volumeFormDensity Ω h' x))),
      (∀ x : N, Ω x (fun i => (Module.finBasis ℝ E i : TangentSpace 𝓘(ℝ, E) x)) ≠ 0) →
      IsVolumeRicciForm h h11 hpos ρh → IsVolumeRicciForm h' h11' hpos' ρh' →
      ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        referenceRicciAt ρh (volumeFormDensity Ω h) hLF x u w =
          referenceRicciAt ρh' (volumeFormDensity Ω h') hLF' x u w

/-- The six correspondences. -/
def ReferenceVolumeCorrespondences : Prop :=
  ReferenceReducesToKahlerContract.{uE, uN} ∧ CorrectionVanishesIffGaugeContract.{uE, uN} ∧
  VolumeRicciScalingContract.{uE, uN} ∧ ReferenceRicciFormContract.{uE, uN} ∧
  VolumeRicciGermContract.{uE, uN} ∧ VolumeFormRicciWellDefinedContract.{uE, uN}

end FCapacityReferenceVolumeRicciNative

end

/-! ## Part 3: The models, the consumers, the boundaries and the gate -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityNineConsumers
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowConsumers
open FCapacityReferenceVolumeRicci
open FCapacityReferenceVolumeRicciNative

namespace FCapacityReferenceVolumeRicciConsumers

universe uE uN

/-! ## 1. Flat, with a nonconstant multiplier -/

/-- The flat volume, produced: on `Model n` the volume Ricci form of `h₀ = ddᶜ ‖z‖²` is the
zero form. -/
def FlatVolumeRicciProducer : Prop :=
  ∀ (n : ℕ),
    letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
    ∃ (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))
      (h11 : IsReal11 (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq))
      (hpos : ∀ z, PosAt (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq) z),
      IsVolumeRicciForm (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq) h11 hpos
        (0 : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2)

/-- The Ricci form of `Ω = exp (−b‖z‖²/2) h₀ⁿ` is `(b/2) h₀`, and on the unit vector `e` of
`Model 1` at the origin its value on `(e, Je)` is `b`. The multiplier is not constant and the
reference Ricci form is not zero when `b ≠ 0`. -/
def FlatMultiplierEvaluation : Prop :=
  (∀ (n : ℕ),
    letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
    ∀ (b : ℝ) (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))
      (hLF : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞
        (fun z : Model n => Real.log (Real.exp (-(b * ‖z‖ ^ 2) / 2))))
      (z : Model n) (u w : TangentSpace 𝓘(ℝ, Model n) z),
      referenceRicciAt (0 : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2)
          (fun y : Model n => Real.exp (-(b * ‖y‖ ^ 2) / 2)) hLF z u w =
        b / 2 * manifoldDdc J (fun y : Model n => ‖y‖ ^ 2) hsq z ![u, w]) ∧
  (letI : IsManifold 𝓘(ℝ, Model 1) ∞ (Model 1) := ComplexManifold.realIsManifold
   let J := ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1)
   ∀ (b : ℝ)
     (hLF : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞
       (fun z : Model 1 => Real.log (Real.exp (-(b * ‖z‖ ^ 2) / 2)))),
     let e : Model 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℂ)
     e ≠ 0 ∧
     Real.exp (-(b * ‖e‖ ^ 2) / 2) = Real.exp (-b / 2) ∧
     Real.exp (-(b * ‖(0 : Model 1)‖ ^ 2) / 2) = 1 ∧
     referenceRicciAt (0 : DifferentialForm 𝓘(ℝ, Model 1) (Model 1) 2)
         (fun y : Model 1 => Real.exp (-(b * ‖y‖ ^ 2) / 2)) hLF (0 : Model 1) e (J 0 e) = b)

/-! ## 2. The correction term at work: a flow that is not the Ricci flow -/

/-- The scale of the metrics of the stationary-background quadratic solution, total in the
time: `1 + b · max 0 s`. -/
def stationaryFactor (b s : ℝ) : ℝ := 1 + b * max 0 s

/-- Every hypothesis of R7 at the stationary-background data on `Model n`, `b > 0`:
`h = h₀`, `ρh = 0`, `F = exp (−b‖z‖²/2)`, `α s = h₀`, `χ = 0`, `φ = quadPotential n b b`,
`v = quadSpeed n b b`, and the PRODUCED metrics `g s = scaleMetric (1 + b·max 0 s) g₀` with
`g₀ = formMetric h₀`. To be produced; the potential data are those of the accepted time
proof at `k = b` with reference `h = h₀`, for which `volumeRatio h₀ h₀ = 1`. -/
def StationaryBackgroundHypotheses : Prop :=
  ∀ (n : ℕ),
    letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
    ∀ (b T : ℝ), 0 < b → 0 < T →
    ∃ (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))
      (h11 : IsReal11 (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq))
      (hpos : ∀ z, PosAt (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq) z)
      (hc : ∀ s : ℝ, 0 < stationaryFactor b s),
      let h₀ : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2 :=
        manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq
      let g₀ : SmoothRiemannianMetric 𝓘(ℝ, Model n) (Model n) := formMetric h₀ h11 hpos
      let g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, Model n) (Model n) :=
        fun s => scaleMetric (stationaryFactor b s) (hc s) g₀
      let F : Model n → ℝ := fun z => Real.exp (-(b * ‖z‖ ^ 2) / 2)
      ∃ (_hLF : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => Real.log (F z)))
        (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞
          (FCapacityPotentialTimeEvolutionConsumers.quadPotential n b b τ))
        (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞
          (FCapacityPotentialTimeEvolutionConsumers.quadSpeed n b b τ)),
        IsVolumeRicciForm h₀ h11 hpos (0 : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2) ∧
        (∀ z, 0 < F z) ∧
        (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (z : Model n) (u u' : TangentSpace 𝓘(ℝ, Model n) z),
          HasDerivWithinAt (fun _ : ℝ => h₀ z ![u, u'])
            ((0 : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2) z ![u, u'])
            (Icc (0 : ℝ) T) τ) ∧
        (∀ s ∈ Icc (0 : ℝ) T, DifferentialForm.exteriorDerivative h₀ = 0) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × Model n =>
            FCapacityPotentialTimeEvolutionConsumers.quadPotential n b b p.1 p.2)
          (Icc (0 : ℝ) T ×ˢ univ) ∧
        (∀ τ ∈ Ioc (0 : ℝ) T, ∀ z,
          HasDerivWithinAt
            (fun s : ℝ => FCapacityPotentialTimeEvolutionConsumers.quadPotential n b b s z)
            (FCapacityPotentialTimeEvolutionConsumers.quadSpeed n b b τ z)
            (Icc (0 : ℝ) T) τ) ∧
        (∀ τ ∈ Ioc (0 : ℝ) T, ∀ z,
          FCapacityPotentialTimeEvolutionConsumers.quadSpeed n b b τ z =
            2 * Real.log (volumeRatio (h₀ + manifoldDdc J
              (FCapacityPotentialTimeEvolutionConsumers.quadPotential n b b τ) (hφ τ)) h₀ z /
              F z)) ∧
        (∀ s ∈ Icc (0 : ℝ) T, MetricOfForm (g s) (h₀ + manifoldDdc J
          (FCapacityPotentialTimeEvolutionConsumers.quadPotential n b b s) (hφ s))) ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ z u w : Model n,
          (g s).inner z u w = (1 + b * s) * (2 * inner ℝ u w))

/-- Consumer of R7 at the stationary background. The literal conclusion, with `χ = 0`,
`ρh = 0`; and its content: the left side is the derivative `b · 2⟪u, w⟫` of
`(1 + bs) · 2⟪u, w⟫`, the correction term is the same number, so the Ricci tensor of every
`g_τ` vanishes. On the unit vector `e` of `Model 1` at the origin the derivative of the
metric is `2b ≠ 0` while `−2 Ric = 0`: this family is not a Ricci flow, and the correction
term is the whole derivative. -/
def StationaryBackgroundConsumer : Prop :=
  ReferenceVolumeEvolutionContract.{0, 0} → StationaryBackgroundHypotheses →
  ∀ (n : ℕ),
    letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
    ∀ (b T : ℝ), 0 < b → 0 < T →
    ∀ (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))
      (h11 : IsReal11 (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq))
      (hpos : ∀ z, PosAt (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq) z)
      (hc : ∀ s : ℝ, 0 < stationaryFactor b s)
      (hLF : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞
        (fun z : Model n => Real.log (Real.exp (-(b * ‖z‖ ^ 2) / 2)))),
      let g₀ : SmoothRiemannianMetric 𝓘(ℝ, Model n) (Model n) :=
        formMetric (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq) h11 hpos
      let g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, Model n) (Model n) :=
        fun s => scaleMetric (stationaryFactor b s) (hc s) g₀
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ (z u w : Model n),
        HasDerivWithinAt (fun s : ℝ => (g s).inner z u w)
          (-2 * ricciTensor (g τ) z u w +
            ((0 : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2) z ![u, J z w] +
              2 * referenceRicciAt (0 : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2)
                (fun y : Model n => Real.exp (-(b * ‖y‖ ^ 2) / 2)) hLF z u (J z w)))
          (Icc (0 : ℝ) T) τ ∧
        2 * referenceRicciAt (0 : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2)
            (fun y : Model n => Real.exp (-(b * ‖y‖ ^ 2) / 2)) hLF z u (J z w) =
          b * (2 * inner ℝ u w) ∧
        HasDerivWithinAt (fun s : ℝ => (g s).inner z u w) (b * (2 * inner ℝ u w))
          (Icc (0 : ℝ) T) τ ∧
        ricciTensor (g τ) z u w = 0

/-- The nonzero value: for `n = 1`, on the unit vector `e` at the origin, the correction term
`b · 2⟪e, e⟫` is `2b`. -/
def StationaryBackgroundEvaluation : Prop :=
  let e : Model 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℂ)
  e ≠ 0 ∧ ∀ b : ℝ, b * (2 * inner ℝ e e) = 2 * b

/-! ## 3. Quartic and round -/

/-- The quartic volume on `Model 1`, produced: the volume Ricci form of
`h₁ = ddᶜ (‖z‖² + ‖z‖⁴)` is `−ddᶜ log (1 + 4‖z‖²)`, and its value on `(e, Je)` at the origin
is `−8`. -/
def QuarticVolumeRicciProducer : Prop :=
  letI : IsManifold 𝓘(ℝ, Model 1) ∞ (Model 1) := ComplexManifold.realIsManifold
  let J := ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1)
  ∃ (hρ : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4))
    (hl : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Model 1 => Real.log (1 + 4 * ‖z‖ ^ 2)))
    (h11 : IsReal11 (manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4) hρ))
    (hpos : ∀ z, PosAt (manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4) hρ) z),
    let ρ₁ : DifferentialForm 𝓘(ℝ, Model 1) (Model 1) 2 :=
      (-1 : ℝ) • manifoldDdc J (fun z : Model 1 => Real.log (1 + 4 * ‖z‖ ^ 2)) hl
    let e : Model 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℂ)
    IsVolumeRicciForm (manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4) hρ) h11 hpos ρ₁ ∧
    e ≠ 0 ∧ ρ₁ (0 : Model 1) ![e, J 0 e] = -8

/-- The round volume, produced: for the round metric `g_r` of the plane, with fundamental
form `ω_r`, the volume Ricci form of `ω_r` is `ω_r`, and `ω_r(1, J1) = 4` at the origin. -/
def RoundVolumeRicciProducer : Prop :=
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ ℂ := ComplexManifold.realIsManifold
  let J := ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := ℂ)
  let ωr : DifferentialForm 𝓘(ℝ, ℂ) ℂ 2 :=
    ComplexManifold.canonicalFundamentalForm CurvedMapEnergy.roundMetric
  ∃ (h11 : IsReal11 ωr) (hpos : ∀ z, PosAt ωr z),
    IsVolumeRicciForm ωr h11 hpos ωr ∧
    (1 : ℂ) ≠ 0 ∧ ωr (0 : ℂ) ![(1 : ℂ), J 0 (1 : ℂ)] = 4

/-! ## 3a. A reference form that is NOT closed (complex dimension two; correction 2)

All reference forms of sections 1–3 are closed. Here `hc = exp ‖z‖² · h₀` on `Model 2`: the
fundamental form of the conformal metric `exp ‖z‖² · g₀` (pinned
`DifferentialGeometry.Geometry.conformalMetric` with the weight `u = ‖z‖²/2`, factor
`exp (2u)`). It is a positive real `(1,1)`-form and it is not closed:
`d hc = exp ‖z‖² d‖z‖² ∧ h₀`, which does not vanish in complex dimension two. -/

/-- The conformal weight `u z = ‖z‖² / 2`; the conformal factor is `exp (2u) = exp ‖z‖²`. -/
def conformalWeight (z : Model 2) : ℝ := ‖z‖ ^ 2 / 2

/-- The non-closed reference form, produced. The weight is smooth; the fundamental form `hc`
of the conformal metric is a positive real `(1,1)`-form compatible with that metric and is
`exp ‖z‖² · h₀` on vectors. It is NOT closed: at the point `e₁`, on the vectors
`(e₁, e₂, Je₂)`, its exterior derivative is `4e` (the term `D_{e₁} (exp ‖z‖²) · h₀(e₂, Je₂)
= 2e · 2`; the other two terms vanish; convention of Mathlib's `extDeriv`, which the flat
`ddC` uses). Its volume is `exp (2‖z‖²)` times that of `h₀` (real dimension four), so the
Ricci form of its volume is `−ddᶜ (2‖z‖²) = −2 h₀`, which is `−4` on `(e₁, Je₁)`. -/
def ConformalReferenceProducer : Prop :=
  letI : IsManifold 𝓘(ℝ, Model 2) ∞ (Model 2) := ComplexManifold.realIsManifold
  let J := ComplexManifold.canonicalRealTangentJ (E := Model 2) (M := Model 2)
  ∃ (hsq : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞ (fun z : Model 2 => ‖z‖ ^ 2))
    (hu : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞ conformalWeight)
    (h11 : IsReal11 (manifoldDdc J (fun z : Model 2 => ‖z‖ ^ 2) hsq))
    (hpos : ∀ z, PosAt (manifoldDdc J (fun z : Model 2 => ‖z‖ ^ 2) hsq) z),
    let h₀ : DifferentialForm 𝓘(ℝ, Model 2) (Model 2) 2 :=
      manifoldDdc J (fun z : Model 2 => ‖z‖ ^ 2) hsq
    let gc : SmoothRiemannianMetric 𝓘(ℝ, Model 2) (Model 2) :=
      DifferentialGeometry.Geometry.conformalMetric (formMetric h₀ h11 hpos) conformalWeight hu
    let hc : DifferentialForm 𝓘(ℝ, Model 2) (Model 2) 2 :=
      ComplexManifold.canonicalFundamentalForm gc
    let e₁ : Model 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    let e₂ : Model 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    ∃ (h11c : IsReal11 hc) (hposc : ∀ z, PosAt hc z),
      MetricOfForm gc hc ∧
      (∀ (z : Model 2) (u w : TangentSpace 𝓘(ℝ, Model 2) z),
        hc z ![u, w] = Real.exp (‖z‖ ^ 2) * h₀ z ![u, w]) ∧
      DifferentialForm.exteriorDerivative hc e₁ ![e₁, e₂, J e₁ e₂] = 4 * Real.exp 1 ∧
      DifferentialForm.exteriorDerivative hc ≠ 0 ∧
      (∀ z : Model 2, volumeRatio hc h₀ z = Real.exp (2 * ‖z‖ ^ 2)) ∧
      IsVolumeRicciForm hc h11c hposc ((-2 : ℝ) • h₀) ∧
      e₁ ≠ 0 ∧ ((-2 : ℝ) • h₀) (0 : Model 2) ![e₁, J 0 e₁] = -4

/-- Consumer of R10 at the non-closed model. The same volume, `exp (2‖z‖²) h₀²`, presented
with the Kähler form `h₀` and the density `exp (2‖z‖²)`, and presented with the non-closed
form `hc` and the density `1`, has the same Ricci form on every pair of vectors. -/
def ConformalRepresentationConsumer : Prop :=
  ReferenceVolumeRepresentationContract.{0, 0} → ConformalReferenceProducer →
  letI : IsManifold 𝓘(ℝ, Model 2) ∞ (Model 2) := ComplexManifold.realIsManifold
  let J := ComplexManifold.canonicalRealTangentJ (E := Model 2) (M := Model 2)
  ∀ (hsq : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞ (fun z : Model 2 => ‖z‖ ^ 2))
    (hLF : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞
      (fun z : Model 2 => Real.log (Real.exp (2 * ‖z‖ ^ 2))))
    (hL1 : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞ (fun _ : Model 2 => Real.log (1 : ℝ)))
    (z : Model 2) (u w : TangentSpace 𝓘(ℝ, Model 2) z),
    referenceRicciAt (0 : DifferentialForm 𝓘(ℝ, Model 2) (Model 2) 2)
        (fun y : Model 2 => Real.exp (2 * ‖y‖ ^ 2)) hLF z u w =
      referenceRicciAt ((-2 : ℝ) • manifoldDdc J (fun z : Model 2 => ‖z‖ ^ 2) hsq)
        (fun _ : Model 2 => (1 : ℝ)) hL1 z u w

/-- Complex dimension zero and a volume form: the Gram determinant is `1`, so the density of
a top-degree form (a number at each point) is its absolute value, a free positive function
when the form does not vanish. -/
def VolumeFormDimensionZeroBoundary : Prop :=
  letI : IsManifold 𝓘(ℝ, Model 0) ∞ (Model 0) := ComplexManifold.realIsManifold
  ∀ (Ω : DifferentialForm 𝓘(ℝ, Model 0) (Model 0) (Module.finrank ℝ (Model 0)))
    (h : DifferentialForm 𝓘(ℝ, Model 0) (Model 0) 2) (z : Model 0),
    volumeFormDensity Ω h z =
      |Ω z (fun i => (Module.finBasis ℝ (Model 0) i : TangentSpace 𝓘(ℝ, Model 0) z))|

/-! ## 4. Boundary cases, separate from the models above -/

/-- Complex dimension zero, inhabited: on `Model 0` every two-form vanishes on vectors, and
the zero form is the volume Ricci form of every form. -/
def ReferenceVolumeDimensionZeroBoundary : Prop :=
  letI : IsManifold 𝓘(ℝ, Model 0) ∞ (Model 0) := ComplexManifold.realIsManifold
  ∀ (h ρ : DifferentialForm 𝓘(ℝ, Model 0) (Model 0) 2) (h11 : IsReal11 h)
    (hpos : ∀ z, PosAt h z),
    (∀ (z : Model 0) (u w : TangentSpace 𝓘(ℝ, Model 0) z), ρ z ![u, w] = 0) ∧
    IsVolumeRicciForm h h11 hpos (0 : DifferentialForm 𝓘(ℝ, Model 0) (Model 0) 2)

/-- Empty carrier: `IsVolumeRicciForm` quantifies over points, so on an empty manifold every
form is a volume Ricci form of every form. Recorded so that it is not mistaken for a
witness. -/
def ReferenceVolumeEmptyCarrierBoundary : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N] [IsEmpty N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (h ρ : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x),
      IsVolumeRicciForm h h11 hpos ρ

/-! ## 5. The gate -/

/-- The produced models and the hypothesis producer. -/
def ReferenceVolumeModelProducers : Prop :=
  FlatVolumeRicciProducer ∧ FlatMultiplierEvaluation ∧ StationaryBackgroundHypotheses ∧
  StationaryBackgroundEvaluation ∧ QuarticVolumeRicciProducer ∧ RoundVolumeRicciProducer ∧
  ConformalReferenceProducer

/-- The consumer and the boundary clauses. -/
def AllReferenceVolumeConsumers : Prop :=
  StationaryBackgroundConsumer ∧ ReferenceVolumeDimensionZeroBoundary ∧
  ReferenceVolumeEmptyCarrierBoundary ∧ ConformalRepresentationConsumer ∧
  VolumeFormDimensionZeroBoundary

/-- Everything the statement and proof phases must establish for this family. -/
def ReferenceVolumeGate : Prop :=
  ReferenceVolumeContracts.{uE, uN} ∧ ReferenceVolumeCorrespondences.{uE, uN} ∧
  ReferenceVolumeModelProducers ∧ AllReferenceVolumeConsumers

end FCapacityReferenceVolumeRicciConsumers

end

/-! ## Part 4: The flat operator in the linear chart, and standard charts -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci

namespace FCapacityReferenceVolumeRicciProof

universe uE uN

/-! ## 1. Flat lemmas on `Model n` -/

/-- A pair of vectors under a function. -/
theorem comp_vecTwo {α β : Type*} (f : α → β) (a b : α) : f ∘ ![a, b] = ![f a, f b] := by
  funext i
  fin_cases i <;> rfl

/-- Complex scalar multiplication on `Model k` through the real structure and `i`. -/
theorem complex_smul_eq (k : ℕ) (c : ℂ) (v : Model k) :
    c • v = (c.re : ℝ) • v + (c.im : ℝ) • (Complex.I • v) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im c]
  ring

/-- A real linear map between complex Euclidean models that commutes with multiplication by
`i` is the restriction of a complex linear map. -/
theorem exists_complexLinear_of_commute {m n : ℕ} (S : Model m →L[ℝ] Model n)
    (hS : ∀ v : Model m, S (complexJ m v) = complexJ n (S v)) :
    ∃ g : Model m →L[ℂ] Model n, g.restrictScalars ℝ = S := by
  have hI : ∀ v : Model m, S (Complex.I • v) = Complex.I • S v := hS
  have hsm : ∀ (c : ℂ) (v : Model m), S (c • v) = c • S v := by
    intro c v
    rw [complex_smul_eq m c v, complex_smul_eq n c (S v), map_add, map_smul, map_smul, hI v]
  let gl : Model m →ₗ[ℂ] Model n :=
    { toFun := S
      map_add' := S.map_add
      map_smul' := fun c v => hsm c v }
  exact ⟨⟨gl, S.continuous⟩, ContinuousLinearMap.ext fun _ => rfl⟩

/-- Pullback of `ddC` by a map that is real smooth on an open set and complex differentiable
at each of its points. The proof of the pinned `ddC_pullback`, which uses the complex
smoothness of the map only through these two consequences. -/
theorem ddC_pullback_of_differentiable {m n : ℕ} {Ω : Set (Model m)} {Λ : Set (Model n)}
    {F : Model m → Model n} {φ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hΛ : IsOpen Λ) (hFr : ContDiffOn ℝ ∞ F Ω)
    (hFc : ∀ y ∈ Ω, DifferentiableAt ℂ F y) (hmap : MapsTo F Ω Λ)
    (hφ : ContDiffOn ℝ ∞ φ Λ) {x : Model m} (hx : x ∈ Ω) :
    ddC (φ ∘ F) x = (ddC φ (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
  have hEq : dC (φ ∘ F) =ᶠ[𝓝 x]
      (fun y => (dC φ (F y)).compContinuousLinearMap (fderiv ℝ F y)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact dC_pullback (hFc y hy)
      ((hφ.contDiffAt (hΛ.mem_nhds (hmap hy))).differentiableAt (by simp))
  rw [ddC_eq_extDeriv ((hφ.comp hFr hmap).contDiffAt (hΩ.mem_nhds hx)),
    hEq.extDeriv_eq, extDeriv_pullback
      (((contDiffOn_dC hΛ hφ).contDiffAt (hΛ.mem_nhds (hmap hx))).differentiableAt
        (by simp))
      (hFr.contDiffAt (hΩ.mem_nhds hx)) (by simp),
    ← ddC_eq_extDeriv (hφ.contDiffAt (hΛ.mem_nhds (hmap hx)))]

/-- `ddC` of the negative of a function. -/
theorem ddC_neg_fun {n : ℕ} (φ : Model n → ℝ) (x : Model n) :
    ddC (fun y => -φ y) x = -ddC φ x := by
  have e : (fun y => -φ y) = (-1 : ℝ) • φ := by
    funext y
    simp
  rw [e, ddC_smul, neg_one_smul]

/-- `ddC` of a function plus a constant. -/
theorem ddC_add_const_fun {n : ℕ} (φ : Model n → ℝ) (c : ℝ) (x : Model n) :
    ddC (fun y => φ y + c) x = ddC φ x := by
  have h : fderiv ℝ (fun y => φ y + c) = fderiv ℝ φ :=
    funext fun y => fderiv_add_const (𝕜 := ℝ) (f := φ) (x := y) c
  rw [ddC, h]
  rfl

/-- `ddC` of a difference of two functions smooth on an open set. -/
theorem ddC_sub_fun {n : ℕ} {Ω : Set (Model n)} {φ ψ : Model n → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) {x : Model n} (hx : x ∈ Ω) :
    ddC (fun y => φ y - ψ y) x = ddC φ x - ddC ψ x := by
  have e : (fun y => φ y - ψ y) = φ + (fun y => -ψ y) := by
    funext y
    simp [sub_eq_add_neg]
  rw [e, ddC_add hΩ hφ hψ.neg hx, ddC_neg_fun, sub_eq_add_neg]

/-! ## 2. Transitions between standard charts -/

section Standard

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

local notation "Jc" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

variable {n : ℕ} {e e' : OpenPartialHomeomorph N (Model n)}

/-- The domain of the transition `e' ∘ e⁻¹` is open. -/
theorem transition_isOpen (e e' : OpenPartialHomeomorph N (Model n)) :
    IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
  e.isOpen_inter_preimage_symm e'.open_source

omit [FiniteDimensional ℂ E] in
/-- The transition between two standard charts is real smooth. -/
theorem transition_contDiffOn (he : IsStandardChartFor Jc n e)
    (he' : IsStandardChartFor Jc n e') :
    ContDiffOn ℝ ∞ (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) :=
  contMDiffOn_iff_contDiffOn.mp
    (he'.1.comp (he.2.1.mono inter_subset_left) fun _ hz => hz.2)

/-- The point `e y` is in the domain of the transition. -/
theorem mem_transition {y : N} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    e y ∈ e.target ∩ e.symm ⁻¹' e'.source :=
  ⟨e.map_source hy, by simpa only [mem_preimage, e.left_inv hy] using hy'⟩

omit [FiniteDimensional ℂ E] in
/-- The transition is real differentiable at `e y`. -/
theorem transition_differentiableAt (he : IsStandardChartFor Jc n e)
    (he' : IsStandardChartFor Jc n e') {y : N} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    DifferentiableAt ℝ (e' ∘ e.symm) (e y) :=
  ((transition_contDiffOn he he').contDiffAt
    ((transition_isOpen e e').mem_nhds (mem_transition hy hy'))).differentiableAt (by simp)

omit [FiniteDimensional ℂ E] in
/-- The chain rule for a transition: its derivative at `e y` carries the derivative of `e`
to the derivative of `e'`. -/
theorem transition_fderiv (he : IsStandardChartFor Jc n e)
    (he' : IsStandardChartFor Jc n e') {y : N} (hy : y ∈ e.source) (hy' : y ∈ e'.source)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    fderiv ℝ (e' ∘ e.symm) (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e y v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e' y v := by
  have hev : (e' : N → Model n) =ᶠ[𝓝 y] (e' ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hy] with p hp
    simp only [Function.comp_apply, e.left_inv hp]
  have hFd := transition_differentiableAt he he' hy hy'
  have hed : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Model n) e y :=
    (he.1.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hm : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Model n) ((e' ∘ e.symm) ∘ e) y
      ((mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (e' ∘ e.symm) (e y)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e y)) :=
    HasMFDerivAt.comp y hFd.mdifferentiableAt.hasMFDerivAt hed.hasMFDerivAt
  have h1 := (hm.congr_of_eventuallyEq hev).mfderiv
  rw [h1, mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℂ E] in
/-- The derivative of a standard chart is onto. -/
theorem mfderiv_standardChart_surjective (he : IsStandardChartFor Jc n e) {y : N}
    (hy : y ∈ e.source) (a : Model n) :
    ∃ v : TangentSpace 𝓘(ℝ, E) y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e y v = a := by
  have hsd : MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, E) e.symm (e y) :=
    (he.2.1.contMDiffAt (e.open_target.mem_nhds (e.map_source hy))).mdifferentiableAt
      (by simp)
  have hed : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Model n) e y :=
    (he.1.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hA : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Model n) e (e.symm (e y))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e y) :=
    (congrArg (fun p : N => HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Model n) e p
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e y)) (e.left_inv hy)).mpr hed.hasMFDerivAt
  have hid : (e ∘ e.symm : Model n → Model n) =ᶠ[𝓝 (e y)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hy)] with z hz
    exact e.right_inv hz
  have hm : HasMFDerivAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (e ∘ e.symm) (e y)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e y).comp
        (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, E) e.symm (e y))) :=
    HasMFDerivAt.comp (e y) hA hsd.hasMFDerivAt
  have hI : HasMFDerivAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (e ∘ e.symm) (e y)
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Model n) (e y))) :=
    (hasMFDerivAt_id (e y)).congr_of_eventuallyEq hid
  have hcomp := hasMFDerivAt_unique hm hI
  exact ⟨(mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, E) e.symm (e y) a : E),
    congrArg (fun T : Model n →L[ℝ] Model n => T a) hcomp⟩

omit [FiniteDimensional ℂ E] in
/-- The transition between two standard charts of the canonical complex structure is complex
differentiable at `e y`: its real derivative intertwines the two copies of `i`. -/
theorem transition_differentiableAt_complex (he : IsStandardChartFor Jc n e)
    (he' : IsStandardChartFor Jc n e') {y : N} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    DifferentiableAt ℂ (e' ∘ e.symm) (e y) := by
  have hFd := transition_differentiableAt he he' hy hy'
  have hcomm : ∀ a : Model n, fderiv ℝ (e' ∘ e.symm) (e y) (complexJ n a) =
      complexJ n (fderiv ℝ (e' ∘ e.symm) (e y) a) := by
    intro a
    obtain ⟨v, rfl⟩ := mfderiv_standardChart_surjective he hy a
    rw [← he.2.2 y hy v, transition_fderiv he he' hy hy', transition_fderiv he he' hy hy',
      he'.2.2 y hy' v]
  obtain ⟨g, hg⟩ := exists_complexLinear_of_commute _ hcomm
  exact (differentiableAt_iff_restrictScalars ℝ hFd).mpr ⟨g, hg⟩

omit [FiniteDimensional ℂ E] in
/-- Standard-chart independence of the flat `ddC` of a locally smooth function: for `ψ` smooth
on an open set `U` and two standard charts at a point `x` of `U`, the two flat expressions
agree on the images of every pair of tangent vectors. -/
theorem ddC_standardChart_eq (he : IsStandardChartFor Jc n e)
    (he' : IsStandardChartFor Jc n e') {ψ : N → ℝ} {U : Set N} (hU : IsOpen U)
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ U) {x : N} (hxU : x ∈ U) (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (u w : TangentSpace 𝓘(ℝ, E) x) :
    ddC (fun z => ψ (e.symm z)) (e x)
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e x u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e x w] =
      ddC (fun z => ψ (e'.symm z)) (e' x)
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e' x u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e' x w] := by
  let F : Model n → Model n := e' ∘ e.symm
  let φ : Model n → ℝ := fun z => ψ (e'.symm z)
  let Ω : Set (Model n) := e.target ∩ e.symm ⁻¹' (e'.source ∩ U)
  let Λ : Set (Model n) := e'.target ∩ e'.symm ⁻¹' U
  have hΩ : IsOpen Ω := e.isOpen_inter_preimage_symm (e'.open_source.inter hU)
  have hΛ : IsOpen Λ := e'.isOpen_inter_preimage_symm hU
  have hΩsub : Ω ⊆ e.target ∩ e.symm ⁻¹' e'.source := fun z hz => ⟨hz.1, hz.2.1⟩
  have hFr : ContDiffOn ℝ ∞ F Ω := (transition_contDiffOn he he').mono hΩsub
  have hFc : ∀ z ∈ Ω, DifferentiableAt ℂ F z := by
    intro z hz
    have h := transition_differentiableAt_complex he he' (e.map_target hz.1) hz.2.1
    rwa [e.right_inv hz.1] at h
  have hmap : MapsTo F Ω Λ := by
    intro z hz
    refine ⟨e'.map_source hz.2.1, ?_⟩
    change e'.symm (e' (e.symm z)) ∈ U
    rw [e'.left_inv hz.2.1]
    exact hz.2.2
  have hφ : ContDiffOn ℝ ∞ φ Λ :=
    contMDiffOn_iff_contDiffOn.mp
      (hψ.comp (he'.2.1.mono inter_subset_left) fun _ hz => hz.2)
  have hxΩ : e x ∈ Ω :=
    ⟨e.map_source hx, by simpa only [mem_preimage, e.left_inv hx] using ⟨hx', hxU⟩⟩
  have hev : (fun z => ψ (e.symm z)) =ᶠ[𝓝 (e x)] φ ∘ F := by
    filter_upwards [hΩ.mem_nhds hxΩ] with z hz
    change ψ (e.symm z) = ψ (e'.symm (e' (e.symm z)))
    rw [e'.left_inv hz.2.1]
  have hFx : F (e x) = e' x := by
    change e' (e.symm (e x)) = e' x
    rw [e.left_inv hx]
  have h1 : ddC (fun z => ψ (e.symm z)) (e x) =
      (ddC φ (F (e x))).compContinuousLinearMap (fderiv ℝ F (e x)) :=
    (ddC_congr hev).trans (ddC_pullback_of_differentiable hΩ hΛ hFr hFc hmap hφ hxΩ)
  have h2 := congrArg (fun T : RealForm n 2 =>
    T ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e x u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e x w]) h1
  have h3 : (fderiv ℝ (e' ∘ e.symm) (e x)) ∘
      (![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e x u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e x w] :
        Fin 2 → Model n) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e' x u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e' x w] := by
    funext i
    fin_cases i
    · exact transition_fderiv he he' hx hx' u
    · exact transition_fderiv he he' hx hx' w
  have h4 := congrArg (fun m : Fin 2 → Model n => ddC φ (F (e x)) m) h3
  have h5 := congrArg (fun p : Model n => ddC φ p
    ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e' x u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) e' x w]) hFx
  exact h2.trans (h4.trans h5)

/-! ## 3. The local `ddᶜ` -/

variable (E) in
/-- The fixed complex linear identification of the model with `Model (finrank ℂ E)`. -/
def modelIso : E ≃L[ℂ] Model (Module.finrank ℂ E) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- A point is in the source of its linear chart. -/
theorem mem_linearChart_source {k : ℕ} (L : E ≃L[ℂ] Model k) (x : N) :
    x ∈ (linearChart L x).source := by
  simp [linearChart]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The source of a linear chart is the source of the preferred chart. -/
theorem linearChart_source {k : ℕ} (L : E ≃L[ℂ] Model k) (x : N) :
    (linearChart L x).source = (chartAt E x).source := by
  simp [linearChart]

omit [FiniteDimensional ℂ E] in
/-- The derivative of the linear chart at its centre is `L`. -/
theorem mfderiv_linearChart_self {k : ℕ} (L : E ≃L[ℂ] Model k) (x : N)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model k) (linearChart L x) x v = L (v : E) := by
  rw [mfderiv_linearChart L x (mem_chart_source E x)]
  exact congrArg (fun y : E => L y)
    (FCapacityNineConsumers.mfderiv_chartAt_self (E := E) x v)

/-- The local `ddᶜ` of a function at a point, on a pair of tangent vectors: the flat `ddC`
of the function read in the linear standard chart at the point. For a function that is
smooth near the point it is the flat `ddC` in ANY standard chart
(`ddC_eq_localDdc_of_standardChart`). -/
def localDdc (ψ : N → ℝ) (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  ddC (fun z => ψ ((linearChart (modelIso E) x).symm z)) (linearChart (modelIso E) x x)
    ![modelIso E (u : E), modelIso E (w : E)]

/-- The flat `ddC` of a locally smooth function, read in any standard chart, is its local
`ddᶜ`. -/
theorem ddC_eq_localDdc_of_standardChart
    {e : OpenPartialHomeomorph N (Model (Module.finrank ℂ E))}
    (he : IsStandardChartFor Jc (Module.finrank ℂ E) e) {ψ : N → ℝ} {U : Set N}
    (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ U) {x : N} (hxU : x ∈ U)
    (hx : x ∈ e.source) (u w : TangentSpace 𝓘(ℝ, E) x) :
    ddC (fun z => ψ (e.symm z)) (e x)
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x u,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x w] =
      localDdc ψ x u w := by
  have h := ddC_standardChart_eq he (isStandardChartFor_linearChart (modelIso E) x) hU hψ hxU
    hx (mem_linearChart_source (modelIso E) x) u w
  rw [h, mfderiv_linearChart_self, mfderiv_linearChart_self]
  rfl

/-- `ddᶜ` of a global smooth function is its local `ddᶜ`. -/
theorem manifoldDdc_eq_localDdc (f : N → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    manifoldDdc Jc f hf x ![u, w] = localDdc f x u w := by
  rw [manifoldDdc_apply_of_isStandardChartFor _
    (isStandardChartFor_linearChart (modelIso E) x) hf
    (mem_linearChart_source (modelIso E) x) u w, mfderiv_linearChart_self,
    mfderiv_linearChart_self]
  rfl

/-- Functions that agree near a point have the same germ in a chart at the point. -/
theorem eventuallyEq_comp_symm {k : ℕ} (e : OpenPartialHomeomorph N (Model k)) {ψ ψ' : N → ℝ}
    {x : N} (hx : x ∈ e.source) (h : ψ =ᶠ[𝓝 x] ψ') :
    (fun z => ψ (e.symm z)) =ᶠ[𝓝 (e x)] fun z => ψ' (e.symm z) := by
  have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hx)
  have h' : ∀ᶠ p in 𝓝 (e.symm (e x)), ψ p = ψ' p := by
    rwa [e.left_inv hx]
  exact hc.eventually h'

omit [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- Locality of the local `ddᶜ`. -/
theorem localDdc_congr {ψ ψ' : N → ℝ} {x : N} (h : ψ =ᶠ[𝓝 x] ψ')
    (u w : TangentSpace 𝓘(ℝ, E) x) : localDdc ψ x u w = localDdc ψ' x u w := by
  unfold localDdc
  rw [ddC_congr (eventuallyEq_comp_symm _ (mem_linearChart_source (modelIso E) x) h)]

omit [FiniteDimensional ℂ E] in
/-- A function smooth on an open set is smooth on the corresponding open set of a standard
chart. -/
theorem contDiffOn_comp_symm_of_standardChart {k : ℕ}
    {e : OpenPartialHomeomorph N (Model k)} (he : IsStandardChartFor Jc k e) {ψ : N → ℝ}
    {U : Set N} (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ U) :
    ContDiffOn ℝ ∞ (fun z => ψ (e.symm z)) (e.target ∩ e.symm ⁻¹' U) :=
  contMDiffOn_iff_contDiffOn.mp (hψ.comp (he.2.1.mono inter_subset_left) fun _ hz => hz.2)

omit [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The local `ddᶜ` of a constant vanishes. -/
theorem localDdc_const (c : ℝ) (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    localDdc (fun _ : N => c) x u w = 0 := by
  unfold localDdc
  exact congrArg (fun T : RealForm (Module.finrank ℂ E) 2 => T _) (ddC_const c _)

omit [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The local `ddᶜ` of a negative. -/
theorem localDdc_neg (ψ : N → ℝ) (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    localDdc (fun y => -ψ y) x u w = -localDdc ψ x u w := by
  unfold localDdc
  exact congrArg (fun T : RealForm (Module.finrank ℂ E) 2 => T _)
    (ddC_neg_fun (fun z => ψ ((linearChart (modelIso E) x).symm z)) _)

omit [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The local `ddᶜ` of a constant multiple. -/
theorem localDdc_const_mul (c : ℝ) (ψ : N → ℝ) (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    localDdc (fun y => c * ψ y) x u w = c * localDdc ψ x u w := by
  unfold localDdc
  have e : (fun z => c * ψ ((linearChart (modelIso E) x).symm z)) =
      c • fun z => ψ ((linearChart (modelIso E) x).symm z) := by
    funext z
    simp
  rw [e]
  exact congrArg (fun T : RealForm (Module.finrank ℂ E) 2 => T _) (ddC_smul c _ _)

omit [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The local `ddᶜ` of a function plus a constant. -/
theorem localDdc_add_const (ψ : N → ℝ) (c : ℝ) (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    localDdc (fun y => ψ y + c) x u w = localDdc ψ x u w := by
  unfold localDdc
  rw [ddC_add_const_fun (fun z => ψ ((linearChart (modelIso E) x).symm z)) c]

/-- Additivity of the local `ddᶜ` for functions smooth on an open set. -/
theorem localDdc_add {A B : N → ℝ} {U : Set N} (hU : IsOpen U)
    (hA : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ A U) (hB : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ B U)
    {x : N} (hx : x ∈ U) (u w : TangentSpace 𝓘(ℝ, E) x) :
    localDdc (fun y => A y + B y) x u w = localDdc A x u w + localDdc B x u w := by
  have he := isStandardChartFor_linearChart (modelIso E) x
  have hxs := mem_linearChart_source (modelIso E) x
  have hΛ : IsOpen ((linearChart (modelIso E) x).target ∩
      (linearChart (modelIso E) x).symm ⁻¹' U) :=
    (linearChart (modelIso E) x).isOpen_inter_preimage_symm hU
  have hxΛ : linearChart (modelIso E) x x ∈ (linearChart (modelIso E) x).target ∩
      (linearChart (modelIso E) x).symm ⁻¹' U :=
    ⟨(linearChart (modelIso E) x).map_source hxs,
      by simpa only [mem_preimage, (linearChart (modelIso E) x).left_inv hxs] using hx⟩
  unfold localDdc
  have h := ddC_add hΛ (contDiffOn_comp_symm_of_standardChart he hA)
    (contDiffOn_comp_symm_of_standardChart he hB) hxΛ
  change ddC ((fun z => A ((linearChart (modelIso E) x).symm z)) +
    fun z => B ((linearChart (modelIso E) x).symm z)) _ _ = _
  exact congrArg (fun T : RealForm (Module.finrank ℂ E) 2 => T _) h

/-- The local `ddᶜ` of a difference of functions smooth on an open set. -/
theorem localDdc_sub {A B : N → ℝ} {U : Set N} (hU : IsOpen U)
    (hA : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ A U) (hB : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ B U)
    {x : N} (hx : x ∈ U) (u w : TangentSpace 𝓘(ℝ, E) x) :
    localDdc (fun y => A y - B y) x u w = localDdc A x u w - localDdc B x u w := by
  have hnB : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => -B y) U := hB.neg
  have h := localDdc_add hU hA hnB hx u w
  rw [localDdc_neg] at h
  have e : (fun y => A y - B y) = fun y => A y + -B y := by
    funext y
    ring
  rw [e, h]
  ring

/-- The local `ddᶜ` of a function smooth near the point is of type `(1,1)`. -/
theorem localDdc_canonicalJ {ψ : N → ℝ} {U : Set N} (hU : IsOpen U)
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ U) {x : N} (hx : x ∈ U)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    localDdc ψ x (Jc x u) (Jc x w) = localDdc ψ x u w := by
  have he := isStandardChartFor_linearChart (modelIso E) x
  have hxs := mem_linearChart_source (modelIso E) x
  have hΛ : IsOpen ((linearChart (modelIso E) x).target ∩
      (linearChart (modelIso E) x).symm ⁻¹' U) :=
    (linearChart (modelIso E) x).isOpen_inter_preimage_symm hU
  have hxΛ : linearChart (modelIso E) x x ∈ (linearChart (modelIso E) x).target ∩
      (linearChart (modelIso E) x).symm ⁻¹' U :=
    ⟨(linearChart (modelIso E) x).map_source hxs,
      by simpa only [mem_preimage, (linearChart (modelIso E) x).left_inv hxs] using hx⟩
  have hat := (contDiffOn_comp_symm_of_standardChart he hψ).contDiffAt (hΛ.mem_nhds hxΛ)
  have hJ : ∀ v : TangentSpace 𝓘(ℝ, E) x, modelIso E ((Jc x v : TangentSpace 𝓘(ℝ, E) x) : E) =
      complexJ (Module.finrank ℂ E) (modelIso E (v : E)) := by
    intro v
    let vE : E := v
    have h1 : ((Jc x v : TangentSpace 𝓘(ℝ, E) x) : E) = Complex.I • vE :=
      FCapacityNineConsumers.canonicalRealTangentJ_eq_smul x vE
    have h2 : modelIso E (Complex.I • vE) = Complex.I • modelIso E vE := map_smul _ _ _
    exact (congrArg (fun q : E => modelIso E q) h1).trans h2
  unfold localDdc
  rw [hJ u, hJ w]
  exact ddC_complexJ hat _ _

omit [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The local `ddᶜ` in the preferred chart at the point: the flat expression `modelDdc` on the
model `E`. No regularity is needed. -/
theorem localDdc_eq_modelDdc (ψ : N → ℝ) (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    localDdc ψ x u w =
      modelDdc (E := E) (fun z : E => ψ ((extChartAt 𝓘(ℝ, E) x).symm z))
        (extChartAt 𝓘(ℝ, E) x x) u w := by
  let L := modelIso E
  let Ls : Model (Module.finrank ℂ E) ≃L[ℝ] E :=
    { L.symm.toLinearEquiv.restrictScalars ℝ with
      continuous_toFun := L.symm.continuous
      continuous_invFun := L.continuous }
  have hcomp : (fun z => ψ ((linearChart L x).symm z)) =
      (fun z : E => ψ ((extChartAt 𝓘(ℝ, E) x).symm z)) ∘ Ls := by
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
  have ha : Ls (L uE) = uE := L.symm_apply_apply uE
  have hb : Ls (L wE) = wE := L.symm_apply_apply wE
  have hc : Ls (complexJ (Module.finrank ℂ E) (L wE)) = Complex.I • wE := h3 wE
  have hd' : Ls (complexJ (Module.finrank ℂ E) (L uE)) = Complex.I • uE := h3 uE
  change ddC (fun z => ψ ((linearChart L x).symm z)) (linearChart L x x) ![L uE, L wE] = _
  rw [hcomp, hex, ddC_apply, ContinuousLinearEquiv.comp_right_fderiv_fderiv Ls,
    ContinuousLinearEquiv.comp_right_fderiv_fderiv Ls, h1]
  rw [ha, hb, hc, hd']
  rfl

end Standard

end FCapacityReferenceVolumeRicciProof

end

/-! ## Part 5: The logarithm of the Jacobian of a transition is pluriharmonic -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci

namespace FCapacityReferenceVolumeRicciProof

universe uE uN

section Algebra

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The absolute value of the real determinant of a complex linear endomorphism is the
squared modulus of its complex determinant. -/
theorem abs_det_restrictScalars (A : E →L[ℂ] E) :
    |(A.restrictScalars ℝ).det| = Complex.normSq A.det := by
  have h : (A.restrictScalars ℝ).det = Complex.normSq A.det := by
    change LinearMap.det ((A : E →ₗ[ℂ] E).restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  rw [h, abs_of_nonneg (Complex.normSq_nonneg _)]

/-- The determinant of a continuous complex linear endomorphism of a finite-dimensional space
is a complex smooth function of the endomorphism: in a basis it is the determinant of the
matrix, whose entries are linear in the endomorphism. -/
theorem contDiff_clm_det : ContDiff ℂ ∞ (fun A : E →L[ℂ] E => A.det) := by
  classical
  let b := Module.finBasis ℂ E
  let T : (E →L[ℂ] E) →ₗ[ℂ]
      Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ :=
    (LinearMap.toMatrix b b).toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℂ
  have hlin : ContDiff ℂ ∞ (fun A : E →L[ℂ] E => T A) :=
    (LinearMap.toContinuousLinearMap T).contDiff
  have hdet : ContDiff ℂ ∞ (fun A : E →L[ℂ] E => (T A).det) :=
    (Matrix.contDiff_det (𝕜 := ℂ) (R := ℂ)).comp hlin
  have e : (fun A : E →L[ℂ] E => A.det) = fun A : E →L[ℂ] E => (T A).det := by
    funext A
    exact (LinearMap.det_toMatrix b (A : E →ₗ[ℂ] E)).symm
  rw [e]
  exact hdet

end Algebra

section Transition

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

/-- The domain, in the chart at `x₁`, of the transition to the chart at `x₀`. -/
def transitionDomain (x₁ x₀ : N) : Set E :=
  (chartAt E x₁).target ∩ (chartAt E x₁).symm ⁻¹' (chartAt E x₀).source

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The domain of a transition is open. -/
theorem isOpen_transitionDomain (x₁ x₀ : N) : IsOpen (transitionDomain (E := E) x₁ x₀) :=
  (chartAt E x₁).isOpen_inter_preimage_symm (chartAt E x₀).open_source

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The image of a point of the overlap is in the domain of the transition. -/
theorem mem_transitionDomain {x₁ x₀ x : N} (hx1 : x ∈ (chartAt E x₁).source)
    (hx0 : x ∈ (chartAt E x₀).source) : chartAt E x₁ x ∈ transitionDomain (E := E) x₁ x₀ :=
  ⟨(chartAt E x₁).map_source hx1,
    by simpa only [mem_preimage, (chartAt E x₁).left_inv hx1] using hx0⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The transition between two preferred charts is complex smooth on its domain: it is a
member of the groupoid of the complex structure, and for the model with corners of a vector
space that membership is this statement up to the identity maps of the model. -/
theorem transition_contDiffOn_complex (x₁ x₀ : N) :
    ContDiffOn ℂ ∞ ((chartAt E x₀) ∘ (chartAt E x₁).symm) (transitionDomain (E := E) x₁ x₀) := by
  have hc : (chartAt E x₁).symm ≫ₕ chartAt E x₀ ∈ contDiffGroupoid ∞ 𝓘(ℂ, E) :=
    IsManifold.compatible_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x₁)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x₀)
  have h1 : ContDiffOn ℂ ∞
      (𝓘(ℂ, E) ∘ ((chartAt E x₁).symm ≫ₕ chartAt E x₀) ∘ 𝓘(ℂ, E).symm)
      (𝓘(ℂ, E).symm ⁻¹' ((chartAt E x₁).symm ≫ₕ chartAt E x₀).source ∩ range 𝓘(ℂ, E)) :=
    hc.1
  exact (h1.mono fun z hz => ⟨hz, ⟨z, rfl⟩⟩).congr fun z _ => rfl

/-- The complex Jacobian determinant of the transition from the chart at `x₁` to the chart at
`x₀`, as a function on the model. -/
def transitionJacobian (x₁ x₀ : N) (z : E) : ℂ :=
  (fderiv ℂ ((chartAt E x₀) ∘ (chartAt E x₁).symm) z).det

omit [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The complex Jacobian determinant is complex smooth on the domain of the transition. -/
theorem transitionJacobian_contDiffOn (x₁ x₀ : N) :
    ContDiffOn ℂ ∞ (transitionJacobian (E := E) x₁ x₀) (transitionDomain (E := E) x₁ x₀) :=
  contDiff_clm_det.comp_contDiffOn
    ((transition_contDiffOn_complex x₁ x₀).fderiv_of_isOpen (isOpen_transitionDomain x₁ x₀)
      (m := ∞) (by simp))

omit [FiniteDimensional ℂ E] in
/-- The real tangent coordinate change is the restriction of the complex derivative of the
holomorphic transition: both are the real derivative of the same map at the same point. -/
theorem tangentCoordChange_eq_restrictScalars (x₁ x₀ : N) {x : N}
    (hx1 : x ∈ (chartAt E x₁).source) (hx0 : x ∈ (chartAt E x₀).source) :
    (tangentCoordChange 𝓘(ℝ, E) x₁ x₀ x : E →L[ℝ] E) =
      (fderiv ℂ ((chartAt E x₀) ∘ (chartAt E x₁).symm) (chartAt E x₁ x)).restrictScalars ℝ := by
  have hd : DifferentiableAt ℂ ((chartAt E x₀) ∘ (chartAt E x₁).symm) (chartAt E x₁ x) :=
    ((transition_contDiffOn_complex x₁ x₀).contDiffAt
      ((isOpen_transitionDomain x₁ x₀).mem_nhds
        (mem_transitionDomain hx1 hx0))).differentiableAt (by simp)
  have hz : x ∈ (extChartAt 𝓘(ℝ, E) x₁).source ∩ (extChartAt 𝓘(ℝ, E) x₀).source :=
    ⟨by rw [extChartAt_source]; exact hx1, by rw [extChartAt_source]; exact hx0⟩
  have hr0 : range (𝓘(ℝ, E) : E → E) = univ := Set.range_id
  have hr : range (𝓘(ℝ, E) : E → E) ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x₁ x) := by
    rw [hr0]
    exact univ_mem
  have h2 : HasFDerivAt ((chartAt E x₀) ∘ (chartAt E x₁).symm)
      (tangentCoordChange 𝓘(ℝ, E) x₁ x₀ x) (chartAt E x₁ x) :=
    (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) hz).hasFDerivAt hr
  have h3 : HasFDerivAt ((chartAt E x₀) ∘ (chartAt E x₁).symm)
      ((fderiv ℂ ((chartAt E x₀) ∘ (chartAt E x₁).symm) (chartAt E x₁ x)).restrictScalars ℝ)
      (chartAt E x₁ x) := hd.hasFDerivAt.restrictScalars ℝ
  exact h2.unique h3

/-- On the overlap of two charts the absolute real Jacobian of the tangent coordinate change
is the squared modulus of the complex Jacobian determinant. -/
theorem abs_det_tangentCoordChange (x₁ x₀ : N) {x : N} (hx1 : x ∈ (chartAt E x₁).source)
    (hx0 : x ∈ (chartAt E x₀).source) :
    |(tangentCoordChange 𝓘(ℝ, E) x₁ x₀ x : E →L[ℝ] E).det| =
      Complex.normSq (transitionJacobian (E := E) x₁ x₀ (chartAt E x₁ x)) := by
  rw [tangentCoordChange_eq_restrictScalars x₁ x₀ hx1 hx0, abs_det_restrictScalars]
  rfl

/-- The logarithm of the absolute real Jacobian of a tangent coordinate change is smooth on
the overlap of the two charts, when the Jacobian does not vanish there. -/
theorem contMDiffOn_log_abs_det_tangentCoordChange (x₁ x₀ : N)
    (hne : ∀ y ∈ (chartAt E x₁).source ∩ (chartAt E x₀).source,
      (tangentCoordChange 𝓘(ℝ, E) x₁ x₀ y : E →L[ℝ] E).det ≠ 0) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y => Real.log |(tangentCoordChange 𝓘(ℝ, E) x₁ x₀ y : E →L[ℝ] E).det|)
      ((chartAt E x₁).source ∩ (chartAt E x₀).source) := by
  have hc : chartAt E x₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ N :=
    IsManifold.chart_mem_maximalAtlas x₁
  have hcr : chartAt E x₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N :=
    ComplexManifold.maximalAtlas_real hc
  have ha := transitionJacobian_contDiffOn (E := E) x₁ x₀
  have hq : ContDiffOn ℝ ∞ (fun z => Complex.normSq (transitionJacobian (E := E) x₁ x₀ z))
      (transitionDomain (E := E) x₁ x₀) := by
    simpa only [Complex.normSq_eq_norm_sq] using (ha.restrict_scalars ℝ).norm_sq ℂ
  have hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y => Complex.normSq (transitionJacobian (E := E) x₁ x₀ (chartAt E x₁ y)))
      ((chartAt E x₁).source ∩ (chartAt E x₀).source) :=
    (contMDiffOn_iff_contDiffOn.mpr hq).comp
      ((contMDiffOn_of_mem_maximalAtlas hcr).mono inter_subset_left)
      fun y hy => mem_transitionDomain hy.1 hy.2
  have hlog : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y => Real.log (Complex.normSq
        (transitionJacobian (E := E) x₁ x₀ (chartAt E x₁ y))))
      ((chartAt E x₁).source ∩ (chartAt E x₀).source) := by
    intro y hy
    have hpos : Complex.normSq (transitionJacobian (E := E) x₁ x₀ (chartAt E x₁ y)) ≠ 0 := by
      rw [← abs_det_tangentCoordChange x₁ x₀ hy.1 hy.2]
      exact abs_ne_zero.mpr (hne y hy)
    exact (Real.contDiffAt_log.mpr hpos).contMDiffAt.comp_contMDiffWithinAt y (hG y hy)
  refine hlog.congr fun y hy => ?_
  rw [abs_det_tangentCoordChange x₁ x₀ hy.1 hy.2]

/-- The logarithm of the absolute real Jacobian of a tangent coordinate change has zero local
`ddᶜ` at every point of the overlap: it is `log |a|²` for the holomorphic Jacobian
determinant `a`. -/
theorem localDdc_log_abs_det_tangentCoordChange (x₁ x₀ : N)
    (hne : ∀ y ∈ (chartAt E x₁).source ∩ (chartAt E x₀).source,
      (tangentCoordChange 𝓘(ℝ, E) x₁ x₀ y : E →L[ℝ] E).det ≠ 0)
    {x : N} (hx1 : x ∈ (chartAt E x₁).source) (hx0 : x ∈ (chartAt E x₀).source)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    localDdc (fun y => Real.log |(tangentCoordChange 𝓘(ℝ, E) x₁ x₀ y : E →L[ℝ] E).det|)
      x u w = 0 := by
  have he₁ := isStandardChartFor_linearChart (modelIso E) x₁
  have hxe : x ∈ (linearChart (modelIso E) x₁).source := by
    rw [linearChart_source]
    exact hx1
  have hU : IsOpen ((chartAt E x₁).source ∩ (chartAt E x₀).source) :=
    (chartAt E x₁).open_source.inter (chartAt E x₀).open_source
  have hsm := contMDiffOn_log_abs_det_tangentCoordChange x₁ x₀ hne
  -- the Jacobian read in the linear chart
  have hΛ : IsOpen ((modelIso E).symm ⁻¹' transitionDomain (E := E) x₁ x₀) :=
    (isOpen_transitionDomain x₁ x₀).preimage (modelIso E).symm.continuous
  have hb : ContDiffOn ℂ ∞
      (fun z => transitionJacobian (E := E) x₁ x₀ ((modelIso E).symm z))
      ((modelIso E).symm ⁻¹' transitionDomain (E := E) x₁ x₀) :=
    (transitionJacobian_contDiffOn (E := E) x₁ x₀).comp
      ((modelIso E).symm : Model (Module.finrank ℂ E) →L[ℂ] E).contDiff.contDiffOn
      fun _ hz => hz
  have hex : linearChart (modelIso E) x₁ x = modelIso E (chartAt E x₁ x) := by
    simp [linearChart]
  have hback : (modelIso E).symm (linearChart (modelIso E) x₁ x) = chartAt E x₁ x := by
    rw [hex, (modelIso E).symm_apply_apply]
  have hxΛ : linearChart (modelIso E) x₁ x ∈
      (modelIso E).symm ⁻¹' transitionDomain (E := E) x₁ x₀ := by
    change (modelIso E).symm (linearChart (modelIso E) x₁ x) ∈ transitionDomain (E := E) x₁ x₀
    rw [hback]
    exact mem_transitionDomain hx1 hx0
  have hbx : transitionJacobian (E := E) x₁ x₀
      ((modelIso E).symm (linearChart (modelIso E) x₁ x)) ≠ 0 := by
    rw [hback]
    intro h0
    have h1 := abs_det_tangentCoordChange x₁ x₀ hx1 hx0
    rw [h0, map_zero] at h1
    exact hne x ⟨hx1, hx0⟩ (abs_eq_zero.mp h1)
  have hev : (fun z => Real.log |(tangentCoordChange 𝓘(ℝ, E) x₁ x₀
      ((linearChart (modelIso E) x₁).symm z) : E →L[ℝ] E).det|) =ᶠ[𝓝
        (linearChart (modelIso E) x₁ x)]
      fun z => Real.log (Complex.normSq
        (transitionJacobian (E := E) x₁ x₀ ((modelIso E).symm z))) := by
    filter_upwards [hΛ.mem_nhds hxΛ] with z hz
    have hsymm : (linearChart (modelIso E) x₁).symm z =
        (chartAt E x₁).symm ((modelIso E).symm z) := by simp [linearChart]
    have hy1 : (chartAt E x₁).symm ((modelIso E).symm z) ∈ (chartAt E x₁).source :=
      (chartAt E x₁).map_target hz.1
    have hy0 : (chartAt E x₁).symm ((modelIso E).symm z) ∈ (chartAt E x₀).source := hz.2
    rw [hsymm, abs_det_tangentCoordChange x₁ x₀ hy1 hy0, (chartAt E x₁).right_inv hz.1]
  have hzero : ddC (fun z => Real.log |(tangentCoordChange 𝓘(ℝ, E) x₁ x₀
      ((linearChart (modelIso E) x₁).symm z) : E →L[ℝ] E).det|)
      (linearChart (modelIso E) x₁ x) = 0 :=
    (ddC_congr hev).trans (ddC_log_normSq hΛ hb hxΛ hbx)
  have hloc := ddC_eq_localDdc_of_standardChart he₁ hU hsm ⟨hx1, hx0⟩ hxe u w
  refine hloc.symm.trans ?_
  exact congrArg (fun T : RealForm (Module.finrank ℂ E) 2 => T _) hzero

end Transition

end FCapacityReferenceVolumeRicciProof

end

/-! ## Part 6: Proof of R1 and R2: the logarithmic chart density -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci

namespace FCapacityReferenceVolumeRicciProof

universe uE uN

section Density

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

local notation "Jc" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

variable (h : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)

/-- The chart density of the metric of a form is positive on the chart. -/
theorem chartDensity_formMetric_pos (x₀ : N) {y : N} (hy : y ∈ (chartAt E x₀).source) :
    0 < Integral.Measure.chartDensity (formMetric h h11 hpos) x₀ y :=
  Integral.Measure.chartDensity_pos (formMetric h h11 hpos) x₀ hy

/-- D1: the logarithm of the chart density is smooth on the source of its chart. -/
theorem chartLogDensity_contMDiffOn (x₀ : N) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (chartLogDensity h h11 hpos x₀) (chartAt E x₀).source := by
  have hd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (Integral.Measure.chartDensity (formMetric h h11 hpos) x₀) (chartAt E x₀).source :=
    Integral.Measure.chartDensity_contMDiffOn (formMetric h h11 hpos) x₀
  intro y hy
  have hp := chartDensity_formMetric_pos h h11 hpos x₀ hy
  change ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
    (fun y => Real.log (Integral.Measure.chartDensity (formMetric h h11 hpos) x₀ y))
    (chartAt E x₀).source y
  exact (Real.contDiffAt_log.mpr hp.ne').contMDiffAt.comp_contMDiffWithinAt y (hd y hy)

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- On a Hausdorff manifold a function smooth on an open set has, at each point of the set, a
globally smooth function with the same germ: multiply by a bump function supported in the
set. -/
theorem exists_global_representative [T2Space N] {ψ : N → ℝ} {U : Set N} (hU : IsOpen U)
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ U) {x : N} (hx : x ∈ U) :
    ∃ (f : N → ℝ) (_hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f), f =ᶠ[𝓝 x] ψ := by
  obtain ⟨ρ, -, hρ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.mp (hU.mem_nhds hx)
  refine ⟨fun y => ρ y * ψ y, ?_, ?_⟩
  · refine contMDiff_of_tsupport fun y hy => ?_
    have hyU : y ∈ U := hρ (tsupport_mul_subset_left hy)
    exact ρ.contMDiffAt.mul ((hψ y hyU).contMDiffAt (hU.mem_nhds hyU))
  · filter_upwards [ρ.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_mul]

/-- R2 (a): the Jacobian rule for the logarithmic chart densities. -/
theorem chartLogDensity_sub (x₀ x₁ : N) {x : N} (hx0 : x ∈ (chartAt E x₀).source)
    (hx1 : x ∈ (chartAt E x₁).source) :
    chartLogDensity h h11 hpos x₁ x - chartLogDensity h h11 hpos x₀ x =
      Real.log |(tangentCoordChange 𝓘(ℝ, E) x₁ x₀ x : E →L[ℝ] E).det| ∧
    (tangentCoordChange 𝓘(ℝ, E) x₁ x₀ x : E →L[ℝ] E).det ≠ 0 := by
  have hJ := Integral.Measure.chartDensity_pullback_eq_abs_det_jacobian
    (formMetric h h11 hpos) x₀ x₁ hx0 hx1
  have h0 := chartDensity_formMetric_pos h h11 hpos x₀ hx0
  have h1 := chartDensity_formMetric_pos h h11 hpos x₁ hx1
  have hne : (tangentCoordChange 𝓘(ℝ, E) x₁ x₀ x : E →L[ℝ] E).det ≠ 0 := by
    intro hz
    rw [hz, abs_zero, zero_mul] at hJ
    exact h1.ne' hJ
  refine ⟨?_, hne⟩
  unfold chartLogDensity
  rw [hJ, Real.log_mul (abs_ne_zero.mpr hne) h0.ne']
  ring

/-- R2 (b), in the form used below: at a point of the overlap the two logarithmic chart
densities have the same local `ddᶜ`. Their difference is the logarithm of the absolute real
Jacobian of the holomorphic transition. -/
theorem localDdc_chartLogDensity_eq (x₀ x₁ : N) {x : N} (hx0 : x ∈ (chartAt E x₀).source)
    (hx1 : x ∈ (chartAt E x₁).source) (u w : TangentSpace 𝓘(ℝ, E) x) :
    localDdc (chartLogDensity h h11 hpos x₁) x u w =
      localDdc (chartLogDensity h h11 hpos x₀) x u w := by
  have hU : IsOpen ((chartAt E x₁).source ∩ (chartAt E x₀).source) :=
    (chartAt E x₁).open_source.inter (chartAt E x₀).open_source
  have hne : ∀ y ∈ (chartAt E x₁).source ∩ (chartAt E x₀).source,
      (tangentCoordChange 𝓘(ℝ, E) x₁ x₀ y : E →L[ℝ] E).det ≠ 0 := fun y hy =>
    (chartLogDensity_sub h h11 hpos x₀ x₁ hy.2 hy.1).2
  have hlam := contMDiffOn_log_abs_det_tangentCoordChange x₁ x₀ hne
  have hL0 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (chartLogDensity h h11 hpos x₀)
      ((chartAt E x₁).source ∩ (chartAt E x₀).source) :=
    (chartLogDensity_contMDiffOn h h11 hpos x₀).mono inter_subset_right
  have hev : chartLogDensity h h11 hpos x₁ =ᶠ[𝓝 x] fun y =>
      chartLogDensity h h11 hpos x₀ y +
        Real.log |(tangentCoordChange 𝓘(ℝ, E) x₁ x₀ y : E →L[ℝ] E).det| := by
    filter_upwards [hU.mem_nhds ⟨hx1, hx0⟩] with y hy
    have h1 := (chartLogDensity_sub h h11 hpos x₀ x₁ hy.2 hy.1).1
    linarith
  rw [localDdc_congr hev, localDdc_add hU hL0 hlam ⟨hx1, hx0⟩,
    localDdc_log_abs_det_tangentCoordChange x₁ x₀ hne hx1 hx0, add_zero]

variable {h} {h11} {hpos} in
/-- The defining clause of `IsVolumeRicciForm` in terms of the local `ddᶜ`. -/
theorem isVolumeRicciForm_iff_localDdc {ρ : DifferentialForm 𝓘(ℝ, E) N 2} :
    IsVolumeRicciForm h h11 hpos ρ ↔
      ∀ (x₀ x : N), x ∈ (chartAt E x₀).source → ∀ u w : TangentSpace 𝓘(ℝ, E) x,
        ρ x ![u, w] = -localDdc (chartLogDensity h h11 hpos x₀) x u w := by
  constructor
  · intro H x₀ x hx u w
    rw [H x₀ x hx (linearChart (modelIso E) x)
      (isStandardChartFor_linearChart (modelIso E) x) (mem_linearChart_source _ x) u w,
      ddC_eq_localDdc_of_standardChart (isStandardChartFor_linearChart (modelIso E) x)
        (chartAt E x₀).open_source (chartLogDensity_contMDiffOn h h11 hpos x₀) hx
        (mem_linearChart_source _ x) u w]
  · intro H x₀ x hx e he hxe u w
    rw [H x₀ x hx u w, ddC_eq_localDdc_of_standardChart he (chartAt E x₀).open_source
      (chartLogDensity_contMDiffOn h h11 hpos x₀) hx hxe u w]

variable {h} {h11} {hpos} in
/-- It is enough to test `IsVolumeRicciForm` in the preferred chart at each point. -/
theorem isVolumeRicciForm_iff_centre {ρ : DifferentialForm 𝓘(ℝ, E) N 2} :
    IsVolumeRicciForm h h11 hpos ρ ↔
      ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        ρ x ![u, w] = -localDdc (chartLogDensity h h11 hpos x) x u w := by
  rw [isVolumeRicciForm_iff_localDdc]
  constructor
  · intro H x u w
    exact H x x (mem_chart_source E x) u w
  · intro H x₀ x hx u w
    rw [H x u w, localDdc_chartLogDensity_eq h h11 hpos x x₀ (mem_chart_source E x) hx u w]

/-- The local `ddᶜ` of the logarithmic chart density at the centre of its chart is the flat
expression of the geometric family. -/
theorem localDdc_chartLogDensity_centre (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    localDdc (chartLogDensity h h11 hpos x) x u w =
      modelDdc (E := E) (logDensityE (formMetric h h11 hpos) x) (extChartAt 𝓘(ℝ, E) x x)
        u w := by
  rw [localDdc_eq_modelDdc]
  rfl

variable {h} {h11} {hpos} in
/-- `IsVolumeRicciForm` as one equation at each point, with the flat expression of the
geometric family. -/
theorem isVolumeRicciForm_iff_modelDdc {ρ : DifferentialForm 𝓘(ℝ, E) N 2} :
    IsVolumeRicciForm h h11 hpos ρ ↔
      ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x),
        ρ x ![u, w] = -modelDdc (E := E) (logDensityE (formMetric h h11 hpos) x)
          (extChartAt 𝓘(ℝ, E) x x) u w := by
  rw [isVolumeRicciForm_iff_centre]
  constructor
  · intro H x u w
    rw [H x u w, localDdc_chartLogDensity_centre]
  · intro H x u w
    rw [H x u w, localDdc_chartLogDensity_centre]

end Density

/-- R1. -/
theorem chartLogDensityContract : ChartLogDensityContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro h h11 hpos x₀
  exact ⟨chartLogDensity_contMDiffOn h h11 hpos x₀, fun x hx =>
    exists_global_representative (chartAt E x₀).open_source
      (chartLogDensity_contMDiffOn h h11 hpos x₀) hx⟩

/-- R2. -/
theorem chartLogDensityOverlapContract : ChartLogDensityOverlapContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J h h11 hpos x₀ x₁ x hx0 hx1
  refine ⟨(chartLogDensity_sub h h11 hpos x₀ x₁ hx0 hx1).1, ?_, ?_, ?_⟩
  · intro e he hxe a b
    obtain ⟨u, rfl⟩ := mfderiv_standardChart_surjective he hxe a
    obtain ⟨w, rfl⟩ := mfderiv_standardChart_surjective he hxe b
    rw [ddC_eq_localDdc_of_standardChart he (chartAt E x₀).open_source
        (chartLogDensity_contMDiffOn h h11 hpos x₀) hx0 hxe u w,
      ddC_eq_localDdc_of_standardChart he (chartAt E x₁).open_source
        (chartLogDensity_contMDiffOn h h11 hpos x₁) hx1 hxe u w]
    exact (localDdc_chartLogDensity_eq h h11 hpos x₀ x₁ hx0 hx1 u w).symm
  · intro e e' he he' hxe hxe' u w
    exact ddC_standardChart_eq he he' (chartAt E x₀).open_source
      (chartLogDensity_contMDiffOn h h11 hpos x₀) hx0 hxe hxe' u w
  · intro f₀ f₁ hf₀ hf₁ h0 h1 u w
    rw [manifoldDdc_eq_localDdc f₀ hf₀ x u w, manifoldDdc_eq_localDdc f₁ hf₁ x u w,
      localDdc_congr h0, localDdc_congr h1]
    exact (localDdc_chartLogDensity_eq h h11 hpos x₀ x₁ hx0 hx1 u w).symm

end FCapacityReferenceVolumeRicciProof

end

/-! ## Part 7: Proof of R3: the Ricci form of a volume -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci
open FCapacityReferenceVolumeRicciNative

namespace FCapacityReferenceVolumeRicciProof

universe uE uN

/-- A function on `Fin 2` is the pair of its two values. -/
theorem vecTwo_eta {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] := by
  funext i
  fin_cases i <;> rfl

section Form

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

local notation "Jc" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

/-! ## 1. A local pullback under a linear chart is a smooth section -/

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The derivative of the preferred chart undoes the inverse tangent trivialization. -/
theorem mfderiv_chartAt_symmL (x₀ : N) {y : N} (hy : y ∈ (chartAt E x₀).source) (a : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) y
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y a) = a := by
  have h1 := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt_symmL
    (R := ℝ) (b := y) hy a
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hy] at h1
  exact h1

omit [FiniteDimensional ℂ E] in
/-- The chart representative, at `x₀`, of a family of alternating two-forms that is on the
chart at `x₀` the pullback of a flat form `β` under the linear chart at `x₀`: it is `β`
composed with the fixed linear map `L`. -/
theorem trivialization_linearChart_pullback {k : ℕ} (L : E ≃L[ℂ] Model k) (x₀ : N)
    (ρ : ∀ x : N, Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace 𝓘(ℝ, E)) ℝ
      (Bundle.Trivial N ℝ) x)
    (β : Model k → Model k [⋀^Fin 2]→L[ℝ] ℝ)
    (hρ : ∀ p ∈ (chartAt E x₀).source, ρ p =
      (β (linearChart L x₀ p)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model k) (linearChart L x₀) p))
    {y : N} (hy : y ∈ (chartAt E x₀).source) :
    (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace 𝓘(ℝ, E)) ℝ
        (Bundle.Trivial N ℝ)) x₀ ⟨y, ρ y⟩).2 =
      (β (linearChart L x₀ y)).compContinuousLinearMap
        ((L : E →L[ℂ] Model k).restrictScalars ℝ) := by
  rw [continuousAlternatingMap_trivializationAt_apply, hρ y hy]
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model k) (linearChart L x₀) y
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y (v i))) =
      fun i => L (v i) := by
    funext i
    rw [mfderiv_linearChart L x₀ hy, mfderiv_chartAt_symmL x₀ hy]
  exact congrArg (β (linearChart L x₀ y)) hv

omit [FiniteDimensional ℂ E] in
/-- G1: a family of alternating two-forms that is, on the chart at `x₀`, the pullback under
the linear chart at `x₀` of a flat form smooth on the target of that chart, is a smooth
section at `x₀`. -/
theorem contMDiffAt_section_linearChart_pullback {k : ℕ} (L : E ≃L[ℂ] Model k) (x₀ : N)
    (ρ : ∀ x : N, Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace 𝓘(ℝ, E)) ℝ
      (Bundle.Trivial N ℝ) x)
    (β : Model k → Model k [⋀^Fin 2]→L[ℝ] ℝ)
    (hβ : ContDiffOn ℝ ∞ β (linearChart L x₀).target)
    (hρ : ∀ p ∈ (chartAt E x₀).source, ρ p =
      (β (linearChart L x₀ p)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model k) (linearChart L x₀) p)) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => Bundle.TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) x (ρ x)) x₀ := by
  let Lr : E →L[ℝ] Model k := (L : E →L[ℂ] Model k).restrictScalars ℝ
  rw [Bundle.Trivialization.contMDiffAt_section_iff (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace 𝓘(ℝ, E)) ℝ
      (Bundle.Trivial N ℝ)) x₀) (mem_baseSet_trivializationAt _ _ x₀)]
  have hs : (chartAt E x₀).source ∈ 𝓝 x₀ :=
    (chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)
  have hxs := mem_linearChart_source L x₀
  have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Model k) ∞ (linearChart L x₀) x₀ :=
    (isStandardChartFor_linearChart L x₀).1.contMDiffAt
      ((linearChart L x₀).open_source.mem_nhds hxs)
  have hβat : ContDiffAt ℝ ∞ β (linearChart L x₀ x₀) :=
    hβ.contDiffAt ((linearChart L x₀).open_target.mem_nhds ((linearChart L x₀).map_source hxs))
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Model k [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (fun y => β (linearChart L x₀ y)) x₀ := hβat.contMDiffAt.comp x₀ hchart
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (fun y => (β (linearChart L x₀ y)).compContinuousLinearMap Lr) x₀ :=
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM Lr :
      (Model k [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)).contDiff.contMDiff
        (n := ∞)).contMDiffAt.comp x₀ h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hs] with y hy
  exact trivialization_linearChart_pullback L x₀ ρ β hρ hy

/-! ## 2. The form -/

variable (h : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)

/-- The flat form, in the linear chart at `x₀`, whose pullback is the Ricci form of the volume
`hⁿ` on the chart at `x₀`: `ddC` of minus the logarithmic chart density. -/
def volumeRicciFlat (x₀ : N) :
    Model (Module.finrank ℂ E) → Model (Module.finrank ℂ E) [⋀^Fin 2]→L[ℝ] ℝ :=
  ddC (fun z => -chartLogDensity h h11 hpos x₀ ((linearChart (modelIso E) x₀).symm z))

/-- The value at a point of the Ricci form of the volume `hⁿ`. -/
def volumeRicciAt (x : N) :
    Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace 𝓘(ℝ, E)) ℝ
      (Bundle.Trivial N ℝ) x :=
  (volumeRicciFlat h h11 hpos x (linearChart (modelIso E) x x)).compContinuousLinearMap
    ((modelIso E : E →L[ℂ] Model (Module.finrank ℂ E)).restrictScalars ℝ)

/-- The value of `volumeRicciAt` on a pair of vectors. -/
theorem volumeRicciAt_apply (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    volumeRicciAt h h11 hpos x ![u, w] =
      -localDdc (chartLogDensity h h11 hpos x) x u w := by
  let uE : E := u
  let wE : E := w
  have h1 := congrArg (fun T : RealForm (Module.finrank ℂ E) 2 =>
      T ![modelIso E uE, modelIso E wE])
    (ddC_neg_fun (fun z => chartLogDensity h h11 hpos x ((linearChart (modelIso E) x).symm z))
      (linearChart (modelIso E) x x))
  have h2 : (⇑((modelIso E : E →L[ℂ] Model (Module.finrank ℂ E)).restrictScalars ℝ)) ∘
      (![uE, wE] : Fin 2 → E) = ![modelIso E uE, modelIso E wE] := by
    funext i
    fin_cases i <;> rfl
  have h3 := congrArg (fun m : Fin 2 → Model (Module.finrank ℂ E) =>
    volumeRicciFlat h h11 hpos x (linearChart (modelIso E) x x) m) h2
  exact h3.trans h1

/-- The flat form of the chart at `x₀` is smooth on the target of the linear chart. -/
theorem volumeRicciFlat_contDiffOn (x₀ : N) :
    ContDiffOn ℝ ∞ (volumeRicciFlat h h11 hpos x₀) (linearChart (modelIso E) x₀).target := by
  have he := isStandardChartFor_linearChart (modelIso E) x₀
  have h1 := contDiffOn_comp_symm_of_standardChart he
    (chartLogDensity_contMDiffOn h h11 hpos x₀)
  have h2 : ContDiffOn ℝ ∞
      (fun z => chartLogDensity h h11 hpos x₀ ((linearChart (modelIso E) x₀).symm z))
      (linearChart (modelIso E) x₀).target :=
    h1.mono fun z hz => ⟨hz, by
      rw [mem_preimage, ← linearChart_source (modelIso E) x₀]
      exact (linearChart (modelIso E) x₀).map_target hz⟩
  exact contDiffOn_ddC (linearChart (modelIso E) x₀).open_target h2.neg

/-- On the chart at `x₀` the family `volumeRicciAt` is the pullback of the flat form of that
chart under the linear chart at `x₀`. -/
theorem volumeRicciAt_eq_pullback (x₀ : N) {p : N} (hp : p ∈ (chartAt E x₀).source) :
    volumeRicciAt h h11 hpos p =
      (volumeRicciFlat h h11 hpos x₀ (linearChart (modelIso E) x₀ p)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) (linearChart (modelIso E) x₀) p) := by
  have he := isStandardChartFor_linearChart (modelIso E) x₀
  have hpe : p ∈ (linearChart (modelIso E) x₀).source := by
    rw [linearChart_source]
    exact hp
  apply ContinuousAlternatingMap.ext
  intro v
  rw [vecTwo_eta v]
  have hA := volumeRicciAt_apply h h11 hpos p (v 0) (v 1)
  have hB := localDdc_chartLogDensity_eq h h11 hpos x₀ p hp (mem_chart_source E p) (v 0) (v 1)
  have hC := ddC_eq_localDdc_of_standardChart he (chartAt E x₀).open_source
    (chartLogDensity_contMDiffOn h h11 hpos x₀) hp hpe (v 0) (v 1)
  have hD := congrArg (fun T : RealForm (Module.finrank ℂ E) 2 =>
      T ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) (linearChart (modelIso E) x₀) p (v 0),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) (linearChart (modelIso E) x₀) p (v 1)])
    (ddC_neg_fun (fun z =>
      chartLogDensity h h11 hpos x₀ ((linearChart (modelIso E) x₀).symm z))
      (linearChart (modelIso E) x₀ p))
  have hE : (⇑(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E))
      (linearChart (modelIso E) x₀) p)) ∘ ![v 0, v 1] =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) (linearChart (modelIso E) x₀) p (v 0),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) (linearChart (modelIso E) x₀) p
          (v 1)] := by
    funext i
    fin_cases i <;> rfl
  have hF := congrArg (fun m : Fin 2 → Model (Module.finrank ℂ E) =>
    volumeRicciFlat h h11 hpos x₀ (linearChart (modelIso E) x₀ p) m) hE
  have hG := congrArg (fun t : ℝ => -t) (hB.trans hC.symm)
  exact hA.trans (hG.trans (hD.symm.trans hF.symm))

/-- The Ricci form of the volume `hⁿ`, a smooth two-form on any complex manifold. -/
def volumeRicciForm : DifferentialForm 𝓘(ℝ, E) N 2 :=
  ⟨volumeRicciAt h h11 hpos, fun x₀ =>
    contMDiffAt_section_linearChart_pullback (modelIso E) x₀ (volumeRicciAt h h11 hpos)
      (volumeRicciFlat h h11 hpos x₀) (volumeRicciFlat_contDiffOn h h11 hpos x₀)
      (fun _ hp => volumeRicciAt_eq_pullback h h11 hpos x₀ hp)⟩

/-- The values of the Ricci form of the volume. -/
theorem volumeRicciForm_apply (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    volumeRicciForm h h11 hpos x ![u, w] =
      -localDdc (chartLogDensity h h11 hpos x) x u w :=
  volumeRicciAt_apply h h11 hpos x u w

/-- The constructed form is the Ricci form of the volume. -/
theorem isVolumeRicciForm_volumeRicciForm :
    IsVolumeRicciForm h h11 hpos (volumeRicciForm h h11 hpos) :=
  isVolumeRicciForm_iff_centre.mpr fun x u w =>
    volumeRicciForm_apply h h11 hpos x u w

/-- The Ricci form of a volume is of type `(1,1)`. -/
theorem isReal11_volumeRicciForm : IsReal11 (volumeRicciForm h h11 hpos) := by
  intro x u w
  rw [volumeRicciForm_apply, volumeRicciForm_apply,
    localDdc_canonicalJ (chartAt E x).open_source (chartLogDensity_contMDiffOn h h11 hpos x)
      (mem_chart_source E x) u w]

/-- The Ricci form of a volume is closed: near every point it is the pullback of the flat
`ddC` of a smooth function, whose flat exterior derivative vanishes. -/
theorem exteriorDerivative_volumeRicciForm :
    DifferentialForm.exteriorDerivative (volumeRicciForm h h11 hpos) = 0 := by
  apply ContMDiffSection.ext
  intro x₀
  have he := isStandardChartFor_linearChart (modelIso E) x₀
  have hxs := mem_linearChart_source (modelIso E) x₀
  have hx₀ : x₀ ∈ (chartAt E x₀).source := mem_chart_source E x₀
  have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) ∞
      (linearChart (modelIso E) x₀) (chartAt E x₀).source := by
    rw [← linearChart_source (modelIso E) x₀]
    exact he.1
  have hβ := volumeRicciFlat_contDiffOn h h11 hpos x₀
  have hmem : linearChart (modelIso E) x₀ x₀ ∈ (linearChart (modelIso E) x₀).target :=
    (linearChart (modelIso E) x₀).map_source hxs
  have hβd : DifferentiableAt ℝ (volumeRicciFlat h h11 hpos x₀)
      (linearChart (modelIso E) x₀ x₀) :=
    (hβ.contDiffAt ((linearChart (modelIso E) x₀).open_target.mem_nhds hmem)).differentiableAt
      (by simp)
  have hpull := DifferentialForm.exteriorDerivative_eq_of_eqOn_pullback
    (chartAt E x₀).open_source hsm (volumeRicciForm h h11 hpos)
    (volumeRicciFlat h h11 hpos x₀)
    (fun p hp => volumeRicciAt_eq_pullback h h11 hpos x₀ hp) hx₀ hβd
  have hφ : ContDiffOn ℝ ∞
      (fun z => -chartLogDensity h h11 hpos x₀ ((linearChart (modelIso E) x₀).symm z))
      (linearChart (modelIso E) x₀).target := by
    have h1 := contDiffOn_comp_symm_of_standardChart he
      (chartLogDensity_contMDiffOn h h11 hpos x₀)
    exact (h1.mono fun z hz => ⟨hz, by
      rw [mem_preimage, ← linearChart_source (modelIso E) x₀]
      exact (linearChart (modelIso E) x₀).map_target hz⟩).neg
  have hzero : _root_.extDeriv (volumeRicciFlat h h11 hpos x₀)
      (linearChart (modelIso E) x₀ x₀) = 0 :=
    extDeriv_ddC (linearChart (modelIso E) x₀).open_target hφ hmem
  rw [hpull, hzero]
  rfl

/-- Two Ricci forms of the same volume are equal. -/
theorem isVolumeRicciForm_unique {ρ ρ' : DifferentialForm 𝓘(ℝ, E) N 2}
    (hρ : IsVolumeRicciForm h h11 hpos ρ) (hρ' : IsVolumeRicciForm h h11 hpos ρ') :
    ρ = ρ' := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [vecTwo_eta v, isVolumeRicciForm_iff_centre.mp hρ x (v 0) (v 1),
    isVolumeRicciForm_iff_centre.mp hρ' x (v 0) (v 1)]

/-- A Ricci form of a volume is the constructed one; so it is of type `(1,1)` and closed. -/
theorem isVolumeRicciForm_eq {ρ : DifferentialForm 𝓘(ℝ, E) N 2}
    (hρ : IsVolumeRicciForm h h11 hpos ρ) : ρ = volumeRicciForm h h11 hpos :=
  isVolumeRicciForm_unique h h11 hpos hρ (isVolumeRicciForm_volumeRicciForm h h11 hpos)

/-! ## 3. Homothety -/

/-- The chart density of the metric of `c • h`, `c > 0`, is a positive constant multiple of
that of `h`; so the logarithmic chart densities differ by a constant. -/
theorem chartLogDensity_smul {c : ℝ} (hc : 0 < c) (h11c : IsReal11 (c • h))
    (hposc : ∀ x, PosAt (c • h) x) (x₀ : N) {y : N} (hy : y ∈ (chartAt E x₀).source) :
    chartLogDensity (c • h) h11c hposc x₀ y =
      chartLogDensity h h11 hpos x₀ y +
        Real.log (Real.sqrt (c ^ Fintype.card (Fin (Module.finrank ℝ E)))) := by
  have hG : Tensor.Coordinates.chartGramMatrix (formMetric (c • h) h11c hposc) x₀ y =
      c • Tensor.Coordinates.chartGramMatrix (formMetric h h11 hpos) x₀ y := by
    ext i j
    rw [Matrix.smul_apply, Tensor.Coordinates.chartGramMatrix_apply,
      Tensor.Coordinates.chartGramMatrix_apply, formMetric_inner, formMetric_inner,
      form_smul_apply, smul_eq_mul]
  have hdet := Tensor.Coordinates.chartGramMatrix_det_pos (formMetric h h11 hpos) x₀ hy
  have hcp : 0 < c ^ Fintype.card (Fin (Module.finrank ℝ E)) := pow_pos hc _
  unfold chartLogDensity Integral.Measure.chartDensity
  rw [hG, Matrix.det_smul, Real.sqrt_mul hcp.le,
    Real.log_mul (Real.sqrt_pos.mpr hcp).ne' (Real.sqrt_pos.mpr hdet).ne']
  ring

end Form

/-- R3. -/
theorem volumeRicciFormContract : VolumeRicciFormContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro h h11 hpos
  exact ⟨⟨volumeRicciForm h h11 hpos, isVolumeRicciForm_volumeRicciForm h h11 hpos,
    isReal11_volumeRicciForm h h11 hpos, exteriorDerivative_volumeRicciForm h h11 hpos⟩,
    fun _ _ hρ hρ' => isVolumeRicciForm_unique h h11 hpos hρ hρ'⟩

/-- N3: the Ricci form of a volume does not change under a positive constant multiple of the
form. -/
theorem volumeRicciScalingContract : VolumeRicciScalingContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro h ρ h11 hpos c h11c hposc hc hρ
  rw [isVolumeRicciForm_iff_localDdc] at hρ ⊢
  intro x₀ x hx u w
  have hev : chartLogDensity (c • h) h11c hposc x₀ =ᶠ[𝓝 x] fun y =>
      chartLogDensity h h11 hpos x₀ y +
        Real.log (Real.sqrt (c ^ Fintype.card (Fin (Module.finrank ℝ E)))) := by
    filter_upwards [(chartAt E x₀).open_source.mem_nhds hx] with y hy
    exact chartLogDensity_smul h h11 hpos hc h11c hposc x₀ hy
  rw [localDdc_congr hev, localDdc_add_const]
  exact hρ x₀ x hx u w

/-- N5: the germ form of the local formula. -/
theorem volumeRicciGermContract : VolumeRicciGermContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J h ρ h11 hpos hρ x₀ x hx f hf hfe u w
  rw [isVolumeRicciForm_iff_localDdc.mp hρ x₀ x hx u w,
    manifoldDdc_eq_localDdc f hf x u w, localDdc_congr hfe]

end FCapacityReferenceVolumeRicciProof

end

/-! ## Part 8: Proof of R4, R5, R6 and R10: relative, Kähler and reference Ricci -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci
open FCapacityReferenceVolumeRicciNative

namespace FCapacityReferenceVolumeRicciProof

universe uE uN

section Relative

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

local notation "Jc" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

variable (h h' : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)
  (h11' : IsReal11 h') (hpos' : ∀ x, PosAt h' x)

/-- On a chart the difference of the logarithmic chart densities of two forms is the
logarithm of their volume ratio. -/
theorem chartLogDensity_sub_eq_log_volumeRatio (x₀ : N) {y : N}
    (hy : y ∈ (chartAt E x₀).source) :
    chartLogDensity h' h11' hpos' x₀ y - chartLogDensity h h11 hpos x₀ y =
      Real.log (volumeRatio h' h y) := by
  rw [← metricDensityRatio_eq_volumeRatio (formMetric h' h11' hpos') (formMetric h h11 hpos)
      h' h (metricOfForm_formMetric h' h11' hpos') (metricOfForm_formMetric h h11 hpos) y,
    metricDensityRatio_eq_chart (formMetric h h11 hpos) (formMetric h' h11' hpos') x₀ hy,
    Real.log_div (chartDensity_formMetric_pos h' h11' hpos' x₀ hy).ne'
      (chartDensity_formMetric_pos h h11 hpos x₀ hy).ne']
  rfl

/-- R4 for one pair of forms. -/
theorem volumeRicci_relative {ρ ρ' : DifferentialForm 𝓘(ℝ, E) N 2}
    (hρ : IsVolumeRicciForm h h11 hpos ρ) (hρ' : IsVolumeRicciForm h' h11' hpos' ρ')
    (f : N → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hfeq : ∀ x, f x = Real.log (volumeRatio h' h x)) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    ρ' x ![u, w] = ρ x ![u, w] - manifoldDdc Jc f hf x ![u, w] := by
  have hU := (chartAt E x).open_source
  have hx := mem_chart_source E x
  have hL := chartLogDensity_contMDiffOn h h11 hpos x
  have hL' := chartLogDensity_contMDiffOn h' h11' hpos' x
  have hev : f =ᶠ[𝓝 x] fun y =>
      chartLogDensity h' h11' hpos' x y - chartLogDensity h h11 hpos x y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hfeq y, chartLogDensity_sub_eq_log_volumeRatio h h' h11 hpos h11' hpos' x hy]
  rw [isVolumeRicciForm_iff_centre.mp hρ' x u w,
    isVolumeRicciForm_iff_centre.mp hρ x u w,
    manifoldDdc_eq_localDdc f hf x u w, localDdc_congr hev, localDdc_sub hU hL' hL hx]
  ring

/-- `ddᶜ` of a difference of two global smooth functions, on vectors. -/
theorem manifoldDdc_sub_apply {A B : N → ℝ} (hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ A)
    (hB : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ B)
    (hAB : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => A y - B y)) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    manifoldDdc Jc (fun y => A y - B y) hAB x ![u, w] =
      manifoldDdc Jc A hA x ![u, w] - manifoldDdc Jc B hB x ![u, w] := by
  rw [manifoldDdc_eq_localDdc _ hAB, manifoldDdc_eq_localDdc A hA, manifoldDdc_eq_localDdc B hB,
    localDdc_sub isOpen_univ hA.contMDiffOn hB.contMDiffOn (mem_univ x)]

/-- R10 for one pair of presentations. -/
theorem referenceRicci_representation {ρh ρh' : DifferentialForm 𝓘(ℝ, E) N 2}
    (hρ : IsVolumeRicciForm h h11 hpos ρh) (hρ' : IsVolumeRicciForm h' h11' hpos' ρh')
    (F F' : N → ℝ) (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F x)))
    (hLF' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F' x)))
    (hF' : ∀ x, 0 < F' x) (hFF : ∀ x, F x = F' x * volumeRatio h' h x) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    referenceRicciAt ρh F hLF x u w = referenceRicciAt ρh' F' hLF' x u w := by
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (F y) - Real.log (F' y)) :=
    hLF.sub hLF'
  have hfeq : ∀ y, Real.log (F y) - Real.log (F' y) = Real.log (volumeRatio h' h y) := by
    intro y
    have hr := volumeRatio_pos h11' (hpos' y) h11 (hpos y)
    rw [hFF y, Real.log_mul (hF' y).ne' hr.ne']
    ring
  have h4 := volumeRicci_relative h h' h11 hpos h11' hpos' hρ hρ' _ hf hfeq x u w
  rw [manifoldDdc_sub_apply hLF hLF' hf x u w] at h4
  unfold referenceRicciAt
  linarith

/-- A Ricci form of a volume is of type `(1,1)`. -/
theorem isReal11_of_isVolumeRicciForm {ρ : DifferentialForm 𝓘(ℝ, E) N 2}
    (hρ : IsVolumeRicciForm h h11 hpos ρ) : IsReal11 ρ := by
  rw [isVolumeRicciForm_eq h h11 hpos hρ]
  exact isReal11_volumeRicciForm h h11 hpos

/-- A Ricci form of a volume is closed. -/
theorem exteriorDerivative_of_isVolumeRicciForm {ρ : DifferentialForm 𝓘(ℝ, E) N 2}
    (hρ : IsVolumeRicciForm h h11 hpos ρ) : DifferentialForm.exteriorDerivative ρ = 0 := by
  rw [isVolumeRicciForm_eq h h11 hpos hρ]
  exact exteriorDerivative_volumeRicciForm h h11 hpos

end Relative

section Kahler

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ N]

local notation "Jc" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

omit [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] in
/-- The logarithmic chart density depends on the inner products of the metric only. -/
theorem logDensityE_congr {g g' : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    (hgg : ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x), g.inner x u w = g'.inner x u w)
    (x : N) : logDensityE g x = logDensityE g' x := by
  funext z
  have hG : Tensor.Coordinates.chartGramMatrix g x ((extChartAt 𝓘(ℝ, E) x).symm z) =
      Tensor.Coordinates.chartGramMatrix g' x ((extChartAt 𝓘(ℝ, E) x).symm z) := by
    ext i j
    rw [Tensor.Coordinates.chartGramMatrix_apply, Tensor.Coordinates.chartGramMatrix_apply]
    exact hgg _ _ _
  unfold logDensityE Integral.Measure.chartDensityOnE Integral.Measure.chartDensity
  rw [hG]

/-- R5 for one closed form and one compatible metric. -/
theorem kahlerRicci_eq_volumeRicci (ω₁ : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 ω₁)
    (hpos : ∀ x, PosAt ω₁ x) (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {ρ : DifferentialForm 𝓘(ℝ, E) N 2} (hm : MetricOfForm g ω₁)
    (hc : DifferentialForm.exteriorDerivative ω₁ = 0)
    (hρ : IsVolumeRicciForm ω₁ h11 hpos ρ) (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    ρ x ![u, w] = ricciFormAt g x u w := by
  have hcg : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) =
      0 := by
    rw [metricOfForm_canonicalFundamentalForm hm]
    exact hc
  have hgg : ∀ (y : N) (a b : TangentSpace 𝓘(ℝ, E) y),
      g.inner y a b = (formMetric ω₁ h11 hpos).inner y a b := fun y a b =>
    (hm y a b).trans (formMetric_inner ω₁ h11 hpos y a b).symm
  rw [isVolumeRicciForm_iff_modelDdc.mp hρ x u w,
    ricciFormAt_eq_neg_modelDdc g (metricOfForm_hermitian hm) hcg x u w,
    logDensityE_congr hgg x]

/-- R6 for one closed form with its metric and one reference form. -/
theorem referenceRelativeRicci (ω₁ h ρh : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h)
    (hpos : ∀ x, PosAt h x) (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (f : N → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (hm : MetricOfForm g ω₁)
    (hc : DifferentialForm.exteriorDerivative ω₁ = 0)
    (hρh : IsVolumeRicciForm h h11 hpos ρh)
    (hfeq : ∀ x, f x = Real.log (volumeRatio ω₁ h x)) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    ricciFormAt g x u w - ρh x ![u, w] = -(manifoldDdc Jc f hf x ![u, w]) := by
  have hω11 := metricOfForm_isReal11 hm
  have hωpos := metricOfForm_posAt hm
  have hρω := isVolumeRicciForm_volumeRicciForm ω₁ hω11 hωpos
  have h5 := kahlerRicci_eq_volumeRicci ω₁ hω11 hωpos g hm hc hρω x u w
  have h4 := volumeRicci_relative h ω₁ h11 hpos hω11 hωpos hρh hρω f hf hfeq x u w
  rw [← h5, h4]
  ring

end Kahler

/-- R4. -/
theorem volumeRicciRelativeContract : VolumeRicciRelativeContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J h h' h11 hpos h11' hpos' ρ ρ' f hf hρ hρ' hfeq x u w
  exact volumeRicci_relative h h' h11 hpos h11' hpos' hρ hρ' f hf hfeq x u w

/-- R5. -/
theorem kahlerRicciIsVolumeRicciContract : KahlerRicciIsVolumeRicciContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro ω₁ h11 hpos g ρ hm hc hρ x u w
  exact kahlerRicci_eq_volumeRicci ω₁ h11 hpos g hm hc hρ x u w

/-- R6. -/
theorem referenceRelativeRicciContract : ReferenceRelativeRicciContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J ω₁ h ρh h11 hpos g f hf hm hc hρh hfeq x u w
  exact referenceRelativeRicci ω₁ h ρh h11 hpos g f hf hm hc hρh hfeq x u w

/-- R10. -/
theorem referenceVolumeRepresentationContract :
    ReferenceVolumeRepresentationContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro h h' ρh ρh' h11 hpos h11' hpos' F F' hLF hLF' hρ hρ' _ hF' hFF x u w
  exact referenceRicci_representation h h' h11 hpos h11' hpos' hρ hρ' F F' hLF hLF' hF' hFF
    x u w

/-- N4: the Ricci form of `Ω = F hⁿ` as a two-form. -/
theorem referenceRicciFormContract : ReferenceRicciFormContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J h ρh h11 hpos F hLF hρ
  have hρ11 := isReal11_of_isVolumeRicciForm h h11 hpos hρ
  have hρc := exteriorDerivative_of_isVolumeRicciForm h h11 hpos hρ
  have hD11 := isReal11_manifoldDdc hLF
  have hsub : ρh - manifoldDdc J (fun y : N => Real.log (F y)) hLF =
      ρh + (-1 : ℝ) • manifoldDdc J (fun y : N => Real.log (F y)) hLF := by
    rw [neg_one_smul, sub_eq_add_neg]
  refine ⟨?_, ?_, fun x u w => ?_⟩
  · intro x u w
    rw [form_sub_apply, form_sub_apply, hρ11 x u w, hD11 x u w]
  · rw [hsub, DifferentialForm.exteriorDerivative_add, DifferentialForm.exteriorDerivative_smul,
      hρc, exteriorDerivative_manifoldDdc, smul_zero, add_zero]
  · rw [form_sub_apply]
    rfl

end FCapacityReferenceVolumeRicciProof

end

/-! ## Part 9: Proof of R7, R8 and R9: the flow with a reference volume -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowNative
open FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci
open FCapacityReferenceVolumeRicciNative

namespace FCapacityReferenceVolumeRicciProof

universe uE uN

section Gauge

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ N]

local notation "Jc" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

/-- The identity behind R7–R9 at one time: for a closed form `ω` with metric `g`, an arbitrary
reference form `h` with volume Ricci form `ρh`, a positive density `F` and
`v = 2 log (ωⁿ / (F hⁿ))`, `ddᶜ v = −2ρ(g) + 2 (ρh − ddᶜ log F)` on every pair of vectors. -/
theorem reference_gauge_form_eq (h ρh ω₁ : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h)
    (hpos : ∀ x, PosAt h x) (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (F : N → ℝ)
    (hLF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (F x)))
    (v : N → ℝ) (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v)
    (hρh : IsVolumeRicciForm h h11 hpos ρh) (hF : ∀ x, 0 < F x)
    (hcω : DifferentialForm.exteriorDerivative ω₁ = 0)
    (hveq : ∀ x, v x = 2 * Real.log (volumeRatio ω₁ h x / F x)) (hm : MetricOfForm g ω₁)
    (x : N) (a b : TangentSpace 𝓘(ℝ, E) x) :
    manifoldDdc Jc v hv x ![a, b] =
      -2 * ricciFormAt g x a b + 2 * referenceRicciAt ρh F hLF x a b := by
  have hω11 := metricOfForm_isReal11 hm
  have hωpos := metricOfForm_posAt hm
  have hhalf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => (1 / 2 : ℝ) * v y) :=
    contMDiff_const.mul hv
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y => (1 / 2 : ℝ) * v y + Real.log (F y)) := hhalf.add hLF
  have hfeq : ∀ y, (1 / 2 : ℝ) * v y + Real.log (F y) = Real.log (volumeRatio ω₁ h y) := by
    intro y
    have hr := volumeRatio_pos hω11 (hωpos y) h11 (hpos y)
    rw [hveq y, Real.log_div hr.ne' (hF y).ne']
    ring
  have h6 := referenceRelativeRicci ω₁ h ρh h11 hpos g _ hf hm hcω hρh hfeq x a b
  have hsplit : manifoldDdc Jc (fun y => (1 / 2 : ℝ) * v y + Real.log (F y)) hf x ![a, b] =
      (1 / 2 : ℝ) * manifoldDdc Jc v hv x ![a, b] +
        manifoldDdc Jc (fun y : N => Real.log (F y)) hLF x ![a, b] := by
    rw [manifoldDdc_eq_localDdc _ hf, manifoldDdc_eq_localDdc v hv,
      manifoldDdc_eq_localDdc _ hLF,
      localDdc_add isOpen_univ hhalf.contMDiffOn hLF.contMDiffOn (mem_univ x),
      localDdc_const_mul]
  rw [hsplit] at h6
  unfold referenceRicciAt
  linarith

end Gauge

/-- R7. -/
theorem referenceVolumeEvolutionContract : ReferenceVolumeEvolutionContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J h χ ρh h11 hpos α F hLF φ hφ v hv g T hT hρh hF hα hcα hjoint hder hveq hm τ hτ x u w
  have hτI : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2⟩
  have hcω : DifferentialForm.exteriorDerivative (α τ + manifoldDdc J (φ τ) (hφ τ)) = 0 := by
    rw [DifferentialForm.exteriorDerivative_add, hcα τ hτI, exteriorDerivative_manifoldDdc,
      add_zero]
  have h6 := metricTimeDerivativeContract E N χ α φ hφ v hv g T hT hα hjoint hder hm τ hτ x u w
  have hgauge := reference_gauge_form_eq h ρh (α τ + manifoldDdc J (φ τ) (hφ τ)) h11 hpos
    (g τ) F hLF (v τ) (hv τ) hρh hF hcω (hveq τ hτ) (hm τ hτI) x u (J x w)
  have hcg : DifferentialForm.exteriorDerivative
      (ComplexManifold.canonicalFundamentalForm (g τ)) = 0 := by
    rw [metricOfForm_canonicalFundamentalForm (hm τ hτI)]
    exact hcω
  have hric : ricciFormAt (g τ) x u (J x w) = ricciTensor (g τ) x u w :=
    CanonicalKahlerRicciCompatibility.ricciTensor_canonicalJ (g τ)
      (metricOfForm_hermitian (hm τ hτI)) hcg x u w
  refine h6.congr_deriv ?_
  rw [form_add_apply, hgauge, hric]
  ring

/-- R8. -/
theorem referenceVolumeRicciFlowContract : ReferenceVolumeRicciFlowContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J h χ ρh h11 hpos α F hLF φ hφ v hv g T hT hρh hF hχ hα hcα hjoint hder hveq hm τ hτ x
    u w
  have h7 := referenceVolumeEvolutionContract E N h χ ρh h11 hpos α F hLF φ hφ v hv g T hT hρh
    hF hα hcα hjoint hder hveq hm τ hτ x u w
  refine h7.congr_deriv ?_
  rw [hχ x u (J x w)]
  ring

/-- R9. -/
theorem referenceVolumeScalarEvolutionContract :
    ReferenceVolumeScalarEvolutionContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J h χ ρh h11 hpos α F hLF φ hφ v hv g T hT hρh hF hα hcα hjoint hder hveq hm τ hτ x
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
    (h := h) (χ := χ) (α := α) hφ (hv τ) hT hτI (hF x) h11 (hpos x) hα11 (hα τ hτ x) hjoint
    (metricOfForm_posAt (hm τ hτI) x) (hder τ hτ)
  -- the two parts of `χ + ddᶜ v`
  obtain ⟨P, hPdef⟩ : ∃ P : DifferentialForm 𝓘(ℝ, E) N 2,
      P = ρh - manifoldDdc J (fun y : N => Real.log (F y)) hLF := ⟨_, rfl⟩
  have hsum : χ + manifoldDdc J (v τ) (hv τ) =
      (χ + (2 : ℝ) • P) + (manifoldDdc J (v τ) (hv τ) - (2 : ℝ) • P) :=
    (add_add_sub_cancel χ (manifoldDdc J (v τ) (hv τ)) ((2 : ℝ) • P)).symm
  have hsecond : ∀ a b : TangentSpace 𝓘(ℝ, E) x,
      (manifoldDdc J (v τ) (hv τ) - (2 : ℝ) • P) x ![a, b] =
        -2 * ricciFormAt (g τ) x a b := by
    intro a b
    have hg := reference_gauge_form_eq h ρh (α τ + manifoldDdc J (φ τ) (hφ τ)) h11 hpos
      (g τ) F hLF (v τ) (hv τ) hρh hF hcω (hveq τ hτ) (hm τ hτI) x a b
    have hP : P x ![a, b] = referenceRicciAt ρh F hLF x a b := by
      rw [hPdef, form_sub_apply]
      rfl
    rw [form_sub_apply, form_smul_apply, hP, hg]
    ring
  have hrel := relTrace_eq_scalar (g τ) (α τ + manifoldDdc J (φ τ) (hφ τ))
    (manifoldDdc J (v τ) (hv τ) - (2 : ℝ) • P) (hm τ hτI) hcg x (-2) hsecond
  rw [hsum, relTrace_add, hrel] at hlem
  have hev : (fun s : ℝ => v s x) =ᶠ[𝓝[Icc (0 : ℝ) T] τ]
      (fun s : ℝ => 2 * Real.log (volumeRatio (α s + manifoldDdc J (φ s) (hφ s)) h x / F x)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hτ.1)]
      with s hs1 hs2
    exact hveq s ⟨hs2, hs1.2⟩ x
  have hfinal := hlem.congr_of_eventuallyEq hev (hveq τ hτ x)
  subst hPdef
  refine hfinal.congr_deriv ?_
  ring

/-- N1: for a closed reference form, R8 with R3 and R5 is G7 of the geometric family. -/
theorem referenceReducesToKahlerContract : ReferenceReducesToKahlerContract.{uE, uN} := by
  intro h8 h3 h5 hmf E _ _ _ N _ _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J h χ gh α F hLF φ hφ v hv g T hT hmh hch hF hχ hα hcα hjoint hder hveq hm τ hτ x u w
  obtain ⟨⟨h11, hpos, -, -⟩, -⟩ := hmf E N gh gh h hmh
  obtain ⟨⟨ρh, hρh, -, -⟩, -⟩ := h3 E N h h11 hpos
  have hgauge : ∀ (y : N) (a b : TangentSpace 𝓘(ℝ, E) y),
      χ y ![a, b] = -2 * referenceRicciAt ρh F hLF y a b := by
    intro y a b
    rw [hχ y a b]
    unfold referenceRicciAt
    rw [h5 E N h h11 hpos gh ρh hmh hch hρh y a b]
  exact h8 E N h χ ρh h11 hpos α F hLF φ hφ v hv g T hT hρh hF hgauge hα hcα hjoint hder hveq
    hm τ hτ x u w

/-- N2: the correction term of R7 vanishes on all vectors exactly when `χ = −2ρ(Ω)`. -/
theorem correctionVanishesIffGaugeContract : CorrectionVanishesIffGaugeContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro J χ ρh F hLF
  constructor
  · intro H x u w
    have h1 := H x u (J x (J x (J x w)))
    rw [canonicalJ_four x w] at h1
    linarith
  · intro H x u w
    have h1 := H x u (J x w)
    linarith

end FCapacityReferenceVolumeRicciProof

end

/-! ## Part 10: Proof of R11: a volume form and its density -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci
open FCapacityReferenceVolumeRicciNative

namespace FCapacityReferenceVolumeRicciProof

universe uE uN

/-- A top-degree alternating form on the images of a basis under an endomorphism: the
determinant times its value on the basis. -/
theorem topForm_comp_basis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Λ : V [⋀^Fin (Module.finrank ℝ V)]→L[ℝ] ℝ) (A : V →L[ℝ] V) :
    Λ (fun i => A (Module.finBasis ℝ V i)) =
      A.det * Λ (fun i => Module.finBasis ℝ V i) := by
  have h := AlternatingMap.eq_smul_basis_det (Module.finBasis ℝ V) Λ.toAlternatingMap
  have h1 := congrArg
    (fun T : V [⋀^Fin (Module.finrank ℝ V)]→ₗ[ℝ] ℝ => T fun i => A (Module.finBasis ℝ V i)) h
  have h2 : (Module.finBasis ℝ V).det (fun i => A (Module.finBasis ℝ V i)) = A.det := by
    have h3 := (Module.finBasis ℝ V).det_comp (A : V →ₗ[ℝ] V) (Module.finBasis ℝ V)
    rw [(Module.finBasis ℝ V).det_self, mul_one] at h3
    exact h3
  change Λ (fun i => A (Module.finBasis ℝ V i)) =
    (Λ.toAlternatingMap (Module.finBasis ℝ V) • (Module.finBasis ℝ V).det)
      (fun i => A (Module.finBasis ℝ V i)) at h1
  rw [h1, AlternatingMap.smul_apply, h2, smul_eq_mul, mul_comm]
  rfl

section TopForm

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

/-- The tangent trivialization at `x₀`, at the point `y`, as an endomorphism of the model. -/
def frameMap (x₀ y : N) : E →L[ℝ] E :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ y

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- A vector of the tangent space at `y` is the inverse trivialization of its image. -/
theorem symmL_frameMap (x₀ : N) {y : N} (hy : y ∈ (chartAt E x₀).source) (a : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y (frameMap (E := E) x₀ y a) = a :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL_continuousLinearMapAt (R := ℝ) hy a

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- T-a: the value of a top-degree form on the fixed basis, through its chart coefficient. -/
theorem topForm_frame (Ω : DifferentialForm 𝓘(ℝ, E) N (Module.finrank ℝ E)) (x₀ : N) {y : N}
    (hy : y ∈ (chartAt E x₀).source) :
    Ω y (fun i => (Module.finBasis ℝ E i : TangentSpace 𝓘(ℝ, E) y)) =
      (frameMap (E := E) x₀ y).det *
        (trivializationAt (E [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin (Module.finrank ℝ E)) E
            (TangentSpace 𝓘(ℝ, E)) ℝ (Bundle.Trivial N ℝ)) x₀ ⟨y, Ω y⟩).2
          (fun i => Module.finBasis ℝ E i) := by
  rw [← topForm_comp_basis, continuousAlternatingMap_trivializationAt_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg (Ω y) ?_
  funext i
  exact (symmL_frameMap x₀ hy (Module.finBasis ℝ E i)).symm

/-- T-b: the determinant of the twisted Gram matrix of a positive form at `y`, through the
chart Gram matrix of its metric in the chart at `x₀`. -/
theorem twistedGram_det_frame (h : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h)
    (hpos : ∀ x, PosAt h x) (x₀ : N) {y : N} (hy : y ∈ (chartAt E x₀).source) :
    (twistedGram h y).det =
      ((frameMap (E := E) x₀ y).det * (Tensor.Coordinates.chartModelBasis E).det
        (fun i => (Module.finBasis ℝ E i : E))) ^ 2 *
        (Tensor.Coordinates.chartGramMatrix (formMetric h h11 hpos) x₀ y).det := by
  classical
  let g := formMetric h h11 hpos
  let S := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => g.inner y (S a) (S b)) (fun a a' b => by simp)
      (fun c a b => by simp) (fun a b b' => by simp) (fun c a b => by simp)
  let fam : Fin (Module.finrank ℝ E) → E := fun i => frameMap (E := E) x₀ y (Module.finBasis ℝ E i)
  have hG : twistedGram h y = Matrix.of fun i j => B (fam i) (fam j) := by
    ext i j
    change h y ![(Module.finBasis ℝ E i : TangentSpace 𝓘(ℝ, E) y),
      ComplexManifold.canonicalRealTangentJ (E := E) (M := N) y
        (Module.finBasis ℝ E j : TangentSpace 𝓘(ℝ, E) y)] =
      g.inner y (S (fam i)) (S (fam j))
    rw [symmL_frameMap x₀ hy, symmL_frameMap x₀ hy]
    exact (formMetric_inner h h11 hpos y _ _).symm
  have hC : (Matrix.of fun i j => B (Tensor.Coordinates.chartModelBasis E i)
      (Tensor.Coordinates.chartModelBasis E j)) =
      Tensor.Coordinates.chartGramMatrix g x₀ y := by
    ext i j
    rw [Tensor.Coordinates.chartGramMatrix_apply]
    rfl
  have hdet : (Tensor.Coordinates.chartModelBasis E).det fam =
      (frameMap (E := E) x₀ y).det * (Tensor.Coordinates.chartModelBasis E).det
        (fun i => (Module.finBasis ℝ E i : E)) :=
    (Tensor.Coordinates.chartModelBasis E).det_comp (frameMap (E := E) x₀ y : E →ₗ[ℝ] E)
      (fun i => (Module.finBasis ℝ E i : E))
  rw [hG, det_gram_change (Tensor.Coordinates.chartModelBasis E) B fam, hC, hdet]

/-- The density of a nowhere zero top-degree form on the chart at `x₀`: the absolute value
of its chart coefficient on the basis, divided by a positive constant times the chart
density of the metric of `h`. -/
theorem volumeFormDensity_eq_chart (Ω : DifferentialForm 𝓘(ℝ, E) N (Module.finrank ℝ E))
    (h : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)
    (hΩ : ∀ x : N, Ω x (fun i => (Module.finBasis ℝ E i : TangentSpace 𝓘(ℝ, E) x)) ≠ 0)
    (x₀ : N) {y : N} (hy : y ∈ (chartAt E x₀).source) :
    volumeFormDensity Ω h y =
      |(trivializationAt (E [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin (Module.finrank ℝ E)) E
            (TangentSpace 𝓘(ℝ, E)) ℝ (Bundle.Trivial N ℝ)) x₀ ⟨y, Ω y⟩).2
          (fun i => Module.finBasis ℝ E i)| /
        (|(Tensor.Coordinates.chartModelBasis E).det (fun i => (Module.finBasis ℝ E i : E))| *
          Integral.Measure.chartDensity (formMetric h h11 hpos) x₀ y) := by
  have hT := topForm_frame Ω x₀ hy
  have hA : (frameMap (E := E) x₀ y).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hT
    exact hΩ y hT
  have hκ : (Tensor.Coordinates.chartModelBasis E).det
      (fun i => (Module.finBasis ℝ E i : E)) ≠ 0 :=
    ((Tensor.Coordinates.chartModelBasis E).isUnit_det (Module.finBasis ℝ E)).ne_zero
  have hdens := chartDensity_formMetric_pos h h11 hpos x₀ hy
  unfold volumeFormDensity
  rw [hT, twistedGram_det_frame h h11 hpos x₀ hy, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_mul, abs_mul]
  change _ = _ / (_ * Real.sqrt _)
  have h1 : |(frameMap (E := E) x₀ y).det| ≠ 0 := abs_ne_zero.mpr hA
  have h2 : |(Tensor.Coordinates.chartModelBasis E).det
      (fun i => (Module.finBasis ℝ E i : E))| ≠ 0 := abs_ne_zero.mpr hκ
  have h3 : Real.sqrt (Tensor.Coordinates.chartGramMatrix (formMetric h h11 hpos) x₀ y).det ≠
      0 := hdens.ne'
  field_simp

/-- R11, smoothness: the logarithm of the density of a nowhere zero top-degree form is
smooth. -/
theorem contMDiff_log_volumeFormDensity
    (Ω : DifferentialForm 𝓘(ℝ, E) N (Module.finrank ℝ E))
    (h : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h) (hpos : ∀ x, PosAt h x)
    (hΩ : ∀ x : N, Ω x (fun i => (Module.finBasis ℝ E i : TangentSpace 𝓘(ℝ, E) x)) ≠ 0) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : N => Real.log (volumeFormDensity Ω h x)) := by
  intro x₀
  have hs : (chartAt E x₀).source ∈ 𝓝 x₀ :=
    (chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)
  have hx₀ : x₀ ∈ (chartAt E x₀).source := mem_chart_source E x₀
  let κ : ℝ := |(Tensor.Coordinates.chartModelBasis E).det
    (fun i => (Module.finBasis ℝ E i : E))|
  have hκ : κ ≠ 0 := abs_ne_zero.mpr
    ((Tensor.Coordinates.chartModelBasis E).isUnit_det (Module.finBasis ℝ E)).ne_zero
  -- the chart coefficient of `Ω` on the basis
  let c : N → ℝ := fun y =>
    (trivializationAt (E [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin (Module.finrank ℝ E)) E
        (TangentSpace 𝓘(ℝ, E)) ℝ (Bundle.Trivial N ℝ)) x₀ ⟨y, Ω y⟩).2
      (fun i => Module.finBasis ℝ E i)
  have hsec : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ) ∞
      (fun y => (trivializationAt (E [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin (Module.finrank ℝ E)) E
          (TangentSpace 𝓘(ℝ, E)) ℝ (Bundle.Trivial N ℝ)) x₀ ⟨y, Ω y⟩).2) x₀ :=
    (Bundle.Trivialization.contMDiffAt_section_iff
      (trivializationAt (E [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin (Module.finrank ℝ E)) E
        (TangentSpace 𝓘(ℝ, E)) ℝ (Bundle.Trivial N ℝ)) x₀)
      (mem_baseSet_trivializationAt _ _ x₀)).mp (Ω.contMDiff x₀)
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c x₀ :=
    ((ContinuousAlternatingMap.apply ℝ E ℝ
      (fun i => (Module.finBasis ℝ E i : E))).contDiff.contMDiff (n := ∞)).contMDiffAt.comp
      x₀ hsec
  have hcne : c x₀ ≠ 0 := by
    intro h0
    have hT := topForm_frame Ω x₀ hx₀
    change _ = (frameMap x₀ x₀).det * c x₀ at hT
    rw [h0, mul_zero] at hT
    exact hΩ x₀ hT
  have hlogc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (c y)) x₀ :=
    (Real.contDiffAt_log.mpr hcne).contMDiffAt.comp x₀ hc
  have hL : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (chartLogDensity h h11 hpos x₀) x₀ :=
    (chartLogDensity_contMDiffOn h h11 hpos x₀).contMDiffAt hs
  have hmain : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y => Real.log (c y) - Real.log κ - chartLogDensity h h11 hpos x₀ y) x₀ :=
    (hlogc.sub contMDiffAt_const).sub hL
  refine hmain.congr_of_eventuallyEq ?_
  have hcev : ∀ᶠ y in 𝓝 x₀, c y ≠ 0 := hc.continuousAt.eventually_ne hcne
  filter_upwards [hs, hcev] with y hy hcy
  have hdens := chartDensity_formMetric_pos h h11 hpos x₀ hy
  change Real.log (volumeFormDensity Ω h y) =
    Real.log (c y) - Real.log κ -
      Real.log (Integral.Measure.chartDensity (formMetric h h11 hpos) x₀ y)
  rw [volumeFormDensity_eq_chart Ω h h11 hpos hΩ x₀ hy,
    Real.log_div (abs_ne_zero.mpr hcy) (mul_ne_zero hκ hdens.ne'),
    Real.log_mul hκ hdens.ne', Real.log_abs]
  ring

end TopForm

/-- R11. -/
theorem volumeFormRepresentationContract : VolumeFormRepresentationContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro Ω h h' h11 hpos h11' hpos' hΩ
  have hd : ∀ x, 0 < (twistedGram h x).det := fun x =>
    (twistedGram_posDef h11 (hpos x)).det_pos
  have hd' : ∀ x, 0 < (twistedGram h' x).det := fun x =>
    (twistedGram_posDef h11' (hpos' x)).det_pos
  refine ⟨fun x => ?_, contMDiff_log_volumeFormDensity Ω h h11 hpos hΩ, fun x => ?_,
    fun x => ?_⟩
  · exact div_pos (abs_pos.mpr (hΩ x)) (Real.sqrt_pos.mpr (hd x))
  · unfold volumeFormDensity
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hd x)).ne']
  · unfold volumeFormDensity volumeRatio
    rw [Real.sqrt_div (hd' x).le]
    have h1 := (Real.sqrt_pos.mpr (hd x)).ne'
    have h2 := (Real.sqrt_pos.mpr (hd' x)).ne'
    field_simp

/-- N6: the Ricci form of a nowhere zero top-degree form does not depend on the reference
form used to present it. -/
theorem volumeFormRicciWellDefinedContract :
    VolumeFormRicciWellDefinedContract.{uE, uN} := by
  intro h10 h11c E _ _ _ N _ _ _
  have _ : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  intro Ω h h' ρh ρh' h11 hpos h11' hpos' hLF hLF' hΩ hρ hρ' x u w
  obtain ⟨hF, -, -, hFF⟩ := h11c E N Ω h h' h11 hpos h11' hpos' hΩ
  obtain ⟨hF', -, -, -⟩ := h11c E N Ω h' h h11' hpos' h11 hpos hΩ
  exact h10 E N h h' ρh ρh' h11 hpos h11' hpos' (volumeFormDensity Ω h)
    (volumeFormDensity Ω h') hLF hLF' hρ hρ' hF hF' hFF x u w

end FCapacityReferenceVolumeRicciProof

end

/-! ## Part 11: The flat, stationary, quartic and round models; the boundaries -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityNineConsumers
open FCapacityPotentialTimeEvolution
open FCapacityPotentialTimeEvolutionConsumers
open FCapacityPotentialTimeEvolutionSupplement
open FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowConsumers
open FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci
open FCapacityReferenceVolumeRicciNative
open FCapacityReferenceVolumeRicciConsumers

namespace FCapacityReferenceVolumeRicciProof

universe uE uN

/-! ## 1. General: a form with the values of a Ricci form of a volume is one -/

section General

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

/-- A form with the same values on pairs of vectors as a Ricci form of the volume `hⁿ` is a
Ricci form of that volume. -/
theorem isVolumeRicciForm_of_apply (h : DifferentialForm 𝓘(ℝ, E) N 2) (h11 : IsReal11 h)
    (hpos : ∀ x, PosAt h x) {ρ ρ' : DifferentialForm 𝓘(ℝ, E) N 2}
    (hρ' : IsVolumeRicciForm h h11 hpos ρ')
    (heq : ∀ (x : N) (u w : TangentSpace 𝓘(ℝ, E) x), ρ x ![u, w] = ρ' x ![u, w]) :
    IsVolumeRicciForm h h11 hpos ρ :=
  isVolumeRicciForm_iff_centre.mpr fun x u w =>
    (heq x u w).trans (isVolumeRicciForm_iff_centre.mp hρ' x u w)

end General

/-! ## 2. The flat model -/

section FlatRef

variable (n : ℕ)

local notation "Jn" => ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)

variable (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))
  (h11 : IsReal11 (manifoldDdc
    (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
    (fun z : Model n => ‖z‖ ^ 2) hsq))
  (hpos : ∀ z, PosAt (manifoldDdc
    (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
    (fun z : Model n => ‖z‖ ^ 2) hsq) z)

/-- The Ricci form of the volume of the standard form of `Model n` is the zero form. -/
theorem isVolumeRicciForm_normSq_zero :
    IsVolumeRicciForm (manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq) h11 hpos
      (0 : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2) := by
  rw [isVolumeRicciForm_iff_modelDdc]
  intro x u w
  have hm := metricOfForm_formMetric (manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq) h11 hpos
  have hconst : logDensityE
      (formMetric (manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq) h11 hpos) x =
      fun _ => logDensityE
        (formMetric (manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq) h11 hpos) x x := by
    funext y
    unfold logDensityE
    rw [chartDensityOnE_eq_of_inner_const n _ (fun u w => 2 * inner ℝ u w)
      (fun z u w => inner_eq_of_metricOfForm_normSq n hsq hm z u w) x y x]
  rw [hconst]
  exact (neg_eq_zero.mpr (modelDdc_const _ _ _ _)).symm

/-- The standard form on `(u, Jw)` is twice the real inner product. -/
theorem normSqForm_apply_J (z u w : Model n) :
    manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq z ![u, Jn z w] = 2 * inner ℝ u w :=
  ((metricOfForm_formMetric _ (isReal11_manifoldDdc hsq)
    (posAt_normSqForm n hsq)) z u w).symm.trans
    (inner_eq_of_metricOfForm_normSq n hsq
      (metricOfForm_formMetric _ (isReal11_manifoldDdc hsq) (posAt_normSqForm n hsq)) z u w)

/-- The reference Ricci form of `exp (−b‖z‖²/2) h₀ⁿ` is `(b/2) h₀`. -/
theorem referenceRicciAt_flat_multiplier (b : ℝ)
    (hLF : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞
      (fun z : Model n => Real.log (Real.exp (-(b * ‖z‖ ^ 2) / 2))))
    (z : Model n) (u w : TangentSpace 𝓘(ℝ, Model n) z) :
    referenceRicciAt (0 : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2)
        (fun y : Model n => Real.exp (-(b * ‖y‖ ^ 2) / 2)) hLF z u w =
      b / 2 * manifoldDdc Jn (fun y : Model n => ‖y‖ ^ 2) hsq z ![u, w] := by
  have hL := flat_ddc_mul n hsq (-b / 2) hLF (fun z => by rw [Real.log_exp]; ring)
  unfold referenceRicciAt
  rw [hL, form_smul_apply]
  change (0 : ℝ) - _ = _
  ring

end FlatRef

/-- The flat volume, produced. -/
theorem flatVolumeRicciProducer : FlatVolumeRicciProducer := by
  intro n
  dsimp only
  exact ⟨normSqSmooth n, isReal11_manifoldDdc (normSqSmooth n),
    posAt_normSqForm n (normSqSmooth n),
    isVolumeRicciForm_normSq_zero n (normSqSmooth n) _ _⟩

/-- The flat multiplier: the reference Ricci form `(b/2) h₀`, and the value `b`. -/
theorem flatMultiplierEvaluation : FlatMultiplierEvaluation := by
  unfold FlatMultiplierEvaluation
  dsimp only
  refine ⟨fun n b hsq hLF z u w => referenceRicciAt_flat_multiplier n hsq b hLF z u w,
    fun b hLF => ⟨single_one_ne_zero, ?_, ?_, ?_⟩⟩
  · rw [norm_single_one]
    congr 1
    ring
  · rw [norm_zero]
    simp
  · have h2 := normSqForm_apply_J 1 (normSqSmooth 1) (0 : Model 1)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))
    rw [real_inner_self_eq_norm_sq, norm_single_one] at h2
    exact ((referenceRicciAt_flat_multiplier 1 (normSqSmooth 1) b hLF _ _ _).trans
      (congrArg (fun t : ℝ => b / 2 * t) h2)).trans (by ring)

/-! ## 3. The stationary background -/

/-- The scale of the stationary-background metrics is positive for `b > 0`. -/
theorem stationaryFactor_pos {b : ℝ} (hb : 0 < b) (s : ℝ) : 0 < stationaryFactor b s := by
  unfold stationaryFactor
  have h1 : 0 ≤ b * max 0 s := mul_nonneg hb.le (le_max_left 0 s)
  linarith

/-- On nonnegative times the scale is `1 + b s`. -/
theorem stationaryFactor_of_nonneg (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    stationaryFactor b s = 1 + b * s := by
  unfold stationaryFactor
  rw [max_eq_right hs]

section Stationary

variable (n : ℕ)

local notation "Jn" => ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)

variable (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))

/-- Over the constant background `h₀`, the form of the quadratic solution with `k = b` is
`(1 + bτ) h₀`. -/
theorem stationary_omega (b τ : ℝ)
    (hφ : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadPotential n b b τ)) :
    manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq + manifoldDdc Jn (quadPotential n b b τ) hφ =
      (1 + b * τ) • manifoldDdc Jn (fun z : Model n => ‖z‖ ^ 2) hsq := by
  have h := quad_omega n hsq b b τ hφ
  rw [sub_self, zero_mul, add_zero, one_smul] at h
  exact h

end Stationary

/-- Producer: every hypothesis of R7 at the stationary background. -/
theorem stationaryBackgroundHypotheses : StationaryBackgroundHypotheses := by
  intro n
  dsimp only
  intro b T hb hT
  have hsq := normSqSmooth n
  have h11 := isReal11_manifoldDdc hsq
  have hpos := posAt_normSqForm n hsq
  have hc : ∀ s : ℝ, 0 < stationaryFactor b s := stationaryFactor_pos hb
  have hm0 := metricOfForm_formMetric _ h11 hpos
  have hLF : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞
      (fun z : Model n => Real.log (Real.exp (-(b * ‖z‖ ^ 2) / 2))) := by
    have e : (fun z : Model n => Real.log (Real.exp (-(b * ‖z‖ ^ 2) / 2))) =
        fun z : Model n => -b / 2 * ‖z‖ ^ 2 := by
      funext z
      rw [Real.log_exp]
      ring
    rw [e]
    exact (contDiff_const.mul (contDiff_norm_sq ℂ)).contMDiff
  have hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadPotential n b b τ) :=
    fun τ => (quadraticDataSmooth n b b τ).1
  have hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadSpeed n b b τ) :=
    fun τ => (quadraticDataSmooth n b b τ).2
  have hbτ : ∀ τ : ℝ, 0 ≤ τ → 0 < 1 + b * τ := fun τ hτ =>
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hb.le hτ)
  have hinner : ∀ s ∈ Icc (0 : ℝ) T, ∀ (z : Model n) (u w : TangentSpace 𝓘(ℝ, Model n) z),
      (scaleMetric (stationaryFactor b s) (hc s) (formMetric _ h11 hpos)).inner z u w =
        (1 + b * s) * (formMetric _ h11 hpos).inner z u w := by
    intro s hs z u w
    change stationaryFactor b s * _ = _
    rw [stationaryFactor_of_nonneg b hs.1]
    rfl
  refine ⟨hsq, h11, hpos, hc, hLF, hφ, hv, isVolumeRicciForm_normSq_zero n hsq h11 hpos,
    fun _ => Real.exp_pos _, ?_, fun _ _ => exteriorDerivative_manifoldDdc _ hsq,
    contMDiffOn_quadPotential n hb b T, ?_, ?_, ?_, ?_⟩
  · intro τ _ z u u'
    exact (hasDerivWithinAt_const τ (Icc (0 : ℝ) T) _).congr_deriv rfl
  · intro τ hτ z
    exact (hasDerivAt_quadPotential n b hb.ne' (hbτ τ hτ.1.le) z).hasDerivWithinAt
  · intro τ hτ z
    have h1 := hbτ τ hτ.1.le
    have hs := pointwise_scaling.{0, 0} (Model n) (Model n)
      (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
        (fun z : Model n => ‖z‖ ^ 2) hsq)
      (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
        (fun z : Model n => ‖z‖ ^ 2) hsq)
      (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
        (fun z : Model n => ‖z‖ ^ 2) hsq) z (1 + b * τ) h1
    rw [stationary_omega n hsq b τ (hφ τ), hs.1, (hs.2.2 h11 (hpos z)).1,
      finrank_euclideanSpace_fin, mul_one,
      Real.log_div (pow_ne_zero _ h1.ne') (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    unfold quadSpeed
    ring
  · intro s hs z u w
    rw [stationary_omega n hsq b s (hφ s), form_smul_apply, hinner s hs z u w, hm0 z u w]
  · intro s hs z u w
    rw [hinner s hs z u w, inner_eq_of_metricOfForm_normSq n hsq hm0 z u w]

/-- The value of the correction term on the unit vector. -/
theorem stationaryBackgroundEvaluation : StationaryBackgroundEvaluation := by
  unfold StationaryBackgroundEvaluation
  dsimp only
  refine ⟨single_one_ne_zero, fun b => ?_⟩
  rw [real_inner_self_eq_norm_sq, norm_single_one]
  ring

/-- Consumer of R7 at the stationary background: the literal conclusion, the value of the
correction term, the derivative of the metric, and `Ric = 0`. -/
theorem stationaryBackgroundConsumer : StationaryBackgroundConsumer := by
  intro h7 hyp n
  dsimp only
  intro b T hb hT hsq h11 hpos hc hLF τ hτ z u w
  have hτI : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2⟩
  obtain ⟨_, _, _, _, _, hφ, hv, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hyp n b T hb hT
  have hm0 := metricOfForm_formMetric _ h11 hpos
  have hA := h7 (Model n) (Model n) _ 0 0 h11 hpos (fun _ => _) _ hLF _ hφ _ hv
    (fun s => scaleMetric (stationaryFactor b s) (hc s) (formMetric _ h11 hpos)) T hT a1 a2 a3
    a4 a5 a6 a7 a8 τ hτ z u w
  have hB : 2 * referenceRicciAt (0 : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2)
      (fun y : Model n => Real.exp (-(b * ‖y‖ ^ 2) / 2)) hLF z u
        (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n) z w) =
      b * (2 * inner ℝ u w) := by
    have h2 := normSqForm_apply_J n hsq z u w
    have h3 := (referenceRicciAt_flat_multiplier n hsq b hLF z u _).trans
      (congrArg (fun t : ℝ => b / 2 * t) h2)
    have h4 : ∀ t : ℝ, 2 * (b / 2 * (2 * t)) = b * (2 * t) := fun t => by ring
    exact (congrArg (fun t : ℝ => 2 * t) h3).trans (h4 _)
  have h0 : HasDerivWithinAt (fun s : ℝ => (1 + b * s) * (2 * inner ℝ u w))
      (b * (2 * inner ℝ u w)) (Icc (0 : ℝ) T) τ :=
    ((((hasDerivWithinAt_id τ (Icc (0 : ℝ) T)).const_mul b).const_add 1).mul_const
      _).congr_deriv (by rw [mul_one])
  have hC : HasDerivWithinAt
      (fun s : ℝ => (scaleMetric (stationaryFactor b s) (hc s)
        (formMetric _ h11 hpos)).inner z u w)
      (b * (2 * inner ℝ u w)) (Icc (0 : ℝ) T) τ :=
    h0.congr (fun s hs => a9 s hs z u w) (a9 τ hτI z u w)
  have he := (uniqueDiffOn_Icc hT τ hτI).eq_deriv _ hA hC
  have hzero : (0 : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2) z
      ![u, ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n) z w] = 0 := rfl
  refine ⟨hA, hB, hC, ?_⟩
  rw [hzero, hB] at he
  linarith

/-! ## 4. Quartic and round -/

/-- The quartic volume, produced. -/
theorem quarticVolumeRicciProducer : QuarticVolumeRicciProducer := by
  unfold QuarticVolumeRicciProducer
  dsimp only
  have hsq := normSqSmooth 1
  have hρ := quarticSmooth 1
  have hl := logQuarticSmooth 1
  have h011 := isReal11_manifoldDdc hsq
  have h0pos := posAt_normSqForm 1 hsq
  obtain ⟨h111, h1pos⟩ := curvedReferenceForm 1 hρ
  have hm0 := metricOfForm_formMetric _ h011 h0pos
  have hm1 := metricOfForm_formMetric _ h111 h1pos
  obtain ⟨hkey, hdd, -, -⟩ := quarticPlaneRicciEvaluation hsq hρ hl _ _ hm0 hm1
  have hρ' := isVolumeRicciForm_volumeRicciForm _ h111 h1pos
  have h4 := volumeRicci_relative _ _ h011 h0pos h111 h1pos
    (isVolumeRicciForm_normSq_zero 1 hsq h011 h0pos) hρ'
    (fun y : Model 1 => Real.log (1 + 4 * ‖y‖ ^ 2)) hl (fun x => by rw [hkey x])
  refine ⟨hρ, hl, h111, h1pos, ?_, single_one_ne_zero, ?_⟩
  · refine isVolumeRicciForm_of_apply _ h111 h1pos hρ' fun x u w => ?_
    rw [h4 x u w, form_smul_apply]
    change _ = (0 : ℝ) - _
    ring
  · have h2 := normSqForm_apply_J 1 hsq (0 : Model 1)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))
    rw [real_inner_self_eq_norm_sq, norm_single_one] at h2
    have h5 := (hdd (0 : Model 1) _ _).trans
      (congrArg (fun t : ℝ => 4 / (1 + 4 * ‖(0 : Model 1)‖ ^ 2) ^ 2 * t) h2)
    rw [norm_zero] at h5
    refine (form_smul_apply _ _ _ _ _).trans ((congrArg (fun t : ℝ => -1 * t) h5).trans ?_)
    norm_num

/-- The round volume, produced. -/
theorem roundVolumeRicciProducer : RoundVolumeRicciProducer := by
  unfold RoundVolumeRicciProducer
  dsimp only
  obtain ⟨hgr, hcl, -⟩ := CanonicalKahler.round_consumer
  have hm := metricOfForm_of_hermitian hgr
  have h11 := metricOfForm_isReal11 hm
  have hpos := metricOfForm_posAt hm
  have hρ' := isVolumeRicciForm_volumeRicciForm _ h11 hpos
  refine ⟨h11, hpos, ?_, one_ne_zero, ?_⟩
  · refine isVolumeRicciForm_of_apply _ h11 hpos hρ' fun x u w => ?_
    rw [kahlerRicci_eq_volumeRicci _ h11 hpos CurvedMapEnergy.roundMetric hm hcl hρ' x u w,
      metricOfForm_form_eq hm x u w]
    exact (round_ricciTensor x _ w).symm
  · rw [← hm (0 : ℂ) (1 : ℂ) (1 : ℂ)]
    exact round_inner_zero_one

/-! ## 5. Boundaries -/

/-- Every vector of `Model 0` is zero. -/
theorem model_zero_eq_zero (u : Model 0) : u = 0 := by
  ext i
  exact Fin.elim0 i

/-- Complex dimension zero: every two-form vanishes on vectors, and the zero form is the
Ricci form of every volume. -/
theorem referenceVolumeDimensionZeroBoundary : ReferenceVolumeDimensionZeroBoundary := by
  intro h ρ h11 hpos
  refine ⟨fun z u w => ?_, ?_⟩
  · exact (ρ z).map_coord_zero (0 : Fin 2) (model_zero_eq_zero u)
  · rw [isVolumeRicciForm_iff_centre]
    intro x u w
    have h0 : localDdc (chartLogDensity h h11 hpos x) x u w = 0 := by
      unfold localDdc
      refine ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) ?_
      change modelIso (Model 0) (u : Model 0) = 0
      rw [model_zero_eq_zero u, map_zero]
    rw [h0, neg_zero]
    rfl

/-- The empty carrier. -/
theorem referenceVolumeEmptyCarrierBoundary : ReferenceVolumeEmptyCarrierBoundary := by
  intro E _ _ _ N _ _ _ _ h ρ h11 hpos x₀
  exact isEmptyElim x₀

/-- The density of a top-degree form in complex dimension zero is its absolute value. -/
theorem volumeFormDimensionZeroBoundary : VolumeFormDimensionZeroBoundary := by
  intro Ω h z
  have hsub : Subsingleton (Model 0) := ⟨fun a b =>
    (model_zero_eq_zero a).trans (model_zero_eq_zero b).symm⟩
  have hfin : Module.finrank ℝ (Model 0) = 0 := Module.finrank_zero_of_subsingleton
  have hemp : IsEmpty (Fin (Module.finrank ℝ (Model 0))) := by
    rw [hfin]
    infer_instance
  unfold volumeFormDensity
  rw [Matrix.det_isEmpty, Real.sqrt_one, div_one]

end FCapacityReferenceVolumeRicciProof

end

/-! ## Part 12: A reference form that is not closed -/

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
open FCapacityPotentialRicciFlowConsumers
open FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci
open FCapacityReferenceVolumeRicciNative
open FCapacityReferenceVolumeRicciConsumers

namespace FCapacityReferenceVolumeRicciProof

/-! ## 1. Calculus and the coordinate vectors of `Model 2` -/

/-- The derivative of `y ↦ exp ‖y‖² · K`. -/
theorem fderiv_exp_normSq_mul (n : ℕ) (K : ℝ) (x v : Model n) :
    fderiv ℝ (fun y : Model n => Real.exp (‖y‖ ^ 2) * K) x v =
      Real.exp (‖x‖ ^ 2) * (2 * inner ℝ x v) * K := by
  have h1 : HasFDerivAt (fun y : Model n => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Model n => Real.exp (‖y‖ ^ 2) * K)
      (K • (Real.exp (‖x‖ ^ 2) • (2 • innerSL ℝ x))) x := h1.exp.mul_const K
  have h3 : fderiv ℝ (fun y : Model n => Real.exp (‖y‖ ^ 2) * K) x v =
      Real.exp (‖x‖ ^ 2) * (2 * innerSL ℝ x v) * K := by
    rw [h2.fderiv]
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring
  exact h3

/-- `y ↦ exp ‖y‖²` is differentiable. -/
theorem differentiableAt_exp_normSq (n : ℕ) (x : Model n) :
    DifferentiableAt ℝ (fun y : Model n => Real.exp (‖y‖ ^ 2)) x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.exp).differentiableAt

/-- The coordinate vectors of `Model 2` have norm one. -/
theorem norm_single_two (i : Fin 2) :
    ‖(EuclideanSpace.single i (1 : ℂ) : Model 2)‖ = 1 := by
  simp

/-- The first coordinate vector of `Model 2` is not zero. -/
theorem single_two_ne_zero : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : Model 2) ≠ 0 :=
  fun h0 => zero_ne_one ((norm_zero (E := Model 2)).symm.trans
    ((congrArg norm h0).symm.trans (norm_single_two 0)))

/-- The two coordinate vectors of `Model 2` are orthogonal for the real inner product. -/
theorem inner_single_two :
    inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : Model 2)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- The first coordinate vector is orthogonal to `i` times the second. -/
theorem inner_single_two_I :
    inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : Model 2)
      (Complex.I • (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2)) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- The smoothness of the conformal weight. -/
theorem conformalWeight_smooth : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞ conformalWeight := by
  have e : conformalWeight = fun z : Model 2 => ‖z‖ ^ 2 / 2 := rfl
  rw [e]
  exact ((contDiff_norm_sq ℂ).div_const 2).contMDiff

/-! ## 2. The conformal form -/

section Conformal

local notation "J2" => ComplexManifold.canonicalRealTangentJ (E := Model 2) (M := Model 2)

variable (hsq : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞ (fun z : Model 2 => ‖z‖ ^ 2))
  (hu : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞ conformalWeight)
  (h11 : IsReal11 (manifoldDdc
    (ComplexManifold.canonicalRealTangentJ (E := Model 2) (M := Model 2))
    (fun z : Model 2 => ‖z‖ ^ 2) hsq))
  (hpos : ∀ z, PosAt (manifoldDdc
    (ComplexManifold.canonicalRealTangentJ (E := Model 2) (M := Model 2))
    (fun z : Model 2 => ‖z‖ ^ 2) hsq) z)

/-- The conformal metric `exp ‖z‖² · g₀`. -/
def conformalMetricTwo : SmoothRiemannianMetric 𝓘(ℝ, Model 2) (Model 2) :=
  DifferentialGeometry.Geometry.conformalMetric
    (formMetric (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq) h11 hpos) conformalWeight hu

/-- Its fundamental form. -/
def conformalFormTwo : DifferentialForm 𝓘(ℝ, Model 2) (Model 2) 2 :=
  ComplexManifold.canonicalFundamentalForm (conformalMetricTwo hsq hu h11 hpos)

/-- The inner product of the conformal metric. -/
theorem conformalMetricTwo_inner (z : Model 2) (u w : TangentSpace 𝓘(ℝ, Model 2) z) :
    (conformalMetricTwo hsq hu h11 hpos).inner z u w =
      Real.exp (‖z‖ ^ 2) *
        (formMetric (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq) h11 hpos).inner z u w := by
  have he : Real.exp (2 * conformalWeight z) = Real.exp (‖z‖ ^ 2) := by
    unfold conformalWeight
    congr 1
    ring
  have h0 : (conformalMetricTwo hsq hu h11 hpos).inner z u w =
      Real.exp (2 * conformalWeight z) *
        (formMetric (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq) h11 hpos).inner z u w :=
    DifferentialGeometry.Geometry.conformalMetric_inner _ conformalWeight hu z u w
  rw [h0, he]

/-- The conformal metric is Hermitian. -/
theorem conformalMetricTwo_hermitian :
    CanonicalKahler.Hermitian (conformalMetricTwo hsq hu h11 hpos) := by
  intro z v w
  have h0 := metricOfForm_hermitian
    (metricOfForm_formMetric (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq) h11 hpos) z v w
  exact (conformalMetricTwo_inner hsq hu h11 hpos z _ _).trans
    ((congrArg (fun t : ℝ => Real.exp (‖z‖ ^ 2) * t) h0).trans
      (conformalMetricTwo_inner hsq hu h11 hpos z v w).symm)

/-- The conformal metric and its fundamental form are compatible. -/
theorem conformal_metricOfForm :
    MetricOfForm (conformalMetricTwo hsq hu h11 hpos) (conformalFormTwo hsq hu h11 hpos) :=
  metricOfForm_of_hermitian (conformalMetricTwo_hermitian hsq hu h11 hpos)

/-- On vectors the conformal form is `exp ‖z‖²` times the standard form. -/
theorem conformalFormTwo_apply (z : Model 2) (u w : TangentSpace 𝓘(ℝ, Model 2) z) :
    conformalFormTwo hsq hu h11 hpos z ![u, w] =
      Real.exp (‖z‖ ^ 2) * manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq z ![u, w] :=
  (metricOfForm_form_eq (conformal_metricOfForm hsq hu h11 hpos) z u w).trans
    ((conformalMetricTwo_inner hsq hu h11 hpos z (J2 z u) w).trans
      (congrArg (fun t : ℝ => Real.exp (‖z‖ ^ 2) * t)
        (metricOfForm_form_eq
          (metricOfForm_formMetric (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq) h11 hpos)
          z u w).symm))

/-- The standard form of `Model 2` has constant coefficients. -/
theorem normSqForm_translation (z a b : Model 2) :
    manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq z ![a, b] =
      manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq 0 ![a, b] :=
  (manifoldDdc_model_apply 2 hsq z a b).trans
    ((ddC_norm_sq_translation z 0 a b).trans (manifoldDdc_model_apply 2 hsq 0 a b).symm)

/-- The values of the conformal form as a function of the point. -/
theorem conformalFormTwo_fun (a b : Model 2) :
    (fun y : Model 2 => conformalFormTwo hsq hu h11 hpos y ![a, b]) =
      fun y : Model 2 => Real.exp (‖y‖ ^ 2) *
        manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq 0 ![a, b] := by
  funext y
  exact (conformalFormTwo_apply hsq hu h11 hpos y a b).trans
    (congrArg (fun t : ℝ => Real.exp (‖y‖ ^ 2) * t) (normSqForm_translation hsq y a b))

/-- The coefficient function of the conformal form, with values in the alternating maps of
the model. -/
def conformalCoefficient : Model 2 → Model 2 [⋀^Fin 2]→L[ℝ] ℝ :=
  fun y => conformalFormTwo hsq hu h11 hpos y

/-- The coefficient function of the conformal form is `exp ‖y‖²` times a constant. -/
theorem conformalFormTwo_coefficient :
    conformalCoefficient hsq hu h11 hpos =
      fun y : Model 2 => Real.exp (‖y‖ ^ 2) •
        (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq 0 : Model 2 [⋀^Fin 2]→L[ℝ] ℝ) := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rw [vecTwo_eta v]
  exact (conformalFormTwo_apply hsq hu h11 hpos y (v 0) (v 1)).trans
    (congrArg (fun t : ℝ => Real.exp (‖y‖ ^ 2) * t) (normSqForm_translation hsq y (v 0) (v 1)))

/-- The exterior derivative of the conformal form on a triple of vectors. -/
theorem conformalFormTwo_exteriorDerivative (x a b c : Model 2) :
    DifferentialForm.exteriorDerivative (conformalFormTwo hsq hu h11 hpos) x ![a, b, c] =
      Real.exp (‖x‖ ^ 2) * (2 * inner ℝ x a) *
          manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq 0 ![b, c] -
        Real.exp (‖x‖ ^ 2) * (2 * inner ℝ x b) *
          manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq 0 ![a, c] +
        Real.exp (‖x‖ ^ 2) * (2 * inner ℝ x c) *
          manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq 0 ![a, b] := by
  have hsm : DifferentiableAt ℝ (fun y : Model 2 => Real.exp (‖y‖ ^ 2) •
      (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq 0 : Model 2 [⋀^Fin 2]→L[ℝ] ℝ)) x :=
    (differentiableAt_exp_normSq 2 x).smul_const _
  have hdiff : DifferentiableAt ℝ (conformalCoefficient hsq hu h11 hpos) x := by
    rw [conformalFormTwo_coefficient hsq hu h11 hpos]
    exact hsm
  have h1 := congrArg (fun T : Model 2 [⋀^Fin 3]→L[ℝ] ℝ => T ![a, b, c])
    (DifferentialForm.exteriorDerivative_modelSpace (conformalFormTwo hsq hu h11 hpos) x)
  have h2 := CanonicalKahler.extDeriv_two (conformalCoefficient hsq hu h11 hpos) x hdiff a b c
  have h3 : fderiv ℝ (fun y : Model 2 => conformalFormTwo hsq hu h11 hpos y ![b, c]) x a -
        fderiv ℝ (fun y : Model 2 => conformalFormTwo hsq hu h11 hpos y ![a, c]) x b +
        fderiv ℝ (fun y : Model 2 => conformalFormTwo hsq hu h11 hpos y ![a, b]) x c =
      Real.exp (‖x‖ ^ 2) * (2 * inner ℝ x a) *
          manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq 0 ![b, c] -
        Real.exp (‖x‖ ^ 2) * (2 * inner ℝ x b) *
          manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq 0 ![a, c] +
        Real.exp (‖x‖ ^ 2) * (2 * inner ℝ x c) *
          manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq 0 ![a, b] := by
    rw [conformalFormTwo_fun hsq hu h11 hpos b c, conformalFormTwo_fun hsq hu h11 hpos a c,
      conformalFormTwo_fun hsq hu h11 hpos a b, fderiv_exp_normSq_mul, fderiv_exp_normSq_mul,
      fderiv_exp_normSq_mul]
  exact (h1.trans h2).trans h3

/-- The value `4e` of the exterior derivative of the conformal form. -/
theorem conformalFormTwo_exteriorDerivative_value :
    DifferentialForm.exteriorDerivative (conformalFormTwo hsq hu h11 hpos)
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : Model 2)
        ![(EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : Model 2),
          (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2),
          J2 (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : Model 2)
            (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2)] =
      4 * Real.exp 1 := by
  have hJ : ∀ p v : Model 2, (J2 p v : Model 2) = Complex.I • v :=
    fun p v => canonicalRealTangentJ_eq_smul p v
  have hval : manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq 0
      ![(EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2),
        Complex.I • (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2)] = 2 := by
    have h2 := normSqForm_apply_J 2 hsq (0 : Model 2)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2)
    rw [real_inner_self_eq_norm_sq, norm_single_two 1] at h2
    have h3 : (2 : ℝ) * 1 ^ 2 = 2 := by norm_num
    rw [h3] at h2
    refine Eq.trans ?_ h2
    exact congrArg (fun q : Model 2 =>
      manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq 0
        ![(EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2), q])
      (hJ 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2)).symm
  have key := conformalFormTwo_exteriorDerivative hsq hu h11 hpos
    (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : Model 2)
    (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : Model 2)
    (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2)
    (Complex.I • (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2))
  rw [real_inner_self_eq_norm_sq, norm_single_two 0, inner_single_two, inner_single_two_I,
    hval] at key
  refine (congrArg (fun q : Model 2 =>
    DifferentialForm.exteriorDerivative (conformalFormTwo hsq hu h11 hpos)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : Model 2)
      ![(EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : Model 2),
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2), q])
    (hJ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : Model 2)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : Model 2))).trans (key.trans ?_)
  simp only [one_pow, mul_one, mul_zero, zero_mul, sub_zero, add_zero]
  ring

/-- The conformal form is not closed. -/
theorem conformalFormTwo_exteriorDerivative_ne_zero :
    DifferentialForm.exteriorDerivative (conformalFormTwo hsq hu h11 hpos) ≠ 0 := by
  intro h0
  have hval := conformalFormTwo_exteriorDerivative_value hsq hu h11 hpos
  rw [h0] at hval
  have hz : (0 : ℝ) = 4 * Real.exp 1 := hval
  have hp : (0 : ℝ) < 4 * Real.exp 1 := by positivity
  exact hp.ne hz

/-- The volume of the conformal form is `exp (2‖z‖²)` times that of the standard form. -/
theorem conformalFormTwo_volumeRatio (z : Model 2) :
    volumeRatio (conformalFormTwo hsq hu h11 hpos)
      (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq) z = Real.exp (2 * ‖z‖ ^ 2) := by
  have hc : 0 < Real.exp (‖z‖ ^ 2) := Real.exp_pos _
  have hG : twistedGram (conformalFormTwo hsq hu h11 hpos) z =
      twistedGram (Real.exp (‖z‖ ^ 2) • manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq) z := by
    ext i j
    exact conformalFormTwo_apply hsq hu h11 hpos z
      (Module.finBasis ℝ (Model 2) i : TangentSpace 𝓘(ℝ, Model 2) z)
      (J2 z (Module.finBasis ℝ (Model 2) j : TangentSpace 𝓘(ℝ, Model 2) z))
  have h1 : volumeRatio (conformalFormTwo hsq hu h11 hpos)
      (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq) z =
      volumeRatio (Real.exp (‖z‖ ^ 2) • manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq)
        (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq) z := by
    unfold volumeRatio
    rw [hG]
  have hs := pointwise_scaling.{0, 0} (Model 2) (Model 2)
    (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq)
    (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq)
    (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq) z (Real.exp (‖z‖ ^ 2)) hc
  rw [h1, hs.1, (hs.2.2 h11 (hpos z)).1, finrank_euclideanSpace_fin, mul_one, pow_two,
    ← Real.exp_add]
  congr 1
  ring

/-- The Ricci form of the volume of the conformal form is `−2 h₀`. -/
theorem conformalFormTwo_isVolumeRicciForm (h11c : IsReal11 (conformalFormTwo hsq hu h11 hpos))
    (hposc : ∀ z, PosAt (conformalFormTwo hsq hu h11 hpos) z) :
    IsVolumeRicciForm (conformalFormTwo hsq hu h11 hpos) h11c hposc
      ((-2 : ℝ) • manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq) := by
  have hf2 : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞ (fun y : Model 2 => 2 * ‖y‖ ^ 2) :=
    (contDiff_const.mul (contDiff_norm_sq ℂ)).contMDiff
  have hρ' := isVolumeRicciForm_volumeRicciForm (conformalFormTwo hsq hu h11 hpos) h11c hposc
  have h4 := volumeRicci_relative (manifoldDdc J2 (fun z : Model 2 => ‖z‖ ^ 2) hsq)
    (conformalFormTwo hsq hu h11 hpos) h11 hpos h11c hposc
    (isVolumeRicciForm_normSq_zero 2 hsq h11 hpos) hρ' (fun y : Model 2 => 2 * ‖y‖ ^ 2) hf2
    (fun x => by rw [conformalFormTwo_volumeRatio hsq hu h11 hpos x, Real.log_exp])
  have hd := flat_ddc_mul 2 hsq 2 hf2 (fun _ => rfl)
  refine isVolumeRicciForm_of_apply _ h11c hposc hρ' fun x u w => ?_
  rw [h4 x u w, hd, form_smul_apply, form_smul_apply]
  change _ = (0 : ℝ) - _
  ring

end Conformal

/-- The non-closed reference form, produced. -/
theorem conformalReferenceProducer : ConformalReferenceProducer := by
  unfold ConformalReferenceProducer
  dsimp only
  have hsq := normSqSmooth 2
  have hu := conformalWeight_smooth
  have h11 := isReal11_manifoldDdc hsq
  have hpos := posAt_normSqForm 2 hsq
  have hmc := conformal_metricOfForm hsq hu h11 hpos
  refine ⟨hsq, hu, h11, hpos, metricOfForm_isReal11 hmc, metricOfForm_posAt hmc, hmc,
    conformalFormTwo_apply hsq hu h11 hpos,
    conformalFormTwo_exteriorDerivative_value hsq hu h11 hpos,
    conformalFormTwo_exteriorDerivative_ne_zero hsq hu h11 hpos,
    conformalFormTwo_volumeRatio hsq hu h11 hpos,
    conformalFormTwo_isVolumeRicciForm hsq hu h11 hpos _ _, single_two_ne_zero, ?_⟩
  have h2 := normSqForm_apply_J 2 hsq (0 : Model 2)
    (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  rw [real_inner_self_eq_norm_sq, norm_single_two 0] at h2
  refine (form_smul_apply _ _ _ _ _).trans ((congrArg (fun t : ℝ => -2 * t) h2).trans ?_)
  norm_num

/-- Consumer of R10 at the non-closed model. -/
theorem conformalRepresentationConsumer : ConformalRepresentationConsumer := by
  intro h10 hprod
  dsimp only
  intro hsq hLF hL1 z u w
  obtain ⟨hsq', hu, h11, hpos, h11c, hposc, -, -, -, -, hvr, hρc, -, -⟩ := hprod
  exact h10 (Model 2) (Model 2) _ _ 0 _ h11 hpos h11c hposc
    (fun y : Model 2 => Real.exp (2 * ‖y‖ ^ 2)) (fun _ : Model 2 => (1 : ℝ)) hLF hL1
    (isVolumeRicciForm_normSq_zero 2 hsq' h11 hpos) hρc (fun _ => Real.exp_pos _)
    (fun _ => one_pos) (fun x => ((one_mul _).trans (hvr x)).symm) z u w

end FCapacityReferenceVolumeRicciProof

end

/-! ## Part 13: The gate -/

noncomputable section

open FCapacityReferenceVolumeRicci
open FCapacityReferenceVolumeRicciNative
open FCapacityReferenceVolumeRicciConsumers

namespace FCapacityReferenceVolumeRicciProof

universe uE uN

/-- The eleven contracts R1–R11. -/
theorem referenceVolumeContracts : ReferenceVolumeContracts.{uE, uN} :=
  ⟨chartLogDensityContract, chartLogDensityOverlapContract, volumeRicciFormContract,
    volumeRicciRelativeContract, kahlerRicciIsVolumeRicciContract,
    referenceRelativeRicciContract, referenceVolumeEvolutionContract,
    referenceVolumeRicciFlowContract, referenceVolumeScalarEvolutionContract,
    referenceVolumeRepresentationContract, volumeFormRepresentationContract⟩

/-- The six correspondences N1–N6. -/
theorem referenceVolumeCorrespondences : ReferenceVolumeCorrespondences.{uE, uN} :=
  ⟨referenceReducesToKahlerContract, correctionVanishesIffGaugeContract,
    volumeRicciScalingContract, referenceRicciFormContract, volumeRicciGermContract,
    volumeFormRicciWellDefinedContract⟩

/-- The seven model producers. -/
theorem referenceVolumeModelProducers : ReferenceVolumeModelProducers :=
  ⟨flatVolumeRicciProducer, flatMultiplierEvaluation, stationaryBackgroundHypotheses,
    stationaryBackgroundEvaluation, quarticVolumeRicciProducer, roundVolumeRicciProducer,
    conformalReferenceProducer⟩

/-- The five consumer and boundary clauses. -/
theorem allReferenceVolumeConsumers : AllReferenceVolumeConsumers :=
  ⟨stationaryBackgroundConsumer, referenceVolumeDimensionZeroBoundary,
    referenceVolumeEmptyCarrierBoundary, conformalRepresentationConsumer,
    volumeFormDimensionZeroBoundary⟩

/-- The gate of the reference-volume Ricci family. -/
theorem referenceVolumeGate : ReferenceVolumeGate.{uE, uN} :=
  ⟨referenceVolumeContracts, referenceVolumeCorrespondences, referenceVolumeModelProducers,
    allReferenceVolumeConsumers⟩

end FCapacityReferenceVolumeRicciProof

end
