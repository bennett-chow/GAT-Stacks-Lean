/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.LocalExtrema
import DifferentialGeometry.Tensor.Exterior.Descent
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Order.Compact
import RicciFlow.Analysis.Complex.CanonicalRealTangentJ
import RicciFlow.Analysis.Complex.ManifoldDcChart

/-!
# Potential estimates of the canonical approximation of F-capacity

The nine contracts of the canonical approximation family (C1 of F-CAPACITY, the related development), the
four function correspondences, the square torus witness and every consumer, with proofs.

## Main definitions

* `FCapacityCanonicalApproximation.IsReal11`, `SemiposAt`, `PosAt`, `twistedGram`,
  `volumeRatio`, `relTrace`: real `(1,1)`-forms on a complex manifold with arbitrary complex
  model `E`, and their pointwise determinant ratio and trace.
* `FCapacityNineConsumers.SquareTorus`: the square complex torus, with the charts pushed
  forward along its covering projection.

## Main results

* `FCapacityCanonicalApproximation.flat_ddC_nonpos_of_isLocalMax` (contract 1),
  `hermitian_trace_det` (2), `contact_exponential` (3), `jensen_log_volume` (4),
  `initial_trace_squeeze` (5), `manifoldDdc_nonpos_of_isLocalMax` (6),
  `complex_first_contact` (7), `potential_bound` (8), `integrable_lower_bound` (9).
* `FCapacityCanonicalApproximation.function_correspondences`: basis independence of the volume
  ratio, the relative trace as a trace, scaling, and the trace and volume inequalities.
* `FCapacityNineConsumers.square_torus_topology`, `square_torus_proj`,
  `square_torus_manifold`, `square_torus_form`, `torus_witness_hypotheses`: the witness.
* `FCapacityNineConsumers.complete_gate`: the whole family.

## Scope

Contract 9 keeps its evolution hypothesis as an explicit hypothesis. The statements are the
definitions in parts 1 to 4 below; the universes of the model and of the manifold are
independent.

## Implementation notes

The file has eleven parts, each in its own anonymous section. Parts 1 to 4 are the
statements, parts 5 to 11 the proofs.

## Attribution

* Part 7: the reduction of the second derivative test to one variable is adapted from the
  private lemma `sndFDeriv_apply_self_nonpos_of_isLocalMax` of
  `DifferentialGeometry/Analysis/Heat/MaximumPrinciple.lean` (Apache 2.0, pinned
  `10ddf1ae…`); the one-variable step is `IsLocalMax.deriv_deriv_nonpos` of
  `DifferentialGeometry.Analysis.Calculus.LocalExtrema`.
* Part 11, section 1: five statements on charts pushed forward along a local homeomorphism
  with smooth deck transformations, with their proofs, are adapted from
  `TauCeti/Geometry/Manifold/Instances/Quotient.lean` of the Tau Ceti project (Copyright (c)
  2026 The Tau Ceti contributors, Apache 2.0, commit `0216864b…`), where they are stated in
  the namespace `IsLocalHomeomorph`. Changes: the namespace, the imports and the visibility.
-/

/-! ## Part 1: The nine contracts -/

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff Topology ComplexOrder
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential

namespace FCapacityCanonicalApproximation

universe uE uN uX

/-! ## 1. Leaves that use only Mathlib and the flat model -/

/-- L1 on the flat model: at a local maximum the complex Hessian is seminegative.
Route: `ddC_complex_diagonal` and the real second-derivative test. -/
def FlatDdcAtLocalMaxContract : Prop :=
  ∀ (n : ℕ) (φ : Model n → ℝ) (x : Model n),
    ContDiffAt ℝ 2 φ x → IsLocalMax φ x →
    ∀ v : Model n, ddC φ x ![v, complexJ n v] ≤ 0

/-- L2 (iii), (iv), (v) for positive definite Hermitian matrices `A` (the metric `ω`) and
`B` (the comparison form), and a Hermitian `S`. Traces and determinants are real; `.re` reads
them. For `n = 0` every clause is `0 ≤ 0` or `0 ≤ 1`. -/
def HermitianTraceDetContract : Prop :=
  ∀ (n : ℕ) (A B S : Matrix (Fin n) (Fin n) ℂ), A.PosDef → B.PosDef → S.IsHermitian →
    (n : ℝ) * (B.det.re / A.det.re) ^ ((n : ℝ)⁻¹) ≤ (A⁻¹ * B).trace.re ∧
    ((A⁻¹ * S).trace.re) ^ 2 ≤ (n : ℝ) * (A⁻¹ * S * A⁻¹ * S).trace.re ∧
    (B⁻¹ * A).trace.re ≤ ((A⁻¹ * B).trace.re) ^ (n - 1) * (A.det.re / B.det.re)

/-- L6: the scalar inequality that turns the contact inequality (5.1) into a bound. -/
def ContactExponentialContract : Prop :=
  ∀ c₀ A τ y : ℝ, 0 < c₀ → c₀ ≤ 1 → 0 < A → 0 < τ → 0 ≤ y →
    A * c₀ * Real.exp y ≤ 1 / τ + A * (1 + y) →
    y ≤ max (2 * Real.log (4 / c₀)) (Real.log (2 / (A * c₀ * τ)))

/-- Jensen step of A7(d): if `∫ e^{v/2} dμ ≤ V` then `∫ v dμ ≤ 2 m log (V / m)`, `m = μ(X)`. -/
def JensenLogVolumeContract : Prop :=
  ∀ (X : Type uX) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (v : X → ℝ) (V : ℝ),
    μ ≠ 0 → Integrable v μ → Integrable (fun x => Real.exp (v x / 2)) μ →
    ∫ x, Real.exp (v x / 2) ∂μ ≤ V →
    ∫ x, v x ∂μ ≤ 2 * (μ univ).toReal * Real.log (V / (μ univ).toReal)

/-- Squeeze step of A10(d): a pointwise lower bound and an upper bound for the average give
`L¹` closeness, with the explicit constant of PROOF §12. -/
def InitialTraceSqueezeContract : Prop :=
  ∀ (X : Type uX) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (f g : X → ℝ)
    (e c : ℝ),
    Integrable f μ → Integrable g μ → 0 ≤ e →
    (∀ᵐ x ∂μ, g x - e ≤ f x) →
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ + c →
    ∫ x, |f x - g x| ∂μ ≤ c + 2 * e * (μ univ).toReal

/-! ## 2. The complex manifold, its forms, and two pointwise quantities

Binder block used by every manifold-level contract below (the pattern of the accepted
#764/#769 contracts and of the frozen `ThickenedRankVolumeContract`). -/

section Pointwise

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

/-- `J`-invariance of a real two-form: it is of type `(1,1)`. -/
def IsReal11 [IsManifold 𝓘(ℝ, E) ∞ N] (γ : DifferentialForm 𝓘(ℝ, E) N 2) : Prop :=
  ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E) x),
    γ x ![ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x v,
      ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x w] = γ x ![v, w]

/-- Semipositivity of a real `(1,1)`-form at a point. -/
def SemiposAt [IsManifold 𝓘(ℝ, E) ∞ N] (γ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) : Prop :=
  ∀ v : TangentSpace 𝓘(ℝ, E) x,
    0 ≤ γ x ![v, ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x v]

/-- Positivity of a real `(1,1)`-form at a point. -/
def PosAt [IsManifold 𝓘(ℝ, E) ∞ N] (γ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) : Prop :=
  ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 →
    0 < γ x ![v, ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x v]

/-- Gram matrix of the symmetric form `(v, w) ↦ γ(v, J w)` in a fixed real basis of the
model (the tangent space at `x` is the model). Same device as the chart-level
`KahlerEnergyNormalization.density`. -/
def twistedGram [IsManifold 𝓘(ℝ, E) ∞ N] (γ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j =>
    γ x ![(Module.finBasis ℝ E i : TangentSpace 𝓘(ℝ, E) x),
      ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x
        (Module.finBasis ℝ E j : TangentSpace 𝓘(ℝ, E) x)]

/-- `ωⁿ / hⁿ` for positive real `(1,1)`-forms: the square root of the ratio of real Gram
determinants (independent of the basis). -/
def volumeRatio [IsManifold 𝓘(ℝ, E) ∞ N] («ω» h : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) : ℝ :=
  Real.sqrt ((twistedGram «ω» x).det / (twistedGram h x).det)

/-- `tr_ω γ`, the sum of the complex eigenvalues of `γ` relative to `ω`: half the real
trace. -/
def relTrace [IsManifold 𝓘(ℝ, E) ∞ N] («ω» γ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) : ℝ :=
  ((twistedGram «ω» x)⁻¹ * twistedGram γ x).trace / 2

end Pointwise

/-! ## 3. Manifold-level leaves -/

/-- L1 on a complex manifold, for the pinned `manifoldDdc` and the canonical `J`.
Route: `manifoldDdc_apply_of_isStandardChartFor` in a holomorphic chart, then
`FlatDdcAtLocalMaxContract`. -/
def ManifoldDdcAtLocalMaxContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (f : N → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : N),
      IsLocalMax f x →
      ∀ v : TangentSpace 𝓘(ℝ, E) x, manifoldDdc J f hf x ![v, J x v] ≤ 0

/-- L3: on a compact complex manifold, a function that somewhere exceeds all its initial
values has a space-time maximum at a positive time, where the time derivative is nonnegative
and the complex Hessian seminegative. Hypotheses follow the pinned
`weak_maximum_principle_of_closed`. -/
def ComplexFirstContactContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [CompactSpace N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (f : ℝ → N → ℝ) (hf : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f τ))
      (Df : ℝ → N → ℝ) (a b : ℝ), a < b →
      ContinuousOn (fun p : ℝ × N => f p.1 p.2) (Icc a b ×ˢ univ) →
      (∀ τ ∈ Ioc a b, ∀ x : N,
        HasDerivWithinAt (fun s : ℝ => f s x) (Df τ x) (Icc a b) τ) →
      (∃ τ ∈ Icc a b, ∃ x : N, ∀ y : N, f a y < f τ x) →
      ∃ τ ∈ Ioc a b, ∃ x : N,
        (∀ s ∈ Icc a b, ∀ y : N, f s y ≤ f τ x) ∧ 0 ≤ Df τ x ∧
        ∀ v : TangentSpace 𝓘(ℝ, E) x, manifoldDdc J (f τ) (hf τ) x ![v, J x v] ≤ 0

/-! ## 4. A6: the uniform potential bound for a given smooth solution and barrier

Data: a positive form `h`; forms `α τ` (the background) and `ζ` with (H3)
`0 ≤ α τ − ζ` and `α τ ≤ D ζ`; a density `F > 0` (so `Ω = F hⁿ`); a solution `φ` with
`ω τ = α τ + ddᶜ(φ τ) > 0` and `∂_τ φ = 2 log (ωⁿ / Ω)`; a barrier `ψ` with
`ζ + ddᶜψ > 0` and `(ζ + ddᶜψ)ⁿ = e^ψ Ω`. Conclusion: the constant `C₀` of PROOF §4. -/
/-- Contract 8 (A6): the uniform bound `|φ τ x| ≤ C₀` for a smooth solution `φ` and a barrier
`ψ`; the data and the constant `C₀` are described in the section comment above. -/
def PotentialBoundContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [CompactSpace N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h ζ : DifferentialForm 𝓘(ℝ, E) N 2) (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (F : N → ℝ) (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (ψ : N → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ)
      (T D A₀ Aψ : ℝ),
      0 < T → 1 ≤ D →
      IsReal11 h → (∀ x, PosAt h x) → IsReal11 ζ → (∀ τ, IsReal11 (α τ)) →
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, SemiposAt (α τ - ζ) x) →
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, SemiposAt (D • ζ - α τ) x) →
      (∀ x, 0 < F x) →
      ContinuousOn (fun p : ℝ × N => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) →
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, PosAt (α τ + manifoldDdc J (φ τ) (hφ τ)) x) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x) (v τ x) (Icc (0 : ℝ) T) τ) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        v τ x = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) h x / F x)) →
      (∀ x, PosAt (ζ + manifoldDdc J ψ hψ) x) →
      (∀ x, volumeRatio (ζ + manifoldDdc J ψ hψ) h x = Real.exp (ψ x) * F x) →
      (∀ x, |ψ x| ≤ Aψ) → (∀ x, |φ 0 x| ≤ A₀) →
      ∀ τ ∈ Icc (0 : ℝ) T, ∀ x,
        |φ τ x| ≤ A₀ + 2 * D * Aψ +
          (2 * (Module.finrank ℂ E : ℝ) * Real.log D + 2 * Aψ + 1) * T

/-! ## 5. A7(b): the integrable lower bound for the time derivative (PC-1.7)

Additional data: `θ₀`, `χ` with `∂_τ α = χ`, `α τ − ζ ≥ κ θ₀`, `χ ≥ −Cχ θ₀`; the evolution
identity of `v` (a consequence of the equation by L5, supplied here as the hypothesis `hEvol`;
its derivation from joint smoothness is a separate leaf, see the project notes §4, S5); a bound `C₀`
for `φ`. Conclusion: the constant `C₃` of PROOF §5 with `A = max (Cχ / κ) 1`,
`c₀ = exp (−Aψ / n)`. -/
/-- Contract 9 (A7(b)): the integrable lower bound `2 n log τ - C₃ ≤ v τ x` for the time
derivative; the data and the constant `C₃` are described in the section comment above. -/
def IntegrableLowerBoundContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [CompactSpace N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    let n : ℝ := (Module.finrank ℂ E : ℝ)
    ∀ (h ζ θ₀ χ : DifferentialForm 𝓘(ℝ, E) N 2) (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (F : N → ℝ) (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ))
      (ψ : N → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ)
      (T κ Cχ C₀ Aψ : ℝ),
      0 < T → 0 < κ → 0 ≤ Cχ → 0 < n →
      IsReal11 h → (∀ x, PosAt h x) → IsReal11 ζ → IsReal11 θ₀ → IsReal11 χ →
      (∀ τ, IsReal11 (α τ)) → (∀ x, SemiposAt θ₀ x) →
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, SemiposAt (α τ - ζ - κ • θ₀) x) →
      (∀ x, SemiposAt (χ + Cχ • θ₀) x) →
      (∀ x, 0 < F x) →
      ContinuousOn (fun p : ℝ × N => v p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) →
      ContinuousOn (fun p : ℝ × N => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) →
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, PosAt (α τ + manifoldDdc J (φ τ) (hφ τ)) x) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x) (v τ x) (Icc (0 : ℝ) T) τ) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        v τ x = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) h x / F x)) →
      -- hEvol: `∂_τ v = 2 tr_ω (χ + ddᶜ v)`
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => v s x)
          (2 * relTrace (α τ + manifoldDdc J (φ τ) (hφ τ))
            (χ + manifoldDdc J (v τ) (hv τ)) x) (Icc (0 : ℝ) T) τ) →
      (∀ x, PosAt (ζ + manifoldDdc J ψ hψ) x) →
      (∀ x, volumeRatio (ζ + manifoldDdc J ψ hψ) h x = Real.exp (ψ x) * F x) →
      (∀ x, |ψ x| ≤ Aψ) → (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, |φ τ x| ≤ C₀) →
      let A : ℝ := max (Cχ / κ) 1
      let c₀ : ℝ := Real.exp (-Aψ / n)
      let CG : ℝ := 2 * n * max (max (Real.log T) 0 + 2 * Real.log (4 / c₀))
        (max (Real.log (2 / (A * c₀))) 0)
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        2 * n * Real.log τ - (CG + 2 * A * (C₀ + Aψ)) ≤ v τ x

end FCapacityCanonicalApproximation

end

/-! ## Part 2: The family and the four function correspondences -/

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation

namespace FCapacityNineNative

universe uE uN uX

/-! ## 1. The whole family -/

/-- The nine statements together. `uE`, `uN` (model and manifold) and `uX` (measure space)
are independent; statements 1–3 have no universe parameter. -/
def NineContracts : Prop :=
  FlatDdcAtLocalMaxContract ∧
  HermitianTraceDetContract ∧
  ContactExponentialContract ∧
  JensenLogVolumeContract.{uX} ∧
  InitialTraceSqueezeContract.{uX} ∧
  ManifoldDdcAtLocalMaxContract.{uE, uN} ∧
  ComplexFirstContactContract.{uE, uN} ∧
  PotentialBoundContract.{uE, uN} ∧
  IntegrableLowerBoundContract.{uE, uN}

/-! ## 2. Function correspondences -/

/-- Basis independence of `volumeRatio`: any real basis of the model gives the same ratio.
With `b'` a basis of the tangent space this is Pro's `formGram`. -/
def VolumeRatioBasisContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ («ω» h : DifferentialForm 𝓘(ℝ, E) N 2) (x : N)
      (b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x)),
      volumeRatio «ω» h x =
        Real.sqrt
          ((Matrix.of fun i j => «ω» x ![b' i, J x (b' j)]).det /
            (Matrix.of fun i j => h x ![b' i, J x (b' j)]).det)

/-- The trace as half the real trace of the endomorphism obtained by raising `γ(·, J·)` with
`ω(·, J·)`. For `ω` the form of a metric `g` this endomorphism is Pro's
`raisedEndomorphism g γ x`, so `relTrace ω γ x = complexTrace g γ x`. -/
def RelTraceRaisedEndomorphismContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ («ω» γ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N),
      IsReal11 «ω» → PosAt «ω» x →
      ∀ A : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x,
        (∀ v w : TangentSpace 𝓘(ℝ, E) x, «ω» x ![A v, J x w] = γ x ![v, J x w]) →
        relTrace «ω» γ x = LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) A / 2

/-- Scaling of both quantities by a positive constant, and their values on the diagonal.
`n = finrank ℂ E`. These are the identities the compact witness evaluates. -/
def PointwiseScalingContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ («ω» h γ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) (c : ℝ), 0 < c →
      volumeRatio (c • «ω») h x = c ^ Module.finrank ℂ E * volumeRatio «ω» h x ∧
      relTrace (c • «ω») γ x = c⁻¹ * relTrace «ω» γ x ∧
      (IsReal11 h → PosAt h x →
        volumeRatio h h x = 1 ∧ relTrace h h x = (Module.finrank ℂ E : ℝ))

/-- Form-level consequences of `HermitianTraceDetContract` used by the estimates:
nonnegativity of the trace of a semipositive form, monotonicity of the volume ratio, and
the arithmetic–geometric mean inequality between the trace and the volume ratio. -/
def FormTraceVolumeContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ («ω» ω' h γ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N),
      IsReal11 «ω» → IsReal11 ω' → IsReal11 h → IsReal11 γ →
      PosAt «ω» x → PosAt ω' x → PosAt h x →
      (SemiposAt γ x → 0 ≤ relTrace «ω» γ x) ∧
      (SemiposAt (ω' - «ω») x → volumeRatio «ω» h x ≤ volumeRatio ω' h x) ∧
      (Module.finrank ℂ E : ℝ) *
          (volumeRatio ω' h x / volumeRatio «ω» h x) ^ ((Module.finrank ℂ E : ℝ)⁻¹) ≤
        relTrace «ω» ω' x

/-- All correspondences together. -/
def FunctionCorrespondences : Prop :=
  VolumeRatioBasisContract.{uE, uN} ∧ RelTraceRaisedEndomorphismContract.{uE, uN} ∧
  PointwiseScalingContract.{uE, uN} ∧ FormTraceVolumeContract.{uE, uN}

end FCapacityNineNative

end

/-! ## Part 3: The square torus and the consumers -/

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff Topology ComplexOrder
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation

namespace FCapacityNineConsumers

/-! ## 1. The square torus -/

/-- The square complex torus `ℂ/(ℤ + iℤ)` as a space: a product of two unit circles. A type
synonym, so that the product manifold structure of the circles is not picked up. -/
def SquareTorus : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

instance : TopologicalSpace SquareTorus :=
  inferInstanceAs (TopologicalSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

/-- The covering projection `x + iy ↦ (x mod 1, y mod 1)`. -/
def SquareTorus.proj (z : ℂ) : SquareTorus :=
  ((z.re : AddCircle (1 : ℝ)), (z.im : AddCircle (1 : ℝ)))

/-- Producer T1: compact, Hausdorff, nonempty. (Compactness of `AddCircle 1` needs
`Fact (0 < (1 : ℝ))`.) -/
def SquareTorusTopologyContract : Prop :=
  CompactSpace SquareTorus ∧ T2Space SquareTorus ∧ Nonempty SquareTorus

/-- Producer T2: the projection is a surjective local homeomorphism. Route: the product of
`AddCircle.isLocalHomeomorph_coe` with itself, composed with `Complex.equivRealProdCLM`. -/
def SquareTorusProjContract : Prop :=
  IsLocalHomeomorph SquareTorus.proj ∧ Function.Surjective SquareTorus.proj

/-- The complex charts: local inverses of the projection (Mathlib's
`IsLocalHomeomorph.chartedSpace`). A definition depending on a proof of T2. -/
@[instance_reducible]
def squareTorusChartedSpace (hp : SquareTorusProjContract) : ChartedSpace ℂ SquareTorus :=
  hp.1.chartedSpace hp.2

/-- Producer T3: the charts form a complex manifold. Mathematical content: two local inverses
of the projection differ by a continuous map into the discrete kernel `ℤ + iℤ`, hence locally
by a translation, which is holomorphic. -/
def SquareTorusManifoldContract (hp : SquareTorusProjContract) : Prop :=
  letI : ChartedSpace ℂ SquareTorus := squareTorusChartedSpace hp
  IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus

/-- Producer T4: a positive real `(1,1)`-form. Mathematical content: the constant form
`(v, w) ↦ Im (conj v * w)` in each model fibre is a smooth section because chart changes have
identity derivative; it is invariant under multiplication by `i` and positive on `(v, iv)`.
Closedness is not needed by contracts 8 and 9. -/
def SquareTorusFormContract (hp : SquareTorusProjContract)
    (hm : SquareTorusManifoldContract hp) : Prop :=
  letI : ChartedSpace ℂ SquareTorus := squareTorusChartedSpace hp
  letI : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := hm
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold
  ∃ η : DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 2, IsReal11 η ∧ ∀ x, PosAt η x

/-! ## 2. Contracts 8 and 9 on the torus -/

/-- The witness potential: spatially constant, genuinely time-dependent. -/
def torusPotential (τ : ℝ) : ℝ :=
  2 * ((2 + τ) * Real.log (2 + τ) - (2 + τ) - (2 * Real.log 2 - 2))

/-- Its time derivative. -/
def torusSpeed (τ : ℝ) : ℝ := 2 * Real.log (2 + τ)

/-- Every hypothesis of `PotentialBoundContract` and of `IntegrableLowerBoundContract` at the
witness: `h = ζ = θ₀ = χ = η`, `α τ = (2 + τ) • η`, `F = 1`, `ψ = 0`, `φ = torusPotential`,
`v = torusSpeed`, `D = 2 + T`, `κ = 1`, `Cχ = 0`, `A₀ = Aψ = 0`. Here `finrank ℂ ℂ = 1`. -/
def TorusWitnessHypotheses (hp : SquareTorusProjContract)
    (hm : SquareTorusManifoldContract hp) : Prop :=
  letI : ChartedSpace ℂ SquareTorus := squareTorusChartedSpace hp
  letI : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := hm
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold
  let J := ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := SquareTorus)
  ∀ η : DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 2, IsReal11 η → (∀ x, PosAt η x) →
    ∀ T : ℝ, 0 < T →
    let α : ℝ → DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 2 := fun τ => (2 + τ) • η
    let φ : ℝ → SquareTorus → ℝ := fun τ _ => torusPotential τ
    let v : ℝ → SquareTorus → ℝ := fun τ _ => torusSpeed τ
    let ψ : SquareTorus → ℝ := fun _ => 0
    ∃ (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (v τ))
      (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ),
      (1 ≤ 2 + T) ∧ (0 < (Module.finrank ℂ ℂ : ℝ)) ∧
      (∀ τ, IsReal11 (α τ)) ∧ (∀ x, SemiposAt η x) ∧
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, SemiposAt (α τ - η) x) ∧
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, SemiposAt ((2 + T) • η - α τ) x) ∧
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, SemiposAt (α τ - η - (1 : ℝ) • η) x) ∧
      (∀ x, SemiposAt (η + (0 : ℝ) • η) x) ∧
      ContinuousOn (fun p : ℝ × SquareTorus => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × SquareTorus => v p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, PosAt (α τ + manifoldDdc J (φ τ) (hφ τ)) x) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x) (v τ x) (Icc (0 : ℝ) T) τ) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        v τ x = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) η x / 1)) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => v s x)
          (2 * relTrace (α τ + manifoldDdc J (φ τ) (hφ τ))
            (η + manifoldDdc J (v τ) (hv τ)) x) (Icc (0 : ℝ) T) τ) ∧
      (∀ x, PosAt (η + manifoldDdc J ψ hψ) x) ∧
      (∀ x, volumeRatio (η + manifoldDdc J ψ hψ) η x = Real.exp (ψ x) * 1) ∧
      (∀ x, |ψ x| ≤ 0) ∧ (∀ x, |φ 0 x| ≤ 0)

/-- Consumer of contract 8: on the torus the witness potential satisfies the bound produced
by the contract, `C₀ = (2 log (2 + T) + 1) T`. -/
def TorusPotentialBoundConsumer : Prop :=
  PotentialBoundContract.{0, 0} → SquareTorusTopologyContract →
    ∀ (hp : SquareTorusProjContract) (hm : SquareTorusManifoldContract hp),
      SquareTorusFormContract hp hm →
      ∀ T : ℝ, 0 < T → ∀ τ ∈ Icc (0 : ℝ) T,
        |torusPotential τ| ≤ (2 * Real.log (2 + T) + 1) * T

/-- Consumer of contract 9: the integrable lower bound for the witness speed, with the
constants the contract produces at `κ = 1`, `Cχ = 0`, `Aψ = 0`, `C₀ = (2 log (2 + T) + 1) T`:
`A = 1`, `c₀ = 1`, `CG = 2 max (max (log T) 0 + 2 log 4) (log 2)`. -/
def TorusLowerBoundConsumer : Prop :=
  IntegrableLowerBoundContract.{0, 0} → SquareTorusTopologyContract →
    ∀ (hp : SquareTorusProjContract) (hm : SquareTorusManifoldContract hp),
      SquareTorusFormContract hp hm →
      ∀ T : ℝ, 0 < T → ∀ τ ∈ Ioc (0 : ℝ) T,
        2 * Real.log τ -
            (2 * max (max (Real.log T) 0 + 2 * Real.log 4) (Real.log 2) +
              2 * ((2 * Real.log (2 + T) + 1) * T)) ≤ torusSpeed τ

/-! ## 3. Contracts 1–7 with nonconstant data -/

/-- Contract 1 at the strict maximum of `z ↦ -‖z‖²`; the exact value is `-2‖v‖²`
(`ddC_norm_sq`), so the inequality is not an equality. -/
def FlatNormSquareConsumer : Prop :=
  FlatDdcAtLocalMaxContract →
    ∀ (n : ℕ) (v : Model n), ddC (fun z : Model n => -‖z‖ ^ 2) 0 ![v, complexJ n v] ≤ 0

/-- Contract 2 on a noncommuting pair: `A = !![2, 1; 1, 2]`, `B = S = !![1, 0; 0, 3]`.
`det B / det A = 1`, `tr (A⁻¹ B) = 8/3`, `tr ((A⁻¹ B)²) = 46/9`, `tr (B⁻¹ A) = 8/3`. -/
def HermitianNoncommutingConsumer : Prop :=
  HermitianTraceDetContract →
    (2 : ℝ) * (1 : ℝ) ^ ((2 : ℝ)⁻¹) ≤ 8 / 3 ∧ ((8 : ℝ) / 3) ^ 2 ≤ 2 * (46 / 9) ∧
      (8 : ℝ) / 3 ≤ (8 / 3) ^ (2 - 1) * 1

/-- The matrix facts behind the previous consumer, to be proved independently of the
contract. -/
def HermitianNoncommutingData : Prop :=
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 2]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 3]
  A.PosDef ∧ B.PosDef ∧ B.IsHermitian ∧ A * B ≠ B * A ∧
    B.det.re / A.det.re = 1 ∧ (A⁻¹ * B).trace.re = 8 / 3 ∧
    (A⁻¹ * B * A⁻¹ * B).trace.re = 46 / 9 ∧ (B⁻¹ * A).trace.re = 8 / 3

/-- Contract 3 at `c₀ = A = τ = y = 1`: the hypothesis `e ≤ 3` holds and the conclusion is
`1 ≤ max (2 log 4) (log 2)`. -/
def ContactExponentialConsumer : Prop :=
  ContactExponentialContract → (1 : ℝ) ≤ max (2 * Real.log 4) (Real.log 2)

/-- Contract 4 on the two-point space with counting measure and a function that changes
sign: `v = -2 log 2, 2 log 2`, so `∫ e^{v/2} = 5/2`, `∫ v = 0`, mass `2`. -/
def JensenTwoPointConsumer : Prop :=
  JensenLogVolumeContract.{0} → (0 : ℝ) ≤ 2 * 2 * Real.log ((5 / 2) / 2)

/-- Contract 5 on the two-point space with a signed difference: `f = 1, -1`, `g = 0`,
`e = 1`, `c = 0`; conclusion `∫ |f - g| = 2 ≤ 0 + 2 * 1 * 2`. -/
def SqueezeTwoPointConsumer : Prop :=
  InitialTraceSqueezeContract.{0} →
    ∫ b : Bool, |(if b then (1 : ℝ) else -1) - 0| ∂(Measure.count : Measure Bool) ≤
      0 + 2 * 1 * ((Measure.count : Measure Bool) univ).toReal

/-- Contract 6 on the model `Model n` as a complex manifold over itself, at the strict
maximum of `z ↦ -‖z‖²` (positive dimension when `0 < n`; compactness is not a hypothesis of
contract 6). -/
def ManifoldNormSquareConsumer : Prop :=
  ManifoldDdcAtLocalMaxContract.{0, 0} →
    ∀ n : ℕ,
      letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
      let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
      ∀ hf : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => -‖z‖ ^ 2),
        ∀ v : TangentSpace 𝓘(ℝ, Model n) (0 : Model n),
          manifoldDdc J (fun z : Model n => -‖z‖ ^ 2) hf 0 ![v, J 0 v] ≤ 0

/-- Contract 7 on the torus with the time-dependent function `f τ x = τ` on `[0, 1]`: the
contact time is forced to be `1`. -/
def TorusFirstContactConsumer : Prop :=
  ComplexFirstContactContract.{0, 0} → SquareTorusTopologyContract →
    ∀ (hp : SquareTorusProjContract), SquareTorusManifoldContract hp →
      ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, s ≤ τ

/-! ## 4. Boundary cases, separate from the consumers above -/

/-- Empty carrier: the conclusions of contracts 8 and 9 quantify over points, so on an empty
manifold they hold with no content. Recorded so that it is not mistaken for a witness. -/
def EmptyCarrierBoundary : Prop :=
  ∀ (N : Type) [IsEmpty N] (P : ℝ → N → Prop), ∀ τ : ℝ, ∀ x : N, P τ x

/-- Complex dimension zero: both pointwise quantities are constant (`volumeRatio = 1`,
`relTrace = 0`), contract 9 is vacuous (`0 < n` fails), and the bound of contract 8 loses its
logarithmic term. -/
def DimensionZeroBoundary : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    Module.finrank ℂ E = 0 →
      ∀ («ω» h : DifferentialForm 𝓘(ℝ, E) N 2) (x : N),
        volumeRatio «ω» h x = 1 ∧ relTrace «ω» h x = 0

/-- All proposed consumers and the four torus producers they rest on. -/
def AllConsumers : Prop :=
  TorusPotentialBoundConsumer ∧ TorusLowerBoundConsumer ∧ FlatNormSquareConsumer ∧
  HermitianNoncommutingConsumer ∧ HermitianNoncommutingData ∧ ContactExponentialConsumer ∧
  JensenTwoPointConsumer ∧ SqueezeTwoPointConsumer ∧ ManifoldNormSquareConsumer ∧
  TorusFirstContactConsumer ∧ EmptyCarrierBoundary ∧ DimensionZeroBoundary

end FCapacityNineConsumers

end

/-! ## Part 4: The produced witness, the slab bound, the literal numeric consumers and the gate -/

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff Topology ComplexOrder
open FCapacityCanonicalApproximation
open FCapacityNineNative

namespace FCapacityNineConsumers

universe uE uN uX

/-! ## 1. The torus witness as a produced obligation (reviewer's text, unchanged) -/

/-- A single dependent positive-dimensional native witness, with all actual hypotheses. -/
def TorusWitnessProducers : Prop :=
  SquareTorusTopologyContract ∧
    ∃ hp : SquareTorusProjContract,
      ∃ hm : SquareTorusManifoldContract hp,
        SquareTorusFormContract hp hm ∧ TorusWitnessHypotheses hp hm

/-- Preserve all twelve existing consumer/boundary clauses and require their torus witness. -/
def CompleteConsumers : Prop :=
  TorusWitnessProducers ∧ AllConsumers

/-! ## 2. The slab bound of the witness potential, derived -/

/-- The primitive facts about the actual witness functions from which the slab bound is
derived: the initial value, the derivative `torusSpeed τ = 2 log (2 + τ)`, and its range on
`[0, T]`. -/
def TorusPotentialCalculus : Prop :=
  torusPotential 0 = 0 ∧
  (∀ τ : ℝ, 0 ≤ τ → HasDerivAt torusPotential (torusSpeed τ) τ) ∧
  (∀ T τ : ℝ, 0 ≤ τ → τ ≤ T → 0 ≤ torusSpeed τ ∧ torusSpeed τ ≤ 2 * Real.log (2 + T))

/-- Mandatory output: the hypothesis `|φ| ≤ C₀` of contract 9 on the whole slab, for the
witness, with `C₀ = (2 log (2 + T) + 1) T`. Route: `TorusPotentialCalculus` and the mean
value inequality give `0 ≤ torusPotential τ ≤ 2 T log (2 + T)`. It is not assumed anywhere. -/
def TorusPotentialSlabBound : Prop :=
  ∀ T : ℝ, 0 < T → ∀ τ ∈ Set.Icc (0 : ℝ) T,
    |torusPotential τ| ≤ (2 * Real.log (2 + T) + 1) * T

/-! ## 3. Numeric consumers with the literal contract conclusions -/

/-! ### Contract 2 at a noncommuting pair -/

/-- `A = !![2, 1; 1, 2]`. -/
def hermA : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 2]

/-- `B = S = !![1, 0; 0, 3]`. -/
def hermB : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 3]

/-- The hypotheses of contract 2 at `(n, A, B, S) = (2, hermA, hermB, hermB)`, and the fact
that the pair does not commute. Produced separately. -/
def HermitianDataHypotheses : Prop :=
  hermA.PosDef ∧ hermB.PosDef ∧ hermB.IsHermitian ∧ hermA * hermB ≠ hermB * hermA

/-- The conclusion of contract 2 at that data, literally. -/
def HermitianLiteralConclusion : Prop :=
  ((2 : ℕ) : ℝ) * (hermB.det.re / hermA.det.re) ^ (((2 : ℕ) : ℝ)⁻¹) ≤
      (hermA⁻¹ * hermB).trace.re ∧
    ((hermA⁻¹ * hermB).trace.re) ^ 2 ≤
      ((2 : ℕ) : ℝ) * (hermA⁻¹ * hermB * hermA⁻¹ * hermB).trace.re ∧
    (hermB⁻¹ * hermA).trace.re ≤
      ((hermA⁻¹ * hermB).trace.re) ^ (2 - 1) * (hermA.det.re / hermB.det.re)

/-- The consumer: the contract applied to the produced hypotheses. -/
def HermitianLiteralConsumer : Prop :=
  HermitianTraceDetContract → HermitianDataHypotheses → HermitianLiteralConclusion

/-- The numeric values, produced separately, which turn the literal conclusion into
`2 ≤ 8/3`, `64/9 ≤ 92/9`, `8/3 ≤ 8/3`. -/
def HermitianNumericEvaluation : Prop :=
  hermB.det.re / hermA.det.re = 1 ∧ hermA.det.re / hermB.det.re = 1 ∧
    (hermA⁻¹ * hermB).trace.re = 8 / 3 ∧
    (hermA⁻¹ * hermB * hermA⁻¹ * hermB).trace.re = 46 / 9 ∧
    (hermB⁻¹ * hermA).trace.re = 8 / 3

/-! ### Contract 3 at `c₀ = A = τ = y = 1` -/

/-- The hypotheses of contract 3 at the point `(1, 1, 1, 1)`. The last is `e ≤ 3`. -/
def ContactDataHypotheses : Prop :=
  (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧
    (1 : ℝ) * 1 * Real.exp 1 ≤ 1 / 1 + 1 * (1 + 1)

/-- The conclusion of contract 3 at that point, literally. -/
def ContactLiteralConclusion : Prop :=
  (1 : ℝ) ≤ max (2 * Real.log (4 / 1)) (Real.log (2 / (1 * 1 * 1)))

/-- The consumer: the contract applied to the produced hypotheses. -/
def ContactLiteralConsumer : Prop :=
  ContactExponentialContract → ContactDataHypotheses → ContactLiteralConclusion

/-! ### Contract 4 on the two-point space, sign-changing function -/

/-- `v = 2 log 2` at `true`, `-2 log 2` at `false`. -/
def jensenV (b : Bool) : ℝ := if b then 2 * Real.log 2 else -(2 * Real.log 2)

/-- The hypotheses of contract 4 for the counting measure on `Bool`, `v = jensenV`,
`V = 5/2`. Produced separately. -/
def JensenDataHypotheses : Prop :=
  (Measure.count : Measure Bool) ≠ 0 ∧
    Integrable jensenV (Measure.count : Measure Bool) ∧
    Integrable (fun b => Real.exp (jensenV b / 2)) (Measure.count : Measure Bool) ∧
    ∫ b, Real.exp (jensenV b / 2) ∂(Measure.count : Measure Bool) ≤ 5 / 2

/-- The conclusion of contract 4 at that data, literally. -/
def JensenLiteralConclusion : Prop :=
  ∫ b, jensenV b ∂(Measure.count : Measure Bool) ≤
    2 * ((Measure.count : Measure Bool) univ).toReal *
      Real.log ((5 / 2) / ((Measure.count : Measure Bool) univ).toReal)

/-- The consumer: the contract applied to the produced hypotheses. -/
def JensenLiteralConsumer : Prop :=
  JensenLogVolumeContract.{0} → JensenDataHypotheses → JensenLiteralConclusion

/-- The numeric values: the integral of `v` is `0`, the mass is `2`, and the exponential
integral is exactly `5/2`; so the literal conclusion reads `0 ≤ 4 log (5/4)`. -/
def JensenNumericEvaluation : Prop :=
  ∫ b, jensenV b ∂(Measure.count : Measure Bool) = 0 ∧
    ((Measure.count : Measure Bool) univ).toReal = 2 ∧
    ∫ b, Real.exp (jensenV b / 2) ∂(Measure.count : Measure Bool) = 5 / 2

/-! ### Contract 5 on the two-point space, signed difference -/

/-- `f = 1` at `true`, `-1` at `false`. -/
def squeezeF (b : Bool) : ℝ := if b then 1 else -1

/-- `g = 0`. -/
def squeezeG (_ : Bool) : ℝ := 0

/-- The hypotheses of contract 5 for the counting measure on `Bool`, `e = 1`, `c = 0`.
Produced separately. -/
def SqueezeDataHypotheses : Prop :=
  Integrable squeezeF (Measure.count : Measure Bool) ∧
    Integrable squeezeG (Measure.count : Measure Bool) ∧ (0 : ℝ) ≤ 1 ∧
    (∀ᵐ b ∂(Measure.count : Measure Bool), squeezeG b - 1 ≤ squeezeF b) ∧
    ∫ b, squeezeF b ∂(Measure.count : Measure Bool) ≤
      ∫ b, squeezeG b ∂(Measure.count : Measure Bool) + 0

/-- The conclusion of contract 5 at that data, literally. -/
def SqueezeLiteralConclusion : Prop :=
  ∫ b, |squeezeF b - squeezeG b| ∂(Measure.count : Measure Bool) ≤
    0 + 2 * 1 * ((Measure.count : Measure Bool) univ).toReal

/-- The consumer: the contract applied to the produced hypotheses. -/
def SqueezeLiteralConsumer : Prop :=
  InitialTraceSqueezeContract.{0} → SqueezeDataHypotheses → SqueezeLiteralConclusion

/-- The numeric values: the left side is `2`, the mass is `2`; the literal conclusion reads
`2 ≤ 4`. -/
def SqueezeNumericEvaluation : Prop :=
  ∫ b, |squeezeF b - squeezeG b| ∂(Measure.count : Measure Bool) = 2 ∧
    ((Measure.count : Measure Bool) univ).toReal = 2

/-- The four corrected numeric consumers, each with its produced hypotheses, its consumer
and its numeric evaluation. -/
def NumericLiteralConsumers : Prop :=
  (HermitianDataHypotheses ∧ HermitianLiteralConsumer ∧ HermitianNumericEvaluation) ∧
  (ContactDataHypotheses ∧ ContactLiteralConsumer) ∧
  (JensenDataHypotheses ∧ JensenLiteralConsumer ∧ JensenNumericEvaluation) ∧
  (SqueezeDataHypotheses ∧ SqueezeLiteralConsumer ∧ SqueezeNumericEvaluation)

/-! ## 4. The complete mandatory gate -/

/-- Everything the statement and proof phases must establish for this family. The nine
contracts and the four correspondences are unchanged; the torus producers, the potential
calculus and slab bound, every earlier consumer and boundary clause, and the corrected
numeric consumers are all required. -/
def CompleteGate : Prop :=
  NineContracts.{uE, uN, uX} ∧
  FunctionCorrespondences.{uE, uN} ∧
  CompleteConsumers ∧
  TorusPotentialCalculus ∧
  TorusPotentialSlabBound ∧
  NumericLiteralConsumers

end FCapacityNineConsumers

end

/-! ## Part 5: Proof of contracts 3, 4 and 5, with their consumers -/

noncomputable section

open Set MeasureTheory

namespace FCapacityCanonicalApproximation

/-- Contract 3: the scalar inequality that turns the contact inequality into a bound. -/
theorem contact_exponential : ContactExponentialContract := by
  intro c₀ A τ y hc₀ _ hA hτ hy h
  by_contra hcon
  rw [not_le, max_lt_iff] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hpos : 0 < A * c₀ * τ := by positivity
  have he2 : 4 / c₀ < Real.exp (y / 2) := by
    have hlog : Real.log (4 / c₀) < y / 2 := by linarith
    calc 4 / c₀ = Real.exp (Real.log (4 / c₀)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp (y / 2) := Real.exp_lt_exp.mpr hlog
  have he2' : 4 < c₀ * Real.exp (y / 2) := by
    rw [div_lt_iff₀ hc₀] at he2
    linarith
  have hexp : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]
    ring_nf
  have hlin : 1 + y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have hhalfpos : 0 < 1 + y / 2 := by linarith
  have hbig : 2 * (1 + y) < c₀ * Real.exp y := by
    rw [hexp]
    have hstep : 4 * (1 + y / 2) < c₀ * Real.exp (y / 2) * Real.exp (y / 2) :=
      calc 4 * (1 + y / 2) < c₀ * Real.exp (y / 2) * (1 + y / 2) :=
            mul_lt_mul_of_pos_right he2' hhalfpos
        _ ≤ c₀ * Real.exp (y / 2) * Real.exp (y / 2) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
    linarith
  have hA2 : A * (2 * (1 + y)) < A * (c₀ * Real.exp y) := mul_lt_mul_of_pos_left hbig hA
  have hhalf : A * c₀ * Real.exp y / 2 < 1 / τ := by linarith
  have hlt : Real.exp y < 2 / (A * c₀ * τ) := by
    rw [lt_div_iff₀ hpos]
    rw [lt_div_iff₀ hτ] at hhalf
    linarith
  have hy' : y < Real.log (2 / (A * c₀ * τ)) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr hlt
  linarith

/-- Contract 5: a pointwise lower bound and an upper bound for the average give `L¹`
closeness. -/
theorem initial_trace_squeeze.{uX} : InitialTraceSqueezeContract.{uX} := by
  intro X _ μ _ f g e c hf hg he hlow hint
  have hfg : Integrable (fun x => f x - g x) μ := hf.sub hg
  have hconst : Integrable (fun _ : X => 2 * e) μ := integrable_const _
  have hpt : ∀ᵐ x ∂μ, |f x - g x| ≤ f x - g x + 2 * e := by
    filter_upwards [hlow] with x hx
    rw [abs_le]
    constructor <;> linarith
  calc ∫ x, |f x - g x| ∂μ ≤ ∫ x, (f x - g x + 2 * e) ∂μ :=
        integral_mono_ae hfg.abs (hfg.add hconst) hpt
    _ = ∫ x, f x ∂μ - ∫ x, g x ∂μ + 2 * e * (μ univ).toReal := by
        rw [integral_add hfg hconst, integral_sub hf hg, integral_const]
        simp [Measure.real, mul_comm]
    _ ≤ c + 2 * e * (μ univ).toReal := by linarith

/-- Contract 4: the Jensen step. -/
theorem jensen_log_volume.{uX} : JensenLogVolumeContract.{uX} := by
  intro X _ μ _ v V hμ hv hexp hV
  have : NeZero μ := ⟨hμ⟩
  have hm : 0 < (μ univ).toReal :=
    ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top μ univ)
  have hv2 : Integrable (fun x => v x / 2) μ := hv.div_const 2
  have hJ : Real.exp (⨍ x, v x / 2 ∂μ) ≤ ⨍ x, Real.exp (v x / 2) ∂μ :=
    convexOn_exp.map_average_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) hv2 hexp
  rw [average_eq, average_eq, integral_div] at hJ
  simp only [Measure.real, smul_eq_mul] at hJ
  have hVm : Real.exp ((μ univ).toReal⁻¹ * ((∫ x, v x ∂μ) / 2)) ≤ V / (μ univ).toReal := by
    refine hJ.trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr hm.le)
  have hlog : (μ univ).toReal⁻¹ * ((∫ x, v x ∂μ) / 2) ≤ Real.log (V / (μ univ).toReal) :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hVm)).mpr hVm
  have hmul := mul_le_mul_of_nonneg_left hlog hm.le
  rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul] at hmul
  linarith

end FCapacityCanonicalApproximation

namespace FCapacityNineConsumers

open FCapacityCanonicalApproximation

/-! ## Contract 3 at `c₀ = A = τ = y = 1` -/

/-- The hypotheses of contract 3 at the point `(1, 1, 1, 1)`; the last is `e ≤ 3`. -/
theorem contact_data_hypotheses : ContactDataHypotheses := by
  refine ⟨one_pos, le_rfl, zero_le_one, ?_⟩
  have h3 := Real.exp_one_lt_three
  linarith

/-- The literal consumer of contract 3 is the contract applied to the data. -/
theorem contact_literal_consumer : ContactLiteralConsumer :=
  fun h d => h 1 1 1 1 d.1 d.2.1 d.1 d.1 d.2.2.1 d.2.2.2

/-- The earlier numeric form of the consumer of contract 3, obtained from the contract. -/
theorem contact_exponential_consumer : ContactExponentialConsumer := by
  intro h
  have hc := contact_literal_consumer h contact_data_hypotheses
  simpa [ContactLiteralConclusion] using hc

/-! ## Contract 4 on the two-point space -/

/-- The mass of the counting measure on `Bool`. -/
theorem count_bool_univ : ((Measure.count : Measure Bool) univ).toReal = 2 := by
  rw [Measure.count_apply_finite _ Set.finite_univ]
  simp

/-- The value of the witness function at `true`. -/
theorem jensenV_true : jensenV true = 2 * Real.log 2 := rfl

/-- The value of the witness function at `false`. -/
theorem jensenV_false : jensenV false = -(2 * Real.log 2) := rfl

/-- The integral of `e^{v/2}` for the witness function is exactly `5/2`. -/
theorem integral_exp_jensenV :
    ∫ b, Real.exp (jensenV b / 2) ∂(Measure.count : Measure Bool) = 5 / 2 := by
  have h1 : jensenV true / 2 = Real.log 2 := by
    rw [jensenV_true]
    ring
  have h2 : jensenV false / 2 = -Real.log 2 := by
    rw [jensenV_false]
    ring
  rw [integral_count, Fintype.sum_bool, h1, h2, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The hypotheses of contract 4 at the two-point data. -/
theorem jensen_data_hypotheses : JensenDataHypotheses := by
  refine ⟨?_, Integrable.of_finite, Integrable.of_finite, integral_exp_jensenV.le⟩
  intro h
  have h1 := Measure.count_singleton true
  rw [h] at h1
  simp at h1

/-- The literal consumer of contract 4 is the contract applied to the data. -/
theorem jensen_literal_consumer : JensenLiteralConsumer :=
  fun h d => h Bool Measure.count jensenV (5 / 2) d.1 d.2.1 d.2.2.1 d.2.2.2

/-- The numeric values at the two-point data. -/
theorem jensen_numeric_evaluation : JensenNumericEvaluation := by
  refine ⟨?_, count_bool_univ, integral_exp_jensenV⟩
  rw [integral_count, Fintype.sum_bool, jensenV_true, jensenV_false]
  ring

/-- The earlier numeric form of the consumer of contract 4, obtained from the contract. -/
theorem jensen_two_point_consumer : JensenTwoPointConsumer := by
  intro h
  have hc := jensen_literal_consumer h jensen_data_hypotheses
  unfold JensenLiteralConclusion at hc
  rw [jensen_numeric_evaluation.1, count_bool_univ] at hc
  exact hc

/-! ## Contract 5 on the two-point space -/

/-- The hypotheses of contract 5 at the two-point data. -/
theorem squeeze_data_hypotheses : SqueezeDataHypotheses := by
  refine ⟨Integrable.of_finite, Integrable.of_finite, zero_le_one, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun b => ?_
    cases b <;> norm_num [squeezeF, squeezeG]
  · rw [integral_count, integral_count, Fintype.sum_bool, Fintype.sum_bool]
    norm_num [squeezeF, squeezeG]

/-- The literal consumer of contract 5 is the contract applied to the data. -/
theorem squeeze_literal_consumer : SqueezeLiteralConsumer :=
  fun h d => h Bool Measure.count squeezeF squeezeG 1 0 d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2

/-- The numeric values at the two-point data. -/
theorem squeeze_numeric_evaluation : SqueezeNumericEvaluation := by
  refine ⟨?_, count_bool_univ⟩
  rw [integral_count, Fintype.sum_bool]
  norm_num [squeezeF, squeezeG]

/-- The earlier form of the consumer of contract 5, obtained from the contract. -/
theorem squeeze_two_point_consumer : SqueezeTwoPointConsumer :=
  fun h => squeeze_literal_consumer h squeeze_data_hypotheses

end FCapacityNineConsumers

end

/-! ## Part 6: Proof of contract 2, with its consumers -/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FCapacityCanonicalApproximation

/-! ## Scalar and entrywise inequalities -/

/-- `∑ᵢ eᵢ⁻¹ ∏ⱼ eⱼ ≤ (∑ᵢ eᵢ) ^ (card - 1)` for positive `eᵢ`. -/
theorem sum_inv_mul_prod_le_sum_pow {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    (he : ∀ i ∈ s, 0 < e i) :
    ∑ i ∈ s, (e i)⁻¹ * ∏ j ∈ s, e j ≤ (∑ i ∈ s, e i) ^ (s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have het : ∀ i ∈ t, 0 < e i := fun i hi => he i (Finset.mem_insert_of_mem hi)
    have hea : 0 < e a := he a (Finset.mem_insert_self a t)
    have hσ : 0 ≤ ∑ i ∈ t, e i := Finset.sum_nonneg fun i hi => (het i hi).le
    have hsplit : ∑ i ∈ insert a t, (e i)⁻¹ * ∏ j ∈ insert a t, e j =
        ∏ j ∈ t, e j + e a * ∑ i ∈ t, (e i)⁻¹ * ∏ j ∈ t, e j := by
      rw [Finset.sum_insert hat, Finset.prod_insert hat, Finset.mul_sum]
      congr 1
      · rw [← mul_assoc, inv_mul_cancel₀ hea.ne', one_mul]
      · exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, Finset.sum_insert hat, Finset.card_insert_of_notMem hat, Nat.add_sub_cancel]
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · simp
    · obtain ⟨m, hm⟩ : ∃ m, t.card = m + 1 :=
        ⟨t.card - 1, (Nat.succ_pred_eq_of_pos hne.card_pos).symm⟩
      have ih' := ih het
      rw [hm, Nat.add_sub_cancel] at ih'
      have hprod : ∏ j ∈ t, e j ≤ (∑ i ∈ t, e i) ^ (m + 1) :=
        calc ∏ j ∈ t, e j ≤ ∏ _j ∈ t, ∑ i ∈ t, e i :=
              Finset.prod_le_prod₀ (fun i hi => (het i hi).le)
                (fun i hi => Finset.single_le_sum (fun j hj => (het j hj).le) hi)
          _ = (∑ i ∈ t, e i) ^ (m + 1) := by rw [Finset.prod_const, hm]
      rw [hm]
      calc ∏ j ∈ t, e j + e a * ∑ i ∈ t, (e i)⁻¹ * ∏ j ∈ t, e j
          ≤ (∑ i ∈ t, e i) ^ (m + 1) + e a * (∑ i ∈ t, e i) ^ m :=
            add_le_add hprod (mul_le_mul_of_nonneg_left ih' hea.le)
        _ = (∑ i ∈ t, e i) ^ m * (e a + ∑ i ∈ t, e i) := by ring
        _ ≤ (e a + ∑ i ∈ t, e i) ^ m * (e a + ∑ i ∈ t, e i) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ (by linarith) m) (by linarith)
        _ = (e a + ∑ i ∈ t, e i) ^ (m + 1) := by ring

/-- Cauchy–Schwarz for the trace of a Hermitian matrix: `(tr T)² ≤ n tr (T T)`. -/
theorem sq_trace_re_le_card_mul_trace_mul_self {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : T.IsHermitian) : (T.trace.re) ^ 2 ≤ (n : ℝ) * (T * T).trace.re := by
  have h1 : T.trace.re = ∑ i, (T i i).re := by
    simp [Matrix.trace]
  have h2 : (T * T).trace.re = ∑ i, ∑ j, Complex.normSq (T i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hT.apply j i, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have h3 : ∑ i, (T i i).re ^ 2 ≤ ∑ i, ∑ j, Complex.normSq (T i j) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiag : (T i i).re ^ 2 ≤ Complex.normSq (T i i) := by
      rw [Complex.normSq_apply]
      nlinarith [mul_self_nonneg (T i i).im]
    exact hdiag.trans
      (Finset.single_le_sum (f := fun j => Complex.normSq (T i j))
        (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
  have h4 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => (T i i).re)
  rw [h1, h2]
  calc (∑ i, (T i i).re) ^ 2 ≤ (n : ℝ) * ∑ i, (T i i).re ^ 2 := by
        simpa using h4
    _ ≤ (n : ℝ) * ∑ i, ∑ j, Complex.normSq (T i j) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)

/-! ## Spectral sums of a positive definite matrix -/

/-- The trace of the inverse of a unitarily diagonalized matrix with positive eigenvalues. -/
theorem trace_inv_of_spectral {n : ℕ} {M U : Matrix (Fin n) (Fin n) ℂ} {e : Fin n → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1) (hpos : ∀ i, 0 < e i)
    (hspec : M = U * diagonal (fun i => (e i : ℂ)) * star U) :
    (M⁻¹).trace.re = ∑ i, (e i)⁻¹ := by
  subst hspec
  have hDD : diagonal (fun i => (e i : ℂ)) * diagonal (fun i => ((e i : ℂ))⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos i).ne')
  have hinv : (U * diagonal (fun i => (e i : ℂ)) * star U)⁻¹ =
      U * diagonal (fun i => ((e i : ℂ))⁻¹) * star U := by
    refine Matrix.inv_eq_right_inv ?_
    calc U * diagonal (fun i => (e i : ℂ)) * star U *
          (U * diagonal (fun i => ((e i : ℂ))⁻¹) * star U)
        = U * (diagonal (fun i => (e i : ℂ)) * (star U * U) *
            diagonal (fun i => ((e i : ℂ))⁻¹)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hDD, Matrix.mul_one, hUU']
  rw [hinv, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_inv, Complex.ofReal_re]

/-- Eigenvalue form of the determinant, the trace and the trace of the inverse of a positive
definite matrix. -/
theorem posDef_spectral_sums {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    ∃ e : Fin n → ℝ, (∀ i, 0 < e i) ∧ M.det = ((∏ i, e i : ℝ) : ℂ) ∧
      M.trace.re = ∑ i, e i ∧ (M⁻¹).trace.re = ∑ i, (e i)⁻¹ := by
  have hpos : ∀ i, 0 < hM.1.eigenvalues i := hM.eigenvalues_pos
  refine ⟨hM.1.eigenvalues, hpos, ?_, ?_, ?_⟩
  · rw [hM.1.det_eq_prod_eigenvalues, Complex.ofReal_prod]
    rfl
  · rw [hM.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  · refine trace_inv_of_spectral
      (U := (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ))
      (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _) hpos ?_
    have h := hM.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

/-- The determinant of a positive definite matrix is a positive real number. -/
theorem posDef_det_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    M.det = (M.det.re : ℂ) ∧ 0 < M.det.re := by
  obtain ⟨e, hpos, hdet, -, -⟩ := posDef_spectral_sums hM
  rw [hdet, Complex.ofReal_re]
  exact ⟨rfl, Finset.prod_pos fun i _ => hpos i⟩

/-- Arithmetic–geometric mean inequality for a positive definite matrix. -/
theorem posDef_card_mul_det_rpow_le_trace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) : (n : ℝ) * (M.det.re) ^ ((n : ℝ)⁻¹) ≤ M.trace.re := by
  obtain ⟨e, hpos, hdet, htr, -⟩ := posDef_spectral_sums hM
  rw [hdet, htr, Complex.ofReal_re]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n => (1 : ℝ)) e
      (fun _ _ => zero_le_one) (by simpa using hn') (fun i _ => (hpos i).le)
    simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    rw [le_div_iff₀ hn'] at h
    linarith

/-- The trace of the inverse of a positive definite matrix. -/
theorem posDef_trace_inv_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    (M⁻¹).trace.re ≤ (M.trace.re) ^ (n - 1) * (M.det.re)⁻¹ := by
  obtain ⟨e, hpos, hdet, htr, hinv⟩ := posDef_spectral_sums hM
  rw [hdet, htr, hinv, Complex.ofReal_re]
  have hprod : 0 < ∏ i, e i := Finset.prod_pos fun i _ => hpos i
  have h := sum_inv_mul_prod_le_sum_pow Finset.univ e (fun i _ => hpos i)
  rw [Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul] at h
  rw [le_mul_inv_iff₀ hprod]
  exact h

/-! ## Reduction of a pair to one matrix -/

/-- A unitarily diagonalized matrix with positive eigenvalues is `P Pᴴ`. -/
theorem exists_mul_conjTranspose_of_spectral {n : ℕ} {N U : Matrix (Fin n) (Fin n) ℂ}
    {e : Fin n → ℝ} (hpos : ∀ i, 0 < e i)
    (hspec : N = U * diagonal (fun i => (e i : ℂ)) * star U) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, N = P * Pᴴ := by
  refine ⟨U * diagonal (fun i => ((Real.sqrt (e i) : ℝ) : ℂ)), ?_⟩
  have hstar : star (fun i => ((Real.sqrt (e i) : ℝ) : ℂ)) =
      fun i => ((Real.sqrt (e i) : ℝ) : ℂ) := by
    funext i
    simp
  have hsq : (fun i => ((Real.sqrt (e i) : ℝ) : ℂ) * ((Real.sqrt (e i) : ℝ) : ℂ)) =
      fun i => (e i : ℂ) := by
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpos i).le]
  rw [conjTranspose_mul, diagonal_conjTranspose, hspec, star_eq_conjTranspose, hstar]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal, hsq]

/-- A positive definite matrix is `P Pᴴ` for an invertible `P`. -/
theorem posDef_exists_mul_conjTranspose {n : ℕ} {N : Matrix (Fin n) (Fin n) ℂ}
    (hN : N.PosDef) : ∃ P : Matrix (Fin n) (Fin n) ℂ, N = P * Pᴴ ∧ IsUnit P.det := by
  obtain ⟨P, hP⟩ := exists_mul_conjTranspose_of_spectral (N := N)
    (U := (hN.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) hN.eigenvalues_pos
    (by
      have h := hN.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      exact h)
  refine ⟨P, hP, ?_⟩
  have hdet : N.det ≠ 0 := by
    rw [(posDef_det_eq hN).1]
    exact Complex.ofReal_ne_zero.mpr (posDef_det_eq hN).2.ne'
  rw [hP, det_mul] at hdet
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet)

/-- The real part of a quotient of two real complex numbers. -/
theorem re_ofReal_mul_inv (b a : ℝ) : ((b : ℂ) * (a : ℂ)⁻¹).re = b / a := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]

/-- Contract 2: trace and determinant inequalities for positive definite Hermitian matrices. -/
theorem hermitian_trace_det : HermitianTraceDetContract := by
  intro n A B S hA hB hS
  obtain ⟨P, hPP, hPdet⟩ := posDef_exists_mul_conjTranspose hA.inv
  have hinj : Function.Injective P.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det P).mpr hPdet)
  have hM : (Pᴴ * B * P).PosDef := hB.conjTranspose_mul_mul_same hinj
  have hT : (Pᴴ * S * P).IsHermitian := isHermitian_conjTranspose_mul_mul P hS
  obtain ⟨hAeq, hApos⟩ := posDef_det_eq hA
  obtain ⟨hBeq, hBpos⟩ := posDef_det_eq hB
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
    rw [hAeq]
    exact Complex.ofReal_ne_zero.mpr hApos.ne')
  have htrB : (A⁻¹ * B).trace = (Pᴴ * B * P).trace := by
    rw [hPP]
    exact (Matrix.trace_mul_cycle Pᴴ B P).symm
  have htrS : (A⁻¹ * S).trace = (Pᴴ * S * P).trace := by
    rw [hPP]
    exact (Matrix.trace_mul_cycle Pᴴ S P).symm
  have htrSS : (A⁻¹ * S * A⁻¹ * S).trace = (Pᴴ * S * P * (Pᴴ * S * P)).trace := by
    rw [hPP, show P * Pᴴ * S * (P * Pᴴ) * S = P * (Pᴴ * S * P * Pᴴ * S) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hdetM : (Pᴴ * B * P).det.re = B.det.re / A.det.re := by
    have h1 : (Pᴴ * B * P).det = B.det * (A.det)⁻¹ := by
      rw [det_mul, det_mul, mul_comm (Pᴴ.det) (B.det), mul_assoc, mul_comm (Pᴴ.det) (P.det),
        ← det_mul, ← hPP, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have h2 := re_ofReal_mul_inv B.det.re A.det.re
    rw [← hBeq, ← hAeq] at h2
    rw [h1, h2]
  have htrInv : ((Pᴴ * B * P)⁻¹).trace = (B⁻¹ * A).trace := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.trace_mul_comm, Matrix.mul_assoc,
      ← Matrix.mul_inv_rev, ← hPP, Matrix.nonsing_inv_nonsing_inv A hAunit]
  refine ⟨?_, ?_, ?_⟩
  · have h := posDef_card_mul_det_rpow_le_trace hM
    rw [hdetM, ← htrB] at h
    exact h
  · have h := sq_trace_re_le_card_mul_trace_mul_self _ hT
    rw [← htrS, ← htrSS] at h
    exact h
  · have h := posDef_trace_inv_le hM
    rw [htrInv, hdetM, ← htrB, inv_div] at h
    exact h

end FCapacityCanonicalApproximation

namespace FCapacityNineConsumers

open FCapacityCanonicalApproximation

/-! ## Contract 2 at a noncommuting pair -/

/-- `0 < 1` in `ℂ`. -/
theorem complex_zero_lt_one : (0 : ℂ) < 1 := by
  rw [Complex.lt_def]
  simp

/-- `0 < 3` in `ℂ`. -/
theorem complex_zero_lt_three : (0 : ℂ) < 3 := by
  rw [Complex.lt_def]
  simp

/-- The row `(1, 1)`. -/
def hermRow : Matrix (Fin 1) (Fin 2) ℂ := !![1, 1]

/-- `hermA` is the identity plus a positive semidefinite matrix. -/
theorem hermA_eq : hermA = 1 + hermRowᴴ * hermRow := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermA, hermRow, Matrix.mul_apply] <;> norm_num

/-- `hermA` is positive definite. -/
theorem hermA_posDef : hermA.PosDef := by
  rw [hermA_eq]
  exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)

/-- `hermB` is diagonal. -/
theorem hermB_eq : hermB = diagonal ![1, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermB]

/-- `hermB` is positive definite. -/
theorem hermB_posDef : hermB.PosDef := by
  rw [hermB_eq]
  refine Matrix.PosDef.diagonal fun i => ?_
  fin_cases i
  · exact complex_zero_lt_one
  · exact complex_zero_lt_three

/-- The pair does not commute. -/
theorem hermA_mul_hermB_ne : hermA * hermB ≠ hermB * hermA := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [hermA, hermB, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- The hypotheses of contract 2 at the noncommuting pair. -/
theorem hermitian_data_hypotheses : HermitianDataHypotheses :=
  ⟨hermA_posDef, hermB_posDef, hermB_posDef.1, hermA_mul_hermB_ne⟩

/-- The literal consumer of contract 2 is the contract applied to the data. -/
theorem hermitian_literal_consumer : HermitianLiteralConsumer :=
  fun h d => h 2 hermA hermB hermB d.1 d.2.1 d.2.2.1

/-- The determinant of `hermA`. -/
theorem hermA_det : hermA.det = 3 := by
  rw [hermA, Matrix.det_fin_two_of]
  norm_num

/-- The determinant of `hermB`. -/
theorem hermB_det : hermB.det = 3 := by
  rw [hermB, Matrix.det_fin_two_of]
  norm_num

/-- The inverse of `hermA`. -/
theorem hermA_inv : hermA⁻¹ = !![2 / 3, -1 / 3; -1 / 3, 2 / 3] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermA, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The inverse of `hermB`. -/
theorem hermB_inv : hermB⁻¹ = !![1, 0; 0, 1 / 3] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermB, Matrix.mul_apply, Fin.sum_univ_two]

/-- The product `hermA⁻¹ * hermB`. -/
theorem hermA_inv_mul_hermB : hermA⁻¹ * hermB = !![2 / 3, -1; -1 / 3, 2] := by
  rw [hermA_inv, hermB]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The product `hermB⁻¹ * hermA`. -/
theorem hermB_inv_mul_hermA : hermB⁻¹ * hermA = !![2, 1; 1 / 3, 2 / 3] := by
  rw [hermB_inv, hermA]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- The numeric values at the noncommuting pair. -/
theorem hermitian_numeric_evaluation : HermitianNumericEvaluation := by
  have h1 : (hermA⁻¹ * hermB).trace = ((8 / 3 : ℝ) : ℂ) := by
    rw [hermA_inv_mul_hermB, Matrix.trace_fin_two_of]
    push_cast
    norm_num
  have h2 : (hermA⁻¹ * hermB * hermA⁻¹ * hermB).trace = ((46 / 9 : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc (hermA⁻¹ * hermB), hermA_inv_mul_hermB, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    norm_num
  have h3 : (hermB⁻¹ * hermA).trace = ((8 / 3 : ℝ) : ℂ) := by
    rw [hermB_inv_mul_hermA, Matrix.trace_fin_two_of]
    push_cast
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hermA_det, hermB_det]
    simp
  · rw [hermA_det, hermB_det]
    simp
  · rw [h1, Complex.ofReal_re]
  · rw [h2, Complex.ofReal_re]
  · rw [h3, Complex.ofReal_re]

/-- The matrix facts behind the earlier numeric consumer. -/
theorem hermitian_noncommuting_data : HermitianNoncommutingData := by
  unfold HermitianNoncommutingData
  exact ⟨hermA_posDef, hermB_posDef, hermB_posDef.1, hermA_mul_hermB_ne,
    hermitian_numeric_evaluation.1, hermitian_numeric_evaluation.2.2.1,
    hermitian_numeric_evaluation.2.2.2.1, hermitian_numeric_evaluation.2.2.2.2⟩

/-- The earlier numeric form of the consumer of contract 2, obtained from the contract. -/
theorem hermitian_noncommuting_consumer : HermitianNoncommutingConsumer := by
  intro h
  have hc := hermitian_literal_consumer h hermitian_data_hypotheses
  obtain ⟨e1, e2, e3, e4, e5⟩ := hermitian_numeric_evaluation
  unfold HermitianLiteralConclusion at hc
  rw [e1, e2, e3, e4, e5] at hc
  exact_mod_cast hc

end FCapacityNineConsumers

end

/-! ## Part 7: Proof of contracts 1 and 6, with their consumers -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential

namespace FCapacityCanonicalApproximation

/-- At a local maximum of a `C²` function on a real normed space the second derivative is
nonpositive on the diagonal. -/
theorem fderiv_fderiv_apply_self_nonpos_of_isLocalMax {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {y₀ : E} (hmax : IsLocalMax f y₀)
    (hC2 : ContDiffAt ℝ 2 f y₀) (v : E) : (fderiv ℝ (fderiv ℝ f) y₀ v) v ≤ 0 := by
  set φ : ℝ → E := fun t => y₀ + t • v with hφ_def
  set g : ℝ → ℝ := fun t => f (φ t) with hg_def
  have hφ_smooth : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφ_zero : φ 0 = y₀ := by simp [hφ_def]
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hg_cont : ContinuousAt g 0 := by
    have hf0 : ContinuousAt f (φ 0) := by
      rw [hφ_zero]
      exact hC2.continuousAt
    exact hf0.comp hφ_cont.continuousAt
  have hg_max : IsLocalMax g 0 := by
    have ht : Tendsto φ (𝓝 0) (𝓝 y₀) := by
      rw [← hφ_zero]
      exact hφ_cont.continuousAt
    have h_pre : ∀ᶠ t in 𝓝 (0 : ℝ), f (φ t) ≤ f y₀ := ht hmax
    have hg0 : g 0 = f y₀ := by
      change f (φ 0) = f y₀
      rw [hφ_zero]
    change ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0
    rw [hg0]
    exact h_pre
  have h_g_2nd : deriv (deriv g) 0 ≤ 0 := hg_max.deriv_deriv_nonpos hg_cont
  obtain ⟨w, hw_nhd, hw_C2⟩ := hC2.contDiffOn (n := 2) le_rfl
    (by intro h; exfalso; revert h; decide)
  have hw_open : interior w ∈ 𝓝 y₀ := interior_mem_nhds.mpr hw_nhd
  have hf_C1 : ContDiffOn ℝ 1 f (interior w) :=
    (hw_C2.of_le (by norm_num)).mono interior_subset
  have hf_diff_w : DifferentiableOn ℝ f (interior w) := hf_C1.differentiableOn (by norm_num)
  have hφ_in_int_w : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ∈ interior w := by
    rw [← hφ_zero] at hw_open
    exact hφ_cont.continuousAt.preimage_mem_nhds hw_open
  have hf_diff_near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (φ t) := by
    filter_upwards [hφ_in_int_w] with t ht
    exact (hf_diff_w (φ t) ht).differentiableAt (isOpen_interior.mem_nhds ht)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ v t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    exact h1.const_add y₀
  have h_deriv_g_eq : ∀ᶠ t in 𝓝 (0 : ℝ), deriv g t = fderiv ℝ f (φ t) v := by
    filter_upwards [hf_diff_near] with t hf_diff
    exact (hf_diff.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)).deriv
  have h_deriv_deriv_g_eq : deriv (deriv g) 0 = deriv (fun t : ℝ => fderiv ℝ f (φ t) v) 0 :=
    Filter.EventuallyEq.deriv_eq h_deriv_g_eq
  have h_chain : HasDerivAt (fun t : ℝ => fderiv ℝ f (φ t) v)
      ((fderiv ℝ (fderiv ℝ f) y₀ v) v) 0 := by
    have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ f) y₀ := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) y₀ := hC2.fderiv_right (m := 1) (by norm_num)
      exact h1.differentiableAt one_ne_zero
    have h_inner : HasDerivAt ((fderiv ℝ f) ∘ φ) ((fderiv ℝ (fderiv ℝ f) y₀) v) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (hl := hfderiv_diff.hasFDerivAt)
        (hf := hφ_deriv 0) (hy := hφ_zero.symm)
    exact HasFDerivAt.comp_hasDerivAt (l := ContinuousLinearMap.apply ℝ ℝ v) (0 : ℝ)
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt h_inner
  rw [h_deriv_deriv_g_eq, h_chain.deriv] at h_g_2nd
  exact h_g_2nd

/-- Contract 1: on the flat model the complex Hessian is seminegative at a local maximum. -/
theorem flat_ddC_nonpos_of_isLocalMax : FlatDdcAtLocalMaxContract := by
  intro n φ x hC2 hmax v
  rw [ddC_complex_diagonal]
  have h1 := fderiv_fderiv_apply_self_nonpos_of_isLocalMax hmax hC2 v
  have h2 := fderiv_fderiv_apply_self_nonpos_of_isLocalMax hmax hC2 (complexJ n v)
  linarith

universe uE uN

/-- A holomorphic chart of a complex manifold, read in the model `Model n` through a complex
linear identification, is a standard chart for the canonical complex structure. -/
theorem exists_isStandardChartFor_canonicalRealTangentJ
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (x : N) :
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∃ e : OpenPartialHomeomorph N (Model n), x ∈ e.source ∧
      IsStandardChartFor (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) n e := by
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  have hfin : Module.finrank ℂ E = Module.finrank ℂ (Model n) := by
    rw [hn]
    simp
  let L : E ≃L[ℂ] Model n := ContinuousLinearEquiv.ofFinrankEq hfin
  let Lr : E →L[ℝ] Model n := (L : E →L[ℂ] Model n).restrictScalars ℝ
  let Ls : Model n →L[ℝ] E := (L.symm : Model n →L[ℂ] E).restrictScalars ℝ
  have hc : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ N :=
    IsManifold.chart_mem_maximalAtlas x
  have hcr : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N :=
    ComplexManifold.maximalAtlas_real hc
  have hLr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Model n) ∞ Lr := Lr.contDiff.contMDiff
  have hLs : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ Ls := Ls.contDiff.contMDiff
  refine ⟨(chartAt E x).trans L.toHomeomorph.toOpenPartialHomeomorph, ?_, ?_, ?_, ?_⟩
  · simp
  · have h := hLr.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hcr)
    exact h.mono fun z hz => hz.1
  · have h := (contMDiffOn_symm_of_mem_maximalAtlas hcr).comp hLs.contMDiffOn
      (s := L '' (chartAt E x).target) (by
        rintro _ ⟨z, hz, rfl⟩
        simpa [Ls] using hz)
    refine h.congr_mono (fun z _ => rfl) ?_
    intro z hz
    simp only [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      Set.univ_inter, Set.mem_preimage] at hz
    exact ⟨L.symm z, hz, by simp⟩
  · intro y hy v
    have hy' : y ∈ (chartAt E x).source := hy.1
    have hcy : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y :=
      ((contMDiffOn_of_mem_maximalAtlas hcr).contMDiffAt
        ((chartAt E x).open_source.mem_nhds hy')).mdifferentiableAt (by simp)
    have hLy : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Model n) Lr (chartAt E x y) :=
      hLr.mdifferentiableAt (by simp)
    have hcomp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n)
        ((chartAt E x).trans L.toHomeomorph.toOpenPartialHomeomorph) y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) Lr (chartAt E x y)).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y) := mfderiv_comp y hLy hcy
    have hLd : ∀ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) Lr (chartAt E x y) w = L w := by
      intro w
      rw [mfderiv_eq_fderiv, Lr.fderiv]
      rfl
    have hJ := ComplexManifold.chartDerivative_canonicalRealTangentJ hc hy' v
    rw [hcomp]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) Lr (chartAt E x y)
        (ComplexManifold.chartDerivative (chartAt E x) y
          (ComplexManifold.canonicalRealTangentJ y v)) =
      complexJ n (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model n) Lr (chartAt E x y)
        (ComplexManifold.chartDerivative (chartAt E x) y v))
    rw [hJ, hLd, hLd, L.map_smul]
    rfl

/-- Contract 6: on a complex manifold the complex Hessian is seminegative at a local
maximum. -/
theorem manifoldDdc_nonpos_of_isLocalMax : ManifoldDdcAtLocalMaxContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ J f hf x hmax v
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  obtain ⟨e, hx, he⟩ := exists_isStandardChartFor_canonicalRealTangentJ (E := E) (N := N) rfl x
  rw [manifoldDdc_apply_of_isStandardChartFor J he hf hx, he.2.2 x hx v]
  refine flat_ddC_nonpos_of_isLocalMax _ (f ∘ e.symm) (e x) ?_ ?_ _
  · exact ((he.contDiffOn_comp_symm hf).contDiffAt
      (e.open_target.mem_nhds (e.map_source hx))).of_le (by norm_cast)
  · have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have h := e.continuousAt_symm (e.map_source hx)
      rwa [ContinuousAt, e.left_inv hx] at h
    have h : ∀ᶠ y in 𝓝 (e x), f (e.symm y) ≤ f x := ht.eventually hmax
    have hxe : (f ∘ e.symm) (e x) = f x := by simp [e.left_inv hx]
    change ∀ᶠ y in 𝓝 (e x), (f ∘ e.symm) y ≤ (f ∘ e.symm) (e x)
    rw [hxe]
    exact h

end FCapacityCanonicalApproximation

namespace FCapacityNineConsumers

open FCapacityCanonicalApproximation

/-- Consumer of contract 1 at the strict maximum of `z ↦ -‖z‖²`. -/
theorem flat_norm_square_consumer : FlatNormSquareConsumer := by
  intro h n v
  refine h n (fun z : Model n => -‖z‖ ^ 2) 0 ?_ ?_ v
  · exact ((contDiff_norm_sq ℝ).neg).contDiffAt
  · refine Filter.Eventually.of_forall fun z => ?_
    simp

/-- Consumer of contract 6 on the model `Model n` as a complex manifold over itself. -/
theorem manifold_norm_square_consumer : ManifoldNormSquareConsumer := by
  intro h n J hf v
  refine h (Model n) (Model n) (fun z : Model n => -‖z‖ ^ 2) hf 0 ?_ v
  refine Filter.Eventually.of_forall fun z => ?_
  simp

end FCapacityNineConsumers

end

/-! ## Part 8: Proof of contract 7, with its consumer -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential

namespace FCapacityCanonicalApproximation

/-- At a maximum over `[a, b]` attained at `τ > a`, a derivative within `[a, b]` is
nonnegative. -/
theorem hasDerivWithinAt_nonneg_of_isMaxOn_Icc {g : ℝ → ℝ} {a b τ d : ℝ} (haτ : a < τ)
    (hτb : τ ≤ b) (hmax : IsMaxOn g (Icc a b) τ) (hd : HasDerivWithinAt g d (Icc a b) τ) :
    0 ≤ d := by
  have hdir : a - τ ∈ posTangentConeAt (Icc a b) τ := by
    refine sub_mem_posTangentConeAt_of_segment_subset ?_
    rw [segment_symm, segment_eq_Icc haτ.le]
    exact Icc_subset_Icc le_rfl hτb
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hdir
  have h' : (a - τ) * d ≤ 0 := by simpa using h
  nlinarith

universe uE uN

/-- Contract 7: complex first contact on a compact complex manifold. -/
theorem complex_first_contact : ComplexFirstContactContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _ J f hf Df a b hab hcont hderiv hex
  obtain ⟨τ', hτ', x', hx'⟩ := hex
  have hK : IsCompact (Icc a b ×ˢ (univ : Set N)) := isCompact_Icc.prod isCompact_univ
  have hne : (Icc a b ×ˢ (univ : Set N)).Nonempty := ⟨(τ', x'), hτ', mem_univ _⟩
  obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn hne hcont
  have hmaxall : ∀ s ∈ Icc a b, ∀ y : N, f s y ≤ f p.1 p.2 := fun s hs y =>
    hpmax (show (s, y) ∈ Icc a b ×ˢ (univ : Set N) from ⟨hs, mem_univ _⟩)
  have hτa : a < p.1 := by
    rcases eq_or_lt_of_le hp.1.1 with h | h
    · exfalso
      have h1 : f τ' x' ≤ f p.1 p.2 := hmaxall τ' hτ' x'
      have h2 : f a p.2 < f τ' x' := hx' p.2
      rw [← h] at h1
      exact absurd h1 (not_le.mpr h2)
    · exact h
  have hτ : p.1 ∈ Ioc a b := ⟨hτa, hp.1.2⟩
  refine ⟨p.1, hτ, p.2, hmaxall, ?_, ?_⟩
  · refine hasDerivWithinAt_nonneg_of_isMaxOn_Icc hτa hp.1.2 ?_ (hderiv p.1 hτ p.2)
    intro s hs
    exact hmaxall s hs p.2
  · have hloc : IsLocalMax (f p.1) p.2 :=
      Filter.Eventually.of_forall fun y => hmaxall p.1 hp.1 y
    exact manifoldDdc_nonpos_of_isLocalMax E N (f p.1) (hf p.1) p.2 hloc

end FCapacityCanonicalApproximation

namespace FCapacityNineConsumers

open FCapacityCanonicalApproximation

/-- Consumer of contract 7 on the torus with the time-dependent function `f τ x = τ` on
`[0, 1]`. -/
theorem torus_first_contact_consumer : TorusFirstContactConsumer := by
  intro h htop hp hm
  have hcs : CompactSpace SquareTorus := htop.1
  obtain ⟨x₀⟩ := htop.2.2
  let _ : ChartedSpace ℂ SquareTorus := squareTorusChartedSpace hp
  have hm' : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := hm
  have key := h ℂ SquareTorus (fun τ _ => τ) (fun _ => contMDiff_const) (fun _ _ => 1) 0 1
    zero_lt_one continuous_fst.continuousOn
    (fun τ _ _ => (hasDerivAt_id τ).hasDerivWithinAt)
    ⟨1, ⟨zero_le_one, le_rfl⟩, x₀, fun _ => zero_lt_one⟩
  obtain ⟨τ, hτ, x, hmax, -, -⟩ := key
  exact ⟨τ, hτ, fun s hs => hmax s hs x⟩

end FCapacityNineConsumers


end

/-! ## Part 9: Proof of the four function correspondences -/

noncomputable section

open Set Filter Matrix
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential

namespace FCapacityCanonicalApproximation

/-! ## The twisted bilinear form of an alternating two-form -/

/-- Updating the second entry of a pair. -/
theorem update_pair_one {V : Type*} (v w z : V) :
    Function.update ![v, w] (1 : Fin 2) z = ![v, z] := by
  ext i
  fin_cases i <;> simp

/-- Updating the first entry of a pair. -/
theorem update_pair_zero {V : Type*} (v w z : V) :
    Function.update ![v, w] (0 : Fin 2) z = ![z, w] := by
  ext i
  fin_cases i <;> simp

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The bilinear form `(v, w) ↦ a (v, j w)` of an alternating two-form `a` and an
endomorphism `j`. -/
def twistedForm (a : V [⋀^Fin 2]→L[ℝ] ℝ) (j : V →L[ℝ] V) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun v w => a ![v, j w])
    (fun v₁ v₂ w => by
      have h := a.map_update_add ![v₁, j w] 0 v₁ v₂
      simpa [update_pair_zero] using h)
    (fun c v w => by
      have h := a.map_update_smul ![v, j w] 0 c v
      simpa [update_pair_zero] using h)
    (fun v w₁ w₂ => by
      have h := a.map_update_add ![v, j w₁] 1 (j w₁) (j w₂)
      simpa [update_pair_one] using h)
    (fun c v w => by
      have h := a.map_update_smul ![v, j w] 1 c (j w)
      simpa [update_pair_one] using h)

/-- Evaluation of the twisted form. -/
@[simp] theorem twistedForm_apply (a : V [⋀^Fin 2]→L[ℝ] ℝ) (j : V →L[ℝ] V) (v w : V) :
    twistedForm a j v w = a ![v, j w] := rfl

/-- An alternating two-form is skew. -/
theorem alternating_pair_skew (a : V [⋀^Fin 2]→L[ℝ] ℝ) (v w : V) :
    a ![v, w] = -a ![w, v] := by
  have hdiag (u : V) : a ![u, u] = 0 :=
    a.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
  have h1 := a.map_update_add ![v, v + w] 0 v w
  have h2 := a.map_update_add ![v, v] 1 v w
  have h3 := a.map_update_add ![w, w] 1 v w
  simp only [update_pair_zero, update_pair_one] at h1 h2 h3
  rw [hdiag (v + w), h2, h3, hdiag v, hdiag w] at h1
  linarith

/-- For a `j`-invariant two-form with `j² = -1` the twisted form is symmetric. -/
theorem twistedForm_symm (a : V [⋀^Fin 2]→L[ℝ] ℝ) (j : V →L[ℝ] V)
    (hj : ∀ v, j (j v) = -v) (hinv : ∀ v w, a ![j v, j w] = a ![v, w]) (v w : V) :
    twistedForm a j v w = twistedForm a j w v := by
  simp only [twistedForm_apply]
  have h := hinv v (j w)
  rw [hj w] at h
  have hneg : a ![j v, -w] = -a ![j v, w] := by
    have h' := a.map_update_smul ![j v, w] 1 (-1 : ℝ) w
    simpa [update_pair_one] using h'
  rw [hneg] at h
  rw [alternating_pair_skew a w (j v)]
  linarith

/-! ## Gram matrices of the twisted form -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of the twisted form in a basis. -/
def gram (b : Module.Basis ι ℝ V) (a : V [⋀^Fin 2]→L[ℝ] ℝ) (j : V →L[ℝ] V) : Matrix ι ι ℝ :=
  LinearMap.BilinForm.toMatrix b (twistedForm a j)

/-- Entries of the Gram matrix. -/
theorem gram_apply (b : Module.Basis ι ℝ V) (a : V [⋀^Fin 2]→L[ℝ] ℝ) (j : V →L[ℝ] V)
    (i k : ι) : gram b a j i k = a ![b i, j (b k)] := by
  simp [gram]

/-- The quadratic form of the Gram matrix. -/
theorem dotProduct_gram_mulVec (b : Module.Basis ι ℝ V) (a : V [⋀^Fin 2]→L[ℝ] ℝ)
    (j : V →L[ℝ] V) (c : ι → ℝ) :
    c ⬝ᵥ (gram b a j *ᵥ c) = a ![b.equivFun.symm c, j (b.equivFun.symm c)] := by
  rw [gram, LinearMap.BilinForm.dotProduct_toMatrix_mulVec, twistedForm_apply]

/-- The Gram matrix of a `j`-invariant form is symmetric. -/
theorem gram_isHermitian (b : Module.Basis ι ℝ V) (a : V [⋀^Fin 2]→L[ℝ] ℝ) (j : V →L[ℝ] V)
    (hj : ∀ v, j (j v) = -v) (hinv : ∀ v w, a ![j v, j w] = a ![v, w]) :
    (gram b a j).IsHermitian := by
  ext i k
  have h := twistedForm_symm a j hj hinv (b k) (b i)
  simpa [gram_apply] using h

/-- The Gram matrix of a semipositive `j`-invariant form is positive semidefinite. -/
theorem gram_posSemidef (b : Module.Basis ι ℝ V) (a : V [⋀^Fin 2]→L[ℝ] ℝ) (j : V →L[ℝ] V)
    (hj : ∀ v, j (j v) = -v) (hinv : ∀ v w, a ![j v, j w] = a ![v, w])
    (hpos : ∀ v, 0 ≤ a ![v, j v]) : (gram b a j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gram_isHermitian b a j hj hinv) ?_
  intro c
  rw [star_trivial, dotProduct_gram_mulVec]
  exact hpos _

/-- The Gram matrix of a positive `j`-invariant form is positive definite. -/
theorem gram_posDef (b : Module.Basis ι ℝ V) (a : V [⋀^Fin 2]→L[ℝ] ℝ) (j : V →L[ℝ] V)
    (hj : ∀ v, j (j v) = -v) (hinv : ∀ v w, a ![j v, j w] = a ![v, w])
    (hpos : ∀ v, v ≠ 0 → 0 < a ![v, j v]) : (gram b a j).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian b a j hj hinv) ?_
  intro c hc
  rw [star_trivial, dotProduct_gram_mulVec]
  exact hpos _ ((LinearEquiv.map_ne_zero_iff _).mpr hc)

/-- Change of basis for the determinant of the Gram matrix. -/
theorem gram_det_basis (b c : Module.Basis ι ℝ V) (a : V [⋀^Fin 2]→L[ℝ] ℝ) (j : V →L[ℝ] V) :
    (gram c a j).det = (b.toMatrix c).det ^ 2 * (gram b a j).det := by
  have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c (twistedForm a j)
  rw [gram, gram, ← h, det_mul, det_mul, det_transpose]
  ring

/-- The change of basis matrix is invertible. -/
theorem basis_toMatrix_det_ne_zero (b c : Module.Basis ι ℝ V) : (b.toMatrix c).det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det (Module.Basis.toMatrix_mul_toMatrix_flip b c)
  rw [det_mul, h0, zero_mul, det_one] at h
  exact zero_ne_one h

/-- The ratio of two Gram determinants does not depend on the basis. -/
theorem gram_det_ratio_basis (b c : Module.Basis ι ℝ V) (a₁ a₂ : V [⋀^Fin 2]→L[ℝ] ℝ)
    (j : V →L[ℝ] V) :
    (gram c a₁ j).det / (gram c a₂ j).det = (gram b a₁ j).det / (gram b a₂ j).det := by
  rw [gram_det_basis b c a₁, gram_det_basis b c a₂,
    mul_div_mul_left _ _ (pow_ne_zero 2 (basis_toMatrix_det_ne_zero b c))]

/-- The Gram matrix of a form raised by an endomorphism. -/
theorem gram_of_raised (b : Module.Basis ι ℝ V) (a₁ a₂ : V [⋀^Fin 2]→L[ℝ] ℝ) (j : V →L[ℝ] V)
    (A : V →ₗ[ℝ] V) (hA : ∀ v w, a₁ ![A v, j w] = a₂ ![v, j w]) :
    gram b a₂ j = (LinearMap.toMatrix b b A)ᵀ * gram b a₁ j := by
  have h : twistedForm a₂ j = (twistedForm a₁ j).compLeft A := by
    ext v w
    simp [hA v w]
  rw [gram, h, LinearMap.BilinForm.toMatrix_compLeft]
  rfl

/-- The trace of the inverse Gram matrix against a raised form is the trace of the
endomorphism. -/
theorem trace_inv_gram_mul_gram (b : Module.Basis ι ℝ V) (a₁ a₂ : V [⋀^Fin 2]→L[ℝ] ℝ)
    (j : V →L[ℝ] V) (A : V →ₗ[ℝ] V) (hA : ∀ v w, a₁ ![A v, j w] = a₂ ![v, j w])
    (hdet : IsUnit (gram b a₁ j).det) :
    ((gram b a₁ j)⁻¹ * gram b a₂ j).trace = LinearMap.trace ℝ V A := by
  rw [gram_of_raised b a₁ a₂ j A hA, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.trace_transpose,
    LinearMap.trace_eq_matrix_trace ℝ b A]

end Abstract

/-! ## Real symmetric matrices -/

section RealMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral decomposition of a real symmetric matrix with plain data. -/
theorem real_spectral {G : Matrix ι ι ℝ} (hG : G.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, star U * U = 1 ∧ U * star U = 1 ∧
      G = U * diagonal hG.eigenvalues * star U := by
  refine ⟨(hG.eigenvectorUnitary : Matrix ι ι ℝ), Unitary.coe_star_mul_self _,
    Unitary.coe_mul_star_self _, ?_⟩
  have h := hG.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa using h

/-- The determinant of a unitary conjugate. -/
theorem det_conj_of_unitary {U D : Matrix ι ι ℝ} (hUU' : U * star U = 1) :
    (U * D * star U).det = D.det := by
  have h1 : U.det * (star U).det = 1 := by rw [← det_mul, hUU', det_one]
  rw [det_mul, det_mul, mul_comm U.det, mul_assoc, h1, mul_one]

/-- A real positive definite matrix is `P Pᴴ` with `P` invertible. -/
theorem real_posDef_exists_factor {N : Matrix ι ι ℝ} (hN : N.PosDef) :
    ∃ P : Matrix ι ι ℝ, N = P * Pᴴ ∧ IsUnit P.det := by
  obtain ⟨U, -, -, hspec⟩ := real_spectral hN.1
  have hpos : ∀ i, 0 < hN.1.eigenvalues i := hN.eigenvalues_pos
  have hPP : N = U * diagonal (fun i => Real.sqrt (hN.1.eigenvalues i)) *
      (U * diagonal (fun i => Real.sqrt (hN.1.eigenvalues i)))ᴴ := by
    have hsq : (fun i => Real.sqrt (hN.1.eigenvalues i) * Real.sqrt (hN.1.eigenvalues i)) =
        hN.1.eigenvalues := by
      funext i
      exact Real.mul_self_sqrt (hpos i).le
    rw [conjTranspose_mul, diagonal_conjTranspose, star_trivial]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal, hsq,
      ← star_eq_conjTranspose]
    simpa only [Matrix.mul_assoc] using hspec
  refine ⟨_, hPP, ?_⟩
  have hdet : N.det ≠ 0 := hN.det_pos.ne'
  rw [hPP, det_mul] at hdet
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet)

/-- Reduction of a positive definite `G`: an invertible `P` with `G⁻¹ = P Pᴴ` and
`Pᴴ G P = 1`. -/
theorem real_posDef_reduce {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    ∃ P : Matrix ι ι ℝ, G⁻¹ = P * Pᴴ ∧ IsUnit P.det ∧ Pᴴ * G * P = 1 := by
  obtain ⟨P, hPP, hP⟩ := real_posDef_exists_factor hG.inv
  refine ⟨P, hPP, hP, ?_⟩
  have hGunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hPH : IsUnit Pᴴ.det := by
    rw [det_conjTranspose]
    exact hP.star
  have hG' : G = Pᴴ⁻¹ * P⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← hPP, Matrix.nonsing_inv_nonsing_inv G hGunit]
  rw [hG', Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.mul_one,
    Matrix.mul_nonsing_inv Pᴴ hPH]

/-- Trace of the reduced matrix. -/
theorem real_reduce_trace {G P : Matrix ι ι ℝ} (hPP : G⁻¹ = P * Pᴴ) (X : Matrix ι ι ℝ) :
    (Pᴴ * X * P).trace = (G⁻¹ * X).trace := by
  rw [hPP]
  exact Matrix.trace_mul_cycle Pᴴ X P

/-- Determinant of the reduced matrix. -/
theorem real_reduce_det {G P : Matrix ι ι ℝ} (hPP : G⁻¹ = P * Pᴴ) (X : Matrix ι ι ℝ) :
    (Pᴴ * X * P).det = X.det / G.det := by
  rw [det_mul, det_mul, mul_comm (Pᴴ.det) (X.det), mul_assoc, mul_comm (Pᴴ.det) (P.det),
    ← det_mul, ← hPP, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv]

/-- `tr (G⁻¹ Q) ≥ 0` for `G` positive definite and `Q` positive semidefinite. -/
theorem real_trace_inv_mul_nonneg {G Q : Matrix ι ι ℝ} (hG : G.PosDef) (hQ : Q.PosSemidef) :
    0 ≤ (G⁻¹ * Q).trace := by
  obtain ⟨P, hPP, -, -⟩ := real_posDef_reduce hG
  rw [← real_reduce_trace hPP Q]
  exact (hQ.conjTranspose_mul_mul_same P).trace_nonneg

/-- `det (1 + S) ≥ 1` for a positive semidefinite `S`. -/
theorem real_one_le_det_one_add {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    1 ≤ (1 + S).det := by
  obtain ⟨U, -, hUU', hspec⟩ := real_spectral hS.1
  have h1 : 1 + S = U * (1 + diagonal hS.1.eigenvalues) * star U := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU', ← hspec]
  have hdiag : (1 : Matrix ι ι ℝ) + diagonal hS.1.eigenvalues =
      diagonal (fun i => 1 + hS.1.eigenvalues i) := by
    rw [← diagonal_one, diagonal_add]
  rw [h1, det_conj_of_unitary hUU', hdiag, det_diagonal]
  calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
    _ ≤ ∏ i, (1 + hS.1.eigenvalues i) :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun i _ => by linarith [hS.eigenvalues_nonneg i])

/-- The determinant is monotone on positive definite matrices. -/
theorem real_det_le_det {G G' : Matrix ι ι ℝ} (hG : G.PosDef) (hd : (G' - G).PosSemidef) :
    G.det ≤ G'.det := by
  obtain ⟨P, hPP, -, hone⟩ := real_posDef_reduce hG
  have hS := hd.conjTranspose_mul_mul_same P
  have hsum : Pᴴ * G' * P = 1 + Pᴴ * (G' - G) * P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hone]
    abel
  have h := real_one_le_det_one_add hS
  rw [← hsum, real_reduce_det hPP G', le_div_iff₀ hG.det_pos, one_mul] at h
  exact h

/-- Arithmetic–geometric mean inequality for a pair of positive definite matrices. -/
theorem real_card_mul_det_rpow_le_trace {G G' : Matrix ι ι ℝ} (hG : G.PosDef)
    (hG' : G'.PosDef) :
    (Fintype.card ι : ℝ) * (G'.det / G.det) ^ ((Fintype.card ι : ℝ)⁻¹) ≤ (G⁻¹ * G').trace := by
  obtain ⟨P, hPP, hP, -⟩ := real_posDef_reduce hG
  have hinj : Function.Injective P.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det P).mpr hP)
  have hM : (Pᴴ * G' * P).PosDef := hG'.conjTranspose_mul_mul_same hinj
  have hdet : (Pᴴ * G' * P).det = ∏ i, hM.1.eigenvalues i := by
    rw [hM.1.det_eq_prod_eigenvalues]
    simp
  have htr : (Pᴴ * G' * P).trace = ∑ i, hM.1.eigenvalues i := by
    rw [hM.1.trace_eq_sum_eigenvalues]
    simp
  rw [← real_reduce_trace hPP G', ← real_reduce_det hPP G', hdet, htr]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hn
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp
  · have hn' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn
    have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι => (1 : ℝ)) hM.1.eigenvalues
      (fun _ _ => zero_le_one) (by simpa using hn') (fun i _ => (hM.eigenvalues_pos i).le)
    simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at h
    rw [le_div_iff₀ hn'] at h
    linarith

/-- `(c • G)⁻¹ = c⁻¹ • G⁻¹` for a nonzero real `c`. -/
theorem real_inv_smul {c : ℝ} (hc : c ≠ 0) (G : Matrix ι ι ℝ) : (c • G)⁻¹ = c⁻¹ • G⁻¹ := by
  by_cases h : IsUnit G.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv G h]
  · have h0 : G.det = 0 := by simpa [isUnit_iff_ne_zero] using h
    have h1 : ¬ IsUnit (c • G).det := by simp [h0]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h1, Matrix.nonsing_inv_apply_not_isUnit _ h,
      smul_zero]

end RealMatrix

/-- The arithmetic step from the real arithmetic–geometric mean inequality on `2n` eigenvalues
to its complex form with `n`. -/
theorem half_amgm {n m : ℕ} (hm : m = 2 * n) {D D' Dh T : ℝ} (hD : 0 < D) (hD' : 0 < D')
    (hDh : 0 < Dh) (ham : (m : ℝ) * (D' / D) ^ ((m : ℝ)⁻¹) ≤ T) :
    (n : ℝ) * (Real.sqrt (D' / Dh) / Real.sqrt (D / Dh)) ^ ((n : ℝ)⁻¹) ≤ T / 2 := by
  subst hm
  have hratio : Real.sqrt (D' / Dh) / Real.sqrt (D / Dh) = Real.sqrt (D' / D) := by
    rw [← Real.sqrt_div (div_nonneg hD'.le hDh.le), div_div_div_cancel_right₀ hDh.ne']
  have h2 : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by
    push_cast
    ring
  have hpow : Real.sqrt (D' / D) ^ ((n : ℝ)⁻¹) = (D' / D) ^ ((2 * (n : ℝ))⁻¹) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hD'.le hD.le)]
    congr 1
    rw [mul_inv]
    ring
  rw [h2] at ham
  rw [hratio, hpow]
  linarith

/-! ## The pointwise quantities as Gram matrices -/

section Bridge

universe uE uN

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
variable [IsManifold 𝓘(ℝ, E) ∞ N]

/-- `twistedGram` is the Gram matrix of the twisted form in the fixed real basis. -/
theorem twistedGram_eq_gram (γ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) :
    twistedGram γ x = gram (Module.finBasis ℝ E) (γ x)
      (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x) := by
  ext i k
  exact (gram_apply (Module.finBasis ℝ E) (γ x)
    (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x) i k).symm

/-- The Gram matrix of a positive real `(1,1)`-form is positive definite. -/
theorem twistedGram_posDef {γ : DifferentialForm 𝓘(ℝ, E) N 2} {x : N} (h11 : IsReal11 γ)
    (hpos : PosAt γ x) : (twistedGram γ x).PosDef := by
  rw [twistedGram_eq_gram]
  exact gram_posDef _ _ _ (ComplexManifold.canonicalRealTangentJ_sq x) (h11 x) hpos

/-- The Gram matrix of a semipositive real `(1,1)`-form is positive semidefinite. -/
theorem twistedGram_posSemidef {γ : DifferentialForm 𝓘(ℝ, E) N 2} {x : N} (h11 : IsReal11 γ)
    (hpos : SemiposAt γ x) : (twistedGram γ x).PosSemidef := by
  rw [twistedGram_eq_gram]
  exact gram_posSemidef _ _ _ (ComplexManifold.canonicalRealTangentJ_sq x) (h11 x) hpos

/-- The Gram matrix is additive in the form. -/
theorem twistedGram_add (γ₁ γ₂ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) :
    twistedGram (γ₁ + γ₂) x = twistedGram γ₁ x + twistedGram γ₂ x := by
  ext i k
  rfl

/-- The Gram matrix of a multiple. -/
theorem twistedGram_smul (c : ℝ) (γ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) :
    twistedGram (c • γ) x = c • twistedGram γ x := by
  ext i k
  rfl

/-- The Gram matrix of a difference. -/
theorem twistedGram_sub (γ₁ γ₂ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) :
    twistedGram (γ₁ - γ₂) x = twistedGram γ₁ x - twistedGram γ₂ x := by
  have h : γ₁ - γ₂ = γ₁ + (-1 : ℝ) • γ₂ := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, twistedGram_add, twistedGram_smul, neg_one_smul, sub_eq_add_neg]

end Bridge

/-! ## The four correspondences -/

universe uE uN

open FCapacityNineNative

/-- Correspondence 1: `volumeRatio` does not depend on the real basis. -/
theorem volume_ratio_basis : VolumeRatioBasisContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ J ω₁ h x b'
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  have e1 : twistedGram ω₁ x = gram (Module.finBasis ℝ E) (ω₁ x) (J x) := twistedGram_eq_gram ω₁ x
  have e2 : twistedGram h x = gram (Module.finBasis ℝ E) (h x) (J x) := twistedGram_eq_gram h x
  have e3 : (Matrix.of fun i j => ω₁ x ![b' i, J x (b' j)]) = gram (V := E) b' (ω₁ x) (J x) := by
    ext i k
    exact (gram_apply (V := E) b' (ω₁ x) (J x) i k).symm
  have e4 : (Matrix.of fun i j => h x ![b' i, J x (b' j)]) = gram (V := E) b' (h x) (J x) := by
    ext i k
    exact (gram_apply (V := E) b' (h x) (J x) i k).symm
  have key : (twistedGram ω₁ x).det / (twistedGram h x).det =
      (Matrix.of fun i j => ω₁ x ![b' i, J x (b' j)]).det /
        (Matrix.of fun i j => h x ![b' i, J x (b' j)]).det := by
    rw [e1, e2, e3, e4]
    exact (gram_det_ratio_basis (V := E) (Module.finBasis ℝ E) b' (ω₁ x) (h x) (J x)).symm
  exact congrArg Real.sqrt key

/-- Correspondence 2: `relTrace` is half the real trace of the raised endomorphism. -/
theorem rel_trace_raised_endomorphism : RelTraceRaisedEndomorphismContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ J ω₁ γ x h11 hpos A hA
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  have e1 : twistedGram ω₁ x = gram (Module.finBasis ℝ E) (ω₁ x) (J x) := twistedGram_eq_gram ω₁ x
  have e2 : twistedGram γ x = gram (Module.finBasis ℝ E) (γ x) (J x) := twistedGram_eq_gram γ x
  have hdet : IsUnit (gram (Module.finBasis ℝ E) (ω₁ x) (J x)).det := by
    have hp := (twistedGram_posDef h11 hpos).det_pos
    rw [e1] at hp
    exact isUnit_iff_ne_zero.mpr hp.ne'
  have h := trace_inv_gram_mul_gram (V := E) (Module.finBasis ℝ E) (ω₁ x) (γ x) (J x) A hA hdet
  change ((twistedGram ω₁ x)⁻¹ * twistedGram γ x).trace / 2 = _
  rw [e1, e2, h]
  rfl

/-- `IsReal11` is stable under subtraction. -/
theorem isReal11_sub {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : Type uN} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] {γ₁ γ₂ : DifferentialForm 𝓘(ℝ, E) N 2}
    (h₁ : IsReal11 γ₁) (h₂ : IsReal11 γ₂) : IsReal11 (γ₁ - γ₂) := by
  have h : γ₁ - γ₂ = γ₁ + (-1 : ℝ) • γ₂ := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h]
  intro x v w
  change γ₁ x ![_, _] + (-1 : ℝ) • γ₂ x ![_, _] = γ₁ x ![v, w] + (-1 : ℝ) • γ₂ x ![v, w]
  rw [h₁ x v w, h₂ x v w]

/-- Correspondence 3: scaling by a positive constant, and the values on the diagonal. -/
theorem pointwise_scaling : PointwiseScalingContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ ω₁ h γ x c hc
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = 2 * Module.finrank ℂ E := by
    rw [Fintype.card_fin, finrank_real_of_complex]
  refine ⟨?_, ?_, ?_⟩
  · change Real.sqrt ((twistedGram (c • ω₁) x).det / (twistedGram h x).det) =
      c ^ Module.finrank ℂ E * Real.sqrt ((twistedGram ω₁ x).det / (twistedGram h x).det)
    rw [twistedGram_smul, det_smul, hcard, pow_mul', mul_div_assoc,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hc.le _)]
  · change ((twistedGram (c • ω₁) x)⁻¹ * twistedGram γ x).trace / 2 =
      c⁻¹ * (((twistedGram ω₁ x)⁻¹ * twistedGram γ x).trace / 2)
    rw [twistedGram_smul, real_inv_smul hc.ne', Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  · intro h11 hpos
    have hdet : (twistedGram h x).det ≠ 0 := (twistedGram_posDef h11 hpos).det_pos.ne'
    constructor
    · change Real.sqrt ((twistedGram h x).det / (twistedGram h x).det) = 1
      rw [div_self hdet, Real.sqrt_one]
    · change ((twistedGram h x)⁻¹ * twistedGram h x).trace / 2 = (Module.finrank ℂ E : ℝ)
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.trace_one, hcard]
      push_cast
      ring

/-- Correspondence 4: the form-level trace and volume inequalities. -/
theorem form_trace_volume : FormTraceVolumeContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ ω₁ ω' h γ x h11 h11' h11h h11γ hpos hpos' hposh
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  have hG := twistedGram_posDef h11 hpos
  have hG' := twistedGram_posDef h11' hpos'
  have hGh := twistedGram_posDef h11h hposh
  refine ⟨?_, ?_, ?_⟩
  · intro hγ
    exact div_nonneg (real_trace_inv_mul_nonneg hG (twistedGram_posSemidef h11γ hγ))
      zero_le_two
  · intro hd
    have hpsd : (twistedGram ω' x - twistedGram ω₁ x).PosSemidef := by
      rw [← twistedGram_sub]
      exact twistedGram_posSemidef (isReal11_sub h11' h11) hd
    exact Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (real_det_le_det hG hpsd) hGh.det_pos.le)
  · have ham := real_card_mul_det_rpow_le_trace hG hG'
    rw [Fintype.card_fin] at ham
    exact half_amgm (finrank_real_of_complex E) hG.det_pos hG'.det_pos hGh.det_pos ham

/-- The four correspondences together. -/
theorem function_correspondences : FunctionCorrespondences.{uE, uN} :=
  ⟨volume_ratio_basis, rel_trace_raised_endomorphism, pointwise_scaling, form_trace_volume⟩

end FCapacityCanonicalApproximation

namespace FCapacityNineConsumers

open FCapacityCanonicalApproximation

/-- Boundary case: in complex dimension zero both pointwise quantities are constant. -/
theorem dimension_zero_boundary : DimensionZeroBoundary := by
  intro E _ _ _ N _ _ _ hdim ω₁ h x
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  have hm : Module.finrank ℝ E = 0 := by rw [finrank_real_of_complex, hdim]
  have hempty : IsEmpty (Fin (Module.finrank ℝ E)) := by
    rw [hm]
    infer_instance
  constructor
  · change Real.sqrt ((twistedGram ω₁ x).det / (twistedGram h x).det) = 1
    rw [Matrix.det_isEmpty, Matrix.det_isEmpty, div_one, Real.sqrt_one]
  · change ((twistedGram ω₁ x)⁻¹ * twistedGram h x).trace / 2 = 0
    simp [Matrix.trace]

end FCapacityNineConsumers


end

/-! ## Part 10: Proof of contracts 8 and 9 -/

noncomputable section

open Set Filter Matrix
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityNineNative

namespace FCapacityCanonicalApproximation

universe uE uN

section Tools

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
variable [IsManifold 𝓘(ℝ, E) ∞ N]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- Evaluation of a sum of two-forms. -/
theorem form_add_apply (γ₁ γ₂ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    (γ₁ + γ₂) x ![u, w] = γ₁ x ![u, w] + γ₂ x ![u, w] := rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- Evaluation of a multiple of a two-form. -/
theorem form_smul_apply (c : ℝ) (γ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) : (c • γ) x ![u, w] = c * γ x ![u, w] := rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- Evaluation of a difference of two-forms. -/
theorem form_sub_apply (γ₁ γ₂ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    (γ₁ - γ₂) x ![u, w] = γ₁ x ![u, w] - γ₂ x ![u, w] := by
  have h : γ₁ - γ₂ = γ₁ + (-1 : ℝ) • γ₂ := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, form_add_apply, form_smul_apply]
  ring

omit [FiniteDimensional ℂ E] in
/-- `IsReal11` is stable under addition. -/
theorem isReal11_add {γ₁ γ₂ : DifferentialForm 𝓘(ℝ, E) N 2} (h₁ : IsReal11 γ₁)
    (h₂ : IsReal11 γ₂) : IsReal11 (γ₁ + γ₂) := by
  intro x u w
  rw [form_add_apply, form_add_apply, h₁ x u w, h₂ x u w]

omit [FiniteDimensional ℂ E] in
/-- `IsReal11` is stable under real multiples. -/
theorem isReal11_smul (c : ℝ) {γ : DifferentialForm 𝓘(ℝ, E) N 2} (h : IsReal11 γ) :
    IsReal11 (c • γ) := by
  intro x u w
  rw [form_smul_apply, form_smul_apply, h x u w]

/-- `ddᶜ` of a smooth function is a real `(1,1)`-form for the canonical complex structure. -/
theorem isReal11_manifoldDdc {f : N → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    IsReal11 (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) f hf) := by
  intro x u w
  obtain ⟨e, hx, he⟩ := exists_isStandardChartFor_canonicalRealTangentJ (E := E) (N := N) rfl x
  exact manifoldDdc_complexJ_of_isStandardChartFor _ he hf hx u w

/-- The volume ratio of two positive real `(1,1)`-forms is positive. -/
theorem volumeRatio_pos {γ h : DifferentialForm 𝓘(ℝ, E) N 2} {x : N} (h11 : IsReal11 γ)
    (hpos : PosAt γ x) (h11h : IsReal11 h) (hposh : PosAt h x) : 0 < volumeRatio γ h x :=
  Real.sqrt_pos.mpr
    (div_pos (twistedGram_posDef h11 hpos).det_pos (twistedGram_posDef h11h hposh).det_pos)

omit [FiniteDimensional ℂ E] in
/-- A positive multiple of a positive form is positive. -/
theorem posAt_smul {c : ℝ} (hc : 0 < c) {γ : DifferentialForm 𝓘(ℝ, E) N 2} {x : N}
    (h : PosAt γ x) : PosAt (c • γ) x := by
  intro u hu
  rw [form_smul_apply]
  exact mul_pos hc (h u hu)

/-- `ddᶜ` of an affine combination of two smooth functions. -/
theorem manifoldDdc_affine {f₁ f₂ : N → ℝ} (h₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₁)
    (h₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₂) (a c : ℝ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => f₁ y + a * f₂ y + c)) :
    manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N))
        (fun y => f₁ y + a * f₂ y + c) hg =
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) f₁ h₁ +
        a • manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) f₂ h₂ := by
  have e : (fun y => f₁ y + a * f₂ y + c) = (f₁ + a • f₂) + fun _ => c := by
    funext y
    simp [smul_eq_mul]
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (a • f₂) :=
    (ContDiff.contMDiff
      (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t : ℝ => a * t)).comp h₂
  have hsum : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f₁ + a • f₂) := h₁.add hs
  revert hg
  rw [e]
  intro hg
  rw [manifoldDdc_add _ hsum contMDiff_const hg, manifoldDdc_add _ h₁ hs hsum,
    manifoldDdc_smul _ a h₂ hs, manifoldDdc_const, add_zero]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- Smoothness of an affine combination of two smooth functions. -/
theorem contMDiff_affine {f₁ f₂ : N → ℝ} (h₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₁)
    (h₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₂) (a c : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => f₁ y + a * f₂ y + c) := by
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => a * f₂ y) :=
    (ContDiff.contMDiff
      (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t : ℝ => a * t)).comp h₂
  exact (h₁.add hs).add contMDiff_const

/-- The value of `ddᶜ` of an affine combination on a pair. -/
theorem manifoldDdc_affine_apply {f₁ f₂ : N → ℝ} (h₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₁)
    (h₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₂) (a c : ℝ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => f₁ y + a * f₂ y + c)) (x : N)
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N))
        (fun y => f₁ y + a * f₂ y + c) hg x ![u, w] =
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) f₁ h₁ x ![u, w] +
        a * manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) f₂ h₂ x
          ![u, w] := by
  rw [manifoldDdc_affine h₁ h₂ a c hg]
  rfl

/-- `relTrace` is additive in the second form. -/
theorem relTrace_add (ω₁ γ₁ γ₂ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) :
    relTrace ω₁ (γ₁ + γ₂) x = relTrace ω₁ γ₁ x + relTrace ω₁ γ₂ x := by
  change ((twistedGram ω₁ x)⁻¹ * twistedGram (γ₁ + γ₂) x).trace / 2 =
    ((twistedGram ω₁ x)⁻¹ * twistedGram γ₁ x).trace / 2 +
      ((twistedGram ω₁ x)⁻¹ * twistedGram γ₂ x).trace / 2
  rw [twistedGram_add, Matrix.mul_add, Matrix.trace_add]
  ring

/-- `relTrace` is homogeneous in the second form. -/
theorem relTrace_smul (c : ℝ) (ω₁ γ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) :
    relTrace ω₁ (c • γ) x = c * relTrace ω₁ γ x := by
  change ((twistedGram ω₁ x)⁻¹ * twistedGram (c • γ) x).trace / 2 =
    c * (((twistedGram ω₁ x)⁻¹ * twistedGram γ x).trace / 2)
  rw [twistedGram_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- `relTrace` of a difference. -/
theorem relTrace_sub (ω₁ γ₁ γ₂ : DifferentialForm 𝓘(ℝ, E) N 2) (x : N) :
    relTrace ω₁ (γ₁ - γ₂) x = relTrace ω₁ γ₁ x - relTrace ω₁ γ₂ x := by
  change ((twistedGram ω₁ x)⁻¹ * twistedGram (γ₁ - γ₂) x).trace / 2 =
    ((twistedGram ω₁ x)⁻¹ * twistedGram γ₁ x).trace / 2 -
      ((twistedGram ω₁ x)⁻¹ * twistedGram γ₂ x).trace / 2
  rw [twistedGram_sub, Matrix.mul_sub, Matrix.trace_sub]
  ring

omit [FiniteDimensional ℂ E] in
/-- Semipositivity is stable under addition. -/
theorem semiposAt_add {γ₁ γ₂ : DifferentialForm 𝓘(ℝ, E) N 2} {x : N} (h₁ : SemiposAt γ₁ x)
    (h₂ : SemiposAt γ₂ x) : SemiposAt (γ₁ + γ₂) x := by
  intro u
  rw [form_add_apply]
  exact add_nonneg (h₁ u) (h₂ u)

omit [FiniteDimensional ℂ E] in
/-- Semipositivity is stable under nonnegative multiples. -/
theorem semiposAt_smul {c : ℝ} (hc : 0 ≤ c) {γ : DifferentialForm 𝓘(ℝ, E) N 2} {x : N}
    (h : SemiposAt γ x) : SemiposAt (c • γ) x := by
  intro u
  rw [form_smul_apply]
  exact mul_nonneg hc (h u)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- Smoothness of an affine combination of three smooth functions. -/
theorem contMDiff_affine₃ {f₁ f₂ f₃ : N → ℝ} (h₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₁)
    (h₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₂) (h₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₃)
    (a₁ a₂ a₃ c : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => a₁ * f₁ y + a₂ * f₂ y + a₃ * f₃ y + c) := by
  have hs : ∀ (a : ℝ) {f : N → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => a * f y) := fun a _ hf =>
    (ContDiff.contMDiff
      (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t : ℝ => a * t)).comp hf
  exact (((hs a₁ h₁).add (hs a₂ h₂)).add (hs a₃ h₃)).add contMDiff_const

/-- The value of `ddᶜ` of an affine combination of three smooth functions on a pair. -/
theorem manifoldDdc_affine₃_apply {f₁ f₂ f₃ : N → ℝ}
    (h₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₁) (h₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₂)
    (h₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₃) (a₁ a₂ a₃ c : ℝ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => a₁ * f₁ y + a₂ * f₂ y + a₃ * f₃ y + c))
    (x : N) (u w : TangentSpace 𝓘(ℝ, E) x) :
    manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N))
        (fun y => a₁ * f₁ y + a₂ * f₂ y + a₃ * f₃ y + c) hg x ![u, w] =
      a₁ * manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) f₁ h₁ x
          ![u, w] +
        a₂ * manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) f₂ h₂ x
          ![u, w] +
        a₃ * manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) f₃ h₃ x
          ![u, w] := by
  have e : (fun y => a₁ * f₁ y + a₂ * f₂ y + a₃ * f₃ y + c) =
      ((a₁ • f₁ + a₂ • f₂) + a₃ • f₃) + fun _ => c := by
    funext y
    simp [smul_eq_mul]
  have hs : ∀ (a : ℝ) {f : N → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (a • f) := fun a _ hf =>
    (ContDiff.contMDiff
      (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t : ℝ => a * t)).comp hf
  have h12 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (a₁ • f₁ + a₂ • f₂) := (hs a₁ h₁).add (hs a₂ h₂)
  have h123 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ((a₁ • f₁ + a₂ • f₂) + a₃ • f₃) :=
    h12.add (hs a₃ h₃)
  revert hg
  rw [e]
  intro hg
  rw [manifoldDdc_add _ h123 contMDiff_const hg, manifoldDdc_add _ h12 (hs a₃ h₃) h123,
    manifoldDdc_add _ (hs a₁ h₁) (hs a₂ h₂) h12, manifoldDdc_smul _ a₁ h₁ (hs a₁ h₁),
    manifoldDdc_smul _ a₂ h₂ (hs a₂ h₂), manifoldDdc_smul _ a₃ h₃ (hs a₃ h₃),
    manifoldDdc_const, add_zero]
  rfl

end Tools

/-- The scalar end of the integrable lower bound: from the contact inequality to the bound
with the explicit constant. -/
theorem scalar_lower_bound {n A c₀ τ T v : ℝ} (hn : 0 < n) (hA : 1 ≤ A) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (hτ : 0 < τ) (hτT : τ ≤ T)
    (hkey : A * c₀ * Real.exp (-v / (2 * n)) ≤ 1 / τ + A * (1 + -v / (2 * n))) :
    2 * n * Real.log τ - 2 * n * max (max (Real.log T) 0 + 2 * Real.log (4 / c₀))
      (max (Real.log (2 / (A * c₀))) 0) ≤ v := by
  have hApos : 0 < A := lt_of_lt_of_le one_pos hA
  have h2n : (0 : ℝ) ≤ 2 * n := by positivity
  have hlogτ : Real.log τ ≤ max (Real.log T) 0 :=
    le_trans (Real.log_le_log hτ hτT) (le_max_left _ _)
  have hlog4 : 0 ≤ Real.log (4 / c₀) :=
    Real.log_nonneg (by rw [le_div_iff₀ hc₀]; linarith)
  have hM1 : max (Real.log T) 0 + 2 * Real.log (4 / c₀) ≤
      max (max (Real.log T) 0 + 2 * Real.log (4 / c₀)) (max (Real.log (2 / (A * c₀))) 0) :=
    le_max_left _ _
  have hM2 : Real.log (2 / (A * c₀)) ≤
      max (max (Real.log T) 0 + 2 * Real.log (4 / c₀)) (max (Real.log (2 / (A * c₀))) 0) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h0T : (0 : ℝ) ≤ max (Real.log T) 0 := le_max_right _ _
  rcases le_or_gt 0 (-v / (2 * n)) with hy | hy
  · have hL := contact_exponential c₀ A τ (-v / (2 * n)) hc₀ hc₀1 hApos hτ hy hkey
    have hsplit : Real.log (2 / (A * c₀ * τ)) = Real.log (2 / (A * c₀)) - Real.log τ := by
      rw [← Real.log_div (by positivity) hτ.ne']
      congr 1
      field_simp
    have hy2 : -v / (2 * n) + Real.log τ ≤
        max (max (Real.log T) 0 + 2 * Real.log (4 / c₀)) (max (Real.log (2 / (A * c₀))) 0) := by
      rcases le_max_iff.mp hL with h1 | h1
      · linarith
      · rw [hsplit] at h1
        linarith
    have h3 := mul_le_mul_of_nonneg_left hy2 h2n
    have e : 2 * n * (-v / (2 * n)) = -v := by field_simp
    rw [mul_add, e] at h3
    linarith
  · have hvpos : 0 < v := by
      by_contra hv
      push Not at hv
      have h1 : 0 ≤ -v / (2 * n) := div_nonneg (by linarith) h2n
      linarith
    have h1 := mul_le_mul_of_nonneg_left (show Real.log τ ≤
      max (max (Real.log T) 0 + 2 * Real.log (4 / c₀)) (max (Real.log (2 / (A * c₀))) 0) by
        linarith) h2n
    linarith

/-- A small positive time at which `-2 n log` exceeds a given bound. -/
theorem exists_small_time {n τ₁ : ℝ} (hn : 0 < n) (hτ₁ : 0 < τ₁) (B : ℝ) :
    ∃ a, 0 < a ∧ a < τ₁ ∧ B < -(2 * n * Real.log a) := by
  have hpos : 0 < min (τ₁ / 2) (Real.exp (-(B + 1) / (2 * n))) :=
    lt_min (by positivity) (Real.exp_pos _)
  refine ⟨min (τ₁ / 2) (Real.exp (-(B + 1) / (2 * n))), hpos,
    lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  have h1 := Real.log_le_log hpos (min_le_right (τ₁ / 2) (Real.exp (-(B + 1) / (2 * n))))
  rw [Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * n)
  have e : 2 * n * (-(B + 1) / (2 * n)) = -(B + 1) := by field_simp
  rw [e] at h2
  linarith

/-- Contract 8: the uniform potential bound. -/
theorem potential_bound : PotentialBoundContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  dsimp only
  intro h ζ α F φ hφ v ψ hψ T D A₀ Aψ hT hD h11h hposh h11ζ h11α hH3a hH3b hF hcont
    hposω hderiv heq hposhat hhat hψb hφ0
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  have h11ω : ∀ τ, IsReal11 (α τ + manifoldDdc
      (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (φ τ) (hφ τ)) :=
    fun τ => isReal11_add (h11α τ) (isReal11_manifoldDdc (hφ τ))
  have h11hat : IsReal11 (ζ + manifoldDdc
      (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) ψ hψ) :=
    isReal11_add h11ζ (isReal11_manifoldDdc hψ)
  have hψc : Continuous ψ := hψ.continuous
  have lower : ∀ τ ∈ Icc (0 : ℝ) T, ∀ x, ψ x - (A₀ + Aψ) - (2 * Aψ + 1) * τ ≤ φ τ x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨τ₁, hτ₁, x₁, hlt⟩ := hcon
    have hf : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun y => ψ y + (-1) * φ τ y + (-(A₀ + Aψ) - (2 * Aψ + 1) * τ)) :=
      fun τ => contMDiff_affine hψ (hφ τ) (-1) _
    have hcontf : ContinuousOn (fun p : ℝ × N =>
        ψ p.2 + (-1) * φ p.1 p.2 + (-(A₀ + Aψ) - (2 * Aψ + 1) * p.1))
        (Icc (0 : ℝ) T ×ˢ univ) :=
      ((hψc.comp continuous_snd).continuousOn.add (continuousOn_const.mul hcont)).add
        (continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn
    have hderivf : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x : N,
        HasDerivWithinAt (fun s : ℝ => ψ x + (-1) * φ s x + (-(A₀ + Aψ) - (2 * Aψ + 1) * s))
          ((-1) * v τ x + -(2 * Aψ + 1)) (Icc (0 : ℝ) T) τ := by
      intro τ hτ x
      have h1 := ((hderiv τ hτ x).const_mul (-1 : ℝ)).const_add (ψ x)
      have h2 : HasDerivWithinAt (fun s : ℝ => -(A₀ + Aψ) - (2 * Aψ + 1) * s)
          (-(2 * Aψ + 1)) (Icc (0 : ℝ) T) τ := by
        have h3 := ((hasDerivWithinAt_id τ (Icc (0 : ℝ) T)).const_mul (2 * Aψ + 1)).const_sub
          (-(A₀ + Aψ))
        simpa using h3
      exact h1.add h2
    have hex : ∃ τ ∈ Icc (0 : ℝ) T, ∃ x : N, ∀ y : N,
        ψ y + (-1) * φ 0 y + (-(A₀ + Aψ) - (2 * Aψ + 1) * 0) <
          ψ x + (-1) * φ τ x + (-(A₀ + Aψ) - (2 * Aψ + 1) * τ) := by
      refine ⟨τ₁, hτ₁, x₁, fun y => ?_⟩
      have h1 := (abs_le.mp (hψb y)).2
      have h2 := (abs_le.mp (hφ0 y)).1
      linarith
    obtain ⟨τ₀, hτ₀, x₀, -, hD0, hH⟩ := complex_first_contact E N _ hf _ 0 T hT hcontf hderivf hex
    have hτ₀' : τ₀ ∈ Icc (0 : ℝ) T := ⟨hτ₀.1.le, hτ₀.2⟩
    have hsemi : SemiposAt ((α τ₀ + manifoldDdc
        (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (φ τ₀) (hφ τ₀)) -
        (ζ + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) ψ hψ))
        x₀ := by
      intro w
      have h1 := le_of_eq_of_le (manifoldDdc_affine_apply hψ (hφ τ₀) (-1) _ (hf τ₀) x₀ w
        (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x₀ w)).symm (hH w)
      have h2 := le_of_le_of_eq (hH3a τ₀ hτ₀' x₀ w) (form_sub_apply _ _ x₀ w _)
      refine le_of_le_of_eq ?_ (form_sub_apply _ _ x₀ w _).symm
      rw [form_add_apply, form_add_apply]
      linarith
    have hvol := (form_trace_volume E N _ _ h h x₀ h11hat (h11ω τ₀) h11h h11h (hposhat x₀)
      (hposω τ₀ hτ₀' x₀) (hposh x₀)).2.1 hsemi
    rw [hhat x₀] at hvol
    have hFx := hF x₀
    have hvpos := div_pos
      (volumeRatio_pos (h11ω τ₀) (hposω τ₀ hτ₀' x₀) h11h (hposh x₀)) hFx
    have hψle := (Real.le_log_iff_exp_le hvpos).mpr ((le_div_iff₀ hFx).mpr hvol)
    have hv := heq τ₀ hτ₀ x₀
    have hψlow := (abs_le.mp (hψb x₀)).1
    linarith
  have hDpos : 0 < D := lt_of_lt_of_le one_pos hD
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have upper : ∀ τ ∈ Icc (0 : ℝ) T, ∀ x, φ τ x ≤ D * ψ x + (A₀ + D * Aψ) +
      (2 * (Module.finrank ℂ E : ℝ) * Real.log D + 2 * Aψ + 1) * τ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨τ₁, hτ₁, x₁, hlt⟩ := hcon
    have hf : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun y => φ τ y + (-D) * ψ y + (-(A₀ + D * Aψ) -
          (2 * (Module.finrank ℂ E : ℝ) * Real.log D + 2 * Aψ + 1) * τ)) :=
      fun τ => contMDiff_affine (hφ τ) hψ (-D) _
    have hcontf : ContinuousOn (fun p : ℝ × N =>
        φ p.1 p.2 + (-D) * ψ p.2 + (-(A₀ + D * Aψ) -
          (2 * (Module.finrank ℂ E : ℝ) * Real.log D + 2 * Aψ + 1) * p.1))
        (Icc (0 : ℝ) T ×ˢ univ) :=
      (hcont.add (continuousOn_const.mul (hψc.comp continuous_snd).continuousOn)).add
        (continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn
    have hderivf : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x : N,
        HasDerivWithinAt (fun s : ℝ => φ s x + (-D) * ψ x + (-(A₀ + D * Aψ) -
          (2 * (Module.finrank ℂ E : ℝ) * Real.log D + 2 * Aψ + 1) * s))
          (v τ x + -(2 * (Module.finrank ℂ E : ℝ) * Real.log D + 2 * Aψ + 1))
          (Icc (0 : ℝ) T) τ := by
      intro τ hτ x
      have h1 := (hderiv τ hτ x).add_const ((-D) * ψ x)
      have h2 : HasDerivWithinAt (fun s : ℝ => -(A₀ + D * Aψ) -
          (2 * (Module.finrank ℂ E : ℝ) * Real.log D + 2 * Aψ + 1) * s)
          (-(2 * (Module.finrank ℂ E : ℝ) * Real.log D + 2 * Aψ + 1)) (Icc (0 : ℝ) T) τ := by
        have h3 := ((hasDerivWithinAt_id τ (Icc (0 : ℝ) T)).const_mul
          (2 * (Module.finrank ℂ E : ℝ) * Real.log D + 2 * Aψ + 1)).const_sub (-(A₀ + D * Aψ))
        simpa using h3
      exact h1.add h2
    have hex : ∃ τ ∈ Icc (0 : ℝ) T, ∃ x : N, ∀ y : N,
        φ 0 y + (-D) * ψ y + (-(A₀ + D * Aψ) -
          (2 * (Module.finrank ℂ E : ℝ) * Real.log D + 2 * Aψ + 1) * 0) <
        φ τ x + (-D) * ψ x + (-(A₀ + D * Aψ) -
          (2 * (Module.finrank ℂ E : ℝ) * Real.log D + 2 * Aψ + 1) * τ) := by
      refine ⟨τ₁, hτ₁, x₁, fun y => ?_⟩
      have h1 := (abs_le.mp (hψb y)).1
      have h2 := (abs_le.mp (hφ0 y)).2
      have h3 := mul_le_mul_of_nonneg_left h1 hDpos.le
      linarith
    obtain ⟨τ₀, hτ₀, x₀, -, hD0, hH⟩ := complex_first_contact E N _ hf _ 0 T hT hcontf hderivf hex
    have hτ₀' : τ₀ ∈ Icc (0 : ℝ) T := ⟨hτ₀.1.le, hτ₀.2⟩
    have hsemi : SemiposAt (D • (ζ + manifoldDdc
        (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) ψ hψ) -
        (α τ₀ + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N))
          (φ τ₀) (hφ τ₀))) x₀ := by
      intro w
      have h1 := le_of_eq_of_le (manifoldDdc_affine_apply (hφ τ₀) hψ (-D) _ (hf τ₀) x₀ w
        (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x₀ w)).symm (hH w)
      have h2 := le_of_le_of_eq (hH3b τ₀ hτ₀' x₀ w) (form_sub_apply _ _ x₀ w _)
      rw [form_smul_apply] at h2
      refine le_of_le_of_eq ?_ (form_sub_apply _ _ x₀ w _).symm
      rw [form_smul_apply, form_add_apply, form_add_apply]
      linarith
    have hvol := (form_trace_volume E N _ _ h h x₀ (h11ω τ₀) (isReal11_smul D h11hat) h11h h11h
      (hposω τ₀ hτ₀' x₀) (posAt_smul hDpos (hposhat x₀)) (hposh x₀)).2.1 hsemi
    rw [(pointwise_scaling E N _ h h x₀ D hDpos).1, hhat x₀] at hvol
    have hFx := hF x₀
    have hvpos := div_pos
      (volumeRatio_pos (h11ω τ₀) (hposω τ₀ hτ₀' x₀) h11h (hposh x₀)) hFx
    have hle : volumeRatio (α τ₀ + manifoldDdc
        (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (φ τ₀) (hφ τ₀)) h x₀ / F x₀ ≤
        D ^ Module.finrank ℂ E * Real.exp (ψ x₀) := by
      rw [div_le_iff₀ hFx]
      linarith
    have hlog := Real.log_le_log hvpos hle
    rw [Real.log_mul (pow_ne_zero _ hDpos.ne') (Real.exp_ne_zero _), Real.log_pow,
      Real.log_exp] at hlog
    have hv := heq τ₀ hτ₀ x₀
    have hψup := (abs_le.mp (hψb x₀)).2
    linarith
  intro τ hτ x
  have hl := lower τ hτ x
  have hu := upper τ hτ x
  have hψx := abs_le.mp (hψb x)
  have hAψ : 0 ≤ Aψ := le_trans (abs_nonneg _) (hψb x)
  have hn : (0 : ℝ) ≤ Module.finrank ℂ E := Nat.cast_nonneg _
  have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * Aψ + 1) (sub_nonneg.mpr hτ.2)
  have h2 := mul_nonneg (sub_nonneg.mpr hD) hAψ
  have h3 := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hn) hlogD) hT.le
  have h4 := mul_le_mul_of_nonneg_left hψx.2 hDpos.le
  have h5 := mul_nonneg (by nlinarith [mul_nonneg hn hlogD] :
    (0 : ℝ) ≤ 2 * (Module.finrank ℂ E : ℝ) * Real.log D + 2 * Aψ + 1) (sub_nonneg.mpr hτ.2)
  rw [abs_le]
  constructor <;> nlinarith

/-- Arithmetic at the contact point of the integrable lower bound: the trace identities and
the sign of the time derivative give the contact inequality. -/
theorem contact_arithmetic {A κ Cχ n c e v τ Rχ RDv RDφ RDψ Rα Rζ Rθ : ℝ} (hn : 0 < n)
    (hτ : 0 < τ) (hΨ : 0 ≤ RDv + (A * RDφ + -A * RDψ))
    (hΘ : 0 ≤ Rχ + Cχ * Rθ + (A * (Rα - Rζ - κ * Rθ) + (A * κ - Cχ) * Rθ))
    (hω : Rα + RDφ = n) (hT2 : A * (n * (c * e)) ≤ A * (Rζ + RDψ))
    (hD0 : 0 ≤ -1 * (2 * (Rχ + RDv)) + -A * v + 2 * n * τ⁻¹) :
    A * c * e ≤ 1 / τ + A * (1 + -v / (2 * n)) := by
  have h2n : (0 : ℝ) < 2 * n := by positivity
  refine le_of_mul_le_mul_left ?_ h2n
  have e' : 2 * n * (1 / τ + A * (1 + -v / (2 * n))) = 2 * n * τ⁻¹ + 2 * n * A - A * v := by
    field_simp
    ring
  have hAω : A * (Rα + RDφ) = A * n := by rw [hω]
  rw [e']
  nlinarith

/-- The final comparison of the integrable lower bound. -/
theorem lower_bound_contradiction {A C₀ Aψ n M vτ v₀ φτ ψτ φ₀ ψ₀ Lτ L₀ : ℝ} (hA : 0 < A)
    (b1 : -C₀ ≤ φ₀ ∧ φ₀ ≤ C₀) (b2 : -Aψ ≤ ψ₀ ∧ ψ₀ ≤ Aψ) (b3 : -C₀ ≤ φτ ∧ φτ ≤ C₀)
    (b4 : -Aψ ≤ ψτ ∧ ψτ ≤ Aψ) (hsc : 2 * n * L₀ - 2 * n * M ≤ v₀)
    (hm : -1 * vτ + -A * φτ + A * ψτ + 2 * n * Lτ ≤ -1 * v₀ + -A * φ₀ + A * ψ₀ + 2 * n * L₀)
    (hcon : vτ < 2 * n * Lτ - (2 * n * M + 2 * A * (C₀ + Aψ))) : False := by
  have p1 := mul_nonneg hA.le (by linarith [b1.1] : (0 : ℝ) ≤ C₀ + φ₀)
  have p2 := mul_nonneg hA.le (by linarith [b2.2] : (0 : ℝ) ≤ Aψ - ψ₀)
  have p3 := mul_nonneg hA.le (by linarith [b3.2] : (0 : ℝ) ≤ C₀ - φτ)
  have p4 := mul_nonneg hA.le (by linarith [b4.1] : (0 : ℝ) ≤ Aψ + ψτ)
  nlinarith

/-- Contract 9: the integrable lower bound for the time derivative. -/
theorem integrable_lower_bound : IntegrableLowerBoundContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ _
  dsimp only
  intro h ζ θ₀ χ α F φ hφ v hv ψ hψ T κ Cχ C₀ Aψ hT hκ hCχ hn h11h hposh h11ζ h11θ h11χ h11α
    hθ₀ hH1 hH2 hF hcontv hcontφ hposω hderiv heq hEvol hposhat hhat hψb hφb τ hτ x
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  have hA1 : 1 ≤ max (Cχ / κ) 1 := le_max_right _ _
  have hAκ : Cχ ≤ max (Cχ / κ) 1 * κ := (div_le_iff₀ hκ).mp (le_max_left _ _)
  generalize max (Cχ / κ) 1 = A at *
  generalize hn_eq : (Module.finrank ℂ E : ℝ) = n at *
  have hApos : 0 < A := lt_of_lt_of_le one_pos hA1
  have hAψ : 0 ≤ Aψ := le_trans (abs_nonneg _) (hψb x)
  have hc₀pos : 0 < Real.exp (-Aψ / n) := Real.exp_pos _
  have hc₀1 : Real.exp (-Aψ / n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le)
  have hψc : Continuous ψ := hψ.continuous
  have h11ω : ∀ s, IsReal11 (α s + manifoldDdc
      (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (φ s) (hφ s)) :=
    fun s => isReal11_add (h11α s) (isReal11_manifoldDdc (hφ s))
  have h11hat : IsReal11 (ζ + manifoldDdc
      (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) ψ hψ) :=
    isReal11_add h11ζ (isReal11_manifoldDdc hψ)
  by_contra hcon
  push Not at hcon
  -- a lower bound for `v` on the compact slab
  obtain ⟨p, hp, hpmin⟩ := (isCompact_Icc.prod (isCompact_univ (X := N))).exists_isMinOn
    ⟨(τ, x), ⟨⟨hτ.1.le, hτ.2⟩, mem_univ x⟩⟩ hcontv
  have hmin : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : N, v p.1 p.2 ≤ v s y := fun s hs y =>
    hpmin (show (s, y) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set N) from ⟨hs, mem_univ _⟩)
  -- a small initial time
  obtain ⟨a, ha0, haτ, haB⟩ := exists_small_time hn hτ.1
    (v τ x + A * (φ τ x - ψ x) - 2 * n * Real.log τ - v p.1 p.2 + A * (C₀ + Aψ))
  have haT : a < T := lt_of_lt_of_le haτ hτ.2
  have hIcc : Icc a T ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha0.le le_rfl
  have hsub : Icc a T ×ˢ (univ : Set N) ⊆ Icc (0 : ℝ) T ×ˢ (univ : Set N) :=
    prod_mono hIcc subset_rfl
  have hf : ∀ s : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y => (-1) * v s y + (-A) * φ s y + A * ψ y + 2 * n * Real.log s) :=
    fun s => contMDiff_affine₃ (hv s) (hφ s) hψ (-1) (-A) A _
  have hlogc : ContinuousOn (fun q : ℝ × N => Real.log q.1) (Icc a T ×ˢ (univ : Set N)) :=
    Real.continuousOn_log.comp continuous_fst.continuousOn
      (fun q hq => ne_of_gt (lt_of_lt_of_le ha0 hq.1.1))
  have hcontf : ContinuousOn (fun q : ℝ × N =>
      (-1) * v q.1 q.2 + (-A) * φ q.1 q.2 + A * ψ q.2 + 2 * n * Real.log q.1)
      (Icc a T ×ˢ (univ : Set N)) :=
    (((continuousOn_const.mul (hcontv.mono hsub)).add
      (continuousOn_const.mul (hcontφ.mono hsub))).add
      (continuousOn_const.mul (hψc.comp continuous_snd).continuousOn)).add
      (continuousOn_const.mul hlogc)
  have hderivf : ∀ s ∈ Ioc a T, ∀ y : N,
      HasDerivWithinAt (fun r : ℝ => (-1) * v r y + (-A) * φ r y + A * ψ y + 2 * n * Real.log r)
        ((-1) * (2 * relTrace (α s + manifoldDdc
            (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (φ s) (hφ s))
          (χ + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (v s)
            (hv s)) y) + (-A) * v s y + 2 * n * s⁻¹) (Icc a T) s := by
    intro s hs y
    have hs0 : s ∈ Ioc (0 : ℝ) T := ⟨lt_trans ha0 hs.1, hs.2⟩
    have h1 := ((hEvol s hs0 y).mono hIcc).const_mul (-1 : ℝ)
    have h2 := ((hderiv s hs0 y).mono hIcc).const_mul (-A)
    have h3 := ((Real.hasDerivAt_log (ne_of_gt hs0.1)).hasDerivWithinAt (s := Icc a T)).const_mul
      (2 * n)
    exact ((h1.add h2).add_const (A * ψ y)).add h3
  have hex : ∃ s ∈ Icc a T, ∃ y : N, ∀ z : N,
      (-1) * v a z + (-A) * φ a z + A * ψ z + 2 * n * Real.log a <
        (-1) * v s y + (-A) * φ s y + A * ψ y + 2 * n * Real.log s := by
    refine ⟨τ, ⟨haτ.le, hτ.2⟩, x, fun z => ?_⟩
    have ha' : a ∈ Icc (0 : ℝ) T := ⟨ha0.le, haT.le⟩
    have h1 := hmin a ha' z
    have h2 := (abs_le.mp (hφb a ha' z)).1
    have h3 := (abs_le.mp (hψb z)).2
    have h4 := mul_nonneg hApos.le (by linarith : (0 : ℝ) ≤ C₀ + φ a z)
    have h5 := mul_nonneg hApos.le (by linarith : (0 : ℝ) ≤ Aψ - ψ z)
    nlinarith
  obtain ⟨τ₀, hτ₀, x₀, hmax, hD0, hH⟩ :=
    complex_first_contact E N _ hf _ a T haT hcontf hderivf hex
  have hτ₀0 : τ₀ ∈ Ioc (0 : ℝ) T := ⟨lt_trans ha0 hτ₀.1, hτ₀.2⟩
  have hτ₀' : τ₀ ∈ Icc (0 : ℝ) T := ⟨hτ₀0.1.le, hτ₀0.2⟩
  have hposωt := hposω τ₀ hτ₀' x₀
  -- the Hessian combination is semipositive at the contact point
  have h11Ψ : IsReal11 (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (v
      τ₀) (hv τ₀) +
      (A • manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (φ τ₀) (hφ τ₀) +
        (-A) • manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) ψ hψ)) :=
    isReal11_add (isReal11_manifoldDdc (hv τ₀))
      (isReal11_add (isReal11_smul A (isReal11_manifoldDdc (hφ τ₀)))
        (isReal11_smul (-A) (isReal11_manifoldDdc hψ)))
  have hΨ : SemiposAt (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (v
      τ₀) (hv τ₀) +
      (A • manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (φ τ₀) (hφ τ₀) +
        (-A) • manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) ψ hψ)) x₀ := by
    intro w
    have h1 := le_of_eq_of_le (manifoldDdc_affine₃_apply (hv τ₀) (hφ τ₀) hψ (-1) (-A) A _
      (hf τ₀) x₀ w ((ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) x₀ w)).symm (hH w)
    rw [form_add_apply, form_add_apply, form_smul_apply, form_smul_apply]
    linarith
  have hRΨ := (form_trace_volume E N _ _ h _ x₀ (h11ω τ₀) (h11ω τ₀) h11h h11Ψ hposωt hposωt
    (hposh x₀)).1 hΨ
  simp only [relTrace_add, relTrace_smul] at hRΨ
  -- the background combination is semipositive
  have h11Θ : IsReal11 ((χ + Cχ • θ₀) + (A • (α τ₀ - ζ - κ • θ₀) + (A * κ - Cχ) • θ₀)) :=
    isReal11_add (isReal11_add h11χ (isReal11_smul Cχ h11θ))
      (isReal11_add
        (isReal11_smul A (isReal11_sub (isReal11_sub (h11α τ₀) h11ζ) (isReal11_smul κ h11θ)))
        (isReal11_smul _ h11θ))
  have hΘ : SemiposAt ((χ + Cχ • θ₀) + (A • (α τ₀ - ζ - κ • θ₀) + (A * κ - Cχ) • θ₀)) x₀ :=
    semiposAt_add (hH2 x₀) (semiposAt_add (semiposAt_smul hApos.le (hH1 τ₀ hτ₀' x₀))
      (semiposAt_smul (sub_nonneg.mpr hAκ) (hθ₀ x₀)))
  have hRΘ := (form_trace_volume E N _ _ h _ x₀ (h11ω τ₀) (h11ω τ₀) h11h h11Θ hposωt hposωt
    (hposh x₀)).1 hΘ
  simp only [relTrace_add, relTrace_smul, relTrace_sub] at hRΘ
  -- the trace of the metric against itself
  have hRω := ((pointwise_scaling E N h (α τ₀ + manifoldDdc (ComplexManifold.canonicalRealTangentJ
      (E := E) (M := N)) (φ τ₀) (hφ τ₀)) h x₀ 1 one_pos).2.2 (h11ω τ₀) hposωt).2
  rw [hn_eq, relTrace_add] at hRω
  -- the arithmetic-geometric mean inequality against the barrier metric
  have hAM := (form_trace_volume E N (α τ₀ + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E
      := E) (M := N)) (φ τ₀) (hφ τ₀)) (ζ + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E
      := E) (M := N)) ψ hψ) h h x₀ (h11ω τ₀) h11hat h11h h11h hposωt
    (hposhat x₀) (hposh x₀)).2.2
  rw [hn_eq, relTrace_add] at hAM
  have hFx := hF x₀
  have hrpos := volumeRatio_pos (h11ω τ₀) hposωt h11h (hposh x₀)
  have hv0 := heq τ₀ hτ₀0 x₀
  have hexp : volumeRatio (α τ₀ + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M
      := N)) (φ τ₀) (hφ τ₀)) h x₀ / F x₀ = Real.exp (v τ₀ x₀ / 2) := by
    rw [hv0, mul_div_cancel_left₀ _ (two_ne_zero), Real.exp_log (div_pos hrpos hFx)]
  have hr2 : volumeRatio (α τ₀ + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M :=
      N)) (φ τ₀) (hφ τ₀)) h x₀ = Real.exp (v τ₀ x₀ / 2) * F x₀ := (div_eq_iff hFx.ne').mp hexp
  have hratio : volumeRatio (ζ + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M :=
      N)) ψ hψ) h x₀ / volumeRatio (α τ₀ + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E
      := E) (M := N)) (φ τ₀) (hφ τ₀)) h x₀ =
      Real.exp (ψ x₀ - v τ₀ x₀ / 2) := by
    rw [hhat x₀, hr2, mul_div_mul_right _ _ hFx.ne', Real.exp_sub]
  have hlow : Real.exp (-Aψ / n) * Real.exp (-v τ₀ x₀ / (2 * n)) ≤
      Real.exp ((ψ x₀ - v τ₀ x₀ / 2) * n⁻¹) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hψlow := (abs_le.mp (hψb x₀)).1
    have e : (ψ x₀ - v τ₀ x₀ / 2) * n⁻¹ - (-Aψ / n + -v τ₀ x₀ / (2 * n)) = (ψ x₀ + Aψ) / n := by
      field_simp
      ring
    have h0 : 0 ≤ (ψ x₀ + Aψ) / n := div_nonneg (by linarith) hn.le
    linarith
  rw [hratio, ← Real.exp_mul] at hAM
  have hT2 := le_trans (mul_le_mul_of_nonneg_left hlow hn.le) hAM
  have hA_T2 := mul_le_mul_of_nonneg_left hT2 hApos.le
  rw [relTrace_add] at hD0
  have hkey := contact_arithmetic hn hτ₀0.1 hRΨ hRΘ hRω hA_T2 hD0
  have hsc := scalar_lower_bound hn hA1 hc₀pos hc₀1 hτ₀0.1 hτ₀0.2 hkey
  exact lower_bound_contradiction hApos (abs_le.mp (hφb τ₀ hτ₀' x₀)) (abs_le.mp (hψb x₀))
    (abs_le.mp (hφb τ ⟨hτ.1.le, hτ.2⟩ x)) (abs_le.mp (hψb x)) hsc
    (hmax τ ⟨haτ.le, hτ.2⟩ x) hcon

end FCapacityCanonicalApproximation

end

/-! ## Part 11: The torus witness, the torus consumers and the complete gate -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation FCapacityNineNative

namespace FCapacityNineConsumers

/-! ## 1. Charts pushed forward along a local homeomorphism -/

section PushedForwardCharts

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {M' : Type*} [TopologicalSpace M']
  {f : M → M'} (hf : IsLocalHomeomorph f)

include hf in
/-- If `f` has `C^n` local deck transformations, then a local inverse of `f` composed with `f`
is `C^n` wherever it is defined. -/
theorem contMDiffAt_localInverseAt_comp
    (hdeck : ∀ z w, f z = f w →
      ∃ φ : M → M, ContMDiffAt I I n φ z ∧ φ z = w ∧ f ∘ φ =ᶠ[𝓝 z] f)
    {x z : M} (hz : f z ∈ (hf.localInverseAt x).source) :
    ContMDiffAt I I n (hf.localInverseAt x ∘ f) z := by
  set L := hf.localInverseAt x
  obtain ⟨φ, hφ, hφz, hfφ⟩ := hdeck z (L (f z)) (hf.apply_localInverseAt_of_mem hz).symm
  have hmem : ∀ᶠ z' in 𝓝 z, φ z' ∈ L.target :=
    hφ.continuousAt.preimage_mem_nhds (hφz ▸ L.open_target.mem_nhds (L.map_source hz))
  refine hφ.congr_of_eventuallyEq ?_
  filter_upwards [hmem, hfφ] with z' hz' hfz'
  have hL : L (L.symm (φ z')) = φ z' := L.right_inv hz'
  rw [hf.localInverseAt_symm] at hL
  simpa [← hfz'] using hL

variable {g : M' → M} (hg : Function.RightInverse g f)

/-- The charts that a local homeomorphism `f` with `C^n` local deck transformations pushes
forward from a `C^n` manifold form a `C^n` manifold. -/
theorem isManifold_chartedSpaceOfRightInverse [IsManifold I n M]
    (hdeck : ∀ z w, f z = f w →
      ∃ φ : M → M, ContMDiffAt I I n φ z ∧ φ z = w ∧ f ∘ φ =ᶠ[𝓝 z] f) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    IsManifold I n M' := by
  let := hf.chartedSpaceOfRightInverse (H := H) hg
  refine isManifold_of_contDiffOn I n M' ?_
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ u hu
  set La := hf.localInverseAt (g p)
  set Lb := hf.localInverseAt (g q)
  set φa := chartAt H (g p)
  set φb := chartAt H (g q)
  have hLa : ⇑La.symm = f := hf.localInverseAt_symm _
  obtain ⟨⟨⟨hva, -⟩, hvLb, hvφb⟩, huI⟩ :
      ((I.symm u ∈ φa.target ∧ φa.symm (I.symm u) ∈ La.target) ∧
        f (φa.symm (I.symm u)) ∈ Lb.source ∧ Lb (f (φa.symm (I.symm u))) ∈ φb.source) ∧
      u ∈ range I := by
    simpa only [mfld_simps, hLa] using hu
  set z := φa.symm (I.symm u)
  have hz : z ∈ φa.source := φa.map_target hva
  have key := (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (g p))
    (IsManifold.chart_mem_maximalAtlas (g q)) hz hvφb).1
    (contMDiffAt_localInverseAt_comp hf hdeck hvLb) |>.2
  have hu' : φa.extend I z = u := by
    simp [z, φa.right_inv hva, I.right_inv huI]
  rw [hu'] at key
  refine (key.mono inter_subset_right).congr_of_mem (fun y _ ↦ ?_) hu
  simp only [mfld_simps, hLa]
  rfl

/-- A local homeomorphism with `C^n` local deck transformations is `C^n` for the charts it
pushes forward from a `C^n` manifold. -/
theorem contMDiff_chartedSpaceOfRightInverse [IsManifold I n M]
    (hdeck : ∀ z w, f z = f w →
      ∃ φ : M → M, ContMDiffAt I I n φ z ∧ φ z = w ∧ f ∘ φ =ᶠ[𝓝 z] f) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    ContMDiff I I n f := by
  let := hf.chartedSpaceOfRightInverse (H := H) hg
  have := isManifold_chartedSpaceOfRightInverse hf hg hdeck
  intro z
  have hz : f z ∈ (chartAt H (f z)).source := mem_chart_source H (f z)
  obtain ⟨hzL, hzφ⟩ := hz
  have key := (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z)
    (IsManifold.chart_mem_maximalAtlas (g (f z))) (mem_chart_source H z) hzφ).1
    (contMDiffAt_localInverseAt_comp hf hdeck hzL) |>.2
  exact (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z)
    (IsManifold.chart_mem_maximalAtlas (f z)) (mem_chart_source H z)
    (mem_chart_source H (f z))).2 ⟨hf.continuous.continuousAt, key⟩

/-- A local inverse of a local homeomorphism with `C^n` local deck transformations is `C^n` on
its source, for the charts the map pushes forward from a `C^n` manifold. -/
theorem contMDiffOn_localInverseAt [IsManifold I n M]
    (hdeck : ∀ z w, f z = f w →
      ∃ φ : M → M, ContMDiffAt I I n φ z ∧ φ z = w ∧ f ∘ φ =ᶠ[𝓝 z] f)
    (x : M) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    ContMDiffOn I I n (hf.localInverseAt x) (hf.localInverseAt x).source := by
  let := hf.chartedSpaceOfRightInverse (H := H) hg
  have := isManifold_chartedSpaceOfRightInverse hf hg hdeck
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  set L := hf.localInverseAt x
  set La := hf.localInverseAt (g y)
  set φa := chartAt H (g y)
  have hyc : y ∈ (chartAt H y).source := mem_chart_source H y
  have hyLa : y ∈ La.source := hyc.1
  have hLa : ContMDiffAt I I n La y := by
    have hc := (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := n) (g y)) (φa.map_source hyc.2)).comp y
      (contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := I) (n := n) y) hyc)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt H y).open_source.mem_nhds hyc] with y' hy'
    exact (φa.left_inv hy'.2).symm
  have hLf : ContMDiffAt I I n (L ∘ f) (La y) :=
    contMDiffAt_localInverseAt_comp hf hdeck (by rwa [hf.apply_localInverseAt_of_mem hyLa])
  refine (hLf.comp y hLa).congr_of_eventuallyEq ?_
  filter_upwards [La.open_source.mem_nhds hyLa] with y' hy'
  exact congrArg L (hf.apply_localInverseAt_of_mem hy').symm

/-- A local homeomorphism with `C^n` local deck transformations is a `C^n` local
diffeomorphism for the charts it pushes forward from a `C^n` manifold. -/
theorem isLocalDiffeomorph_chartedSpaceOfRightInverse [IsManifold I n M]
    (hdeck : ∀ z w, f z = f w →
      ∃ φ : M → M, ContMDiffAt I I n φ z ∧ φ z = w ∧ f ∘ φ =ᶠ[𝓝 z] f) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    IsLocalDiffeomorph I I n f := by
  let := hf.chartedSpaceOfRightInverse (H := H) hg
  intro x
  set L := hf.localInverseAt x
  have hLs : ⇑L.symm = f := hf.localInverseAt_symm x
  let Φ : PartialDiffeomorph I I M M' n :=
    { toPartialEquiv := L.symm.toPartialEquiv.copy f hLs L rfl L.target rfl L.source rfl
      open_source := L.open_target
      open_target := L.open_source
      contMDiffOn_toFun := (contMDiff_chartedSpaceOfRightInverse hf hg hdeck).contMDiffOn
      contMDiffOn_invFun := contMDiffOn_localInverseAt hf hg hdeck x }
  exact Φ.isLocalDiffeomorphAt I I n hf.self_mem_localInverseAt_target

end PushedForwardCharts

/-! ## 2. The square torus: topology and projection (T1, T2) -/

/-- Producer T1. -/
theorem square_torus_topology : SquareTorusTopologyContract := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine ⟨?_, ?_, ⟨SquareTorus.proj 0⟩⟩
  · exact inferInstanceAs (CompactSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
  · exact inferInstanceAs (T2Space (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

/-- A product of two local homeomorphisms is a local homeomorphism. -/
theorem isLocalHomeomorph_prodMap {X Y X' Y' : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y'] {f : X → X'} {g : Y → Y'}
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Prod.map f g) := by
  rintro ⟨x, y⟩
  obtain ⟨e₁, hx, rfl⟩ := hf x
  obtain ⟨e₂, hy, rfl⟩ := hg y
  exact ⟨e₁.prod e₂, ⟨hx, hy⟩, rfl⟩

/-- Producer T2. -/
theorem square_torus_proj : SquareTorusProjContract := by
  have h₁ : IsLocalHomeomorph ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isLocalHomeomorph_coe 1
  have h₃ := (isLocalHomeomorph_prodMap h₁ h₁).comp
    Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph
  refine ⟨h₃, ?_⟩
  intro p
  obtain ⟨p₁, p₂⟩ : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) := p
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective p₁
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective p₂
  exact ⟨⟨a, b⟩, rfl⟩

/-! ## 3. Deck translations and the complex manifold (T3) -/

/-- Two points with the same image differ by a period of the projection. -/
theorem SquareTorus.proj_add_of_proj_eq {z w : ℂ}
    (h : SquareTorus.proj z = SquareTorus.proj w) (u : ℂ) :
    SquareTorus.proj (u + (w - z)) = SquareTorus.proj u := by
  have h₁ : ((z.re : ℝ) : AddCircle (1 : ℝ)) = (w.re : AddCircle (1 : ℝ)) :=
    congrArg (Prod.fst : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) h
  have h₂ : ((z.im : ℝ) : AddCircle (1 : ℝ)) = (w.im : AddCircle (1 : ℝ)) :=
    congrArg (Prod.snd : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) h
  refine Prod.ext ?_ ?_
  · change (((u + (w - z)).re : ℝ) : AddCircle (1 : ℝ)) = (u.re : AddCircle (1 : ℝ))
    rw [Complex.add_re, Complex.sub_re, AddCircle.coe_add, AddCircle.coe_sub, h₁, sub_self,
      add_zero]
  · change (((u + (w - z)).im : ℝ) : AddCircle (1 : ℝ)) = (u.im : AddCircle (1 : ℝ))
    rw [Complex.add_im, Complex.sub_im, AddCircle.coe_add, AddCircle.coe_sub, h₂, sub_self,
      add_zero]

/-- The deck transformations of the projection are translations, smooth over any scalar
field of the model. -/
theorem SquareTorus.proj_deck {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
    (z w : ℂ) (h : SquareTorus.proj z = SquareTorus.proj w) :
    ∃ φ : ℂ → ℂ, ContMDiffAt 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) ∞ φ z ∧ φ z = w ∧
      SquareTorus.proj ∘ φ =ᶠ[𝓝 z] SquareTorus.proj :=
  ⟨fun u => u + (w - z),
    ((contDiff_id.add contDiff_const).contMDiff : ContMDiff 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) ∞
      fun u : ℂ => u + (w - z)).contMDiffAt,
    add_sub_cancel z w, Filter.Eventually.of_forall (SquareTorus.proj_add_of_proj_eq h)⟩

/-- Producer T3. -/
theorem square_torus_manifold (hp : SquareTorusProjContract) : SquareTorusManifoldContract hp :=
  isManifold_chartedSpaceOfRightInverse hp.1 hp.2.hasRightInverse.choose_spec
    (fun z w h => SquareTorus.proj_deck (𝕜 := ℂ) z w h)

/-- For the real structure of its charts, the projection is a local diffeomorphism. -/
theorem square_torus_proj_isLocalDiffeomorph (hp : SquareTorusProjContract) :
    letI : ChartedSpace ℂ SquareTorus := squareTorusChartedSpace hp
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ SquareTorus.proj :=
  isLocalDiffeomorph_chartedSpaceOfRightInverse hp.1 hp.2.hasRightInverse.choose_spec
    (fun z w h => SquareTorus.proj_deck (𝕜 := ℝ) z w h)

/-! ## 4. The canonical complex structure in the model fibre -/

section ModelFibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

omit [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- The derivative of the preferred chart at its base point is the identity of the model. -/
theorem mfderiv_chartAt_self (x : N) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x v = v := by
  have h := mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := x)
  have hv := congrArg (fun L => L v) h
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x) v = v at hv
  exact hv

/-- In the model fibre the canonical complex structure is multiplication by `i`. -/
theorem canonicalRealTangentJ_eq_smul (x : N) (v : E) :
    (ComplexManifold.canonicalRealTangentJ (E := E) (M := N) x v : E) = Complex.I • v := by
  have hc : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ N :=
    IsManifold.chart_mem_maximalAtlas x
  have h := ComplexManifold.chartDerivative_canonicalRealTangentJ hc (mem_chart_source E x) v
  have key : ∀ D : E →L[ℝ] E, (∀ w : E, D w = w) → ∀ a : E, D a = Complex.I • D v →
      a = Complex.I • v := by
    intro D hD a ha
    rwa [hD, hD] at ha
  exact key (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x) (mfderiv_chartAt_self x) _ h

end ModelFibre

/-! ## 5. The standard form of the plane -/

/-- A fixed complex linear identification of the plane with the model `Model 1`. -/
def planeModel : ℂ ≃L[ℂ] Model 1 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The potential of the standard form: the squared norm read in `Model 1`. -/
def planePotential (z : ℂ) : ℝ := ‖planeModel z‖ ^ 2

/-- The potential is smooth. -/
theorem planePotential_contMDiff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ planePotential := by
  have h : ContDiff ℝ ∞ fun z : ℂ => ‖planeModel z‖ ^ 2 :=
    (contDiff_norm_sq ℂ).comp
      ((planeModel : ℂ →L[ℂ] Model 1).restrictScalars ℝ).contDiff
  exact h.contMDiff

/-- The derivative of the linear identification is itself. -/
theorem mfderiv_planeModel (y a : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Model 1) planeModel.toHomeomorph.toOpenPartialHomeomorph y a =
      planeModel a := by
  let Lr : ℂ →L[ℝ] Model 1 := (planeModel : ℂ →L[ℂ] Model 1).restrictScalars ℝ
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Model 1) Lr y a = planeModel a
  rw [mfderiv_eq_fderiv, Lr.fderiv]
  rfl

/-- The linear identification is a standard chart for the canonical complex structure of the
plane. -/
theorem isStandardChartFor_planeModel :
    IsStandardChartFor (ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := ℂ)) 1
      planeModel.toHomeomorph.toOpenPartialHomeomorph := by
  let Lr : ℂ →L[ℝ] Model 1 := (planeModel : ℂ →L[ℂ] Model 1).restrictScalars ℝ
  let Ls : Model 1 →L[ℝ] ℂ := (planeModel.symm : Model 1 →L[ℂ] ℂ).restrictScalars ℝ
  have hLr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Model 1) ∞ Lr := Lr.contDiff.contMDiff
  have hLs : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℂ) ∞ Ls := Ls.contDiff.contMDiff
  refine ⟨hLr.contMDiffOn, hLs.contMDiffOn, ?_⟩
  intro y _ (v : ℂ)
  have hJ : (ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := ℂ) y v : ℂ) =
      Complex.I • v := canonicalRealTangentJ_eq_smul y v
  exact (mfderiv_planeModel y _).trans ((congrArg planeModel hJ).trans
    ((planeModel.map_smul Complex.I v).trans
      (congrArg (complexJ 1) (mfderiv_planeModel y v)).symm))

/-- The standard form of the plane: `ddᶜ` of the potential. -/
def planeForm : DifferentialForm 𝓘(ℝ, ℂ) ℂ 2 :=
  manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := ℂ)) planePotential
    planePotential_contMDiff

/-- The standard form in the linear chart. -/
theorem planeForm_apply (y v w : ℂ) :
    planeForm y ![v, w] =
      ddC (fun u : Model 1 => ‖u‖ ^ 2) (planeModel y) ![planeModel v, planeModel w] := by
  have h := manifoldDdc_apply_of_isStandardChartFor
    (ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := ℂ)) isStandardChartFor_planeModel
    planePotential_contMDiff (y := y) (Set.mem_univ y) v w
  have hcomp : planePotential ∘ planeModel.toHomeomorph.toOpenPartialHomeomorph.symm =
      fun u : Model 1 => ‖u‖ ^ 2 := by
    funext u
    simp [planePotential]
  rw [hcomp] at h
  exact h.trans (congrArg₂
    (fun a b : Model 1 => ddC (fun u : Model 1 => ‖u‖ ^ 2) (planeModel y) ![a, b])
    (mfderiv_planeModel y v) (mfderiv_planeModel y w))

/-- The flat `ddᶜ` of the squared norm does not depend on the base point. -/
theorem ddC_norm_sq_translation {n : ℕ} (x x' v w : Model n) :
    ddC (fun y : Model n => ‖y‖ ^ 2) x ![v, w] =
      ddC (fun y : Model n => ‖y‖ ^ 2) x' ![v, w] := by
  have hH : ∀ p : Model n, fderiv ℝ (2 • ⇑(innerSL ℝ (E := Model n))) p = 2 • innerSL ℝ := by
    intro p
    change fderiv ℝ (⇑(2 • innerSL ℝ (E := Model n))) p = _
    exact (2 • innerSL ℝ (E := Model n)).fderiv
  rw [ddC_apply, ddC_apply, fderiv_norm_sq, hH, hH]

/-- The standard form is invariant under translations. -/
theorem planeForm_translation (c y v w : ℂ) :
    planeForm (y + c) ![v, w] = planeForm y ![v, w] := by
  rw [planeForm_apply, planeForm_apply]
  exact ddC_norm_sq_translation _ _ _ _

/-- The standard form is invariant under multiplication by `i`. -/
theorem planeForm_real11 (y v w : ℂ) :
    planeForm y ![Complex.I • v, Complex.I • w] = planeForm y ![v, w] := by
  have h := isReal11_manifoldDdc (E := ℂ) (N := ℂ) planePotential_contMDiff y v w
  exact (congrArg₂ (fun a b : ℂ => planeForm y ![a, b])
    (canonicalRealTangentJ_eq_smul (N := ℂ) y v)
    (canonicalRealTangentJ_eq_smul (N := ℂ) y w)).symm.trans h

/-- The standard form is positive. -/
theorem planeForm_pos (y v : ℂ) (hv : v ≠ 0) : 0 < planeForm y ![v, Complex.I • v] := by
  rw [planeForm_apply, planeModel.map_smul]
  have h := ddC_norm_sq (planeModel y) (planeModel v)
  have hne : planeModel v ≠ 0 := fun h0 => hv (by simpa using h0)
  have hpos : 0 < ‖planeModel v‖ := norm_pos_iff.mpr hne
  exact lt_of_lt_of_eq (by positivity) h.symm

/-- Translations of the plane as diffeomorphisms of its real structure. -/
def planeTranslation (c : ℂ) : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toEquiv := Equiv.addRight c
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

/-- The derivative of a translation is the identity. -/
theorem mfderiv_planeTranslation (c y a : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (planeTranslation c) y a = a := by
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u : ℂ => u + c) y a = a
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  rfl

/-! ## 6. The torus form (T4) -/

/-- The charts of the torus, for the proved projection contract. -/
@[instance_reducible]
def squareTorusCharts : ChartedSpace ℂ SquareTorus :=
  squareTorusChartedSpace square_torus_proj

attribute [local instance] squareTorusCharts

/-- The torus is a complex manifold for these charts. -/
theorem squareTorus_isManifold : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus :=
  square_torus_manifold square_torus_proj

attribute [local instance] squareTorus_isManifold

/-- The underlying real manifold of the torus. -/
theorem squareTorus_realIsManifold : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus :=
  ComplexManifold.realIsManifold

attribute [local instance] squareTorus_realIsManifold

/-- The projection is a local diffeomorphism of the real structures. -/
theorem squareTorus_proj_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ SquareTorus.proj :=
  square_torus_proj_isLocalDiffeomorph square_torus_proj

/-- Read in the preferred chart at its image, the projection is a translation near each
point. -/
theorem chartAt_comp_proj_eventuallyEq (z : ℂ) :
    (chartAt ℂ (SquareTorus.proj z)) ∘ SquareTorus.proj =ᶠ[𝓝 z]
      fun u : ℂ => u + (chartAt ℂ (SquareTorus.proj z) (SquareTorus.proj z) - z) := by
  have hf : IsLocalHomeomorph SquareTorus.proj := square_torus_proj.1
  let g : SquareTorus → ℂ := Classical.choose square_torus_proj.2.hasRightInverse
  have hg : Function.RightInverse g SquareTorus.proj :=
    Classical.choose_spec square_torus_proj.2.hasRightInverse
  let L := hf.localInverseAt (g (SquareTorus.proj z))
  have hchart : ∀ q : SquareTorus, chartAt ℂ (SquareTorus.proj z) q = L q := fun q => rfl
  have hzL : SquareTorus.proj z ∈ L.source := by
    have h := hf.apply_self_mem_localInverseAt_source (x := g (SquareTorus.proj z))
    rwa [hg (SquareTorus.proj z)] at h
  have hw : SquareTorus.proj (L (SquareTorus.proj z)) = SquareTorus.proj z :=
    hf.apply_localInverseAt_of_mem hzL
  have hmem : ∀ᶠ u in 𝓝 z, u + (L (SquareTorus.proj z) - z) ∈ L.target := by
    have hcont : ContinuousAt (fun u : ℂ => u + (L (SquareTorus.proj z) - z)) z :=
      (continuous_id.add continuous_const).continuousAt
    refine hcont.preimage_mem_nhds ?_
    have hz : z + (L (SquareTorus.proj z) - z) = L (SquareTorus.proj z) := add_sub_cancel z _
    rw [hz]
    exact L.open_target.mem_nhds (L.map_source hzL)
  filter_upwards [hmem] with u hu
  have hL : L (L.symm (u + (L (SquareTorus.proj z) - z))) = u + (L (SquareTorus.proj z) - z) :=
    L.right_inv hu
  rw [hf.localInverseAt_symm, SquareTorus.proj_add_of_proj_eq hw.symm u] at hL
  exact hL

/-- The derivative of the projection is the identity of the model fibre. -/
theorem mfderiv_squareTorus_proj (z a : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SquareTorus.proj z a = a := by
  have hproj : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SquareTorus.proj z :=
    squareTorus_proj_isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (SquareTorus.proj z))
      (SquareTorus.proj z) :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _)
  have hcomp := mfderiv_comp z hc hproj
  have hτ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun u : ℂ => u + (chartAt ℂ (SquareTorus.proj z) (SquareTorus.proj z) - z)) z
      (ContinuousLinearMap.id ℝ ℂ) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id z).add_const _)
  have h2 := (hτ.congr_of_eventuallyEq_abuse (chartAt_comp_proj_eventuallyEq z)).mfderiv
  have key : ∀ A B C : ℂ →L[ℝ] ℂ, C = A.comp B → C = ContinuousLinearMap.id ℝ ℂ →
      (∀ w, A w = w) → B a = a := by
    intro A B C h1 h2 hA
    have h3 := congrArg (fun D : ℂ →L[ℝ] ℂ => D a) (h1.symm.trans h2)
    simpa [hA] using h3
  exact key _ _ _ hcomp h2 (mfderiv_chartAt_self (N := SquareTorus) (SquareTorus.proj z))

/-- The standard form satisfies the descent condition of the projection. -/
theorem planeForm_descends (x y : ℂ) (h : SquareTorus.proj x = SquareTorus.proj y) :
    h ▸ (planeForm x).compContinuousLinearMap
        (squareTorus_proj_isLocalDiffeomorph.mfderivToContinuousLinearEquiv
          (by simp) x).symm.toContinuousLinearMap =
      (planeForm y).compContinuousLinearMap
        (squareTorus_proj_isLocalDiffeomorph.mfderivToContinuousLinearEquiv
          (by simp) y).symm.toContinuousLinearMap := by
  obtain ⟨c, rfl⟩ : ∃ c, x = y + c := ⟨x - y, by ring⟩
  have hper : ∀ u, SquareTorus.proj (u + c) = SquareTorus.proj u := by
    intro u
    have h1 := SquareTorus.proj_add_of_proj_eq h.symm u
    simpa using h1
  have hcomp : SquareTorus.proj ∘ (planeTranslation c : ℂ → ℂ) = SquareTorus.proj :=
    funext hper
  refine DifferentialForm.comp_inverse_mfderiv_eq_of_fiber_preserving (fun u => planeForm u)
    squareTorus_proj_isLocalDiffeomorph (planeTranslation c) hcomp (fun u v => ?_) y
  have hv : (fun i => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (planeTranslation c) u (v i)) =
      ![v 0, v 1] := by
    funext i
    fin_cases i <;> exact mfderiv_planeTranslation c u _
  have hv' : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  conv_rhs => rw [hv']
  exact planeForm_translation c u (v 0) (v 1)

/-- The form of the torus: the descent of the standard form of the plane. -/
def torusForm : DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 2 :=
  DifferentialForm.descend planeForm squareTorus_proj_isLocalDiffeomorph square_torus_proj.2
    planeForm_descends

/-- The torus form over a point of the plane is the standard form. -/
theorem torusForm_proj (z a b : ℂ) :
    torusForm (SquareTorus.proj z) ![a, b] = planeForm z ![a, b] := by
  have h := DifferentialForm.descend_pullback planeForm squareTorus_proj_isLocalDiffeomorph
    square_torus_proj.2 planeForm_descends
  have h1 := congrArg (fun γ : DifferentialForm 𝓘(ℝ, ℂ) ℂ 2 => γ z ![a, b]) h
  have h2 : torusForm (SquareTorus.proj z)
      (fun i => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SquareTorus.proj z (![a, b] i)) =
      planeForm z ![a, b] := h1
  have hvec : (fun i => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SquareTorus.proj z (![a, b] i)) =
      ![a, b] := by
    funext i
    fin_cases i <;> exact mfderiv_squareTorus_proj z _
  exact (congrArg (fun m => torusForm (SquareTorus.proj z) m) hvec).symm.trans h2

/-- The torus form is a real `(1,1)`-form. -/
theorem torusForm_isReal11 : IsReal11 torusForm := by
  intro p (v : ℂ) (w : ℂ)
  obtain ⟨z, rfl⟩ := square_torus_proj.2 p
  have hv := canonicalRealTangentJ_eq_smul (N := SquareTorus) (SquareTorus.proj z) v
  have hw := canonicalRealTangentJ_eq_smul (N := SquareTorus) (SquareTorus.proj z) w
  exact (congrArg₂ (fun a b : ℂ => torusForm (SquareTorus.proj z) ![a, b]) hv hw).trans
    ((torusForm_proj z _ _).trans ((planeForm_real11 z v w).trans (torusForm_proj z v w).symm))

/-- The torus form is positive. -/
theorem torusForm_posAt (p : SquareTorus) : PosAt torusForm p := by
  obtain ⟨z, rfl⟩ := square_torus_proj.2 p
  intro (v : ℂ) hv
  have hJ := canonicalRealTangentJ_eq_smul (N := SquareTorus) (SquareTorus.proj z) v
  exact lt_of_lt_of_eq (planeForm_pos z v hv) ((torusForm_proj z v (Complex.I • v)).symm.trans
    (congrArg (fun b : ℂ => torusForm (SquareTorus.proj z) ![v, b]) hJ).symm)

/-- Producer T4. -/
theorem square_torus_form (hp : SquareTorusProjContract)
    (hm : SquareTorusManifoldContract hp) : SquareTorusFormContract hp hm :=
  ⟨torusForm, torusForm_isReal11, torusForm_posAt⟩

/-! ## 7. The witness functions -/

/-- The witness potential vanishes initially. -/
theorem torusPotential_zero : torusPotential 0 = 0 := by
  unfold torusPotential
  rw [add_zero]
  ring

/-- The derivative of the map `s ↦ 2 + s`. -/
theorem hasDerivAt_two_add (τ : ℝ) : HasDerivAt (fun s : ℝ => 2 + s) 1 τ :=
  (hasDerivAt_id τ).const_add 2

/-- The derivative of `s ↦ log (2 + s)`. -/
theorem hasDerivAt_log_two_add {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (fun s : ℝ => Real.log (2 + s)) ((2 + τ)⁻¹ * 1) τ :=
  (Real.hasDerivAt_log (by linarith : (2 + τ) ≠ 0)).comp τ (hasDerivAt_two_add τ)

/-- The time derivative of the witness potential is the witness speed. -/
theorem hasDerivAt_torusPotential {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt torusPotential (torusSpeed τ) τ := by
  have hne : (2 + τ) ≠ 0 := by linarith
  have h3 : HasDerivAt torusPotential
      (2 * (1 * Real.log (2 + τ) + (2 + τ) * ((2 + τ)⁻¹ * 1) - 1)) τ :=
    ((((hasDerivAt_two_add τ).mul (hasDerivAt_log_two_add hτ)).sub
      (hasDerivAt_two_add τ)).sub_const (2 * Real.log 2 - 2)).const_mul 2
  refine h3.congr_deriv ?_
  unfold torusSpeed
  rw [mul_one, mul_inv_cancel₀ hne]
  ring

/-- The time derivative of the witness speed. -/
theorem hasDerivAt_torusSpeed {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt torusSpeed (2 * (2 + τ)⁻¹) τ := by
  have h := (hasDerivAt_log_two_add hτ).const_mul 2
  rw [mul_one] at h
  exact h

/-- The range of the witness speed on an interval. -/
theorem torusSpeed_range {T τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) :
    0 ≤ torusSpeed τ ∧ torusSpeed τ ≤ 2 * Real.log (2 + T) := by
  unfold torusSpeed
  have h1 : 0 ≤ Real.log (2 + τ) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 + τ) ≤ Real.log (2 + T) := Real.log_le_log (by linarith) (by linarith)
  constructor <;> linarith

/-- Gate item: the calculus of the witness potential. -/
theorem torus_potential_calculus : TorusPotentialCalculus :=
  ⟨torusPotential_zero, fun _ hτ => hasDerivAt_torusPotential hτ,
    fun _ _ hτ hτT => torusSpeed_range hτ hτT⟩

/-- Gate item: the slab bound of the witness potential, from the mean value inequality. -/
theorem torus_potential_slab_bound : TorusPotentialSlabBound := by
  intro T hT τ hτ
  have hlog : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith)
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := torusPotential) (f' := torusSpeed) (C := 2 * Real.log (2 + T))
    (fun s hs => (hasDerivAt_torusPotential hs.1).hasDerivWithinAt)
    (fun s hs => by
      have hr := torusSpeed_range hs.1 hs.2
      rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact hr.2)
    (left_mem_Icc.mpr hT.le) hτ
  rw [torusPotential_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hτ.1] at h
  have h2 : 2 * Real.log (2 + T) * τ ≤ 2 * Real.log (2 + T) * T :=
    mul_le_mul_of_nonneg_left hτ.2 (by linarith)
  linarith

/-! ## 8. The hypotheses of contracts 8 and 9 at the witness -/

/-- A positive form is semipositive. -/
theorem semiposAt_of_posAt {η : DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 2} {x : SquareTorus}
    (h : PosAt η x) : SemiposAt η x := by
  intro u
  by_cases hu : u = 0
  · rw [hu]
    exact le_of_eq ((η x).map_coord_zero 0 rfl).symm
  · exact (h u hu).le

/-- The volume ratio of a positive form with itself. -/
theorem torus_volumeRatio_self (η : DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 2)
    (h11 : IsReal11 η) (hpos : ∀ x, PosAt η x) (x : SquareTorus) :
    volumeRatio η η x = 1 :=
  ((pointwise_scaling.{0, 0} ℂ SquareTorus η η η x 1 one_pos).2.2 h11 (hpos x)).1

/-- The volume ratio of a scaled form: the scale to the power `finrank ℂ ℂ = 1`. -/
theorem torus_volumeRatio_smul (η : DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 2)
    (h11 : IsReal11 η) (hpos : ∀ x, PosAt η x) {c : ℝ} (hc : 0 < c) (x : SquareTorus) :
    volumeRatio (c • η) η x = c := by
  have h1 : volumeRatio (c • η) η x = c ^ Module.finrank ℂ ℂ * volumeRatio η η x :=
    (pointwise_scaling.{0, 0} ℂ SquareTorus η η η x c hc).1
  rw [h1, torus_volumeRatio_self η h11 hpos, Module.finrank_self, pow_one, mul_one]

/-- The relative trace against a scaled form. -/
theorem torus_relTrace_smul (η : DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 2)
    (h11 : IsReal11 η) (hpos : ∀ x, PosAt η x) {c : ℝ} (hc : 0 < c) (x : SquareTorus) :
    relTrace (c • η) η x = c⁻¹ := by
  have h := pointwise_scaling.{0, 0} ℂ SquareTorus η η η x c hc
  have h1 : relTrace (c • η) η x = c⁻¹ * relTrace η η x := h.2.1
  have h2 : relTrace η η x = (Module.finrank ℂ ℂ : ℝ) := (h.2.2 h11 (hpos x)).2
  rw [h1, h2, Module.finrank_self, Nat.cast_one, mul_one]

/-- The eighteen hypotheses of contracts 8 and 9 at the witness, for the proved charts. -/
theorem torus_witness (η : DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 2) (h11 : IsReal11 η)
    (hpos : ∀ x, PosAt η x) (T : ℝ) (hT : 0 < T) :
    let J := ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := SquareTorus)
    let α : ℝ → DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 2 := fun τ => (2 + τ) • η
    let φ : ℝ → SquareTorus → ℝ := fun τ _ => torusPotential τ
    let v : ℝ → SquareTorus → ℝ := fun τ _ => torusSpeed τ
    let ψ : SquareTorus → ℝ := fun _ => 0
    ∃ (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (v τ))
      (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ),
      (1 ≤ 2 + T) ∧ (0 < (Module.finrank ℂ ℂ : ℝ)) ∧
      (∀ τ, IsReal11 (α τ)) ∧ (∀ x, SemiposAt η x) ∧
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, SemiposAt (α τ - η) x) ∧
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, SemiposAt ((2 + T) • η - α τ) x) ∧
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, SemiposAt (α τ - η - (1 : ℝ) • η) x) ∧
      (∀ x, SemiposAt (η + (0 : ℝ) • η) x) ∧
      ContinuousOn (fun p : ℝ × SquareTorus => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × SquareTorus => v p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, PosAt (α τ + manifoldDdc J (φ τ) (hφ τ)) x) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x) (v τ x) (Icc (0 : ℝ) T) τ) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        v τ x = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) η x / 1)) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => v s x)
          (2 * relTrace (α τ + manifoldDdc J (φ τ) (hφ τ))
            (η + manifoldDdc J (v τ) (hv τ)) x) (Icc (0 : ℝ) T) τ) ∧
      (∀ x, PosAt (η + manifoldDdc J ψ hψ) x) ∧
      (∀ x, volumeRatio (η + manifoldDdc J ψ hψ) η x = Real.exp (ψ x) * 1) ∧
      (∀ x, |ψ x| ≤ 0) ∧ (∀ x, |φ 0 x| ≤ 0) := by
  dsimp only
  have hz : ∀ (c : ℝ) (h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun _ : SquareTorus => c)),
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := SquareTorus))
        (fun _ : SquareTorus => c) h = 0 := fun c h => manifoldDdc_const _ c h
  have hsemi : ∀ x, SemiposAt η x := fun x => semiposAt_of_posAt (hpos x)
  refine ⟨fun _ => contMDiff_const, fun _ => contMDiff_const, contMDiff_const, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · simp
  · exact fun τ => isReal11_smul (2 + τ) h11
  · exact hsemi
  · intro τ hτ x u
    rw [form_sub_apply, form_smul_apply]
    nlinarith [hsemi x u, mul_nonneg hτ.1 (hsemi x u)]
  · intro τ hτ x u
    rw [form_sub_apply, form_smul_apply, form_smul_apply]
    nlinarith [hsemi x u, mul_nonneg (sub_nonneg.mpr hτ.2) (hsemi x u)]
  · intro τ hτ x u
    rw [form_sub_apply, form_sub_apply, form_smul_apply, form_smul_apply]
    nlinarith [hsemi x u, mul_nonneg hτ.1 (hsemi x u)]
  · intro x u
    rw [form_add_apply, form_smul_apply]
    nlinarith [hsemi x u]
  · have hc : ContinuousOn torusPotential (Icc (0 : ℝ) T) := fun s hs =>
      (hasDerivAt_torusPotential hs.1).continuousAt.continuousWithinAt
    exact hc.comp continuous_fst.continuousOn fun p hp => hp.1
  · have hc : ContinuousOn torusSpeed (Icc (0 : ℝ) T) := fun s hs =>
      (hasDerivAt_torusSpeed hs.1).continuousAt.continuousWithinAt
    exact hc.comp continuous_fst.continuousOn fun p hp => hp.1
  · intro τ hτ x
    rw [hz, add_zero]
    exact posAt_smul (by linarith [hτ.1]) (hpos x)
  · intro τ hτ x
    exact (hasDerivAt_torusPotential hτ.1.le).hasDerivWithinAt
  · intro τ hτ x
    rw [hz, add_zero, torus_volumeRatio_smul η h11 hpos (by linarith [hτ.1]), div_one]
    rfl
  · intro τ hτ x
    rw [hz, hz, add_zero, add_zero, torus_relTrace_smul η h11 hpos (by linarith [hτ.1])]
    exact (hasDerivAt_torusSpeed hτ.1.le).hasDerivWithinAt
  · intro x
    rw [hz, add_zero]
    exact hpos x
  · intro x
    rw [hz, add_zero, torus_volumeRatio_self η h11 hpos, Real.exp_zero, mul_one]
  · intro x
    simp
  · intro x
    rw [torusPotential_zero, abs_zero]

/-- The hypotheses of contracts 8 and 9 at the witness, for any proofs of T2 and T3. -/
theorem torus_witness_hypotheses (hp : SquareTorusProjContract)
    (hm : SquareTorusManifoldContract hp) : TorusWitnessHypotheses hp hm :=
  fun η h11 hpos T hT => torus_witness η h11 hpos T hT

/-! ## 9. The torus consumers of contracts 8 and 9 -/

/-- Consumer of contract 8: the contract applied to the witness. -/
theorem torus_potential_bound_consumer : TorusPotentialBoundConsumer := by
  intro h8 ht hp hm hform T hT τ hτ
  have hcompact : CompactSpace SquareTorus := ht.1
  obtain ⟨η, h11, hpos⟩ := hform
  obtain ⟨hφ, hv, hψ, c⟩ := torus_witness η h11 hpos T hT
  have key : ∀ τ ∈ Icc (0 : ℝ) T, ∀ _ : SquareTorus, |torusPotential τ| ≤
      0 + 2 * (2 + T) * 0 +
        (2 * (Module.finrank ℂ ℂ : ℝ) * Real.log (2 + T) + 2 * 0 + 1) * T :=
    h8 ℂ SquareTorus η η (fun τ => (2 + τ) • η) (fun _ => 1)
      (fun τ _ => torusPotential τ) hφ (fun τ _ => torusSpeed τ) (fun _ => 0) hψ
      T (2 + T) 0 0 hT c.1 h11 hpos h11 c.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 (fun _ => one_pos)
      c.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have k := key τ hτ (SquareTorus.proj 0)
  simpa only [Module.finrank_self, Nat.cast_one, mul_zero, zero_add, add_zero, mul_one]
    using k

/-- Consumer of contract 9: the contract applied to the witness and to the slab bound. -/
theorem torus_lower_bound_consumer : TorusLowerBoundConsumer := by
  intro h9 ht hp hm hform T hT τ hτ
  have hcompact : CompactSpace SquareTorus := ht.1
  obtain ⟨η, h11, hpos⟩ := hform
  obtain ⟨hφ, hv, hψ, c⟩ := torus_witness η h11 hpos T hT
  have key :
      (let n : ℝ := (Module.finrank ℂ ℂ : ℝ)
       let A : ℝ := max ((0 : ℝ) / 1) 1
       let c₀ : ℝ := Real.exp (-0 / n)
       let CG : ℝ := 2 * n * max (max (Real.log T) 0 + 2 * Real.log (4 / c₀))
         (max (Real.log (2 / (A * c₀))) 0)
       ∀ τ ∈ Ioc (0 : ℝ) T, ∀ _ : SquareTorus,
         2 * n * Real.log τ - (CG + 2 * A * ((2 * Real.log (2 + T) + 1) * T + 0)) ≤
           torusSpeed τ) :=
    h9 ℂ SquareTorus η η η η (fun τ => (2 + τ) • η) (fun _ => 1)
      (fun τ _ => torusPotential τ) hφ (fun τ _ => torusSpeed τ) hv (fun _ => 0) hψ
      T 1 0 ((2 * Real.log (2 + T) + 1) * T) 0
      hT one_pos le_rfl c.2.1 h11 hpos h11 h11 h11 c.2.2.1 c.2.2.2.1
      c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.1 (fun _ => one_pos)
      c.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun τ hτ _ => torus_potential_slab_bound T hT τ hτ)
  have k := key τ hτ (SquareTorus.proj 0)
  have hA : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
  have hl2 : max (Real.log 2) 0 = Real.log 2 :=
    max_eq_left (Real.log_nonneg (by norm_num))
  simp only [Module.finrank_self, Nat.cast_one, hA, neg_zero, Real.exp_zero, div_one,
    mul_one, add_zero, hl2] at k
  exact k

/-! ## 10. The complete gate -/

/-- Boundary clause: an empty carrier. -/
theorem empty_carrier_boundary : EmptyCarrierBoundary :=
  fun _ _ _ _ x => isEmptyElim x

/-- All twelve consumer and boundary clauses. -/
theorem all_consumers : AllConsumers :=
  ⟨torus_potential_bound_consumer, torus_lower_bound_consumer, flat_norm_square_consumer,
    hermitian_noncommuting_consumer, hermitian_noncommuting_data,
    contact_exponential_consumer, jensen_two_point_consumer, squeeze_two_point_consumer,
    manifold_norm_square_consumer, torus_first_contact_consumer, empty_carrier_boundary,
    dimension_zero_boundary⟩

/-- The torus witness: T1 to T4 and the eighteen hypotheses, all produced. -/
theorem torus_witness_producers : TorusWitnessProducers :=
  ⟨square_torus_topology, square_torus_proj, square_torus_manifold square_torus_proj,
    square_torus_form _ _, torus_witness_hypotheses _ _⟩

/-- The consumers together with the witness they rest on. -/
theorem complete_consumers : CompleteConsumers :=
  ⟨torus_witness_producers, all_consumers⟩

/-- The four literal numeric consumers with their produced data and evaluations. -/
theorem numeric_literal_consumers : NumericLiteralConsumers :=
  ⟨⟨hermitian_data_hypotheses, hermitian_literal_consumer, hermitian_numeric_evaluation⟩,
    ⟨contact_data_hypotheses, contact_literal_consumer⟩,
    ⟨jensen_data_hypotheses, jensen_literal_consumer, jensen_numeric_evaluation⟩,
    ⟨squeeze_data_hypotheses, squeeze_literal_consumer, squeeze_numeric_evaluation⟩⟩

universe uE uN uX

/-- The nine contracts. -/
theorem nine_contracts : NineContracts.{uE, uN, uX} :=
  ⟨flat_ddC_nonpos_of_isLocalMax, hermitian_trace_det, contact_exponential,
    jensen_log_volume, initial_trace_squeeze, manifoldDdc_nonpos_of_isLocalMax,
    complex_first_contact, potential_bound, integrable_lower_bound⟩

/-- The complete gate G1 to G7. -/
theorem complete_gate : CompleteGate.{uE, uN, uX} :=
  ⟨nine_contracts, function_correspondences, complete_consumers, torus_potential_calculus,
    torus_potential_slab_bound, numeric_literal_consumers⟩

end FCapacityNineConsumers

end
