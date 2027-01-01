/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates

/-!
# The evolution identity of the time derivative of the canonical potential

For a jointly smooth family of potentials `φ τ` on a complex manifold with
`ω τ = α τ + ddᶜ (φ τ) > 0`, `∂_τ α = χ`, `∂_τ φ = v` and
`v = 2 log (volumeRatio (ω τ) h / F)`, the time derivative satisfies

`∂_τ v = 2 relTrace (ω τ) (χ + ddᶜ (v τ))`.

This is the hypothesis `hEvol` of `FCapacityCanonicalApproximation.IntegrableLowerBoundContract`
(contract 9 of `RicciFlow.Analysis.Complex.FCapacityPotentialEstimates`), here a theorem
(the related development). The file contains the eight contracts of the family, four correspondences, the
consumers with their hypotheses, and the proofs of all of them.

## Main results

* `FCapacityPotentialTimeEvolution.matrixLogDetPath` (E1): Jacobi's formula for `log det`
  along a path of matrices differentiable within a set.
* `flatMixedDerivative` (E2), `flatDdcTimeDerivative` (E3), `manifoldDdcTimeDerivative` (E4):
  the time derivative commutes with two space derivatives, with the flat `ddC` and with `ddᶜ`
  on a complex manifold, for data smooth on a closed slab, one-sided at its ends.
* `formLogVolumeDerivative` (E5): the derivative of the logarithm of the volume ratio is the
  relative trace.
* `potentialTimeEvolution` (E6): the literal `hEvol`; `potentialTimeEvolutionInterior` (E7),
  `potentialTimeEvolutionClosed` (E8): its interior and closed variants.
* `evolutionCorrespondences`: the affine family, slices of a jointly smooth family, the
  normalization of the volume ratio, the derivative of the Gram matrix.
* `integrableLowerBound_of_jointSmoothness`: contract 9 with `hEvol` derived.
* `expandedEvolutionGate`: the whole family, with the produced witnesses (the scaling family
  on any complex manifold, the square torus, the quadratic solution on `Model n`, the quartic
  reference form, the path of `2 × 2` matrices) and every consumer.

## Scope

The conclusion concerns the potential equation only. Nothing is asserted about the metric
flow, about singular currents, or about any statement of the manuscript beyond this identity.
The complex model is arbitrary; the universes of the model and of the manifold are
independent; no compactness is assumed in the identity.

## Implementation notes

The file has nine parts, each in its own anonymous section. Parts 1 to 4 are the statements,
parts 5 to 9 the proofs. The derivative of the determinant is the pinned
`Matrix.fderiv_det_apply` of `DifferentialGeometry.Analysis.Calculus.Matrix.Determinant`; what
is added in part 5 is its join with derivatives within a set.
-/

/-! ## Part 1: The eight contracts -/

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation

namespace FCapacityPotentialTimeEvolution

universe uE uN uF

/-! ## 1. Leaves that use only Mathlib and the flat model -/

/-- E1 (Jacobi's formula along a path, one-sided). If the entries of a path of real square
matrices are differentiable at `τ` within `S` and the determinant at `τ` is positive, then
`log det` is differentiable there, with derivative `tr (G(τ)⁻¹ G')`. For `m = 0` both sides
are `0`. -/
def MatrixLogDetPathContract : Prop :=
  ∀ (m : ℕ) (G : ℝ → Matrix (Fin m) (Fin m) ℝ) (G' : Matrix (Fin m) (Fin m) ℝ)
    (S : Set ℝ) (τ : ℝ),
    (∀ i j, HasDerivWithinAt (fun s : ℝ => G s i j) (G' i j) S τ) →
    0 < (G τ).det →
    HasDerivWithinAt (fun s : ℝ => Real.log (G s).det) (((G τ)⁻¹ * G').trace) S τ

/-- E2 (the time derivative commutes with two space derivatives, one-sided in time). `Ψ` is
of class `C³` on the slab `Icc a b ×ˢ U`, `U` open, in the sense of derivatives within the
slab; `V` is its time derivative at `τ`. Then the second space derivative of the slice
`Ψ (s, ·)` is differentiable in `s` at `τ` within `Icc a b`, with derivative the second space
derivative of `V`. -/
def FlatMixedDerivativeContract : Prop :=
  ∀ (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : ℝ × F → ℝ) (V : F → ℝ) (U : Set F) (a b τ : ℝ),
    a < b → τ ∈ Icc a b → IsOpen U →
    ContDiffOn ℝ 3 Ψ (Icc a b ×ˢ U) →
    (∀ y ∈ U, HasDerivWithinAt (fun s : ℝ => Ψ (s, y)) (V y) (Icc a b) τ) →
    ∀ y ∈ U, ∀ p q : F,
      HasDerivWithinAt
        (fun s : ℝ => fderiv ℝ (fderiv ℝ (fun y' : F => Ψ (s, y'))) y p q)
        (fderiv ℝ (fderiv ℝ V) y p q) (Icc a b) τ

/-- E3 (the time derivative commutes with the flat `ddC`). -/
def FlatDdcTimeDerivativeContract : Prop :=
  ∀ (n : ℕ) (Ψ : ℝ × Model n → ℝ) (V : Model n → ℝ) (U : Set (Model n)) (a b τ : ℝ),
    a < b → τ ∈ Icc a b → IsOpen U →
    ContDiffOn ℝ 3 Ψ (Icc a b ×ˢ U) →
    (∀ y ∈ U, HasDerivWithinAt (fun s : ℝ => Ψ (s, y)) (V y) (Icc a b) τ) →
    ∀ y ∈ U, ∀ p q : Model n,
      HasDerivWithinAt (fun s : ℝ => ddC (fun y' : Model n => Ψ (s, y')) y ![p, q])
        (ddC V y ![p, q]) (Icc a b) τ

/-! ## 2. Leaves on the complex manifold -/

/-- E4 (the time derivative commutes with `ddᶜ` on a complex manifold). `φ` is jointly
smooth on the closed slab; `w` is its time derivative at `τ`. Then, at every point and on
every pair of tangent vectors, `s ↦ ddᶜ (φ s)` is differentiable at `τ` within `Icc a b`,
with derivative `ddᶜ w`. -/
def ManifoldDdcTimeDerivativeContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (w : N → ℝ) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w) (a b τ : ℝ),
      a < b → τ ∈ Icc a b →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => φ p.1 p.2) (Icc a b ×ˢ univ) →
      (∀ x, HasDerivWithinAt (fun s : ℝ => φ s x) (w x) (Icc a b) τ) →
      ∀ (x : N) (u u' : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => manifoldDdc J (φ s) (hφ s) x ![u, u'])
          (manifoldDdc J w hw x ![u, u']) (Icc a b) τ

/-- E5 (the derivative of the logarithm of the volume ratio is the relative trace). A family
of two-forms whose values on every pair of tangent vectors at `x` are differentiable in the
parameter at `τ` within `S`, with derivative the values of `γ`; the form at `τ` and the
reference form are positive real `(1,1)`-forms at `x`. In complex dimension `0` both sides
are `0`. -/
def FormLogVolumeDerivativeContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (h γ : DifferentialForm 𝓘(ℝ, E) N 2) (ω₁ : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (S : Set ℝ) (τ : ℝ) (x : N),
      IsReal11 h → PosAt h x → IsReal11 (ω₁ τ) → PosAt (ω₁ τ) x →
      (∀ u u' : TangentSpace 𝓘(ℝ, E) x,
        HasDerivWithinAt (fun s : ℝ => ω₁ s x ![u, u']) (γ x ![u, u']) S τ) →
      HasDerivWithinAt (fun s : ℝ => Real.log (volumeRatio (ω₁ s) h x))
        (relTrace (ω₁ τ) γ x) S τ

/-! ## 3. The evolution identity

The binders and the last three hypotheses are those of contract 9, with the same text; the
conclusion is its hypothesis `hEvol`, with the same text. New hypotheses: `∂_τ α = χ` on
vectors, and joint smoothness on the closed slab. Not needed, and absent: compactness, the
barrier data `ζ`, `θ₀`, `ψ`, every bound, `0 < finrank`, the two continuity hypotheses. -/

/-- E6 (the literal `hEvol`): `∂_τ v = 2 tr_ω (χ + ddᶜ v)` on `(0, T]`, one-sided at `T`. -/
def PotentialTimeEvolutionContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h χ : DifferentialForm 𝓘(ℝ, E) N 2) (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (F : N → ℝ) (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ)) (T : ℝ),
      0 < T →
      IsReal11 h → (∀ x, PosAt h x) → (∀ τ, IsReal11 (α τ)) → (∀ x, 0 < F x) →
      -- `∂_τ α = χ`
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : N) (u u' : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => α s x ![u, u']) (χ x ![u, u']) (Icc (0 : ℝ) T) τ) →
      -- joint smoothness on the closed slab
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) →
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, PosAt (α τ + manifoldDdc J (φ τ) (hφ τ)) x) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x) (v τ x) (Icc (0 : ℝ) T) τ) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        v τ x = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) h x / F x)) →
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => v s x)
          (2 * relTrace (α τ + manifoldDdc J (φ τ) (hφ τ))
            (χ + manifoldDdc J (v τ) (hv τ)) x) (Icc (0 : ℝ) T) τ

/-- E7 (interior times): under the hypotheses of E6, an ordinary derivative on `(0, T)`. -/
def PotentialTimeEvolutionInteriorContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h χ : DifferentialForm 𝓘(ℝ, E) N 2) (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (F : N → ℝ) (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ)) (T : ℝ),
      0 < T →
      IsReal11 h → (∀ x, PosAt h x) → (∀ τ, IsReal11 (α τ)) → (∀ x, 0 < F x) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : N) (u u' : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => α s x ![u, u']) (χ x ![u, u']) (Icc (0 : ℝ) T) τ) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) →
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, PosAt (α τ + manifoldDdc J (φ τ) (hφ τ)) x) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x) (v τ x) (Icc (0 : ℝ) T) τ) →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        v τ x = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) h x / F x)) →
      ∀ τ ∈ Ioo (0 : ℝ) T, ∀ x,
        HasDerivAt (fun s : ℝ => v s x)
          (2 * relTrace (α τ + manifoldDdc J (φ τ) (hφ τ))
            (χ + manifoldDdc J (v τ) (hv τ)) x) τ

/-- E8 (closed slab): if `∂_τ α = χ`, `∂_τ φ = v` and the equation hold on all of `[0, T]`,
the identity holds on all of `[0, T]`; at `τ = 0` it is the right derivative. -/
def PotentialTimeEvolutionClosedContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h χ : DifferentialForm 𝓘(ℝ, E) N 2) (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (F : N → ℝ) (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ)) (T : ℝ),
      0 < T →
      IsReal11 h → (∀ x, PosAt h x) → (∀ τ, IsReal11 (α τ)) → (∀ x, 0 < F x) →
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ (x : N) (u u' : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => α s x ![u, u']) (χ x ![u, u']) (Icc (0 : ℝ) T) τ) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) →
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, PosAt (α τ + manifoldDdc J (φ τ) (hφ τ)) x) →
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x) (v τ x) (Icc (0 : ℝ) T) τ) →
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x,
        v τ x = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) h x / F x)) →
      ∀ τ ∈ Icc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => v s x)
          (2 * relTrace (α τ + manifoldDdc J (φ τ) (hφ τ))
            (χ + manifoldDdc J (v τ) (hv τ)) x) (Icc (0 : ℝ) T) τ

end FCapacityPotentialTimeEvolution

end

/-! ## Part 2: The family and the four correspondences -/

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialTimeEvolution

namespace FCapacityPotentialTimeEvolutionNative

universe uE uN uF

/-! ## 1. The whole family -/

/-- The eight contracts of the evolution identity. -/
def EvolutionContracts : Prop :=
  MatrixLogDetPathContract ∧
  FlatMixedDerivativeContract.{uF} ∧
  FlatDdcTimeDerivativeContract ∧
  ManifoldDdcTimeDerivativeContract.{uE, uN} ∧
  FormLogVolumeDerivativeContract.{uE, uN} ∧
  PotentialTimeEvolutionContract.{uE, uN} ∧
  PotentialTimeEvolutionInteriorContract.{uE, uN} ∧
  PotentialTimeEvolutionClosedContract.{uE, uN}

/-! ## 2. Correspondences -/

/-- The affine family `α₀ + s • χ` has the derivative `χ` on vectors, at every time and
within every set; and it consists of real `(1,1)`-forms if `α₀` and `χ` are. This is the
family of the manuscript, `α(t) = p^*β₀ + t p^*χ + εh`. -/
def AffineFamilyContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (α₀ χ : DifferentialForm 𝓘(ℝ, E) N 2),
      (∀ (S : Set ℝ) (τ : ℝ) (x : N) (u u' : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => (α₀ + s • χ) x ![u, u']) (χ x ![u, u']) S τ) ∧
      (IsReal11 α₀ → IsReal11 χ → ∀ s : ℝ, IsReal11 (α₀ + s • χ))

/-- Joint smoothness on the closed slab gives the slices and the time derivative: every slice
`φ τ`, `τ ∈ [a, b]`, is smooth; the time derivative within `[a, b]` exists at every such time
and point; and it is smooth in the point. So in the evolution identity `v` is determined by
`φ`, and `hφ`, `hv` on the slab are consequences. -/
def JointSmoothnessSliceContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (φ : ℝ → N → ℝ) (a b : ℝ), a < b →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => φ p.1 p.2) (Icc a b ×ˢ univ) →
      (∀ τ ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ)) ∧
      (∀ τ ∈ Icc a b, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x)
          (derivWithin (fun s : ℝ => φ s x) (Icc a b) τ) (Icc a b) τ) ∧
      (∀ τ ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun x : N => derivWithin (fun s : ℝ => φ s x) (Icc a b) τ))

/-- Normalization: twice the logarithm of the volume ratio of two positive real
`(1,1)`-forms is the difference of the logarithms of their real Gram determinants. -/
def LogVolumeRatioGramContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (ω₁ h : DifferentialForm 𝓘(ℝ, E) N 2) (x : N),
      IsReal11 ω₁ → PosAt ω₁ x → IsReal11 h → PosAt h x →
      2 * Real.log (volumeRatio ω₁ h x) =
        Real.log (twistedGram ω₁ x).det - Real.log (twistedGram h x).det

/-- The Gram matrix of a family of forms differentiable on vectors is differentiable entry by
entry, with derivative the Gram matrix of the derivative form. -/
def GramTimeDerivativeContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    ∀ (γ : DifferentialForm 𝓘(ℝ, E) N 2) (ω₁ : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (S : Set ℝ) (τ : ℝ) (x : N),
      (∀ u u' : TangentSpace 𝓘(ℝ, E) x,
        HasDerivWithinAt (fun s : ℝ => ω₁ s x ![u, u']) (γ x ![u, u']) S τ) →
      ∀ i j, HasDerivWithinAt (fun s : ℝ => twistedGram (ω₁ s) x i j)
        (twistedGram γ x i j) S τ

/-- The four correspondences. -/
def EvolutionCorrespondences : Prop :=
  AffineFamilyContract.{uE, uN} ∧ JointSmoothnessSliceContract.{uE, uN} ∧
  LogVolumeRatioGramContract.{uE, uN} ∧ GramTimeDerivativeContract.{uE, uN}

end FCapacityPotentialTimeEvolutionNative

end

/-! ## Part 3: The consumers, their hypotheses and the gate -/

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityNineConsumers
open FCapacityPotentialTimeEvolution
open FCapacityPotentialTimeEvolutionNative

namespace FCapacityPotentialTimeEvolutionConsumers

universe uE uN uF

/-! ## 1. Contract 9 without `hEvol` -/

/-- The integrable lower bound with the evolution identity derived. The text is that of
`IntegrableLowerBoundContract`; its hypothesis `hEvol` is replaced by the two hypotheses
marked NEW. Proof: `hEvol` is E6 at the same data. -/
def ContractNineFromEvolutionConsumer : Prop :=
  PotentialTimeEvolutionContract.{uE, uN} → IntegrableLowerBoundContract.{uE, uN} →
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [CompactSpace N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    let n : ℝ := (Module.finrank ℂ E : ℝ)
    ∀ (h ζ θ₀ χ : DifferentialForm 𝓘(ℝ, E) N 2) (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (F : N → ℝ) (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ))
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
      -- NEW: `∂_τ α = χ`
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : N) (u u' : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => α s x ![u, u']) (χ x ![u, u']) (Icc (0 : ℝ) T) τ) →
      -- NEW: joint smoothness on the closed slab
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) →
      (∀ x, PosAt (ζ + manifoldDdc J ψ hψ) x) →
      (∀ x, volumeRatio (ζ + manifoldDdc J ψ hψ) h x = Real.exp (ψ x) * F x) →
      (∀ x, |ψ x| ≤ Aψ) → (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, |φ τ x| ≤ C₀) →
      let A : ℝ := max (Cχ / κ) 1
      let c₀ : ℝ := Real.exp (-Aψ / n)
      let CG : ℝ := 2 * n * max (max (Real.log T) 0 + 2 * Real.log (4 / c₀))
        (max (Real.log (2 / (A * c₀))) 0)
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        2 * n * Real.log τ - (CG + 2 * A * (C₀ + Aψ)) ≤ v τ x

/-! ## 2. The scaling family: any manifold, any positive form -/

/-- The potential of the scaling family: a primitive of `scalingSpeed`. -/
def scalingPotential (n : ℕ) (c τ : ℝ) : ℝ :=
  2 * (n : ℝ) * ((c + τ) * Real.log (c + τ) - (c + τ))

/-- Its time derivative, `2 n log (c + τ)`. -/
def scalingSpeed (n : ℕ) (c τ : ℝ) : ℝ := 2 * (n : ℝ) * Real.log (c + τ)

/-- Every hypothesis of E6 at the scaling family `α τ = (c + τ) • h`, `χ = h`, `F = 1`,
`φ τ = scalingPotential`, `v τ = scalingSpeed`, for an arbitrary positive real `(1,1)`-form
`h` on an arbitrary complex manifold. To be produced: from `manifoldDdc_const`,
`pointwise_scaling` and one-variable calculus. -/
def ScalingFamilyHypotheses : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h : DifferentialForm 𝓘(ℝ, E) N 2), IsReal11 h → (∀ x, PosAt h x) →
    ∀ (c T : ℝ), 0 < c → 0 < T →
    let α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2 := fun τ => (c + τ) • h
    let φ : ℝ → N → ℝ := fun τ _ => scalingPotential (Module.finrank ℂ E) c τ
    let v : ℝ → N → ℝ := fun τ _ => scalingSpeed (Module.finrank ℂ E) c τ
    ∃ (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ)),
      (∀ τ, IsReal11 (α τ)) ∧ (∀ _ : N, (0 : ℝ) < 1) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : N) (u u' : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => α s x ![u, u']) (h x ![u, u']) (Icc (0 : ℝ) T) τ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, PosAt (α τ + manifoldDdc J (φ τ) (hφ τ)) x) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x) (v τ x) (Icc (0 : ℝ) T) τ) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        v τ x = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) h x / 1))

/-- Consumer of E6 at the scaling family, read as a normalization: the right side of the
evolution identity equals the derivative `2 n / (c + τ)` of `2 n log (c + τ)`. A wrong sign
or a wrong factor in `relTrace`, `volumeRatio` or in the identity would contradict
`pointwise_scaling`, which gives the same value independently. -/
def ScalingFamilyConsumer : Prop :=
  PotentialTimeEvolutionContract.{uE, uN} →
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    ∀ (h : DifferentialForm 𝓘(ℝ, E) N 2), IsReal11 h → (∀ x, PosAt h x) →
    ∀ (c T : ℝ), 0 < c → 0 < T →
    ∀ (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun _ : N => scalingPotential (Module.finrank ℂ E) c τ))
      (hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun _ : N => scalingSpeed (Module.finrank ℂ E) c τ)),
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x : N,
        2 * relTrace
            ((c + τ) • h +
              manifoldDdc J (fun _ : N => scalingPotential (Module.finrank ℂ E) c τ) (hφ τ))
            (h + manifoldDdc J (fun _ : N => scalingSpeed (Module.finrank ℂ E) c τ) (hv τ)) x =
          2 * (Module.finrank ℂ E : ℝ) / (c + τ)

/-! ## 3. The square torus -/

/-- Every hypothesis of E6 at the torus witness of the nine-contract family
(`h = χ = η`, `α τ = (2 + τ) • η`, `F = 1`, `φ = torusPotential`, `v = torusSpeed`): three
conjuncts of the proved `torus_witness_hypotheses`, and the two new ones. To be produced. -/
def TorusEvolutionHypotheses (hp : SquareTorusProjContract)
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
    ∃ (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (v τ)),
      (∀ τ, IsReal11 (α τ)) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : SquareTorus) (u u' : TangentSpace 𝓘(ℝ, ℂ) x),
        HasDerivWithinAt (fun s : ℝ => α s x ![u, u']) (η x ![u, u']) (Icc (0 : ℝ) T) τ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × SquareTorus => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, PosAt (α τ + manifoldDdc J (φ τ) (hφ τ)) x) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        HasDerivWithinAt (fun s : ℝ => φ s x) (v τ x) (Icc (0 : ℝ) T) τ) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        v τ x = 2 * Real.log (volumeRatio (α τ + manifoldDdc J (φ τ) (hφ τ)) η x / 1))

/-- Consumer of E6 on the torus: hypothesis 14 of `TorusWitnessHypotheses`, with the same
text, obtained from the supplier instead of from one-variable calculus. -/
def TorusEvolutionConsumer : Prop :=
  PotentialTimeEvolutionContract.{0, 0} →
    ∀ (hp : SquareTorusProjContract) (hm : SquareTorusManifoldContract hp),
      letI : ChartedSpace ℂ SquareTorus := squareTorusChartedSpace hp
      letI : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := hm
      letI : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold
      let J := ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := SquareTorus)
      ∀ η : DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 2, IsReal11 η → (∀ x, PosAt η x) →
        ∀ T : ℝ, 0 < T →
        ∀ (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun _ : SquareTorus => torusPotential τ))
          (hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun _ : SquareTorus => torusSpeed τ)),
          ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x : SquareTorus,
            HasDerivWithinAt (fun s : ℝ => torusSpeed s)
              (2 * relTrace
                ((2 + τ) • η + manifoldDdc J (fun _ : SquareTorus => torusPotential τ) (hφ τ))
                (η + manifoldDdc J (fun _ : SquareTorus => torusSpeed τ) (hv τ)) x)
              (Icc (0 : ℝ) T) τ

/-! ## 4. A space-dependent solution on `Model n`

`h₀ = ddᶜ ‖z‖²`; `α τ = (1 + (k − b) τ) • h₀`, `χ = (k − b) • h₀`;
`φ τ z = (2n/k) ((1 + kτ) log (1 + kτ) − kτ) + b τ ‖z‖²`, so `ddᶜ (φ τ) = b τ h₀` and
`ω τ = (1 + kτ) h₀`; `v τ z = 2n log (1 + kτ) + b ‖z‖²`, so `ddᶜ (v τ) = b h₀`. For an
arbitrary positive reference form `h` the density is
`F z = exp (−b ‖z‖² / 2) · volumeRatio h₀ h z`. The identity reads
`2nk / (1 + kτ) = 2 relTrace ((1 + kτ) h₀) (k h₀)`. -/

/-- The potential. -/
def quadPotential (n : ℕ) (k b τ : ℝ) (z : Model n) : ℝ :=
  2 * (n : ℝ) / k * ((1 + k * τ) * Real.log (1 + k * τ) - k * τ) + b * τ * ‖z‖ ^ 2

/-- Its time derivative. -/
def quadSpeed (n : ℕ) (k b τ : ℝ) (z : Model n) : ℝ :=
  2 * (n : ℝ) * Real.log (1 + k * τ) + b * ‖z‖ ^ 2

/-- Every hypothesis of E6 at the quadratic solution, for an arbitrary positive reference
form `h` on `Model n` (for example `h = h₀`, or the form of `CurvedReferenceFormContract`).
To be produced: from `manifoldDdc_add`, `manifoldDdc_smul`, `manifoldDdc_const`,
`pointwise_scaling`, `ddC_norm_sq` and one-variable calculus. -/
def FlatQuadraticHypotheses : Prop :=
  ∀ (n : ℕ),
    letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
    ∀ (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2)),
    let h₀ : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2 :=
      manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq
    IsReal11 h₀ ∧ (∀ z, PosAt h₀ z) ∧
    ∀ (h : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2), IsReal11 h → (∀ z, PosAt h z) →
    ∀ (k b T : ℝ), 0 < k → 0 < T →
    let α : ℝ → DifferentialForm 𝓘(ℝ, Model n) (Model n) 2 :=
      fun τ => (1 + (k - b) * τ) • h₀
    let F : Model n → ℝ := fun z => Real.exp (-(b * ‖z‖ ^ 2) / 2) * volumeRatio h₀ h z
    ∃ (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadPotential n k b τ))
      (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadSpeed n k b τ)),
      (∀ τ, IsReal11 (α τ)) ∧ (∀ z, 0 < F z) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (z : Model n) (u u' : TangentSpace 𝓘(ℝ, Model n) z),
        HasDerivWithinAt (fun s : ℝ => α s z ![u, u']) (((k - b) • h₀) z ![u, u'])
          (Icc (0 : ℝ) T) τ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Model n => quadPotential n k b p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ τ ∈ Icc (0 : ℝ) T, ∀ z,
        PosAt (α τ + manifoldDdc J (quadPotential n k b τ) (hφ τ)) z) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ z,
        HasDerivWithinAt (fun s : ℝ => quadPotential n k b s z) (quadSpeed n k b τ z)
          (Icc (0 : ℝ) T) τ) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ z,
        quadSpeed n k b τ z = 2 * Real.log
          (volumeRatio (α τ + manifoldDdc J (quadPotential n k b τ) (hφ τ)) h z / F z))

/-- Consumer of E6 at the quadratic solution. For `b = k` the reference family is stationary
(`χ = 0`) and the right side is `2 relTrace ((1 + kτ) h₀) (ddᶜ v)`: the derivative comes from
the interchange alone. -/
def FlatQuadraticConsumer : Prop :=
  PotentialTimeEvolutionContract.{0, 0} →
  ∀ (n : ℕ),
    letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
    ∀ (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2)),
    let h₀ : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2 :=
      manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq
    ∀ (k b T : ℝ), 0 < k → 0 < T →
    ∀ (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadPotential n k b τ))
      (hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadSpeed n k b τ)),
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ z : Model n,
        HasDerivWithinAt (fun s : ℝ => quadSpeed n k b s z)
          (2 * relTrace
            ((1 + (k - b) * τ) • h₀ + manifoldDdc J (quadPotential n k b τ) (hφ τ))
            ((k - b) • h₀ + manifoldDdc J (quadSpeed n k b τ) (hv τ)) z)
          (Icc (0 : ℝ) T) τ

/-- The value of the right side, produced independently of the contract: `n k / (1 + kτ)`.
With the consumer it gives `∂_τ v = 2nk / (1 + kτ)`, which is also the derivative of
`2n log (1 + kτ)` by one-variable calculus. -/
def FlatQuadraticEvaluation : Prop :=
  ∀ (n : ℕ),
    letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
    ∀ (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2)),
    let h₀ : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2 :=
      manifoldDdc J (fun z : Model n => ‖z‖ ^ 2) hsq
    ∀ (k b τ : ℝ), 0 < k → 0 ≤ τ →
    ∀ (hφ : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadPotential n k b τ))
      (hv : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadSpeed n k b τ)) (z : Model n),
      manifoldDdc J (quadPotential n k b τ) hφ = (b * τ) • h₀ ∧
      manifoldDdc J (quadSpeed n k b τ) hv = b • h₀ ∧
      relTrace ((1 + (k - b) * τ) • h₀ + manifoldDdc J (quadPotential n k b τ) hφ)
          ((k - b) • h₀ + manifoldDdc J (quadSpeed n k b τ) hv) z =
        (n : ℝ) * k / (1 + k * τ)

/-- A second reference form on `Model n`: `ddᶜ (‖z‖² + ‖z‖⁴)` is a positive real
`(1,1)`-form. That is all this statement says: it asserts neither curvature nor that the
coefficient is not constant (for `n = 1` the latter is `NonconstantReferenceWitness` of the
supplement). To be produced (`ddC_complex_diagonal`: the Hessian of `‖z‖⁴` is
`4 ‖z‖² ⟪·,·⟫ + 8 ⟪z,·⟫ ⟪z,·⟫`). -/
def CurvedReferenceFormContract : Prop :=
  ∀ (n : ℕ),
    letI : IsManifold 𝓘(ℝ, Model n) ∞ (Model n) := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)
    ∀ (hρ : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2 + ‖z‖ ^ 4)),
      IsReal11 (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2 + ‖z‖ ^ 4) hρ) ∧
      ∀ z, PosAt (manifoldDdc J (fun z : Model n => ‖z‖ ^ 2 + ‖z‖ ^ 4) hρ) z

/-! ## 5. Numeric consumers of E1 and E2 -/

/-- A path of `2 × 2` matrices with off-diagonal entries; `det = 2 (1 + s) − s²`. -/
def detPath (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 + s, s; s, 2]

/-- Its derivative at every time. -/
def detPathDeriv : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]

/-- The hypotheses of E1 at `detPath`, time `0`, the whole line. To be produced. -/
def DetPathHypotheses : Prop :=
  (∀ i j, HasDerivWithinAt (fun s : ℝ => detPath s i j) (detPathDeriv i j) univ 0) ∧
    0 < (detPath 0).det

/-- The conclusion of E1 at that data, literally. -/
def DetPathLiteralConclusion : Prop :=
  HasDerivWithinAt (fun s : ℝ => Real.log (detPath s).det)
    (((detPath 0)⁻¹ * detPathDeriv).trace) univ 0

/-- The consumer: the contract applied to the produced hypotheses. -/
def DetPathLiteralConsumer : Prop :=
  MatrixLogDetPathContract → DetPathHypotheses → DetPathLiteralConclusion

/-- The numeric values: the determinant, and the trace `1`, which is the derivative of
`log (2 + 2s − s²)` at `0`. -/
def DetPathEvaluation : Prop :=
  (∀ s : ℝ, (detPath s).det = 2 * (1 + s) - s ^ 2) ∧
    ((detPath 0)⁻¹ * detPathDeriv).trace = 1

/-- Consumer of E2 on the line: `Ψ (s, y) = (s² + 1) y²` on `[0, 1] × ℝ`, at the point `1`
in the directions `1, 1`, at every time of `[0, 1]` including both ends. -/
def FlatMixedDerivativeConsumer : Prop :=
  FlatMixedDerivativeContract.{0} →
    ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun s : ℝ => fderiv ℝ (fderiv ℝ (fun y : ℝ => (s ^ 2 + 1) * y ^ 2)) 1 1 1)
        (fderiv ℝ (fderiv ℝ (fun y : ℝ => 2 * τ * y ^ 2)) 1 1 1) (Icc (0 : ℝ) 1) τ

/-- The numeric values: the second derivatives are `2 (s² + 1)` and `4 τ`. -/
def FlatMixedDerivativeEvaluation : Prop :=
  (∀ s : ℝ, fderiv ℝ (fderiv ℝ (fun y : ℝ => (s ^ 2 + 1) * y ^ 2)) 1 1 1 = 2 * (s ^ 2 + 1)) ∧
    ∀ τ : ℝ, fderiv ℝ (fderiv ℝ (fun y : ℝ => 2 * τ * y ^ 2)) 1 1 1 = 4 * τ

/-! ## 6. Boundary cases, separate from the consumers above -/

/-- Complex dimension zero: the right side of the evolution identity is `0`, and the
potential equation reads `v = −2 log F`, constant in time. The identity has no content. -/
def EvolutionDimensionZeroBoundary : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    Module.finrank ℂ E = 0 →
      ∀ (ω₁ γ h : DifferentialForm 𝓘(ℝ, E) N 2) (F : N → ℝ) (x : N),
        2 * relTrace ω₁ γ x = 0 ∧
          2 * Real.log (volumeRatio ω₁ h x / F x) = -(2 * Real.log (F x))

/-- The empty matrix: determinant `1`, trace `0`; E1 reads `0 = 0`. -/
def MatrixLogDetFinZeroBoundary : Prop :=
  ∀ (A B : Matrix (Fin 0) (Fin 0) ℝ), A.det = 1 ∧ (A⁻¹ * B).trace = 0

/-- Empty carrier: the identity quantifies over points. Recorded so that it is not mistaken
for a witness; it is `FCapacityNineConsumers.EmptyCarrierBoundary`. -/
def EvolutionEmptyCarrierBoundary : Prop := EmptyCarrierBoundary

/-! ## 7. The gate -/

/-- All consumers and boundary clauses. -/
def AllEvolutionConsumers : Prop :=
  ContractNineFromEvolutionConsumer.{uE, uN} ∧ ScalingFamilyConsumer.{uE, uN} ∧
  TorusEvolutionConsumer ∧ FlatQuadraticConsumer ∧ FlatQuadraticEvaluation ∧
  DetPathLiteralConsumer ∧ DetPathEvaluation ∧
  FlatMixedDerivativeConsumer ∧ FlatMixedDerivativeEvaluation ∧
  EvolutionDimensionZeroBoundary ∧ MatrixLogDetFinZeroBoundary ∧ EvolutionEmptyCarrierBoundary

/-- The hypotheses of the consumers, all to be produced. -/
def EvolutionWitnessProducers : Prop :=
  ScalingFamilyHypotheses.{uE, uN} ∧
  (∀ (hp : SquareTorusProjContract) (hm : SquareTorusManifoldContract hp),
    TorusEvolutionHypotheses hp hm) ∧
  FlatQuadraticHypotheses ∧ CurvedReferenceFormContract ∧ DetPathHypotheses

/-- Everything the statement and proof phases must establish for this family. -/
def EvolutionGate : Prop :=
  EvolutionContracts.{uE, uN, uF} ∧ EvolutionCorrespondences.{uE, uN} ∧
  EvolutionWitnessProducers.{uE, uN} ∧ AllEvolutionConsumers.{uE, uN}

end FCapacityPotentialTimeEvolutionConsumers

end

/-! ## Part 4: The supplement and the expanded gate -/

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialTimeEvolutionConsumers

namespace FCapacityPotentialTimeEvolutionSupplement

universe uE uN uF

/-- The squared norm of `Model n` is smooth: the binders `hsq` are inhabited. -/
def NormSqSmoothContract : Prop :=
  ∀ n : ℕ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2)

/-- The quartic potential of `CurvedReferenceFormContract` is smooth: the binder `hρ` is
inhabited. -/
def QuarticSmoothContract : Prop :=
  ∀ n : ℕ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2 + ‖z‖ ^ 4)

/-- The potential and the speed of the quadratic solution are smooth in the point at every
time: the binders `hφ`, `hv` of `FlatQuadraticConsumer` and `FlatQuadraticEvaluation` are
inhabited. -/
def QuadraticDataSmoothContract : Prop :=
  ∀ (n : ℕ) (k b τ : ℝ),
    ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadPotential n k b τ) ∧
    ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadSpeed n k b τ)

/-- On `Model 1` the coefficient of `h₁ = ddᶜ (‖z‖² + ‖z‖⁴)` relative to `h₀ = ddᶜ ‖z‖²` is
`1 + 4 ‖z‖²`: it takes the value `1` at the origin and `5` at a unit vector, so `h₁` is not
a constant multiple of `h₀`. A two-point statement about a coefficient, not about
curvature. -/
def NonconstantReferenceWitness : Prop :=
  letI : IsManifold 𝓘(ℝ, Model 1) ∞ (Model 1) := ComplexManifold.realIsManifold
  let J := ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1)
  ∀ (hsq : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => ‖z‖ ^ 2))
    (hρ : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4)),
    let h₀ : DifferentialForm 𝓘(ℝ, Model 1) (Model 1) 2 :=
      manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2) hsq
    let h₁ : DifferentialForm 𝓘(ℝ, Model 1) (Model 1) 2 :=
      manifoldDdc J (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4) hρ
    (∀ z : Model 1, volumeRatio h₁ h₀ z = 1 + 4 * ‖z‖ ^ 2) ∧
      volumeRatio h₁ h₀ (0 : Model 1) = 1 ∧
      volumeRatio h₁ h₀ (EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : Model 1) = 5

/-- The supplement. -/
def EvolutionSupplement : Prop :=
  NormSqSmoothContract ∧ QuarticSmoothContract ∧ QuadraticDataSmoothContract ∧
  NonconstantReferenceWitness

/-- The gate of the source packet together with the supplement. -/
def ExpandedEvolutionGate : Prop :=
  EvolutionGate.{uE, uN, uF} ∧ EvolutionSupplement

end FCapacityPotentialTimeEvolutionSupplement

end

/-! ## Part 5: Proof of E1: Jacobi's formula along a path, within a set -/

noncomputable section

open Set
open scoped Topology Matrix.Norms.Elementwise

namespace FCapacityPotentialTimeEvolution

/-- A path of square matrices whose entries are differentiable at `τ` within `S` is
differentiable there as a path of matrices. -/
theorem hasDerivWithinAt_matrix_of_entries {m : ℕ} {G : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {G' : Matrix (Fin m) (Fin m) ℝ} {S : Set ℝ} {τ : ℝ}
    (hG : ∀ i j, HasDerivWithinAt (fun s : ℝ => G s i j) (G' i j) S τ) :
    HasDerivWithinAt G G' S τ :=
  hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun j => hG i j

/-- Jacobi's formula within a set: the derivative of the determinant along a path is
`tr (adj (G τ) · G')`. No invertibility is needed. -/
theorem hasDerivWithinAt_det_of_entries {m : ℕ} {G : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {G' : Matrix (Fin m) (Fin m) ℝ} {S : Set ℝ} {τ : ℝ}
    (hG : ∀ i j, HasDerivWithinAt (fun s : ℝ => G s i j) (G' i j) S τ) :
    HasDerivWithinAt (fun s : ℝ => (G s).det) ((G τ).adjugate * G').trace S τ := by
  have hF : HasFDerivAt (Matrix.det : Matrix (Fin m) (Fin m) ℝ → ℝ)
      (fderiv ℝ Matrix.det (G τ)) (G τ) :=
    ((Matrix.contDiff_det (𝕜 := ℝ) (n := 1)).differentiable (by simp) (G τ)).hasFDerivAt
  exact (hF.comp_hasDerivWithinAt τ (hasDerivWithinAt_matrix_of_entries hG)).congr_deriv
    (Matrix.fderiv_det_apply (G τ) G')

/-- At an invertible matrix the derivative of the determinant is `det · tr (G(τ)⁻¹ G')`. -/
theorem hasDerivWithinAt_det_of_entries_of_pos {m : ℕ} {G : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {G' : Matrix (Fin m) (Fin m) ℝ} {S : Set ℝ} {τ : ℝ}
    (hG : ∀ i j, HasDerivWithinAt (fun s : ℝ => G s i j) (G' i j) S τ)
    (hdet : 0 < (G τ).det) :
    HasDerivWithinAt (fun s : ℝ => (G s).det) ((G τ).det * ((G τ)⁻¹ * G').trace) S τ := by
  have hunit : IsUnit (G τ).det := isUnit_iff_ne_zero.mpr hdet.ne'
  refine (hasDerivWithinAt_det_of_entries hG).congr_deriv ?_
  rw [DifferentialGeometry.Integral.Measure.adjugate_eq_det_smul_inv hunit, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

/-- E1: Jacobi's formula for the logarithm of the determinant along a path, within a set. -/
theorem matrixLogDetPath : MatrixLogDetPathContract := by
  intro m G G' S τ hG hdet
  refine ((hasDerivWithinAt_det_of_entries_of_pos hG hdet).log hdet.ne').congr_deriv ?_
  field_simp

/-- The matrix form of E5: the logarithm of the square root of a quotient of determinants,
differentiated directly at the point. Positivity is used at `τ` only. -/
theorem hasDerivWithinAt_log_sqrt_det_div {m : ℕ} {G : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {G' : Matrix (Fin m) (Fin m) ℝ} {S : Set ℝ} {τ : ℝ} (H : Matrix (Fin m) (Fin m) ℝ)
    (hG : ∀ i j, HasDerivWithinAt (fun s : ℝ => G s i j) (G' i j) S τ)
    (hdet : 0 < (G τ).det) (hH : 0 < H.det) :
    HasDerivWithinAt (fun s : ℝ => Real.log (Real.sqrt ((G s).det / H.det)))
      (((G τ)⁻¹ * G').trace / 2) S τ := by
  have hq : 0 < (G τ).det / H.det := div_pos hdet hH
  have hs : 0 < Real.sqrt ((G τ).det / H.det) := Real.sqrt_pos.mpr hq
  have hsq : Real.sqrt ((G τ).det / H.det) * Real.sqrt ((G τ).det / H.det) =
      (G τ).det / H.det := Real.mul_self_sqrt hq.le
  have h := ((((hasDerivWithinAt_det_of_entries_of_pos hG hdet).div_const H.det).sqrt
    hq.ne').log hs.ne')
  refine h.congr_deriv ?_
  rw [div_div, mul_assoc, hsq]
  field_simp

end FCapacityPotentialTimeEvolution

end

/-! ## Part 6: Proof of E2 and E3: mixed derivatives on a closed slab -/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace FCapacityPotentialTimeEvolution

universe uF

section Slab

variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- Every point of the slab is in the closure of its interior. -/
theorem slab_subset_closure_interior {U : Set F} {a b : ℝ} (hab : a < b) (hU : IsOpen U) :
    Icc a b ×ˢ U ⊆ closure (interior (Icc a b ×ˢ U)) := by
  rw [interior_prod_eq, interior_Icc, hU.interior_eq, closure_prod_eq, closure_Ioo hab.ne]
  exact prod_mono_right subset_closure

/-- The path `s ↦ (s, y)` has derivative `(1, 0)`. -/
theorem hasDerivWithinAt_prodMk_left (y : F) (S : Set ℝ) (τ : ℝ) :
    HasDerivWithinAt (fun s : ℝ => ((s, y) : ℝ × F)) ((1, 0) : ℝ × F) S τ :=
  ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ y)).hasDerivWithinAt

/-- E2, as a theorem with implicit data. -/
theorem hasDerivWithinAt_fderiv_fderiv_slice
    {Ψ : ℝ × F → ℝ} {V : F → ℝ} {U : Set F} {a b τ : ℝ}
    (hab : a < b) (hτ : τ ∈ Icc a b) (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ 3 Ψ (Icc a b ×ˢ U))
    (hV : ∀ y ∈ U, HasDerivWithinAt (fun s : ℝ => Ψ (s, y)) (V y) (Icc a b) τ)
    {y : F} (hy : y ∈ U) (p q : F) :
    HasDerivWithinAt
      (fun s : ℝ => fderiv ℝ (fderiv ℝ (fun y' : F => Ψ (s, y'))) y p q)
      (fderiv ℝ (fderiv ℝ V) y p q) (Icc a b) τ := by
  let S : Set (ℝ × F) := Icc a b ×ˢ U
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod hU.uniqueDiffOn
  have hScl : ∀ z ∈ S, z ∈ closure (interior S) := fun z hz =>
    slab_subset_closure_interior hab hU hz
  let D : ℝ × F → (ℝ × F →L[ℝ] ℝ) := fderivWithin ℝ Ψ S
  let D2 : ℝ × F → (ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ) := fderivWithin ℝ D S
  let D3 : ℝ × F → (ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ) := fderivWithin ℝ D2 S
  have hDc : ContDiffOn ℝ 2 D S := hΨ.fderivWithin hSu two_add_one_eq_three.le
  have hD2c : ContDiffOn ℝ 1 D2 S := hDc.fderivWithin hSu one_add_one_eq_two.le
  have dΨ : ∀ z ∈ S, HasFDerivWithinAt Ψ (D z) S z := fun z hz =>
    ((hΨ z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have dD : ∀ z ∈ S, HasFDerivWithinAt D (D2 z) S z := fun z hz =>
    ((hDc z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have dD2 : ∀ z ∈ S, HasFDerivWithinAt D2 (D3 z) S z := fun z hz =>
    ((hD2c z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by
    rw [← two_add_one_eq_three]
    exact le_self_add
  have hmaps : ∀ y' ∈ U, MapsTo (fun s : ℝ => ((s, y') : ℝ × F)) (Icc a b) S :=
    fun y' hy' s hs => ⟨hs, hy'⟩
  let e₀ : ℝ × F := (1, 0)
  let inr : F →L[ℝ] ℝ × F := ContinuousLinearMap.inr ℝ ℝ F
  -- restriction of a covector of `ℝ × F` to the space directions, as a continuous linear map
  let res : (ℝ × F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ F (ℝ × F) ℝ).flip inr
  have hnhds : ∀ s ∈ Icc a b, ∀ y' ∈ U, ∀ᶠ y'' in 𝓝 y', ((s, y'') : ℝ × F) ∈ S := by
    intro s hs y' hy'
    filter_upwards [hU.mem_nhds hy'] with y'' hy'' using ⟨hs, hy''⟩
  -- Step 1: along the space directions, derivatives within the slab are ordinary derivatives
  have slice1 : ∀ s ∈ Icc a b, ∀ y' ∈ U,
      HasFDerivAt (fun y'' : F => Ψ (s, y'')) (res (D (s, y'))) y' := by
    intro s hs y' hy'
    exact (dΨ (s, y') ⟨hs, hy'⟩).comp_hasFDerivAt y' (hasFDerivAt_prodMk_right s y')
      (hnhds s hs y' hy')
  have sliceD : ∀ s ∈ Icc a b, ∀ y' ∈ U,
      HasFDerivAt (fun y'' : F => D (s, y'')) ((D2 (s, y')).comp inr) y' := by
    intro s hs y' hy'
    exact (dD (s, y') ⟨hs, hy'⟩).comp_hasFDerivAt y' (hasFDerivAt_prodMk_right s y')
      (hnhds s hs y' hy')
  have sliceD2 : ∀ s ∈ Icc a b, ∀ y' ∈ U,
      HasFDerivAt (fun y'' : F => D2 (s, y'')) ((D3 (s, y')).comp inr) y' := by
    intro s hs y' hy'
    exact (dD2 (s, y') ⟨hs, hy'⟩).comp_hasFDerivAt y' (hasFDerivAt_prodMk_right s y')
      (hnhds s hs y' hy')
  have slice2 : ∀ s ∈ Icc a b,
      fderiv ℝ (fderiv ℝ (fun y'' : F => Ψ (s, y''))) y p q = D2 (s, y) (0, p) (0, q) := by
    intro s hs
    have h1 : fderiv ℝ (fun y'' : F => Ψ (s, y'')) =ᶠ[𝓝 y] fun y' : F => res (D (s, y')) := by
      filter_upwards [hU.mem_nhds hy] with y' hy' using (slice1 s hs y' hy').fderiv
    have h2 : HasFDerivAt (fun y' : F => res (D (s, y'))) (res.comp ((D2 (s, y)).comp inr)) y :=
      res.hasFDerivAt.comp y (sliceD s hs y hy)
    rw [h1.fderiv_eq, h2.fderiv]
    rfl
  -- Step 2: the time derivative of the left side
  have left : HasDerivWithinAt (fun s : ℝ => D2 (s, y) (0, p) (0, q))
      (D3 (τ, y) e₀ (0, p) (0, q)) (Icc a b) τ := by
    have hpath : HasDerivWithinAt (D2 ∘ fun s : ℝ => ((s, y) : ℝ × F)) (D3 (τ, y) e₀)
        (Icc a b) τ :=
      (dD2 (τ, y) ⟨hτ, hy⟩).comp_hasDerivWithinAt τ (hasDerivWithinAt_prodMk_left y _ τ)
        (hmaps y hy)
    let ev : (ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ ((0, q) : ℝ × F)).comp
        (ContinuousLinearMap.apply ℝ (ℝ × F →L[ℝ] ℝ) ((0, p) : ℝ × F))
    exact ev.hasFDerivAt.comp_hasDerivWithinAt τ hpath
  -- Step 3: the time derivative `V` is `D (τ, ·) e₀` on `U`
  have hVD : ∀ y' ∈ U, V y' = D (τ, y') e₀ := by
    intro y' hy'
    have h := (dΨ (τ, y') ⟨hτ, hy'⟩).comp_hasDerivWithinAt τ
      (hasDerivWithinAt_prodMk_left y' _ τ) (hmaps y' hy')
    exact (uniqueDiffOn_Icc hab τ hτ).eq_deriv _ (hV y' hy') h
  let ev₀ : (ℝ × F →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e₀
  -- `A ↦ (p ↦ A (0, p) e₀)`
  let res₀ : (ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ F (ℝ × F) ℝ).flip inr ∘L
      (ContinuousLinearMap.compL ℝ (ℝ × F) (ℝ × F →L[ℝ] ℝ) ℝ) ev₀
  have right : fderiv ℝ (fderiv ℝ V) y p q = D3 (τ, y) (0, p) (0, q) e₀ := by
    have hVev : ∀ y' ∈ U, V =ᶠ[𝓝 y'] fun y'' : F => ev₀ (D (τ, y'')) := by
      intro y' hy'
      filter_upwards [hU.mem_nhds hy'] with y'' hy'' using hVD y'' hy''
    have h1 : fderiv ℝ V =ᶠ[𝓝 y] fun y' : F => res₀ (D2 (τ, y')) := by
      filter_upwards [hU.mem_nhds hy] with y' hy'
      rw [(hVev y' hy').fderiv_eq]
      exact (ev₀.hasFDerivAt.comp y' (sliceD τ hτ y' hy')).fderiv
    have h2 : HasFDerivAt (fun y' : F => res₀ (D2 (τ, y')))
        (res₀.comp ((D3 (τ, y)).comp inr)) y :=
      res₀.hasFDerivAt.comp y (sliceD2 τ hτ y hy)
    rw [h1.fderiv_eq, h2.fderiv]
    rfl
  -- Step 4: symmetry of the third derivative at `(τ, y)`
  have sym12 : ∀ c d d' : ℝ × F, D3 (τ, y) c d d' = D3 (τ, y) d c d' := by
    intro c d d'
    have h := (hDc (τ, y) ⟨hτ, hy⟩).isSymmSndFDerivWithinAt (by simp) hSu
      (hScl _ ⟨hτ, hy⟩) ⟨hτ, hy⟩
    exact congrArg (fun L : ℝ × F →L[ℝ] ℝ => L d') (h c d)
  have sym23 : ∀ c d d' : ℝ × F, D3 (τ, y) c d d' = D3 (τ, y) c d' d := by
    intro c d d'
    have hsymm : ∀ z ∈ S, D2 z d d' = D2 z d' d := fun z hz =>
      (hΨ z hz).isSymmSndFDerivWithinAt (by simpa using h23) hSu (hScl z hz) hz d d'
    let ev1 : (ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ d').comp (ContinuousLinearMap.apply ℝ (ℝ × F →L[ℝ] ℝ) d)
    let ev2 : (ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ d).comp (ContinuousLinearMap.apply ℝ (ℝ × F →L[ℝ] ℝ) d')
    have h1 : HasFDerivWithinAt (fun z : ℝ × F => ev1 (D2 z)) (ev1.comp (D3 (τ, y))) S (τ, y) :=
      ev1.hasFDerivAt.comp_hasFDerivWithinAt (τ, y) (dD2 (τ, y) ⟨hτ, hy⟩)
    have h2 : HasFDerivWithinAt (fun z : ℝ × F => ev2 (D2 z)) (ev2.comp (D3 (τ, y))) S (τ, y) :=
      ev2.hasFDerivAt.comp_hasFDerivWithinAt (τ, y) (dD2 (τ, y) ⟨hτ, hy⟩)
    have h2' : HasFDerivWithinAt (fun z : ℝ × F => ev1 (D2 z)) (ev2.comp (D3 (τ, y))) S (τ, y) :=
      h2.congr (fun z hz => hsymm z hz) (hsymm (τ, y) ⟨hτ, hy⟩)
    have huniq := (hSu (τ, y) ⟨hτ, hy⟩).eq h1 h2'
    exact congrArg (fun L : ℝ × F →L[ℝ] ℝ => L c) huniq
  have key : D3 (τ, y) e₀ (0, p) (0, q) = D3 (τ, y) (0, p) (0, q) e₀ := by
    rw [sym12 e₀ (0, p) (0, q), sym23 (0, p) e₀ (0, q)]
  rw [right, ← key]
  exact left.congr (fun s hs => slice2 s hs) (slice2 τ hτ)

end Slab

/-- E2: the time derivative commutes with two space derivatives, one-sided in time. -/
theorem flatMixedDerivative : FlatMixedDerivativeContract.{uF} := by
  intro F _ _ Ψ V U a b τ hab hτ hU hΨ hV y hy p q
  exact hasDerivWithinAt_fderiv_fderiv_slice hab hτ hU hΨ hV hy p q

open DifferentialGeometry.ComplexDifferential in
/-- E3: the time derivative commutes with the flat `ddC`. -/
theorem flatDdcTimeDerivative : FlatDdcTimeDerivativeContract := by
  intro n Ψ V U a b τ hab hτ hU hΨ hV y hy p q
  have h1 := hasDerivWithinAt_fderiv_fderiv_slice hab hτ hU hΨ hV hy p (complexJ n q)
  have h2 := hasDerivWithinAt_fderiv_fderiv_slice hab hτ hU hΨ hV hy q (complexJ n p)
  have h := ((h1.sub h2).neg).div_const 2
  simp only [ddC_apply]
  exact h

end FCapacityPotentialTimeEvolution

end

/-! ## Part 7: Proof of E4 and of the slice correspondence -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialTimeEvolutionNative

namespace FCapacityPotentialTimeEvolution

universe uE uN uF

/-- A real function on `ℝ × F` that is smooth on a set for the product manifold structure is
smooth there in the sense of normed spaces. -/
theorem contDiffOn_of_contMDiffOn_prod {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × F → ℝ} {s : Set (ℝ × F)}
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ f s) : ContDiffOn ℝ ∞ f s := by
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h

/-- `3 ≤ ∞` in the order of smoothness exponents. -/
theorem three_le_infty : (3 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)

/-- E4: the time derivative commutes with `ddᶜ` on a complex manifold. -/
theorem manifoldDdcTimeDerivative : ManifoldDdcTimeDerivativeContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  dsimp only
  intro φ hφ w hw a b τ hab hτ hjoint hder x u u'
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  obtain ⟨e, hx, he⟩ :=
    exists_isStandardChartFor_canonicalRealTangentJ (E := E) (N := N) rfl x
  have hΨ : ContDiffOn ℝ 3 (fun p : ℝ × Model (Module.finrank ℂ E) => φ p.1 (e.symm p.2))
      (Icc a b ×ˢ e.target) :=
    (contDiffOn_of_contMDiffOn_prod
      (hjoint.comp ((contMDiffOn_id (s := Icc a b)).prodMap he.2.1)
        fun p hp => ⟨hp.1, mem_univ _⟩)).of_le three_le_infty
  have hflat := flatDdcTimeDerivative (Module.finrank ℂ E) _ (w ∘ e.symm) e.target a b τ hab hτ
    e.open_target hΨ (fun y _ => hder (e.symm y)) (e x) (e.map_source hx)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x u)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x u')
  refine HasDerivWithinAt.congr_deriv ?_
    (manifoldDdc_apply_of_isStandardChartFor _ he hw hx u u').symm
  exact hflat.congr
    (fun s _ => manifoldDdc_apply_of_isStandardChartFor _ he (hφ s) hx u u')
    (manifoldDdc_apply_of_isStandardChartFor _ he (hφ τ) hx u u')

/-- C2: joint smoothness on the closed slab gives the slices and the time derivative. -/
theorem jointSmoothnessSlice : JointSmoothnessSliceContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ φ a b hab hjoint
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ
    exact hjoint.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun x => ⟨hτ, mem_univ _⟩
  · intro τ hτ x
    have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => φ s x) (Icc a b) :=
      hjoint.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        fun s hs => ⟨hs, mem_univ _⟩
    have hd : ContDiffOn ℝ ∞ (fun s : ℝ => φ s x) (Icc a b) := contMDiffOn_iff_contDiffOn.mp hc
    exact ((hd τ hτ).differentiableWithinAt (by simp)).hasDerivWithinAt
  · intro τ hτ x₀
    let e := chartAt E x₀
    let S : Set (ℝ × E) := Icc a b ×ˢ e.target
    let Ψ : ℝ × E → ℝ := fun p => φ p.1 (e.symm p.2)
    have hΨ : ContDiffOn ℝ ∞ Ψ S :=
      contDiffOn_of_contMDiffOn_prod
        (hjoint.comp ((contMDiffOn_id (s := Icc a b)).prodMap (contMDiffOn_chart_symm (x := x₀)))
          fun p hp => ⟨hp.1, mem_univ _⟩)
    have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod e.open_target.uniqueDiffOn
    have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ Ψ S) S := hΨ.fderivWithin hSu (by simp)
    have hg : ContDiffOn ℝ ∞ (fun y : E => fderivWithin ℝ Ψ S (τ, y) ((1, 0) : ℝ × E))
        e.target := by
      have h1 : ContDiffOn ℝ ∞ (fun y : E => fderivWithin ℝ Ψ S (τ, y)) e.target :=
        hD.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy => ⟨hτ, hy⟩
      exact h1.clm_apply contDiffOn_const
    have hval : ∀ x ∈ e.source, derivWithin (fun s : ℝ => φ s x) (Icc a b) τ =
        fderivWithin ℝ Ψ S (τ, e x) ((1, 0) : ℝ × E) := by
      intro x hx
      have hdΨ : HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ S (τ, e x)) S (τ, e x) :=
        ((hΨ (τ, e x) ⟨hτ, e.map_source hx⟩).differentiableWithinAt
          (by simp)).hasFDerivWithinAt
      have hmaps : MapsTo (fun s : ℝ => ((s, e x) : ℝ × E)) (Icc a b) S :=
        fun s hs => ⟨hs, e.map_source hx⟩
      have h := hdΨ.comp_hasDerivWithinAt τ (hasDerivWithinAt_prodMk_left (e x) (Icc a b) τ)
        hmaps
      have hφΨ : ∀ s : ℝ, φ s x = Ψ (s, e x) := fun s =>
        congrArg (φ s) (e.left_inv hx).symm
      exact (h.congr (fun s _ => hφΨ s) (hφΨ τ)).derivWithin (uniqueDiffOn_Icc hab τ hτ)
    have hloc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun x : N => fderivWithin ℝ Ψ S (τ, e x) ((1, 0) : ℝ × E)) e.source :=
      (contMDiffOn_iff_contDiffOn.mpr hg).comp (contMDiffOn_chart (x := x₀))
        fun x hx => e.map_source hx
    exact (hloc.congr hval).contMDiffAt (e.open_source.mem_nhds (mem_chart_source E x₀))

end FCapacityPotentialTimeEvolution

end

/-! ## Part 8: Proof of E5 to E8 and of the other correspondences -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityPotentialTimeEvolutionNative

namespace FCapacityPotentialTimeEvolution

universe uE uN uF

/-- The algebra of the chain rule for `log (√q / c)`: with `r = √q`, `r * r = q`. -/
theorem log_sqrt_div_deriv_algebra {q q' t r c : ℝ} (hr : r ≠ 0) (hc : c ≠ 0)
    (hsq : r * r = q) (hq' : q' = q * t) :
    q' / (2 * r) / c / (r / c) = t / 2 := by
  rw [hq', ← hsq]
  field_simp

/-- The logarithm of `√(det G / det H) / c` along a path of matrices, differentiated directly
at the point: positivity of `det G` is used at `τ` only. -/
theorem hasDerivWithinAt_log_sqrt_det_div_div {m : ℕ} {G : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {G' : Matrix (Fin m) (Fin m) ℝ} {S : Set ℝ} {τ : ℝ} (H : Matrix (Fin m) (Fin m) ℝ)
    {c : ℝ} (hG : ∀ i j, HasDerivWithinAt (fun s : ℝ => G s i j) (G' i j) S τ)
    (hdet : 0 < (G τ).det) (hH : 0 < H.det) (hc : 0 < c) :
    HasDerivWithinAt (fun s : ℝ => Real.log (Real.sqrt ((G s).det / H.det) / c))
      (((G τ)⁻¹ * G').trace / 2) S τ := by
  have hq : 0 < (G τ).det / H.det := div_pos hdet hH
  have hs : 0 < Real.sqrt ((G τ).det / H.det) := Real.sqrt_pos.mpr hq
  have hsq : Real.sqrt ((G τ).det / H.det) * Real.sqrt ((G τ).det / H.det) =
      (G τ).det / H.det := Real.mul_self_sqrt hq.le
  have h := (((((hasDerivWithinAt_det_of_entries_of_pos hG hdet).div_const H.det).sqrt
    hq.ne').div_const c).log (div_pos hs hc).ne')
  exact h.congr_deriv
    (log_sqrt_div_deriv_algebra hs.ne' hc.ne' hsq (mul_div_right_comm _ _ _))

section Identity

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
variable [IsManifold 𝓘(ℝ, E) ∞ N]

/-- The evolution identity at one time and one point, for `2 log (volumeRatio / c)`. The
time interval is any `Icc a b`; positivity of `α τ + ddᶜ (φ τ)` is used at the time `τ` and
at the point `x` only. -/
theorem hasDerivWithinAt_two_log_volumeRatio_div
    {h χ : DifferentialForm 𝓘(ℝ, E) N 2} {α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2}
    {φ : ℝ → N → ℝ} (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
    {w : N → ℝ} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w) {a b τ : ℝ} (hab : a < b)
    (hτ : τ ∈ Icc a b) {x : N} {c : ℝ} (hc : 0 < c)
    (h11 : IsReal11 h) (hpos : PosAt h x) (hα11 : IsReal11 (α τ))
    (hα : ∀ u u' : TangentSpace 𝓘(ℝ, E) x,
      HasDerivWithinAt (fun s : ℝ => α s x ![u, u']) (χ x ![u, u']) (Icc a b) τ)
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × N => φ p.1 p.2) (Icc a b ×ˢ univ))
    (hωpos : PosAt (α τ +
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (φ τ) (hφ τ)) x)
    (hder : ∀ y, HasDerivWithinAt (fun s : ℝ => φ s y) (w y) (Icc a b) τ) :
    HasDerivWithinAt
      (fun s : ℝ => 2 * Real.log (volumeRatio (α s +
        manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (φ s) (hφ s))
        h x / c))
      (2 * relTrace
        (α τ + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (φ τ) (hφ τ))
        (χ + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) w hw) x)
      (Icc a b) τ := by
  have hddc := manifoldDdcTimeDerivative E N φ hφ w hw a b τ hab hτ hjoint hder x
  have hG : ∀ i j, HasDerivWithinAt
      (fun s : ℝ => twistedGram (α s +
        manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (φ s) (hφ s)) x i j)
      (twistedGram
        (χ + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) w hw) x i j)
      (Icc a b) τ := fun i j => (hα _ _).add (hddc _ _)
  have hω11 : IsReal11 (α τ +
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) (φ τ) (hφ τ)) :=
    isReal11_add hα11 (isReal11_manifoldDdc (hφ τ))
  exact (hasDerivWithinAt_log_sqrt_det_div_div (twistedGram h x) hG
    (twistedGram_posDef hω11 hωpos).det_pos (twistedGram_posDef h11 hpos).det_pos
    hc).const_mul 2

end Identity

/-- C4: the Gram matrix of a family of forms differentiable on vectors is differentiable
entry by entry. -/
theorem gramTimeDerivative : GramTimeDerivativeContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ γ ω₁ S τ x hder i j
  exact hder _ _

/-- E5: the derivative of the logarithm of the volume ratio is the relative trace. -/
theorem formLogVolumeDerivative : FormLogVolumeDerivativeContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ h γ ω₁ S τ x h11 hpos hω11 hωpos hder
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  exact hasDerivWithinAt_log_sqrt_det_div (twistedGram h x)
    (gramTimeDerivative E N γ ω₁ S τ x hder)
    (twistedGram_posDef hω11 hωpos).det_pos (twistedGram_posDef h11 hpos).det_pos

/-- C3: twice the logarithm of the volume ratio is the difference of the logarithms of the
real Gram determinants. -/
theorem logVolumeRatioGram : LogVolumeRatioGramContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ ω₁ h x hω11 hωpos h11 hpos
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  have hA := (twistedGram_posDef hω11 hωpos).det_pos
  have hB := (twistedGram_posDef h11 hpos).det_pos
  change 2 * Real.log (Real.sqrt ((twistedGram ω₁ x).det / (twistedGram h x).det)) = _
  rw [Real.log_sqrt (div_pos hA hB).le, Real.log_div hA.ne' hB.ne']
  ring

/-- C1: the affine family `α₀ + s • χ` has the derivative `χ` on vectors, and consists of
real `(1,1)`-forms if `α₀` and `χ` are. -/
theorem affineFamily : AffineFamilyContract.{uE, uN} := by
  intro E _ _ _ N _ _ _ α₀ χ
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  refine ⟨fun S τ x u u' => ?_, fun h0 hχ s => isReal11_add h0 (isReal11_smul s hχ)⟩
  exact (((hasDerivWithinAt_id τ S).mul_const (χ x ![u, u'])).const_add
    (α₀ x ![u, u'])).congr_deriv (one_mul _)

/-- E6: the literal `hEvol`, `∂_τ v = 2 tr_ω (χ + ddᶜ v)` on `(0, T]`, one-sided at `T`. -/
theorem potentialTimeEvolution : PotentialTimeEvolutionContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  dsimp only
  intro h χ α F φ hφ v hv T hT h11 hpos hα11 hF hα hjoint hωpos hder heq τ hτ x
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  have hτI : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2⟩
  have hmain := hasDerivWithinAt_two_log_volumeRatio_div hφ (hv τ) hT hτI (hF x) h11 (hpos x)
    (hα11 τ) (hα τ hτ x) hjoint (hωpos τ hτI x) (hder τ hτ)
  have hmem : Ioc (0 : ℝ) T ∈ 𝓝[Icc (0 : ℝ) T] τ :=
    mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hτ.1)) fun s hs => ⟨hs.2, hs.1.2⟩
  refine hmain.congr_of_eventuallyEq ?_ (heq τ hτ x)
  filter_upwards [hmem] with s hs using heq s hs x

/-- E7: at interior times the derivative is an ordinary derivative. -/
theorem potentialTimeEvolutionInterior : PotentialTimeEvolutionInteriorContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  dsimp only
  intro h χ α F φ hφ v hv T hT h11 hpos hα11 hF hα hjoint hωpos hder heq τ hτ x
  exact (potentialTimeEvolution E N h χ α F φ hφ v hv T hT h11 hpos hα11 hF hα hjoint hωpos
    hder heq τ ⟨hτ.1, hτ.2.le⟩ x).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)

/-- E8: on the closed slab the identity holds at every time of `[0, T]`; at `τ = 0` it is
the right derivative. -/
theorem potentialTimeEvolutionClosed : PotentialTimeEvolutionClosedContract.{uE, uN} := by
  intro E _ _ _ N _ _ _
  dsimp only
  intro h χ α F φ hφ v hv T hT h11 hpos hα11 hF hα hjoint hωpos hder heq τ hτ x
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  exact (hasDerivWithinAt_two_log_volumeRatio_div hφ (hv τ) hT hτ (hF x) h11 (hpos x)
    (hα11 τ) (hα τ hτ x) hjoint (hωpos τ hτ x) (hder τ hτ)).congr
    (fun s hs => heq s hs x) (heq τ hτ x)

/-- The eight contracts of the evolution identity. -/
theorem evolutionContracts : EvolutionContracts.{uE, uN, uF} :=
  ⟨matrixLogDetPath, flatMixedDerivative, flatDdcTimeDerivative, manifoldDdcTimeDerivative,
    formLogVolumeDerivative, potentialTimeEvolution, potentialTimeEvolutionInterior,
    potentialTimeEvolutionClosed⟩

/-- The four correspondences. -/
theorem evolutionCorrespondences : EvolutionCorrespondences.{uE, uN} :=
  ⟨affineFamily, jointSmoothnessSlice, logVolumeRatioGram, gramTimeDerivative⟩

end FCapacityPotentialTimeEvolution

end

/-! ## Part 9: The witnesses, the consumers and the gates -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open FCapacityNineConsumers
open FCapacityPotentialTimeEvolutionNative
open FCapacityPotentialTimeEvolutionConsumers
open FCapacityPotentialTimeEvolutionSupplement

namespace FCapacityPotentialTimeEvolution

universe uE uN uF

/-! ## 1. One-variable calculus of the witness potentials -/

/-- The time derivative of the scaling potential is the scaling speed. -/
theorem hasDerivAt_scalingPotential (n : ℕ) {c τ : ℝ} (h : 0 < c + τ) :
    HasDerivAt (scalingPotential n c) (scalingSpeed n c τ) τ := by
  have h1 : HasDerivAt (fun s : ℝ => c + s) 1 τ := (hasDerivAt_id τ).const_add c
  have h2 : HasDerivAt (fun s : ℝ => Real.log (c + s)) ((c + τ)⁻¹ * 1) τ :=
    (Real.hasDerivAt_log h.ne').comp τ h1
  have h3 : HasDerivAt (scalingPotential n c)
      (2 * (n : ℝ) * (1 * Real.log (c + τ) + (c + τ) * ((c + τ)⁻¹ * 1) - 1)) τ :=
    ((h1.mul h2).sub h1).const_mul (2 * (n : ℝ))
  refine h3.congr_deriv ?_
  unfold scalingSpeed
  rw [mul_one, mul_inv_cancel₀ h.ne']
  ring

/-- The time derivative of the scaling speed, `2n / (c + τ)`. -/
theorem hasDerivAt_scalingSpeed (n : ℕ) {c τ : ℝ} (h : 0 < c + τ) :
    HasDerivAt (scalingSpeed n c) (2 * (n : ℝ) / (c + τ)) τ := by
  have h1 : HasDerivAt (fun s : ℝ => c + s) 1 τ := (hasDerivAt_id τ).const_add c
  have h2 : HasDerivAt (scalingSpeed n c) (2 * (n : ℝ) * ((c + τ)⁻¹ * 1)) τ :=
    ((Real.hasDerivAt_log h.ne').comp τ h1).const_mul (2 * (n : ℝ))
  refine h2.congr_deriv ?_
  rw [mul_one, div_eq_mul_inv]

/-- The scaling potential is smooth on `[0, T]` when `c > 0`. -/
theorem contDiffOn_scalingPotential (n : ℕ) {c : ℝ} (hc : 0 < c) (T : ℝ) :
    ContDiffOn ℝ ∞ (scalingPotential n c) (Icc (0 : ℝ) T) := by
  have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => c + s) (Icc (0 : ℝ) T) :=
    contDiffOn_const.add contDiffOn_id
  have h2 : ContDiffOn ℝ ∞ (fun s : ℝ => Real.log (c + s)) (Icc (0 : ℝ) T) :=
    h1.log fun s hs => (add_pos_of_pos_of_nonneg hc hs.1).ne'
  exact contDiffOn_const.mul ((h1.mul h2).sub h1)

/-- The torus potential is smooth on `[0, T]`. -/
theorem contDiffOn_torusPotential (T : ℝ) :
    ContDiffOn ℝ ∞ torusPotential (Icc (0 : ℝ) T) := by
  have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => 2 + s) (Icc (0 : ℝ) T) :=
    contDiffOn_const.add contDiffOn_id
  have h2 : ContDiffOn ℝ ∞ (fun s : ℝ => Real.log (2 + s)) (Icc (0 : ℝ) T) :=
    h1.log fun s hs => (add_pos_of_pos_of_nonneg two_pos hs.1).ne'
  exact contDiffOn_const.mul (((h1.mul h2).sub h1).sub contDiffOn_const)

/-! ## 2. Spatially constant potentials over the scaling family -/

section SpatiallyConstant

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
variable [IsManifold 𝓘(ℝ, E) ∞ N]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- A real function on a product `ℝ × N` that depends on the time only is jointly smooth on a
slab if it is smooth on the time interval. -/
theorem contMDiffOn_time_only {P : ℝ → ℝ} {S : Set ℝ} (hP : ContDiffOn ℝ ∞ P S) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × N => P p.1) (S ×ˢ univ) :=
  (contMDiffOn_iff_contDiffOn.mpr hP).comp contMDiff_fst.contMDiffOn fun _ hp => hp.1

/-- Every hypothesis of the evolution identity for a spatially constant potential `P` with
time derivative `Q = 2 n log (c + τ)`, over the scaling family `α τ = (c + τ) • h`, `χ = h`,
`F = 1`. -/
theorem spatiallyConstant_hypotheses {h : DifferentialForm 𝓘(ℝ, E) N 2} (h11 : IsReal11 h)
    (hpos : ∀ x, PosAt h x) {c T : ℝ} (hc : 0 < c) {P Q : ℝ → ℝ}
    (hPs : ContDiffOn ℝ ∞ P (Icc (0 : ℝ) T))
    (hPQ : ∀ τ ∈ Icc (0 : ℝ) T, HasDerivAt P (Q τ) τ)
    (hQ : ∀ τ ∈ Icc (0 : ℝ) T, Q τ = 2 * (Module.finrank ℂ E : ℝ) * Real.log (c + τ))
    (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun _ : N => P τ)) :
    (∀ τ : ℝ, IsReal11 ((c + τ) • h)) ∧
    (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : N) (u u' : TangentSpace 𝓘(ℝ, E) x),
      HasDerivWithinAt (fun s : ℝ => ((c + s) • h) x ![u, u']) (h x ![u, u'])
        (Icc (0 : ℝ) T) τ) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × N => P p.1) (Icc (0 : ℝ) T ×ˢ univ) ∧
    (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, PosAt ((c + τ) • h +
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N))
        (fun _ : N => P τ) (hφ τ)) x) ∧
    (∀ τ ∈ Ioc (0 : ℝ) T, ∀ _ : N,
      HasDerivWithinAt (fun s : ℝ => P s) (Q τ) (Icc (0 : ℝ) T) τ) ∧
    (∀ τ ∈ Ioc (0 : ℝ) T, ∀ x : N,
      Q τ = 2 * Real.log (volumeRatio ((c + τ) • h +
        manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N))
          (fun _ : N => P τ) (hφ τ)) h x / 1)) := by
  have hform : ∀ τ : ℝ, (c + τ) • h +
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N))
        (fun _ : N => P τ) (hφ τ) = (c + τ) • h := fun τ => by
    rw [manifoldDdc_const, add_zero]
  refine ⟨fun τ => isReal11_smul (c + τ) h11, ?_, contMDiffOn_time_only hPs, ?_, ?_, ?_⟩
  · intro τ _ x u u'
    exact (((hasDerivWithinAt_id τ (Icc (0 : ℝ) T)).const_add c).mul_const
      (h x ![u, u'])).congr_deriv (one_mul _)
  · intro τ hτ x
    rw [hform]
    exact posAt_smul (add_pos_of_pos_of_nonneg hc hτ.1) (hpos x)
  · intro τ hτ _
    exact (hPQ τ ⟨hτ.1.le, hτ.2⟩).hasDerivWithinAt
  · intro τ hτ x
    have hcτ : 0 < c + τ := add_pos hc hτ.1
    have hs := pointwise_scaling E N h h h x (c + τ) hcτ
    rw [hform, div_one, hs.1, (hs.2.2 h11 (hpos x)).1, mul_one, Real.log_pow,
      hQ τ ⟨hτ.1.le, hτ.2⟩]
    ring

end SpatiallyConstant

/-- Producer: every hypothesis of E6 at the scaling family. -/
theorem scalingFamilyHypotheses : ScalingFamilyHypotheses.{uE, uN} := by
  intro E _ _ _ N _ _ _
  dsimp only
  intro h h11 hpos c T hc _
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  have hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun _ : N => scalingPotential (Module.finrank ℂ E) c τ) := fun _ => contMDiff_const
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := spatiallyConstant_hypotheses h11 hpos hc
    (contDiffOn_scalingPotential (Module.finrank ℂ E) hc T)
    (fun τ hτ => hasDerivAt_scalingPotential _ (add_pos_of_pos_of_nonneg hc hτ.1))
    (fun τ _ => rfl) hφ
  exact ⟨hφ, fun _ => contMDiff_const, a1, fun _ => one_pos, a2, a3, a4, a5, a6⟩

/-- Consumer of E6 at the scaling family: the right side of the identity is `2n / (c + τ)`,
by uniqueness of the derivative of `2n log (c + τ)` within `[0, T]`. -/
theorem scalingFamilyConsumer : ScalingFamilyConsumer.{uE, uN} := by
  intro h6 E _ _ _ N _ _ _
  dsimp only
  intro h h11 hpos c T hc hT hφ hv τ hτ x
  have hreal : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
  have hcτ : 0 < c + τ := add_pos hc hτ.1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := spatiallyConstant_hypotheses h11 hpos hc
    (contDiffOn_scalingPotential (Module.finrank ℂ E) hc T)
    (fun τ hτ => hasDerivAt_scalingPotential _ (add_pos_of_pos_of_nonneg hc hτ.1))
    (fun τ _ => rfl) hφ
  have hE6 := h6 E N h h (fun τ => (c + τ) • h) (fun _ => 1)
    (fun τ _ => scalingPotential (Module.finrank ℂ E) c τ) hφ
    (fun τ _ => scalingSpeed (Module.finrank ℂ E) c τ) hv T hT h11 hpos a1
    (fun _ => one_pos) a2 a3 a4 a5 a6 τ hτ x
  exact (uniqueDiffOn_Icc hT τ ⟨hτ.1.le, hτ.2⟩).eq_deriv _ hE6
    (hasDerivAt_scalingSpeed (Module.finrank ℂ E) hcτ).hasDerivWithinAt

/-- Producer: every hypothesis of E6 at the torus witness. -/
theorem torusEvolutionHypotheses (hp : SquareTorusProjContract)
    (hm : SquareTorusManifoldContract hp) : TorusEvolutionHypotheses hp hm := by
  let _ : ChartedSpace ℂ SquareTorus := squareTorusChartedSpace hp
  have _ : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := hm
  have _ : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold
  intro η h11 hpos T _
  have hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun _ : SquareTorus => torusPotential τ) := fun _ => contMDiff_const
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := spatiallyConstant_hypotheses h11 hpos two_pos
    (contDiffOn_torusPotential T) (fun τ hτ => hasDerivAt_torusPotential hτ.1)
    (fun τ _ => by
      rw [Module.finrank_self, Nat.cast_one, mul_one]
      rfl) hφ
  exact ⟨hφ, fun _ => contMDiff_const, a1, a2, a3, a4, a5, a6⟩

/-- Consumer of E6 on the torus: hypothesis 14 of the torus witness, from the supplier. -/
theorem torusEvolutionConsumer : TorusEvolutionConsumer := by
  intro h6 hp hm
  let _ : ChartedSpace ℂ SquareTorus := squareTorusChartedSpace hp
  have _ : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := hm
  have _ : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold
  intro J η h11 hpos T hT hφ hv τ hτ x
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := spatiallyConstant_hypotheses h11 hpos two_pos
    (contDiffOn_torusPotential T) (fun τ hτ => hasDerivAt_torusPotential hτ.1)
    (fun τ _ => by
      rw [Module.finrank_self, Nat.cast_one, mul_one]
      rfl) hφ
  exact h6 ℂ SquareTorus η η (fun τ => (2 + τ) • η) (fun _ => 1)
    (fun τ _ => torusPotential τ) hφ (fun τ _ => torusSpeed τ) hv T hT h11 hpos a1
    (fun _ => one_pos) a2 a3 a4 a5 a6 τ hτ x

/-! ## 3. Contract 9 with the evolution identity derived -/

/-- Consumer: contract 9 with its hypothesis `hEvol` replaced by `∂_τ α = χ` and joint
smoothness. `hEvol` is E6 at the same data. -/
theorem contractNineFromEvolution : ContractNineFromEvolutionConsumer.{uE, uN} :=
  fun h6 h9 E _ _ _ N _ _ _ _ h ζ θ₀ χ α F φ hφ v hv ψ hψ T κ Cχ C₀ Aψ
      p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 dα dJ
      p21 p22 p23 p24 =>
    h9 E N h ζ θ₀ χ α F φ hφ v hv ψ hψ T κ Cχ C₀ Aψ
      p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19
      (h6 E N h χ α F φ hφ v hv T p1 p5 p6 p10 p14 dα dJ p17 p18 p19)
      p21 p22 p23 p24

/-! ## 4. The path of `2 × 2` matrices with off-diagonal entries -/

/-- Producer: the hypotheses of E1 at `detPath`. -/
theorem detPathHypotheses : DetPathHypotheses := by
  refine ⟨fun i j => ?_, ?_⟩
  · have h1 : HasDerivWithinAt (fun s : ℝ => 1 + s) 1 univ 0 :=
      (hasDerivWithinAt_id 0 univ).const_add 1
    have h2 : HasDerivWithinAt (fun s : ℝ => s) 1 univ 0 := hasDerivWithinAt_id 0 univ
    have h3 : HasDerivWithinAt (fun _ : ℝ => (2 : ℝ)) 0 univ 0 := hasDerivWithinAt_const 0 univ 2
    fin_cases i <;> fin_cases j
    · exact h1
    · exact h2
    · exact h2
    · exact h3
  · simp [detPath, Matrix.det_fin_two_of]

/-- Consumer: E1 applied to the produced hypotheses. -/
theorem detPathLiteralConsumer : DetPathLiteralConsumer :=
  fun h1 hyp => h1 2 detPath detPathDeriv univ 0 hyp.1 hyp.2

/-- The numeric values at `detPath`. -/
theorem detPathEvaluation : DetPathEvaluation := by
  refine ⟨fun s => ?_, ?_⟩
  · simp only [detPath, Matrix.det_fin_two_of]
    ring
  · have hinv : (detPath 0)⁻¹ = !![1, 0; 0, 1 / 2] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [detPath, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv]
    simp [detPathDeriv, Matrix.trace_fin_two]

/-! ## 5. The quadratic of E2 on the line, both ends of the time interval included -/

/-- The second derivative of `y ↦ c y²` on the line. -/
theorem fderiv_fderiv_const_mul_sq (c : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y : ℝ => c * y ^ 2)) 1 1 1 = 2 * c := by
  have h1 : fderiv ℝ (fun y : ℝ => c * y ^ 2) =
      fun y : ℝ => (2 * c * y) • ContinuousLinearMap.id ℝ ℝ := by
    funext y
    have hd : HasDerivAt (fun y : ℝ => c * y ^ 2) (c * (2 * y ^ 1 * 1)) y :=
      ((hasDerivAt_id y).pow 2).const_mul c
    rw [hd.hasFDerivAt.fderiv]
    ext
    simp
    ring
  have h2 : HasDerivAt (fun y : ℝ => (2 * c * y) • ContinuousLinearMap.id ℝ ℝ)
      ((2 * c * 1) • ContinuousLinearMap.id ℝ ℝ) 1 :=
    ((hasDerivAt_id (1 : ℝ)).const_mul (2 * c)).smul_const (ContinuousLinearMap.id ℝ ℝ)
  rw [h1, h2.hasFDerivAt.fderiv]
  simp

/-- Consumer of E2: the quadratic `(s² + 1) y²` at every time of `[0, 1]`. -/
theorem flatMixedDerivativeConsumer : FlatMixedDerivativeConsumer := by
  intro h2 τ hτ
  have hΨ : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => (p.1 ^ 2 + 1) * p.2 ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    ((((contDiff_fst.pow 2).add contDiff_const).mul (contDiff_snd.pow 2)) :
      ContDiff ℝ 3 fun p : ℝ × ℝ => (p.1 ^ 2 + 1) * p.2 ^ 2).contDiffOn
  refine h2 ℝ (fun p : ℝ × ℝ => (p.1 ^ 2 + 1) * p.2 ^ 2) (fun y : ℝ => 2 * τ * y ^ 2) univ
    0 1 τ zero_lt_one hτ isOpen_univ hΨ (fun y _ => ?_) 1 (mem_univ _) 1 1
  have hd : HasDerivAt (fun s : ℝ => (s ^ 2 + 1) * y ^ 2) ((2 * τ ^ 1 * 1 + 0) * y ^ 2) τ :=
    ((((hasDerivAt_id τ).pow 2).add (hasDerivAt_const τ (1 : ℝ))).mul_const (y ^ 2))
  refine hd.hasDerivWithinAt.congr_deriv ?_
  ring

/-- The numeric values of the second derivatives. -/
theorem flatMixedDerivativeEvaluation : FlatMixedDerivativeEvaluation :=
  ⟨fun s => fderiv_fderiv_const_mul_sq (s ^ 2 + 1), fun τ =>
    (fderiv_fderiv_const_mul_sq (2 * τ)).trans (by ring)⟩

/-! ## 6. Boundary cases -/

/-- Complex dimension zero. -/
theorem evolutionDimensionZeroBoundary : EvolutionDimensionZeroBoundary := by
  intro E _ _ _ N _ _ _ hdim ω₁ γ h F x
  have h1 := dimension_zero_boundary E N hdim ω₁ γ x
  have h2 := dimension_zero_boundary E N hdim ω₁ h x
  refine ⟨by rw [h1.2, mul_zero], ?_⟩
  rw [h2.1, one_div, Real.log_inv]
  ring

/-- The empty matrix. -/
theorem matrixLogDetFinZeroBoundary : MatrixLogDetFinZeroBoundary := by
  intro A B
  exact ⟨Matrix.det_isEmpty, by simp [Matrix.trace]⟩

/-- The empty carrier. -/
theorem evolutionEmptyCarrierBoundary : EvolutionEmptyCarrierBoundary :=
  empty_carrier_boundary

/-! ## 7. `Model n` as a complex manifold over itself -/

/-- A real function on `ℝ × F` that is smooth on a set in the sense of normed spaces is
smooth there for the product manifold structure. -/
theorem contMDiffOn_prod_of_contDiffOn {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × F → ℝ} {s : Set (ℝ × F)} (h : ContDiffOn ℝ ∞ f s) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ f s := by
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact h

section AffinePotential

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
variable [IsManifold 𝓘(ℝ, E) ∞ N]

/-- `ddᶜ (A + a f) = a ddᶜ f`. -/
theorem manifoldDdc_const_add_mul {f : N → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (A a : ℝ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => A + a * f y)) :
    manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N))
        (fun y => A + a * f y) hg =
      a • manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N)) f hf := by
  have e : (fun y => A + a * f y) = (fun _ : N => A) + a • f := by
    funext y
    simp [smul_eq_mul]
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (a • f) :=
    (ContDiff.contMDiff
      (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t : ℝ => a * t)).comp hf
  revert hg
  rw [e]
  intro hg
  rw [manifoldDdc_add _ contMDiff_const hs hg, manifoldDdc_const, zero_add,
    manifoldDdc_smul _ a hf hs]

end AffinePotential

section ModelSelf

variable (n : ℕ)

/-- The derivative of the identity chart of `Model n` is the identity. -/
theorem mfderiv_refl_model (y a : Model n) :
    mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (OpenPartialHomeomorph.refl (Model n)) y a = a := by
  change mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (id : Model n → Model n) y a = a
  rw [mfderiv_id]
  rfl

/-- The identity chart of `Model n` is a standard chart for its canonical complex
structure. -/
theorem isStandardChartFor_refl_model :
    IsStandardChartFor (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)) n
      (OpenPartialHomeomorph.refl (Model n)) := by
  refine ⟨contMDiffOn_id, contMDiffOn_id, ?_⟩
  intro y _ (v : Model n)
  have hJ : (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n) y v :
      Model n) = Complex.I • v := canonicalRealTangentJ_eq_smul y v
  exact (mfderiv_refl_model n y _).trans (hJ.trans
    (congrArg (complexJ n) (mfderiv_refl_model n y v)).symm)

/-- On `Model n`, `ddᶜ` for the canonical complex structure is the flat `ddC`. -/
theorem manifoldDdc_model_apply {f : Model n → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ f) (z a b : Model n) :
    manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n)) f hf z
      ![a, b] = ddC f z ![a, b] := by
  have h := manifoldDdc_apply_of_isStandardChartFor
    (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
    (isStandardChartFor_refl_model n) hf (y := z) (Set.mem_univ z) a b
  exact h.trans (congrArg₂ (fun a' b' : Model n => ddC f z ![a', b'])
    (mfderiv_refl_model n z a) (mfderiv_refl_model n z b))

/-- Positivity of `ddᶜ f` on `Model n` from positivity of the flat `ddC` on `(v, iv)`. -/
theorem posAt_manifoldDdc_model {f : Model n → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ f) (z : Model n)
    (H : ∀ v : Model n, v ≠ 0 → 0 < ddC f z ![v, complexJ n v]) :
    PosAt (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
      f hf) z := by
  intro (v : Model n) hv
  have hJ : (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n) z v :
      Model n) = Complex.I • v := canonicalRealTangentJ_eq_smul z v
  exact lt_of_lt_of_eq (H v hv) ((manifoldDdc_model_apply n hf z v (Complex.I • v)).symm.trans
    (congrArg (fun b : Model n => manifoldDdc (ComplexManifold.canonicalRealTangentJ
      (E := Model n) (M := Model n)) f hf z ![v, b]) hJ).symm)

/-! ### Smoothness of the data (the supplement) -/

/-- The squared norm of `Model n` is smooth. -/
theorem normSqSmooth : NormSqSmoothContract := fun _ => (contDiff_norm_sq ℂ).contMDiff

/-- The quartic potential is smooth. -/
theorem quarticSmooth : QuarticSmoothContract := fun m => by
  have h : ContDiff ℝ ∞ fun z : Model m => ‖z‖ ^ 2 + (‖z‖ ^ 2) ^ 2 :=
    (contDiff_norm_sq ℂ).add ((contDiff_norm_sq ℂ).pow 2)
  have e : (fun z : Model m => ‖z‖ ^ 2 + ‖z‖ ^ 4) = fun z : Model m => ‖z‖ ^ 2 + (‖z‖ ^ 2) ^ 2 := by
    funext z
    ring
  rw [e]
  exact h.contMDiff

/-- The potential and the speed of the quadratic solution are smooth in the point. -/
theorem quadraticDataSmooth : QuadraticDataSmoothContract := fun _ _ _ _ =>
  ⟨(contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℂ))).contMDiff,
    (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℂ))).contMDiff⟩

/-! ### The standard form and the quadratic solution -/

/-- The standard form `ddᶜ ‖z‖²` is positive. -/
theorem posAt_normSqForm (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))
    (z : Model n) :
    PosAt (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
      (fun z : Model n => ‖z‖ ^ 2) hsq) z :=
  posAt_manifoldDdc_model n hsq z fun v hv => by
    rw [ddC_norm_sq]
    have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
    positivity

/-- `ω τ = (1 + kτ) h₀` for the quadratic solution. -/
theorem quad_omega (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))
    (k b τ : ℝ) (hφ : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadPotential n k b τ)) :
    (1 + (k - b) * τ) • manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n)
        (M := Model n)) (fun z : Model n => ‖z‖ ^ 2) hsq +
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
        (quadPotential n k b τ) hφ =
    (1 + k * τ) • manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n)
      (M := Model n)) (fun z : Model n => ‖z‖ ^ 2) hsq := by
  have h := manifoldDdc_const_add_mul hsq
    (2 * (n : ℝ) / k * ((1 + k * τ) * Real.log (1 + k * τ) - k * τ)) (b * τ) hφ
  rw [show manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
    (quadPotential n k b τ) hφ = _ from h, ← add_smul]
  congr 1
  ring

/-- `χ + ddᶜ v = k h₀` for the quadratic solution. -/
theorem quad_chi (hsq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun z : Model n => ‖z‖ ^ 2))
    (k b τ : ℝ) (hv : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadSpeed n k b τ)) :
    (k - b) • manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n)
        (M := Model n)) (fun z : Model n => ‖z‖ ^ 2) hsq +
      manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
        (quadSpeed n k b τ) hv =
    k • manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n)
      (M := Model n)) (fun z : Model n => ‖z‖ ^ 2) hsq := by
  have h := manifoldDdc_const_add_mul hsq (2 * (n : ℝ) * Real.log (1 + k * τ)) b hv
  rw [show manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
    (quadSpeed n k b τ) hv = _ from h, ← add_smul]
  congr 1
  ring

/-- The time derivative of the quadratic potential is the quadratic speed. -/
theorem hasDerivAt_quadPotential {k : ℝ} (b : ℝ) {τ : ℝ} (hk : k ≠ 0) (h : 0 < 1 + k * τ)
    (z : Model n) :
    HasDerivAt (fun s : ℝ => quadPotential n k b s z) (quadSpeed n k b τ z) τ := by
  have h0 : HasDerivAt (fun s : ℝ => k * s) (k * 1) τ := (hasDerivAt_id τ).const_mul k
  have h1 : HasDerivAt (fun s : ℝ => 1 + k * s) (k * 1) τ := h0.const_add 1
  have h2 : HasDerivAt (fun s : ℝ => Real.log (1 + k * s)) (k * 1 / (1 + k * τ)) τ :=
    h1.log h.ne'
  have h3 : HasDerivAt (fun s : ℝ => b * s * ‖z‖ ^ 2) (b * 1 * ‖z‖ ^ 2) τ :=
    ((hasDerivAt_id τ).const_mul b).mul_const (‖z‖ ^ 2)
  have h4 : HasDerivAt (fun s : ℝ => quadPotential n k b s z)
      (2 * (n : ℝ) / k * (k * 1 * Real.log (1 + k * τ) +
        (1 + k * τ) * (k * 1 / (1 + k * τ)) - k * 1) + b * 1 * ‖z‖ ^ 2) τ :=
    (((h1.mul h2).sub h0).const_mul (2 * (n : ℝ) / k)).add h3
  refine h4.congr_deriv ?_
  unfold quadSpeed
  have hne : 1 + k * τ ≠ 0 := h.ne'
  field_simp
  ring

/-- The quadratic potential is jointly smooth on the closed slab. -/
theorem contMDiffOn_quadPotential {k : ℝ} (hk : 0 < k) (b T : ℝ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Model n => quadPotential n k b p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) := by
  have h0 : ContDiff ℝ ∞ (fun p : ℝ × Model n => k * p.1) := contDiff_const.mul contDiff_fst
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Model n => 1 + k * p.1) (Icc (0 : ℝ) T ×ˢ univ) :=
    (contDiff_const.add h0).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × Model n => Real.log (1 + k * p.1))
      (Icc (0 : ℝ) T ×ˢ univ) :=
    h1.log fun p hp => (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk.le hp.1.1)).ne'
  have h3 : ContDiff ℝ ∞ (fun p : ℝ × Model n => b * p.1 * ‖p.2‖ ^ 2) :=
    (contDiff_const.mul contDiff_fst).mul ((contDiff_norm_sq ℂ).comp contDiff_snd)
  exact contMDiffOn_prod_of_contDiffOn
    ((contDiffOn_const.mul ((h1.mul h2).sub h0.contDiffOn)).add h3.contDiffOn)

/-! ### The quartic reference form -/

/-- The Hessian of the squared norm. -/
theorem fderiv_fderiv_norm_sq_apply (z a b : Model n) :
    fderiv ℝ (fderiv ℝ (fun y : Model n => ‖y‖ ^ 2)) z a b = 2 * inner ℝ a b := by
  have hH : fderiv ℝ (2 • ⇑(innerSL ℝ (E := Model n))) z = 2 • innerSL ℝ := by
    change fderiv ℝ (⇑(2 • innerSL ℝ (E := Model n))) z = _
    exact (2 • innerSL ℝ (E := Model n)).fderiv
  rw [fderiv_norm_sq, hH]
  simp only [two_smul, _root_.add_apply]
  change inner ℝ a b + inner ℝ a b = 2 * inner ℝ a b
  ring

/-- The derivative of the quartic potential `‖y‖² + ‖y‖⁴`. -/
theorem fderiv_quartic :
    fderiv ℝ (fun y : Model n => ‖y‖ ^ 2 + ‖y‖ ^ 4) =
      fun y : Model n => (1 + 2 * ‖y‖ ^ 2) • (2 • innerSL ℝ y) := by
  funext y
  have h : HasFDerivAt (fun y : Model n => ‖y‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have e : (fun y : Model n => ‖y‖ ^ 2 + ‖y‖ ^ 4) =
      fun y : Model n => ‖y‖ ^ 2 + ‖y‖ ^ 2 * ‖y‖ ^ 2 := by
    funext y
    ring
  have hsum : HasFDerivAt (fun y : Model n => ‖y‖ ^ 2 + ‖y‖ ^ 2 * ‖y‖ ^ 2)
      (2 • innerSL ℝ y + (‖y‖ ^ 2 • (2 • innerSL ℝ y) + ‖y‖ ^ 2 • (2 • innerSL ℝ y))) y :=
    h.add (h.mul h)
  rw [e, hsum.fderiv]
  ext a
  simp
  ring

/-- The Hessian of the quartic potential:
`(1 + 2‖z‖²) · 2⟪a, b⟫ + 8 ⟪z, a⟫ ⟪z, b⟫`. -/
theorem fderiv_fderiv_quartic_apply (z a b : Model n) :
    fderiv ℝ (fderiv ℝ (fun y : Model n => ‖y‖ ^ 2 + ‖y‖ ^ 4)) z a b =
      (1 + 2 * ‖z‖ ^ 2) * (2 * inner ℝ a b) + 8 * inner ℝ z a * inner ℝ z b := by
  have hc : HasFDerivAt (fun y : Model n => 1 + 2 * ‖y‖ ^ 2) ((2 : ℝ) • (2 • innerSL ℝ z)) z :=
    (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul 2).const_add 1
  have hG : HasFDerivAt (fun y : Model n => 2 • innerSL ℝ y) (2 • innerSL ℝ (E := Model n)) z :=
    ((innerSL ℝ (E := Model n)).hasFDerivAt).const_smul 2
  have hprod : HasFDerivAt (fun y : Model n => (1 + 2 * ‖y‖ ^ 2) • (2 • innerSL ℝ y))
      ((1 + 2 * ‖z‖ ^ 2) • (2 • innerSL ℝ (E := Model n)) +
        ((2 : ℝ) • (2 • innerSL ℝ z)).smulRight (2 • innerSL ℝ z)) z := hc.smul hG
  rw [fderiv_quartic, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coe_innerSL_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  rw [show ∀ u w : Model n, (innerSL ℝ u) w = inner ℝ u w from fun _ _ => rfl]
  ring

/-- The quartic form on the diagonal `(v, iv)`. -/
theorem ddC_quartic_diagonal (z v : Model n) :
    ddC (fun y : Model n => ‖y‖ ^ 2 + ‖y‖ ^ 4) z ![v, complexJ n v] =
      2 * (1 + 2 * ‖z‖ ^ 2) * ‖v‖ ^ 2 + 4 * inner ℝ z v ^ 2 +
        4 * inner ℝ z (complexJ n v) ^ 2 := by
  rw [ddC_complex_diagonal, fderiv_fderiv_quartic_apply, fderiv_fderiv_quartic_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_complexJ]
  ring

end ModelSelf

/-- Producer: `ddᶜ (‖z‖² + ‖z‖⁴)` is a positive real `(1,1)`-form on `Model n`. -/
theorem curvedReferenceForm : CurvedReferenceFormContract := by
  intro n
  dsimp only
  intro hρ
  refine ⟨isReal11_manifoldDdc hρ, fun z => posAt_manifoldDdc_model n hρ z fun v hv => ?_⟩
  rw [ddC_quartic_diagonal]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  positivity

/-! ### Complex dimension one: the coefficient of the quartic form -/

/-- The real inner product of `Model 1` in the complex coordinate. -/
theorem inner_model_one (x y : Model 1) :
    inner ℝ x y = (x 0).re * (y 0).re + (x 0).im * (y 0).im := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, Complex.inner]
  simp [Complex.mul_re]
  ring

/-- In complex dimension one the quartic form is `(1 + 4‖z‖²)` times the standard form. -/
theorem ddC_quartic_model_one (z a b : Model 1) :
    ddC (fun y : Model 1 => ‖y‖ ^ 2 + ‖y‖ ^ 4) z ![a, b] =
      (1 + 4 * ‖z‖ ^ 2) * ddC (fun y : Model 1 => ‖y‖ ^ 2) z ![a, b] := by
  have hz : ‖z‖ ^ 2 = (z 0).re ^ 2 + (z 0).im ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_model_one]
    ring
  rw [ddC_apply, ddC_apply, fderiv_fderiv_quartic_apply, fderiv_fderiv_quartic_apply,
    fderiv_fderiv_norm_sq_apply, fderiv_fderiv_norm_sq_apply, hz]
  simp only [inner_model_one, complexJ_apply, PiLp.smul_apply, smul_eq_mul, Complex.I_mul_re,
    Complex.I_mul_im]
  ring

/-- Supplement: on `Model 1` the coefficient of `ddᶜ (‖z‖² + ‖z‖⁴)` relative to `ddᶜ ‖z‖²`
is `1 + 4‖z‖²`; it is `1` at the origin and `5` at a unit vector. -/
theorem nonconstantReferenceWitness : NonconstantReferenceWitness := by
  intro hsq hρ h₀ h₁
  have key : ∀ z : Model 1, volumeRatio h₁ h₀ z = 1 + 4 * ‖z‖ ^ 2 := by
    intro z
    have hc : 0 < 1 + 4 * ‖z‖ ^ 2 := by positivity
    have hG : twistedGram h₁ z = twistedGram ((1 + 4 * ‖z‖ ^ 2) • h₀) z := by
      ext i j
      exact (manifoldDdc_model_apply 1 hρ z _ _).trans ((ddC_quartic_model_one z _ _).trans
        (congrArg (fun t : ℝ => (1 + 4 * ‖z‖ ^ 2) * t)
          (manifoldDdc_model_apply 1 hsq z _ _).symm))
    have h1 : volumeRatio h₁ h₀ z = volumeRatio ((1 + 4 * ‖z‖ ^ 2) • h₀) h₀ z := by
      unfold volumeRatio
      rw [hG]
    have hs := pointwise_scaling.{0, 0} (Model 1) (Model 1) h₀ h₀ h₀ z (1 + 4 * ‖z‖ ^ 2) hc
    rw [h1, hs.1, (hs.2.2 (isReal11_manifoldDdc hsq) (posAt_normSqForm 1 hsq z)).1,
      finrank_euclideanSpace_fin, pow_one, mul_one]
  refine ⟨key, ?_, ?_⟩
  · rw [key]
    simp
  · have hone : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : Model 1)‖ = 1 := by simp
    rw [key, hone]
    norm_num

/-- The supplement. -/
theorem evolutionSupplement : EvolutionSupplement :=
  ⟨normSqSmooth, quarticSmooth, quadraticDataSmooth, nonconstantReferenceWitness⟩

/-! ### The quadratic solution: producer, consumer, evaluation -/

/-- Producer: every hypothesis of E6 at the quadratic solution, for an arbitrary positive
reference form. -/
theorem flatQuadraticHypotheses : FlatQuadraticHypotheses := by
  intro n
  dsimp only
  intro hsq
  have h011 := isReal11_manifoldDdc hsq
  have h0pos := posAt_normSqForm n hsq
  refine ⟨h011, h0pos, ?_⟩
  intro h h11 hpos k b T hk _
  have hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadPotential n k b τ) :=
    fun τ => (quadraticDataSmooth n k b τ).1
  have hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (quadSpeed n k b τ) :=
    fun τ => (quadraticDataSmooth n k b τ).2
  have hkτ : ∀ τ : ℝ, 0 ≤ τ → 0 < 1 + k * τ := fun τ hτ =>
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk.le hτ)
  refine ⟨hφ, hv, fun τ => isReal11_smul _ h011, fun z => mul_pos (Real.exp_pos _)
    (volumeRatio_pos h011 (h0pos z) h11 (hpos z)), ?_, contMDiffOn_quadPotential n hk b T,
    ?_, ?_, ?_⟩
  · intro τ _ z u u'
    exact ((((hasDerivWithinAt_id τ (Icc (0 : ℝ) T)).const_mul (k - b)).const_add 1).mul_const
      _).congr_deriv (by rw [mul_one]; rfl)
  · intro τ hτ z
    rw [quad_omega n hsq k b τ (hφ τ)]
    exact posAt_smul (hkτ τ hτ.1) (h0pos z)
  · intro τ hτ z
    exact (hasDerivAt_quadPotential n b hk.ne' (hkτ τ hτ.1.le) z).hasDerivWithinAt
  · intro τ hτ z
    have h1 := hkτ τ hτ.1.le
    have hR := volumeRatio_pos h011 (h0pos z) h11 (hpos z)
    have hs := pointwise_scaling.{0, 0} (Model n) (Model n) (manifoldDdc
      (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
      (fun z : Model n => ‖z‖ ^ 2) hsq) h h z (1 + k * τ) h1
    rw [quad_omega n hsq k b τ (hφ τ), hs.1, finrank_euclideanSpace_fin,
      mul_div_mul_right _ _ hR.ne', Real.log_div (pow_ne_zero _ h1.ne') (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp]
    unfold quadSpeed
    ring

/-- The values at the quadratic solution, produced independently of the contract. -/
theorem flatQuadraticEvaluation : FlatQuadraticEvaluation := by
  intro n
  dsimp only
  intro hsq k b τ hk hτ hφ hv z
  have h1 : 0 < 1 + k * τ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk.le hτ)
  have hs := pointwise_scaling.{0, 0} (Model n) (Model n)
    (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
      (fun z : Model n => ‖z‖ ^ 2) hsq)
    (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
      (fun z : Model n => ‖z‖ ^ 2) hsq)
    (k • manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model n) (M := Model n))
      (fun z : Model n => ‖z‖ ^ 2) hsq) z (1 + k * τ) h1
  refine ⟨manifoldDdc_const_add_mul hsq _ (b * τ) hφ, manifoldDdc_const_add_mul hsq _ b hv, ?_⟩
  rw [quad_omega n hsq k b τ hφ, quad_chi n hsq k b τ hv, hs.2.1, relTrace_smul,
    (hs.2.2 (isReal11_manifoldDdc hsq) (posAt_normSqForm n hsq z)).2,
    finrank_euclideanSpace_fin]
  field_simp

/-- Consumer of E6 at the quadratic solution, with the standard form as reference. -/
theorem flatQuadraticConsumer : FlatQuadraticConsumer := by
  intro h6 n
  dsimp only
  intro hsq k b T hk hT hφ hv τ hτ z
  obtain ⟨h011, h0pos, H⟩ := flatQuadraticHypotheses n hsq
  obtain ⟨_, _, a1, a2, a3, a4, a5, a6, a7⟩ := H _ h011 h0pos k b T hk hT
  exact h6 (Model n) (Model n) _ _ _ _ (quadPotential n k b) hφ (quadSpeed n k b) hv T hT
    h011 h0pos a1 a2 a3 a4 a5 a6 a7 τ hτ z

/-! ## 8. The gates -/

/-- All consumers and boundary clauses. -/
theorem allEvolutionConsumers : AllEvolutionConsumers.{uE, uN} :=
  ⟨contractNineFromEvolution, scalingFamilyConsumer, torusEvolutionConsumer,
    flatQuadraticConsumer, flatQuadraticEvaluation, detPathLiteralConsumer, detPathEvaluation,
    flatMixedDerivativeConsumer, flatMixedDerivativeEvaluation, evolutionDimensionZeroBoundary,
    matrixLogDetFinZeroBoundary, evolutionEmptyCarrierBoundary⟩

/-- The hypotheses of the consumers, all produced. -/
theorem evolutionWitnessProducers : EvolutionWitnessProducers.{uE, uN} :=
  ⟨scalingFamilyHypotheses, torusEvolutionHypotheses, flatQuadraticHypotheses,
    curvedReferenceForm, detPathHypotheses⟩

/-- The gate of the family: contracts, correspondences, producers, consumers. -/
theorem evolutionGate : EvolutionGate.{uE, uN, uF} :=
  ⟨evolutionContracts, evolutionCorrespondences, evolutionWitnessProducers,
    allEvolutionConsumers⟩

/-- The gate together with the supplement. -/
theorem expandedEvolutionGate : ExpandedEvolutionGate.{uE, uN, uF} :=
  ⟨evolutionGate, evolutionSupplement⟩

/-! ## 9. The contracts applied to the produced data

No hypothesis of a consumer is left open below: each statement is a consumer applied to the
proved contract and to produced data. -/

/-- The path with off-diagonal entries: `log (2 + 2s − s²)` has derivative `1` at `0`. -/
theorem detPath_log_det_hasDerivWithinAt :
    HasDerivWithinAt (fun s : ℝ => Real.log (2 * (1 + s) - s ^ 2)) 1 univ 0 := by
  have h : HasDerivWithinAt (fun s : ℝ => Real.log (detPath s).det)
      (((detPath 0)⁻¹ * detPathDeriv).trace) univ 0 :=
    detPathLiteralConsumer matrixLogDetPath detPathHypotheses
  have e : (fun s : ℝ => Real.log (detPath s).det) =
      fun s : ℝ => Real.log (2 * (1 + s) - s ^ 2) :=
    funext fun s => congrArg Real.log (detPathEvaluation.1 s)
  rw [e, detPathEvaluation.2] at h
  exact h

/-- E2 at both ends of the time interval: the right derivative `0` at `0` and the left
derivative `4` at `1` of `s ↦ 2 (s² + 1)`. -/
theorem flatMixed_endpoints :
    HasDerivWithinAt (fun s : ℝ => 2 * (s ^ 2 + 1)) 0 (Icc (0 : ℝ) 1) 0 ∧
      HasDerivWithinAt (fun s : ℝ => 2 * (s ^ 2 + 1)) 4 (Icc (0 : ℝ) 1) 1 := by
  have e : (fun s : ℝ => fderiv ℝ (fderiv ℝ (fun y : ℝ => (s ^ 2 + 1) * y ^ 2)) 1 1 1) =
      fun s : ℝ => 2 * (s ^ 2 + 1) := funext flatMixedDerivativeEvaluation.1
  have h0 := flatMixedDerivativeConsumer flatMixedDerivative 0 (left_mem_Icc.mpr zero_le_one)
  have h1 := flatMixedDerivativeConsumer flatMixedDerivative 1 (right_mem_Icc.mpr zero_le_one)
  rw [e, flatMixedDerivativeEvaluation.2] at h0 h1
  exact ⟨h0.congr_deriv (mul_zero 4), h1.congr_deriv (mul_one 4)⟩

/-- E1 for the empty matrix: the derivative is `0`. -/
theorem matrixLogDetPath_fin_zero (G : ℝ → Matrix (Fin 0) (Fin 0) ℝ)
    (G' : Matrix (Fin 0) (Fin 0) ℝ) (S : Set ℝ) (τ : ℝ) :
    HasDerivWithinAt (fun s : ℝ => Real.log (G s).det) 0 S τ :=
  (matrixLogDetPath 0 G G' S τ (fun i => i.elim0)
    (lt_of_lt_of_eq one_pos Matrix.det_isEmpty.symm)).congr_deriv
    (matrixLogDetFinZeroBoundary (G τ) G').2

section AppliedManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {N : Type uN} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
variable [IsManifold 𝓘(ℝ, E) ∞ N]

/-- The scaling family on any complex manifold with any positive real `(1,1)`-form: the
right side of the evolution identity is `2n / (c + τ)`. -/
theorem scaling_evolution_value {h : DifferentialForm 𝓘(ℝ, E) N 2} (h11 : IsReal11 h)
    (hpos : ∀ x, PosAt h x) {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {τ : ℝ}
    (hτ : τ ∈ Ioc (0 : ℝ) T) (x : N) :
    2 * relTrace
        ((c + τ) • h + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N))
          (fun _ : N => scalingPotential (Module.finrank ℂ E) c τ) contMDiff_const)
        (h + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := E) (M := N))
          (fun _ : N => scalingSpeed (Module.finrank ℂ E) c τ) contMDiff_const) x =
      2 * (Module.finrank ℂ E : ℝ) / (c + τ) :=
  scalingFamilyConsumer potentialTimeEvolution E N h h11 hpos c T hc hT
    (fun _ => contMDiff_const) (fun _ => contMDiff_const) τ hτ x

end AppliedManifold

/-- The square torus: there is a positive real `(1,1)`-form for which the evolution identity
holds with the value `2 / (2 + τ)`, for any proofs of the two torus producers. -/
theorem torus_evolution_value (hp : SquareTorusProjContract)
    (hm : SquareTorusManifoldContract hp) :
    letI : ChartedSpace ℂ SquareTorus := squareTorusChartedSpace hp
    letI : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := hm
    letI : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold
    ∃ η : DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 2, IsReal11 η ∧ (∀ x, PosAt η x) ∧
      ∀ T : ℝ, 0 < T → ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x : SquareTorus,
        2 * relTrace
            ((2 + τ) • η + manifoldDdc
              (ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := SquareTorus))
              (fun _ : SquareTorus => torusPotential τ) contMDiff_const)
            (η + manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := ℂ) (M := SquareTorus))
              (fun _ : SquareTorus => torusSpeed τ) contMDiff_const) x =
          2 * (2 + τ)⁻¹ := by
  let _ : ChartedSpace ℂ SquareTorus := squareTorusChartedSpace hp
  have _ : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := hm
  have _ : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold
  obtain ⟨η, h11, hpos⟩ := square_torus_form hp hm
  refine ⟨η, h11, hpos, fun T hT τ hτ x => ?_⟩
  have h := torusEvolutionConsumer potentialTimeEvolution hp hm η h11 hpos T hT
    (fun _ => contMDiff_const) (fun _ => contMDiff_const) τ hτ x
  exact (uniqueDiffOn_Icc hT τ ⟨hτ.1.le, hτ.2⟩).eq_deriv _ h
    (hasDerivAt_torusSpeed hτ.1.le).hasDerivWithinAt

/-- The quadratic solution on `Model n`, with produced smoothness: `∂_τ v = 2nk / (1 + kτ)`,
obtained from E6. For `b = k` the reference family is stationary and the whole derivative
comes from the interchange of `∂_τ` and `ddᶜ`. -/
theorem flatQuadratic_evolution_value (n : ℕ) {k : ℝ} (b : ℝ) {T : ℝ} (hk : 0 < k)
    (hT : 0 < T) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) T) (z : Model n) :
    HasDerivWithinAt (fun s : ℝ => quadSpeed n k b s z) (2 * ((n : ℝ) * k / (1 + k * τ)))
      (Icc (0 : ℝ) T) τ :=
  (flatQuadraticConsumer potentialTimeEvolution n (normSqSmooth n) k b T hk hT
    (fun τ => (quadraticDataSmooth n k b τ).1) (fun τ => (quadraticDataSmooth n k b τ).2)
    τ hτ z).congr_deriv (congrArg (fun t : ℝ => 2 * t)
      (flatQuadraticEvaluation n (normSqSmooth n) k b τ hk hτ.1.le
        (quadraticDataSmooth n k b τ).1 (quadraticDataSmooth n k b τ).2 z).2.2)

/-- Contract 9 with its hypothesis `hEvol` derived: the integrable lower bound under
`∂_τ α = χ` and joint smoothness on the closed slab, with no evolution hypothesis. The text
is that of `ContractNineFromEvolutionConsumer` after its two premises; the proof is that
consumer applied to the proved E6 and to the proved contract 9. -/
theorem integrableLowerBound_of_jointSmoothness :
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [CompactSpace N],
    letI : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
    let n : ℝ := (Module.finrank ℂ E : ℝ)
    ∀ (h ζ θ₀ χ : DifferentialForm 𝓘(ℝ, E) N 2) (α : ℝ → DifferentialForm 𝓘(ℝ, E) N 2)
      (F : N → ℝ) (φ : ℝ → N → ℝ) (hφ : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ τ))
      (v : ℝ → N → ℝ) (_hv : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v τ))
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
      -- NEW: `∂_τ α = χ`
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ (x : N) (u u' : TangentSpace 𝓘(ℝ, E) x),
        HasDerivWithinAt (fun s : ℝ => α s x ![u, u']) (χ x ![u, u']) (Icc (0 : ℝ) T) τ) →
      -- NEW: joint smoothness on the closed slab
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => φ p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) →
      (∀ x, PosAt (ζ + manifoldDdc J ψ hψ) x) →
      (∀ x, volumeRatio (ζ + manifoldDdc J ψ hψ) h x = Real.exp (ψ x) * F x) →
      (∀ x, |ψ x| ≤ Aψ) → (∀ τ ∈ Icc (0 : ℝ) T, ∀ x, |φ τ x| ≤ C₀) →
      let A : ℝ := max (Cχ / κ) 1
      let c₀ : ℝ := Real.exp (-Aψ / n)
      let CG : ℝ := 2 * n * max (max (Real.log T) 0 + 2 * Real.log (4 / c₀))
        (max (Real.log (2 / (A * c₀))) 0)
      ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
        2 * n * Real.log τ - (CG + 2 * A * (C₀ + Aψ)) ≤ v τ x :=
  contractNineFromEvolution potentialTimeEvolution integrable_lower_bound

/-- The coefficient of the quartic form on `Model 1` at the produced smoothness proofs: `1`
at the origin, `5` at a unit vector. -/
theorem nonconstantReference_values :
    volumeRatio
        (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1))
          (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4) (quarticSmooth 1))
        (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1))
          (fun z : Model 1 => ‖z‖ ^ 2) (normSqSmooth 1)) (0 : Model 1) = 1 ∧
      volumeRatio
        (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1))
          (fun z : Model 1 => ‖z‖ ^ 2 + ‖z‖ ^ 4) (quarticSmooth 1))
        (manifoldDdc (ComplexManifold.canonicalRealTangentJ (E := Model 1) (M := Model 1))
          (fun z : Model 1 => ‖z‖ ^ 2) (normSqSmooth 1))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : Model 1) = 5 :=
  (nonconstantReferenceWitness (normSqSmooth 1) (quarticSmooth 1)).2

end FCapacityPotentialTimeEvolution

end
