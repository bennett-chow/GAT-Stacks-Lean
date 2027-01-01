/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
/-
ORIGINAL SOURCE CONTRACT — UNELABORATED (the related development, project revision).
CORRECTED per project review: the correspondence is split into a LOCAL part (no compactness)
and a separate compact PAIRING part, each also required as a produced standalone statement.
The frozen original file (seal a829f3b3…4649) is unchanged.

This file transcribes, with exact locators, what the ORIGINAL sources assert about linear
currents of potentials, stated over the SAME native carriers as `ProposedContract.lean`.
It fixes the target the family must imply WITHOUT weakening. It is never elaborated; no
`sorry`, `admit`, `axiom` or placeholder proof.

Sources (hashes in INPUTS.json; exact excerpts under inputs/):
  MAIN12  project notes, sha256 a0d7c734…b3d885 (local starter copy)
    l.228–241  currents on coordinate open sets; derivatives by integration by parts;
               positivity on strongly positive (n-1,n-1) test forms (sums of iℓ∧ℓ̄);
               α-psh ⇔ α + ddᶜφ positive current.
    l.274, l.294–296  ddᶜ = i∂∂̄;  dᶜf = -J^*df/2;  (J^*α)(V) = α(JV).
    l.343  GLZ uses ddᶜ_GLZ = 2i∂∂̄ (scalar conversion Φ = φ/2 only).
    l.8354–8402  lem:m10-identification;  l.8414–8432  cor:m11-canonical-family.
  P37     library/09-Analytic-MMP/PengMMP37/PengMMP37.tex, sha256 d58df9be…598351
    l.18598–18646  identification for every parameter (adiabatic18:eq:limit-equation,
                   adiabatic18:eq:identification): bounded potentials converging away from
                   the analytic exceptional set converge in local L¹ ON THE RESOLUTION and
                   "their currents converge distributionally"; explicitly NOT generic L¹
                   continuity of Monge–Ampère.
    l.22026–22045  proof of product21:cor:C11: background `α_t + Cω_E` independent of M,
                   dominated convergence on a fixed resolution gives local L¹, "the positive
                   currents converge distributionally".
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent  -- the proposed public home

/-!
# Original source contract of the canonical potential current (the related development)

See the header comment above for the sources, locators and the correspondence obligations.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent.Original

open DifferentialGeometry ComplexManifold.PotentialCurrent
open DifferentialGeometry.ComplexDifferential (manifoldDdc)

universe uE uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SecondCountableTopology M]

attribute [local instance] ComplexManifold.realIsManifold
-- (A05 correction) `private`, as in production, so the linters do not see auto-named local
-- instances (`defsWithUnderscore`, `docBlame`, `docBlameThm`).
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

-- (repair 1, project review) Local compactness is DERIVED from the original finite-dimensional
-- complex charted structure; σ-compactness then follows from Mathlib's instance
-- `sigmaCompactSpace_of_locallyCompact_secondCountable` with the original second-countable
-- topology. No caller hypothesis is added; this also covers every open submanifold `U`.
-- (A03 correction) As a local instance this has no synthesis order (`ChartedSpace E M` needs the
-- topology of `E`), so the same derived instance is supplied by `letI` where it is used: in `μ`.

-- (repair 3, project review) The existing DG normed structures on tangent spaces, as local instances.
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

section Clauses

variable (hJ : JPullbackSmoothStatement (E := E) (M := M))
  {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)

/-- MAIN12 l.232–236: a real (1,1) current is POSITIVE when it is nonnegative on strongly
positive (n-1,n-1) test forms. -/
def IsPositiveCurrent (θ : Form E M 2) (φ : M → ℝ) : Prop :=
  ∀ (hmp : m = 2 * (n - 1)) (η : Form E M m), IsTestForm η →
    IsStronglyPositive (castForm hmp η) → 0 ≤ currentValue hJ b hm θ φ η

/-- MAIN12 l.226–228: `φ` is `θ`-plurisubharmonic in the current sense: `θ + ddᶜφ` is a
positive current. (Upper semicontinuity of a representative is NOT part of this linear
family; it belongs to the pluripotential producers.) -/
def IsCurrentPsh (θ : Form E M 2) (φ : M → ℝ) : Prop :=
  IsPositiveCurrent hJ b hm θ φ

/-- P37 l.18619–18623 and l.22031–22035, LOCAL RESOLUTION FORM. On an open set `U` of a
complex manifold (in the sources: the fixed resolution, `U` a coordinate patch or the preimage
of a regular set), smooth potentials with pointwise positive smooth currents for backgrounds
converging smoothly, converging to `φ` in physical local L¹ on `U`, have currents converging
on every test form supported in `U`, and the limit is positive there. No compactness of `M`,
no uniform convergence and no boundedness beyond local L¹ is used by THIS step. -/
def OriginalLinearCurrentPassage : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) (φ : M → ℝ),
    IsClosedReal11 θ → IsPhysicalL1Loc g φ → ComplexManifold.IsComplexOriented b →
    ∀ (U : TopologicalSpace.Opens M) (S : SmoothApproximation g θ φ),
      (∀ j, ∀ x ∈ U, ∀ v w, ((S.θs j + manifoldDdc (J (E := E) (M := M)) (S.φs j) (S.smooth j))
          x ![J x v, J x w] = (S.θs j + manifoldDdc (J (E := E) (M := M)) (S.φs j)
            (S.smooth j)) x ![v, w]) ∧
        0 ≤ (S.θs j + manifoldDdc (J (E := E) (M := M)) (S.φs j) (S.smooth j)) x ![v, J x v]) →
      ∀ (η : Form E M m) (K : Set M), IsCompact K → K ⊆ U → VanishesOff η K →
        Tendsto (fun j => currentValue hJ b hm (S.θs j) (S.φs j) η) atTop
            (𝓝 (currentValue hJ b hm θ φ η)) ∧
        (∀ hmp : m = 2 * (n - 1),
          IsStronglyPositive (castForm hmp η) → 0 ≤ currentValue hJ b hm θ φ η)

/-- MAIN12 l.294–296 and l.274: the normalization. On smooth functions the family's `ddᶜ`
is the production `manifoldDdc` (dᶜf = -J^*df/2), so `ddᶜ = i∂∂̄`; the GLZ convention
`2i∂∂̄` enters only through `Φ = φ/2` at the scalar level (l.343) and never here. -/
def OriginalNormalization : Prop :=
  ∀ (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ),
    formDdc hJ (DifferentialForm.ofFunction φ hφ) =
      manifoldDdc (J (E := E) (M := M)) φ hφ

/-- The grant's separate geometric producer (Output 6), compact `M`: the pairing with
`h^{n-1}` of a closed positive (1,1) reference form is the cohomological pairing of `θ`.
(A05 correction) The body never uses compactness, so the unused `[CompactSpace M]` argument is
removed; compactness is quantified only in `OriginalPairingHolds`. -/
def OriginalPairing : Prop :=
  ∀ (θ h : Form E M 2) (φ : M → ℝ) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M),
    IsClosedReal11 θ → IsPhysicalL1Loc g φ → IsClosedReal11 h →
    (∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < h x ![v, J x v]) →
    ∀ hmp : m = 2 * (n - 1),
      currentValue hJ b hm θ φ (castForm hmp.symm (formWedgePow h (n - 1))) =
        ComplexManifold.topIntegral b
          (castForm (by omega) (DifferentialForm.wedge θ
            (castForm hmp.symm (formWedgePow h (n - 1)))))

/-! ### Explicit NON-CLAIMS (grant): none of these is asserted, assumed, or implied here.

* continuity of the complex Monge–Ampère operator under arbitrary L¹ convergence;
* any nonlinear wedge-product limit `(θⱼ + ddᶜφⱼ)^k → (θ + ddᶜφ)^k`, k ≥ 2;
* zero Monge–Ampère mass on pluripolar sets (Bedford–Taylor, cited in main12 l.8392–8396);
* bounded psh extension across analytic sets / klt extension (P37 l.18615–18618);
* heat realization, the singular canonical-flow identification (lem:m10-identification),
  the metric completion, or any geometric headline. -/

end Clauses

/-! ### Correspondence (corrected per project review)

The LOCAL original clauses (the P37 resolution passage and the main12 normalization) hold on
EVERY original second-countable Hausdorff complex manifold, compact or not, with a PRODUCED
J-pullback witness; compactness enters ONLY the pairing clause. Each is required both as a
standalone produced statement (`…Holds`) and as a consequence of the corresponding family
contract (`…ImpliedByFamily`), so the entire theorem proves the literal original statements. -/

/-- The original local clauses on one manifold, with a produced witness. No compactness. -/
def OriginalLocalAt : Prop :=
  ∃ hJ : JPullbackSmoothStatement (E := E) (M := M),
    OriginalNormalization hJ ∧
    ∀ {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2),
      OriginalLinearCurrentPassage hJ b hm

/-- The original pairing clause with a produced witness, on one manifold; `OriginalPairingHolds`
requires it exactly for the COMPACT ones. (A05 correction: unused `[CompactSpace M]` removed.) -/
def OriginalPairingAt : Prop :=
  ∃ hJ : JPullbackSmoothStatement (E := E) (M := M),
    ∀ {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2),
      OriginalPairing hJ b hm

/-- The original local clauses on every original manifold (no `CompactSpace`). -/
def OriginalLocalHolds : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M],
    OriginalLocalAt (E := E) (M := M)

/-- The original pairing on every compact original manifold. -/
def OriginalPairingHolds : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M],
    OriginalPairingAt (E := E) (M := M)

/-- CORRESPONDENCE, local part: the general local family implies the original local clauses,
WITHOUT any compactness. -/
def OriginalLocalImpliedByFamily : Prop :=
  LocalFamilyContract.{uE, uM} → OriginalLocalHolds.{uE, uM}

/-- CORRESPONDENCE, pairing part: compactness belongs only here. -/
def OriginalPairingImpliedByFamily : Prop :=
  CompactPairingContract.{uE, uM} → OriginalPairingHolds.{uE, uM}

/-- The literal original correspondence required of the entire theorem. -/
def OriginalImpliedByFamily : Prop :=
  OriginalLocalImpliedByFamily.{uE, uM} ∧ OriginalPairingImpliedByFamily.{uE, uM}

end ComplexManifold.PotentialCurrent.Original
