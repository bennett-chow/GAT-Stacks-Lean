/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
/-
SOURCE CONSUMERS — UNELABORATED, CORRECTED per project review (the related development).
Supersedes the frozen original `Consumers.lean` (seal a829f3b3…4649), which is unchanged.
No compiler was granted; never elaborated. No `sorry`, `admit`, `axiom` or placeholder proof.

Corrections:
* C1–C4 PRODUCE their witnesses: the smoothness of `‖z‖²` (`QuadSmoothStatement`) and the
  J-pullback smoothness on the model (`JPullbackSmoothStatement`) are existential outputs,
  never universally quantified hypotheses.
* The entire theorem `EntireFamilyTheorem` requires `FullFamilyContract`, the original
  correspondence, every consumer outright (`AllConsumers`), and `FamilyAppliesToConsumers`
  (each consumer is obtained by APPLYING the same family: the models `Fin k → ℂ` are
  second-countable Hausdorff complex manifolds, so `LocalFamilyContract` applies to them).
* C4 now carries an explicit produced NONZERO test form, with the exact rate bound to it.
* C2/C3 nonzero tests, C5 general dimension-one pairing and the separate rank-zero/empty
  boundaries are kept. No positive-dimensional example is replaced by a vacuous implication.

Covered: C1 nonzero ddᶜ (n = 1); C2 constant potential, nonzero background (n ≥ 1);
C3 quadratic/bump positivity and sign with negative control (n = 1); C4 varying background
with produced nonzero test and exact rate (n ≥ 1); C5 dimension-one pairing on an arbitrary
compact curve; B0 boundaries. No torus or other compact model is constructed or assumed.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent  -- the proposed public home
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrentOriginal  -- OriginalContract.lean
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Genuine consumers of the canonical potential current family (the related development)

See the header comment above for the list of consumers and boundary statements.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent.Consumers

open DifferentialGeometry ComplexManifold.PotentialCurrent
open DifferentialGeometry.ComplexDifferential (manifoldDdc)
open DifferentialGeometry.DifferentialForm (toFunction ofFunction)

attribute [local instance] ComplexManifold.realIsManifold

-- (A05 correction) Consumer names are written without underscores (`C1SmoothNonzeroDdc`, …,
-- `B0EmptyCarrier`), as the `defsWithUnderscore` linter requires; the C1–C5/B0 labels are
-- unchanged.

/-! ### Model data (all constructed from existing production operators) -/

/-- The model `Fin k → ℂ`, a complex manifold over itself (Mathlib `chartedSpaceSelf`). -/
abbrev Cn (k : ℕ) := Fin k → ℂ

/-- The quadratic potential `‖z‖² = Σ |zᵢ|²` on the model. -/
def quad (k : ℕ) (z : Cn k) : ℝ := ∑ i, Complex.normSq (z i)

/-- Smoothness of `‖z‖²` (a polynomial in the real coordinates); PRODUCED by each consumer. -/
def QuadSmoothStatement (k : ℕ) : Prop :=
  ContMDiff 𝓘(ℝ, Cn k) 𝓘(ℝ, ℝ) ∞ (quad k)

/-- The standard Kähler form `θ₀ = ½ ddᶜ‖z‖²` (= Σ dxᵢ∧dyᵢ), built with production
`manifoldDdc`; closed by `exteriorDerivative_manifoldDdc`, `J`-invariant by
`manifoldDdc_complexJ`. -/
def stdKahler (k : ℕ) (hq : QuadSmoothStatement k) : Form (Cn k) (Cn k) 2 :=
  (1 / 2 : ℝ) • manifoldDdc (J (E := Cn k) (M := Cn k)) (quad k) hq

/-- The complex-oriented real basis of the model induced by the standard complex basis. -/
def stdRealBasis (k : ℕ) : Module.Basis (Fin (k * 2)) ℝ (Cn k) :=
  ComplexManifold.complexRealBasis (Pi.basisFun ℂ (Fin k))

/-! ### C1 — smooth comparison with a nonzero ddᶜ (n = 1) -/

/-- C1. PRODUCE `hq` and `hJ` on `Cn 1`; then `ddᶜ‖z‖² = 2 dx∧dy ≠ 0`, and for every
compactly supported smooth function `η`, `T_{0,‖z‖²}(η) = 2 ∫ η dvolume` (main12
normalization `ddᶜ = i∂∂̄`, `i dz∧dz̄ = 2 dx∧dy`). -/
def C1SmoothNonzeroDdc : Prop :=
  ∃ (hq : QuadSmoothStatement 1) (hJ : JPullbackSmoothStatement (E := Cn 1) (M := Cn 1)),
    manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq ≠ 0 ∧
    ∀ η : Form (Cn 1) (Cn 1) 0, IsTestForm η →
      currentValue hJ (stdRealBasis 1) (by norm_num : 0 + 2 = 1 * 2) 0 (quad 1) η =
        2 * ∫ z, toFunction η z ∂volume

/-! ### C2 — constant potential, nonzero background (any n ≥ 1) -/

/-- C2. For every `k` and constant `c`, PRODUCE `hq`, `hJ` on `Cn (k+1)`; the current of
`(θ₀, c)` equals that of `(θ₀, 0)` and is NONZERO on a produced test form. -/
def C2ConstantPotential : Prop :=
  ∀ (k : ℕ) (c : ℝ),
    ∃ (hq : QuadSmoothStatement (k + 1))
      (hJ : JPullbackSmoothStatement (E := Cn (k + 1)) (M := Cn (k + 1))),
      (∀ η : Form (Cn (k + 1)) (Cn (k + 1)) (2 * k), IsTestForm η →
        currentValue hJ (stdRealBasis (k + 1)) (by ring : 2 * k + 2 = (k + 1) * 2)
            (stdKahler (k + 1) hq) (fun _ => c) η =
          currentValue hJ (stdRealBasis (k + 1)) (by ring) (stdKahler (k + 1) hq) 0 η) ∧
      ∃ η : Form (Cn (k + 1)) (Cn (k + 1)) (2 * k), IsTestForm η ∧
        currentValue hJ (stdRealBasis (k + 1)) (by ring) (stdKahler (k + 1) hq)
          (fun _ => c) η ≠ 0

/-! ### C3 — local quadratic/bump model: positivity and the distributional sign (n = 1) -/

/-- C3. PRODUCE `hq`, `hJ` on `Cn 1`; `ddᶜ‖z‖²` is pointwise semipositive (so Output 4
applies with the constant sequence); a PRODUCED nonnegative bump `η` has
`T_{0,‖z‖²}(η) > 0`, while the NEGATIVE CONTROL `-‖z‖²` gives `< 0` and exactly the negative
value, pinning the transpose sign `+1`. -/
def C3QuadraticBumpSign : Prop :=
  ∃ (hq : QuadSmoothStatement 1) (hJ : JPullbackSmoothStatement (E := Cn 1) (M := Cn 1)),
    IsSemipositive11 (0 + manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq) ∧
    ∃ η : Form (Cn 1) (Cn 1) 0, IsTestForm η ∧ (∀ z, 0 ≤ toFunction η z) ∧
      0 < currentValue hJ (stdRealBasis 1) (by norm_num) 0 (quad 1) η ∧
      currentValue hJ (stdRealBasis 1) (by norm_num) 0 (fun z => -quad 1 z) η < 0 ∧
      currentValue hJ (stdRealBasis 1) (by norm_num) 0 (fun z => -quad 1 z) η =
        -currentValue hJ (stdRealBasis 1) (by norm_num) 0 (quad 1) η

/-! ### C4 — varying-background convergence with a produced nonzero test (any n ≥ 1) -/

/-- C4. For every `k`, metric `g` and physically L¹_loc potential `φ`, PRODUCE `hq`, `hJ`
on `Cn (k+1)`. The backgrounds `θⱼ = (1 + 1/(j+1)) • θ₀` converge smoothly to `θ₀`, and
(i) on every test form the currents converge (Output 3);
(i′) on EVERY test form `η` the defect is EXACTLY `(1/(j+1)) ∫ θ₀ ∧ η` for every `j`
(linearity in the background; the identical potential term cancels);
(ii) a PRODUCED test form `η₀` has `∫ θ₀ ∧ η₀ ≠ 0`, the defect on `η₀` is EXACTLY
`(1/(j+1)) ∫ θ₀ ∧ η₀` for every `j` (hence nonzero for every `j`), and it tends to `0`. -/
def C4VaryingBackground : Prop :=
  ∀ (k : ℕ) (g : SmoothRiemannianMetric 𝓘(ℝ, Cn (k + 1)) (Cn (k + 1)))
    (φ : Cn (k + 1) → ℝ), IsPhysicalL1Loc g φ →
    ∃ (hq : QuadSmoothStatement (k + 1))
      (hJ : JPullbackSmoothStatement (E := Cn (k + 1)) (M := Cn (k + 1))),
      SmoothlyTendsto (fun j : ℕ => (1 + 1 / ((j : ℝ) + 1)) • stdKahler (k + 1) hq)
        (stdKahler (k + 1) hq) ∧
      (∀ η : Form (Cn (k + 1)) (Cn (k + 1)) (2 * k), IsTestForm η →
        Tendsto (fun j : ℕ => currentValue hJ (stdRealBasis (k + 1)) (by ring)
            ((1 + 1 / ((j : ℝ) + 1)) • stdKahler (k + 1) hq) φ η) atTop
          (𝓝 (currentValue hJ (stdRealBasis (k + 1)) (by ring) (stdKahler (k + 1) hq) φ η))) ∧
      (∀ η : Form (Cn (k + 1)) (Cn (k + 1)) (2 * k), IsTestForm η →
        ∀ j : ℕ,
          currentValue hJ (stdRealBasis (k + 1)) (by ring)
              ((1 + 1 / ((j : ℝ) + 1)) • stdKahler (k + 1) hq) φ η -
            currentValue hJ (stdRealBasis (k + 1)) (by ring)
              (stdKahler (k + 1) hq) φ η =
          (1 / ((j : ℝ) + 1)) * ComplexManifold.topIntegral (stdRealBasis (k + 1))
            (castForm (by ring) (DifferentialForm.wedge (stdKahler (k + 1) hq) η))) ∧
      ∃ η₀ : Form (Cn (k + 1)) (Cn (k + 1)) (2 * k), IsTestForm η₀ ∧
        ComplexManifold.topIntegral (stdRealBasis (k + 1))
            (castForm (by ring) (DifferentialForm.wedge (stdKahler (k + 1) hq) η₀)) ≠ 0 ∧
        ∀ j : ℕ,
          currentValue hJ (stdRealBasis (k + 1)) (by ring)
              ((1 + 1 / ((j : ℝ) + 1)) • stdKahler (k + 1) hq) φ η₀ -
            currentValue hJ (stdRealBasis (k + 1)) (by ring) (stdKahler (k + 1) hq) φ η₀ =
          (1 / ((j : ℝ) + 1)) * ComplexManifold.topIntegral (stdRealBasis (k + 1))
            (castForm (by ring) (DifferentialForm.wedge (stdKahler (k + 1) hq) η₀))

/-! ### C5 — dimension-one pairing on an arbitrary compact complex curve -/

/-- C5. For EVERY compact complex manifold `M` of complex dimension one, PRODUCE `hJ`; then
for every complex-oriented `b`, closed real (1,1) `θ` and physically L¹ `φ`:
`T_{θ,φ}(1) = ∫_M θ` (independent of `φ`), and smooth semipositive approximants force
`∫_M θ ≥ 0`. No compact example is constructed or assumed. -/
def C5DimensionOnePairing : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E]
    (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M],
    Module.finrank ℂ E = 1 →
    ∃ hJ : JPullbackSmoothStatement (E := E) (M := M),
    ∀ (b : Module.Basis (Fin (1 * 2)) ℝ E), ComplexManifold.IsComplexOriented b →
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) (φ : M → ℝ),
      IsClosedReal11 θ → IsPhysicalL1Loc g φ →
      currentValue hJ b (by norm_num : 0 + 2 = 1 * 2) θ φ (oneForm E M) =
          ComplexManifold.topIntegral b (castForm (by norm_num) θ) ∧
      ∀ S : SmoothApproximation g θ φ,
        (∀ j, IsSemipositive11
          (S.θs j + manifoldDdc (J (E := E) (M := M)) (S.φs j) (S.smooth j))) →
        0 ≤ ComplexManifold.topIntegral b (castForm (by norm_num) θ)

/-! ### B0 — separate boundary statements (not substitutes for C1–C5) -/

/-- B0(a). Complex dimension zero (rank zero) carries no degree-two current. -/
def B0DimensionZero : Prop := ∀ m : ℕ, m + 2 ≠ 0 * 2

/-- B0(b). On an empty carrier, PRODUCE `hJ`; every current value is zero. -/
def B0EmptyCarrier : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E]
    (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M] [IsEmpty M],
    ∃ hJ : JPullbackSmoothStatement (E := E) (M := M),
    ∀ {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
      (θ : Form E M 2) (φ : M → ℝ) (η : Form E M m),
      currentValue hJ b hm θ φ η = 0

/-- All consumers, each with produced witnesses. -/
def AllConsumers : Prop :=
  C1SmoothNonzeroDdc ∧ C2ConstantPotential ∧ C3QuadraticBumpSign ∧ C4VaryingBackground ∧
    C5DimensionOnePairing ∧ B0DimensionZero ∧ B0EmptyCarrier

/-- The consumers are obtained by APPLYING the same family (at universe level 0, where all
models live): `LocalFamilyContract` at `E = M = Cn k`, and `CompactPairingContract` /
`LocalFamilyContract` at the compact curve of C5. -/
def FamilyAppliesToConsumers : Prop :=
  FullFamilyContract.{0, 0} → AllConsumers

universe uE uM

/-- THE ENTIRE THEOREM required of the implementation phase, universe-polymorphic in the
model and manifold: the full family (with produced O1–O3), the literal original
correspondence, every consumer outright, and the derivation of the consumers from the
family at the models' universe. -/
def EntireFamilyTheorem : Prop :=
  FullFamilyContract.{uE, uM} ∧ Original.OriginalImpliedByFamily.{uE, uM} ∧ AllConsumers ∧
    FamilyAppliesToConsumers

end ComplexManifold.PotentialCurrent.Consumers
