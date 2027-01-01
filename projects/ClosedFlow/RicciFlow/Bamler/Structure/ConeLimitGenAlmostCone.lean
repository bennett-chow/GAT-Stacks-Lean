/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenEngine
import RicciFlow.Bamler.Structure.ConeLimitEngineMass

/-! # The almost-cone child in dimension `n`, closed over four sub-statements

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (Theorem 15.80, lines 5742–5856). The dimension-`n` mirror
of the revised route of `ConeLimitAlmostCone` (`splitConeLimitOfPairLimit_of_rowChildren`),
over the frozen `SplitStaticLimitGen` / `SplitConeLimitGen` of `ConeLimitEngineConeGen`.
With `q = 4τ(f - W) - |y|²`:

1. `RowMaximalStaticSliceStatementGen`: a row-maximal static split limit at the slices;
2. `RadialIdentitiesStatementGen`: `∇²q = 2(g - Σ dyₐ²)`, `|∇q|² = 4q`, `q ≥ 0`,
   `∇q ⊥ ∇yₐ`, `|∇yₐ| = 1` on every static split limit;
3. `RowProperShellsStatementGen`: on the diagonal `k + Δ = n`, compact shells and a
   nonempty unit link (line 5776);
4. `HessianConeStructureStatementGen`: Hessian ⇒ cone, for link dimension
   `m = n - k - 1 ≤ 3`.

Changes from the four-dimensional statements, besides `𝓡 4 → 𝓡 n` and
`(4πτ)^{-2} → (4πτ)^{-n/2}`: the dimension relation `m + k = 3` is `m + k + 1 = n`; the
sub-statements carry `k < n` (and the maximal slice also `k + Δ = n`), which the four-
dimensional statements did not need; the Hessian step carries `m ≤ 3`. Each addition only
weakens the sub-statement, and all hold at the use sites `(n - 2, 1, 2)` and `(n - 3, 2, 3)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace SplitStaticLimitGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The limit almost radial potential `q∞ = 4τ∞(f∞ - W∞) - |y∞|²`. -/
def radialPotential (L : SplitStaticLimitGen n k X y t) (x : L.Limit) : ℝ :=
  4 * L.age * (L.potential x - L.entropy) - ∑ a : Fin k, L.coordinate a x ^ 2

/-- The limit Gaussian measure `(4πτ∞)^{-n/2} e^{-f∞} dg∞` on the Borel structure of the
limit. -/
def gaussianMeasure (L : SplitStaticLimitGen n k X y t) :
    @Measure L.Limit (borel L.Limit) :=
  letI : MeasurableSpace L.Limit := borel L.Limit
  (riemannianVolumeMeasure (𝓡 n) L.Limit L.metric).withDensity
    fun x => ENNReal.ofReal (heatNormalizationGen n L.age * Real.exp (-L.potential x))

/-- The radial identities of the limit (source, proof of `Thm_limit_from_almost_cone`):
`q ≥ 0`, `∇²q = 2(g - Σ dyₐ ⊗ dyₐ)`, `|∇q|² = 4q`, and `|∇(q + c yₐ)|² = |∇q|² + c²`. -/
def HasRadialIdentities (L : SplitStaticLimitGen n k X y t) : Prop :=
  ∀ x : L.Limit, 0 ≤ L.radialPotential x ∧
    hessTensorAt L.metric L.radialPotential x =
      (2 : ℝ) • (metricTensor0S L.metric x - ∑ a : Fin k,
        (differential1FormFun (I := 𝓡 n) (L.coordinate a) x).product
          (differential1FormFun (I := 𝓡 n) (L.coordinate a) x)) ∧
    normGradSqFun L.metric L.radialPotential x = 4 * L.radialPotential x ∧
    ∀ (a : Fin k) (c : ℝ),
      normGradSqFun L.metric (fun z => L.radialPotential z + c * L.coordinate a z) x =
        normGradSqFun L.metric L.radialPotential x + c ^ 2

/-- Compact shells and a nonempty unit link: `{x | q x ∈ [a, b], |yₐ x| ≤ R}` is compact
for `0 < a`, and some point has `q = 1` and `y = 0`. -/
def HasProperShells (L : SplitStaticLimitGen n k X y t) : Prop :=
  (∃ x : L.Limit, L.radialPotential x = 1 ∧ ∀ a, L.coordinate a x = 0) ∧
  ∀ a b R : ℝ, 0 < a →
    IsCompact {x : L.Limit | L.radialPotential x ∈ Icc a b ∧ ∀ i, |L.coordinate i x| ≤ R}

/-- Row-side maximality of the static slice: Gaussian mass one, and row points at the
slices with a uniform curvature-radius floor `ρ` and potential bound `G` are eventually
chart images of points of one compact set of the limit. -/
def IsRowMaximal (L : SplitStaticLimitGen n k X y t) : Prop :=
  L.gaussianMeasure univ = 1 ∧
  ∀ ρ : ℝ, 0 < ρ → ∀ G : ℝ, ∀ x : ∀ i, (X (L.subsequence i)).data.M,
    (∀ i, ENNReal.ofReal ρ ≤
      curvatureRadius (X (L.subsequence i)).data.S (x i) (t (L.subsequence i))) →
    (∀ i, kernelPotential (X (L.subsequence i)).data.S.base.metric
      (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
      (X (L.subsequence i)).data.basepoint (x i) ≤ G) →
    ∃ K : Set L.Limit, IsCompact K ∧
      ∀ᶠ i in atTop, ∃ z ∈ K, z ∈ L.domain i ∧ L.chart i z = x i

end SplitStaticLimitGen

/-- **Sub-child 1 in dimension `n` (row-maximal static slice).** On the diagonal
`k + Δ = n` with `k < n`, the rows of the almost-cone child have a row-maximal static split
limit at the given slices. -/
def RowMaximalStaticSliceStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, k + Δ = n → ∀ hk : k < n,
  WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  KernelSlabPairLimit X hrows.hasRegularKernelSlab →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
    ∃ L : SplitStaticLimitGen n k X y t, L.IsRowMaximal

/-- **Sub-child 2 in dimension `n` (radial identities).** For `k < n`, every static split
limit of split static, selfsimilar rows at slices of age in `[1, 2]` has the radial
identities. -/
def RadialIdentitiesStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitStaticLimitGen n k X y t, L.HasRadialIdentities

/-- **Sub-child 3 in dimension `n` (link compactness, source line 5776).** Under the
working assumption at `Δ` with `k + Δ = n` and `k < n`, a row-maximal static split limit
with the radial identities has compact shells and a nonempty unit link. -/
def RowProperShellsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  Module.finrank ℝ E = n → k + Δ = n → k < n → WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitStaticLimitGen n k X y t, L.IsRowMaximal → L.HasRadialIdentities →
    L.HasProperShells

/-- **Sub-child 4 in dimension `n` (Hessian ⇒ cone).** For `m + k + 1 = n` and `m ≤ 3`, a
static split limit of the rows with the radial identities and compact shells carries the
cone layer over itself, with link dimension `m`. -/
def HessianConeStructureStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k m : ℕ) : Prop :=
  Module.finrank ℝ E = n → m + k + 1 = n → m ≤ 3 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitStaticLimitGen n k X y t, L.HasRadialIdentities → L.HasProperShells →
    ∃ C : SplitConeLimitGen n k m X y t, C.toSplitStaticLimitGen = L

/-- **The dimension-`n` almost-cone child over the four sub-statements.** -/
theorem splitConeLimitOfPairLimitGen_of_rowChildren {n k m Δ : ℕ}
    (hmax : RowMaximalStaticSliceStatementGen.{u} E n k Δ)
    (hrad : RadialIdentitiesStatementGen.{u} E n k)
    (hshell : RowProperShellsStatementGen.{u} E n k Δ)
    (hcone : HessianConeStructureStatementGen.{u} E n k m) :
    SplitConeLimitOfPairLimitStatementGen.{u} E n k m Δ := by
  intro hdim hmk hkΔ hm hWA A X δ y hrows htime hself hpair t hage
  obtain ⟨L, hL⟩ := hmax hdim hkΔ (by omega) hWA A X δ y hrows htime hself hpair t hage
  have hR := hrad hdim (by omega) A X δ y hrows hself t hage L
  have hS := hshell hdim hkΔ (by omega) hWA A X δ y hrows htime hself t hage L hL hR
  obtain ⟨C, -⟩ := hcone hdim hmk hm A X δ y hrows t hage L hR hS
  exact ⟨C⟩

end RicciFlow.Bamler.Structure
