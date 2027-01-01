/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngineChildren
import RicciFlow.Bamler.Structure.ConeLimitEngineMass
import RicciFlow.Bamler.Structure.AlmostRadialHessianEnergy

/-! # The almost-cone child closed over four sub-statements

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830). Write `q = 4τ(f - W) - |y|²` for
the almost radial potential. The proof has four steps:

1. **maximal static slice** (`MaximalStaticSliceStatement`): the regular part
   `R_t` of the `𝔽`-limit at the slice, presented as a `SplitStaticLimit`. It
   has full Gaussian mass, and it is complete along sequences with uniform
   curvature bounds (points with curvature bounds are regular);
2. **radial identities** (`RadialIdentitiesStatement`): from almost
   selfsimilarity, staticity and splitting, `∇²q = 2(g - Σ dyₐ²)`,
   `|∇q|² = 4q`, `q ≥ 0`, and `∇q ⊥ ∇yₐ` with `|∇yₐ| = 1`, on every static
   split limit;
3. **link compactness** (`ProperShellsStatement`): under the working
   assumption with `k = n - Δ`, the shells `{a ≤ q ≤ b, |y| ≤ R}` of the
   maximal slice are compact, and the unit link `{q = 1, y = 0}` is nonempty
   (source line 5776);
4. **Hessian ⇒ cone** (`HessianConeStructureStatement`): on a Ricci-flat
   locally split static limit with these identities and compact shells, the
   gradient flow of `q` gives the cone map `Link × (0, ∞) × ℝ^k → Limit`, with
   the cone metric, unit link curvature, the link orientation from the rows,
   and the Gaussian cone measure.

The statements are frozen from the source. Proofs may bridge to upstream
declarations by adapter theorems.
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

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The limit almost radial potential `q∞ = 4τ∞(f∞ - W∞) - |y∞|²`. -/
def radialPotential (L : SplitStaticLimit k X y t) (x : L.Limit) : ℝ :=
  4 * L.age * (L.potential x - L.entropy) - ∑ a : Fin k, L.coordinate a x ^ 2

/-- The pointwise Riemann norm of the limit metric. -/
def riemannNorm (L : SplitStaticLimit k X y t) (x : L.Limit) : ℝ :=
  Real.sqrt (normSq0S L.metric x 4 (metricRm04At L.metric x))

/-- **DEPRECATED (REVISE 2026-11-28, false as a property of `R_t`):** use
`IsRowMaximal`. In dimension four the cone limits are flat with singular
vertices (e.g. `(ℝ⁴/ℤ₂) ∖ {0}`), so `R_t` is not complete along flat Cauchy
sequences. Maximality of the static slice. The Gaussian measure has mass one, and
every Cauchy sequence (for the Riemannian distance of the limit) whose points
carry curvature bounds `ρ⁻²` on their `ρ`-balls converges in the limit. -/
def IsMaximal (L : SplitStaticLimit k X y t) : Prop :=
  L.gaussianMeasure univ = 1 ∧
  ∀ ρ : ℝ, 0 < ρ → ∀ x : ℕ → L.Limit,
    (∀ η : ℝ, 0 < η → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      riemannianEDistOf L.metric (x i) (x j) < ENNReal.ofReal η) →
    (∀ i, ∀ z, riemannianEDistOf L.metric (x i) z < ENNReal.ofReal ρ →
      L.riemannNorm z ≤ ρ⁻¹ ^ 2) →
    ∃ xlim : L.Limit, Tendsto x atTop (𝓝 xlim)

/-- The radial identities of the limit (source, proof of
`Thm_limit_from_almost_cone`): `q ≥ 0`, `∇²q = 2(g - Σ dyₐ ⊗ dyₐ)`,
`|∇q|² = 4q`, and `|∇(q + c yₐ)|² = |∇q|² + c²` (so `∇q ⊥ ∇yₐ` and `|∇yₐ| = 1`). -/
def HasRadialIdentities (L : SplitStaticLimit k X y t) : Prop :=
  ∀ x : L.Limit, 0 ≤ L.radialPotential x ∧
    hessTensorAt L.metric L.radialPotential x =
      (2 : ℝ) • (metricTensor0S L.metric x - ∑ a : Fin k,
        (differential1FormFun (I := 𝓡 4) (L.coordinate a) x).product
          (differential1FormFun (I := 𝓡 4) (L.coordinate a) x)) ∧
    normGradSqFun L.metric L.radialPotential x = 4 * L.radialPotential x ∧
    ∀ (a : Fin k) (c : ℝ),
      normGradSqFun L.metric (fun z => L.radialPotential z + c * L.coordinate a z) x =
        normGradSqFun L.metric L.radialPotential x + c ^ 2

/-- Compact shells and a nonempty unit link: `{x | q x ∈ [a, b], |yₐ x| ≤ R}` is
compact for `0 < a`, and some point has `q = 1` and `y = 0`. -/
def HasProperShells (L : SplitStaticLimit k X y t) : Prop :=
  (∃ x : L.Limit, L.radialPotential x = 1 ∧ ∀ a, L.coordinate a x = 0) ∧
  ∀ a b R : ℝ, 0 < a →
    IsCompact {x : L.Limit | L.radialPotential x ∈ Icc a b ∧ ∀ i, |L.coordinate i x| ≤ R}

end SplitStaticLimit

/-- **DEPRECATED (REVISE 2026-11-28, false at `(k, Δ) = (0, 4)`, circular at the
consumer instances):** use `RowMaximalStaticSliceStatement`.
**Sub-child 1 (maximal static slice).** The rows of the almost-cone child
have a maximal static split limit at the given slices. -/
def MaximalStaticSliceStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = 4, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  KernelSlabPairLimit X hrows.hasRegularKernelSlab →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
    ∃ L : SplitStaticLimit k X y t, L.IsMaximal

/-- **Sub-child 2 (radial identities).** Every static split limit of split
static, selfsimilar rows at slices of age in `[1, 2]` has the radial identities. -/
def RadialIdentitiesStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitStaticLimit k X y t, L.HasRadialIdentities

/-- **DEPRECATED (REVISE 2026-11-28, over `IsMaximal`; false at `(k, Δ) = (4, 0)`):**
use `RowProperShellsStatement`.
**Sub-child 3 (link compactness, source line 5776).** Under the working
assumption at `Δ` with `k + Δ = 4`, a maximal static split limit with the radial
identities has compact shells and a nonempty unit link. -/
def ProperShellsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k Δ : ℕ) : Prop :=
  Module.finrank ℝ E = 4 → k + Δ = 4 → WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitStaticLimit k X y t, L.IsMaximal → L.HasRadialIdentities → L.HasProperShells

/-- **Sub-child 4 (Hessian ⇒ cone).** A static split limit of the rows with the
radial identities and compact shells carries the cone layer over itself, with
link dimension `m = 3 - k`. -/
def HessianConeStructureStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m : ℕ) : Prop :=
  Module.finrank ℝ E = 4 → m + k = 3 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitStaticLimit k X y t, L.HasRadialIdentities → L.HasProperShells →
    ∃ C : SplitConeLimit k m X y t, C.toSplitStaticLimit = L

/-- **The almost-cone child closed over its four sub-statements.** -/
theorem splitConeLimitOfPairLimit_of_children {k m Δ : ℕ}
    (hmax : MaximalStaticSliceStatement.{u} E k Δ)
    (hrad : RadialIdentitiesStatement.{u} E k)
    (hshell : ProperShellsStatement.{u} E k Δ)
    (hcone : HessianConeStructureStatement.{u} E k m) :
    SplitConeLimitOfPairLimitStatement.{u} E k m Δ := by
  intro hdim hmk hkΔ hWA A X δ y hrows htime hself hpair t hage
  obtain ⟨L, hL⟩ := hmax hdim hWA A X δ y hrows htime hself hpair t hage
  have hR := hrad hdim A X δ y hrows hself t hage L
  have hS := hshell hdim hkΔ hWA A X δ y hrows htime hself t hage L hL hR
  obtain ⟨C, -⟩ := hcone hdim hmk A X δ y hrows t hage L hR hS
  exact ⟨C⟩

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- Row-side maximality of the static slice. The Gaussian measure has mass
one. Points of the selected rows at the slices with a uniform curvature-radius
floor `ρ` and a uniform potential bound `G` are eventually chart images of
points of one compact set of the limit. (Regular points of the `𝔽`-limit are
exactly the limits of such points; Bamler's `r_Rm` is measured on the rows.) -/
def IsRowMaximal (L : SplitStaticLimit k X y t) : Prop :=
  L.gaussianMeasure univ = 1 ∧
  ∀ ρ : ℝ, 0 < ρ → ∀ G : ℝ, ∀ x : ∀ i, (X (L.subsequence i)).data.M,
    (∀ i, ENNReal.ofReal ρ ≤
      curvatureRadius (X (L.subsequence i)).data.S (x i) (t (L.subsequence i))) →
    (∀ i, kernelPotential (X (L.subsequence i)).data.S.base.metric
      (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
      (X (L.subsequence i)).data.basepoint (x i) ≤ G) →
    ∃ K : Set L.Limit, IsCompact K ∧
      ∀ᶠ i in atTop, ∃ z ∈ K, z ∈ L.domain i ∧ L.chart i z = x i

end SplitStaticLimit

/-- **Sub-child 1, revised (row-maximal static slice).** The rows of the
almost-cone child have a row-maximal static split limit at the given slices. -/
def RowMaximalStaticSliceStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = 4, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  KernelSlabPairLimit X hrows.hasRegularKernelSlab →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
    ∃ L : SplitStaticLimit k X y t, L.IsRowMaximal

/-- **Sub-child 3, revised (link compactness, source line 5776).** Under the
working assumption at `Δ` with `k + Δ = 4` and `k ≤ 3`, a row-maximal static
split limit with the radial identities has compact shells and a nonempty unit
link. -/
def RowProperShellsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k Δ : ℕ) : Prop :=
  Module.finrank ℝ E = 4 → k + Δ = 4 → k ≤ 3 → WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitStaticLimit k X y t, L.IsRowMaximal → L.HasRadialIdentities →
    L.HasProperShells

/-- **The almost-cone child closed over the revised sub-statements.** -/
theorem splitConeLimitOfPairLimit_of_rowChildren {k m Δ : ℕ}
    (hmax : RowMaximalStaticSliceStatement.{u} E k Δ)
    (hrad : RadialIdentitiesStatement.{u} E k)
    (hshell : RowProperShellsStatement.{u} E k Δ)
    (hcone : HessianConeStructureStatement.{u} E k m) :
    SplitConeLimitOfPairLimitStatement.{u} E k m Δ := by
  intro hdim hmk hkΔ hWA A X δ y hrows htime hself hpair t hage
  obtain ⟨L, hL⟩ := hmax hdim hWA A X δ y hrows htime hself hpair t hage
  have hR := hrad hdim A X δ y hrows hself t hage L
  have hS := hshell hdim hkΔ (by omega) hWA A X δ y hrows htime hself t hage L hL hR
  obtain ⟨C, -⟩ := hcone hdim hmk A X δ y hrows t hage L hR hS
  exact ⟨C⟩

end RicciFlow.Bamler.Structure
