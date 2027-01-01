/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenVocabulary
import RicciFlow.Bamler.Structure.ForwardFlatChartsProof

/-! # hLim general-`n` port: frozen statement-only leaves for rows 4 and 5

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147 (pseudolocality).
Plan `the project notes`, §2 rows 3 and 18.

Statements only, no proofs. They are the binders over which
`forwardFlatChartsGen_of_children` (`HLimGenForwardFlatCharts.lean`) is proved:

* `ForwardWindowShiStatementGen E n` (row 3, sibling of `ForwardWindowShiStatement`; the n=4
  node is itself an open leaf);
* `ChartsInitialGeometryStatementGen E n` (part of row 18, sibling of
  `ChartsInitialGeometryStatement`; the n=4 node is proved, by `chartsInitialGeometry`, but
  its proof uses `n = 4` through `svAssemble 4` and is not yet ported).

Both bodies are the n=4 bodies with `Fin 4` replaced by `Fin n`, `Module.finrank ℝ E = 4`
by `Module.finrank ℝ E = n`, and the Gen premise `2 ≤ n` (the convention of
`CentredSplitStaticEntropyLimitStatementGen` and `LemWeakBckwdsPseudoStatement`). The
`_four` bridges show each is the n=4 statement at `n = 4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Row 3 (open leaf): Shi's estimates on the fixed forward window, in dimension `n`.**
Sibling of `ForwardWindowShiStatement`. Rows regular on `[Tᵢ - 3, Tᵢ + 3]`, centred charts
from `ℝⁿ`, flat past convergence on `[Tᵢ - 1/8, Tᵢ - 1/16]`, and on each compact `K` a
uniform bound `|Rm|(χ i x, Tᵢ + σ) ≤ C_K` for `σ ∈ [-1/16, 1/8]`: then every derivative of
the coordinate coefficients is uniformly bounded on `[-1/16, 1/8] × K × B̄ × B̄`.

*Why true (checked by hand, any `n ≥ 2`).* The n=4 argument uses the dimension only as the
model `ℝ⁴`: the past `C⁰` convergence makes `χ i` a uniform local diffeomorphism near `K`;
the past `C²` convergence bounds `|Rm|` on `[-1/8, -1/16]`; the local interior Shi estimate
(Shi JDG 30 (1989); Chow–Lu–Ni Thm 14.16, valid in every dimension, constants depending on
`n`) started at `-1/8` bounds every `|∇^m Rm|` at `χ i x` on `[-1/16, 1/8]`; Hamilton's
coordinate lemma (Amer. J. Math. 117 (1995) §2, any dimension), integrated from the slice
`-1/16`, bounds every mixed derivative of the coefficients. -/
def ForwardWindowShiStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  (∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular) →
  CentredChartsRegularGen X n p U χ →
  FlatWindowConvergesGen X n T χ (-1 / 8) (-1 / 16) →
  (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
    ∀ σ ∈ Icc (-1 / 16 : ℝ) (1 / 8),
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (T i + σ)) (χ i x) ≤
        C) →
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ v ∈ Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
      ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))) v‖ ≤ C

/-- **Row 18 part (port pending): chart convergence gives almost-Euclidean balls, in
dimension `n`.** Sibling of `ChartsInitialGeometryStatement`. If centred charts from `ℝⁿ`
converge to the Euclidean metric at times `T i` (`EuclideanChartsConverge X n`), then for
every `δ, r > 0` and compact `K`, eventually every time-`T i` ball of radius `r` about a chart
image `ψ i x`, `x ∈ K`, has scalar curvature `≥ -1/r²` and is `δ`-almost Euclidean.

*Why true (checked by hand, any `n ≥ 2`).* Proved at `n = 4` by `chartsInitialGeometry`. The
argument is the same in dimension `n`: the `C⁰` closeness puts the row ball of radius `r`
about `ψ i x` inside the chart image of the compact `r'`-neighbourhood of `K` (`r' > r`);
there the `C²` closeness makes the scalar curvature tend to `0`, and the `C⁰` closeness
makes `ψ i` a `(1 + o(1))`-bi-Lipschitz, volume- and area-almost-preserving chart, so the
sharp Euclidean isoperimetric inequality of `ℝⁿ` (`n ≥ 2`) transfers with defect `δ`. -/
def ChartsInitialGeometryStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  EuclideanChartsConverge X n T p U ψ →
  ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r → ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
    ∀ᶠ i in atTop, ∀ x ∈ K,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric ((X i).data.S.base.metric (T i)))
        (ψ i x : ModelChanged E (X i).data.M) r δ

/-! ## Bridges to dimension four -/

/-- At `n = 4` the Gen Shi leaf is `ForwardWindowShiStatement`. -/
theorem forwardWindowShiStatementGen_four :
    ForwardWindowShiStatementGen.{u} E 4 ↔ ForwardWindowShiStatement.{u} E :=
  ⟨fun h hd => h hd (by norm_num), fun h hd _ => h hd⟩

/-- At `n = 4` the Gen initial geometry is `ChartsInitialGeometryStatement`. -/
theorem chartsInitialGeometryStatementGen_four :
    ChartsInitialGeometryStatementGen.{u} E 4 ↔ ChartsInitialGeometryStatement.{u} E :=
  ⟨fun h hd => h hd (by norm_num), fun h hd _ => h hd⟩

/-- The Gen initial geometry holds at `n = 4` (`chartsInitialGeometry`). -/
theorem chartsInitialGeometryGen_four : ChartsInitialGeometryStatementGen.{u} E 4 :=
  chartsInitialGeometryStatementGen_four.2 chartsInitialGeometry

end RicciFlow.Bamler.Structure
