/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowRescaleSupportIdentProof

/-! # (a2-iii-v): the slice identification is the identity of points (J433)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the setting of Subsection 2.3 (l.640–671).

`SliceIsoValStatement n` (`RowRescaleSupportIdentProof.lean`) is proved here as `sliceIsoVal`.
The identity is definitional, but a bare `rfl` makes the kernel compare the projections out of the
two different support subtypes (of `μ'_t` and of `μ_{i, λ⁻² t}`) before unfolding them. The proof
below peels `sliceIso` one isometry at a time with lemmas that are each `rfl` on a single subtype.

Consequences, unconditional: (a2-iii) `rowRescaleSupportIdent`, (a2) `rowConjugateParabolicRescale`,
(R1) `noncollapsedRFLimitRescaleExists`, and Minkowski (F) over CSR(n,4) alone,
`noncollapsedSpacetimeStarCoverFinite_of_canonicalSplittingRegularityFour'`.

No route through hstar, `NashTransferCoreStatement'`, `NashRowOriginalRadius*`, `Lem_tdrrm`(g),
SC / FX inputs or `Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace SmoothSeq.RowRescale

open SmoothSeq.ParabolicRescaleRow

/-- The inverse inclusion of a full support is the identity of points (a local copy of
`Box27RowRescaleIdent.lean`'s `ofConjugateHeatFlowSupportSliceIsometry_symm_val`). -/
private theorem supportSliceIsometry_symm_val {I : Set ℝ} {F : MetricFlow.{0} I}
    (μ : F.ConjugateHeatFlow) (t : I)
    (h : (μ.probability t : Measure (F.Slice t)).support = univ) (y : F.Slice t) :
    ((ofConjugateHeatFlowSupportSliceIsometry μ t h).symm y).val = y :=
  rfl

variable {n : ℕ} [NeZero n] (S : SmoothSeq n) (lam : ℝ≥0) [NeZero lam] (i : ℕ)

/-- The middle isometry is the identity of points. -/
theorem midIso_val (t : limitTimes (lifespan S lam i)) (y : (flow S lam i).Slice t) :
    ScaledMetric.val (midIso S lam i t y) = toM S i y :=
  rfl

/-- `sliceIso` unfolded at a point: the inverse inclusion of the support of `μ_{i, λ⁻² t}`, after
the identity `midIso`, after the inclusion of the support of `μ'_t`. -/
theorem sliceIso_val (t : limitTimes (lifespan S lam i))
    (x : (ofConjugateHeatFlowSupport (conj S lam i)).flow.Slice t) :
    ScaledMetric.val (sliceIso S lam i t x) =
      (ofConjugateHeatFlowSupportSliceIsometry (S.μ i) (parabolicPreTime (post S lam i t))
        (S.support_μ_eq_univ i _)).symm (ScaledMetric.val (midIso S lam i t x.val)) :=
  rfl

end SmoothSeq.RowRescale

open SmoothSeq.ParabolicRescaleRow SmoothSeq.RowRescale

/-- **(a2-iii-v): the slice identification is the identity of `M_i`** (`SliceIsoValStatement`). -/
theorem sliceIsoVal (n : ℕ) [NeZero n] : SliceIsoValStatement n := by
  intro S lam _ i t x
  have h1 := congrArg (fun y => toM S i (Subtype.val y)) (sliceIso_val S lam i t x)
  have h2 := congrArg (toM S i) (supportSliceIsometry_symm_val (S.μ i)
    (parabolicPreTime (post S lam i t)) (S.support_μ_eq_univ i _)
    (ScaledMetric.val (midIso S lam i t x.val)))
  have h3 := congrArg (toM S i) (midIso_val S lam i t x.val)
  exact h1.trans (h2.trans h3)

/-- **(a2-iii)** (`RowRescaleSupportIdentStatement`), unconditional. -/
theorem rowRescaleSupportIdent (n : ℕ) [NeZero n] : RowRescaleSupportIdentStatement n :=
  rowRescaleSupportIdent_of_sliceIsoVal n (sliceIsoVal n)

/-- **(a2)** (`RowConjugateParabolicRescaleStatement`), unconditional. -/
theorem rowConjugateParabolicRescale (n : ℕ) [NeZero n] :
    RowConjugateParabolicRescaleStatement n :=
  rowConjugateParabolicRescale_of_supportIdent (rowRescaleSupportIdent n)

/-- **(R1)** (`NoncollapsedRFLimitRescaleExistsStatement`), unconditional. -/
theorem noncollapsedRFLimitRescaleExists (n : ℕ) [NeZero n] :
    NoncollapsedRFLimitRescaleExistsStatement n :=
  noncollapsedRFLimitRescaleExists_of_supportIdent (rowRescaleSupportIdent n)

/-- **Minkowski (F) over CSR(n,4) alone** (the ConeALE 2.16′ / 2.18 Minkowski input). -/
theorem noncollapsedSpacetimeStarCoverFinite_of_canonicalSplittingRegularityFour'
    (hcsr : CanonicalSplittingRegularityFourStatement) :
    NoncollapsedSpacetimeStarCoverFiniteStatement :=
  noncollapsedSpacetimeStarCoverFinite_of_canonicalSplittingRegularityFour_of_sliceIsoVal hcsr
    fun n _ => sliceIsoVal n

end RicciFlow.Bamler.Structure
