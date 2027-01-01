/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceTail
import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularScaleProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceLimitUniqueProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmBallCompactProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusProof

/-! # The regular-slice leaves over the tail bad-row slice convergence

The consumers of the frozen `CodimTwoBadRowSliceConvergenceStatement E n` in
`CodimTwoBadRowSliceConvergence.lean` are re-fed here from its tail sibling
`CodimTwoBadRowSliceConvergenceTailStatement E n` (clause (4) guarded by
`∀ k, shiftStart ≤ -a`), never taking the unprimed statement as a binder.

* `codimTwoRegularSliceDensityCaptureAtAge_of_tail`: the density/capture target uses only
  clauses (2), (3) and (5) of the slice convergence (finite mass, density bound, converse point
  identification), none of which is affected by the guard. So the frozen target
  `CodimTwoRegularSliceDensityCaptureAtAgeStatement E n` has no early-row defect.
* `codimTwoRegularSliceTdrrmAtAge_of_tail`: through
  `codimTwoBadRowSliceConvergenceAlong_of_tail`.
* Top assemblies, one per leaf, over exactly the remaining open named children:
  `codimTwoRegularSliceAtAge_of_tailOpen` and `codimTwoRegularSliceConeDataAtAge_of_tailOpen`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- **The density and capture target over the tail bad-row child and compactness.** -/
theorem codimTwoRegularSliceDensityCaptureAtAge_of_tail {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n) :
    CodimTwoRegularSliceDensityCaptureAtAgeStatement.{u} E n := by
  intro _ hdim Y X hlim φ R C hRC a ha _
  have hσ := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
  obtain ⟨L, f, -, hv, hdens, -, hback⟩ := hconv hdim Y X hlim φ R C hRC a ha
  refine ⟨MetricFlow.SliceManifold R.flow (-a) n, inferInstance, inferInstance, inferInstance,
    inferInstance, hσ, MetricFlow.SliceManifold.metric R.flow (-a) n, L,
    badRowSliceDensity n a f, hv, hdens, fun r₀ δ₀ hr₀ hδ₀ => ?_⟩
  set ρ : ℝ := min r₀ (|-Real.log δ₀ - (Module.finrank ℝ E : ℝ) / 2 *
    Real.log (4 * Real.pi * a)| + 1)⁻¹ with hρdef
  have hρ : 0 < ρ := lt_min hr₀ (inv_pos.2 (by positivity))
  obtain ⟨K₀, hK₀, hK₀c⟩ := hcpt hdim Y X hlim φ R C hRC a ha ρ hρ
  obtain ⟨K', hK', hev⟩ := exists_compact_eventually_subset_image (M := fun i => (X (φ i)).M)
    (fun i => {x | ENNReal.ofReal ρ ≤ curvatureRadius (X (φ i)).S x ((X (φ i)).T - a) ∧
      (X (φ i)).potential ((X (φ i)).T - a) x ≤ ρ⁻¹}) L.chart
    (fun κ x z => LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C κ
      (fun _ => -a) x (sliceManifoldInclusion R.flow (-a) n z)) K₀ hK₀ hK₀c
    (fun κ hκ x z h => by
      obtain ⟨zs, hzs, hev⟩ := hback κ hκ x z h
      exact ⟨zs, hzs, hev.mono fun _ h => h.2⟩)
  exact ⟨K', hK', hev.mono fun i hi =>
    ((X (φ i)).regularScaleSet_subset_potential hr₀ hδ₀).trans hi⟩

/-- **The leaf `CodimTwoRegularSliceAtAgeStatement` over the tail bad-row child and
compactness.** -/
theorem codimTwoRegularSliceAtAge_of_tail {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n) :
    CodimTwoRegularSliceAtAgeStatement.{u} E n :=
  codimTwoRegularSliceAtAge_of_child (codimTwoRegularSliceDensityCaptureAtAge_of_tail hconv hcpt)

/-- **The `eq_tdrrm_q_bound` target over the tail bad-row child and the Claim.** -/
theorem codimTwoRegularSliceTdrrmAtAge_of_tail {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n)
    (hne : CodimTwoBadRowRegularSliceNonemptyStatement.{u} E n)
    (hClaim : CodimTwoTdrrmQBoundStatementGen.{u} E n) :
    CodimTwoRegularSliceTdrrmAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceTdrrmAtAge_of_along (codimTwoBadRowSliceConvergenceAlong_of_tail hconv)
    hcpt hne hClaim

/-- **The leaf `CodimTwoRegularSliceConeDataAtAgeStatementGen` over the tail bad-row child.** -/
theorem codimTwoRegularSliceConeDataAtAge_of_tail {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n)
    (hne : CodimTwoBadRowRegularSliceNonemptyStatement.{u} E n)
    (hClaim : CodimTwoTdrrmQBoundStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_tdrrm
    (codimTwoRegularSliceTdrrmAtAge_of_tail hconv hcpt hne hClaim)

/-! ## Top assemblies over the remaining open named children -/

/-- **Top assembly of the leaf `CodimTwoRegularSliceAtAgeStatement`**: over the tail bad-row
slice convergence and the two compactness children. -/
theorem codimTwoRegularSliceAtAge_of_tailOpen {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hsub : CodimTwoBadRowRegularScaleSubconvergeStatement.{u} E n)
    (hreg : CodimTwoBadRowRegularScaleLimitCompactStatement.{u} E n) :
    CodimTwoRegularSliceAtAgeStatement.{u} E n :=
  codimTwoRegularSliceAtAge_of_tail hconv
    (codimTwoBadRowRegularScaleCompactness_of_children hsub hreg)

/-- **Top assembly of the leaf `CodimTwoRegularSliceConeDataAtAgeStatementGen`**: over the tail
bad-row slice convergence, the two compactness children, the two nonemptiness children, and
the three row children of the curvature bound; the uniqueness of limits
(`codimTwoBadRowSliceLimitUnique`) and the working assumption are discharged. -/
theorem codimTwoRegularSliceConeDataAtAge_of_tailOpen {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hsub : CodimTwoBadRowRegularScaleSubconvergeStatement.{u} E n)
    (hreg : CodimTwoBadRowRegularScaleLimitCompactStatement.{u} E n)
    (hcap : RegularPartCompactCaptureStatement.{u} E n)
    (hfull : CodimTwoBadRowSingularSliceNotFullStatement.{u} E n)
    (hent : CodimTwoTdrrmRowEntropyFloorStatementGen.{u} E n)
    (hstatic : CodimTwoTdrrmRowStaticStatementGen.{u} E n)
    (hsplit : CodimTwoTdrrmRowSplitStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_tail hconv
    (codimTwoBadRowRegularScaleCompactness_of_children hsub hreg)
    (codimTwoBadRowRegularSliceNonempty_of_children hsub hreg hcap hfull)
    (codimTwoTdrrmQBoundGen_of_children
      (codimTwoTdrrmRowRadius_of_children hent hstatic hsplit)
      (codimTwoTdrrmBallCompact_of_children
        (codimTwoBadRowRegularScaleCompactness_of_children hsub hreg)
        codimTwoBadRowSliceLimitUnique))

end RicciFlow.Bamler.Structure
