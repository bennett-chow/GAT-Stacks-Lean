/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171StepThreeOrientedRowsChildren

/-! # Children of `OrientedRegularShiftedRowThreeStatement`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 6016–6024 ("passing to the
orientation double cover") and line 7302 ("without loss of generality `r = 1`, `t₀ = 0`").
The frozen child (a) `OrientedRegularShiftedRowThreeStatement`
(`Prop171StepThreeOrientedRowsChildren.lean`, ~350 lines estimated) is closed by
`orientedRegularShiftedRowThree_of_children` over:

* (a1) `ShiftedRegularRowThreeStatement`: the shift of a counterexample row with `n - 3`
  coordinates and tolerance `δ < 1/4` to an earlier regular pole, with tests at `2δ`, budget
  `A + 1` and radius below `2δ`. *Route:* copy the private
  `exists_fixed_interior_band_for_shifted_polesGen` (l.54) and `exists_regular_pole_split_rowGen`
  (l.120) of `Prop173NormalizationGen.lean` with `E = EuclideanSpace ℝ (Fin n)`, `k = n - 3`;
  `NeZero (finrank ℝ E)` comes from `finrank_euclideanSpace_fin` and `3 ≤ n`. Size ~250.
* (a2) `OrientedRegularCoverRowThreeStatement`: a row with a regular kernel slab and tests at
  some `η ∈ (0, 1)` has an oriented row with the same data. *Route:* if `W` is orientable take
  `W` itself; otherwise take `W.coverOnRegularSlab` along `tangentOrientationProjection hdim`
  (compact, connected by `tangentOrientationCover_connected_of_nonorientable`, a covering map and
  a local diffeomorphism), with pole `⟨basepoint, standard orientation⟩`, as in
  `exists_oriented_regular_covered_counterexample` (`RegularOrientedCoverRows.lean`). Transfer
  `kSplit (n - 3)` by `IsStronglySplit.localPullback`, staticity by
  `IsAlmostStatic.localPullback`, the radius by `coverOnRegularSlab_radius`, the budget by
  `entropy_le_coverOnRegularSlab`, and orient by `tangentOrientationCanonical`. Size ~130.

## Refutation pass

* (a1) is the proved private lemma at `E = EuclideanSpace ℝ (Fin n)`, `k = n - 3`, so it is true
  (that lemma is kernel-checked under `[NeZero (finrank ℝ E)]`, which holds for `n ≥ 3`).
* (a2), side conditions. With `η ∈ (0, 1)`, `splittingStart T η 1 = T - η⁻¹ ≤ T - 1 < T`, so
  `kernelStart < time` (needed by `coverOnRegularSlab`) and `kernelStart ≤ time - 1` (needed by
  `entropy_le_coverOnRegularSlab`) both follow; `η ∈ Ioo 0 1` is exactly the tolerance hypothesis
  of both pullback lemmas. These numeric facts are checked in `Prop171ThreeAudit005.lean`.
* (a2), unchanged data. `coverOnRegularSlab` keeps `domain`, `kernelStart` and `time`, so the
  slab, the splitting start and the regular-slab conjuncts are literally those of `W`. The cover
  may raise the entropy (`entropy_le_…`), which only helps `-B ≤ entropy`; the radius is equal.
* (a2), universes. `tangentOrientationCover` of `W.data.M : Type u` over `E : Type` is in
  `Type (max u 0) = Type u`, as the conclusion requires.
* (a2) is not vacuous: an orientable row (e.g. the static flat torus with `n - 3` linear
  coordinates) satisfies all its hypotheses except a bad radius, and then `W' = W`.
* Parent. (a1) gives `W` at tolerance `η = 2δ ∈ (0, 1/2)`, budget `B = A + 1`; (a2) at that
  `η` returns exactly the seven conjuncts of (a).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## The children -/

/-- **Child (a1): the shift to an earlier regular pole** (line 7302). A counterexample row with
`n - 3` coordinates and tolerance `δ < 1/4` gives a row `W` with a regular kernel slab, budget
`A + 1`, `n - 3` strong coordinates and staticity at `2δ`, and radius below `2δ`.

*Route.* Copy `exists_fixed_interior_band_for_shifted_polesGen` and
`exists_regular_pole_split_rowGen` (`Prop173NormalizationGen.lean` l.54, l.120; private,
generic in `k` and `E`). Size ~250.

*Refute verdict.* True: it is that proved lemma at `k = n - 3`. Not vacuous. -/
def ShiftedRegularRowThreeStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (A : ℝ)
    (Z : UnitSplitStaticSelfsimilarCounterexampleGen.{u} (EuclideanSpace ℝ (Fin n)) (n - 3) A),
    Z.tolerance < 1 / 4 →
    ∃ W : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n)),
      W.kernelStart ≤ splittingStart W.time (2 * Z.tolerance) 1 ∧
      Icc W.kernelStart W.time ⊆ W.domain.regular ∧ -(A + 1) ≤ W.entropy ∧
      W.kSplit (n - 3) (2 * Z.tolerance) ∧ W.almostStatic (2 * Z.tolerance) ∧
      W.radius < ENNReal.ofReal (2 * Z.tolerance)

/-- **Child (a2): the orientation cover of a regular-slab row** (lines 6016–6024). A row `W`
with a regular kernel slab, budget `B`, `n - 3` strong coordinates and staticity at
`η ∈ (0, 1)`, and radius below `η`, gives a row `W'` with the same properties whose carrier is
oriented as an `n`-manifold.

*Route.* `W' = W` if `W` is orientable; otherwise `W.coverOnRegularSlab` along the orientation
double cover, with the tests transferred by `IsStronglySplit.localPullback` and
`IsAlmostStatic.localPullback` (template `exists_oriented_regular_covered_counterexample`).
Size ~130.

*Refute verdict.* True (module docstring: side conditions, unchanged data, universes). Not
vacuous. -/
def OrientedRegularCoverRowThreeStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (B η : ℝ), η ∈ Ioo (0 : ℝ) 1 →
    ∀ W : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n)),
      W.kernelStart ≤ splittingStart W.time η 1 → Icc W.kernelStart W.time ⊆ W.domain.regular →
      -B ≤ W.entropy → W.kSplit (n - 3) η → W.almostStatic η →
      W.radius < ENNReal.ofReal η →
      ∃ W' : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n)),
        W'.kernelStart ≤ splittingStart W'.time η 1 ∧
        Icc W'.kernelStart W'.time ⊆ W'.domain.regular ∧ -B ≤ W'.entropy ∧
        W'.kSplit (n - 3) η ∧ W'.almostStatic η ∧ W'.radius < ENNReal.ofReal η ∧
        Nonempty (ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) W'.data.M n)

/-! ## The assembly -/

/-- **`OrientedRegularShiftedRowThreeStatement` over (a1) and (a2)**: shift, then cover at
tolerance `2δ` with budget `A + 1`. -/
theorem orientedRegularShiftedRowThree_of_children
    (h₁ : ShiftedRegularRowThreeStatement.{u})
    (h₂ : OrientedRegularCoverRowThreeStatement.{u}) :
    OrientedRegularShiftedRowThreeStatement.{u} := by
  intro n hn A Z hZ
  obtain ⟨W, ha, hJ, hN, hs, hst, hR⟩ := h₁ n hn A Z hZ
  have hη : 2 * Z.tolerance ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos two_pos Z.positive, by linarith only [hZ]⟩
  exact h₂ n hn (A + 1) (2 * Z.tolerance) hη W ha hJ hN hs hst hR

end RicciFlow.Bamler.Structure
