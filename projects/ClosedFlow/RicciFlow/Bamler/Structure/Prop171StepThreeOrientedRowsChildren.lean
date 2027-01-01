/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171StepThreeChildren

/-! # Children of `OrientedNormalizedRowsThreeStatement`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 6016–6024 ("passing to the
orientation double cover") and line 7302 ("without loss of generality `r = 1`, `t₀ = 0`").
The frozen `OrientedNormalizedRowsThreeStatement` (`Prop171StepThreeChildren.lean`) is closed
by `orientedNormalizedRowsThree_of_children` over:

* (a) `OrientedRegularShiftedRowThreeStatement`: one counterexample row with `n - 3`
  coordinates gives an **oriented** row at an earlier regular pole. Tests are at tolerance
  `2δ`, the budget is `A + 1`, and the radius is below `2δ`.
* (b) `ScaledOrientedRowThreeStatement`: the selfsimilar-scale step on such a row. Its
  threshold `η₀(n, B, ε)` is uniform, and it returns the carrier equality `X.data.M = W.data.M`
  together with the orientation.

The parent is the driver (as in `splitInteriorPoleNormalizationGen`, `Prop173NormalizationGen.lean`
l.415): tolerances `ε_m = 1/(m + 4)`, a row of tolerance `< min (1/4) (η₀/2)`, then (a) and (b).

The proved steps are private in `Prop173NormalizationGen.lean`, which is outside this lane, so
both children are copies plus the orientation cover. Reuse map: the shift is
`exists_fixed_interior_band_for_shifted_polesGen` (l.54) and `exists_regular_pole_split_rowGen`
(l.120); the scale is `normalizationScaleFractionGen` (l.302) and
`exists_normalized_row_of_regularGen` (l.311). The cover uses `coverOnRegularSlab`,
`coverOnRegularSlab_radius`, `entropy_le_coverOnRegularSlab` (`ClosedUnitSourceCovering.lean`),
`IsStronglySplit.localPullback`, `IsAlmostStatic.localPullback`, and `tangentOrientationProjection`
with its covering and local-diffeomorphism lemmas (generic in `n`). The case split follows
`exists_oriented_regular_covered_counterexample` (`RegularOrientedCoverRows.lean`).

## Refutation pass

* Order. The cover needs the regular slab `Icc kernelStart time ⊆ regular`, which the original
  row need not have (its pole may be terminal), so the shift comes first. Selfsimilarity is not
  transported through the cover; (b) regains it. So the order is shift → cover → scale.
* Entropy under the cover. `entropy_le_coverOnRegularSlab` needs
  `kernelStart ≤ time - 1`. At tolerance `2δ < 1/2` the splitting start is
  `time - (2δ)⁻¹ ≤ time - 2`, so this holds. The cover may raise the entropy, which only
  helps the lower bound `-(A + 1)`.
* Universes. The ULift copy or orientation cover of a row in `Type u` lands in `Type (max u uE)`
  with `E = EuclideanSpace ℝ (Fin n) : Type`, so `uE = 0` and the row stays in `u`, as the parent
  requires.
* Orientation through (b). The rescaling `parabolicAtPole` keeps the carrier and its charted
  structure (`PointedFlowData.parabolicAt`: `M := F.M`, `charted := F.charted`). Carrier
  equality alone could not transport a `ManifoldOrientation`, which also depends on the
  charted structure, so (b) returns both the equality and the orientation.
* Thresholds. (b)'s `η₀ = ε θ²` with `θ = (1/2)^{selfsimilarBadScaleBound n B ε (1/2)}`
  depends only on `n, B, ε`, so it is uniform in the row, as the driver needs.
* Neither child is vacuous: the static flat torus `T^n` (with `n - 3` linear coordinates, a pole
  radius `= ⊤`) satisfies all hypotheses except the bad radius. The children are implications
  from counterexample rows, and none of them asserts that such rows exist.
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

/-- **Child (a): the oriented regular shifted row** (lines 6016–6024 and 7302). A counterexample
row with `n - 3` coordinates and tolerance `δ < 1/4` gives a row `W` at an earlier regular pole
with these properties: regular kernel slab, budget `A + 1`, `n - 3` strong coordinates and
staticity at `2δ`, radius below `2δ`, and an orientation of its carrier as an `n`-manifold.

*Route.* (i) Shift: copy `exists_fixed_interior_band_for_shifted_polesGen` and
`exists_regular_pole_split_rowGen` (private, generic in `k` and `E`, ~245 lines). (ii) Cover:
if the shifted row is orientable, take the ULift copy; otherwise take the orientation double
cover `tangentOrientationProjection hdim`, which is compact, connected (non-orientable case),
a local diffeomorphism and a covering map. Then build `coverOnRegularSlab` and transfer
`kSplit (n - 3)` by `IsStronglySplit.localPullback`, staticity by `IsAlmostStatic.localPullback`,
the radius by `coverOnRegularSlab_radius` and the budget by `entropy_le_coverOnRegularSlab`
(~110 lines). Size: ~350.

*Refute verdict.* True (see the module docstring: order, entropy, universes). Not vacuous. -/
def OrientedRegularShiftedRowThreeStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (A : ℝ)
    (Z : UnitSplitStaticSelfsimilarCounterexampleGen.{u} (EuclideanSpace ℝ (Fin n)) (n - 3) A),
    Z.tolerance < 1 / 4 →
    ∃ W : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n)),
      W.kernelStart ≤ splittingStart W.time (2 * Z.tolerance) 1 ∧
      Icc W.kernelStart W.time ⊆ W.domain.regular ∧ -(A + 1) ≤ W.entropy ∧
      W.kSplit (n - 3) (2 * Z.tolerance) ∧ W.almostStatic (2 * Z.tolerance) ∧
      W.radius < ENNReal.ofReal (2 * Z.tolerance) ∧
      Nonempty (ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) W.data.M n)

/-- **Child (b): the selfsimilar-scale step, carrier-preserving** (line 7302). For `n ≥ 3`, a
budget `B` and `ε ∈ (0, 1)` there is `η₀ > 0` with the following property. Every row `W` with
a regular kernel slab, budget `B`, `n - 3` strong coordinates and staticity at some `η ≤ η₀`,
and radius below `η`, gives a normalized row `X` at pole time `0`: tests at `ε` (including
selfsimilarity), budget `B`, radius below `ε`. Moreover `X.data.M = W.data.M`, and every
orientation of `W` is one of `X`.

*Route.* Copy `normalizationScaleFractionGen` and `exists_normalized_row_of_regularGen`
(private, generic in `k` and `E`, ~95 lines), with `η₀ = ε θ²`. The constructed row is
`W.parabolicAtPole …`, whose carrier, topology and charts are those of `W` by definition, so
the equality is `rfl` and the orientation transfers unchanged (~20 lines). Size: 120–160.

*Refute verdict.* True; `η₀` depends only on `(n, B, ε)` (module docstring). Not vacuous. -/
def ScaledOrientedRowThreeStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (B ε : ℝ), ε ∈ Ioo (0 : ℝ) 1 → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ W : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n)),
      W.kernelStart ≤ splittingStart W.time η 1 → Icc W.kernelStart W.time ⊆ W.domain.regular →
      -B ≤ W.entropy → W.kSplit (n - 3) η → W.almostStatic η →
      W.radius < ENNReal.ofReal η →
      Nonempty (ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) W.data.M n) →
      ∃ (X : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n)))
        (y : Fin (n - 3) → ℝ → X.data.M → ℝ),
        X.data.M = W.data.M ∧
        Nonempty (ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X.data.M n) ∧
        X.time = 0 ∧ X.kernelStart ≤ splittingStart 0 ε 1 ∧
        Icc X.kernelStart 0 ⊆ X.domain.regular ∧ -B ≤ X.entropy ∧
        IsStrongSplittingMap X.data.S.base.metric X.kernel 0 ε 1 X.data.basepoint y ∧
        IsAlmostSelfsimilar X.data.S X.kernel 0 ε 1 X.data.basepoint ∧
        X.almostStatic ε ∧ X.radius < ENNReal.ofReal ε

/-! ## The assembly -/

/-- **`OrientedNormalizedRowsThreeStatement` over (a) and (b)**, the driver of
`splitInteriorPoleNormalizationGen` with the orientation carried along. -/
theorem orientedNormalizedRowsThree_of_children
    (hA : OrientedRegularShiftedRowThreeStatement.{u})
    (hB : ScaledOrientedRowThreeStatement.{u}) :
    OrientedNormalizedRowsThreeStatement.{u} := by
  intro n hn A Z hZ
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 4)
  have hεpos (m : ℕ) : 0 < ε m := by positivity
  have hε14 (m : ℕ) : ε m ≤ 1 / 4 := by
    dsimp only [ε]
    gcongr
    linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hεI (m : ℕ) : ε m ∈ Ioo (0 : ℝ) 1 := ⟨hεpos m, (hε14 m).trans_lt (by norm_num)⟩
  have hrow (m : ℕ) : ∃ (X : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n)))
      (y : Fin (n - 3) → ℝ → X.data.M → ℝ),
      Nonempty (ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X.data.M n) ∧
      X.time = 0 ∧ X.kernelStart ≤ splittingStart 0 (ε m) 1 ∧
      Icc X.kernelStart 0 ⊆ X.domain.regular ∧ -(A + 1) ≤ X.entropy ∧
      IsStrongSplittingMap X.data.S.base.metric X.kernel 0 (ε m) 1 X.data.basepoint y ∧
      IsAlmostSelfsimilar X.data.S X.kernel 0 (ε m) 1 X.data.basepoint ∧
      X.almostStatic (ε m) ∧ X.radius < ENNReal.ofReal (ε m) := by
    obtain ⟨η₀, hη₀, hb⟩ := hB n hn (A + 1) (ε m) (hεI m)
    have hmin : (0 : ℝ) < min (1 / 4) (η₀ / 2) := lt_min (by norm_num) (half_pos hη₀)
    obtain ⟨i, hi⟩ := (hZ.eventually (eventually_lt_nhds hmin)).exists
    have hi14 : (Z i).tolerance < 1 / 4 := hi.trans_le (min_le_left _ _)
    have hi2 : 2 * (Z i).tolerance ≤ η₀ := by
      have := hi.trans_le (min_le_right _ _)
      linarith only [this]
    obtain ⟨W, ha, hJ, hN, hs, hst, hR, ho⟩ := hA n hn A (Z i) hi14
    obtain ⟨X, y, -, hoX, rest⟩ :=
      hb (2 * (Z i).tolerance) (mul_pos two_pos (Z i).positive) hi2 W ha hJ hN hs hst hR ho
    exact ⟨X, y, hoX, rest⟩
  choose X y ho htime hstart hreg hN hsplit hss hstatic hR using hrow
  have hlim : Tendsto ε atTop (𝓝 0) := by
    have hh : Tendsto (fun m : ℕ => (m : ℝ) + 4) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [ε] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hh
  exact ⟨X, ε, y, ⟨htime, hεpos, hlim, hε14, hstart, hreg, hN, hsplit, hss, hstatic⟩, hR,
    ho⟩

end RicciFlow.Bamler.Structure
