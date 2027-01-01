/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenSplit

/-! # `Cl_rprime_A` for `k = n - 2` coordinates over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rprime_A` (line 6774) in the proof
of `Prop_Slicing`. This file proves child (1c) `SplitFiberPassingPointStatementGen E n` of
`Prop173FloorSelectionGenSplit` over two named children, following the dimension-four proof
`passingPointSplittingStatic` (`Prop173PassingPoint`):

* `SplitPassingStartupStatementGen` (startup): on late normalized rows, at a point of the
  slices `[-2, -1]` with potential `≤ G`, the `k`-coordinate stopping defect is `≤ 0` at
  every radius of `[rmin, 1/10]`. Dimension four:
  `exists_original_row_strict_stopping_startup_threshold`.
* `SplitFullPassingStatementGen` (passing data): on late normalized rows, at such a point,
  a stopping defect `≤ 0` at every radius of `(0, 1/10]` gives, at every scale
  `h ≤ 1/10`, a lower triangular `B` with positive diagonal making `B(y - y(x))` a strong
  `(k, ε, h)`-splitting map, and `(ε, h)`-staticity. Dimension four:
  `originalPassingStrongBranch` and `passingScaleStatic`.

The assembly (`splitFiberPassingPointGen_of_children`) splits the radii at `rmin`: below it
the stopping test applies, on `[rmin, 1/10]` the startup child; and the determinant of a
lower triangular `k × k` matrix with positive diagonal is the product of the diagonal, hence
nonzero. Only `det B ≠ 0` is demanded, so no bound `(1 - ε)^k ≥ 1/2` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The two children -/

/-- **Child (startup).** Bamler III, `Cl_splitting_macr_scale` and `Lem_R_omega_n2_omega`
(line 6560), at the macroscopic radii of the stopping test (line 6766). For a potential
cutoff `G`, a stopping parameter `σ ≤ 1/2` and a range `rmin ≤ 1/10`, on late normalized
rows every point of the slices `[-2,-1]` with potential `≤ G` has a nonpositive
`k`-coordinate stopping defect at every radius of `[rmin, 1/10]`.

Why true: on late rows `y - y(x)` is a strong `(k, Ψ(δ), 1)`-splitting map at `(x, t)`
(`Cl_splitting_macr_scale`, the potential bound controlling the base change), so the prefix
denominators are `≥ r²/4` and, by `Lem_R_omega_n2_omega` on the window
`[t - r², t - σ r²]` (whose distance `σ rmin²` to `t` is fixed), the cost is `Ψ(δ | A, G, σ,
rmin)`, below `σ / 4`. In dimension four this is
`exists_original_row_strict_stopping_startup_threshold` (strict, for `Fin 2`).

Size: 400–700 lines (dimension four: `OriginalStoppingStartupTests`,
`OriginalStrictStoppingStartup`, `ShiftedStrongSplitting`,
`StrongSplittingPrefixDenominators`, ~630 lines over `finrank = 4` and `Fin 2` inputs). -/
def SplitPassingStartupStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A G : ℝ), ∀ σ ∈ Ioc (0 : ℝ) (1 / 2), ∀ rmin ∈ Ioc (0 : ℝ) (1 / 10),
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ᶠ i in atTop, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : (X i).data.M,
    kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x ≤ G →
    ∀ r ∈ Icc rmin (1 / 10 : ℝ), splitStoppingDefectGen (X i) (y i) t x σ r ≤ 0

/-- **Child (passing data at every scale).** Bamler III, `Cl_rprime_A` (line 6774), with the
Transformation Theorem (`Prop_Transformation_Theorem`) and `Cl_rprime_A_b`. For a potential
cutoff `G` and a tolerance `ε ≤ 1/4` there is a stopping ceiling `σbar` such that for
`σ ≤ σbar`, on late normalized rows, at a point of the slices `[-2,-1]` with potential
`≤ G` whose stopping defect is `≤ 0` at every radius of `(0, 1/10]`: at every scale
`h ≤ 1/10` there is a lower triangular `B` with positive diagonal such that `B(y - y(x))` is
a strong `(k, ε, h)`-splitting map at `(x, t)`, and `(x, t)` is `(ε, h)`-static.

Why true: the cost dominates the source quantities of line 6766 (module docstring of
`Prop173FloorSelectionGenSplit`), so the Transformation Theorem, continued downward from the
macroscopic radius as in `originalStoppingPairEndpoint_of_gram_improvement`, gives the lower
triangular normalizer with diagonal `≥ 1 - Ψ(σ | A)` and a strong `(k, Ψ(σ | A), h)`-splitting
map; the scalar term `∫∫ |R| |ω_k|` of the cost at radius `h`, with the parabolic rescaling
at the pole (`|ω_k'| = det B |ω_k|`) and the unit staticity lemma, gives staticity. In
dimension four these are `originalPassingStrongBranch` and `passingScaleStatic`.

Size: 900–1500 lines for `k` coordinates (dimension four: `Prop173PassingPoint`, the Gram
improvement `OriginalStoppingGramImprovement*`, the pair endpoint, and
`ScalarStoppingStaticity*`, ~1.6k lines over `Fin 2` inputs; the Gram band and endpoint
continuation lemmas `exists_strict_normalizedSplittingGram_on_upper_range`,
`exists_closed_strong_normalizedSplittingGram_at_endpoint` already take `k` coordinates). -/
def SplitFullPassingStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A G ε : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 4) → ∃ σbar : ℝ, 0 < σbar ∧
  ∀ σ ∈ Ioc (0 : ℝ) σbar,
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ᶠ i in atTop, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : (X i).data.M,
    kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x ≤ G →
    (∀ r ∈ Ioc (0 : ℝ) (1 / 10), splitStoppingDefectGen (X i) (y i) t x σ r ≤ 0) →
    ∀ h ∈ Ioc (0 : ℝ) (1 / 10), ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
      B.IsLowerTriangular ∧ (∀ j, 0 < B j j) ∧
      IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel t ε h x
        (splittingLinearAction B (poleShiftedCoordinates (y i) t x)) ∧
      IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel t ε h x

/-! ## Assembly -/

/-- A lower triangular `k × k` matrix with positive diagonal is invertible. -/
theorem det_ne_zero_of_isLowerTriangular_of_diag_pos {k : ℕ}
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.IsLowerTriangular) (hd : ∀ j, 0 < B j j) :
    B.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular B hB]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => (hd j).ne'

/-- **`Cl_rprime_A` for `k = n - 2` coordinates over its two children.** The stopping
ceiling is the smaller of the passing-data ceiling and `1/2`; at a passing point the
defect is `≤ 0` below `rmin` by the test and on `[rmin, 1/10]` by the startup child. -/
theorem splitFiberPassingPointGen_of_children {n : ℕ}
    (hstart : SplitPassingStartupStatementGen.{u} E n)
    (hfull : SplitFullPassingStatementGen.{u} E n) :
    SplitFiberPassingPointStatementGen.{u} E n := by
  intro hdim hn A G ε hε
  obtain ⟨σbar, hσbar, hpass⟩ := hfull hdim hn A G ε hε
  refine ⟨min σbar (1 / 2), lt_min hσbar (by norm_num), ?_⟩
  intro σ hσ rmin hrmin X δ y hrows
  have hσP : σ ∈ Ioc (0 : ℝ) σbar := ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩
  have hσS : σ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hσ.1, hσ.2.trans (min_le_right _ _)⟩
  filter_upwards [hstart hdim hn A G σ hσS rmin hrmin X δ y hrows,
    hpass σ hσP X δ y hrows] with i hSi hPi
  intro t ht x hpot htest h hh
  have hall : ∀ r ∈ Ioc (0 : ℝ) (1 / 10),
      splitStoppingDefectGen (X i) (y i) t x σ r ≤ 0 := by
    intro r hr
    by_cases hlow : r < rmin
    · exact htest r ⟨hr.1, hlow⟩
    · exact hSi t ht x hpot r ⟨not_lt.mp hlow, hr.2⟩
  obtain ⟨B, hBl, hBd, hsplit, hstatic⟩ := hPi t ht x hpot hall h hh
  exact ⟨B, det_ne_zero_of_isLowerTriangular_of_diag_pos hBl hBd, hsplit, hstatic⟩

end RicciFlow.Bamler.Structure
