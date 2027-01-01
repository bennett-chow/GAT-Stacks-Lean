/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenJoint

/-! # Passing data at every scale for `k = n - 2` coordinates over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rprime_A` (line 6774) with the
Transformation Theorem (`Prop_Transformation_Theorem`) and `Cl_rprime_A_b`. This file proves
`SplitFullPassingQuantStatementGen E n` of `Prop173FloorSelectionGenJoint` (hence, by
`splitFullPassingGen_of_quant`, `SplitFullPassingStatementGen E n`) over two named
children, the `k`-coordinate forms of the dimension-four theorems of `Prop173PassingPoint`:

* `SplitPassingStrongBranchStatementGen` (strong branch): the form of
  `originalPassingStrongBranch` for `k = n - 2` coordinates and the stopping defect
  `splitStoppingDefectGen`, with a single threshold on the original row;
* `SplitPassingScaleStaticStatementGen` (staticity): the form of `PassingScaleStaticStatement`
  (`passingScaleStatic`) for `k = n - 2` coordinates and `splitStoppingDefectGen`.

Both children are stated on one original row with explicit thresholds, exactly as in
dimension four. The assembly (`splitFullPassingQuantGen_of_children`) takes the branch tolerance
`η ≤ ε` below both branch ceilings, the stopping ceiling `min σ₀ (ε² / 4)`, and the late
rows on which `δ_i` lies below both row thresholds; the strong `(k, η, h)`-splitting map is
then a strong `(k, ε, h)`-splitting map (`IsStrongSplittingMap.mono`), the diagonal
`> 1 - η ≥ 1 - ε`, and the entries `≤ 10 h^{-η} ≤ 10 h^{-ε}` (`h ≤ 1`).

The staticity conclusion is the scale-normalized `IsScaleNormalizedAlmostStatic` at radius
`h` (`r² ∫ R ≤ ε`); no literal `IsAlmostStatic` at radius `h ≠ 1` is used anywhere.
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

/-- **Child (strong branch at a passing point).** Bamler III, `Cl_rprime_A` (line 6774)
with `Prop_Transformation_Theorem` and `Lem_transformation_estimates`. For an entropy budget
`A` and a potential cutoff `G` there is a branch ceiling `η₀`; for `η ≤ η₀` a stopping
ceiling `σ₀`; for `σ ≤ σ₀` a row threshold `δ₀`, such that on an original row with
tolerance `δ ≤ δ₀`, at a point `(x, t)`, `t ∈ [-2, -1]`, with potential `≤ G` whose
`k`-coordinate stopping defect is `≤ 0` at every radius of `(0, 1/10]`, at every radius
`h ≤ 1/10` some lower triangular `B` with positive diagonal makes `B(y - y(x))` a strong
`(k, η, h)`-splitting map at `(x, t)`, with diagonal `> 1 - η` and entries
`|B_{ij}| ≤ 10 h^{-η}` (`Cl_rprime_A_a`, line 6777).

Why true: as `originalPassingStrongBranch` (dimension four, `Fin 2`). The centered
coordinates are strong `(k, γ, 1)`-splitting at `(x, t)` (Bamler III,
`Cl_splitting_macr_scale`; dimension four:
`exists_original_row_shifted_strong_splitting_threshold`, which already takes `k`), the Gram
band lemmas `exists_strict_normalizedSplittingGram_on_upper_range`,
`exists_closed_strong_normalizedSplittingGram_at_endpoint` and
`exists_strict_normalizedSplittingGram_below_scale` (all for `k` coordinates) give the
continuation (whose closed endpoint carries the diagonal `> 1 - η` and the operator norm
`< 10 h^{-η}`, which bounds every entry: `abs_entry_le_toEuclideanCLM_norm`), and the strict Gram
improvement at passing radii is the Transformation Theorem
for `k` coordinates (dimension four: `originalStoppingGramImprovement`, an induction over the
prefixes `l = 1, 2`). The `k`-coordinate cost dominates the source quantities of line 6766:
`|□ ω_l| ≤ 2 Σ_{i<j<l} |∇² y_i| |∇² y_j| Π_{m ≠ i, j} |∇ y_m| ≤ 2 ×` the Hessian majorant of
`splitHessianWeightGen`, so each drop of `∫ |ω_l|` is `≥ -2 ×` the majorant integral and
`∫∫ |□ |ω_l|| ≤ 2 ×` the cost.

Size: 1200–2200 lines (dimension four: `Prop173PassingPoint` strong branch, the Gram
improvement `OriginalStoppingGramImprovement*`, `OriginalPairGramImprovementProof`,
`OriginalRankOneGramImprovement*`, ~2k lines over `Fin 2`, and a dimension-`n` form of
`ShiftedStrongGramInheritance`, now over `finrank = 4`). -/
def SplitPassingStrongBranchStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A G : ℝ), ∃ η₀ : ℝ, 0 < η₀ ∧
  ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ σ₀ : ℝ, 0 < σ₀ ∧
  ∀ σ ∈ Ioc (0 : ℝ) σ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
  ∀ δ ∈ Ioc (0 : ℝ) δ₀,
  X.kernelStart ≤ splittingStart 0 δ 1 →
  Icc X.kernelStart 0 ⊆ X.domain.regular →
  -A ≤ X.entropy → X.almostStatic δ →
  ∀ (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : X.data.M,
    kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x ≤ G →
    (∀ r ∈ Ioc (0 : ℝ) (1 / 10), splitStoppingDefectGen X y t x σ r ≤ 0) →
    ∀ h ∈ Ioc (0 : ℝ) (1 / 10), ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
      B.IsLowerTriangular ∧ (∀ j, 1 - η < B j j) ∧ (∀ i j, |B i j| ≤ 10 * h ^ (-η)) ∧
      IsStrongSplittingMap X.data.S.base.metric X.kernel t η h x
        (splittingLinearAction B (poleShiftedCoordinates y t x))

/-- **Child (`Cl_rprime_A_b`, staticity at a passing radius).** For a target tolerance
`ε ∈ (0, 1)` there is a branch ceiling `η₀`; for `η ≤ η₀` a row threshold `δ₀`, such that
on an original row with tolerance `δ ≤ δ₀`: at `(x, t)`, `t ∈ [-2, -1]`, a radius
`r ≤ 1/10` and `σ ≤ ε² / 4` with stopping defect `≤ 0` at `r`, and a lower triangular `B`
with positive diagonal making `B(y - y(x))` a strong `(k, η, r)`-splitting map, the point
`(x, t)` is scale-normalized `(ε, r)`-static.

Why true: as `passingScaleStatic` (dimension four, `Fin 2`). The scalar term
`∫∫ |R| |ω_k|` on `[t - ε r², t - ε r² / 2]` is at most the cost on `[t - r², t - σ r²]`
(the Hessian term is `≥ 0` and each drop of `∫ |ω_l|` is `≥ -2 ×` the majorant integral,
`|□ ω_l| ≤ 2 ×` the majorant), hence at most `σ r⁻² ∫∫ |ω_k|` (the `l = k` denominator).
After parabolic rescaling by `r⁻²` at the pole, `|ω_k'| = det B |ω_k|` (lower triangular
`B`) and the scalar floor of the row give the input of the unit staticity lemma for `k`
coordinates (dimension four:
`exists_unit_static_tolerance_of_two_coordinate_scalar_stopping_general`), whose literal
`(ε, 1)`-staticity at unit scale is scale-normalized `(ε, r)`-staticity at the physical
scale (`IsScaleNormalizedAlmostStatic`, `isScaleNormalizedAlmostStatic_one_iff`).

Size: 700–1100 lines (dimension four: `passingScaleStatic`, `ScalarStoppingStaticity*`, the
cost-window lemmas of `SlicingStoppingCostWindows`, ~1k lines over `Fin 2` and the
regularized two-Jacobian). -/
def SplitPassingScaleStaticStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ η₀ : ℝ, 0 < η₀ ∧
  ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
  ∀ δ ∈ Ioc (0 : ℝ) δ₀,
  X.kernelStart ≤ splittingStart 0 δ 1 →
  Icc X.kernelStart 0 ⊆ X.domain.regular → X.almostStatic δ →
  ∀ (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : X.data.M, ∀ r ∈ Ioc (0 : ℝ) (1 / 10),
  ∀ σ ∈ Ioc (0 : ℝ) (ε ^ 2 / 4),
  splitStoppingDefectGen X y t x σ r ≤ 0 →
  ∀ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ, B.IsLowerTriangular → (∀ j, 0 < B j j) →
  IsStrongSplittingMap X.data.S.base.metric X.kernel t η r x
    (splittingLinearAction B (poleShiftedCoordinates y t x)) →
  IsScaleNormalizedAlmostStatic X.data.S X.kernel t ε r x

/-! ## Assembly -/

/-- **Quantitative passing data at every scale for `k = n - 2` coordinates over its two
children.** -/
theorem splitFullPassingQuantGen_of_children {n : ℕ}
    (hbranch : SplitPassingStrongBranchStatementGen.{u} E n)
    (hstatic : SplitPassingScaleStaticStatementGen.{u} E n) :
    SplitFullPassingQuantStatementGen.{u} E n := by
  intro hdim hn A G ε hε
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_lt (by norm_num)⟩
  obtain ⟨ηS, hηS, hS⟩ := hstatic hdim hn ε hε1
  obtain ⟨ηB, hηB, hB⟩ := hbranch hdim hn A G
  set η := min (min ηS ηB) ε
  have hη0 : 0 < η := lt_min (lt_min hηS hηB) hε.1
  have hηS' : η ∈ Ioc (0 : ℝ) ηS := ⟨hη0, (min_le_left _ _).trans (min_le_left _ _)⟩
  have hηB' : η ∈ Ioc (0 : ℝ) ηB := ⟨hη0, (min_le_left _ _).trans (min_le_right _ _)⟩
  have hηε : η ≤ ε := min_le_right _ _
  obtain ⟨δS, hδS, hS⟩ := hS η hηS'
  obtain ⟨σ₀, hσ₀, hB⟩ := hB η hηB'
  refine ⟨min σ₀ (ε ^ 2 / 4), lt_min hσ₀ (div_pos (pow_pos hε.1 2) (by norm_num)), ?_⟩
  intro σ hσ X δ y hrows
  have hσB : σ ∈ Ioc (0 : ℝ) σ₀ := ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩
  have hσS : σ ∈ Ioc (0 : ℝ) (ε ^ 2 / 4) := ⟨hσ.1, hσ.2.trans (min_le_right _ _)⟩
  obtain ⟨δB, hδB, hB⟩ := hB σ hσB
  have hlate : ∀ᶠ i in atTop, δ i ≤ min δB δS :=
    hrows.tolerance_tendsto.eventually (ge_mem_nhds (lt_min hδB hδS))
  filter_upwards [hlate] with i hi
  intro t ht x hpot hall h hh
  have hiB : δ i ∈ Ioc (0 : ℝ) δB := ⟨hrows.tolerance_pos i, hi.trans (min_le_left _ _)⟩
  have hiS : δ i ∈ Ioc (0 : ℝ) δS := ⟨hrows.tolerance_pos i, hi.trans (min_le_right _ _)⟩
  obtain ⟨Bm, hBl, hBd, hBn, hsplit⟩ := hB (X i) (hrows.time_eq i) (δ i) hiB
    (hrows.kernel_start i) (hrows.regular i) (hrows.entropy i) (hrows.static i) (y i)
    (hrows.split i) t ht x hpot hall h hh
  have hstat := hS (X i) (hrows.time_eq i) (δ i) hiS (hrows.kernel_start i)
    (hrows.regular i) (hrows.static i) (y i) (hrows.split i) t ht x h hh σ hσS
    (hall h hh) Bm hBl (fun j => by linarith only [hBd j, hηε, hε.2]) hsplit
  refine ⟨Bm, hBl, fun j => by linarith only [hBd j, hηε], fun a b => (hBn a b).trans ?_,
    hsplit.mono hη0 hηε, hstat⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh.1
    (hh.2.trans (by norm_num)) (neg_le_neg hηε)) (by norm_num)

/-- **Passing data at every scale for `k = n - 2` coordinates over its two children**
(the frozen form, through `splitFullPassingGen_of_quant`). -/
theorem splitFullPassingGen_of_children {n : ℕ}
    (hbranch : SplitPassingStrongBranchStatementGen.{u} E n)
    (hstatic : SplitPassingScaleStaticStatementGen.{u} E n) :
    SplitFullPassingStatementGen.{u} E n :=
  splitFullPassingGen_of_quant (splitFullPassingQuantGen_of_children hbranch hstatic)

end RicciFlow.Bamler.Structure
