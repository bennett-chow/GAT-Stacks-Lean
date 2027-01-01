/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeChartsBootstrapFourProof

/-! # The row-maximal static slice at `Δ = 2`, `k = n - Δ = 2`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_limit_from_almost_cone`
(lines 5742–5856), the case `k = n - Δ`, Claim at lines 5806–5830.

The proved route `splitConeLimitStatement_of_children` accepts `k + Δ = 4`, so it applies at
`(k, m, Δ) = (2, 1, 2)`. Its time shift, radial identities, row proper shells and Hessian cone
pieces hold at every level (the last over `CommutingFlowActionStatement`). The only level-
dependent input is the row-maximal static slice `RowMaximalStaticSliceStatement E 2 2`. The
proved closure `rowMaximalStaticSlice_of_childrenWA` needs `3 ≤ Δ`, because its tail child is
the stratification bound of `Lem_eta_r_on_RR`(a) (line 4955): the slice volume of
`{r̃_Rm ≤ r}` is `≤ C r^{Δ-2-ε}`, which tends to zero only for `Δ ≥ 3`. At `Δ = 2` the source
replaces this with the Claim (5806–5830), which holds only for `k = n - Δ`:
`r̃_Rm ≥ c(Y) √q∞` on `ℛ`.

This file

* freezes `RowMaximalStaticSliceLevelTwoStatement`, the level-two maximal slice, with the same
  conclusion as `RowMaximalStaticSliceStatement E 2 2` (`rowMaximalStaticSlice_two_two`);
* proves the producer `splitConeLimitStatement_two_one_two` of `SplitConeLimitStatement E 2 1 2`
  over it and `CommutingFlowActionStatement`;
* closes the frozen child over the existing presentation child and one new row tail child,
  `RowSliceRadiusTailLevelTwoStatement` (the Claim read on the rows).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The frozen child -/

/-- **The row-maximal static slice at `Δ = 2`, `k = n - Δ = 2`** (Bamler III,
`RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`, lines 5742–5856, case `k = n - Δ`).
Under the working assumption at `Δ = 2`, `(2, δᵢ, 1)`-split, `(δᵢ, 1)`-static,
`(δᵢ, 1)`-selfsimilar rows with `δᵢ → 0` have, at slices of age in `[1, 2]`, a static split
limit that is row-maximal: Gaussian mass one, and row points with `r_Rm ≥ ρ` and potential
`≤ G` are eventually chart images of one compact set.

Why it is true. The presentation and covering are Bamler II (Theorems 9.31 and 9.58) and do
not depend on the level. For the mass, the Claim (lines 5806–5830) gives
`r̃_Rm ≥ c(Y) √q∞` on `ℛ`: a regular point with `q∞ > r²` has row points that are strongly
`(n + 3 - Δ)`-split at scale `β λ r` (`Prop_extending_splitting_maps_almost_radial`, with
`k = n - Δ` splitting directions and the radial one), so case (i) of `Aspt_working_ass`
applies. So the link is compact (lines 5838–5841) and `ℛ_t` is the full cone
`C(N) × ℝ²` minus its vertex line. Its Gaussian mass is `e^{-W∞} |N| / |S¹|`, the same for
every slice. `Thm_SS_dimension_bound_limit`(b) at `Δ = 2` (line 4996) makes it one for almost
every slice, hence for every slice. On the rows, `{r_Rm < ρ}` lies near `{q < C ρ²}`, whose
mass is `O(ρ²)`. The conclusion is the same as `RowMaximalStaticSliceStatement E 2 2`. -/
def RowMaximalStaticSliceLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ hdim : Module.finrank ℝ E = 4, WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows 2 A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  KernelSlabPairLimit X hrows.hasRegularKernelSlab →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
    ∃ L : SplitStaticLimit 2 X y t, L.IsRowMaximal

/-- The frozen child is the maximal-slice input of `splitConeLimitOfPairLimit_of_rowChildren`
at `(k, Δ) = (2, 2)`. -/
theorem rowMaximalStaticSlice_two_two
    (h : RowMaximalStaticSliceLevelTwoStatement.{u} E) :
    RowMaximalStaticSliceStatement.{u} E 2 2 :=
  h

/-! ## The producer -/

/-- **`SplitConeLimitStatement E 2 1 2`** (`Thm_limit_from_almost_cone` with `k = n - Δ = 2`,
link dimension `1`). Through `splitConeLimitStatement_of_children` (`2 + 2 = 4`), over the
frozen level-two maximal slice and the commuting-flow action. The time shift, radial
identities and row proper shells are proved. -/
theorem splitConeLimitStatement_two_one_two
    (hmax : RowMaximalStaticSliceLevelTwoStatement.{u} E)
    (hG : RicciFlow.Analysis.Manifold.CommutingFlowActionStatement.{u}) :
    SplitConeLimitStatement.{u} E 2 1 2 :=
  splitConeLimitStatement_of_children rfl splitConeLimitTimeShift
    (splitConeLimitOfPairLimit_of_rowChildren (rowMaximalStaticSlice_two_two hmax)
      radialIdentities_proved rowProperShells_proved
      (hessianConeStructure_of_commutingFlowAction hG))

/-! ## The frozen child over two sub-children -/

/-- **Curvature-radius row tail at `Δ = 2`, `k = 2`** (the Claim of `Thm_limit_from_almost_cone`,
`RF-30-arxiv-2.tex` lines 5806–5830, read on the rows). Under the working assumption at
`Δ = 2`, along `(2, δᵢ, 1)`-split, static and selfsimilar rows with `δᵢ → 0`, for every
`ε > 0` there is `ρ > 0` such that the slices of age in `[1, 2]` eventually give conjugate
mass at most `ε` to `{r_Rm < ρ}`.

Why it is true. Argue by contradiction along a subsequence with `𝔽`-limit. By the Claim
`r̃_Rm ≥ c(Y) √q∞` on `ℛ`, so row points with `r_Rm < ρ` converge into
`{q∞ ≤ C ρ²} ∪ 𝒮_t`. As in `RowMaximalStaticSliceLevelTwoStatement`, `ℛ_t ≅ C(N) × ℝ²` with
compact link `N` and `ν∞(𝒮_t) = 0` at every slice, and the Gaussian mass of
`{q∞ ≤ C ρ²}` on the cone is `O(ρ²)`. Unlike the `Δ ≥ 3` tail
(`RowSliceRadiusTailWAStatement`), it is not uniform over all sources: the stratification
bound at `Δ = 2` is only `C ρ^{-ε}`. It uses the rows' splitting into `k = n - Δ` directions. -/
def RowSliceRadiusTailLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ} ≤ ENNReal.ofReal ε

/-- The full row tail (small curvature radius or large potential) from the radius tail; the
potential tail is `SplitStaticRows.slice_potential_tail_le`. -/
theorem SplitStaticRows.slice_tail_levelTwo {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows 2 A X δ y)
    (hdim : Module.finrank ℝ E = 4) {t : ℕ → ℝ}
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i)
        {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ} ≤ ENNReal.ofReal ε)
    (ε : ℝ) (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℝ, ∀ᶠ i in atTop,
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i)
        {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ ∨
          G < kernelPotential (X i).data.S.base.metric (X i).kernel (t i) (X i).time
            (X i).data.basepoint x} ≤ ENNReal.ofReal ε := by
  obtain ⟨ρ, hρ, hR⟩ := hrad (ε / 2) (half_pos hε)
  refine ⟨ρ, hρ, 2 * (3 - Real.log (ε / 2)), hR.mono fun i hQ => ?_⟩
  have hP := hrows.slice_potential_tail_le hdim hage i (2 * (3 - Real.log (ε / 2)))
  have hexp : Real.exp (3 - 2 * (3 - Real.log (ε / 2)) / 2) = ε / 2 := by
    rw [show 3 - 2 * (3 - Real.log (ε / 2)) / 2 = Real.log (ε / 2) by ring,
      Real.exp_log (half_pos hε)]
  rw [hexp] at hP
  rw [ofPred_or]
  calc _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hQ hP
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **The level-two maximal slice over two sub-children**: the level-free presentation
`RowSlicePresentationStatement E 2 2` (Bamler II, Theorems 9.31 and 9.58) and the level-two
radius tail. Ricci flatness (`rowSliceRicciFlat`) and the splitting
(`rowSliceSplitting_of_children`) are proved; the mass-one half is
`RowSlicePresentation.isRowMaximal_toSplitStaticLimit`. -/
theorem rowMaximalStaticSliceLevelTwo_of_children
    (hpres : RowSlicePresentationStatement.{u} E 2 2)
    (hrad : RowSliceRadiusTailLevelTwoStatement.{u} E) :
    RowMaximalStaticSliceLevelTwoStatement.{u} E := by
  have hconj := parabolicInteriorChartBoundConjugate.{u} (E := E)
  have hcb := parabolicInteriorChartBound.{u} (E := E)
  have hdef : RowSliceWindowDefectLimitStatement.{u} E 2 :=
    rowSliceWindowDefectLimit_of_children RowSliceChart.rowSliceChartMeasure
      RowSliceChart.rowSliceChartIntegrand
  have hsplit : RowSliceSplittingStatement.{u} E 2 :=
    rowSliceSplitting_of_children (rowSliceCoordinateBounds_of_core hcb hconj)
      (rowSliceCoordinateLimitIdentities_of_children hcb hconj
        (rowSliceWindowHessian_of_children hdef) (rowSliceWindowGram_of_children hdef))
      (parallelCoordinatesLocalSplit 2)
  intro hdim hWA A X δ y hrows htime hself hpair t hage
  obtain ⟨P₀⟩ := hpres hdim hWA A X δ y hrows htime hself hpair t hage
  obtain ⟨P, coordinate, hP⟩ := hsplit hdim A X δ y hrows htime t hage P₀
  have hR := rowSliceRicciFlat hdim A X δ y hrows htime t hage P
  exact ⟨P.toSplitStaticLimit coordinate hP hR,
    P.isRowMaximal_toSplitStaticLimit coordinate hP hR (hrows.slice_mem_slab hage)
      (hrows.slice_tail_levelTwo hdim hage (hrad hdim hWA A X δ y hrows htime hself t hage))⟩

/-- **`SplitConeLimitStatement E 2 1 2` over the two level-two sub-children and the
commuting-flow action.** -/
theorem splitConeLimitStatement_two_one_two_of_children
    (hpres : RowSlicePresentationStatement.{u} E 2 2)
    (hrad : RowSliceRadiusTailLevelTwoStatement.{u} E)
    (hG : RicciFlow.Analysis.Manifold.CommutingFlowActionStatement.{u}) :
    SplitConeLimitStatement.{u} E 2 1 2 :=
  splitConeLimitStatement_two_one_two (rowMaximalStaticSliceLevelTwo_of_children hpres hrad) hG

end RicciFlow.Bamler.Structure
