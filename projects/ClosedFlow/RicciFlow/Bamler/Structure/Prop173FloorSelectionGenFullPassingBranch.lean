/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFullPassing
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointAssembly
import RicciFlow.Bamler.Structure.SplittingGramClosedStrongEndpoint
import RicciFlow.Analysis.Matrix.EuclideanMatrixEntry

/-! # The strong branch at a passing point for `k = n - 2` coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rprime_A` (line 6774) with
`Prop_Transformation_Theorem`. This file proves the child
`SplitPassingStrongBranchStatementGen E n` of `Prop173FloorSelectionGenFullPassing` over two
named inputs, porting the dimension-four proof `originalPassingStrongBranch`
(`Prop173PassingPoint`) from `Fin 2` to `k = n - 2` coordinates:

* `SplitShiftedStrongSplittingStatementGen`: the centered coordinates `y - y(x)` are a strong
  `(k, γ, 1)`-splitting map at `(x, t)` (Bamler III, `Cl_splitting_macr_scale`; dimension
  four: `exists_original_row_shifted_strong_splitting_threshold`);
* `SplitStoppingGramImprovementStatementGen`: the strict Gram improvement at passing radii,
  the Transformation Theorem for `k` coordinates (dimension four:
  `originalStoppingGramImprovement`), with the `k`-coordinate stopping defect.

The radius continuation (`weak_branch_of_closed_endpoint_and_strict_improvement`) and the Gram
band lemmas `exists_strict_normalizedSplittingGram_on_upper_range`,
`exists_closed_strong_normalizedSplittingGram_at_endpoint`,
`exists_strict_normalizedSplittingGram_below_scale` already take `k` coordinates.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The two inputs -/

/-- **Input (shifted strong splitting).** Bamler III, `Cl_splitting_macr_scale`. For an
entropy budget `A`, a potential cutoff `G` and a tolerance `γ ≤ 1/10` there is a row
threshold `δ₀` such that on an original row with tolerance `δ ≤ δ₀`, at every `(x, t)`,
`t ∈ [-2, -1]`, with potential `≤ G`, the centered coordinates `y - y(x)` are a strong
`(k, γ, 1)`-splitting map at `(x, t)`.

Why true: this is `exists_original_row_shifted_strong_splitting_threshold`, which takes any
number of coordinates but `finrank = 4`; its dimension enters only through the Gaussian
moment and entropy constants (`Hn 4`, `entropy_lower_at_unit_past_age`,
`integral_distance_le_at_potential_sublevel`), each of which has a dimension-`n` form
(Bamler HK, `Prop_properties_splitting_map`, with constants `C(n, A, G, γ)`).

Size: 300–600 lines (dimension four: `ShiftedStrongSplitting`, `ShiftedStrongGramInheritance`
and their `finrank = 4` inputs). -/
def SplitShiftedStrongSplittingStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A G : ℝ), ∀ γ ∈ Ioc (0 : ℝ) (1 / 10), ∃ δ₀ : ℝ, 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
  ∀ δ ∈ Ioc (0 : ℝ) δ₀,
  X.kernelStart ≤ splittingStart 0 δ 1 →
  Icc X.kernelStart 0 ⊆ X.domain.regular →
  -A ≤ X.entropy → X.almostStatic δ →
  ∀ (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : X.data.M,
    kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x ≤ G →
    IsStrongSplittingMap X.data.S.base.metric X.kernel t γ 1 x (poleShiftedCoordinates y t x)

/-- **Input (strict Gram improvement at passing radii).** Bamler III,
`Lem_transformation_estimates` / `eq_trafo_lemma_goal` in `Prop_Transformation_Theorem`, for
`k = n - 2` coordinates. After fixing `A, G, η, σ` there are a fixed range `rmin` and a row
threshold `δ₀` such that at every point `(x, t)` with potential `≤ G` of an original row with
tolerance `δ ≤ δ₀`, and every `r ≤ rmin`: if the `k`-coordinate stopping defect is `≤ 0` at
every radius of `[r, 1/10]` and the normalized strong branch with Gram error `≤ η` exists on
`[r, 1]`, then the normalizer at `r` has STRICT Gram error `< η` (with the strict diagonal
and norm reserves).

Why true: as `originalStoppingGramImprovement` (dimension four, induction over the prefixes
`l = 1, 2`: `originalRankOneGramImprovement`, `originalPairGramImprovementOfStrongFirst`).
The induction step `l - 1 → l` uses the source quantities `∫∫ |R| |ω_k|` and
`∫∫ |□ |ω_l||` at the radii `[r, 1/10]`, each at most twice the `k`-coordinate cost
(`|□ ω_l| ≤ 2 ×` the majorant of `splitHessianWeightGen`); the defect bounds the cost by
`σ r⁻²` times every prefix denominator.

Size: 1000–1800 lines (dimension four: `OriginalStoppingGramImprovement*`,
`OriginalRankOneGramImprovement*`, `OriginalPairGramImprovementProof`, ~2k lines over
`Fin 2`). -/
def SplitStoppingGramImprovementStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A G : ℝ), ∃ η₀ : ℝ, 0 < η₀ ∧
  ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ σ₀ : ℝ, 0 < σ₀ ∧
  ∀ σ ∈ Ioc (0 : ℝ) σ₀, ∃ rmin : ℝ, rmin ∈ Ioc (0 : ℝ) (1 / 10) ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
  ∀ δ ∈ Ioc (0 : ℝ) δ₀,
  X.kernelStart ≤ splittingStart 0 δ 1 →
  Icc X.kernelStart 0 ⊆ X.domain.regular →
  -A ≤ X.entropy → X.almostStatic δ →
  ∀ (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : X.data.M,
    kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x ≤ G →
  ∀ r ∈ Ioc (0 : ℝ) rmin,
  (∀ r' ∈ Icc r (1 / 10 : ℝ), splitStoppingDefectGen X y t x σ r' ≤ 0) →
  (∀ r' ∈ Icc r 1, ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
    IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel t η r'
      x (poleShiftedCoordinates y t x)) B ∧
    IsStrongSplittingMap X.data.S.base.metric X.kernel t η r' x
      (splittingLinearAction B (poleShiftedCoordinates y t x)) ∧
    (∀ i j, transformedSplittingGramError X.data.S.base.metric X.kernel t η r' x
      (poleShiftedCoordinates y t x) B i j ≤ η) ∧
    (∀ i, 1 - η < B i i) ∧
    ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) B‖ < 10 * Real.rpow r' (-η)) →
  ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
    IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel t η r
      x (poleShiftedCoordinates y t x)) B ∧
    (∀ i j, transformedSplittingGramError X.data.S.base.metric X.kernel t η r x
      (poleShiftedCoordinates y t x) B i j < η) ∧
    (∀ i, 1 - η < B i i) ∧
    ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) B‖ < 10 * Real.rpow r (-η)

/-! ## The strong branch -/

/-- **The strong branch at a passing point for `k = n - 2` coordinates over its two
inputs.** The continuation of `originalPassingStrongBranch`, with no stop. -/
theorem splitPassingStrongBranchGen_of_inputs {n : ℕ}
    (hshiftS : SplitShiftedStrongSplittingStatementGen.{u} E n)
    (himpS : SplitStoppingGramImprovementStatementGen.{u} E n) :
    SplitPassingStrongBranchStatementGen.{u} E n := by
  intro hdim hn A G
  obtain ⟨ηi, hηi, himp⟩ := himpS hdim hn A G
  obtain ⟨ηt, hηt, -, htop⟩ :=
    exists_strict_normalizedSplittingGram_on_upper_range.{uE, uE, u} n
  obtain ⟨ηc, hηc, -, hclosed⟩ :=
    exists_closed_strong_normalizedSplittingGram_at_endpoint.{uE, uE, u} n
  let η₀ := min (min ηi ηt) (min ηc (1 / 24))
  have hη₀i : η₀ ≤ ηi := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀t : η₀ ≤ ηt := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀c : η₀ ≤ ηc := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀24 : η₀ ≤ 1 / 24 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η₀, lt_min (lt_min hηi hηt) (lt_min hηc (by norm_num)), ?_⟩
  intro η hη
  have hη24 : η ≤ 1 / 24 := hη.2.trans hη₀24
  obtain ⟨σ₀, hσ₀, himp⟩ := himp η ⟨hη.1, hη.2.trans hη₀i⟩
  refine ⟨σ₀, hσ₀, ?_⟩
  intro σ hσ
  obtain ⟨rmin, hrmin, δi, hδi, himp⟩ := himp σ hσ
  have hrmin1 : rmin < 1 := hrmin.2.trans_lt (by norm_num)
  have hL : 1 ≤ rmin⁻¹ := (one_le_inv₀ hrmin.1).mpr hrmin1.le
  obtain ⟨δt, hδt, hδtη, htop⟩ := htop η hη.1 (hη.2.trans hη₀t) rmin⁻¹ hL
  let γ := min (1 / 10 : ℝ) δt
  have hγ : γ ∈ Ioc (0 : ℝ) (1 / 10) := ⟨lt_min (by norm_num) hδt, min_le_left _ _⟩
  have hγt : γ ≤ δt := min_le_right _ _
  have hγη : γ ≤ η := hγt.trans (hδtη.trans (by linarith only [hη.1]))
  have hγinv : 0 < γ⁻¹ := inv_pos.mpr hγ.1
  have hMpos : 0 < 2 + γ⁻¹ := by linarith only [hγinv]
  obtain ⟨δs, hδs, hshift⟩ := hshiftS hdim hn A G γ hγ
  let δ₀ := min (min δi δs) (2 + γ⁻¹)⁻¹
  refine ⟨δ₀, lt_min (lt_min hδi hδs) (inv_pos.mpr hMpos), ?_⟩
  intro X htime δ hδ ha hJ hN hstatic y hy t ht q hq hpass
  have hδi' : δ ∈ Ioc (0 : ℝ) δi :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδs' : δ ∈ Ioc (0 : ℝ) δs :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hδM : δ ≤ (2 + γ⁻¹)⁻¹ := hδ.2.trans (min_le_right _ _)
  let g := X.data.S.base.metric
  let z := poleShiftedCoordinates y t q
  have hz := hshift X htime δ hδs' ha hJ hN hstatic y hy t ht q hq
  have himp' := himp X htime δ hδi' ha hJ hN hstatic y hy t ht q hq
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart 0 :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hδinv : 2 + γ⁻¹ ≤ δ⁻¹ := by simpa only [inv_inv] using inv_anti₀ hδ.1 hδM
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have hs₀ : splittingStart t γ 1 = t - γ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have has : X.kernelStart ≤ splittingStart t γ 1 := by
    rw [hs₀]
    linarith only [haδ, hδinv, ht.1]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have hfull : Icc (splittingStart t γ 1) t ⊆
      Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    rw [hs₀] at hv
    have hδ1 : δ ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ δ⁻¹ := by linarith only [hδinv, hγinv]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
      rw [inv_inv] at this
      linarith only [this]
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor <;> linarith only [hv.1, hv.2, hδinv, ht.1, ht.2, hδ1]
  have hzs (i : Fin (n - 2)) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (z i)) (Icc (splittingStart t γ 1) t ×ˢ univ) :=
    ((hy.smooth i).mono (prod_mono hfull Subset.rfl)).sub contMDiffOn_const
  have hzh (i : Fin (n - 2)) (v : ℝ) (hv : v ∈ Icc (splittingStart t γ 1) t)
      (x : X.data.M) :
      HasDerivWithinAt (fun s => z i s x) (sliceLaplacian g v (z i v) x)
        (Icc (splittingStart t γ 1) t) v := by
    have h := ((hy.heat i v (hfull hv) x).mono hfull).sub_const (y i t q)
    apply h.congr_deriv
    exact (DifferentialGeometry.Geometry.Operator.laplacian_sub_const _ (g v) (y i t q)
      (fun _ => (splitting_component_contMDiff (hy.smooth i) (hfull hv)).mdifferentiableAt
        (by simp)) x).symm
  have hreg : Ioo (splittingStart t γ 1) t ⊆ X.domain.regular := fun v hv =>
    hJ ⟨has.trans hv.1.le, hv.2.le.trans ht0⟩
  have hcar : Icc (splittingStart t γ 1) t ⊆ X.domain.carrier := fun v hv =>
    X.domain.regular_subset (hJ ⟨has.trans hv.1, hv.2.trans ht0⟩)
  have htop' := htop γ hγ.1 hγt E E X.data.M 𝓘(ℝ, E) hdim X.data.S X.data.isSolution
    X.kernel X.kernelStart 0 t 1 hK hg has ht0 one_pos hreg hcar q (n - 2) z hzs hzh hz
  intro r hr
  have hr1 : r < 1 := hr.2.trans_lt (by norm_num)
  let ρ := min (r / 2) rmin
  have hρpos : 0 < ρ := lt_min (half_pos hr.1) hrmin.1
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr.1)
  have hρ1 : ρ < 1 := hρr.trans hr1
  have hclosed' := hclosed η hη.1 (hη.2.trans hη₀c) γ hγ.1 (hγt.trans hδtη) E E X.data.M
    𝓘(ℝ, E) hdim X.data.S X.data.isSolution X.kernel X.kernelStart 0 t ρ 1 hK hg has ht0
    hρpos hρ1.le hreg hcar q (n - 2) z hzs hzh hz
  have hWρ := weak_branch_of_closed_endpoint_and_strict_improvement (ρ := ρ) (rmin := rmin)
    (W := fun r => ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
      (∀ i, 1 - η ≤ B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) B‖ ≤ 10 * Real.rpow (r / 1) (-η))
    (P := fun r => ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      IsStrongSplittingMap g X.kernel t η r q (splittingLinearAction B z) ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) B‖ < 10 * Real.rpow r (-η))
    (Q := fun r => ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j < η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) B‖ < 10 * Real.rpow (r / 1) (-η))
    (min_le_right _ _) ?top ?closed ?imp ?below
  case top =>
    intro r hr
    obtain ⟨B, hB, -, herr, hdiag, hnorm⟩ :=
      htop' r ⟨by rw [one_div, inv_inv]; exact hr.1.le, hr.2⟩
    exact ⟨B, hB, fun i j => (herr i j).le, fun i => (hdiag i).le, hnorm.le⟩
  case closed =>
    intro s hs hW r hr
    obtain ⟨-, As, -, -, -, -, -, -, hbr⟩ := hclosed' s ⟨hs.1, hs.2.trans_lt hrmin1⟩ hW
    obtain ⟨B, hB, hstr, herr, hdiag, hnorm, -⟩ := hbr r hr
    exact ⟨B, hB, hstr, herr, hdiag, by simpa only [div_one] using hnorm⟩
  case imp =>
    intro s hs hP
    have hspos : 0 < s := hρpos.trans hs.1
    obtain ⟨B, hB, herr, hdiag, hnorm⟩ := himp' s ⟨hspos, hs.2⟩
      (fun r' hr' => hpass r' ⟨hspos.trans_le hr'.1, hr'.2⟩) hP
    exact ⟨B, hB, herr, hdiag, by simpa only [div_one] using hnorm⟩
  case below =>
    intro s hs hQ
    obtain ⟨B, hB⟩ := hQ
    obtain ⟨σ', hσ', hbr⟩ := exists_strict_normalizedSplittingGram_below_scale g X.kernel
      X.kernelStart 0 t q γ η ρ 1 (n - 2) z hK hg hγ.1 hγη (by linarith only [hη24]) hρpos
      hρ1.le has ht0 hzs s ⟨hs.1, hs.2.trans hrmin1.le⟩ B hB
    refine ⟨σ', hσ', fun r hr => ?_⟩
    obtain ⟨C, h1, h2, h3, h4⟩ := hbr r hr
    exact ⟨C, h1, fun i j => (h2 i j).le, fun i => (h3 i).le, h4.le⟩
  obtain ⟨-, Ar, -, hAr, hstr, -, hdiag, hnorm, -⟩ :=
    hclosed' r ⟨hρr.le, hr1⟩ (fun r' hr' => hWρ r' ⟨hρr.trans hr'.1, hr'.2⟩)
  refine ⟨Ar, hAr.1, hdiag, fun i j => (abs_entry_le_toEuclideanCLM_norm Ar i j).trans ?_,
    hstr⟩
  simpa only [div_one, Real.rpow_eq_pow] using hnorm.le

end RicciFlow.Bamler.Structure
