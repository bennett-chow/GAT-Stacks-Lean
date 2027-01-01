/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenShiftedSplitting
import RicciFlow.Bamler.Structure.StrongSplitting

/-! # The strict Gram improvement for `k = n - 2` coordinates by induction over prefixes

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_Transformation_Theorem` with
`Lem_transformation_estimates` / `eq_trafo_lemma_goal`. This file proves the input
`SplitStoppingGramImprovementStatementGen E n` of `Prop173FloorSelectionGenFullPassingBranch`
over one named child, the prefix induction step `SplitPrefixGramStepStatementGen`, porting the
dimension-four proof `originalStoppingGramImprovement` from `Fin 2` to `Fin (n - 2)`.

The two prefix steps of dimension four (`originalRankOneGramImprovement`,
`originalPairGramImprovementOfStrongFirst`) become an induction over the prefix length
`l = 0, …, n - 2`:

* `l = 0`: there is nothing to improve (`splitPrefixGramImprovementGen_zero`);
* improvement at `l` gives the strong branch of the prefix of length `l` at every passing
  radius, by the radius continuation (`splitPrefixStrongBranchGen_of_improvement`, as
  `originalRankOneStrongBranch_of_improvement`);
* the strong branch at `l` and the step child give the improvement at `l + 1`
  (`splitPrefixGramImprovementGen_succ`, as
  `originalStoppingGramImprovement_of_rankOne_of_strongFirst`).

The stopping defect is always the full `k`-coordinate one; only the improved prefix changes.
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

/-! ## Prefixes, branches and improvements -/

/-- The prefix `(y_0, …, y_{l-1})` of `k` coordinates, `l ≤ k`. -/
def gramPrefixGen {M : Type*} {k l : ℕ} (hl : l ≤ k) (y : Fin k → ℝ → M → ℝ) :
    Fin l → ℝ → M → ℝ :=
  fun i => y (Fin.castLE hl i)

/-- The normalized strong branch of `z` at radius `r` and tolerance `κ`, at `(q, t)`: a
positive lower normalizer `B` of the `κ`-band Gram matrix with `Bz` strong, Gram error
`≤ κ`, and the diagonal and norm reserves. -/
def gramBranchAtGen (X : ClosedUnitRicciSource.{u} E) {l : ℕ}
    (z : Fin l → ℝ → X.data.M → ℝ) (t : ℝ) (q : X.data.M) (κ r : ℝ) : Prop :=
  ∃ B : Matrix (Fin l) (Fin l) ℝ,
    IsPositiveLowerGramNormalizer
      (averagedSplittingGram X.data.S.base.metric X.kernel t κ r q z) B ∧
    IsStrongSplittingMap X.data.S.base.metric X.kernel t κ r q (splittingLinearAction B z) ∧
    (∀ i j, transformedSplittingGramError X.data.S.base.metric X.kernel t κ r q z B i j ≤ κ) ∧
    (∀ i, 1 - κ < B i i) ∧
    ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖ < 10 * Real.rpow r (-κ)

/-- The strict improvement of `z` at radius `r` and tolerance `κ`: a positive lower
normalizer `B` with STRICT Gram error `< κ` and the reserves. -/
def gramImprovedAtGen (X : ClosedUnitRicciSource.{u} E) {l : ℕ}
    (z : Fin l → ℝ → X.data.M → ℝ) (t : ℝ) (q : X.data.M) (κ r : ℝ) : Prop :=
  ∃ B : Matrix (Fin l) (Fin l) ℝ,
    IsPositiveLowerGramNormalizer
      (averagedSplittingGram X.data.S.base.metric X.kernel t κ r q z) B ∧
    (∀ i j, transformedSplittingGramError X.data.S.base.metric X.kernel t κ r q z B i j < κ) ∧
    (∀ i, 1 - κ < B i i) ∧
    ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖ < 10 * Real.rpow r (-κ)

/-- **The improvement for the prefix of length `l`.** The frozen
`SplitStoppingGramImprovementStatementGen` for the prefix `(y_0, …, y_{l-1})`, with the full
`k`-coordinate stopping defect. For `l = n - 2` it is the frozen statement. -/
def SplitPrefixGramImprovementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n l : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ hl : l ≤ n - 2,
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
  (∀ r' ∈ Icc r 1,
    gramBranchAtGen X (poleShiftedCoordinates (gramPrefixGen hl y) t x) t x η r') →
  gramImprovedAtGen X (poleShiftedCoordinates (gramPrefixGen hl y) t x) t x η r

/-- **The strong branch of the prefix of length `l` at passing radii.** At every radius
`r ≤ rmin` at which the `k`-coordinate stopping defect is `≤ 0` on `[r, 1/10]`, the prefix of
length `l` has the `κ`-strong normalized branch on `[r, 1]` (dimension four, `l = 1`:
`OriginalRankOneStrongBranchStatement`). -/
def SplitPrefixStrongBranchGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n l : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ hl : l ≤ n - 2,
  ∀ (A G : ℝ), ∃ κ₀ : ℝ, 0 < κ₀ ∧
  ∀ κ ∈ Ioc (0 : ℝ) κ₀, ∃ σ₀ : ℝ, 0 < σ₀ ∧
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
  ∀ r' ∈ Icc r 1,
    gramBranchAtGen X (poleShiftedCoordinates (gramPrefixGen hl y) t x) t x κ r'

/-! ## The child: the induction step -/

/-- **Child (the prefix step `l → l + 1`).** Bamler III, `Lem_transformation_estimates`,
induction step of `Prop_Transformation_Theorem`. After `A, G` an improvement tolerance `η₀`;
after `η ≤ η₀` a prefix tolerance `κ₀`; after `κ ≤ κ₀` a stopping parameter `σ₀`; after
`σ ≤ σ₀` a range `rmin` and a row threshold `δ₀`, such that at every point `(x, t)` with
potential `≤ G` of an original row with tolerance `δ ≤ δ₀` and every `r ≤ rmin`: if the
`k`-coordinate stopping defect is `≤ 0` on `[r, 1/10]`, the prefix of length `l + 1` has the
`η`-strong normalized branch on `[r, 1]` and the prefix of length `l` has the `κ`-strong
normalized branch on `[r, 1]`, then the `η`-normalizer of the prefix of length `l + 1` at `r`
has STRICT Gram error `< η`.

Why true: dimension four, `l = 0` is `originalRankOneGramImprovement` (the `κ`-branch of the
empty prefix is vacuous) and `l = 1` is `originalPairGramImprovementOfStrongFirst`; the proof
of the latter takes `m = l` coordinates except for its first-row calibration. Rescale by
`c = r⁻²` at `(x, t)` (`ClosedUnitRicciSource.unitRescaling_contract`). The first `l` rows of
the `η`-normalized prefix are `A w` with `w` the `κ`-normalized length-`l` prefix (both
normalizers are lower triangular) and `A` lower triangular with positive diagonal; the
`η`-band Gram of `A w` is `1`, the Gram of `w` is `κ`-close to `1`, so `A Aᵀ` and hence `A`
are `O(κ / η)`-close to `1` (Cholesky is continuous at `1`), which recalibrates the first `l`
rows to a strong `(l, b, 1)`-splitting map on the `b`-band with `κ ≪ b` (dimension four:
`one_coordinate_calibrated_subband_gram_error_le`). The last row has the old-slice energy
`≤ 10 |s|^η` (`strongBranch_old_slice_energy_lt`). The checked unit estimates
`transformation_original_clipped_band_bounds` and `transformation_actual_gram_interpolation`
(any dimension, any `m`) bound the mixed and last-diagonal errors by the heat discrepancy of
`|ω_{l+1}| = det B · |dy_0 ∧ … ∧ dy_l|` on the `η`-band from time `-Tlarge`. At the physical
outer radius `R = sqrt(Tlarge) r ≤ 1/10` this discrepancy is at most the window length times
the `k`-coordinate stopping cost (`∫∫ |□ |ω_{l+1}|| ≤` drop `+ 2 ∫∫ (□|ω_{l+1}|)_+`, every other
drop is `≥ -` its Hessian majorant, and `|□ ω_m| ≤ 2 ×` the `m`-th summand of
`splitHessianWeightGen`), hence by the defect at most `σ R⁻²` times the prefix denominator
`∫∫ |ω_{l+1}|` at `R`, which is bounded through the old-slice energies; `σ ≪ 1/Tlarge` closes
the estimate.

Size: 900–1500 lines (dimension four: `OriginalRankOneGramImprovementProof` and
`OriginalPairGramImprovementProof`, ~1.7k lines over `Fin 2`, plus an `l`-coordinate
calibration lemma and the `l`-coordinate band heat error of the stopping cost). -/
def SplitPrefixGramStepStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n l : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ hl : l + 1 ≤ n - 2,
  ∀ (A G : ℝ), ∃ η₀ : ℝ, 0 < η₀ ∧
  ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ κ₀ : ℝ, 0 < κ₀ ∧
  ∀ κ ∈ Ioc (0 : ℝ) κ₀, ∃ σ₀ : ℝ, 0 < σ₀ ∧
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
  (∀ r' ∈ Icc r 1,
    gramBranchAtGen X (poleShiftedCoordinates (gramPrefixGen hl y) t x) t x η r') →
  (∀ r' ∈ Icc r 1, gramBranchAtGen X
    (poleShiftedCoordinates (gramPrefixGen (Nat.le_of_succ_le hl) y) t x) t x κ r') →
  gramImprovedAtGen X (poleShiftedCoordinates (gramPrefixGen hl y) t x) t x η r

/-! ## The induction -/

/-- **The empty prefix.** There is no Gram entry to improve. -/
theorem splitPrefixGramImprovementGen_zero (n : ℕ) : SplitPrefixGramImprovementGen.{u} E n 0 := by
  intro _ _ _ _ _
  refine ⟨1, one_pos, fun η _ => ⟨1, one_pos, fun σ _ => ?_⟩⟩
  refine ⟨1 / 10, ⟨by norm_num, le_rfl⟩, 1, one_pos, ?_⟩
  intro X _ δ _ _ _ _ _ y _ t _ x _ r hr _ hbr
  obtain ⟨B, hB, -, -, hdiag, hnorm⟩ := hbr r ⟨le_rfl, hr.2.trans (by norm_num)⟩
  exact ⟨B, hB, fun i => Fin.elim0 i, hdiag, hnorm⟩

/-- **Radius continuation for a prefix.** The improvement at prefix length `l`, the top
reserve, the closed endpoint and strict continuation below a scale give the strong branch of
the prefix on `[r, 1]` at every passing radius `r` (dimension four, `l = 1`:
`originalRankOneStrongBranch_of_improvement`). -/
theorem splitPrefixStrongBranchGen_of_improvement {n l : ℕ}
    (h1 : SplitPrefixGramImprovementGen.{u} E n l) :
    SplitPrefixStrongBranchGen.{u} E n l := by
  intro hdim hn hl A G
  obtain ⟨κi, hκi, himp⟩ := h1 hdim hn hl A G
  obtain ⟨κt, hκt, -, htop⟩ :=
    exists_strict_normalizedSplittingGram_on_upper_range.{uE, uE, u} n
  obtain ⟨κc, hκc, -, hclosed⟩ :=
    exists_closed_strong_normalizedSplittingGram_at_endpoint.{uE, uE, u} n
  let κ₀ := min (min κi κt) (min κc (1 / 24))
  have hκ₀i : κ₀ ≤ κi := (min_le_left _ _).trans (min_le_left _ _)
  have hκ₀t : κ₀ ≤ κt := (min_le_left _ _).trans (min_le_right _ _)
  have hκ₀c : κ₀ ≤ κc := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₀24 : κ₀ ≤ 1 / 24 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ₀, lt_min (lt_min hκi hκt) (lt_min hκc (by norm_num)), ?_⟩
  intro η hη
  have hη24 : η ≤ 1 / 24 := hη.2.trans hκ₀24
  obtain ⟨σ₀, hσ₀, himp⟩ := himp η ⟨hη.1, hη.2.trans hκ₀i⟩
  refine ⟨σ₀, hσ₀, ?_⟩
  intro σ hσ
  obtain ⟨rmin, hrmin, δi, hδi, himp⟩ := himp σ hσ
  refine ⟨rmin, hrmin, ?_⟩
  have hrmin1 : rmin < 1 := hrmin.2.trans_lt (by norm_num)
  have hL : 1 ≤ rmin⁻¹ := (one_le_inv₀ hrmin.1).mpr hrmin1.le
  obtain ⟨δt, hδt, hδtη, htop⟩ := htop η hη.1 (hη.2.trans hκ₀t) rmin⁻¹ hL
  let γ := min (1 / 10 : ℝ) δt
  have hγ : γ ∈ Ioc (0 : ℝ) (1 / 10) := ⟨lt_min (by norm_num) hδt, min_le_left _ _⟩
  have hγt : γ ≤ δt := min_le_right _ _
  have hγη : γ ≤ η := hγt.trans (hδtη.trans (by linarith only [hη.1]))
  have hγinv : 0 < γ⁻¹ := inv_pos.mpr hγ.1
  have hMpos : 0 < 2 + γ⁻¹ := by linarith only [hγinv]
  have hdimpos : 0 < Module.finrank ℝ E := by omega
  obtain ⟨δs, hδs, -, hshift⟩ :=
    exists_original_row_shifted_strong_splitting_threshold_gen.{u} hdimpos A G hγ
  let δ₀ := min (min δi δs) (2 + γ⁻¹)⁻¹
  refine ⟨δ₀, lt_min (lt_min hδi hδs) (inv_pos.mpr hMpos), ?_⟩
  intro X htime δ hδ ha hJ hN hstatic y hy t ht q hq ρ hρ hpass
  have hδi' : δ ∈ Ioc (0 : ℝ) δi :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδs' : δ ∈ Ioc (0 : ℝ) δs :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hδM : δ ≤ (2 + γ⁻¹)⁻¹ := hδ.2.trans (min_le_right _ _)
  let g := X.data.S.base.metric
  let w := gramPrefixGen hl y
  let z := poleShiftedCoordinates w t q
  have hw : IsStrongSplittingMap g X.kernel 0 δ 1 X.data.basepoint w :=
    hy.reindex (Fin.castLEEmb hl)
  have hq' : Real.exp (-G / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4) :=
    (half_le_self (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (by linarith only [hq]))
  have hz : IsStrongSplittingMap g X.kernel t γ 1 q z :=
    hshift X htime δ hδs' (by rwa [htime]) (by rwa [htime]) hN hstatic l w hw t ht q hq'
  have himp' := himp X htime δ hδi' ha hJ hN hstatic y hy t ht q hq
  have hρpos : 0 < ρ := hρ.1
  have hρ10 : ρ ≤ 1 / 10 := hρ.2.trans hrmin.2
  have hρ1 : ρ < 1 := hρ10.trans_lt (by norm_num)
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
  have hzs (i : Fin l) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (z i)) (Icc (splittingStart t γ 1) t ×ˢ univ) :=
    ((hw.smooth i).mono (prod_mono hfull Subset.rfl)).sub contMDiffOn_const
  have hzh (i : Fin l) (v : ℝ) (hv : v ∈ Icc (splittingStart t γ 1) t)
      (x : X.data.M) :
      HasDerivWithinAt (fun s => z i s x) (sliceLaplacian g v (z i v) x)
        (Icc (splittingStart t γ 1) t) v := by
    have h := ((hw.heat i v (hfull hv) x).mono hfull).sub_const (w i t q)
    apply h.congr_deriv
    exact (DifferentialGeometry.Geometry.Operator.laplacian_sub_const _ (g v) (w i t q)
      (fun _ => (splitting_component_contMDiff (hw.smooth i) (hfull hv)).mdifferentiableAt
        (by simp)) x).symm
  have hreg : Ioo (splittingStart t γ 1) t ⊆ X.domain.regular := fun v hv =>
    hJ ⟨has.trans hv.1.le, hv.2.le.trans ht0⟩
  have hcar : Icc (splittingStart t γ 1) t ⊆ X.domain.carrier := fun v hv =>
    X.domain.regular_subset (hJ ⟨has.trans hv.1, hv.2.trans ht0⟩)
  have htop' := htop γ hγ.1 hγt E E X.data.M 𝓘(ℝ, E) hdim X.data.S X.data.isSolution
    X.kernel X.kernelStart 0 t 1 hK hg has ht0 one_pos hreg hcar q l z hzs hzh hz
  have hclosed' := hclosed η hη.1 (hη.2.trans hκ₀c) γ hγ.1 (hγt.trans hδtη) E E X.data.M
    𝓘(ℝ, E) hdim X.data.S X.data.isSolution X.kernel X.kernelStart 0 t ρ 1 hK hg has ht0
    hρpos hρ1.le hreg hcar q l z hzs hzh hz
  have hWρ := weak_branch_of_closed_endpoint_and_strict_improvement (ρ := ρ) (rmin := rmin)
    (W := fun r => ∃ B : Matrix (Fin l) (Fin l) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
      (∀ i, 1 - η ≤ B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖ ≤ 10 * Real.rpow (r / 1) (-η))
    (P := fun r => ∃ B : Matrix (Fin l) (Fin l) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      IsStrongSplittingMap g X.kernel t η r q (splittingLinearAction B z) ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖ < 10 * Real.rpow r (-η))
    (Q := fun r => ∃ B : Matrix (Fin l) (Fin l) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j < η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖ < 10 * Real.rpow (r / 1) (-η))
    hρ.2 ?top ?closed ?imp ?below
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
      (fun r' hr' => hpass r' ⟨hs.1.le.trans hr'.1, hr'.2⟩) hP
    exact ⟨B, hB, herr, hdiag, by simpa only [div_one] using hnorm⟩
  case below =>
    intro s hs hQ
    obtain ⟨B, hB⟩ := hQ
    obtain ⟨σ', hσ', hbr⟩ := exists_strict_normalizedSplittingGram_below_scale g X.kernel
      X.kernelStart 0 t q γ η ρ 1 l z hK hg hγ.1 hγη (by linarith only [hη24]) hρpos
      hρ1.le has ht0 hzs s ⟨hs.1, hs.2.trans hrmin1.le⟩ B hB
    refine ⟨σ', hσ', fun r hr => ?_⟩
    obtain ⟨C, h1, h2, h3, h4⟩ := hbr r hr
    exact ⟨C, h1, fun i j => (h2 i j).le, fun i => (h3 i).le, h4.le⟩
  obtain ⟨-, Aρ, -, -, -, -, -, -, hbrρ⟩ := hclosed' ρ ⟨le_rfl, hρ1⟩ hWρ
  intro r hr
  obtain ⟨B, h1, h2, h3, h4, h5, -⟩ := hbrρ r hr
  exact ⟨B, h1, h2, h3, h4, by simpa only [div_one] using h5⟩

/-- **The step.** The strong branch of the prefix of length `l` and the step child give the
improvement at `l + 1` (dimension four, `l = 0`:
`originalStoppingGramImprovement_of_rankOne_of_strongFirst`). -/
theorem splitPrefixGramImprovementGen_succ {n l : ℕ}
    (hb : SplitPrefixStrongBranchGen.{u} E n l)
    (hs : SplitPrefixGramStepStatementGen.{u} E n l) :
    SplitPrefixGramImprovementGen.{u} E n (l + 1) := by
  intro hdim hn hl A G
  obtain ⟨η₀, hη₀, h2⟩ := hs hdim hn hl A G
  obtain ⟨κ₁, hκ₁, hb⟩ := hb hdim hn (Nat.le_of_succ_le hl) A G
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη
  obtain ⟨κ₂, hκ₂, h2⟩ := h2 η hη
  let κ := min κ₁ κ₂
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  obtain ⟨σ₁, hσ₁, hb⟩ := hb κ ⟨hκ, min_le_left _ _⟩
  obtain ⟨σ₂, hσ₂, h2⟩ := h2 κ ⟨hκ, min_le_right _ _⟩
  refine ⟨min σ₁ σ₂, lt_min hσ₁ hσ₂, ?_⟩
  intro σ hσ
  obtain ⟨r₁, hr₁, δ₁, hδ₁, hb⟩ := hb σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩
  obtain ⟨r₂, hr₂, δ₂, hδ₂, h2⟩ := h2 σ ⟨hσ.1, hσ.2.trans (min_le_right _ _)⟩
  refine ⟨min r₁ r₂, ⟨lt_min hr₁.1 hr₂.1, (min_le_left _ _).trans hr₁.2⟩,
    min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro X htime δ hδ ha hJ hN hstatic y hy t ht q hq r hr hpass hbr
  have hb' := hb X htime δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ ha hJ hN hstatic
    y hy t ht q hq r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ hpass
  exact h2 X htime δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ ha hJ hN hstatic
    y hy t ht q hq r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩ hpass hbr hb'

/-- **The induction over prefixes.** -/
theorem splitPrefixGramImprovementGen_of_step {n : ℕ}
    (hs : ∀ l, SplitPrefixGramStepStatementGen.{u} E n l) :
    ∀ l, SplitPrefixGramImprovementGen.{u} E n l
  | 0 => splitPrefixGramImprovementGen_zero n
  | l + 1 => splitPrefixGramImprovementGen_succ
      (splitPrefixStrongBranchGen_of_improvement (splitPrefixGramImprovementGen_of_step hs l))
      (hs l)

/-- **The strict Gram improvement at passing radii for `k = n - 2` coordinates over the
prefix step child.** -/
theorem splitStoppingGramImprovementGen_of_step {n : ℕ}
    (hs : ∀ l, SplitPrefixGramStepStatementGen.{u} E n l) :
    SplitStoppingGramImprovementStatementGen.{u} E n := by
  intro hdim hn A G
  exact splitPrefixGramImprovementGen_of_step hs (n - 2) hdim hn le_rfl A G

end RicciFlow.Bamler.Structure
