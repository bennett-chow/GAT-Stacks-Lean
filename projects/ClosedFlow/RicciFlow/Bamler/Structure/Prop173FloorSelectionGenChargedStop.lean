/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStoppingTest
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramImprovement

/-! # The charged stop for `k` coordinates, over the endpoint and the charged radius

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`: the stopping
radius (line 6766), `Prop_Transformation_Theorem` and `Cl_splitting_x_pp` (lines 6903–6940).

This file proves the frozen child `SplitStoppingChargedStopStatementGen E n` of
`Prop173FloorSelectionGenStoppingTest` (`splitStoppingChargedStopGen_of_children`) over two
named children, as in dimension four (`originalStoppingPairEndpoint` followed by
`chargedRadiusAtStopStatement`):

* `SplitChargedStopEndpointStatementGen` (the endpoint): a failing point has a positive stop
  `ρ ≤ 1/10` at which the defect is `≥ 0`, with the transformed strong normalizer `Aρ`, the
  transformed prefix lower bounds `ρ²/4 ≤ (∏_{i<l} (Aρ)ᵢᵢ) M_l(ρ)` and the strong normalized
  branch on `[ρ, 1]`;
* `SplitChargedRadiusAtStopStatementGen` (`Cl_splitting_x_pp` at the stop): at such a stop,
  for `β ≤ βc ρ²` and mass `≤ mstar`, a charged ball exists.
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

/-- The prefix denominator `M_l(r) = ∫_{t-r²}^{t-r²/2} ∫ |ω_l| dν_{q,t;v} dv` of the stopping
defect `splitStoppingDefectGen` at the pole `(q, t)`. -/
def splitChargedStopDenominatorGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (q : X.data.M) (l : Fin (k + 1)) (r : ℝ) : ℝ :=
  ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x, splitPrefixJacobianGen X y l v x
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v

/-- **Child (endpoint).** Bamler III, `Prop_Transformation_Theorem` at the stopping radius.
For an entropy budget `A` and a potential cutoff `G` there is `η₀ > 0`; for `η ≤ η₀` a
stopping ceiling `σ₀`; for `σ ≤ σ₀` a range `rmin ≤ 1/10` and a row threshold `δ₀`, such that
on every original row with tolerance `δ ≤ δ₀`, every point `(q, t)`, `t ∈ [-2, -1]`, of
potential `≤ G` failing the stopping test has a radius `ρ ∈ (0, 1/10]` with

* defect `≥ 0`: `(σ/ρ²) min_l M_l(ρ) ≤` the cost on `[t - ρ², t - σρ²]`;
* a positive lower normalizer `Aρ` of the `η`-band Gram matrix of `z = y - y(q, t)` at `ρ`,
  with `Aρ z` strong, diagonal `> 1 - η` and norm `< 10 ρ^{-η}`;
* the transformed prefix lower bounds `ρ²/4 ≤ (∏_{i<l} (Aρ)ᵢᵢ) M_l(ρ)` for `l = 0, …, k`;
* the `η`-strong normalized branch of `z` at every radius of `[ρ, 1]`.

Why true: the dimension-four proof `originalStoppingPairEndpoint_of_gram_improvement`. The
defect is continuous in the radius, positive at the failing radius `rb < rmin` and `≤ 0` on
`[rmin, 1/10]` (`exists_split_startup_threshold_gen`); its last nonnegative radius `ρ` has
strict passage above it, so the strict Gram improvement (`splitStoppingGramImprovementGen`)
continues the branch down to `ρ`. The prefix bounds follow from the Gram error of the strong
map `Aρ z` and `|ω_l(Aρ z)| = (∏_{i<l} (Aρ)ᵢᵢ) |ω_l(y)|`.

Size: 500–800 lines. -/
def SplitChargedStopEndpointStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A G : ℝ), ∃ η₀ : ℝ, 0 < η₀ ∧
  ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ σ₀ : ℝ, 0 < σ₀ ∧
  ∀ σ ∈ Ioc (0 : ℝ) σ₀, ∃ rmin : ℝ, rmin ∈ Ioc (0 : ℝ) (1 / 10) ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    SplitStoppingRowGen A X δ y → δ ≤ δ₀ →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M,
    kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ G →
    ¬ splitStoppingTestGen X y σ rmin t q →
    ∃ ρ ∈ Ioc (0 : ℝ) (1 / 10),
      (σ / ρ ^ 2) * ⨅ l : Fin (n - 2 + 1), splitChargedStopDenominatorGen X y t q l ρ ≤
        splitStoppingCostGen X y t q (t - ρ ^ 2) (t - σ * ρ ^ 2) ∧
      ∃ Aρ : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
        IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel
          t η ρ q (poleShiftedCoordinates y t q)) Aρ ∧
        IsStrongSplittingMap X.data.S.base.metric X.kernel t η ρ q
          (splittingLinearAction Aρ (poleShiftedCoordinates y t q)) ∧
        (∀ i, 1 - η < Aρ i i) ∧
        ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) Aρ‖ < 10 * Real.rpow ρ (-η) ∧
        (∀ l : Fin (n - 2 + 1), ρ ^ 2 / 4 ≤
          (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 2) => i.val < l.val), Aρ i i) *
            splitChargedStopDenominatorGen X y t q l ρ) ∧
        ∀ r ∈ Icc ρ 1, gramBranchAtGen X (poleShiftedCoordinates y t q) t q η r

/-- **Child (charged radius at the stop), `Cl_splitting_x_pp`.** For an entropy budget `A` and
a potential cutoff `G` there are a weight threshold `α₀ > 0` and a tolerance `η₁ > 0` such
that for `η ≤ η₁`, `σ ≤ 1/2` and `α ≤ α₀` there are constants `K, Rmax > 0`, a mass threshold
`mstar > 0`, a regularization slope `βc > 0` and a row threshold `δ₀ > 0` with: on every
original row with tolerance `δ ≤ δ₀`, at every point `(q, t)`, `t ∈ [-2, -1]`, of potential
`≤ G` and every endpoint stop `ρ ∈ (0, 1/10]` (the conclusion of
`SplitChargedStopEndpointStatementGen`), for every `β ∈ (0, βc ρ²]` such that the charge has
mass `≤ mstar`, some `R ∈ (0, Rmax]` with `t - 25R²` in the kernel range gives the ball
`P(q, t; R)` positive charge and `|φ(P(q, t; 5R))| ≤ K · charge(P(q, t; R))`, `φ = (t, y)`.

Why true: the dimension-four proof `chargedRadiusAtStopStatement`, with `n = k + 2` in place
of `4` and `k` prefixes in place of `2`. Since the diagonal of `Aρ` is `> 1 - η`, the prefix
bounds give `M_l(ρ) ≥ ρ² (1 - η)^k / (4 det Aρ)`, so the cost is `≥ σ (1 - η)^k / (4 det Aρ)`;
`det Aρ ≤ ‖Aρ‖^k < 10^k ρ^{-kη}`, so `β ≤ βc ρ²` with `βc ≪ σ` and `kη ≤ 2` makes the
regularization error `2 (k + 1) β` of the charge at most half of it. The cost is dominated by
the dyadic annuli of the charge measure around `(q, t)` with Gaussian weights (the kernel of
`(q, t)` against `e^{α f} dν_{0,p}` at potential `≤ G`, which fixes `α₀`), and the Gaussian
tail below a fixed physical radius is absorbed by `mstar`, leaving one dyadic ball `P(R)` with
charge `≥ c ρ^n (R/ρ)^{n + kη} / det Aρ`. The branch normalizer `B` at `5R` bounds the
projected box `|φ(P(5R))| ≤ C R^n / det B` (heat reproduction of the transformed coordinates
on the P-star ball and the triangular image bound), and the branch gives the determinant
growth `det Aρ ≤ C (5R/ρ)^{kη} det B`.

Size: 1500–2500 lines (dimension four: `BadCenterChargeRadius` and its inputs
`BadCenterChargeDomination`, `StoppingWindowGaussian*`, `OriginalPstarCoordinateBox`, ~3k lines
over `finrank = 4` and `Fin 2`). -/
def SplitChargedRadiusAtStopStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A G : ℝ), ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
  ∀ η ∈ Ioc (0 : ℝ) η₁, ∀ σ ∈ Ioc (0 : ℝ) (1 / 2), ∀ α ∈ Ioc (0 : ℝ) α₀,
  ∃ (K Rmax : ℝ≥0) (mstar βc δ₀ : ℝ), 0 < Rmax ∧ 0 < mstar ∧ 0 < βc ∧ 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    SplitStoppingRowGen A X δ y → δ ≤ δ₀ →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M,
    kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ G →
    ∀ ρ ∈ Ioc (0 : ℝ) (1 / 10),
    (σ / ρ ^ 2) * ⨅ l : Fin (n - 2 + 1), splitChargedStopDenominatorGen X y t q l ρ ≤
      splitStoppingCostGen X y t q (t - ρ ^ 2) (t - σ * ρ ^ 2) →
    ∀ Aρ : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
    IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel
      t η ρ q (poleShiftedCoordinates y t q)) Aρ →
    IsStrongSplittingMap X.data.S.base.metric X.kernel t η ρ q
      (splittingLinearAction Aρ (poleShiftedCoordinates y t q)) →
    (∀ i, 1 - η < Aρ i i) →
    ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) Aρ‖ < 10 * Real.rpow ρ (-η) →
    (∀ l : Fin (n - 2 + 1), ρ ^ 2 / 4 ≤
      (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 2) => i.val < l.val), Aρ i i) *
        splitChargedStopDenominatorGen X y t q l ρ) →
    (∀ r ∈ Icc ρ 1, gramBranchAtGen X (poleShiftedCoordinates y t q) t q η r) →
    ∀ β ∈ Ioc (0 : ℝ) (βc * ρ ^ 2),
      X.splitStoppingChargeMeasureGen y α β univ ≤ ENNReal.ofReal mstar →
      ∃ R : ℝ≥0, 0 < R ∧ R ≤ Rmax ∧ X.kernelStart ≤ t - ((5 * R) ^ 2 : ℝ≥0) ∧
        0 < X.splitStoppingChargeMeasureGen y α β (kernelParabolicBall X.isKernel (q, t) R) ∧
        volume ((fun z : X.data.M × ℝ => (z.2, fun j => y j z.2 z.1)) ''
            kernelParabolicBall X.isKernel (q, t) (5 * R)) ≤
          (K : ℝ≥0∞) *
            X.splitStoppingChargeMeasureGen y α β (kernelParabolicBall X.isKernel (q, t) R)

/-- **The charged stop over the endpoint and the charged radius.** The tolerance is the
smaller of the two thresholds, the stopping parameter the smaller of the endpoint ceiling,
`σbar` and `1/2`; the weight threshold is that of the charged radius. -/
theorem splitStoppingChargedStopGen_of_children {n : ℕ}
    (hend : SplitChargedStopEndpointStatementGen.{u} E n)
    (hrad : SplitChargedRadiusAtStopStatementGen.{u} E n) :
    SplitStoppingChargedStopStatementGen.{u} E n := by
  intro hdim hn A m σbar hσbar
  obtain ⟨α₀, hα₀, η₁, hη₁, hR⟩ := hrad hdim hn A m
  obtain ⟨η₀, hη₀, hE⟩ := hend hdim hn A m
  refine ⟨α₀, hα₀, fun α hα => ?_⟩
  have hη : min η₀ η₁ ∈ Ioc (0 : ℝ) η₀ := ⟨lt_min hη₀ hη₁, min_le_left _ _⟩
  obtain ⟨σ₀, hσ₀, hE⟩ := hE (min η₀ η₁) hη
  have hσpos : 0 < min (min σ₀ σbar) (1 / 2) := lt_min (lt_min hσ₀ hσbar) (by norm_num)
  obtain ⟨rmin, hrmin, δ₁, hδ₁, hE⟩ :=
    hE (min (min σ₀ σbar) (1 / 2)) ⟨hσpos, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨K, Rmax, mstar, βc, δ₂, hRmax, hmstar, hβc, hδ₂, hR⟩ :=
    hR (min η₀ η₁) ⟨hη.1, min_le_right _ _⟩ (min (min σ₀ σbar) (1 / 2))
      ⟨hσpos, min_le_right _ _⟩ α hα
  refine ⟨min (min σ₀ σbar) (1 / 2), rmin,
    ⟨hσpos, (min_le_left _ _).trans (min_le_right _ _)⟩, hrmin, K, Rmax, mstar, βc,
    min δ₁ δ₂, hRmax, hmstar, hβc, lt_min hδ₁ hδ₂, ?_⟩
  intro X δ y hrow hδ t ht q hq hfail
  obtain ⟨ρ, hρ, hstop, Aρ, h1, h2, h3, h4, h5, h6⟩ :=
    hE X δ y hrow (hδ.trans (min_le_left _ _)) t (Ioo_subset_Icc_self ht) q hq hfail
  exact ⟨ρ, hρ.1, fun β hβ hmass => hR X δ y hrow (hδ.trans (min_le_right _ _)) t
    (Ioo_subset_Icc_self ht) q hq ρ hρ hstop Aρ h1 h2 h3 h4 h5 h6 β hβ hmass⟩

end RicciFlow.Bamler.Structure
