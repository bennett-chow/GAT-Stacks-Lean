/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenSelectorSard
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenPassing
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenOsc

/-! # The good-fiber selection in dimension `n` with a joint `(a, t')` choice

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`: the coarea
bound `eq_int_nabf_4_bound` (line 6941), the choice of the regular value `(a, t')`
(`eq_properties_Sigma`, line 6950), `Cl_rprime_A` (line 6774) and `Prop_Slicing_c`
(lines 6954–6975); `Prop_improved_L2` (line 2176).

## Why a new route

The children (1b) `SplitFiberSelectorStatementGen` and its eventual sibling, through
`SplitFiberEnergyMarkovStatementGen`, ask for a fiber energy bound at **every** time
`t ∈ (-2,-1)`, i.e. a bound on `∫ |∇f|⁴ |ω_k| dν_t` at every `t`. The source and the library
only bound `|∇f|⁴` integrated over time (`Prop_improved_L2`, `eq_int_nabf_4_bound`), and there
is no pointwise `|∇y|` bound (line 2064). Bamler chooses `(a, t')` jointly from the
time-integrated bound. This file follows that route.

## The weight decision

Write `F = |∇f|⁴` and `J = |ω_k| = det(∇y_i · ∇y_j)^{1/2}` (`splitPrefixJacobianGen`). The
coarea formula is `∫_M φ J dg = ∫_a ∫_{Σ_a} φ dg^Σ da`. The fiber integrand of
`eq_int_nabf_4_bound` is `F e^{-f} J`, whose `M`-integral is `∫_M F e^{-f} J² dg`; the source's
first inequality `≤ ∫_M F e^{-f} dg` therefore needs `J ≤ 1`, which is not available (no
pointwise `|∇y|` bound). We use the **capped weight**: the fiber integrand is
`F · min(J, J⁻¹)`, whose `M`-integrand is `F · min(J², 1) ≤ F`
(`splitWeightedGradientIntegrandGen`). Its time integral is bounded by the time-integrated
`∫∫ F dν` alone (`SplitFiberWeightedEnergyIntegralStatementGen`), with no moment of `|∇y|`.
On `Σ' = B^Σ(x', .9h)` the weight is recovered from two-sided bounds on `J`: with
`y' = B(y - y(x'))` and `|∇y'_i · ∇y'_j - δ_ij| ≤ β` on `Σ'` (`Lem_almost_eucl_slice_loc`),
`J = |det B|⁻¹ J'`, `J' ∈ [1/2, 2]`; the diagonal `≥ 1 - ε` of the lower triangular `B` gives
`det B ≥ (3/4)^k`, hence `J ≤ C(n)`, and the entry bound `|B_{ij}| ≤ 10 h^{-ε}` gives
`det B ≤ k! 10^k h^{-kε}`, hence `J ≥ c(n) h^{kε}`. So `min(J, J⁻¹) ≥ c(n) h^{kε}` on `Σ'`.

The uncapped weight `J` (fiber integrand `F J`) is faithful to the source text but its time
integral `∫∫ F J² dν` needs `∫∫ |∇f|⁸` or pointwise `|∇y|` control; the unweighted fiber
energy `splitFiberEnergyGen` (fiber integrand `F`) needs `∫∫ F J dν`, again with a moment of
`|∇y|`. The capped weight is the one whose integral bound is exactly the available one.

Consequently the passing data must carry the two quantitative bounds of `Cl_rprime_A_a`
(diagonal `≥ 1 - ε`, `|B| ≤ 10 h^{-ε}`; we ask the weaker entrywise bound):
`SplitPassingAtScaleQuantGen`. The frozen `SplitPassingAtScaleGen` (only `det B ≠ 0`) does not
suffice for (1d′).

## Children of the joint route and the leaves it consumes

`splitFiberGoodSelectionGen_of_joint` proves the frozen `SplitFiberGoodSelectionStatementGen`
from (1a), the joint selector, the weighted integral, (1c′) and (1d′);
`splitFiberGoodSelectionGen_of_joint_leaves` from the leaves:

* consumed: (1a) `SplitFiberStoppingTestStatementGen` (unchanged);
  `SplitFiberWeightedMarkovJointStatementGen` (new; Fatou, Tonelli, Markov on one row);
  `SplitFiberWeightedEnergyIntegralStatementGen` (new; `Prop_improved_L2`);
  `SplitPassingStartupStatementGen` (unchanged, `Prop173FloorSelectionGenPassing`);
  `SplitFullPassingQuantStatementGen` (new; the quantitative form of
  `SplitFullPassingStatementGen`, which it implies: `splitFullPassingGen_of_quant`);
  `SplitFiberSmallScaleOscillationWeightedStatementGen` (new; the weighted, quantitative form
  of `SplitFiberSmallScaleOscillationStatementGen`); Sard is the proved `splitFiberSardGen`.
* no longer consumed: `SplitFiberSelectorStatementGen`,
  `SplitFiberSelectorEventualStatementGen`, `SplitFiberEnergyMarkovStatementGen`,
  `SplitFiberPassingPointStatementGen` (1c), `SplitFullPassingStatementGen` (and so its
  children in `Prop173FloorSelectionGenFullPassing*` unless they are strengthened to the
  quantitative bounds), `SplitFiberOscillationStatementGen` (1d) and
  `SplitFiberSmallScaleOscillationStatementGen`.

The reduction of (1d′) reuses the proved parts of (1d) by term: the potential floor
`ClosedUnitRicciSource.slice_potential_lower_gen` (large scales), the entropy floor
`ClosedUnitRicciSource.entropy_lower_on_potential_sublevel_gen` with
`pointedNashEntropy_antitoneOn_scale` (small scales), and the `ε`-uniformity by `.mono`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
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

/-! ## The weighted fiber energy -/

/-- The capped `M`-weight `min(|ω_k|², 1)`: the `M`-form of the fiber weight
`min(|ω_k|, |ω_k|⁻¹)` (module docstring). -/
def splitFiberWeightGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) : ℝ :=
  min (splitPrefixJacobianGen X y (Fin.last k) t x ^ 2) 1

/-- The weighted `M`-integrand `|∇f|⁴ min(|ω_k|², 1)`, with `f` the potential of the
conjugate kernel based at `(basepoint, 0)`. It is at most `|∇f|⁴`. -/
def splitWeightedGradientIntegrandGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) : ℝ :=
  normGradSqFun (X.data.S.base.metric t)
    (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2 *
    splitFiberWeightGen X y t x

/-- **The weighted fiber energy** of `y(t, ·)⁻¹(a)`: the lower density at `a`, over cubes of
side `2ρ`, of `∫ |∇f|⁴ min(|ω_k|², 1) dν_t`. By the coarea formula this is
`∫_Σ |∇f|⁴ min(|ω_k|, |ω_k|⁻¹) dν_t/dg · dH²` at every regular value `a`. It is defined
pointwise, as `splitFiberEnergyGen`. -/
def splitFiberEnergyWeightedGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (a : Fin k → ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun ρ : ℝ => ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) *
    ∫⁻ x in {x | ∀ j, |y j t x - a j| < ρ},
      ENNReal.ofReal (splitWeightedGradientIntegrandGen X y t x)
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t)
    (𝓝[>] 0)

/-- The time integral `∫_{-2}^{-1} ∫_M |∇f|⁴ min(|ω_k|², 1) dν_t dt`. -/
def splitWeightedEnergyTimeIntegralGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (-2 : ℝ) (-1), ∫⁻ x, ENNReal.ofReal (splitWeightedGradientIntegrandGen X y t x)
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t

/-! ## Quantitative passing data -/

/-- The conclusion of `Cl_rprime_A` at one point and one scale with its quantitative bounds:
a lower triangular `B` with diagonal `≥ 1 - ε` and entries `|B_{ij}| ≤ 10 h^{-ε}` such that
`B(y - y(x))` is a strong `(k, ε, h)`-splitting map at `(x, t)`, and `(ε, h)`-staticity in the
scale-normalized sense (`IsScaleNormalizedAlmostStatic`, not `IsAlmostStatic`). -/
def SplitPassingAtScaleQuantGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) (ε h : ℝ) : Prop :=
  ∃ B : Matrix (Fin k) (Fin k) ℝ, B.IsLowerTriangular ∧ (∀ j, 1 - ε ≤ B j j) ∧
    (∀ i j, |B i j| ≤ 10 * h ^ (-ε)) ∧
    IsStrongSplittingMap X.data.S.base.metric X.kernel t ε h x
      (splittingLinearAction B (poleShiftedCoordinates y t x)) ∧
    IsScaleNormalizedAlmostStatic X.data.S X.kernel t ε h x

/-- Quantitative passing data give the frozen passing data (`det B ≠ 0`). -/
theorem SplitPassingAtScaleQuantGen.toPassing {k : ℕ} {X : ClosedUnitRicciSource.{u} E}
    {y : Fin k → ℝ → X.data.M → ℝ} {t : ℝ} {x : X.data.M} {ε h : ℝ}
    (hp : SplitPassingAtScaleQuantGen X y t x ε h) (hε1 : ε < 1) :
    SplitPassingAtScaleGen X y t x ε h := by
  obtain ⟨B, hBl, hBd, -, hs, hst⟩ := hp
  exact ⟨B, det_ne_zero_of_isLowerTriangular_of_diag_pos hBl
    (fun j => by linarith only [hBd j, hε1]), hs, hst⟩

/-- Quantitative passing data at a smaller tolerance give them at a larger one (`< 1`), at
scales `h ≤ 1`, where `h^{-ε}` increases with `ε`. -/
theorem SplitPassingAtScaleQuantGen.mono {k : ℕ} {X : ClosedUnitRicciSource.{u} E}
    {y : Fin k → ℝ → X.data.M → ℝ} {t : ℝ} {x : X.data.M} {ε ε' h : ℝ}
    (hp : SplitPassingAtScaleQuantGen X y t x ε h) (hε : 0 < ε) (hεε : ε ≤ ε')
    (hε1 : ε' < 1) (hh : 0 < h) (hh1 : h ≤ 1) :
    SplitPassingAtScaleQuantGen X y t x ε' h := by
  obtain ⟨B, hBl, hBd, hBn, hs, hst⟩ := hp
  refine ⟨B, hBl, fun j => by linarith only [hBd j, hεε], fun i j => (hBn i j).trans ?_,
    hs.mono hε hεε, hst.mono hεε hε1⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh hh1 (neg_le_neg hεε)) (by norm_num)

/-! ## The children of the joint route -/

/-- **Child: the weighted energy integral.** Bamler III, `eq_int_nabf_4_bound` (line 6941)
with `Prop_improved_L2` (line 2176). For an entropy budget `A` there is `C ≥ 0` such that on
late normalized rows `∫_{-2}^{-1} ∫_M |∇f|⁴ min(|ω_k|², 1) dν_t dt ≤ C`.

Why true: the weight is `≤ 1`, so the integrand is `≤ |∇f|⁴`; `Prop_improved_L2` at the pole
`(basepoint, 0)` with `r² = 2`, `θ = 1/2`, `α = 0` gives `∫_{-2}^{-1} τ |∇f|⁴ dν_t dt ≤
C(Y) log 2` with `τ ≥ 1`, once `N_{basepoint, 0}(4) ≥ -Y(n, A)`, which follows from the entropy
budget and staticity by the two-scale comparison (as `pole_entropy_floor_gen`). Dimension four:
`potential_gradient_fourth_on_slicing_band`. The quantifier is time-integrated, and `C` is
chosen before the rows. -/
def SplitFiberWeightedEnergyIntegralStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ A : ℝ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ᶠ i in atTop, splitWeightedEnergyTimeIntegralGen (X i) (y i) ≤ ENNReal.ofReal C

/-- **Child: joint Markov for the weighted fiber energy, one row.** On a normalized row, if
the weighted time integral is `≤ C`, then for `L > 0` the parameters `(t, a)`, `t ∈ (-2,-1)`,
of weighted fiber energy `> L` have outer measure `≤ C / L`.

Why true: for `ρ_j ↓ 0` the energy is `≤ liminf_j g_j(t, a)` with
`g_j(t, a) = (2ρ_j)^{-k} ∫_{|y(t,·) - a|_∞ < ρ_j} w_t dν_t`, jointly measurable in `(t, a)`
(`y`, `w` and the kernel are smooth on the regular splitting band `⊇ [-2,-1]`); by Tonelli
`∫ g_j(t, a) da = ∫ w_t dν_t`, so by Fatou `∫_{(-2,-1)} ∫ liminf_j g_j da dt` is at most the
weighted time integral; Markov for the measurable majorant `liminf_j g_j` finishes. -/
def SplitFiberWeightedMarkovJointStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y → ∀ (i : ℕ) (C L : ℝ), 0 < L →
    splitWeightedEnergyTimeIntegralGen (X i) (y i) ≤ ENNReal.ofReal C →
    volume {p : ℝ × (Fin (n - 2) → ℝ) | p.1 ∈ Ioo (-2 : ℝ) (-1) ∧
      ENNReal.ofReal L < splitFiberEnergyWeightedGen (X i) (y i) p.1 p.2} ≤
      ENNReal.ofReal (C / L)

/-- **Child (1b′): the joint regular-fiber selector with a weighted energy bound.** Bamler
III, `eq_properties_Sigma` (line 6950). For an entropy budget `A` and an integral bound `C`
there is `L ≥ 0` such that, for normalized rows whose weighted time integral is eventually
`≤ C`, and for point predicates whose projected failures vanish at each cutoff, there are
`(t i, a i)` in the box with regular fibers, weighted energy `≤ L` on late rows, and on late
rows (per cutoff) the predicate on the fiber points of bounded potential. The pair `(t, a)` is
chosen jointly; no per-time bound is asked. Proved below from Sard and the joint Markov
child (`splitFiberSelectorJointGen_of_markov`). -/
def SplitFiberSelectorJointStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ A C : ℝ, ∃ L : ℝ, 0 ≤ L ∧
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  (∀ᶠ i in atTop, splitWeightedEnergyTimeIntegralGen (X i) (y i) ≤ ENNReal.ofReal C) →
  ∀ P : ∀ i, ℕ → ℝ → (X i).data.M → Prop,
  (∀ m : ℕ, Tendsto (fun i => volume (splitProjectedBadSetGen (X i) (y i) (P i m) m))
    atTop (𝓝 0)) →
  ∃ (t : ℕ → ℝ) (a : ℕ → Fin (n - 2) → ℝ),
    (∀ i, t i ∈ Ioo (-2 : ℝ) (-1)) ∧ (∀ i j, a i j ∈ Ioo (-1 : ℝ) 1) ∧
    (∀ i, RegularSplitFiber (X i) (y i) (t i) (a i)) ∧
    (∀ᶠ i in atTop, splitFiberEnergyWeightedGen (X i) (y i) (t i) (a i) ≤ ENNReal.ofReal L) ∧
    ∀ m : ℕ, ∀ᶠ i in atTop, ∀ x ∈ splitFiber (y i) (t i) (a i),
      kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
        (X i).data.basepoint x ≤ (m : ℝ) →
      P i m (t i) x

/-- **Child: quantitative passing data at every scale.** As `SplitFullPassingStatementGen`,
with the bounds of `Cl_rprime_A_a` (line 6777): diagonal `≥ 1 - ε` and
`|B_{ij}| ≤ 10 h^{-ε}`.

Why true: the Transformation Theorem (`Prop_Transformation_Theorem`, line 6109) with
`r_0 = 1/10`, `r_1 = h` gives a lower triangular `A` with diagonal `≥ 1 - ε` and
`|A| ≤ 10 (10h)^{-ε} ≤ 10 h^{-ε}` for `ε < 1/10`; for `ε ∈ [1/10, 1/4]` use the data at
`ε'' < 1/10` and `SplitPassingAtScaleQuantGen.mono`. Entries are bounded by the norm. -/
def SplitFullPassingQuantStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ h ∈ Ioc (0 : ℝ) (1 / 10), SplitPassingAtScaleQuantGen (X i) (y i) t x ε h

/-- **Child (1c′): `Cl_rprime_A` with its quantitative bounds.** As
`SplitFiberPassingPointStatementGen` with `SplitPassingAtScaleQuantGen`. Proved below from
the startup child and `SplitFullPassingQuantStatementGen`. -/
def SplitFiberPassingPointQuantStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A G ε : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 4) → ∃ σbar : ℝ, 0 < σbar ∧
  ∀ σ ∈ Ioc (0 : ℝ) σbar, ∀ rmin ∈ Ioc (0 : ℝ) (1 / 10),
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ᶠ i in atTop, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : (X i).data.M,
    kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x ≤ G →
    splitStoppingTestGen (X i) (y i) σ rmin t x →
    ∀ h ∈ Ioc (0 : ℝ) (1 / 10), SplitPassingAtScaleQuantGen (X i) (y i) t x ε h

/-- **Child: weighted `Prop_Slicing_c` at small scales and one tolerance.** As
`SplitFiberSmallScaleOscillationStatementGen`, with the weighted energy
`splitFiberEnergyWeightedGen ≤ L` and the quantitative passing data at tolerance `η`.

Why true: as for the unweighted child (`Lem_almost_eucl_slice_loc` with `η ≤ η̄(Y, β)`), on
`Σ' = B^Σ(x, .9h)` one has `min(J, J⁻¹) ≥ c(n) h^{kη}` (module docstring: `det B ≥ (3/4)^k`
from the diagonal, `det B ≤ k! (10 h^{-η})^k` from the entries, `J = |det B|⁻¹ J'`), so
`∫_{Σ'} |∇^Σ e^{-f/4}|⁴ ≤ C(n) L h^{-kη}`, and the two-dimensional Morrey inequality gives the
oscillation `≤ C(Y) L^{1/4} h^{1/2 - kη/4} ≤ C h^{1/4}` once `kη ≤ 1` (`η` is chosen by the
child, after `Y` and `L`, before the source) and `h ≤ 1`. This is Bamler's
`C(Y) r'^{1/2 - nε/4}` (line 6973). -/
def SplitFiberSmallScaleOscillationWeightedStatementGen (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ Y L : ℝ,
  ∃ η C : ℝ, η ∈ Ioc (0 : ℝ) (1 / 4) ∧ 0 ≤ C ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    X.time = 0 → δ ∈ Ioc (0 : ℝ) (1 / 4) → X.kernelStart ≤ splittingStart 0 δ 1 →
    Icc X.kernelStart 0 ⊆ X.domain.regular →
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    X.almostStatic δ →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ a : Fin (n - 2) → ℝ,
    RegularSplitFiber X y t a →
    splitFiberEnergyWeightedGen X y t a ≤ ENNReal.ofReal L →
    ∀ x ∈ splitFiber y t a, ∀ x' ∈ splitFiber y t a, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
    X.kernelStart ≤ splittingStart t η h →
    splittingStart 0 δ 1 ≤ splittingStart t η h →
    t + h ^ 2 ≤ splittingEnd 0 δ 1 →
    h ≤ (curvatureRadius X.data.S x t).toReal →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η h) t x →
    SplitPassingAtScaleQuantGen X y t x η h →
    subsetPathEDist (X.data.S.base.metric t) (splitFiber y t a) x x' <
      ENNReal.ofReal (h / 10) →
    |Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x / 4) -
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x' / 4)| ≤
      C * h ^ (1 / 4 : ℝ)

/-- **Child (1d′): weighted `Prop_Slicing_c`.** As `SplitFiberOscillationStatementGen`, with
the weighted energy and the quantitative passing data. Proved below from the weighted
small-scale child (`splitFiberOscillationWeightedGen_of_smallScale`). -/
def SplitFiberOscillationWeightedStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ A G L : ℝ,
  ∃ ε₀ Cosc : ℝ, ε₀ ∈ Ioc (0 : ℝ) (1 / 4) ∧ 0 ≤ Cosc ∧
  ∀ ε ∈ Ioc (0 : ℝ) ε₀,
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ᶠ i in atTop, ∀ t ∈ Ioo (-2 : ℝ) (-1), ∀ a : Fin (n - 2) → ℝ,
    RegularSplitFiber (X i) (y i) t a →
    splitFiberEnergyWeightedGen (X i) (y i) t a ≤ ENNReal.ofReal L →
    ∀ x ∈ splitFiber (y i) t a, ∀ x' ∈ splitFiber (y i) t a, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
    h ≤ (curvatureRadius (X i).data.S x t).toReal →
    kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x ≤ G →
    SplitPassingAtScaleQuantGen (X i) (y i) t x ε h →
    subsetPathEDist ((X i).data.S.base.metric t) (splitFiber (y i) t a) x x' <
      ENNReal.ofReal (h / 10) →
    |Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
        (X i).data.basepoint x / 4) -
      Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
        (X i).data.basepoint x' / 4)| ≤ Cosc * h ^ (1 / 4 : ℝ)

/-! ## The parent over the primed children -/

/-- **The good-fiber selection in dimension `n` over the joint route.** The integral bound
`C` comes first, then the weighted energy bound `L` of the joint selector, then per cutoff
`m` the oscillation tolerance and constant (1d′), the stopping ceiling (1c′) at the smaller
of the two tolerances, and the stopping parameters (1a). -/
theorem splitFiberGoodSelectionGen_of_joint {n : ℕ}
    (h1a : SplitFiberStoppingTestStatementGen.{u} E n)
    (hsel : SplitFiberSelectorJointStatementGen.{u} E n)
    (hint : SplitFiberWeightedEnergyIntegralStatementGen.{u} E n)
    (h1c : SplitFiberPassingPointQuantStatementGen.{u} E n)
    (h1d : SplitFiberOscillationWeightedStatementGen.{u} E n) :
    SplitFiberGoodSelectionStatementGen.{u} E n := by
  intro hdim hn A X δ y hrows εc hεc
  obtain ⟨C, -, hC⟩ := hint hdim hn A
  obtain ⟨L, -, hs⟩ := hsel hdim hn A C
  choose ε₀ Cosc hε₀ hCosc hosc using fun m : ℕ => h1d hdim hn A (m : ℝ) L
  set ε' : ℕ → ℝ := fun m => min (εc m) (ε₀ m) with hε'def
  have hε' : ∀ m, ε' m ∈ Ioc (0 : ℝ) (1 / 4) := fun m =>
    ⟨lt_min (hεc m).1 (hε₀ m).1, (min_le_left _ _).trans (hεc m).2⟩
  choose σbar hσbar hpass using fun m : ℕ => h1c hdim hn A (m : ℝ) (ε' m) (hε' m)
  choose σ rmin hσ hrmin hbad using fun m : ℕ => h1a hdim hn A m (σbar m) (hσbar m)
  obtain ⟨t, a, ht, ha, hreg, hen, hP⟩ := hs X δ y hrows (hC X δ y hrows)
    (fun i m t x => splitStoppingTestGen (X i) (y i) (σ m) (rmin m) t x)
    (fun m => hbad m X δ y hrows)
  refine ⟨t, a, ht, ha, hreg, fun m => ⟨Cosc m, hCosc m, ?_⟩⟩
  have hε'pos : 0 < ε' m := (hε' m).1
  have hε'le : ε' m ≤ εc m := min_le_left _ _
  have hεc1 : εc m < 1 := (hεc m).2.trans_lt (by norm_num)
  have hε'1 : ε' m < 1 := hε'le.trans_lt hεc1
  filter_upwards [hP m, hpass m (σ m) (hσ m) (rmin m) (hrmin m) X δ y hrows,
    hosc m (ε' m) ⟨hε'pos, min_le_right _ _⟩ X δ y hrows, hen] with i hPi hpi hoi heni
  have hgood : ∀ x ∈ splitFiber (y i) (t i) (a i),
      kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
        (X i).data.basepoint x ≤ (m : ℝ) →
      ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
        SplitPassingAtScaleQuantGen (X i) (y i) (t i) x (ε' m) h :=
    fun x hx hf => hpi (t i) (Ioo_subset_Icc_self (ht i)) x hf (hPi x hx hf)
  refine ⟨fun x hx hf h hh => ?_, fun x hx x' hx' h hh hhr hf hd => ?_⟩
  · exact ((hgood x hx hf h hh).toPassing hε'1).mono hε'pos hε'le hεc1
  · exact hoi (t i) (ht i) (a i) (hreg i) heni x hx x' hx' h hh hhr hf
      (hgood x hx hf h hh) hd

/-! ## The joint selector over Sard and the joint Markov child -/

/-- In the box `(-2, -1) × (-1, 1)^k`, of volume `2^k ≥ 1`, a set of outer measure `< 1`
misses some point. -/
theorem exists_mem_splitBox_of_volume_lt_one {k : ℕ} (D : Set (ℝ × (Fin k → ℝ)))
    (hD : volume D < 1) :
    ∃ t ∈ Ioo (-2 : ℝ) (-1), ∃ a : Fin k → ℝ, (∀ j, a j ∈ Ioo (-1 : ℝ) 1) ∧ (t, a) ∉ D := by
  by_contra hno
  push Not at hno
  have hsub : Ioo (-2 : ℝ) (-1) ×ˢ (univ.pi fun _ : Fin k => Ioo (-1 : ℝ) 1) ⊆ D := by
    rintro ⟨t, a⟩ ⟨ht, ha⟩
    exact hno t ht a (fun j => ha j (mem_univ j))
  have hbox : 1 ≤ volume (Ioo (-2 : ℝ) (-1) ×ˢ (univ.pi fun _ : Fin k => Ioo (-1 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_pi_Ioo,
      Finset.prod_const]
    have h1 : ENNReal.ofReal (-1 - -2) = 1 := by norm_num
    rw [h1, one_mul]
    exact one_le_pow₀ (by norm_num)
  exact absurd (hbox.trans (measure_mono hsub)) (not_le.mpr hD)

/-- **The joint selector over Sard and the joint Markov child.** `L = 4 (max C 0 + 1)`. At
row `i` the box point avoids the critical parameters, the projected failures of the cutoffs
`m ≤ d i` (when their total is below `1/4`; `d i → ∞`) and, when the row's weighted integral
is `≤ C`, the parameters of weighted energy above `L` (outer measure `≤ 1/4`). -/
theorem splitFiberSelectorJointGen_of_markov {n : ℕ}
    (hsard : SplitFiberSardStatementGen.{u} E n)
    (hmk : SplitFiberWeightedMarkovJointStatementGen.{u} E n) :
    SplitFiberSelectorJointStatementGen.{u} E n := by
  classical
  intro hdim hn A C
  set L : ℝ := 4 * (max C 0 + 1) with hLdef
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hL : 0 < L := by rw [hLdef]; linarith only [hC0]
  refine ⟨L, hL.le, fun X δ y hrows hint P hP => ?_⟩
  let B := fun i m => splitProjectedBadSetGen (X i) (y i) (P i m) m
  have hfinite (j : ℕ) : ∀ᶠ i in atTop,
      (∑ m ∈ Finset.range (j + 1), volume (B i m)) < 1 / 4 := by
    have hs := tendsto_finsetSum (Finset.range (j + 1)) (fun m _ => hP m)
    have hs' : Tendsto (fun i => ∑ m ∈ Finset.range (j + 1), volume (B i m))
        atTop (𝓝 0) := by simpa only [Finset.sum_const_zero] using hs
    exact hs'.eventually (isOpen_Iio.mem_nhds (by norm_num))
  obtain ⟨d, hd, hdi⟩ := RicciFlow.Analysis.exists_finite_test_depth_tendsto_atTop
    (fun j i => (∑ m ∈ Finset.range (j + 1), volume (B i m)) < 1 / 4) hfinite
  let Crit := fun i => {p : ℝ × (Fin (n - 2) → ℝ) |
    p.1 ∈ Ioo (-2 : ℝ) (-1) ∧ ¬ RegularSplitFiber (X i) (y i) p.1 p.2}
  let U := fun i => if (∑ m ∈ Finset.range (d i + 1), volume (B i m)) < 1 / 4
    then ⋃ m ∈ Finset.range (d i + 1), B i m else ∅
  let Big := fun i => {p : ℝ × (Fin (n - 2) → ℝ) | p.1 ∈ Ioo (-2 : ℝ) (-1) ∧
    ENNReal.ofReal L < splitFiberEnergyWeightedGen (X i) (y i) p.1 p.2}
  let G := fun i => if splitWeightedEnergyTimeIntegralGen (X i) (y i) ≤ ENNReal.ofReal C
    then Big i else ∅
  let D := fun i => U i ∪ Crit i ∪ G i
  have hUC (i : ℕ) : volume (U i ∪ Crit i) < 1 / 4 := by
    refine (measure_union_le _ _).trans_lt ?_
    rw [hsard hdim hn A X δ y hrows i, add_zero]
    by_cases h : (∑ m ∈ Finset.range (d i + 1), volume (B i m)) < 1 / 4
    · simp only [U, ite_eq_left h]
      exact (measure_biUnion_finset_le _ _).trans_lt h
    · simp only [U, ite_eq_right h, measure_empty]
      norm_num
  have hGv (i : ℕ) : volume (G i) ≤ 1 / 4 := by
    by_cases h : splitWeightedEnergyTimeIntegralGen (X i) (y i) ≤ ENNReal.ofReal C
    · simp only [G, ite_eq_left h]
      refine (hmk hdim hn A X δ y hrows i C L hL h).trans ?_
      have hCL : C / L ≤ 1 / 4 := by
        rw [div_le_iff₀ hL, hLdef]
        linarith only [le_max_left C 0]
      calc ENNReal.ofReal (C / L) ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal hCL
        _ = 1 / 4 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]
          simp
    · simp only [G, ite_eq_right h, measure_empty]
      exact bot_le
  have hDv (i : ℕ) : volume (D i) < 1 := by
    calc volume (D i) ≤ volume (U i ∪ Crit i) + volume (G i) := measure_union_le _ _
      _ < 1 / 4 + 1 / 4 :=
          ENNReal.add_lt_add_of_lt_of_le
            (ne_top_of_le_ne_top (by norm_num) (hGv i)) (hUC i) (hGv i)
      _ ≤ 1 := by
          rw [ENNReal.div_add_div_same]
          exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  choose t ht a ha hDa using fun i => exists_mem_splitBox_of_volume_lt_one (D i) (hDv i)
  refine ⟨t, a, ht, fun i j => ha i j, ?_, ?_, ?_⟩
  · intro i
    by_contra h
    exact hDa i (Or.inl (Or.inr ⟨ht i, h⟩))
  · filter_upwards [hint] with i hi
    by_contra h
    apply hDa i
    right
    change (t i, a i) ∈ (if _ then Big i else ∅)
    rw [ite_eq_left hi]
    exact ⟨ht i, lt_of_not_ge h⟩
  · intro m
    filter_upwards [hdi, hd.eventually (eventually_ge_atTop m)] with i hi hmi x hx hf
    by_contra hnot
    apply hDa i
    left
    left
    simp only [U, ite_eq_left (hi (d i) le_rfl)]
    apply mem_iUnion₂.mpr
    refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
    have hxa : ∀ j, y i j (t i) x = a i j := hx
    refine ⟨(x, t i), ⟨ht i, fun j => ?_, hf, hnot⟩, ?_⟩
    · rw [hxa j]
      exact ha i j
    · simp only [Prod.mk.injEq, true_and]
      funext j
      exact hxa j

/-! ## Quantitative `Cl_rprime_A` over the startup and the quantitative passing child -/

/-- The quantitative passing child implies the frozen `SplitFullPassingStatementGen`. -/
theorem splitFullPassingGen_of_quant {n : ℕ}
    (hq : SplitFullPassingQuantStatementGen.{u} E n) :
    SplitFullPassingStatementGen.{u} E n := by
  intro hdim hn A G ε hε
  obtain ⟨σbar, hσbar, hp⟩ := hq hdim hn A G ε hε
  refine ⟨σbar, hσbar, fun σ hσ X δ y hrows => ?_⟩
  filter_upwards [hp σ hσ X δ y hrows] with i hi
  intro t ht x hx hdef h hh
  obtain ⟨B, hBl, hBd, -, hs, hst⟩ := hi t ht x hx hdef h hh
  exact ⟨B, hBl, fun j => by linarith only [hBd j, hε.2], hs, hst⟩

/-- **(1c′) over the startup child and the quantitative passing child.** As
`splitFiberPassingPointGen_of_children`. -/
theorem splitFiberPassingPointQuantGen_of_children {n : ℕ}
    (hstart : SplitPassingStartupStatementGen.{u} E n)
    (hfull : SplitFullPassingQuantStatementGen.{u} E n) :
    SplitFiberPassingPointQuantStatementGen.{u} E n := by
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
  exact hPi t ht x hpot hall h hh

/-! ## (1d′) over the weighted small-scale child -/

/-- **Weighted `Prop_Slicing_c` in dimension `n` over its small-scale child.** As
`splitFiberOscillationGen_of_smallScale`: large scales by the potential floor
`slice_potential_lower_gen`, small scales by the child at tolerance `η` with the entropy
floor `entropy_lower_on_potential_sublevel_gen` and Nash monotonicity; the quantitative data
at `ε ≤ η` give them at `η` (`h ≤ 1`). -/
theorem splitFiberOscillationWeightedGen_of_smallScale {n : ℕ}
    (hC : SplitFiberSmallScaleOscillationWeightedStatementGen.{u} E n) :
    SplitFiberOscillationWeightedStatementGen.{u} E n := by
  intro hdim hn A G L
  have hn0 : 0 < Module.finrank ℝ E := by omega
  obtain ⟨η, C, hη, hC0, hmain⟩ :=
    hC hdim hn (potentialSublevelEntropyBudgetGen (Module.finrank ℝ E) A G) L
  set B0 : ℝ :=
    weightedPotentialLowerConstant (Module.finrank ℝ E) (A + 5 * (Module.finrank ℝ E : ℝ))
    with hB0def
  set hs : ℝ := min (1 / 20) (Real.sqrt (η / 10)) with hsdef
  have hhs : 0 < hs := lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith only [hη.1]))
  set Bu : ℝ := Real.exp (B0 / 4) with hBudef
  refine ⟨η, max C (Bu / hs ^ (1 / 4 : ℝ)), hη, le_max_of_le_left hC0, ?_⟩
  intro ε hε X δ y hrows
  refine Filter.Eventually.of_forall fun i => ?_
  intro t ht a hreg hen x hx x' hx' h hh hhr hf hpass hd
  have htime := hrows.time_eq i
  have hδ : δ i ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hrows.tolerance_pos i, hrows.tolerance_le i⟩
  have hinv : 4 ≤ (δ i)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have hst0 : splittingStart 0 (δ i) 1 ≤ -4 := by
    simp only [splittingStart, one_pow, mul_one, zero_sub]
    linarith only [hinv]
  have hks : (X i).kernelStart ≤ -4 := (hrows.kernel_start i).trans hst0
  have htI : t ∈ Icc (-2 : ℝ) (-1) := ⟨ht.1.le, ht.2.le⟩
  by_cases hsmall : h ≤ hs
  · -- small scales: the child at tolerance `η`
    have hh2 : h ^ 2 ≤ η / 10 := by
      have h1 : h ≤ Real.sqrt (η / 10) := hsmall.trans (min_le_right _ _)
      have h2 := pow_le_pow_left₀ hh.1.le h1 2
      rwa [Real.sq_sqrt (by linarith only [hη.1])] at h2
    have hτ : η⁻¹ * h ^ 2 ≤ 1 / 10 := by
      calc η⁻¹ * h ^ 2 ≤ η⁻¹ * (η / 10) :=
            mul_le_mul_of_nonneg_left hh2 (inv_nonneg.mpr hη.1.le)
        _ = 1 / 10 := by rw [← mul_div_assoc, inv_mul_cancel₀ hη.1.ne']
    have hτ0 : 0 < η⁻¹ * h ^ 2 := mul_pos (inv_pos.mpr hη.1) (pow_pos hh.1 2)
    have hstart : splittingStart t η h = t - η⁻¹ * h ^ 2 := rfl
    have hW1 : (X i).kernelStart ≤ splittingStart t η h := by
      rw [hstart]; linarith only [hks, ht.1, hτ]
    have hW2 : splittingStart 0 (δ i) 1 ≤ splittingStart t η h := by
      rw [hstart]; linarith only [hst0, ht.1, hτ]
    have hW3 : t + h ^ 2 ≤ splittingEnd 0 (δ i) 1 := by
      have hh2' : h ^ 2 ≤ 1 / 100 := by nlinarith only [hh.1, hh.2]
      simp only [splittingEnd, one_pow, mul_one, zero_sub]
      linarith only [ht.2, hh2', hδ.2]
    have hy : Real.exp (-G / 4) / 2 ≤ Real.exp (-kernelPotential (X i).data.S.base.metric
        (X i).kernel t 0 (X i).data.basepoint x / 4) := by
      have h1 : Real.exp (-G / 4) ≤ Real.exp (-kernelPotential (X i).data.S.base.metric
          (X i).kernel t 0 (X i).data.basepoint x / 4) :=
        Real.exp_le_exp.mpr (by linarith only [hf])
      linarith only [h1, Real.exp_pos (-G / 4)]
    have h0 := (X i).entropy_lower_on_potential_sublevel_gen hn0 A G htime hδ
      (by rw [htime]; exact hrows.kernel_start i) (by rw [htime]; exact hrows.regular i)
      (hrows.entropy i) (hrows.static i) htI x hy
    have hJ := hrows.regular i
    have hK : IsEvolvingHeatKernel (X i).data.S.base.metric (X i).kernelStart 0
        (X i).kernel := by
      have hh' := (X i).isKernel
      rwa [htime] at hh'
    have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
    have hflow : Ioo (X i).kernelStart t ⊆ (X i).domain.regular :=
      fun s hs' => hJ ⟨hs'.1.le, hs'.2.le.trans (by linarith only [ht.2])⟩
    have hcarrier : Icc (X i).kernelStart t ⊆ (X i).domain.carrier :=
      fun s hs' => (X i).domain.regular_subset
        (hJ ⟨hs'.1, hs'.2.trans (by linarith only [ht.2])⟩)
    have hmono := pointedNashEntropy_antitoneOn_scale (X i).data.S (X i).data.isSolution hK hg
      (by linarith only [ht.2] : t ≤ 0) hflow hcarrier hn0 x
    have hcmp := hmono ⟨hτ0, by linarith only [hτ, hks, ht.1]⟩
      ⟨by norm_num, by linarith only [hks, ht.1]⟩ hτ
    have hNash : -potentialSublevelEntropyBudgetGen (Module.finrank ℝ E) A G ≤
        pointedNashEntropy (X i).data.S.base.metric (X i).kernel (splittingStart t η h) t x := by
      rw [hstart]; exact h0.trans hcmp
    have hpη : SplitPassingAtScaleQuantGen (X i) (y i) t x η h :=
      hpass.mono hε.1 hε.2 (by linarith only [hη.2]) hh.1 (by linarith only [hh.2])
    have hosc := hmain (X i) (δ i) (y i) htime hδ (hrows.kernel_start i) hJ (hrows.split i)
      (hrows.static i) t htI a hreg hen x hx x' hx' h hh hW1 hW2 hW3 hhr hNash hpη hd
    exact hosc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hh.1.le _))
  · -- large scales: the crude bound from the potential floor
    rw [not_le] at hsmall
    have hlow (z : (X i).data.M) :
        Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
          (X i).data.basepoint z / 4) ≤ Bu := by
      have hz := (X i).slice_potential_lower_gen hn0 A htime hδ (hrows.kernel_start i)
        (hrows.regular i) (hrows.entropy i) (hrows.static i) htI z
      exact Real.exp_le_exp.mpr (by rw [← hB0def] at hz; linarith only [hz])
    have hdiff : |Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
          (X i).data.basepoint x / 4) -
        Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
          (X i).data.basepoint x' / 4)| ≤ Bu := by
      rw [abs_sub_le_iff]
      constructor
      · linarith only [hlow x, Real.exp_pos (-kernelPotential (X i).data.S.base.metric
          (X i).kernel t 0 (X i).data.basepoint x' / 4)]
      · linarith only [hlow x', Real.exp_pos (-kernelPotential (X i).data.S.base.metric
          (X i).kernel t 0 (X i).data.basepoint x / 4)]
    have hsq : 0 < hs ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hhs _
    have hpow : hs ^ (1 / 4 : ℝ) ≤ h ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hhs.le hsmall.le (by norm_num)
    calc _ ≤ Bu := hdiff
      _ = Bu / hs ^ (1 / 4 : ℝ) * hs ^ (1 / 4 : ℝ) := by field_simp
      _ ≤ max C (Bu / hs ^ (1 / 4 : ℝ)) * h ^ (1 / 4 : ℝ) :=
        mul_le_mul (le_max_right _ _) hpow hsq.le
          ((div_pos (Real.exp_pos _) hsq).le.trans (le_max_right _ _))

/-! ## The parent over the leaves -/

/-- **The good-fiber selection in dimension `n` over the leaves of the joint route.** Sard is
the proved `splitFiberSardGen`. -/
theorem splitFiberGoodSelectionGen_of_joint_leaves {n : ℕ}
    (h1a : SplitFiberStoppingTestStatementGen.{u} E n)
    (hmk : SplitFiberWeightedMarkovJointStatementGen.{u} E n)
    (hint : SplitFiberWeightedEnergyIntegralStatementGen.{u} E n)
    (hstart : SplitPassingStartupStatementGen.{u} E n)
    (hfull : SplitFullPassingQuantStatementGen.{u} E n)
    (hsmall : SplitFiberSmallScaleOscillationWeightedStatementGen.{u} E n) :
    SplitFiberGoodSelectionStatementGen.{u} E n :=
  splitFiberGoodSelectionGen_of_joint h1a
    (splitFiberSelectorJointGen_of_markov splitFiberSardGen hmk) hint
    (splitFiberPassingPointQuantGen_of_children hstart hfull)
    (splitFiberOscillationWeightedGen_of_smallScale hsmall)

end RicciFlow.Bamler.Structure
