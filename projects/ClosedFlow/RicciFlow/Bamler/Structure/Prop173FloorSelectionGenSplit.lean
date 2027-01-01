/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorReductionGen
import RicciFlow.Bamler.Structure.StrongSplittingMonotonicity
import RicciFlow.Bamler.Structure.ScaleNormalizedStatic
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingStoppingCost

/-! # The good-fiber selection in dimension `n`, split into four children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing` (lines
6730–6975): the stopping radius `r_{x',t'}` (line 6766), `Cl_rprime_A` (line 6774), the
Vitali/charge estimate of the projected bad set (lines 6903–6940, `eq_phi_S_small`), the
coarea bound `eq_int_nabf_4_bound` and the choice of `Σ` (`eq_properties_Sigma`, line 6950),
and `Prop_Slicing_c` (lines 6954–6975).

This file reduces `SplitFiberGoodSelectionStatementGen E n` to four named children
(`splitFiberGoodSelectionGen_of_children`):

* (1a) `SplitFiberStoppingTestStatementGen`: the projected failures of the `k`-coordinate
  stopping test `splitStoppingTestGen` have measure tending to zero along normalized rows;
* (1b) `SplitFiberSelectorStatementGen`: the regular-fiber selector with a fiber energy bound
  `splitFiberEnergyGen ≤ L`, for an arbitrary family of point predicates;
* (1c) `SplitFiberPassingPointStatementGen`: `Cl_rprime_A` for `k` coordinates;
* (1d) `SplitFiberOscillationStatementGen`: `Prop_Slicing_c` from the fiber energy bound.

The shared objects are the stopping test (1a, 1c), the projected bad set (1a, 1b), the fiber
energy (1b, 1d) and the passing data at one scale `SplitPassingAtScaleGen` (1c, 1d).

## The stopping test for `k` coordinates

With `|ω_l| = (det (∇y_i · ∇y_j)_{i,j<l})^{1/2}` (`splitPrefixJacobianGen`, `l = 0, …, k`), the
source test (line 6766) asks, for `l = 1, …, k`,
`∫∫ |R| |ω_k| ≤ ε' r⁻² ∫∫ |ω_k|` and `∫∫ |□ |ω_l|| ≤ ε' r⁻² ∫∫ |ω_l|`, where `□ |ω_l|` is
a weak derivative. As in dimension four (`twoCoordinateStoppingCost`), the weak term is
replaced by a pointwise quantity: `d/dt ∫ |ω_l| dν_t = ∫ □ |ω_l| dν_t`, and
`□ |ω_l| ≤ |□ ω_l| ≤ (Σ_{i<l} |∇² y_i|²)(Σ_{i<l} |∇ y_i|^{l-2})` for `l ≥ 2`, `□ |ω_1| ≤ 0`
(proof of `Lem_R_omega_n2_omega`, line 6575). Hence
`∫∫ |□ |ω_l|| ≤ (endpoint drop of ∫ |ω_l|) + 2 ∫∫ (that majorant)`, and the cost
`splitStoppingCostGen` (scalar term, `4 ×` the Hessian majorants, endpoint drops) dominates
each source left side. The threshold is the minimum over `l = 0, …, k` of the prefix
denominators; `l = 0` gives `∫∫ 1 = r²/2`, which keeps the test meaningful for `k = 0`
(`n = 2`). A larger cost and a smaller threshold only make passing harder, so `Cl_rprime_A`
remains true, and the charge argument for (1a) only uses that the cost is bounded by
nonnegative integrands whose total mass is `Ψ(δ)` (`Lem_R_omega_n2_omega`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator DifferentialGeometry.Tensor0SBundle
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

/-! ## Shared objects -/

/-- The prefix length `l ≤ k` coordinates `(y_0, …, y_{l-1})`. -/
def splitPrefixCoordinatesGen {M : Type*} {k : ℕ} (y : Fin k → ℝ → M → ℝ) (l : Fin (k + 1)) :
    Fin l.val → ℝ → M → ℝ :=
  fun i => y (Fin.castLE (Nat.le_of_lt_succ l.isLt) i)

/-- `|ω_l| = |dy_0 ∧ … ∧ dy_{l-1}|` at time `t`: the square root of the Gram determinant of
the first `l` gradients (`1` for `l = 0`). -/
def splitPrefixJacobianGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (l : Fin (k + 1)) (t : ℝ) (x : X.data.M) : ℝ :=
  Real.sqrt (Matrix.of (fun i j : Fin l.val =>
    (X.data.S.base.metric t).inner x
      (gradientFun (X.data.S.base.metric t) (splitPrefixCoordinatesGen y l i t) x)
      (gradientFun (X.data.S.base.metric t) (splitPrefixCoordinatesGen y l j t) x))).det

/-- The pointwise majorant of `(□ |ω_l|)_+`, summed over `l = 2, …, k`:
`(Σ_{i<l} |∇² y_i|²)(Σ_{i<l} |∇ y_i|^{l-2})` (proof of `Lem_R_omega_n2_omega`). -/
def splitHessianWeightGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) : ℝ :=
  ∑ l : Fin (k + 1), if 2 ≤ l.val then
    (∑ i : Fin k, if i.val < l.val then
      normSq0S (X.data.S.base.metric t) x 2 (hessTensorAt (X.data.S.base.metric t) (y i t) x)
      else 0) *
    (∑ i : Fin k, if i.val < l.val then
      Real.sqrt (normGradSqFun (X.data.S.base.metric t) (y i t) x) ^ (l.val - 2) else 0)
  else 0

/-- The stopping numerator on the window `[s, d]` of the conjugate kernel based at `(p, T)`:
the scalar term `∫∫ |R| |ω_k|`, four times the Hessian majorants, and the endpoint drops of
`∫ |ω_l|` for `l = 0, …, k`. -/
def splitStoppingCostGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (T : ℝ) (p : X.data.M) (s d : ℝ) : ℝ :=
  let g := X.data.S.base.metric
  let ν := fun t => conjugateKernelMeasure g X.kernel T p t
  (∫ t in s..d, ∫ x, |metricScalarAt (g t) x| *
    splitPrefixJacobianGen X y (Fin.last k) t x ∂ν t) +
  4 * (∫ t in s..d, ∫ x, splitHessianWeightGen X y t x ∂ν t) +
  ∑ l : Fin (k + 1), ((∫ x, splitPrefixJacobianGen X y l s x ∂ν s) -
    ∫ x, splitPrefixJacobianGen X y l d x ∂ν d)

/-- The stopping defect at radius `r` and parameter `σ`: the numerator on
`[T - r², T - σ r²]` minus `σ r⁻²` times the smallest prefix denominator
`∫_{T-r²}^{T-r²/2} ∫ |ω_l| dν`, `l = 0, …, k`. -/
def splitStoppingDefectGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (T : ℝ) (p : X.data.M) (σ r : ℝ) : ℝ :=
  splitStoppingCostGen X y T p (T - r ^ 2) (T - σ * r ^ 2) -
    (σ / r ^ 2) * ⨅ l : Fin (k + 1), ∫ t in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x,
      splitPrefixJacobianGen X y l t x ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p t

/-- **The `k`-coordinate stopping test** at `(x, t)` (as `noStrictStoppingFailure`): no
strict failure at any radius below `rmin`. -/
def splitStoppingTestGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (σ rmin t : ℝ) (x : X.data.M) : Prop :=
  ∀ rb ∈ Ioo (0 : ℝ) rmin, splitStoppingDefectGen X y t x σ rb ≤ 0

/-- The projected failures of a point predicate `P` at integer cutoff `m` (as
`closedRowProjectedBadSet`): the parameters `(t, y(t, x))` of the spacetime points of the
open box `(-2,-1) × y⁻¹((-1,1)^k)` with potential `≤ m` at which `P` fails. -/
def splitProjectedBadSetGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (P : ℝ → X.data.M → Prop) (m : ℕ) :
    Set (ℝ × (Fin k → ℝ)) :=
  (fun z : X.data.M × ℝ => (z.2, fun j => y j z.2 z.1)) ''
    {z | z.2 ∈ Ioo (-2 : ℝ) (-1) ∧ (∀ j, y j z.2 z.1 ∈ Ioo (-1 : ℝ) 1) ∧
      kernelPotential X.data.S.base.metric X.kernel z.2 0 X.data.basepoint z.1 ≤ (m : ℝ) ∧
      ¬ P z.2 z.1}

/-- **The fiber energy** of `y(t, ·)⁻¹(a)`: the lower density at `a`, over cubes of side
`2ρ`, of `∫ |∇f|⁴ |ω_k| dν_t`. By the coarea formula this is `∫_Σ |∇f|⁴ dν_t/dg · dH²`
at every regular value `a` (compact fibers vary smoothly near a regular value), and its
integral over `a` is at most `∫ |∇f|⁴ |ω_k| dν_t`. It is defined pointwise, not up to null
sets. -/
def splitFiberEnergyGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (a : Fin k → ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun ρ : ℝ => ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) *
    ∫⁻ x in {x | ∀ j, |y j t x - a j| < ρ}, ENNReal.ofReal
      (normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2 *
        splitPrefixJacobianGen X y (Fin.last k) t x)
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t)
    (𝓝[>] 0)

/-- The conclusion of `Cl_rprime_A` at one point and one scale: an invertible `B` with
`B(y - y(x))` a strong `(k, ε, h)`-splitting map at `(x, t)`, and `(ε, h)`-staticity. -/
def SplitPassingAtScaleGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) (ε h : ℝ) : Prop :=
  ∃ B : Matrix (Fin k) (Fin k) ℝ, B.det ≠ 0 ∧
    IsStrongSplittingMap X.data.S.base.metric X.kernel t ε h x
      (splittingLinearAction B (poleShiftedCoordinates y t x)) ∧
    IsScaleNormalizedAlmostStatic X.data.S X.kernel t ε h x

/-! ## The four children -/

/-- **Child (1a): the stopping test has vanishing projected failures.** Bamler III, proof of
`Prop_Slicing`, `Cl_splitting_x_pp` and lines 6903–6940 (`eq_phi_S_small`). For each integer
cutoff `m` and each ceiling `σbar > 0` there are a stopping parameter `σ ≤ σbar` and a range
`rmin` such that along normalized rows the projected failures of `splitStoppingTestGen` at
cutoff `m` have Lebesgue measure tending to zero.

Why true: a failing point has a positive stopping radius at which the defect vanishes; by
`Cl_splitting_x_pp` the image under `φ = (t, y)` of the `10ζ`-parabolic ball is bounded by
`C r^{n+2} (det A)⁻¹`, which is bounded by the charge of the smaller ball; Vitali disjointness
and `Lem_R_omega_n2_omega` (the cost is bounded by nonnegative integrands with total mass
`Ψ(δ)`) give `|φ(S)| ≤ Ψ(δ | A, m, σ)`. In dimension four this is
`exists_stopping_test_projected_bad_tendsto_zero`, whose proof holds every `σ` below a
threshold. Nothing uses `k = 2` except the formula for the cost.

Size: 900–1500 lines (dimension four: `BadCenterCharge*`, ~3.5k lines, much of it the
two-coordinate Gram endpoint and startup). -/
def SplitFiberStoppingTestStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ (A : ℝ) (m : ℕ) (σbar : ℝ), 0 < σbar →
  ∃ σ rmin : ℝ, σ ∈ Ioc (0 : ℝ) σbar ∧ rmin ∈ Ioc (0 : ℝ) (1 / 10) ∧
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  Tendsto (fun i => volume (splitProjectedBadSetGen (X i) (y i)
    (fun t x => splitStoppingTestGen (X i) (y i) σ rmin t x) m)) atTop (𝓝 0)

/-- **Child (1b): the regular-fiber selector with a fiber energy bound.** Bamler III, proof of
`Prop_Slicing`, `eq_int_nabf_4_bound` and `eq_properties_Sigma` (lines 6942–6952). For an
entropy budget `A` there is an energy bound `L` such that, for normalized rows and any point
predicates whose projected failures vanish along the rows at each cutoff, there are times
`t i ∈ (-2,-1)` and values `a i ∈ (-1,1)^{n-2}` with regular fibers of energy `≤ L` on which,
for every cutoff `m`, eventually every point of potential `≤ m` satisfies the predicate.

Why true: Sard for `φ = (t, y)`; the coarea formula and `∫ |∇f|⁸ dν_t`, `∫ |∇y|^p dν_t`
bounded on `[-2,-1]` (Bamler HK, `Prop_properties_splitting_map`) give
`∫∫ E(t, a) da dt ≤ C(A)`, so `{E > L}` has measure at most a quarter of the box for
`L = L(A)`; at row `i` remove in addition the bad sets of the cutoffs `m ≤ N i`, with
`N i → ∞` slowly enough that their outer measures sum to at most a quarter of the box. In
dimension four this is `exists_common_actual_closed_row_regular_fibers_of_projected_bad_outer`,
which already takes an arbitrary predicate family.

Size: 500–900 lines (dimension four: `ClosedRow*`, ~2.5k lines, with the transverse disks).

**Off-route.** The energy bound on every row is not supplied by the hypotheses for `n ≥ 7`
(early rows give only `L^q`, `q < 5`); the route uses the eventual sibling
`SplitFiberSelectorEventualStatementGen` (`Prop173FloorSelectionGenSelector.lean`) via
`splitFiberGoodSelectionGen_of_children_eventual`. -/
def SplitFiberSelectorStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ A : ℝ, ∃ L : ℝ, 0 ≤ L ∧
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ P : ∀ i, ℕ → ℝ → (X i).data.M → Prop,
  (∀ m : ℕ, Tendsto (fun i => volume (splitProjectedBadSetGen (X i) (y i) (P i m) m))
    atTop (𝓝 0)) →
  ∃ (t : ℕ → ℝ) (a : ℕ → Fin (n - 2) → ℝ),
    (∀ i, t i ∈ Ioo (-2 : ℝ) (-1)) ∧ (∀ i j, a i j ∈ Ioo (-1 : ℝ) 1) ∧
    (∀ i, RegularSplitFiber (X i) (y i) (t i) (a i)) ∧
    (∀ i, splitFiberEnergyGen (X i) (y i) (t i) (a i) ≤ ENNReal.ofReal L) ∧
    ∀ m : ℕ, ∀ᶠ i in atTop, ∀ x ∈ splitFiber (y i) (t i) (a i),
      kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
        (X i).data.basepoint x ≤ (m : ℝ) →
      P i m (t i) x

/-- **Child (1c): `Cl_rprime_A` for `k = n - 2` coordinates.** Bamler III, `Cl_rprime_A`
(line 6774), with `Cl_splitting_macr_scale` and the Transformation Theorem. For a potential
cutoff `G` and a target tolerance `ε ≤ 1/4` there is a stopping ceiling `σbar` such that for
every `σ ≤ σbar` and every range `rmin`, on late normalized rows every point of the slices
`[-2,-1]` with potential `≤ G` passing `splitStoppingTestGen σ rmin` has the passing data
`SplitPassingAtScaleGen` at every scale `h ≤ 1/10`.

Why true: on late rows `y - y(x)` is a strong `(k, Ψ(δ), 1)`-splitting map at `(x, t)`
(`Cl_splitting_macr_scale`), so the test passes on `[rmin, 1/10]`; with the test below
`rmin` it passes at every scale. The cost dominates the source quantities (module
docstring), so the Transformation Theorem gives a lower triangular `B` with diagonal
`≥ 1 - ε` (hence `det B ≠ 0`), and the scalar term with the `R²` bound gives staticity
(`Cl_rprime_A_b`). In dimension four this is `passingPointSplittingStatic`. Only
`det B ≠ 0` is demanded: `(1 - ε)^k` is not `≥ 1/2` for large `k`.

Size: 700–1200 lines (dimension four: `Prop173PassingPoint` and the stopping endpoint,
startup and Gram improvement files, ~2k lines, Fin 2 throughout). -/
def SplitFiberPassingPointStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ h ∈ Ioc (0 : ℝ) (1 / 10), SplitPassingAtScaleGen (X i) (y i) t x ε h

/-- **Child (1d): `Prop_Slicing_c` from the fiber energy bound.** Bamler III, proof of
`Prop_Slicing`, lines 6954–6975, with `Lem_almost_eucl_slice_loc`. For an entropy budget `A`,
a potential cutoff `G` and an energy bound `L` there are a tolerance `ε₀` and a constant
`Cosc` such that for `ε ≤ ε₀`, on late normalized rows, on a regular fiber of energy `≤ L`:
if `x` has potential `≤ G`, `h ≤ min(1/10, r_Rm(x))` and the passing data at scale `h`, then
`e^{-f/4}` oscillates by at most `Cosc h^{1/4}` on the intrinsic `h/10`-ball of `x`.

Why true: with `y' = B(y - y(x))` strong `(k, ε, h)`-splitting and `r_Rm ≥ h`,
`Lem_almost_eucl_slice_loc` (`ε ≤ ε̄(A, G)`, the entropy at `x` bounded through `f(x) ≤ G`)
makes `B^Σ(x, .9h)` (the same as for `y'`, as `det B ≠ 0`) a disk with principal curvatures
`≤ 10⁻³ h⁻¹` and injectivity radius `≥ c h`. On it `∫ |∇ e^{-f/4}|⁴ ≤ C(τ) E ≤ C L`, and the
two-dimensional Morrey inequality with `p = 4` gives oscillation `≤ C L^{1/4} h^{1/2}`
`≤ C L^{1/4} h^{1/4}`. The energy carries no Jacobian factor, so neither `|B|` nor `det B`
needs a bound.

Size: 600–1000 lines (dimension four: `SliceChart*`, `SelectedFiberSlice*`, ~5k lines, with
Fin 4 charts and the attained-area route). -/
def SplitFiberOscillationStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ A G L : ℝ,
  ∃ ε₀ Cosc : ℝ, ε₀ ∈ Ioc (0 : ℝ) (1 / 4) ∧ 0 ≤ Cosc ∧
  ∀ ε ∈ Ioc (0 : ℝ) ε₀,
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ᶠ i in atTop, ∀ t ∈ Ioo (-2 : ℝ) (-1), ∀ a : Fin (n - 2) → ℝ,
    RegularSplitFiber (X i) (y i) t a →
    splitFiberEnergyGen (X i) (y i) t a ≤ ENNReal.ofReal L →
    ∀ x ∈ splitFiber (y i) t a, ∀ x' ∈ splitFiber (y i) t a, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
    h ≤ (curvatureRadius (X i).data.S x t).toReal →
    kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x ≤ G →
    SplitPassingAtScaleGen (X i) (y i) t x ε h →
    subsetPathEDist ((X i).data.S.base.metric t) (splitFiber (y i) t a) x x' <
      ENNReal.ofReal (h / 10) →
    |Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
        (X i).data.basepoint x / 4) -
      Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
        (X i).data.basepoint x' / 4)| ≤ Cosc * h ^ (1 / 4 : ℝ)

/-! ## Assembly -/

/-- Passing data at a smaller tolerance gives passing data at a larger one (`< 1`). -/
theorem SplitPassingAtScaleGen.mono {k : ℕ} {X : ClosedUnitRicciSource.{u} E}
    {y : Fin k → ℝ → X.data.M → ℝ} {t : ℝ} {x : X.data.M} {ε ε' h : ℝ}
    (hp : SplitPassingAtScaleGen X y t x ε h) (hε : 0 < ε) (hεε : ε ≤ ε') (hε1 : ε' < 1) :
    SplitPassingAtScaleGen X y t x ε' h := by
  obtain ⟨B, hB, hsplit, hstatic⟩ := hp
  exact ⟨B, hB, hsplit.mono hε hεε, hstatic.mono hεε hε1⟩

/-- **The good-fiber selection in dimension `n` over its four children.** The energy bound
comes first (1b), then per cutoff `m` the oscillation tolerance and constant (1d), the
stopping ceiling at the smaller of the two tolerances (1c), and the stopping parameters
below that ceiling (1a); the selector is applied to the stopping tests. -/
theorem splitFiberGoodSelectionGen_of_children {n : ℕ}
    (h1a : SplitFiberStoppingTestStatementGen.{u} E n)
    (h1b : SplitFiberSelectorStatementGen.{u} E n)
    (h1c : SplitFiberPassingPointStatementGen.{u} E n)
    (h1d : SplitFiberOscillationStatementGen.{u} E n) :
    SplitFiberGoodSelectionStatementGen.{u} E n := by
  intro hdim hn A X δ y hrows εc hεc
  obtain ⟨L, -, hsel⟩ := h1b hdim hn A
  choose ε₀ Cosc hε₀ hCosc hosc using fun m : ℕ => h1d hdim hn A (m : ℝ) L
  set ε' : ℕ → ℝ := fun m => min (εc m) (ε₀ m) with hε'def
  have hε' : ∀ m, ε' m ∈ Ioc (0 : ℝ) (1 / 4) := fun m =>
    ⟨lt_min (hεc m).1 (hε₀ m).1, (min_le_left _ _).trans (hεc m).2⟩
  choose σbar hσbar hpass using fun m : ℕ => h1c hdim hn A (m : ℝ) (ε' m) (hε' m)
  choose σ rmin hσ hrmin hbad using fun m : ℕ => h1a hdim hn A m (σbar m) (hσbar m)
  obtain ⟨t, a, ht, ha, hreg, hen, hP⟩ := hsel X δ y hrows
    (fun i m t x => splitStoppingTestGen (X i) (y i) (σ m) (rmin m) t x)
    (fun m => hbad m X δ y hrows)
  refine ⟨t, a, ht, ha, hreg, fun m => ⟨Cosc m, hCosc m, ?_⟩⟩
  have hε'pos : 0 < ε' m := (hε' m).1
  have hε'le : ε' m ≤ εc m := min_le_left _ _
  have hεc1 : εc m < 1 := (hεc m).2.trans_lt (by norm_num)
  filter_upwards [hP m, hpass m (σ m) (hσ m) (rmin m) (hrmin m) X δ y hrows,
    hosc m (ε' m) ⟨hε'pos, min_le_right _ _⟩ X δ y hrows] with i hPi hpi hoi
  have hgood : ∀ x ∈ splitFiber (y i) (t i) (a i),
      kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
        (X i).data.basepoint x ≤ (m : ℝ) →
      ∀ h ∈ Ioc (0 : ℝ) (1 / 10), SplitPassingAtScaleGen (X i) (y i) (t i) x (ε' m) h :=
    fun x hx hf => hpi (t i) (Ioo_subset_Icc_self (ht i)) x hf (hPi x hx hf)
  refine ⟨fun x hx hf h hh => ?_, fun x hx x' hx' h hh hhr hf hd => ?_⟩
  · exact (hgood x hx hf h hh).mono hε'pos hε'le hεc1
  · exact hoi (t i) (ht i) (a i) (hreg i) (hen i) x hx x' hx' h hh hhr hf
      (hgood x hx hf h hh) hd

end RicciFlow.Bamler.Structure
