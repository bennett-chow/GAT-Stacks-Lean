/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenSplit
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenPrefixDrop
import RicciFlow.Bamler.Structure.BadCenterChargeRows
import RicciFlow.Bamler.Structure.OriginalSlicingChargeMeasure

/-! # The stopping test has vanishing projected failures, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`: the stopping
radius (line 6766), `Cl_splitting_x_pp` and the Vitali/charge estimate `eq_phi_S_small`
(lines 6903–6940), with `Lem_R_omega_n2_omega` (line 6575).

This file proves the frozen child (1a) `SplitFiberStoppingTestStatementGen E n` of
`Prop173FloorSelectionGenSplit` (`splitFiberStoppingTestGen_of_children`) over two named
children, porting the dimension-four assembly `exists_stopping_test_projected_bad_tendsto_zero`
(`BadCenterChargeTendsto`) from `Fin 2` to `k = n - 2` coordinates:

* `SplitStoppingChargeMassStatementGen` (`Lem_R_omega_n2_omega`): the regularized charge
  measure `splitStoppingChargeMeasureGen` of an original row is finite, with total mass at most
  `Mb(δ, β)`, where `Mb` is continuous and `Mb(0, 0) = 0` (dimension four:
  `original_slicing_charge_measure_finite_and_le`);
* `SplitStoppingChargedStopStatementGen` (`Cl_splitting_x_pp` at the stop): every failing point
  of potential `≤ m` has a stopping radius `ρ > 0` such that, for every regularization
  `β ≤ βc ρ²` with mass `≤ mstar`, a parabolic ball of radius `R ≤ Rmax` at the point has
  positive charge and the image of the five-fold ball under `φ = (t, y)` is at most `K` times
  that charge (dimension four: `originalStoppingPairEndpoint` followed by
  `chargedRadiusAtStopStatement`).

## The charge for `k` coordinates

With `u_{l,b} = (|ω_l|² + b²)^{1/2}` (`splitPrefixRegularizedJacobianGen`) and the Hessian
majorants `W_l` (`splitHessianSummandGen`), the density on the macroscopic band
`[-4, -1/2]` is `|R| u_{k,b} + Σ_l (8 W_l - □ u_{l,b})`. Each summand is nonnegative
(`abs_regularizedPrefixJacobianGen_heat_le`), and its integral against the conjugate kernel of
`(x, t)` on a stopping window dominates `splitStoppingCostGen` up to `O(b)`: the scalar term
because `|ω_k| ≤ u_{k,b}`, the Hessian term because `4 W_l ≤ 8 W_l`, and the drops because
`∫∫ □ u_{l,b}` is the endpoint difference (`splitPrefixRegularized_window_gen`). As in dimension
four (`ClosedUnitRicciSource.slicingChargeMeasure`) the density is cut off in time by
`macroJacobianTimeCutoff`, weighted by `e^{α f}`, and integrated against the conjugate kernel of
the basepoint at time `0`.

## The assembly

The parameters are fixed first: `α` below both thresholds, `Mb` from the mass child, then
`σ, rmin, K, Rmax, mstar, βc` from the stop child. On a late row `Mb(δ_i, 0) < mstar`, so for
small `β` the mass is `≤ mstar`. The failing points are sorted by the size of their stopping
radius, `ρ ≥ 1/(j+1)`; on each class charged Vitali (`measure_image_le_of_actual_kernel…`)
bounds the projected measure by `K Mb(δ_i, β)` for every small `β`, hence by `K Mb(δ_i, 0)`;
the classes increase to the failing set. Finally `K Mb(δ_i, 0) → 0`.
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

/-! ## The charge -/

/-- The `k`-coordinate slicing charge density at regularization `b`:
`|R| u_{k,b} + Σ_l (8 W_l - □ u_{l,b})`, with `□` taken within the macroscopic band
`[-4, -1/2]`. -/
def splitStoppingChargeDensityGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (b t : ℝ) (x : X.data.M) : ℝ :=
  |metricScalarAt (X.data.S.base.metric t) x| *
      splitPrefixRegularizedJacobianGen X y (Fin.last k) b t x +
    ∑ l : Fin (k + 1), (8 * splitHessianSummandGen X y l t x -
      (derivWithin (fun r => splitPrefixRegularizedJacobianGen X y l b r x)
          (Icc (-4 : ℝ) (-1 / 2)) t -
        sliceLaplacian X.data.S.base.metric t (splitPrefixRegularizedJacobianGen X y l b t) x))

/-- The `k`-coordinate slicing charge measure of an original row, in spatial-time order: the
time-cutoff density `χ(t) Q_b(t, x) e^{α f(t, x)}` against the conjugate kernel of the
basepoint at time `0`, on the band `[-4, -1/2]` (as `ClosedUnitRicciSource.slicingChargeMeasure`
in dimension four). -/
def ClosedUnitRicciSource.splitStoppingChargeMeasureGen {k : ℕ}
    (X : ClosedUnitRicciSource.{u} E) (y : Fin k → ℝ → X.data.M → ℝ) (α β : ℝ) :
    Measure (X.data.M × ℝ) :=
  conjugateSpacetimeChargeMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint
    (-4) (-1 / 2) (fun t x => macroJacobianTimeCutoff t *
      splitStoppingChargeDensityGen X y β t x *
      Real.exp (α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x))

/-- One original row with tolerance `δ` and `k` strong coordinates: the single-row content of
`NormalizedSplitRowsGen`. -/
def SplitStoppingRowGen {k : ℕ} (A : ℝ) (X : ClosedUnitRicciSource.{u} E) (δ : ℝ)
    (y : Fin k → ℝ → X.data.M → ℝ) : Prop :=
  X.time = 0 ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧ X.kernelStart ≤ splittingStart 0 δ 1 ∧
    Icc X.kernelStart 0 ⊆ X.domain.regular ∧ -A ≤ X.entropy ∧
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y ∧
    IsAlmostSelfsimilar X.data.S X.kernel 0 δ 1 X.data.basepoint ∧ X.almostStatic δ

theorem NormalizedSplitRowsGen.stoppingRow {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (h : NormalizedSplitRowsGen k A X δ y) (i : ℕ) :
    SplitStoppingRowGen A (X i) (δ i) (y i) :=
  ⟨h.time_eq i, h.tolerance_pos i, h.tolerance_le i, h.kernel_start i, h.regular i,
    h.entropy i, h.split i, h.selfsimilar i, h.static i⟩

/-! ## The two children -/

/-- **Child (mass), `Lem_R_omega_n2_omega`.** For an entropy budget `A` there is a weight
threshold `α₀ > 0` such that for every `α ∈ (0, α₀]` there are a continuous mass budget
`Mb(δ, β)` with `Mb(0, 0) = 0` and a row threshold `δ₀`: on every original row with tolerance
`δ ≤ δ₀`, for every `β > 0`, the charge measure is finite with total mass `≤ Mb(δ, β)`.

Why true: as `original_slicing_charge_measure_finite_and_le` in dimension four. The density is
continuous on the compact band (the coordinates are smooth there) and nonnegative
(`abs_regularizedPrefixJacobianGen_heat_le`), so the measure is finite. Its mass is the
cut-off space-time integral against `dν_{0,p}` weighted by `e^{α f}`: the scalar term is
`≤ ‖R‖_{L²} ‖u_{k,b}‖_{L²}` with `∫∫ R² ≤ Ψ(δ)` from staticity and `u_{k,b} ≤ Π|∇y_i| + b`
bounded in `L²` by `Prop_properties_splitting_map`; `∫∫ W_l ≤ Ψ(δ)` by the Hessian estimate
of the proof of `Lem_R_omega_n2_omega`; and `-∫∫ χ □ u_{l,b}` is, after integrating by parts in
time against the cutoff, `∫∫ χ' u_{l,b} ≤ Ψ(δ) + C b` because `∫ u_{l,b} dν_t` is within
`Ψ(δ) + b` of `1` on the band. The weight `e^{α f}` costs a factor `C(A)` by Hölder and the
Gaussian bounds for `α` small, which fixes `α₀` (`1/30720` in dimension four).

Size: 400–700 lines (dimension four: `OriginalSlicingChargeBound`, `OriginalSlicingChargeMeasure`,
~430 lines, with the two prefix charges written out). -/
def SplitStoppingChargeMassStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ A : ℝ, ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Ioc (0 : ℝ) α₀,
  ∃ Mb : ℝ → ℝ → ℝ, Continuous (fun z : ℝ × ℝ => Mb z.1 z.2) ∧ Mb 0 0 = 0 ∧
  ∃ δ₀ : ℝ, 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    SplitStoppingRowGen A X δ y → δ ≤ δ₀ → ∀ β : ℝ, 0 < β →
    IsFiniteMeasure (X.splitStoppingChargeMeasureGen y α β) ∧
      X.splitStoppingChargeMeasureGen y α β univ ≤ ENNReal.ofReal (Mb δ β)

/-- **Child (charged stop), `Cl_splitting_x_pp`.** For an entropy budget `A`, an integer
potential cutoff `m` and a ceiling `σbar > 0` there is a weight threshold `α₀ > 0` such that
for every `α ∈ (0, α₀]` there are a stopping parameter `σ ∈ (0, σbar]`, a range
`rmin ∈ (0, 1/10]`, constants `K, Rmax > 0`, a mass threshold `mstar > 0`, a regularization
slope `βc > 0` and a row threshold `δ₀ > 0` such that on every original row with tolerance
`δ ≤ δ₀`, every point `(q, t)`, `t ∈ (-2, -1)`, of potential `≤ m` that fails the stopping
test has a radius `ρ > 0` with: for every `β ∈ (0, βc ρ²]` such that the charge has mass
`≤ mstar`, some `R ∈ (0, Rmax]` with `t - 25R²` in the kernel range gives the ball
`P(q, t; R)` positive charge and `|φ(P(q, t; 5R))| ≤ K · charge(P(q, t; R))`, `φ = (t, y)`.

Why true: as dimension four, `originalStoppingPairEndpoint` followed by
`chargedRadiusAtStopStatement`, whose `β`-condition `2β ≤ σ(1-η)ρ^{2η}/800` follows from
`β ≤ βc ρ²` with `βc = σ(1-η)/1600` and `ρ ≤ 1`. A failing point has a positive stopping
radius `ρ < rmin` at which the defect vanishes, with strict passage above it. The
Transformation Theorem for `k` coordinates (`splitStoppingGramImprovementGen_of_step`) gives a
lower triangular normalizer `Aρ` with the transformed prefix lower bounds
`ρ²/4 ≤ det(Aρ|_l) ∫∫ |ω_l|` and the strong branch above `ρ`. `Cl_splitting_x_pp` bounds
`|φ(P(q, t; 10ζρ))| ≤ C ρ^{n+2} ... ≤ C r^{k+2} (det Aρ)⁻¹`, and the vanishing defect makes
the cost, dominated by the charge integral against the kernel of `(q, t)` up to `O(β)`, at
least `(σ/ρ²) min_l ∫∫ |ω_l| ≥ σ/(4 det Aρ)`; the kernel of `(q, t)` is compared with
`e^{α f} dν_{0,p}` on the ball (potential `≤ m`), which fixes `α₀`, `K` and `mstar`. Nothing
uses `k = 2` except the number of prefixes.

Size: 1500–2500 lines (dimension four: `OriginalStoppingPairEndpoint*` and the
`BadCenterCharge*` radius chain, ~3k lines over `Fin 2`, much of the endpoint now available
for `k` coordinates in `Prop173FloorSelectionGenGramImprovement`). -/
def SplitStoppingChargedStopStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ (A : ℝ) (m : ℕ) (σbar : ℝ), 0 < σbar →
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Ioc (0 : ℝ) α₀,
  ∃ σ rmin : ℝ, σ ∈ Ioc (0 : ℝ) σbar ∧ rmin ∈ Ioc (0 : ℝ) (1 / 10) ∧
  ∃ (K Rmax : ℝ≥0) (mstar βc δ₀ : ℝ), 0 < Rmax ∧ 0 < mstar ∧ 0 < βc ∧ 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    SplitStoppingRowGen A X δ y → δ ≤ δ₀ →
    ∀ t ∈ Ioo (-2 : ℝ) (-1), ∀ q : X.data.M,
    kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ (m : ℝ) →
    ¬ splitStoppingTestGen X y σ rmin t q →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ β ∈ Ioc (0 : ℝ) (βc * ρ ^ 2),
      X.splitStoppingChargeMeasureGen y α β univ ≤ ENNReal.ofReal mstar →
      ∃ R : ℝ≥0, 0 < R ∧ R ≤ Rmax ∧ X.kernelStart ≤ t - ((5 * R) ^ 2 : ℝ≥0) ∧
        0 < X.splitStoppingChargeMeasureGen y α β (kernelParabolicBall X.isKernel (q, t) R) ∧
        volume ((fun z : X.data.M × ℝ => (z.2, fun j => y j z.2 z.1)) ''
            kernelParabolicBall X.isKernel (q, t) (5 * R)) ≤
          (K : ℝ≥0∞) *
            X.splitStoppingChargeMeasureGen y α β (kernelParabolicBall X.isKernel (q, t) R)

/-! ## Charged Vitali for a general parameter space -/

/-- Charged Vitali with pointwise chosen radii on an actual closed row, for any target
measure (`ClosedUnitRicciSource.volume_image_le_of_charged_centers` with `ν` general). -/
private theorem volume_image_le_of_charged_centers_gen (X : ClosedUnitRicciSource.{u} E)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (μ : Measure (X.data.M × ℝ)) [IsFiniteMeasure μ]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (Φ : X.data.M × ℝ → Y) (S : Set (X.data.M × ℝ)) (Rmax K : ℝ≥0)
    (hcenter : ∀ x ∈ S, ∃ R : ℝ≥0, 0 < R ∧ R ≤ Rmax ∧ x.2 ≤ X.time ∧
      X.kernelStart ≤ x.2 - ((5 * R) ^ 2 : ℝ≥0) ∧
      0 < μ (kernelParabolicBall X.isKernel x R) ∧
      ν (Φ '' kernelParabolicBall X.isKernel x (5 * R)) ≤
        (K : ℝ≥0∞) * μ (kernelParabolicBall X.isKernel x R)) :
    ν (Φ '' S) ≤ (K : ℝ≥0∞) * μ univ := by
  classical
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo X.kernelStart X.time,
      ∀ (x : X.data.M) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric r) x v v ≤
        deriv (fun u => (X.data.S.base.metric u).inner x v v) r := by
    intro r hr x v
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hJ (Ioo_subset_Icc_self hr)⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  choose! r hr using hcenter
  exact measure_image_le_of_actual_kernelParabolicBall_charges X.isKernel hg hSR μ
    ν Φ S r Rmax K
    (fun x hx => (hr x hx).1) (fun x hx => (hr x hx).2.1) (fun x hx => (hr x hx).2.2.1)
    (fun x hx => (hr x hx).2.2.2.1) (fun x hx => (hr x hx).2.2.2.2.1)
    (fun x hx => (hr x hx).2.2.2.2.2)

/-- Union over the stopping classes `ρ ≥ 1/(j+1)` and removal of the regularization: if every
point of `S` has a radius `ρ > 0` such that for every `β ∈ (0, min βstar (βc ρ²)]` a charged
ball exists for `μ β`, the image is bounded by the mass budget at `β = 0`. -/
private theorem volume_image_le_of_stop_charges_gen (X : ClosedUnitRicciSource.{u} E)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (μ : ℝ → Measure (X.data.M × ℝ)) [∀ β, IsFiniteMeasure (μ β)]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (Φ : X.data.M × ℝ → Y) (S : Set (X.data.M × ℝ)) (Rmax K : ℝ≥0)
    (Mb : ℝ → ℝ) (hMb : ContinuousWithinAt Mb (Ioi 0) 0)
    {βstar βc : ℝ} (hβstar : 0 < βstar) (hβc : 0 < βc)
    (hS : ∀ w ∈ S, ∃ ρ : ℝ, 0 < ρ ∧ ∀ β ∈ Ioc (0 : ℝ) (min βstar (βc * ρ ^ 2)),
      ∃ R : ℝ≥0, 0 < R ∧ R ≤ Rmax ∧ w.2 ≤ X.time ∧
        X.kernelStart ≤ w.2 - ((5 * R) ^ 2 : ℝ≥0) ∧
        0 < μ β (kernelParabolicBall X.isKernel w R) ∧
        ν (Φ '' kernelParabolicBall X.isKernel w (5 * R)) ≤
          (K : ℝ≥0∞) * μ β (kernelParabolicBall X.isKernel w R))
    (hmass : ∀ β ∈ Ioc (0 : ℝ) βstar, μ β univ ≤ ENNReal.ofReal (Mb β)) :
    ν (Φ '' S) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (Mb 0) := by
  classical
  let bk : ℕ → ℝ := fun j => min βstar (βc * (1 / ((j : ℝ) + 1)) ^ 2)
  let Sk : ℕ → Set (X.data.M × ℝ) := fun j =>
    {w | w ∈ S ∧ ∀ β ∈ Ioc (0 : ℝ) (bk j),
      ∃ R : ℝ≥0, 0 < R ∧ R ≤ Rmax ∧ w.2 ≤ X.time ∧
        X.kernelStart ≤ w.2 - ((5 * R) ^ 2 : ℝ≥0) ∧
        0 < μ β (kernelParabolicBall X.isKernel w R) ∧
        ν (Φ '' kernelParabolicBall X.isKernel w (5 * R)) ≤
          (K : ℝ≥0∞) * μ β (kernelParabolicBall X.isKernel w R)}
  have hbk_anti : Antitone bk := by
    intro j l hjl
    have h1 : (j : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hjl
    have h2 : 1 / ((l : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h1
    have h3 : (1 / ((l : ℝ) + 1)) ^ 2 ≤ (1 / ((j : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left h3 hβc.le)
  have hmono : Monotone Sk := by
    intro j l hjl w hw
    exact ⟨hw.1, fun β hβ => hw.2 β ⟨hβ.1, hβ.2.trans (hbk_anti hjl)⟩⟩
  have htend : Tendsto (fun β => (K : ℝ≥0∞) * ENNReal.ofReal (Mb β)) (𝓝[>] (0 : ℝ))
      (𝓝 ((K : ℝ≥0∞) * ENNReal.ofReal (Mb 0))) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hMb.tendsto) (Or.inr ENNReal.coe_ne_top)
  have hk (j : ℕ) : ν (Φ '' Sk j) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (Mb 0) := by
    refine ge_of_tendsto htend ?_
    have hpos : 0 < bk j := lt_min hβstar (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hpos] with β hβ
    have hβI : β ∈ Ioc (0 : ℝ) (bk j) := ⟨hβ.1, hβ.2.le⟩
    have hvit := volume_image_le_of_charged_centers_gen X hJ (μ β) ν Φ (Sk j) Rmax K
      (fun w hw => hw.2 β hβI)
    exact hvit.trans (mul_le_mul_right
      (hmass β ⟨hβ.1, hβ.2.le.trans (min_le_left _ _)⟩) _)
  obtain ⟨B, -, hBsub, hBle⟩ :=
    exists_measurable_hull_of_monotone_image_bounds ν Φ Sk hmono _ hk
  have hcover : S ⊆ ⋃ j, Sk j := by
    intro w hw
    obtain ⟨ρ, hρ, hG⟩ := hS w hw
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hρ
    refine mem_iUnion.mpr ⟨j, hw, fun β hβ => hG β ⟨hβ.1, hβ.2.trans ?_⟩⟩
    refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ hβc.le)
    exact pow_le_pow_left₀ (by positivity) hj.le 2
  exact (measure_mono ((image_mono hcover).trans hBsub)).trans hBle

/-! ## One row -/

/-- **One row.** On an original row whose charge has mass `≤ Mb β`, with `Mb` continuous and
`Mb 0 < mstar`, if every failing point has a charged stop, the projected failures have measure
at most `K Mb 0`. -/
private theorem splitStopping_row_bound {k : ℕ} (A α σ rmin mstar βc δ : ℝ) (m : ℕ)
    (K Rmax : ℝ≥0) (X : ClosedUnitRicciSource.{u} E) (y : Fin k → ℝ → X.data.M → ℝ)
    (hrow : SplitStoppingRowGen A X δ y) (Mb : ℝ → ℝ) (hMbc : Continuous Mb)
    (hfin : ∀ β : ℝ, 0 < β → IsFiniteMeasure (X.splitStoppingChargeMeasureGen y α β) ∧
      X.splitStoppingChargeMeasureGen y α β univ ≤ ENNReal.ofReal (Mb β))
    (hβc : 0 < βc) (hM : Mb 0 < mstar)
    (hC : ∀ t ∈ Ioo (-2 : ℝ) (-1), ∀ q : X.data.M,
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ (m : ℝ) →
      ¬ splitStoppingTestGen X y σ rmin t q →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ β ∈ Ioc (0 : ℝ) (βc * ρ ^ 2),
        X.splitStoppingChargeMeasureGen y α β univ ≤ ENNReal.ofReal mstar →
        ∃ R : ℝ≥0, 0 < R ∧ R ≤ Rmax ∧ X.kernelStart ≤ t - ((5 * R) ^ 2 : ℝ≥0) ∧
          0 < X.splitStoppingChargeMeasureGen y α β (kernelParabolicBall X.isKernel (q, t) R) ∧
          volume ((fun z : X.data.M × ℝ => (z.2, fun j => y j z.2 z.1)) ''
              kernelParabolicBall X.isKernel (q, t) (5 * R)) ≤
            (K : ℝ≥0∞) *
              X.splitStoppingChargeMeasureGen y α β (kernelParabolicBall X.isKernel (q, t) R)) :
    volume (splitProjectedBadSetGen X y (fun t x => splitStoppingTestGen X y σ rmin t x) m) ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (Mb 0) := by
  classical
  obtain ⟨htime, -, -, -, hJ, -⟩ := hrow
  let μ : ℝ → Measure (X.data.M × ℝ) := fun β =>
    X.splitStoppingChargeMeasureGen y α (if 0 < β then β else 1)
  have hμβ (β : ℝ) (hβ : 0 < β) : μ β = X.splitStoppingChargeMeasureGen y α β := by
    simp only [μ, hβ, ↓reduceIte]
  have hfinμ : ∀ β, IsFiniteMeasure (μ β) := fun β => by
    by_cases hβ : 0 < β
    · rw [hμβ β hβ]; exact (hfin β hβ).1
    · have h1 : μ β = X.splitStoppingChargeMeasureGen y α 1 := by
        simp only [μ, hβ, ↓reduceIte]
      rw [h1]; exact (hfin 1 one_pos).1
  obtain ⟨βstar, hβstar, hβstarM⟩ : ∃ βstar : ℝ, 0 < βstar ∧
      ∀ β ∈ Ioc (0 : ℝ) βstar, Mb β ≤ mstar := by
    have hev' : ∀ᶠ β in 𝓝 (0 : ℝ), Mb β < mstar :=
      hMbc.continuousAt.eventually (gt_mem_nhds hM)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev'
    refine ⟨ε / 2, by positivity, fun β hβ => (hball ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hβ.1]
    linarith only [hβ.2, hε]
  have hJ' : Icc X.kernelStart X.time ⊆ X.domain.regular := by rw [htime]; exact hJ
  unfold splitProjectedBadSetGen
  refine volume_image_le_of_stop_charges_gen X hJ' μ volume _ _ Rmax K Mb
    hMbc.continuousWithinAt hβstar hβc ?_ ?_
  · rintro ⟨q, t⟩ ⟨ht, -, hpot, hfail⟩
    obtain ⟨ρ, hρ, hG⟩ := hC t ht q hpot hfail
    refine ⟨ρ, hρ, fun β hβ => ?_⟩
    have hβ0 : 0 < β := hβ.1
    have hmassβ : X.splitStoppingChargeMeasureGen y α β univ ≤ ENNReal.ofReal mstar :=
      (hfin β hβ0).2.trans (ENNReal.ofReal_le_ofReal
        (hβstarM β ⟨hβ0, hβ.2.trans (min_le_left _ _)⟩))
    obtain ⟨R, hR0, hRle, hadm, hpos, hbox⟩ :=
      hG β ⟨hβ0, hβ.2.trans (min_le_right _ _)⟩ hmassβ
    refine ⟨R, hR0, hRle, ?_, hadm, ?_, ?_⟩
    · change t ≤ X.time
      rw [htime]; linarith only [ht.2]
    · rw [hμβ β hβ0]; exact hpos
    · rw [hμβ β hβ0]; exact hbox
  · intro β hβ
    rw [hμβ β hβ.1]
    exact (hfin β hβ.1).2

/-! ## The assembly -/

/-- **Child (1a) over the mass and charged-stop children.** The projected failures of the
`k`-coordinate stopping test have measure tending to zero along normalized rows. -/
theorem splitFiberStoppingTestGen_of_children {n : ℕ}
    (hmass : SplitStoppingChargeMassStatementGen.{u} E n)
    (hstop : SplitStoppingChargedStopStatementGen.{u} E n) :
    SplitFiberStoppingTestStatementGen.{u} E n := by
  intro hdim hn A m σbar hσbar
  obtain ⟨α₀, hα₀, hM⟩ := hmass hdim hn A
  obtain ⟨α₁, hα₁, hC⟩ := hstop hdim hn A m σbar hσbar
  have hα : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  obtain ⟨Mb, hMbc, hMb0, δ₀, hδ₀, hM2⟩ := hM (min α₀ α₁) ⟨hα, min_le_left _ _⟩
  obtain ⟨σ, rmin, hσ, hrmin, K, Rmax, mstar, βc, δ₁, -, hmstar, hβc, hδ₁, hC2⟩ :=
    hC (min α₀ α₁) ⟨hα, min_le_right _ _⟩
  refine ⟨σ, rmin, hσ, hrmin, ?_⟩
  intro X δ y hrows
  have hMbt : Tendsto (fun i => Mb (δ i) 0) atTop (𝓝 0) := by
    have h := (hMbc.tendsto ((0 : ℝ), (0 : ℝ))).comp
      (hrows.tolerance_tendsto.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ))))
    simpa only [Function.comp_def, hMb0] using h
  have hupper : Tendsto (fun i => (K : ℝ≥0∞) * ENNReal.ofReal (Mb (δ i) 0)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hMbt)
      (Or.inr ENNReal.coe_ne_top) (a := (K : ℝ≥0∞))
    simpa only [ENNReal.ofReal_zero, mul_zero] using h
  have hev : ∀ᶠ i in atTop, δ i ≤ δ₀ ∧ δ i ≤ δ₁ ∧ Mb (δ i) 0 < mstar := by
    have h1 := hrows.tolerance_tendsto.eventually (gt_mem_nhds hδ₀)
    have h2 := hrows.tolerance_tendsto.eventually (gt_mem_nhds hδ₁)
    have h3 := hMbt.eventually (gt_mem_nhds hmstar)
    filter_upwards [h1, h2, h3] with i a b c
    exact ⟨a.le, b.le, c⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with i ⟨h0, h1, h2⟩
  have hrow := hrows.stoppingRow i
  have hcont : Continuous (fun β => Mb (δ i) β) :=
    hMbc.comp (continuous_const.prodMk continuous_id)
  exact splitStopping_row_bound A (min α₀ α₁) σ rmin mstar βc (δ i) m K Rmax (X i) (y i) hrow
    (fun β => Mb (δ i) β) hcont (fun β hβ => hM2 (X i) (δ i) (y i) hrow h0 β hβ) hβc h2
    (hC2 (X i) (δ i) (y i) hrow h1)

end RicciFlow.Bamler.Structure
