/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramImprovement

/-! # Children of the prefix Gram step for `k = n - 2` coordinates

Bamler III, arXiv:2009.03243v2, `Lem_transformation_estimates`, induction step of
`Prop_Transformation_Theorem`. The step `SplitPrefixGramStepStatementGen` (the prefix
`l → l + 1`) is proved in `Prop173FloorSelectionGenGramStep` over three named children:

* `SplitPrefixBandHeatErrorStatementGen`: the band heat discrepancy of `|ω_m|` is at most the
  band length times the `k`-coordinate stopping cost;
* `SplitPrefixBranchBoundsStatementGen`: on the `η`-strong branch of the prefix of length
  `l + 1`, the old-slice energies of the bottom normalized coordinates and the normalized
  Jacobian mass at the outer radius;
* `SplitPrefixCalibrationStatementGen`: the `l`-row unit band recalibration (the `l`-row form
  of `one_coordinate_calibrated_subband_gram_error_le`).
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

section Unit
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- **Child (the `l`-row unit recalibration).** At unit scale, let `w` be a `κ`-strong
`(l, κ, 1)`-splitting map at the pole `(p, 0)` and let `y = A w` for an arbitrary constant
`l × l` matrix `A`, with `η`-band averaged gradient Gram of `y` equal to `1`. Then on every
wider band `[-(θ⁻¹), -θ]`, `κ ≤ θ ≤ η`, all gradient Gram errors of `y` are at most `ε`,
once `κ` is small in terms of `l, η, θ, ε`.

Why true: write `Gʷ` for the gradient Gram of `w` and `E := (η⁻¹ - η)⁻¹ ∫∫_η (Gʷ - 1)`;
`|E_ab| ≤ κ / (η⁻¹ - η)` since the `η`-band lies in the `κ`-band. The normalization reads
`A (1 + E) Aᵀ = 1`, so for each row `|A_i|² (1 - l |E|_∞) ≤ 1`, hence `|A_i|² ≤ 2` and
`|(A Aᵀ)_ij - δ_ij| ≤ 2 l |E|_∞` for `κ` small. Pointwise
`Gʸ - 1 = A (Gʷ - 1) Aᵀ + (A Aᵀ - 1)`, so
`∫∫_θ |Gʸ_ij - δ_ij| ≤ 2 l κ + 2 l |E|_∞ (θ⁻¹ - θ) → 0` as `κ → 0` (the `θ`-band lies in the
`κ`-band). No triangularity of `A` is needed. For `l = 1` this is
`one_coordinate_calibrated_subband_gram_error_le`.

Size: 200–300 lines (finite sums of band integrals and the row bound above). -/
def SplitPrefixCalibrationStatementGen : Prop :=
  ∀ l : ℕ, ∀ η : ℝ, η ∈ Ioo (0 : ℝ) (1 / 10) → ∀ θ : ℝ, 0 < θ → θ ≤ η →
  ∀ ε : ℝ, 0 < ε → ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ θ ∧
  ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ →
  ∀ (E : Type uE) (H : Type uE) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless],
  ∀ (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M),
  IsEvolvingHeatKernel g (-(κ⁻¹)) 0 K → MetricFamilyLocallySmoothOn g (-(κ⁻¹)) 0 →
  ∀ (p : M) (w : Fin l → ℝ → M → ℝ), IsStrongSplittingMap g K 0 κ 1 p w →
  ∀ (A : Matrix (Fin l) (Fin l) ℝ) (y : Fin l → ℝ → M → ℝ),
  (∀ i t, y i t = ∑ j, A i j • w j t) →
  (∀ i j, ((η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
      (g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
      ∂conjugateKernelMeasure g K 0 p t) = if i = j then 1 else 0) →
  ∀ i j, (∫ t in (-(θ⁻¹))..(-θ), ∫ x,
    |(g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
      (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K 0 p t) ≤ ε

end Unit

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **Child (band heat error of a prefix Jacobian by the stopping cost).** On an original row
with tolerance `δ ≤ 1/512`, for the conjugate kernel based at `(q, t)`, `t ∈ [-2, -1]`, every
prefix length `m = 0, …, k` (`k = n - 2`) and times `-4 ≤ s ≤ c ≤ d ≤ e < t`: the heat
discrepancy of `|ω_m|` (`splitPrefixJacobianGen`) on the band `[c, d]`, evolved from `s`, is at
most `(d - c)` times the `k`-coordinate stopping cost `splitStoppingCostGen` on `[s, e]`.

Why true: the window lies in `[-4, -1/2] ⊆ [-δ⁻¹, -δ]`, where all `y_i` are smooth and caloric
and the row is regular. Put `u_b = (|ω_m|² + b²)^{1/2}`. Duhamel gives
`u_b(v) - P_{s,v} u_b(s) = ∫_s^v P_{τ,v} □u_b(τ) dτ`, so integrating against `ν_v`
(`ν_v P_{τ,v} = ν_τ`) the band discrepancy of `u_b` is at most
`(d - c) ∫_s^e ∫ |□ u_b| dν` (`conjugate_deviation_band_le_length_mul_heat_residual`). Kato and
the wedge formula give `□ u_b ≤ |□ ω_m| ≤ 2 W_m` with `W_m = splitHessianSummandGen`
(`regularized_orderedDifferentialTensor_heat_le_pairSum`, Hadamard, AM–GM), so
`|□ u_b| ≤ 4 W_m - □ u_b` and `∫∫ |□ u_b| ≤ 4 ∫∫ W_m + drop(u_b)`
(`conjugate_integral_heat_residual_eq_sub`). Every other summand of the cost is nonnegative:
the scalar term trivially, and `drop_l + 4 ∫∫ W_l ≥ 0` for every `l`
(`SplitPrefixDropStatementGen`). Finally `0 ≤ u_b - |ω_m| ≤ b`, `P` is positive and
mass-preserving, and `b → 0`.

Size: 400–700 lines over the generic pointwise bound `|□ ω_m| ≤ 2 W_m` (being ported with
`SplitPrefixDropStatementGen`): the smooth regularization of `(det Gram + b²)^{1/2}` for
`l` coordinates, the Duhamel band estimate and the limit `b → 0` (dimension four:
`original_row_stopping_cost_band_heat_error_le` and the `Fin 2` slicing charge windows). -/
def SplitPrefixBandHeatErrorStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
  ∀ δ ∈ Ioc (0 : ℝ) (1 / 512),
  X.kernelStart ≤ splittingStart 0 δ 1 →
  Icc X.kernelStart 0 ⊆ X.domain.regular →
  ∀ (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M,
  ∀ s c d e : ℝ, -4 ≤ s → s ≤ c → c ≤ d → d ≤ e → e < t →
  ∀ m : Fin (n - 2 + 1),
  (∫ v in c..d, ∫ x, |splitPrefixJacobianGen X y m v x -
      kernelEvolution X.data.S.base.metric X.kernel s (splitPrefixJacobianGen X y m s) v x|
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) ≤
    (d - c) * splitStoppingCostGen X y t q s e

/-- **Child (old-slice energy and Jacobian mass on a strong prefix branch).** For the prefix
of length `l + 1 ≤ k` there are `η₁ > 0` and `Cmass > 0` such that for `η ≤ η₁`, at every pole
`(q, t)`, `t ∈ [-2, -1]`, of an original row with tolerance `δ ≤ 1/512`, and radii
`0 < r ≤ R ≤ 1` with the `η`-strong normalized branch of the shifted prefix `z` on `[r, R]`,
the positive lower `η`-normalizer `B` of `z` at `r` satisfies

* (old-slice energy) `∫ |∇ (B z)_i(s)|² dν_s < 10 ((t - s) / r²)^η` for
  `t - R² ≤ s ≤ t - r²` and every row `i`;
* (Jacobian mass) `det B · ∫_{t-R²}^{t-R²/2} ∫ |ω_{l+1}| dν ≤ Cmass (R / r)² R²`.

Why true: (old-slice energy) as `strongBranch_old_slice_energy_lt` (which is stated for at
most two coordinates): put `r' = (t - s)^{1/2} ∈ [r, R]`, `Q` the strong normalizer at `r'`
and `P = B Q⁻¹`; the relative growth
`positiveLowerSplittingGramNormalizer_relative_growth_of_strong_branch` (any `k ≤ n`) gives
`‖P‖² ≤ 2 ((t - s) / r²)^η`. At the age `s = t - r'²` the slice Gram matrix `Gₛ` of the
`η`-strong map `Q z` has operator norm `≤ 1 + C_l η ≤ 4` for `η ≤ η₁(n)`: each unit
combination `a · Q z` is caloric, has band Gram error `≤ l η r'²` and so slice energy
`≤ 1 + l η / (η⁻¹ - 1)` by `IsStrongSplittingMap.gradient_energy_bounds`. Hence the energy of
row `i` of `P (Q z)` is `≤ ‖Gₛ‖ ‖P‖² < 10 ((t - s) / r²)^η`. (Jacobian mass) with `Q` at `R`,
`det B = det P det Q`, `det P ≤ ‖P‖^{l+1} ≤ 2 (R / r)²` for `η (l + 1) ≤ 1`, and
`det Q |ω_{l+1}(y)| = |ω_{l+1}(Q z)| ≤ Π_i |∇ (Q z)_i|` (Hadamard); by Hölder and the
`L^{l+1}` gradient bounds of the `η`-strong map on `[t - R², t - R²/2]`
(`IsStrongSplittingMap.gradient_lp_sq_le_of_time_ratio`, ratio `l + 1 ≤ η⁻¹`), the slice
integral is `≤ 2^{(l+1)/2}`, so the mass is `≤ 2^{(l+1)/2} · 2 (R / r)² · R² / 2`.

Size: 400–600 lines (the operator-norm slice energy bound for `l + 1` coordinates, the
generic old-slice transfer, the Hadamard–Hölder mass bound; dimension four:
`StrongBranchOldSliceEnergy` and `pairJacobianMass`). -/
def SplitPrefixBranchBoundsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n l : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ hl : l + 1 ≤ n - 2,
  ∃ η₁ : ℝ, 0 < η₁ ∧ ∃ Cmass : ℝ, 0 < Cmass ∧
  ∀ η ∈ Ioc (0 : ℝ) η₁,
  ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
  ∀ δ ∈ Ioc (0 : ℝ) (1 / 512),
  X.kernelStart ≤ splittingStart 0 δ 1 →
  Icc X.kernelStart 0 ⊆ X.domain.regular →
  ∀ (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
  X.kernelStart ≤ splittingStart t (η / 4) R →
  (∀ r' ∈ Icc r R,
    gramBranchAtGen X (poleShiftedCoordinates (gramPrefixGen hl y) t q) t q η r') →
  ∀ B : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ,
  IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel t η r q
    (poleShiftedCoordinates (gramPrefixGen hl y) t q)) B →
  (∀ s : ℝ, t - R ^ 2 ≤ s → s ≤ t - r ^ 2 → ∀ i : Fin (l + 1),
    (∫ x, normGradSqFun (X.data.S.base.metric s)
      (splittingLinearAction B (poleShiftedCoordinates (gramPrefixGen hl y) t q) i s) x
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s) <
    10 * ((t - s) / r ^ 2) ^ η) ∧
  Matrix.det B * (∫ v in (t - R ^ 2)..(t - R ^ 2 / 2), ∫ x,
      splitPrefixJacobianGen X y ⟨l + 1, by omega⟩ v x
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) ≤
    Cmass * (R / r) ^ 2 * R ^ 2

end RicciFlow.Bamler.Structure
