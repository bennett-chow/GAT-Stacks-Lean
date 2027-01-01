/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRadialSliceLimit
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartVolume
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingSecondChart
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCompactness
import DifferentialGeometry.Tensor.RSTensor.Algebra.Product

/-! # The almost-cone identities on one slice (`CodimTwoAlmostConeSliceStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5776, identities `eq_q_infty_idenitities`), with `k = n - 1`, read on one slice
convergence at time `-a`. The source proof (lines 5779–5785): `fᵢ → f∞`, `yⁱ → y∞`,
`Wᵢ → W∞` locally smoothly, hence `qᵢ → q∞`, and the identities "are a direct consequence of
`Prop_construction_almost_radial`" (`eq_almost_radial_1`, `eq_almost_radial_3`).

We close the frozen child `CodimTwoAlmostConeSliceStatement E n` of
`CodimTwoRadialSliceLimit.lean` (`codimTwoAlmostConeSlice_of_children`) over five children,
stated for general limit rows `LimitRow E Y`, a general number `k` of splitting coordinates
and a general slice time `t < 0`, in the pattern of the Hessian child of Theorem 15.50
(`LimitFromStrongSplittingHessian.lean`):

* `AlmostConeSliceRadialCompactnessStatement E k` (compactness): along a further
  subsequence, `qᵢ = 4(T - s)(fᵢ - Wᵢ) - Σ (yⁱ_j)²` at `s = T + t` converges through the
  charts in `C^∞` on compacta of every atlas chart to a smooth `q∞` (`FunctionLimit`).
* `AlmostConeSliceHessDefectChartStatement E k`, `AlmostConeSliceEnergyDefectChartStatement
  E k` (local differential geometry): the row defects `|∇²qᵢ - 2(g - Σ dyⁱ ⊗ dyⁱ)|²` and
  `||∇qᵢ|² - 4qᵢ|`, read through the charts, converge near `z₀` uniformly to the limit
  defects at `z₀`. The energy child is proved here (`almostConeSliceEnergyDefectChart`).
* `AlmostConeSliceHessDefectSmallStatement E k`, `AlmostConeSliceEnergyDefectSmallStatement
  E k` (single-time local smallness): the conjugate integrals of the row defects at time
  `T + t` over chart images of compact sets tend to zero. These are the analogues of
  `SliceRowHessianSmallStatement`; their row-side space-time input is the proved
  `IsStrongSplittingMap.almostRadial_homogeneous_estimates` (`Prop_construction_almost_radial`).

## Proved here

* `SliceConvergence.FunctionLimit.eventually_abs_sub_le`: chart-wise `C^∞` convergence gives
  uniform convergence on compact subsets of `N`.
* `SliceConvergence.CoordinateLimit.comp`: a coordinate limit persists along subsequences.
* `sliceDefect_eq_zero_of_chart_small`: the glue of `strongSplittingSliceHessian_of_children`
  for any nonnegative defect (density floor and `sliceChartVolumeLower`).
* `hess_identity_of_sliceRadialHessDefect_eq_zero`: the tensor identity read on `vec2 v w`.
* `sliceChart_gradSq_converges` (the proof of `sliceGramChartConvergence` for one function)
  and `almostConeSliceEnergyDefectChart`.
* `codimTwoAlmostConeSlice_of_children` (five children) and
  `codimTwoAlmostConeSlice_of_open_children` (the four open ones).

## Normalisation

`LimitRow.radial` is `4(T - s)(f - 𝒩_{p,T}(1)) - Σ y²`, definitionally
`CodimTwoBadRowGen.radial` on `toLimitRow` (`radial_toLimitRow`); at `s = T - a`, `τ = a`.
The constants `4` and `2` are those of `eq_qi_def`, `eq_q_infty_idenitities` and
`Prop_construction_almost_radial`; on the Gaussian soliton with `y` the first `k` coordinates,
`q = |x''|²` satisfies both identities.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.MetricSmoothing
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## Row and limit quantities -/

namespace LimitRow

variable {Y : ℝ}

/-- The radial function `q = 4(T - s)(f - W) - Σ y_j²` at time `s`, with `f` the kernel
potential of the pole and `W = 𝒩_{p,T}(1)` (`eq_qi_def` at `r = 1`). -/
def radial (Z : LimitRow.{u} E Y) {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ) (s : ℝ) (x : Z.M) : ℝ :=
  4 * (Z.T - s) * (kernelPotential Z.S.base.metric Z.K s Z.T Z.p x -
    pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p) - ∑ j, y j s x ^ 2

/-- The row Hessian defect `|∇²q - 2(g - Σ dy_j ⊗ dy_j)|²` at time `s`
(the integrand of `eq_almost_radial_1`). -/
def radialHessDefect (Z : LimitRow.{u} E Y) {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ) (s : ℝ)
    (x : Z.M) : ℝ :=
  normSq0S (Z.S.base.metric s) x 2
    (hessTensorAt (Z.S.base.metric s) (Z.radial y s) x -
      (2 : ℝ) • (metricTensor0S (Z.S.base.metric s) x - ∑ j : Fin k,
        (differential1FormFun (I := 𝓘(ℝ, E)) (y j s) x).product
          (differential1FormFun (I := 𝓘(ℝ, E)) (y j s) x)))

/-- The squared gradient norm `|∇u|²` at time `s`. -/
def sliceGradSq (Z : LimitRow.{u} E Y) (s : ℝ) (u : Z.M → ℝ) (x : Z.M) : ℝ :=
  (Z.S.base.metric s).inner x (gradientFun (Z.S.base.metric s) u x)
    (gradientFun (Z.S.base.metric s) u x)

/-- The row energy defect `||∇q|² - 4q|` at time `s` (the integrand of
`eq_almost_radial_3`). -/
def radialEnergyDefect (Z : LimitRow.{u} E Y) {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ) (s : ℝ)
    (x : Z.M) : ℝ :=
  |Z.sliceGradSq s (Z.radial y s) x - 4 * Z.radial y s x|

/-- At band times the radial function is smooth. -/
theorem radial_contMDiff (Z : LimitRow.{u} E Y) {k : ℕ} {y : Fin k → ℝ → Z.M → ℝ}
    (hy : IsStrongSplittingMap Z.S.base.metric Z.K Z.T Z.tolerance 1 Z.p y) {s : ℝ}
    (hs : s ∈ Icc (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Z.radial y s) := by
  have ho := splitting_time_order (T := Z.T) Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos
  have hf := kernelPotential_contMDiff Z.heatKernel hs.1 (hs.2.trans_lt ho.2) le_rfl Z.p
  exact (contMDiff_const.mul (hf.sub contMDiff_const)).sub
    (contMDiff_finsetSum fun j _ => (splitting_component_contMDiff (hy.smooth j) hs).pow 2)

end LimitRow

/-- On a bad row, `LimitRow.radial` is the frozen `CodimTwoBadRowGen.radial`. -/
theorem radial_toLimitRow {n : ℕ} {Y : ℝ} (Z : CodimTwoBadRowGen.{u} E n Y)
    (y : Fin (codimTwoSplitDim n) → ℝ → Z.M → ℝ) (s : ℝ) (x : Z.M) :
    Z.toLimitRow.radial y s x = Z.radial y s x :=
  rfl

section Limit

variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N]

/-- The limit Hessian defect `|∇²q - 2(g - Σ dy_j ⊗ dy_j)|²` at `z`. -/
def sliceRadialHessDefect (g : SmoothRiemannianMetric (𝓡 d) N) (q : N → ℝ) {k : ℕ}
    (yinf : Fin k → N → ℝ) (z : N) : ℝ :=
  normSq0S g z 2 (hessTensorAt g q z - (2 : ℝ) • (metricTensor0S g z - ∑ j : Fin k,
    (differential1FormFun (I := 𝓡 d) (yinf j) z).product
      (differential1FormFun (I := 𝓡 d) (yinf j) z)))

/-- The limit energy defect `||∇q|² - 4q|` at `z`. -/
def sliceRadialEnergyDefect (g : SmoothRiemannianMetric (𝓡 d) N) (q : N → ℝ) (z : N) : ℝ :=
  |g.inner z (gradientFun g q z) (gradientFun g q z) - 4 * q z|

end Limit

/-- A smooth `C^∞_loc` limit `q` of row functions `Q i` read through the charts along
`φ ∘ ψ`, in every atlas chart (the analogue of `SliceConvergence.CoordinateLimit`). -/
def SliceConvergence.FunctionLimit {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
    {t : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (L : SliceConvergence X φ t g)
    (Q : ∀ i, (X i).M → ℝ) (ψ : ℕ → ℕ) (q : N → ℝ) : Prop :=
  ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ q ∧
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
    (fun i z => Q (φ (ψ i)) (L.chart (ψ i) (c.symm z))) (fun z => q (c.symm z))

/-! ## The children -/

variable (E) in
/-- **Child (compactness of the radial functions).** Bamler III (arXiv:2009.03243v2), proof
of `Thm_limit_from_almost_cone` (line 5781): "we may pass to a subsequence and assume locally
smooth convergence `fᵢ → f∞`, `yⁱ_j → y∞_j` and `Wᵢ → W∞`. This implies convergence
`qᵢ → q∞`." Along any subsequence `ψ` with a coordinate limit, after a further subsequence
`ψ'` the radial functions at time `T + t` converge through the charts in `C^∞` on compacta
of every atlas chart to a smooth `q∞`.

Why true: the density floor of `SliceConvergence` bounds `K(p, T; ·, T + t + σ)` below on
chart images over a time window; the conjugate heat equation, the two-sided curvature-radius
floor and the unit total mass give, by a local mean value inequality on the forward cylinder,
an upper bound and then interior `C^r` bounds, so `fᵢ = -log K - (n/2) log(4π(-t))` is
bounded in every `C^r` on chart images of compacta (no scalar curvature hypothesis is
needed). Arzelà–Ascoli (`exists_coordinateLimit_of_bounds`) gives `fᵢ → f∞`; `-Y ≤ Wᵢ ≤ 0`
gives `Wᵢ → W∞` after a subsequence; `yⁱ → y∞` along `ψ` persists along `ψ ∘ ψ'`; and
`q∞ = 4(-t)(f∞ - W∞) - Σ (y∞_j)²` is smooth. -/
def AlmostConeSliceRadialCompactnessStatement (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ yinf : Fin k → N → ℝ,
      L.CoordinateLimit y ψ yinf →
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ q : N → ℝ,
        L.FunctionLimit (fun i => (X i).radial (y i) ((X i).T + t)) (ψ ∘ ψ') q

variable (E) in
/-- **Child (the Hessian defect through the charts).** Bamler III (arXiv:2009.03243v2),
proof of `Thm_limit_from_almost_cone`: under `C^∞_loc` convergence of the coordinates and of
the radial functions, the row Hessian defects `|∇²qᵢ - 2(gᵢ - Σ dyⁱ ⊗ dyⁱ)|²_{gᵢ}` at time
`T + t`, read through the charts, converge near `z₀` uniformly to the limit defect at `z₀`.

Why true: as for `SliceHessianChartConvergenceStatement` (proved in
`LimitFromStrongSplittingSecondChart.lean` from `sliceChartHessianFormula`): eventually
`chart ∘ c.symm` is a local diffeomorphism near `c z₀`, the defect at `chart (c.symm w)` is
`G^{aa'} G^{bb'} D_ab D_a'b'` with `D_ab = H_ab(Q) - 2 G_ab + 2 Σ ∂_a Y_j ∂_b Y_j`, a
continuous function of the coordinate `2`-jets of the pulled back metric, of `Q = qᵢ ∘ chart
∘ c.symm` and of `Y_j = yⁱ_j ∘ chart ∘ c.symm`, which converge uniformly near `c z₀`. -/
def AlmostConeSliceHessDefectChartStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ χ : ℕ → ℕ, StrictMono χ → ∀ yinf : Fin k → N → ℝ,
      L.CoordinateLimit y χ yinf → ∀ q : N → ℝ,
      L.FunctionLimit (fun i => (X i).radial (y i) ((X i).T + t)) χ q →
      ∀ z₀, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 z₀, ∀ᶠ i in atTop, ∀ z ∈ V,
        |(X (φ (χ i))).radialHessDefect (y (φ (χ i))) ((X (φ (χ i))).T + t)
            (L.chart (χ i) z) - sliceRadialHessDefect g q yinf z₀| ≤ ε

variable (E) in
/-- **Child (the energy defect through the charts).** Bamler III (arXiv:2009.03243v2),
proof of `Thm_limit_from_almost_cone`: the row energy defects `||∇qᵢ|² - 4qᵢ|` at time
`T + t`, read through the charts, converge near `z₀` uniformly to the limit defect at `z₀`.

Why true: as for `SliceGramChartConvergenceStatement` (proved in
`LimitFromStrongSplittingGramChart.lean`): `|∇qᵢ|²(chart (c.symm w)) = ℓ(Gᵢ(w)⁻¹ ℓ)` with
`ℓ = dQᵢ(w)`, continuous at invertible `G`, and `qᵢ ∘ chart ∘ c.symm → q∞ ∘ c.symm` in `C¹`
near `c z₀`. -/
def AlmostConeSliceEnergyDefectChartStatement (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ χ : ℕ → ℕ, StrictMono χ → ∀ q : N → ℝ,
      L.FunctionLimit (fun i => (X i).radial (y i) ((X i).T + t)) χ q →
      ∀ z₀, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 z₀, ∀ᶠ i in atTop, ∀ z ∈ V,
        |(X (φ (χ i))).radialEnergyDefect (y (φ (χ i))) ((X (φ (χ i))).T + t)
            (L.chart (χ i) z) - sliceRadialEnergyDefect g q z₀| ≤ ε

variable (E) in
/-- **Child (single-time local smallness of the Hessian defect).** Bamler III
(arXiv:2009.03243v2), `Prop_construction_almost_radial`, `eq_almost_radial_1`, used in the
proof of `Thm_limit_from_almost_cone` (line 5785): with strong splitting at `εᵢ → 0` and
almost staticity and selfsimilarity at `δᵢ → 0`, for a compact `K ⊆ N` the conjugate
integral at time `T + t` of the row Hessian defect over the chart image of `K` tends to zero.

Why true: `IsStrongSplittingMap.almostRadial_homogeneous_estimates` (proved; apply it at
`max εᵢ δᵢ`, the band of a smaller tolerance containing the band of a larger one) gives
`∫∫ |∇²qᵢ - 2(g - Σ dyⁱ ⊗ dyⁱ)|² dν ds → 0` over any fixed band `[T - η⁻¹, T - η]`. The
density floor on `[T + t - η, T + t + η]` turns it into a space-time Riemannian `L¹` bound
on the chart cylinder over `K`; the curvature-radius floor gives interior bounds on the
`C³` norms of `fᵢ` and `yⁱ` there, so the defect is Lipschitz in time uniformly in `i`, and
the single-time local integral tends to zero; the conjugate density is bounded above there. -/
def AlmostConeSliceHessDefectSmallStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ K : Set N, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop,
        ∫⁻ x in L.chart i '' K, ENNReal.ofReal
            ((X (φ i)).radialHessDefect (y (φ i)) ((X (φ i)).T + t) x)
          ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T
            (X (φ i)).p ((X (φ i)).T + t) ≤ ENNReal.ofReal ε

variable (E) in
/-- **Child (single-time local smallness of the energy defect).** Bamler III
(arXiv:2009.03243v2), `Prop_construction_almost_radial`, `eq_almost_radial_3`: as
`AlmostConeSliceHessDefectSmallStatement`, for `||∇qᵢ|² - 4qᵢ|`. Why true: the same
transfer from the space-time bound of `almostRadial_homogeneous_estimates` (fourth clause). -/
def AlmostConeSliceEnergyDefectSmallStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ K : Set N, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop,
        ∫⁻ x in L.chart i '' K, ENNReal.ofReal
            ((X (φ i)).radialEnergyDefect (y (φ i)) ((X (φ i)).T + t) x)
          ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T
            (X (φ i)).p ((X (φ i)).T + t) ≤ ENNReal.ofReal ε

/-! ## Proved pieces -/

section Pieces

variable {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type u}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  {g : SmoothRiemannianMetric (𝓡 d) N}

/-- A coordinate limit along `ψ` is a coordinate limit along `ψ ∘ ψ'`. -/
theorem SliceConvergence.CoordinateLimit.comp {L : SliceConvergence X φ t g} {k : ℕ}
    {y : ∀ i, Fin k → ℝ → (X i).M → ℝ} {ψ : ℕ → ℕ} {yinf : Fin k → N → ℝ}
    (h : L.CoordinateLimit y ψ yinf) {ψ' : ℕ → ℕ} (hψ' : StrictMono ψ') :
    L.CoordinateLimit y (ψ ∘ ψ') yinf :=
  ⟨h.1, fun j c hc => (h.2 j c hc).comp_subseq hψ'⟩

/-- Chart-wise `C^∞` convergence gives uniform convergence on compact subsets of `N`. -/
theorem SliceConvergence.FunctionLimit.eventually_abs_sub_le {L : SliceConvergence X φ t g}
    {Q : ∀ i, (X i).M → ℝ} {ψ : ℕ → ℕ} {q : N → ℝ} (h : L.FunctionLimit Q ψ q)
    {K : Set N} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ K, |Q (φ (ψ i)) (L.chart (ψ i) z) - q z| ≤ ε := by
  refine eventually_forall_of_local hK fun z _ => ?_
  set c := chartAt (EuclideanSpace ℝ (Fin d)) z with hc
  have hzs : z ∈ c.source := mem_chart_source _ z
  obtain ⟨r, hr, hball⟩ := exists_ball_closedBall_subset_target (H := EuclideanSpace ℝ (Fin d)) z
  obtain ⟨k0, hk0⟩ := h.2 c (chart_mem_atlas _ z) _ (isCompact_closedBall _ _) hball 0 ε hε
  refine ⟨c.source ∩ c ⁻¹' Metric.closedBall (c z) r,
    inter_mem (c.open_source.mem_nhds hzs)
      ((c.continuousAt hzs).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr)), ?_⟩
  rw [eventually_atTop]
  refine ⟨k0, fun i hi z' hz' => ?_⟩
  have hb := hk0 i hi 0 le_rfl (c z') hz'.2
  rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
  simpa only [c.left_inv hz'.1] using hb

/-- **The glue of the Hessian child of Theorem 15.50, for any defect.** If nonnegative row
functions, read through the charts, converge near `z₀` uniformly to `D`, and their conjugate
integrals over chart images of compact sets tend to zero, then `D = 0`. -/
theorem sliceDefect_eq_zero_of_chart_small (ht : t < 0) (hd : d = Module.finrank ℝ E)
    [T2Space N] [SigmaCompactSpace N] (L : SliceConvergence X φ t g) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) (h : ∀ i, (X (φ i)).M → ℝ) {D : ℝ} (hD : 0 ≤ D) (z₀ : N)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 z₀, ∀ᶠ i in atTop, ∀ z ∈ V,
      |h (χ i) (L.chart (χ i) z) - D| ≤ ε)
    (hsmall : ∀ K : Set N, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∫⁻ x in L.chart i '' K, ENNReal.ofReal (h i x)
        ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T
          (X (φ i)).p ((X (φ i)).T + t) ≤ ENNReal.ofReal ε) :
    D = 0 := by
  by_contra hne
  have hD0 : 0 < D := lt_of_le_of_ne hD (Ne.symm hne)
  obtain ⟨V, hVmem, hev1⟩ := hconv (D / 2) (by positivity)
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) N
  obtain ⟨K₀, hK₀, hK₀mem⟩ := exists_compact_mem_nhds z₀
  obtain ⟨η, hη, c, hc, hev2⟩ := L.density_lower K₀ hK₀
  obtain ⟨m, hm, hev3⟩ :=
    sliceChartVolumeLower Y X φ t d N g hd L z₀ (V ∩ K₀) (inter_mem hVmem hK₀mem)
  have hχt := hχ.tendsto_atTop
  have hev4 := hsmall K₀ hK₀ (D / 2 * (c * m) / 2) (by positivity)
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ :=
    (hev1.and ((hχt.eventually hev2).and ((hχt.eventually hev3).and
      (hχt.eventually hev4)))).exists
  set Z := X (φ (χ i)) with hZ
  obtain ⟨A, hAm, hAV, hAvol⟩ := hi3
  set ν := conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T + t) with hν
  set f : Z.M → ℝ := fun x => h (χ i) x with hf
  -- pointwise lower bounds on `A`
  have hA (x : Z.M) (hx : x ∈ A) :
      D / 2 ≤ f x ∧ c ≤ Z.K Z.p Z.T x (Z.T + t) := by
    obtain ⟨z, ⟨hzV, hzK⟩, rfl⟩ := hAV hx
    refine ⟨?_, ?_⟩
    · have h1 := hi1 z hzV
      have h2 := (abs_le.mp h1).1
      simp only [hf]
      linarith
    · have := hi2 0 ⟨by linarith, hη.le⟩ z hzK
      simpa using this
  -- the conjugate mass of `A`
  have hνA : ENNReal.ofReal c * ENNReal.ofReal m ≤ ν A := by
    rw [hν, conjugateKernelMeasure_of_lt _ _ (by linarith) _, withDensity_apply _ hAm]
    calc ENNReal.ofReal c * ENNReal.ofReal m
        ≤ ENNReal.ofReal c * sliceVolume Z.S.base.metric (Z.T + t) A := by gcongr
      _ = ∫⁻ _ in A, ENNReal.ofReal c ∂sliceVolume Z.S.base.metric (Z.T + t) := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' hAm fun x hx => ENNReal.ofReal_le_ofReal (hA x hx).2
  have hAK : A ⊆ L.chart (χ i) '' K₀ :=
    hAV.trans (image_mono inter_subset_right)
  -- the local integral, bounded below and above
  have hlow : ENNReal.ofReal (D / 2 * (c * m)) ≤ ENNReal.ofReal (D / 2 * (c * m) / 2) := by
    calc ENNReal.ofReal (D / 2 * (c * m))
        = ENNReal.ofReal (D / 2) * (ENNReal.ofReal c * ENNReal.ofReal m) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc.le]
      _ ≤ ENNReal.ofReal (D / 2) * ν A := by gcongr
      _ = ∫⁻ _ in A, ENNReal.ofReal (D / 2) ∂ν := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in A, ENNReal.ofReal (f x) ∂ν :=
          setLIntegral_mono' hAm fun x hx => ENNReal.ofReal_le_ofReal (hA x hx).1
      _ ≤ ∫⁻ x in L.chart (χ i) '' K₀, ENNReal.ofReal (f x) ∂ν := lintegral_mono_set hAK
      _ ≤ ENNReal.ofReal (D / 2 * (c * m) / 2) := hi4
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlow
  have hpos : 0 < D / 2 * (c * m) := by positivity
  linarith

/-- **Squared gradients through the charts.** If row functions `Qᵢ` are eventually smooth
at time `T + t` and converge through the charts in `C^∞` to `q`, then `|∇Qᵢ|²`, read through
the charts, converges near `z₀` uniformly to `|∇q|²(z₀)`. The proof is that of
`sliceGramChartConvergence` for one function. -/
theorem sliceChart_gradSq_converges (hd : d = Module.finrank ℝ E) [T2Space N]
    [SigmaCompactSpace N] (L : SliceConvergence X φ t g) {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (Q : ∀ i, (X i).M → ℝ)
    (hQ : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Q (φ (χ i)))) {q : N → ℝ}
    (hq : L.FunctionLimit Q χ q) (z₀ : N) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 z₀, ∀ᶠ i in atTop, ∀ z ∈ V,
      |(X (φ (χ i))).sliceGradSq ((X (φ (χ i))).T + t) (Q (φ (χ i))) (L.chart (χ i) z) -
        g.inner z₀ (gradientFun g q z₀) (gradientFun g q z₀)| ≤ ε := by
  set c := chartAt (EuclideanSpace ℝ (Fin d)) z₀ with hc
  have hcA : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ z₀
  set w₀ : EuclideanSpace ℝ (Fin d) := c z₀ with hw₀def
  have hw₀ : w₀ ∈ c.target := c.map_source (mem_chart_source _ z₀)
  have hw₀' : w₀ ∈ (extChartAt (𝓡 d) z₀).target := mem_extChartAt_target z₀
  have hx0 : (extChartAt (𝓡 d) z₀).symm w₀ = z₀ := extChartAt_to_inv z₀
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp c.open_target w₀ hw₀
  set K := Metric.closedBall w₀ (r / 2) with hK
  have hKt : K ⊆ c.target := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrt
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKn : K ∈ 𝓝 w₀ := Metric.closedBall_mem_nhds _ (half_pos hr)
  have hχt := hχ.tendsto_atTop
  have hdom : ∀ᶠ i in atTop, c.symm '' K ⊆ L.domain (χ i) :=
    hχt.eventually (L.exhausts _ (hKc.image_of_continuousOn (c.continuousOn_symm.mono hKt)))
  -- smoothness of the chart compositions on `K`
  have hgood : ∀ᶠ i in atTop, ∀ w ∈ K,
      ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart (χ i) ∘ c.symm) w := by
    filter_upwards [hdom] with i hdi w hw
    have h1 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ c.symm w :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (hKt hw))
    have h2 : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart (χ i)) (c.symm w) :=
      (L.chart_smooth (χ i)).contMDiffAt ((L.domain_open (χ i)).mem_nhds (hdi ⟨w, hw, rfl⟩))
    exact h2.comp w h1
  -- the coordinate derivatives of the rows
  have hfd : ∀ᶠ i in atTop, ∀ w ∈ K,
      HasFDerivAt (fun w => Q (φ (χ i)) (L.chart (χ i) (c.symm w)))
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Q (φ (χ i))) (L.chart (χ i) (c.symm w)) : E →L[ℝ] ℝ).comp
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart (χ i) ∘ c.symm) w :
            EuclideanSpace ℝ (Fin d) →L[ℝ] E)) w := by
    filter_upwards [hQ, hgood] with i hi hgi w hw
    exact hasMFDerivAt_iff_hasFDerivAt.mp
      ((hi.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp w
        ((hgi w hw).mdifferentiableAt (by simp)).hasMFDerivAt)
  -- the limit function
  have hqc : ContDiffOn ℝ (∞ : ℕ∞ω) (fun w => q (c.symm w)) c.target :=
    contMDiffOn_iff_contDiffOn.mp (hq.1.comp_contMDiffOn contMDiffOn_chart_symm)
  -- the pulled back metrics
  have hGu : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ i in atTop, ∀ w ∈ K,
      dist (rowPullbackForm ((X (φ (χ i))).S.base.metric ((X (φ (χ i))).T + t))
        (L.chart (χ i)) c w) (chartCoeff g z₀ w) ≤ ε' := by
    intro ε' hε'
    obtain ⟨k0, hk0⟩ := (L.metric_converges c hcA K hKt hKc 0) ε' hε'
    filter_upwards [hχt.eventually_ge_atTop k0] with i hi w hw
    rw [dist_eq_norm]
    refine norm_bilin_le_of_unit _ hε'.le fun u v hu hv => ?_
    have h := hk0 (χ i) hi 0 le_rfl (w, u, v)
      ⟨hw, mem_closedBall_zero_iff.mpr hu, mem_closedBall_zero_iff.mpr hv⟩
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h
  have hCc : ContinuousAt (chartCoeff g z₀) w₀ :=
    ((contDiffOn_chartCoeff g (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from WithTop.coe_le_coe.mpr le_top)
      z₀).continuousOn).continuousAt
      ((isOpen_extChartAt_target z₀).mem_nhds hw₀')
  have hG : Tendsto (fun p : ℕ × EuclideanSpace ℝ (Fin d) =>
      rowPullbackForm ((X (φ (χ p.1))).S.base.metric ((X (φ (χ p.1))).T + t))
        (L.chart (χ p.1)) c p.2) (atTop ×ˢ 𝓝 w₀) (𝓝 (chartCoeff g z₀ w₀)) :=
    tendsto_prod_of_eventually_dist_le (F := fun i w =>
      rowPullbackForm ((X (φ (χ i))).S.base.metric ((X (φ (χ i))).T + t))
        (L.chart (χ i)) c w) hKn hGu hCc
  -- the coordinate differentials
  have hdY : Tendsto (fun p : ℕ × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun w => Q (φ (χ p.1)) (L.chart (χ p.1) (c.symm w))) p.2)
      (atTop ×ˢ 𝓝 w₀) (𝓝 (fderiv ℝ (fun w => q (c.symm w)) w₀)) := by
    refine tendsto_prod_of_eventually_dist_le (F := fun i => fderiv ℝ (fun w =>
      Q (φ (χ i)) (L.chart (χ i) (c.symm w)))) hKn ?_ ?_
    · intro ε' hε'
      obtain ⟨k0, hk0⟩ := hq.2 c hcA K hKc hKt 1 ε' hε'
      filter_upwards [hfd, eventually_ge_atTop k0] with i hi hik w hw
      have hd1 := (hi w hw).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun w => q (c.symm w)) w :=
        (hqc.contDiffAt (c.open_target.mem_nhds (hKt hw))).differentiableAt (by simp)
      have h := hk0 i hik 1 le_rfl w hw
      rw [mapDerivNorm, norm_iteratedFDeriv_one] at h
      beta_reduce at h
      rw [fderiv_fun_sub hd1 hd2] at h
      rw [dist_eq_norm]
      exact h
    · exact (hqc.continuousOn_fderiv_of_isOpen c.open_target (by simp)).continuousAt
        (c.open_target.mem_nhds hw₀)
  -- the limit form is invertible
  have hCinj : Function.Injective (chartCoeff g z₀ w₀) := by
    intro u₁ u₂ h12
    by_contra hne
    have h := chartCoeff_pos g z₀ hw₀' (sub_ne_zero.mpr hne)
    have h0 : chartCoeff g z₀ w₀ (u₁ - u₂) = 0 := by rw [map_sub, h12, sub_self]
    rw [h0] at h
    simp at h
  obtain ⟨eL, heL⟩ := exists_equiv_of_injective _ hCinj
  -- the limit value through the chart
  have hlimit : g.inner z₀ (gradientFun g q z₀) (gradientFun g q z₀) =
      gramOfForm (chartCoeff g z₀ w₀) (fderiv ℝ (fun w => q (c.symm w)) w₀)
        (fderiv ℝ (fun w => q (c.symm w)) w₀) := by
    have hD : fderiv ℝ (fun w => q (c.symm w)) w₀ =
        (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) q ((extChartAt (𝓡 d) z₀).symm w₀) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) (extChartAt (𝓡 d) z₀).symm w₀ :
            EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fderiv_eq_of_hasFDerivAt_euclid (hasMFDerivAt_iff_hasFDerivAt.mp
        ((hq.1.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp w₀
          ((mdifferentiableOn_extChartAt_symm (I := 𝓡 d) (x := z₀)).mdifferentiableAt
            ((isOpen_extChartAt_target z₀).mem_nhds hw₀')).hasMFDerivAt))
    rw [hD]
    have h := gram_eq_gramOfForm (V := EuclideanSpace ℝ (Fin d))
      (W := EuclideanSpace ℝ (Fin d)) rfl
      (g.inner ((extChartAt (𝓡 d) z₀).symm w₀) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) (extChartAt (𝓡 d) z₀).symm w₀)
      (ga := gradientFun g q ((extChartAt (𝓡 d) z₀).symm w₀))
      (gb := gradientFun g q ((extChartAt (𝓡 d) z₀).symm w₀))
      (la := (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) q ((extChartAt (𝓡 d) z₀).symm w₀) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (lb := (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) q ((extChartAt (𝓡 d) z₀).symm w₀) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (fun v => inner_gradientFun g q _ v) (fun v => inner_gradientFun g q _ v)
      ⟨eL, heL⟩
    calc _ = g.inner ((extChartAt (𝓡 d) z₀).symm w₀)
          (gradientFun g q ((extChartAt (𝓡 d) z₀).symm w₀))
          (gradientFun g q ((extChartAt (𝓡 d) z₀).symm w₀)) := by rw [hx0]
      _ = _ := h
  -- the row values through the chart
  have hrowid : ∀ᶠ i in atTop, ∀ w ∈ K,
      rowPullbackForm ((X (φ (χ i))).S.base.metric ((X (φ (χ i))).T + t))
        (L.chart (χ i)) c w ∈ range ((↑) : (EuclideanSpace ℝ (Fin d) ≃L[ℝ]
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) →
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →
      (X (φ (χ i))).sliceGradSq ((X (φ (χ i))).T + t) (Q (φ (χ i)))
          (L.chart (χ i) (c.symm w)) =
        gramOfForm (rowPullbackForm ((X (φ (χ i))).S.base.metric ((X (φ (χ i))).T + t))
          (L.chart (χ i)) c w)
          (fderiv ℝ (fun w => Q (φ (χ i)) (L.chart (χ i) (c.symm w))) w)
          (fderiv ℝ (fun w => Q (φ (χ i)) (L.chart (χ i) (c.symm w))) w) := by
    filter_upwards [hfd] with i hi w hw hR
    rw [fderiv_eq_of_hasFDerivAt_euclid (hi w hw)]
    exact gram_eq_gramOfForm hfr
      (((X (φ (χ i))).S.base.metric ((X (φ (χ i))).T + t)).inner
        (L.chart (χ i) (c.symm w)) : E →L[ℝ] E →L[ℝ] ℝ)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart (χ i) ∘ c.symm) w : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
      (la := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Q (φ (χ i))) (L.chart (χ i) (c.symm w)) : E →L[ℝ] ℝ))
      (lb := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Q (φ (χ i))) (L.chart (χ i) (c.symm w)) : E →L[ℝ] ℝ))
      (fun v => inner_gradientFun _ _ _ v) (fun v => inner_gradientFun _ _ _ v) hR
  -- convergence of the arguments of `gramOfForm`
  have hT : Tendsto (fun p : ℕ × EuclideanSpace ℝ (Fin d) =>
      gramOfForm (rowPullbackForm ((X (φ (χ p.1))).S.base.metric ((X (φ (χ p.1))).T + t))
          (L.chart (χ p.1)) c p.2)
        (fderiv ℝ (fun w => Q (φ (χ p.1)) (L.chart (χ p.1) (c.symm w))) p.2)
        (fderiv ℝ (fun w => Q (φ (χ p.1)) (L.chart (χ p.1) (c.symm w))) p.2))
      (atTop ×ˢ 𝓝 w₀) (𝓝 (gramOfForm (chartCoeff g z₀ w₀)
        (fderiv ℝ (fun w => q (c.symm w)) w₀) (fderiv ℝ (fun w => q (c.symm w)) w₀))) := by
    have hc := continuousAt_gramOfForm eL (fderiv ℝ (fun w => q (c.symm w)) w₀)
      (fderiv ℝ (fun w => q (c.symm w)) w₀)
    rw [heL] at hc
    exact hc.tendsto.comp (hG.prodMk_nhds (hdY.prodMk_nhds hdY))
  -- conclusion
  have hev : ∀ᶠ p in atTop ×ˢ 𝓝 w₀,
      |(X (φ (χ p.1))).sliceGradSq ((X (φ (χ p.1))).T + t) (Q (φ (χ p.1)))
          (L.chart (χ p.1) (c.symm p.2)) -
        g.inner z₀ (gradientFun g q z₀) (gradientFun g q z₀)| ≤ ε := by
    have h1 := hT.eventually (Metric.closedBall_mem_nhds _ hε)
    have h2 := hG.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨eL, heL⟩)
    have h3 := hrowid.prod_mk (eventually_mem_set.mpr hKn)
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    rw [hp3.1 p.2 hp3.2 hp2, hlimit, ← Real.dist_eq]
    exact hp1
  exact exists_nhds_of_eventually_prod_chart c (mem_chart_source _ z₀) hev

/-- Chart-wise `C^∞` convergence gives convergence to `q(z₀)` near `z₀`. -/
theorem SliceConvergence.FunctionLimit.exists_nhds_abs_sub_le
    {L : SliceConvergence X φ t g} {Q : ∀ i, (X i).M → ℝ} {ψ : ℕ → ℕ} {q : N → ℝ}
    (h : L.FunctionLimit Q ψ q) (z₀ : N) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 z₀, ∀ᶠ i in atTop, ∀ z ∈ V, |Q (φ (ψ i)) (L.chart (ψ i) z) - q z₀| ≤ ε := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) N
  obtain ⟨K₀, hK₀, hK₀mem⟩ := exists_compact_mem_nhds z₀
  have hcont : ∀ᶠ z in 𝓝 z₀, |q z - q z₀| ≤ ε / 2 := by
    have := h.1.continuous.continuousAt (x := z₀)
    exact (Metric.tendsto_nhds.mp this (ε / 2) (by positivity)).mono fun z hz => hz.le
  refine ⟨K₀ ∩ {z | |q z - q z₀| ≤ ε / 2}, inter_mem hK₀mem hcont, ?_⟩
  filter_upwards [h.eventually_abs_sub_le hK₀ (half_pos hε)] with i hi z hz
  have h1 := hi z hz.1
  have h2 : |q z - q z₀| ≤ ε / 2 := hz.2
  calc |Q (φ (ψ i)) (L.chart (ψ i) z) - q z₀|
      ≤ |Q (φ (ψ i)) (L.chart (ψ i) z) - q z| + |q z - q z₀| := abs_sub_le _ _ _
    _ ≤ ε := by linarith

end Pieces

/-- **The Hessian identity from a vanishing defect.** -/
theorem hess_identity_of_sliceRadialHessDefect_eq_zero {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (q : N → ℝ) {k : ℕ} (yinf : Fin k → N → ℝ) (z : N)
    (h : sliceRadialHessDefect g q yinf z = 0) (v w : TangentSpace (𝓡 d) z) :
    hessTensorAt g q z (vec2 v w) =
      2 * g.inner z v w - 2 * ∑ j, g.inner z (gradientFun g (yinf j) z) v *
        g.inner z (gradientFun g (yinf j) z) w := by
  have h0 := (normSq0S_eq_zero_iff _ _ _ _).mp h
  have hH := congrArg (fun A => A (vec2 (I := 𝓡 d) (x := z) v w)) h0
  have hc : vec2 (I := 𝓡 d) (x := z) v w ∘ (Fin.castAdd 1 : Fin 1 → Fin (1 + 1)) = fun _ => v := by
    funext i
    fin_cases i
    rfl
  have hn : vec2 (I := 𝓡 d) (x := z) v w ∘ (Fin.natAdd 1 : Fin 1 → Fin (1 + 1)) = fun _ => w := by
    funext i
    fin_cases i
    rfl
  have h00 : vec2 (I := 𝓡 d) (x := z) v w 0 = v := rfl
  have h01 : vec2 (I := 𝓡 d) (x := z) v w 1 = w := rfl
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, Tensor0SSpace.sum_apply,
    metricTensor0S_apply, Tensor0SSpace.product_apply, Tensor0SSpace.zero_apply, hc, hn,
    h00, h01, differential1FormFun_apply_eq_inner_gradientFun g, smul_eq_mul] at hH
  linarith

/-- **The energy-defect chart child, proved.** -/
theorem almostConeSliceEnergyDefectChart (k : ℕ) :
    AlmostConeSliceEnergyDefectChartStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L χ hχ q hq z₀ ε hε
  have hband := (hφ.comp hχ).tendsto_atTop.eventually (LimitRow.eventually_mem_band hlim ht)
  have hQ : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      ((fun i => (X i).radial (y i) ((X i).T + t)) (φ (χ i))) := by
    filter_upwards [hband] with i hi
    exact (X (φ (χ i))).radial_contMDiff (hy (φ (χ i))) hi
  obtain ⟨V₁, hV₁, h₁⟩ := sliceChart_gradSq_converges hd L hχ _ hQ hq z₀ (half_pos hε)
  obtain ⟨V₂, hV₂, h₂⟩ := hq.exists_nhds_abs_sub_le z₀ (show 0 < ε / 8 by positivity)
  refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, ?_⟩
  filter_upwards [h₁, h₂] with i hi1 hi2 z hz
  have a1 := hi1 z hz.1
  have a2 := hi2 z hz.2
  unfold LimitRow.radialEnergyDefect sliceRadialEnergyDefect
  set A := (X (φ (χ i))).sliceGradSq ((X (φ (χ i))).T + t)
    ((X (φ (χ i))).radial (y (φ (χ i))) ((X (φ (χ i))).T + t)) (L.chart (χ i) z)
  set B := g.inner z₀ (gradientFun g q z₀) (gradientFun g q z₀)
  set u := (X (φ (χ i))).radial (y (φ (χ i))) ((X (φ (χ i))).T + t) (L.chart (χ i) z)
  calc |abs (A - 4 * u) - abs (B - 4 * q z₀)| ≤ |(A - 4 * u) - (B - 4 * q z₀)| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ = |(A - B) - 4 * (u - q z₀)| := by ring_nf
    _ ≤ |A - B| + |4 * (u - q z₀)| := abs_sub _ _
    _ ≤ ε := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith

/-! ## The glue -/

/-- **`CodimTwoAlmostConeSliceStatement` over the five children.** -/
theorem codimTwoAlmostConeSlice_of_children {n : ℕ}
    (hC : AlmostConeSliceRadialCompactnessStatement.{u} E (codimTwoSplitDim n))
    (hHc : AlmostConeSliceHessDefectChartStatement.{u} E (codimTwoSplitDim n))
    (hEc : AlmostConeSliceEnergyDefectChartStatement.{u} E (codimTwoSplitDim n))
    (hHs : AlmostConeSliceHessDefectSmallStatement.{u} E (codimTwoSplitDim n))
    (hEs : AlmostConeSliceEnergyDefectSmallStatement.{u} E (codimTwoSplitDim n)) :
    CodimTwoAlmostConeSliceStatement.{u} E n := by
  intro hne hdim Y X y δ hlim hδ hsplit hstat hself φ R C hL a ha N _ _ _ _ _ g L ψ hψ yinf
    hyinf
  have hφ : StrictMono φ := hL.1
  have ht : -a < 0 := by linarith [ha.1]
  obtain ⟨ψ', hψ', q, hq⟩ := hC Y (fun i => (X i).toLimitRow) y hlim hsplit φ hφ (-a) ht
    n N g hdim.symm L ψ hψ yinf hyinf
  have hyχ := hyinf.comp hψ'
  have hχ : StrictMono (ψ ∘ ψ') := hψ.comp hψ'
  have hHz (z₀ : N) : sliceRadialHessDefect g q yinf z₀ = 0 :=
    sliceDefect_eq_zero_of_chart_small (D := sliceRadialHessDefect g q yinf z₀) ht hdim.symm L
      hχ (fun i => (X (φ i)).toLimitRow.radialHessDefect (y (φ i))
        ((X (φ i)).toLimitRow.T + -a))
      (normSq0S_nonneg _ _ _ _) z₀
      (hHc Y (fun i => (X i).toLimitRow) y hlim hsplit φ hφ (-a) ht n N g hdim.symm L
        (ψ ∘ ψ') hχ yinf hyχ q hq z₀)
      (hHs Y (fun i => (X i).toLimitRow) y δ hlim hδ hsplit hstat hself φ hφ (-a) ht n N g
        hdim.symm L)
  have hEz (z₀ : N) : sliceRadialEnergyDefect g q z₀ = 0 :=
    sliceDefect_eq_zero_of_chart_small (D := sliceRadialEnergyDefect g q z₀) ht hdim.symm L hχ
      (fun i => (X (φ i)).toLimitRow.radialEnergyDefect (y (φ i))
        ((X (φ i)).toLimitRow.T + -a))
      (abs_nonneg _) z₀
      (hEc Y (fun i => (X i).toLimitRow) y hlim hsplit φ hφ (-a) ht n N g hdim.symm L
        (ψ ∘ ψ') hχ q hq z₀)
      (hEs Y (fun i => (X i).toLimitRow) y δ hlim hδ hsplit hstat hself φ hφ (-a) ht n N g
        hdim.symm L)
  refine ⟨ψ', hψ', q, hq.1, fun K hK ε hε => ?_, fun z => ?_, fun z v w => ?_⟩
  · have h := hq.eventually_abs_sub_le hK hε
    filter_upwards [h] with k hk z hz
    have h1 := hk z hz
    rwa [← sub_eq_add_neg] at h1
  · have h0 := hEz z
    rwa [sliceRadialEnergyDefect, abs_eq_zero, sub_eq_zero] at h0
  · exact hess_identity_of_sliceRadialHessDefect_eq_zero g q yinf z (hHz z) v w

/-- **`CodimTwoAlmostConeSliceStatement` over the four open children**: the energy-defect
chart child is `almostConeSliceEnergyDefectChart`. -/
theorem codimTwoAlmostConeSlice_of_open_children {n : ℕ}
    (hC : AlmostConeSliceRadialCompactnessStatement.{u} E (codimTwoSplitDim n))
    (hHc : AlmostConeSliceHessDefectChartStatement.{u} E (codimTwoSplitDim n))
    (hHs : AlmostConeSliceHessDefectSmallStatement.{u} E (codimTwoSplitDim n))
    (hEs : AlmostConeSliceEnergyDefectSmallStatement.{u} E (codimTwoSplitDim n)) :
    CodimTwoAlmostConeSliceStatement.{u} E n :=
  codimTwoAlmostConeSlice_of_children hC hHc (almostConeSliceEnergyDefectChart _) hHs hEs

end RicciFlow.Bamler.Structure
