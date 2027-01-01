/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartC1ApproximationGramPoint

/-! # Statements: the two analytic children of the pointwise Gram bound

Statements only (open children of `SliceChartGramPointStatement`). Bamler III
(arXiv:2009.03243v2), Lemma `Lem_almost_eucl_slice_loc` (b), direct route.
Write `G_ij(x', t')` for the time-`t'` gradient pairing of the transformed
coordinates `ŷ = B (y - y(q, t))`.

* `SliceChartGramPointOscillationStatement`: near the pole, `G_ij` is
  Lipschitz at scale `s` in space (time-`t` distance) and at scale `s²` in
  time, with constants depending only on `A`.
* `SliceChartGramPointKernelMassStatement`: the conjugate kernel of `(q, t)`
  gives every time-`t` ball of radius `ρ s` about a point of `B_t(q, s/5)`
  mass at least `c(A, ρ, h) > 0` at the times `t' ∈ [t - h s², t - h s²/2]`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- Near the pole, the gradient pairing of strongly split transformed
coordinates oscillates by at most `C (ρ + (t - t') / s²)` between `(x, t)` and
`(x', t')` with `d_t(x, x') < ρ s` and `t' ∈ [t - h₁ s², t]`. -/
def SliceChartGramPointOscillationStatement : Prop :=
  ∀ A : ℝ, ∃ C h₁ η₁ : ℝ, 0 < C ∧ 0 < h₁ ∧ 0 < η₁ ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin 2 → ℝ → X.data.M → ℝ),
  X.time = 0 → Icc X.kernelStart 0 ⊆ X.domain.regular →
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ (q : X.data.M) (t η s : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
  t ∈ Icc (-2 : ℝ) (-1) → η ∈ Ioc (0 : ℝ) η₁ → s ∈ Ioc (0 : ℝ) (1 / 10) →
  X.kernelStart ≤ splittingStart t η s →
  splittingStart 0 δ 1 ≤ splittingStart t η s →
  t + s ^ 2 ≤ splittingEnd 0 δ 1 →
  ENNReal.ofReal s ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.data.S q t →
  -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η s) t q →
  IsStrongSplittingMap X.data.S.base.metric X.kernel t η s q
    (splittingLinearAction B (poleShiftedCoordinates y t q)) →
  let g := X.data.S.base.metric
  let yh := splittingLinearAction B (poleShiftedCoordinates y t q)
  ∀ x : X.data.M, riemannianEDistOf (g t) q x < ENNReal.ofReal (s / 5) →
  ∀ ρ ∈ Ioc (0 : ℝ) (1 / 20), ∀ x' : X.data.M,
  riemannianEDistOf (g t) x x' < ENNReal.ofReal (ρ * s) →
  ∀ t' ∈ Icc (t - h₁ * s ^ 2) t, ∀ i j : Fin 2,
  |(g t').inner x' (gradientFun (g t') (yh i t') x') (gradientFun (g t') (yh j t') x') -
    (g t).inner x (gradientFun (g t) (yh i t) x) (gradientFun (g t) (yh j t) x)| ≤
    C * (ρ + (t - t') / s ^ 2)

/-- The conjugate kernel based at the pole gives every time-`t` ball of radius
`ρ s` about a point of `B_t(q, s/5)` mass at least `c(A, ρ, h)` at the times
`t' ∈ [t - h s², t - h s²/2]`. -/
def SliceChartGramPointKernelMassStatement : Prop :=
  ∀ A ρ h : ℝ, ρ ∈ Ioc (0 : ℝ) (1 / 20) → h ∈ Ioc (0 : ℝ) (1 / 2) →
  ∃ c η₂ : ℝ, 0 < c ∧ 0 < η₂ ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E),
  X.time = 0 → Icc X.kernelStart 0 ⊆ X.domain.regular →
  ∀ (q : X.data.M) (t η s : ℝ),
  t ∈ Icc (-2 : ℝ) (-1) → η ∈ Ioc (0 : ℝ) η₂ → s ∈ Ioc (0 : ℝ) (1 / 10) →
  X.kernelStart ≤ splittingStart t η s →
  ENNReal.ofReal s ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.data.S q t →
  -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η s) t q →
  ∀ x : X.data.M,
  riemannianEDistOf (X.data.S.base.metric t) q x < ENNReal.ofReal (s / 5) →
  ∀ t' ∈ Icc (t - h * s ^ 2) (t - h * s ^ 2 / 2),
  ENNReal.ofReal c ≤ conjugateKernelMeasure X.data.S.base.metric X.kernel t q t'
    {x' | riemannianEDistOf (X.data.S.base.metric t) x x' < ENNReal.ofReal (ρ * s)}

end RicciFlow.Bamler.Structure
