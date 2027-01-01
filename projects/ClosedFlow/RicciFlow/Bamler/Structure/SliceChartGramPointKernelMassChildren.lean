/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartGramPointChildren

/-! # Statements: the children of the pole-kernel ball-mass bound

Statements only (open children of `SliceChartGramPointKernelMassStatement`).
Bamler III (arXiv:2009.03243v2), Lemma `Lem_almost_eucl_slice_loc` (b). Write
`K = K(q, t; ·, t')` for the conjugate kernel of the pole and `τ = t - t'`.

* `SliceChartGramPointKernelPointwiseLowerStatement`: a local Gaussian lower
  bound. If `|Rm| ≤ s⁻²` on `P(q, t; s)` (two-sided curvature radius) and
  `τ ∈ [h s²/2, h s²]`, then `K ≥ c(h) s⁻⁴` on `B_t(q, s/4)`. Proof route:
  domain monotonicity against a Dirichlet kernel lifted by `exp_q`, and
  Aronson's lower bound for the uniformly elliptic lifted operator.
* `SliceChartGramPointNoncollapseStatement`: Bamler's entropy noncollapsing at
  the pole time; `vol_t B_t(x, ρ s) ≥ c(A, ρ) s⁴` for `x ∈ B_t(q, s/5)`.
* `SliceChartGramPointVolumeDistortionStatement`: under `|Rm| ≤ s⁻²` on
  `P(q, t; s)`, for `t' ∈ [t - s²/2, t]`, the time-`t'` volume of a Borel subset of
  `B_t(q, s/4)` is at least `c₀` times its time-`t` volume, `c₀` universal
  (`∂_t dV = -R dV`, `|R| ≤ 12 s⁻²`).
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

/-- Local Gaussian lower bound for the pole kernel: under the two-sided curvature
radius `s` at `(q, t)`, the conjugate kernel at `t' ∈ [t - h s², t - h s²/2]` is at
least `c s⁻⁴` on the time-`t` ball `B_t(q, s/4)`. No entropy input is needed. -/
def SliceChartGramPointKernelPointwiseLowerStatement : Prop :=
  ∀ h : ℝ, h ∈ Ioc (0 : ℝ) (1 / 2) →
  ∃ c : ℝ, 0 < c ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E),
  X.time = 0 → Icc X.kernelStart 0 ⊆ X.domain.regular →
  ∀ (q : X.data.M) (t s : ℝ),
  t ∈ Icc (-2 : ℝ) (-1) → s ∈ Ioc (0 : ℝ) (1 / 10) →
  X.kernelStart ≤ t - s ^ 2 →
  ENNReal.ofReal s ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.data.S q t →
  ∀ y : X.data.M,
  riemannianEDistOf (X.data.S.base.metric t) q y < ENNReal.ofReal (s / 4) →
  ∀ t' ∈ Icc (t - h * s ^ 2) (t - h * s ^ 2 / 2),
  c / s ^ 4 ≤ X.kernel q t y t'

/-- Entropy noncollapsing at the pole time: every time-`t` ball of radius `ρ s`
about a point of `B_t(q, s/5)` has time-`t` volume at least `c s⁴`. -/
def SliceChartGramPointNoncollapseStatement : Prop :=
  ∀ A ρ : ℝ, ρ ∈ Ioc (0 : ℝ) (1 / 20) →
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
  ENNReal.ofReal (c * s ^ 4) ≤ sliceVolume X.data.S.base.metric t
    {x' | riemannianEDistOf (X.data.S.base.metric t) x x' < ENNReal.ofReal (ρ * s)}

/-- Volume distortion inside the curvature-radius neighbourhood: for
`t' ∈ [t - s²/2, t]`, the time-`t'` volume of any Borel subset of `B_t(q, s/4)` is at least
a universal multiple `c₀` of its time-`t` volume. -/
def SliceChartGramPointVolumeDistortionStatement : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E),
  X.time = 0 → Icc X.kernelStart 0 ⊆ X.domain.regular →
  ∀ (q : X.data.M) (t s : ℝ),
  t ∈ Icc (-2 : ℝ) (-1) → s ∈ Ioc (0 : ℝ) (1 / 10) →
  X.kernelStart ≤ t - s ^ 2 →
  ENNReal.ofReal s ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.data.S q t →
  ∀ U : Set X.data.M, MeasurableSet[borel X.data.M] U →
  U ⊆ {y | riemannianEDistOf (X.data.S.base.metric t) q y < ENNReal.ofReal (s / 4)} →
  ∀ t' ∈ Icc (t - s ^ 2 / 2) t,
  ENNReal.ofReal c₀ * sliceVolume X.data.S.base.metric t U ≤
    sliceVolume X.data.S.base.metric t' U

end RicciFlow.Bamler.Structure
