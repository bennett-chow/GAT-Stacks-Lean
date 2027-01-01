/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric

/-! # Weakly twice differentiable functions (Bamler III, Definition 4.6)

Source: Bamler, *Structure theory of non-collapsed limits of Ricci flows*,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Definition 4.6 (`Def_weakly_2_diff`).

A continuous `u` on `N` is weakly twice differentiable if it is locally Lipschitz and every
point has an open neighbourhood `U` carrying a family `u_ε ∈ C²(U)`, `ε ∈ (0,1)`, such that for
some Riemannian metric `g` and some constant `C`:
(1) `u_ε → u` uniformly on `U`; (2) `∇u_ε → ∇u` a.e. on `U`; (3) `|∇u_ε| ≤ C`;
(4) `∫_U |∇²u_ε| dg ≤ C`.

Representation choices.
* Boundary: only boundaryless manifolds; `WeaklyTwiceDifferentiable` and its fixed-metric form
  take `[I.Boundaryless]`. The source allows boundary; the pinned Hessian API (`hessTensorAt`,
  `hessFun_eq_cov_*`) and the local approximation lemmas are stated for boundaryless models only.
  The auxiliary `ChartLocallyLipschitz` and `IsWeakC2Approximation` carry no such argument.
* `C²(U)`: a function `M → ℝ` that is `ContMDiffOn I 𝓘(ℝ) 2` on the open set `U`. Values off `U`
  are irrelevant: every condition below only reads `u_ε` on `U` or its germ at points of `U`.
* Locally Lipschitz: in every extended chart, as in the `Pseudolocality` modules. This is
  metric-free, as in the source, where the metric is chosen afterwards.
* `ε → 0`: the family is indexed by `ℝ`; regularity and bounds are asked for `ε ∈ (0,1)` and
  limits are along `𝓝[>] 0`, which only sees `ε ∈ (0,1)`.
* `∇u` a.e.: at `vol_g`-almost every `x ∈ U`, `u` is differentiable at `x` and
  `gradientFun g (u_ε) x → gradientFun g u x` in `T_xM`. Requiring differentiability makes
  `∇u x` the true gradient, not the junk value of `mfderiv`. Rademacher gives a.e.
  differentiability of a locally Lipschitz function, so this adds nothing.
* `|∇u_ε| ≤ C`: as the dual-norm bound `|du_ε(w)| ≤ C |w|_g` for all `w ∈ T_xM`. It is
  equivalent to `|∇_g u_ε|_g ≤ C` and is the convention of
  `Analysis/Manifold/LipschitzApproximation.lean`.
* `∫_U |∇²u_ε| dg ≤ C`: a lower Lebesgue integral of `√(normSq0S g x 2 (hessTensorAt g u_ε x))`
  (that is `tensor0SFiberNorm`) against `riemannianVolumeMeasure`. A Bochner integral would make
  the bound vacuous for non-integrable Hessians.
* The metric: a global `SmoothRiemannianMetric I M`, chosen per point. The source takes a metric
  on `U`. Given one, on a smaller neighbourhood `V ⋐ U` it agrees with a global metric
  `χ g_U + (1 - χ) g₀`, and the four conditions pass to `V`. So the two readings agree.
  `WeaklyTwiceDifferentiableWrt g` fixes one global metric. The source's remark after the
  definition, that the metric does not matter, is the open statement
  `MetricIndependenceStatement` in `WeaklyTwiceDifferentiableClosure`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (I) in
/-- Local Lipschitz continuity in every extended chart. It is metric-free. -/
def ChartLocallyLipschitz (u : M → ℝ) : Prop :=
  ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (u ∘ (extChartAt I α).symm)

/-- Conditions (1)-(4) of Definition 4.6 for the metric `g`, the open set `U`, the function `u`,
the family `v ε`, `ε ∈ (0,1)`, and the constant `C`. -/
structure IsWeakC2Approximation (g : SmoothRiemannianMetric I M) (U : Set M) (u : M → ℝ)
    (v : ℝ → M → ℝ) (C : ℝ) : Prop where
  /-- Each `v ε` is `C²` on `U`. -/
  contMDiffOn : ∀ ε ∈ Ioo (0 : ℝ) 1, ContMDiffOn I 𝓘(ℝ) 2 (v ε) U
  /-- (1) `v ε → u` uniformly on `U` as `ε → 0`. -/
  tendstoUniformlyOn : TendstoUniformlyOn v u (𝓝[>] 0) U
  /-- (2) `∇ v ε → ∇ u` almost everywhere on `U`, at points where `u` is differentiable. -/
  ae_tendsto_gradient : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict U,
    MDifferentiableAt I 𝓘(ℝ) u x ∧
      Tendsto (fun ε => gradientFun g (v ε) x) (𝓝[>] 0) (𝓝 (gradientFun g u x))
  /-- (3) `|∇ v ε|_g ≤ C` on `U`, in dual-norm form. -/
  gradient_le : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x ∈ U, ∀ w : TangentSpace I x,
    |(show ℝ from mfderiv I 𝓘(ℝ) (v ε) x w)| ≤ C * Real.sqrt (g.inner x w w)
  /-- (4) `∫_U |∇² v ε|_g dg ≤ C`. -/
  hessian_lintegral_le : ∀ ε ∈ Ioo (0 : ℝ) 1,
    ∫⁻ x in U, ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g (v ε) x)))
      ∂riemannianVolumeMeasure I M g ≤ ENNReal.ofReal C

variable (I) in
/-- **Bamler III, Definition 4.6** (boundaryless case). A continuous, chartwise locally Lipschitz
function such that each point has an open neighbourhood, a global metric, a family and a
constant satisfying conditions (1)-(4). -/
structure WeaklyTwiceDifferentiable [I.Boundaryless] (u : M → ℝ) : Prop where
  continuous : Continuous u
  locallyLipschitz : ChartLocallyLipschitz I u
  exists_local : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∃ (g : SmoothRiemannianMetric I M) (v : ℝ → M → ℝ) (C : ℝ),
      IsWeakC2Approximation g U u v C

/-- Definition 4.6 with one fixed global metric `g` used at every point. -/
structure WeaklyTwiceDifferentiableWrt [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (u : M → ℝ) : Prop where
  continuous : Continuous u
  locallyLipschitz : ChartLocallyLipschitz I u
  exists_local : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∃ (v : ℝ → M → ℝ) (C : ℝ), IsWeakC2Approximation g U u v C

/-- The conditions pass to a smaller set. -/
theorem IsWeakC2Approximation.mono {g : SmoothRiemannianMetric I M} {U V : Set M}
    {u : M → ℝ} {v : ℝ → M → ℝ} {C : ℝ} (h : IsWeakC2Approximation g U u v C)
    (hVU : V ⊆ U) : IsWeakC2Approximation g V u v C :=
  ⟨fun ε hε => (h.contMDiffOn ε hε).mono hVU, h.tendstoUniformlyOn.mono hVU,
    ae_restrict_of_ae_restrict_of_subset hVU h.ae_tendsto_gradient,
    fun ε hε x hx w => h.gradient_le ε hε x (hVU hx) w,
    fun ε hε => (lintegral_mono_set hVU).trans (h.hessian_lintegral_le ε hε)⟩

/-- A fixed-metric witness is a witness of Definition 4.6. -/
theorem WeaklyTwiceDifferentiableWrt.weaklyTwiceDifferentiable [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} (h : WeaklyTwiceDifferentiableWrt g u) :
    WeaklyTwiceDifferentiable I u :=
  ⟨h.continuous, h.locallyLipschitz, fun x => by
    obtain ⟨U, hU, hx, v, C, hA⟩ := h.exists_local x
    exact ⟨U, hU, hx, g, v, C, hA⟩⟩

end RicciFlow.Bamler.Weak
