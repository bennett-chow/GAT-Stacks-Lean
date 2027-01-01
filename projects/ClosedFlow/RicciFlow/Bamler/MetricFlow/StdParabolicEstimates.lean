/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.LocalDistanceComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import DifferentialGeometry.Geometry.Operator.Hessian.IteratedCovariantDerivative
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientEstimate

/-!
# Standard parabolic estimates (journal Lemma 9.15): corrected statement and proved cases

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Lemma 9.15 (`Lem_std_par_est`, "standard parabolic estimates"). The journal statement agrees with
arXiv v2; the journal repairs a garbled inequality in the `C⁰` step of the proof.

## The corrected statement

The lemma is stated for a Ricci flow on a product domain `M × J` (DifferentialGeometry's
`SolutionOn`/`IsSolutionOn`), a point `x`, a time `t`, a scale `r > 0` and `τ ∈ (0, r²]`, with
`B := B_{g_t}(x, r)` relatively compact and `|B|_{g_t} ≥ α rⁿ`. Parabolic neighbourhoods are
`P(x; r, τ) = B_{g_t}(x, r) × [t, t + τ]` and `P(x; r, -τ) = B_{g_t}(x, r) × [t - τ, t]`
(`parabolicNbhd`); on a product domain "unscathed" means that the time interval lies in the
domain of the flow.

* (b) (`HypB`, `ConclB`, `Lemma915b`): if `|Rm| ≤ r⁻²` on `P⁻ = P(x; r, -τ)` and `u` solves
  `□u = 0` with `|u| ≤ A` on `P⁻`, then on `P(x; r/2, -min(τ, r²/4))`
  `|∇^{m₁} ∂_t^{m₂} u| ≤ C A r^{-m₁-2m₂} + C Σ_{m ≤ m₁+2m₂} sup_{P⁻_{t-τ}} r^{m-m₁-2m₂} |∇^m u|`,
  the last term omitted if `τ = r²`.
* (a) (`HypA`, `ConclA`, `Lemma915a`): if `|Rm| ≤ r⁻²` on `P⁺ = P(x; r, τ)` and `v` solves
  `□* v = 0` with `∫_B |v_{t'}| dg_{t'} ≤ 1` for `t' ∈ [t, t + τ]`, then on
  `P(x; r/2, min(τ, r²/4))`
  `|∇^{m₁} ∂_t^{m₂} v| ≤ C r^{-n-m₁-2m₂} + C Σ_{m ≤ m₁+2m₂} sup_{P⁺_{t+τ}} r^{m-m₁-2m₂} |∇^m v|`,
  the last term omitted if `τ = r²`.

Here `C = C_{m₁+2m₂}(n, α)`. Corrections against the printed text (recorded in
the project notes, §3):

* C1: the mass bound in (a) ranges over `[t, t + τ]`, not `[t, t + r²]`;
* C2: the conclusion regions are `P(x; r/2, ±min(τ, r²/4))`, not `P(x; r/2, ±r²/4)` (which leave
  `P^±` when `τ < r²/4`);
* C3: the data terms are suprema over the terminal slice `P⁺_{t+τ}` in (a) and the initial slice
  `P⁻_{t-τ}` in (b); the printed superscripts are swapped;
* C5: "`C^∞(P^±)`" is encoded by a solution on the whole slice manifold `M` of the product
  domain (`IsHeatOn`), smooth at interior times and continuous with smooth slices up to the ends.
* C8: `P^±` is never truncated at the ends of the time interval (`HypB.carrier`,
  `HypA.carrier`), although the printed "unscathed" allows `[t - T⁻, t + T⁺] ⊄ I`. With
  truncation the `τ = r²` clause of (b) would apply right at the initial slice, without data,
  which is false.

**The printed `τ < r²` data form of (b) is false** (`Lemma915bAt`, second conjunct of `ConclB`)
at every total order `m₁ + 2m₂ ≥ 5`. The counterexample is paper level and not formalized.
- The example, in dimension `3`: the Ricci flow on `T³`, flat outside a shell containing a cone
  region over an oscillating `S²` metric, with initial data `u₀ = ρ²/2` (`ρ` the cone radius).
- All data terms and `|Rm|` stay bounded, while `∇^{m₁} ∂_t^{m₂} u` blows up with the
  oscillation frequency.
- For `m₂ ≥ 2` the cause is `∂_t² u = Δ² u + 2⟨Ric, ∇² u⟩`, which brings in derivatives of the
  initial curvature. These cases were derived independently in reviews R-915 and V-915, exactly
  at the initial slice.
- The cases `m₂ ≤ 1` (`(m₁ ≥ 5, 0)` and `(m₁ ≥ 3, 1)`) come from `∇² u = g + 2s Ric + h̃`, with
  `h̃` solving the Lichnerowicz heat equation. They rest on V-915 alone, modulo standard
  Gaussian-localisation and Shi estimates.
- Report: the project notes.

Orders `≤ 3` are expected to hold (paper level, V-915; formally only the cases under "Proved
here" are proved). Order `4` is open. The `τ = r²` clause is unaffected.

* C7 (`InitialCurvBound`, `Lemma915bC7At`): for `τ < r²` assume in addition
  `|∇ʲRm| ≤ r^{-2-j}` on the initial slice for `1 ≤ j ≤ m₁ + 2m₂ - 2`.
  * At total order `≤ 2` it is vacuous, and the corrected and printed statements agree
    (`lemma915bC7At_iff_of_le_two`).
  * At order `3` it asks for `|∇Rm| ≤ r⁻³`, which V-915 considers unnecessary. There the printed
    `Lemma915bAt` is the stronger target, and it is believed true.
  * The range `j ≤ k - 2` is conservative. V-915 recommends `j ≤ k - 3`, and `j ≤ k - 4` is
    necessary.
  * `Lemma915bC7At` is proved only at order `0` (`lemma915bC7At_zero_zero`). Its truth at higher
    orders rests on V-915's sketched route (local Shi with initial derivative bounds, then
    Bernstein).
  By time reversal, the `τ < r²` data form of (a) very likely has the same defect; this has not
  been assessed, and no correction is made here.

The suprema are encoded by arbitrary bounds `K m` of the data (so an unbounded supremum makes the
statement vacuous instead of being read as `0`). Time derivatives are `iteratedDeriv` in `t` and
`|∇^k f|` is the norm of DifferentialGeometry's iterated Levi-Civita covariant derivative
`iterCov` (`funDerivNorm`).
- `funDerivNorm` returns `0` on input that is not globally smooth.
- `iteratedDeriv` returns `0` wherever the two-sided derivative fails to exist; where it exists
  at a carrier end it equals the genuine one-sided derivative.
- So at a carrier end the `m₂ ≥ 1` conclusions are either genuine or vacuous: a weakening only,
  never a strengthening.

## Proved here

* `conclB_order_zero`: every case of (b) with `m₁ = m₂ = 0` (constant `1`).
* `conclB_order_one_of_complete`: (b) with `(m₁, m₂) = (1, 0)` and `τ = r²`. The constant
  `C₁(n)` depends only on `n`. Three hypotheses go beyond `HypB`, each in the signature:
  * the time slices on `[t - r², t]` are complete;
  * the times `(t - r², t]` are interior times of the flow and of the solution;
  * `n ≥ 1`.

  It is assembled from the local Bernstein gradient estimate
  `RicciFlow.Geometry.HeatGradient.heat_gradNormSq_le_of_flowMetricBall` by covering
  `P(x; r/2, -r²/4)` with small flow balls. `Bamler.StdParabolic.conclB_order_one` (module
  `StdParabolicEstimatesCompact`) removes the completeness hypothesis and the restriction
  `n ≥ 1`.
* C7 bookkeeping:
  * `initialCurvBound_of_le_two`: `InitialCurvBound` is vacuous at total order `≤ 2`.
  * `Lemma915bAt.lemma915bC7At`: the printed form implies the C7 form.
  * `lemma915bC7At_iff_of_le_two`: the two forms are equivalent at total order `≤ 2`.
  * `lemma915bC7At_zero_zero`: the C7 form at order `0`.

What remains of Lemma 9.15 (higher orders, the data terms, part (a), the terminal time) is listed
in the plans the project notes (its erratum supersedes §1.2) and
the project notes. Gap G1 (higher orders of (b)) is still open. The claim
`∂_t^{m₂} u = Δ^{m₂} u` inside its original description is false under Ricci flow and is
withdrawn.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `normSq0S_zero` from private `inner0S_zero_eq` in
`Geometry/Metric/TensorInner/FiberMetric/Tensor0SMetric.lean`. Changes: the squared norm `normSq0S`
of one tensor of order `0` in place of the inner product `inner0S` of two, as a public lemma.
-/

open Set Filter Bundle MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.HeatGradient
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Bamler.StdParabolic

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The parabolic neighbourhood `P(x; r, τ) = B_{g_t}(x, r) × [t, t + τ]` (for `τ ≥ 0`) or
`B_{g_t}(x, r) × [t + τ, t]` (for `τ ≤ 0`) of a metric family on a product domain, as a set of
pairs `(time, point)`. The ball is the open ball of the length distance of `g_t`. -/
def parabolicNbhd (g : ℝ → SmoothRiemannianMetric I M) (x : M) (t r τ : ℝ) : Set (ℝ × M) :=
  uIcc t (t + τ) ×ˢ {y | riemannianEDistOf (g t) x y < ENNReal.ofReal r}

open scoped Classical in
/-- `|∇^k f|_g (y)`: the norm of the `k`-th iterated Levi-Civita covariant derivative of a smooth
function `f` (DifferentialGeometry's `iterCov` applied to `f` viewed as a `0`-tensor), and `0` if
`f` is not smooth. -/
def funDerivNorm (g : SmoothRiemannianMetric I M) (k : ℕ) (f : M → ℝ) (y : M) : ℝ :=
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  if hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f then
    Real.sqrt (normSq0S g y (0 + k)
      (iterCov g 0 (Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) f hf) k y))
  else 0

omit [SigmaCompactSpace M] in
theorem funDerivNorm_nonneg (g : SmoothRiemannianMetric I M) (k : ℕ) (f : M → ℝ) (y : M) :
    0 ≤ funDerivNorm g k f y := by
  unfold funDerivNorm
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- `|∇^{m₁} ∂_t^{m₂} u|_{g_s}(s, y)`: the time derivatives are iterated derivatives of
`s ↦ u s y`, the spatial derivatives are those of `g_s`. -/
def mixedDerivNorm (g : ℝ → SmoothRiemannianMetric I M) (m₁ m₂ : ℕ) (u : ℝ → M → ℝ) (s : ℝ)
    (y : M) : ℝ :=
  funDerivNorm (g s) m₁ (fun z => iteratedDeriv m₂ (fun s' => u s' z) s) y

omit [T2Space M] [SigmaCompactSpace M] in
/-- The squared norm of a `0`-tensor is the square of its value. -/
theorem normSq0S_zero (g : SmoothRiemannianMetric I M) (y : M) (A : Tensor0SSpace 0 I y) :
    normSq0S g y 0 A = A Fin.elim0 * A Fin.elim0 := by
  unfold normSq0S inner0S tensor0SMetricData scalarMetricData MetricFiberData.inner
    MetricFiberData.pullback MetricFiberData.real MetricFiberData.ofFlat
    MetricFiberData.realFlatLinear
  change
    ((continuousMultilinearCurryFin0 Real (TangentSpace I y) Real)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 0 y) A)) *
      ((continuousMultilinearCurryFin0 Real (TangentSpace I y) Real)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 0 y) A)) =
      A Fin.elim0 * A Fin.elim0
  rw [continuousMultilinearCurryFin0_apply, tensor0SSpaceFiberContinuousLinearEquiv_apply]
  have hzero : (0 : Fin 0 → TangentSpace I y) = Fin.elim0 := Subsingleton.elim _ _
  rw [hzero]
  rfl

omit [SigmaCompactSpace M] in
/-- `|∇⁰ f| = |f|` for a smooth function. -/
theorem funDerivNorm_zero (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (y : M) : funDerivNorm g 0 f y = |f y| := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  simp only [funDerivNorm, hf, dite_true]
  change Real.sqrt (normSq0S g y 0
    (Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) f hf y)) = _
  rw [normSq0S_zero, Tensor0SField.fromScalarField_apply, Real.sqrt_mul_self_eq_abs]

omit [SigmaCompactSpace M] in
/-- `|∇ f| = (|∇f|²)^{1/2}` for a smooth function, with `|∇f|² = g(∇f, ∇f)`. -/
theorem funDerivNorm_one (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (y : M) :
    funDerivNorm g 1 f y = Real.sqrt (gradNormSq g f y) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  simp only [funDerivNorm, hf, dite_true]
  rw [Perelman.CanonicalNeighborhood.iterCov_zeroTensor_one_eq_duSec g _ f hf
    (fun z => Tensor0SField.fromScalarField_apply _ f hf z Fin.elim0), duSec_apply]
  congr 1

end Definitions

section Statement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The common geometric hypotheses of Lemma 9.15 at `(x, t)` and scale `r`, with `τ ∈ (0, r²]`:
`B_{g_t}(x, r)` is relatively compact with volume at least `α rⁿ`. -/
structure HypBall {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (x : M)
    (t r τ α : ℝ) : Prop where
  r_pos : 0 < r
  tau_pos : 0 < τ
  tau_le : τ ≤ r ^ 2
  isCompact_closure : IsCompact (closure {y | riemannianEDistOf (S.base.metric t) x y <
    ENNReal.ofReal r})
  volume_ge : ENNReal.ofReal (α * r ^ Module.finrank ℝ E) ≤
    riemannianVolumeMeasure I M (S.base.metric t)
      {y | riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal r}

/-- **Hypotheses of Lemma 9.15(b)**: the backward neighbourhood `P⁻ = P(x; r, -τ)` is unscathed
(its times lie in the flow, interior times on `(t - τ, t)`), `|Rm| ≤ r⁻²` on `P⁻`, and `u` solves
the heat equation on `[t - τ, t]` (interior times `(t - τ, t)`) with `|u| ≤ A` on `P⁻`. -/
structure HypB {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (Du : RealTimeInterval) (u : ℝ → M → ℝ) (x : M) (t r τ A α : ℝ) : Prop
    extends HypBall S x t r τ α where
  carrier : Icc (t - τ) t ⊆ D.carrier
  regular : Ioo (t - τ) t ⊆ D.regular
  curvature : ∀ p ∈ parabolicNbhd S.base.metric x t r (-τ),
    curvDerivNorm 0 (S.base.metric p.1) p.2 ≤ (r ^ 2)⁻¹
  heat : IsHeatOn Du (flowG S) u
  heat_carrier : Icc (t - τ) t ⊆ Du.carrier
  heat_regular : Ioo (t - τ) t ⊆ Du.regular
  bound : ∀ p ∈ parabolicNbhd S.base.metric x t r (-τ), |u p.1 p.2| ≤ A

/-- **Conclusion of Lemma 9.15(b)** at order `(m₁, m₂)` with constant `C`, on
`P(x; r/2, -min(τ, r²/4))`: without data term if `τ = r²`, and with the data term for every
family of bounds `K m` of `r^{m - m₁ - 2m₂} |∇^m u_{t-τ}|` on the initial slice. -/
def ConclB {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (u : ℝ → M → ℝ) (x : M)
    (t r τ A C : ℝ) (m₁ m₂ : ℕ) : Prop :=
  (τ = r ^ 2 → ∀ p ∈ parabolicNbhd S.base.metric x t (r / 2) (-min τ (r ^ 2 / 4)),
    mixedDerivNorm S.base.metric m₁ m₂ u p.1 p.2 ≤ C * A * r ^ (-((m₁ + 2 * m₂ : ℕ) : ℤ))) ∧
  ∀ K : ℕ → ℝ, (∀ m ≤ m₁ + 2 * m₂, ∀ y, riemannianEDistOf (S.base.metric t) x y <
      ENNReal.ofReal r →
      r ^ ((m : ℤ) - ((m₁ + 2 * m₂ : ℕ) : ℤ)) * funDerivNorm (S.base.metric (t - τ)) m
        (u (t - τ)) y ≤ K m) →
    ∀ p ∈ parabolicNbhd S.base.metric x t (r / 2) (-min τ (r ^ 2 / 4)),
      mixedDerivNorm S.base.metric m₁ m₂ u p.1 p.2 ≤
        C * A * r ^ (-((m₁ + 2 * m₂ : ℕ) : ℤ)) +
          C * ∑ m ∈ Finset.range (m₁ + 2 * m₂ + 1), K m

/-- **Hypotheses of Lemma 9.15(a)**: the forward neighbourhood `P⁺ = P(x; r, τ)` is unscathed,
`|Rm| ≤ r⁻²` on `P⁺`, and `v` solves the conjugate heat equation `□* v = 0` on `[t, t + τ]`
(in the encoding `IsConjugateHeatOn` of the repository) with `∫_B |v_{t'}| dg_{t'} ≤ 1` for
`t' ∈ [t, t + τ]`. -/
structure HypA {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (v : ℝ → M → ℝ)
    (x : M) (t r τ α : ℝ) : Prop extends HypBall S x t r τ α where
  carrier : Icc t (t + τ) ⊆ D.carrier
  regular : Ioo t (t + τ) ⊆ D.regular
  curvature : ∀ p ∈ parabolicNbhd S.base.metric x t r τ,
    curvDerivNorm 0 (S.base.metric p.1) p.2 ≤ (r ^ 2)⁻¹
  conjugate : RicciFlow.Analysis.Heat.SmoothKernel.IsConjugateHeatOn S.base.metric t (t + τ) v
  mass : ∀ t' ∈ Icc t (t + τ),
    ∫⁻ y in {y | riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal r},
      ENNReal.ofReal |v t' y| ∂riemannianVolumeMeasure I M (S.base.metric t') ≤ 1

/-- **Conclusion of Lemma 9.15(a)** at order `(m₁, m₂)` with constant `C`, on
`P(x; r/2, min(τ, r²/4))`. -/
def ConclA {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (v : ℝ → M → ℝ) (x : M)
    (t r τ C : ℝ) (m₁ m₂ : ℕ) : Prop :=
  (τ = r ^ 2 → ∀ p ∈ parabolicNbhd S.base.metric x t (r / 2) (min τ (r ^ 2 / 4)),
    mixedDerivNorm S.base.metric m₁ m₂ v p.1 p.2 ≤
      C * r ^ (-((Module.finrank ℝ E + m₁ + 2 * m₂ : ℕ) : ℤ))) ∧
  ∀ K : ℕ → ℝ, (∀ m ≤ m₁ + 2 * m₂, ∀ y, riemannianEDistOf (S.base.metric t) x y <
      ENNReal.ofReal r →
      r ^ ((m : ℤ) - ((m₁ + 2 * m₂ : ℕ) : ℤ)) * funDerivNorm (S.base.metric (t + τ)) m
        (v (t + τ)) y ≤ K m) →
    ∀ p ∈ parabolicNbhd S.base.metric x t (r / 2) (min τ (r ^ 2 / 4)),
      mixedDerivNorm S.base.metric m₁ m₂ v p.1 p.2 ≤
        C * r ^ (-((Module.finrank ℝ E + m₁ + 2 * m₂ : ℕ) : ℤ)) +
          C * ∑ m ∈ Finset.range (m₁ + 2 * m₂ + 1), K m

/-- **Correction C7: initial-slice curvature-derivative bounds** at total order `k`:
`|∇ʲRm|_{g_{t-τ}} ≤ r^{-2-j}` on the initial slice `B_{g_t}(x, r) × {t - τ}` for
`1 ≤ j ≤ k - 2`. Vacuous for `k ≤ 2` (`initialCurvBound_of_le_two`). -/
def InitialCurvBound {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (x : M)
    (t r τ : ℝ) (k : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → ∀ y, riemannianEDistOf (S.base.metric t) x y <
    ENNReal.ofReal r → curvDerivNorm j (S.base.metric (t - τ)) y ≤ (r ^ (2 + j))⁻¹

omit [SigmaCompactSpace M] in
/-- At total order `k ≤ 2` the C7 hypothesis is empty. -/
theorem initialCurvBound_of_le_two {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {x : M} {t r τ : ℝ} {k : ℕ} (hk : k ≤ 2) : InitialCurvBound S x t r τ k := by
  intro j hj hjk
  exfalso
  omega

end Statement

section Proved

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The conclusion region `P(x; r/2, -min(τ, r²/4))` of (b) lies in `P⁻ = P(x; r, -τ)`. -/
theorem mem_parabolicNbhd_of_mem_half {g : ℝ → SmoothRiemannianMetric I M} {x : M}
    {t r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) {p : ℝ × M}
    (hp : p ∈ parabolicNbhd g x t (r / 2) (-min τ (r ^ 2 / 4))) :
    p ∈ parabolicNbhd g x t r (-τ) := by
  have hm : 0 ≤ min τ (r ^ 2 / 4) := le_min hτ.le (by positivity)
  have hmτ : min τ (r ^ 2 / 4) ≤ τ := min_le_left _ _
  obtain ⟨h1, h2⟩ := hp
  rw [uIcc_of_ge (by linarith)] at h1
  refine ⟨?_, ?_⟩
  · rw [uIcc_of_ge (by linarith)]
    exact ⟨by linarith [h1.1], h1.2⟩
  · exact h2.trans_le (ENNReal.ofReal_le_ofReal (by linarith))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The centre `(t, x)` lies in `P(x; r, -τ)`. -/
theorem center_mem_parabolicNbhd (g : ℝ → SmoothRiemannianMetric I M) (x : M) {t r τ : ℝ}
    (hr : 0 < r) : (t, x) ∈ parabolicNbhd g x t r (-τ) :=
  ⟨left_mem_uIcc, by
    change riemannianEDistOf (g t) x x < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr⟩

omit [I.Boundaryless] in
theorem HypB.bound_nonneg {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {Du : RealTimeInterval} {u : ℝ → M → ℝ} {x : M} {t r τ A α : ℝ}
    (h : HypB S Du u x t r τ A α) : 0 ≤ A :=
  (abs_nonneg _).trans (h.bound _ (center_mem_parabolicNbhd _ x h.r_pos))

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- The data bounds `K m` of `ConclB` are nonnegative. -/
theorem sum_dataBound_nonneg {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {u : ℝ → M → ℝ} {x : M} {t r τ : ℝ} (hr : 0 < r) (k : ℕ) {K : ℕ → ℝ}
    (hK : ∀ m ≤ k, ∀ y, riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal r →
      r ^ ((m : ℤ) - (k : ℤ)) * funDerivNorm (S.base.metric (t - τ)) m (u (t - τ)) y ≤ K m) :
    0 ≤ ∑ m ∈ Finset.range (k + 1), K m := by
  apply Finset.sum_nonneg
  intro m hm
  have hx : riemannianEDistOf (S.base.metric t) x x < ENNReal.ofReal r := by
    rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr hr
  exact (mul_nonneg (zpow_nonneg hr.le _) (funDerivNorm_nonneg _ _ _ _)).trans
    (hK m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) x hx)

omit [I.Boundaryless] in
/-- **Lemma 9.15(b) at order zero**, for every `τ ∈ (0, r²]`, with constant `1`. -/
theorem conclB_order_zero {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {Du : RealTimeInterval} {u : ℝ → M → ℝ} {x : M} {t r τ A α : ℝ}
    (h : HypB S Du u x t r τ A α) : ConclB S u x t r τ A 1 0 0 := by
  have hA := h.bound_nonneg
  have key : ∀ p ∈ parabolicNbhd S.base.metric x t (r / 2) (-min τ (r ^ 2 / 4)),
      mixedDerivNorm S.base.metric 0 0 u p.1 p.2 ≤ 1 * A * r ^ (-((0 + 2 * 0 : ℕ) : ℤ)) := by
    intro p hp
    have hp' := mem_parabolicNbhd_of_mem_half h.r_pos h.tau_pos hp
    simp only [mixedDerivNorm, iteratedDeriv_zero, Nat.mul_zero, Nat.add_zero, Nat.cast_zero,
      neg_zero, zpow_zero, mul_one, one_mul]
    by_cases hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => u p.1 z)
    · rw [funDerivNorm_zero _ hsm]
      exact h.bound p hp'
    · simp only [funDerivNorm, hsm, dite_false]
      exact hA
  refine ⟨fun _ => key, fun K hK p hp => ?_⟩
  have hsum := sum_dataBound_nonneg (S := S) (u := u) (τ := τ) h.r_pos _ hK
  linarith [key p hp]

/-- **Ball capture under bounded curvature.** If `|Rm| ≤ r⁻²` on `P(x; r, -r²)` and
`d_{g_t}(x, y) < r/2`, then every `z` with `d_{g_s}(y, z) < e^{-n²} r/4` for some
`s ∈ [t - r², t]` lies in `B_{g_t}(x, r)` (in fact in `B_{g_t}(x, 3r/4)`). -/
theorem dist_lt_of_flow_dist_lt {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) {x y z : M} {t s r : ℝ} (hr : 0 < r)
    (hcarrier : Icc (t - r ^ 2) t ⊆ D.carrier) (hregular : Ioo (t - r ^ 2) t ⊆ D.regular)
    (hcurv : ∀ p ∈ parabolicNbhd S.base.metric x t r (-(r ^ 2)),
      curvDerivNorm 0 (S.base.metric p.1) p.2 ≤ (r ^ 2)⁻¹)
    (hs : s ∈ Icc (t - r ^ 2) t)
    (hy : riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (r / 2))
    (hz : riemannianEDistOf (S.base.metric s) y z <
      ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) ^ 2) * (r / 4))) :
    riemannianEDistOf (S.base.metric t) x z < ENNReal.ofReal r := by
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set c : ℝ := Real.exp (-n ^ 2) with hcdef
  have hc : 0 < c := Real.exp_pos _
  have ht : t ∈ Icc (t - r ^ 2) t := ⟨by nlinarith [sq_nonneg r], le_rfl⟩
  have hwin : uIcc t (t + -(r ^ 2)) = Icc (t - r ^ 2) t := by
    rw [uIcc_of_ge (by nlinarith [sq_nonneg r])]; ring_nf
  have hbound : ∀ w : M, riemannianEDistOf (S.base.metric t) y w ≤ ENNReal.ofReal (r / 4) →
      ∀ v : TangentSpace I w,
        c ^ 2 * (S.base.metric t).inner w v v ≤ (S.base.metric s).inner w v v := by
    intro w hw v
    have hxw : riemannianEDistOf (S.base.metric t) x w < ENNReal.ofReal r := by
      calc riemannianEDistOf (S.base.metric t) x w
          ≤ riemannianEDistOf (S.base.metric t) x y + riemannianEDistOf (S.base.metric t) y w :=
            riemannianEDistOf_triangle _ x y w
        _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) :=
            ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) hy
              (hw.trans (ENNReal.ofReal_le_ofReal (by linarith)))
        _ = ENNReal.ofReal r := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    have hRm : ∀ s' ∈ Icc (t - r ^ 2) t,
        normSq0S (S.base.metric s') w 4 (S.base.rm04 s' w) ≤ ((r ^ 2)⁻¹) ^ 2 := by
      intro s' hs'
      have h1 := hcurv (s', w) ⟨by rw [hwin]; exact hs', hxw⟩
      have h0 : 0 ≤ curvDerivNormSq 0 (S.base.metric s') w := normSq0S_nonneg _ _ _ _
      have h2 : curvDerivNormSq 0 (S.base.metric s') w ≤ ((r ^ 2)⁻¹) ^ 2 := by
        rw [← Real.sq_sqrt h0]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      exact h2
    have hcmp := (metric_inner_exp_bounds_of_curvature_bound S hS hcarrier hregular w hRm
      hs ht v).1
    have hsqrt : Real.sqrt (((r ^ 2)⁻¹) ^ 2) = (r ^ 2)⁻¹ :=
      Real.sqrt_sq (inv_nonneg.mpr (sq_nonneg r))
    have habs : |s - t| ≤ r ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
    have harg : 2 * n ^ 2 * Real.sqrt (((r ^ 2)⁻¹) ^ 2) * |s - t| ≤ 2 * n ^ 2 := by
      rw [hsqrt]
      have hr2 : 0 < r ^ 2 := pow_pos hr 2
      have : (r ^ 2)⁻¹ * |s - t| ≤ 1 := by
        rw [inv_mul_le_iff₀ hr2]; linarith
      have hn : 0 ≤ 2 * n ^ 2 := by positivity
      nlinarith
    have hc2 : c ^ 2 ≤ Real.exp (-(2 * n ^ 2 * Real.sqrt (((r ^ 2)⁻¹) ^ 2) * |s - t|)) := by
      rw [hcdef, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    exact (mul_le_mul_of_nonneg_right hc2 (metric_inner_self_nonneg _ w v)).trans hcmp
  have hyz := DifferentialGeometry.Geometry.Riemannian.riemannianEDistOf_le_of_metric_lower_on_ball
    (S.base.metric t) (S.base.metric s) y z hc hbound hz
  have hfin : riemannianEDistOf (S.base.metric s) y z ≠ ⊤ :=
    ne_top_of_lt (hz.trans_le le_top)
  have hreal : (riemannianEDistOf (S.base.metric s) y z).toReal < c * (r / 4) :=
    (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hz |>.trans_le
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  have hyz' : riemannianEDistOf (S.base.metric t) y z < ENNReal.ofReal (r / 4) := by
    apply hyz.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    rw [div_lt_iff₀ hc]
    linarith
  calc riemannianEDistOf (S.base.metric t) x z
      ≤ riemannianEDistOf (S.base.metric t) x y + riemannianEDistOf (S.base.metric t) y z :=
        riemannianEDistOf_triangle _ x y z
    _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) :=
        ENNReal.add_lt_add hy (hyz'.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

/-- The constant of Lemma 9.15(b) at order `(1, 0)` in dimension `n`:
`C₁(n) = 4 e^{n²} (heatGradientConst n)^{1/2}`. -/
def gradConstB (d : ℕ) : ℝ := 4 * Real.exp ((d : ℝ) ^ 2) * Real.sqrt (heatGradientConst d)

theorem gradConstB_pos (d : ℕ) : 0 < gradConstB d := by
  unfold gradConstB
  have := heatGradientConst_pos d
  positivity

/-- **Lemma 9.15(b) at order `(1, 0)` in the interior case `τ = r²`.**

Under `HypB` with `τ = r²`, if moreover the time slices on `[t - r², t]` are complete, the times
`(t - r², t]` are interior times of the flow and of the solution, and `n ≥ 1`, then
`|∇u| ≤ C₁(n) A r⁻¹` on `P(x; r/2, -r²/4)`, with `C₁(n) = gradConstB n` depending only on `n`.
(The volume constant `α` is not used.) -/
theorem conclB_order_one_of_complete [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {Du : RealTimeInterval} {u : ℝ → M → ℝ} {x : M} {t r A α : ℝ}
    (h : HypB S Du u x t r (r ^ 2) A α)
    (hcomplete : ∀ s ∈ Icc (t - r ^ 2) t, RiemannianMetricComplete (S.base.metric s))
    (hreg : Ioc (t - r ^ 2) t ⊆ D.regular) (hregu : Ioc (t - r ^ 2) t ⊆ Du.regular) :
    ConclB S u x t r (r ^ 2) A (gradConstB (Module.finrank ℝ E)) 1 0 := by
  have hr := h.r_pos
  have hA := h.bound_nonneg
  set n := Module.finrank ℝ E with hn
  obtain ⟨hθ, hθ1, -, -⟩ := heatGradientTheta_spec n
  set θ := heatGradientTheta n with hθdef
  set L : ℝ := Real.exp ((n : ℝ) ^ 2) with hLdef
  have hL : 0 < L := Real.exp_pos _
  set c : ℝ := Real.exp (-(n : ℝ) ^ 2) with hcdef
  have hcL : c = L⁻¹ := by rw [hcdef, hLdef, ← Real.exp_neg]
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := by
    rw [hcdef]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (n : ℝ)])
  set ρ : ℝ := c * (r / 4) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρr : ρ ≤ r / 4 := by rw [hρdef]; nlinarith
  have hρ2 : ρ ^ 2 ≤ r ^ 2 / 16 := by nlinarith
  set Cg := heatGradientConst n with hCgdef
  have hCg : 0 < Cg := heatGradientConst_pos n
  have key : ∀ p ∈ parabolicNbhd S.base.metric x t (r / 2) (-min (r ^ 2) (r ^ 2 / 4)),
      mixedDerivNorm S.base.metric 1 0 u p.1 p.2 ≤
        gradConstB n * A * r ^ (-((1 + 2 * 0 : ℕ) : ℤ)) := by
    rintro ⟨q, y⟩ ⟨hq, hy⟩
    have hmin : min (r ^ 2) (r ^ 2 / 4) = r ^ 2 / 4 := min_eq_right (by nlinarith)
    rw [hmin, uIcc_of_ge (by nlinarith)] at hq
    change q ∈ Icc (t + -(r ^ 2 / 4)) t at hq
    change riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (r / 2) at hy
    have hsub : ∀ s, q - ρ ^ 2 ≤ s → s ≤ q → s ∈ Icc (t - r ^ 2) t := fun s h1 h2 =>
      ⟨by nlinarith [hq.1], h2.trans hq.2⟩
    have hsub' : ∀ s, q - ρ ^ 2 < s → s ≤ q → s ∈ Ioc (t - r ^ 2) t := fun s h1 h2 =>
      ⟨by nlinarith [hq.1], h2.trans hq.2⟩
    have hqwin : q ∈ Icc (t - r ^ 2) t := hsub q (by nlinarith) le_rfl
    have hqD : q ∈ D.carrier := h.carrier hqwin
    have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u q) := h.heat.sliceSmooth q (h.heat_carrier hqwin)
    let B' : Perelman.FlowMetricBall S ⟨q, hqD⟩ :=
      { center := y, radius := ρ, radius_pos := hρ }
    have hwin : uIcc t (t + -(r ^ 2)) = Icc (t - r ^ 2) t := by
      rw [uIcc_of_ge (by nlinarith [sq_nonneg r])]; ring_nf
    have hcap : ∀ s, q - ρ ^ 2 ≤ s → s ≤ q → ∀ z ∈ B'.setAt s,
        (s, z) ∈ parabolicNbhd S.base.metric x t r (-(r ^ 2)) := by
      intro s h1 h2 z hz
      refine ⟨by rw [hwin]; exact hsub s h1 h2, ?_⟩
      exact dist_lt_of_flow_dist_lt hS hr h.carrier h.regular h.curvature (hsub s h1 h2) hy hz
    have hB' : B'.IsRmControlled := by
      refine ⟨fun s hs => h.carrier (hsub s hs.1 hs.2), fun s hs z hz => ?_⟩
      have h1 := h.curvature (s, z) (hcap s hs.1 hs.2 z hz)
      have h0 : 0 ≤ curvDerivNormSq 0 (S.base.metric s) z := normSq0S_nonneg _ _ _ _
      have h2 : curvDerivNormSq 0 (S.base.metric s) z ≤ ((r ^ 2)⁻¹) ^ 2 := by
        rw [← Real.sq_sqrt h0]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      change ρ ^ 4 * curvDerivNormSq 0 (S.base.metric s) z ≤ 1
      have hρ4 : ρ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ hρ.le (by linarith) 4
      have hr4 : r ^ 4 * ((r ^ 2)⁻¹) ^ 2 = 1 := by field_simp
      calc ρ ^ 4 * curvDerivNormSq 0 (S.base.metric s) z ≤ r ^ 4 * ((r ^ 2)⁻¹) ^ 2 :=
            mul_le_mul hρ4 h2 h0 (by positivity)
        _ = 1 := hr4
    have hθρ : θ * ρ ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ρ]
    have hest := heat_gradNormSq_le_of_flowMetricBall hS B' hB'
      (fun s hs => hreg (hsub' s hs.1 hs.2))
      (fun s hs => hcomplete s (hsub s (by
        have h1 := hs.1; change q - θ * ρ ^ 2 ≤ s at h1; linarith) hs.2))
      h.heat (fun s hs => hregu (hsub' s hs.1 hs.2)) hA
      (fun s hs z hz => h.bound (s, z)
        (hcap s (by have h1 := hs.1; change q - θ * ρ ^ 2 ≤ s at h1; linarith) hs.2 z hz))
      (q := q) ⟨by change q - θ * ρ ^ 2 / 2 ≤ q; nlinarith [sq_nonneg ρ], le_rfl⟩
      (y := y) (by
        change riemannianEDistOf (S.base.metric q) y y < ENNReal.ofReal (ρ / 8)
        rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.mpr (by positivity))
    change ρ ^ 2 * gradNormSq (S.base.metric q) (u q) y ≤ Cg * A ^ 2 at hest
    simp only [mixedDerivNorm, iteratedDeriv_zero]
    rw [funDerivNorm_one _ hsm]
    set G := gradNormSq (S.base.metric q) (u q) y
    have hG0 : 0 ≤ G := metric_inner_self_nonneg _ y _
    have hpow : r ^ (-((1 + 2 * 0 : ℕ) : ℤ)) = r⁻¹ := by norm_num
    rw [hpow, Real.sqrt_le_left
      (mul_nonneg (mul_nonneg (gradConstB_pos n).le hA) (inv_nonneg.mpr hr.le))]
    have hs2 : Real.sqrt Cg ^ 2 = Cg := Real.sq_sqrt hCg.le
    have hsq : (gradConstB n * A * r⁻¹) ^ 2 = 16 * L ^ 2 * Cg * A ^ 2 / r ^ 2 := by
      calc (gradConstB n * A * r⁻¹) ^ 2 = 16 * L ^ 2 * Real.sqrt Cg ^ 2 * A ^ 2 / r ^ 2 := by
            rw [gradConstB, ← hLdef, ← hCgdef]; field_simp; ring
        _ = 16 * L ^ 2 * Cg * A ^ 2 / r ^ 2 := by rw [hs2]
    have hρL : ρ ^ 2 * (16 * L ^ 2 / r ^ 2) = 1 := by
      rw [hρdef, hcL]; field_simp; norm_num
    rw [hsq]
    calc G = ρ ^ 2 * G * (16 * L ^ 2 / r ^ 2) := by
          rw [mul_comm (ρ ^ 2) G, mul_assoc, hρL, mul_one]
      _ ≤ Cg * A ^ 2 * (16 * L ^ 2 / r ^ 2) :=
          mul_le_mul_of_nonneg_right hest (by positivity)
      _ = 16 * L ^ 2 * Cg * A ^ 2 / r ^ 2 := by ring
  refine ⟨fun _ => key, fun K hK p hp => ?_⟩
  have hsum := sum_dataBound_nonneg (S := S) (u := u) (τ := r ^ 2) hr _ hK
  have := mul_nonneg (gradConstB_pos n).le hsum
  linarith [key p hp]

end Proved

universe u

/-- **Journal Lemma 9.15(b) with corrections C1–C3, C5 and C8, at order `(m₁, m₂)`.** For all
`n` and `α > 0` there is a constant `C` such that every instance of `HypB` in dimension `n`
satisfies `ConclB` at order `(m₁, m₂)`. Manifolds are modelled on `ℝⁿ` (`𝓡 n`) and live in a
fixed universe.

**False at every total order `m₁ + 2m₂ ≥ 5`**, through the `τ < r²` data conjunct of `ConclB`.
The counterexample is paper level and not formalized:
- for `m₂ ≥ 2` it was derived twice, in reviews R-915 and V-915;
- for `m₂ ≤ 1` it rests on V-915 alone.

The corrected target is `Lemma915bC7At`. The `τ = r²` restriction `Lemma915bInteriorAt` is
unaffected. -/
def Lemma915bAt (m₁ m₂ : ℕ) : Prop :=
  ∀ (n : ℕ) (α : ℝ), 0 < α → ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (D : RealTimeInterval) (S : SolutionOn (I := 𝓡 n) (M := M) D),
    IsSolutionOn S → ∀ (Du : RealTimeInterval) (u : ℝ → M → ℝ) (x : M) (t r τ A : ℝ),
      HypB S Du u x t r τ A α → ConclB S u x t r τ A C m₁ m₂

/-- **Journal Lemma 9.15(b) with corrections C1–C3, C5 and C8**: all orders. False (paper-level,
V-915) because `Lemma915bAt` fails at total order `≥ 5`. The corrected target is
`Lemma915bC7`. -/
def Lemma915b : Prop := ∀ m₁ m₂ : ℕ, Lemma915bAt.{u} m₁ m₂

/-- **Journal Lemma 9.15(b) with correction C7, at order `(m₁, m₂)`.** This is `Lemma915bAt`
with one change: when `τ < r²`, the initial slice must also satisfy `InitialCurvBound` at total
order `m₁ + 2m₂`, that is `|∇ʲRm| ≤ r^{-2-j}` for `1 ≤ j ≤ m₁ + 2m₂ - 2`. The `τ = r²` case is
unchanged. -/
def Lemma915bC7At (m₁ m₂ : ℕ) : Prop :=
  ∀ (n : ℕ) (α : ℝ), 0 < α → ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (D : RealTimeInterval) (S : SolutionOn (I := 𝓡 n) (M := M) D),
    IsSolutionOn S → ∀ (Du : RealTimeInterval) (u : ℝ → M → ℝ) (x : M) (t r τ A : ℝ),
      HypB S Du u x t r τ A α → (τ < r ^ 2 → InitialCurvBound S x t r τ (m₁ + 2 * m₂)) →
        ConclB S u x t r τ A C m₁ m₂

/-- **Journal Lemma 9.15(b) with correction C7**: all orders. -/
def Lemma915bC7 : Prop := ∀ m₁ m₂ : ℕ, Lemma915bC7At.{u} m₁ m₂

/-- The C1–C3/C5/C8 form implies the C7 form, which only adds hypotheses. -/
theorem Lemma915bAt.lemma915bC7At {m₁ m₂ : ℕ} (h : Lemma915bAt.{u} m₁ m₂) :
    Lemma915bC7At.{u} m₁ m₂ := by
  intro n α hα
  obtain ⟨C, hC⟩ := h n α hα
  refine ⟨C, ?_⟩
  intro M _ _ _ _ _ D S hS Du u x t r τ A hB _
  exact hC M D S hS Du u x t r τ A hB

/-- **At total order `≤ 2` correction C7 changes nothing**: `Lemma915bC7At` and `Lemma915bAt`
are equivalent. -/
theorem lemma915bC7At_iff_of_le_two {m₁ m₂ : ℕ} (hk : m₁ + 2 * m₂ ≤ 2) :
    Lemma915bC7At.{u} m₁ m₂ ↔ Lemma915bAt.{u} m₁ m₂ := by
  refine ⟨fun h n α hα => ?_, Lemma915bAt.lemma915bC7At⟩
  obtain ⟨C, hC⟩ := h n α hα
  refine ⟨C, ?_⟩
  intro M _ _ _ _ _ D S hS Du u x t r τ A hB
  exact hC M D S hS Du u x t r τ A hB fun _ => initialCurvBound_of_le_two hk

/-- **Journal Lemma 9.15(a), corrected statement, at order `(m₁, m₂)`.** By time reversal, the
`τ < r²` data conjunct very likely fails at total order `≥ 5` in the same way as (b). This has
not been assessed, and no correction is made. -/
def Lemma915aAt (m₁ m₂ : ℕ) : Prop :=
  ∀ (n : ℕ) (α : ℝ), 0 < α → ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (D : RealTimeInterval) (S : SolutionOn (I := 𝓡 n) (M := M) D),
    IsSolutionOn S → ∀ (v : ℝ → M → ℝ) (x : M) (t r τ : ℝ),
      HypA S v x t r τ α → ConclA S v x t r τ C m₁ m₂

/-- **Journal Lemma 9.15(a), corrected statement**: all orders. By time reversal, its `τ < r²`
data form very likely fails at total order `≥ 5`, as for (b). This has not been assessed. -/
def Lemma915a : Prop := ∀ m₁ m₂ : ℕ, Lemma915aAt.{u} m₁ m₂

/-- **Lemma 9.15(b) holds at order zero** (with `C = 1`, for every `τ ∈ (0, r²]`). -/
theorem lemma915bAt_zero_zero : Lemma915bAt.{u} 0 0 := by
  intro n α _
  refine ⟨1, ?_⟩
  intro M _ _ _ _ _ D S _ Du u x t r τ A h
  exact conclB_order_zero h

/-- **Lemma 9.15(b) with correction C7 holds at order zero.** -/
theorem lemma915bC7At_zero_zero : Lemma915bC7At.{u} 0 0 :=
  lemma915bAt_zero_zero.lemma915bC7At

/-- **Lemma 9.15(b) at order `(1, 0)`, interior case `τ = r²`, uniform form**: in every
dimension `n ≥ 1`, with the constant `gradConstB n` (which depends only on `n`), for every Ricci
flow whose time slices on `[t - r², t]` are complete and whose times `(t - r², t]` are interior
times of the flow and of the solution. -/
theorem lemma915b_one_zero_of_complete (n : ℕ) (hn : 0 < n) (α : ℝ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (D : RealTimeInterval)
    (S : SolutionOn (I := 𝓡 n) (M := M) D) (hS : IsSolutionOn S) (Du : RealTimeInterval)
    (u : ℝ → M → ℝ) (x : M) (t r A : ℝ) (h : HypB S Du u x t r (r ^ 2) A α)
    (hcomplete : ∀ s ∈ Icc (t - r ^ 2) t, RiemannianMetricComplete (S.base.metric s))
    (hreg : Ioc (t - r ^ 2) t ⊆ D.regular) (hregu : Ioc (t - r ^ 2) t ⊆ Du.regular) :
    ConclB S u x t r (r ^ 2) A (gradConstB n) 1 0 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  have h1 := conclB_order_one_of_complete hS h hcomplete hreg hregu
  rwa [hfin] at h1

end Bamler.StdParabolic
