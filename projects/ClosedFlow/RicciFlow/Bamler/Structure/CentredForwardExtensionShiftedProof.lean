/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardStaticExtensionPrime

/-! # The forward static extension by pseudolocality at an earlier time

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147 (the step after the
past fiber limit in the proof of `Lem_improve_rrm_10`).

The route of `CentredForwardStaticExtensionStatement` uses B.-L. Chen's local curvature
estimate to bound `|Rm|` up to the centre time, because the pseudolocality bound
`|Rm|(chart x, sᵢ + t) ≤ a/t + b` blows up as `t ↓ 0`. Here pseudolocality is applied with
base time `sᵢ - τ` instead: `ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry`
with `a = b = 1` gives `|Rm|(chart x, sᵢ + t) ≤ 1/(t + τ) + 1 ≤ 1/τ + 1` for
`t ∈ [0, 1/2]`, a bound uniform up to `t = 0`, so Chen's estimate is not needed.

This needs almost-Euclidean initial geometry of the row balls about the chart images at the
earlier time `sᵢ - τ`. That is not derivable from the hypotheses of the unprimed statement:
the past `C^q` convergence is local on compact sets of the limit and says nothing about the
global shape of row balls (the charts need not be injective, and the limit need not be
complete). Hence the double-primed sibling `CentredForwardStaticExtensionStatement''` takes
it as an input, and the consumer gets it from a strengthened past fiber limit
`CentredSplitStaticPastFiberLimitStatement''`, which records the same initial geometry at
one earlier slice `sᵢ - τ` of the constant past component (TeX lines 7141–7146).

Flatness of the limit metric is not assumed anywhere here. It is needed only to identify the
forward limit as static, and it comes from the pseudolocality bounds for every `a, b > 0`
(child 2).

Children:

* `CentredForwardInteriorShiStatement`: a uniform curvature bound on the forward window,
  together with the past convergence, gives uniform `C^q` bounds of the pulled-back metric
  coefficients on a forward window (Shi's interior local derivative estimates);
* `CentredForwardCompactnessStatement`: those bounds, the past convergence and the
  pseudolocality bounds give forward `C^q` convergence (Arzelà–Ascoli and identification);
* `CentredSplitStaticPastFiberLimitStatement''`: the past fiber limit with initial geometry
  at an earlier slice.

Proved here: `centredForwardStaticExtension''_of_children` (the sibling over the first two
children) and the consumers `centredSplitStaticFiberLimit_of_children''`,
`centredSplitStaticLimit_of_three_children''`; also that the strengthened past child implies
the original one.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The double-primed forward extension -/

/-- **The forward static extension with earlier initial geometry.** As
`CentredForwardStaticExtensionStatement'`, with the rows regular on `[sᵢ - 3, sᵢ + 3]` and
with one more input: for some `τ ∈ (0, 1/2]`, at every scale `r` and defect `δ`, the
time-`(sᵢ - τ)` row balls about the chart images of a compact set are eventually
`δ`-almost Euclidean with scalar curvature `≥ -1/r²`. -/
def CentredForwardStaticExtensionStatement'' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit]
    [IsManifold (𝓡 4) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 4) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 3) (s i + 3) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  (∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set Limit, IsCompact K →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (s i + t)) (chart i x) ≤
        a / t + b) →
  (∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r →
    ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, ∀ x ∈ K,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric ((X i).data.S.base.metric (s i - τ)))
        (chart i x : ModelChanged E (X i).data.M) r δ) →
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc 0 η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)

/-! ## The analytic children -/

/-- **Child 1: interior local derivative bounds.** Rows regular on `[sᵢ - 1, sᵢ + 1]`,
charts and past convergence as in `CentredForwardStaticExtensionStatement`, and a uniform
bound `|Rm|(chart i x, sᵢ + t) ≤ C_K` for `t ∈ [0, 1/2]` on each compact `K`: then on a
forward window the coordinate expressions of the pulled-back metrics have uniformly bounded
derivatives of every order.

*Why true.* Pull back by `chart i` near `c.symm '' K`: by the past convergence at `σ = 0`
the charts are local diffeomorphisms there, so the pullbacks are local Ricci flows on a
fixed coordinate neighbourhood `U`, with `|Rm|` bounded on `U × [-η, 1/2]` (on `[-η, 0]` by
the `C²` past convergence, on `[0, 1/2]` by the hypothesis applied to a compact neighbourhood
of `K`). Shi's interior local derivative estimates (Shi, JDG 30 (1989); local form in
Chow–Lu–Ni, *Hamilton's Ricci flow*, Thm 14.16), applied away from the initial time `-η`,
bound `|∇^m Rm|` uniformly on a smaller neighbourhood for `σ ∈ [-η/2, 1/2]`. Integrating
`∂_σ g = -2 Ric` from `σ = -η/2`, where the coefficients are uniformly `C^m` by the past
convergence, bounds all mixed space-time derivatives of the coefficients (Hamilton,
*A compactness property for solutions of the Ricci flow*, Amer. J. Math. 117 (1995), §2). -/
def CentredForwardInteriorShiStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit]
    [IsManifold (𝓡 4) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 4) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  (∀ K : Set Limit, IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
    ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (s i + t)) (chart i x) ≤
        C) →
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ θ : ℝ, 0 < θ ∧ ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ v ∈ Icc 0 θ ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
        ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) v‖ ≤
          C

/-- **Child 2: compactness and identification of the forward limit.** The hypotheses of
`CentredForwardStaticExtensionStatement'`, together with the conclusion of child 1, give
forward `C^q` convergence.

*Why true.* Child 1 applies to compact neighbourhoods `K' ⊆ c.target` of `K` built from
finitely many closed coordinate balls, so the bounds give equicontinuity of each derivative
on a forward window, and Arzelà–Ascoli gives a `C^q`-convergent subsequence for every `q`
(diagonal argument). Its limit is a smooth solution `h∞` of the coordinate Ricci flow
equation with `h∞(0)` the limit metric by the past convergence at `σ = 0`. The
pseudolocality bounds for every `a > 0` and `b ∈ (0, 1]` give `Rm(h∞(σ)) = 0` for `σ > 0`,
so `∂_σ h∞ = -2 Ric(h∞) = 0` there, and `h∞` is the static limit metric. The limit does not
depend on the subsequence, so the whole sequence converges. Flatness of the limit metric is
an output of this argument, not an input. -/
def CentredForwardCompactnessStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit]
    [IsManifold (𝓡 4) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 4) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  (∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set Limit, IsCompact K →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (s i + t)) (chart i x) ≤
        a / t + b) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ θ : ℝ, 0 < θ ∧ ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ v ∈ Icc 0 θ ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
        ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) v‖ ≤
          C) →
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc 0 η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)

/-! ## Pseudolocality at the earlier time -/

/-- **Shifted pseudolocality on the rows.** If the time-`(s - τ)` ball of radius `r` about
`y` is `δ`-almost Euclidean, for the `δ, r` of
`ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry` at `a = b = 1`, then
`|Rm|(y, s + t) ≤ 1/τ + 1` for `t ∈ [0, 1/2]`. -/
theorem ClosedUnitRicciSource.curvature_le_of_shiftedInitialGeometry
    (hdim : Module.finrank ℝ E = 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (s τ : ℝ),
      0 < τ → τ ≤ 1 / 2 → Icc (s - 3) (s + 3) ⊆ X.domain.regular → ∀ y : X.data.M,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric (X.data.S.base.metric (s - τ))) (y : ModelChanged E X.data.M) r δ →
      ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (s + t)) y ≤
          1 / τ + 1 := by
  obtain ⟨δ, hδ, r, hr, hrow⟩ :=
    ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry (E := E) hdim
      one_pos one_pos le_rfl
  refine ⟨δ, hδ, r, hr, fun X s τ hτ hτ1 hreg y hy t ht => ?_⟩
  have hw : Icc (s - τ - 2) (s - τ + 2) ⊆ X.domain.regular :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans hreg
  have h := hrow X (s - τ) hw y hy (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : s - τ + (t + τ) = s + t := by ring
  rw [he] at h
  have hinv : 1 / (t + τ) ≤ 1 / τ := one_div_le_one_div_of_le hτ (by linarith [ht.1])
  linarith

/-- **The double-primed forward extension** over the two analytic children. -/
theorem centredForwardStaticExtension''_of_children
    (hShi : CentredForwardInteriorShiStatement.{u} E)
    (hAA : CentredForwardCompactnessStatement.{u} E) :
    CentredForwardStaticExtensionStatement''.{u} E := by
  intro hdim X s Limit _ _ _ _ _ metric domain chart hreg hopen hexh hsm hpast hPL hIG
  have hreg1 : ∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  obtain ⟨τ, hτ, hτ1, hig⟩ := hIG
  obtain ⟨δ, hδ, r, hr, hrow⟩ :=
    ClosedUnitRicciSource.curvature_le_of_shiftedInitialGeometry (E := E) hdim
  have hCurv : ∀ K : Set Limit, IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (s i + t))
          (chart i x) ≤ C := by
    intro K hK
    refine ⟨1 / τ + 1, ?_⟩
    filter_upwards [hig δ hδ r hr K hK] with i hi x hx t ht
    exact hrow (X i) (s i) τ hτ hτ1 (hreg i) (chart i x) (hi x hx) t ht
  exact hAA hdim X s Limit metric domain chart hreg1 hopen hexh hsm hpast hPL
    (hShi hdim X s Limit metric domain chart hreg1 hopen hexh hsm hpast hCurv)

/-! ## The strengthened past child -/

/-- Initial geometry at one earlier slice: for some `τ ∈ (0, 1/2]`, at every scale and
defect, the time-`(sᵢ - τ)` row balls about the chart images of a compact set are eventually
almost Euclidean with almost nonnegative scalar curvature. -/
def CentredSplitStaticPastFiberLimit.PastInitialGeometry {k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {p : ∀ i, (X i).data.M} {s : ℕ → ℝ} (F : CentredSplitStaticPastFiberLimit k X y p s) :
    Prop :=
  ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r →
    ∀ K : Set F.Limit, IsCompact K → ∀ᶠ i in atTop, ∀ x ∈ K,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric ((X (F.subsequence i)).data.S.base.metric
          (s (F.subsequence i) - τ)))
        (F.chart i x : ModelChanged E (X (F.subsequence i)).data.M) r δ

/-- **Child 3: the past fiber limit with earlier initial geometry** (`Lem_improve_rrm_10`,
TeX lines 7101–7146). As `CentredSplitStaticPastFiberLimitStatement`, and the fiber limit
also has `PastInitialGeometry`.

*Why true.* In the proof of `CentredSplitStaticPastFiberLimitStatement`, the past component
through `x∞` is a constant flow on `ℝ⁴` on a past window `[-η, 0]` (TeX lines 7141–7146),
reached by smooth convergence on the regular part. The argument that gives
`initial_geometry` at the slice `0` (the chart images are pointed Cheeger–Gromov close to
balls in `ℝ⁴` at every scale) applies verbatim at the slice `-τ` for `τ = min (η/2) (1/2)`,
since that slice of the limit is the same `ℝ⁴`. -/
def CentredSplitStaticPastFiberLimitStatement'' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
    ∃ F : CentredSplitStaticPastFiberLimit 2 X
      (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))
      p (fun i => (z i).time), F.PastInitialGeometry

/-- The strengthened past child implies the original one. -/
theorem centredSplitStaticPastFiberLimit_of_shifted
    (h : CentredSplitStaticPastFiberLimitStatement''.{u} E) :
    CentredSplitStaticPastFiberLimitStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨F, -⟩ := h hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    h12 h13 h14 h15
  exact ⟨F⟩

/-! ## The consumers -/

/-- The centred window `[s - 3, s + 3]` lies in the regular window of E2″. -/
theorem centred_window_subset_three {R : Set ℝ} {s δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100)
    (h : Icc (splittingStart s δ 1) (s + 100) ⊆ R) : Icc (s - 3) (s + 3) ⊆ R := by
  have h100 : (100 : ℝ) ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    have : (100 : ℝ)⁻¹ = 1 / 100 := by norm_num
    linarith
  intro t ht
  refine h ⟨?_, by linarith [ht.2]⟩
  simp only [splittingStart, one_pow, mul_one]
  linarith [ht.1]

/-- The fiber-limit child over the strengthened past fiber limit and the double-primed
forward extension. -/
theorem centredSplitStaticFiberLimit_of_children''
    (hPast : CentredSplitStaticPastFiberLimitStatement''.{u} E)
    (hFwd : CentredForwardStaticExtensionStatement''.{u} E) :
    CentredSplitStaticFiberLimitStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨F, hFIG⟩ := hPast hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    h11 h12 h13 h14 h15
  have hwin : ∀ j, Icc ((z j).time - 2) ((z j).time + 2) ⊆ (X j).domain.regular :=
    fun j => centred_window_subset (h1 j) (h3 j) (h6 j)
  have hPL : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set F.Limit, IsCompact K →
      ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
        RicciFlow.Pseudolocality.curvatureNorm
          ((X (F.subsequence i)).data.S.base.metric ((z (F.subsequence i)).time + t))
          (F.chart i x) ≤ a / t + b := by
    intro a ha b hb hb1 K hK
    obtain ⟨δ', hδ', r, hr, hrow⟩ :=
      ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry (E := E) hdim ha hb hb1
    filter_upwards [F.initial_geometry δ' hδ' r hr K hK] with i hi x hx
    exact hrow (X (F.subsequence i)) _ (hwin _) (F.chart i x) (hi x hx)
  have hreg : ∀ i, Icc ((z (F.subsequence i)).time - 3) ((z (F.subsequence i)).time + 3) ⊆
      (X (F.subsequence i)).domain.regular := fun i =>
    centred_window_subset_three (h1 _) (h3 _) (h6 _)
  have hF := hFwd hdim (fun i => X (F.subsequence i)) (fun i => (z (F.subsequence i)).time)
    F.Limit F.metric F.domain F.chart hreg F.domain_open F.exhausts F.chart_smooth
    F.metric_converges_past hPL hFIG
  refine ⟨{
    subsequence := F.subsequence
    strictMono := F.strictMono
    Limit := F.Limit
    metric := F.metric
    coordinate := F.coordinate
    coordinate_smooth := F.coordinate_smooth
    basepoint := F.basepoint
    domain := F.domain
    domain_open := F.domain_open
    exhausts := F.exhausts
    chart := F.chart
    chart_smooth := F.chart_smooth
    lift := F.lift
    lift_spec := F.lift_spec
    lift_tendsto := F.lift_tendsto
    metric_converges := ?_
    coordinate_converges := F.coordinate_converges
    ricci_flat := F.ricci_flat
    local_split := F.local_split
    fiber_complete := F.fiber_complete
    fiber_curvature := F.fiber_curvature }⟩
  intro c hc K hKc hK
  obtain ⟨η₁, hη₁, hpast⟩ := F.metric_converges_past c hc K hKc hK
  obtain ⟨η₂, hη₂, hfwd⟩ := hF c hc K hKc hK
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun q => ((hpast q).union (hfwd q)).mono_set ?_⟩
  intro v hv
  rcases le_total v.1 0 with h | h
  · exact Or.inl ⟨⟨by linarith [hv.1.1, min_le_left η₁ η₂], h⟩, hv.2⟩
  · exact Or.inr ⟨⟨h, by linarith [hv.1.2, min_le_right η₁ η₂]⟩, hv.2⟩

/-- **E2″** over the strengthened past fiber limit, the double-primed forward extension and
the blow-down child. -/
theorem centredSplitStaticLimit_of_three_children''
    (hPast : CentredSplitStaticPastFiberLimitStatement''.{u} E)
    (hFwd : CentredForwardStaticExtensionStatement''.{u} E)
    (hBlow : CentredBlowDownEntropyStatement.{u} E) :
    CentredSplitStaticLimitStatement.{u} E :=
  centredSplitStaticLimit_of_children (centredSplitStaticFiberLimit_of_children'' hPast hFwd)
    hBlow

/-- **E2″** over the strengthened past fiber limit, the two analytic forward children and
the blow-down child. -/
theorem centredSplitStaticLimit_of_shifted_children
    (hPast : CentredSplitStaticPastFiberLimitStatement''.{u} E)
    (hShi : CentredForwardInteriorShiStatement.{u} E)
    (hAA : CentredForwardCompactnessStatement.{u} E)
    (hBlow : CentredBlowDownEntropyStatement.{u} E) :
    CentredSplitStaticLimitStatement.{u} E :=
  centredSplitStaticLimit_of_three_children'' hPast
    (centredForwardStaticExtension''_of_children hShi hAA) hBlow

end RicciFlow.Bamler.Structure
