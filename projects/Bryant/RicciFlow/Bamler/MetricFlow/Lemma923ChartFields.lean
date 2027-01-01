/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartIsometry
import RicciFlow.Bamler.MetricFlow.Lemma923ChartCarrier

/-!
# Conditions (4) and (5) of a regular chart for the limit map of Lemma 9.23

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.23,
Claim 9.23.8 (`Cl_chi_chart`) and Definition 9.11(4), (5). Lane L6 (S-HKC).

The limit map `φ_∞` of Lemma 9.23 (an extension `X : KernelExtension Φ Cs`, Claim 9.23.5) on
`M' = D.spaceOpens` with the restricted limit metric `g'_w` over the window `(D.lo, D.hi)` becomes a
regular chart of `X^∞` (CP-D) given the two analytic conditions of Definition 9.11, stated here
in exactly the shape of the fields `RegularChart.heat` and `RegularChart.conjugate`:

- `KernelExtension.HeatField X`: Definition 9.11(4) for `φ_∞` (Claim 9.23.8(b)): uniformly bounded
  heat flows of `X^∞` over left-open subintervals pull back to classical solutions of the heat
  equation of `g'`.
- `KernelExtension.ConjugateField X`: Definition 9.11(5) for `φ_∞` (Claim 9.23.8(a)): conjugate heat
  flows of `X^∞` over right-open subintervals pull back to `v dg'` with `v ≥ 0` a classical solution
  of the conjugate heat equation of `g'`.

These are plain mathematical predicates (the conditions of Definition 9.11 for a given map), not
packaged conclusions: `HeatField` is proved by lane L6b and `ConjugateField` by the integration
lead's lane L6c; the assembly `toRegularChart` (CP-D) takes them as hypotheses. **Frozen
interface** (the related development review notes §2): the statements below are the L6 probe's
(the project notes), unchanged; measures on `D.spaceOpens` carry `borelOf`
(the `Subtype` measurable structure is erased locally, as in `SmoothConvergenceDensityPositivity`),
and `D.spaceOpens` is σ-compact by `LocalFlowLimit.sigmaCompactSpace_opens` (CP-C).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {n : ℕ} {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

namespace KernelExtension

/-- **Definition 9.11(4) for `φ_∞` on `M'`** (Claim 9.23.8(b)), a hypothesis of the assembly:
every uniformly bounded heat flow `u` of `X^∞` over a left-open order-connected `J'` in the window,
read through the slice maps `X.map t` on `M'`, solves the heat equation of the restricted limit
metric `g'` classically on every `[c, d] ⊆ J'`. -/
def HeatField (X : KernelExtension Φ Cs) : Prop :=
  ∀ (J' : Set ℝ) (hJ : J' ⊆ Ioo D.lo D.hi), J'.OrdConnected → (∀ t ∈ J', ∃ s ∈ J', s < t) →
    ∀ u : ((P none).flow.restrict (hJ.trans D.times_none)).HeatFlow,
    (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
    ∀ v : ℝ → D.spaceOpens → ℝ,
      (∀ (t : ℝ) (ht : t ∈ J') (y : D.spaceOpens),
        v t y = u.value ⟨t, ht⟩ (X.map t (hJ ht) ⟨y.1, y.2⟩)) →
      ∀ c ∈ J', ∀ d ∈ J', ∀ hcd : c ≤ d,
        IsHeatOn (RealTimeInterval.closed c d hcd)
          (leviCivitaFamily fun w => (D.limitMetric w).restrictOpen D.spaceOpens) v

/-- **Definition 9.11(5) for `φ_∞` on `M'`** (Claim 9.23.8(a)), a hypothesis of the assembly:
every conjugate heat flow `μ` of `X^∞` over a right-open order-connected `J'` in the window pulls
back along the slice maps `X.map t` to `v_t dg'_t` with `v ≥ 0`, at every `t ∈ J'`, and `v` solves
the conjugate heat equation of the restricted limit metric `g'` classically on every `[c, d] ⊆ J'`.
-/
def ConjugateField (X : KernelExtension Φ Cs) : Prop :=
  ∀ (J' : Set ℝ) (hJ : J' ⊆ Ioo D.lo D.hi), J'.OrdConnected → (∀ s ∈ J', ∃ t ∈ J', s < t) →
    ∀ μ : ((P none).flow.restrict (hJ.trans D.times_none)).ConjugateHeatFlow,
    ∃ v : ℝ → D.spaceOpens → ℝ, (∀ t ∈ J', ∀ y, 0 ≤ v t y) ∧
      (∀ (t : ℝ) (ht : t ∈ J'),
        Measure.comap (fun y : D.spaceOpens => X.map t (hJ ht) ⟨y.1, y.2⟩)
            (μ.probability ⟨t, ht⟩).toMeasure =
          (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
            ((D.limitMetric t).restrictOpen D.spaceOpens)).withDensity
            fun y => ENNReal.ofReal (v t y)) ∧
      ∀ c ∈ J', ∀ d ∈ J', c ≤ d →
        IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v

end KernelExtension

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
