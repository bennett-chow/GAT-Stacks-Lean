/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate
import RicciFlow.Bamler.MetricFlow.HeatFlowRestrict
import RicciFlow.Bamler.MetricFlow.NaturalTopology
import RicciFlow.Geometry.RicciFlow
import RicciFlow.Geometry.RicciFlowConjugateHeat

/-!
# Regular charts of a metric flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definition 9.11 (`Def_regular_pt`), the chart data and conditions (2)–(5). The point condition
(1) and the neighbourhood condition on the time interval are in `RegularPart`.

## The Ricci flow of a chart

The Ricci flow of a chart is `RicciFlow.Geometry.IsRicciFlowOn g J`, a smooth Ricci flow
`(g_t)_{t ∈ J}`: local smooth extendibility across every compact slab of `J`
(`MetricFamilyLocallySmoothOn`, the hypothesis of the unconditional evolving Theorem 3.36) and
`∂_t g = -2 Ric` at every time of `J`, derivatives within `J`. It is defined in
`RicciFlow.Geometry.RicciFlow`, with its basic API; it is general geometry, not specific to
metric flows.

## Encoding of Definition 9.11 (2)–(5)

`RegularChart F` records:
- an `n`-dimensional manifold `M'` (`Carrier`, model `𝓡 n`, so boundaryless), Hausdorff and
  σ-compact; `n` (`dim`) depends on the chart, so components of different dimensions are
  allowed; `n = 0` is allowed, as in the paper; `M'` need not be compact or connected; `M'` lives
  in the universe of the slices of `F` (a σ-compact manifold has at most continuum many points,
  so this loses nothing);
- an interval `I' ⊆ I` (`times`), and a smooth Ricci flow `g'` (`metric`) on `M' × I'`;
- the slice maps `φ_t : M' → X_t` (`slice`). The space-time map
  `φ(y, t) = (t, φ_t(y))` (`toSpaceTime`) is time-preserving by construction, which is the first
  half of (3), "`φ_t(M') ⊂ X_t`".

The conditions:
- (2) `isOpenEmbedding`: `φ : M' × I' → 𝒳` is a homeomorphism onto an open subset of space-time
  with its natural topology (journal Definition 3.32, `naturalTopology`); `M' × I'` carries the
  product topology, `I'` the topology of `ℝ`.
- (3) `localIsometry`: every `p ∈ M'` has a neighbourhood `U` (manifold topology, which is the
  topology of `d_{g'_t}`) on which `φ_t` preserves distances: `d_t(φ_t a, φ_t b) = d_{g'_t}(a, b)`,
  with `d_{g'_t} = riemannianEDistOf (g' t)` (the length distance of `g'_t`, Mathlib's
  `Manifold.riemannianEDist`). This is the distance-preserving notion of local isometry.
- (4) `heat`: for every left-open interval `Ĩ ⊆ I'` (no least element) and every uniformly
  bounded heat flow `u` on `𝒳` over `Ĩ` (a heat flow of `F.restrict`), every family `v` with
  `v_t = u_t ∘ φ_t` for `t ∈ Ĩ` solves the heat equation `∂_t v = Δ_{g'_t} v` classically on
  every compact `[c, d] ⊆ Ĩ` (`IsHeatOn` with the Levi-Civita family of `g'`). Values of `v`
  outside `Ĩ` are irrelevant.
- (5) `conjugate`: for every right-open interval `Ĩ ⊆ I'` (no greatest element) and every
  conjugate heat flow `μ` on `𝒳` over `Ĩ`, there is `v' ≥ 0` with `φ_t^* μ_t = v'_t dg'_t` for
  `t ∈ Ĩ` (`Measure.comap` along the injective `φ_t`; `dg'_t` the Riemannian volume measure) and
  `v'` solves the conjugate heat equation classically on every compact `[c, d] ⊆ Ĩ`.

Deviations, all disclosed:
- "Smooth solution on `M' × Ĩ`" in (4) and (5) is encoded, as in the repository's Theorem 3.36
  correspondence, by classical solutions on every compact subinterval (`IsHeatOn`,
  `IsConjugateHeatOn`): joint smoothness at interior times, joint continuity and smooth slices up
  to the ends. At a closed end of `Ĩ` (the right end in (4), the left end in (5)) this asks for
  continuity and smooth slices, not one-sided joint smoothness; the two agree by parabolic
  regularity (forward for `□`, backward for `□*`), which is not formalized.
- `IsConjugateHeatOn` is the equation `-∂_t v = Δ v + (1/2) tr_{g_t}(∂_t g_t) v`. Since `g'` is a
  Ricci flow, `(1/2) tr(∂_t g') = -R` at interior times (`IsRicciFlowOn.traceTimeDerivMetric_eq`),
  so this is Bamler's `□* v' = (-∂_t - Δ + R) v' = 0`: `IsRicciFlowOn.isConjugateHeatOn_iff`
  (`RicciFlow.Geometry.RicciFlowConjugateHeat`) rewrites the condition in this form.
- `v' ≥ 0` is stated explicitly; it is implied in the paper by `φ_t^* μ_t = v'_t dg'_t`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ}

attribute [local instance] borelOf

/-- **A regular chart** of a metric flow `F` over `I`: the data of journal Definition 9.11 with
conditions (2)–(5). See the module docstring for the encoding of each condition. -/
structure RegularChart (F : MetricFlow.{u} I) where
  /-- The dimension `n` of the chart manifold `M'`. -/
  dim : ℕ
  /-- The chart manifold `M'`. -/
  Carrier : Type u
  /-- The topology of `M'`. -/
  [topologicalSpace : TopologicalSpace Carrier]
  /-- The charts of `M'`, modelled on `ℝⁿ`. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin dim)) Carrier]
  /-- `M'` is a smooth manifold without boundary. -/
  [isManifold : IsManifold (𝓡 dim) ∞ Carrier]
  /-- `M'` is Hausdorff. -/
  [t2Space : T2Space Carrier]
  /-- `M'` is σ-compact (second countable). -/
  [sigmaCompactSpace : SigmaCompactSpace Carrier]
  /-- The time interval `I'`. -/
  times : Set ℝ
  /-- `I'` is an interval. -/
  ordConnected_times : times.OrdConnected
  /-- `I' ⊆ I`. -/
  times_subset : times ⊆ I
  /-- The metrics `g'_t` of the chart's Ricci flow. -/
  metric : ℝ → SmoothRiemannianMetric (𝓡 dim) Carrier
  /-- `(M', (g'_t)_{t ∈ I'})` is a smooth Ricci flow. -/
  isRicciFlowOn : RicciFlow.Geometry.IsRicciFlowOn metric times
  /-- The slice maps `φ_t : M' → X_t`. -/
  slice : ∀ t : times, Carrier → F.Slice ⟨t, times_subset t.2⟩
  /-- Condition (2): `(y, t) ↦ (t, φ_t(y))` is a homeomorphism onto an open subset of space-time
  with its natural topology. -/
  isOpenEmbedding : IsOpenEmbedding fun p : Carrier × times =>
    (⟨⟨p.2, times_subset p.2.2⟩, slice p.2 p.1⟩ : F.SpaceTime)
  /-- Condition (3): every slice map is a local isometry from `(M', d_{g'_t})` to `(X_t, d_t)`. -/
  localIsometry : ∀ (t : times) (p : Carrier), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
    edist (slice t a) (slice t b) = riemannianEDistOf (I := 𝓡 dim) (metric t) a b
  /-- Condition (4): uniformly bounded heat flows over left-open subintervals pull back to
  classical solutions of the heat equation of `g'`. -/
  heat : ∀ (J : Set ℝ) (hJ : J ⊆ times), J.OrdConnected → (∀ t ∈ J, ∃ s ∈ J, s < t) →
    ∀ u : (F.restrict (hJ.trans times_subset)).HeatFlow, (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
    ∀ v : ℝ → Carrier → ℝ,
      (∀ (t : ℝ) (ht : t ∈ J) (y : Carrier), v t y = u.value ⟨t, ht⟩ (slice ⟨t, hJ ht⟩ y)) →
      ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
        IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily metric) v
  /-- Condition (5): conjugate heat flows over right-open subintervals pull back to `v' dg'`
  with `v' ≥ 0` a classical solution of the conjugate heat equation of `g'`. -/
  conjugate : ∀ (J : Set ℝ) (hJ : J ⊆ times), J.OrdConnected → (∀ s ∈ J, ∃ t ∈ J, s < t) →
    ∀ μ : (F.restrict (hJ.trans times_subset)).ConjugateHeatFlow,
    ∃ v : ℝ → Carrier → ℝ, (∀ t ∈ J, ∀ y, 0 ≤ v t y) ∧
      (∀ (t : ℝ) (ht : t ∈ J),
        Measure.comap (slice ⟨t, hJ ht⟩) (μ.probability ⟨t, ht⟩).toMeasure =
          (riemannianVolumeMeasure (𝓡 dim) Carrier (metric t)).withDensity
            fun y => ENNReal.ofReal (v t y)) ∧
      ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsConjugateHeatOn metric c d v

attribute [instance] RegularChart.topologicalSpace RegularChart.chartedSpace
  RegularChart.isManifold RegularChart.t2Space RegularChart.sigmaCompactSpace

namespace RegularChart

variable {F : MetricFlow.{u} I} (φ : F.RegularChart)

/-- The time-preserving space-time map `φ(y, t) = (t, φ_t(y))` of a regular chart. -/
def toSpaceTime (p : φ.Carrier × φ.times) : F.SpaceTime :=
  ⟨⟨p.2, φ.times_subset p.2.2⟩, φ.slice p.2 p.1⟩

@[simp] theorem toSpaceTime_time (p : φ.Carrier × φ.times) :
    ((φ.toSpaceTime p).time : ℝ) = p.2 :=
  rfl

theorem toSpaceTime_point (p : φ.Carrier × φ.times) :
    (φ.toSpaceTime p).point = φ.slice p.2 p.1 :=
  rfl

/-- Condition (2) for `toSpaceTime`. -/
theorem isOpenEmbedding_toSpaceTime : IsOpenEmbedding φ.toSpaceTime :=
  φ.isOpenEmbedding

/-- The image of a regular chart is open in the natural topology. -/
theorem isOpen_range_toSpaceTime : IsOpen (range φ.toSpaceTime) :=
  φ.isOpenEmbedding_toSpaceTime.isOpen_range

theorem injective_toSpaceTime : Function.Injective φ.toSpaceTime :=
  φ.isOpenEmbedding_toSpaceTime.injective

/-- Each slice map of a regular chart is injective. -/
theorem injective_slice (t : φ.times) : Function.Injective (φ.slice t) := by
  intro a b hab
  have h : φ.toSpaceTime (a, t) = φ.toSpaceTime (b, t) := by
    simp only [toSpaceTime, hab]
  exact congrArg Prod.fst (φ.injective_toSpaceTime h)

/-- A space-time point at the time of a chart point and in the chart image is the image of a
point of that time slice. -/
theorem eq_slice_of_toSpaceTime_eq {p : φ.Carrier × φ.times} {t : φ.times} {y : F.Slice _}
    (h : φ.toSpaceTime p = ⟨⟨t, φ.times_subset t.2⟩, y⟩) : p.2 = t ∧ φ.slice t p.1 = y := by
  obtain ⟨a, s⟩ := p
  have hst : s = t := Subtype.ext (congrArg (fun z : F.SpaceTime => (z.time : ℝ)) h)
  subst hst
  refine ⟨rfl, ?_⟩
  simp only [toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] at h
  exact h

end RegularChart

end Bamler.MetricFlow

end
