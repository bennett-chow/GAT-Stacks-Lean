/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartMetric
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSliceTransitions

/-! # Metric convergence along the physical transitions on a strict-past slice

The two chart metrics converge on the tail already chosen for their physical
overlap. The source points and the limiting chart gauges are fixed throughout.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Every tail of the given comparison on which the physical slice maps are
local diffeomorphisms has the same smooth metric limit. In particular the
offset can be the one chosen by the overlap with a second chart. -/
theorem original_strict_past_metric_on_prescribed_tail (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (o : ℕ) (t : ℝ) (ht : t ∈ K.lim.times) (hrow : ∀ k, t ∈ (K.chart (k + o)).times)
    (W : Opens K.lim.Carrier) [Nonempty W] :
    let e (k : ℕ) (x : W) : N :=
      ((K.chart (k + o)).slice ⟨t, hrow k⟩ (K.toCarrier (k + o) x.val)).val
    ∀ hd : ∀ k, IsLocalDiffeomorph (𝓡 K.lim.dim) 𝓘(ℝ, E) ∞ (e k),
      MetricCInfConvergenceOnCompacts
        (fun k => localPullMetric (P.metric (σ (k + o)) t) (e k) (hd k))
        ((K.lim.metric t).restrictOpen W) ((K.lim.metric t).restrictOpen W) := by
  let _ : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) W.isOpen)
  intro e hd C hC j η hη
  apply eventually_atTop.mp
  have oneTime : Icc t t ⊆ K.lim.times := by simpa only [Icc_self, singleton_subset_iff] using ht
  have jets := K.metric_tendsto (Subtype.val '' C) (hC.image continuous_subtype_val)
    t t oneTime j η hη
  have tail := (tendsto_add_atTop_nat o).eventually
    ((P.original_strict_past_physical_pullback_metric σ K).and jets)
  filter_upwards [tail] with k hk
  obtain ⟨he, hmetric⟩ := hk.1
  obtain ⟨_, hW⟩ := hmetric t ht
  obtain ⟨_, _, metric⟩ := hW W
  rw [metric, metricDerivNormSupOn_restrictOpen]
  obtain ⟨_, bound⟩ := hk.2
  exact bound t ⟨le_rfl, le_rfl⟩

/-- The actual transition maps and both smooth metric limits use one offset
and the same pair of physical maps at every row. -/
theorem original_strict_past_isometric_transitions_with_metric_limits (σ : ℕ → ℕ)
    (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ A.lim.times) (hb : t ∈ B.lim.times)
    (U : Opens A.lim.Carrier) (V : Opens B.lim.Carrier) [Nonempty U] [Nonempty V]
    (S : Set A.lim.Carrier) (hS : IsCompact S) (hU : (U : Set A.lim.Carrier) ⊆ S)
    (overlap : ∀ p ∈ S, ∃ q ∈ V, A.lim.toSpaceTime (p, ⟨t, ha⟩) =
      B.lim.toSpaceTime (q, ⟨t, hb⟩)) :
    ∃ o : ℕ, ∃ (htA : ∀ k, t ∈ (A.chart (k + o)).times)
      (htB : ∀ k, t ∈ (B.chart (k + o)).times) (φ : ℕ → U → V),
      let a (k : ℕ) (x : U) : N :=
        ((A.chart (k + o)).slice ⟨t, htA k⟩ (A.toCarrier (k + o) x.val)).val
      let b (k : ℕ) (y : V) : N :=
        ((B.chart (k + o)).slice ⟨t, htB k⟩ (B.toCarrier (k + o) y.val)).val
      ∃ (da : ∀ k, IsLocalDiffeomorph (𝓡 A.lim.dim) 𝓘(ℝ, E) ∞ (a k))
        (db : ∀ k, IsLocalDiffeomorph (𝓡 B.lim.dim) 𝓘(ℝ, E) ∞ (b k))
        (dφ : ∀ k, IsLocalDiffeomorph (𝓡 A.lim.dim) (𝓡 B.lim.dim) ∞ (φ k)),
        let M k := localPullMetric (P.metric (σ (k + o)) t) (a k) (da k)
        let G k := localPullMetric (P.metric (σ (k + o)) t) (b k) (db k)
        (∀ k, b k ∘ φ k = a k ∧ localPullMetric (G k) (φ k) (dφ k) = M k) ∧
        MetricCInfConvergenceOnCompacts M ((A.lim.metric t).restrictOpen U)
          ((A.lim.metric t).restrictOpen U) ∧
        MetricCInfConvergenceOnCompacts G ((B.lim.metric t).restrictOpen V)
          ((B.lim.metric t).restrictOpen V) ∧
        (∀ {Z : Type*} [PseudoMetricSpace Z] (f : A.lim.Carrier → Z) (g : B.lim.Carrier → Z),
          ContinuousOn f S → ContinuousOn g V →
          (∀ p ∈ S, ∀ q ∈ V, A.lim.toSpaceTime (p, ⟨t, ha⟩) =
            B.lim.toSpaceTime (q, ⟨t, hb⟩) → f p = g q) →
          TendstoUniformly (fun k (x : U) => g (φ k x).val) (fun x : U => f x.val) atTop) := by
  obtain ⟨o, htA, htB, φ, row, obs⟩ :=
    P.original_strict_past_transitions_on_precompact_overlap σ A B t ha hb U V S hS hU overlap
  choose da db dφ comm using row
  exact ⟨o, htA, htB, φ, da, db, dφ, comm,
    P.original_strict_past_metric_on_prescribed_tail σ A o t ha htA U da,
    P.original_strict_past_metric_on_prescribed_tail σ B o t hb htB V db, obs⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
