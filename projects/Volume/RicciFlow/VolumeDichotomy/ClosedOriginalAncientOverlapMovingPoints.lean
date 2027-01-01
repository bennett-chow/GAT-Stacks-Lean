/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientTransitionMetrics
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientOverlapLimit
import Mathlib.Geometry.Manifold.Metrizable

/-! # Joint convergence of the two original comparison charts

The induced coordinate maps are isometries for the pulled original metrics.
Their values at moving points converge to the unique transition through the
common point of the limit, with the very same offset and physical maps.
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

/-- On a compactly contained overlap one choice of original rows realizes the
two pullback metrics and the change of coordinates, including at moving points. -/
theorem original_strict_past_overlap_maps_and_moving_points (σ : ℕ → ℕ)
    (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ A.lim.times) (hb : t ∈ B.lim.times)
    (U : Opens A.lim.Carrier) (V : Opens B.lim.Carrier) [Nonempty U] [Nonempty V]
    (S : Set A.lim.Carrier) (hS : IsCompact S) (hU : (U : Set A.lim.Carrier) ⊆ S)
    (overlap : ∀ p ∈ S, ∃ q ∈ V, A.lim.toSpaceTime (p, ⟨t, ha⟩) =
      B.lim.toSpaceTime (q, ⟨t, hb⟩)) :
    ∃ η : U → V, Continuous η ∧
      (∀ p : U, A.lim.toSpaceTime (p.val, ⟨t, ha⟩) = B.lim.toSpaceTime ((η p).val, ⟨t, hb⟩)) ∧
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
        (∀ p : U, Tendsto (fun z : ℕ × U => φ z.1 z.2) (atTop ×ˢ 𝓝 p) (𝓝 (η p))) := by
  classical
  obtain ⟨ηS, hη, fixed⟩ := P.original_strict_past_unique_overlap_map σ A B t ha hb V S overlap
  let inc (p : U) : S := ⟨p.val, hU p.property⟩
  let η := ηS ∘ inc
  have cont : Continuous η := hη.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨o, htA, htB, φ, da, db, dφ, row, m, g, obs⟩ :=
    P.original_strict_past_isometric_transitions_with_metric_limits
      σ A B t ha hb U V S hS hU overlap
  refine ⟨η, cont, fun p => (fixed (inc p) (η p)).mpr rfl, o, htA, htB, φ,
    da, db, dφ, row, m, g, ?_⟩
  let : MetrizableSpace B.lim.Carrier := Manifold.metrizableSpace (𝓡 B.lim.dim) B.lim.Carrier
  let : MetricSpace B.lim.Carrier := metrizableSpaceMetric B.lim.Carrier
  let f (p : A.lim.Carrier) := if hp : p ∈ S then (ηS ⟨p, hp⟩).val else
    (Classical.choice (inferInstance : Nonempty V)).val
  have hf : ContinuousOn f S := continuousOn_iff_continuous_domRestrict.mpr (by
    apply (continuous_subtype_val.comp hη).congr
    intro p
    change (ηS p).val = f p.val
    simp only [f, dite_eq_left p.property])
  have cv := obs f id hf continuousOn_id (fun p hp q hq e => by
    have eq := (fixed ⟨p, hp⟩ ⟨q, hq⟩).mp e
    exact (dite_eq_left hp).trans (congrArg Subtype.val eq).symm)
  have uniform : TendstoUniformly (fun i p => (φ i p).val) (fun p => (η p).val) atTop := by
    simpa only [id_eq, f, dite_eq_left (hU (Subtype.prop _)), η, inc, Function.comp_apply] using cv
  intro p
  apply tendsto_subtype_rng.mpr
  exact ((continuous_subtype_val.comp cont).continuousAt.tendsto.comp tendsto_snd).congr_uniformity
    ((tendstoUniformly_iff_tendsto.mp uniform).mono_left (prod_mono_right atTop le_top))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
