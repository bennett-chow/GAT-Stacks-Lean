/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ReindexedSupportPointSelection
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import RicciFlow.Bamler.Regularity.CurvatureRadius
/-! # Universal supported-source limits extend to every original source point
A full-source sequence converging strictly before the common terminal time is
EVENTUALLY strictly past. The actual original heat kernels have full support there.
Canonical same-time selection thus preserves its eventual physical points and the
original curvature radius, including zero and infinity. No new subsequence is chosen.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
universe u v
namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    MeasurableSpace (M k) := borel (M k)
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    BorelSpace (M k) := ⟨rfl⟩
/-- At every strict-past point, supported universal radius limits imply full-source limits. -/
theorem tendsto_original_radius_of_supported_source_limits
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (p : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) :
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    ∀ {A J : Set ℝ} (C : Correspondence.{u, v} full A)
      (C0 : Correspondence.{u, v} (fun o => (P o).flow) A),
      HEq C0 (C.restrictSourceSupport μ) →
      ∀ (σ : ℕ → ℕ) (z : Pinf.flow.SpaceTime), (z.time : ℝ) < T →
        ∀ L : ℝ≥0∞,
          (∀ xs : ∀ k, (P (some (σ k))).flow.SpaceTime,
            (C0.reindex (Option.map σ)).PointConvergesWithin
              (fun o => (extend (P := fun o => P (Option.map σ o)) z xs o).time)
              (fun o => (extend (P := fun o => P (Option.map σ o)) z xs o).point) J →
            Tendsto (fun k => curvatureRadius (S (σ k)) (xs k).point.val (xs k).time)
              atTop (𝓝 L)) →
          ∀ (t : ∀ k, (D (σ k)).carrier) (x : ∀ k, M (σ k)),
            (C.reindex (Option.map σ)).PointConvergesWithin
              (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) J →
            Tendsto (fun k => curvatureRadius (S (σ k)) (x k) (t k)) atTop (𝓝 L) := by
  intro F μ sources domains P full A J C C0 heC0 σ z hz L hlim t x hx
  have hsupport (k : ℕ) (s : (D k).carrier) (hs : (s : ℝ) < T) :
      (Measure.support (((F k).conjugateHeatKernelOfGreatest (hT k) (p k) |>.probability s) :
        Measure ((F k).Slice s))) = univ := by
    rw [ConjugateHeatFlow.support_eq_sliceSupport (F k) (μ k) s ⟨T, (hT k).1⟩ hs]
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ (hi k) _ _ _
      (t := ⟨T, (hT k).1⟩) hs
  have ht : ∀ᶠ k in atTop, (t k : ℝ) < T :=
    hx.1.eventually (eventually_lt_nhds hz)
  let ts : ∀ o, (P (Option.map σ o)).times := fun o => match o with
    | none => z.time | some k => t k
  have hs : ∀ᶠ k in atTop, x k ∈
      ((μ (σ k)).probability (t k) : Measure ((F (σ k)).Slice (t k))).support := by
    filter_upwards [ht] with k hk
    rw [hsupport (σ k) (t k) hk]
    exact mem_univ _
  obtain ⟨xs, he, hp⟩ := exists_sourceSupport_points_reindex_of_eventually_mem
    Pinf F μ C C0 heC0 σ ts z.point x J hx hs
  let ys : ∀ k, (P (some (σ k))).flow.SpaceTime := fun k => ⟨t k, xs k⟩
  have hy : (C0.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (Option.map σ o)) z ys o).time)
      (fun o => (extend (P := fun o => P (Option.map σ o)) z ys o).point) J := by
    apply hp.congr_eventually (y := extend (P := fun o => P (Option.map σ o)) z ys) rfl
    exact Eventually.of_forall fun _ => rfl
  apply (hlim ys hy).congr'
  filter_upwards [he] with k hk
  exact congrArg (fun a => curvatureRadius (S (σ k)) a (t k)) hk
end RicciFlow.Bamler.Structure
