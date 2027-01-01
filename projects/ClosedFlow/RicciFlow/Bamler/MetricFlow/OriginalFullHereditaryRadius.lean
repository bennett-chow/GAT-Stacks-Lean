/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalSingletonTerminalSetting
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Bamler.MetricFlow.PointConvergencePadding
import RicciFlow.Bamler.MetricFlow.OriginalSourceReindex
import RicciFlow.Bamler.MetricFlow.SourceSupportPairConvergence
import RicciFlow.Bamler.MetricFlow.OriginalHereditaryRadiusLimits
import RicciFlow.Bamler.Structure.OriginalSourceRadiusLimit
import RicciFlow.Bamler.MetricFlow.ConjugateFlowHull
/-! # Universal full original-radius limits survive canonical reindexing
Actual supported approximants project to the full original flows. Padding any
convergent full-source subsequence preserves its SAME universal radius limit.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v w
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence
open MetricFlow.Correspondence
/-- Universal FULL original-point radius limits survive every strict canonical
source reindexing. Actual support convergence derives the required approximants. -/
theorem tendsto_original_full_radius_reindex_of_universal
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : OrdConnected Iinf)
    (hleftInf : ∀ t ∈ Iinf, ∃ s ∈ Iinf, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hTInf : IsGreatest Iinf T) (hsingle : Pinf.HasSingletonSlice T) :
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (pole k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
      | none => Pinf.flow | some k => F k
    ∀ (C : MetricFlow.Correspondence.{u, v} full Iinf)
      (C0 : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) Iinf),
      HEq C0 (C.restrictSourceSupport μ) →
      MetricFlowPair.ConvergesWithinOnCompacts P C0 ∅ →
      ∀ R : Pinf.flow.SpaceTime → ℝ≥0∞,
      (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
        ∀ (t : ∀ k, (D k).carrier) (x : ∀ k, M k),
          C.PointConvergesWithin
            (fun o => match o with | none => z.time | some k => t k)
            (fun o => match o with | none => z.point | some k => x k) ∅ →
          Tendsto (fun k => curvatureRadius (S k) (x k) (t k)) atTop (𝓝 (R z))) →
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
          ∀ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
            (MetricFlow.Correspondence.reindexOriginalSources Pinf F μ κ C).PointConvergesWithin
              (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ →
            Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 (R z)) := by
  classical
  intro F μ domains P full C C0 heC0 hconv R hdata κ hκ z hz tm ys hy
  obtain ⟨Cp, heCp, _ht, _hpair, hproject⟩ :=
    exists_restrictSourceSupport_pairConvergence Pinf F μ C
  have hp : Cp = C0 := eq_of_heq (heCp.trans heC0.symm)
  rw [hp] at hproject
  have hdata0 (w : Pinf.flow.SpaceTime) (hw : (w.time : ℝ) < T)
      (xs : ∀ k, (P (some k)).flow.SpaceTime)
      (hx : C0.PointConvergesWithin (fun o => (extend (P := P) w xs o).time)
        (fun o => (extend (P := P) w xs o).point) ∅) :
      Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
        atTop (𝓝 (R w)) := by
    let xt : ∀ o, (P o).times := fun o => match o with
      | none => w.time | some k => (xs k).time
    exact hdata w hw (fun k => (xs k).time) (fun k => (xs k).point.val)
      ((hproject xt w.point (fun k => (xs k).point) ∅).mp hx)
  obtain ⟨C', _hS, hiff, hsub⟩ :=
    exists_original_terminal_setting_with_hereditary_radius_limits
      S hi hleft hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle
      C0 R hconv hdata0
  have hsupported (xs : ∀ k, (P (some (κ k))).flow.SpaceTime)
      (hx : (C0.reindex (Option.map κ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P (Option.map κ o)) z xs o).time)
        (fun o => (extend (P := fun o => P (Option.map κ o)) z xs o).point) ∅) :
      Tendsto (fun k => curvatureRadius (S (κ k)) (xs k).point.val (xs k).time)
        atTop (𝓝 (R z)) := by
    have hxT := (hiff κ _ _).mpr hx
    exact hsub κ hκ z hz xs ⟨hxT.1, fun a b hab =>
      (hxT.2 a b hab).mono_set (inter_subset_inter_left _ (empty_subset _))⟩
  apply RicciFlow.Bamler.Structure.tendsto_original_radius_of_supported_source_limits
    S hi hf hK hT pole Pinf C C0 heC0 κ z hz (R z) hsupported tm ys
  exact ⟨hy.1, fun a b hab => hy.2 a b hab⟩
end Bamler.SmoothFlow
