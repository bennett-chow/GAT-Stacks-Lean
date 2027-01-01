/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalSingletonTerminalSetting
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Bamler.MetricFlow.PointConvergencePadding
/-! # The same universal original radius survives every strict further subsequence
Genuine source approximants in the derived terminal setting fill the missing
indices. Padding and the original universal law preserve the same radius.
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
private theorem retained_terminal_iff
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} F A)
    (t : ∀ o, I o) (x : ∀ o, (F o).Slice (t o)) {T : ℝ} (ht : (t none : ℝ) ≤ T) :
    C.PointConvergesWithin t x (insert T J) ↔ C.PointConvergesWithin t x J := by
  unfold MetricFlow.Correspondence.PointConvergesWithin
    MetricFlow.Correspondence.MeasureConvergesWithin
    MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hab
  have heq : (insert T J) ∩ Icc a b = J ∩ Icc a b := by
    ext z
    constructor
    · rintro ⟨hz, hzw⟩
      rcases hz with rfl | hz
      · exact False.elim ((lt_irrefl _) ((hab hzw).2.trans_le ht))
      · exact ⟨hz, hzw⟩
    · exact fun hz => ⟨Or.inr hz.1, hz.2⟩
  rw [heq]

/-- One derived terminal setting preserves the SAME universal original radius under
EVERY strict further subsequence, together with the original point-convergence iff. -/
theorem exists_original_terminal_setting_with_hereditary_radius_limits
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
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) Iinf)
      (R : Pinf.flow.SpaceTime → ℝ≥0∞),
      MetricFlowPair.ConvergesWithinOnCompacts P C ∅ →
      (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
        ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
          C.PointConvergesWithin (fun o => (extend z xs o).time)
            (fun o => (extend z xs o).point) ∅ →
          Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
            atTop (𝓝 (R z))) →
      ∃ C' : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) Iinf,
        Setting P C' {T} (bamlerHn n) ∧
        (∀ (κ : ℕ → ℕ) (t : ∀ o, (P (Option.map κ o)).times)
          (x : ∀ o, (P (Option.map κ o)).flow.Slice (t o)),
          (C'.reindex (Option.map κ)).PointConvergesWithin t x {T} ↔
            (C.reindex (Option.map κ)).PointConvergesWithin t x ∅) ∧
        ∀ κ : ℕ → ℕ, StrictMono κ →
          ∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
            ∀ xs : ∀ k, (P (some (κ k))).flow.SpaceTime,
              (C'.reindex (Option.map κ)).PointConvergesWithin
                (fun o => (extend (P := fun o => P (Option.map κ o)) z xs o).time)
                (fun o => (extend (P := fun o => P (Option.map κ o)) z xs o).point) ∅ →
              Tendsto (fun k => curvatureRadius (S (κ k)) (xs k).point.val (xs k).time)
                atTop (𝓝 (R z)) := by
  classical
  intro sources domains P C R hconv hdata
  obtain ⟨C', hS, hiff⟩ := exists_original_singleton_terminal_setting
    hi hleft hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle C hconv
  have hb := hiff id
  rw [Option.map_id] at hb
  refine ⟨C', hS, hiff, ?_⟩
  intro κ hκ z hz ys hy
  let d : ∀ k, (P (some k)).flow.SpaceTime := fun k =>
    ⟨⟨T, (hT k).1⟩, Classical.choice ((sources k).nonempty_slice ⟨T, (hT k).1⟩)⟩
  obtain ⟨xs, hxs⟩ := hS.exists_pointConvergesWithin_extend z d
  have he (ws : ∀ k, (P (some k)).flow.SpaceTime) :
      C'.PointConvergesWithin (fun o => (extend (P := P) z ws o).time)
        (fun o => (extend (P := P) z ws o).point) {T} ↔
      C'.PointConvergesWithin (fun o => (extend (P := P) z ws o).time)
        (fun o => (extend (P := P) z ws o).point) ∅ := by
    simpa only [insert_empty_eq] using retained_terminal_iff (J := ∅) C'
      (fun o => (extend (P := P) z ws o).time)
      (fun o => (extend (P := P) z ws o).point) hz.le
  let ws : ∀ k, (P (some k)).flow.SpaceTime := padSubseq (κ := κ) ys xs
  have hp : C'.PointConvergesWithin (fun o => (extend (P := P) z ws o).time)
      (fun o => (extend (P := P) z ws o).point) ∅ :=
    pointConvergesWithin_padSubseq C' z xs hκ ys ((he xs).mp hxs) hy
  have hh := (hdata z hz ws ((hb _ _).mp ((he ws).mpr hp))).comp hκ.tendsto_atTop
  apply hh.congr'
  exact Eventually.of_forall fun k =>
    congrArg (fun w : (P (some (κ k))).flow.SpaceTime =>
      curvatureRadius (S (κ k)) w.point.val w.time) (padSubseq_apply hκ ys xs k)
end Bamler.SmoothFlow
