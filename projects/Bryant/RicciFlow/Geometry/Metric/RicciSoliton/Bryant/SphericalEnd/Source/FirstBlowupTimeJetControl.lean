/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupUniformJets
import RicciFlow.Geometry.RicciFlowTimeShift
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.LocalMetricTimeLipschitz
/-! # Finite spatial metric jets at nearby first-stage times -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Volume
open RicciFlow.Bamler.Regularity
open Metric DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure RicciFlow.Bamler.Volume
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩

/-- On every open region with a positive retained-time radius, the original metric
varies Lipschitz-continuously in every prescribed finite spatial jet, relative to the
retained metric. The time window and Lipschitz constant precede the choice of slice. -/
theorem exists_uniform_forward_metric_jets_of_radius {r : ℝ} (hr : 0 < r) (p : ℕ) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ L ≥ (0 : ℝ), ∀ (s : Ioc a b), a + 1 < (s : ℝ) →
      (s : ℝ) + δ ≤ b → ∀ n (U : TopologicalSpace.Opens S.Space),
      (∀ x ∈ U, ENNReal.ofReal r < curvatureRadius (B.solution n) x s) →
      ∀ v ∈ Icc (s : ℝ) (s + δ), ∀ x ∈ U, ∀ j ≤ p,
        metricDerivNorm j (B.metric n v) (B.metric n s) (B.metric n s) x ≤ L * |v - s| := by
  classical
  obtain ⟨δ,hδ,hδ₁,C,hC⟩ := B.exists_uniform_forward_jets_of_radius hr
  obtain ⟨L,hL,hbound⟩ :=
    exists_metricDerivNorm_initial_reference_time_lipschitz_of_curvature_jets.{u}
      (I := 𝓘(ℝ, Euc 4)) p hδ (show δ < 2*δ by linarith) C
  refine ⟨δ,hδ,hδ₁,L,hL,?_⟩
  intro s hs hsb n U hrU
  let c := (s : ℝ)+δ
  let G (t : ℝ) := B.metric n (t+c)
  let I := RealTimeInterval.closed (-(2*δ)) 0 (by linarith)
  let Su : SolutionOn (I := 𝓘(ℝ, Euc 4)) (M := S.Space) I := {base.metric := G}
  have hslab : Icc (-(2*δ)) 0 ⊆ (fun t => c+t) ⁻¹' Ioc a b := by
    intro t ht
    change a < (s : ℝ)+δ+t ∧ (s : ℝ)+δ+t ≤ b
    constructor <;> linarith [ht.1,ht.2]
  have hbase : IsSolutionOn (B.solution n) :=
    (B.ricci n).isSolutionOn_of_ordConnected ordConnected_Ioc (sub_lt_self (s : ℝ) zero_lt_one)
      (fun _ hv => ⟨(show a < (s : ℝ)-1 by linarith).trans_le hv.1,hv.2.trans s.2.2⟩)
  have hG : IsSolutionOn Su :=
    isSolutionOn_timeRestrict (isSolutionOn_timeShift hbase c)
      (fun t ht => by change t+c ∈ Ioc a b; rw [add_comm]; exact hslab ht)
      (fun t ht => by
        change a < t+c ∧ t+c < b
        dsimp only [c]; constructor <;> linarith [ht.1,ht.2])
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓘(ℝ, Euc 4)) U.isOpen)
  have hGU := isSolutionOn_restrictOpen Su hG U
  let GU (t : ℝ) := (G t).restrictOpen U
  have hj : ∀ m ≤ p, ∀ t ∈ Icc (-δ) 0, ∀ x : U, curvDerivNorm m (GU t) x ≤ C m := by
    intro m _ t ht x
    rw [show GU t = (G t).restrictOpen U from rfl,curvDerivNorm_restrictOpen]
    have hst : c+t ∈ Icc (s : ℝ) (s+δ) := by
      change (s : ℝ) ≤ (s : ℝ)+δ+t ∧ (s : ℝ)+δ+t ≤ (s : ℝ)+δ
      constructor <;> linarith [ht.1,ht.2]
    change curvDerivNorm m (B.metric n (t+c)) x.val ≤ C m
    rw [add_comm t c]
    exact hC s hs ⟨c+t,⟨s.2.1.trans_le hst.1,hst.2.trans hsb⟩⟩ hst n x (hrU x x.2) m
  intro v hv x hx j hj'
  have hv' : v-c ∈ Icc (-δ) 0 := by
    dsimp only [c]; constructor <;> linarith [hv.1,hv.2]
  have h0 : -δ ∈ Icc (-δ) 0 := left_mem_Icc.mpr (neg_nonpos.mpr hδ.le)
  have qq := hbound GU hGU hj j hj' (v-c) hv' (-δ) h0 ⟨x,hx⟩
  dsimp only [GU,G] at qq
  rw [metricDerivNorm_restrictOpen,show (v-c)+c = v by ring,
    show -δ+c = (s : ℝ) by dsimp [c]; ring,
    show v-c- -δ = v-(s : ℝ) by dsimp [c]; ring] at qq
  exact qq

end BryantBlueprint.FirstBlowupSlab
