/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedChartMovingReference
import RicciFlow.VolumeDichotomy.PengLuInteriorCompactness
import RicciFlow.Bamler.MetricFlow.Lemma923ChartCarrier
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # Physical Ricci solutions on the prescribed comparison charts

One tail of the original sequence supplies all the time-independent spatial
maps. For each chart domain the pulled metrics solve Ricci flow. Their jets
converge on compact sets uniformly in time in a fixed reference metric.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- The physical slab and all its relatively open spatial subdomains share
the same tail of the prescribed stage maps and the same limit metric. -/
theorem closedChart_exists_ricci_slab_tail (K : ConvergenceChart P C J) {l h : ℝ} (hl : l < h)
    (hT : Icc l h ⊆ K.lim.times) :
    ∃ o : ℕ, ∃ he : ∀ n, IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart (n+o)).dim) ∞
        (K.toCarrier (n+o)),
      let G n t := localPullMetric ((K.chart (n+o)).metric t) (K.toCarrier (n+o)) (he n)
      ∀ W : Opens K.lim.Carrier, ∀ [SigmaCompactSpace W],
        (∀ n, IsSolutionOn ({ base.metric := fun t => (G n t).restrictOpen W } :
          SolutionOn (RealTimeInterval.closed l h hl.le))) ∧
        IsSolutionOn ({ base.metric := fun t => (K.lim.metric t).restrictOpen W } :
          SolutionOn (RealTimeInterval.closed l h hl.le)) ∧
        ∀ (R : SmoothRiemannianMetric (𝓡 K.lim.dim) W) (D : Set W), IsCompact D →
          ∀ j : ℕ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc l h,
            metricDerivNormSupOn D j ((G n t).restrictOpen W)
              ((K.lim.metric t).restrictOpen W) R < ε := by
  obtain ⟨o, ho⟩ := eventually_atTop.mp K.eventually_embedding
  have late (n : ℕ) := ho (n+o) (Nat.le_add_left o n)
  let he (n : ℕ) := (late n).2.2
  refine ⟨o, he, ?_⟩
  intro G W _
  have hlim := (K.lim.isRicciFlowOn.mono hT).restrictOpen W
  have hst (n : ℕ) := (((K.chart (n+o)).isRicciFlowOn.mono
    (hT.trans (late n).1)).localPullMetric _ (he n)).restrictOpen W
  refine ⟨fun n => isSolutionOn_closed_of_isRicciFlowOn hl (hst n),
    isSolutionOn_closed_of_isRicciFlowOn hl hlim, ?_⟩
  intro R D hD j ε hε
  apply eventually_fixed_metric_jets_of_moving_reference R _ _ hl.le
    (hlim.locallySmooth l (left_mem_Icc.mpr hl.le) h (right_mem_Icc.mpr hl.le) hl.le).contMDiffOn
    hD j _ hε
  intro η hη
  have hsub : StrictMono (fun n : ℕ => n+o) := fun _ _ hn => Nat.add_lt_add_right hn o
  filter_upwards [hsub.tendsto_atTop.eventually
    (K.metric_tendsto (Subtype.val '' D) (hD.image continuous_subtype_val) l h hT j η hη)]
    with n hn t ht
  obtain ⟨_, hbound⟩ := hn
  rw [metricDerivNormSupOn_restrictOpen]
  exact hbound t ht

end RicciFlow.VolumeDichotomy
